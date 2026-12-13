module Test.Control.Monad.Free.Core where

import Prelude

import Control.Monad.Free (Free, foldFree, hoistFree, liftF, resume, resume', runFree, runFreeM, substFree, suspendF, wrap)
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.State (State, execState, get, modify_, runState)
import Control.Monad.Trampoline (Trampoline, delay, done, runTrampoline)
import Data.Either (Either(..))
import Data.Foldable (foldl, sum)
import Data.Identity (Identity(..))
import Data.Maybe (Maybe(..))
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (log)
import Test.Assert (assert, assertEqual)

data ArithF a
  = Add Int a
  | Get (Int -> a)

derive instance functorArithF :: Functor ArithF

addOp :: Int -> Free ArithF Unit
addOp n = liftF (Add n unit)

getOp :: Free ArithF Int
getOp = liftF (Get identity)

interpArith :: ArithF ~> State Int
interpArith (Add n next) = modify_ (_ + n) $> next
interpArith (Get k) = k <$> get

data StepF a = StepF Int a

derive instance functorStepF :: Functor StepF

stepOp :: Int -> Free StepF Unit
stepOp n = liftF (StepF n unit)

leftNestedPure :: Int -> Free Identity Int
leftNestedPure n = go 0 (pure 0)
  where
  go i acc
    | i >= n = acc
    | otherwise = go (i + 1) (acc >>= \x -> pure (x + 1))

rightNestedPure :: Int -> Free Identity Int
rightNestedPure n = tailRecM go { i: 0, acc: 0 }
  where
  go { i, acc }
    | i >= n = pure (Done acc)
    | otherwise = pure (Loop { i: i + 1, acc: acc + 1 })

leftNestedLifts :: Int -> Free StepF Int
leftNestedLifts n = go 0 (pure 0)
  where
  go i acc
    | i >= n = acc
    | otherwise = go (i + 1) (acc >>= \x -> stepOp 1 >>= \_ -> pure (x + 1))

trampolineSum :: Int -> Trampoline Int
trampolineSum target = go 0 0
  where
  go i acc
    | i >= target = done acc
    | otherwise = delay (\_ -> unit) >>= \_ -> go (i + 1) (acc + 1)

main :: Effect Unit
main = do
  log "resume and resume' on pure and lifted computations"
  let pureVal = (pure 42 :: Free Identity Int)
  assert (resume pureVal == Right 42)
  assertEqual { actual: resume' (\_ _ -> -1) identity pureVal, expected: 42 }

  let lifted = liftF (Identity 10) >>= \x -> pure (x * 3)
  case resume lifted of
    Left (Identity next) ->
      assert (resume next == Right 30)
    Right _ ->
      assert false

  log "wrap, suspendF, runFree, and runFreeM"
  let wrapped = wrap (Identity (pure 7))
  assertEqual { actual: runFree (\(Identity next) -> next) wrapped, expected: 7 }
  assertEqual { actual: runFree (\(Identity next) -> next) (suspendF (pure 9)), expected: 9 }
  let runMRes = runFreeM (\(Identity next) -> Identity next) (suspendF (liftF (Identity 12) >>= \x -> pure (x + 5)))
  assertEqual { actual: runMRes, expected: Identity 17 }

  log "stack-safe deep left-associated binds (50000)"
  assertEqual { actual: runFree (\(Identity next) -> next) (leftNestedPure 50000), expected: 50000 }

  log "stack-safe deep right-associated / tailRecM binds (50000)"
  assertEqual { actual: runFree (\(Identity next) -> next) (rightNestedPure 50000), expected: 50000 }

  log "stack-safe deep lifted binds with foldFree (20000)"
  let Tuple liftedRes liftedCount = runState (foldFree (\(StepF d next) -> modify_ (_ + d) $> next) (leftNestedLifts 20000)) 0
  assertEqual { actual: liftedRes, expected: 20000 }
  assertEqual { actual: liftedCount, expected: 20000 }

  log "substFree and hoistFree"
  let
    stepToArith :: StepF ~> Free ArithF
    stepToArith (StepF d next) = do
      addOp d
      cur <- getOp
      addOp cur
      pure next

    program :: Free StepF Unit
    program = do
      stepOp 3
      stepOp 4
      stepOp 5

    substituted :: Free ArithF Unit
    substituted = substFree stepToArith program

    finalTotal :: Int
    finalTotal = execState (foldFree interpArith (substFree (\(StepF d next) -> addOp d *> addOp (d * 2) $> next) program)) 0

  -- 0 -> +3=3 -> +3=6 -> +4=10 -> +10=20 -> +5=25 -> +25=50
  assertEqual { actual: execState (foldFree interpArith substituted) 0, expected: 50 }
  assertEqual { actual: finalTotal, expected: 36 }

  let
    hoisted :: Free Identity Int
    hoisted = hoistFree (\(StepF _ a) -> Identity a) (stepOp 1 *> stepOp 2 *> pure 99)
  assertEqual { actual: runFree (\(Identity next) -> next) hoisted, expected: 99 }

  log "Eq, Ord, Foldable, Traversable, Semigroup, Monoid instances"
  let f1 = liftF (Identity 1) >>= \x -> pure (x + 1)
  let f2 = liftF (Identity 1) >>= \x -> pure (x + 1)
  let f3 = liftF (Identity 2) >>= \x -> pure (x + 1)
  assertEqual { actual: f1 == f2, expected: true }
  assertEqual { actual: f1 == f3, expected: false }
  assertEqual { actual: compare f1 f3, expected: LT }
  assertEqual { actual: sum (liftF (Identity 10) >>= \x -> pure (x + 5)), expected: 15 }
  assertEqual { actual: foldl (+) 0 (pure 7 :: Free Identity Int), expected: 7 }
  assert (traverse (\x -> Just (x * 2)) (pure 21 :: Free Identity Int) == Just (pure 42))
  assertEqual { actual: runFree (\(Identity next) -> next) ((pure "go" <> pure "purs") :: Free Identity String), expected: "gopurs" }
  assertEqual { actual: runFree (\(Identity next) -> next) (mempty :: Free Identity String), expected: "" }

  log "Trampoline stack safety (50000)"
  assertEqual { actual: runTrampoline (trampolineSum 50000), expected: 50000 }
