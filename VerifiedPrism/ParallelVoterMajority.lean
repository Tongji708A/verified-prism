import Mathlib.Tactic.Ring

/-!
Prism `m`-chain voter majority for Proposer finality (Bagaria et al., CCS 2019).

`m` voter chains each cast one vote. A proposer wins finality only with a strict
majority (`2 * votes > m`). An adversary that reverses fewer than half of an
odd number of unanimous honest chains cannot flip that majority.
-/

namespace VerifiedPrism.ParallelVoterMajority

/-- A proposer has a strict majority of the `m` voter chains. -/
def hasStrictMajority (m votes : Nat) : Prop :=
  2 * votes > m

/-- Votes left for proposer `A` after `rev` of its chains are reversed. -/
def votesAfterReversal (votes rev : Nat) : Nat :=
  votes - rev

/-- Two distinct proposers cannot both hold a strict majority of `m` chains. -/
theorem strict_majority_unique_winner (m vA vB : Nat)
    (hA : hasStrictMajority m vA) (hsum : vA + vB ≤ m) :
    ¬ hasStrictMajority m vB := by
  unfold hasStrictMajority at *
  omega

/-- Reversing at most `k` chains of a unanimous odd electorate `m = 2 * k + 1`
leaves proposer `A` with a strict majority. -/
theorem reversed_minority_cannot_flip_unanimous_honest (m k rev : Nat)
    (hm : m = 2 * k + 1) (hrev : rev ≤ k) :
    hasStrictMajority m (votesAfterReversal m rev) := by
  unfold hasStrictMajority votesAfterReversal
  omega

/-- On 1001 voter chains, reversing 500 still leaves a strict majority.
Flipping finality requires reversing 501 independent longest chains at once. -/
theorem concrete_1000_voter_chains_tolerance :
    hasStrictMajority 1001 (votesAfterReversal 1001 500) := by
  unfold hasStrictMajority votesAfterReversal
  decide

/-- If `A` leads `B` by more than `2 * rev` votes, reversing `rev` chains
from `A` onto `B` leaves `A` strictly ahead. -/
theorem plurality_margin_preserved (vA vB rev : Nat)
    (h : vA - rev > vB + rev) :
    votesAfterReversal vA rev > vB + rev := by
  unfold votesAfterReversal
  omega

/-- One chain moving from `A` to `B` decreases the integer vote gap by exactly 2. -/
theorem single_chain_reversal_shifts_diff_by_at_most_two (vA vB : ℤ) :
    ((vA - 1) - (vB + 1)) = (vA - vB) - 2 := by
  ring

end VerifiedPrism.ParallelVoterMajority
