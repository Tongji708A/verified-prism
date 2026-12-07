/-!
Three-role PoW hash sortition from Prism (Bagaria et al., CCS 2019).

A hash `h` falls into at most one role window: transaction blocks occupy
`[0, T_tx)`, proposer blocks occupy `[T_tx, T_tx + T_prop)`, and voter chain `i`
occupies `[T_tx + T_prop + i * T_vote, T_tx + T_prop + (i + 1) * T_vote)`.
-/

namespace VerifiedPrism.ThreeRoleBlockSortition

/-- Transaction-block window: hashes strictly below `T_tx`. -/
def isTxBlock (T_tx h : Nat) : Prop :=
  h < T_tx

/-- Proposer-block window: hashes in `[T_tx, T_tx + T_prop)`. -/
def isPropBlock (T_tx T_prop h : Nat) : Prop :=
  T_tx ≤ h ∧ h < T_tx + T_prop

/-- Voter-chain `i` window: hashes in
`[T_tx + T_prop + i * T_vote, T_tx + T_prop + (i + 1) * T_vote)`. -/
def isVoterBlock (T_tx T_prop T_vote i h : Nat) : Prop :=
  T_tx + T_prop + i * T_vote ≤ h ∧ h < T_tx + T_prop + (i + 1) * T_vote

/-- A hash cannot be both a transaction block and a proposer block. -/
theorem tx_and_proposer_disjoint (T_tx T_prop h : Nat) :
    ¬ (isTxBlock T_tx h ∧ isPropBlock T_tx T_prop h) := by
  unfold isTxBlock isPropBlock
  omega

/-- A hash cannot be both a transaction block and a voter-chain block. -/
theorem tx_and_voter_disjoint (T_tx T_prop T_vote i h : Nat) :
    ¬ (isTxBlock T_tx h ∧ isVoterBlock T_tx T_prop T_vote i h) := by
  unfold isTxBlock isVoterBlock
  omega

/-- A hash cannot be both a proposer block and a voter-chain block. -/
theorem proposer_and_voter_disjoint (T_tx T_prop T_vote i h : Nat) :
    ¬ (isPropBlock T_tx T_prop h ∧ isVoterBlock T_tx T_prop T_vote i h) := by
  unfold isPropBlock isVoterBlock
  omega

/-- Distinct voter chains have disjoint hash windows. -/
theorem distinct_voter_chains_disjoint (T_tx T_prop T_vote i j h : Nat) (hij : i < j) :
    ¬ (isVoterBlock T_tx T_prop T_vote i h ∧ isVoterBlock T_tx T_prop T_vote j h) := by
  intro hboth
  unfold isVoterBlock at hboth
  have hij1 : i + 1 ≤ j := Nat.succ_le_of_lt hij
  have hmul : (i + 1) * T_vote ≤ j * T_vote := Nat.mul_le_mul_right T_vote hij1
  omega

/-- Hashes at or above every role threshold mine neither a transaction nor a proposer block. -/
theorem above_all_thresholds_mines_nothing (T_tx T_prop T_vote m h : Nat)
    (hge : T_tx + T_prop + m * T_vote ≤ h) :
    ¬ isTxBlock T_tx h ∧ ¬ isPropBlock T_tx T_prop h := by
  unfold isTxBlock isPropBlock
  omega

end VerifiedPrism.ThreeRoleBlockSortition
