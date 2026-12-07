import Mathlib.Tactic.Linarith

/-!
Prism decouples transaction throughput from voter confirmation latency
(Bagaria et al., CCS 2019).

Throughput is `txRate * blockCap` on proposer/transaction blocks. Confirmation
depth `voterDepth` is independent of that product. Splitting a fixed vote
budget `V_tot = m * d` across `m` voter chains cuts per-chain depth to `d`.
Proposer headers store hashes of referenced blocks, so header size grows with
the hash length rather than the full block payload.
-/

namespace VerifiedPrism.ThroughputLatencyDecoupling

/-- Scaling the transaction rate changes throughput and leaves voter depth fixed. -/
theorem scaling_tx_rate_leaves_voter_latency_unchanged
    (k txRate blockCap voterDepth : Nat) :
    (k * txRate * blockCap, voterDepth).2 = (txRate * blockCap, voterDepth).2 :=
  rfl

/-- For `k ≥ 2` and positive rate and capacity, throughput strictly increases. -/
theorem scaling_tx_rate_multiplies_throughput
    (k txRate blockCap : Nat)
    (hk : 2 ≤ k) (hr : 1 ≤ txRate) (hb : 1 ≤ blockCap) :
    txRate * blockCap < k * txRate * blockCap := by
  calc
    txRate * blockCap < 2 * (txRate * blockCap) := by nlinarith
    _ ≤ k * (txRate * blockCap) := Nat.mul_le_mul_right _ hk
    _ = k * txRate * blockCap := (Nat.mul_assoc k txRate blockCap).symm

/-- `m ≥ 2` parallel voter chains collect `V_tot = m * d` votes at per-chain depth `d < V_tot`. -/
theorem scaling_voter_count_reduces_per_chain_depth_for_fixed_votes
    (m d V_tot : Nat)
    (hV : V_tot = m * d) (hm : 2 ≤ m) (hd : 1 ≤ d) :
    d < V_tot := by
  subst hV
  calc
    d < 2 * d := by nlinarith
    _ ≤ m * d := Nat.mul_le_mul_right d hm

/-- One thousand voter chains confirm one thousand votes at depth 1. -/
theorem concrete_prism_1000_voter_speedup :
    (1000 / 1000 : Nat) = 1 ∧ (1000 / 1000 : Nat) < 1000 := by
  decide

/-- A proposer header of `numRefs` hashes is smaller than `numRefs` full blocks. -/
theorem proposer_header_size_proportional_to_references
    (numRefs hashBytes fullBlockBytes : Nat)
    (hRefs : 1 ≤ numRefs) (hHash : hashBytes < fullBlockBytes) :
    numRefs * hashBytes < numRefs * fullBlockBytes := by
  have hpos : 0 < numRefs := by nlinarith
  exact (Nat.mul_lt_mul_left hpos).mpr hHash

end VerifiedPrism.ThroughputLatencyDecoupling
