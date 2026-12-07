# Verified Prism Deconstructed Proposer-Transaction-Voter Blockchain in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-prism/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-prism/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Prism: Deconstructing the Blockchain to Approach Physical Limits* by Vivek Bagaria, Sreeram Kannan, David Tse, Giulia Fanti, and Pramod Viswanath (ACM CCS 2019, pp. 585–602 / [arXiv:1810.08092](https://arxiv.org/abs/1810.08092)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Prism** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Non-Malleable Role Partition (`ThreeRoleBlockSortition.lean`)**: Proves that disjoint hash intervals `[0, T_tx)`, `[T_tx, T_tx + T_prop)`, and `[T_tx + T_prop + i * T_v, ...)` assign at most ONE role to any mined PoW hash `h`—preventing post-hoc block-role equivocation!
- **`m`-Voter Majority Uniqueness (`ParallelVoterMajority.lean`)**: Proves that if Proposer A receives `votesA > m / 2` and `votesA + votesB ≤ m`, then `votesB ≤ m / 2 < votesA` (`¬ (votesB > m / 2)` — unique leader per level!)!
- **Throughput-Latency Decoupling (`ThroughputLatencyDecoupling.lean`)**: Proves throughput `k * txPerBlock` grows arbitrarily with `k` while voter confirmation latency `confirmDepth` stays invariant.
- **Duplicate Transaction-Block Inclusion & Idempotent Sanitization (`PrismSoundnessExtractor.lean`)**: Exhibits a `2 * v` overdraft (`bal = 10, v = 8 → 10 - 8 - 8 = -6 < 0`) when two concurrent transaction blocks include the same signed payment and ledger replay omits deduplication, and proves solvency under idempotent set/nonce sanitization!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Disjoint hash-range sortition partitioning `[0, T_tx + T_prop + m · T_vote)` into Transaction, Proposer, and `m` Voter block roles | `tx_and_proposer_disjoint`, `tx_and_voter_disjoint`, `proposer_and_voter_disjoint`, `distinct_voter_chains_disjoint`, `above_all_thresholds_mines_nothing` | [`ThreeRoleBlockSortition.lean`](VerifiedPrism/ThreeRoleBlockSortition.lean) |
| Majority tally across `m` independent voter trees ensuring unique winning proposer at each level when `< m / 2` voter trees are reversed | `strict_majority_unique_winner`, `reversed_minority_cannot_flip_unanimous_honest`, `concrete_1000_voter_chains_tolerance`, `plurality_margin_preserved`, `single_chain_reversal_shifts_diff_by_at_most_two` | [`ParallelVoterMajority.lean`](VerifiedPrism/ParallelVoterMajority.lean) |
| Prism's architectural decoupling: scaling `txBlocksPerLevel` linearly increases throughput `txBlocksPerLevel * txCap` without altering voter-chain confirmation depth | `scaling_tx_rate_leaves_voter_latency_unchanged`, `scaling_tx_rate_multiplies_throughput`, `scaling_voter_count_reduces_per_chain_depth_for_fixed_votes`, `concrete_prism_1000_voter_speedup`, `proposer_header_size_proportional_to_references` | [`ThroughputLatencyDecoupling.lean`](VerifiedPrism/ThroughputLatencyDecoupling.lean) |
| Concurrent transaction-block duplicate-inclusion double-spend if sanitization skips first-seen UTXO deduplication, plus idempotent sanitization | `unsanitized_duplicate_tx_reference_causes_overdraft`, `sanitized_nonce_execution_idempotent`, `sanitized_valid_tx_preserves_nonneg_balance`, `skipping_invalid_overdraft_leaves_balance_intact` | [`PrismSoundnessExtractor.lean`](VerifiedPrism/PrismSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Double-Debit Overdraft From Uncoordinated Parallel Transaction Blocks Without Ledger Sanitization ([`PrismSoundnessExtractor.lean`](VerifiedPrism/PrismSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: To saturate network bandwidth, Prism miners emit high-rate Transaction Blocks concurrently without waiting for synchronization, so two honest Transaction Blocks referenced by the same Proposer Block routinely contain the **same** transaction `tx`; executing raw references sequentially debits `tx` twice!
   - **Our Solution**: We construct this duplicate-reference overdraft witness and prove that Prism's deterministic `sanitize` pass (executing `tx` on first appearance and treating subsequent appearances as no-ops) makes duplicate transaction blocks idempotent.
2. **Role-Choice Grinding If Miner Chooses Block Role After PoW ([`ThreeRoleBlockSortition.lean`](VerifiedPrism/ThreeRoleBlockSortition.lean))**:
   - **Open Problem During Verification**: Allowing miners to label a mined block as Proposer vs Voter after seeing `Hash(hdr)` enables targeted voter-chain bursts!
   - **Our Solution**: We commit all `1 + 1 + m` role Merkle roots before hashing and partition the output integer deterministically!

## Scope

This repository mechanizes disjoint PoW role sortition, `m`-tree voter majority uniqueness, throughput-latency decoupling, and idempotent ledger sanitization of Prism.

## Axiom Audit

[`VerifiedPrism/Audit/Axioms.lean`](VerifiedPrism/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPrism/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_prism,
  author       = {Xu, Hao},
  title        = {{Verified Prism}: A {Lean~4} Formalization of Disjoint Three-Role Block Sortition, $m$-Chain Parallel Voter Majority Amplification, Throughput-Latency Decoupling, and Idempotent Ledger Deduplication},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-prism}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Prism: Deconstructing the Blockchain to Approach Physical Limits* by Vivek Bagaria, Sreeram Kannan, David Tse, Giulia Fanti, and Pramod Viswanath (ACM CCS 2019, pp. 585–602 / [arXiv:1810.08092](https://arxiv.org/abs/1810.08092)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
