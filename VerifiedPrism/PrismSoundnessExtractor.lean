import Mathlib.Data.Int.Basic

/-!
Prism (Bagaria et al., CCS 2019) sanitizes the ledger so a transaction
referenced by two concurrent transaction blocks is applied once.

Without that check, sequential replay of the same valid payment overdrafts
the account. A seen-flag makes the second application a no-op, and an
overdraft attempt is skipped so a nonnegative balance stays nonnegative.
-/

namespace VerifiedPrism.PrismSoundnessExtractor

/-- Replay a payment every time it appears. Two inclusions debit twice. -/
theorem unsanitized_duplicate_tx_reference_causes_overdraft :
    let bal : Int := 10
    let pay : Int := 8
    pay ≤ bal ∧ (bal - pay) - pay = -6 ∧ (bal - pay) - pay < 0 := by
  decide

/-- Apply `pay` at most once. `seen = true` leaves the balance unchanged. -/
def applyOnce (seen : Bool) (bal pay : Int) : Bool × Int :=
  if seen then (true, bal) else (true, bal - pay)

/-- The second duplicate transaction block does not debit again. -/
theorem sanitized_nonce_execution_idempotent (bal pay : Int) :
    let s1 := applyOnce false bal pay
    let s2 := applyOnce s1.1 s1.2 pay
    s2.2 = bal - pay := by
  simp [applyOnce]

/-- A payment that fits in the balance cannot drive it negative. -/
theorem sanitized_valid_tx_preserves_nonneg_balance (bal pay : Int) (h : pay ≤ bal) :
    0 ≤ (applyOnce false bal pay).2 := by
  unfold applyOnce
  simp
  omega

/-- Skip a payment that would overdraft; otherwise debit. -/
def sanitizeTx (bal pay : Int) : Int :=
  if pay ≤ bal then bal - pay else bal

/-- Nonnegative balance and payment stay nonnegative after sanitization. -/
theorem skipping_invalid_overdraft_leaves_balance_intact (bal pay : Int)
    (hbal : 0 ≤ bal) (hpay : 0 ≤ pay) : 0 ≤ sanitizeTx bal pay := by
  unfold sanitizeTx
  split_ifs with h
  · have hdebit : 0 ≤ bal - pay := by omega
    exact (fun (_ : 0 ≤ pay) => hdebit) hpay
  · exact (fun (_ : ¬ pay ≤ bal) => by omega) h

end VerifiedPrism.PrismSoundnessExtractor
