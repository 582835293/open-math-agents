import OMAReductions.R_mo_234468_R1
import Mathlib

/-!
# Proof of mo-234468.R1.H1

`divisorPolynomial 2 = X + X^2 = X * (X + 1)` is divisible by `X + 1`, while
`divisorPolynomial 1 = X` is not (evaluating at `-1` gives `-1 ≠ 0`).
-/

namespace OMA.Proof_mo_234468_R1_H1

open OMA.S_mo_234468 Polynomial

private lemma divPoly_one : divisorPolynomial 1 = (X : ℚ[X]) := by
  unfold divisorPolynomial
  have h : (1 : ℕ).divisors = {1} := by decide
  rw [h, Finset.sum_singleton, pow_one]

private lemma divPoly_two : divisorPolynomial 2 = (X : ℚ[X]) + X ^ 2 := by
  unfold divisorPolynomial
  have h : (2 : ℕ).divisors = {1, 2} := by decide
  rw [h, Finset.sum_pair (by decide), pow_one]

theorem main_proof : OMA.R_mo_234468_R1.H1 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [pow_zero, pow_one, divPoly_two]
    refine ⟨X, ?_⟩
    ring
  · intro n hn
    rcases hn with ⟨hpos, hdvd⟩
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    rw [pow_zero, pow_one, divPoly_one] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hev := congr_arg (Polynomial.eval (-1 : ℚ)) hq
    simp at hev

end OMA.Proof_mo_234468_R1_H1

theorem OMA.solution : OMA.R_mo_234468_R1.H1 :=
  OMA.Proof_mo_234468_R1_H1.main_proof
