import OMAReductions.R_mo_234468_R1
import Mathlib

/-!
# Proof of mo-234468.R1.H2

`divisorPolynomial 3 = X + X^3 = X * (X^2 + 1)` is divisible by `X^2 + 1`, whereas
neither `divisorPolynomial 1 = X` nor `divisorPolynomial 2 = X + X^2` is divisible by `X^2 + 1`.
-/

namespace OMA.Proof_mo_234468_R1_H2

open OMA.S_mo_234468 Polynomial

private lemma divPoly_one : divisorPolynomial 1 = (X : ℚ[X]) := by
  unfold divisorPolynomial
  have h : (1 : ℕ).divisors = {1} := by decide
  rw [h, Finset.sum_singleton, pow_one]

private lemma divPoly_two : divisorPolynomial 2 = (X : ℚ[X]) + X ^ 2 := by
  unfold divisorPolynomial
  have h : (2 : ℕ).divisors = {1, 2} := by decide
  rw [h, Finset.sum_pair (by decide), pow_one]

private lemma divPoly_three : divisorPolynomial 3 = (X : ℚ[X]) + X ^ 3 := by
  unfold divisorPolynomial
  have h : (3 : ℕ).divisors = {1, 3} := by decide
  rw [h, Finset.sum_pair (by decide), pow_one]

private lemma x2_add_1_ne_zero : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := by
  intro h0
  have := congr_arg (eval (0 : ℚ)) h0
  simp at this

private lemma not_dvd_one : ¬ ((X ^ 2 + 1 : ℚ[X]) ∣ X) := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact X_ne_zero hq
  have hdeg : (X : ℚ[X]).natDegree = (X ^ 2 + 1 : ℚ[X]).natDegree + q.natDegree := by
    calc (X : ℚ[X]).natDegree = ((X ^ 2 + 1 : ℚ[X]) * q).natDegree := congr_arg natDegree hq
      _ = (X ^ 2 + 1 : ℚ[X]).natDegree + q.natDegree := natDegree_mul x2_add_1_ne_zero hq0
  have hd1 : (X : ℚ[X]).natDegree = 1 := natDegree_X
  have hd2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  omega

private lemma not_dvd_two : ¬ ((X ^ 2 + 1 : ℚ[X]) ∣ (X + X ^ 2)) := by
  rintro ⟨q, hq⟩
  have hne : (X + X ^ 2 : ℚ[X]) ≠ 0 := by
    intro h0
    have := congr_arg (eval (1 : ℚ)) h0
    simp at this
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne hq
  have hdeg : (X + X ^ 2 : ℚ[X]).natDegree = (X ^ 2 + 1 : ℚ[X]).natDegree + q.natDegree := by
    calc (X + X ^ 2 : ℚ[X]).natDegree = ((X ^ 2 + 1 : ℚ[X]) * q).natDegree := congr_arg natDegree hq
      _ = (X ^ 2 + 1 : ℚ[X]).natDegree + q.natDegree := natDegree_mul x2_add_1_ne_zero hq0
  have hd1 : (X + X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hd2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hqdeg : q.natDegree = 0 := by omega
  have hqC := eq_C_of_natDegree_eq_zero hqdeg
  rw [hqC] at hq
  have hev0 := congr_arg (eval (0 : ℚ)) hq
  have hev1 := congr_arg (eval (1 : ℚ)) hq
  simp at hev0 hev1
  linarith

theorem main_proof : OMA.R_mo_234468_R1.H2 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [pow_one, divPoly_three]
    refine ⟨X, ?_⟩
    ring
  · intro n hn
    rcases hn with ⟨hpos, hdvd⟩
    by_contra hlt
    have hcases : n = 1 ∨ n = 2 := by omega
    rw [pow_one] at hdvd
    rcases hcases with rfl | rfl
    · rw [divPoly_one] at hdvd
      exact not_dvd_one hdvd
    · rw [divPoly_two] at hdvd
      exact not_dvd_two hdvd

end OMA.Proof_mo_234468_R1_H2

theorem OMA.solution : OMA.R_mo_234468_R1.H2 :=
  OMA.Proof_mo_234468_R1_H2.main_proof
