import OMAReductions.R_mo_212361_R1

/-!
# Proof of mo-212361.R1.H1

Deduce `fewestCrossings n / n^4 → 1 / 24` from the eventual integer inequalities
`(k + 1) * |24 * fewestCrossings n - n^4| < 24 * n^4`.
-/

namespace OMA.Proof_mo_212361_R1_H1

open Filter

theorem main_proof : OMA.R_mo_212361_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hint := hN n hnN
  have hreal : ((k : ℝ) + 1) * |24 * (OMA.S_mo_212361.fewestCrossings n : ℝ) - (n : ℝ) ^ 4| <
      24 * (n : ℝ) ^ 4 := by
    have hcast : ((((k : ℤ) + 1) * |24 * ((OMA.S_mo_212361.fewestCrossings n : ℕ) : ℤ) - 1 * (n : ℤ) ^ 4| : ℤ) : ℝ) <
        ((24 * (n : ℤ) ^ 4 : ℤ) : ℝ) := by exact_mod_cast hint
    push_cast at hcast
    simpa [one_mul] using hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hden_pos : (0 : ℝ) < 24 * (n : ℝ) ^ 4 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have hdiff : (OMA.S_mo_212361.fewestCrossings n : ℝ) / (n : ℝ) ^ 4 - 1 / 24 =
      (24 * (OMA.S_mo_212361.fewestCrossings n : ℝ) - (n : ℝ) ^ 4) / (24 * (n : ℝ) ^ 4) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hlt1 : |24 * (OMA.S_mo_212361.fewestCrossings n : ℝ) - (n : ℝ) ^ 4| / (24 * (n : ℝ) ^ 4) <
      1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hden_pos hk_pos]
    linarith
  exact lt_trans hlt1 hk

end OMA.Proof_mo_212361_R1_H1

theorem OMA.solution : OMA.R_mo_212361_R1.H1 :=
  OMA.Proof_mo_212361_R1_H1.main_proof
