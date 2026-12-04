import OMAReductions.R_mo_132182_R1

/-!
# Proof of mo-132182.R1.H2

The point `(1, 0, 0)` has squared distance at least `1` from every FCC lattice point
`(-i + j, -i - j + k, -k)` because the coordinate sum `-2i` is always even while `1 + 0 + 0` is odd.
-/

namespace OMA.Proof_mo_132182_R1_H2

open OMA.S_mo_132182

theorem main_proof : OMA.R_mo_132182_R1.H2 := by
  intro r ⟨hr0, hcov⟩
  rcases hcov 1 0 0 with ⟨i, j, k, hle⟩
  unfold sqDist at hle
  set a : ℤ := 1 - (-i + j)
  set b : ℤ := -(-i - j + k)
  set c : ℤ := -(-k)
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨ha, hb, hc⟩
    omega
  have hint : (1 : ℤ) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases hne with ha | hb | hc
    · have : (1 : ℤ) ≤ a ^ 2 := by rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
      nlinarith
    · have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
      nlinarith
    · have : (1 : ℤ) ≤ c ^ 2 := by rcases lt_or_gt_of_ne hc with h | h <;> nlinarith
      nlinarith
  have hreal : (1 : ℝ) ≤ ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
  have hcast : ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ) =
      ((1 : ℝ) - ((-i + j : ℤ) : ℝ)) ^ 2 + ((0 : ℝ) - ((-i - j + k : ℤ) : ℝ)) ^ 2 +
      ((0 : ℝ) - ((-k : ℤ) : ℝ)) ^ 2 := by
    dsimp [a, b, c]
    push_cast
    ring
  rw [hcast] at hreal
  have hr2 : (1 : ℝ) ≤ r ^ 2 := le_trans hreal hle
  nlinarith

end OMA.Proof_mo_132182_R1_H2

theorem OMA.solution : OMA.R_mo_132182_R1.H2 :=
  OMA.Proof_mo_132182_R1_H2.main_proof
