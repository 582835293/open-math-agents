import OMAReductions.R_mo_132182_R1

/-!
# Proof of mo-132182.R1.H1

Every point `(x, y, z) ∈ ℝ³` lies within Euclidean distance `1` of the FCC lattice
`D₃ = {(u, v, w) ∈ ℤ³ | Even (u + v + w)}`, parametrized by
`(u, v, w) = (-i + j, -i - j + k, -k)`.
-/

namespace OMA.Proof_mo_132182_R1_H1

open OMA.S_mo_132182

private lemma exists_ijk_of_even (u v w : ℤ) (he : Even (u + v + w)) :
    ∃ i j k : ℤ, -i + j = u ∧ -i - j + k = v ∧ -k = w := by
  rcases he with ⟨m, hm⟩
  refine ⟨-m, u - m, -w, ?_, ?_, ?_⟩ <;> omega

private lemma round_close (x : ℝ) :
    ∃ (a : ℤ) (s : ℤ), (s = 1 ∨ s = -1) ∧
      0 ≤ (s : ℝ) * (x - (a : ℝ)) ∧ (s : ℝ) * (x - (a : ℝ)) ≤ 1 / 2 := by
  let a : ℤ := round x
  have hhalf : |x - (a : ℝ)| ≤ 1 / 2 := abs_sub_round x
  by_cases h : 0 ≤ x - (a : ℝ)
  · refine ⟨a, 1, Or.inl rfl, by simpa using h, ?_⟩
    rw [abs_of_nonneg h] at hhalf
    simpa using hhalf
  · push Not at h
    refine ⟨a, -1, Or.inr rfl, by norm_num; linarith, ?_⟩
    rw [abs_of_neg h] at hhalf; norm_num
    linarith

private lemma step_bound {dx dy dz : ℝ}
    (hx0 : 0 ≤ dx) (hx : dx ≤ 1 / 2)
    (hy0 : 0 ≤ dy) (hy : dy ≤ dx)
    (hz0 : 0 ≤ dz) (hz : dz ≤ dx) :
    (1 - dx) ^ 2 + dy ^ 2 + dz ^ 2 ≤ 1 := by
  nlinarith

theorem main_proof : OMA.R_mo_132182_R1.H1 := by
  refine ⟨by norm_num, fun x y z => ?_⟩
  rcases round_close x with ⟨a, sx, hsx, hdx0, hdx⟩
  rcases round_close y with ⟨b, sy, hsy, hdy0, hdy⟩
  rcases round_close z with ⟨c, sz, hsz, hdz0, hdz⟩
  set dx : ℝ := (sx : ℝ) * (x - (a : ℝ))
  set dy : ℝ := (sy : ℝ) * (y - (b : ℝ))
  set dz : ℝ := (sz : ℝ) * (z - (c : ℝ))
  have hsx2 : (sx : ℝ) ^ 2 = 1 := by rcases hsx with rfl | rfl <;> norm_num
  have hsy2 : (sy : ℝ) ^ 2 = 1 := by rcases hsy with rfl | rfl <;> norm_num
  have hsz2 : (sz : ℝ) ^ 2 = 1 := by rcases hsz with rfl | rfl <;> norm_num
  have hsqx : (x - (a : ℝ)) ^ 2 = dx ^ 2 := by
    have : dx ^ 2 = (sx : ℝ) ^ 2 * (x - (a : ℝ)) ^ 2 := by dsimp [dx]; ring
    rw [this, hsx2, one_mul]
  have hsqy : (y - (b : ℝ)) ^ 2 = dy ^ 2 := by
    have : dy ^ 2 = (sy : ℝ) ^ 2 * (y - (b : ℝ)) ^ 2 := by dsimp [dy]; ring
    rw [this, hsy2, one_mul]
  have hsqz : (z - (c : ℝ)) ^ 2 = dz ^ 2 := by
    have : dz ^ 2 = (sz : ℝ) ^ 2 * (z - (c : ℝ)) ^ 2 := by dsimp [dz]; ring
    rw [this, hsz2, one_mul]
  have hsqx_shift : (x - ((a + sx : ℤ) : ℝ)) ^ 2 = (1 - dx) ^ 2 := by
    push_cast
    have : (1 - dx) ^ 2 = (sx : ℝ) ^ 2 * (x - ((a : ℝ) + (sx : ℝ))) ^ 2 := by
      dsimp [dx]
      rcases hsx with rfl | rfl <;> ring
    rw [this, hsx2, one_mul]
  have hsqy_shift : (y - ((b + sy : ℤ) : ℝ)) ^ 2 = (1 - dy) ^ 2 := by
    push_cast
    have : (1 - dy) ^ 2 = (sy : ℝ) ^ 2 * (y - ((b : ℝ) + (sy : ℝ))) ^ 2 := by
      dsimp [dy]
      rcases hsy with rfl | rfl <;> ring
    rw [this, hsy2, one_mul]
  have hsqz_shift : (z - ((c + sz : ℤ) : ℝ)) ^ 2 = (1 - dz) ^ 2 := by
    push_cast
    have : (1 - dz) ^ 2 = (sz : ℝ) ^ 2 * (z - ((c : ℝ) + (sz : ℝ))) ^ 2 := by
      dsimp [dz]
      rcases hsz with rfl | rfl <;> ring
    rw [this, hsz2, one_mul]
  by_cases he : Even (a + b + c)
  · rcases exists_ijk_of_even a b c he with ⟨i, j, k, hi, hj, hk⟩
    refine ⟨i, j, k, ?_⟩
    unfold sqDist
    rw [hi, hj, hk, hsqx, hsqy, hsqz]
    nlinarith
  · have hodd : Odd (a + b + c) := Int.not_even_iff_odd.mp he
    have he_x : Even ((a + sx) + b + c) := by
      rcases hodd with ⟨m, hm⟩
      rcases hsx with rfl | rfl
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    have he_y : Even (a + (b + sy) + c) := by
      rcases hodd with ⟨m, hm⟩
      rcases hsy with rfl | rfl
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    have he_z : Even (a + b + (c + sz)) := by
      rcases hodd with ⟨m, hm⟩
      rcases hsz with rfl | rfl
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    by_cases hxy : dy ≤ dx
    · by_cases hxz : dz ≤ dx
      · rcases exists_ijk_of_even (a + sx) b c he_x with ⟨i, j, k, hi, hj, hk⟩
        refine ⟨i, j, k, ?_⟩
        unfold sqDist
        rw [hi, hj, hk, hsqx_shift, hsqy, hsqz]
        have := step_bound hdx0 hdx hdy0 hxy hdz0 hxz
        linarith
      · push Not at hxz
        rcases exists_ijk_of_even a b (c + sz) he_z with ⟨i, j, k, hi, hj, hk⟩
        refine ⟨i, j, k, ?_⟩
        unfold sqDist
        rw [hi, hj, hk, hsqx, hsqy, hsqz_shift]
        have := step_bound hdz0 hdz hdx0 (le_of_lt hxz) hdy0 (le_trans hxy (le_of_lt hxz))
        linarith
    · push Not at hxy
      by_cases hyz : dz ≤ dy
      · rcases exists_ijk_of_even a (b + sy) c he_y with ⟨i, j, k, hi, hj, hk⟩
        refine ⟨i, j, k, ?_⟩
        unfold sqDist
        rw [hi, hj, hk, hsqx, hsqy_shift, hsqz]
        have := step_bound hdy0 hdy hdx0 (le_of_lt hxy) hdz0 hyz
        linarith
      · push Not at hyz
        rcases exists_ijk_of_even a b (c + sz) he_z with ⟨i, j, k, hi, hj, hk⟩
        refine ⟨i, j, k, ?_⟩
        unfold sqDist
        rw [hi, hj, hk, hsqx, hsqy, hsqz_shift]
        have := step_bound hdz0 hdz hdx0 (le_of_lt (lt_trans hxy hyz)) hdy0 (le_of_lt hyz)
        linarith

end OMA.Proof_mo_132182_R1_H1

theorem OMA.solution : OMA.R_mo_132182_R1.H1 :=
  OMA.Proof_mo_132182_R1_H1.main_proof
