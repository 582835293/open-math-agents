import OMAReductions.R_mo_100816_R1

/-!
# Proof of mo-100816.R1.H1

If for every natural number `k` eventually `k ^ n ≤ |A n|`, then `k ^ n = o(|A n|)` as `n → ∞`,
since `k ^ n = o((k + 1) ^ n)` and `(k + 1) ^ n ≤ |A n|` eventually.
-/

namespace OMA.Proof_mo_100816_R1_H1

open OMA.S_mo_100816 Filter Asymptotics

theorem main_proof : OMA.R_mo_100816_R1.H1 := by
  intro h k
  rcases h (k + 1) with ⟨M, hM⟩
  have hO : (fun n : ℕ => ((k + 1 : ℕ) : ℝ) ^ n) =O[atTop] (fun n : ℕ => ((A n).ncard : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hM n hn
  have ho : (fun n : ℕ => (k : ℝ) ^ n) =o[atTop] (fun n : ℕ => ((k + 1 : ℕ) : ℝ) ^ n) := by
    rw [isLittleO_iff_tendsto']
    · have hratio : (fun n : ℕ => (k : ℝ) ^ n / ((k + 1 : ℕ) : ℝ) ^ n) =
          (fun n : ℕ => ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n) := by
        ext n
        rw [div_pow]
      rw [hratio]
      apply tendsto_pow_atTop_nhds_zero_of_lt_one
      · positivity
      · rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_succ_self k
    · filter_upwards with n h0
      exfalso
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ n := by positivity
      linarith
  exact ho.trans_isBigO hO

end OMA.Proof_mo_100816_R1_H1

theorem OMA.solution : OMA.R_mo_100816_R1.H1 :=
  OMA.Proof_mo_100816_R1_H1.main_proof
