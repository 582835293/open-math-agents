import OMAReductions.R_mo_207236_R1

/-!
# Proof of mo-207236.R1.H1

Elementary arithmetic-geometric mean inequality for natural numbers:
if `b ^ 2 < a * c`, then `2 * b < c + a`.
-/

namespace OMA.Proof_mo_207236_R1_H1

theorem main_proof : OMA.R_mo_207236_R1.H1 := by
  intro a b c h
  have hsq : 4 * (a * c) ≤ (c + a) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((c : ℤ) - (a : ℤ))]
  nlinarith

end OMA.Proof_mo_207236_R1_H1

theorem OMA.solution : OMA.R_mo_207236_R1.H1 :=
  OMA.Proof_mo_207236_R1_H1.main_proof
