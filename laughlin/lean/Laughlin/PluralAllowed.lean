import Laughlin.PluralFactor

/-! # All prescribed vanishing conditions from a single affine polynomial -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart Polynomial
variable {p : Config m} {P : ℂ[X]}

theorem product_allowed (hm : m ≤ q) (hp : P.natDegree ≤ q) (hd : holes p ∣ P)
    (he : ∀ z, P.eval z = form u (site z)) : Allowed (sites p) u := by
  obtain ⟨R,rfl⟩ := hd
  have hR : R.natDegree ≤ q-m := by
    by_cases hr : R = 0
    · simp [hr]
    have hh : holes p ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
    have hw : (holes p).natDegree = m := by
      rw [holes,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
      simp
    rw [natDegree_mul hh hr,hw] at hp
    omega
  refine ⟨vector (q-m) 1 R,across (continuous_form _)
    ((continuous_factors _).mul (continuous_form _)) ?_⟩
  intro r hr
  rw [← site_eq hr,scale_arg,factors_scale,affine_product,scale_arg,chart_form hR,← he,eval_mul]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hm,pow_add]
  ring

theorem rescale (A : Fin m → Pair) (t : Fin m → ℂ) (ht : ∀ i, t i ≠ 0) :
    Allowed (fun i ↦ t i • A i) u ↔ Allowed A u := by
  let c := ∏ i, t i
  have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ ht i
  have he (r) : factors (fun i ↦ t i • A i) r = c * factors A r := by
    rw [factors,factors,show c = ∏ i, t i from rfl,← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [cross,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨conj c • w,fun r ↦ ?_⟩
    rw [hw,he,scale_form]
    ring
  rintro ⟨w,hw⟩
  refine ⟨conj c⁻¹ • w,fun r ↦ ?_⟩
  rw [hw,he,scale_form]
  field_simp

end Laughlin.Occupied.Cut
