import Laughlin.PluralScale

/-! # A single determinant multiplier for the whole section under rotations -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart
variable {p : Config m} {w : Space (q+1)}
variable {y : Fin n → Pair} {C : Turn}

theorem wave_change (n : ℕ) {z : Config m} (hz : ∀ i, z i ≠ 0)
    (hc : ∀ i, C.f (A i) = z i • sites p i) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ r : Fin n → Pair,
      exteriorWave A r = a * exteriorWave (sites p) (C.f ∘ r) := by
  have hd : C.det ≠ 0 := norm_ne_zero_iff.mp (by rw [C.det_unit]; norm_num)
  let d (i j : Fin n) := if i < j then C.det⁻¹ ^ 3 else 1
  let g := ∏ k, z k / C.det
  have h (s : Pair) : factors A s = g * factors (sites p) (C.f s) := by
    unfold g factors
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    have ht := C.wedge (A k) s
    have he : cross (z k • sites p k) (C.f s) = z k * cross (sites p k) (C.f s) :=
      by simpa using cross_scale (z k) 1 (sites p k) (C.f s)
    rw [hc,he] at ht
    rw [div_mul_eq_mul_div,ht,mul_div_cancel_left₀ _ hd]
  refine ⟨(∏ i, ∏ j, d i j) * (∏ _i : Fin n, g),mul_ne_zero ?_ ?_,fun r ↦ ?_⟩
  · refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ ?_
    unfold d
    split
    · exact pow_ne_zero _ (inv_ne_zero hd)
    exact one_ne_zero
  · exact prod_ne_zero_iff.mpr fun _ _ ↦ prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (hz i) hd
  have h' (i j : Fin n) :
      (if i < j then cross (r i) (r j) ^ 3 else 1) = d i j *
        (if i < j then cross (C.f (r i)) (C.f (r j)) ^ 3 else 1) := by
    unfold d
    split
    · rw [C.wedge,← mul_pow,inv_mul_cancel_left₀ hd]
    exact (one_mul _).symm
  simp only [exteriorWave,Function.comp_apply,h,h',prod_mul_distrib]
  ring

end Laughlin.Occupied.Cut
