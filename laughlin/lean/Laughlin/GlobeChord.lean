import Laughlin.GlobeAction

/-! # The determinant is the spherical half-chord -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}
variable (A C : Turn) (a x y : Point)

def chord := ‖cross x.val y.val‖

theorem component (i : Bool) : Measurable (fun x : Point ↦ x.val i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

theorem chord_meas : Measurable (Function.uncurry chord) := by
  change Measurable (fun p : Point × Point ↦ ‖cross p.1.val p.2.val‖)
  have h₁ (i : Bool) : Measurable (fun p : Point × Point ↦ p.1.val i) := (component i).comp measurable_fst
  have h₂ (i : Bool) : Measurable (fun p : Point × Point ↦ p.2.val i) := (component i).comp measurable_snd
  exact (((h₁ false).mul (h₂ true)).sub ((h₁ true).mul (h₂ false))).norm

theorem chord_sym : chord x y = chord y x := by
  rw [chord,chord,← norm_neg]
  congr 1
  unfold cross
  ring

theorem chord_self : chord x x = 0 := by simp [chord,cross,mul_comm]

theorem unique (h : chord x y = 0) : x = y := by
  obtain ⟨c,hc,he⟩ := proportional x.val y.val x.property.1 y.property.1 (norm_eq_zero.mp h)
  calc
    x = pt x.val := (pt_of_point x).symm
    _ = pt y.val := (congrArg pt he).trans (pt_scalar y.property.1 hc)
    _ = y := pt_of_point y

theorem total : ‖br x.val y.val‖^2 + chord x y ^ 2 = 1 := by
  have he : br y.val x.val = conj (br x.val y.val) := by
    simp [Transport.Orbital.inner,mul_comm]
  have hd := gram_det x.val y.val
  rw [x.property.1,y.property.1,he,Complex.mul_conj,Complex.mul_conj,
    ← Complex.sq_norm,← Complex.sq_norm,one_mul] at hd
  apply Complex.ofReal_injective
  rw [chord,Complex.ofReal_add,hd,Complex.ofReal_one,add_sub_cancel]

theorem br_le : ‖br x.val y.val‖ ≤ 1 := by
  nlinarith only [total x y,sq_nonneg (chord x y)]

theorem chord_le : chord x y ≤ 1 := by
  nlinarith only [total x y,sq_nonneg ‖br x.val y.val‖]

theorem triangle : chord x y ≤ chord x a + chord a y := by
  have he : cross x.val y.val = br a.val x.val * cross a.val y.val -
      cross a.val x.val * br a.val y.val := by
    have h := a.property.1
    unfold cross Transport.Orbital.inner at *
    linear_combination -(x.val false * y.val true - x.val true * y.val false) * h
  rw [chord_sym x a,chord,he,add_comm]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (br_le a x))
    (mul_le_of_le_one_right (norm_nonneg _) (br_le a y))

end Laughlin.Occupied.Globe
