import Laughlin.GlobePoint

/-! # Borel unitary actions on projective spinors -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}
variable (A C : Turn) (a x y : Point)

def act := pt (A.f x.val)

theorem preserve_unit (hr : br r r = 1) : br (A.f r) (A.f r) = 1 :=
  (A.metric ..).trans hr

theorem act_val : (act A x).val = phase (A.f x.val) • A.f x.val := pt_val (preserve_unit A x.property.1)

theorem act_pt (hr : br r r = 1) : act A (pt r) = pt (A.f r) := by
  rw [act,pt_val hr,map_smul,pt_scalar (preserve_unit A hr) (phase_unit hr)]

theorem forward (r : Pair) : A.f (A.back.f r) = r := by
  obtain ⟨s,rfl⟩ := A.onto r
  rw [A.back_apply]

theorem act_back : act A.back (act A x) = x := by
  change act A.back (pt (A.f x.val)) = x
  rw [act_pt A.back (preserve_unit A x.property.1),back_apply,pt_of_point]

theorem act_forward : act A (act A.back x) = x := by
  change act A (pt (A.back.f x.val)) = x
  rw [act_pt A (preserve_unit A.back x.property.1),forward,pt_of_point]

theorem measurable_act : Measurable (act A) :=
  measurable_pt.comp (A.f.toContinuousLinearMap.measurable.comp measurable_subtype_coe)

def action : Point ≃ᵐ Point where
  toFun := act A
  invFun := act A.back
  left_inv := act_back A
  right_inv := act_forward A
  measurable_toFun := measurable_act A
  measurable_invFun := measurable_act A.back

theorem action_apply : action A x = act A x := rfl

end Laughlin.Occupied.Globe
