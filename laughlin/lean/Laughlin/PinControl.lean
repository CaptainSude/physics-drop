import Laughlin.DoubleLift

/-! # From the jet gap to control along the entire segment -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}
variable {q i j k : ℕ} {c : ℕ → Op E} {u : ℝ}
variable {B : Op E} {v : ℝ}

def motionCost (L R : ℝ) := 4*L*exp (reach R)

structure Stability (B : Op E) (M : Op E) (q : ℕ) (t : ℝ) (c : ℕ → Op E) (L : ℝ) : Prop where
  flux : 1 ≤ q
  magnetic : q*t ≤ 1
  nn : 0 ≤ t
  pos : 1 ≤ L
  bound : Gap B q t c L
  orbit : Orbit M q c
  rotate : B * M = M * B

namespace Stability
variable (D : Stability B M q t c L)
include D

theorem slide (hs : s ∈ Set.Icc (0:ℝ) R) (hu : u ∈ Set.Icc (0:ℝ) s)
    (hx : x ∈ kernel B q t c s) :
    defect (kernel B q t c u) x ≤ motionCost L R*(s-u)*‖x‖ := by
  obtain ⟨hb,h₀,h₁⟩ := membership.mp hx
  have hp := zero_le_one.trans D.pos
  apply (D.bound.on_zero D.flux hp hb u).trans
  have hv {i : ℕ} := D.orbit.slide (x:=x) (s:=s) (R:=R) (u:=u) (i:=i) D.flux D.nn D.magnetic
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (hv (by decide : 0 ≤ 1) hs hu h₀) (hv le_rfl hs hu h₁)) hp).trans
  unfold motionCost
  linarith only [show 0 ≤ L*(s-u)*exp (reach R)*‖x‖ by have := sub_nonneg.mpr hu.2; positivity]

theorem turn (hs : s ∈ Set.Icc (0:ℝ) R) (hx : x ∈ kernel B q t c s) :
    defect (kernel B q t c s) (M x) ≤ motionCost L R*‖x‖ := by
  obtain ⟨hb,h₀,h₁⟩ := membership.mp hx
  have he : B (M x) = 0 := by
    rw [← ContinuousLinearMap.mul_apply,D.rotate,ContinuousLinearMap.mul_apply,hb,map_zero]
  have hp := zero_le_one.trans D.pos
  apply (D.bound.on_zero D.flux hp he s).trans
  have hv {i : ℕ} := D.orbit.turn (x:=x) (s:=s) (R:=R) (i:=i) D.flux D.nn D.magnetic
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (hv (by decide : 0 ≤ 1) hs h₀) (hv le_rfl hs h₁)) hp).trans_eq
  unfold motionCost; ring

end Stability
end Laughlin.Split
