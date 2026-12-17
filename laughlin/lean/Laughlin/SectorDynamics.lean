import Laughlin.ParallelChart

/-! # From the fixed-sector polynomial test to the dynamical inverse bound -/
noncomputable section
namespace Laughlin.Microscopic
open Real Chart Transport Filter MeasureTheory Sphere Dynamics Spin Braid Set
open scoped Topology RealInnerProductSpace
variable {n : ℕ} {s K R T t ε ℓ : ℝ} {p v : ℝ → Config 2}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {r : Angle ν}
  {B : Axes μ d r} {C : Affine μ d} {z : Config 2}
open Split
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : Dynamics.Motion E} {S : Section A.V A.J n 2}

omit [FiniteDimensional ℝ E] in
theorem orthogonal (A : Dynamics.Motion E) (t) : ⟪A.w t,A.J (A.w t)⟫ = 0 := by
  have h := Chart.Motion_skew A (A.w t) (A.w t)
  rw [real_inner_comm (A.w t) (A.J (A.w t))] at h
  linarith

def proj (A : Dynamics.Motion E) (t : ℝ) (u : E) :=
  ⟪A.w t,u⟫ • A.w t + ⟪A.J (A.w t),u⟫ • A.J (A.w t)

omit [FiniteDimensional ℝ E] in
theorem radial (A : Dynamics.Motion E) (t) (x y : ℝ) :
    ⟪A.w t,x • A.w t + y • A.J (A.w t)⟫ = x ∧
    ⟪A.J (A.w t),x • A.w t + y • A.J (A.w t)⟫ = y := by
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,orthogonal,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (A.w t) (A.J (A.w t)),
    orthogonal,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,A.iso,A.unit]
  simp

theorem aligned (h : vanishes S z t) (hz : Function.Injective z)
    (h₀ : A.w 0 ∈ A.V) : S.framePoint z = proj A t (S.framePoint z) := by
  let u := ‖S.vector z‖⁻¹ • S.f z
  have hr : ∀ x, S.read x u = ((‖S.vector z‖⁻¹:ℝ):ℂ)*wave z x := by
    intro x
    rw [show u = _ from rfl,map_smul,S.section_eq,Complex.real_smul]
  obtain ⟨a,b,he⟩ := on_axis h hz h₀ hr
  change (u:E) = proj A t (u:E)
  rw [he,proj,(radial A t a b).1,(radial A t a b).2]

variable {F : Submodule ℝ E}
theorem off_line (h : vanishes S z t) (hz : Function.Injective z)
    (h₀ : A.w 0 ∈ A.V) (number : ∀ u ∈ A.V, F.starProjection u ∈ A.V)
    (ker : ∀ u ∈ F, ⟪u,A.H t u⟫ = 0) {x : E} (hx : x ∈ A.V) :
    F.starProjection (x - proj A t x) = 0 := by
  let y := x - proj A t x
  have hw := in_sector h₀ t
  have hy : y ∈ A.V := A.V.sub_mem hx (A.V.add_mem (A.V.smul_mem _ hw)
    (A.V.smul_mem _ (S.stable ⟨_,hw⟩)))
  obtain ⟨a,b,he⟩ := on_parallel h hz h₀ (number y hy) (ker _ (F.starProjection_apply_mem _))
  have hw' : ⟪A.w t,y⟫ = 0 := by rw [show y = _ from rfl,inner_sub_right,proj,(radial ..).1,sub_self]
  have hi : ⟪A.J (A.w t),y⟫ = 0 := by
    rw [show y = _ from rfl,inner_sub_right,proj,(radial ..).2,sub_self]
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  change ⟪F.starProjection y,F.starProjection y⟫ = _
  rw [← F.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr
    (F.starProjection_apply_mem _),he,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,hw',hi]
  ring

end Laughlin.Microscopic
