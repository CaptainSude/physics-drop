import Laughlin.MagneticTracks

/-!
# Fixing the line without choosing a phase for the ground vector

A null vector must obey the cubic pair and point constraints in the
fixed particle sector. These implications suffice. We derive the
coordinates of every null vector in the parallel frame.
-/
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

def vanishes (S : Section A.V A.J n 2) (z : Config 2) (t : ℝ) :=
  ∀ u : A.V, ⟪(u:E),A.H t u⟫ = 0 → Chart.Ordinary z (fun x ↦ S.read x u)

theorem in_sector (h : A.w 0 ∈ A.V) (t) : A.w t ∈ A.V := by
  let f := fun u ↦ A.w u - A.V.starProjection (A.w u)
  have hd u : HasDerivAt f 0 u := by
    have he := (A.d₃ u).sub (A.V.starProjection.hasFDerivAt.comp_hasDerivAt u (A.d₃ u))
    rw [Submodule.starProjection_eq_self_iff.mpr (A.mem u).1,sub_self] at he
    exact he
  have he : f t = f 0 := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ (hd u).deriv) (mem_univ _) (mem_univ _)
  unfold f at he
  rw [Submodule.starProjection_eq_self_iff.mpr h,sub_self,sub_eq_zero] at he
  exact Submodule.starProjection_eq_self_iff.mp he.symm

section
variable (h : vanishes S z t) (hz : Function.Injective z) (h₀ : A.w 0 ∈ A.V)
include h hz

omit [FiniteDimensional ℝ E] in
theorem null_polynomial (u : A.V) (hu : ⟪(u:E),A.H t u⟫ = 0) :
    ∃ c : ℂ, ∀ x, S.read x u = c * wave z x :=
  (Chart.point_line hz (h u hu).1 (h u hu).2).exists

include h₀

theorem on_axis {u : A.V} {a : ℂ} (hu : ∀ x, S.read x u = a * wave z x) :
    ∃ b c : ℝ, (u:E) = b • A.w t + c • A.J (A.w t) := by
  let w : A.V := ⟨A.w t,in_sector h₀ _⟩
  obtain ⟨d,hd⟩ := null_polynomial h hz w (by unfold w; simp [A.ground])
  have hn : d ≠ 0 := by
    intro he
    have hw : w = 0 := S.faithful w 0 (fun x ↦ by rw [hd,he,zero_mul,map_zero])
    have ha : A.w t = 0 := congrArg Subtype.val hw
    have hf := A.unit t
    rw [ha,norm_zero] at hf
    exact zero_ne_one hf
  let iw : A.V := ⟨A.J w,S.stable w⟩
  refine ⟨(a/d).re,(a/d).im,congrArg Subtype.val (S.faithful u
    ((a/d).re • w + (a/d).im • iw) (fun x ↦ ?_))⟩
  rw [hu,map_add,map_smul,map_smul,show S.read x iw = _ from S.imaginary x w,hd,
    Complex.real_smul,Complex.real_smul,← mul_assoc _ Complex.I,← add_mul,Complex.re_add_im,
    ← mul_assoc,div_mul_cancel₀ _ hn]

theorem on_parallel {u : E} (hu : u ∈ A.V) (hE : ⟪u,A.H t u⟫ = 0) :
    ∃ b c : ℝ, u = b • A.w t + c • A.J (A.w t) := by
  obtain ⟨a,h₁⟩ := null_polynomial h hz ⟨u,hu⟩ hE
  exact on_axis h hz h₀ h₁

end
end Laughlin.Microscopic
