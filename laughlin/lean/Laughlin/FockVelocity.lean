import Laughlin.FockSmooth

/-! # Differentiating the field along any horizontal line -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Chart
variable {C : Affine μ d} {u v : Pair} {g : Columns B a C} {L : Encoding T q}
  {s p' : ℂ} {w₀ w₁ : E}
namespace Encoding
variable (L : Encoding T q) (g : Columns B a C)

omit [FiniteDimensional ℝ E] in
theorem speed (z : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ L.col g (z+r)) (L.slope g (z+t)) t := by
  let u := change g.u g.v (z+t)
  have hq : 0 < q := by have := L.degree; omega
  have he : HasDerivAt (fun r : ℝ ↦ ((r-t:ℝ):ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).sub_const t).ofReal_comp
  have hh := Column.row_deriv (adapted L.c u g.v) hq he (by simp)
  have hr (r : ℝ) : change u g.v ((r-t:ℝ):ℂ) = change g.u g.v (z+r) := by
    funext b
    simp only [change,u,Complex.ofReal_sub]
    ring
  have hd : √q • adapted L.c u g.v 1 1 = L.slope g (z+t) := by
    rw [adapted,ContinuousLinearMap.comp_apply,← map_smul,component_apply,
      Nat.choose_one_right,one_smul,smul_inv_smul₀ (by positivity)]
    rfl
  simp_rw [hd,row,hr] at hh
  exact hh

omit [FiniteDimensional ℝ E] in
theorem accel (z : ℂ) :
    ∃ W : Op E, HasDerivAt (fun t : ℝ ↦ L.slope g (z+t)) W 0 := by
  have h : DifferentiableAt ℝ (fun t : ℝ ↦ z+(t:ℂ)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_add z).differentiableAt
  exact ⟨_,(((L.slope_smooth g).differentiable le_rfl).differentiableAt.comp _ h).hasDerivAt⟩

end Encoding
end Laughlin.Transport.Orbital
