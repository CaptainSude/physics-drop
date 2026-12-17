import Laughlin.TensorEncoding

/-! # Phase independence and the two contraction inequalities -/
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
variable {β : Type*} [Fintype β] [Zero β] {n m : ℕ} {p : Fin m → X} {K : ℝ}
variable {T : Fields E B a k} {s : ℂ} {e : Label X}
namespace Encoding
variable (L : Encoding T q)

omit [FiniteDimensional ℝ E] in
private theorem contraction {D : Op E} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ v, ‖D v‖^2 ≤ s * ‖v‖^2) : ‖D‖^2 ≤ s := by
  rw [← Real.le_sqrt (norm_nonneg _) hs]
  apply D.opNorm_le_bound (sqrt_nonneg _)
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hs]
  exact h u

omit [FiniteDimensional ℝ E] in
theorem first : Laughlin.Spin.contraction L.b := by
  intro w
  apply contraction (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact fun u ↦ (le_add_of_nonneg_right (sq_nonneg _)).trans (L.combined w u)

omit [FiniteDimensional ℝ E] in
theorem second : Laughlin.Spin.contraction L.c := by
  intro w
  apply contraction (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact fun u ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans (L.combined w u)

theorem unit (U : Flow S) (hu : U.J = T.J) (hs : ‖s‖ = 1) (w : Block q) (v : E) :
    ‖L.c (s • w) v‖ = ‖L.c w v‖ := by
  have hh := scalar_norm U s (L.c w v)
  rw [scalar_apply,hu,hs,one_mul] at hh
  rw [L.scale]
  exact hh

theorem invariant (U : Flow S) (hu : U.J = T.J) (hs : ‖s‖ = 1) (w : Block q) :
    L.b (s • w) * L.c (s • w) = L.b w * L.c w := by
  ext v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← L.adj,← L.adj]
  have h := L.unit U hu hs w (u+v)
  rw [map_add,map_add] at h
  have he := congrArg (fun r : ℝ ↦ r^2) h
  simp only [norm_add_sq_real,L.unit U hu hs] at he
  linarith only [he]

end Encoding
end Laughlin.Transport.Orbital
