import Laughlin.FockFlow

/-! # The first excited orbital kills the once-contracted zero mode -/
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

theorem FreeFlow.ae [IsFiniteMeasure μ] (G : FreeFlow T α) {w : E} (hw : w ∈ T.null) :
    ∀ᵐ x ∂μ, T.lower x (T.down x w) = 0 := by
  let L := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E w)
  have hp : 0 < multiplicity k := by
    unfold multiplicity; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hi := T.pair_int G.U G.hu
  have h : (∫ x, L (T.pair x) ∂μ) = 0 := by
    rw [L.integral_comp_comm hi]
    apply (mul_eq_zero.mp _).resolve_left hp.ne'
    have hh := Bulk.zero T w hw
    rw [Fields.energy,Fields.interaction,ContinuousLinearMap.smul_apply,real_inner_smul_right] at hh
    exact hh
  have hn : 0 ≤ fun x ↦ L (T.pair x) := by
    intro x
    change 0 ≤ ⟪w,T.pair x w⟫
    rw [T.pair_form]
    exact sq_nonneg _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn (L.integrable_comp hi)).mp h] with x hx
  change ⟪w,T.pair x w⟫ = 0 at hx
  rw [T.pair_form,sq_eq_zero_iff,norm_eq_zero] at hx
  exact hx

omit [FiniteDimensional ℝ E] in
theorem Encoding.on_pair (L : Encoding T q) (g : Columns B a C)
    {w : E} (z : ℂ) (hp : T.lower (C.point z) (T.down (C.point z) w) = 0) :
    L.slope g z (L.col g z w) = 0 := by
  obtain ⟨s,_,hs⟩ := g.lift z
  rw [slope,col,hs,rescale,L.shifted]
  have he (i : Label X) (h : T.f i (T.down (C.point z) w) = 0) :
      T.f i ((s^q).re • T.down (C.point z) w + (s^q).im • T.J (T.down (C.point z) w)) = 0 := by
    have hj (u) : T.f i (T.J u) = T.J (T.f i u) :=
      congrArg (fun D : Op E ↦ D u) (T.complex i).symm
    rw [map_add,map_smul,map_smul,hj,h,map_zero,smul_zero,smul_zero,add_zero]
  exact L.slope_killed _ _ _ _ (he (atPoint false false _) ((neg_eq_self ℝ E).mp
    (T.reverse _ _ _).symm)) (he (atPoint false true _) hp)

end Laughlin.Transport.Orbital
