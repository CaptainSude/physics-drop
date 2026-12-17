import Laughlin.LiftRun

/-! # The free interaction is Hermitian and complex linear by its integral formula -/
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
variable {m : ℕ} {p : Fin m → X} {r : ℝ}
namespace Fields
variable (T : Fields E B a k)


omit [FiniteDimensional ℝ E] in
theorem pair_inner (x : X) (u v : E) :
    ⟪u,T.pair x v⟫ = ⟪T.lower x (T.down x u),T.lower x (T.down x v)⟫ := by
  have h (y z) : ⟪T.lower x y,z⟫ = ⟪y,T.raise x z⟫ := T.adj (atPoint false true x) _ _
  rw [pair,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← T.conjugate,← h]

omit [FiniteDimensional ℝ E] in
theorem pair_commutes (x : X) (u : E) : T.pair x (T.J u) = T.J (T.pair x u) := by
  have h (i : Label X) (v : E) : T.f i (T.J v) = T.J (T.f i v) :=
    congrArg (fun D : Op E ↦ D v) (T.complex i).symm
  simp only [pair,down,lower,raise,up,ContinuousLinearMap.mul_apply,h]

theorem selfadjoint : Herm T.interaction := by
  intro u v
  by_cases hi : Integrable T.pair μ
  · let L (u v : E) := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E v)
    have he : (∫ x, L u v (T.pair x) ∂μ) = ∫ x, L v u (T.pair x) ∂μ := by
      apply integral_congr_ae
      refine .of_forall fun x ↦ ?_
      change ⟪u,T.pair x v⟫ = ⟪v,T.pair x u⟫
      rw [T.pair_inner,T.pair_inner,real_inner_comm]
    rw [(L _ _).integral_comp_comm hi,(L _ _).integral_comp_comm hi] at he
    rw [interaction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm v]
    exact congrArg (multiplicity k * ·) he
  simp [interaction,integral_undef hi]

theorem imaginary (u : E) : T.interaction (T.J u) = T.J (T.interaction u) := by
  by_cases hi : Integrable T.pair μ
  · let L (v : E) := ContinuousLinearMap.apply ℝ E v
    rw [interaction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul]
    congr 1
    change L (T.J u) (∫ x, T.pair x ∂μ) = T.J (L u (∫ x, T.pair x ∂μ))
    rw [← (L _).integral_comp_comm hi,← (L _).integral_comp_comm hi,
      ← T.J.integral_comp_comm ((L u).integrable_comp hi)]
    exact integral_congr_ae (.of_forall fun x ↦ T.pair_commutes x u)
  simp [interaction,integral_undef hi]

end Fields
end Laughlin.Transport.Orbital
