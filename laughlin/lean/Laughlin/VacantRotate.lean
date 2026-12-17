import Laughlin.VacantPin

/-! # One meridian identifies the nullspace and pin norm at any center -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Tracer
namespace Vacancy
variable (T : Fields E B a k) (L : Encoding T (k+2)) (G : Bulk T α)
  {u w : E}
variable {t : ℝ} {Q : Rotor t}

theorem meridian_to (B : Axes μ d R) (a x : X) :
    ∃ (Q : Rotor 0) (u : ℝ), Q.carries B a u a x := by
  obtain ⟨p,hp,hv⟩ := Column.phase (B.v a x)
  rw [B.norm,Complex.real_smul] at hv
  have hn := (B.area.area a).nn x
  refine ⟨meridian hp (hasDerivAt_id' 0),arcsin (d a x),?_⟩
  unfold Rotor.carries Rotor.first Rotor.last
  simp only [meridian,B.center_h,B.center,sub_zero,mul_one,mul_zero,add_zero,
    sin_arcsin (by linarith only [hn]) (B.area.unit _ _),cos_arcsin,hv]
  exact mul_comm _ _

omit [FiniteDimensional ℝ E] in
theorem same_null (Y : Rotation T a Q) (s : ℝ) (u : E) :
    Y.Y s u ∈ T.null ↔ u ∈ T.null := by
  change T.interaction (Y.Y s u) = 0 ↔ T.interaction u = 0
  rw [← Y.bulk,map_eq_zero_iff _ (Y.Y s).injective]

include G in
theorem norm_pin (Y : Rotation T a Q) (s : ℝ) (hx : Q.carries B a s a x) (u : E) :
    ‖T.down a (Y.Y s u)‖ = ‖T.down x u‖ := by
  obtain ⟨r,hr⟩ := Y.carries s a x hx
  have he : Y.Y s (T.down x u) = G.U.R r (T.down a (Y.Y s u)) := by
    rw [hr,G.U.apply_R,G.hu]
  rw [← (Y.Y s).norm_map (T.down x u),he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,G.U.preserves]

end Vacancy
end Laughlin.Transport.Orbital
