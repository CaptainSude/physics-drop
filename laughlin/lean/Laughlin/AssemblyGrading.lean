import Laughlin.AssemblyDeleted

/-! # Particle number for the coherent integral and occupations -/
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

structure Grading (T : Fields E B a k) (V : Submodule ℝ E) (n : ℕ) where
  Q : Op E
  sector : ∀ v, v ∈ V ↔ Q v = (n:ℝ) • v
  up : ∀ b x v, Q (T.f (atPoint true b x) v) =
    T.f (atPoint true b x) (Q v) + T.f (atPoint true b x) v
  down : ∀ b x v, Q (T.f (atPoint false b x) v) =
    T.f (atPoint false b x) (Q v) - T.f (atPoint false b x) v

variable {V : Submodule ℝ E} {r : ℝ} {u : E}

namespace Grading
variable (D : Grading T V n)

omit [FiniteDimensional ℝ E] in
theorem inc (h : D.Q u = r • u) (b : Bool) (x : X) :
    D.Q (T.f (atPoint true b x) u) = (r+1) • T.f (atPoint true b x) u := by
  rw [D.up,h,map_smul,add_smul,one_smul]

omit [FiniteDimensional ℝ E] in
theorem dec (h : D.Q u = r • u) (b : Bool) (x : X) :
    D.Q (T.f (atPoint false b x) u) = (r-1) • T.f (atPoint false b x) u := by
  rw [D.down,h,map_smul,sub_smul,one_smul]

omit [FiniteDimensional ℝ E] in
theorem number (D : Grading T V n) (x y : X) (u : E) (hu : u ∈ V) :
    T.up x (T.down y u) ∈ V := by
  apply (D.sector _).mpr
  simpa only [sub_add_cancel] using D.inc (D.dec ((D.sector _).mp hu) false y) false x

omit [FiniteDimensional ℝ E] in
theorem pair (D : Grading T V n) (x : X) (u : E) (hu : u ∈ V) :
    D.Q (T.pair x u) = (n:ℝ) • T.pair x u := by
  simpa only [sub_add_cancel] using
    D.inc (D.inc (D.dec (D.dec ((D.sector _).mp hu) false x) true x) true x) false x

theorem invariant [IsFiniteMeasure μ] (D : Grading T V n) (G : Bulk T α)
    (u : E) (hu : u ∈ V) : T.interaction u ∈ V := by
  unfold Fields.interaction
  rw [ContinuousLinearMap.smul_apply]
  apply V.smul_mem
  apply (D.sector _).mpr
  let L := ContinuousLinearMap.apply ℝ E u
  have hi := T.pair_int G.U G.hu
  change D.Q (L (∫ x, T.pair x ∂μ)) = (n:ℝ) • L (∫ x, T.pair x ∂μ)
  rw [← L.integral_comp_comm hi,← D.Q.integral_comp_comm (L.integrable_comp hi),
    ← integral_smul]
  exact integral_congr_ae (.of_forall (fun x ↦ D.pair x u hu))

end Grading
end Laughlin.Transport.Orbital
