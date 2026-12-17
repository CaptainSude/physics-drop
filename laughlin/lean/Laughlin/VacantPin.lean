import Laughlin.VacantRestriction

/-! # Direct release estimate after deleting one coherent orbital -/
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
open Deletion Jets

include G in
theorem pythagoras (x : X) (u : E) (hw : T.down x w = 0) :
    ‖u - w‖^2 ≤ ‖T.down x u‖^2 + ‖empty T x u - w‖^2 := by
  have hd : ⟪u-empty T x u,empty T x u-w⟫ = 0 := by
    rw [real_inner_comm,show u-empty T x u = T.up x (T.down x u) from sub_sub_cancel _ _,
      ← T.conjugate,map_sub,kill,hw,sub_self,inner_zero_left]
  calc
    ‖u-w‖^2 = ‖u-empty T x u+(empty T x u-w)‖^2 := by rw [sub_add_sub_cancel]
    _ ≤ _ := by
      rw [norm_add_sq_real,hd,mul_zero,add_zero]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (distance T G x u) 2) le_rfl

def constant := √(1+4*compressed^2)

theorem positive : 1 ≤ constant := by
  rw [constant,Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith only [sq_nonneg compressed]

variable [IsProbabilityMeasure μ]
include G L in
theorem estimate (P : Rows T x) (hu : u ∈ T.null) :
    defect (T.null ⊓ LinearMap.ker (T.down x).toLinearMap) u ≤ constant * ‖T.down x u‖ := by
  obtain ⟨w,hw,he⟩ := P.project T G u
  refine (defect_le hw u).trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans positive) (norm_nonneg _))
  rw [mul_pow,constant,sq_sqrt (by positivity)]
  apply (pythagoras T G x u hw.2).trans
  have hb := he.trans (mul_le_mul_of_nonneg_left (energy_bound T L G x hu) (sq_nonneg _))
  linarith only [hb]

include G L in
theorem single (rows : ∀ x, Nonempty (Rows T x)) : Single T constant where
  one_le := positive
  single x _ hu := estimate T L G (rows x).some hu

end Vacancy
end Laughlin.Transport.Orbital
