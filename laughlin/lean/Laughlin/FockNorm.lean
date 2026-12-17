import Laughlin.FockZeros
import Laughlin.OneBody

/-! # Integrability of ordered contractions -/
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
open Tracer
variable {V : Submodule ℝ E} {D₀ : Grading T V n} {r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem measurable_chain {Y : Type*} [MeasurableSpace Y]
    {c : X → Op E} (hc : StronglyMeasurable c)
    (x : Y → Fin r → X) (h : ∀ i, Measurable (fun y ↦ x y i)) :
    StronglyMeasurable (fun y ↦ contract c (x y)) := by
  induction r with
  | zero => exact stronglyMeasurable_const
  | succ r ih =>
    simp_rw [peel]
    exact (ih (fun y ↦ Fin.tail (x y)) (fun i ↦ h i.succ)).mul
      (hc.comp_measurable (h 0))

namespace FreeFlow
variable (G : FreeFlow T α)
include G

theorem op_contract (y : Fin r → X) : ‖contract T.down y‖ ≤ 1 := by
  induction r with
  | zero => exact (1 : Op E).opNorm_le_bound zero_le_one (by intro v; simp)
  | succ r ih =>
    rw [peel]
    have hb : ‖T.down (y 0)‖ ≤ 1 := T.bounded G.U G.hu (atPoint false false _)
    exact (norm_mul_le _ _).trans (mul_le_one₀ (ih _) (norm_nonneg _) hb)

theorem chain_int [IsProbabilityMeasure μ] (r : ℕ) (w : E) :
    Integrable (fun y ↦ ‖contract T.down y w‖^2) (configMeasure μ r) := by
  have hm : StronglyMeasurable (contract T.down (n:=r)) :=
    measurable_chain (c := T.down) (T.measurable false false) id measurable_pi_apply
  have hh := (ContinuousLinearMap.apply ℝ E w).continuous.comp_stronglyMeasurable hm
  apply Integrable.of_bound (hh.norm.pow 2).aestronglyMeasurable (‖w‖^2)
  refine .of_forall (fun y ↦ ?_)
  change ‖‖contract T.down y w‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa using (contract T.down y).le_of_opNorm_le (G.op_contract y) w) 2

end FreeFlow
end Laughlin.Transport.Orbital
