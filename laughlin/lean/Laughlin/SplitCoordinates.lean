import Laughlin.SplitTable

/-! # Reading the split coefficients from the Fock sector -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}
variable [IsProbabilityMeasure μ]

theorem Components.weight (P : Components D B t x) (k)
    (J : Moments μ q) (h : Radial μ) (hq : flux n 2 ≤ q) :
    ‖x k‖^2 = coeff n k (sphere q) t := by
  let T := column n k
  have he : Rows D (D.R • x k) T.rows id (fun e ↦ (t^k:ℝ) • T.coeff e) := by
    refine ⟨D.space.smul_mem _ (P.mem _),fun e he j ↦ (T.cap _ he j).trans hq,
      Set.injOn_id _,fun e he f hf ↦ (T.sum _ he).trans (T.sum _ hf).symm,?_⟩
    intro z
    rw [map_smul,Pi.smul_apply,P.read,T.value,Finset.smul_sum]
    apply sum_congr rfl
    intro e _
    rw [smul_mul_assoc]; rfl
  have hf := he.norm J h
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hf
  rw [coeff,denominator,← (table 2 n).square D J h hq,eq_div_iff (pow_ne_zero _ D.pos.ne'),
    mul_comm,hf,score,mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  change ‖(t^k:ℝ) • T.coeff e‖^2 * Rim.weight q e =
    t^(2*k) * (‖T.coeff e‖^2*Rim.weight q e)
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← pow_mul,mul_comm k 2,mul_assoc]

theorem Components.square (P : Components D B t x) (A : Angular D M)
    (J : Moments μ q) (h : Radial μ) (hq : flux n 2 ≤ q) (s) :
    ‖state n x s‖^2 = ∑ k ∈ range (n+1), coeff n k (sphere q) t * s^(2*k) := by
  rw [P.radial A]
  exact sum_congr rfl fun k _ ↦ congrArg (· * s^(2*k)) (P.weight k J h hq)

end Laughlin.Split
