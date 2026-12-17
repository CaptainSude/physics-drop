import Laughlin.Rows

/-! # Diagonalizing an arbitrary linear combination of angular fields -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {ι : Type*} {s : Finset ι} {u : ι → Index (n+1)} {a : ι → ℂ} {w : E}
  {V : Band U μ q m (n+1)} {D : Band U μ q m n}
  [IsProbabilityMeasure μ]

theorem weight_tail (q) (e : Index (n+1)) :
    weight q e = (q.choose (e 0):ℝ)⁻¹ * weight q (tail e) :=
  Fin.prod_univ_succ _

theorem scaled_tail (q) (e : Index (n+1)) (z : ℂ) :
    ‖(scale q n (e 0):ℂ)*z‖^2 * weight q (tail e) =
      ((n:ℝ)+1)*(‖z‖^2 * weight q e) := by
  rw [weight_tail q e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    scale,sq_sqrt (by positivity),div_eq_mul_inv]
  ring

namespace Rows
variable (R : Rows V w s u a) (M : Moments μ q) (h : Radial μ)
include R M h

theorem angular {c : Op E} (hc : Action V D c j) :
    ‖c w‖^2 = ((n:ℝ)+1) * ∑ i ∈ s with u i 0 = j, ‖a i‖^2 * weight q (u i) := by
  rw [(R.lower hc).norm M h,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← (mem_filter.mp hi).2,scaled_tail]

variable {c : ℕ → Op E} (hc : ∀ j ≤ q, Action V D (c j) j)

include hc
theorem orthogonal (f : ℕ → ℝ) :
    ‖∑ j ∈ range (q+1), f j • c j w‖^2 =
      ∑ j ∈ range (q+1), (f j)^2 * ‖c j w‖^2 := by
  let b := fun i ↦ tail (u i)
  let g := fun i ↦ (f (u i 0):ℂ) * ((scale q n (u i 0):ℂ) * a i)
  have hr : (∑ j ∈ range (q+1), f j • c j w) ∈ D.space :=
    D.space.sum_mem fun j hj ↦ D.space.smul_mem _
      ((hc _ (Nat.le_of_lt_succ (mem_range.mp hj))).maps _ R.mem)
  have he z : D.eval (∑ j ∈ range (q+1), f j • c j w) z = ∑ i ∈ s, g i * power (b i) z := by
    simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,Complex.real_smul]
    rw [sum_congr rfl (fun j hj ↦ congrArg ((f j:ℂ) * ·)
      (R.extract (hc j (Nat.le_of_lt_succ (mem_range.mp hj))) z))]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_eq_single_of_mem (u i 0) (mem_range.mpr (Nat.lt_succ_of_le (R.cap i hi 0)))]
    · rw [if_pos rfl,← mul_assoc]
    intro j _ h'
    rw [if_neg (Ne.symm h'),mul_zero]
  rw [D.hilbert _ hr]
  simp_rw [he]
  have hb : ∀ i ∈ s, ∀ l, b i l ≤ q := fun i hi l ↦ R.cap i hi l.succ
  rw [parseval M h hb R.distinct g]
  have hf : ∀ i ∈ s, u i 0 ∈ range (q+1) := fun i hi ↦
    mem_range.mpr (Nat.lt_succ_of_le (R.cap i hi _))
  rw [← sum_fiberwise_of_maps_to (g := fun i ↦ u i 0) hf]
  apply sum_congr rfl
  intro j hj
  rw [R.angular M h (hc _ (Nat.le_of_lt_succ (mem_range.mp hj))),mul_sum,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  unfold b g
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_assoc,scaled_tail,(mem_filter.mp hi).2]

end Rows
end Laughlin.Rim
