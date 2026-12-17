import Laughlin.Parseval
import Laughlin.OrbitalComparison

/-! # Homogeneous monomial lists in a number sector -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {ι : Type*} {s : Finset ι} {e : ι → Index n} {a : ι → ℂ} {w : E}
  {D : Band U μ q m n}

structure Rows (D : Band U μ q m n) (w : E) (s : Finset ι) (e : ι → Index n)
    (a : ι → ℂ) : Prop where
  mem : w ∈ D.space
  cap : ∀ i ∈ s, ∀ k, e i k ≤ q
  inj : Set.InjOn e s
  same : ∀ i ∈ s, ∀ j ∈ s, total (e i) = total (e j)
  eval : ∀ z, D.eval w z = ∑ i ∈ s, a i * power (e i) z

namespace Rows

theorem norm [IsProbabilityMeasure μ] (R : Rows D w s e a)
    (M : Moments μ q) (h : Radial μ) :
    ‖w‖^2 = ∑ i ∈ s, ‖a i‖^2 * weight q (e i) := by
  rw [D.hilbert w R.mem]
  simp_rw [R.eval]
  exact parseval M h R.cap R.inj a

theorem ofTable (T : Table m n) (D : Band U μ q m n) (hq : flux n m ≤ q) :
    Rows D (D.R • D.w) T.rows id T.coeff where
  mem := D.space.smul_mem _ D.mem
  cap i hi j := (T.cap _ hi _).trans hq
  inj := Set.injOn_id _
  same i hi j hj := (T.sum _ hi).trans (T.sum _ hj).symm
  eval z := by rw [D.section_eq]; exact T.value z

variable {V : Band U μ q m (n+1)} {u : ι → Index (n+1)} (R : Rows V w s u a)

include R
theorem distinct : Set.InjOn (fun i ↦ tail (u i)) s := by
  intro i hi j hj he
  exact R.inj hi hj (tail_injective (R.same _ hi _ hj) he)

open Polynomial

theorem extract {c : Op E} (h : Action V D c j) (z : Config n) :
    D.eval (c w) z = ∑ i ∈ s, if u i 0 = j then
      ((scale q n j:ℂ) * a i) * power (tail (u i)) z else 0 := by
  let P := ∑ i ∈ s, C (a i * power (tail (u i)) z) * X^(u i 0)
  have he (t) : V.eval w (Fin.cons t z) = P.eval t := by
    rw [R.eval]
    unfold P
    rw [eval_finset_sum]
    exact sum_congr rfl fun i _ ↦ by rw [eval_mul,eval_C,eval_pow,eval_X,head_power]; ring
  rw [h.formula _ R.mem z P he]
  unfold P
  rw [finset_sum_coeff,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul,coeff_X_pow]
  by_cases h' : u i 0 = j
  · rw [if_pos h'.symm,if_pos h']; ring
  rw [if_neg (Ne.symm h'),if_neg h',mul_zero,mul_zero]

theorem lower {c : Op E} (h : Action V D c j) :
    Rows D (c w) (s.filter fun i ↦ u i 0 = j) (fun i ↦ tail (u i))
      (fun i ↦ (scale q n j:ℂ)*a i) where
  mem := h.maps _ R.mem
  cap _ hi l := R.cap _ (mem_filter.mp hi).1 l.succ
  inj := R.distinct.mono (filter_subset _ _)
  same i hi k hk := by
    have H := R.same _ (mem_filter.mp hi).1 _ (mem_filter.mp hk).1
    rw [head_total,head_total (u k),(mem_filter.mp hi).2,(mem_filter.mp hk).2] at H
    exact Nat.add_left_cancel H
  eval z := by rw [sum_filter]; exact R.extract h z

end Rows
end Laughlin.Rim
