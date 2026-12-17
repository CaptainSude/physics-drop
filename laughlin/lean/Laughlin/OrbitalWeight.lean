import Laughlin.ContractNorm

/-! # Exact one- and two-occupation formulas -/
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

def volume (w : ℕ → ℝ) (e : Index n) := ∏ i, w (e i)
def sphere (q : ℕ) (j : ℕ) := (q.choose j:ℝ)⁻¹
def flat (j : ℕ) := (j.factorial:ℝ)
def factor (pair : Bool) (n : ℕ) : ℝ :=
  if pair then ((n:ℝ)+2)*((n:ℝ)+1) else (n:ℝ)+2

namespace Table
def sumWeight (T : Table m n) (s : Finset (Index n)) (w : ℕ → ℝ) :=
  ∑ e ∈ s, ‖T.coeff e‖^2 * volume w e

def selected (T : Table m (n+2)) (pair : Bool) (j : ℕ) :=
  if pair then (T.rows.filter (fun e ↦ e 0 = 0)).filter (fun e ↦ tail e 0 = j)
  else T.rows.filter (fun e ↦ e 0 = j)

def fraction (T : Table m (n+2)) (pair : Bool) (j : ℕ) (w : ℕ → ℝ) :=
  (factor pair n * T.sumWeight (T.selected pair j) w) / T.sumWeight T.rows w

theorem square (T : Table m n) (D : Band U μ q m n)
    (M : Moments μ q) (h : Radial μ) (hq : flux n m ≤ q) :
    D.R^2 = T.sumWeight T.rows (sphere q) := by
  have he := (Rows.ofTable T D hq).norm M h
  rw [norm_smul,D.norm,mul_one,Real.norm_eq_abs,sq_abs] at he
  exact he

theorem selected_subset (T : Table m (n+2)) (pair : Bool) (j) : T.selected pair j ⊆ T.rows := by
  cases pair
  · exact filter_subset _ _
  exact (filter_subset _ _).trans (filter_subset _ _)

theorem denominator (T : Table m n) : 0 < T.sumWeight T.rows flat := by
  obtain ⟨e,he,hc⟩ := T.nonzero
  have h (e : Index n) : 0 < volume flat e := prod_pos fun _ _ ↦
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (h i).le)
    ⟨e,he,mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (h e)⟩

end Table

theorem two_rows {W : Band U μ q m (n+2)} (T : Table m (n+2)) (M : Moments μ q)
    (h : Radial μ) (hq : flux (n+2) m ≤ q) {A B : Op E}
    (ha : Action W V A 0) (hb : Action V D B j) :
    W.R^2 * ‖B (A W.w)‖^2 = factor true n * T.sumWeight (T.selected true j) (sphere q) := by
  have he := ((Rows.ofTable T W hq).lower ha).angular M h hb
  rw [map_smul,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at he
  rw [he,factor,if_pos rfl,Table.sumWeight,Table.selected,if_pos rfl]
  rw [mul_sum,mul_sum]
  apply sum_congr (by rfl)
  intro e he
  have h₀ := (mem_filter.mp (mem_filter.mp he).1).2
  change _ * (‖(scale q (n+1) 0 : ℂ)*T.coeff e‖^2 * weight q (tail e)) =
    _ * (‖T.coeff e‖^2 * weight q e)
  have hc := scaled_tail q e (T.coeff e)
  change e 0 = 0 at h₀
  rw [h₀,Nat.cast_succ] at hc
  rw [hc]; ring

end Laughlin.Rim
