import Laughlin.BoxExpansion

/-! # A concrete polynomial basis with all coordinate degrees at most q -/
noncomputable section
namespace Laughlin.Coordinates
open Rim Chart Finset MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
variable {n q m k : ℕ}
open Real

abbrev Key (n q : ℕ) := Fin n → Fin (q+1)
abbrev Space (n q) := EuclideanSpace ℂ (Key n q)
def order (e : Key n q) : Index n := fun i ↦ (e i).val

theorem cap (e : Key n q) (i) : order e i ≤ q := Nat.le_of_lt_succ (e i).isLt
theorem inj (n q) : Function.Injective (order (n := n) (q := q)) :=
  fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)

def expand (b : Key n q → ℂ) (z : Config n) := ∑ e, b e * power (order e) z

theorem complete {f : Config n → ℂ} (h : Box (fun _ ↦ q) f) :
    ∃ b : Key n q → ℂ, ∀ z, f z = expand b z := by
  classical
  obtain ⟨ι,u,a,e,H,he⟩ := h
  let g : ι → Key n q := fun i j ↦ ⟨e i j,Nat.lt_succ_of_le (H i j)⟩
  refine ⟨fun k ↦ ∑ i with g i = k, a i,fun z ↦ ?_⟩
  rw [he,expand,← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := g) (fun i _ ↦ mem_univ _)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [← (mem_filter.mp hi).2]; rfl

def listOf (n : ℕ) (a : Config m) := Classical.choose (complete (Box.all n a))

theorem series (a : Config m) (z : Config n) : expand (listOf n a) z = wave a z :=
  (Classical.choose_spec (complete (Box.all n a)) z).symm

theorem unique {b : Key n q → ℂ} (h : ∀ z, expand b z = 0) : ∀ i, b i = 0 := by
  have he := plane_parseval (s := univ) (inj n q).injOn b
  unfold expand at h
  simp_rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero] at he
  have hp (i : Key n q) : 0 < Rim.volume flat (order i) :=
    prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  intro i
  have hx := (sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (sq_nonneg ‖b k‖) (hp k).le)).mp he.symm i (mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_right (hp i).ne'))

def complex (n q) : Space n q →L[ℝ] Space n q :=
  (Complex.I • (ContinuousLinearMap.id ℂ (Space n q))).restrictScalars ℝ

theorem complex_apply (x : Space n q) : complex n q x = Complex.I • x := rfl

theorem skew (x y : Space n q) : ⟪complex n q x,y⟫ = -⟪x,complex n q y⟫ := by
  rw [complex_apply,complex_apply,PiLp.inner_apply,PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.smul_apply,PiLp.smul_apply,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
    inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul,map_neg]

end Laughlin.Coordinates
