import Laughlin.Exterior
import Laughlin.Coherent

/-! # Releasing the occupation projection -/
noncomputable section
namespace Laughlin.Jets
open MeasureTheory Finset Real

variable {X E Y : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n m q : ℕ} {p : Fin n → ℝ} {D : (Fin n → ℝ) → E →ₗ[ℝ] Y}

def Binary (p : Fin n → ℝ) := ∀ i, p i = 0 ∨ p i = 1
def missing (p : Fin n → ℝ) (I : Occupation n) := ∑ i ∈ I, (1-p i)

namespace Binary
variable (h : Binary p)
include h

theorem range (i) : 0 ≤ p i ∧ p i ≤ 1 := by rcases h i with hi|hi <;> simp [hi]

theorem count_nn (I) : 0 ≤ missing p I :=
  sum_nonneg fun i _ ↦ sub_nonneg.mpr (h.range i).2

theorem binary (I) : extWeight p I = 0 ∨ extWeight p I = 1 := by
  by_cases h' : ∀ i ∈ I, p i = 1
  · exact Or.inr (prod_eq_one h')
  push_neg at h'
  obtain ⟨i,hi,hn⟩ := h'
  exact Or.inl (prod_eq_zero hi ((h i).resolve_right hn))

theorem miss (I) : (1-extWeight p I)^2 ≤ missing p I := by
  by_cases h' : ∀ i ∈ I, p i = 1
  · simp only [extWeight,prod_eq_one h',sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact h.count_nn I
  push_neg at h'
  obtain ⟨i,hi,hn⟩ := h'
  have hp := (h i).resolve_right hn
  have hh : 1-p i ≤ missing p I :=
    single_le_sum (f := fun i ↦ 1-p i) (fun j _ ↦ sub_nonneg.mpr (h.range j).2) hi
  simpa [extWeight,prod_eq_zero hi hp,hp] using hh

theorem rank : distanceSq 1 p = missing p univ := by
  exact sum_congr rfl fun i _ ↦ by rcases h i with hi|hi <;> simp [hi]

end Binary

namespace Occupations
variable (P : Occupations n D)

def jet (p : Fin n → ℝ) (u : E) := ∑ I, missing p I * ‖P.basis u I‖^2

theorem penalty (h : Binary p) (x) : ‖x-P.gamma p x‖^2 ≤ P.jet p x := by
  rw [P.norm,map_sub,P.gamma_basis]
  apply sum_le_sum
  intro I _
  rw [Pi.sub_apply,scaleOcc_apply,← one_sub_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (h.miss I) (sq_nonneg _)

theorem equal_on_range (h : Binary p) (u) : D p (P.gamma p u) = D 1 (P.gamma p u) := by
  apply P.faithful
  rw [P.matrix,P.matrix,gamma_basis]
  funext I l
  unfold remove
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [scaleOcc_apply,extWeight,prod_insert (mem_sdiff.mp hj).2,prod_insert (mem_sdiff.mp hi).2]
  simp only [Pi.one_apply,Complex.ofReal_mul,Complex.ofReal_one]
  rcases h i with hi'|hi' <;> rcases h j with hj'|hj' <;> simp [hi',hj']

theorem drop (h : Binary p) (x) : ‖D 1 (P.gamma p x)‖ ≤ ‖D p x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [P.gamma_energy,P.energy p]
  exact sum_le_sum fun I _ ↦ mul_le_of_le_one_left (row_nn ..)
    (by rcases h.binary I with he | he <;> simp [he])

theorem release (h : Binary p) (hm : missing p univ = m) (C : Coherent μ q D) (x) :
    ‖D 1 (P.gamma p x)‖ ≤ ‖D 1 x‖ + 3*√m*‖x-P.gamma p x‖ := by
  have he := C.estimate zero_le_one (s := 1) (fun _ ↦ ⟨zero_le_one,le_rfl⟩) h.range
    (x-P.gamma p x)
  rw [map_sub,map_sub,P.equal_on_range h,sub_sub_sub_cancel_right,
    h.rank,hm,mul_one] at he
  apply (P.drop h x).trans
  apply (norm_le_norm_sub_add _ (D 1 x)).trans
  rw [norm_sub_rev,add_comm]
  exact add_le_add le_rfl he

end Occupations
end Laughlin.Jets

