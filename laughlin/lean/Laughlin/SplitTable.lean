import Laughlin.ContactGap
import Laughlin.DiagonalLimit

/-! # Monomial coordinates of the split pair at a common flux -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}

structure Column (n k : ℕ) where
  rows : Finset (Index n)
  coeff : Index n → ℂ
  cap : ∀ e ∈ rows, ∀ i, e i ≤ flux n 2
  sum : ∀ e ∈ rows, total e = level 2 n - 2*k
  value : ∀ z, part k z = ∑ e ∈ rows, coeff e * power e z
  empty : n < k → rows = ∅

theorem column_exists (n k : ℕ) : Nonempty (Column n k) := by
  classical
  by_cases hk : n < k
  · exact ⟨⟨∅,0,by simp,by simp,fun z ↦ by simp [past hk],fun _ ↦ rfl⟩⟩
  obtain ⟨ι,u,a,e,hb,hd,hv⟩ := form_part n k
  refine ⟨⟨univ.image e,fun j ↦ ∑ i with e i = j, a i,?_,?_,?_,fun h ↦ (hk h).elim⟩⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hb i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hd i
  intro z
  rw [hv,← sum_fiberwise_of_maps_to (s := univ) (t := univ.image e)
    (g := e) (fun i _ ↦ mem_image_of_mem e (mem_univ i))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

def column (n k) := Classical.choice (column_exists n k)
def score (n k) (w : ℕ → ℝ) :=
  ∑ e ∈ (column n k).rows, ‖(column n k).coeff e‖^2 * volume w e
def denominator (n : ℕ) (w : ℕ → ℝ) := (table 2 n).sumWeight (table 2 n).rows w

/-- Coefficient of s^(2k) in the squared norm divided by its contact value. -/
def coeff (n k) (w : ℕ → ℝ) (t : ℝ) := t^(2*k) * score n k w / denominator n w

def spin (n N k : ℕ) := coeff n k (sphere (flux N 2)) (length N)
def gaussian (n k : ℕ) := coeff n k flat (3/4)

theorem coeff_past (hk : n < k) (w t) : coeff n k w t = 0 := by
  simp [coeff,score,(column n k).empty hk]

theorem coeff_nn (n k t) {w : ℕ → ℝ} (h : ∀ j, 0 ≤ w j) :
    0 ≤ coeff n k w t := by
  have hv (e : Index n) : 0 ≤ volume w e := prod_nonneg (fun _ _ ↦ h _)
  have he : 0 ≤ t^(2*k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  exact div_nonneg (mul_nonneg he (sum_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) (hv i))))
    (sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hv i))

theorem spin_nn (n N k) : 0 ≤ spin n N k :=
  coeff_nn _ _ _ (fun i ↦ by unfold sphere; positivity)

theorem gaussian_nn (n k) : 0 ≤ gaussian n k :=
  coeff_nn _ _ _ (fun i ↦ by unfold flat; positivity)

end Laughlin.Split
