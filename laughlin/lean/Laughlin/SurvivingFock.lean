import Laughlin.ColumnToll
import Laughlin.Exterior

/-!
# Pair annihilators in the surviving occupation basis

Our indices here are 1,…,q. The same basis at flux q−1 has labels
0,…,q−1. The phases can include arbitrary choices of fermionic order.
-/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

open Jets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Fock (q : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  basis : E ≃ₗ[ℝ] (Occupation q → ℂ)
  norm : ∀ x, ‖x‖^2 = ∑ I, ‖basis x I‖^2
  pair : ℕ → ℕ → E →ₗ[ℝ] E
  remove : ∀ i j : Fin q, i < j → ∀ I : Occupation q, ∃ a : ℂ, ‖a‖ ≤ 1 ∧
    (i ∈ I ∨ j ∈ I → a = 0) ∧ ∀ x, basis (pair (i.val+1) (j.val+1) x) I =
      a * basis x (insert j (insert i I))

def liftWeight (q : ℕ) (t : ℕ → ℝ) (i : Fin q) := t (i.val+1)
def Positive (q : ℕ) (t : ℕ → ℝ) := ∀ i : Fin q, 0 < liftWeight q t i

namespace Fock
variable (F : Fock q E)

theorem occupied {i j : Fin q} (h : i < j) (x) :
    ‖F.pair (i.val+1) (j.val+1) x‖ ≤ ‖x‖ := by
  let y := F.pair (i.val+1) (j.val+1) x
  let U := univ.filter fun I : Occupation q ↦ i ∉ I ∧ j ∉ I
  let put := fun I : Occupation q ↦ insert j (insert i I)
  have hh (I) (hI : I ∈ U) : ((put I).erase j).erase i = I := by
    obtain ⟨_,hi,hj⟩ := mem_filter.mp hI
    rw [show put I = _ from rfl,erase_insert (by simp [hj,h.ne']),erase_insert hi]
  have hin : Set.InjOn put U := by
    intro A ha B hb he
    rw [← hh A ha,he,hh B hb]
  have he : ∑ I ∈ U, ‖F.basis y I‖^2 = ∑ I, ‖F.basis y I‖^2 := by
    apply sum_filter_of_ne
    intro I _ hn
    obtain ⟨a,_,ha,he⟩ := F.remove i j h I
    by_contra! h'
    have : i ∈ I ∨ j ∈ I := by tauto
    simp [y,he,ha this] at hn
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [F.norm,F.norm,← he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (U.image put))
    (fun _ _ _ ↦ sq_nonneg _))
  rw [sum_image hin]
  apply sum_le_sum
  intro I _
  obtain ⟨a,ha,_,he⟩ := F.remove i j h I
  dsimp only [y,put]
  rw [he,norm_mul,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)

theorem contract (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ q) (x) :
    ‖F.pair i j x‖ ≤ ‖x‖ := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact F.occupied (i := ⟨i,by omega⟩) (j := ⟨j,by omega⟩) (by simp; omega) x

end Fock
end Laughlin.Deletion
