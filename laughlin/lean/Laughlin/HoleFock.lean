import Laughlin.HoleIsometry
import Laughlin.DeletedColumn

/-! # Double annihilation has the required exterior-coordinate rule -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {E : Submodule ℝ (Space (n+1))} {u : Space (n+1)}
namespace Hole
variable (h : Hole E)
open Deletion

theorem pair_sign (i j : Fin n) (hij : i < j) (I : Occupation n) :
    ∃ a : ℂ, ‖a‖ ≤ 1 ∧ (i ∈ I ∨ j ∈ I → a = 0) ∧
      ∀ x : Space n, erase j (erase i x) I = a * x (insert j (insert i I)) := by
  by_cases hj : j ∈ I
  · exact ⟨0,by simp,fun _ ↦ rfl,fun x ↦ by simp [erase_apply,hj]⟩
  by_cases hi : i ∈ I
  · exact ⟨0,by simp,fun _ ↦ rfl,fun x ↦ by simp [erase_apply,hj,hi]⟩
  refine ⟨sgn j I * sgn i (insert j I),by simp [sgn_norm],by simp [hi,hj],?_⟩
  intro x
  simp only [erase_apply,if_neg hj,if_neg (show i ∉ insert j I by simp [hij.ne,hi])]
  rw [mul_assoc,insert_comm i j]

def fock : Fock n E where
  basis := h.coordinates
  norm x := by
    change _ = ∑ I, ‖h.unit x I‖^2
    rw [← norm_sq,h.unit.norm_map]
  pair := h.pair
  remove i j hij I := by
    obtain ⟨a,hn,ha,he⟩ := pair_sign i j hij I
    refine ⟨a,hn,ha,fun x ↦ ?_⟩
    change h.unit (h.pair (i.val+1) (j.val+1) x) I = a * h.unit x _
    rw [unit_pair,Nat.add_sub_cancel,Nat.add_sub_cancel,cut_val,cut_val,he]

theorem pair_at {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) (x : E) :
    ((h.fock.pair i j x : E) : Space (n+1)) = cut _ j (cut _ i x) := by
  let r : Fin n := ⟨i-1,by omega⟩
  let s : Fin n := ⟨j-1,by omega⟩
  have hr : r.val+1 = i := by simp only [r]; omega
  have hs : s.val+1 = j := by simp only [s]; omega
  rw [← hr,← hs]
  change _ = cut (n+1) s.succ.val (cut (n+1) r.succ.val x)
  rw [cut_val,cut_val]
  exact h.pair_apply r s x

end Hole
end Laughlin.Occupied
