import Laughlin.HoleCurrent

/-! # Exact matching of the shifted rows with all rows at flux q−1 -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
namespace Hole
open Deletion
variable {E : Submodule ℝ (Space (q+1+1))} (h : Hole E)

theorem old_row (b : ℕ) (w : E) :
    h.unit (h.fock.row (old (q+1)) (b+2) w) = row q b (h.unit w) := by
  rw [Fock.row_apply,map_sum,row_apply]
  refine sum_bij (fun i _ ↦ i-1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_slots]
    have := read hi
    dsimp only
    omega
  · intro i hi j hj
    have h₁ := read hi
    have h₂ := read hj
    dsimp only
    omega
  · intro i hi
    have hh := mem_slots.mp hi
    exact ⟨i+1,by rw [cells,mem_filter,mem_range]; omega,Nat.add_sub_cancel _ _⟩
  intro i hi
  have hh := read hi
  rw [map_smul]
  change old (q+1) (b+2) i • h.unit (h.pair i (b+2-i) w) = _
  rw [unit_pair,old,Nat.add_sub_cancel,Nat.add_sub_cancel,show b+2-i-1=b-(i-1) by omega]

theorem old_form (w : E) : ‖h.fock.col (old (q+1)) w‖^2 = H q (h.unit w) := by
  rw [Fock.energy,H,rows]
  symm
  refine sum_bij (fun b _ ↦ b+2) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_Ico] at *
    dsimp only
    omega
  · exact fun _ _ _ _ he ↦ Nat.add_right_cancel he
  · intro b hb
    rw [mem_Ico] at hb
    exact ⟨b-2,by rw [mem_Ico]; omega,by dsimp only; omega⟩
  intro b _
  rw [← h.old_row,h.unit.norm_map]

end Hole
end Laughlin.Occupied
