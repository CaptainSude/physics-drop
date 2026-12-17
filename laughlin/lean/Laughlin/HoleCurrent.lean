import Laughlin.HoleFock

/-! # Compression of the full row to a pole vacancy -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {E : Submodule ℝ (Space (n+1))} {u : Space (n+1)}
namespace Hole
variable (h : Hole E)
open Deletion

theorem cell_subset (n b : ℕ) : cells n b ⊆ slots n b := by
  intro i hi
  exact mem_slots.mpr ⟨(read hi).2.1,(read hi).2.2.1⟩

include h
theorem zero_cut (w : E) : cut (n+1) 0 w = 0 := by
  rw [cut,dif_pos (by omega)]
  exact (empty_iff _).mp ((h w).mp w.property)

theorem current (b : ℕ) (w : E) :
    ((h.fock.row (cg n) b w : E) : Space (n+1)) = row n b w := by
  change E.subtype _ = _
  rw [Fock.row_apply,map_sum,row_apply]
  trans ∑ i ∈ cells n b, cg n b i • cut (n+1) (b-i) (cut (n+1) i w)
  · apply sum_congr rfl
    intro i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := read hi
    rw [map_smul,Submodule.subtype_apply,h.pair_at h₁ h₂ h₃]
  refine sum_subset (cell_subset n b) ?_
  intro i hi hn
  have hh := mem_slots.mp hi
  have hz : i = 0 := by
    by_contra hk
    apply hn
    rw [cells,mem_filter,mem_range]
    omega
  rw [hz,h.zero_cut,map_zero,smul_zero]

theorem before_three (b : ℕ) (hb : b < 3) (w : E) : row n b w = 0 := by
  have he : cells n b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have := read hi
    omega
  rw [← h.current,Fock.row_apply,he,sum_empty,Submodule.coe_zero]

theorem form (w : E) : ‖h.fock.col (cg n) w‖^2 = H n w := by
  rw [Fock.energy,H]
  trans ∑ b ∈ rows n, ‖row n b w‖^2
  · apply sum_congr rfl
    exact fun b _ ↦ by rw [← h.current]; rfl
  refine sum_subset (Ico_subset_Ico (by decide) le_rfl) ?_
  intro b hb hn
  rw [rows,mem_Ico] at hn
  rw [mem_Ico] at hb
  rw [h.before_three _ (by omega),norm_zero,zero_pow (by decide : 2 ≠ 0)]

end Hole
end Laughlin.Occupied
