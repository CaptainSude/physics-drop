import Laughlin.UnitParseval

/-! # Rotating a ket by filling the selected orbitals in order -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}
namespace Columns
variable (P : Columns n)
variable {I L : Occupation n}

def Leading (i : Fin n) (I : Occupation n) := ∀ j ∈ I, i < j

theorem Leading.notMem (h : Leading i I) : i ∉ I := fun hi ↦ lt_irrefl i (h i hi)

theorem Leading.first (h : Leading i I) : (insert i I).min' (insert_nonempty ..) = i := by
  apply le_antisymm (min'_le _ _ (mem_insert_self ..))
  obtain h' | h' := mem_insert.mp (min'_mem (insert i I) (insert_nonempty ..))
  · exact h'.ge
  exact (h _ h').le

theorem Leading.sign (h : Leading i I) : sgn i I = 1 := by
  have he : I.filter (· < i) = ∅ := eq_empty_of_forall_notMem fun j hj ↦
    (h j (mem_filter.mp hj).1).not_gt (mem_filter.mp hj).2
  rw [sgn,he,card_empty,pow_zero]

def state (I : Occupation n) : Space n :=
  if h : I.Nonempty then
    raise (P.U (I.min' h)) (state (I.erase (I.min' h)))
  else ket ∅
termination_by I.card
decreasing_by exact card_erase_lt_of_mem (min'_mem _ _)

theorem empty : P.state ∅ = ket ∅ := by rw [state,dif_neg Finset.not_nonempty_empty]

theorem create (hi : Leading i I) : P.state (insert i I) = raise (P.U i) (P.state I) := by
  rw [state,dif_pos (insert_nonempty ..),hi.first,erase_insert hi.notMem]

theorem vac_lower (u : Fin n → ℂ) : lower u (ket ∅) = 0 := by
  rw [lower_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  have he : erase i (ket ∅) = 0 := PiLp.ext fun J ↦ by simp [erase_apply,ket_at]
  rw [he,smul_zero]

end Columns
end Laughlin.Occupied
