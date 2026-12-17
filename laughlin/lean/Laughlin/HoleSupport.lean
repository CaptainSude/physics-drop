import Laughlin.RowOperator

/-! # A vacancy at the first orbital in occupation coordinates -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}

def shift (I : Occupation n) := I.map (Fin.succEmb _)

theorem shift_inj : Function.Injective (shift (n := n)) := map_injective _

theorem shift_omits (I : Occupation n) : 0 ∉ shift I := by simp [shift,mem_map]

theorem shift_range (J : Occupation (n+1)) (h : 0 ∉ J) : ∃ I, shift I = J := by
  have hi : J ⊆ univ.map (Fin.succEmb n) := by
    intro i hi
    have hn : i ≠ 0 := ne_of_mem_of_not_mem hi h
    exact mem_map.mpr ⟨i.pred hn,mem_univ _,i.succ_pred hn⟩
  obtain ⟨I,_,hI⟩ := subset_map_iff.mp hi
  exact ⟨I,hI.symm⟩

theorem shift_mem (i : Fin n) (I : Occupation n) : i.succ ∈ shift I ↔ i ∈ I :=
  mem_map' (f := Fin.succEmb _) (a := i)

theorem shift_insert (i : Fin n) (I : Occupation n) :
    shift (insert i I) = insert i.succ (shift I) := map_insert _ _ _

theorem shift_sgn (i : Fin n) (I : Occupation n) : sgn i.succ (shift I) = sgn i I := by
  rw [sgn,shift,filter_map,card_map]
  simp [sgn,Function.comp_def]

def EmptyMode (w : Space (n+1)) := ∀ I : Occupation (n+1), 0 ∈ I → w I = 0

theorem empty_iff (w : Space (n+1)) : EmptyMode w ↔ erase 0 w = 0 := by
  constructor
  · intro hw
    apply PiLp.ext
    intro I
    simp [erase_apply,hw _ (mem_insert_self (0:Fin (n+1)) I)]
  intro hw I hi
  have he := congrArg (fun w : Space (n+1) ↦ w (I.erase 0)) hw
  dsimp only at he
  have hs : sgn 0 (I.erase 0) ≠ 0 := norm_ne_zero_iff.mp (by rw [sgn_norm]; norm_num)
  rw [erase_apply,if_neg (notMem_erase _ _),insert_erase hi,PiLp.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_left hs

theorem empty_erase (i : Fin n) {w : Space (n+1)} (hw : EmptyMode w) :
    EmptyMode (erase i.succ w) := by
  intro I hi
  rw [erase_apply,hw _ (mem_insert_of_mem hi),mul_zero,ite_self]

end Laughlin.Occupied
