import Laughlin.LinkCoefficients
import Laughlin.LinkAnnihilation

/-! # Pair rows agree up to a sign -/
noncomputable section
namespace Laughlin.Occupied.Link
open Finset Real
open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder
variable {q p : ℕ}
local notation "FMat" => OAI.LaughlinFock.FockMatrix
local notation "Orb" => OAI.LaughlinFock.Orbital

open OAI.LaughlinFock (pairCoefficient pairCoefficient_eq pairAnnihilator annihilator)

def pairs (q p : ℕ) := (univ : Finset (Orb q × Orb q)).filter
  fun z => z.1 < z.2 ∧ z.1.val + z.2.val = p+1

def term (q p : ℕ) (z : Orb q × Orb q) : FMat q :=
  (pairCoefficient q p z.1 z.2 : ℂ) • (annihilator q z.2 * annihilator q z.1)

theorem supported (q p : ℕ) :
    pairAnnihilator q p = ∑ z ∈ pairs q p, term q p z := by
  let f (z : Orb q × Orb q) := if z.1 < z.2 then term q p z else 0
  change (∑ i, ∑ j, f (i,j)) = _
  rw [← Fintype.sum_prod_type f]
  have e : ∑ z, f z = ∑ z ∈ pairs q p, f z := by
    refine (sum_subset (subset_univ _) ?_).symm
    rintro ⟨i,j⟩ _ h
    have hij : ¬ (i < j ∧ i.val + j.val = p+1) :=
      fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
    by_cases hi : i < j
    · have hs : i.val + j.val ≠ p+1 := fun h' => hij ⟨hi,h'⟩
      simp [f,term,hi,pairCoefficient_eq,hs]
    simp [f,hi]
  exact e.trans (sum_congr rfl fun z hz => if_pos (mem_filter.mp hz).2.1)

theorem row_eq (hp : p < 2*q-1) : realize q (pairAnnihilator q p) = -row q (p+1) := by
  rw [supported, map_sum, row, ← sum_neg_distrib]
  refine sum_bij (fun z _ => z.1.val) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hz
    obtain ⟨hij,e⟩ := (mem_filter.mp hz).2
    change i < j at hij
    change i.val + j.val = p+1 at e
    apply mem_slots.mpr
    change i.val < p+1-i.val ∧ p+1-i.val ≤ q
    rw [show p+1-i.val = j.val by omega]
    exact ⟨hij,Nat.le_of_lt_succ j.isLt⟩
  · rintro ⟨i,j⟩ hz ⟨k,l⟩ hw e
    have h := (mem_filter.mp hz).2.2
    have h' := (mem_filter.mp hw).2.2
    change i.val + j.val = p+1 at h
    change k.val + l.val = p+1 at h'
    change i.val = k.val at e
    have u : j.val = l.val := by omega
    exact Prod.ext (Fin.ext e) (Fin.ext u)
  · intro i hi
    have hii := mem_slots.mp hi
    let j : Orb q := ⟨i, by omega⟩
    let k : Orb q := ⟨p+1-i, by omega⟩
    exact ⟨(j,k),mem_filter.mpr ⟨mem_univ _,hii.1,show i+(p+1-i)=p+1 by omega⟩,rfl⟩
  · rintro ⟨i,j⟩ hz
    have h : i.val+j.val=p+1 := (mem_filter.mp hz).2.2
    dsimp only [term]
    rw [map_smul, product, removal, removal, coefficient hp i j h,
      show p+1-i.val=j.val by omega, cut_val, cut_val]
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, Complex.coe_smul, neg_smul]

end Laughlin.Occupied.Link
