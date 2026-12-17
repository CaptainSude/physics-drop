import Laughlin.HoleReadout

/-! # The smaller Fock space as the sector with an empty first orbital -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {E : Submodule ℝ (Space (n+1))} {u : Space (n+1)}

def Hole (E : Submodule ℝ (Space (n+1))) := ∀ w, w ∈ E ↔ EmptyMode w

namespace Hole
variable (h : Hole E)

def unit : E ≃ₗᵢ[ℝ] Space n :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (shrink n).comp E.subtype
      norm_map' x := shrink_isometry ((h x).mp x.property) }
    (fun w ↦ by
      obtain ⟨v,hv,hv'⟩ := shift_onto w
      exact ⟨⟨v,(h _).mpr hv⟩,hv'⟩)

theorem unit_apply (x : E) : h.unit x = shrink n x := rfl

def coordinates : E ≃ₗ[ℝ] (Occupation n → ℂ) :=
  h.unit.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)

def pair (i j : ℕ) : E →ₗ[ℝ] E :=
  h.unit.symm.toLinearEquiv.toLinearMap.comp
    (((cut n (j-1) * cut n (i-1)).restrictScalars ℝ).toLinearMap.comp
      h.unit.toLinearEquiv.toLinearMap)

theorem unit_pair (i j : ℕ) (w : E) :
    h.unit (h.pair i j w) = cut n (j-1) (cut n (i-1) (h.unit w)) :=
  h.unit.apply_symm_apply _

theorem pair_apply (i j : Fin n) (w : E) :
    ((h.pair (i.val+1) (j.val+1) w : E) : Space (n+1)) = erase j.succ (erase i.succ w) := by
  let v : E := ⟨erase j.succ (erase i.succ w),(h _).mpr
    (empty_erase _ (empty_erase _ ((h w).mp w.property)))⟩
  suffices h.pair (i.val+1) (j.val+1) w = v from congrArg Subtype.val this
  apply h.unit.injective
  rw [unit_pair,Nat.add_sub_cancel,Nat.add_sub_cancel,cut_val,cut_val,unit_apply,unit_apply]
  exact (congrArg (erase j) (shrink_erase i w).symm).trans (shrink_erase j _).symm

end Hole
end Laughlin.Occupied
