import Laughlin.FockSequence

/-! # Moving either one or two chosen particles to the front -/
noncomputable section
namespace Laughlin.Transport.Orbital
open Function MeasureTheory Finset
open scoped RealInnerProductSpace
variable {Y E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}
  {c : Y → Op E} {J : Op E}

theorem place_one (hc : ∀ x y, c x * c y = -(c y * c x))
    (hj : ∀ x, J * c x = c x * J) (y : Fin (n+1) → Y)
    (i : Fin (n+1)) :
    ∃ D : Op E, J * D = D * J ∧ ∀ t, contract c (update y i t) = D * c t := by
  refine ⟨(-1 : ℝ)^i.val • contract c (i.removeNth y),?_,fun t ↦ ?_⟩
  · ext u
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul]
    exact congrArg (fun D : Op E ↦ (-1 : ℝ)^i.val • D u) (complex_product hj (i.removeNth y))
  rw [extract hc _ i,Fin.removeNth_update,update_self,scalar_times]

theorem place_two (hc : ∀ x y, c x * c y = -(c y * c x))
    (hj : ∀ x, J * c x = c x * J) (y : Fin (n+2) → Y)
    {i j : Fin (n+2)} (h : j ≠ i) :
    ∃ D : Op E, ∀ t, contract c (update y i t) = D * (c t * c (y j)) := by
  obtain hi|⟨l,rfl⟩ := Fin.eq_self_or_eq_succAbove j i
  · exact False.elim (h hi.symm)
  obtain ⟨D,_,hd⟩ := place_one hc hj (j.removeNth y) l
  refine ⟨(-1 : ℝ)^j.val • D,fun t ↦ ?_⟩
  rw [extract hc _ j,Fin.removeNth_update_succAbove,update_of_ne h,hd,mul_assoc,scalar_times]

end Laughlin.Transport.Orbital
