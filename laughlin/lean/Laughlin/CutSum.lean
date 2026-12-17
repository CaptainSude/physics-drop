import Laughlin.CutResolution

/-! # Regrouping by pair degree, including zero entries at the two ends -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}

theorem diagonals (f : ℕ → ℕ → ℂ) (h : ∀ i j, f i j ≠ 0 → i ≤ q ∧ j ≤ q ∧ i ≠ j) :
    (∑ l : Fin (2*q-2+1), ∑ p ∈ antidiagonal (l.val+1), f p.1 p.2) =
      ∑ i : Fin (q+1), ∑ j : Fin (q+1), f i.val j.val := by
  rw [sum_sigma' univ (fun l : Fin (2*q-2+1) ↦ antidiagonal (l.val+1))
    (fun _ p ↦ f p.1 p.2),← Fintype.sum_prod_type (fun p : Fin (q+1) × Fin (q+1) ↦ f p.1 p.2)]
  refine sum_bij_ne_zero (fun p _ hp ↦
    (⟨p.2.1,Nat.lt_succ_of_le (h _ _ hp).1⟩,⟨p.2.2,Nat.lt_succ_of_le (h _ _ hp).2.1⟩))
      (fun _ _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ _ ↦ rfl)
  · rintro ⟨a,i,j⟩ ha _ ⟨b,l,r⟩ hb _ he
    have h₁ := mem_antidiagonal.mp (mem_sigma.mp ha).2
    have h₂ := mem_antidiagonal.mp (mem_sigma.mp hb).2
    have hi : i = l := congrArg (fun x ↦ x.1.val) he
    have hj : j = r := congrArg (fun x ↦ x.2.val) he
    have hk : a = b := Fin.ext (by dsimp at h₁ h₂; omega)
    subst l r b
    rfl
  rintro ⟨i,j⟩ _ hp
  have hi : i.val ≠ j.val := (h _ _ hp).2.2
  let l : Fin (2*q-2+1) := ⟨i.val+j.val-1,by omega⟩
  refine ⟨⟨l,i.val,j.val⟩,mem_sigma.mpr ⟨mem_univ _,mem_antidiagonal.mpr ?_⟩,hp,rfl⟩
  simp only [l]
  omega

end Laughlin.Occupied.Cut
