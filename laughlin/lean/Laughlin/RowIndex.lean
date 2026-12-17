import Laughlin.RowTriangle

/-! # Changing from ordered orbital pairs to total degree and lower index -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

/-- The full row at degree b includes the pole orbital. -/
def slots (q b : ℕ) := (range (b+1)).filter fun i ↦ 2*i < b ∧ b-i ≤ q

theorem mem_slots {q b i : ℕ} :
    i ∈ slots q b ↔ i < b-i ∧ b-i ≤ q := by
  rw [slots,mem_filter,mem_range]
  omega

theorem by_degree {G : Type*} [AddCommMonoid G] (f : (Fin (q+1) × Fin (q+1)) → G)
    (g : Fin (2*q-2+1) → ℕ → G)
    (h : ∀ i j, ∀ hij : i < j, f (i,j) = g (grade hij) i.val) :
    ∑ e ∈ triangle (q+1), f e = ∑ b, ∑ i ∈ slots q (b.val+1), g b i := by
  rw [sum_sigma' univ (fun b : Fin (2*q-2+1) ↦ slots q (b.val+1)) g]
  refine sum_bij (fun e he ↦ ⟨grade (mem_filter.mp he).2,e.1.val⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    have hi : i < j := (mem_filter.mp h).2
    rw [mem_sigma,mem_slots]
    exact ⟨mem_univ _,by simp only [grade]; omega⟩
  · rintro ⟨i,j⟩ h ⟨r,s⟩ h' e
    have h₁ : i < j := (mem_filter.mp h).2
    have h₂ : r < s := (mem_filter.mp h').2
    have he := congrArg (fun p : (Σ _ : Fin (2*q-2+1), ℕ) ↦ (p.1.val,p.2)) e
    simp only [grade,Prod.mk.injEq] at he
    exact Prod.ext (Fin.ext he.2) (Fin.ext (by dsimp; omega))
  · rintro ⟨b,i⟩ h
    have hii := mem_slots.mp (mem_sigma.mp h).2
    dsimp only at hii
    let l : Fin (q+1) := ⟨i,by omega⟩
    let j : Fin (q+1) := ⟨b.val+1-i,by omega⟩
    have hl : l < j := hii.1
    refine ⟨(l,j),mem_filter.mpr ⟨mem_univ _,hl⟩,?_⟩
    have hg : grade hl = b := Fin.ext (by simp only [grade,l,j]; omega)
    exact congrArg (fun r ↦ (⟨r,i⟩ : Σ _ : Fin (2*q-2+1), ℕ)) hg
  · exact fun e he ↦ h _ _ (mem_filter.mp he).2

end Laughlin.Occupied
