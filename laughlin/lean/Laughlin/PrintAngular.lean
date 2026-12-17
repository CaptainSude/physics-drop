import Laughlin.PrintSelector

/-! # Summing the angular projector on all ordered exponent pairs -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

theorem entry_same (e f : Rim.Index (n+2)) (hq : 1 ≤ q) (hb : b ∈ Ico 1 (2*q))
    (he : b = Droplet.grade e) (hf : b = Droplet.grade f) :
    entry q b e * entry q b f =
      ((n:ℝ)+2)*((n:ℝ)+1)/2 * (Droplet.slope e * Droplet.slope f) /
        Droplet.rowNorm (wt q) b := by
  simp only [entry,selector,if_pos he,if_pos hf]
  linear_combination (Droplet.slope e * Droplet.slope f / 4) * strength_conversion hq n hb

theorem saturated (p : Rim.Index (n+2)) (he : ∀ l, p l ≤ q)
    (h : 2*q ≤ Droplet.grade p) : Droplet.slope p = 0 := by
  have h₁ := he 0
  have h₂ : Rim.tail p 0 ≤ q := he (Fin.succ 0)
  unfold Droplet.grade at h
  rw [Droplet.slope,show Rim.tail p 0 = p 0 by omega,sub_self]

theorem normalized (e f : Rim.Index (n+2)) (hq : 1 ≤ q) (he : ∀ l, e l ≤ q) :
    (∑ b ∈ Ico 1 (2*q), entry q b e * entry q b f *
      Droplet.metric (wt q) (Rim.tail (Rim.tail e)) (Rim.tail (Rim.tail f))) =
      Droplet.pairEntry (wt q) e f := by
  rw [Droplet.pairEntry]
  split
  · rename_i h
    by_cases hg : Droplet.grade e < 2*q
    · have hb := mem_Ico.mpr (And.intro h.2.2 hg)
      rw [sum_eq_single_of_mem _ hb,entry_same e f hq hb rfl h.2.1,Droplet.metric,if_pos h.1]
      intro b _ h'
      simp [entry,selector,h']
    have hz := saturated e he (le_of_not_gt hg)
    simp [entry,selector,hz]
  rename_i h
  apply sum_eq_zero
  intro b hb
  have hb' := (mem_Ico.mp hb).1
  by_cases he' : b = Droplet.grade e
  · by_cases hf : b = Droplet.grade f
    · have hd : Rim.tail (Rim.tail e) ≠ Rim.tail (Rim.tail f) :=
        fun heq ↦ h ⟨heq,he'.symm.trans hf,he' ▸ hb'⟩
      simp [Droplet.metric,hd]
    simp [entry,selector,hf]
  simp [entry,selector,he']

end Laughlin.Occupied.Print
