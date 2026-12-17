import Laughlin.ArcOccupation

/-! # Summing local speed estimates and adding a constant bulk Hamiltonian -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Chart Finset Real Set
variable {q n m : ℕ} {M L B : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : ℝ → Config m} {O : ℂ → Op E}

theorem Rates.total {F : Fin m → ℝ → Op E} {b c : Fin m → ℝ}
    (h : ∀ i, Rates (F i) (b i) (c i)) (H : Op E) :
    Rates (fun t ↦ H + ∑ i, F i t) (∑ i, b i) (∑ i, c i) := by
  have h₁ t : HasDerivAt (fun t ↦ H + ∑ i, F i t) (∑ i, deriv (F i) t) t :=
    (HasDerivAt.fun_sum (A := F) fun i _ ↦ ((h i).once t).hasDerivAt).const_add _
  have hd : deriv (fun t ↦ H + ∑ i, F i t) = fun t ↦ ∑ i, deriv (F i) t :=
    funext fun t ↦ (h₁ t).deriv
  have h₂ t : HasDerivAt (fun t ↦ ∑ i, deriv (F i) t) (∑ i, deriv (deriv (F i)) t) t :=
    HasDerivAt.fun_sum (A := fun i ↦ deriv (F i)) fun i _ ↦ ((h i).twice t).hasDerivAt
  refine ⟨fun t ↦ (h₁ t).differentiableAt,?_,?_,?_⟩
  · rw [hd]; exact fun t ↦ (h₂ t).differentiableAt
  · intro t ht
    rw [hd]
    exact (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ (h i).speed t ht)
  intro t ht
  rw [hd,(h₂ t).deriv]
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ (h i).accel t ht)

theorem Rates.weaken {F : ℝ → Op E} {b c : ℝ} (h : Rates F b c)
    (hm : b ≤ M) (hl : c ≤ L) : Rates F M L :=
  ⟨h.once,h.twice,fun s hs ↦ (h.speed s hs).trans hm,fun s hs ↦ (h.accel s hs).trans hl⟩

end Laughlin.Spin.Arc
