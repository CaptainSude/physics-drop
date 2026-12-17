import Laughlin.SwapCopies

/-! # An empty strip in every low-degree monomial -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {Z : Fin (k+1) → Ω × Ω → ℝ} {V : Ω × Ω → ℝ}
  {p : Fin k → Ω → Ω → Prop} {q : Fin k → Ω → Ω → Prop}

theorem empty_strip (hj : j < k) (w : Fin j → Fin (k+1)) :
    ∃ i : Fin k, ∀ z, w z ≠ i.castSucc := by
  by_contra! h
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y he
    have h' := congrArg w he
    rw [hf,hf] at h'
    exact Fin.ext (congrArg (@Fin.val (k+1)) h')
  have h' := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin,Fintype.card_fin] at h'
  omega

theorem Test.product {ι : Type*} {X : ι → Ω → ℝ} (s : Finset ι) (ha : 0 ≤ a)
    (hf : ∀ i ∈ s, Test L a (X i)) :
    Test L (a^s.card) (fun x ↦ ∏ i ∈ s, X i x) := by
  refine ⟨Finset.measurable_prod _ (fun i hi ↦ (hf i hi).meas),pow_nonneg ha _,?_,?_⟩
  · intro x
    rw [Finset.abs_prod]
    exact (prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ (hf i hi).bound x)).trans_eq
      (Finset.prod_const _)
  intro x y he
  exact prod_congr rfl (fun i hi ↦ (hf i hi).localize x y he)

/-- There are k candidate gaps. Strip k is the exterior, and is only used
on the outer side. F is the test difference including both core weights. -/
structure Strips (p q : Fin k → Ω → Ω → Prop) (F : Ω × Ω → ℝ)
    (Z : Fin (k+1) → Ω × Ω → ℝ) (a b : ℝ) : Prop where
  pos : 1 ≤ a
  size : 1 ≤ b
  base : ∀ i, ∃ H J, Test (twice (p i)) a H ∧ (∀ x, H x.swap = -H x) ∧
    Test (twice (q i)) a J ∧ ∀ x, F x = H x*J x
  inside : ∀ i z, z < i.castSucc → Test (twice (p i)) b (Z z) ∧ ∀ x, Z z x.swap = Z z x
  outside : ∀ i z, i.castSucc < z → Test (twice (q i)) b (Z z)

def monoTerm (F : Ω × Ω → ℝ) (Z : Fin (k+1) → Ω × Ω → ℝ)
    (w : Fin j → Fin (k+1)) (x : Ω × Ω) := F x * ∏ i, Z (w i) x

end Laughlin.Swap

