import Laughlin.Realization
import Laughlin.LowerEnergy

/-! # Collective compactness of the weighted graph balls -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Set Function Real Motion Sobolev
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W w : Y → ℝ} {F : ℕ → Y → ℝ}
  {c D K A : ℝ} {u v : Y → ℂ}

theorem Chain.reindex (H : Chain ν ρ p W c D K F) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Chain ν ρ p W c D K (F ∘ j) :=
  ⟨H.space,H.reference,fun k ↦ H.terms (j k),
    H.conv.mono fun _ ht ↦ ht.comp hj⟩

theorem Window.mass_nn (H : Window ν ρ p W c D K w) (u : Y → ℂ) :
    0 ≤ mass (ν := ν) w u := integral_nonneg fun _ ↦ mul_nonneg (H.positive _).le (sq_nonneg _)

theorem Window.energy_nn (H : Window ν ρ p W c D K w) (S : Sobolev ν m) (u : Y → ℂ) :
    0 ≤ S.energy w u := integral_nonneg fun _ ↦ mul_nonneg (H.positive _).le (norms_nn _)

/-- A uniformly bounded sequence has a strongly convergent transported
subsequence. The limiting energy can only decrease. There is no condition
on behavior at the diagonals in the conclusion. -/
theorem compact [IsFiniteMeasure ν] (P : S.Green ρ p) (R : S.Rellich)
    (H : Chain ν ρ p W c D K F) {a : ℕ → Y → ℂ}
    (hu : ∀ k, S.Domain (F k) (a k)) (hA : ∀ k, S.total (F k) (a k) ≤ A) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ v, S.Domain W v ∧
    Tendsto (fun k ↦ vector ν (F (j k)) (a (j k))) atTop (𝓝 (vector ν W v)) ∧
    ∃ E, S.energy W v ≤ E ∧ Tendsto (fun k ↦ S.energy (F (j k)) (a (j k))) atTop (𝓝 E) := by
  have hm (k) : mass (ν := ν) (F k) (a k) ≤ A := by
    apply le_trans _ (hA k)
    rw [(hu k).split]
    exact le_add_of_nonneg_right ((H.terms k).energy_nn _ _)
  have he (k) : S.energy (F k) (a k) ∈ Icc 0 A := by
    refine ⟨(H.terms k).energy_nn _ _,le_trans ?_ (hA k)⟩
    rw [(hu k).split]
    exact le_add_of_nonneg_left ((H.terms k).mass_nn _)
  obtain ⟨E,_,l,hl,hE⟩ := isCompact_Icc.tendsto_subseq he
  obtain ⟨i,hi,v,hv,hstrong,hae,hd⟩ := R (a ∘ l) (A/c) (fun k ↦ (hu _).regular)
    (fun k ↦ (H.terms _).unweighted (hu _) (hA _))
  let j := l ∘ i
  have hj := hl.comp hi
  have hE' : Tendsto (fun k ↦ S.energy (F (j k)) (a (j k))) atTop (𝓝 E) :=
    hE.comp hi.tendsto_atTop
  have h₁ := lower_mass (H.subseq hj) (u := a ∘ j) (fun k ↦ hu _) hv (fun k ↦ hm _) hae
  have h₂ := lower_energy (H.subseq hj) (u := a ∘ j) (fun k ↦ hu _) hv hd hE'
  have hv' : S.Domain W v := ⟨hv,h₁.1,h₂.1⟩
  exact ⟨j,hj,v,hv',strong_vector (H.subseq hj) P (a := a ∘ j)
    (fun k ↦ hu _) hv' (fun k ↦ hA _) hstrong,E,h₂.2,hE'⟩

end Laughlin.Weighted
