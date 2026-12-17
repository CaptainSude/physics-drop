import Laughlin.Compactness
import Laughlin.VariationalLimit

/-! # Norm-resolvent convergence through a singular change of measure -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Forms
open scoped Topology RealInnerProductSpace

variable {Y L : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W : Y → ℝ} {F G : ℕ → Y → ℝ}
  {c D K ε : ℝ} {J : L →ₗᵢ[ℝ] Lp ℂ 2 ν}
  {Q P : ℕ → Form L (Y → ℂ)} {B : Form L (Y → ℂ)}

/-- Realization of the scalar form in a fixed symmetry sector in L².
At finite size one can use the smooth core. The last field lets one
also test on the full form domain, by closure. For the limit one can
take the whole domain as core and use the ordinary variational inequality. -/
structure Model (S : Sobolev ν m) (w : Y → ℝ) (J : L →ₗᵢ[ℝ] Lp ℂ 2 ν)
    (Q : Form L (Y → ℂ)) : Prop where
  core : ∀ f, Q.good f → S.Domain w f
  state : ∀ f, S.Domain w f → J (Q.state f) = vector ν w f
  energy : ∀ f, Q.good f → Q.energy f = S.energy w f
  domain : ∀ h f, S.Domain w f → score h (Q.state f) (S.energy w f) ≤ ⟪h,Q.R h⟫

variable [IsFiniteMeasure ν] (A : S.Green ρ p) (R : S.Rellich)
  (HF : Chain ν ρ p W c D K F) (HG : Chain ν ρ p W c D K G)
  (MP : ∀ k, Model S (F k) J (P k)) (MQ : ∀ k, Model S (G k) J (Q k))

include A R HF HG MP MQ

theorem no_gap (he : 0 < ε) (h : ℕ → L) (u : ℕ → Y → ℂ)
    (hw : ∀ k, Wins (P k) (Q k) ε (h k) (u k)) : False := by
  have hu (k) := (MP k).core _ (hw k).2.1
  have hA (k) : S.total (F k) (u k) ≤ 5 := by
    rw [(hu k).split,← vector_sq (HF.terms k) (hu k),← (MP k).state _ (hu k),
      J.norm_map,← (MP k).energy _ (hw k).2.1]
    exact (hw k).bound he.le
  obtain ⟨j,hj,v,hv,ht,E,hle,hl⟩ := compact A R HF hu hA
  have hd (k) := (HG.terms k).transportDomain hv
  apply common_limit J (v := vector ν W v) (x := fun k ↦ (P (j k)).state (u (j k)))
    (y := fun k ↦ (Q (j k)).state v) (h := h ∘ j) he (fun k ↦ (hw _).1) _
    _ _ hl ((HG.subseq hj).fixed_energy hv) hle
  · intro k
    have hw' := (hw (j k)).2.2
    rw [(MP _).energy _ (hw _).2.1] at hw'
    exact le_trans (add_le_add ((MQ _).domain _ _ (hd _)) le_rfl) hw'.le
  · apply ht.congr
    intro k
    exact ((MP _).state _ (hu _)).symm
  · apply (fixed_vector (HG.subseq hj) hv).congr
    intro k
    exact ((MQ _).state _ (hd _)).symm

theorem eventually_no_gap (he : 0 < ε) :
    ∀ᶠ k in atTop, ¬ ∃ h u, Wins (P k) (Q k) ε h u := by
  by_contra h
  have hf : ∃ᶠ k in atTop, ∃ v u, Wins (P k) (Q k) ε v u := h
  obtain ⟨j,hj,hj'⟩ := exists_seq_forall_of_frequently hf
  choose v u hw using hj'
  exact no_gap A R (HF.reindex hj) (HG.reindex hj) (P := P ∘ j) (Q := Q ∘ j)
    (fun k ↦ MP _) (fun k ↦ MQ _) he v u hw

theorem compare :
    Tendsto (fun k ↦ ‖(P k).R - (Q k).R‖) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h ↦ Eventually.of_forall fun _ ↦ h.trans_le (norm_nonneg _),?_⟩
  intro ε hε
  have hp := half_pos hε
  filter_upwards [eventually_no_gap A R HF HG MP MQ hp,
    eventually_no_gap A R HG HF MQ MP hp] with k h₁ h₂
  exact (two_sided hp.le h₁ h₂).trans_lt (half_lt_self hε)

omit HG MQ in
theorem scalar_limit (MB : Model S W J B) :
    Tendsto (fun k ↦ ‖(P k).R - B.R‖) atTop (𝓝 0) :=
  compare A R HF HF.fixed MP (Q := fun _ ↦ B) (fun _ ↦ MB)

end Laughlin.Weighted
