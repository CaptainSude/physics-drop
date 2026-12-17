import Laughlin.Duality
import Laughlin.Fatou

/-! # Lower semicontinuity without a weighted Rellich hypothesis -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Real Finset Motion
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W b : Y → ℝ} {w : ℕ → Y → ℝ}
  {u : ℕ → Y → ℂ} {v : Y → ℂ} {c D K M E : ℝ}

def GradLimit (S : Sobolev ν m) (u : ℕ → Y → ℂ) (v : Y → ℂ) :=
  ∀ b : Y → ℝ, Measurable b → (∃ M : ℝ, ∀ x, |b x| ≤ M) →
    Tendsto (fun j ↦ ∫ x, b x * pairing (S.d v x) (S.d (u j) x) ∂ν)
      atTop (𝓝 (∫ x, b x * norms (S.d v x) ∂ν))

variable (H : Chain ν ρ p W c D K w) (hu : ∀ j, S.Domain (w j) (u j)) (hv : S.h1 v)
include H hu hv

theorem below_truncation (hd : GradLimit S u v)
    (he : Tendsto (fun j ↦ S.energy (w j) (u j)) atTop (𝓝 E))
    (hm : Measurable b) (hb : ∀ x, |b x| ≤ M) (hp : ∀ x, 0 ≤ b x)
    (hle : ∀ x, b x ≤ W x) :
    ∫ x, b x * norms (S.d v x) ∂ν ≤ E := by
  obtain ⟨h₁,h₂,h₃⟩ := H.reciprocal hm hb (S.grad hv) (fun _ ↦ norms_nn _)
  have hl := (hd b hm ⟨M,hb⟩).const_mul 2
  have h := le_of_tendsto_of_tendsto' hl (he.add h₃) (fun j ↦ by
    have hi := pair_int (hu j).regular hv hm hb
    rw [energy,← integral_const_mul,← integral_add (hu j).grad (h₁ j)]
    apply integral_mono (hi.const_mul _) ((hu j).grad.add (h₁ j))
    exact fun x ↦ pair_dual _ _ ((H.terms j).positive x) (hp x))
  have hi' := weighted_integrable (S.grad hv) hm ⟨M,hb⟩
  have hr : (∫ x, b x^2 / W x * norms (S.d v x) ∂ν) ≤
      ∫ x, b x * norms (S.d v x) ∂ν := by
    apply integral_mono h₂ hi'
    intro x
    apply mul_le_mul_of_nonneg_right _ (norms_nn _)
    rw [div_le_iff₀ (H.reference.positive x),sq]
    exact mul_le_mul_of_nonneg_left (hle x) (hp x)
  linarith only [h,hr]

theorem lower_energy (hd : GradLimit S u v)
    (he : Tendsto (fun j ↦ S.energy (w j) (u j)) atTop (𝓝 E)) :
    Integrable (fun x ↦ W x * norms (S.d v x)) ν ∧ S.energy W v ≤ E := by
  let b := fun (j : ℕ) (x : Y) ↦ min (W x) (j:ℝ)
  have bm (j) : Measurable (b j) := H.reference.meas.min measurable_const
  have bn (j x) : 0 ≤ b j x := le_min (H.reference.positive x).le (Nat.cast_nonneg _)
  have hb (j x) : |b j x| ≤ (j : ℝ) := by rw [abs_of_nonneg (bn _ _)]; exact min_le_right ..
  refine inherit_bound (g := fun j x ↦ b j x * norms (S.d v x))
    (H.reference.meas.mul (S.dmeas' hv)) (fun x ↦ mul_nonneg (H.reference.positive x).le (norms_nn _))
    (fun j ↦ weighted_integrable (S.grad hv) (bm j) ⟨_,hb j⟩)
    (fun j x ↦ mul_nonneg (bn j x) (norms_nn _)) ?_
    (fun j ↦ below_truncation H hu hv hd he (bm j) (hb j) (bn j) (fun _ ↦ min_le_left ..))
  apply Eventually.of_forall
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (W x))] with j hj
  simp only [b,min_eq_left hj]

theorem lower_mass (h : ∀ j, mass (ν := ν) (w j) (u j) ≤ M)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun j ↦ u j x) atTop (𝓝 (v x))) :
    Integrable (fun x ↦ W x * ‖v x‖^2) ν ∧ mass (ν := ν) W v ≤ M := by
  refine inherit_bound (g := fun j x ↦ w j x * ‖u j x‖^2)
    (H.reference.meas.mul ((S.meas hv).norm.pow_const 2))
    (fun x ↦ mul_nonneg (H.reference.positive x).le (sq_nonneg _))
    (fun j ↦ (hu j).state) (fun j x ↦ mul_nonneg ((H.terms j).positive x).le (sq_nonneg _)) ?_ h
  filter_upwards [H.conv,hl] with x hw hx
  exact hw.mul (hx.norm.pow 2)

end Laughlin.Weighted.Sobolev
