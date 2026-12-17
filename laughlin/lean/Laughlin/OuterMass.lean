import Laughlin.Detach
import Laughlin.OneBody

/-! # A lower bound for the outer occupation at arbitrary ambient flux -/
noncomputable section
namespace Laughlin.Rim
open MeasureTheory Finset Chart Tracer Real

/-- Scalar radial moments of the spin-q/2 orbital measure in z=v/u. -/
structure Moments (μ : Measure ℂ) (q : ℕ) : Prop where
  finite : ∀ j ≤ q, Integrable (fun t : ℂ ↦ ‖t‖^(2*j)) μ
  moment : ∀ j ≤ q, (∫ t, ‖t‖^(2*j) ∂μ) = (q.choose j : ℝ)⁻¹

variable {n q m : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

def mass (μ : Measure ℂ) (m n : ℕ) :=
  ∫ z, ‖polarWave m z‖^2 ∂configMeasure μ n

theorem removable (M : Moments μ q) (h : 3*n+m ≤ q)
    (hi : Integrable (fun z ↦ ‖polarWave m z‖^2) (configMeasure μ n))
    (i : Fin (n+1)) :
    let f := fun z : Config (n+1) ↦ ‖z i‖^(2*(3*n+m)) * ‖polarWave m (z ∘ i.succAbove)‖^2
    Integrable f (configMeasure μ (n+1)) ∧
      (∫ z, f z ∂configMeasure μ (n+1)) = (q.choose (3*n+m) : ℝ)⁻¹ * mass μ m n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) i
  have hp : MeasurePreserving (⇑e) (configMeasure μ (n+1)) (μ.prod (configMeasure μ n)) :=
    measurePreserving_piFinSuccAbove _ _
  let f := fun t : ℂ ↦ ‖t‖^(2*(3*n+m))
  let g := fun z : Config n ↦ ‖polarWave m z‖^2
  refine ⟨hp.integrable_comp_of_integrable ((M.finite _ h).mul_prod hi),?_⟩
  exact (hp.integral_comp' (fun p ↦ f p.1 * g p.2)).trans
    ((integral_prod_mul f g).trans (congrArg (· * mass μ m n) (M.moment _ h)))

theorem continuous_wave (m n) : Continuous (polarWave (k := n) m) := by
  simp_rw [show (polarWave m : Config n → ℂ) =
    (fun z ↦ (∏ i, ∏ j, if i < j then (z j-z i)^3 else 1) * ∏ i, z i^m) from
      funext (polar_eq m)]
  apply Continuous.mul
  · apply continuous_finset_prod
    intro i _
    apply continuous_finset_prod
    intro j _
    split <;> fun_prop
  apply continuous_finset_prod
  intro i _; fun_prop

theorem mass_step (M : Moments μ q) (h : 3*n+m ≤ q)
    (hi : Integrable (fun z ↦ ‖polarWave m z‖^2) (configMeasure μ n)) :
    Integrable (fun z ↦ ‖polarWave m z‖^2) (configMeasure μ (n+1)) ∧
    mass μ m (n+1) ≤ ((n:ℝ)+1)^5 * (((n:ℝ)+1) *
      ((q.choose (3*n+m) : ℝ)⁻¹ * mass μ m n)) := by
  let f := fun i (z : Config (n+1)) ↦ ‖z i‖^(2*(3*n+m)) * ‖polarWave m (z ∘ i.succAbove)‖^2
  have hf i (_ : i ∈ univ) : Integrable (f i) (configMeasure μ (n+1)) := (removable M h hi i).1
  have hg := (integrable_finset_sum univ hf).const_mul (((n:ℝ)+1)^5)
  have hk : Integrable (fun z ↦ ‖polarWave m z‖^2) (configMeasure μ (n+1)) := by
    refine hg.mono' (((continuous_wave _ _).norm.pow 2).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact detach_bound m z
  refine ⟨hk,(integral_mono hk hg (detach_bound m)).trans_eq ?_⟩
  rw [integral_const_mul,integral_finset_sum _ hf, sum_congr rfl
    (fun i _ ↦ (removable M h hi i).2),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

theorem integrable_wave (M : Moments μ q) (h : flux n m ≤ q) :
    Integrable (fun z ↦ ‖polarWave m z‖^2) (configMeasure μ n) := by
  induction n with
  | zero =>
    simp only [polar_eq,Finset.univ_eq_empty,prod_empty]
    exact integrable_const _
  | succ n ih =>
    unfold flux at h
    rw [Nat.add_sub_cancel] at h
    exact (mass_step M h (ih (by unfold flux; omega))).1

end Laughlin.Rim
