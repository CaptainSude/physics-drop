import Laughlin.AngularInteraction

/-!
# The derivative of the spherical two-hole interaction

On each closed angular range away from coincidence the error is
exponentially small in the radius. The statement includes the antipode.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter Finset
open scoped ENNReal Topology
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a x : X} {θ δ : ℝ} {p : ℂ} {γ : ℝ → X} {N : ℕ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Meridian.estimate (h : Meridian B a γ) {r E : ℝ}
    (hs : 0 < sin (θ/2)) (H : Observed B N ![a,γ θ] r E) :
    ∃ e, |e| ≤ √N*E ∧ HasDerivAt (fun u ↦ interaction μ d N a (γ u))
      (-(Real.cot (θ/2))/3 + e) θ := by
  obtain ⟨e,he,hb⟩ := H.slope 1 γ 1 h.unit θ rfl
  rw [one_mul] at hb
  have hu (u : ℝ) : Function.update ![a,γ θ] 1 (γ u) = ![a,γ u] := by
    funext i
    fin_cases i <;> simp
  simp_rw [hu] at he
  simp_rw [interaction_eq B N a]
  refine ⟨e,hb,(((he.add_const (offset μ d N a)).sub
    ((h.differential hs).div_const 3))).congr_deriv ?_⟩
  rw [cot_eq_cos_div_sin]; ring

theorem Systems.cotangent (S : Systems B 2) (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ a γ, Meridian B a γ → ∀ θ : ℝ, δ ≤ sin (θ/2) →
      ∃ e : ℝ, |e| ≤ C*exp (-c*√N) ∧
        HasDerivAt (fun t ↦ interaction μ d N a (γ t)) (-cot (θ/2)/3+e) θ := by
  obtain ⟨Q⟩ := S.uniform_screening
  have hp := mul_pos Q.rate hd
  refine ⟨Q.c*δ/2,Q.C*powerCost (Q.c*δ) 1,half_pos hp,mul_pos Q.cost (powerCost_pos hp _),?_⟩
  filter_upwards [Q.fixed hd hu] with N hN
  intro a γ h θ ht
  have h₀ := hd.trans_le ht
  have hA := two_apart (δ := δ) (a := a) (x := γ θ) B.area
    (by rw [h.distance,abs_of_pos h₀]; exact ht)
  obtain ⟨e,he,hd'⟩ := h.estimate h₀ (hN _ hA)
  refine ⟨e,he.trans ?_,hd'⟩
  rw [mul_comm (√N),mul_assoc,mul_assoc]
  simpa using mul_le_mul_of_nonneg_left (reserve hp (Real.sqrt_nonneg (N:ℝ)) le_rfl 1) Q.cost.le

end Laughlin.Transport
