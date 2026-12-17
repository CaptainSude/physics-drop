import Laughlin.SphericalPair

/-!
# The spherical two-point insertion free energy

For expectation in the unperturbed gas, the definition below is
log(E(Hₐ Hₓ)/(E(Hₐ) E(Hₓ))). The four partition functions have the
same electron count. The reference point can lie at either pole.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter Finset
open scoped ENNReal Topology
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a x : X} {θ δ : ℝ} {p : ℂ} {γ : ℝ → X} {N : ℕ}

def interaction (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (a x : X) :=
  log ((Z μ d N ![a,x] * Z μ d N (fun _ : Fin 0 ↦ a)) /
    (Z μ d N (fun _ : Fin 1 ↦ a) * Z μ d N (fun _ : Fin 1 ↦ x)))

def offset (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (a : X) :=
  log (Z μ d N (fun _ : Fin 0 ↦ a)) - 2*log (Z μ d N (fun _ : Fin 1 ↦ a))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem interaction_eq (B : Axes μ d R) (N : ℕ) (a x : X) :
    interaction μ d N a x =
      correction μ d N ![a,x] + offset μ d N a - log (d a x ^ 2)/3 := by
  have hw : log (weight (matrix d ![a,x])) = -log (d a x ^ 2)/3 := by
    simp [weight,Fin.sum_univ_two,matrix,B.area.symm x a,log_pow]
    ring
  rw [interaction,Z_single B N 1 a x,log_div
    (mul_ne_zero (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne')
    (mul_ne_zero (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne'),
    log_mul (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne',
    log_mul (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne',correction,offset,hw]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem two_apart (G : SphereArea μ d) (ha : δ ≤ d a x) : Apart d δ ![a,x] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [G.symm x a]

def Meridian (B : Axes μ d R) (a : X) (γ : ℝ → X) :=
  ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ : ℝ, ray B a p (θ/2) (γ θ)

namespace Meridian

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem exists_path (H : Full B) (a : X) : ∃ γ, Meridian B a γ := by
  choose f hf using fun t : ℝ ↦ H.point a (t/2) (norm_one (α := ℂ))
  exact ⟨f,1,norm_one,hf⟩

variable (h : Meridian B a γ)
include h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem distance (u : ℝ) : d a (γ u) = |sin (u/2)| := by
  obtain ⟨p,hp,hg⟩ := h
  rw [represents.level (hg u),norm_mul,hp,mul_one,Complex.norm_real,Real.norm_eq_abs]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem unit : moving B γ 1 := by
  obtain ⟨p,hp,hg⟩ := h
  have hd t := (hasDerivAt_id' t).div_const (2:ℝ)
  have hu (t : ℝ) : |(1:ℝ)/2| ≤ 1/2 := by norm_num
  have hh := meridianCurve hp hg hd hu
  rw [show 2*(1/2:ℝ) = 1 by norm_num] at hh
  exact ⟨a,⟨hh⟩⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem differential (hs : 0 < sin (θ/2)) :
    HasDerivAt (fun u ↦ log (d a (γ u)^2)) (cos (θ/2)/sin (θ/2)) θ := by
  simp_rw [h.distance,sq_abs,log_pow]
  have h₁ := ((((hasDerivAt_id' θ).div_const (2:ℝ)).sin).log hs.ne').const_mul (↑(2:ℕ):ℝ)
  exact h₁.congr_deriv (by push_cast; ring)

end Meridian
end Laughlin.Transport
