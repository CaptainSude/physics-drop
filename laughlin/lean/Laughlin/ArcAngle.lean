import Laughlin.ArcPhase

/-! # The Berry integral for one spinor -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}
open Chart Braid MeasureTheory Complex
variable {a b : ℝ → Pair} {t : ℝ} {p : ℝ → ℂ} {j : WithTop ℕ∞}

def rate (a : ℝ → Pair) (t : ℝ) := -(br (a t) (deriv a t)).im
def action (a : ℝ → Pair) (t : ℝ) := ∫ s in (0:ℝ)..t, rate a s
def unit (a : ℝ → Pair) (t : ℝ) := phase (action a t)
def parallel (a : ℝ → Pair) (t : ℝ) := unit a t • a t

theorem unit_norm (a : ℝ → Pair) (t : ℝ) : ‖unit a t‖ = 1 := phase_norm _

theorem rate_smooth (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (rate a) :=
  (imCLM.contDiff.comp (smooth_pair (ha.of_le (show 1 ≤ (2:WithTop ℕ∞) by norm_num))
    ((contDiff_succ_iff_deriv (n:=1)).mp ha).2.2)).neg

theorem action_deriv (ha : ContDiff ℝ 2 a) (t : ℝ) :
    HasDerivAt (action a) (rate a t) t := by
  have h := (rate_smooth ha).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem action_smooth (ha : ContDiff ℝ 2 a) : ContDiff ℝ 2 (action a) := by
  refine (contDiff_succ_iff_deriv (n:=1)).mpr ⟨fun t ↦
    (action_deriv ha t).differentiableAt,by simp,?_⟩
  rw [show deriv (action a) = rate a from funext fun t ↦ (action_deriv ha t).deriv]
  exact rate_smooth ha

theorem parallel_smooth (ha : ContDiff ℝ 2 a) : ContDiff ℝ 2 (parallel a) := by
  have h : ContDiff ℝ 2 (unit a) :=
    ((ofRealCLM.contDiff.comp (action_smooth ha)).mul contDiff_const).cexp
  exact contDiff_pi.mpr fun i ↦ h.mul (contDiff_pi.mp ha i)

theorem unit_deriv (ha : ContDiff ℝ 2 a) (t : ℝ) :
    HasDerivAt (unit a) (unit a t * (rate a t * I)) t :=
  ((action_deriv ha t).ofReal_comp.mul_const I).cexp

end Laughlin.Spin.Arc
