import Laughlin.Experiment

/-!
# The measured fractional exchange phase

x and y are the two return amplitudes. The same macroscopic track
radius r is used in both runs. The control's spectator is at R>r.
The exponent and constants in the bound are independent of N and T.
-/
noncomputable section
namespace Laughlin
open MeasureTheory Real Braid Transport Dynamics Filter
open scoped Topology
attribute [local instance] Experiment.normed Experiment.inner Experiment.finite

/-- Sizes use N = n+2 in Experiment. Experiments need only be
supplied for all sufficiently large N. -/
def Protocol (r R K : ℝ) (T : ℕ → ℝ) (x y : ℕ → ℂ) :=
  ∀ᶠ n : ℕ in atTop,
    ∃ (e : Experiment n (exchange r) K (T (n+2))) (c : Experiment n (control r R) K (T (n+2))),
      x (n+2) = e.amplitude ∧ y (n+2) = c.amplitude

variable {r R K : ℝ} {T : ℕ → ℝ} {x y : ℕ → ℂ}
  (hr : 0 < r) (hR : r < R) (hk : 1 ≤ K) (H : Protocol r R K T x y)

namespace Protocol
include H

theorem positive : ∀ᶠ n : ℕ in atTop, 0 < T n := by
  obtain ⟨k,h⟩ := eventually_atTop.mp H
  refine eventually_atTop.mpr ⟨k+2,fun n hn ↦ ?_⟩
  obtain ⟨e,_⟩ := h (n-2) (by omega)
  simpa only [Nat.sub_add_cancel (show 2 ≤ n by omega)] using e.evolution.pos

include hr hR hk

theorem calibrate : ∃ Q : Design 2, matched r R hk Q.a Q.C T x y := by
  obtain ⟨Q,hq,hl⟩ := Design.exists_for 2 (clearance_pos hr hR) (max (24*r) 3072)
  obtain ⟨hc,hu⟩ := max_le_iff.mp hl
  obtain ⟨k,h⟩ := eventually_atTop.mp H
  refine ⟨Q,eventually_atTop.mpr ⟨k+2,fun n hn ↦ ?_⟩⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  intro ha
  obtain ⟨e,c,he,hc'⟩ := h j (by omega)
  exact ⟨e.run (exchange_track hr hR) Q hq hc hu hk ha,
    c.run (control_track hr hR) Q hq hc hu hk ha,he,hc'⟩

variable (clock : Tendsto (fun n : ℕ ↦ (n:ℝ)/T n) atTop (𝓝 0))
include clock

theorem accuracy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, 1/2 ≤ ‖y n‖ ∧
      ‖x n / y n - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
        C * (n/T n + exp (-c * √n)) := by
  obtain ⟨Q,h⟩ := H.calibrate hr hR hk
  let c := exponentRate K Q.a
  let a := 4 * timeCost (cost K 2) Q.C
  let b := 2 * expCost K Q.a Q.C
  let C := 1+|a|+|b|
  have ha : a ≤ C := by unfold C; linarith only [le_abs_self a,abs_nonneg b]
  have hb : b ≤ C := by unfold C; linarith only [le_abs_self b,abs_nonneg a]
  refine ⟨c,C,rate_pos hk Q.positive,by unfold C; positivity,?_⟩
  filter_upwards [exponential_exchange hr hR hk Q.positive Q.large h clock,H.positive] with n hn ht
  rw [mul_add C]
  exact ⟨hn.1,hn.2.trans (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
    (mul_le_mul_of_nonneg_right hb (exp_pos _).le))⟩

theorem exchange :
    Tendsto (fun n ↦ x n / y n) atTop (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  obtain ⟨Q,h⟩ := H.calibrate hr hR hk
  exact exchange_limit hr hR hk Q.positive Q.large h clock

end Protocol
end Laughlin
