import Laughlin.BareSample

/-! # Exchange from a common static sample, for arbitrary solutions of the lab equations -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics Braid Filter Real
open scoped RealInnerProductSpace Topology

attribute [local instance] Sample.normed Sample.inner Sample.finite
  Sample.measX Sample.measΘ Sample.probX Sample.probΘ

/-- Only the fixed representation, the two initial value equations,
and the measured complex amplitudes enter this specification. -/
def Comparison (r b K : ℝ) (T : ℕ → ℝ) (x y : ℕ → ℂ) :=
  ∀ᶠ n : ℕ in atTop, 0 < T (n+2) ∧ ∃ U : Sample (n+2) 2, Single U.T K ∧
    U.record (Braid.exchange r) (T (n+2)) (x (n+2)) ∧
    U.record (control r b) (T (n+2)) (y (n+2))

namespace Comparison
variable {r b K : ℝ} {T : ℕ → ℝ} {x y : ℕ → ℂ}
  (H : Comparison r b K T x y) (hr : 0 < r) (hb : r < b)
  (clock : Tendsto (fun n : ℕ ↦ (n:ℝ)/T n) atTop (𝓝 0))
include H hr hb

theorem runs : Runs r b K T x y := by
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn h
  obtain ⟨ht,U,hs,he,hc⟩ := hn
  obtain ⟨P,hP⟩ := U.run hs (exchange_track hr hb) ht (by omega) he
  obtain ⟨Q,hQ⟩ := U.run hs (control_track hr hb) ht (by omega) hc
  exact ⟨P,Q,hP,hQ⟩

include clock
theorem accuracy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, 1/2 ≤ ‖y n‖ ∧
      ‖x n / y n - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
        C * (n/T n + exp (-c * √n)) :=
  (H.runs hr hb).accuracy hr hb clock

theorem exchange :
    Tendsto (fun n ↦ x n / y n) atTop (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) :=
  (H.runs hr hb).exchange hr hb clock

end Comparison
end Laughlin.Transport.Assembly
