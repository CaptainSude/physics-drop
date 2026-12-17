import Laughlin.LinkGap
import Laughlin.LabCompare
import Laughlin.BallSphere

/-!
# The exchange phase of two Laughlin quasiholes is π/3

LinkGap proves the full-Fock-space inequality. LabEquation defines the
observables independently of it.
In particular the theorem does not take a sequence of systems, gaps for
pinned operators, a parallel lift, solutions or screening estimates as inputs.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied MeasureTheory Filter Real
open scoped Topology
variable {r R : ℝ} {T : ℕ → ℝ}
  (hr : 0 < r) (hR : r < R)
  (duration : ∀ᶠ N in atTop, 0 < T N)
  (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))
include hr hR

/-- For every positive duration the two values in the conclusion are genuine,
unique Schrödinger return amplitudes once N is large enough. -/
theorem measured : ∀ᶠ N in atTop, ∀ t : ℝ, 0 < t →
    (∃! a, Lab.records N (Braid.exchange r) t a) ∧
    (∃! a, Lab.records N (Braid.control r R) t a) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  let g := Source.bulk
  filter_upwards [Lab.eventual_unique D Globe.pole g (Braid.exchange_track hr hR),
    Lab.eventual_unique D Globe.pole g (Braid.control_track hr hR)] with N he hc
  exact fun t ht ↦ ⟨he t ht,hc t ht⟩

include duration clock

theorem accuracy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, 1/2 ≤ ‖Lab.control r R T N‖ ∧
      ‖Lab.exchange r T N / Lab.control r R T N - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
        C * (N/T N + exp (-c * √N)) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  let g := Source.bulk
  obtain ⟨c,C,hc,hC,he⟩ := Occupied.accuracy D Globe.pole g hr hR duration clock
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [Lab.comparison D Globe.pole g hr hR duration,he] with N hn hN
  rwa [hn.1,hn.2]

theorem exchange :
    Tendsto (fun N ↦ Lab.exchange r T N / Lab.control r R T N) atTop
      (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  let g := Source.bulk
  apply (Occupied.exchange D Globe.pole g hr hR duration clock).congr'
  filter_upwards [Lab.comparison D Globe.pole g hr hR duration] with N hn
  rw [hn.1,hn.2]

end Laughlin.Statistics
