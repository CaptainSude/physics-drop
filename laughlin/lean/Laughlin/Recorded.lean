import Laughlin.PaceLimit
import Laughlin.FullWinding
import Laughlin.PinnedSpectrum
import Laughlin.FractionalCharge

/-!
# Exchange of two Laughlin quasiholes gives a phase of π/3

Both experiments start in normalized zero modes and solve the finite
Schrödinger equation. The statements below refer directly to solutions,
so no choice of a default amplitude enters the theorem.
-/

noncomputable section
namespace Laughlin.Statistics
open Occupied Filter Real
open scoped Topology

variable {r R : ℝ} (hr : 0 < r) (hR : r < R)
include hr hR

/-- Uniform estimate for the two actual return amplitudes. The factor
C controls both the onset in run time and the error. -/
theorem recorded :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, C*N ≤ T →
      (∃! x, Lab.records N (Braid.exchange r) T x) ∧
      (∃! y, Lab.records N (Braid.control r R) T y) ∧
      ∀ x y, Lab.records N (Braid.exchange r) T x →
        Lab.records N (Braid.control r R) T y →
        1/2 ≤ ‖y‖ ∧ ‖x/y - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
          C * (N/T + exp (-c * √N)) := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform hr hR
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [measured hr hR,h,eventually_gt_atTop 0] with N hm hn hp
  intro T ht
  obtain ⟨he,hb⟩ := hm T (lt_of_lt_of_le (by positivity) ht)
  refine ⟨he,hb,fun x y hx hy ↦ ?_⟩
  have hu := hn T ht
  rwa [Lab.value he hx,Lab.value hb hy] at hu

/-- Every sequence of such experiments has the stated limit. -/
theorem recorded_limit {T : ℕ → ℝ}
    (duration : ∀ᶠ N in atTop, 0 < T N)
    (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))
    {x y : ℕ → ℂ}
    (runs : ∀ᶠ N in atTop, Lab.records N (Braid.exchange r) (T N) (x N) ∧
      Lab.records N (Braid.control r R) (T N) (y N)) :
    Tendsto (fun N ↦ x N / y N) atTop
      (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  apply (exchange hr hR duration clock).congr'
  filter_upwards [measured hr hR,duration,runs] with N hm ht ht'
  obtain ⟨he,hb⟩ := hm (T N) ht
  rw [Lab.exchange,Lab.control,Lab.value he ht'.1,Lab.value hb ht'.2]

/-- In particular the limiting experiment can be realized. Only the radii
and the duration schedule are supplied. The witnesses are measurements
for every sufficiently large particle number. -/
theorem realized_exchange {T : ℕ → ℝ}
    (duration : ∀ᶠ N in atTop, 0 < T N)
    (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0)) :
    ∃ x y : ℕ → ℂ,
      (∀ᶠ N in atTop, Lab.records N (Braid.exchange r) (T N) (x N) ∧
        Lab.records N (Braid.control r R) (T N) (y N) ∧ 1/2 ≤ ‖y N‖) ∧
      Tendsto (fun N ↦ x N / y N) atTop
        (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  refine ⟨Lab.exchange r T, Lab.control r R T, ?_, exchange hr hR duration clock⟩
  obtain ⟨_,_,_,_,he⟩ := accuracy hr hR duration clock
  filter_upwards [measured hr hR,duration,he] with N hu ht hn
  obtain ⟨hx,hy⟩ := hu (T N) ht
  refine ⟨?_,?_,hn.1⟩
  · obtain ⟨x,hx'⟩ := hx.exists
    rwa [Lab.exchange,Lab.value hx hx']
  · obtain ⟨y,hy'⟩ := hy.exists
    rwa [Lab.control,Lab.value hy hy']

end Laughlin.Statistics
