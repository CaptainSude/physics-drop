import Laughlin.Recorded
import Laughlin.FockWave

/-!
# Exchange starting from the upstream Hamiltonian

The initial wave function is given by the Laughlin polynomial. The
Hamiltonian is OpenAI's matrix plus two unit pins. The final theorem
fixes the radii and duration, leaving no hypotheses.
-/
noncomputable section
namespace Laughlin.Fock
open Occupied Filter Real
open scoped Topology

/-- The two preparations give exactly the same readouts for fixed distinct
initial pin positions, uniformly over the path after the initial instant. -/
theorem equivalence {p : ℝ → Fin 2 → ℂ} (hp : Function.Injective (p 0)) :
    ∀ᶠ N : ℕ in atTop, ∀ T a, waveRecords N p T a ↔ Lab.records N p T a := by
  obtain ⟨b,C,_,_,h⟩ := Statistics.pinned 2
  filter_upwards [h,separated hp b] with N hN hs
  intro T a
  exact (waveRecords_iff (p := p) (hN (p 0) hs).2 T a).trans (records_iff N p T a)

/-- Existence, uniqueness and a quantitative error bound in matrix coordinates. -/
theorem estimate {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, C*N ≤ T →
      (∃! x, waveRecords N (Braid.exchange r) T x) ∧
      (∃! y, waveRecords N (Braid.control r R) T y) ∧
      ∀ x y, waveRecords N (Braid.exchange r) T x →
        waveRecords N (Braid.control r R) T y →
        1/2 ≤ ‖y‖ ∧ ‖x/y - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
          C * (N/T + exp (-c * √N)) := by
  obtain ⟨c,C,hc,hC,h⟩ := Statistics.recorded hr hR
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,equivalence ((Braid.exchange_track hr hR).distinct 0),
    equivalence ((Braid.control_track hr hR).distinct 0)] with N hN he hc'
  simp only [he,hc']
  exact hN

/-- The measured amplitudes exist and their ratio tends to the exchange phase. -/
theorem exchange {r R : ℝ} (hr : 0 < r) (hR : r < R) {T : ℕ → ℝ}
    (duration : ∀ᶠ N in atTop, 0 < T N)
    (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0)) :
    ∃ x y : ℕ → ℂ,
      (∀ᶠ N in atTop, waveRecords N (Braid.exchange r) (T N) (x N) ∧
        waveRecords N (Braid.control r R) (T N) (y N) ∧ 1/2 ≤ ‖y N‖) ∧
      Tendsto (fun N ↦ x N / y N) atTop
        (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  obtain ⟨x,y,h,hl⟩ := Statistics.realized_exchange hr hR duration clock
  refine ⟨x,y,?_,hl⟩
  filter_upwards [h,equivalence ((Braid.exchange_track hr hR).distinct 0),
    equivalence ((Braid.control_track hr hR).distinct 0)] with N hN he hc
  rwa [he,hc]

/-- The phase limit holds for every pair of readouts with the specified
initial wave functions. -/
theorem exchange_limit {r R : ℝ} (hr : 0 < r) (hR : r < R) {T : ℕ → ℝ}
    (duration : ∀ᶠ N in atTop, 0 < T N)
    (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))
    {x y : ℕ → ℂ}
    (runs : ∀ᶠ N in atTop, waveRecords N (Braid.exchange r) (T N) (x N) ∧
      waveRecords N (Braid.control r R) (T N) (y N)) :
    Tendsto (fun N ↦ x N / y N) atTop
      (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  apply Statistics.recorded_limit hr hR duration clock
  filter_upwards [runs,equivalence ((Braid.exchange_track hr hR).distinct 0),
    equivalence ((Braid.control_track hr hR).distinct 0)] with N hN he hc
  exact ⟨(he _ _).mp hN.1,(hc _ _).mp hN.2⟩

/-- A closed instance. The exchange takes place on the unit circle,
the control's second pin is at 2 and the run time is N². -/
theorem unit_exchange :
    ∃ x y : ℕ → ℂ,
      (∀ᶠ N in atTop, waveRecords N (Braid.exchange 1) ((N:ℝ)^2) (x N) ∧
        waveRecords N (Braid.control 1 2) ((N:ℝ)^2) (y N) ∧ 1/2 ≤ ‖y N‖) ∧
      Tendsto (fun N ↦ x N / y N) atTop
        (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  apply exchange (T := fun N ↦ (N:ℝ)^2) zero_lt_one one_lt_two
  · filter_upwards [eventually_gt_atTop 0] with N hN
    positivity
  · have hn : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    apply (tendsto_inv_atTop_zero.comp hn).congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    change (N:ℝ)⁻¹ = N / (N:ℝ)^2
    have hp : 0 < (N:ℝ) := by positivity
    field_simp

end Laughlin.Fock
