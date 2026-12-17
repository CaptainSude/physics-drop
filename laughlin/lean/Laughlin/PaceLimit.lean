import Laughlin.PaceUniform

/-! # The joint limit for fixed C² angular clocks -/
noncomputable section
namespace Laughlin.Statistics
open Occupied MeasureTheory Filter Real Braid Dynamics Transport
open scoped Topology
variable {r b B : ℝ} {f g : ℝ → ℝ} {d : Direction}
  (hr : 0 < r) (hb : r < b)
include hr hb

theorem timed_exchange {T : ℕ → ℝ}
    (duration : ∀ᶠ N in atTop, 0 < T N)
    (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))
    (df : d.endpoints f) (dg : d.endpoints g) (pf : Timing f) (pg : Timing g) :
    Tendsto (fun N ↦ Lab.amplitude N (Braid.exchange r ∘ f) (T N) /
      Lab.amplitude N (Braid.control r b ∘ g) (T N)) atTop (𝓝 d.target) := by
  obtain ⟨B,_,pe,pc⟩ := pf.both pg
  obtain ⟨c,C,hc,hC,hh⟩ := timed_accuracy hr hb B
  have hu : Tendsto (fun n : ℕ ↦ C * ((n:ℝ)/T n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul clock
  have he := (exp_fall hc C).comp growing_radius
  have hv := hu.add he
  rw [add_zero] at hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hv
  filter_upwards [duration,hh,hu.eventually_le_const zero_lt_one] with N ht hN hl
  rw [← mul_div_assoc,div_le_iff₀ ht,one_mul] at hl
  simpa only [mul_add,Function.comp_apply] using
    (hN _ hl d f g pe pc df dg).2

theorem uniform :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, C*N ≤ T →
      1/2 ≤ ‖Lab.amplitude N (Braid.control r b) T‖ ∧
      ‖Lab.amplitude N (Braid.exchange r) T / Lab.amplitude N (Braid.control r b) T -
        Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤ C * (N/T + exp (-c * √N)) := by
  have hi : Timing id := ⟨contDiff_id,Set.mapsTo_id _⟩
  obtain ⟨B,p⟩ := hi.bounded
  obtain ⟨c,C,hc,hC,hh⟩ := timed_accuracy hr hb B
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hh] with N hN
  exact fun T ht ↦ hN T ht .positive id id p p ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

end Laughlin.Statistics
