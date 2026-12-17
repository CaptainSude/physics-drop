import Laughlin.PaceRound

/-!
# Uniform exchange for independently timed runs in either orientation

Both clocks can depend on N and T. B bounds the first two derivatives.
The constants and the threshold in N are independent of both clocks.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied MeasureTheory Filter Real Braid Dynamics Transport
open scoped Topology
variable {r b B : ℝ} {f g : ℝ → ℝ} {d : Direction}
  (hr : 0 < r) (hb : r < b)
include hr hb
open Orbital.Vacancy (constant positive)

omit hr hb in
theorem slow {a C N T : ℝ} (hc : 0 < C) (ha : 2*a ≤ C)
    (hn : 0 < N) (ht : C*N ≤ T) : 0 < T ∧ a*(N/T) ≤ 1/2 := by
  have hp := (mul_pos hc hn).trans_le ht
  refine ⟨hp,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [ht,mul_le_mul_of_nonneg_right ha hn.le]

theorem timed_accuracy (B : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, C*N ≤ T →
    ∀ (d : Direction) (f g : ℝ → ℝ), Pace B f → Pace B g → d.endpoints f → d.endpoints g →
      1/2 ≤ ‖Lab.amplitude N (Braid.control r b ∘ g) T‖ ∧
      ‖Lab.amplitude N (Braid.exchange r ∘ f) T /
        Lab.amplitude N (Braid.control r b ∘ g) T - d.target‖ ≤
          C * (N/T + exp (-c * √N)) := by
  obtain ⟨Q,hQ⟩ := trials hr hb
  let c := exponentRate constant Q.a
  let a := timeCost (cost constant 2) (dilation B Q.C)
  let w := expCost constant Q.a Q.C
  let C := 1 + 4*|a| + 2*|w|
  have hc : 0 < c := rate_pos positive Q.positive
  have hC : 0 < C := by unfold C; positivity
  have ha : 2*a ≤ C := by unfold C; linarith only [le_abs_self a,abs_nonneg a,abs_nonneg w]
  have he : 4*a ≤ C := by unfold C; linarith only [le_abs_self a,abs_nonneg w]
  have hw : 2*w ≤ C := by unfold C; linarith only [le_abs_self w,abs_nonneg a]
  refine ⟨c,C,hc,hC,?_⟩
  have hd := (exp_fall hc w).comp growing_radius
  filter_upwards [hQ,growing_radius.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
    hd.eventually_le_const (by norm_num : (0:ℝ)<1/16)] with N hN hn hj hf
  intro T hT d f g pe pc fe fc
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hj
  obtain ⟨ht,hs⟩ := slow hC ha (zero_lt_one.trans_le h₁) hT
  obtain ⟨e,k,hx,hy⟩ := hN _ ht
  let s := scale positive Q.a Q.C 2 √N
  have hl : s.e 26 ≤ w * exp (-c * √N) := cost_bound positive Q.positive Q.large hn 2 26
  have hm := (s.mono (by decide : 9 ≤ 26)).trans (hl.trans hf)
  have hp : 0 ≤ Q.C := by linarith only [Q.large]
  obtain ⟨hk,ha'⟩ := timed_estimate hr hb e k hp h₁ pe pc fe fc hm hs
  rw [hx _ pe.toTiming,hy _ pc.toTiming,mul_add C]
  refine ⟨hk,ha'.trans (add_le_add (mul_le_mul_of_nonneg_right he (by positivity)) ?_)⟩
  exact (mul_le_mul_of_nonneg_left hl zero_le_two).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (exp_pos _).le)

end Laughlin.Statistics
