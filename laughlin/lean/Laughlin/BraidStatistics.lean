import Laughlin.LinkGap
import Laughlin.LoopReturn
import Laughlin.FractionalCharge

/-!
# Fractional statistics along any fixed smooth braid in the chart

Take the complex Schrödinger overlap after a closed trip of the unordered
configuration. Its phase includes the geometric contribution of the
total signed area and a third of the change of the pair arguments.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Braid MeasureTheory Filter Real
open scoped Topology
variable {m : ℕ} [NeZero m]
  {z w : ℝ → Chart.Config m} (P : Loop z)
include P

theorem braid :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, 0 < T →
      (∃! a, Lab.braid N z T a) ∧
      ‖Lab.result N z T - phase (angleAt N z)‖ ≤ C * (N/T + exp (-c*√N)) := by
  obtain ⟨Θ,mΘ,ν,hν,R,B,D⟩ := Globe.realize
  let g := Source.bulk
  let o := Globe.pole
  have O : Chart.Pointed B (Transport.Orbital.chart D o) :=
    ⟨o,Transport.Orbital.orientation D o⟩
  let K := Transport.Orbital.Vacancy.constant
  have hk : 1 ≤ K := Transport.Orbital.Vacancy.positive
  obtain ⟨c,F,hc,hF,hG⟩ := P.control (systems D g m) O hk
  obtain ⟨A,hA,hL⟩ := Spin.Arc.uniform P.smooth
  let b := timeCost (Dynamics.cost K m) A
  let C := |b|+2*F
  have hb : b ≤ C := by unfold C; linarith only [le_abs_self b,hF]
  have hf : 2*F ≤ C := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨c,C,hc,by unfold C; positivity,?_⟩
  filter_upwards [hG,eventually_ge_atTop (g.threshold+2),
    eventually_ge_atTop (m+3)] with N hN hq hn
  intro T ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have H := (g.standard D o m).stock.single _ hq
  obtain ⟨he,ha⟩ := Lab.returned D o (g.high hq _) (g.present hq _) H P ht
    (by omega) (by omega) hA.le hL hN
  rw [mul_add C]
  refine ⟨he,ha.trans (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hf (exp_pos _).le

end Laughlin.Statistics
