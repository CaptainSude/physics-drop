import Laughlin.LinkGap
import Laughlin.PaceRun
import Laughlin.FractionalStatistics

/-! # Uniform availability of the two readouts, with arbitrary smooth timing -/
noncomputable section
namespace Laughlin.Statistics
open Occupied MeasureTheory Filter Real Braid Dynamics Transport
open scoped Topology
variable {r b B : ℝ} {f g : ℝ → ℝ} {d : Direction}
  (hr : 0 < r) (hb : r < b)
include hr hb

theorem timed_measurements :
    ∀ᶠ N in atTop, ∀ T : ℝ, 0 < T → ∀ f, Timing f →
      (∃! x, Lab.records N (Braid.exchange r ∘ f) T x) ∧
      (∃! y, Lab.records N (Braid.control r b ∘ f) T y) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  let L := Source.bulk
  filter_upwards [eventually_ge_atTop (L.threshold+2)] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  intro t ht f hf
  have H := (L.standard D Globe.pole 2).stock.single _ hN
  exact ⟨Lab.unique_timed D Globe.pole (L.high hN _) (L.present hN _) H
    (exchange_track hr hb) hf ht,
    Lab.unique_timed D Globe.pole (L.high hN _) (L.present hN _) H
    (control_track hr hb) hf ht⟩

open Orbital.Vacancy (constant positive)

theorem trials :
    ∃ Q : Design 2, ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, 0 < T →
      ∃ (e : Run N (scale positive Q.a Q.C 2 √N)
          (Braid.exchange r) (exchangeV r) constant (Q.C*√N) (Q.C*N) T)
        (c : Run N (scale positive Q.a Q.C 2 √N)
          (Braid.control r b) (controlV r) constant (Q.C*√N) (Q.C*N) T),
        (∀ f (p : Timing f), Lab.amplitude N (Braid.exchange r ∘ f) T = e.timed p) ∧
        (∀ g (p : Timing g), Lab.amplitude N (Braid.control r b ∘ g) T = c.timed p) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  let L := Source.bulk
  obtain ⟨Q,hq,hl⟩ := Design.exists_for 2 (clearance_pos hr hb) (max (24*r) 3072)
  obtain ⟨hc,hu⟩ := max_le_iff.mp hl
  refine ⟨Q,?_⟩
  filter_upwards [eventually_ge_atTop (L.threshold+3),
    growing_radius.eventually (activation positive Q.positive 2)] with N hN ha
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have hn : L.threshold + 2 ≤ n + 2 := by omega
  have H := (L.standard D Globe.pole 2).stock.single _ hn
  intro t ht
  obtain ⟨e,he⟩ := Lab.assemble D Globe.pole (L.high hn _) (L.present hn _) H
    (exchange_track hr hb) ht (by omega) Q hq hc hu positive ha
  obtain ⟨c,hc⟩ := Lab.assemble D Globe.pole (L.high hn _) (L.present hn _) H
    (control_track hr hb) ht (by omega) Q hq hc hu positive ha
  exact ⟨e,c,he,hc⟩

end Laughlin.Statistics
