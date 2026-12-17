import Laughlin.SplitSystem

/-! # All scalar estimates obtained from the contact model -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}

attribute [local instance] Lab.meas Lab.normV Lab.innerV Lab.finV Lab.normY Lab.spaceY
  Lab.normZ Lab.spaceZ Lab.normE Lab.innerE Lab.finE Lab.finA Lab.zeroA Lab.obs Lab.prob

def radial (n : ℕ) (a : ℕ → ℝ) (s : ℝ) :=
  ∑ k ∈ range (n+1), a k*s^(2*k)

structure Bounds (L : ℝ) : Prop where
  upper : ∀ᶠ N in atTop, ∀ n, 1 ≤ n → n ≤ N → ∀ s, 0 ≤ s →
    radial n (spin n N) s ≤ roof L s
  unit : ∀ᶠ N in atTop, spin N N 0 = 1
  response : ∃ δ > 0, ∀ᶠ N in atTop, δ ≤ spin N N 1
  close : ∀ k, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ N in atTop,
    |√(spin N N k)-√(spin n N k)| ≤ ε

theorem bounds (P : ∀ᶠ N in atTop, Nonempty (Lab N C K r)) : Bounds (inverseCost K r) := by
  obtain ⟨_,⟨M⟩⟩ := P.exists
  have hc := M.O.large
  have hl := M.cost
  constructor
  · filter_upwards [P] with N h
    obtain ⟨D⟩ := h
    exact fun _ hp hn _ hs ↦ D.sectors.upper D.radial hl D.gap hn hp hs
  · filter_upwards [P,eventually_ge_atTop 1] with N h hn
    obtain ⟨D⟩ := h
    exact D.sectors.unit D.radial le_rfl hn
  · obtain ⟨k,hh,hk⟩ := ((reserve_pos hc hl).and (eventually_ge_atTop 48)).exists
    refine ⟨_,div_pos hh (by norm_num : (0:ℝ) < 16),?_⟩
    filter_upwards [P,eventually_ge_atTop (k+2)] with N h hn
    obtain ⟨D⟩ := h
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm]
    exact D.sectors.response D.radial hl D.gap D.sym D.interaction (by omega) hn
  intro k ε he
  filter_upwards [uniform hc (gapSize_pos hl) k he] with n hn
  obtain ⟨hn,δ,a,hb,hd⟩ := hn
  filter_upwards [P,eventually_ge_atTop n] with N h hk
  obtain ⟨D⟩ := h
  exact (D.sectors.close D.radial hl D.gap D.sym D.interaction hk hn hb).trans hd

theorem Family.estimates (H : Family) : ∃ L, Bounds L := by
  obtain ⟨_,_,_,h⟩ := H
  exact ⟨_,bounds h⟩

end Laughlin.Split
