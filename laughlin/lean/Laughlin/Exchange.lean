import Laughlin.Braid

/-!
# Exchange compared with a matched loop

A realization packages the unscreened data at a point of the path. In
particular, the assumption for a path is about individual instantaneous
Hamiltonians, geometric data and derivatives. It contains no holonomy or
comparison of the paths.
-/

noncomputable section
open MeasureTheory Real Complex Set Filter
open scoped Topology
namespace Laughlin
open Chart

/-- Coordinates and electron number are tied to the same spectral and
plasma data at the time of observation. The n-electron state may live in a
different Hilbert space at each n. -/
structure Snapshot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n m : ℕ) (s : Scale) (z v : Config m) where
  α : Type
  β : Type
  [finA : Fintype α]
  [zeroA : Zero α]
  [finB : Fintype β]
  [zeroB : Zero β]
  K : ℝ
  L : Lab E α β n m K
  loc : L.Locality s
  positions : L.sector.a = z
  X : Type
  Θ : Type
  [measX : MeasurableSpace X]
  [measΘ : MeasurableSpace Θ]
  V : Measure X
  ν : Measure Θ
  [finiteV : IsFiniteMeasure V]
  [prob : IsProbabilityMeasure ν]
  G : Surface V Θ s m
  volume : G.N = n
  P : Gas G L.tests
  C : Circles P ν
  tangent : Tangent P ν z v

attribute [local instance] Snapshot.measX Snapshot.measΘ
  Snapshot.zeroA Snapshot.zeroB Snapshot.finA Snapshot.finB

variable {n m : ℕ} {s : Scale} {z v : Config m}

def realized (n : ℕ) (s : Scale) (z v : Config m) (b : ℝ) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (D : Snapshot E n m s z v), b = D.tangent.berry

theorem realized.bound {b : ℝ} (h : realized n s z v b) (small : s.e 9 ≤ 1/16) :
    s.Err 25 (b - modelConnection n z v) := by
  obtain ⟨E, hE, hI, hF, D, rfl⟩ := h
  letI := D.finiteV
  letI := D.prob
  rw [← D.volume]
  exact D.tangent.connection (D.loc.microscopic D.C small).2.2

namespace Braid
variable {r R : ℝ} {a b : ℝ → ℝ}

def angle (a : ℝ → ℝ) := ∫ t in (0:ℝ)..1, a t

/-- All hypotheses on the two experiments, apart from the running time. -/
structure Pair (n : ℕ) (s : Scale) (r R : ℝ) (a b : ℝ → ℝ) : Prop where
  radius : 0 < r
  outside : r < R
  small : s.e 9 ≤ 1/16
  exch : ∀ t ∈ Icc (0:ℝ) 1, realized n s (exchange r t) (exchangeV r t) (a t)
  loop : ∀ t ∈ Icc (0:ℝ) 1, realized n s (control r R t) (controlV r t) (b t)
  intA : IntervalIntegrable a volume 0 1
  intB : IntervalIntegrable b volume 0 1

namespace Pair
variable (P : Pair n s r R a b)
include P

/-- The whole smooth term cancels, including the finite curvature shift. -/
theorem pointwise (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    s.Err 26 ((a t - b t) - (π/3 - winding (control r R t) (controlV r t)/3)) := by
  have he := (P.exch t ht).bound P.small
  have hc := (P.loop t ht).bound P.small
  apply (he.sub hc).congr
  unfold modelConnection
  rw [area_equal P.radius.le R t, exchange_winding P.radius]
  ring

theorem angle_bound : s.Err 26 (angle a - angle b - π/3) := by
  have hc := control_cont P.radius.le P.outside
  have hi := ((hc.intervalIntegrable (0:ℝ) 1 (μ := volume)).div_const (3:ℝ))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t ↦ (a t - b t) - (π/3 - winding (control r R t) (controlV r t)/3))
    (C := s.e 26) (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le zero_le_one] at ht
      exact (P.pointwise t ⟨ht.1.le, ht.2⟩).bound)
  rw [intervalIntegral.integral_sub (P.intA.sub P.intB)
    ((intervalIntegrable_const (c := π/3)).sub hi),
    intervalIntegral.integral_sub P.intA P.intB,
    intervalIntegral.integral_sub (intervalIntegrable_const (c := π/3)) hi,
    intervalIntegral.integral_const, intervalIntegral.integral_div, control_winding P.radius.le P.outside,
    Real.norm_eq_abs] at h
  simpa [angle] using h

end Pair

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * |x-y| := by
  by_cases hs : |x-y| ≤ 1
  · have hn : ‖((x-y:ℝ) : ℂ) * I‖ = |x-y| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    have he := Complex.norm_exp_sub_one_le (hn.trans_le hs)
    rw [hn] at he
    have h : phase x - phase y = (phase (x-y) - 1) * phase y := by
      rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
    rw [h, norm_mul, phase_norm, mul_one]
    exact he
  · exact (norm_sub_le _ _).trans (by rw [phase_norm, phase_norm]; linarith)

theorem Pair.holonomy (P : Pair n s r R a b) :
    ‖phase (angle a) / phase (angle b) - phase (π/3)‖ ≤ 2 * s.e 26 := by
  rw [← phase_sub]
  exact (phase_lipschitz _ _).trans (mul_le_mul_of_nonneg_left P.angle_bound.bound (by norm_num))

/-- Division is safe even for the actual complex amplitudes, with an explicit
stability estimate. -/
theorem quotient {x y u v : ℂ} {ε : ℝ} (ex : ‖x-u‖ ≤ ε) (ey : ‖y-v‖ ≤ ε)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (sm : ε ≤ 1/2) :
    1/2 ≤ ‖y‖ ∧ ‖x/y - u/v‖ ≤ 4*ε := by
  have he := norm_sub_norm_le v y
  rw [norm_sub_rev, hv] at he
  have hy : 1/2 ≤ ‖y‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have hv' : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  have hid : x/y - u/v = ((x-u) - (u/v)*(y-v))/y := by
    have : y ≠ 0 := norm_pos_iff.mp hy'
    field_simp
    ring
  refine ⟨hy, ?_⟩
  rw [hid, norm_div, div_le_iff₀ hy']
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_div, hu, hv, div_one, one_mul]
  have hε := (norm_nonneg _).trans ex
  nlinarith only [hε, ex, ey, hy]

theorem Pair.amplitudes (P : Pair n s r R a b) {x y : ℂ} {ε : ℝ}
    (ex : ‖x - phase (angle a)‖ ≤ ε) (ey : ‖y - phase (angle b)‖ ≤ ε)
    (sm : ε ≤ 1/2) :
    1/2 ≤ ‖y‖ ∧ ‖x/y - phase (π/3)‖ ≤ 4*ε + 2*s.e 26 := by
  obtain ⟨hy, h⟩ := quotient ex ey (phase_norm _) (phase_norm _) sm
  exact ⟨hy, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h P.holonomy)⟩

end Braid
end Laughlin
