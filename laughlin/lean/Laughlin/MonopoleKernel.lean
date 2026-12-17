import Laughlin.MonopoleHamiltonian

/-! # The kernel on the full Hilbert space, before imposing permutation symmetry -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
  (R : Sphere.Angle ν)
local notation "B" => round.axes R
local notation "D" => round.regular R
variable [IsProbabilityMeasure ν]
  {x : SectionSpace n m} {t : ℝ}

omit [IsProbabilityMeasure ν] in
include R in
theorem position (x : SectionSpace n m) (a) :
    potential x a = K B Globe.pole n m a (x a) := by
  rw [potential,K,cost,mark_frame R]

include R in
theorem unique (hn : 2 ≤ flux n m) (ht : 0 < t)
    (hx : kernel t x) : ∃ c : ℂ, x = c • trial R n m := by
  obtain ⟨h,h'⟩ := (joint ht).mp hx
  simp_rw [position R] at h'
  obtain ⟨c,hc⟩ := rigid Globe.pole D hn (holomorphic R h) h'
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [hc,matched R hn,Lp.coeFn_smul c (trial R n m)] with a ha hb hd
  rw [hd,Pi.smul_apply,ha,hb]

theorem any_scalar (hn : 2 ≤ flux n m) (ht : 0 < t) (c : ℂ) :
    kernel t (c • trial R n m) := by
  apply (joint ht).mpr
  refine ⟨(band ..).smul_mem c (trial_free R n m),?_⟩
  filter_upwards [matched R hn,Lp.coeFn_smul c (trial R n m)] with a ha hb
  rw [position R,hb,Pi.smul_apply,ha]
  have hv : (Ω B Globe.pole n m a).val ∈ Cut.zero (Cut.rays B Globe.pole a) (flux n m) :=
    (exact B Globe.pole (every Globe.pole D hn a)).1
  have hr := Cut.neutral hv c
  rw [K,cost,Submodule.coe_smul_of_tower,Cut.ordinaryCost,(zero_energy _).mpr hr.1,
    zero_add,Cut.pin]
  exact sum_eq_zero fun i _ ↦ by rw [hr.2 _ (Cut.point_excluded _ _ i),norm_zero]; norm_num

theorem never_zero (hn : 2 ≤ flux n m) : trial R n m ≠ 0 := by
  intro h
  obtain ⟨a,ha,h₀⟩ := ((matched R hn).and (Lp.coeFn_zero (Bath n m) 2
    (configMeasure law m))).exists
  rw [h,h₀] at ha
  exact nonzero Globe.pole D hn a ha.symm

end Laughlin.Occupied.Mobile
