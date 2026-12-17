import Laughlin.RadialResponse

/-! # Constructing the flux experiment from the apparatus -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Real Tracer.Plasma Filter
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}
variable {P : Apparatus E α β I μ d A (n+2) K} (F : Setup P B ℓ r D s)
   [NeZero m] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

namespace Setup

theorem correlation (z x : X) (hx : x ∈ (cap d z r)ᶜ) :
    (P.lab D).tests.correlation (depth d ℓ z x) (F.gas.cov z x) := by
  have h : r < d z x := lt_of_not_ge hx
  have hu := F.marked.units
  rw [depth,max_eq_right ((one_le_div hu.pos).mpr (F.marked.wide.trans h.le))]
  apply F.evaluate.correlation (F.room.short.trans (div_le_div_of_nonneg_right h.le hu.pos.le))
  rw [hu.scaled,B.area.symm]

def test (i : Fin m) (t : Θ) : Far F.gas ν :=
  let z := testPoint B A r i t
  let k := radial B (A i) (4*r) ℓ t
  have hf : Field B ℓ z k := radial_field B _ F.marked.units.pos.le _ _
  have he := F.marked.clear_test i t
  have ha (j) : z = A j ∨ 4*r ≤ d (A j) z := Or.inr (F.marked.wide_test i t j)
  { toProbe := F.marked.probe hf (fun j ↦ Or.inr (he j))
    z := z
    far := F.marked.exterior_iff.mpr he
    near := cap d z r
    spin := B.orbit _ z r
    d := depth d ℓ z
    floor _ := le_max_left ..
    radial := measurable_const.div ((depth_meas B.area ℓ z).pow_const 4)
    avg x _ := hf.central_mean x
    centralMass := (hf.local_mass F.marked.units F.marked.pos
      (F.marked.radius.trans (by norm_num)) z).trans F.marked.mass
    tailMass := F.marked.remote_mass hf
    cluster := F.correlation z
    turn₁ u _ hx := (F.evaluate.cap_arcs F.covariant F.marked F.room.short
      F.locality.gap ha hx u).1
    turn₂ u _ hx := (F.evaluate.cap_arcs F.covariant F.marked F.room.short
      F.locality.gap ha hx u).2
    grad := pressure d μ A n z k
    rotate := F.driven i t
    ybg := by simp only [one_mul]; rfl }

theorem flux (j i : Fin m) :
    Integrable (fun t ↦ (F.test j t).c i) ν ∧
    circumference (4*r) ℓ * (∫ t, (F.test j t).c i ∂ν) =
      (if i = j then 1 else 0) - (4*r)^2 := by
  have hr : 0 < 4*r := by linarith only [F.marked.pos]
  have hu := F.marked.testing
  have hl := F.marked.units.pos
  split_ifs with h
  · subst i
    exact center_flux B _ hr hu hl
  exact exterior_flux B (A j) hr hu hl (A i) (F.marked.external i j h)

def circles : Circles F.gas ν where
  test := F.test
  L := circumference (4*r) ℓ
  α := (4*r)^2
  length := F.marked.length
  fraction := sq_nonneg _
  atMostOne := pow_le_one₀ (by linarith only [F.marked.pos]) F.marked.testing.le
  pack := F.marked.capacity
  integrable j i := (F.flux j i).1
  gauss j i := (F.flux j i).2

theorem screening (h : s.e 9 ≤ 1/16) : Screening F.gas ν :=
  F.circles.screening F.locality.decay h

end Setup
end Laughlin.Transport
