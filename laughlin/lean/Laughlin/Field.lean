import Laughlin.Plasma

/-!
# The Green field and the stress term

Each probe is one real, unit-direction component of the Green field. The
argument works for probes at a pin (where its own shell coefficient is zero)
and for probes in the exterior. It does not divide by the density at a pin.
-/

noncomputable section
open MeasureTheory Set
namespace Laughlin

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {V : Measure X} {ν : Measure Θ} {s : Scale} {m : ℕ} {T : Tests}
  {G : Surface V Θ s m}

/-- Bare kernel data. At a far probe cᵢ is the field of pin i. At a central
probe the coefficient of the central pin is set to zero. No density occurs
in the circular mean identity. -/
structure Probe (G : Surface V Θ s m) (ν : Measure Θ) where
  k : X → ℝ
  c : Fin m → ℝ
  meas : Measurable k
  integrable : Integrable k V
  uniform : (∫ x, k x ∂V) = 0
  point : ∀ i, |c i| ≤ s.B
  mean : ∀ i x, x ∈ G.cap i → (∫ t, k ((G.spin i).rot t x) ∂ν) = c i
  localMass : ∀ i, (∫ x in G.cap i, |k x| ∂V) ≤ s.B
  outerMass : (∫ x in exterior G.cap, |k x| * tail (G.r x) ∂V) ≤ s.B

namespace Probe
variable (p : Probe G ν) (P : Gas G T)

def field := ∫ x, P.ρ x * p.k x ∂V

theorem dev_weight : Integrable (fun x ↦ P.dev x * p.k x) V :=
  weighted_integrable p.integrable P.dev_meas ⟨8, P.dev_bound⟩

theorem field_eq : p.field P = ∫ x, P.dev x * p.k x ∂V := by
  unfold field Gas.dev
  simp only [sub_mul]
  rw [integral_sub (weighted_integrable p.integrable P.meas ⟨4, P.pauli⟩)
    (p.integrable.const_mul P.b), integral_const_mul, p.uniform, mul_zero, sub_zero]

theorem exterior_field (dec : T.Decay s) :
    s.Err 9 (∫ x in exterior G.cap, P.dev x * p.k x ∂V) := by
  have hint : Integrable (fun x ↦ |p.k x| * tail (G.r x)) V := by
    simp_rw [mul_comm |p.k _|]
    exact weighted_integrable p.integrable.abs G.radial
      ⟨1, fun x ↦ by rw [abs_of_nonneg (tail_nonneg _)]; exact tail_le (G.floor _)⟩
  refine Scale.Err.setIntegral G.exterior_meas hint.integrableOn p.outerMass ?_
  intro x hx
  rw [abs_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.exterior_osc dec hx) (abs_nonneg _)

/-- Every cap behaves as a point source up to the measured angular error. -/
theorem cap_field [IsFiniteMeasure V] [IsProbabilityMeasure ν] (dec : T.Decay s) (i : Fin m) :
    s.Err 8 ((∫ x in G.cap i, P.dev x * p.k x ∂V) - p.c i * P.q i) :=
  (G.spin i).shell p.integrable.integrableOn p.meas (p.localMass i)
    P.dev_meas ⟨8, P.dev_bound⟩ (P.cap_osc dec i) (p.mean i)

theorem field_estimate [IsFiniteMeasure V] [IsProbabilityMeasure ν] (dec : T.Decay s) :
    s.Err 10 (p.field P - ∑ i, p.c i * P.q i) := by
  rw [p.field_eq P, cap_partition _ G.cap_meas G.apart (p.dev_weight P)]
  have hs := Scale.Err.sum (p.cap_field P dec) (by simpa using G.count)
  rw [Finset.sum_sub_distrib] at hs
  exact (hs.add (p.exterior_field P dec)).congr (by unfold exterior; ring)

end Probe

/-- The local equilibrium equation at a point z far from all holes. The
rotations now move a nearby test point x about z, fixing z itself. -/
structure Far (P : Gas G T) (ν : Measure Θ) (w : Fin m → ℝ := fun _ ↦ 1) extends Probe G ν where
  z : X
  far : z ∈ exterior G.cap
  near : Set X
  spin : Orbit V near Θ
  d : X → ℝ
  floor : ∀ x, 1 ≤ d x
  radial : Measurable (fun x ↦ tail (d x))
  avg : ∀ x ∈ near, (∫ t, k (spin.rot t x) ∂ν) = 0
  centralMass : (∫ x in near, |k x| ∂V) ≤ s.B
  tailMass : (∫ x in nearᶜ, |k x| * tail (d x) ∂V) ≤ s.B
  cluster : ∀ x ∈ nearᶜ, T.correlation (d x) (P.cov z x)
  turn₁ : ∀ t x, x ∈ near → Arc T s m 1 (P.ρ x) (P.ρ (spin.rot t x))
  turn₂ : ∀ t x, x ∈ near → Arc T s m 1 (P.pair z x) (P.pair z (spin.rot t x))
  grad : ℝ
  rotate : Driven T s m 1 grad
  ybg : grad = P.ρ z * (∑ i, w i * c i) + 3 * (∫ x, P.pair z x * k x ∂V)

namespace Far
variable {P : Gas G T} {w : Fin m → ℝ} (p : Far P ν w)

def stress := ∫ x, P.cov p.z x * p.k x ∂V

theorem cov_osc (dec : T.Decay s) (t : Θ) (x : X) (hx : x ∈ p.near) :
    s.Err 9 (P.cov p.z x - P.cov p.z (p.spin.rot t x)) := by
  have h₁ := (p.turn₁ t x hx).oscillation dec G.count
  have h₂ := (p.turn₂ t x hx).oscillation dec G.count
  have hρ : |P.ρ p.z| ≤ s.B := (P.pauli _).trans (by linarith [s.large])
  exact ((h₂.weaken (by decide : 7 ≤ 8)).sub (h₁.smul hρ)).congr (by unfold Gas.cov; ring)

/-- Local covariance need not be small. Only its nonradial part enters. -/
theorem near_stress [IsFiniteMeasure V] [IsProbabilityMeasure ν] (dec : T.Decay s) :
    s.Err 10 (∫ x in p.near, P.cov p.z x * p.k x ∂V) := by
  have h := p.spin.shell p.integrable.integrableOn p.meas p.centralMass
    (P.cov_meas _) ⟨32, P.cov_bound _⟩ (p.cov_osc dec) p.avg
  rwa [zero_mul, sub_zero] at h

theorem remote_stress (dec : T.Decay s) :
    s.Err 1 (∫ x in p.nearᶜ, P.cov p.z x * p.k x ∂V) := by
  have hint : Integrable (fun x ↦ |p.k x| * tail (p.d x)) V := by
    simp_rw [mul_comm |p.k _|]
    exact weighted_integrable p.integrable.abs p.radial
      ⟨1, fun x ↦ by rw [abs_of_nonneg (tail_nonneg _)]; exact tail_le (p.floor _)⟩
  refine Scale.Err.setIntegral p.spin.cap.compl hint.integrableOn p.tailMass ?_
  intro x hx
  rw [abs_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (dec.correlation_bound (p.floor _) (p.cluster x hx)) (abs_nonneg _)

theorem stress_bound [IsFiniteMeasure V] [IsProbabilityMeasure ν] (dec : T.Decay s) : s.Err 11 p.stress := by
  unfold stress
  rw [← integral_add_compl p.spin.cap
    (weighted_integrable p.integrable (P.cov_meas _) ⟨32, P.cov_bound p.z⟩)]
  exact (p.near_stress dec).add ((p.remote_stress dec).weaken (by decide))

theorem equilibrium : p.grad = P.ρ p.z * (∑ i, w i * p.c i) +
    3 * (p.stress + P.ρ p.z * p.toProbe.field P) := by
  have hr := weighted_integrable p.integrable P.meas ⟨4, P.pauli⟩
  have h₂ := weighted_integrable p.integrable (P.meas₂ p.z) ⟨16, P.pauli₂ p.z⟩
  rw [p.ybg]
  unfold stress Gas.cov Probe.field
  simp_rw [sub_mul, mul_assoc (P.ρ p.z)]
  rw [integral_sub h₂ (hr.const_mul _), integral_const_mul, sub_add_cancel]

/-- The coefficient three in the plasma equation is what selects a third
of an electron. This estimate precedes the flux inversion. -/
theorem residue [IsFiniteMeasure V] [IsProbabilityMeasure ν] (dec : T.Decay s) (small : s.e 9 ≤ 1/16) :
    s.Err 15 (∑ i, (w i+3*P.q i)*p.c i) := by
  have hρ : |P.ρ p.z| ≤ s.B := (P.pauli _).trans (by linarith [s.large])
  have h₃ : |(3:ℝ)| ≤ s.B := by rw [abs_of_pos (by norm_num)]; linarith [s.large]
  have hg : s.Err 7 p.grad := by simpa [tail] using p.rotate.bound dec G.count le_rfl
  have ha : s.Err 12 (3*p.stress) := (p.stress_bound dec).smul h₃
  have hb := ((p.toProbe.field_estimate P dec).smul hρ).smul h₃
  have h := (hg.weaken (by decide : 7 ≤ 13)).sub (ha.add hb)
  apply Scale.Err.cancel (y := P.ρ p.z) _ (P.lower dec small p.far)
  apply h.congr
  rw [p.equilibrium]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc (3:ℝ),
    ← Finset.mul_sum, mul_comm (P.q _)]
  ring

end Far
end Laughlin
