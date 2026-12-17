import Laughlin.Field

/-!
# Screening and the charge of one quasihole

The area correction in Gauss' law makes the system for the charges coupled.
It is essential to invert that system before integrating the density, and to
retain the factor N in the estimate of the uniform background.
-/

noncomputable section
open MeasureTheory Set
namespace Laughlin

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {V : Measure X} {ν : Measure Θ} {s : Scale} {m : ℕ} {T : Tests}
  {G : Surface V Θ s m} {P : Gas G T}

/-- Outward unit-normal probes on the m testing circles. L is their
circumference in the flux measure, α the enclosed fraction of the sphere.
The Gauss identity here is only for the bare field of a single point. -/
structure Circles (P : Gas G T) (ν : Measure Θ) (w : Fin m → ℝ := fun _ ↦ 1) where
  test : Fin m → Θ → Far P ν w
  L : ℝ
  α : ℝ
  length : |L| ≤ s.B
  fraction : 0 ≤ α
  atMostOne : α ≤ 1
  pack : (m : ℝ) * α ≤ 1/2
  integrable : ∀ j i, Integrable (fun t ↦ (test j t).c i) ν
  gauss : ∀ j i, L * (∫ t, (test j t).c i ∂ν) = (if i = j then 1 else 0) - α

def residueAt (P : Gas G T) (w : Fin m → ℝ) (i : Fin m) := w i + 3 * P.q i

/-- The flux matrix is the identity minus a multiple of the all-ones matrix. -/
theorem invert_flux {a : ℝ} (hm : (m : ℝ) ≤ s.B) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : (m : ℝ) * a ≤ 1/2) (e : Fin m → ℝ) {k : ℕ}
    (h : ∀ j, s.Err k (e j - a * ∑ i, e i)) (j) : s.Err (k+4) (e j) := by
  have hs := Scale.Err.sum h (by simpa using hm)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have htotal : s.Err (k+2) (∑ i, e i) := by
    apply Scale.Err.cancel (y := 1 - m * a) _ (by linarith)
    exact hs.congr (by ring)
  have hα : |a| ≤ s.B := by rw [abs_of_nonneg ha]; exact ha'.trans s.one
  exact (((h j).weaken (show k ≤ k+3 by omega)).add (htotal.smul hα)).congr (by ring)

namespace Circles
variable {w : Fin m → ℝ} (C : Circles P ν w)

theorem flux_identity (j : Fin m) (e : Fin m → ℝ) :
    C.L * (∫ t, ∑ i, e i * (C.test j t).c i ∂ν) = e j - C.α * ∑ i, e i := by
  rw [integral_finset_sum _ (f := fun i t ↦ e i * (C.test j t).c i)
    (fun i _ ↦ (C.integrable j i).const_mul _), Finset.mul_sum]
  simp_rw [integral_const_mul, mul_left_comm C.L (e _), C.gauss, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [mul_comm]

variable [IsFiniteMeasure V] [IsProbabilityMeasure ν]
include C

theorem local_charge (dec : T.Decay s) (small : s.e 9 ≤ 1/16) (j : Fin m) :
    s.Err 20 (residueAt P w j) := by
  apply invert_flux G.count C.fraction C.atMostOne C.pack _ _ j (k := 16)
  intro i
  rw [← C.flux_identity]
  exact (Scale.Err.avg fun t ↦ (C.test i t).residue dec small).smul C.length

theorem charge (dec : T.Decay s) (small : s.e 9 ≤ 1/16) (j : Fin m) :
    s.Err 20 (P.q j + w j/3) := by
  have h := abs_le.mp (C.local_charge dec small j).bound
  unfold residueAt at h
  apply abs_le.mpr
  constructor <;> linarith only [h, s.nn 20]

end Circles

def background (G : Surface V Θ s m) := 1 + (m:ℝ)/(3*G.N)

def deficit (P : Gas G T) (i : Fin m) := ∫ x in G.cap i, background G - P.ρ x ∂V

/-- Each component of the normalization differential is computed by
differentiating the insertion with respect to the hole at which the probe is
placed. The coefficients are the derivatives of log of squared half-chords. -/
structure Screening (P : Gas G T) (ν : Measure Θ) : Prop where
  background_error : s.Err 22 (G.N * (P.b - background G))
  bulk : ∀ x ∈ exterior G.cap, s.Err 23 (P.ρ x - background G)
  missing : ∀ i, s.Err 23 (deficit P i - 1/3)
  force : ∀ p : Probe G ν, s.Err 23 (p.field P + (∑ i, p.c i) / 3)

namespace Circles
variable [IsFiniteMeasure V] [IsProbabilityMeasure ν] (C : Circles P ν)
include C

theorem background_error (dec : T.Decay s) (small : s.e 9 ≤ 1/16) :
    s.Err 22 (G.N * (P.b - background G)) := by
  have hs := Scale.Err.sum (C.charge dec small) (by simpa using G.count)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have h := ((P.mass dec).weaken (by decide : 9 ≤ 21)).add hs
  have hn : G.N ≠ 0 := by linarith [G.large]
  apply h.neg.congr
  unfold background
  field_simp
  ring

theorem bulk_density (dec : T.Decay s) (small : s.e 9 ≤ 1/16)
    (x : X) (hx : x ∈ exterior G.cap) : s.Err 23 (P.ρ x - background G) := by
  have hb := (C.background_error dec small).bound
  rw [abs_mul, abs_of_pos (show 0 < G.N by linarith [G.large])] at hb
  have h : s.Err 22 (P.b - background G) :=
    (le_mul_of_one_le_left (abs_nonneg _) G.large).trans hb
  exact (((P.exterior_bound dec hx).weaken (by decide : 8 ≤ 22)).add h).congr
    (by unfold Gas.dev; ring)

theorem deficit_one (dec : T.Decay s) (small : s.e 9 ≤ 1/16) (i : Fin m) :
    s.Err 23 (deficit P i - 1/3) := by
  have hb := (C.background_error dec small).bound
  rw [abs_mul, abs_of_pos (show 0 < G.N by linarith [G.large])] at hb
  have hv : s.Err 22 (V.real (G.cap i) * (P.b - background G)) := by
    unfold Scale.Err
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul_of_nonneg_right (G.cap_le_area i) (abs_nonneg _)).trans hb
  have hq := (C.charge dec small i).weaken (by decide : 20 ≤ 22)
  apply (hv.add hq).neg.congr
  unfold deficit Gas.q Gas.dev
  rw [integral_sub (integrable_const _) P.integrable.integrableOn.integrable,
    integral_sub P.integrable.integrableOn.integrable (integrable_const _),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  ring

theorem force (dec : T.Decay s) (small : s.e 9 ≤ 1/16) (p : Probe G ν) :
    s.Err 23 (p.field P + (∑ i, p.c i) / 3) := by
  have hs := Scale.Err.sum (fun i ↦ (C.charge dec small i).smul (p.point i))
    (by simpa using G.count)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  exact (((p.field_estimate P dec).weaken (show 10 ≤ 22 by decide)).add hs).congr (by ring)

/-- Screening theorem. There is no additional hypothesis on the charges,
the bulk density, or the interaction between the holes. -/
theorem screening (dec : T.Decay s) (small : s.e 9 ≤ 1/16) : Screening P ν :=
  ⟨C.background_error dec small, C.bulk_density dec small,
    C.deficit_one dec small, C.force dec small⟩

end Circles
end Laughlin
