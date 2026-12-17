import Laughlin.CapIndependence

/-!
# Screening on the round sphere of radius √N

An angular cap of physical radius r has half-chord radius sin(r/(2√N)).
The same small error works for all such caps outside the initial scale.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter Finset
open scoped ENNReal Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m N : ℕ} {A : Fin m → X} {K u : ℝ}

def distance (d : X → X → ℝ) (N : ℕ) (x y : X) :=
  2*√N*arcsin (d x y)

def capRadius (N : ℕ) (r : ℝ) := sin (r/(2*√N))

theorem chord_floor {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π/2) : t/2 ≤ sin t := by
  have h : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith only [Real.pi_le_four]
  exact (by linarith : t/2 = (1/2)*t).trans_le
    ((mul_le_mul_of_nonneg_right h ht).trans (mul_le_sin ht hu))

theorem cap_range (hN : 0 < N) (hr : 0 < r) (hu : 100*r ≤ √N) :
    (2*r/√N)/8 ≤ capRadius N r ∧ capRadius N r ≤ (2*r/√N)/4 := by
  have hp : 0 < √N := by positivity
  have he : r/(2*√N) ≤ π/2 := by
    have h : 1 ≤ π/2 := sin_pi_div_two.symm.trans_le (Real.sin_le (by positivity))
    apply le_trans _ h
    rw [div_le_iff₀ (by positivity)]
    linarith
  constructor
  · exact (by ring : (2*r/√N)/8 = r/(2*√N)/2).trans_le (chord_floor (by positivity) he)
  exact (sin_le (by positivity : 0 ≤ r/(2*√N))).trans_eq (by ring)

theorem spread (G : SphereArea μ d) (hN : 0 < N) (hr : 0 < r)
    (h : Apart (distance d N) (100*r) A) : Apart d (2*r/√N) A := by
  intro i j hij
  have hn : 0 ≤ d (A i) (A j) := (G.area _).nn _
  have hl := chord_floor (arcsin_nonneg.mpr hn) (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith) (G.unit _ _)] at hl
  have he := h i j hij
  rw [distance] at he
  rw [div_le_iff₀ (by positivity)]
  linarith only [he,hr,mul_le_mul_of_nonneg_right hl (sqrt_nonneg (N:ℝ))]

def Bounds.constant (F : Bounds B m) := F.C * (powerCost F.c 0 + powerCost F.c 2)

theorem Bounds.absorb (F : Bounds B m) (hr : 0 ≤ r) :
    F.C * exp (-F.c*(2*r)) * (1+(2*r)^2) ≤ F.constant * exp (-F.c*r) := by
  have h := add_le_add (reserve F.rate (by positivity : 0 ≤ 2*r) le_rfl 0)
    (reserve F.rate (by positivity : 0 ≤ 2*r) le_rfl 2)
  rw [pow_zero,← mul_add,← add_mul,show -(F.c/2)*(2*r) = -F.c*r by ring] at h
  rw [constant,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h F.cost.le

theorem Bounds.round [IsProbabilityMeasure μ] (F : Bounds B m) :
    ∀ᶠ N : ℕ in atTop, ∀ r, F.U ≤ r → 100*r ≤ √N →
    ∀ A : Fin m → X, Apart (distance d N) (100*r) A →
      Observed B N A (capRadius N r) (F.constant * exp (-F.c*r)) := by
  filter_upwards [F.observed,eventually_ge_atTop 1] with N hN hn
  intro r hu hr A hA
  have hp : 0 < r := (zero_lt_one.trans_le F.onset).trans_le hu
  have ht : 0 < N := hn
  have hd : 2*r/√N ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have he : √N*(2*r/√N) = 2*r := mul_div_cancel₀ _ (by positivity)
  have ha := spread B.area ht hp hA
  have h := hN (2*r/√N) (by rw [he]; linarith) hd A ha
  have ht' : 0 < 2*r/√N := by positivity
  obtain ⟨h₁,h₂⟩ := cap_range ht hp hr
  have hh := mul_le_mul_of_nonneg_right F.small ht'.le
  have hd' := h.enlarge (t := capRadius N r) ht (mul_pos F.cost (exp_pos _)).le
    (mul_pos F.pos ht') (by linarith) (by linarith) hd ha
  rw [he] at hd'
  exact hd'.weaken (F.absorb hp.le)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero m]

theorem Systems.screening (S : Systems B m) :
    ∃ U c C : ℝ, 0 < U ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ r, U ≤ r → 100*r ≤ √N →
      ∀ A : Fin m → X, Apart (distance d N) (100*r) A →
        Observed B N A (capRadius N r) (C*exp (-c*r)) := by
  obtain ⟨F⟩ := S.uniform_screening
  exact ⟨_,_,_,zero_lt_one.trans_le F.onset,F.rate,
    mul_pos F.cost (add_pos (powerCost_pos F.rate 0) (powerCost_pos F.rate 2)),F.round⟩

end Laughlin.Transport
