import Laughlin.Shell

/-!
# Background density without a volume loss

V is area divided by 4π on the sphere of radius √N. The file uses only the
geometric properties below. Distances in the polynomial weights include an
additive 1. The bare geometric constants can grow polynomially in the cap
radius. They must be independent of the area of the sphere.
-/

noncomputable section
open MeasureTheory Set Function
namespace Laughlin

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {V : Measure X} {ν : Measure Θ} {s : Scale} {m : ℕ} {T : Tests}

def exterior (cap : Fin m → Set X) := (⋃ i, cap i)ᶜ

/-- Geometric data of the caps. The bound on the sum of their areas follows
by packing disjoint tenfold enlargements. r is 1 plus distance to the nearest
pin. Its fourth inverse power has a uniformly bounded area integral. -/
structure Surface (V : Measure X) (Θ : Type*) [MeasurableSpace Θ] (s : Scale) (m : ℕ) where
  N : ℝ
  area : V.real univ = N
  large : 1 ≤ N
  count : (m : ℝ) ≤ s.B
  cap : Fin m → Set X
  apart : Pairwise (Disjoint on cap)
  spin : ∀ i, Orbit V (cap i) Θ
  packing : (∑ i, V.real (cap i)) ≤ N / 64
  r : X → ℝ
  floor : ∀ x, 1 ≤ r x
  radial : Measurable (fun x ↦ tail (r x))
  tailArea : (∫ x in exterior cap, tail (r x) ∂V) ≤ s.B

namespace Surface
variable (G : Surface V Θ s m)

theorem cap_meas (i) : MeasurableSet (G.cap i) := (G.spin i).cap

theorem exterior_meas : MeasurableSet (exterior G.cap) :=
  (MeasurableSet.iUnion G.cap_meas).compl

theorem tail_int [IsFiniteMeasure V] : Integrable (fun x ↦ tail (G.r x)) V :=
  Integrable.of_bound G.radial.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (tail_nonneg _)]; exact tail_le (G.floor x))

theorem cap_le_area (i) : V.real (G.cap i) ≤ G.N := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ V.real (G.cap j))
    (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i)
  exact h.trans (G.packing.trans (by linarith [G.large]))

end Surface

/-- The one- and two-point factorial densities. The two path fields supply
rotation covariance and the kinematics of paths. Neither field specifies a
bound on changes in density. Those bounds use decay of the tests. -/
structure Gas (G : Surface V Θ s m) (T : Tests) where
  ρ : X → ℝ
  pair : X → X → ℝ
  meas : Measurable ρ
  meas₂ : ∀ z, Measurable (pair z)
  pauli : ∀ x, |ρ x| ≤ 4
  pauli₂ : ∀ z x, |pair z x| ≤ 16
  total : (∫ x, ρ x ∂V) = G.N
  ref : X
  outward : ∀ x ∈ exterior G.cap, ∃ z, Arc T s m (G.r x) (ρ x) z ∧
    Arc T s m (G.r x) (ρ ref) z
  around : ∀ i t x, x ∈ G.cap i → Arc T s m 1 (ρ x) (ρ ((G.spin i).rot t x))

namespace Gas
variable {G : Surface V Θ s m} (P : Gas G T)

def b := P.ρ P.ref
def dev (x : X) := P.ρ x - P.b
def q (i : Fin m) := ∫ x in G.cap i, P.dev x ∂V
def cov (z x : X) := P.pair z x - P.ρ z * P.ρ x

theorem dev_meas : Measurable P.dev := P.meas.sub measurable_const

theorem dev_bound (x : X) : |P.dev x| ≤ 8 :=
  (abs_sub _ _).trans ((add_le_add (P.pauli x) (P.pauli P.ref)).trans (by norm_num))

theorem cov_meas (z : X) : Measurable (P.cov z) :=
  (P.meas₂ z).sub (measurable_const.mul P.meas)

theorem cov_bound (z x : X) : |P.cov z x| ≤ 32 := by
  unfold cov
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (P.pauli₂ z x) (mul_le_mul (P.pauli z) (P.pauli x)
    (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem exterior_osc (dec : T.Decay s) {x : X} (hx : x ∈ exterior G.cap) :
    |P.dev x| ≤ tail (G.r x) * s.e 8 :=
  two_arcs dec G.count (G.floor _) (P.outward x hx)

theorem exterior_bound (dec : T.Decay s) {x : X} (hx : x ∈ exterior G.cap) :
    s.Err 8 (P.dev x) :=
  (P.exterior_osc dec hx).trans (mul_le_of_le_one_left (s.nn _) (tail_le (G.floor x)))

theorem cap_osc (dec : T.Decay s) (i : Fin m) (t : Θ) (x : X) (hx : x ∈ G.cap i) :
    s.Err 7 (P.dev x - P.dev ((G.spin i).rot t x)) := by
  unfold dev
  rw [sub_sub_sub_cancel_right]
  exact (P.around i t x hx).oscillation dec G.count

variable [IsFiniteMeasure V]

theorem integrable : Integrable P.ρ V :=
  Integrable.of_bound P.meas.aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact P.pauli x)

theorem dev_int : Integrable P.dev V := P.integrable.sub (integrable_const _)

theorem q_bound (i) : |P.q i| ≤ V.real (G.cap i) * 8 := by
  have h := norm_integral_le_of_norm_le (f := P.dev)
    (integrable_const (μ := V.restrict (G.cap i)) (8:ℝ))
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact P.dev_bound x)
  simpa [Real.norm_eq_abs, q, setIntegral_const] using h

/-- The total charge identity, with an error independent of the area N. -/
theorem mass (dec : T.Decay s) : s.Err 9 (G.N * (1-P.b) - ∑ i, P.q i) := by
  have h : s.Err 9 (∫ x in exterior G.cap, P.dev x ∂V) :=
    Scale.Err.setIntegral G.exterior_meas G.tail_int.integrableOn G.tailArea
      (fun _ hx ↦ P.exterior_osc dec hx)
  have hid : (∫ x, P.dev x ∂V) = G.N * (1-P.b) := by
    unfold dev
    rw [integral_sub P.integrable (integrable_const _), P.total,
      integral_const, G.area, smul_eq_mul]
    ring
  rw [← hid, cap_partition _ G.cap_meas G.apart P.dev_int]
  unfold q
  rw [add_sub_cancel_left]
  exact h

theorem lower_background (dec : T.Decay s) (small : s.e 9 ≤ 1/16) :
    3/4 ≤ P.b := by
  have hs : (∑ i, P.q i) ≤ G.N / 8 := by
    calc
      _ ≤ ∑ i, V.real (G.cap i) * 8 := Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (P.q_bound i)
      _ ≤ _ := by rw [← Finset.sum_mul]; linarith only [G.packing]
  have he := (abs_le.mp ((P.mass dec).bound.trans small)).2
  by_contra! h
  nlinarith only [he, hs, G.large, h]

theorem lower (dec : T.Decay s) (small : s.e 9 ≤ 1/16)
    {x : X} (hx : x ∈ exterior G.cap) : 1/2 ≤ P.ρ x := by
  have he := (abs_le.mp (((P.exterior_bound dec hx).weaken (show 8 ≤ 9 by decide)).bound.trans small)).1
  unfold dev at he
  linarith only [he, P.lower_background dec small]

end Gas
end Laughlin
