import Laughlin.Friedrichs
import Laughlin.PairDerivative

/-! # The trace of the Hessian of the logarithmic weight

Use unit speed geodesics in a single variable, in two perpendicular
directions. All second derivatives below are ordinary real derivatives.
-/
noncomputable section
namespace Laughlin.Contact
open MeasureTheory Finset Filter Motion Tracer Real
open scoped Topology

structure D2 (f : ℝ → ℝ) (a b : ℝ) : Prop where
  near : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  first : HasDerivAt f a 0
  second : HasDerivAt (deriv f) b 0

namespace D2
variable {f : ℝ → ℝ} {a b : ℝ}

theorem logarithm (h : D2 f a b) (hp : f 0 ≠ 0) :
    D2 (fun t ↦ log (f t)) (a / f 0) ((b*f 0 - a^2)/f 0^2) := by
  have he := h.first.continuousAt.eventually_ne hp
  refine ⟨?_,h.first.log hp,?_⟩
  · filter_upwards [h.near,he] with t ht ht'
    exact (ht.hasDerivAt.log ht').differentiableAt
  apply HasDerivAt.congr_of_eventuallyEq ((h.second.fun_div h.first hp).congr_deriv ?_)
  · filter_upwards [h.near,he] with t ht ht'
    exact (ht.hasDerivAt.log ht').deriv
  · rw [h.first.deriv,pow_two a]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i ∈ s, D2 (f i) (a i) (b i)) :
    D2 (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  have hn := s.eventually_all.mpr fun i hi ↦ (h i hi).near
  refine ⟨hn.mono fun t ht ↦ DifferentiableAt.fun_sum ht,
    HasDerivAt.fun_sum (fun i hi ↦ (h i hi).first),?_⟩
  apply HasDerivAt.congr_of_eventuallyEq (HasDerivAt.fun_sum (A := fun i ↦ deriv (f i))
    (fun i hi ↦ (h i hi).second))
  filter_upwards [hn] with t ht
  exact (HasDerivAt.fun_sum fun i hi ↦ (ht i hi).hasDerivAt).deriv

theorem affine (h : D2 f a b) (c : ℝ) :
    D2 (fun t ↦ -(c+f t)/3) (-a/3) (-b/3) := by
  refine ⟨?_,((h.first.const_add c).neg.div_const 3),?_⟩
  · filter_upwards [h.near] with t ht
    exact ((ht.hasDerivAt.const_add c).neg.div_const 3).differentiableAt
  apply HasDerivAt.congr_of_eventuallyEq (h.second.neg.div_const 3)
  filter_upwards [h.near] with t ht
  exact ((ht.hasDerivAt.const_add c).neg.div_const 3).deriv

end D2

variable {X : Type*} {m : ℕ} {A : Config X m} {d : X → X → ℝ} {i : Fin m}

/-- Ordinary great circle data. For a squared half-chord
s = (1 − p⋅q)/2, the acceleration in either direction is 1/2 − s. -/
structure Great (P : Axis d A) (i : Fin m) : Prop where
  fixed : ∀ t j, j ≠ i → P.path t j = A j
  curve : ∀ j, j ≠ i → D2 (fun t ↦ d (P.path t i) (A j)^2) (P.q (i,j))
    (1/2 - d (A i) (A j)^2)

structure Orthonormal (P : Axes d A) (i : Fin m) : Prop where
  x : Great P.x i
  y : Great P.y i
  speed : ∀ j, j ≠ i → P.x.q (i,j)^2 + P.y.q (i,j)^2 =
    d (A i) (A j)^2 * (1 - d (A i) (A j)^2)

def head (P : Axis d A) (i : Fin m) :=
  -(∑ j ∈ univ.erase i, P.q (i,j) / d (A i) (A j)^2)/3
def tail (P : Axis d A) (i : Fin m) :=
  -(∑ j ∈ univ.erase i, ((1/2 - d (A i) (A j)^2) * d (A i) (A j)^2 -
    P.q (i,j)^2)/(d (A i) (A j)^2)^2)/3

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
    (ha : Positive (matrix d A))

include G ha in
theorem great_derivatives {P : Axis d A} (hp : Great P i) :
    D2 (fun t ↦ log (Weighted.limit d m (P.path t))) (head P i) (tail P i) := by
  have he (t) : P.path t = Function.update A i (P.path t i) := by
    ext j
    by_cases hj : j = i
    · subst j; rw [Function.update_self]
    · rw [Function.update_of_ne hj, hp.fixed t j hj]
  have hh (t) : log (Weighted.limit d m (P.path t)) =
      -(Plasma.core d A i + ∑ j ∈ univ.erase i, log (d (P.path t i) (A j)^2))/3 := by
    conv_lhs => rw [he t]
    exact Plasma.fixed_terms G A i _
  simp_rw [hh]
  apply D2.affine
  apply D2.sum
  intro j hj
  have hn := (mem_erase.mp hj).1
  have h : 0 < d (A i) (A j) := by simpa [matrix,Ne.symm hn] using ha i j (Ne.symm hn)
  simpa only [P.start] using (hp.curve j hn).logarithm (by rw [P.start]; positivity)

include ha in
omit [MeasurableSpace X] in
theorem trace {P : Axes d A} (hp : Orthonormal P i) :
    tail P.x i + tail P.y i = ((m:ℝ)-1)/3 := by
  rw [tail,tail,← add_div,← neg_add,← sum_add_distrib]
  have h (j) (hj : j ∈ univ.erase i) :
      ((1/2 - d (A i) (A j)^2) * d (A i) (A j)^2 - P.x.q (i,j)^2)/(d (A i) (A j)^2)^2 +
      ((1/2 - d (A i) (A j)^2) * d (A i) (A j)^2 - P.y.q (i,j)^2)/(d (A i) (A j)^2)^2 =
        -1 := by
    have hn := (mem_erase.mp hj).1
    have hd : 0 < d (A i) (A j) := by simpa [matrix,Ne.symm hn] using ha i j (Ne.symm hn)
    rw [← add_div,div_eq_iff (by positivity)]
    linarith only [hp.speed j hn]
  rw [sum_congr rfl h,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (show 1 ≤ m from Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))]
  push_cast
  ring

end Laughlin.Contact
