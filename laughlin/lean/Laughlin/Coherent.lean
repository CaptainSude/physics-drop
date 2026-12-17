import Laughlin.Clipping
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Hilbert–Schmidt perturbation estimate for a pair column

The two Boolean slots represent the coherent orbital and its first
excitation. In a fixed orthonormal family of orbitals, s denotes a real
diagonal change of the coordinates. The required inputs are the CAR
bound on one annihilator and the two single-orbital Schur resolutions.
-/
noncomputable section
open MeasureTheory Finset Real
namespace Laughlin.Jets

variable {X E Y : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {q n : ℕ} {s t : Fin n → ℝ} {M : ℝ}

def pair (c : (Fin n → ℝ) → Bool → X → E →ₗ[ℝ] E) (s : Fin n → ℝ) (u : E) (x : X) :=
  c s true x (c s false x u)

/-- p is the squared modulus of a one-particle overlap. The resolution
is for differences of two vectors in the same coherent representation. -/
structure Coherent (μ : Measure X) (q : ℕ) (D : (Fin n → ℝ) → E →ₗ[ℝ] Y) where
  flux : 1 ≤ q
  p : Bool → X → Fin n → ℝ
  nn : ∀ j x i, 0 ≤ p j x i
  bessel : ∀ j x, ∑ i, p j x i ≤ 1
  int : ∀ j i, Integrable (fun x ↦ p j x i) μ
  schur : ∀ j i, ∫ x, p j x i ∂μ = 1 / ((q:ℝ)+1)
  c : (Fin n → ℝ) → Bool → X → E →ₗ[ℝ] E
  zero : ∀ j x u, c 0 j x u = 0
  car : ∀ s t j x u, ‖c s j x u - c t j x u‖^2 ≤
    (∑ i, (s i - t i)^2 * p j x i) * ‖u‖^2
  regular : ∀ s t u, Integrable (fun x ↦ ‖pair c s u x - pair c t u x‖^2) μ
  resolution : ∀ s t u, ‖D s u - D t u‖^2 = (2*(q:ℝ)-1) *
    ∫ x, ‖pair c s u x - pair c t u x‖^2 ∂μ

namespace Coherent
variable {D : (Fin n → ℝ) → E →ₗ[ℝ] Y} (C : Coherent μ q D)

def weight (s t : Fin n → ℝ) (j x) := ∑ i, (s i - t i)^2 * C.p j x i

theorem weight_nn (s t j x) : 0 ≤ C.weight s t j x :=
  sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (C.nn _ _ i)

theorem weight_int (s t j) : Integrable (C.weight s t j) μ :=
  integrable_finset_sum univ (fun i _ ↦ (C.int j i).const_mul ((s i - t i)^2))

theorem weight_mean (s t j) :
    ∫ x, C.weight s t j x ∂μ = distanceSq s t * (1 / ((q:ℝ)+1)) := by
  unfold weight distanceSq
  rw [integral_finset_sum univ (fun i _ ↦ (C.int j i).const_mul ((s i - t i)^2)),sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [integral_const_mul,C.schur]

theorem bound (hs : ∀ i, 0 ≤ s i ∧ s i ≤ M) (j x u) :
    ‖C.c s j x u‖^2 ≤ M^2 * ‖u‖^2 := by
  have h := C.car s 0 j x u
  simp only [C.zero,Pi.zero_apply,sub_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (mul_le_of_le_one_right (sq_nonneg M) (C.bessel j x))
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hs i).1 (hs i).2 _) (C.nn _ _ _)

theorem slots (hs : ∀ i, 0 ≤ s i ∧ s i ≤ M) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ M) (u x) :
    ‖pair C.c s u x - pair C.c t u x‖^2 ≤
      (2*M^2*‖u‖^2) * (C.weight s t true x + C.weight s t false x) := by
  let w := C.c t true x (C.c s false x u)
  have h₁ : ‖pair C.c s u x - w‖^2 ≤ C.weight s t true x * (M^2 * ‖u‖^2) :=
    (C.car s t true x _).trans (mul_le_mul_of_nonneg_left (C.bound hs _ _ _)
      (C.weight_nn ..))
  have h₂ : ‖w - pair C.c t u x‖^2 ≤ M^2 * (C.weight s t false x * ‖u‖^2) := by
    unfold pair w
    rw [← map_sub]
    exact (C.bound ht _ _ _).trans (mul_le_mul_of_nonneg_left (C.car s t _ _ _) (sq_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ w _) 2).trans
  linarith only [h₁,h₂,sq_nonneg (‖pair C.c s u x - w‖ - ‖w - pair C.c t u x‖)]

include C in
theorem estimate_sq (hs : ∀ i, 0 ≤ s i ∧ s i ≤ M) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ M) (u) :
    ‖D s u - D t u‖^2 ≤ 8 * M^2 * distanceSq s t * ‖u‖^2 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast C.flux
  have hp : 0 ≤ 2*(q:ℝ)-1 := by linarith
  have hd : 0 ≤ distanceSq s t := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [C.resolution]
  apply le_trans (mul_le_mul_of_nonneg_left (integral_mono (C.regular s t u)
    (((C.weight_int s t true).add (C.weight_int s t false)).const_mul (2*M^2*‖u‖^2))
    (C.slots hs ht u)) hp)
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (C.weight_int ..) (C.weight_int ..),
    C.weight_mean,C.weight_mean]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 2*(q:ℝ)-1 ≤ 2*((q:ℝ)+1) by linarith) (by positivity))
  apply le_of_eq
  field_simp
  ring

include C in
theorem estimate (hm : 0 ≤ M) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ M)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ M) (u) :
    ‖D s u - D t u‖ ≤ 3*M*√(distanceSq s t) * ‖u‖ := by
  have hd : 0 ≤ distanceSq s t := sum_nonneg fun _ _ ↦ sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (C.estimate_sq hs ht u).trans
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hd]
  gcongr
  norm_num

end Coherent
end Laughlin.Jets

