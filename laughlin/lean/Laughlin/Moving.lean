import Laughlin.Partition
import Laughlin.Roots

/-!
# Moving one pin on a circle

In spinor coordinates a point of half-chord distance r from a is
√(1−r²) a + r z a⊥ with |z|=1. The determinant against any fixed
spinor is therefore affine in z. We only require this elementary
coordinate identity and prove the estimate for the actual integral.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Laughlin.Tracer.Plasma

variable {N m : ℕ} {S : Type*} {δ : S → S → ℝ} {r : ℝ}

structure RingAt (δ : S → S → ℝ) (a : S) (r : ℝ) where
  move : ℂ → S
  u : S → ℂ
  v : S → ℂ
  step : ∀ z, ‖z‖ = 1 → δ a (move z) = r
  center : ∀ x, ‖u x‖ = δ a x
  rotated : ∀ z, ‖z‖ = 1 → ∀ x,
    δ (move z) x = ‖z * v x + (↑(√(1-r^2)) : ℂ) * u x‖

def Rings (δ : S → S → ℝ) : Prop :=
  ∀ x r, 0 < r → r < 1 → Nonempty (RingAt δ x r)

namespace RingAt
variable {a : S} (B : RingAt δ a r)

def path (N k : ℕ) := B.move (root N ^ k)

theorem step_length (N k : ℕ) : δ a (B.path N k) = r :=
  B.step _ (by rw [norm_pow, root_norm, one_pow])

theorem mean (x : Fin N → S) (hr : r^2 ≤ 1) :
    ((N:ℝ)+1) * ((1-r^2)^N * insertion δ a x) ≤
      ∑ k ∈ range (N+1), insertion δ (B.path N k) x := by
  let b := √(1-r^2)
  let u : Fin N → ℂ := fun i ↦ ↑b * B.u (x i)
  let v := B.v ∘ x
  have he : ‖∏ i, u i‖^2 = (1-r^2)^N * insertion δ a x := by
    rw [norm_prod, ← prod_pow]
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, b, abs_of_nonneg (sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr), B.center, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin, insertion]
  have he' (k : ℕ) :
      ‖affine u v (root N^k)‖^2 = insertion δ (B.path N k) x := by
    rw [affine, norm_prod, ← prod_pow, insertion]
    apply prod_congr rfl
    intro i _
    rw [path, B.rotated _ (by rw [norm_pow, root_norm, one_pow])]
    rfl
  simpa only [he,he'] using affine_square u v

theorem kernel_mean (A : Fin m → S) (i : Fin m) (D : RingAt δ (A i) r)
    (x : Fin N → S) (hr : r^2 ≤ 1) :
    ((N:ℝ)+1) * ((1-r^2)^N * kernel δ A x) ≤
      ∑ k ∈ range (N+1), kernel δ (Function.update A i (D.path N k)) x := by
  let b := reservoir δ x * ∏ j ∈ univ.erase i, insertion δ (A j) x
  have hb : 0 ≤ b :=
    mul_nonneg (reservoir_nn _ _) (prod_nonneg fun _ _ ↦ insertion_nn _ _ _)
  have h := mul_le_mul_of_nonneg_left (D.mean x hr) hb
  rw [mul_sum] at h
  simp_rw [kernel_change]
  rw [kernel_bare _ _ _ i]
  refine le_trans ?_ h
  unfold b
  exact le_of_eq (by ring)

variable [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  (G : SphereArea ν δ)
include G

theorem Z_mean (N : ℕ) (A : Fin m → S) (i : Fin m) (D : RingAt δ (A i) r)
    (hr : r^2 ≤ 1) :
    ((N:ℝ)+1) * ((1-r^2)^N * Z ν δ N A) ≤
      ∑ k ∈ range (N+1), Z ν δ N (Function.update A i (D.path N k)) := by
  let f := fun k ↦ kernel δ (Function.update A i (D.path N k)) (N := N)
  have hf (k) : Integrable (f k) (configMeasure ν N) := kernel_int G N _
  have h := integral_mono
    (((kernel_int G N A).const_mul ((1-r^2)^N)).const_mul ((N:ℝ)+1))
    (integrable_finset_sum (range (N+1)) (fun k _ ↦ hf k))
    (fun x ↦ kernel_mean A i D x hr)
  rw [integral_const_mul, integral_const_mul, integral_finset_sum _ (fun k _ ↦ hf k)] at h
  exact h

theorem choose_rotation (N : ℕ) (A : Fin m → S) (i : Fin m) (D : RingAt δ (A i) r)
    (hr : r^2 ≤ 1) :
    ∃ p : S, δ (A i) p = r ∧
      (1-r^2)^N * Z ν δ N A ≤ Z ν δ N (Function.update A i p) := by
  let f := fun k ↦ Z ν δ N (Function.update A i (D.path N k))
  obtain ⟨k,_,hk⟩ := exists_max_image (range (N+1)) f (by simp)
  refine ⟨D.path N k,D.step_length _ _,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N+1)
  apply (Z_mean G N A i D hr).trans
  exact (sum_le_sum hk).trans (by simp [f])

end RingAt
end Laughlin.Tracer.Plasma

