import Laughlin.SpinOrthogonal
import Laughlin.BargmannSection

/-! # Orthogonal coordinates for the two physical normalization integrals -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}

structure Parseval (μ : Measure X) (q : ℕ) (c : ℝ) (wgt : ℕ → ℝ)
    (F : Index n → (Fin n → X) → ℂ) : Prop where
  mixed : ∀ {e f : Index n}, (∀ i, e i ≤ q) → (∀ i, f i ≤ q) →
    Integrable (fun z ↦ F e z * conj (F f z)) (Tracer.configMeasure μ n)
  diagonal : ∀ {e f : Index n}, (∀ i, e i ≤ q) → (∀ i, f i ≤ q) →
    (∫ z, F e z * conj (F f z) ∂Tracer.configMeasure μ n) =
      if e = f then (↑(c*Rim.volume wgt e):ℂ) else 0

variable {ι : Type*} {s : Finset ι} {b : ι → Index n}

theorem Parseval.sum (M : Parseval μ q c wgt F)
    (cap : ∀ i ∈ s, ∀ l, b i l ≤ q) (unique : Set.InjOn b s) (u : ι → ℂ) :
    (∫ z, ‖∑ i ∈ s, u i * F (b i) z‖^2 ∂Tracer.configMeasure μ n) =
      ∑ i ∈ s, ‖u i‖^2 * (c * Rim.volume wgt (b i)) := by
  classical
  let G := fun i j (z : Fin n → X) ↦
    (u i * conj (u j)) * (F (b i) z * conj (F (b j) z))
  have he (z : Fin n → X) : (↑(‖∑ i ∈ s, u i * F (b i) z‖^2):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, G i j z := by
    rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [map_mul]; unfold G; ring
  have hi (i) (h' : i ∈ s) (j) (hj : j ∈ s) :
      Integrable (G i j) (Tracer.configMeasure μ n) :=
    (M.mixed (cap _ h') (cap _ hj)).const_mul _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i hi' ↦ integrable_finset_sum _ (hi i hi'))]
  refine sum_congr rfl fun i hi' ↦ ?_
  rw [integral_finset_sum _ (hi i hi'),sum_eq_single_of_mem i hi']
  · unfold G
    rw [integral_const_mul,M.diagonal (cap _ hi') (cap _ hi'),if_pos rfl,
      Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
    simp only [Complex.ofReal_mul]
  intro j hj hn
  have hne : b i ≠ b j := fun he' ↦ hn (unique hj hi' he'.symm)
  simp only [G,integral_const_mul,M.diagonal (cap _ hi') (cap _ hj),if_neg hne,mul_zero]

theorem plane_rule (q n) : Parseval plane q 1 flat (n := n) power where
  mixed _ _ := plane_mixed.1
  diagonal _ _ := by simpa only [one_mul] using plane_diagonal

end Laughlin.Split
