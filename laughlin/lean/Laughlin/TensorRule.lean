import Laughlin.SplitParseval

/-! # Orthogonality and the spherical normalization factor for N particles -/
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

def basis (B : Axes μ d R) (a : X) (q : ℕ) (e : Index n) (x : Fin n → X) :=
  ∏ i, field B a q (e i) (x i)
def scalar (q n : ℕ) := (((q:ℝ)+1)⁻¹)^n

theorem scalar_pos (q n) : 0 < scalar q n := by unfold scalar; positivity

theorem product_identity (B : Axes μ d R) (a q) (e f : Index n) (x) :
    basis B a q e x * conj (basis B a q f x) =
      ∏ i, field B a q (e i) (x i) * conj (field B a q (f i) (x i)) := by
  rw [basis,basis,map_prod,← prod_mul_distrib]

theorem sphere_rule [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : Axes μ d R) (a q n) :
    Parseval μ q (scalar q n) (sphere q) (n := n) (basis B a q) where
  mixed {e f} _ _ := by
    simp_rw [product_identity]
    exact Integrable.fintype_prod (μ := fun _ ↦ μ)
      (f := fun i x ↦ field B a q (e i) x * conj (field B a q (f i) x))
      (fun _ ↦ finite_field ..)
  diagonal {e f} he hf := by
    simp_rw [product_identity]
    rw [integral_fintype_prod_eq_prod (μ := fun _ ↦ μ)
      (fun i x ↦ field B a q (e i) x * conj (field B a q (f i) x))]
    split
    · next h =>
      subst f
      simp_rw [diagonal_field B a (he _)]
      rw [← Complex.ofReal_prod,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      rfl
    next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (off_field B a (he _) (hf _) hi)

end Laughlin.Split
