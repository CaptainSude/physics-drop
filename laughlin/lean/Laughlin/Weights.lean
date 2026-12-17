import Laughlin.Stars

/-!
# Integrating the subcritical weights

One anchor may be fixed. This version is also used for the angular
integral on the critical six-particle shell.
-/

noncomputable section
open MeasureTheory Function Real Finset
namespace Laughlin.Tracer

variable {m n : ℕ} {X : Type*}

/-- A distance matrix with diagonal set to 1 (the logarithmic identity). -/
def matrix (d : X → X → ℝ) (x : Fin m → X) : Distances m :=
  fun i j ↦ if i = j then 1 else d (x i) (x j)

/-- Attach one fixed vertex. Its distances are prescribed by h. -/
def attachVertex (d : Distances m) (h : Fin m → ℝ) : Distances (m+1) :=
  Fin.cons (Fin.cons 1 h) (fun i ↦ Fin.cons (h i) (d i))

theorem attach_weight (d : Distances m) (h : Fin m → ℝ) :
    weight (attachVertex d h) = weight d * ∏ i, singular (2/3) (h i) := by
  unfold weight singular
  rw [← exp_sum, ← exp_add]
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [attachVertex, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, log_one,
    sum_add_distrib, ← mul_sum]
  ring

theorem row_free (d : X → X → ℝ) (x : Fin (n+1) → X) (i : Fin (n+1)) :
    row (matrix d x) i = star i (fun _ ↦ 1)
      (fun _ a b ↦ singular (exponent (n+1)) (d a b)) x := by
  rw [row, Fin.prod_univ_succAbove _ i]
  simp [matrix, star, Ne.symm (Fin.succAbove_ne _ _)]

theorem row_attached (d : X → X → ℝ) (a : X → ℝ) (x : Fin (n+1) → X) (i : Fin (n+1)) :
    row (attachVertex (matrix d x) (a ∘ x)) i.succ =
      star i (fun y ↦ singular (exponent (n+2)) (a y))
        (fun _ y z ↦ singular (exponent (n+2)) (d y z)) x := by
  rw [row, Fin.prod_univ_succ]
  simp only [attachVertex, Fin.cons_succ, Fin.cons_zero, Function.comp_apply]
  rw [Fin.prod_univ_succAbove _ i]
  simp [matrix, star, Ne.symm (Fin.succAbove_ne _ _)]

theorem row_root (d : X → X → ℝ) (a : X → ℝ) (x : Fin m → X) :
    row (attachVertex (matrix d x) (a ∘ x)) 0 = ∏ i, singular (exponent (m+1)) (a (x i)) := by
  rw [row, Fin.prod_univ_succ]
  simp [attachVertex]

variable [MeasurableSpace X] {μ : Measure X}

theorem measurable_singular {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun x ↦ singular a (f x)) :=
  (measurable_const.mul hf.log).exp

theorem measurable_weight {d : X → X → ℝ} (hd : Measurable (uncurry d)) (m : ℕ) :
    Measurable (fun x : Fin m → X ↦ weight (matrix d x)) := by
  apply Measurable.exp
  apply Measurable.div _ measurable_const
  apply Measurable.neg
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [matrix, hij]
  · simp only [matrix, if_neg hij]
    have hm : Measurable (fun x : Fin m → X ↦ (x i,x j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (hd.comp hm).log

theorem measurable_fixed {d : X → X → ℝ} (hd : Measurable (uncurry d))
    {a : X → ℝ} (ha : Measurable a) (m : ℕ) :
    Measurable (fun x : Fin m → X ↦ weight (attachVertex (matrix d x) (a ∘ x))) := by
  simp only [attach_weight, Function.comp_apply]
  refine (measurable_weight hd m).mul ?_
  exact Finset.measurable_prod _ fun i _ ↦ measurable_singular (ha.comp (measurable_pi_apply i)) _

variable [IsFiniteMeasure μ] {d : X → X → ℝ} {C : ℝ}

/-- The inverse exponent on one radial integral is (n+1)/3. -/
theorem row_integral
    (h : RowBound μ (fun y z ↦ singular (exponent (n+1)) (d y z)) C)
    (i : Fin (n+1)) :
    Integrable (fun x ↦ row (matrix d x) i) (configMeasure μ (n+1)) ∧
    (∫ x, row (matrix d x) i ∂configMeasure μ (n+1)) ≤ μ.real Set.univ * C^n := by
  simp_rw [row_free]
  simpa [integral_const] using star_integral i (measurable_const (a := (1:ℝ)))
    (fun _ ↦ zero_le_one) (integrable_const _) (fun _ ↦ h)

theorem weight_integrable (hd : Measurable (uncurry d))
    (h : RowBound μ (fun y z ↦ singular (exponent (n+1)) (d y z)) C) :
    Integrable (fun x ↦ weight (matrix d x)) (configMeasure μ (n+1)) := by
  have hs := integrable_finset_sum univ (f := fun i x ↦ row (matrix d x) i)
    (fun i _ ↦ (row_integral h i).1)
  exact hs.mono' (measurable_weight hd _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (weight_pos _)]; exact star_cover _)

theorem fixed_integrable (hd : Measurable (uncurry d))
    (h : RowBound μ (fun y z ↦ singular (exponent (n+2)) (d y z)) C)
    {a : X → ℝ} (ha : Measurable a)
    (hi : Integrable (fun y ↦ singular (exponent (n+2)) (a y)) μ) :
    Integrable (fun x ↦ weight (attachVertex (matrix d x) (a ∘ x)))
      (configMeasure μ (n+1)) := by
  have hr : ∀ i, Integrable
      (fun x ↦ row (attachVertex (matrix d x) (a ∘ x)) i)
      (configMeasure μ (n+1)) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp_rw [row_root]
      exact Integrable.fin_nat_prod (f := fun _ y ↦ singular (exponent (n+2)) (a y))
        (μ := fun _ ↦ μ) (fun _ ↦ hi)
    | succ j =>
      simp_rw [row_attached]
      exact (star_integral j (measurable_singular ha _) (fun _ ↦ (singular_pos _ _).le)
        hi (fun _ ↦ h)).1
  refine (integrable_finset_sum univ (fun i _ ↦ hr i)).mono'
    (measurable_fixed hd ha _).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos _)]; exact star_cover _

end Laughlin.Tracer
