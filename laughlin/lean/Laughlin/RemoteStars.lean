import Laughlin.LowerTail

/-!
# A star with one exceptional edge

In the event of a large diameter, each possible center has at least one
edge with a larger admissible cutoff. We integrate with that cutoff over
the whole product space, summing over the finite choices of the edge.
-/
noncomputable section
open MeasureTheory Real Filter Finset
namespace Laughlin.Tracer.Concentration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {n : ℕ} {a ℓ R : ℝ}

def oneCut (ℓ R : ℝ) (j k : Fin n) := if k = j then R*ℓ else ℓ

theorem cut_pos (hl : 0 < ℓ) (hR : 0 < R) (j k : Fin n) : 0 < oneCut ℓ R j k := by
  unfold oneCut
  split <;> positivity

def mixed (d : X → X → ℝ) (a ℓ R : ℝ) (i : Fin (n+1)) (j : Fin n) :=
  star i (fun _ ↦ 1) (fun k x y ↦ singular a (max (d x y) (oneCut ℓ R j k)))

omit [MeasurableSpace X] in
theorem mixed_nn (i : Fin (n+1)) (j) (x) : 0 ≤ mixed d a ℓ R i j x :=
  mul_nonneg zero_le_one (prod_nonneg fun _ _ ↦ (singular_pos _ _).le)

theorem mixed_cost (hl : 0 < ℓ) (hR : 0 < R) (j : Fin n) (C a : ℝ) :
    (∏ k : Fin n, C * singular a (oneCut ℓ R j k)) =
      C^n * singular a ℓ ^ n * singular a R := by
  have h (k : Fin n) : C * singular a (oneCut ℓ R j k) =
      C * singular a ℓ * (if k = j then singular a R else 1) := by
    by_cases he : k = j
    · rw [oneCut, if_pos he, if_pos he, singular_mul _ hR hl]; ring
    · simp [oneCut, he]
  simp_rw [h]
  rw [prod_mul_distrib, prod_const, prod_ite_eq' _ j (fun _ ↦ singular a R)]
  simp [mul_pow]

theorem supercritical (hn : 6 < n+1) : 2 < exponent (n+1) := by
  have hh : (6:ℝ) < ↑(n+1) := by exact_mod_cast hn
  unfold exponent; linarith

variable (G : SphereArea μ d)
include G

theorem row_le {x : Fin (n+1) → X} (hl : 0 < ℓ) (hR : 0 < R)
    (i : Fin (n+1)) (j : Fin n) (hj : R*ℓ ≤ d (x i) (x (i.succAbove j)) + ℓ) :
    row (soften (matrix d x) ℓ) i ≤ mixed d (exponent (n+1)) ℓ R i j x := by
  have he : soften (matrix d x) ℓ = matrix (fun y z ↦ d y z + ℓ) x := by
    ext k l
    by_cases e : k = l <;> simp [soften,matrix,e]
  rw [he, row_free]
  simp only [mixed, star, one_mul]
  apply prod_le_prod (fun _ _ ↦ (singular_pos _ _).le)
  intro k _
  refine singular_anti (by unfold exponent; positivity) ((cut_pos hl hR j k).trans_le
    (le_max_right _ _)) (max_le (le_add_of_nonneg_right hl.le) ?_)
  by_cases heq : k = j
  · simpa [oneCut,heq] using hj
  · rw [oneCut, if_neg heq]
    exact le_add_of_nonneg_left ((G.area _).nn _)

variable [IsProbabilityMeasure μ]

theorem row_outer (ha : 2 < a) (hl : 0 < ℓ) :
    RowBound μ (fun x y ↦ singular a (max (d x y) ℓ))
      (outerCost 1 a * singular (a-2) ℓ) := by
  have h := fun x ↦ (G.area x).outer ha hl
  exact ⟨measurable_singular (G.meas.max measurable_const) _, fun _ _ ↦ (singular_pos _ _).le,
    fun x ↦ (h x).1, fun x ↦ (h x).2⟩

theorem mixed_integral (ha : 2 < a) (hl : 0 < ℓ) (hR : 0 < R)
    (i : Fin (n+1)) (j : Fin n) :
    Integrable (mixed d a ℓ R i j) (configMeasure μ (n+1)) ∧
    (∫ x, mixed d a ℓ R i j x ∂configMeasure μ (n+1)) ≤
      (outerCost 1 a)^n * singular (a-2) ℓ ^ n * singular (a-2) R := by
  have h := star_integral i (measurable_const (a := (1:ℝ)))
    (fun _ ↦ zero_le_one) (integrable_const _)
    (fun k ↦ row_outer G ha (cut_pos hl hR j k))
  rw [integral_const, measureReal_univ_eq_one, one_smul, one_mul,
    mixed_cost hl hR j] at h
  exact h

def cover (d : X → X → ℝ) (n : ℕ) (ℓ R : ℝ) (x : Fin (n+1) → X) :=
  ∑ i : Fin (n+1), ∑ j : Fin n, mixed d (exponent (n+1)) ℓ R i j x

omit G [IsProbabilityMeasure μ] [MeasurableSpace X] in
theorem cover_nn (d : X → X → ℝ) (n : ℕ) (ℓ R : ℝ) (x : Fin (n+1) → X) :
    0 ≤ cover d n ℓ R x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mixed_nn _ _ _

omit [IsProbabilityMeasure μ] in
theorem cover_bound {x : Fin (n+1) → X} (hl : 0 < ℓ) (hR : 0 < R)
    (h : ∀ i, ∃ j : Fin n, R*ℓ ≤ d (x i) (x (i.succAbove j)) + ℓ) :
    weight (soften (matrix d x) ℓ) ≤ cover d n ℓ R x := by
  apply (star_cover _).trans
  apply sum_le_sum
  intro i _
  obtain ⟨j,hj⟩ := h i
  exact (row_le G hl hR i j hj).trans
    (single_le_sum (f := fun k ↦ mixed d (exponent (n+1)) ℓ R i k x)
      (fun _ _ ↦ mixed_nn _ _ _) (mem_univ j))

def largeCost (n : ℕ) :=
  (↑(n+1):ℝ) * n * outerCost 1 (exponent (n+1)) ^ n

theorem cover_integral (hn : 6 < n+1) (hl : 0 < ℓ) (hR : 0 < R) :
    Integrable (cover d n ℓ R) (configMeasure μ (n+1)) ∧
    (∫ x, cover d n ℓ R x ∂configMeasure μ (n+1)) ≤
      largeCost n * singular (exponent (n+1)-2) R * scale n ℓ := by
  have h := mixed_integral (n := n) G (supercritical hn) hl hR
  have hi := fun i ↦ integrable_finset_sum univ (f := fun j ↦ mixed d (exponent (n+1)) ℓ R i j)
    (fun j _ ↦ (h i j).1)
  refine ⟨integrable_finset_sum univ (fun i _ ↦ hi i), ?_⟩
  unfold cover
  rw [integral_finset_sum _ (fun i _ ↦ hi i)]
  have h' := sum_le_sum (s := univ) fun i _ ↦
    sum_le_sum (s := univ) fun j _ ↦ (h i j).2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  refine le_trans ?_ (h'.trans ?_)
  · apply sum_le_sum; intro i _
    rw [integral_finset_sum _ (fun j _ ↦ (h i j).1)]
  · rw [scale_eq _ hl, largeCost]
    exact le_of_eq (by push_cast; ring)

end Laughlin.Tracer.Concentration

