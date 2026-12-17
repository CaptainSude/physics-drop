import Laughlin.Radial

/-!
# Finiteness of the six-particle shape integral

Put the first endpoint at 0, normalize the farthest point to 1, and use
four free coordinates on the unit disc. Each free vertex is at distance
at least 1/2 from one endpoint. Paying for that edge by a constant leaves
the same five-vertex estimate as in the subcritical problem, with one
anchor whose distance function is the minimum of the two distances.
-/

noncomputable section
open MeasureTheory Function Real Finset
namespace Laughlin.Tracer

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {d : X → X → ℝ} {C : ℝ} {n : ℕ}

/-- Valid both for spherical half-chord distance and the unit Euclidean
disc with their respective area measures. -/
structure Geometry (μ : Measure X) (d : X → X → ℝ) (C : ℝ) : Prop where
  meas : Measurable (uncurry d)
  area : ∀ x, AreaGrowth μ (d x) C
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

theorem Geometry.row_inner [IsFiniteMeasure μ] (G : Geometry μ d C) {m : ℕ} (hm : m < 6) :
    RowBound μ (fun y z ↦ singular (exponent m) (d y z)) (innerCost C (exponent m)) := by
  have h := fun x ↦ (G.area x).inner (by unfold exponent; positivity)
    ((exponent_subcritical m).mpr hm)
  exact ⟨measurable_singular G.meas _, fun _ _ ↦ (singular_pos _ _).le,
    fun x ↦ (h x).1, fun x ↦ (h x).2⟩

theorem Geometry.subcritical [IsFiniteMeasure μ] (G : Geometry μ d C) (hn : n+1 < 6) :
    Integrable (fun x ↦ weight (matrix d x)) (configMeasure μ (n+1)) :=
  weight_integrable G.meas (G.row_inner hn)

def anchored (d : X → X → ℝ) (a b : X) (x : Fin 4 → X) : Distances 6 :=
  attachVertex (attachVertex (matrix d x) (d a ∘ x)) (Fin.cons 1 (d b ∘ x))

def shape (d : X → X → ℝ) (a b : X) (x : Fin 4 → X) := weight (anchored d a b x)

def merged (d : X → X → ℝ) (a b : X) (x : X) := min (d a x) (d b x)

def anchorCost := singular (2/3) (1/2)

omit [MeasurableSpace X] in
theorem shape_eq (a b : X) (x : Fin 4 → X) :
    shape d a b x = weight (matrix d x) *
    ∏ i, (singular (2/3) (d a (x i)) * singular (2/3) (d b (x i))) := by
  unfold shape anchored
  rw [attach_weight, attach_weight, Fin.prod_univ_succ (n := 4)]
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, singular_one, one_mul,
    prod_mul_distrib, mul_assoc]

theorem merge_edge (G : Geometry μ d C) {a b : X} (hab : d a b = 1) (x : X) :
    singular (2/3) (d a x) * singular (2/3) (d b x) ≤
      anchorCost * singular (2/3) (merged d a b x) := by
  have h := G.triangle a x b
  rw [hab, G.symm x b] at h
  unfold merged
  rcases le_total (d a x) (d b x) with ha | hb
  · rw [min_eq_left ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (singular_anti (by norm_num)
      (by norm_num : (0:ℝ)<1/2) (by linarith)) (singular_pos _ _).le
  · rw [min_eq_right hb]
    exact mul_le_mul_of_nonneg_right (singular_anti (by norm_num)
      (by norm_num : (0:ℝ)<1/2) (by linarith)) (singular_pos _ _).le

theorem shape_domination (G : Geometry μ d C) {a b : X} (hab : d a b = 1) (x : Fin 4 → X) :
    shape d a b x ≤ anchorCost^4 * weight (attachVertex (matrix d x) (merged d a b ∘ x)) := by
  rw [shape_eq, attach_weight]
  refine le_trans (mul_le_mul_of_nonneg_left (prod_le_prod
    (fun i _ ↦ mul_nonneg (singular_pos _ _).le (singular_pos _ _).le)
    (fun i _ ↦ merge_edge G hab (x i))) (weight_pos _).le) ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_left_comm]
  exact le_rfl

theorem Geometry.meas_shape (G : Geometry μ d C) (a b : X) :
    Measurable (shape d a b) := by
  simp only [funext (shape_eq (d := d) a b)]
  refine (measurable_weight G.meas _).mul ?_
  apply Finset.measurable_prod
  intro i _
  exact (measurable_singular ((G.area a).meas.comp (measurable_pi_apply i)) _).mul
    (measurable_singular ((G.area b).meas.comp (measurable_pi_apply i)) _)

theorem Geometry.merged_integrable [IsFiniteMeasure μ] (G : Geometry μ d C) (a b : X) :
    Integrable (fun x ↦ singular (exponent 5) (merged d a b x)) μ := by
  have h := G.row_inner (by decide : 5 < 6)
  refine ((h.integrable a).add (h.integrable b)).mono'
    (measurable_singular ((G.area a).meas.min (G.area b).meas) _).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (singular_pos _ _), Pi.add_apply]
  unfold merged
  rcases le_total (d a x) (d b x) with he | he
  · rw [min_eq_left he]; exact le_add_of_nonneg_right (singular_pos _ _).le
  · rw [min_eq_right he]; exact le_add_of_nonneg_left (singular_pos _ _).le

theorem Geometry.shape_integrable [IsFiniteMeasure μ] (G : Geometry μ d C)
    {a b : X} (hab : d a b = 1) :
    Integrable (shape d a b) (configMeasure μ 4) := by
  have hi := fixed_integrable (n := 3) G.meas (G.row_inner (by decide)) (a := merged d a b)
    ((G.area a).meas.min (G.area b).meas) (G.merged_integrable a b)
  exact (hi.const_mul (anchorCost^4)).mono' (G.meas_shape a b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, shape, abs_of_pos (weight_pos _)]; exact shape_domination G hab x)

theorem positive_mass {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hi : Integrable f ν) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le) hi,
    show support f = Set.univ by ext x; exact iff_of_true (hp x).ne' (Set.mem_univ x)]
  simp

theorem Geometry.shape_mass_pos [IsProbabilityMeasure μ] (G : Geometry μ d C)
    {a b : X} (hab : d a b = 1) : 0 < ∫ x, shape d a b x ∂configMeasure μ 4 :=
  positive_mass (G.shape_integrable hab) (fun _ ↦ weight_pos _)

end Laughlin.Tracer
