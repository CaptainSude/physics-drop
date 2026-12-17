import Laughlin.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An integrability estimate for attractive pair weights

Writing the pair energy as an average of energies of stars reduces all
integrals below the threshold to one-variable estimates. We also prove a
version with different kernels on different edges; one edge can then be
restricted to the tail. Diagonals of a distance matrix are assigned 1, and
other null sets can be given arbitrary finite values when taking integrals.
-/

noncomputable section
open MeasureTheory Function Real Finset
namespace Laughlin.Tracer

variable {m n : ℕ}

/-- Equal to r to the power −a for r positive. -/
def singular (a r : ℝ) := exp (-a * log r)

theorem singular_pos (a r : ℝ) : 0 < singular a r := exp_pos _

theorem singular_rpow (a : ℝ) {r : ℝ} (hr : 0 < r) :
    singular a r = r ^ (-a) := by
  rw [singular, Real.rpow_def_of_pos hr, mul_comm]

theorem singular_anti {a r t : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hrt : r ≤ t) :
    singular a t ≤ singular a r :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.log_le_log hr hrt) (by linarith))

@[simp] theorem singular_one (a : ℝ) : singular a 1 = 1 := by simp [singular]

abbrev Distances (m : ℕ) := Fin m → Fin m → ℝ

/-- With a symmetric matrix and unit diagonal this is the product over all
unordered edges of the inverse two-thirds power. -/
def weight (d : Distances m) := exp (-(∑ i, ∑ j, log (d i j))/3)

def exponent (m : ℕ) := (m:ℝ) / 3

def row (d : Distances m) (i : Fin m) := ∏ j, singular (exponent m) (d i j)

theorem weight_pos (d : Distances m) : 0 < weight d := exp_pos _

theorem row_pos (d : Distances m) (i : Fin m) : 0 < row d i :=
  prod_pos (fun _ _ ↦ singular_pos _ _)

theorem row_eq (d : Distances m) (i : Fin m) :
    row d i = exp (-exponent m * ∑ j, log (d i j)) := by
  simp only [row, singular, Finset.mul_sum, Real.exp_sum]

/-- Choosing a largest star is sufficient for an integral upper bound. -/
theorem star_cover [NeZero m] (d : Distances m) :
    weight d ≤ ∑ i, row d i := by
  obtain ⟨i, hi, h⟩ := exists_min_image univ (fun i ↦ ∑ j, log (d i j)) univ_nonempty
  refine le_trans ?_ (single_le_sum (f := row d) (fun j _ ↦ (row_pos d j).le) hi)
  rw [weight, row_eq, exp_le_exp, exponent]
  have hh := sum_le_sum (s := univ)
    (f := fun _ : Fin m ↦ ∑ j, log (d i j)) (g := fun k ↦ ∑ j, log (d k j)) h
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  linarith only [hh]

theorem exponent_subcritical (m : ℕ) : exponent m < 2 ↔ m < 6 := by
  unfold exponent
  rw [show (m:ℝ) / 3 < 2 ↔ (m:ℝ) < 6 by constructor <;> intro h <;> linarith]
  norm_cast

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An integral bound for each row of a nonnegative kernel. -/
structure RowBound (μ : Measure X) (g : X → X → ℝ) (C : ℝ) : Prop where
  meas : Measurable (uncurry g)
  nn : ∀ x y, 0 ≤ g x y
  integrable : ∀ x, Integrable (g x) μ
  bound : ∀ x, (∫ y, g x y ∂μ) ≤ C

abbrev configMeasure (μ : Measure X) (m : ℕ) := Measure.pi (fun _ : Fin m ↦ μ)

/-- A center with n independent other coordinates. The function h may
include interaction with an additional fixed anchor. -/
def star (i : Fin (n+1)) (h : X → ℝ) (g : Fin n → X → X → ℝ)
    (x : Fin (n+1) → X) := h (x i) * ∏ j, g j (x i) (x (i.succAbove j))

theorem star_integral [IsFiniteMeasure μ] (i : Fin (n+1)) {h : X → ℝ}
    (hm : Measurable h) (hn : ∀ x, 0 ≤ h x) (hh : Integrable h μ)
    {g : Fin n → X → X → ℝ} {C : Fin n → ℝ} (hg : ∀ j, RowBound μ (g j) (C j)) :
    Integrable (star i h g) (configMeasure μ (n+1)) ∧
    (∫ x, star i h g x ∂configMeasure μ (n+1)) ≤ (∫ x, h x ∂μ) * ∏ j, C j := by
  let ν := configMeasure μ n
  let f := fun p : X × (Fin n → X) ↦ h p.1 * ∏ j, g j p.1 (p.2 j)
  have fm : Measurable f := by
    apply (hm.comp measurable_fst).mul
    apply Finset.measurable_prod
    intro j _
    exact (hg j).meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have fn : ∀ p, 0 ≤ f p := fun p ↦ mul_nonneg (hn _) (prod_nonneg fun j _ ↦ (hg j).nn _ _)
  have fe : ∀ x, (∫ y, f (x,y) ∂ν) ≤ h x * ∏ j, C j := by
    intro x
    dsimp only [f]
    rw [integral_const_mul, integral_fin_nat_prod_eq_prod (fun j ↦ g j x)]
    exact mul_le_mul_of_nonneg_left (prod_le_prod
      (fun j _ ↦ integral_nonneg ((hg j).nn x)) (fun j _ ↦ (hg j).bound x)) (hn _)
  have fi : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff fm.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun x ↦ (Integrable.fin_nat_prod
        (f := fun j ↦ g j x) (μ := fun _ ↦ μ) (fun j ↦ (hg j).integrable x)).const_mul (h x)
    · refine (hh.mul_const (∏ j, C j)).mono'
        fm.aestronglyMeasurable.norm.integral_prod_right' ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg (fn _)]
      rw [abs_of_nonneg (integral_nonneg fun y ↦ fn (x,y))]
      exact fe x
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) i
  have hp : MeasurePreserving (⇑e.symm) (μ.prod ν) (configMeasure μ (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ ↦ μ) i).symm
  have he : (star i h g) ∘ e.symm = f := by
    funext p
    simp only [Function.comp_apply, star, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, f]
  constructor
  · rw [← hp.integrable_comp_emb e.symm.measurableEmbedding, he]
    exact fi
  · rw [← hp.integral_comp' (star i h g)]
    change (∫ x, ((star i h g) ∘ e.symm) x ∂μ.prod ν) ≤ _
    rw [he, integral_prod f fi, ← integral_mul_const]
    exact integral_mono fi.integral_prod_left (hh.mul_const _) fe

end Laughlin.Tracer
