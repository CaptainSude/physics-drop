import Laughlin.Farthest
import Laughlin.PolarRadius
import Laughlin.Uniform

/-!
# One-point stereographic input

A cap is parametrized by a unit disc rotated toward the specified
boundary point. The input is the elementary area element on this cap
and the chordal distance formula. All integrals in this input concern
one point. No particle weight or limiting statement occurs in it.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ENNReal
namespace Laughlin.Tracer.Six

variable {X S : Type*} {n : ℕ}

def pair (v w : S) (y : Fin n → S) : Fin (n+2) → S :=
  Fin.cons v (Fin.cons w y)

theorem sym_fixed {Y : Type*} {f : (Fin (n+1) → S) → Y} (hs : Symmetric f) (w : S) :
    Symmetric (fun y ↦ f (Fin.cons w y)) := by
  intro x e
  let e' := Equiv.Perm.decomposeFin.symm (0,e)
  have he : (Fin.cons w x : Fin (n+1) → S) ∘ e' = Fin.cons w (x ∘ e) := by
    ext i; cases i using Fin.cases <;> simp [e']
  exact (congrArg f he).symm.trans (hs (Fin.cons w x) e')

theorem sym_pair {Y : Type*} {f : (Fin (n+2) → S) → Y} (hs : Symmetric f)
    (v w : S) (x : Fin n → S) : f (pair w v x) = f (pair v w x) := by
  let e := Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)
  have he : (pair v w x) ∘ e = pair w v x := by
    ext i
    cases i using Fin.cases with
    | zero => simp [e,pair]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [e,pair]
      | succ i =>
        have h : i.succ.succ ≠ (Fin.succ 0 : Fin (n+2)) := fun he ↦ Fin.succ_ne_zero i (Fin.succ_injective _ he)
        simp only [Function.comp_apply, e, Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _) h, pair, Fin.cons_succ]
  rw [← he]; exact hs _ _

def element (d : X → X → ℝ) (a : X) (l : ℝ) (x : X) :=
  ENNReal.ofReal (areaFactor (exp l) (d a x))

def factors (d : X → X → ℝ) (a : X) (p : Chart X) :=
  ∏ i : Fin 4, element d a p.1 (p.2 i)

/-- Isometries, including reflection, preserve the squared norm. -/
def Rigid (δ : S → S → ℝ) {Y : Type*} (F : (Fin 6 → S) → Y) :=
  ∀ u v, matrix δ u = matrix δ v → F u = F v

theorem areaFactor_log {r : ℝ} (hr : 0 < r) (u : ℝ) :
    log (areaFactor r u) = 2 * log r - 2 * log (metricFactor r u) := by
  rw [areaFactor, log_div (pow_pos hr _).ne' (pow_pos (metric_pos _ _) _).ne',
    log_pow, log_pow, Nat.cast_ofNat]

theorem jac_product (d : X → X → ℝ) (a : X) (x : Disc X) {r : ℝ} (hr : 0 < r) :
    areaFactor r 1 * (∏ i, areaFactor r (d a (x i))) = jac r (radii d a x) := by
  have he : 0 < ∏ i, areaFactor r (d a (x i)) := prod_pos fun _ _ ↦ areaFactor_pos hr _
  apply Real.log_injOn_pos (mul_pos (areaFactor_pos hr _) he) (jac_pos _ _)
  rw [log_mul (areaFactor_pos hr _).ne' he.ne', log_prod _ _
    (fun _ _ ↦ (areaFactor_pos hr _).ne'), jac, log_exp, metricSum,
    Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4)]
  simp only [areaFactor_log hr, radii, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, show metricFactor r 0 = 1 by simp [metricFactor], log_one]
  push_cast; ring

theorem jac_factors (d : X → X → ℝ) (a : X) (p : Chart X) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (2*s*areaFactor (radius s p.1) 1) * factors d a (point s p) =
      ENNReal.ofReal (2*s) * ENNReal.ofReal (jac (radius s p.1) (radii d a p.2)) := by
  rw [← jac_product d a p.2 (radius_pos s p.1), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (areaFactor_pos (radius_pos _ _) _).le, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ ↦ (areaFactor_pos (radius_pos _ _) _).le), mul_assoc]
  rfl

variable [MeasurableSpace X] [MeasurableSpace S] {ν : Measure S} {μ : Measure X}
  {δ : S → S → ℝ} {d : X → X → ℝ} {a b : X} {C : ℝ}

structure Atlas (ν : Measure S) (δ : S → S → ℝ) (μ : Measure X) (d : X → X → ℝ)
    (a b : X) (C : ℝ) where
  sphere : SphereArea ν δ
  disc : Geometry μ d C
  endpoints : d a b = 1
  chart : Chart X → (Fin 6 → S)
  measurable : Measurable chart
  metric : ∀ p, matrix δ (chart p) = distances d a b p
  cap_map : ∀ w v, square δ w v ∈ Set.Ioo (0:ℝ) 1 →
    let l := logRadius (square δ w v)
    ∃ φ : X → S, Measurable φ ∧
      (∀ strict, ∀ f : S → ℝ≥0∞, Measurable f →
        (∫⁻ y, {y | compareRadius strict (δ w y) (δ w v)}.indicator f y ∂ν) =
          ∫⁻ u, element d a l u * f (φ u) ∂μ) ∧
      ∀ x : Disc X, matrix δ (pair v w (φ ∘ x)) = distances d a b (l,x)

theorem measurable_area {Z : Type*} [MeasurableSpace Z] {u r : Z → ℝ}
    (hr : Measurable r) (hu : Measurable u) :
    Measurable (fun z ↦ areaFactor (r z) (u z)) :=
  (hr.pow_const 2).div ((measurable_const.add
    ((hr.pow_const 2).mul (hu.pow_const 2))).pow_const 2)

namespace Atlas
variable (B : Atlas ν δ μ d a b C)

include B

theorem element_meas (l : ℝ) : Measurable (element d a l) := by
  exact (measurable_area measurable_const (B.disc.area a).meas).ennreal_ofReal

theorem factors_meas : Measurable (factors d a) := by
  apply Finset.measurable_prod
  intro i _
  exact (measurable_area measurable_fst.exp
    ((B.disc.area a).meas.comp ((measurable_pi_apply i).comp measurable_snd))).ennreal_ofReal

end Atlas
end Laughlin.Tracer.Six

