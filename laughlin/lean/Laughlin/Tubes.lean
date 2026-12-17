import Laughlin.RadialTest

/-! # Summing the tube estimates with a pointwise bound off the tubes -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Finset Tracer

variable {X : Type*} {m : ℕ} {d : X → X → ℝ} {a r B : ℝ}

abbrev Config (X : Type*) (m : ℕ) := Fin m → X

def angleSq (d : X → X → ℝ) (i j : Fin m) (x : Config X m) := d (x i) (x j) ^ 2

def correction (d : X → X → ℝ) (r : ℝ) (f : Config X m → ℝ)
    (v : Fin m → Fin m → Config X m → ℝ) (i j : Fin m) (x : Config X m) :=
  if i = j then 0 else oscillation (r^2) (angleSq d i j x) (f x) (v i j x)

variable [MeasurableSpace X] {μ : Measure X}
  {f g p : Config X m → ℝ} {v : Fin m → Fin m → Config X m → ℝ}

def Tubes (μ : Measure X) (d : X → X → ℝ) (f g : Config X m → ℝ)
    (v : Fin m → Fin m → Config X m → ℝ) :=
  ∀ i j, i ≠ j → RadialTest (configMeasure μ m) (angleSq d i j) f g (v i j)

namespace Tubes
variable (H : Tubes μ d f g v)
include H

theorem cancel (hr : 0 < r) (i j) :
    Integrable (correction d r f v i j) (configMeasure μ m) ∧
      ∫ x, correction d r f v i j x ∂configMeasure μ m = 0 := by
  unfold correction
  by_cases hij : i = j
  · simp [hij]
  simpa only [if_neg hij] using (H i j hij).cancel (pow_pos hr 2)

theorem dominate (G : SphereArea μ d) (hr : 0 < r) (ha : 0 < a) (x : Config X m)
    (hf : 0 ≤ f x) (hg : 0 ≤ g x) (hp : 0 ≤ p x) (far : Apart d r x → f x ≤ p x) :
    f x ≤ p x + ∑ i, ∑ j, (allowance a (r^2) (f x) (g x) + correction d r f v i j x) := by
  have nn (i j) : 0 ≤ allowance a (r^2) (f x) (g x) + correction d r f v i j x := by
    rw [correction]
    split
    · unfold allowance; positivity
    next hij => exact (bump ha (pow_pos hr _) (sq_nonneg _) hf hg ((H i j hij).diff x)).1
  by_cases h : Apart d r x
  · exact (far h).trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ nn _ _))
  unfold Apart at h
  push_neg at h
  obtain ⟨i,j,hij,hd⟩ := h
  apply le_trans _ (le_add_of_nonneg_left hp)
  apply le_trans _ (single_le_sum (fun _ _ ↦ sum_nonneg (fun _ _ ↦ nn _ _)) (mem_univ i))
  apply le_trans _ (single_le_sum (fun _ _ ↦ nn _ _) (mem_univ j))
  rw [correction,if_neg hij]
  exact (bump ha (pow_pos hr _) (sq_nonneg _) hf hg ((H i j hij).diff x)).2
    (pow_le_pow_left₀ ((G.area _).nn _) hd.le 2)

theorem mass (G : SphereArea μ d) (hr : 0 < r) (ha : 0 < a)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hp : ∀ x, 0 ≤ p x)
    (fi : Integrable f (configMeasure μ m)) (gi : Integrable g (configMeasure μ m))
    (pi : Integrable p (configMeasure μ m))
    (far : ∀ x, Apart d r x → f x ≤ p x) :
    ∫ x, f x ∂configMeasure μ m ≤ (∫ x, p x ∂configMeasure μ m) +
      (m:ℝ)^2 * allowance a (r^2) (∫ x, f x ∂configMeasure μ m) (∫ x, g x ∂configMeasure μ m) := by
  let ν := configMeasure μ m
  let u := fun x ↦ allowance a (r^2) (f x) (g x)
  let z := fun i j x ↦ u x + correction d r f v i j x
  have hi : Integrable u ν := (fi.const_mul _).add (gi.const_mul _)
  have hz (i j) : Integrable (z i j) ν := hi.add (H.cancel hr i j).1
  have hw (i) := integrable_finset_sum univ (fun j _ ↦ hz i j)
  have hh := integrable_finset_sum univ (fun i _ ↦ hw i)
  calc
    _ ≤ ∫ x, p x + ∑ i, ∑ j, z i j x ∂ν := integral_mono fi (pi.add hh)
      (fun x ↦ H.dominate G hr ha x (hf x) (hg x) (hp x) (far x))
    _ = _ := by
      rw [integral_add pi hh,integral_finset_sum _ (fun i _ ↦ hw i)]
      have eq (i j) : ∫ x, z i j x ∂ν = ∫ x, u x ∂ν := by
        unfold z
        rw [integral_add hi (H.cancel hr i j).1,(H.cancel hr i j).2,add_zero]
      have he (i) : ∫ x, ∑ j, z i j x ∂ν = m * ∫ x, u x ∂ν := by
        rw [integral_finset_sum _ (fun j _ ↦ hz i j)]
        simp [eq]
      simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,u,allowance]
      rw [integral_add (fi.const_mul _) (gi.const_mul _),integral_const_mul,integral_const_mul]
      ring

end Tubes
end Laughlin.Motion

