import Laughlin.Relocation

/-!
# Integrating the screened force by doubling separation

Only an inverse-square bound in magnetic distance is used. At a given
scale we can relocate all labels for a cost proportional to its reciprocal.
The next bound is half as large.
-/
noncomputable section
open MeasureTheory Real
namespace Laughlin.Tracer

variable {X : Type*} {m : ℕ} {d : X → X → ℝ} {A B : Fin m → X}
  {r b C ℓ R : ℝ} {F : (Fin m → X) → ℝ} {paths : Routes d}

def stepCost (m : ℕ) (b C : ℝ) := routeCost m * (factor m + 2/b) * C

theorem stepCost_nn (m : ℕ) (hb : 0 < b) (hc : 0 ≤ C) : 0 ≤ stepCost m b C :=
  mul_nonneg (mul_nonneg (routeCost_nn _) (add_nonneg
    (zero_le_one.trans (factor_ge _)) (by positivity))) hc

theorem step_arithmetic (m : ℕ) {D : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (hl : 0 < ℓ)
    (h : D ≤ (factor m + 2/b)*r) :
    routeCost m * D * (C*ℓ / r^2) ≤ stepCost m b C * ℓ / r := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (routeCost_nn _))
    (by positivity : 0 ≤ C*ℓ/r^2)).trans ?_
  unfold stepCost; exact le_of_eq (by field_simp)

structure Scales (d : X → X → ℝ) (B : Fin m → X) (b R : ℝ) : Prop where
  macro_pos : 0 < b
  small : factor m*b ≤ 1/2
  onset : 1 ≤ R
  reference : Apart d (2*b) B

theorem Scales.half (P : Scales d B b R) : b ≤ 1/2 :=
  (le_mul_of_one_le_left P.macro_pos.le (factor_ge m)).trans P.small

def Screened (paths : Routes d) (F : (Fin m → X) → ℝ) (b R ℓ C : ℝ) :=
  ∀ r, R*ℓ ≤ r → r ≤ b → Controls paths F r (C*ℓ/r^2)

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (G : SphereArea μ d) (ringData : Plasma.Rings d)
  (P : Scales d B b R) (hC : 0 ≤ C) (hl : 0 < ℓ)
  (h : Screened paths F b R ℓ C)
include G ringData P hC hl h

theorem doubling_step (ha : Apart d (2*r) A) (hr : R*ℓ ≤ r) (hr' : r ≤ b) :
    ∃ Y, Apart d (4*r) Y ∧
      |F A - F Y| ≤ stepCost m b C * ℓ / r ∧
      (b ≤ 2*r → |F B - F Y| ≤ stepCost m b C * ℓ / r) := by
  have hr₀ := (mul_pos (zero_lt_one.trans_le P.onset) hl).trans_le hr
  have hr₁ : r < 1 := hr'.trans_lt (P.half.trans_lt (by norm_num))
  have ht := h r hr hr'
  have he : 0 ≤ C*ℓ/r^2 := by positivity
  have hh := (mul_le_mul_of_nonneg_left hr' (zero_le_one.trans (factor_ge m))).trans P.small
  obtain ⟨Y,hy,h₁,h₂,h₃⟩ := intermediate G ringData A B hr₀ hh
  have hsep := hy.weaken (show 2*r ≤ 4*r by linarith)
  have hp := P.macro_pos
  refine ⟨Y,hy,?_,?_⟩
  · have hd := le_mul_of_one_le_left hr₀.le (factor_ge m)
    exact (relocate G ht hr₀ hr₁ he ha hsep h₁ h₃ hd).trans
      (step_arithmetic _ hr₀ hC hl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hr₀.le))
  · intro hb
    have hB := P.reference.weaken (by linarith : 2*r ≤ 2*b)
    have hd : Nearby d 1 B Y := fun _ ↦ G.unit _ _
    apply (relocate G ht hr₀ hr₁ he hB hsep h₂ hd hr₁.le).trans
    have hu : 1 ≤ 2/b*r := by rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]; exact hb
    exact step_arithmetic _ hr₀ hC hl (hu.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans (factor_ge m))) hr₀.le))

theorem doubling (ha : Apart d (2*r) A) (hr : R*ℓ ≤ r) (hr' : r ≤ b) :
    |F A - F B| ≤ 2 * stepCost m b C * ℓ / r := by
  have hr₀ := (mul_pos (zero_lt_one.trans_le P.onset) hl).trans_le hr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/r) (by norm_num : (1:ℝ) < 2)
  have hstop := ((div_lt_iff₀ hr₀).mp hn).le
  clear hn
  induction n generalizing A r with
  | zero =>
    obtain ⟨Y,_,hy,hz⟩ := doubling_step G ringData P hC hl h ha hr hr'
    rw [pow_zero,one_mul] at hstop
    have hh := hz (by linarith)
    rw [abs_sub_comm] at hh
    exact (abs_sub_le _ (F Y) _).trans ((add_le_add hy hh).trans (le_of_eq (by ring)))
  | succ n ih =>
    obtain ⟨Y,hsep,hy,hz⟩ := doubling_step G ringData P hC hl h ha hr hr'
    rcases le_total b (2*r) with hb | hb
    · have hh := hz hb
      rw [abs_sub_comm] at hh
      exact (abs_sub_le _ (F Y) _).trans ((add_le_add hy hh).trans (le_of_eq (by ring)))
    · rw [pow_succ,mul_assoc] at hstop
      have h₁ : Apart d (2*(2*r)) Y := by rwa [show 2*(2*r) = 4*r by ring]
      have hh := ih h₁ (by linarith) hb (by positivity) hstop
      rw [show 2 * stepCost m b C * ℓ / (2*r) = stepCost m b C * ℓ / r by
        field_simp] at hh
      exact (abs_sub_le _ (F Y) _).trans ((add_le_add hy hh).trans (le_of_eq (by ring)))

end Laughlin.Tracer

