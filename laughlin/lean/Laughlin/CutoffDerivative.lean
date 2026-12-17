import Laughlin.PairCutoff

/-! # Derivative of the simultaneous contact cutoff -/
noncomputable section
namespace Laughlin.Contact
open Real Finset Motion Weighted Tracer

variable {X : Type*} {m : ℕ} {d : X → X → ℝ} {A : Config X m}
  {u : Config X m → ℂ} {ε C : ℝ}

/-- One unit coordinate direction on the product of spheres. The
squared distance is smooth even at a contact. -/
structure Axis (d : X → X → ℝ) (A : Config X m) where
  path : ℝ → Config X m
  start : path 0 = A
  q : Edges m → ℝ
  sq : ∀ e, HasDerivAt (fun t ↦ length d (path t) e ^ 2) (q e) 0
  rate : ∀ e, |q e| ≤ 2 * length d A e

namespace Step
variable (T : Step) (P : Axis d A)

def velocity (ε : ℝ) (e : Edges m) := T.slope (length d A e ^ 2 / ε^2) * (P.q e / ε^2)

theorem edge_diff (ε : ℝ) (i : Edges m) :
    HasDerivAt (fun t ↦ T.edge d ε (P.path t) i) (T.velocity P ε i) 0 := by
  have h := (T.diff _).comp 0 ((P.sq i).div_const (ε^2))
  rw [P.start] at h
  exact h

def change (ε : ℝ) := ∑ i ∈ pairs m,
  (∏ e ∈ (pairs m).erase i, T.edge d ε A e) * T.velocity P ε i

theorem diff_cutoff (ε : ℝ) :
    HasDerivAt (fun t ↦ T.cutoff d ε (P.path t)) (T.change P ε) 0 := by
  have h := HasDerivAt.fun_finset_prod (u := pairs m)
    (f := fun e t ↦ T.edge d ε (P.path t) e) (fun i _ ↦ T.edge_diff P ε i)
  simp only [P.start,smul_eq_mul] at h
  exact h

theorem vanishing_change (he : 0 < ε) (hf : Far d ε A) : T.change P ε = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [velocity,(T.uncut he hf hi).2,zero_mul,mul_zero]

theorem at_edge (ε : ℝ) (hu : Vanish d u C) (hc : 0 ≤ C) (i : Edges m) (hi : i ∈ pairs m) :
    |T.velocity P ε i| * ‖u A‖ ≤ 2*C*T.B := by
  let a := length d A i
  have hn : 0 ≤ a := by unfold a; linarith only [abs_nonneg (P.q i),P.rate i]
  rw [velocity,abs_mul,abs_div,abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ |T.slope (a^2/ε^2)| * (2*a/ε^2) * (C*a) := by
      apply mul_le_mul _ (hu _ i hi) (norm_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact div_le_div_of_nonneg_right (P.rate _) (sq_nonneg _)
    _ = 2*C*(|T.slope (a^2/ε^2)| *(a^2/ε^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (T.bound _ (by positivity)) (by positivity)

def cost (m : ℕ) (C : ℝ) := #(pairs m) * (2*C*T.B)

theorem derivative_cost (ε : ℝ) (hu : Vanish d u C) (hc : 0 ≤ C) :
    |T.change P ε| * ‖u A‖ ≤ T.cost m C := by
  unfold change cost
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (norm_nonneg _)).trans
  rw [sum_mul]
  apply le_trans (b := ∑ _i ∈ pairs m, 2*C*T.B)
  · apply sum_le_sum
    intro i hi
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (T.prod_unit ..)) (norm_nonneg _)).trans
        (T.at_edge P ε hu hc i hi)
  simp

theorem derivative (ε : ℝ) {a : ℂ} (h : HasDerivAt (fun t ↦ u (P.path t)) a 0) :
    HasDerivAt (fun t ↦ T.trim d ε u (P.path t))
      (T.change P ε * u A + T.cutoff d ε A * a) 0 := by
  have hh := (T.diff_cutoff P ε).ofReal_comp.mul h
  rw [P.start] at hh
  exact hh

end Step
end Laughlin.Contact
