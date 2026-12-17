import Laughlin.Barrier
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A weighted growth lemma for an arbitrary family of fields

A crude bound H may depend on the volume. Repeated improvement by a
factor 1/2 eliminates H. No finiteness of the set of observables and
no attainment of a supremum are required.
-/
noncomputable section
namespace Laughlin.Transport
open Set Filter Real
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y dy : ι → ℝ → E} {w : ι → ℝ} {V B H : ℝ}

def Estimate (y : ι → ℝ → E) (w : ι → ℝ) (V M : ℝ) :=
  ∀ i t, 0 ≤ t → ‖y i t‖ ≤ M * exp (V*t) * w i

/-- Differential inequalities before estimating propagation. -/
structure Growth (y dy : ι → ℝ → E) (w : ι → ℝ) (V B : ℝ) : Prop where
  weight : ∀ i, 0 < w i
  speed : 0 ≤ V
  initial : 0 ≤ B
  start : ∀ i, ‖y i 0‖ ≤ B * w i
  crude : ∃ H : ℝ, 0 ≤ H ∧ ∀ i t, 0 ≤ t → ‖y i t‖ ≤ H*w i
  diff : ∀ i t, HasDerivAt (y i) (dy i t) t
  bound : ∀ t, 0 ≤ t → ∀ A : ℝ, 0 ≤ A → (∀ j, ‖y j t‖ ≤ A*w j) →
    ∀ i, ‖dy i t‖ ≤ V*A*w i

namespace Growth
variable (G : Growth y dy w V B)
include G

theorem improve (hh : 0 ≤ H) (h : Estimate y w (2*V) H) :
    Estimate y w (2*V) (B+H/2) := by
  intro i t ht
  let W := fun r ↦ (B+H/2)*exp (2*V*r)*w i
  let W' := fun r ↦ 2*V*((B+H/2)*exp (2*V*r))*w i
  have hd (r) : HasDerivAt W (W' r) r := by
    refine ((((hasDerivAt_id' r).const_mul (2*V)).exp.const_mul (B+H/2)).mul_const (w i)).congr_deriv ?_
    unfold W'; ring
  have hp : ‖y i 0‖ ≤ W 0 := by
    simp only [W,mul_zero,exp_zero,mul_one]
    exact (G.start i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (G.weight i).le)
  have hb (r) (hr : r ∈ Ico 0 t) : ‖dy i r‖ ≤ W' r := by
    apply (G.bound r hr.1 (H*exp (2*V*r)) (by positivity) (fun j ↦ h j r hr.1) i).trans
    unfold W'
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg G.speed G.initial)
      (exp_pos (2*V*r)).le) (G.weight i).le]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun r _ ↦ (G.diff i r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (G.diff i r).hasDerivWithinAt) hp hd hb (right_mem_Icc.mpr ht)

theorem propagate : Estimate y w (2*V) (2*B) := by
  obtain ⟨C,hC,hb⟩ := G.crude
  have hv := G.speed
  have hB := G.initial
  have h (n : ℕ) : Estimate y w (2*V) (2*B+C*(1/2)^n) := by
    induction n with
    | zero =>
      intro i t ht
      apply (hb i t ht).trans
      apply mul_le_mul_of_nonneg_right _ (G.weight i).le
      rw [pow_zero,mul_one]
      apply le_trans (show C ≤ 2*B+C by linarith)
      exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
    | succ n ih =>
      rw [show (2*B+C*(1/2)^(n+1)) = B+(2*B+C*(1/2)^n)/2 by rw [pow_succ]; ring]
      exact G.improve (by positivity) ih
  intro i t ht
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hl := (((hz.const_mul C).const_add (2*B)).mul_const (exp (2*V*t))).mul_const (w i)
  simp only [mul_zero,add_zero] at hl
  exact ge_of_tendsto' hl fun n ↦ h n i t ht

end Growth
end Laughlin.Transport
