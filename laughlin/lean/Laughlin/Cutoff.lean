import Laughlin.IntegratedForce

/-!
# Comparing the two logarithms across a magnetic displacement

Each distance regularized at ℓ and each distance of the separated list
is at least ℓ. All comparisons here are uniform down to zero separation
in the original list.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Laughlin.Tracer.Plasma

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ}
  {A B : Fin m → X} {U R ℓ b : ℝ} {Q : DecayBudget R}

theorem log_bound {x y D : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hl : 0 < ℓ) (hd : 0 ≤ D) (h : |x-y| ≤ D*ℓ) : |log x - log y| ≤ D := by
  have step (u v : ℝ) (hu : ℓ ≤ u) (hv : ℓ ≤ v) (hh : u-v ≤ D*ℓ) :
      log u - log v ≤ D := by
    have hu' := hl.trans_le hu
    have hv' := hl.trans_le hv
    rw [← log_div hu'.ne' hv'.ne']
    refine (log_le_sub_one_of_pos (div_pos hu' hv')).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hv']
    linarith [mul_le_mul_of_nonneg_left hv hd]
  exact abs_sub_le_iff.mpr ⟨step x y hx hy (abs_sub_le_iff.mp h).1,
    step y x hy hx (abs_sub_le_iff.mp h).2⟩

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
include G

theorem distortion (h : Nearby d (U*ℓ) A B) (i j) :
    d (A i) (A j) ≤ d (B i) (B j) + 2*U*ℓ := by
  have h₁ := G.triangle (A i) (B i) (A j)
  have h₂ := G.triangle (B i) (B j) (A j)
  rw [G.symm (B j) (A j)] at h₂
  linarith only [h₁,h₂,h i,h j]

theorem cut_edge (h : Nearby d (U*ℓ) A B) (hb : Apart d ℓ B)
    (hl : 0 < ℓ) (hu : 0 ≤ U) (i j) :
    |log (soften (matrix d A) ℓ i j) - log (matrix d B i j)| ≤ 2*U+1 := by
  by_cases hij : i = j
  · simp only [soften, matrix, if_pos hij, sub_self, abs_zero]; positivity
  rw [soften,if_neg hij, matrix, if_neg hij, matrix, if_neg hij]
  refine log_bound (le_add_of_nonneg_left ((G.area _).nn _)) (hb i j hij) hl (by positivity) ?_
  have h₁ := distortion G h i j
  have h₂ := distortion G (h.symm G) i j
  rw [abs_le]; constructor <;> linarith only [hl,h₁,h₂]

theorem cut_error (h : Nearby d (U*ℓ) A B) (hb : Apart d ℓ B)
    (hl : 0 < ℓ) (hu : 0 ≤ U) :
    |log (weight (soften (matrix d A) ℓ)) - log (weight (matrix d B))| ≤
      m * (m * (2*U+1)) := by
  let z := fun i j ↦ log (soften (matrix d A) ℓ i j) - log (matrix d B i j)
  have he : |∑ i,∑ j,z i j| ≤ ∑ _ : Fin m, ∑ _ : Fin m, (2*U+1) := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun i _ ↦ (abs_sum_le_sum_abs (z i) univ).trans
      (sum_le_sum fun j _ ↦ cut_edge G h hb hl hu i j))
  simp only [z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [weight,weight,log_exp,log_exp,← sub_div,← neg_sub',abs_div,abs_neg,abs_of_pos
    (by norm_num : (0:ℝ)<3)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans he

def displacement (m : ℕ) (R : ℝ) := 2 * spanFactor (m+m) * R

omit G [MeasurableSpace X] in
theorem displacement_pos (m : ℕ) (h : 1 ≤ R) : 0 < displacement m R :=
  mul_pos (mul_pos (by norm_num) (spanFactor_pos _)) (zero_lt_one.trans_le h)

omit G [MeasurableSpace X] in
theorem displacement_small (P : Scales d B b R) (h : R*ℓ ≤ b) :
    displacement m R * ℓ ≤ 1/2 := by
  have hh := spanFactor_mono (show m+m ≤ m+(m+m) by omega)
  have hp := spanFactor_pos (m+m)
  have he : 2 * spanFactor (m+m) ≤ factor m := by unfold factor; linarith
  rw [displacement,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    ((mul_le_mul_of_nonneg_right he P.macro_pos.le).trans P.small)

end Laughlin.Tracer.Plasma

