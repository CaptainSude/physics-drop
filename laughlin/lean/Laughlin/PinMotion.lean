import Laughlin.PinGrowth

/-! # Uniform change of the testing orbitals and the rotation commutator -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}
variable {q i j k : ℕ} {c : ℕ → Op E} {u : ℝ}

structure Orbit (M : Op E) (q : ℕ) (c : ℕ → Op E) : Prop where
  unit : ∀ i ≤ q, ‖c i‖ ≤ 1
  angle : ∀ i ≤ q, minus M (c i) = (i:ℝ) • c i

namespace Orbit
variable (O : Orbit M q c)
include O

theorem comm (i j t) :
    minus M (entry q t c i j) = (↑(i+2*j:ℕ):ℝ) • entry q t c i j := by
  by_cases hi : i+2*j ≤ q
  · rw [entry,smul_right,O.angle _ hi,smul_comm]
  rw [entry_past c t (lt_of_not_ge hi)]
  simp [minus]

omit O in
theorem entry_norm (h : ∀ i ≤ q, ‖c i‖ ≤ 1) (ht : 0 ≤ t) (i j : ℕ) (x : E) :
    ‖entry q t c i j x‖ ≤ mult q t i j * ‖x‖ := by
  by_cases hi : i+2*j ≤ q
  · rw [entry,ContinuousLinearMap.smul_apply,norm_smul,norm_of_nonneg (mult_nn ht ..)]
    apply mul_le_mul_of_nonneg_left _ (mult_nn ht ..)
    exact ((c _).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (h _ hi))
  rw [entry_past c t (lt_of_not_ge hi),ContinuousLinearMap.zero_apply,norm_zero]
  exact mul_nonneg (mult_nn ht ..) (norm_nonneg _)

theorem majorant (hq : 1 ≤ q) (ht : 0 ≤ t) (hm : q*t ≤ 1) (hi : i ≤ 1)
    (hR : 0 ≤ R) (x : E) :
    ∑ j ∈ range (q+1), reach R^j * ‖entry q t c i j x‖ ≤ exp (reach R) * ‖x‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (factorial_sum hq ht hm hi hR) (norm_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (entry_norm O.unit ht i j x) (pow_nonneg (reach_pos hR).le _)

theorem slide (hq : 1 ≤ q) (ht : 0 ≤ t) (hm : q*t ≤ 1) (hi : i ≤ 1)
    (hs : s ∈ Set.Icc (0:ℝ) R) (hu : u ∈ Set.Icc (0:ℝ) s)
    (hx : pin q t c i s x = 0) :
    ‖pin q t c i u x‖ ≤ (s-u)*(exp (reach R)*‖x‖) := by
  rw [← norm_neg,← zero_sub,← hx,pin_apply,pin_apply,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (O.majorant hq ht hm hi (hs.1.trans hs.2) x)
    (sub_nonneg.mpr hu.2))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_diff hs hu _) (norm_nonneg _)

theorem turn (hq : 1 ≤ q) (ht : 0 ≤ t) (hm : q*t ≤ 1) (hi : i ≤ 1)
    (hs : s ∈ Set.Icc (0:ℝ) R) (hx : pin q t c i s x = 0) :
    ‖pin q t c i s (M x)‖ ≤ 2*(exp (reach R)*‖x‖) := by
  have he : M (pin q t c i s x) - pin q t c i s (M x) =
      ∑ j ∈ range (q+1), s^j • ((↑(i+2*j:ℕ):ℝ) • entry q t c i j x) := by
    rw [pin_apply,pin_apply,map_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [map_smul,← smul_sub]
    exact congrArg (fun u : E ↦ s^j • u) (DFunLike.congr_fun (O.comm i j t) x)
  rw [hx,map_zero,zero_sub] at he
  rw [← norm_neg,he]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (O.majorant hq ht hm hi (hs.1.trans hs.2) x)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [norm_smul,norm_smul,Real.norm_eq_abs,norm_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weighted_power hs hi j) (norm_nonneg _)

end Orbit
end Laughlin.Split
