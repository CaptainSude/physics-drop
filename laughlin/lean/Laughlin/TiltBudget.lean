import Laughlin.TiltShells

/-! # Paying for the number of Taylor monomials -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

def gate (r : ℝ) (k : ℕ) := exp (r*k)

theorem shell_cost (hk : 1 ≤ k) (hb : 3 ≤ b) (hw : (k+1:ℕ) ≤ b)
    (ha : 1 ≤ a) (hi : a ≤ b) (hm : 1 ≤ M) (hu : M ≤ b)
    (he : 0 ≤ ε) (hs : ε*b^(24*k) ≤ b^2) (hd : b^24 ≤ 2^k) :
    M^4 * price k (2*a^2) ε (M^2) ≤ b⁻¹ := by
  have h₀ : 1 ≤ b := by linarith only [hb]
  have hp := zero_lt_one.trans_le h₀
  have hq := zero_lt_one.trans_le ha
  have hr := zero_lt_one.trans_le hm
  have hv : 0 ≤ clipSize k (2*a^2) := by unfold clipSize; positivity
  have h₁ : 2*a^2 ≤ b^3 := by
    rw [show (3:ℕ) = 2+1 by rfl,pow_succ b 2,mul_comm (b^2)]
    gcongr
    linarith
  have h₂ : clipSize k (2*a^2) ≤ b^5 := by
    unfold clipSize
    rw [show (5:ℕ) = 1+4 by rfl,pow_add,pow_one]
    apply mul_le_mul hw _ (by positivity) hp.le
    rw [pow_succ]
    nlinarith only [h₁,one_le_pow₀ h₀ (n := 3),hb]
  have ht : (((k+1:ℕ):ℝ)*clipSize k (2*a^2))^k ≤ b^(6*k) := by
    rw [pow_mul,show (6:ℕ) = 1+5 by rfl,pow_add,pow_one]
    gcongr
  have hj : (k:ℝ) ≤ b := by push_cast at hw; linarith only [hw]
  have hf : b^2 * M^4 * (3*(2*a^2)^2/2^k * M^2) ≤ 1 := by
    rw [← mul_div_right_comm,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    apply le_trans _ hd
    apply le_trans _ (pow_le_pow_right₀ h₀ (by decide : 15 ≤ (24:ℕ)))
    calc
      _ ≤ b^2*b^4*(b*(b^3)^2*b^2) := by gcongr
      _ = _ := by ring
  have hg : b^2*M^4*Strips.sumCost k (2*a^2) (clipSize k (2*a^2)) ε ≤ 1 := by
    unfold Strips.sumCost
    apply le_of_mul_le_mul_right _ (show 0 < b^(24*k) by positivity)
    rw [one_mul]
    calc
      _ = b^2*M^4*(k*(3*(ε*b^(24*k))*(2*a^2)^2*
          (((k+1:ℕ):ℝ)*clipSize k (2*a^2))^k)) := by ring
      _ ≤ b^2*b^4*(b*(b*b^2*(b^3)^2*b^(6*k))) := by gcongr
      _ = b^(16+6*k) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ h₀ (by omega)
  rw [← one_div,le_div_iff₀ hp,price]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  linarith only [hf,hg,hb]

end Laughlin.Swap

