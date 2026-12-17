import Laughlin.PaceMotion

/-! # The speed and acceleration bounds after a change of time -/
noncomputable section
namespace Laughlin.Dynamics
open Set Real
open scoped RealInnerProductSpace
variable {f g : ℝ → ℝ} {D B A T t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dilation (B A : ℝ) := (B*B+B)*A

theorem dilation_nonneg (hb : 1 ≤ B) (ha : 0 ≤ A) : 0 ≤ dilation B A := by
  have := zero_lt_one.trans_le hb
  unfold dilation
  positivity

namespace Motion
variable {U : Motion E} {N : ℝ}

theorem Bounds.timed (b : U.Bounds D (A*√N) (A*N)) (p : Pace B f)
    (ha : 0 ≤ A) (hN : 1 ≤ N) :
    (U.timed p.toTiming).Bounds D (dilation B A*√N) (dilation B A*N) := by
  have hb := zero_lt_one.trans_le p.large
  have hd := dilation_nonneg p.large ha
  have hn := zero_le_one.trans hN
  refine ⟨fun t ht ↦ b.inv (f t) (p.range ht),?_,?_,b.gap,by positivity,by positivity⟩
  · intro t ht
    change ‖deriv f t • U.dH (f t)‖ ≤ _
    rw [norm_smul]
    refine (mul_le_mul (p.speed t ht) (b.first _ (p.range ht)) (norm_nonneg _) hb.le).trans ?_
    rw [← mul_assoc,dilation,add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sqrt_nonneg _)
  intro t ht
  have hi := b.first _ (p.range ht)
  have hs := b.second _ (p.range ht)
  have hr := p.speed t ht
  have he : √N ≤ N := le_of_sq_le_sq (by rw [sq_sqrt hn]; nlinarith) hn
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_smul]
  have hl := mul_le_mul hr (mul_le_mul hr hs (norm_nonneg _) hb.le) (by positivity) hb.le
  have hf := mul_le_mul (p.accel t ht)
    (hi.trans (mul_le_mul_of_nonneg_left he ha)) (norm_nonneg _) hb.le
  exact (add_le_add hl hf).trans_eq (by unfold dilation; ring)

end Motion
end Laughlin.Dynamics
