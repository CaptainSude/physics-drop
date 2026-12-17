import Laughlin.Tame

/-! # The resolvent preserves locality at a controlled cost -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}

theorem double_time (U : Flow S) (A B : Op E) (s t : ℝ) :
    ‖minus (U.τ s A) (U.τ t B)‖ ≤ ‖minus A (U.τ (t-s) B)‖ := by
  have h : U.τ s (U.τ (t-s) B) = U.τ t B := by
    ext x
    rw [U.action,U.action,U.group,U.group,show s+(t-s) = t by ring,
      show -(t-s) + -s = -t by ring,U.action t]
  have he := U.contraction s (minus A (U.τ (t-s) B))
  rwa [minus,U.sub,U.multiply,U.multiply,h] at he

theorem triangle (hc : 1 ≤ C) (d t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    spread C d (t-s) ≤ spread C d t * exp (speed C*s) := by
  have hv : 0 < speed C := (envelope hc).velocity
  have he : exp (speed C * |t-s|) ≤ exp (speed C * |t|) * exp (speed C*s) := by
    rw [← exp_add,← mul_add]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hv.le
    simpa only [abs_of_nonneg hs] using abs_sub t s
  have hp := zero_lt_one.trans_le hc
  unfold spread cone
  apply le_trans _ (le_of_eq (show 4*(2*C*(exp (speed C*|t|)*exp (speed C*s))*exp (-d)) =
    _ by ring))
  gcongr

theorem Tame.pole (h : Tame O p a A) :
    Tame O p (2*a) (Split.pole U (v := speed C) (envelope O.large).velocity A) := by
  have hv : 0 < speed C := (envelope O.large).velocity
  refine ⟨(pole_norm ..).trans (mul_le_mul_of_nonneg_left h.norm (by norm_num)),
    pole_comm U hv h.complex,fun d j hj t ↦ ?_⟩
  rw [mul_assoc]
  apply filter_bound hv (mul_nonneg h.nn (spread_nn O.pos.le d t)) (pole_eq U hv A)
    (minusRight (U.τ t (O.f j)))
  intro s hs
  apply (double_time U A (O.f j) s t).trans
  rw [mul_assoc]
  exact (h.comm d j hj _).trans (mul_le_mul_of_nonneg_left (triangle O.large d t hs) h.nn)

def fee (v a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2*(fee v a k + |-(2*v)⁻¹| * (2*1*a))

theorem Tame.series (h : Tame O p a A) (k : ℕ) :
    Tame O p (fee (speed C) a k)
      (Split.series U (v := speed C) (envelope O.large).velocity A k) := by
  induction k with
  | zero => exact Tame.zero _ _
  | succ k ih =>
    rw [Split.series,sub_eq_add_neg,← neg_smul]
    exact (ih.add (((Tame.rotation O p).mul h).scale _)).pole

end Laughlin.Split
