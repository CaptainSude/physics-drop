import Laughlin.Sobolev

/-! # From the ordinary Green identity to a uniform weighted tail estimate -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Real Finset Motion

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
  {m p : ℕ} {ρ : Y → Y → ℝ} {S : Sobolev ν m}
  {c D K r : ℝ} {w W : Y → ℝ} {f : Y → ℂ}

theorem expansion_bound {a : ℂ} {v g : Fin m → ℂ} {C k : ℝ} (hc : 0 ≤ C)
    (hk : 1 ≤ k) (h : ∀ i, ‖g i‖ ≤ C*k) :
    ‖expansion a g v‖ ≤ (1+m*C) * k * √(full a v) := by
  have ha : ‖a‖ ≤ k * √(full a v) :=
    (le_sqrt_of_sq_le (le_add_of_nonneg_right (norms_nn v))).trans
      (le_mul_of_one_le_left (sqrt_nonneg _) hk)
  have hv (i) : ‖v i‖ ≤ √(full a v) := by
    apply le_sqrt_of_sq_le
    exact (single_le_sum (f := fun j ↦ ‖v j‖^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hs : ‖∑ i, g i*v i‖ ≤ (m:ℝ) * (C*k*√(full a v)) := by
    apply (norm_sum_le _ _).trans
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_card_nsmul univ (fun i ↦ ‖g i*v i‖) (C*k*√(full a v)) (fun i _ ↦ by
        simp only [norm_mul]
        exact mul_le_mul (h i) (hv i) (norm_nonneg _) (by positivity)))
  exact ((norm_add_le _ _).trans (add_le_add ha hs)).trans_eq (by ring)

theorem square_majorant {a v q b k M g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hM : 0 < M) (he : q = M*b^2) (h : v ≤ b*k*√g) :
    2*a*v ≤ a^2/M*k + q*(k*g) := by
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a by positivity)).trans
  rw [he]
  field_simp
  have hp := mul_nonneg hk (sq_nonneg (a-M*b*√g))
  nlinarith only [hp,show k*M^2*b^2*(√g)^2 = k*M^2*b^2*g by rw [sq_sqrt hg]]

namespace Green
variable (A : Green S ρ p)

def gain := (kernelCost p + 1) * (1+m*A.C)^2

omit [IsFiniteMeasure ν] in
theorem gain_nn : 0 ≤ A.gain := by
  have hk := kernelCost_nn p
  unfold gain; positivity

theorem dominate (G : Space ν ρ p) (hf : S.h1 f) :
    ∀ᵐ x ∂ν, ‖f x‖^2 ≤ A.gain * ∫ y, ray ρ p x y * S.density f y ∂ν := by
  have hl := aefinite G (S.measurable hf) (S.integrable hf) (fun _ ↦ full_nn ..)
  filter_upwards [hl,A.bound,A.value hf] with x hx hb hv
  let φ := fun y ↦ expansion (f y) (A.kernel x y) (S.d f y)
  let a := ‖f x‖
  let M := kernelCost p + 1
  have ha : 0 ≤ a := norm_nonneg _
  have hM : 0 < M := add_pos_of_nonneg_of_pos (kernelCost_nn _) one_pos
  have h : a ≤ ∫ y, ‖φ y‖ ∂ν := by
    unfold a; rw [hv.2]
    exact norm_integral_le_integral_norm φ
  obtain ⟨hi,hi'⟩ := G.ray_total x
  have h' : (∫ y, 2*a*‖φ y‖ ∂ν) ≤
      ∫ y, a^2/M * ray ρ p x y + A.gain * (ray ρ p x y * S.density f y) ∂ν := by
    apply integral_mono_ae (hv.1.norm.const_mul _) ((hi.const_mul _).add (hx.const_mul _))
    filter_upwards [hb] with y hy
    exact square_majorant ha (full_nn ..) (ray_pos ..).le hM rfl
      (expansion_bound A.nn (G.ray_one _ _) hy)
  rw [integral_const_mul,integral_add (hi.const_mul _) (hx.const_mul _),
    integral_const_mul,integral_const_mul] at h'
  have hc : a^2/M * (∫ y, ray ρ p x y ∂ν) ≤ a^2 :=
    (mul_le_mul_of_nonneg_left (hi'.trans (le_add_of_nonneg_right zero_le_one))
      (div_nonneg (sq_nonneg a) hM.le)).trans_eq (div_mul_cancel₀ _ hM.ne')
  change a^2 ≤ _
  linarith only [hc,h',mul_le_mul_of_nonneg_left h ha]

theorem tail (G : Space ν ρ p) (H : Window ν ρ p W c D K w)
    (hi : Integrable W ν) (hf : S.Domain w f) (hr : 0 < r) (hr' : r ≤ 1) (U : Set Y) :
    (∫ x in U, w x * ‖f x‖^2 ∂ν) ≤
      A.gain * price p c D K r (∫ x in U, W x ∂ν) * S.total w f :=
  schur G H hi hr hr' U A.gain_nn (S.measurable hf.regular) (fun _ ↦ full_nn ..)
    hf.state hf.int (A.dominate G hf.regular)

end Green
end Laughlin.Weighted.Sobolev

