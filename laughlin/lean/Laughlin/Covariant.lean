import Laughlin.LineVariation

/-!
# The off-line derivative

We work at the center of one rotated chart. The connection one-form
and the derivative of the spinor metric factor vanish there. The common
factor −i in the magnetic derivatives does not affect norms. The two
coordinate directions have length 2ℓ in the sphere metric.
-/
noncomputable section
namespace Laughlin.Motion
open Complex MeasureTheory
open scoped ComplexInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {N : ℕ} {ℓ D : ℝ} {v : ℕ → V}

/-- A derivative in the oriented complex direction, in a centered frame. -/
structure Plus (ℓ : ℝ) (f : ℂ → V) (w : V) where
  a : V
  b : V
  x : HasDerivAt (fun t : ℝ ↦ f (t:ℂ)) a 0
  y : HasDerivAt (fun t : ℝ ↦ f ((t:ℂ)*I)) b 0
  metric : a + I • b = ((2:ℂ)*ℓ) • w

private theorem inner_diff {f g : ℝ → V} {a b : V} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (ho : ∀ t, ⟪f t, g t⟫ = 0) :
    ⟪f 0,b⟫ + ⟪a,g 0⟫ = 0 := by
  have hd := ((isBoundedBilinearMap_inner (𝕜 := ℂ) (E := V)).hasFDerivAt
    (f 0,g 0)).comp_hasDerivAt 0 (hf.prodMk hg)
  rw [IsBoundedBilinearMap.deriv_apply] at hd
  exact hd.unique (by
    have he : (fun p : V × V ↦ ⟪p.1, p.2⟫) ∘ (fun t ↦ (f t,g t)) = fun _ ↦ (0:ℂ) :=
      funext ho
    rw [he]; exact hasDerivAt_const _ _)

theorem orthogonal_derivative (hN : 1 ≤ N) {f : ℂ → V} {w : V} (F : Plus ℓ f w)
    (ho : ∀ z, ⟪poly N v z, f z⟫ = 0) :
    (ℓ:ℂ) * ⟪v 0,w⟫ = -⟪v 1,f 0⟫ := by
  have dx : HasDerivAt (fun t : ℝ ↦ poly N v t) (v 1) 0 := by
    simpa using derivative hN v 1
  have hx := inner_diff dx F.x (fun _ ↦ ho _)
  have hy := inner_diff (derivative hN v I) F.y (fun _ ↦ ho _)
  simp only [ofReal_zero,zero_mul,centre,inner_smul_left,conj_I] at hx hy
  have h := congrArg (fun r ↦ ⟪v 0,r⟫) F.metric
  simp only [inner_add_right,inner_smul_right] at h
  rw [eq_neg_of_add_eq_zero_left hx,eq_neg_of_add_eq_zero_left hy,
    neg_mul,neg_neg,← mul_assoc,I_mul_I] at h
  linear_combination -h/2

theorem line_derivative (hN : 1 ≤ N) (hl : 0 < ℓ) {f : ℂ → ℂ} {w : V}
    (F : Plus ℓ (fun z ↦ f z • poly N v z) w)
    {a b : ℂ} (hx : HasDerivAt (fun t : ℝ ↦ f t) a 0)
    (hy : HasDerivAt (fun t : ℝ ↦ f ((t:ℂ)*I)) b 0) :
    w = ((a+I*b)/(2*ℓ)) • v 0 := by
  have dx : HasDerivAt (fun t : ℝ ↦ poly N v t) (v 1) 0 := by
    simpa using derivative hN v 1
  have he := F.metric
  rw [F.x.unique (hx.fun_smul dx),F.y.unique (hy.fun_smul (derivative hN v I))] at he
  simp only [ofReal_zero,zero_mul,centre,smul_add,← mul_smul] at he
  rw [show I*(f 0*I) = -f 0 by rw [mul_left_comm,I_mul_I,mul_neg_one],
    neg_smul] at he
  have h : ((2:ℂ)*ℓ) • w = (a+I*b) • v 0 := by
    rw [← he,add_smul]; abel
  have hℓ : (2:ℂ)*ℓ ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hl.ne')
  rw [div_eq_inv_mul,mul_smul,← h,inv_smul_smul₀ hℓ]

end Laughlin.Motion

