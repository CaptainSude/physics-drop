import Laughlin.PlaneErrors

/-! # Taking a derivative of a mesoscopic estimate -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

structure Slice (P : Precision) (x d : ℝ) where
  f : ℝ → ℝ
  df : ℝ → ℝ
  value : f 0 = x
  slope : df 0 = d
  deriv : ∀ t ∈ Set.Icc 0 (P.e 30), HasDerivAt f (df t) t
  lipschitz : ∀ t ∈ Set.Icc 0 (P.e 30), |df t-df 0| ≤ P.B*t

theorem Slice.small (L : Slice P x d) (h : |L.f (P.e 30)-x| ≤ P.e 60) :
    |d| ≤ P.e 28 := by
  have ht := P.positive 30
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope L.f L.df ht
    (fun t h ↦ (L.deriv t h).continuousAt.continuousWithinAt)
    (fun t h ↦ L.deriv t (Set.Ioo_subset_Icc_self h))
  have hi := L.lipschitz t (Set.Ioo_subset_Icc_self ht')
  have hu : |L.df t - d| ≤ P.e 29 := by
    rw [L.slope] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left ht'.2.le P.pos.le).trans_eq (P.pay 29))
  have hh : |L.df t| ≤ P.e 30 := by
    rw [he,sub_zero,abs_div,abs_of_pos ht,L.value,div_le_iff₀ ht,← P.add]
    exact h
  rw [abs_sub_comm] at hu
  have he' := abs_sub_le d (L.df t) 0
  rw [sub_zero,sub_zero] at he'
  exact he'.trans ((add_le_add hu (hh.trans (P.weaker (by decide : 29 ≤ 30)))).trans (P.two 28))

/-- The complex derivative convention is half the conjugate gradient. -/
structure Smooth (P : Precision) (x : ℝ) (v : ℂ) where
  real : Slice P x (2*v.re)
  imag : Slice P x (-2*v.im)

theorem Smooth.small (L : Smooth P x v)
    (hx : |L.real.f (P.e 30)-x| ≤ P.e 60)
    (hy : |L.imag.f (P.e 30)-x| ≤ P.e 60) : Tiny P 28 v := by
  have hi := L.real.small hx
  have hj := L.imag.small hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hj
  exact (Complex.norm_le_abs_re_add_abs_im v).trans (by linarith only [hi,hj])

end Laughlin.Plane

