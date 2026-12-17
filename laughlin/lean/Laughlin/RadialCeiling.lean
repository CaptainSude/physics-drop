import Laughlin.AngularBound

/-! # An exponential upper bound on the radial norm -/
noncomputable section
namespace Laughlin.Split
open Transport Set Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}
open Finset

theorem gronwall {f : ℝ → ℝ} (h : Differentiable ℝ f) (h₀ : f 0 = 1)
    (he : ∀ t ∈ Ioo (0:ℝ) R, deriv f t ≤ L * f t)
    (hs : s ∈ Icc (0:ℝ) R) : f s ≤ exp (L*s) := by
  let g := fun t ↦ f t * exp (-(L*t))
  have hd (t) : HasDerivAt g ((deriv f t-L*f t)*exp (-(L*t))) t := by
    refine ((h t).hasDerivAt.fun_mul (((hasDerivAt_id' t).const_mul L).fun_neg.exp)).congr_deriv ?_
    ring
  have hm : AntitoneOn g (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    · exact fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he t ht)) (exp_pos _).le
  have ht := hm (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1
  simpa [g,h₀,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] using ht

theorem power_derivative (k : ℕ) (a : ℝ) (s : ℝ) :
    HasDerivAt (fun s ↦ a*s^k) (a * k * s^(k-1)) s := by
  simpa [mul_assoc] using ((hasDerivAt_id' s).pow k).const_mul a

theorem power_euler (k : ℕ) (a : ℝ) (s : ℝ) :
    s*(a*k*s^(k-1)) = a*k*s^k := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ]; ring

variable {n q : ℕ} {α : Type*} [Fintype α] [Zero α] {H : E → ℝ}
  {Z : Submodule ℝ E} {S : Resolution α H Z} {U : Flow S}
  {μ : MeasureTheory.Measure ℂ} {D : Rim.Band U μ q 2 n} {B : Op E} {u : ℕ → E}

theorem Components.upper (P : Components D B t u) (A : Angular D M)
    (C : RadialControl D.space F M L R)
    (hz : ∀ s ∈ Icc (0:ℝ) R, state n u s ∈ F s) (hs : s ∈ Icc (0:ℝ) R) :
    ‖state n u s‖^2 ≤ exp (3*L^2*s) := by
  let f := fun s : ℝ ↦ ∑ k ∈ range (n+1), ‖u k‖^2 * s^(2*k)
  have hd (s : ℝ) : HasDerivAt f
      (∑ k ∈ range (n+1), ‖u k‖^2 * (2*k:ℕ) * s^(2*k-1)) s :=
    HasDerivAt.fun_sum (fun k _ ↦ power_derivative _ _ _)
  have h₀ : f 0 = 1 := by
    unfold f
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),P.at_zero,D.norm]
    · simp
    intro k _ hk
    rw [zero_pow (by omega : 2*k ≠ 0),mul_zero]
  rw [P.radial A]
  apply gronwall (f := f) (fun s ↦ (hd s).differentiableAt) h₀ _ hs
  intro r hr
  have hw := Ioo_subset_Icc_self hr
  have h := C.bound hw (P.belongs r) (hz r hw)
  rw [P.moment A,P.radial A] at h
  apply (mul_le_mul_iff_right₀ hr.1).mp
  rw [(hd r).deriv,mul_sum,mul_left_comm r,← mul_assoc]
  simp_rw [power_euler]
  exact h

end Laughlin.Split
