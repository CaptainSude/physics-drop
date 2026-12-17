import Laughlin.ContactSeries

/-!
# Continuity of the limiting angle at contact

After the first nonzero monomial has been taken out, the remaining
factor is strictly positive at every nonnegative radius.
-/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

variable {r m : ℕ} {p : Bool} {g : ℝ} {h : ℝ → ℝ}

structure Order (r : ℕ) (f h : ℝ → ℝ) : Prop where
  factor : ∀ u, f u = u^r * h u
  positive : ∀ u, 0 ≤ u → 0 < h u
  smooth : Differentiable ℝ h
  regular : Continuous (deriv h)

theorem Uniform.order (H : Uniform m C g) (P : Contact r (limit m p)) :
    ∃ h, Order r (curve m p) h := by
  let x := shift r (limit m p)
  let a := constant p*3^r
  let h := fun t : ℝ ↦ a * gaussian x (3*t)
  have ha : 0 < a := mul_pos (pos_constant p) (by positivity)
  have hx : ∀ i, x i ∈ Icc (0:ℝ) 1 := shift_bounds r (H.interval p)
  let φ := fun z : ℂ ↦ (a:ℂ)*poisson x (3*z)
  have hh : h = realPart φ := by
    funext t
    have e : (h t:ℂ) = φ t := by
      dsimp only [h,φ]
      rw [Complex.ofReal_mul,gaussian_eq,Complex.ofReal_mul 3 t,Complex.ofReal_ofNat]
    rw [realPart,← e,Complex.ofReal_re]
  have hφ : Differentiable ℂ φ :=
    ((poisson_entire hx).comp (differentiable_id.const_mul 3)).const_mul (a:ℂ)
  have he : deriv h = realPart (deriv φ) := by
    rw [hh]
    funext x; exact (hφ (x:ℂ)).hasDerivAt.real_of_complex.deriv
  refine ⟨h,fun u ↦ ?_,fun u hu ↦ ?_,?_,?_⟩
  · dsimp only [h,x,a]
    rw [explicit,P.divide (H.interval p),mul_pow]; ring
  · apply mul_pos ha
    rcases hu.eq_or_lt with ht|ht
    · rw [← ht,mul_zero,gaussian_zero]; exact P.leading
    exact gaussian_pos hx (by positivity) ⟨0,P.leading⟩
  · rw [hh]
    exact fun t ↦ (hφ (t:ℂ)).hasDerivAt.real_of_complex.differentiableAt
  rw [he]
  have hd : Differentiable ℂ (deriv φ) := fun z ↦ (hφ.analyticAt z).deriv.differentiableAt
  exact Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)

namespace Order
variable (P : Order r f h)
include P

theorem angle (hu : 0 ≤ u) : beta r f u = -u*(deriv h u/h u) := by
  rcases hu.eq_or_lt with ht|ht
  · simp [← ht]
  have he : Guest.slope f u = (r:ℝ)*u⁻¹ + deriv h u/h u := by
    apply HasDerivAt.deriv
    apply (((hasDerivAt_log ht.ne').const_mul (r:ℝ)).add
      ((P.smooth u).hasDerivAt.log (P.positive _ ht.le).ne')).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with t ht'
    rw [P.factor,log_mul (pow_ne_zero _ ht'.ne') (P.positive _ ht'.le).ne',log_pow,Pi.add_apply]
  rw [beta,if_neg ht.ne',he]
  field_simp
  ring

theorem continuous : ContinuousOn (beta r f) (Ici 0) := by
  have hv := P.regular.continuousOn.div (s := Ici (0:ℝ)) P.smooth.continuous.continuousOn
    (fun t ht ↦ (P.positive _ ht).ne')
  exact (continuousOn_id.neg.mul hv).congr (fun _ hu ↦ P.angle hu)

end Order
end Laughlin.Rim
