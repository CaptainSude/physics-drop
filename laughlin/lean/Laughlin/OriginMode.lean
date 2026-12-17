import Laughlin.InnerMass

/-! # Contraction of the lowest orbital creates three coalescing holes -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {D : Band U μ q m (n+1)} {L : Band U μ q m n} {c : Op E}
  {x : E} {l : ℕ} {b : ℂ}

def Shape (D : Band U μ q m n) (x : E) (l : ℕ) (b : ℂ) :=
  x ∈ D.space ∧ ∀ z, D.eval x z = b * polarWave l z

theorem Band.shape (D : Band U μ q m n) : Shape D D.w m (D.R:ℂ)⁻¹ := by
  refine ⟨D.mem,fun z ↦ ?_⟩
  rw [← D.value,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr D.pos.ne')]

theorem Shape.norm {L : Band U μ q m n} (h : Shape L x l b) :
    ‖x‖^2 = ‖b‖^2 * mass μ l n := by
  rw [L.hilbert _ h.1,mass,← integral_const_mul]
  simp_rw [h.2,norm_mul,mul_pow]

theorem Shape.coef (h : Shape D x l b) (a : Action D L c j) (z : Config n) :
    L.eval (c x) z = (scale q n j:ℂ)*b*(firstSlice l z).coeff j := by
  rw [a.formula _ h.1 z (Polynomial.C b * firstSlice l z)
    (by intro t; rw [h.2,firstSlice_eval,Polynomial.eval_mul,Polynomial.eval_C]),
    Polynomial.coeff_C_mul,mul_assoc]

theorem Shape.vanish (h : Shape D x l b) (a : Action D L c j) (hj : j < l) : c x = 0 := by
  apply L.faithful (a.maps _ h.1) (L.space.zero_mem)
  funext z
  rw [h.coef a,below_origin hj,mul_zero,map_zero,Pi.zero_apply]

theorem Shape.lower (h : Shape D x l b) (a : Action D L c l) :
    Shape L (c x) (l+3) (scale q n l*b) :=
  ⟨a.maps _ h.1,fun z ↦ by rw [h.coef a,at_origin]⟩

theorem Shape.bound [IsProbabilityMeasure μ] (h : Shape D x l b) (a : Action D L c l)
    (M : Moments μ q) (hq : 3*n+l ≤ q) :
    ‖x‖^2 ≤ (↑(n+1:ℕ):ℝ)^5 * ‖c x‖^2 := by
  rw [h.norm,(h.lower a).norm,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Nat.cast_succ]
  apply (mul_le_mul_of_nonneg_left (inner_mass M hq) (sq_nonneg ‖b‖)).trans_eq
  ring

end Laughlin.Rim
