import Laughlin.MovingKernel

/-! # Normalization of the two orthogonal testing directions -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}
variable {q i j k : ℕ} {c : ℕ → Op E} {u : ℝ}
variable {B : Op E} {v : ℝ}

def lengthSq (q : ℕ) (t : ℝ) (i : ℕ) (s : ℝ) :=
  ∑ j ∈ range (q+1), (s^j * mult q t i j)^2

def testEnergy (q : ℕ) (t : ℝ) (c : ℕ → Op E) (s : ℝ) (x : E) :=
  ‖pin q t c 0 s x‖^2 / lengthSq q t 0 s +
    ‖pin q t c 1 s x‖^2 / lengthSq q t 1 s

def form (B : Op E) (q : ℕ) (t : ℝ) (c : ℕ → Op E) (s : ℝ) (x : E) :=
  ⟪x,B x⟫ + testEnergy q t c s x

theorem baseline (hi : i ≤ q) (t s) : 1 ≤ lengthSq q t i s := by
  have h := single_le_sum (f := fun j ↦ (s^j * mult q t i j)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_range.mpr (by omega : 0 < q+1))
  simpa [lengthSq,mult_zero hi] using h

omit [FiniteDimensional ℝ E] in
theorem form_kernel (hq : 1 ≤ q)
    (hb : ∀ x, 0 ≤ ⟪x,B x⟫) (hz : ∀ x, ⟪x,B x⟫ = 0 ↔ B x = 0)
    (t : ℝ) (c : ℕ → Op E) (s x) :
    form B q t c s x = 0 ↔ x ∈ kernel B q t c s := by
  have h₀ := zero_lt_one.trans_le (baseline (Nat.zero_le q) t s)
  have h₁ := zero_lt_one.trans_le (baseline hq t s)
  have h := div_nonneg (sq_nonneg ‖pin q t c 0 s x‖) h₀.le
  have h' := div_nonneg (sq_nonneg ‖pin q t c 1 s x‖) h₁.le
  rw [form,testEnergy,add_eq_zero_iff_of_nonneg (hb _) (add_nonneg h h'),
    add_eq_zero_iff_of_nonneg h h',hz,membership]
  simp only [div_eq_zero_iff,h₀.ne',h₁.ne',or_false,sq_eq_zero_iff,norm_eq_zero]

omit [FiniteDimensional ℝ E] in
theorem form_upper (hq : 1 ≤ q) (hx : B x = 0) (t : ℝ) (c : ℕ → Op E) (s) :
    form B q t c s x ≤ (‖pin q t c 0 s x‖ + ‖pin q t c 1 s x‖)^2 := by
  rw [form,hx,inner_zero_right,zero_add,testEnergy]
  apply (add_le_add (div_le_self (sq_nonneg _) (baseline (Nat.zero_le q) t s))
    (div_le_self (sq_nonneg _) (baseline hq t s))).trans
  linarith only [mul_nonneg (norm_nonneg (pin q t c 0 s x)) (norm_nonneg (pin q t c 1 s x))]

/-- L is the inverse square root of a lower gap bound. -/
def Gap (B : Op E) (q : ℕ) (t : ℝ) (c : ℕ → Op E) (L : ℝ) :=
  ∀ s x, defect (kernel B q t c s) x ^ 2 ≤ L^2 * form B q t c s x

theorem Gap.on_zero (h : Gap B q t c L) (hq : 1 ≤ q) (hL : 0 ≤ L) (hx : B x = 0) (s) :
    defect (kernel B q t c s) x ≤ L * (‖pin q t c 0 s x‖ + ‖pin q t c 1 s x‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (h s x).trans (mul_le_mul_of_nonneg_left (form_upper hq hx ..) (sq_nonneg _))

end Laughlin.Split
