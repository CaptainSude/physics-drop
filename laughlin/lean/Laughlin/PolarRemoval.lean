import Laughlin.CoefficientAction

/-!
# A quantitative removal in the local field algebra

The power loss for the projected field is at most the fifth power from
interpolation times the reciprocal of the binomial mode probability.
-/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {D : Band U μ q m (n+1)} {L : Band U μ q m n}

theorem amplitude_lower [IsProbabilityMeasure μ] (M : Moments μ q) (hq : 3*n+m ≤ q)
    (D : Band U μ q m (n+1)) (L : Band U μ q m n) :
    1 ≤ ((n:ℝ)+1)^5 * (amplitude D L)^2 := by
  have h := (mass_step M hq (integrable_wave M (by unfold flux; omega))).2
  rw [← D.square,← L.square] at h
  rw [amplitude,div_pow,mul_pow,mul_pow,scale,sq_sqrt (by positivity),
    ← pow_mul,show n*2 = 2*n by omega,pow_mul,neg_sq,one_pow,one_pow,mul_one,← mul_div_assoc]
  rw [le_div_iff₀ (pow_pos D.pos _),one_mul,div_eq_mul_inv]
  exact h.trans_eq (by ring)

variable {I X : Type*} {C N r d x : ℝ} {O : Orbitals U I X C} {a : X}

/-- A normalized pair of phase-labelled angular momentum fields. -/
structure Modes (O : Orbitals U I X C) (a : X) (N : ℝ) (q : ℕ) where
  b : ℕ → ℂ →ₗ[ℝ] Op E
  c : ℕ → ℂ →ₗ[ℝ] Op E
  up : Polar O a N q b
  down : Polar O a N q c
  adj : ∀ j ≤ q, ∀ x y, ⟪x,b j 1 y⟫ = ⟪c j 1 x,y⟫
  comm : ∀ j ≤ q, ∀ x, c j 1 (U.J x) = U.J (c j 1 x)
  unit : ∀ j ≤ q, ‖c j 1‖ ≤ 1

def Invariant (D : Band U μ q m n) (B : Op E) := ∀ w ∈ D.space,
  degree m (D.eval w) → B w ∈ D.space ∧ degree m (D.eval (B w))

namespace Modes
variable (A : Modes O a N q)
theorem line (hj : j ≤ q) (hq : flux n m ≤ q) {D : Band U μ q m n}
    (hp : Invariant D (A.b j 1 * A.c j 1)) (t : ℝ) :
    let B := (t • A.b j 1)*(t • A.c j 1)
    F.starProjection (B D.w) = ⟪D.w,B D.w⟫ • D.w := by
  have h := hp _ D.mem D.degree_w
  have hi : ⟪U.J D.w,(A.b j 1*A.c j 1) D.w⟫ = 0 := by
    rw [ContinuousLinearMap.mul_apply,A.adj _ hj,A.comm _ hj]
    have := U.skew (A.c j 1 D.w) (A.c j 1 D.w)
    rw [real_inner_comm (U.J _) _] at this
    linarith only [this]
  have he := D.line hq h.1 h.2 hi
  dsimp only
  rw [ContinuousLinearMap.mul_apply] at he
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,map_smul,map_smul,he,real_inner_smul_right,real_inner_smul_right,smul_smul,smul_smul]
  simp only [mul_assoc]

theorem removal (hs : ∀ y z, O.d y z = O.d z y) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hr : d+r ≤ √N*√x) (hq : 3*n+m ≤ q)
    (hp : Invariant D (A.b (3*n+m) 1 * A.c (3*n+m) 1))
    (hc : Action D L (A.c (3*n+m) 1) (3*n+m)) :
    let t := √(bin q x (3*n+m))
    Removal O (near O a r) d D.w L.w (t * amplitude D L)
      (t • A.b (3*n+m) 1) (t • A.c (3*n+m) 1) := by
  refine ⟨A.up.orbital hs hx hq hr,A.down.orbital hs hx hq hr,?_,?_,A.line (n := n+1) (m := m) (D := D) hq (by simpa [flux] using hq) hp _⟩
  · intro v w
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      real_inner_smul_left,real_inner_smul_right,A.adj _ hq]
  rw [ContinuousLinearMap.smul_apply,hc.top,smul_smul]

end Modes
end Laughlin.Rim
