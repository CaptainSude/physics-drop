import Laughlin.TensorRay

/-! # The angular node in the first excited overlap -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}

variable (B : Axes μ d R) (a x y : X) (k : ℕ)

theorem exact_read :
    read (excited (k+2) (ray B a x)) (excited (k+2) (ray B a y)) =
      ((1-((k:ℝ)+2)*d x y^2:ℝ):ℂ) * dot d B.v a x y ^ k := by
  rw [both (by omega),swapped,other,same,show k+2-2 = k by omega,
    show k+2-1 = k+1 by omega,pow_succ',← mul_assoc,parallel,
    neg_mul,← mul_assoc (wedge ..),cross]
  push_cast
  ring

theorem top :
    ‖read (ground (k+2) (ray B a x)) (ground (k+2) (ray B a y))‖ =
      height (d x y) ^ (k+2) := by
  rw [ground_read,same,norm_pow,distance]

theorem one :
    ‖read (ground (k+2) (ray B a x)) (excited (k+2) (ray B a y))‖ =
      √((k:ℝ)+2)*d x y*height (d x y)^(k+1) := by
  rw [mixed (by omega),other,same,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),norm_mul,RCLike.norm_conj,B.det,norm_pow,distance,
    mul_assoc,show k+2-1 = k+1 by omega]
  push_cast
  rfl

theorem two :
    ‖read (excited (k+2) (ray B a x)) (excited (k+2) (ray B a y))‖ =
      |1-((k:ℝ)+2)*d x y^2| * height (d x y)^k := by
  rw [exact_read,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,distance]

def mode (q : ℕ) (x : Pair) (b : Bool) := if b then excited q x else ground q x

theorem spin (r s : Bool) :
    Spin k (d x y) ‖read (mode (k+2) (ray B a x) r) (mode (k+2) (ray B a y) s)‖ := by
  refine ⟨height (d x y),height_nn _,by
    rw [height_sq ((B.area.area _).nn _) (B.area.unit _ _),sub_add_cancel],?_⟩
  cases r <;> cases s <;> simp only [mode,Bool.false_eq_true,↓reduceIte]
  · exact Or.inr (Or.inl (top ..))
  · exact Or.inr (Or.inr (Or.inl (one ..)))
  · rw [hermitian,RCLike.norm_conj,one,B.area.symm y x]
    exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr (two ..)))

end Laughlin.Transport.Orbital
