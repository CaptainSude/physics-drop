import Laughlin.Orbitals

/-! # Uniform estimates from the coherent representation of H -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Filter

variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C : ℝ} {U : Flow S} {O : Orbitals U I X C}

namespace Orbitals
variable (O : Orbitals U I X C)

def weight (j i : I) := exp (-O.d (O.center i) (O.center j))
def pair (j i : I) (t : ℝ) := plus (U.τ t (O.f i)) (O.f j)
def velocity (j i : I) (t : ℝ) := plus
  (U.J * U.τ t (minus (hamiltonian S) (O.f i))) (O.f j)

theorem diff (j i : I) (t : ℝ) : HasDerivAt (O.pair j i) (O.velocity j i t) t := by
  have h := U.evolve (O.complex i) t
  exact (h.mul_const (O.f j)).add (h.const_mul (O.f j))

theorem start (j i : I) : ‖O.pair j i 0‖ ≤ C * O.weight j i := by
  rw [pair,U.start]
  refine (O.overlap i j).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) O.pos.le)
  linarith [O.nn (O.center i) (O.center j)]

theorem crude (j i : I) (t) : ‖O.pair j i t‖ ≤ 2 := by
  have h := (U.contraction t (O.f i)).trans (O.norm i)
  exact (norm_add_le ..).trans ((add_le_add (product_bound h (O.norm j))
    (product_bound (O.norm j) h)).trans_eq (by norm_num))

theorem factor (i j : I) (y : X) :
    exp (-2*O.d y (O.center i))*exp (-O.d y (O.center j)) ≤
      O.weight j i * exp (-O.d y (O.center i)) := by
  rw [weight,← exp_add,← exp_add,exp_le_exp]
  linarith only [O.triangle (O.center i) y (O.center j)]

end Orbitals

def plusRight (B : Op E) : Op (Op E) :=
  (ContinuousLinearMap.mul ℝ (Op E)).flip B + ContinuousLinearMap.mul ℝ (Op E) B

def minusRight (B : Op E) : Op (Op E) :=
  (ContinuousLinearMap.mul ℝ (Op E)).flip B - ContinuousLinearMap.mul ℝ (Op E) B

def translate (U : Flow S) (t : ℝ) : Op (Op E) :=
  ((ContinuousLinearMap.mul ℝ (Op E)).flip (U.Q (-t))).comp (ContinuousLinearMap.mul ℝ (Op E) (U.Q t))

def transverse (U : Flow S) (t : ℝ) (A B : Op E) : Op (Op E) :=
  (plusRight B).comp ((translate U t).comp (minusRight A))

theorem transverse_apply (t : ℝ) (A B L : Op E) :
    transverse U t A B L = plus (minus (U.τ t L) (U.τ t A)) B := by
  change plus (U.τ t (L*A-A*L)) B = _
  rw [U.sub,U.multiply,U.multiply]
  rfl

theorem speed_bound (i j : I) (t) :
    ‖O.velocity j i t‖ ≤ ‖transverse U t (O.f i) (O.f j) (hamiltonian S)‖ := by
  let X := U.τ t (minus (hamiltonian S) (O.f i))
  have h : O.velocity j i t = U.J * plus X (O.f j) := by
    change U.J * X * O.f j + O.f j * (U.J * X) = _
    rw [plus,mul_add,← mul_assoc (O.f j) U.J X,← O.complex]
    simp only [mul_assoc]
  rw [h]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [ContinuousLinearMap.mul_apply,U.norm_J]
  exact (transverse U t (O.f i) (O.f j) (hamiltonian S)).le_opNorm x

variable [MeasurableSpace Y] {ν : Measure Y}

namespace Interaction
variable (B : Interaction O ν)
include B

theorem local_bound (L : Op (Op E)) (x : X) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ y, ‖L (B.term y)‖ ≤ M * exp (-O.d (B.site y) x)) :
    ‖L (hamiltonian S)‖ ≤ M*C := by
  rw [B.identity,← L.integral_comp_comm B.total]
  apply (norm_integral_le_of_norm_le ((B.kernel x).const_mul M) (Eventually.of_forall h)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (B.area x) hm

theorem derivative (i : I) : ‖minus (hamiltonian S) (O.f i)‖ ≤ 4*C*C := by
  have h := O.pos
  apply B.local_bound (minusRight (O.f i)) (O.center i) (by positivity : 0 ≤ 4*C)
  intro y
  have he (k) (hk : O.center k = B.site y) :
      ‖plus (O.f k) (O.f i)‖ ≤ C*exp (-O.d (B.site y) (O.center i)) := by
    rw [← hk]
    apply (O.overlap k i).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [O.nn (O.center k) (O.center i)])) h.le
  rw [mul_assoc]
  exact (B.localTerm y).comm (by positivity) (fun k _ ↦ O.norm k) he

theorem slope (t : ℝ) (j : I) (A : ℝ) (ha : 0 ≤ A)
    (h : ∀ l, ‖O.pair j l t‖ ≤ A * O.weight j l) (i : I) :
    ‖O.velocity j i t‖ ≤ 12*C^2 * A * O.weight j i := by
  have hc := O.pos
  have hw : 0 < O.weight j i := exp_pos _
  apply (speed_bound i j t).trans
  rw [show 12*C^2 * A * O.weight j i = 12*C*A*O.weight j i*C by ring]
  apply B.local_bound _ (O.center i) (by positivity)
  intro y
  rw [transverse_apply]
  have hl (l) (hy : O.center l = B.site y) :
      Letter (U.τ t (O.f i)) (O.f j) (C*exp (-2*O.d (B.site y) (O.center i)))
        (A*exp (-O.d (B.site y) (O.center j))) (U.τ t (O.f l)) := by
    rw [← hy]
    exact ⟨(U.contraction _ _).trans (O.norm _),O.equal l i t,h l,O.commute l i j t⟩
  have he := ((B.localTerm y).algebra (U.τ t) (U.multiply t)).bounds
    (by positivity) (by positivity) hl
  apply he.2.trans
  linarith only [mul_le_mul_of_nonneg_left (O.factor i j (B.site y)) (mul_nonneg hc.le ha)]

end Interaction
end Laughlin.Transport
