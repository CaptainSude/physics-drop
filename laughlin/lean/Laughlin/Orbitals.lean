import Laughlin.FermionProducts
import Laughlin.Heisenberg

/-!
# Coherent orbitals and the integral interaction

The index type contains both creation and annihilation operators,
for the normalized coherent orbital and its first derivative. The metric
is measured in magnetic lengths. A term of the interaction contains either
two or four factors with a common center. Point masses are permitted.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real

variable {R : Type*} [NormedRing R] {I : Type*}

/-- Includes the quartic product defining the factorial two-point observable. -/
inductive Word (f : I → R) (p : I → Prop) : R → Prop
  | two {i j} : p i → p j → Word f p (f i * f j)
  | four {i j k l} : p i → p j → p k → p l → Word f p (f i * f j * (f k * f l))

namespace Word
variable {A X Y : R} {f : I → R} {p : I → Prop} {a b : ℝ}

theorem algebra (h : Word f p A) (m : R → R) (hm : ∀ x y, m (x*y) = m x*m y) :
    Word (fun i ↦ m (f i)) p (m A) := by
  cases h with
  | two hi hj => rw [hm]; exact two hi hj
  | four hi hj hk hl => rw [hm,hm,hm]; exact four hi hj hk hl

theorem bounds (h : Word f p A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, p i → Letter X Y a b (f i)) :
    ‖minus A X‖ ≤ 4*a ∧ ‖plus (minus A X) Y‖ ≤ 12*a*b := by
  cases h with
  | @two i j hi hj =>
    have e := two_letters (hc i hi) (hc j hj)
    constructor
    · linarith only [ha,e.x]
    · linarith only [mul_nonneg ha hb,e.derivative]
  | @four i j k l hi hj hk hl =>
    have e := combine (two_letters (hc i hi) (hc j hj)) (two_letters (hc k hk) (hc l hl))
    constructor
    · linarith only [e.x]
    · linarith only [e.derivative]

theorem comm (h : Word f p A) (ha : 0 ≤ a)
    (hc : ∀ i, p i → ‖f i‖ ≤ 1) (hx : ∀ i, p i → ‖plus (f i) X‖ ≤ a) :
    ‖minus A X‖ ≤ 4*a := by
  have hh i j hi hj := quadratic (hc i hi) (hc j hj) (hx i hi) (hx j hj)
  have hn i j hi hj : ‖f i * f j‖ ≤ 1 :=
    (product_bound (hc i hi) (hc j hj)).trans_eq (one_mul _)
  cases h with
  | @two i j hi hj => linarith only [ha,hh i j hi hj]
  | @four i j k l hi hj hk hl =>
    exact (comm_bound (hn i j hi hj) (hn k l hk hl) (hh i j hi hj) (hh k l hk hl)).trans_eq (by ring)

theorem norm (h : Word f p A) (hc : ∀ i, p i → ‖f i‖ ≤ 1) : ‖A‖ ≤ 1 := by
  have hn i j hi hj : ‖f i * f j‖ ≤ 1 :=
    (product_bound (hc i hi) (hc j hj)).trans_eq (one_mul _)
  cases h with
  | @two i j hi hj => exact hn i j hi hj
  | @four i j k l hi hj hk hl =>
    exact (product_bound (hn i j hi hj) (hn k l hk hl)).trans_eq (one_mul _)

end Word

variable {E α X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}

structure Orbitals (U : Flow S) (I X : Type*) (C : ℝ) where
  d : X → X → ℝ
  nn : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d y x + d y z
  bounded : ∃ R, ∀ x y, d x y ≤ R
  f : I → Op E
  center : I → X
  complex : ∀ i, U.J * f i = f i * U.J
  norm : ∀ i, ‖f i‖ ≤ 1
  scalar : ∀ i j, ∃ a b : ℝ, plus (f i) (f j) = a • (1 : Op E) + b • U.J
  large : 1 ≤ C
  overlap : ∀ i j, ‖plus (f i) (f j)‖ ≤ C*exp (-2*d (center i) (center j))

variable {U : Flow S} {C : ℝ} {O : Orbitals U I X C} [MeasurableSpace Y]

/-- For the coherent interaction the measure is (2q−1)σ plus one
unit mass per pin, on a disjoint union. The final field is a bound
on a scalar integral of the metric, independent of the operators. -/
structure Interaction (O : Orbitals U I X C) (ν : Measure Y) where
  site : Y → X
  term : Y → Op E
  localTerm : ∀ y, Word O.f (fun i ↦ O.center i = site y) (term y)
  total : Integrable term ν
  identity : hamiltonian S = ∫ y, term y ∂ν
  kernel : ∀ x, Integrable (fun y ↦ exp (-(O.d (site y) x))) ν
  area : ∀ x, (∫ y, exp (-(O.d (site y) x)) ∂ν) ≤ C

namespace Orbitals
variable (O : Orbitals U I X C)

include O in
theorem pos : 0 < C := zero_lt_one.trans_le O.large

theorem commute (i j k : I) (t : ℝ) :
    plus (U.τ t (O.f i)) (U.τ t (O.f j)) * O.f k =
      O.f k * plus (U.τ t (O.f i)) (U.τ t (O.f j)) := by
  obtain ⟨a,b,h⟩ := O.scalar i j
  rw [plus,← U.multiply,← U.multiply,← U.add,show O.f i * O.f j + O.f j * O.f i = _ from h,U.add,U.smul,U.smul]
  have h₁ : U.τ t 1 = 1 := by
    ext x; rw [U.action,ContinuousLinearMap.one_apply,U.group,add_neg_cancel,U.initial]; rfl
  have h₂ : U.τ t U.J = U.J := by
    ext x; rw [U.action,← U.J_commutes,U.group,add_neg_cancel,U.initial]
  rw [h₁,h₂]
  ext x
  have hc := DFunLike.congr_fun (O.complex k) x
  simp only [ContinuousLinearMap.mul_apply] at hc
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_add,map_smul,hc]

theorem equal (i j : I) (t : ℝ) :
    ‖plus (U.τ t (O.f i)) (U.τ t (O.f j))‖ ≤ C*exp (-2*O.d (O.center i) (O.center j)) := by
  rw [plus,← U.multiply,← U.multiply,← U.add]
  exact (U.contraction t _).trans (O.overlap ..)

end Orbitals
end Laughlin.Transport
