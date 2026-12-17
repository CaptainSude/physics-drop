import Laughlin.EvenField

/-! # Spatial tests and the field equation on an enlarged one-particle space -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

/-- Distance to the support of an observable, in magnetic units. -/
structure Reach (O : Orbitals U I X C) where
  d : X → ℝ
  nn : ∀ x, 0 ≤ d x
  finite : ∃ r, ∀ x, d x ≤ r
  lip : ∀ x y, d x ≤ O.d y x + d y

structure Local (L : Reach O) (A : Op E) : Prop where
  contraction : ‖A‖ ≤ 1
  linear : U.J * A = A * U.J
  comm : ∀ i, ‖minus (O.f i) A‖ ≤ C*exp (-L.d (O.center i))

/-- The extra occupation outside the lowest Landau level commutes with
the Landau level fields. Consequently this equation uses only pair terms. -/
structure FieldEquation (O : Orbitals U I X C) (ν : Measure Y) where
  site : Y → X
  term : Y → Op E
  localTerm : ∀ y, Word O.f (fun i ↦ O.center i = site y) (term y)
  total : Integrable term ν
  identity : ∀ i, minus (hamiltonian S) (O.f i) = minus (∫ y, term y ∂ν) (O.f i)
  kernel : ∀ x, Integrable (fun y ↦ exp (-(O.d (site y) x))) ν
  area : ∀ x, (∫ y, exp (-(O.d (site y) x)) ∂ν) ≤ C

theorem central (L : Reach O) (h : Local L A) (i j : I) (t : ℝ) :
    plus (U.τ t (O.f i)) (U.τ t (O.f j)) * A =
      A * plus (U.τ t (O.f i)) (U.τ t (O.f j)) := by
  obtain ⟨a,b,hc⟩ := O.scalar i j
  have h₁ : U.τ t 1 = 1 := by
    ext x; rw [U.action,ContinuousLinearMap.one_apply,U.group,add_neg_cancel,U.initial]; rfl
  have h₂ : U.τ t U.J = U.J := by
    ext x; rw [U.action,← U.J_commutes,U.group,add_neg_cancel,U.initial]
  rw [plus,← U.multiply,← U.multiply,← U.add,
    show O.f i * O.f j + O.f j * O.f i = _ from hc,U.add,U.smul,U.smul,h₁,h₂]
  ext x
  have he := DFunLike.congr_fun h.linear x
  simp only [ContinuousLinearMap.mul_apply] at he
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_add,map_smul,he]

def attack (O : Orbitals U I X C) (A : Op E) (i : I) (t) := minus (U.τ t (O.f i)) A

def rate (O : Orbitals U I X C) (A : Op E) (i : I) (t) :=
  minus (U.J * U.τ t (minus (hamiltonian S) (O.f i))) A

def bracket (U : Flow S) (A B : Op E) (t : ℝ) : Op (Op E) :=
  (minusRight A).comp ((translate U t).comp (minusRight B))

theorem bracket_apply (U : Flow S) (A B K : Op E) (t) :
    bracket U A B t K = minus (minus (U.τ t K) (U.τ t B)) A := by
  change minus (U.τ t (K*B-B*K)) A = _
  rw [U.sub,U.multiply,U.multiply]
  rfl

end Laughlin.Bulk

