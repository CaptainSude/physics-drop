import Laughlin.CutLayer

/-! # Spatial separation in the cut equation -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Split
variable {L R : Reach O} {Z : Type*} [MeasurableSpace Z]
  {ρ : Measure Z} {M : ℝ} (D : FieldEquation O ν)

def power (C d t : ℝ) := 8*C * exp (speed C * |t|) * exp (-(1/4)*d)

include D in
theorem Layer.estimate (P : Layer L ρ M) (h : Local R B)
    (ha : ∀ z, d/2 ≤ R.d (P.site z)) (he : ∀ z, L.d (P.site z) ≤ R.d (P.site z))
    (hs : |s| ≤ |t|) :
    ‖minus P.gen (U.τ s B)‖ ≤ power C d t * M := by
  have hc := O.pos
  apply P.commutator (U.commutes h.linear _) (by unfold power; positivity)
  intro z
  apply (even_word (P.word z) (cone_nn hc.le (R.d (P.site z)) s)
    (fun i hi ↦ (h.backward D i s).trans_eq (by rw [hi]))).trans
  unfold cone power
  rw [← mul_assoc 4,← mul_assoc 4,show (4:ℝ)*(2*C)=8*C by ring,mul_assoc _ (exp (speed C*|s|)),
    mul_assoc _ (exp (-(1/4)*d)),mul_assoc _ (exp (speed C*|t|)),← exp_add,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  linarith only [ha z,he z,mul_le_mul_of_nonneg_left hs (show 0 ≤ speed C from (envelope O.large).velocity.le)]

variable {Y' : Type*} [MeasurableSpace Y'] {σ : Measure Y'}

/-- The two integrals partition H minus total number. Only the latter's
commutation relations are used. In particular the cut is not required to
have the same ground space as H. -/
structure Cut (L R : Reach O) (ρ : Measure Z) (σ : Measure Y') (A : Op E) (d M : ℝ) where
  close : Layer L ρ M
  away : Layer L σ M
  part : ∀ z, L.d (close.site z) ≤ R.d (close.site z)
  other : ∀ y, R.d (away.site y) ≤ L.d (away.site y)
  sep : ∀ x, d ≤ L.d x + R.d x
  skew : star close.gen = -close.gen
  number : Op E
  charge : U.J * hamiltonian S - close.gen = number + away.gen
  neutral : number * A = A * number
  conserved : ∀ t, number * U.Q t = U.Q t * number

namespace Cut
variable (G : Cut L R ρ σ A d M)

theorem outside (s) :
    minus (U.J * hamiltonian S - G.close.gen) (U.τ s A) = minus G.away.gen (U.τ s A) := by
  have he : G.number * U.τ s A = U.τ s A * G.number := by
    rw [Flow.τ,← mul_assoc,← mul_assoc,G.conserved,mul_assoc (U.Q s),G.neutral,
      ← mul_assoc,mul_assoc _ G.number,G.conserved,← mul_assoc]
  rw [G.charge,minus,add_mul,mul_add,he,minus]; abel

include D G
theorem separate (ha : Local L A) (hb : Local R B) (hc : A*B = B*A) (t) :
    ‖minus B (U.τ t A)‖ ≤ (2*(power C d t * M) + 2*(power C d t * M)) * |t| := by
  have h := G.close.estimate D hb (d := d)
    (fun z ↦ by linarith only [G.sep (G.close.site z),G.part z]) G.part
    (show |(0:ℝ)| ≤ |t| by simp)
  rw [U.start] at h
  apply cut ha.contraction hb.contraction hc G.skew h
  intro s hs
  rw [G.outside]
  exact G.away.estimate D ha (fun z ↦ by linarith only [G.sep (G.away.site z),G.other z])
    (fun _ ↦ le_rfl) hs

end Cut
end Laughlin.Bulk

