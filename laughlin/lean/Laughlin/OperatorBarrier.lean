import Laughlin.OrbitalComparison
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A first order filter on observables

The equation g' = 2v (g − f) preserves a real time propagation bound
up to a factor two. Only values at time zero are needed. The proof
works in any real normed space.
-/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}

theorem vector_barrier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f h : ℝ → V} (hv : 0 < v) (ha : 0 ≤ a)
    (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ a * exp (v*t))
    (hh : ∀ t, HasDerivAt h ((2*v) • (h t - f t)) t)
    (hb : ∀ t, ‖h t‖ ≤ r) : ‖h 0‖ ≤ 2*a := by
  by_cases he : h 0 = 0
  · rw [he,norm_zero]; positivity
  obtain ⟨l,hu,hl⟩ := exists_dual_vector ℝ _ he
  have hc (x) : |l x| ≤ ‖x‖ := by simpa [hu] using l.le_opNorm x
  have hd (s : ℝ) : HasDerivAt (fun t ↦ l (h t))
      ((2*v+0)*l (h s)-2*v*l (f s)) s := by
    refine (l.hasFDerivAt.comp_hasDerivAt s (hh s)).congr_deriv ?_
    simp [mul_sub]
  have hi := Pole.barrier hv (r := 0) le_rfl ha
    (f := fun t ↦ l (f t)) (fun t ht ↦ (hc _).trans (hf t ht))
    hd (fun t ↦ (hc _).trans (hb t)) 0 le_rfl
  simpa [hl] using hi

variable (U : Flow S)

def drift (B : Op E) := minus (U.J * hamiltonian S) B

theorem drift_at (B : Op E) (t) :
    HasDerivAt (fun s ↦ U.τ s B) (U.τ t (drift U B)) t := by
  have hn : HasDerivAt (fun s ↦ U.Q (-s)) (-(U.J * U.Q (-t) * hamiltonian S)) t := by
    have he := (U.diff (-t)).scomp t (h := fun s : ℝ ↦ -s) (hasDerivAt_id' t).fun_neg
    rw [neg_one_smul] at he
    exact he
  refine (((U.diff t).mul_const B).fun_mul hn).congr_deriv ?_
  rw [mul_neg,← sub_eq_add_neg,drift,minus,Flow.τ,mul_sub,sub_mul]
  rw [U.i_comm t, mul_assoc U.J (U.Q (-t)),← U.ham_comm (-t)]
  simp only [mul_assoc]

end Laughlin.Split
