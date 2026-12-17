import Laughlin.BargmannInitial
import Laughlin.DriveCauchy

/-!
# A return amplitude on the infinite planar sector

The natural particle count is n+1. At any fixed positive separation and
duration, every run with the indicated initial polynomial has the same
return amplitude. Existence and uniqueness do not use a gap.
-/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open ContinuousLinearMap
variable {T : ℝ} {a : ℂ}

theorem sandwich {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (x y) :
    inner ℂ x ((adjoint L).comp L y) = inner ℂ ((adjoint L).comp L x) y := by
  rw [comp_apply,comp_apply,adjoint_inner_right,adjoint_inner_left]

attribute [local instance] InnerProductSpace.complexToReal

theorem symmetric (s t : ℝ) (x y : H (n+1)) :
    inner ℝ x (hamiltonian n s t y) = inner ℝ (hamiltonian n s t x) y := by
  have hb : inner ℂ x (Pair.interaction n y) = inner ℂ (Pair.interaction n x) y := by
    cases n with
    | zero => simp [Pair.interaction]
    | succ n => exact sandwich (Pair.detector n) x y
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  simp only [hamiltonian,add_apply,inner_add_right,inner_add_left,hb,pin,sandwich]

def records (n : ℕ) (s T : ℝ) (a : ℂ) : Prop :=
  ∃ u : ℝ → H (n+1), u 0 = start (n+1) s ∧ Continuous u ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt u ((-Complex.I * T) • hamiltonian n s t (u t)) t) ∧
    a = inner ℂ (u 0) (u 1)

def path (n : ℕ) (hs : 0 < s) (T : ℝ) (u : ℝ → H (n+1)) :=
  Drive.Solution (hamiltonian n s) (model n hs).point u T

theorem equation (n : ℕ) (hs : 0 < s) (ht : 0 < T) :
    records n s T a ↔ ∃ u, path n hs T u ∧ a = inner ℂ (u 0) (u 1) := by
  have he (x : H (n+1)) : (-Complex.I * T) • x = -(T • (Complex.I • x)) := by
    rw [neg_mul,neg_smul,mul_comm,mul_smul,Complex.coe_smul]
  simp only [records,he,← start_eq n hs]
  constructor
  · rintro ⟨u,hu,hc,hd,ha⟩
    exact ⟨u,⟨ht,hu,hc,hd⟩,ha⟩
  rintro ⟨u,⟨_,hu,hc,hd⟩,ha⟩
  exact ⟨u,hu,hc,hd,ha⟩

theorem measured (n : ℕ) (hs : 0 < s) (ht : 0 < T) : ∃! a, records n s T a := by
  have hv : ‖(model n hs).point 0‖ = 1 := by rw [start_eq,normalized n hs]
  obtain ⟨u,hu⟩ := Drive.solve ht hv (fun t ↦ symmetric (n := n) s t)
    (pinSpeed_nn s) (rotation n hs).change
  refine ⟨_,(equation n hs ht).mpr ⟨u,hu,rfl⟩,fun b hb ↦ ?_⟩
  obtain ⟨v,hv,rfl⟩ := (equation n hs ht).mp hb
  have he {t : ℝ} := Drive.unique (t := t) (fun t ↦ symmetric (n := n) s t) hv hu
  rw [he (Set.left_mem_Icc.mpr zero_le_one),he (Set.right_mem_Icc.mpr zero_le_one)]

open Classical in
def amplitude : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 0
  | n+1,s,T => if h : ∃! a, records n s T a then h.exists.choose else 0

theorem physical (n : ℕ) (hs : 0 < s) (ht : 0 < T) :
    records n s T (amplitude (n+1) s T) := by
  rw [amplitude,dif_pos (measured n hs ht)]
  exact (measured n hs ht).exists.choose_spec

end Laughlin.Bargmann
