import Laughlin.PolarAssembly
import Laughlin.SplitSystem

/-! # The double jet as a projection onto two number modes -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open MeasureTheory
variable {a t s : ℝ} {l : ℕ}

def ann (q j : ℕ) := letter q false j 1
def cre (q j : ℕ) := letter q true j 1

theorem remove (i : Fin (q+1)) : ann q i.val = (erase i).restrictScalars ℝ := down i
theorem insert (i : Fin (q+1)) : cre q i.val = (put i).restrictScalars ℝ := up i

theorem vanishes (w : Space (q+1)) : interaction q w = 0 ↔ w ∈ Z q := by
  refine ⟨Source.ker w,fun hw ↦ ?_⟩
  apply ext_inner_left ℝ
  intro x
  rw [inner_zero_right]
  change inner ℝ x (Source.operator q w) = _
  rw [Source.formula]
  exact sum_eq_zero fun b hb ↦ by rw [(mem_Z w).mp hw b hb,inner_zero_right]

theorem zero_iff (w : Space (q+1)) :
    inner ℝ w (interaction q w) = 0 ↔ interaction q w = 0 := by
  rw [vanishes,← zero_energy]
  exact iff_of_eq (congrArg (· = 0) (Source.expectation w))

theorem kernel_two (hq : 1 ≤ q) (t : ℝ) :
    kernelAt q 2 = Split.kernel (interaction q) q t (ann q) 0 := by
  ext w
  rw [in_kernel,Split.membership,Split.pin_zero _ _ (Nat.zero_le _),
    Split.pin_zero _ _ hq,vanishes]
  let i : Fin (q+1) := ⟨0,by omega⟩
  let j : Fin (q+1) := ⟨1,by omega⟩
  rw [show ann q 0 = _ from remove i,show ann q 1 = _ from remove j]
  apply and_congr_right
  intro _
  refine ⟨fun h ↦ ⟨h i (by norm_num [i,j]),h j (by norm_num [i,j])⟩,fun h u hu ↦ ?_⟩
  have he : u = i ∨ u = j := by unfold i j; rw [Fin.ext_iff,Fin.ext_iff]; dsimp; omega
  rcases he with rfl|rfl
  · exact h.1
  · exact h.2

end Laughlin.Occupied.Polar
