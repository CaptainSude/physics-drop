import Laughlin.RowIndex

/-! # Unpinned rows and the all-sector bulk gap in occupation coordinates -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

def cut (n i : ℕ) : End n := if h : i < n then erase ⟨i,h⟩ else 0

theorem cut_val (i : Fin n) : cut n i.val = erase i := dif_pos i.isLt

def row (q b : ℕ) : End (q+1) :=
  ∑ i ∈ slots q b, Deletion.cg q b i • (cut _ (b-i) * cut _ i)

theorem row_apply (b : ℕ) (w : Space (q+1)) :
    row q b w = ∑ i ∈ slots q b, Deletion.cg q b i • cut _ (b-i) (cut _ i w) := by
  simp only [row,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]

def H (q : ℕ) (w : Space (q+1)) := ∑ b ∈ Ico 1 (2*q), ‖row q b w‖^2

def Z (q : ℕ) : Submodule ℝ (Space (q+1)) :=
  ⨅ b : ℕ, ⨅ _h : b ∈ Ico 1 (2*q), LinearMap.ker ((row q b).restrictScalars ℝ).toLinearMap

theorem mem_Z (w : Space (q+1)) : w ∈ Z q ↔ ∀ b ∈ Ico 1 (2*q), row q b w = 0 := by
  simp [Z,Submodule.mem_iInf]

theorem zero_energy (w : Space (q+1)) : H q w = 0 ↔ w ∈ Z q := by
  simp only [H,mem_Z,sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    sq_eq_zero_iff,norm_eq_zero]

/-- The bulk gap on the full Fock space with no pins. LinkGap proves the eventual bound. -/
def Gap (q : ℕ) : Prop := ∀ w, defect (Z q) w ^ 2 ≤ 25 * H q w

end Laughlin.Occupied
