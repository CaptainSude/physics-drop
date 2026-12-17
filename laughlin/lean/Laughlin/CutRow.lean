import Laughlin.SideLine

/-! # Rectangular pair matrices in occupation coordinates -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
abbrev RowSpace (q n : ℕ) := PiLp 2 (fun _ : Fin (2*q-2+1) ↦ Space n)
abbrev Rows (q n : ℕ) := Fin n → Fin n → Fin (2*q-2+1) → ℂ

def part (a : Rows q n) (t : Fin n → ℝ) (l : Fin (2*q-2+1)) : End n :=
  ∑ e ∈ triangle n, (a e.1 e.2 l * t e.1 * t e.2) • (erase e.2 * erase e.1)

def D (a : Rows q n) (t : Fin n → ℝ) : Space n →ₗ[ℝ] RowSpace q n :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (LinearMap.pi fun l ↦ ((part a t l).restrictScalars ℝ).toLinearMap)

theorem at_row (a : Rows q n) (t : Fin n → ℝ) (w : Space n) (l) :
    D a t w l = ∑ e ∈ triangle n,
      (a e.1 e.2 l * t e.1 * t e.2) • erase e.2 (erase e.1 w) := by
  change part a t l w = _
  simp only [part,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]

def coeff (x : RowSpace q n) (I : Occupation n) (l : Fin (2*q-2+1)) := x l I

theorem faithful : Function.Injective (coeff (q := q) (n := n)) := by
  intro x y he
  exact PiLp.ext fun l ↦ PiLp.ext fun I ↦ congrFun (congrFun he I) l

theorem squares (x : RowSpace q n) : ‖x‖^2 = ∑ I, rowEnergy (coeff x) I := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [norm_sq,rowEnergy,coeff]
  rw [sum_comm]

theorem ordered (hij : i < j) (hi : i ∉ I) (hj : j ∉ insert i I) (w : Space n) :
    erase j (erase i w) I = Axis.sign I i j * w (insert j (insert i I)) := by
  have hj' : j ∉ I := fun h ↦ hj (mem_insert_of_mem h)
  rw [erase_apply,if_neg hj',erase_apply,if_neg (show i ∉ insert j I by simp [hij.ne,hi]),
    sgn_insert hj',if_neg hij.not_gt,insert_comm,Axis.sign,if_pos hij,pow_add,sgn,sgn]
  ring

end Laughlin.Occupied.Cut
