import Laughlin.RowOperator
import Laughlin.OccupationVacuum

/-! # The coherent pair annihilator in the total degree basis -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)

theorem cross_unit (x : X) : cross (ray B o x) (mate (ray B o x)) = 1 := by
  simp only [cross,mate,↓reduceIte,Bool.false_eq_true,mul_neg,sub_neg_eq_add,
    Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_add]
  exact_mod_cast B.unitSpin o x

theorem adjusted (x : X) (l j : Fin (q+1)) (hl : l < j) (w : Space (q+1)) :
    (pack (ground q (ray B o x)) l * pack (excited q (ray B o x)) j -
      pack (ground q (ray B o x)) j * pack (excited q (ray B o x)) l) • erase j (erase l w) =
        ψ B o (2*q-2) (grade hl) x • Deletion.cg q ((grade hl).val+1) l.val •
          cut _ ((grade hl).val+1-l.val) (cut _ l.val w) := by
  have hb : (grade hl).val+1 = l.val+j.val := by rw [grade]; dsimp; omega
  rw [hb,Nat.add_sub_cancel_left,cut_val,cut_val,coefficient_identity _ hl,cross_unit,
    mul_one,mul_right_comm,← Complex.coe_smul,smul_smul]
  rfl

theorem pair_coordinates (x : X) (w : Space (q+1)) :
    lower (pack (excited q (ray B o x))) (lower (pack (ground q (ray B o x))) w) =
      ∑ b, ψ B o (2*q-2) b x • row q (b.val+1) w := by
  rw [wedge_sum]
  simp_rw [row_apply,smul_sum]
  exact by_degree _ _ (fun i j hi ↦ adjusted B o x i j hi w)

end Laughlin.Occupied
