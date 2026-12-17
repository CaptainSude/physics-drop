import Laughlin.ContactLine

/-! # Every one-body change of basis preserves the exact particle number -/
noncomputable section
namespace Laughlin.Occupied.Columns
open Finset Jets
open scoped InnerProductSpace
variable {n m : ℕ} (P : Columns n)

theorem charge_state (I : Occupation n) : Q n (P.state I) = (I.card:ℂ) • P.state I := by
  induction I using Finset.induction_on_min with
  | h0 =>
    rw [P.empty]
    apply PiLp.ext
    intro L
    simp only [Q_apply,PiLp.smul_apply,smul_eq_mul,ket_at]
    split
    next e => rw [e]
    simp
  | step i I hi ih =>
    have h : Leading i I := hi
    rw [P.create h,inc,ih,map_smul,card_insert_of_notMem h.notMem,Nat.cast_add,
      Nat.cast_one,add_smul,one_smul]

theorem Y_charge (x : Space n) : Q n (P.Y x) = P.Y (Q n x) := by
  rw [Y_apply,Y_apply,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,P.charge_state,Q_apply,smul_smul,mul_comm]

theorem Y_sector (x : Space n) : P.Y x ∈ sector _ m ↔ x ∈ sector _ m := by
  rw [mem_sector,mem_sector,P.Y_charge]
  change P.real _ = _ • P.real x ↔ _
  rw [← map_smul, P.real.injective.eq_iff]

theorem Y_vacuum (x : Space n) : vacuum _ (P.Y x) = vacuum _ x := by
  have he (w : Space n) : inner ℂ (ket ∅) w = vacuum _ w := by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply,ket_at]
    rfl
  rw [← he,← he,← P.empty,← P.Y_ket,P.Y.inner_map_map,P.Y_ket,P.empty]

end Laughlin.Occupied.Columns
