import Laughlin.FockCubic

/-! # Ordered contractions of an exterior state -/
noncomputable section
namespace Laughlin.Transport.Orbital
open Function MeasureTheory Finset
open scoped RealInnerProductSpace
variable {Y E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}
  {c : Y → Op E} {J : Op E}

/-- The entry of index zero acts first. -/
def contract (c : Y → Op E) : {n : ℕ} → (Fin n → Y) → Op E
  | 0, _ => 1
  | n+1, y => contract (n:=n) c (Fin.tail y) * c (y 0)

theorem peel (c : Y → Op E) (y : Fin (n+1) → Y) :
    contract c y = contract c (Fin.tail y) * c (y 0) := rfl

theorem front (c : Y → Op E) (y : Fin n → Y) (x : Y) :
    contract c (Fin.cons x y) = contract c y * c x := by
  rw [peel,Fin.cons_zero,Fin.tail_cons]

theorem complex_product (hc : ∀ x, J * c x = c x * J) (y : Fin n → Y) :
    J * contract c y = contract c y * J := by
  induction n with
  | zero => simp [contract]
  | succ n ih => rw [peel,← mul_assoc,ih,mul_assoc,hc,← mul_assoc]

theorem erased_tail (i : Fin (n+1)) (y : Fin (n+2) → Y) :
    Fin.tail (i.succ.removeNth y) = i.removeNth (Fin.tail y) := by
  funext j
  simp only [Fin.tail_def,Fin.removeNth_apply,Fin.succ_succAbove_succ]

theorem scalar_times (r : ℝ) (A B : Op E) : (r • A) * B = r • (A*B) := by ext; rfl

theorem extract (hc : ∀ x y, c x * c y = -(c y * c x)) (y : Fin (n+1) → Y)
    (i : Fin (n+1)) :
    contract c y = (-1 : ℝ)^i.val • (contract c (i.removeNth y) * c (y i)) := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    rw [this,peel,Fin.removeNth_zero,Fin.val_zero,pow_zero,one_smul]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [peel,Fin.removeNth_zero,Fin.val_zero,pow_zero,one_smul]
    | succ i =>
      rw [peel,ih (Fin.tail y) i,scalar_times,mul_assoc,hc _ (y 0),
        mul_neg,← mul_assoc,peel c (i.succ.removeNth y),erased_tail,
        Fin.removeNth_apply,Fin.succ_succAbove_zero,Fin.val_succ,pow_succ,mul_neg_one,
        neg_smul,smul_neg]
      rfl

end Laughlin.Transport.Orbital
