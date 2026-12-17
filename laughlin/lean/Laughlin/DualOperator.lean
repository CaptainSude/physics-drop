import Laughlin.DualField
import Laughlin.SpectralSource

/-! # The Hamiltonian with a filled two-mode contact penalty -/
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

def pinMode (q j : ℕ) := cre q j * ann q j
def double (q : ℕ) := interaction q + pinMode q 0 + pinMode q 1

theorem mode_apply (i : Fin (q+1)) (x : Space (q+1)) :
    pinMode q i.val x = put i (erase i x) := by
  rw [pinMode,insert,remove]
  rfl

theorem pairing (hl : l ≤ q) (x y : Space (q+1)) :
    inner ℝ x (pinMode q l y) = inner ℝ (ann q l x) (ann q l y) := by
  let i : Fin (q+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  rw [show pinMode q l y = _ from mode_apply i y,show ann q l = _ from remove i]
  rw [real_inner,real_inner,← adj]
  rfl

theorem mode_herm (hl : l ≤ q) : Herm (pinMode q l) := by
  intro x y
  rw [real_inner_comm y (pinMode q l x),pairing hl,pairing hl,real_inner_comm]

theorem symmetric (hq : 1 ≤ q) : Herm (double q) := by
  intro x y
  simp only [double,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
    mode_herm hq x y,mode_herm (Nat.zero_le q) x y]
  rw [show inner ℝ x (interaction q y) = inner ℝ (interaction q x) y from Source.symmetric x y]

theorem mode_complex (hl : l ≤ q) (x : Space (q+1)) :
    pinMode q l (J _ x) = J _ (pinMode q l x) := by
  let i : Fin (q+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  change pinMode q i.val _ = J _ (pinMode q i.val _)
  rw [mode_apply,mode_apply,J_apply,J_apply,map_smul,map_smul]

theorem double_complex (hq : 1 ≤ q) (x : Space (q+1)) :
    double q (J _ x) = J _ (double q x) := by
  simp only [double,ContinuousLinearMap.add_apply,map_add,mode_complex hq,
    mode_complex (Nat.zero_le q)]
  have he : interaction q (J _ x) = J _ (interaction q x) :=
    map_smul (Source.operator q) _ _
  rw [he]

end Laughlin.Occupied.Polar
