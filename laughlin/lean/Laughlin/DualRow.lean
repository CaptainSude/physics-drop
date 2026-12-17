import Laughlin.DualField

/-! # The parity series as one-particle rows in the spherical basis -/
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
open Transport.Orbital
variable {i j : ℕ} {z : ℂ} {u v : Fin (q+1) → ℂ}

def tap (q l : ℕ) : Fin (q+1) → ℂ :=
  if h : l < q+1 then unit ⟨l,h⟩ else 0

def coeff (q : ℕ) (t : ℝ) (i : ℕ) (s : ℝ) (j : ℕ) := s^j * Split.mult q t i j

def testRow (q : ℕ) (t : ℝ) (i : ℕ) (s : ℝ) :=
  ∑ j ∈ range (q+1), (coeff q t i s j:ℂ) • tap q (i+2*j)

theorem tap_at (q l : ℕ) (k : Fin (q+1)) :
    tap q l k = if l = k.val then 1 else 0 := by
  by_cases h : l < q+1
  · simp [tap,h,unit,Fin.ext_iff]
  rw [tap,dif_neg h,if_neg (by omega)]
  rfl

theorem tap_down (q l : ℕ) : mix false (tap q l) = ann q l := by
  by_cases h : l < q+1
  · rw [tap,dif_pos h,ann,show letter q false l 1 = _ from letter_at false ⟨l,h⟩ 1,one_smul]
  rw [tap,dif_neg h,map_zero,ann,letter,dif_neg h]
  rfl

theorem row_eq (q i : ℕ) (s t : ℝ) :
    mix false (testRow q t i s) = Split.pin q t (ann q) i s := by
  rw [testRow,map_sum,Split.pin]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Complex.coe_smul,map_smul,tap_down,coeff,mul_smul,Split.entry]

theorem row_lower (w : Space (q+1)) (i : ℕ) (s t : ℝ) :
    lower (testRow q t i s) w = Split.pin q t (ann q) i s w := by
  rw [← row_eq]
  rfl

end Laughlin.Occupied.Polar
