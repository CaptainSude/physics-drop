import Laughlin.DualDegrees

/-! # Joint number and rotation data for the full stack at contact -/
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
variable {α : Type} [Fintype α] [Zero α]
  {H : Space (q+1) → ℝ} {F : Submodule ℝ (Space (q+1))}
  {S : Resolution α H F} {U : Flow S} {σ : Measure ℂ}
  {A : Center U σ 2} {D : Rim.Band U σ q 2 n}
variable {N : ℕ} {X : Type} {K : ℝ} {O : Orbitals U (Transport.Orbital.Label X) X K}
  {o : X} {P : Rim.Stack O o σ 2 N}
open Transport.Orbital

theorem Built.output (D : Built P) : Split.output P.modes = cre q := by
  funext j
  rw [Split.output,D.b]
  rfl

theorem Built.input (D : Built P) : Split.input P.modes = ann q := by
  funext j
  rw [Split.input,D.c]
  rfl

theorem sectors (A : Center U σ 2) (D : Built P) (hq : q = flux N 2)
    (h : Split.Contact S (interaction q) q (Split.length N) (cre q) (ann q)) :
    Split.Sectors P (interaction q) := by
  subst q
  constructor
  · rwa [D.input,D.output]
  · intro n hn _
    exact bare A (D.space n hn) (D.eval n hn) (Split.cap_le hn)
  · intro n hn _
    refine ⟨_,angles A (D.space n hn) (D.eval n hn),angular_commutes _ _,?_⟩
    rw [D.input]
    exact fun _ hj ↦ loss _ hj
  intro n hn
  rw [D.input,D.space,D.space]
  exact particles _ _

end Laughlin.Occupied.Polar
