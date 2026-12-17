import Laughlin.SplitRescale

/-! # Angular decomposition and the contraction formula for all subdroplets -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {I X : Type*} {C : ℝ} {O : Orbitals U I X C} {p : X} {N : ℕ}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {B : Op E} {L K r s : ℝ} {k : ℕ}
open Filter
open scoped Topology

/-- Number and angular momentum identities in the contact chart.
The generator M in each sector is shifted by the scalar level 2 n. -/
structure Sectors (P : Stack O p μ 2 N) (B : Op E) : Prop where
  generator : Contact S B (flux N 2) (length N) (output P.modes) (input P.modes)
  bare : ∀ n (hn : n ≤ N), 1 ≤ n → Bare (P.band n hn) B
  polar : ∀ n (hn : n ≤ N), 1 ≤ n → ∃ M,
    Angular (P.band n hn) M ∧ B * M = M * B ∧
      ∀ j ≤ flux N 2, minus M (input P.modes j) = (j:ℝ) • input P.modes j
  number : ∀ n (hn : n < N), Particle (P.band (n+1) hn).space (P.band n hn.le).space
    B (flux N 2) (input P.modes)

variable {P : Stack O p μ 2 N}

theorem cap_le (hn : n ≤ N) : flux n 2 ≤ flux N 2 := by unfold flux; omega

theorem contractions (P : Stack O p μ 2 N) (hn : n ≤ N) (hp : 1 ≤ n) :
    Tests (P.band n hn) (input P.modes) := by
  cases n with
  | zero => omega
  | succ n =>
    exact testing (D := P.band n (Nat.le_of_succ_le hn))
      (P.lower n hn) (cap_le hn)

namespace Sectors
variable (D : Sectors P B)
include D

theorem full (hn : n ≤ N) (hp : 1 ≤ n) :
    ∃ x, Components (P.band n hn) B (length N) x ∧ Chain S (matrix P.modes) x := by
  obtain ⟨x,hx⟩ := (D.bare n hn hp).components (cap_le hn) (length N)
  obtain ⟨M,hM,_⟩ := D.polar n hn hp
  exact ⟨x,hx,hx.chain hM (contractions P hn hp) (cap_le hn) D.generator.free⟩

theorem stability (hn : n ≤ N) (hp : 1 ≤ n)
    (hl : 1 ≤ L) (gap : Gap B (flux N 2) (length N) (input P.modes) L) :
    ∃ M, Angular (P.band n hn) M ∧
      Stability B M (flux N 2) (length N) (input P.modes) L ∧
      ∃ W, Particle (P.band n hn).space W B (flux N 2) (input P.modes) := by
  obtain ⟨M,hM,hm,he⟩ := D.polar n hn hp
  have ht := hp.trans hn
  refine ⟨M,hM,⟨by unfold flux; omega,magnetic ht,(length_pos ht).le,hl,gap,
    ⟨P.modes.unit,he⟩,hm⟩,?_⟩
  cases n with
  | zero => omega
  | succ n => exact ⟨_,D.number n hn⟩

end Sectors
end Laughlin.Split
