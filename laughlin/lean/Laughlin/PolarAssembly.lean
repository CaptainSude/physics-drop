import Laughlin.PolarModes

/-! # One polar stack at a fixed common flux -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {s : ℝ} {c z : ℂ}
variable {α : Type} [Fintype α] [Zero α]
  {H : Space (q+1) → ℝ} {F : Submodule ℝ (Space (q+1))}
  {S : Resolution α H F} {U : Flow S} {σ : Measure ℂ}
  {K : ℝ} {N : ℕ} {O : Orbitals U (Label X) X K}
variable [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
  {A : Center U σ m} {G : Fields O B o N} {L : Rim.Stack O o σ m N}

structure Built (L : Rim.Stack O o σ m N) : Prop where
  space : ∀ n h, (L.band n h).space = sector _ n
  eval : ∀ n h, (L.band n h).eval = evaluation q n
  b : L.modes.b = letter q true
  c : L.modes.c = letter q false

theorem assemble_stack (A : Center U σ m) (G : Fields O B o N) (he : q = flux N m) :
    ∃ L : Rim.Stack O o σ m N, Built L := by
  subst q
  have hf (n) (hn : n ≤ N) : flux n m ≤ flux N m := by unfold flux; omega
  refine ⟨{
    moments := A.moment
    modes := G.modes A.field
    band := fun _ hn ↦ A.band (hf _ hn)
    preserve := fun n hn j hj ↦ ?_
    lower := fun n hn j hj ↦ ?_
  },⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩⟩
  · let i := (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (flux N m+1))
    change Rim.Invariant _ (letter _ true j 1 * letter _ false j 1)
    rw [up i,down i]
    exact A.preserve _ _
  let i := (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (flux N m+1))
  change Rim.Action _ _ (letter _ false j 1) j
  rw [down i]
  exact A.action _ _ _

omit [MeasurableSpace X] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] in
theorem Built.top (D : Built L) (A : Center U σ m) (hw : w ∈ sector _ N)
    (hn : ‖w‖ = 1) {a : ℝ} (ha : 0 < a)
    (h : evaluation q N (a • w) = Rim.polarWave m) :
    (L.band N le_rfl).w = w := by
  let P := L.band N le_rfl
  have hp : P.w ∈ sector _ N := D.space _ _ ▸ P.mem
  have hs : evaluation q N (P.R • P.w) = Rim.polarWave m :=
    (congrArg (fun f ↦ f (P.R • P.w)) (D.eval N le_rfl).symm).trans P.section_eq
  have he : P.R • P.w = a • w := A.model.faithful N
    ((sector _ _).smul_mem _ hp) ((sector _ _).smul_mem _ hw) (hs.trans h.symm)
  have hh := congrArg norm he
  rw [norm_smul,norm_smul,P.norm,hn,mul_one,mul_one,Real.norm_of_nonneg P.pos.le,
    Real.norm_of_nonneg ha.le] at hh
  rw [hh] at he
  exact smul_right_injective _ ha.ne' he

end Laughlin.Occupied.Polar
