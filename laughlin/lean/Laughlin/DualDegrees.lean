import Laughlin.DualField

/-! # Particle number and angular momentum at double contact -/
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

theorem particles (n q : ℕ) :
    Split.Particle (sector _ (n+1)) (sector _ n) (interaction q) q (ann q) := by
  refine ⟨interaction_project,fun j hj x ↦ ?_⟩
  let i : Fin (q+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  rw [show ann q j = _ from remove i]
  exact erase_project i x

theorem loss (a : ℝ) (hl : l ≤ q) :
    minus (generator _ a) (ann q l) = (l:ℝ) • ann q l := by
  let i : Fin (q+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  rw [show ann q l = _ from remove i]
  apply ContinuousLinearMap.ext
  intro x
  change weight _ a (erase i x) - erase i (weight _ a x) = _
  rw [erase_weight,add_sub_cancel_left]
  rfl

theorem unmarked (w : Space (q+1)) : w ∈ kernelAt q 0 ↔ w ∈ Z q := by
  simp [in_kernel]

theorem bare (A : Center U σ 2) (he : D.space = sector _ n)
    (hv : D.eval = evaluation _ n) (hn : flux n 2 ≤ q) :
    Split.Bare D (interaction q) := by
  constructor
  · rw [he,hv]
    exact A.model.complete hn
  rw [he,hv]
  intro w hw
  rw [vanishes,← unmarked]
  exact A.model.space (Nat.zero_le q) hw

theorem angles (A : Center U σ 2) (he : D.space = sector _ n)
    (hv : D.eval = evaluation _ n) :
    Split.Angular D (generator _ (Rim.level 2 n)) := by
  refine ⟨self _,?_,?_,?_,?_⟩
  · rw [he]
    exact fun _ h ↦ gen_mem _ h
  · rw [he,hv]
    exact fun _ h ↦ spectral h
  · rw [he,hv]
    exact fun _ h _ h' ↦ eigen _ (A.model.pure h h')
  rw [he,hv]
  intro u hu j hj
  rw [S.ground,A.base]
  exact A.model.angular hu hj 2

end Laughlin.Occupied.Polar
