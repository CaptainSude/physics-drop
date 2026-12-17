import Laughlin.ColumnAccuracy

/-!
# One local observable for two particle numbers

The recursion chooses its bounds before any dimensions or Hilbert
spaces are specified. Its output is a single operator acting on both
initial states, also when one of the nullspaces is degenerate.
-/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}
variable {k i j l : ℕ} {u D M ε : ℝ} {G : ℕ → Op E} {x y : ℕ → E}

def incurred (C M a : ℝ) (i k : ℕ) := fee (speed C) (sourceFee M a i) k

inductive Budget (C g M : ℝ) : ℕ → ℝ → ℝ → Prop
  | start (ε : ℝ) : 0 < ε → Budget C g M 0 ε 1
  | next {i k : ℕ} {δ ε a : ℝ} : Budget C g M i δ a → δ ≤ ε →
    target (speed C) g M i k δ ≤ ε →
    Budget C g M (i+1) ε (max a (incurred C M a i k))

theorem design (hC : 1 ≤ C) (hg : 0 < g) (hm : 0 ≤ M) (i : ℕ) (he : 0 < ε) :
    ∃ a, 1 ≤ a ∧ Budget C g M i ε a := by
  induction i generalizing ε with
  | zero => exact ⟨1,le_rfl,.start _ he⟩
  | succ i ih =>
    obtain ⟨k,δ,hδ,h₁,h₂⟩ := parameters (v := speed C) (envelope hC).velocity hg hm i he
    obtain ⟨a,ha,hi⟩ := ih hδ
    exact ⟨_,ha.trans (le_max_left _ _),.next hi h₁ h₂⟩

theorem Budget.apply (h : Budget C g M k ε a) (hg : 0 < g) (gap : S.band g)
    (hM : 0 ≤ M) (hm : ∀ d, 1 ≤ d → d ≤ k → Tame O p M (G d))
    (hx : Chain S G x) (hy : Chain S G y) :
    ∀ i ≤ k, ∃ A, Tame O p a A ∧ ‖A (x 0) - x i‖ ≤ ε ∧ ‖A (y 0) - y i‖ ≤ ε := by
  induction h with
  | start ε he =>
    rintro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact ⟨1,Tame.unit O p,by simpa using he.le,by simpa using he.le⟩
  | @next j k δ ε a _ h₁ h₂ ih =>
    have hv : 0 < speed C := (envelope O.large).velocity
    have hi := ih (fun d h₃ h₄ ↦ hm d h₃ (Nat.le_succ_of_le h₄))
    intro i hu
    by_cases hj : i ≤ j
    · obtain ⟨A,hA,hx',hy'⟩ := hi i hj
      exact ⟨A,hA.enlarge (le_max_left _ _),hx'.trans h₁,hy'.trans h₁⟩
    rw [show i = j+1 by omega]
    choose! V hv' hvx hvy using hi
    have hG := fun d hd hj ↦ (hm d hd hj).norm
    refine ⟨series U hv (source G j V) k,?_,(hx.next hv hg gap hM hG hvx k).trans h₂,
      (hy.next hv hg gap hM hG hvy k).trans h₂⟩
    exact ((source_tame hm hv').series k).enlarge (le_max_right ..)

end Laughlin.Split
