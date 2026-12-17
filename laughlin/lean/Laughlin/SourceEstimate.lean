import Laughlin.Sources

/-! # Approximating the source of the next angular coefficient -/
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

def source (G : ℕ → Op E) (i : ℕ) (V : ℕ → Op E) :=
  ∑ j ∈ range (i+1), G (i+1-j) * V j

theorem tame_sum {T : ℕ → Op E} (s : Finset ℕ)
    (h : ∀ j ∈ s, Tame O p a (T j)) : Tame O p (s.card*a) (∑ j ∈ s, T j) := by
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,Nat.cast_zero,zero_mul,sum_empty]; exact Tame.zero O p
  | @insert j s hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (h _ (mem_insert_self ..)).add (ih fun l hl ↦ h l (mem_insert_of_mem hl))

def sourceFee (M a : ℝ) (i : ℕ) := (↑(i+1:ℕ):ℝ)*(2*M*a)

theorem source_tame {V : ℕ → Op E} (hm : ∀ d, 1 ≤ d → d ≤ i+1 → Tame O p M (G d))
    (h : ∀ j ≤ i, Tame O p a (V j)) :
    Tame O p (sourceFee M a i) (source G i V) := by
  unfold sourceFee
  rw [← card_range (i+1)]
  apply tame_sum
  intro j hj
  rw [mem_range] at hj
  exact (hm _ (by omega) (by omega)).mul (h _ (by omega))

theorem Chain.error (h : Chain S G x) {V : ℕ → Op E}
    (hM : 0 ≤ M) (hm : ∀ d, 1 ≤ d → d ≤ i+1 → ‖G d‖ ≤ M)
    (he : ∀ j ≤ i, ‖V j (x 0) - x j‖ ≤ ε) :
    ‖source G i V (x 0) - S.generator (x (i+1))‖ ≤ (↑(i+1:ℕ):ℝ) * M * ε := by
  rw [source,ContinuousLinearMap.sum_apply,h.law,← sum_sub_distrib,mul_assoc]
  apply (norm_sum_le ..).trans
  rw [← card_range (i+1),← nsmul_eq_mul,← sum_const,card_range]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  rw [ContinuousLinearMap.mul_apply,← map_sub]
  exact ((G _).le_opNorm _).trans
    (mul_le_mul (hm _ (by omega) (by omega)) (he _ (by omega)) (norm_nonneg _) hM)

end Laughlin.Split
