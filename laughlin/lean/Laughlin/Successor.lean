import Laughlin.ParityPin

/-! # Coefficient extraction from the exact zero equation -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}

def Tests (D : Band U μ q 2 n) (c : ℕ → Op E) :=
  ∀ v ∈ D.space, ∀ (s t : ℝ),
    (∀ z, D.eval v z = splitWave (s*t:ℝ) z) → ∀ i ≤ 1, pin q t c i s v = 0

theorem testing {L : Band U μ q 2 (n+1)} (h : Contraction L D c)
    (hq : flux (n+1) 2 ≤ q) : Tests L c := by
  intro v hv s t he i hi
  exact h.pin hv s t he hq hi

namespace Components
variable (P : Components D B t x) (h : Tests D c)
include P h

theorem test (s) (hi : i ≤ 1) : pin q t c i s (state n x s) = 0 := by
  have he := h _ (D.space.smul_mem D.R (P.belongs s)) s t (P.section_value s) i hi
  rw [map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left D.pos.ne'

theorem recurrence (hi : i ≤ 1) (k) :
    ∑ j ∈ range (k+1), entry q t c i (k-j) (x j) = 0 := by
  have he := pick_product (q := q) (n := n) (k := k)
    (fun d ↦ (entry q t c i d).toLinearMap) x
    (fun _ hj ↦ P.tail hj) (fun l hl ↦ by dsimp only; rw [entry_past c t (by omega)]; rfl)
  have hz (s : ℝ) : ∑ d ∈ range (q+1), s^d • entry q t c i d
      (∑ j ∈ range (n+1), s^j • x j) = 0 := by
    rw [← pin_apply]; exact P.test h s hi
  simp only [ContinuousLinearMap.coe_coe,pick,hz,smul_zero,sum_const_zero] at he
  exact he.symm

theorem equation (hi : i ≤ 1) (hq : 1 ≤ q) (b : ℕ → Op E) (k) :
    (b i * c i) (x (k+1)) = ∑ j ∈ range (k+1), link q t b c i (k+1-j) (x j) := by
  have he := P.recurrence h hi (k+1)
  rw [sum_range_succ,Nat.sub_self,entry_zero _ _ (hi.trans hq),add_comm,add_eq_zero_iff_eq_neg] at he
  rw [ContinuousLinearMap.mul_apply,he,map_neg,map_sum,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ rfl

theorem drive (hq : 1 ≤ q) (free : hamiltonian S = B + b 0*c 0 + b 1*c 1) (k) :
    S.generator (x (k+1)) = ∑ j ∈ range (k+1), driver q t b c (k+1-j) (x j) := by
  rw [← ham_apply,free,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    P.bare,zero_add,P.equation h (by decide : 0 ≤ 1) hq,P.equation h le_rfl hq,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ rfl

end Components
end Laughlin.Split
