import Laughlin.EvenOdd

/-! # Locality of an operator between two distinct angular orbitals -/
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


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {A : Op E} {a b g r : ℝ} {k : ℕ}
variable {i l : ℕ} {t s : ℝ}

def ringCost (k : ℕ) := 4*((k:ℝ)+1)

theorem ringCost_pos (k) : 0 < ringCost k := by unfold ringCost; positivity

theorem same_budget (hj : j ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hq : j ≤ q) (he : (q:ℝ)*x = j) :
    1 ≤ √(ringCost k) * √(bin q x j) := by
  rw [← sqrt_mul (ringCost_pos _).le,one_le_sqrt]
  exact (bin_lower hx hq he).trans (mul_le_mul_of_nonneg_right
    (by unfold ringCost; gcongr) (bin_nn hx _ _))

omit [FiniteDimensional ℝ E] in
theorem two_scale (a b : ℝ) (A B : Op E) :
    (a*b) • (A*B) = (a • A)*(b • B) := by
  ext x
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,map_smul,smul_smul,mul_comm a b]

theorem channel (L : Modes O p N (flux N 2)) (T : Interaction O ν)
    (hn : 16*(k+1) ≤ n) (hN : n ≤ N) (hi : i ≤ k) (hj : j ≤ k) :
    Tame O (near O p (√n/4)) (ringCost k) (L.b i 1 * L.c j 1) := by
  obtain ⟨hi',x,hx,he,hr⟩ := inside (by omega : 16*(i+1) ≤ n) hN 2
  obtain ⟨hj',y,hy,hf,hs⟩ := inside (by omega : 16*(j+1) ≤ n) hN 2
  let b := √(bin (flux N 2) x i) * √(bin (flux N 2) y j)
  have hb : 1 ≤ ringCost k*b := by
    apply (one_le_mul_of_one_le_of_one_le (same_budget hi hx hi' he)
      (same_budget hj hy hj' hf)).trans_eq
    rw [mul_mul_mul_comm,← sq,sq_sqrt (ringCost_pos _).le]
  have hp : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hb) (ringCost_pos _).le
  have hh : Blend O (near O p (√n/4)) (b • (L.b i 1 * L.c j 1)) := by
    obtain ⟨G,hG,ge⟩ := L.up.inside hx hi' hr
    obtain ⟨H,hH,ht⟩ := L.down.inside hy hj' hs
    unfold b
    rw [two_scale,hG,hH,average_right]
    apply Blend.mean
    intro l _
    rw [average_left]
    apply Blend.mean
    intro z _
    obtain ⟨u,r₁,h₁⟩ := ge l
    obtain ⟨v,r₂,h₂⟩ := ht z
    rw [r₁,r₂]
    exact .single (.two h₁ h₂)
  have hi := (Tame.blend T hh).scale b⁻¹
  rw [inv_smul_smul₀ hp.ne',mul_one,abs_of_pos (inv_pos.mpr hp)] at hi
  exact hi.enlarge (by rw [← one_div,div_le_iff₀ hp]; exact hb)

end Laughlin.Split
