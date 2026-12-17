import Laughlin.MixedRing

/-! # Locality of the source obtained from the two evaluation equations -/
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

def output (L : Modes O p N q) (i : ℕ) := L.b i 1
def input (L : Modes O p N q) (i : ℕ) := L.c i 1

def entry (q : ℕ) (t : ℝ) (c : ℕ → Op E) (i j : ℕ) :=
  mult q t i j • c (i+2*j)

def link (q : ℕ) (t : ℝ) (b c : ℕ → Op E) (i j : ℕ) := -(b i * entry q t c i j)

def driver (q : ℕ) (t : ℝ) (b c : ℕ → Op E) (j : ℕ) :=
  link q t b c 0 j + link q t b c 1 j

def matrix (L : Modes O p N (flux N 2)) :=
  driver (flux N 2) (length N) (output L) (input L)

def ceiling (k : ℕ) := ringCost (2*k+1) + ringCost (2*k+1)
theorem ceiling_nn (k) : 0 ≤ ceiling k :=
  (add_pos (ringCost_pos _) (ringCost_pos _)).le

theorem driver_tame (L : Modes O p N (flux N 2)) (T : Interaction O ν)
    (hn : 16*(2*k+2) ≤ n) (hN : n ≤ N) (hj : j ≤ k) :
    Tame O (near O p (√n/4)) (ceiling k) (matrix L j) := by
  have he i (hi : i ≤ 1) : Tame O (near O p (√n/4)) (ringCost (2*k+1))
      (link (flux N 2) (length N) (output L) (input L) i j) := by
    have hk : 1 ≤ N := by omega
    have ht := length_pos hk
    have hu := mult_one hi (by unfold flux; omega : 1 ≤ flux N 2) ht.le (magnetic hk) j
    rw [link,entry,mul_smul_comm,← neg_smul]
    apply ((channel L T (k := 2*k+1) hn hN (i := i) (j := i+2*j)
      (by omega) (by omega)).scale _).enlarge
    rw [abs_neg,abs_of_nonneg (mult_nn ht.le ..)]
    exact mul_le_of_le_one_left (ringCost_pos _).le hu
  exact (he _ (by decide : 0 ≤ 1)).add (he _ le_rfl)

open Filter
theorem uniform (hC : 1 ≤ C) (hg : 0 < g) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 16*(2*k+2) ≤ n ∧ ∃ δ a,
      Budget C g (ceiling k) k δ a ∧ δ + √(remainder C g n * (2*a*a)) + δ ≤ ε := by
  obtain ⟨δ,a,h,h'⟩ := agree_eventually hC hg (ceiling_nn k) k he
  filter_upwards [eventually_ge_atTop (16*(2*k+2)),h'] with n hn hv
  exact ⟨hn,δ,a,h,hv⟩

end Laughlin.Split
