import Laughlin.SummingRims

/-! # A sequence of droplets in one Fock space -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {I X Y : Type*} {C r g : ℝ} {O : Orbitals U I X C} {a : X}
  [MeasurableSpace Y] {ν : Measure Y} {N : ℕ}

/-- All sectors are at the single flux 3(N-1)+m. The last two fields
express invariance of angular momentum under an orbital occupation
and the usual formula for a contraction in exterior space. -/
structure Stack (O : Orbitals U I X C) (a : X) (μ : Measure ℂ) (m N : ℕ) where
  moments : Moments μ (flux N m)
  modes : Modes O a N (flux N m)
  band : ∀ n, n ≤ N → Band U μ (flux N m) m n
  preserve : ∀ n (hn : n ≤ N), ∀ j ≤ flux N m,
    Invariant (band n hn) (modes.b j 1 * modes.c j 1)
  lower : ∀ n (hn : n < N), ∀ j ≤ flux N m,
    Action (band (n+1) hn) (band n hn.le) (modes.c j 1) j

namespace Stack
variable (L : Stack O a μ m N)

def mean (B : Op E) (n : ℕ) :=
  if h : n ≤ N then ⟪(L.band n h).w,B (L.band n h).w⟫ else 0

theorem mean_eq (B : Op E) (hn : n ≤ N) :
    L.mean B n = ⟪(L.band n hn).w,B (L.band n hn).w⟫ := dif_pos hn

theorem bound (B : Op E) (hc : ‖B‖ ≤ 1) (hn : n ≤ N) : |L.mean B n| ≤ 1 := by
  rw [L.mean_eq B hn]
  apply (Flow.matrix_bound ..).trans
  rw [(L.band _ hn).norm,mul_one,mul_one]; exact hc

theorem compare [IsProbabilityMeasure μ] (sym : ∀ x y, O.d x y = O.d y x) (T : Interaction O ν)
    (hg : 0 < g) (gap : S.band g) (hm : m ≤ 3) (hn : 1 ≤ n) (hk : n ≤ N)
    {B : Op E} (hr : r ≤ √n/4) (hb : Blend O (near O a r) B) (hs : Herm B) :
    |L.mean B N - L.mean B n| ≤ remainder C g n := by
  apply telescope O.large hg _ hn hk
  intro i hi hj
  have he : 3*i+m ≤ flux N m := by unfold flux; omega
  have hf : (flux N m:ℝ) ≤ 4*N := by
    exact_mod_cast (show flux N m ≤ 4*N by unfold flux; omega)
  have hri : r ≤ √i/4 := hr.trans (div_le_div_of_nonneg_right
    (sqrt_le_sqrt (Nat.cast_le.mpr hi)) (by norm_num))
  rw [L.mean_eq _ hj,L.mean_eq _ hj.le]
  exact L.modes.step sym T hg gap L.moments hm hf (hn.trans hi) he hri
    (L.preserve _ hj _ he) (L.lower _ hj _ he) hb hs

end Stack
end Laughlin.Rim
