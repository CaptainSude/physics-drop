import Laughlin.PolarRemoval

/-! # Comparing successive droplets at fixed ambient field -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {x N : ℝ}

theorem location (hn : 1 ≤ n) (hj : 3*n+m ≤ q) (hN : (q:ℝ) ≤ 4*N) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      (q:ℝ)*x = (3*n+m:ℕ) ∧ √n/4 + √n/4 ≤ √N*√x := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  let x := (↑(3*n+m:ℕ):ℝ)/q
  have hp : 0 ≤ x := by unfold x; positivity
  have hx : (q:ℝ)*x = ↑(3*n+m:ℕ) := mul_div_cancel₀ _ hq.ne'
  have hu : 0 < N := by linarith
  refine ⟨x,⟨hp,(div_le_one hq).mpr (by exact_mod_cast hj)⟩,hx,?_⟩
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
    sq_sqrt hu.le,sq_sqrt hp]
  nlinarith only [mul_le_mul_of_nonneg_right hN hp,hx,
    show (n:ℝ) ≤ ↑(3*n+m:ℕ) by exact_mod_cast (show n ≤ 3*n+m by omega),
    sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

theorem price [IsProbabilityMeasure μ] (M : Moments μ q) (hm : m ≤ 3) (hj : 3*n+m ≤ q)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (h : (q:ℝ)*x = (3*n+m:ℕ))
    (D : Band U μ q m (n+1)) (L : Band U μ q m n) :
    1 ≤ (16*((n:ℝ)+1)^6)*(√(bin q x (3*n+m)) * amplitude D L)^2 := by
  have hc : 4*((↑(3*n+m:ℕ):ℝ)+1) ≤ 16*((n:ℝ)+1) := by
    push_cast
    linarith only [show (m:ℝ) ≤ 3 by exact_mod_cast hm, Nat.cast_nonneg (α := ℝ) n]
  have ha := (bin_lower hx hj h).trans (mul_le_mul_of_nonneg_right hc (bin_nn hx _ _))
  have hb := amplitude_lower M hj D L
  rw [mul_pow,sq_sqrt (bin_nn hx _ _)]
  apply (one_le_mul_of_one_le_of_one_le ha hb).trans_eq
  ring

def charge (C g : ℝ) (n : ℕ) := (16*((n:ℝ)+1)^6) * stepCost C g (√n/4)

variable {I X Y : Type*} {C r g : ℝ} {O : Orbitals U I X C} {a : X}
  [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure μ]
  {B : Op E} {D : Band U μ q m (n+1)} {L : Band U μ q m n}

theorem Modes.step (A : Modes O a N q) (sym : ∀ x y, O.d x y = O.d y x)
    (T : Interaction O ν) (hg : 0 < g) (gap : S.band g)
    (M : Moments μ q) (hm : m ≤ 3) (hN : (q:ℝ) ≤ 4*N) (hn : 1 ≤ n)
    (hj : 3*n+m ≤ q) (hr : r ≤ √n/4)
    (hp : Invariant D (A.b (3*n+m) 1 * A.c (3*n+m) 1))
    (hc : Action D L (A.c (3*n+m) 1) (3*n+m))
    (hb : Blend O (near O a r) B) (hs : Herm B) :
    |⟪D.w,B D.w⟫ - ⟪L.w,B L.w⟫| ≤ charge C g n := by
  obtain ⟨x,hx,he,hl⟩ := location hn hj hN
  have hv := A.removal sym hx ((add_le_add_left hr _).trans hl) hj hp hc
  have hd := hv.compare T (by positivity) hg gap (D.ground (by simpa [flux] using hj))
    D.norm L.norm hb hs
  rw [abs_sub_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 16*((n:ℝ)+1)^6))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (price M hm hj hx he D L)

end Laughlin.Rim
