import Laughlin.SquareRemoval

/-! # Local squared norms agree at fixed flux, also for the double pin -/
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
  [IsProbabilityMeasure μ]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {A : Op E} {a b g r : ℝ} {k : ℕ}

theorem telescoping (hC : 1 ≤ C) (hg : 0 < g) (ha : 0 ≤ a)
    (f : ℕ → ℝ) (hn : 1 ≤ n) (hk : n ≤ k)
    (hs : ∀ i, n ≤ i → i < k → |f (i+1) - f i| ≤ charge C g i * a) :
    |f k - f n| ≤ remainder C g n * a := by
  suffices |f k - f n| + remainder C g k * a ≤ remainder C g n * a from
    (le_add_of_nonneg_right (mul_nonneg (remainder_nn hC hg k) ha)).trans this
  induction hk with
  | refl => simp
  | @step i hi ih =>
    have ht := ih (fun j hj h ↦ hs _ hj (Nat.lt_succ_of_lt h))
    have hr := mul_le_mul_of_nonneg_right (decrement hC hg (hn.trans hi)) ha
    linarith only [ht,hs i hi (Nat.lt_succ_self _),hr,abs_sub_le (f (i+1)) (f i) (f n)]

variable (L : Stack O p μ 2 N)

theorem square_step (sym : ∀ x y, O.d x y = O.d y x) (T : Interaction O ν)
    (hg : 0 < g) (gap : S.band g) (hn : 1 ≤ n) (hk : n < N)
    (hr : r ≤ √n/4) (ha : Tame O (near O p r) a A) :
    |‖A (L.band (n+1) hk).w‖^2 - ‖A (L.band n hk.le).w‖^2| ≤ charge C g n * (2*a*a) := by
  have hb : 3*n+2 ≤ flux N 2 := by unfold flux; omega
  have hf : (flux N 2:ℝ) ≤ 4*N := by
    exact_mod_cast (show flux N 2 ≤ 4*N by unfold flux; omega)
  obtain ⟨x,hx,he,hl⟩ := location (m := 2) hn hb hf
  have hv := L.modes.removal sym hx ((add_le_add_left hr _).trans hl) hb
    (L.preserve _ hk _ hb) (L.lower _ hk _ hb)
  have hd := ha.compare hv T (by positivity) hg gap ((L.band _ hk).ground (by simpa [flux] using hb))
    (L.band _ hk).norm (L.band _ hk.le).norm
  rw [abs_sub_comm,charge,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 16*((n:ℝ)+1)^6))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (price L.moments (by decide : 2 ≤ 3) hb hx he _ _)

theorem squares (sym : ∀ x y, O.d x y = O.d y x) (T : Interaction O ν)
    (hg : 0 < g) (gap : S.band g) (hn : 1 ≤ n) (hk : n ≤ N)
    (hr : r ≤ √n/4) (ha : Tame O (near O p r) a A) :
    |‖A (L.band N le_rfl).w‖^2 - ‖A (L.band n hk).w‖^2| ≤ remainder C g n * (2*a*a) := by
  have he (i) (hi : i ≤ N) : ‖A (L.band i hi).w‖^2 = L.mean (gram A) i := by
    rw [L.mean_eq _ hi,gram_square]
  rw [he N le_rfl,he n hk]
  apply telescoping O.large hg (by linarith only [sq_nonneg a]) _ hn hk
  intro i hi hj
  rw [← he _ hj,← he _ hj.le]
  exact square_step L sym T hg gap (hn.trans hi) hj
    (hr.trans (div_le_div_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr hi)) (by norm_num))) ha

end Laughlin.Split
