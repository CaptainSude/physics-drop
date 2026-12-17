import Laughlin.EdgeSeries
import Laughlin.FieldMoment
import Laughlin.StackSquare

/-! # The outer orbital reaches the classical edge -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Rim Split Chart
variable {μ : Measure ℂ} {n m q j k N : ℕ} {η : ℝ} {p : X}
  {L : Reach O} (D : FieldEquation O ν) (P : Stack O p μ 0 N)
  (sym : ∀ x y, O.d x y = O.d y x) (hg : 0 < g) (gap : S.band g)
  (hn : 1 ≤ n) (hk : n ≤ N) (hs : 0 < η) (hr : r + η*√n ≤ √n)

theorem edge (hn : 1 ≤ n) (hj : 3*n+0 ≤ flux N 0) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, (flux N 0:ℝ)*x = ↑(3*n+0:ℕ) ∧ √n ≤ √N*√x := by
  obtain ⟨x,hx,he,_⟩ := location (N := (N:ℝ)) hn hj
    (by exact_mod_cast (show flux N 0 ≤ 4*N by unfold flux; omega))
  refine ⟨x,hx,he,?_⟩
  rw [← sq_le_sq₀ (by positivity) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),
    mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),sq_sqrt hx.1]
  have hq : (flux N 0:ℝ) ≤ 3*N :=
    by exact_mod_cast (show flux N 0 ≤ 3*N by unfold flux; omega)
  push_cast at he
  linarith only [mul_le_mul_of_nonneg_right hq hx.1,he]

def depth (C g η : ℝ) := Rim.exponent C g * (4*η)
def loss (C g : ℝ) := 16*2^6*Rim.pref C g

theorem depth_pos (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η) : 0 < depth C g η :=
  mul_pos (Rim.positive hc hg) (by positivity)

theorem loss_pos (hc : 1 ≤ C) (hg : 0 < g) : 0 < loss C g :=
  mul_pos (by norm_num) (Rim.pref_pos hc hg)

theorem one_step (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η) (hn : 1 ≤ n) :
    (16*((n:ℝ)+1)^6)*stepCost C g (η*√n) ≤
      loss C g * (exp (-depth C g η * √n) * (n:ℝ)^6) := by
  have hp := Rim.decay hc hg (4*η*√n) (by positivity)
  rw [show 4*η*√n/4 = η*√n by ring,
    show -Rim.exponent C g * (4*η*√n) = -depth C g η * √n by unfold depth; ring] at hp
  have hh := Rim.pref_pos hc hg
  have he : (n:ℝ)+1 ≤ 2*n := by linarith only [show 1 ≤ (n:ℝ) by exact_mod_cast hn]
  apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans
  apply le_trans _ (le_of_eq (show 16*(2*(n:ℝ))^6 * (Rim.pref C g *
    exp (-depth C g η * √n)) = _ by unfold loss; ring))
  gcongr

end Laughlin.Bulk

