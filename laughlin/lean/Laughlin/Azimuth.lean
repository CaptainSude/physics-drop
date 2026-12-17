import Laughlin.GreatCircle

/-!
# A finite packing of azimuths

Only positivity of the angular spacing, uniformly in particle number,
will be needed. The packing size depends on the number of pins.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Tracer Finset

structure Compass (m : ℕ) where
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1
  p : Fin (8*m+1) → ℂ
  norm : ∀ i, ‖p i‖ = 1
  apart : ∀ i j, i ≠ j → 2*ε ≤ ‖p i - p j‖

theorem phase_injective (n : ℕ) : Function.Injective (fun i : Fin (n+1) ↦ root n ^ i.val) := by
  have he (i j : Fin (n+1)) (h : i.val < j.val) (he : root n ^ i.val = root n ^ j.val) :
      False := by
    have hn : root n ^ i.val ≠ 0 := norm_pos_iff.mp (by rw [norm_pow,root_norm,one_pow]; norm_num)
    apply root_period (N := n) (k := j.val-i.val) (by omega) (by omega)
    apply mul_left_cancel₀ hn
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one,he]
  intro i j hij
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (he i j h hij).elim
  · exact Fin.ext h
  · exact (he j i h hij.symm).elim

theorem compass_exists (m : ℕ) : Nonempty (Compass m) := by
  let I := Fin (8*m+1)
  let f (i : I) := root (8*m)^i.val
  let g (ij : I × I) := if ij.1 = ij.2 then (2:ℝ) else ‖f ij.1 - f ij.2‖
  have hp (ij : I × I) : 0 < g ij := by
    unfold g
    split_ifs with h
    · norm_num
    exact norm_pos_iff.mpr (sub_ne_zero.mpr ((phase_injective _).ne h))
  obtain ⟨a,_,ha⟩ := exists_min_image univ g univ_nonempty
  refine ⟨min 1 (g a/2),lt_min zero_lt_one (by have := hp a; positivity),min_le_left _ _,f,?_,?_⟩
  · intro i
    rw [show f i = _ from rfl,norm_pow,root_norm,one_pow]
  intro i j h
  have he := ha (i,j) (mem_univ _)
  simp only [g,h,if_false] at he
  have ht : g a ≤ ‖f i-f j‖ := he
  linarith only [ht,min_le_right (1:ℝ) (g a/2)]

def compass (m) : Compass m := Classical.choice (compass_exists m)

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def direction (B : Axes μ d R) (a x : X) := B.v a x / (d a x:ℂ)

theorem dir_norm (B : Axes μ d R) {a x : X} (hx : 0 < d a x) : ‖direction B a x‖ = 1 := by
  rw [direction,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,B.norm,div_self hx.ne']

theorem dir_cancel (B : Axes μ d R) {a x : X} (hx : 0 < d a x) :
    (d a x:ℂ)*direction B a x = B.v a x := by
  rw [direction,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem dir_phase (B : Axes μ d R) (a x : X) (hx : d a x < 1) (t : Θ) :
    direction B a (B.rot a t x) = R.p t*direction B a x := by
  rw [direction,direction,B.dist,B.phase _ _ _ hx,mul_div_assoc]

end Laughlin.Sphere
