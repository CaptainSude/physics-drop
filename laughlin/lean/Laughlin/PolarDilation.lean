import Laughlin.PolarWeight
import Laughlin.PolarReading
import Laughlin.PolarSlice

/-! # Recovering total angular degree directly from dilations -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}

theorem chart_dilate (t : ℂ) (w : Space (q+1)) (z : Config n) :
    Cut.chart _ n (dilate _ t w) z = Cut.chart _ n w (t • z) := by
  induction n generalizing w with
  | zero =>
    change (dilate _ t w) ∅ = w ∅
    simp [dilate,mult_at,total]
  | succ n ih =>
    obtain ⟨u,v,rfl⟩ : ∃ u v, z = Fin.cons u v := ⟨z 0,Fin.tail z,(Fin.cons_self_tail z).symm⟩
    have he : t • (Fin.cons u v : Config (n+1)) = Fin.cons (t*u) (t • v) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he,expansion,expansion]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [erase_dilate,Cut.chart_scale,ih,mul_pow]
    ring

theorem eval_dilate (t : ℂ) (w : Space (q+1)) (z : Config n) :
    evaluation _ n (dilate _ t w) z = evaluation _ n w (t • z) := by
  rw [evaluated,evaluated,chart_dilate]

def Fixed (j : ℕ) (x : Space n) := ∀ I, total I ≠ j → x I = 0

theorem fixed_pure (h : Fixed r w) (n : ℕ) : Split.Pure r (evaluation _ n w) := by
  intro t z
  have he : dilate _ t w = t^r • w := by
    apply PiLp.ext
    intro I
    by_cases hi : total I = r
    · simp [dilate,mult_at,hi]
    simp [dilate,mult_at,h _ hi]
  rw [← eval_dilate,he,evaluated_scale]

end Laughlin.Occupied.Polar
