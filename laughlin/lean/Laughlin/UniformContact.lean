import Laughlin.LinkGap
import Laughlin.CutGaps
import Laughlin.PinnedSpectrum

/-!
# A uniform gap for arbitrary collisions at filling 1/3

The unit sphere is given directly by normalized spinors modulo phase.
The penalty is defined by the projection onto sections divisible by the
prescribed factors, including repetitions. The second bound uses only
ordinary coherent occupations and loses a power of the separation.
-/
noncomputable section
namespace Laughlin
open Occupied Occupied.Globe Transport.Orbital MeasureTheory Filter
open scoped Topology

theorem Occupied.Globe.at_pole (x : Point) : Globe.chart pole x = x := by
  have he : (frame pole).f x.val = x.val := by
    funext b
    cases b
    · rw [frame_first]
      simp [pole,Transport.Orbital.inner,Turn.left,Turn.pair]
    rw [frame_last]
    simp [pole,Occupied.cross,Turn.left,Turn.pair]
  rw [Globe.chart,act,he,pt_of_point]

namespace Statistics

theorem contact (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ A : Fin m → Point,
      Cut.Bounds N Globe.chord A (fun i ↦ (A i).val) C := by
  obtain ⟨Θ,mΘ,ν,hν,R,_⟩ := Globe.realize
  have he (x : Point) : Transport.Orbital.ray (round.axes R) pole x = x.val :=
    (in_chart pole x).symm.trans (congrArg Subtype.val (at_pole x))
  obtain ⟨C,hC,ht⟩ := Cut.gaps pole (round.regular R) Source.bulk m
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with N hn
  intro A
  have hp : Cut.rays (round.axes R) pole A = (fun i ↦ (A i).val) := funext fun i ↦ he (A i)
  exact hp ▸ hn A

end Statistics
end Laughlin
