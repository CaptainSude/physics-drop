import Laughlin.PlaneCluster

/-! # Half-turn symmetry near an isolated pole or an empty centre -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

variable {c : ℝ} {G : Fluid m}

def flip (z y : ℂ) := z-(y-z)

def Isolated (A : Fin m → ℂ) (z : ℂ) (r : ℝ) := ∀ l, A l = z ∨ r ≤ dist (A l) z

theorem neg_chart (A : Fin m → ℂ) (z) : marks z (-1) (-chart z A) = A := by
  funext i; simp [marks,place,chart]

theorem jump {F : Probe m} (W : Windows G a b c i)
    (hj : i ≤ j) (hn : level j ≤ n) (hA : Inside b n A) (hz : ‖z‖ ≤ rim b n)
    (hl : Isolated A z (length a j)) (hF : Steps a b (128*c) j F) :
    |F n z 1 (chart z A) - F n z (-1) (-chart z A)| ≤ (zoom c j).e 128 := by
  have he : Fits (rim b n) z (-1) (-chart z A) :=
    ⟨hz,by simp,fun j ↦ by rw [neg_chart]; exact hA j⟩
  rw [← W.slow.slow hj]
  apply hF.compare W.fast hj hn (hA.view hz) hn he
  intro l
  rcases hl l with h|h
  · exact Or.inl (by simp [chart,h])
  exact Or.inr (by simpa only [Pi.neg_apply,norm_neg,chart,← dist_eq_norm,and_self] using h)

namespace Windows
variable (W : Windows G a b c i) (hj : i ≤ j) (hn : level j ≤ n)
  (hA : Inside b n A) (hz : ‖z‖ ≤ rim b n) (hl : Isolated A z (length a j))
include W hj hn hA hz hl

theorem reflect (hw : dist w z ≤ length a j/4) :
    |G.ρ n A w-G.ρ n A (flip z w)| ≤ (zoom c j).e 128 := by
  have he := jump W hj hn hA hz hl (W.near j hj (w-z) (by rwa [← dist_eq_norm]))
  simpa only [Fluid.point,from_chart,neg_chart,direct,show ∀ u, place z (-1) u = z + -u from fun u ↦ by simp [place],← sub_eq_add_neg,flip]
    using he

theorem symmetric (hw : dist w z ≤ length a j/4) :
    |G.conn n A z w-G.conn n A z (flip z w)| ≤ (zoom c j).e 126 := by
  have he := jump W hj hn hA hz hl (W.pair j hj (w-z) (by rwa [← dist_eq_norm]))
  have hu : |G.pair n A z w - G.pair n A z (flip z w)| ≤ (zoom c j).e 128 := by
    simpa only [Fluid.joint,from_chart,neg_chart,direct,show ∀ u, place z (-1) u = z + -u from fun u ↦ by simp [place],
      ← sub_eq_add_neg,flip] using he
  exact conn_bound (by rw [sub_self,abs_zero]; exact ((zoom c j).positive _).le)
    (W.reflect hj hn hA hz hl hw) (G.one ..) (G.one ..) hu

end Windows
end Laughlin.Plane

