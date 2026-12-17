import Laughlin.CutProjection

/-! # The trace formula for the two kinds of pin penalty -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Polynomial Axis
variable {S : ℝ} {p : ℂ[X]} {r : Pair} {A : Fin m → X}
variable {P : Columns (q+1)} {B o}

theorem projection_formula (hq : 0 < q) (hm : 2*m ≤ q) (hd : Different d A)
    (ha : Adapted (rays B o A) P) (v : OneBody (q+1)) :
    (evaluation B o hq hd).projection v =
      ∑ j ∈ tail (kept q m), ‖probeAt v (P.U j)‖^2 := by
  let K := LinearMap.ker (readAt B o q A)
  let w := K.starProjection v
  change ‖v - w‖^2 = _
  rw [← probe_norm P]
  symm
  refine Eq.trans (b := ∑ j ∈ tail (kept q m), ‖probeAt (v-w) (P.U j)‖^2)
    (sum_congr rfl ?_) (sum_subset (subset_univ _) ?_)
  · intro i hi
    have he := kernel_discard hq hm hd ha (K.starProjection_apply_mem v) i hi
    rw [← inner_probe] at he
    rw [← inner_probe,← inner_probe,inner_sub_right,he,sub_zero]
  intro i _ hi
  have hi' : i ∈ initial (kept q m) := by
    by_contra h
    exact hi (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi'
  have hx : flip (P.U (Fin.castLE (kept q m) j)) ∈ K := by
    apply LinearMap.mem_ker.mpr
    funext l
    rw [reading,at_label (ha j),Pi.zero_apply]
  have hy : v - w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
  erw [← inner_probe,hy _ hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]

def reduced (v : Space n) (I : Occupation n) : OneBody n := one fun j ↦ erase j v I

theorem row_probe (v : Space n) (u : Fin n → ℂ) (I) :
    probeAt (reduced v I) u = lower u v I := by
  rw [lower_apply,sum_apply]
  exact sum_congr rfl fun _ _ ↦ rfl

end Laughlin.Occupied.Cut
