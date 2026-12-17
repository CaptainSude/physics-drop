import Laughlin.RotorPole
import Laughlin.Covariance

/-! # Constructing the two coherent field derivatives -/
noncomputable section
namespace Laughlin.Transport.Column
open MeasureTheory Sphere Real Filter
open scoped ComplexConjugate Topology RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {u t : ℝ} {a x : X} {Q : Rotor t} {P : Apparatus E α β I μ d A n K}

theorem Frame.lift (F : Frame P B x) (Q : Rotor t) (hB : Full B) (a : X) :
    Nonempty (Lift P (fun u ↦ Q.back hB a u x) t (Q.speed B a x)) := by
  obtain ⟨z,v,hz,hd,hv,hu⟩ := motion Q hB a x
  obtain ⟨p,hp,he⟩ := phase v
  obtain ⟨j,hj,hb⟩ := F.oneB p hp
  obtain ⟨k,hk,hc⟩ := F.oneC p hp
  let q := Chart.flux n m
  have hq : 0 < q := by
    have hn := P.large
    unfold q Chart.flux; omega
  have hh : v = Q.speed B a x • p := he.trans (by rw [hv])
  exact ⟨{
    b := fun u ↦ value q F.b (z u)
    c := fun u ↦ value q F.c (z u)
    j := j
    k := k
    position := hu.mono fun u hu ↦ F.pin _ _ hu
    initialB := by rw [hz,origin,F.zeroB,Q.start]
    initialC := by rw [hz,origin,F.zeroC,Q.start]
    locB := hj.trans (Q.start hB a x).symm
    locC := hk.trans (Q.start hB a x).symm
    speed := hv ▸ norm_nonneg v
    raise := (derivative F.b hq hd hz).congr_deriv (by rw [hh,map_smul,hb,smul_smul])
    lower := (derivative F.c hq hd hz).congr_deriv (by rw [hh,map_smul,hc,smul_smul]) }⟩

end Laughlin.Transport.Column
