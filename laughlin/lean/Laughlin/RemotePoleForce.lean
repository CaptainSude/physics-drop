import Laughlin.PlaneCount

/-! # A distant pole barely changes a factorial density -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

open Metric
variable {H : ℂ → ℂ} {M : ℝ}

namespace Ward.Cloud
variable {T : Cloud P μ} {S : Set ℂ}

def planar (P : Precision) : Reader P :=
  ⟨Separated P,Separated.close,BallData,BallData.point⟩

/-- The centre z can be a zero of ρ. Stations are supplied only where
ρ reaches the density threshold. -/
structure Disc (T : Cloud P μ) (z : ℂ) (R : Reader P := planar P) where
  S : Set ℂ
  meas : MeasurableSet S
  k : ℕ
  h : ℝ
  radius : 0 < h
  depth : P.B^12 ≤ 2^k
  separated : ∀ y ∉ S, Nonempty (R.scan T.a (T.ρ y) (T.χ y))
  clear : ∀ x ∈ closedBall z (reach h k + h), ∀ y ∈ S, 2 ≤ dist x y
  field : ∀ x ∈ closedBall z (reach h k), DifferentiableAt ℂ T.K x
  bound : ∀ x ∈ closedBall z (reach h k), ‖T.K x‖ ≤ P.B
  s : ℝ
  floor : 0 < s
  enough : 1 ≤ P.B*s^2
  /-- A smaller test ball may avoid a fractional singularity. -/
  data : ∀ x ∈ closedBall z (reach h k), ∃ y r, 0 < r ∧ dist y x + r ≤ h ∧
    Nonempty (R.ball T.ρ y r s) ∧
    ∀ u ∈ closedBall y r, s ≤ T.ρ u → Nonempty (Station R T u)

namespace Disc
variable {R : Reader P} (D : Disc T z R)

theorem mesh : Mesh (T.retained D.S) z D.h (P.B^2) (P.e 9) D.k := by
  have hi : closedBall z (reach D.h D.k) ⊆ closedBall z (reach D.h D.k + D.h) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right D.radius.le)
  refine ⟨D.radius,(P.positive _).le,sq_nonneg _,
    fun y hy ↦ retained_diff D.meas (D.clear y (hi hy)) (D.field y hy),
    fun y hy ↦ price D.meas (D.clear y (hi hy)) (D.bound y hy),?_⟩
  intro y hy
  obtain ⟨v,r,hp,hv',hdata,hstation⟩ := D.data y hy
  obtain ⟨u,hu,hr⟩ := R.point hdata.some hp D.floor
  have he : u ∈ closedBall y D.h := closedBall_subset_closedBall'
    (by linarith only [hv']) hu
  have hv := (hstation u hu hr).some.local_bound
    (D.enough.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.floor.le
      (hr.trans (le_abs_self _)) 2) P.pos.le))
  have hh := (discarded D.meas D.separated u).weaker (by decide : 10 ≤ 13)
  exact ⟨u,he,((hv.sub hh).congr (sub_sub_cancel ..)).bound⟩

include D
theorem retained_small : Tiny P 8 (T.retained D.S z) := by
  have hp := P.pos
  have h : P.B^2 / (2:ℝ)^D.k ≤ P.e 10 := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hp _) D.depth)
      (sq_nonneg _)).trans_eq (P.cancel 2 10)
  have hh : Tiny P 8 (T.retained D.S z) := by
    apply D.mesh.center.trans
    have hi := P.positive 9
    have ht := h.trans (P.weaker (by decide : 9 ≤ 10))
    nlinarith only [hi,ht,P.high,P.pay 8]
  exact hh

theorem center : Tiny P 7 (T.response z) := by
  have hh := D.retained_small
  exact (((discarded D.meas D.separated z).weaker (by decide : 8 ≤ 13)).add hh).congr
    (sub_add_cancel ..)

theorem directional (hv : ‖v‖ ≤ P.B) (e : x = (v * T.response z).re) : |x| ≤ P.e 6 := by
  rw [e]
  exact (Complex.abs_re_le_norm _).trans (D.center.left hv).bound

end Disc
end Ward.Cloud
end Laughlin.Plane
