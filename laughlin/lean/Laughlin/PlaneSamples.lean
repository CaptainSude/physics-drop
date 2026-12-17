import Laughlin.PlaneAverage

/-! # Equality of local densities and factorization across a gap -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open Swap
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M r₁ r₂ : ℝ}
  {X : Insertion μ M} {Y : Insertion ν M} {f w : Ω → ℝ}

/-- A measurement with explicitly specified lower and upper particle
numbers. Its precision comes from the insertion estimate. -/
structure Scan (P : Precision) (X : Insertion μ M) (Y : Insertion ν M)
    (f w : Ω → ℝ) where
  m : ℕ
  n : ℕ
  l : ℕ
  k : ℕ
  C : ℝ
  g : ℝ
  η : ℝ
  δ : ℝ
  D : ℝ
  A : ℝ
  a : ℝ
  d : ℝ
  trial : Insertion.Trial X Y f w m n l k C g η δ D A a d
  resolution : P.B^1024 ≤ exp (pace C g η δ * k)

namespace Scan

theorem result (T : Scan P X Y f w) :
    |X.read (fun x ↦ f x*w x) - X.read w * Y.read f| ≤ P.e 1024 := by
  apply T.trial.compare.trans
  rw [neg_mul,exp_neg]
  exact inv_anti₀ (pow_pos P.pos _) T.resolution

variable {Q : Precision}

/-- For a bounded number of observations one can use the density
precision in the scan. For a growing list we allow a finer scan. -/
theorem enough (hr : |r| ≤ P.B^960) : |r| *P.e 1024 ≤ P.e 63 :=
  (mul_le_mul_of_nonneg_right hr (P.positive _).le).trans
    ((P.cancel 960 64).trans_le (P.weaker (by decide : 63 ≤ 64)))

theorem amplify (he : |x-y| ≤ Q.e 1024) (hr : |r| *Q.e 1024 ≤ P.e 63) :
    |r*x-r*y| ≤ P.e 63 := by
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans hr

theorem change (T : Scan Q X Y f (fun _ ↦ 1)) (hr : |r| *Q.e 1024 ≤ P.e 63)
    (hx : Average P a (r*X.read f)) (hy : Average P b (r*Y.read f)) :
    |a-b| ≤ P.e 61 :=
  hx.across hy (amplify (by simpa only [mul_one,X.read_unit,one_mul] using T.result) hr)

theorem split (T : Scan Q X X f w) (hr : |r₁*r₂| *Q.e 1024 ≤ P.e 63)
    (hx : Average P a (r₁*X.read f)) (hy : Average P b (r₂*X.read w))
    (hz : Average P e (r₁*r₂*X.read (fun x ↦ f x*w x))) : |e-a*b| ≤ P.e 61 := by
  have hu := amplify T.result hr
  rw [mul_comm (X.read w),mul_mul_mul_comm r₁ r₂] at hu
  have h := (abs_sub_le _ _ _).trans ((add_le_add hz.error hu).trans (P.two 62))
  exact (abs_sub_le _ _ _).trans ((add_le_add h
    ((abs_sub_comm ..).trans_le (hx.product hy))).trans (P.two 61))

end Scan
end Laughlin.Plane
