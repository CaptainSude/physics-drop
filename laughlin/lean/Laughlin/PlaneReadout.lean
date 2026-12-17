import Laughlin.PlaneSamples

/-! # Chart data for comparing factorial densities -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open Swap
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M r₁ r₂ : ℝ}
  {X : Insertion μ M} {Y : Insertion ν M} {f w : Ω → ℝ}

/-- Each test is a normalized ordered count (with a count cutoff on the
common sample space). For a list of at most four points at scale e 64,
the conversion factor can be taken at most B^(4*(128+1)). -/
structure Match (P : Precision) (a b : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  ν : Measure Ω
  [prob : IsProbabilityMeasure μ]
  [prob' : IsProbabilityMeasure ν]
  M : ℝ
  X : Insertion μ M
  Y : Insertion ν M
  f : Ω → ℝ
  r : ℝ
  Q : Precision
  size : |r| *Q.e 1024 ≤ P.e 63
  left : Average P a (r*X.read f)
  right : Average P b (r*Y.read f)
  scan : Scan Q X Y f (fun _ ↦ 1)

structure Separated (P : Precision) (a b e : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  M : ℝ
  X : Insertion μ M
  f : Ω → ℝ
  g : Ω → ℝ
  u : ℝ
  v : ℝ
  Q : Precision
  size : |u*v| *Q.e 1024 ≤ P.e 63
  first : Average P a (u*X.read f)
  second : Average P b (v*X.read g)
  joint : Average P e (u*v*X.read (fun x ↦ f x*g x))
  scan : Scan Q X X f g

attribute [local instance] Match.space Match.prob Match.prob' Separated.space Separated.prob

theorem Match.close (T : Match P a b) : |a-b| ≤ P.e 61 :=
  T.scan.change T.size T.left T.right

theorem Separated.close (T : Separated P a b e) : |e-a*b| ≤ P.e 61 :=
  T.scan.split T.size T.first T.second T.joint

end Laughlin.Plane
