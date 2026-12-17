import Laughlin.CutSection

/-! # Point evaluation and dual sections for separated pins -/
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

def Different (d : X → X → ℝ) (A : Fin m → X) := ∀ i j, i ≠ j → 0 < d (A i) (A j)

def evaluation (hq : 0 < q) (hd : Different d A) :
    Jets.Evaluation (OneBody (q+1)) q d A where
  ev := readAt B o q A
  sectionAt i := sectionAt (align B o (A i)) q
  norm i p _ := section_norm ..
  centre i p hp := by
    apply mul_left_cancel₀ (phase_ne (align B o (A i)) (q := q) (A i))
    rw [section_eval,center_value B (A i) hp]
  a i j := recipro B (A i) q (A j)
  reciprocal i j hij := rec_mass_at B (A i) hq (hd i j hij)
  vanish i j hij p hp hf := by
    apply mul_left_cancel₀ (phase_ne (align B o (A i)) (q := q) (A j))
    rw [section_eval,test_zero B (A i) hq (hd i j hij) hp hf,mul_zero,mul_zero]

def points (A : Fin m → Pair) (q : ℕ) (i) := curve q (A i)

def probeAt (v : OneBody n) (u : Fin n → ℂ) := ∑ j, u j * v j

theorem duals (hq : 0 < q) (hm : 2*m ≤ q) (hd : Different d A) (i j) :
    probeAt ((evaluation B o hq hd).v 1 i) (points (rays B o A) q j) =
      if j = i then 1 else 0 := by
  have he := (evaluation B o hq hd).values hm 1 i j
  simp only [Complex.ofReal_one,one_pow] at he
  exact he

end Laughlin.Occupied.Cut
