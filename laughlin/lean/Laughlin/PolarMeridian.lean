import Laughlin.PolarAssembly
import Laughlin.PolarLab

/-! # The phase on the real meridian, including both endpoints -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {s : ℝ} {c z : ℂ}
variable [IsProbabilityMeasure ν]

def Meridian (B : Axes μ d R) :=
  ∀ (a : X) (s : ℝ), s ∈ Set.Icc (0:ℝ) 1 →
    Transport.Orbital.ray B a (Guest.along B a s) = orbit s 1

open Globe
omit [IsProbabilityMeasure ν] in
theorem orbit_phase (hs : s ∈ Set.Icc (0:ℝ) 1) :
    phase (orbit s 1) = 1 := by
  rcases hs.2.eq_or_lt with h|h
  · subst s
    simp [Globe.phase,pivot,orbit,Turn.pair]
  exact phase_first (sqrt_pos.mpr (sub_pos.mpr h)) rfl

theorem meridian (R : Angle ν) : Meridian (round.axes R) := by
  intro a s hs
  let B := round.axes R
  let p := Guest.along B a s
  have hh : represents B a p (√(1-s)) (√s) := by
    have he := (Guest.representative B a s).choose_spec
    change represents B a p (√(1-Guest.clip s)) (√(Guest.clip s)) at he
    rw [Guest.clip_eq hs] at he
    exact he
  obtain ⟨z,hz,h₁,h₂⟩ := hh
  have he : orbit s 1 = z • (Globe.chart a p).val := by
    rw [in_chart]
    funext b
    cases b
    · exact h₁
    change (1:ℂ) * ↑(√s) = _
    rw [one_mul]
    exact h₂
  have hf := orbit_phase hs
  rw [he,phase_mul hz,(Globe.chart a p).property.2,mul_one] at hf
  have ht : z = 1 := (starRingEnd ℂ).injective (hf.trans (map_one _).symm)
  rw [ht,one_smul] at he
  exact (in_chart a p).symm.trans he.symm

end Laughlin.Occupied.Polar
