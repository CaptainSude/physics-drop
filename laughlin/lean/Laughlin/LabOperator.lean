import Laughlin.LabEquation

/-! # The stated complex Hamiltonian and the field Hamiltonian agree -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config 2} {r b T : ℝ} {a c : ℂ}
open Transport Transport.Assembly Finset
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  (D : Sphere.Regular B) (o : X)

theorem polarized {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E → E) (fa : ∀ x y, f (x+y) = f x + f y) (ga : ∀ x y, g (x+y) = g x + g y)
    (hf : ∀ x y, inner ℝ x (f y) = inner ℝ (f x) y)
    (hg : ∀ x y, inner ℝ x (g y) = inner ℝ (g x) y)
    (he : ∀ x, inner ℝ x (f x) = inner ℝ x (g x)) (x : E) : f x = g x := by
  apply ext_inner_left ℝ
  intro y
  have h := he (x+y)
  simp only [fa,ga,inner_add_left,inner_add_right] at h
  rw [hf x y,hg x y,real_inner_comm y (f x),real_inner_comm y (g x)] at h
  linarith only [he x,he y,h]

theorem bulk_eq (k : ℕ) (w : Space (k+2+1)) :
    (system B o k).interaction w = Source.operator (k+2) w := by
  refine polarized _ _ (map_add _) (map_add _) (system B o k).selfadjoint
    Source.symmetric (fun x ↦ ?_) w
  exact (energy B o k x).trans (Source.expectation x).symm

theorem column_eq (q : ℕ) (z : ℂ) :
    column q z = curve q (Turn.pair (Chart.first z) (z*Chart.first z)) := by
  funext i
  have he : q = i.val+(q-i.val) := (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)).symm
  simp only [curve_value,mono,Turn.pair,column,↓reduceIte,Bool.false_eq_true,mul_pow]
  rw [mul_assoc (z ^ _),← pow_add,← he,mul_assoc]

omit [IsProbabilityMeasure ν] in
theorem phase (k : ℕ) (z : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w, annihilator (k+2) z w =
      c • (system B o k).down ((Orbital.chart D o).point z) w := by
  obtain ⟨c,hc,h₁,h₂⟩ := Orbital.orientation D o z
  have he : Turn.pair (Chart.first z) (z*Chart.first z) =
      c • Orbital.ray B o ((Orbital.chart D o).point z) := by
    funext i
    cases i
    · exact h₁
    exact h₂
  refine ⟨c^(k+2),by rw [norm_pow,hc,one_pow],fun w ↦ ?_⟩
  rw [annihilator,column_eq,he,curve_smul,Turn.lower_scale,down_apply]
  rfl

end Laughlin.Occupied.Lab
