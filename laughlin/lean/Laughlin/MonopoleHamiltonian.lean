import Laughlin.MonopoleTrial

/-! # The full magnetic form with ordinary coherent point pins -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}
variable {t : ℝ} {x : SectionSpace n m}

def potential (x : SectionSpace n m) (a : Fin m → Point) :=
  Cut.ordinaryCost (flux n m) (spins a) (x a).val

theorem potential_nn (x : SectionSpace n m) (a) : 0 ≤ potential x a :=
  add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)

def domain (x : SectionSpace n m) :=
  Summable (residual x) ∧ Integrable (potential x) (configMeasure law m)

def energy (t : ℝ) (x : SectionSpace n m) :=
  kinetic x + t * ∫ a, potential x a ∂configMeasure law m

def kernel (t : ℝ) (x : SectionSpace n m) := domain x ∧ energy t x = 0

def bosonic (x : SectionSpace n m) :=
  ∀ e : Equiv.Perm (Fin m), ∀ᵐ a ∂configMeasure law m, x (a ∘ e) = x a

theorem energy_nonnegative (ht : 0 ≤ t) (x : SectionSpace n m) :
    0 ≤ energy t x :=
  add_nonneg (kinetic_nn _) (mul_nonneg ht (integral_nonneg (potential_nn _)))

theorem joint (ht : 0 < t) :
    kernel t x ↔ x ∈ band n m 0 ∧ ∀ᵐ a ∂configMeasure law m, potential x a = 0 := by
  constructor
  · rintro ⟨⟨h,h'⟩,he⟩
    obtain ⟨hk,hp⟩ := (add_eq_zero_iff_of_nonneg (kinetic_nn x)
      (mul_nonneg ht.le (integral_nonneg (potential_nn x)))).mp he
    exact ⟨(free_zero x).mp ⟨h,hk⟩,(integral_eq_zero_iff_of_nonneg
      (potential_nn x) h').mp ((mul_eq_zero.mp hp).resolve_left ht.ne')⟩
  rintro ⟨h,h'⟩
  obtain ⟨hs,hk⟩ := (free_zero x).mpr h
  have he : potential x =ᵐ[configMeasure law m] 0 := h'
  exact ⟨⟨hs,(integrable_zero _ _ _).congr he.symm⟩,by
    rw [energy,hk,integral_congr_ae he]; simp⟩

end Laughlin.Occupied.Mobile
