import Laughlin.MonopoleSpin

/-! # Embedding spinor polynomials in the full magnetic Hilbert space -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}

abbrev SectionSpace (n m : ℕ) := Lp (Bath n m) 2 (configMeasure law m)
abbrev Coordinates (m) := Fin m → Pair

def spins (A : Fin m → Point) : Coordinates m := fun i ↦ (A i).val

theorem spins_meas (m) : Measurable (@spins m) :=
  measurable_pi_lambda _ fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)

theorem spins_bound (A : Fin m → Point) : ‖spins A‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ bounded (A i)

theorem square_integrable {f : Coordinates m → Bath n m} (h : Continuous f) :
    MemLp (f ∘ spins) 2 (configMeasure law m) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Coordinates m) 1).exists_bound_of_continuousOn
    h.continuousOn
  apply MemLp.of_bound (h.stronglyMeasurable.comp_measurable (spins_meas m)).aestronglyMeasurable M
  exact .of_forall fun a ↦ hM _ (by simpa using spins_bound a)

def embed : C(Coordinates m, Bath n m) →ₗ[ℂ] SectionSpace n m where
  toFun f := (square_integrable f.continuous).toLp _
  map_add' f g := by
    have h₁ := square_integrable f.continuous
    have h₂ := square_integrable g.continuous
    apply Lp.ext
    filter_upwards [(square_integrable (f+g).continuous).coeFn_toLp,
      Lp.coeFn_add (h₁.toLp _) (h₂.toLp _),h₁.coeFn_toLp,h₂.coeFn_toLp] with x a b c d
    rw [a,b,Pi.add_apply,c,d]
    rfl
  map_smul' z f := by
    have h := square_integrable f.continuous
    apply Lp.ext
    filter_upwards [(square_integrable (z • f).continuous).coeFn_toLp,
      Lp.coeFn_smul z (h.toLp _),h.coeFn_toLp] with x a b c
    rw [a,RingHom.id_apply,b,Pi.smul_apply,c]
    rfl

theorem representative (f : C(Coordinates m, Bath n m)) :
    ∀ᵐ A ∂configMeasure law m, embed f A = f (spins A) :=
  (square_integrable f.continuous).coeFn_toLp

end Laughlin.Occupied.Mobile
