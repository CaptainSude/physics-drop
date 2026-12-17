import Laughlin.TracerProportion

/-! # Polynomial uniqueness for almost all positions in a spherical chart -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset Function Polynomial
variable {n m : ℕ} {p : Config m} {x y : Config n}
  {U : Config m → Config n → ℂ}
open MeasureTheory Tracer Filter Sphere
variable {S Θ : Type} [MeasurableSpace S] [MeasurableSpace Θ]
  {μ : Measure S} {ν : Measure Θ} {d : S → S → ℝ} {R : Angle ν}
  {B : Axes μ d R} [IsProbabilityMeasure μ]
  (D : Regular B) (o : S)

def loc : S → ℂ := (Transport.Orbital.chart D o).coord

def coords (A : Fin m → S) := loc D o ∘ A

theorem recovery (m : ℕ) :
    ∀ᵐ A ∂configMeasure μ m, Sphere.project B o ∘ coords D o A = A := by
  have h : ∀ᵐ A ∂configMeasure μ m, ∀ i, Sphere.project B o (loc D o (A i)) = A i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ) i)
      |>.quasiMeasurePreserving.ae (Transport.Orbital.chart D o).ae
  exact h.mono fun _ ha ↦ funext ha

theorem non_atom (z : ℂ) : ∀ᵐ x ∂μ, loc D o x ≠ z := by
  filter_upwards [(Transport.Orbital.chart D o).ae,
    (B.area.toGeometry.area (Sphere.project B o z)).ae_pos] with x hx hd
  intro he
  change Sphere.project B o (loc D o x) = x at hx
  rw [he] at hx
  rw [hx,B.area.self] at hd
  exact lt_irrefl _ hd

theorem each (P Q : Polynomial ℂ) (h : ∀ᵐ x ∂μ, P.eval (loc D o x) = Q.eval (loc D o x)) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  intro hf
  letI := hf.fintype
  have ha : ∀ᵐ x ∂μ, ∀ z : {t | P.eval t = Q.eval t}, loc D o x ≠ z.val :=
    ae_all_iff.mpr fun z ↦ non_atom D o z.val
  obtain ⟨x,hx,he⟩ := (h.and ha).exists
  exact he ⟨loc D o x,hx⟩ rfl

theorem cons_ae {P : (Fin (m+1) → S) → Prop} (h : ∀ᵐ x ∂configMeasure μ (m+1), P x) :
    ∀ᵐ x ∂μ, ∀ᵐ a ∂configMeasure μ m, P (Fin.cons x a) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ S) 0
  have hp : MeasurePreserving (⇑e.symm) (μ.prod (configMeasure μ m))
      (configMeasure μ (m+1)) := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ μ) 0).symm
  have he (x : S) (a : Fin m → S) : e.symm (x,a) = Fin.cons x a := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hx := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h)
  simpa only [he] using hx

end Laughlin.Occupied.Mobile
