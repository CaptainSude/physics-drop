import Laughlin.PolarSurvivors

/-! # Attaching all charge sectors to a static specimen -/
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
  {B : Axes μ d R} {s : ℝ} {c z : ℂ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Assembly
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
variable (D : Regular B) (o : X) {N : ℕ}
  (h : 2 ≤ flux (n+2) m) (g : Gap (flux (n+2) m)) {K : ℝ}
  (H : Orbital.Single (Occupied.sample D o (n+2) m h g).T K)
attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

omit [IsProbabilityMeasure μ] in
theorem attach {p : Fin m → X} (F : Specimen B p n K) (he : p = fun _ ↦ o)
    {σ : Measure ℂ} [hσ : IsProbabilityMeasure σ] (hr : Rim.Radial σ)
    (L : Rim.Stack F.P.fields o σ m (n+2))
    (ht : (L.band (n+2) le_rfl).w = F.P.sector.w)
    (hp : F.P.down o = L.modes.c 0 1)
    (hx : ∀ s ∈ Set.Icc (0:ℝ) 1, F.P.down (Guest.along B o s) =
      ∑ j ∈ range (flux (n+2) m+1), √(Rim.bin (flux (n+2) m) s j) • L.modes.c j 1) :
    Nonempty (Rim.PolarLab B o m n K) := by
  subst p
  exact ⟨⟨F,σ,hσ,hr,L,ht,hp,hx⟩⟩

include H in
theorem polar_lab (Q : Meridian B) (hn : 3 ≤ n+2) (hm : m ≤ 1) :
    Nonempty (Rim.PolarLab B o m n K) := by
  let q := spinIndex (n+2) m + 2
  let A := Occupied.sample D o (n+2) m h g
  have hi : Function.Injective (0 : Config m) := fun _ _ _ ↦ Fin.ext (by omega)
  let F := A.medium.specimen A.occupied H 0 hn (by omega) hi
  let σ := Rim.orbitalMeasure R q
  have hq : q = flux (n+2) m := flux_value h
  have ht : Center F.P.total.U σ m :=
    ⟨model D o,Rim.orbital_moments R q,Rim.orbital_radial R q,rfl,
      survivors D o h g H hm⟩
  have hf : Fields F.P.fields B o (n+2) := ⟨rfl,rfl,fun _ _ ↦ rfl⟩
  obtain ⟨L,hL⟩ := assemble_stack ht hf hq
  refine attach o F (centered D o m) ht.radial L ?_ ?_ ?_
  · obtain ⟨a,ha,he⟩ := positive_reading D o h g 0
    exact hL.top ht (A.medium.belongs A.occupied 0) (A.medium.unit A.occupied 0) ha he
  · rw [hL.c]
    exact north_field B o q
  intro s hs
  rw [hL.c,← hq]
  exact meridian_field Q o q hs

end Laughlin.Occupied.Polar
