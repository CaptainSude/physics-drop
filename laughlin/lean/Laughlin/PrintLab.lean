import Laughlin.PrintSheet
import Laughlin.DualLab
import Laughlin.FlatTests

/-! # The common spherical laboratory contains every alternating polynomial probe -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {s t : ℝ} {c z : ℂ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Cut Polar Filter
variable {N : ℕ} {α : Type} [Fintype α] [Zero α]
  {H : Space (q+1) → ℝ} {F : Submodule ℝ (Space (q+1))}
  {S : Resolution α H F} {U : Flow S} {σ : Measure ℂ} [IsProbabilityMeasure σ]
  {C K r : ℝ} {O : Orbitals U (Label X) X C}
  {Y : Type} [MeasurableSpace Y] {ρ : Measure Y}

def Projects (W : Split.Lab N C K r) := ∀ (L : ∀ᶠ M in atTop, Nonempty (Split.Lab M C K r))
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ N) (D : Droplet.Core n),
    (∀ A ∈ D.sheets, Alternating A.eval) →
    Nonempty ((⟨N,n,hn,hu,W⟩ : Droplet.Site ⟨C,K,r,L⟩).Print D)

set_option maxHeartbeats 600000 in
theorem laboratory (he : q = flux N 2) (hn : 1 ≤ N)
    (M : Jets.Bundle μ d N K r (Cut.length N) (Cut.column B o N 2))
    (hs : ∀ x y, O.d x y = O.d y x)
    (I : Interaction O ρ) (hr : Rim.Radial σ)
    (P : Rim.Stack O o σ 2 N)
    (A : Split.Sectors P (interaction q)) (hp : Built P)
    (hrd : ∀ n, n ≤ N → ∀ D : Droplet.Core n, (∀ A ∈ D.sheets, Alternating A.eval) →
      ∃ v : Droplet.Sheet n → Space (q+1), ∀ A ∈ D.sheets, A.fits q →
        Reads q (v A) A.rows id A.coeff) :
    ∃ W : Split.Lab N C K r, Projects W := by
  subst q
  let W : Split.Lab N C K r := {
    X := X
    μ := μ
    d := d
    V := Space (flux N 2 - 2 + 1)
    Y := RowSpace (flux N 2) (flux N 2 - 2 + 1)
    Z := RowSpace (flux N 2) (flux N 2 + 1)
    ℓ := Cut.length N
    D := Cut.column B o N 2
    jets := M
    E := Space (flux N 2 + 1)
    α := α
    H := H
    F := F
    S := S
    U := U
    I := Label X
    O := O
    sym := hs
    p := o
    T := Y
    ν := ρ
    interaction := I
    disk := σ
    radial := hr
    layers := P
    B := interaction _
    sectors := A
    matchJet := by
      intro s
      rw [hp.input]
      exact pin_match B o (by unfold flux; omega) (Split.length_pos hn) s
  }
  refine ⟨W,?_⟩
  intro L n hN hu D hD
  let i : Droplet.Site ⟨C,K,r,L⟩ := ⟨N,n,hN,hu,W⟩
  obtain ⟨v,hv⟩ := hrd n hu D hD
  refine ⟨⟨v,?_,?_,?_⟩⟩
  · intro A hA ha
    have H := hv A hA ha
    change v A ∈ (P.band n hu).space ∧ (P.band n hu).eval (v A) = i.rescaled A
    rw [hp.space,hp.eval]
    exact ⟨H.sector,funext H.eval⟩
  · intro A hA ha B hB hb
    exact metric (hv A hA ha) (hv B hB hb)
  intro s hs A hA ha B hB hb
  change inner ℝ (v A) (i.K s (v B)) = _
  rw [i.formula,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
    inner_add_right,Split.gram_apply,Split.gram_apply]
  have he (e : ℝ) : i.down s e =
      Droplet.ray (flux N 2) (Split.length N) (ann (flux N 2)) s e :=
    congrArg (fun c ↦ Droplet.ray _ (Split.length N) c s e) hp.input
  rw [he,he]
  exact energy (hv A hA ha) (hv B hB hb) rfl hs hn

end Laughlin.Occupied.Print

