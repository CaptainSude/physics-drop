import Laughlin.Body

/-! # Physical input for an arbitrary separated tracer configuration -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {K u : ℝ}

/-- A single experiment. The dimensions of the Hilbert space
and of both spectral resolutions may vary with the system. -/
structure Specimen (B : Axes μ d R) (A : Fin m → X) (n : ℕ) (K : ℝ) where
  E : Type
  α : Type
  β : Type
  I : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [finA : Fintype α]
  [finB : Fintype β]
  [zeroA : Zero α]
  [zeroB : Zero β]
  P : Apparatus E α β I μ d A (n+2) K
  body : Body P B

attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

def Supply (B : Axes μ d R) (n m : ℕ) (K : ℝ) :=
  ∀ A : Fin m → X, (∀ i j, i ≠ j → 0 < d (A i) (A j)) → Nonempty (Specimen B A n K)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero m]
  (Q : Design m) (hk : 1 ≤ K) (W : Cutoff K Q.a Q.C m)

theorem Specimen.cell (F : Specimen B A n K) (U : Units (n+2) ℓ)
    (hu : W.R ≤ u) (hl : u*ℓ ≤ 1) (sep : Apart d (u*ℓ) A) :
    ∃ Y : Cell μ d (n+2) A (W.budget hk Q.positive Q.large) u,
      Y.Directions F.body.full.routes ℓ := by
  have h := W.activated u hu
  have hv := Q.onset h
  have ht : 0 ≤ u*ℓ := mul_nonneg (zero_le_one.trans hv) U.pos.le
  have he : Apart d (12*Q.radius u ℓ) A := by
    intro i j hij
    apply le_trans _ (sep i j hij)
    rw [Design.radius,← mul_assoc,← mul_assoc,mul_assoc (12*Q.β)]
    exact mul_le_of_le_one_left ht Q.small
  let G := F.body.setup Q hk U hl he h
  have hc : (∑ i, (volumeN μ (n+2)).real (G.marked.surface.cap i)) ≤ Q.C*u^2 := by
    apply G.marked.total_caps.trans_le
    rw [Q.radial U.pos]
    have hm : (m:ℝ) ≤ Q.C := by linarith only [Q.count,Nat.cast_nonneg (α := ℝ) m]
    exact mul_le_mul hm (pow_le_pow_left₀ (zero_le_one.trans (Q.ready h))
      (mul_le_of_le_one_left (zero_le_one.trans hv) Q.ceiling) 2)
      (sq_nonneg _) (by linarith only [Q.large])
  exact ⟨{ E := F.E
           α := F.α
           β := F.β
           K := K
           L := F.P.lab (Q.a*u)
           s := scale hk Q.a Q.C m u
           bounds := W.controlled hk Q.positive Q.large hu
           loc := G.locality
           Θ := Θ
           ν := ν
           surface := G.marked.surface
           cap_area := hc
           P := G.gas
           density := marginal_rho B.area A (n+1)
           circles := G.circles },G.marked.probes⟩

def Supply.input {b : ℝ} (H : Full B) (F : Supply B n m K) (U : Units (n+2) ℓ)
    (h : W.R*ℓ ≤ b) (hb : b ≤ 1) :
    Input μ d (n+2) m ℓ b (W.budget hk Q.positive Q.large) where
  geo := B.area
  rings := B.rings
  paths := H.routes
  magnetic := U.relation
  length := U.pos
  below := h
  cells r hr hu A hs := by
    have hl := U.pos
    have he : 0 < r := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le W.onset) hl) hr
    obtain ⟨G⟩ := F A (fun i j hij ↦ he.trans_le (hs _ _ hij))
    exact G.cell Q hk W U ((le_div_iff₀ hl).mpr hr)
      (by rw [div_mul_cancel₀ _ hl.ne']; exact hu.trans hb)
      (by rw [div_mul_cancel₀ _ hl.ne']; exact hs)

end Laughlin.Transport
