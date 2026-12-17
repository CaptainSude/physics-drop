import Laughlin.SphereFamily

/-!
# Screening in physical units

ρ is defined by an integral, with density relative to N times probability
area on the sphere. No choice of comparison point enters the derivative.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter Finset
open scoped ENNReal Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m N : ℕ} {A : Fin m → X} {K u : ℝ}

def electron (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (A : Fin m → X) :=
  rho μ d A (N-1)

def level (N m : ℕ) : ℝ := 1 + m/(3*(N:ℝ))

def missing (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (A : Fin m → X) (i : Fin m) (r : ℝ) :=
  ∫ x in Sphere.cap d (A i) r, level N m - electron μ d N A x ∂volumeN μ N

def correction (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (A : Fin m → X) :=
  log (Z μ d N A) - log (weight (matrix d A))

structure Observed (B : Axes μ d R) (N : ℕ) (A : Fin m → X) (r E : ℝ) : Prop where
  bulk : ∀ x, (∀ i, r < d (A i) x) → |electron μ d N A x - level N m| ≤ E
  charge : ∀ i, |missing μ d N A i r - 1/3| ≤ E
  slope : ∀ (i : Fin m) γ v, moving B γ v → ∀ t, γ t = A i →
    ∃ z, HasDerivAt (fun w ↦ correction μ d N (Function.update A i (γ w))) z t ∧
      |z| ≤ v * (√N*E)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero m]

attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

theorem Specimen.observed (F : Specimen B A n K)
    (Q : Design m) (hk : 1 ≤ K) (W : Cutoff K Q.a Q.C m)
    (U : Units (n+2) ℓ) (hu : W.R ≤ u) (hl : u*ℓ ≤ 1)
    (sep : Apart d (12*Q.radius u ℓ) A)
    {E} (hE : (scale hk Q.a Q.C m u).e 23 ≤ E) :
    Observed B (n+2) A (Q.radius u ℓ) E := by
  let G := F.body.setup Q hk U hl sep (W.activated u hu)
  have h := G.screening (W.controlled hk Q.positive Q.large hu).small
  constructor
  · intro x hx
    have he : x ∈ exterior G.marked.surface.cap := by
      exact fun e ↦
        (Set.mem_iUnion.mp e).elim fun i hi ↦ not_le.mpr (hx i) hi
    exact (h.bulk x he).bound.trans hE
  · exact fun i ↦ (h.missing i).bound.trans hE
  intro i γ v hg t ht
  obtain ⟨p,w,D,q,hq,hw,hp,h₀,hj⟩ := G.marked.probes i γ v hg t ht
  have hm : Measurable (q t) := by
    rw [funext hp]; exact measurable_const.mul p.meas
  have hn : ((n+2:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast U.ne
  have hi' : Integrable p.k μ :=
    (integrable_smul_measure hn (ENNReal.natCast_ne_top _)).mp p.integrable
  have hi : Integrable (q t) μ := by rw [funext hp]; exact hi'.const_mul _
  have hA : Function.update A i (γ t) = A := by rw [ht,Function.update_eq_self]
  have hd := force_identity hq B.area A i t hm hi
    (ρ := G.gas.ρ) (by rw [hA]; exact marginal_rho B.area A (n+1))
  have hp' := weight_derivative B.area hq A i t (by
    rw [hA]; exact sep.positive (by linarith only [G.marked.pos]))
  have hpair : (∑ j ∈ univ.erase i, q t (A j)) = w * ∑ j, p.c j := by
    rw [← add_sum_erase _ _ (mem_univ i),h₀,zero_add,mul_sum]
    apply sum_congr rfl; intro j h'
    rw [hp,hj j (mem_erase.mp h').1]
  have hf : (∫ x, G.gas.ρ x * q t x ∂volumeN μ (n+2)) = w * p.field G.gas := by
    simp_rw [hp,mul_left_comm (G.gas.ρ _) w]
    rw [integral_const_mul]; rfl
  rw [hpair] at hp'
  rw [hf] at hd
  refine ⟨_,hd.sub hp',?_⟩
  rw [show w * p.field G.gas - -(w * ∑ j, p.c j) / 3 =
    w*(p.field G.gas+(∑ j, p.c j)/3) by ring,abs_mul]
  rw [U.scaled,mul_comm _ v] at hw
  rw [← mul_assoc]
  exact mul_le_mul hw ((h.force p).bound.trans hE) (abs_nonneg _) ((abs_nonneg _).trans hw)

end Laughlin.Transport
