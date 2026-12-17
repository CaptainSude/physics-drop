import Laughlin.PointMasses
import Laughlin.Sample

/-!
# Spin and Fock data sufficient for propagation

The two representation-theoretic identities are the matrix coefficients
of the top two spin orbitals and the coherent resolution of the
relative-angular-momentum-one projector. Both are finite-system identities.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real

def common (m : ℕ) := 128 + (m:ℝ) + spinCost

theorem common_large (m : ℕ) : 1 ≤ common m := by
  unfold common spinCost; linarith only [Nat.cast_nonneg (α := ℝ) m,exp_pos 4]

theorem common_area (m : ℕ) : 128 + (m:ℝ) ≤ common m := by
  exact le_add_of_nonneg_right (by unfold spinCost; positivity)

theorem common_tail (m : ℕ) : spinCost ≤ common m := by
  exact le_add_of_nonneg_left (by positivity)

def multiplicity (k : ℕ) := 2*((k:ℝ)+2)-1

structure Range (N : ℝ) (k : ℕ) : Prop where
  nonneg : 0 ≤ N
  lower : N ≤ k
  upper : (k:ℝ)+2 ≤ 4*N

theorem flux_range {n m : ℕ} (hn : 3 ≤ n) (hm : m ≤ n + 3) :
    Range n (3*(n-1) + m - 2) := by
  refine ⟨Nat.cast_nonneg _,by exact_mod_cast (by omega : n ≤ 3*(n-1) + m - 2),?_⟩
  exact_mod_cast (by omega : 3*(n-1) + m - 2 + 2 ≤ 4*n)

variable {E α I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [MeasurableSpace X]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {σ : Measure X} {d : X → X → ℝ} {m k : ℕ} {p : Fin m → X} {N r : ℝ}

/-- The coefficient of the bulk term is 2q−1. The two values of r
used below are zero and one. The two kinds of terms are represented
on the two pieces of a disjoint union. -/
structure CoherentSystem (S : Resolution α H F) (I : Type*) (σ : Measure X)
    (d : X → X → ℝ) (p : Fin m → X) (k : ℕ) (r : ℝ) where
  U : Flow S
  f : I → Op E
  center : I → X
  complex : ∀ i, U.J * f i = f i * U.J
  norm : ∀ i, ‖f i‖ ≤ 1
  scalar : ∀ i j, ∃ a b : ℝ, plus (f i) (f j) = a • (1 : Op E) + b • U.J
  spin : ∀ i j, Spin k (d (center i) (center j)) ‖plus (f i) (f j)‖
  term : X ⊕ Fin m → Op E
  measurable : StronglyMeasurable term
  localTerm : ∀ y, Word f (fun i ↦ center i = atSite p y) (term y)
  resolution : hamiltonian S = multiplicity k • (∫ x, term (.inl x) ∂σ) + r • ∑ j, term (.inr j)

namespace CoherentSystem
variable (B : CoherentSystem S I σ d p k r) (G : Tracer.SphereArea σ d) (h : Range N k)

def orbitals : Orbitals B.U I X (common m) where
  d x y := √N*d x y
  nn _ _ := mul_nonneg (sqrt_nonneg _) ((G.area _).nn _)
  triangle x y z := by
    rw [← mul_add,G.symm y x]
    exact mul_le_mul_of_nonneg_left (G.triangle _ _ _) (sqrt_nonneg _)
  bounded := ⟨√N,fun x y ↦ mul_le_of_le_one_right (sqrt_nonneg _) (G.unit x y)⟩
  f := B.f
  center := B.center
  complex := B.complex
  norm := B.norm
  scalar := B.scalar
  large := common_large m
  overlap i j := ((B.spin i j).tail h.nonneg h.lower h.upper).trans
    (mul_le_mul_of_nonneg_right (common_tail m) (exp_pos _).le)

variable [IsProbabilityMeasure σ]

def interaction (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Interaction (B.orbitals G h) (mixed σ m (multiplicity k) r) := by
  have hc : 0 ≤ multiplicity k := by unfold multiplicity; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hc' : multiplicity k ≤ 8*N := by unfold multiplicity; linarith only [h.upper]
  have hb y := (B.localTerm y).norm (fun i _ ↦ B.norm i)
  have ht := mixed_integral (μ := σ) B.measurable hb hc hr
  have ha x := mixed_area G p x h.nonneg hc hc' hr hr'
  exact ⟨atSite p,B.term,B.localTerm,ht.1,B.resolution.trans ht.2.symm,
    fun x ↦ (ha x).1,fun x ↦ (ha x).2.trans (common_area m)⟩

end CoherentSystem
end Laughlin.Transport
