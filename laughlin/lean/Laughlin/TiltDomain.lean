import Laughlin.EmptyRing

/-! # A radial description of additive statistics

Here distance means distance from the support of the first test, which
need not consist of a single point. Restrictions can be taken on a
common space of configurations with bounded cardinality.
-/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {u₀ u₁ : Fin m → ℝ} {p q : ℝ → Ω → Ω → Prop}

namespace Insertion
variable {P : Insertion μ M} {Q : Insertion ν M}

structure Domain (P : Insertion μ M) (Q : Insertion ν M) (p q : ℝ → Ω → Ω → Prop)
    (m k : ℕ) (a d : ℝ) where
  large : 1 ≤ a
  width : 0 < d
  holes : Fin m → ℝ
  factor : Fin m → Ω → ℝ
  left : ∀ x, P.core x = ∏ j, factor j x
  right : ∀ x, Q.core x = ∏ j, factor j x
  near : ∀ j r, holes j+d ≤ r → Test (p r) a (factor j)
  far : ∀ j r, r ≤ holes j-d → Test (q r) a (factor j)
  part : ℕ → Ω → ℝ
  zero : ∀ x, part 0 x = 0
  measurable : ∀ i ≤ k, Measurable (part i)
  size : ∀ i ≤ k, ∀ x, |part i x| ≤ a
  inside : ∀ i ≤ k, ∀ r, wall m d i ≤ r → Reads (p r) (part i)
  exterior : ∀ i ≤ k, ∀ r, r ≤ wall m d i →
    Reads (q r) (fun x ↦ P.smooth x-part i x) ∧ Reads (q r) (fun x ↦ Q.smooth x-part i x)

def load (m : ℕ) (a : ℝ) := a^m+2*a

variable (D : Domain P Q p q m k a d)
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
include D

theorem Domain.cores (hs : ∀ j, D.holes j+d ≤ r ∨ r+d ≤ D.holes j-d) :
    Nonempty (Cutoff P Q (p r) (q (r+d)) (load m a)) := by
  let L j := D.holes j+d ≤ r
  let s := univ.filter L
  let t := univ.filter (fun j ↦ ¬L j)
  let U x := ∏ j ∈ s, D.factor j x
  let V x := ∏ j ∈ t, D.factor j x
  have he (I : Finset (Fin m)) : a^I.card ≤ load m a := by
    apply le_trans (pow_le_pow_right₀ D.large (show I.card ≤ m by
      simpa using card_le_univ I))
    exact le_add_of_nonneg_right (by linarith only [D.large])
  have ht {R : Ω → Ω → Prop} (I : Finset (Fin m))
      (h : ∀ j ∈ I, Test R a (D.factor j)) :
      Test R (load m a) (fun x ↦ ∏ j ∈ I, D.factor j x) := by
    have hy := Test.product I (zero_le_one.trans D.large) h
    exact ⟨hy.meas,hy.nn.trans (he I),fun x ↦ (hy.bound x).trans (he I),hy.localize⟩
  have hv : Test (q (r+d)) (load m a) V := ht t (fun j hj ↦
    D.far j _ ((hs j).resolve_left (mem_filter.mp hj).2))
  have hh (x) : U x * V x = ∏ j, D.factor j x :=
    prod_filter_mul_prod_filter_not _ L (fun j ↦ D.factor j x)
  exact ⟨⟨U,V,V,ht s (fun j hj ↦ D.near j _ (mem_filter.mp hj).2),hv,hv,
    fun x ↦ (D.left x).trans (hh x).symm,fun x ↦ (D.right x).trans (hh x).symm⟩⟩

end Insertion
end Laughlin.Swap

