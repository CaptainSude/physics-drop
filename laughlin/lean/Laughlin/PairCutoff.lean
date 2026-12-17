import Laughlin.ScalarSphere

/-! # The cost of cutting out all pair contacts -/
noncomputable section
namespace Laughlin.Contact
open Real Filter Finset Motion Tracer Weighted
open scoped Topology

/-- A fixed smooth step. Only the displayed first derivative properties
are used for estimates. -/
structure Step where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  diff : ∀ t, HasDerivAt value (slope t) t
  B : ℝ
  nn : 0 ≤ B
  below : ∀ t, t ≤ 1 → value t = 0
  above : ∀ t, 4 ≤ t → value t = 1 ∧ slope t = 0
  unit : ∀ t, |value t| ≤ 1
  bound : ∀ t, 0 ≤ t → |slope t| * t ≤ B

variable {X : Type*} {m : ℕ} {d : X → X → ℝ} {A : Config X m}
  {u : Config X m → ℂ} {ε C : ℝ}

abbrev Edges (m : ℕ) := Fin m × Fin m
def pairs (m : ℕ) := (univ : Finset (Edges m)).filter (fun e ↦ e.1 ≠ e.2)
def length (d : X → X → ℝ) (A : Config X m) (e : Edges m) := d (A e.1) (A e.2)

def Far (d : X → X → ℝ) (ε : ℝ) (A : Config X m) :=
  ∀ e ∈ pairs m, 2*ε ≤ length d A e

def Off (d : X → X → ℝ) (test : (Config X m → ℂ) → Prop) (u : Config X m → ℂ) :=
  test u ∧ ∃ ε, 0 < ε ∧ ∀ A e, e ∈ pairs m → length d A e ≤ ε → u A = 0

def Vanish (d : X → X → ℝ) (u : Config X m → ℂ) (C : ℝ) :=
  ∀ A e, e ∈ pairs m → ‖u A‖ ≤ C * length d A e

def Alternating (u : Config X m → ℂ) :=
  ∀ (A : Config X m) i j, i ≠ j → u (A ∘ Equiv.swap i j) = -u A

theorem vanishes [NeZero m] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (G : SphereArea μ d) (ha : Alternating u) (hc : 0 ≤ C)
    (hl : ∀ A B, ‖u A-u B‖ ≤ C * Weighted.ρ d m A B) : Vanish d u C := by
  rintro A ⟨i,j⟩ hij
  have hn : i ≠ j := (mem_filter.mp hij).2
  have hd : Weighted.ρ d m A (A ∘ Equiv.swap i j) ≤ d (A i) (A j) := by
    apply rho_le.mpr
    intro k
    by_cases h : k = i
    · simp [h]
    by_cases h' : k = j
    · simp [h',G.symm (A j) (A i)]
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h h',G.self]
    exact (G.area _).nn _
  have h := (hl A _).trans (mul_le_mul_of_nonneg_left hd hc)
  rw [ha _ i j hn,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos
    (by norm_num : (0:ℝ)<2)] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans h

namespace Step
variable (T : Step)

def edge (d : X → X → ℝ) (ε : ℝ) (A : Config X m) (e : Edges m) :=
  T.value (length d A e ^ 2 / ε^2)
def cutoff (d : X → X → ℝ) (ε : ℝ) (A : Config X m) :=
  ∏ e ∈ pairs m, T.edge d ε A e
def trim (d : X → X → ℝ) (ε : ℝ) (u : Config X m → ℂ) (A : Config X m) :=
  (T.cutoff d ε A : ℂ) * u A

theorem blank (i : Edges m) (hi : i ∈ pairs m)
    (hn : 0 ≤ length d A i) (h : length d A i ≤ ε) : T.trim d ε u A = 0 := by
  have hz : T.edge d ε A i = 0 := T.below _
    (div_le_one_of_le₀ (pow_le_pow_left₀ hn h 2) (sq_nonneg _))
  rw [trim,cutoff,prod_eq_zero hi hz,Complex.ofReal_zero,zero_mul]

theorem prod_unit (d : X → X → ℝ) (ε : ℝ) (A : Config X m) (I : Finset (Edges m)) :
    |∏ e ∈ I, T.edge d ε A e| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ T.unit _)

theorem uncut (he : 0 < ε) (hf : Far d ε A) {i : Edges m} (hi : i ∈ pairs m) :
    T.edge d ε A i = 1 ∧ T.slope (length d A i ^ 2 / ε^2) = 0 := by
  apply T.above
  rw [le_div_iff₀ (pow_pos he 2)]
  exact le_trans (le_of_eq (by ring : 4*ε^2 = (2*ε)^2))
    (pow_le_pow_left₀ (by positivity) (hf i hi) 2)

theorem far (he : 0 < ε) (hf : Far d ε A) : T.cutoff d ε A = 1 :=
  prod_eq_one fun _ hi ↦ (T.uncut he hf hi).1

theorem trim_bound (d : X → X → ℝ) (ε : ℝ) (u : Config X m → ℂ) (A) :
    ‖T.trim d ε u A‖ ≤ ‖u A‖ := by
  rw [trim,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (T.prod_unit ..)

end Step
end Laughlin.Contact
