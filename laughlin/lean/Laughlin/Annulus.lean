import Laughlin.Moving

/-!
# A spare annulus

Each of p forbidden positions can spoil at most one of p+1 radii
spaced by 3r. A whole usable circle remains, not just a usable point.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Laughlin.Tracer

variable {X : Type*} {m p : ℕ} {d : X → X → ℝ} {r : ℝ}

def Apart (d : X → X → ℝ) (r : ℝ) (A : Fin m → X) :=
  ∀ i j, i ≠ j → r ≤ d (A i) (A j)

def Nearby (d : X → X → ℝ) (R : ℝ) (A B : Fin m → X) :=
  ∀ i, d (A i) (B i) ≤ R

def Avoid (d : X → X → ℝ) (r : ℝ) (A : Fin m → X) (B : Fin p → X) :=
  ∀ i j, r ≤ d (A i) (B j)

def spanFactor (p : ℕ) := 3*((p:ℝ)+1)

theorem spanFactor_pos (p : ℕ) : 0 < spanFactor p := by unfold spanFactor; positivity

theorem spanFactor_mono {p q : ℕ} (hp : p ≤ q) : spanFactor p ≤ spanFactor q := by
  unfold spanFactor; gcongr

theorem spare (hr : 0 < r) (f : Fin p → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ spanFactor p * r ∧ ∀ j, r ≤ |t-f j| := by
  let t := fun i : Fin (p+1) ↦ 3*((i.val:ℝ)+1)*r
  suffices ∃ i, ∀ j, r ≤ |t i - f j| by
    obtain ⟨i,hi⟩ := this
    have h : i.val ≤ p := Nat.lt_succ_iff.mp i.isLt
    exact ⟨t i,by unfold t; positivity,
      mul_le_mul_of_nonneg_right (spanFactor_mono h) hr.le,hi⟩
  by_contra! h
  choose j hj using h
  obtain ⟨i,k,hik,he⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  have h := abs_lt.mp (hj i)
  rw [he] at h
  have hh := abs_lt.mp (hj k)
  have ht (l q : Fin (p+1)) (hlq : l < q) : t l + 3*r ≤ t q := by
    have h' : (l.val:ℝ)+1 ≤ q.val := by exact_mod_cast (show l.val+1 ≤ q.val from hlq)
    unfold t
    nlinarith
  rcases lt_or_gt_of_ne hik with hk | hk
  · linarith [ht i k hk]
  · linarith [ht k i hk]

variable [MeasurableSpace X] {μ : Measure X}

theorem clear_circle (G : SphereArea μ d) (hr : 0 < r) (a : X) (b : Fin p → X) :
    ∃ t : ℝ, 0 < t ∧ t ≤ spanFactor p * r ∧ ∀ x, d a x = t → ∀ j, r ≤ d x (b j) := by
  obtain ⟨t,h₁,h₂,h₃⟩ := spare hr (d a ∘ b)
  refine ⟨t,h₁,h₂,?_⟩
  intro x hx j
  refine (h₃ j).trans (abs_le.mpr ?_)
  simp only [Function.comp_apply, ← hx]
  have h := G.triangle a (b j) x
  rw [G.symm (b j) x] at h
  constructor <;> linarith [G.triangle a x (b j)]

omit [MeasurableSpace X] in
theorem Apart.weaken {r t : ℝ} {A : Fin m → X} (ha : Apart d r A) (h : t ≤ r) :
    Apart d t A := fun i j hij ↦ h.trans (ha i j hij)

omit [MeasurableSpace X] in
theorem Apart.positive {A : Fin m → X} (ha : Apart d r A) (h : 0 < r) :
    Positive (matrix d A) := by
  intro i j hij
  rw [matrix,if_neg hij]
  exact h.trans_le (ha i j hij)

theorem Nearby.symm {A B : Fin m → X} (h : Nearby d r A B) (G : SphereArea μ d) :
    Nearby d r B A := fun i ↦ (G.symm _ _).le.trans (h i)

theorem Avoid.symm {A : Fin m → X} {B : Fin p → X} (h : Avoid d r A B) (G : SphereArea μ d) :
    Avoid d r B A := fun i j ↦ (h j i).trans (G.symm _ _).le

end Laughlin.Tracer

