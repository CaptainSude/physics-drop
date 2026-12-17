import Laughlin.Annulus

/-!
# Replacing one close pair

An annulus avoiding every old label, including the midpoint, supplies
a new pair with the same midpoint. No previously safe label becomes
unsafe. All radii in this file are half-chords on the unit sphere.
-/
noncomputable section
namespace Laughlin.Jets
open Tracer Finset Real MeasureTheory

variable {X : Type*} {m : ℕ} {d : X → X → ℝ} {r : ℝ} {A B : Fin m → X}

/-- Ends of a diameter on a small circle. -/
def Opposite (d : X → X → ℝ) (c x y : X) (s : ℝ) :=
  0 ≤ s ∧ d c x = s ∧ d c y = s ∧ d x y = 2*s*√(1-s^2)

/-- Great-circle midpoints and continuation along meridians. -/
structure Meridians (d : X → X → ℝ) : Prop where
  mid : ∀ x y, d x y < 1 → ∃ c s, Opposite d c x y s ∧ s ≤ d x y
  ends : ∀ c s, 0 < s → s ≤ 1/2 → ∃ x y, Opposite d c x y s

def Safe (d : X → X → ℝ) (r : ℝ) (A : Fin m → X) (i : Fin m) :=
  ∀ j, i ≠ j → r ≤ d (A i) (A j)

open scoped Classical in
def unsafeLabels (d : X → X → ℝ) (r : ℝ) (A : Fin m → X) :=
  univ.filter (fun i ↦ ¬Safe d r A i)

theorem bad_iff {i : Fin m} : i ∈ unsafeLabels d r A ↔ ¬Safe d r A i := by
  classical
  simp [unsafeLabels]

theorem sqrt_floor {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ 1/2) : 1/2 ≤ √(1-s^2) := by
  exact Real.le_sqrt_of_sq_le (by nlinarith)

def Replace (d : X → X → ℝ) (r : ℝ) (A B : Fin m → X) :=
  ∃ (i j : Fin m) (c : X) (s t : ℝ), i ≠ j ∧
    (∀ l, l ≠ i → l ≠ j → A l = B l) ∧
    Opposite d c (A i) (A j) s ∧ Opposite d c (B i) (B j) t ∧
    s ≤ r ∧ t ≤ spanFactor (m+1)*r

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
include G

private theorem fewer {i j : Fin m} (hi : ¬Safe d r A i) (hB : Safe d r B i)
    (hB' : Safe d r B j) (same : ∀ l, l ≠ i → l ≠ j → A l = B l) :
    #(unsafeLabels d r B) < #(unsafeLabels d r A) := by
  apply card_lt_card
  refine ⟨?_,fun h ↦ (bad_iff.mp (h (bad_iff.mpr hi))) hB⟩
  intro l hl
  have h := bad_iff.mp hl
  have hli : l ≠ i := by rintro rfl; exact h hB
  have hlj : l ≠ j := by rintro rfl; exact h hB'
  apply bad_iff.mpr
  intro hs
  apply h
  intro p hp
  by_cases hpi : p = i
  · rw [hpi,G.symm]; exact hB _ hli.symm
  by_cases hpj : p = j
  · rw [hpj,G.symm]; exact hB' _ hlj.symm
  rw [← same l hli hlj,← same p hpi hpj]; exact hs p hp

theorem replace_bad (axes : Meridians d) (hr : 0 < r) (hu : spanFactor (m+1)*r ≤ 1/2)
    (hn : ¬Apart d r A) :
    ∃ B, Replace d r A B ∧ #(unsafeLabels d r B) < #(unsafeLabels d r A) := by
  unfold Apart at hn
  push_neg at hn
  obtain ⟨i,j,hij,hd⟩ := hn
  have hr' : r ≤ 1/2 := by
    apply le_trans _ hu
    exact le_mul_of_one_le_left hr.le (by unfold spanFactor; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨c,s,hs,hs'⟩ := axes.mid _ _ (show d (A i) (A j) < 1 by linarith)
  obtain ⟨t,ht,ht',hc⟩ := clear_circle G hr c (Fin.cons c A)
  obtain ⟨x,y,hxy⟩ := axes.ends c t ht (ht'.trans hu)
  have freeX := hc x hxy.2.1
  have freeY := hc y hxy.2.2.1
  have hrt : r ≤ t := by simpa [G.symm x c,hxy.2.1] using freeX 0
  have hsep : r ≤ d x y := by
    rw [hxy.2.2.2]
    nlinarith [sqrt_floor ht.le (ht'.trans hu)]
  let B := Function.update (Function.update A i x) j y
  have hi : B i = x := by simp [B,hij]
  have hj : B j = y := by simp [B]
  have same (l) (h₁ : l ≠ i) (h₂ : l ≠ j) : A l = B l := by simp [B,h₁,h₂]
  refine ⟨B,⟨i,j,c,s,t,hij,same,hs,by rw [hi,hj]; exact hxy,hs'.trans hd.le,ht'⟩,?_⟩
  apply fewer G (i := i) (j := j) (fun h ↦ (not_lt.mpr (h j hij)) hd) _ _ same
  · intro l hl
    rw [hi]
    by_cases h : l = j
    · rw [h,hj]; exact hsep
    rw [← same l hl.symm h]
    simpa using freeX l.succ
  intro l hl
  rw [hj]
  by_cases h : l = i
  · rw [h,hi,G.symm]; exact hsep
  rw [← same l h hl.symm]
  simpa using freeY l.succ

end Laughlin.Jets

