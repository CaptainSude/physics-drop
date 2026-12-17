import Laughlin.Routes
import Laughlin.Spread

/-!
# Moving all labels and choosing a separated intermediate list
-/
noncomputable section
open MeasureTheory Real Finset
namespace Laughlin.Tracer

variable {X : Type*} {m : ℕ} {d : X → X → ℝ} {A B : Fin m → X}
  {r D E : ℝ} {F : (Fin m → X) → ℝ} {R : Routes d}

def switchAt (A B : Fin m → X) (I : Finset (Fin m)) (k : Fin m) :=
  if k ∈ I then B k else A k

def routeCost (m : ℕ) := (m:ℝ) * 3^m * 10

theorem routeCost_nn (m : ℕ) : 0 ≤ routeCost m := by unfold routeCost; positivity

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
include G

theorem switch_apart (hA : Apart d r A) (hB : Apart d r B) (h : Avoid d r A B)
    (I : Finset (Fin m)) : Apart d r (switchAt A B I) := by
  intro i j hij
  unfold switchAt
  split <;> split
  · exact hB _ _ hij
  · exact h.symm G _ _
  · exact h _ _
  · exact hA _ _ hij

theorem relocate (hC : Controls R F r E) (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ E)
    (hA : Apart d (2*r) A) (hB : Apart d (2*r) B) (h : Avoid d (2*r) A B)
    (hd : Nearby d D A B) (hrD : r ≤ D) :
    |F A - F B| ≤ routeCost m * D * E := by
  let K := (3:ℝ)^m * (10*D*E)
  have step (I : Finset (Fin m)) : |F A - F (switchAt A B I)| ≤ I.card*K := by
    induction I using Finset.induction_on with
    | empty =>
      rw [show switchAt A B ∅ = A by ext; simp [switchAt]]
      simp
    | @insert i I hi ih =>
      let Y := switchAt A B I
      have hY : Apart d (2*r) Y := switch_apart G hA hB h I
      have hs : stationary d (2*r) Y i := fun j k _ _ hjk ↦ hY j k hjk
      have hy : Y i = A i := if_neg hi
      have hx : clearOf d r Y i (A i) := by
        rw [← hy]
        exact fun j hj ↦ hY.weaken (by linarith : r ≤ 2*r) _ _ hj.symm
      have hz : clearOf d r Y i (B i) := by
        intro j hj
        change r ≤ d (B i) (if j ∈ I then B j else A j)
        split
        · exact hB.weaken (by linarith : r ≤ 2*r) _ _ hj.symm
        · exact (by linarith : r ≤ 2*r).trans (h.symm G _ _)
      have h₁ : Function.update Y i (A i) = Y := by rw [← hy]; simp
      have h₂ : Function.update Y i (B i) = switchAt A B (insert i I) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [switchAt]
        · simp [hj,Y,switchAt,Function.update_of_ne]
      have ho := one_move G hC hs hr hr' he hx hz (hd i) hrD
      rw [h₁,h₂] at ho
      refine (abs_sub_le _ (F Y) _).trans ((add_le_add ih ho).trans ?_)
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have hfin := step univ
  rw [show switchAt A B univ = B by ext; simp [switchAt],card_univ,Fintype.card_fin] at hfin
  refine hfin.trans (le_of_eq ?_)
  unfold routeCost K; ring

/-- The radius budget accommodates all old positions, all reference
positions and all destinations chosen previously. -/
def factor (m : ℕ) := 4*spanFactor (m+(m+m))

omit G [MeasurableSpace X] in
theorem factor_ge (m : ℕ) : 1 ≤ factor m := by
  unfold factor spanFactor
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

open Plasma

theorem intermediate [IsProbabilityMeasure μ] (ringData : Rings d) (A B : Fin m → X)
    (hr : 0 < r) (h : factor m*r ≤ 1/2) :
    ∃ Y, Apart d (4*r) Y ∧ Avoid d (2*r) A Y ∧ Avoid d (2*r) B Y ∧
      Nearby d (factor m*r) A Y := by
  obtain ⟨Y,hn,ha,hf,_⟩ := spread G ringData 0 A (Fin.append A B)
    (show 0 < 4*r by positivity) (D := factor m*r) (le_of_eq (by unfold factor; ring)) h
  have h' : 2*r ≤ 4*r := by linarith
  refine ⟨Y,ha,?_,?_,hn⟩
  · intro i j
    have ht := hf.symm G (Fin.castAdd m i) j
    rw [Fin.append_left] at ht; exact h'.trans ht
  · intro i j
    have ht := hf.symm G (Fin.natAdd m i) j
    rw [Fin.append_right] at ht; exact h'.trans ht

end Laughlin.Tracer

