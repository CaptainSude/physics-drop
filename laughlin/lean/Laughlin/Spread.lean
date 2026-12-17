import Laughlin.Annulus

/-!
# Separating an arbitrary list of holes

A displacement of at most U magnetic lengths per label suffices.
Its cost in the upper comparison is at most 2m U² in the logarithm.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Laughlin.Tracer.Plasma

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {m p N : ℕ} {r D : ℝ}

theorem log_cost {t D : ℝ} (ht : 0 < t) (h : t ≤ D) (hD : D ≤ 1/2) :
    -(2*D^2) ≤ log (1-t^2) := by
  have hd : t^2 ≤ D^2 := by gcongr
  have hh : D^2 ≤ 1/4 := by nlinarith
  have hw : 0 < 1-t^2 := by linarith
  have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hw)
  rw [log_inv] at hv
  have h' : (1-t^2)⁻¹ ≤ 1+2*D^2 := by
    rw [inv_le_iff_one_le_mul₀ hw]
    nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ D^2)]
  linarith

variable (G : SphereArea μ d) (ringData : Rings d)
include G ringData

theorem rotate (N : ℕ) (A : Fin m → X) (i : Fin m) (F : Fin p → X)
    (hr : 0 < r) (hD : spanFactor (m+p) * r ≤ D) (hsmall : D ≤ 1/2) :
    ∃ x, d (A i) x ≤ D ∧ (∀ j, r ≤ d x (A j)) ∧ (∀ j, r ≤ d x (F j)) ∧
      log (Z μ d N A) ≤ log (Z μ d N (Function.update A i x)) + 2*N*D^2 := by
  obtain ⟨t,ht,h,clear⟩ := clear_circle G hr (A i) (Fin.append A F)
  have htD := h.trans hD
  obtain ⟨B⟩ := ringData (A i) t ht (by linarith)
  have h₀ : 0 < 1-t^2 := by nlinarith
  obtain ⟨x,hx,he⟩ := RingAt.choose_rotation G N A i B (by linarith)
  refine ⟨x,hx.le.trans htD,fun j ↦ ?_,fun j ↦ ?_,?_⟩
  · simpa using clear _ hx (Fin.castAdd p j)
  · simpa using clear _ hx (Fin.natAdd m j)
  have hl := log_le_log (mul_pos (pow_pos h₀ _) (Z_pos G N A)) he
  rw [log_mul (pow_pos h₀ _).ne' (Z_pos G _ _).ne', log_pow] at hl
  linarith only [hl, mul_le_mul_of_nonneg_left (log_cost ht htD hsmall) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem spread_part (N : ℕ) (A : Fin m → X) (F : Fin p → X)
    (hr : 0 < r) (hD : spanFactor (m+p) * r ≤ D) (hsmall : D ≤ 1/2)
    (I : Finset (Fin m)) :
    ∃ B, (∀ i ∉ I, B i = A i) ∧ Nearby d D A B ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → r ≤ d (B i) (B j)) ∧
      (∀ i ∈ I, ∀ j, r ≤ d (B i) (F j)) ∧
      log (Z μ d N A) ≤ log (Z μ d N B) + #I * (2*N*D^2) := by
  induction I using Finset.induction_on with
  | empty =>
    have h₀ := (mul_pos (spanFactor_pos _) hr).le.trans hD
    exact ⟨A, by simp, fun i ↦ by simpa [G.self] using h₀,by simp,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨B,hb,hn,hsep,hf,hz⟩ := ih
    obtain ⟨x,hx,ha,hf',hz'⟩ := rotate G ringData N B i F hr hD hsmall
    refine ⟨Function.update B i x,?_,?_,?_,?_,?_⟩
    · intro j hj
      rw [mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1,hb j hj.2]
    · intro j
      by_cases h : j = i
      · rw [h,Function.update_self,← hb i hi]; exact hx
      · rw [Function.update_of_ne h]; exact hn j
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl | hj
      · rw [Function.update_self, Function.update_of_ne hjk.symm]
        exact ha _
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [Function.update_of_ne hji]
      rcases mem_insert.mp hk with rfl | hk
      · rw [Function.update_self,G.symm]; exact ha _
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        exact hsep j hj k hk hjk
    · intro j hj k
      rcases mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]; exact hf' k
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hf j hj k
    · rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [hz,hz']

theorem spread (N : ℕ) (A : Fin m → X) (F : Fin p → X)
    (hr : 0 < r) (hD : spanFactor (m+p) * r ≤ D) (hsmall : D ≤ 1/2) :
    ∃ B, Nearby d D A B ∧ Apart d r B ∧ Avoid d r B F ∧
      log (Z μ d N A) ≤ log (Z μ d N B) + m * (2*N*D^2) := by
  obtain ⟨B,_,hn,hsep,hf,hz⟩ := spread_part G ringData N A F hr hD hsmall univ
  rw [card_univ,Fintype.card_fin] at hz
  exact ⟨B,hn,fun i j ↦ hsep i (mem_univ i) j (mem_univ j),
    fun i ↦ hf i (mem_univ i),hz⟩

end Laughlin.Tracer.Plasma

