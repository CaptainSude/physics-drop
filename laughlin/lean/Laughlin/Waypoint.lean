import Laughlin.Narrow

/-! # A common waypoint for two clear endpoints -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Set Finset
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def good (B : Axes μ d R) (C : Compass m) (A : Fin m → X) (a b : X) :=
  0 < d a b ∧ d a b ≤ 15/16 ∧ ∀ i, C.ε ≤ ‖direction B a b - direction B a (A i)‖

def blocked (B : Axes μ d R) (C : Compass m) (A : Fin m → X) (a : X) :=
  (cap d a (1/4) ∪ (cap d a (15/16))ᶜ) ∪ ⋃ i, narrow B a (direction B a (A i)) C.ε

theorem good_of_outside {C : Compass m} {a b : X} (hb : b ∉ blocked B C A a) :
    good B C A a b := by
  have h : 1/4 < d a b := lt_of_not_ge fun he ↦ hb (Or.inl (Or.inl he))
  have ht : d a b ≤ 15/16 := by
    by_contra ht
    exact hb (Or.inl (Or.inr ht))
  have hp : 0 < d a b := by linarith only [h]
  refine ⟨hp,ht,fun i ↦ le_of_not_gt fun he ↦ ?_⟩
  exact hb (Or.inr (Set.mem_iUnion.mpr ⟨i,hp,by linarith only [ht],he⟩))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem blocked_small (B : Axes μ d R) (C : Compass m) (A : Fin m → X) (a : X) :
    μ.real (blocked B C A a) ≤ 1/3 := by
  have hc (u : ℝ) (hu : 0 < u) (hl : u ≤ 1) : μ.real (cap d a u) = u^2 :=
    B.area.cap a u hu hl
  let S (i) := narrow B a (direction B a (A i)) C.ε
  have hs (i) : μ.real (S i) ≤ 1 / ((8*m+1:ℕ):ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact narrow_mass B C _ _
  have hu := (measureReal_iUnion_fintype_le (μ := μ) S).trans
    (sum_le_sum fun i _ ↦ hs i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have hv : μ.real (⋃ i, S i) ≤ 1/8 := by
    refine hu.trans ?_
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num),div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    push_cast; linarith
  unfold blocked
  refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) hv).trans ?_)
  rw [measureReal_compl (cap_meas B.area _ _),measureReal_univ_eq_one,
    hc _ (by norm_num) (by norm_num),hc _ (by norm_num) (by norm_num)]
  norm_num

theorem waypoint (B : Axes μ d R) (C : Compass m) (A : Fin m → X) (x y : X) :
    ∃ b, good B C A x b ∧ good B C A y b := by
  have he := (measureReal_union_le (μ := μ) _ _).trans
    (add_le_add (blocked_small B C A x) (blocked_small B C A y))
  by_contra hn
  have ht : (Set.univ : Set X) ⊆ blocked B C A x ∪ blocked B C A y := by
    intro b _
    by_contra hb
    exact hn ⟨b,good_of_outside (fun h ↦ hb (Or.inl h)),
      good_of_outside (fun h ↦ hb (Or.inr h))⟩
  have h := (measureReal_mono ht).trans he
  rw [measureReal_univ_eq_one] at h
  norm_num at h

end Laughlin.Sphere
