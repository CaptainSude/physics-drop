import Laughlin.SwapStrips

/-! # Separating each ordered Taylor monomial -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {Z : Fin (k+1) → Ω × Ω → ℝ} {V : Ω × Ω → ℝ}
  {p : Fin k → Ω → Ω → Prop} {q : Fin k → Ω → Ω → Prop}

namespace Strips
variable (P : Strips p q F Z a b) (W : ∀ i, Window μ ν (p i) (q i) ε)
include P W

theorem monomial (hj : j < k) (w : Fin j → Fin (k+1)) :
    Integrable (monoTerm F Z w) (μ.prod ν) ∧
    |∫ z, monoTerm F Z w z ∂μ.prod ν| ≤ 3*ε*a^2*b^j := by
  obtain ⟨i,hi⟩ := empty_strip hj w
  obtain ⟨H,J,hH,odd,hJ,hF⟩ := P.base i
  let s := univ.filter (fun z ↦ w z < i.castSucc)
  let t := univ.filter (fun z ↦ ¬w z < i.castSucc)
  have hs (z) (hz : z ∈ s) := P.inside i (w z) (mem_filter.mp hz).2
  have ht (z) (hz : z ∈ t) := P.outside i (w z)
    (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hz).2) (Ne.symm (hi z)))
  let U x := H x * ∏ z ∈ s, Z (w z) x
  let V x := J x * ∏ z ∈ t, Z (w z) x
  have hb := zero_le_one.trans P.size
  have hu : Test (twice (p i)) (a*b^s.card) U :=
    hH.mul (Test.product (X := fun z ↦ Z (w z)) s hb (fun z hz ↦ (hs z hz).1))
  have hv : Test (twice (q i)) (a*b^t.card) V :=
    hJ.mul (Test.product (X := fun z ↦ Z (w z)) t hb ht)
  have hu' (x : Ω × Ω) : U x.swap = -U x := by
    unfold U
    rw [odd,neg_mul]
    exact congrArg (fun z ↦ -(H x*z)) (prod_congr rfl (fun z hz ↦ (hs z hz).2 x))
  have he : monoTerm F Z w = fun x ↦ U x * V x := by
    funext x
    unfold U V monoTerm s t
    rw [mul_mul_mul_comm (H x),prod_filter_mul_prod_filter_not,hF]
  rw [he]
  refine ⟨hu.pair hv _,((W i).split hu hu' hv).trans_eq ?_⟩
  have hc : s.card + t.card = j := by
    unfold s t
    rw [Finset.filter_card_add_filter_neg_card_eq_card,card_univ,Fintype.card_fin]
  rw [show b^j = b^s.card*b^t.card by rw [← pow_add,hc]]; ring

end Strips
end Laughlin.Swap

