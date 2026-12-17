import Laughlin.PairMove
import Laughlin.Midpoint

/-!
# Uniform gap for the compressed Hamiltonian

Induction is on the number of unsafe labels. The constants grow very
quickly with m but have no dependence on N or the collision pattern.
-/
noncomputable section
open Finset Real MeasureTheory
namespace Laughlin.Jets
open Tracer

def steps (U K : ℝ) : ℕ → ℝ
  | 0 => K
  | l+1 => let H := steps U K l
           PairChart.nextCost U H (Classical.choose (pick_cutoff U H))

theorem steps_ge {K : ℝ} (hk : 0 ≤ K) (U l) : K ≤ steps U K l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact ih.trans (PairChart.next_ge (hk.trans ih) _ _)

def extent (m : ℕ) (R : ℝ) := 2*√(2*(3+(m:ℝ)))*(spanFactor (m+1)*R)

variable {X E Y : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {m N : ℕ} {ℓ R K : ℝ}

/-- Coordinates for pairs symmetric about a common centre. The equations
relating the zeros to their half-chords are stereographic projection
in the scaled variable ζ = √(2q) w. -/
def Charts (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (D : (Fin m → X) → E →ₗ[ℝ] Y) :=
  ∀ A B i j, i ≠ j → (∀ l, l ≠ i → l ≠ j → A l = B l) →
  ∀ c s t, Opposite d c (A i) (A j) s → Opposite d c (B i) (B j) t →
    s ≤ 1/2 → t ≤ 1/2 →
    ∃ P : PairChart μ (D B) (D A), P.q = Chart.flux N m ∧ P.S = 2*P.q ∧
      ‖P.a‖ * √(1-s^2) = √P.S * s ∧ ‖P.b‖ * √(1-t^2) = √P.S * t

private theorem small_chart (hℓ : 0 < ℓ) (hN : (N:ℝ)*ℓ^2 = 1)
    (hR : 0 < R) (hu : spanFactor (m+1)*(R*ℓ) ≤ 1/2)
    {s S : ℝ} {z : ℂ} (hs : 0 ≤ s) (hs' : s ≤ spanFactor (m+1)*(R*ℓ))
    (hS : S = 2*(Chart.flux N m : ℝ)) (hz : ‖z‖*√(1-s^2) = √S*s) :
    ‖z‖ ≤ extent m R := by
  have hn : 1 ≤ N := by
    by_contra! h
    have : N = 0 := by omega
    simp [this] at hN
  have hf : Chart.flux N m ≤ (3+m)*N := by
    unfold Chart.flux
    have := Nat.le_mul_of_pos_right m hn
    rw [add_mul]
    omega
  have hq : S * ℓ^2 ≤ 2*(3+(m:ℝ)) := by
    have hc : (Chart.flux N m : ℝ) ≤ (3+(m:ℝ))*N := by exact_mod_cast hf
    rw [hS]
    calc
      _ ≤ 2*((3+(m:ℝ))*N) * ℓ^2 := by gcongr
      _ = _ := by rw [mul_assoc,mul_assoc,hN]; ring
  have hw : √S*ℓ ≤ √(2*(3+(m:ℝ))) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by rw [hS]; positivity)]
    exact hq
  have hv := spanFactor_pos (m+1)
  calc
    _ ≤ 2 * (√S * s) := by
      rw [← hz]
      nlinarith [mul_le_mul_of_nonneg_left (sqrt_floor hs (hs'.trans hu)) (norm_nonneg z)]
    _ ≤ 2 * (√S * (spanFactor (m+1)*(R*ℓ))) := by gcongr
    _ = 2*(√S*ℓ)*(spanFactor (m+1)*R) := by ring
    _ ≤ _ := by unfold extent; gcongr

variable {D : (Fin m → X) → E →ₗ[ℝ] Y} (G : SphereArea μ d) (axes : Meridians d)
  (models : Charts μ d N D)
  (hℓ : 0 < ℓ) (hN : (N:ℝ)*ℓ^2 = 1)
  (hR : 0 < R) (hu : spanFactor (m+1)*(R*ℓ) ≤ 1/2)
  (hk : 0 ≤ K) (far : ∀ A, Apart d (R*ℓ) A → Lower (D A) K)

include G axes models hℓ hN hR hu hk far

private theorem cluster_induction (l : ℕ) (A)
    (h : #(unsafeLabels d (R*ℓ) A) ≤ l) :
    Lower (D A) (steps (extent m R) K l) := by
  induction l generalizing A with
  | zero =>
    apply far
    intro i
    change Safe d (R*ℓ) A i
    by_contra h'
    have := card_pos.mpr ⟨i,bad_iff.mpr h'⟩
    omega
  | succ l ih =>
    by_cases ha : Apart d (R*ℓ) A
    · exact (far A ha).weaken (steps_ge hk ..)
    obtain ⟨B,⟨i,j,c,s,t,hij,same,hs,ht,hs',ht'⟩,hb⟩ :=
      replace_bad G axes (mul_pos hR hℓ) hu ha
    have hs'' : s ≤ spanFactor (m+1)*(R*ℓ) := hs'.trans
      (le_mul_of_one_le_left (mul_pos hR hℓ).le
        (by unfold spanFactor; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))
    obtain ⟨P,hq,hS,h₁,h₂⟩ := models A B i j hij same c s t hs ht
      (hs''.trans hu) (ht'.trans hu)
    rw [hq] at hS
    have hB := ih B (by omega)
    have hx := hk.trans (steps_ge hk (extent m R) l)
    exact P.transfer (small_chart hℓ hN hR hu hs.1 hs'' hS h₁)
      (small_chart hℓ hN hR hu ht.1 ht' hS h₂)
      hx hB (Classical.choose_spec (pick_cutoff (extent m R) _))

theorem compressed (A : Fin m → X) : Lower (D A) (steps (extent m R) K m) := by
  apply cluster_induction G axes models hℓ hN hR hu hk far
  exact (card_le_univ _).trans (Fintype.card_fin _).le

end Laughlin.Jets

