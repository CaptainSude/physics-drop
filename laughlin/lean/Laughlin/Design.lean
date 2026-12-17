import Laughlin.Trajectory

/-!
# A uniform choice of lengths

A cap has radius βuℓ. Every application of the propagation estimate
uses separation at least a u in magnetic units. The coefficient C
is independent of electron number. We allow it to be increased to
include the first and second derivatives of the exchange protocol.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real

structure Design (m : ℕ) where
  β : ℝ
  pos : 0 < β
  small : 12*β ≤ 1
  sparse : (m:ℝ)*β^2 ≤ 1/64
  C : ℝ
  count : 8*(m:ℝ)+8 ≤ C
  width : 64/(compass m).ε ≤ C

namespace Design
variable {m n : ℕ} (Q : Design m) {K u ℓ : ℝ}

theorem exists_for (m : ℕ) {δ : ℝ} (hd : 0 < δ) (U : ℝ) :
    ∃ Q : Design m, 12*Q.β ≤ δ ∧ U ≤ Q.C := by
  let b := min (δ/12) (1/(12*(m+1:ℝ)))
  let C := max U (max (8*(m:ℝ)+8) (64/(compass m).ε))
  have hb : 0 < b := by unfold b; positivity
  have ht : 12*b ≤ δ := by linarith only [min_le_left (δ/12) (1/(12*(m+1:ℝ)))]
  have hh : b*(12*(m+1:ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hm := mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) m)
  have hl : 12*b ≤ 1 := by linarith only [hh,hm]
  have hs : (m:ℝ)*b^2 ≤ 1/64 := by
    linarith only [mul_le_mul_of_nonneg_right hh hb.le,hl,sq_nonneg b]
  exact ⟨⟨b,hb,hl,hs,C,le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _)⟩,ht,le_max_left _ _⟩

def a : ℝ := (compass m).ε / 64 * Q.β

theorem positive : 0 < Q.a := mul_pos (div_pos (compass m).pos (by norm_num)) Q.pos

theorem a_le : Q.a ≤ Q.β :=
  mul_le_of_le_one_left Q.pos.le (by linarith only [(compass m).small])

theorem large : 8 ≤ Q.C := by linarith only [Q.count,Nat.cast_nonneg (α := ℝ) m]

theorem ceiling : Q.β ≤ 1 := by linarith only [Q.small]

theorem growth (hu : 1 ≤ u) : Q.C ≤ Q.C*u^2 :=
  le_mul_of_one_le_right (by linarith only [Q.large]) (one_le_pow₀ hu)

theorem ready (h : active K Q.a m u) : 1 ≤ Q.β*u := by
  have hu := pos_of_mul_pos_right (zero_lt_one.trans_le h.1) Q.positive.le
  exact h.1.trans (mul_le_mul_of_nonneg_right Q.a_le hu.le)

theorem onset (h : active K Q.a m u) : 1 ≤ u := by
  have hu := pos_of_mul_pos_right (zero_lt_one.trans_le h.1) Q.positive.le
  exact (Q.ready h).trans (mul_le_of_le_one_left hu.le Q.ceiling)

def radius (u ℓ : ℝ) := Q.β*u*ℓ

theorem radial (hl : 0 < ℓ) : Q.radius u ℓ / ℓ = Q.β*u := mul_div_cancel_right₀ _ hl.ne'

theorem room (hk : 1 ≤ K) (h : active K Q.a m u) (hl : 0 < ℓ) :
    Room (compass m) (scale hk Q.a Q.C m u) ℓ (Q.radius u ℓ) (Q.a*u) := by
  refine ⟨?_,?_,h.1⟩
  · rw [geometry hk Q.large (Q.onset h)]
    exact Q.width.trans (Q.growth (Q.onset h))
  rw [Q.radial hl,a,mul_assoc]

end Design
end Laughlin.Transport
