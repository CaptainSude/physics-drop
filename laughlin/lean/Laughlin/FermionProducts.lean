import Laughlin.Signals
import Mathlib.Tactic.NoncommRing

/-!
# The graded product rule for the quadratic and quartic interactions

The anticommutator of two elementary fields at equal time is a
scalar, and hence commutes also with a third field at a different time.
All estimates use the operator norm.
-/
noncomputable section
namespace Laughlin.Transport
variable {R : Type*} [NormedRing R] {A B X Y : R} {a b c d : ℝ}

theorem plus_comm (A B : R) : plus A B = plus B A := add_comm ..

theorem swap (A B : R) : ‖minus A B‖ = ‖minus B A‖ := norm_sub_rev ..

theorem odd_rule (A B Y : R) :
    minus (A*B) Y = A * plus B Y - plus A Y * B := by
  unfold minus plus; noncomm_ring

theorem even_rule (A B Y : R) :
    minus (A*B) Y = A * minus B Y + minus A Y * B := by
  unfold minus; noncomm_ring

theorem both_rule (A B X Y : R) : plus (minus (A*B) X) Y =
    (A * plus (minus B X) Y - minus A Y * minus B X) +
      (minus A X * minus B Y + plus (minus A X) Y * B) := by
  unfold minus plus; noncomm_ring

theorem reduce_two (ha : plus A X * Y = Y * plus A X)
    (hb : plus B X * Y = Y * plus B X) :
    plus (minus (A*B) X) Y = plus A Y * plus B X - plus A X * plus B Y := by
  rw [odd_rule,plus,sub_mul,mul_sub,mul_assoc A,hb,← mul_assoc Y (plus A X),← ha]
  unfold plus; noncomm_ring

theorem product_bound (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖A*B‖ ≤ a*b :=
  (norm_mul_le ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem comm_bound (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b)
    (hx : ‖minus A X‖ ≤ c) (hy : ‖minus B X‖ ≤ d) :
    ‖minus (A*B) X‖ ≤ a*d+c*b := by
  rw [even_rule]
  exact (norm_add_le ..).trans (add_le_add (product_bound ha hy) (product_bound hx hb))

theorem quadratic (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hx : ‖plus A X‖ ≤ a) (hy : ‖plus B X‖ ≤ a) : ‖minus (A*B) X‖ ≤ 2*a := by
  rw [odd_rule]
  apply (norm_sub_le ..).trans
  exact (add_le_add (product_bound ha hy) (product_bound hx hb)).trans_eq (by ring)

/-- Local data for a term of the Hamiltonian relative to two probes.
The first probe X is at the same time as the factors. -/
structure Letter (X Y : R) (a b : ℝ) (A : R) : Prop where
  contraction : ‖A‖ ≤ 1
  equalTime : ‖plus A X‖ ≤ a
  unequalTime : ‖plus A Y‖ ≤ b
  central : plus A X * Y = Y * plus A X

structure Even (X Y : R) (a b : ℝ) (A : R) (size : ℝ) : Prop where
  contraction : ‖A‖ ≤ 1
  x : ‖minus A X‖ ≤ size*a
  y : ‖minus A Y‖ ≤ size*b
  derivative : ‖plus (minus A X) Y‖ ≤ size*(size-1)*a*b

theorem two_letters (ha : Letter X Y a b A) (hb : Letter X Y a b B) :
    Even X Y a b (A*B) 2 := by
  refine ⟨(product_bound ha.contraction hb.contraction).trans_eq (one_mul _),
    quadratic ha.contraction hb.contraction ha.equalTime hb.equalTime,
    quadratic ha.contraction hb.contraction ha.unequalTime hb.unequalTime,?_⟩
  rw [reduce_two ha.central hb.central]
  exact (norm_sub_le ..).trans ((add_le_add (product_bound ha.unequalTime hb.equalTime)
    (product_bound ha.equalTime hb.unequalTime)).trans_eq (by ring))

theorem combine (ha : Even X Y a b A c) (hb : Even X Y a b B d) :
    Even X Y a b (A*B) (c+d) := by
  refine ⟨(product_bound ha.contraction hb.contraction).trans_eq (one_mul _),
    (comm_bound ha.contraction hb.contraction ha.x hb.x).trans_eq (by ring),
    (comm_bound ha.contraction hb.contraction ha.y hb.y).trans_eq (by ring),?_⟩
  rw [both_rule]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) (norm_add_le ..)).trans
  apply (add_le_add
    (add_le_add (product_bound ha.contraction hb.derivative) (product_bound ha.y hb.x))
    (add_le_add (product_bound ha.x hb.y) (product_bound ha.derivative hb.contraction))).trans_eq
  ring

end Laughlin.Transport
