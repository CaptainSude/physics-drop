import Laughlin.LiebRobinson

/-!
# Propagation from an arbitrary even observable

The equal-time anticommutator of two fields is central. This gives a
product estimate for the commutator with a third, even observable.
That observable may depend on the entire configuration in a region.
-/
noncomputable section
namespace Laughlin.Bulk
open Transport

variable {R I : Type*} [NormedRing R] {A B X Y : R} {a b : ℝ}

theorem two (h : plus A X * Y = Y * plus A X)
    (k : plus B X * Y = Y * plus B X)
    (hx : ‖plus A X‖ ≤ a) (hx' : ‖plus B X‖ ≤ a)
    (hy : ‖minus A Y‖ ≤ b) (hy' : ‖minus B Y‖ ≤ b) :
    ‖minus (minus (A*B) X) Y‖ ≤ 2*a*b := by
  have he : minus (minus (A*B) X) Y =
      minus A Y * plus B X - plus A X * minus B Y := by
    rw [odd_rule,minus,sub_mul,mul_sub,mul_assoc A,k,← mul_assoc Y (plus A X),← h]
    unfold minus plus
    noncomm_ring
  rw [he]
  exact (norm_sub_le _ _).trans
    ((add_le_add (product_bound hy hx') (product_bound hx hy')).trans_eq (by ring))

theorem four (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hx : ‖minus A X‖ ≤ 2*a) (hx' : ‖minus B X‖ ≤ 2*a)
    (hy : ‖minus A Y‖ ≤ 2*b) (hy' : ‖minus B Y‖ ≤ 2*b)
    (hd : ‖minus (minus A X) Y‖ ≤ 2*a*b) (hd' : ‖minus (minus B X) Y‖ ≤ 2*a*b) :
    ‖minus (minus (A*B) X) Y‖ ≤ 12*a*b := by
  rw [even_rule,show minus (A * minus B X + minus A X * B) Y =
    minus (A * minus B X) Y + minus (minus A X * B) Y by unfold minus; noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (comm_bound ha hx' hy hd')
    (comm_bound hx hb hd hy')).trans_eq (by ring))

theorem word {f : I → R} {p : I → Prop} (h : Word f p A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : ∀ i, p i → ‖f i‖ ≤ 1) (he : ∀ i, p i → ‖plus (f i) X‖ ≤ a)
    (hc : ∀ i, p i → plus (f i) X * Y = Y * plus (f i) X)
    (hu : ∀ i, p i → ‖minus (f i) Y‖ ≤ b) :
    ‖minus (minus A X) Y‖ ≤ 12*a*b := by
  have ht i j hi hj := two (hc i hi) (hc j hj) (he i hi) (he j hj) (hu i hi) (hu j hj)
  have hp i j hi hj := quadratic (hn i hi) (hn j hj) (he i hi) (he j hj)
  have hq (i j) (hi : p i) (hj : p j) : ‖minus (f i*f j) Y‖ ≤ 2*b :=
    (comm_bound (hn i hi) (hn j hj) (hu i hi) (hu j hj)).trans_eq (by ring)
  have hz (i j) (hi : p i) (hj : p j) : ‖f i * f j‖ ≤ 1 :=
    (product_bound (hn i hi) (hn j hj)).trans_eq (one_mul _)
  cases h with
  | two hi hj => linarith only [ht _ _ hi hj,mul_nonneg ha hb]
  | four hi hj hk hl =>
    exact four (hz _ _ hi hj) (hz _ _ hk hl) (hp _ _ hi hj) (hp _ _ hk hl)
      (hq _ _ hi hj) (hq _ _ hk hl) (ht _ _ hi hj) (ht _ _ hk hl)

end Laughlin.Bulk

