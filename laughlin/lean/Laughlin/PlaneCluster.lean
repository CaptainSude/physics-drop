import Laughlin.PlaneLocal

/-! # A volume-independent estimate of the connected pair function -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

variable {c : ℝ} {G : Fluid m}

theorem compare_product {a' b' : ℝ} (ha : |a-a'| ≤ P.e (k+1))
    (hb : |b-b'| ≤ P.e (k+1)) (he : |b| ≤ 1) (hf : |a'| ≤ 1) :
    |a*b-a'*b'| ≤ P.e k := by
  rw [show a*b-a'*b' = (a-a')*b + a'*(b-b') by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) he).trans ha)
    ((mul_le_of_le_one_left (abs_nonneg _) hf).trans hb)).trans (P.two _)

theorem conn_bound {a' b' x' : ℝ} (ha : |a-a'| ≤ P.e (k+2))
    (hb : |b-b'| ≤ P.e (k+2)) (he : |b| ≤ 1) (hf : |a'| ≤ 1)
    (hh : |x-x'| ≤ P.e (k+2)) :
    |(x-a*b)-(x'-a'*b')| ≤ P.e k := by
  rw [show x-a*b-(x'-a'*b') = x-x'-(a*b-a'*b') by ring]
  exact (abs_sub ..).trans ((add_le_add (hh.trans (P.weaker (Nat.le_succ _)))
    (compare_product ha hb he hf)).trans (P.two k))

namespace Windows
variable (W : Windows G a b c i) (hj : i ≤ j) (hn : level j ≤ n)
  (hA : Inside b n A) (hz : ‖z‖ ≤ rim b n)
include W hj hn hA hz

theorem ring_bound (hl : short a j ≤ dist w z) (hr : dist w z ≤ length a j/4) :
    |G.conn n A z w| ≤ (zoom c j).e 60 := by
  let J := cropped (length a j) (chart z A)
  have he : Fits (rim b (level j)) 0 1 J := W.slow.recenter hj (chart z A)
  have hu : Inside b (level j) J := by simpa only [to_origin] using he.2.2
  have ht := (W.split j hj _ le_rfl (level_mono (Nat.le_succ j)) _ hu 0 he.1 (w-z)
    (by simpa only [dist_zero_right,← dist_eq_norm] using hl)).some.close
  have hd := conn_bound (P := zoom c j) (k := 126) (W.recenter hj hn hA hz)
    (W.second hj hn hA hz hr) (G.one _ _ _) (G.one _ _ _) (W.both hj hn hA hz hr)
  have hh := abs_sub_le (G.conn n A z w) (G.conn (level j) J 0 (w-z)) 0
  rw [sub_zero,sub_zero] at hh
  apply hh.trans
  exact (add_le_add (hd.trans ((zoom c j).weaker (by decide : 61 ≤ 126))) ht).trans
    ((zoom c j).two 60)

omit hn in
theorem annulus (hk : j ≤ k) (hN : level k ≤ n)
    (hl : short a j ≤ dist w z) (hr : dist w z ≤ short a k) :
    (1+dist w z)^4 * |G.conn n A z w| ≤ (zoom c j).e 56 := by
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := in_band W.slow.opening.le (W.start.trans hj) hk hl hr
  have he := W.ring_bound (hj.trans h₁) ((level_mono h₂).trans hN) hA hz h₃ h₄
  have hu : 1+dist w z ≤ (zoom c l).B :=
    (add_le_add le_rfl (h₄.trans (by linarith only [W.slow.room (hj.trans h₁)]))).trans
      (W.room l (hj.trans h₁))
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hu 4) he (abs_nonneg _)
    (by positivity)).trans
  exact ((zoom c l).cancel 4 56).trans_le (W.slow.antitone hj h₁ _)

end Windows
end Laughlin.Plane

