import Laughlin.PaceReading

/-! # The finite phase estimate with independent clocks in the two trials -/
noncomputable section
namespace Laughlin
open Dynamics Set Braid Real Filter
attribute [local instance] Run.normed Run.inner Run.finite
variable {n : ℕ} {s : Scale} {z v : ℝ → Chart.Config 2}
  {f g : ℝ → ℝ} {r b A B K T : ℝ} {d : Direction}

theorem timed_estimate (hr : 0 < r) (hb : r < b)
    (e : Run n s (exchange r) (exchangeV r) K (A*√n) (A*n) T)
    (c : Run n s (control r b) (controlV r) K (A*√n) (A*n) T)
    (ha : 0 ≤ A) (hn : 1 ≤ (n:ℝ)) (pe : Pace B f) (pc : Pace B g)
    (hf : d.endpoints f) (hg : d.endpoints g)
    (small : s.e 9 ≤ 1/16)
    (slow : timeCost (cost K 2) (dilation B A) * (n/T) ≤ 1/2) :
    1/2 ≤ ‖c.timed pc.toTiming‖ ∧
    ‖e.timed pe.toTiming / c.timed pc.toTiming - d.target‖ ≤
      4 * timeCost (cost K 2) (dilation B A) * (n/T) + 2*s.e 26 := by
  have pair : Braid.Pair n s r b e.F.berry c.F.berry :=
    ⟨hr,hb,small,e.realized_at,c.realized_at,
      e.F.cont.intervalIntegrable _ _,c.F.cont.intervalIntegrable _ _⟩
  have h := pair.amplitudes (e.timing ha hn pe hf) (c.timing ha hn pc hg) slow
  rwa [d.norm,d.quotient,← mul_assoc] at h

end Laughlin
