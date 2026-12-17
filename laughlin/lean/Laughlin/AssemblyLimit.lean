import Laughlin.AssemblyRun

/-! # Exchange from microscopic data with a common single-pin constant -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics Braid Filter Real
open scoped RealInnerProductSpace Topology

def Runs (r b K : ℝ) (T : ℕ → ℝ) (x y : ℕ → ℂ) :=
  ∀ᶠ n : ℕ in atTop,
    ∃ (e : Run n (Braid.exchange r) K (T (n+2)))
      (c : Run n (control r b) K (T (n+2))),
      x (n+2) = e.amplitude ∧ y (n+2) = c.amplitude

namespace Runs
attribute [local instance] Run.normed Run.inner Run.finite Run.fin Run.zero
  Run.measX Run.measΘ Run.probX Run.probΘ
variable {r b K : ℝ} {T : ℕ → ℝ} {x y : ℕ → ℂ}
  (H : Runs r b K T x y) (hr : 0 < r) (hb : r < b)
  (clock : Tendsto (fun n : ℕ ↦ (n:ℝ)/T n) atTop (𝓝 0))
include H

theorem cost : 1 ≤ K := by
  obtain ⟨_,e,_⟩ := H.exists
  exact e.single.one_le

include hr hb

theorem protocol : Protocol r b K T x y := by
  filter_upwards [H] with n hn
  obtain ⟨e,c,he,hc⟩ := hn
  exact ⟨e.experiment (exchange_track hr hb),c.experiment (control_track hr hb),he,hc⟩

include clock

theorem accuracy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, 1/2 ≤ ‖y n‖ ∧
      ‖x n / y n - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
        C * (n/T n + exp (-c * √n)) :=
  (H.protocol hr hb).accuracy hr hb H.cost clock

theorem exchange :
    Tendsto (fun n ↦ x n / y n) atTop (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) :=
  (H.protocol hr hb).exchange hr hb H.cost clock

end Runs
end Laughlin.Transport.Assembly
