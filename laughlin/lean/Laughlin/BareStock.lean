import Laughlin.BareComparison

/-! # Constructing the two observables at every sufficiently large size -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics Braid Filter Real
open scoped RealInnerProductSpace Topology

attribute [local instance] Sample.normed Sample.inner Sample.finite
  Sample.measX Sample.measΘ Sample.probX Sample.probΘ

/-- A static representation at each sufficiently large size, with one
common constant in the one-orbital inequality. -/
structure Stock (m : ℕ) (K : ℝ) where
  start : ℕ
  system : ∀ N, start ≤ N → Sample N m
  single : ∀ N h, Single (system N h).T K

namespace Stock
variable {r b K : ℝ} {T : ℕ → ℝ} {z v : ℝ → Config 2}
  (U : Stock 2 K) (hr : 0 < r) (hb : r < b)

/-- Values off the tail of the theorem are set to zero. -/
def output (track : Track r b z v) (T : ℕ → ℝ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | n+2 => if h : U.start ≤ n+2 ∧ 0 < T (n+2) then
      (U.system (n+2) h.1).reading (U.single _ h.1) track h.2 else 0

theorem records (track : Track r b z v) (n : ℕ) (h : U.start ≤ n+2) (ht : 0 < T (n+2)) :
    (U.system (n+2) h).record z (T (n+2)) (U.output track T (n+2)) := by
  rw [output,dif_pos (And.intro h ht)]
  exact (U.system _ h).observes (U.single _ h) track ht

def exchanged (hr : 0 < r) (hb : r < b) := U.output (exchange_track hr hb)
def controlled (hr : 0 < r) (hb : r < b) := U.output (control_track hr hb)

variable (positive : ∀ᶠ N in atTop, 0 < T N)
  (clock : Tendsto (fun n : ℕ ↦ (n:ℝ)/T n) atTop (𝓝 0))
include positive

theorem experiment :
    Comparison r b K T (U.exchanged hr hb T) (U.controlled hr hb T) := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp positive
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop U.start] with n h hn
  have ht := h₀ (n+2) (by omega)
  have hs : U.start ≤ n+2 := by omega
  exact ⟨ht,U.system _ hs,U.single _ hs,
    U.records (exchange_track hr hb) n hs ht,U.records (control_track hr hb) n hs ht⟩

include clock

theorem accuracy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, 1/2 ≤ ‖U.controlled hr hb T n‖ ∧
      ‖U.exchanged hr hb T n / U.controlled hr hb T n - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
        C * (n/T n + exp (-c * √n)) :=
  (U.experiment hr hb positive).accuracy hr hb clock

theorem exchange :
    Tendsto (fun n ↦ U.exchanged hr hb T n / U.controlled hr hb T n) atTop
      (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) :=
  (U.experiment hr hb positive).exchange hr hb clock

end Stock
end Laughlin.Transport.Assembly
