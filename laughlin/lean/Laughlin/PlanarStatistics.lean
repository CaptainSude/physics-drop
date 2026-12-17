import Laughlin.BargmannEquation
import Laughlin.MagneticEvolution

/-!
# The same real-time exchange law for the infinite plane and the sphere

The plane is the completed Gaussian space with all alternating degrees.
The initial vector in `Bargmann.records` is the normalized polynomial.
The proof does not require a gap in that Hilbert space.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Filter Real
open scoped Topology
variable {s : ℝ} {T : ℕ → ℝ}
  (hs : 0 < s) (clock : Tendsto T atTop atTop)

include hs

theorem planar_measured (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃! a, Bargmann.records n s t a := Bargmann.measured n hs ht


theorem planar_initial (n : ℕ) :
    ‖Bargmann.start (n+1) s‖ = 1 ∧
    Bargmann.hamiltonian n s 0 (Bargmann.start (n+1) s) = 0 := by
  obtain ⟨P,hP⟩ := planar_pool
  have hv := hP (n+1) (Nat.succ_pos n) (Bargmann.core _) (fun _ ha ↦ ha)
  refine ⟨Bargmann.normalized n hs,?_⟩
  rw [← Bargmann.start_eq n hs]
  exact (Bargmann.rotation n hs).zero hv hs 0

include clock

theorem plane :
    Tendsto (fun N ↦ Braid.phase (π*(s/2)) * Bargmann.amplitude N s (T N)) atTop
      (𝓝 (Braid.phase (π*Split.alpha s))) := by
  apply planar (x := fun N ↦ Bargmann.amplitude N s (T N)) hs clock
  filter_upwards [eventually_ge_atTop 1,clock.eventually (eventually_gt_atTop 0)]
    with N hn ht
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
  obtain ⟨u,hu,he⟩ := (Bargmann.equation n hs ht).mp (Bargmann.physical n hs ht)
  exact ⟨Bargmann.core _,fun _ ha ↦ ha,{
    E := Bargmann.H (n+1)
    chart := Bargmann.model n hs
    rotation := Bargmann.rotation n hs
    u := u
    solution := hu
  },he⟩

theorem agree {S : ℕ → ℝ} (slow : Tendsto S atTop atTop) :
    Tendsto (fun N ↦ Braid.phase (π*(s/2)) * Bargmann.amplitude N s (T N) -
      Lab.exchange (Split.radius N s) S N / Lab.control (Split.radius N s) 1 S N)
      atTop (𝓝 0) := by
  simpa only [sub_self] using (plane hs clock).sub (magnetic hs slow).2

end Laughlin.Statistics
