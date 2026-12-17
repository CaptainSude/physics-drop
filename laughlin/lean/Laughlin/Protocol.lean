import Laughlin.Gauge

/-!
# The microscopic two-experiment protocol

The same instantaneous data must account for the kinetic response, the
state, the generator of Schrödinger evolution, and the chart computation.
In particular the adiabatic estimate is derived from the one-pin input.
There is no hypothesis comparing the return amplitudes of the two runs.
-/

noncomputable section
open scoped RealInnerProductSpace
open MeasureTheory Set Real
namespace Laughlin
open Chart Dynamics Braid

attribute [local instance] Snapshot.measX Snapshot.measΘ
  Snapshot.zeroA Snapshot.zeroB Snapshot.finA Snapshot.finB

/-- A smooth path of two coherent pins. M and L bound the first and second
derivatives of the Hamiltonian. The first-variation data are in Snapshot.
The spectral resolution and the dynamics must realize the same energy. -/
structure Run (n : ℕ) (s : Scale) (z v : ℝ → Config 2) (K M L T : ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  A : Motion E
  F : Frame A
  S : A.Evolution T
  D : ∀ t ∈ Icc (0:ℝ) 1, Snapshot E n 2 s (z t) (v t)
  sameK : ∀ t ht, (D t ht).K = K
  sector : ∀ t ht, (D t ht).L.sector.space = A.V
  state : ∀ t ht, (D t ht).L.sector.w = A.w t
  istate : ∀ t ht, (D t ht).L.sector.iw = A.J (A.w t)
  hamiltonian : ∀ t ht x, ⟪x, A.H t x⟫ = (D t ht).L.M.energy Finset.univ x
  positive : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ⟪x, A.H t x⟫ = 0 → A.H t x = 0
  section_mem : ∀ t ∈ Icc (0:ℝ) 1, F.e t ∈ A.V
  chart : ∀ t ht, ∃ c : ℂ, ∀ x, (D t ht).L.sector.eval (F.e t) x = c * wave (z t) x
  connection : ∀ t ht, F.berry t = (D t ht).tangent.berry
  speed : ∀ t ∈ Icc (0:ℝ) 1, ‖A.dH t‖ ≤ M
  accel : ∀ t ∈ Icc (0:ℝ) 1, ‖A.ddH t‖ ≤ L

attribute [local instance] Run.normed Run.inner Run.finite
variable {n : ℕ} {s : Scale} {z v : ℝ → Config 2} {K M L T : ℝ}

namespace Run
variable (R : Run n s z v K M L T)

theorem realized_at (t) (ht : t ∈ Icc (0:ℝ) 1) :
    realized n s (z t) (v t) (R.F.berry t) :=
  ⟨R.E, R.normed, R.inner, R.finite, R.D t ht, R.connection t ht⟩

theorem in_line (t) (ht : t ∈ Icc (0:ℝ) 1) : R.F.InLine t := by
  let S := (R.D t ht).L.sector
  let U := (R.D t ht).L.M.survivors Finset.univ
  have hx : R.F.e t ∈ S.space := by
    unfold S; rw [R.sector]; exact R.section_mem t ht
  have he : R.F.e t ∈ U := by
    obtain ⟨c, hc⟩ := R.chart t ht
    have h : R.F.e t = c.re • S.w + c.im • S.iw := by
      apply S.faithful hx (S.space.add_mem (S.space.smul_mem _ S.mem) (S.space.smul_mem _ S.imem))
      funext x
      have hz : S.a = z t := (R.D t ht).positions
      have he' : S.eval (R.F.e t) x = c * wave (z t) x := hc x
      rw [he', map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, S.eval_w,
        S.eval_iw, hz, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
        Complex.re_add_im]
    rw [h]
    exact U.add_mem (U.smul_mem _ S.ground) (U.smul_mem _ (S.complex_closed S.ground))
  have hp := projection (L := S) hx
  rw [Submodule.starProjection_eq_self_iff.mpr he] at hp
  unfold S at hp
  rw [R.state, R.istate] at hp
  exact hp

theorem bound : R.A.Bounds (cost K 2) M L := by
  refine ⟨?_, R.speed, R.accel, cost_nn _ _,
    (norm_nonneg _).trans (R.speed 0 (left_mem_Icc.mpr zero_le_one)),
    (norm_nonneg _).trans (R.accel 0 (left_mem_Icc.mpr zero_le_one))⟩
  intro t ht
  have he := inverse_from_lab (R.D t ht).loc (R.hamiltonian t ht)
    (fun x h ↦ R.positive t ht x ((R.hamiltonian t ht x).trans h))
  rw [R.state, R.istate, R.sector, R.sameK] at he
  exact he

/-- Return amplitude in the initial state for the actual evolution. -/
def amplitude : ℂ := overlap (R.A.w 0) (R.A.J (R.A.w 0)) (R.S.u 1)

theorem return_error :
    ‖R.amplitude - phase (angle R.F.berry)‖ ≤ adiabaticError (cost K 2) M L T := by
  rw [← R.F.holonomy R.in_line, amplitude, overlap_sub]
  exact (overlap_le (R.A.unit 0) ((R.A.iso _).trans (R.A.unit 0))
    (R.F.orthogonal _) _).trans (R.S.adiabatic R.bound)

end Run

/-- The finite form of the exchange theorem. The two Hamiltonians may act
on different copies of the Hilbert space. -/
theorem exchange_estimate {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (e : Run n s (exchange r) (exchangeV r) K M L T)
    (c : Run n s (control r R) (controlV r) K M L T)
    (small : s.e 9 ≤ 1/16) (slow : adiabaticError (cost K 2) M L T ≤ 1/2) :
    1/2 ≤ ‖c.amplitude‖ ∧
    ‖e.amplitude / c.amplitude - phase (π/3)‖ ≤
      4 * adiabaticError (cost K 2) M L T + 2*s.e 26 := by
  have pair : Braid.Pair n s r R e.F.berry c.F.berry :=
    ⟨hr, hR, small, e.realized_at, c.realized_at,
      e.F.cont.intervalIntegrable _ _, c.F.cont.intervalIntegrable _ _⟩
  exact pair.amplitudes e.return_error c.return_error slow

end Laughlin
