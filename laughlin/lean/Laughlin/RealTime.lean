import Laughlin.PropagationScale

/-! # Constructing the three filters from real-time propagation only -/
noncomputable section
namespace Laughlin.Lab
open Finset Real Resolution
open scoped RealInnerProductSpace

variable {E α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  {n m : ℕ} {K : ℝ} {s : Scale}
  {L : Lab E α β n m K} {b : Cone} {D : ℝ}

/-- For self-adjoint probes, half the imaginary part of the
commutator on a ground vector is the displayed sine sum. -/
def oscillation (L : Lab E α β n m K) (A B : E →ₗ[ℝ] E) :=
  Pole.sine (excited β) L.pinned.ω (L.pinned.atom (A L.sector.w) (B L.sector.w))

/-- No spectral gap for the pinned system, static decay of correlations,
or derivative estimate appears in this input. The speed factor u accounts
for a possible change of parameter of the moving pin. -/
structure Propagation (L : Lab E α β n m K) (b : Cone) (D : ℝ) : Prop where
  far : 1 ≤ D
  free : L.M.Graded L.free b D
  motion : ∀ d u A B, L.moving d u A B →
    D ≤ d ∧ 0 ≤ u ∧ (∀ x, ⟪L.sector.w,A x⟫ = ⟪A L.sector.w,x⟫) ∧
    ‖A L.sector.w‖ * ‖B L.sector.w‖ ≤ b.C*u ∧
    Pole.LR b.v b.κ d (b.C*u) (L.oscillation A B)
  pair : ∀ d A B p, L.pairs d A B p →
    D ≤ d ∧ (∀ x, ⟪L.sector.w,A x⟫ = ⟪A L.sector.w,x⟫) ∧
    ‖A L.sector.w‖ * ‖B L.sector.w‖ ≤ b.C ∧
    ‖A L.sector.w‖ * ‖L.pinned.generator (B L.sector.w)‖ ≤ b.C ∧
    |p - ⟪L.sector.w,A (B L.sector.w)⟫| ≤ b.C*exp (-b.κ*d) ∧
    Pole.LR b.v b.κ d b.C (L.oscillation A B)

namespace Propagation
variable (H : L.Propagation b D)
  (hD : Electronic.mixing b D ≤ Electronic.tolerance K m)

local notation "g" => Electronic.threshold K m
include H hD

theorem gap : L.pinned.band g := by
  have hm : L.M.Mixed univ (Electronic.tolerance K m) :=
    fun i _ j _ hn y hy ↦ (H.free.bound (zero_le_one.trans H.far) i j hn y hy).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hm' : L.M.Mixed univ (Electronic.tolerance K (univ : Finset (Fin m)).card) := by
    simpa using hm
  simpa using L.M.pinned_band L.pinned hm'

theorem drive (d u A B) (ht : L.moving d u A B) :
    |⟪L.sector.w,A (L.pinned.transfer (·⁻¹) B L.sector.w) -
      L.pinned.transfer (·⁻¹) B (A L.sector.w)⟫| * d^6 ≤ b.error g D*u := by
  obtain ⟨hd,hu,ha,hm,hl⟩ := H.motion _ _ _ _ ht
  have hp := Electronic.threshold_pos (m := m) L.M.one_le
  have he := (zero_le_one.trans H.far).trans hd
  have hn := Pole.exponential_response b.velocity hp b.decay he (mul_nonneg b.pos.le hu)
    ((L.pinned.mass_off _ _).trans hm) (L.pinned.excited_gap (H.gap hD)) hl
  rw [L.pinned.response_matrix L.sector.ground A B ha (L.hermitian _ _ _ _ ht),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg he 6)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (b.absorb hp he hd) hu)
  linarith only [mul_nonneg (mul_nonneg b.pos.le (exp_pos (-b.κ*d)).le)
    (mul_nonneg (pow_nonneg he 6) hu)]

theorem correlate (d A B p) (ht : L.pairs d A B p) :
    (|p - ⟪L.sector.w,A (B L.sector.w)⟫| +
      |⟪L.sector.w,A (L.pinned.transfer up (L.pinned.deriv B) L.sector.w) -
        L.pinned.transfer up (L.pinned.deriv B) (A L.sector.w)⟫|)*d^4 ≤ b.error g D := by
  obtain ⟨hd,ha,hm,hf,ho,hl⟩ := H.pair _ _ _ _ ht
  have hp := Electronic.threshold_pos (m := m) L.M.one_le
  have he := (zero_le_one.trans H.far).trans hd
  have hq := H.gap hD
  have hn := Pole.exponential_clustering b.velocity hp b.decay he b.pos.le
    ((L.pinned.mass_off _ _).trans hm) (L.pinned.excited_gap hq) hl
    ((L.pinned.first_moment _ _).trans hf)
  have hline := L.sector.line (L.number _ _ _ _ ht) (L.real_obs _ _ _ _ ht)
  rw [L.pinned.connected_matrix L.sector.ground A B ha hp hq hline]
  apply le_trans _ (b.absorb hp he hd)
  have hnn := (abs_nonneg _).trans hn
  exact mul_le_mul (add_le_add ho (hn.trans (by linarith only [hnn])))
    (pow_le_pow_right₀ (H.far.trans hd) (by decide)) (by positivity)
    (add_nonneg (mul_nonneg b.pos.le (exp_pos _).le) (by linarith only [hnn]))

/-- Exact frequency cuts are now allowed since the estimates have
already been made by approximation on the relevant matrix elements. -/
def locality (herr : b.error g D ≤ s.δ) : L.Locality s where
  lo t := if t = 0 then 1 else 0
  lo₀ := if_pos rfl
  loPos t ht := if_neg (by linarith)
  graded := H.free.filter (zero_le_one.trans H.far) hD
    (if_pos rfl) (fun _ ht ↦ if_neg (by linarith))
  odd := (·⁻¹)
  odd₀ := inv_zero
  oddPos _ _ := rfl
  oddNeg _ _ := inv_neg
  drive d u A B ht := (H.drive hD d u A B ht).trans
    (mul_le_mul_of_nonneg_right herr (H.motion _ _ _ _ ht).2.1)
  up := Resolution.up
  upPos _ ht := up_pos ((Electronic.threshold_pos L.M.one_le).trans_le ht)
  upNeg _ ht := up_neg ((Electronic.threshold_pos L.M.one_le).trans_le ht)
  density d A B p ht := (H.correlate hD d A B p ht).trans herr

end Propagation
end Laughlin.Lab
