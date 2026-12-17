import Laughlin.FockConservation
import Laughlin.PluralProjection
import Laughlin.StaticGap

/-!
# Preparing the initial state by its electron polynomial

Here the zero-mode condition is replaced by a formula for the wave function.
The affine coordinates evaluate the homogeneous polynomial with the first
spinor component set to one. An arbitrary nonzero overall scalar accounts
for normalization and phase.
-/
noncomputable section
namespace Laughlin.Fock
open Occupied Chart
open OAI.LaughlinFock (FockSpace FockMatrix)
open scoped Real

/-- The unnormalized field for the affine spinor (1,z). -/
def affineField (q : ℕ) (z : ℂ) : FockMatrix q :=
  ∑ i : Fin (q+1), ((√(q.choose i.val : ℝ) : ℂ) * z^i.val) • OAI.LaughlinFock.annihilator q i

/-- Apply the fields in order, then read the empty occupation. -/
def evaluate (q : ℕ) : {n : ℕ} → Config n → FockSpace q → ℂ
  | 0, _, w => w ∅
  | n+1, z, w => evaluate q (n := n) (Fin.tail z) (act (affineField q (z 0)) w)

theorem affine_action (q : ℕ) (z : ℂ) (w : FockSpace q) :
    act (affineField q z) w = lower (curve q (Cut.site z)) w := by
  have he : Link.realize q (affineField q z) = lower (curve q (Cut.site z)) := by
    simp only [affineField, map_sum, map_smul, Link.removal, lower]
    apply Finset.sum_congr rfl
    intro i _
    simp [curve_value, mono, Cut.site, Turn.pair, scale]
  rw [← he, Link.realize_apply]
  rfl

theorem evaluate_eq {q n : ℕ} (z : Config n) (w : FockSpace q) :
    evaluate q z w = Cut.chart q n w z := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [evaluate, affine_action, ih]
    rfl

/-- The Laughlin polynomial in affine electron coordinates. -/
theorem wave_formula {N : ℕ} (p : Config 2) (z : Config N) :
    wave p z = (∏ i, ∏ j, if i < j then (z j - z i)^3 else 1) *
      ∏ i, (z i - p 0) * (z i - p 1) := by
  simp only [wave, holes, Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Evaluation of the N-electron sector gives the polynomial, up to scale. -/
def prepared (N : ℕ) (p : Config 2) (w : FockSpace (flux N 2)) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ z : Config N, c * evaluate (flux N 2) z w =
    (∏ i, ∏ j, if i < j then (z j - z i)^3 else 1) *
      ∏ i, (z i - p 0) * (z i - p 1)

theorem prepared_iff {N : ℕ} {p : Config 2} {w : FockSpace (flux N 2)} :
    prepared N p w ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : Config N,
      c * Cut.chart (flux N 2) N w z = wave p z := by
  simp only [prepared, evaluate_eq, wave_formula]

/-- Vanishing at the two prescribed points kills their annihilation fields. -/
theorem annihilated {q m : ℕ} {p : Config m} {w : FockSpace q}
    (hw : w ∈ Cut.zero (Cut.sites p) q) : Lab.hamiltonian q p w = 0 := by
  have h₀ : Source.operator q w = 0 := by
    rw [Source.operator, ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Source.B_eq hb, ContinuousLinearMap.mul_apply, (mem_Z w).mp hw.1 b hb, map_zero]
  rw [Lab.hamiltonian, ContinuousLinearMap.add_apply, h₀, zero_add,
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hcol : Cut.Excluded (Cut.sites p) (Lab.column q (p i)) := by
    intro u hu
    have h := Cut.at_label hu i
    rw [Cut.form, dot] at h
    rw [dot]
    apply Eq.trans _ (show (∑ j, starRingEnd ℂ (u j) * curve q (Cut.sites p i) j) *
        (Chart.first (p i) : ℂ)^q = 0 by rw [h, zero_mul])
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp [Lab.column, curve_value, mono, Cut.sites, Cut.site, Turn.pair, mul_assoc]
  rw [Lab.pin, ContinuousLinearMap.mul_apply,
    show Lab.annihilator q (p i) w = 0 from hw.2 _ hcol, map_zero]

/-- The explicit initial wave function automatically has energy zero. -/
theorem prepared.zero {N : ℕ} {p : Config 2} {w : FockSpace (flux N 2)}
    (hp : prepared N p w) (hw : w ∈ sector _ N) : Lab.hamiltonian (flux N 2) p w = 0 := by
  obtain ⟨c,hc,he⟩ := prepared_iff.mp hp
  have hcw : c • w ∈ sector _ N := by
    rw [mem_sector] at hw ⊢
    rw [map_smul, hw, smul_comm]
  obtain ⟨Θ,mΘ,ν,hν,R,B,D⟩ := Globe.realize
  have hz : c • w ∈ Cut.zero (Cut.sites p) (flux N 2) := by
    apply Cut.of_wave Globe.pole D (k := 3*(N-1)) rfl hcw
    intro z
    rw [Cut.chart_scale]
    exact he z
  have h := annihilated hz
  rw [map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left hc

theorem prepared_of_zero {N : ℕ} {p : Config 2} {w : FockSpace (flux N 2)}
    (hl : Lab.line N (flux N 2) p) (hn : ‖w‖ = 1) (hs : w ∈ sector _ N)
    (hz : Lab.hamiltonian (flux N 2) p w = 0) : prepared N p w := by
  obtain ⟨Θ,mΘ,ν,hν,R,B,D⟩ := Globe.realize
  have hline : Cut.Line N (flux N 2) p := Cut.ground Globe.pole D (k := 3*(N-1)) rfl p
  obtain ⟨v,a,ha,hv,hvs,he,h₀,_⟩ := hline
  obtain ⟨u,_,_,_,span⟩ := hl
  obtain ⟨c,hc⟩ := span v hvs (annihilated ((Cut.zero_iff _).mp h₀))
  obtain ⟨d,hd⟩ := span w hs hz
  have hcn : c ≠ 0 := by intro h; simp [hc,h] at hv
  have hdn : d ≠ 0 := by intro h; simp [hd,h] at hn
  apply prepared_iff.mpr
  refine ⟨(a:ℂ)*c/d, div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hcn) hdn, ?_⟩
  intro z
  rw [← he z, hd, hc, Cut.chart_scale, Cut.chart_scale]
  field_simp

/-- A measurement specified by the initial polynomial. The solution
has norm one and exactly N electrons at every time. There is no
zero-energy condition in this definition. -/
def waveRecords (N : ℕ) (p : ℝ → Fin 2 → ℂ) (T : ℝ) (a : ℂ) : Prop :=
  let q := 3 * (N - 1) + 2
  ∃ u : ℝ → FockSpace q,
    (∀ s ∈ Set.Icc (0:ℝ) 1, ‖u s‖ = 1 ∧ ∀ A, A.card ≠ N → u s A = 0) ∧
    prepared N (p 0) (u 0) ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt u ((-Complex.I * T) • act (pinned q (p s)) (u s)) s) ∧
    a = inner ℂ (u 0) (u 1)

theorem waveRecords_iff {N : ℕ} {p : ℝ → Fin 2 → ℂ}
    (hl : Lab.line N (flux N 2) (p 0)) (T : ℝ) (a : ℂ) :
    waveRecords N p T a ↔ records N p T a := by
  unfold waveRecords records
  dsimp only
  apply exists_congr
  intro u
  constructor
  · rintro ⟨hr,hp,hd,ha⟩
    obtain ⟨hn,hs⟩ := hr 0 (Set.left_mem_Icc.mpr zero_le_one)
    refine ⟨hn,hs,?_,hd,ha⟩
    rw [action]
    exact hp.zero ((support (u 0) N).mpr hs)
  · rintro ⟨hn,hs,hz,hd,ha⟩
    rw [action] at hz
    exact ⟨conservation hn hs hd, prepared_of_zero hl hn ((support (u 0) N).mpr hs) hz, hd, ha⟩

open Filter in
/-- Fixed distinct positions eventually meet any fixed separation threshold
in magnetic units. -/
theorem separated {m : ℕ} {p : Config m} (hp : Function.Injective p) (b : ℝ) :
    ∀ᶠ N : ℕ in atTop, Lab.separated N b p := by
  unfold Lab.separated
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hij ↦ (hij h).elim
  have hc := Real.sqrt_pos.mpr (Chart.chord_pos (hp.ne h))
  obtain ⟨M,hM⟩ := exists_nat_gt ((b / √(Chart.chord (p i) (p j)))^2)
  filter_upwards [eventually_ge_atTop M] with N hN
  intro _
  apply (div_le_iff₀ hc).mp
  exact Real.le_sqrt_of_sq_le (hM.le.trans (by exact_mod_cast hN))

end Laughlin.Fock
