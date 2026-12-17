import Laughlin.PluralSpan

/-! # The homogeneous Laughlin line for every finite list of nonzero spinors -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart
variable {p : Config m} {w : Space (q+1)}
variable {y : Fin n → Pair} {C : Turn}

def SphereLine (n q : ℕ) (A : Fin m → Pair) : Prop :=
  ∃ (w : Space (q+1)) (a : ℂ), a ≠ 0 ∧ ‖w‖ = 1 ∧ w ∈ sector _ n ∧
    (∀ r : Fin n → Pair, a * sampleAt q r w = exteriorWave A r) ∧ energyAt A q w = 0 ∧
    ∀ v ∈ sector _ n, (zero A q).starProjection v = inner ℂ w v • w

theorem global_line (hn : 2 ≤ flux n m) (h : ∀ p : Config m, Line n (flux n m) p)
    (ha : ∀ i, A i ≠ 0) : SphereLine n (flux n m) A := by
  let q := flux n m
  obtain ⟨T,p,z,hz,ht⟩ := finite_chart ha
  obtain ⟨w,a,hp,h₁,hw,he,h₀,_⟩ := h p
  obtain ⟨c,hc,hf⟩ := wave_change n hz ht
  let x := T.back.Γ q w
  have hx : x ∈ sector _ n := ((T.back.power _).Y_sector w).mpr hw
  have hy : x ∈ zero A q := send_zero hn (reverse_move hz ht) ((zero_iff _).mp h₀)
  have hu : ‖x‖ = 1 := (T.back.Γ q).norm_map w |>.trans h₁
  have hm : Moves T A (sites p) := fun i ↦ ⟨_,ht i⟩
  refine ⟨x,c * ↑a,mul_ne_zero hc (Complex.ofReal_ne_zero.mpr hp.ne'),hu,hx,?_,
    (zero_iff _).mpr hy,turned_line hn hm (h p) hx hy hu⟩
  intro r
  have hl := rotated_sample T.back (T.f ∘ r) w
  rw [show T.back.f ∘ T.f ∘ r = r from funext fun i ↦ T.back_apply (r i)] at hl
  rw [hf r,mul_assoc,← extend_wave he]
  exact congrArg (fun t ↦ c * (↑a * t)) hl

end Laughlin.Occupied.Cut
