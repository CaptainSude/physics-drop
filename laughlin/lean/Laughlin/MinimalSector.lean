import Laughlin.RemovableQuotient

/-! # Uniqueness at the polar angular momentum -/
noncomputable section
namespace Laughlin.Rim
open Chart Finset Filter
open scoped Topology

def level (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (3*n+m) + level m n

variable {q n m : ℕ} {V : Config n → ℂ}

def degree (m : ℕ) (V : Config n → ℂ) := ∀ (t : ℂ) z,
  V (t • z) = t^(level m n) * V z

theorem wave_degree (m n) : degree (n := n) m (polarWave m) := by
  intro t z
  induction n with
  | zero => simp [polar_eq,level]
  | succ n ih =>
    have hd : den (t • z) 0 = t^n * den z 0 := by
      simp only [den,Pi.smul_apply,smul_eq_mul,← mul_sub,prod_mul_distrib,prod_const,
        card_univ,Fintype.card_fin]
    have he : (t • z) ∘ Fin.succAbove 0 = t • (z ∘ Fin.succAbove 0) := rfl
    rw [detach m (t • z) 0,detach m z 0,hd,he,ih,Pi.smul_apply,smul_eq_mul,
      level,pow_add,pow_add,mul_pow,mul_pow,← pow_mul,Nat.mul_comm n 3]
    ring

theorem scaled_regular {z : Config n} (hz : regular (0 : Config m) z) {t : ℂ} (ht : t ≠ 0) :
    regular (0 : Config m) (t • z) := by
  constructor
  · exact fun _ _ h ↦ hz.1 (mul_left_cancel₀ ht h)
  exact fun i b ↦ mul_ne_zero ht (hz.2 i b)

theorem minimal (hf : Extra (0 : Config m) q V) (hd : degree m V) :
    ∃ c : ℂ, ∀ z, V z = c * polarWave m z := by
  obtain ⟨c,h⟩ := hf.limit (𝓝[≠] (0:ℂ)) univ 0
  refine ⟨c,fun z ↦ ?_⟩
  by_cases hz : regular (0 : Config m) z
  · have ht : Tendsto (fun t : ℂ ↦ t • z) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0}:Set ℂ)ᶜ) ((continuous_id.smul (continuous_const (y := z))).tendsto 0))
    have hu : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    have hv := h (fun t ↦ t • z) ht (hu.mono fun _ h' ↦ scaled_regular hz h') (by simp)
    have hl : Tendsto (fun _ : ℂ ↦ V z / polarWave m z) (𝓝[≠] 0) (𝓝 c) := by
      apply hv.congr'
      filter_upwards [hu] with t ht'
      change V (t • z) / polarWave m (t • z) = _
      rw [hd,wave_degree m n,mul_div_mul_left _ _ (pow_ne_zero _ ht')]
    exact (div_eq_iff (wave_ne hz)).mp (tendsto_nhds_unique tendsto_const_nhds hl)
  have hv := not_ne_iff.mp (mt (hf.regular_of_ne (x := z)) hz)
  have hw := not_ne_iff.mp (mt ((wave_admissible _).regular_of_ne (x := z)) hz)
  rw [hv,polarWave,hw,mul_zero]

theorem zero_mode (hq : flux n m ≤ q) : Extra (0 : Config m) q (n := n) (polarWave m) := by
  intro x i
  obtain ⟨P,hp,he⟩ := wave_admissible (0 : Config m) x i
  exact ⟨P,hp.1.trans hq,hp.2.1,hp.2.2,he⟩

end Laughlin.Rim
