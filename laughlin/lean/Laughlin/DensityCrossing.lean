import Laughlin.MagneticOvershoot

/-!
# A visible density peak following the charge overshoot

Both radii stay in a fixed interval in magnetic units. The particle
count can be made arbitrarily large.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
variable {C U ε : ℝ} {g : ℕ → ℝ → ℝ}

theorem after_overshoot (hf : Continuous f) (hu : 0 < u) (hv : u < M)
    (hε : 0 < ε)
    (hd : deficit b f M + ε < deficit b f u) :
    ∃ v ∈ Ioo u M, b+ε/M < f v := by
  obtain ⟨v,hv',e⟩ := exists_hasDerivAt_eq_slope (deficit b f) (fun x ↦ b-f x) hv
    (deficit_cont hf b).continuousOn (fun x _ ↦ deficit_deriv hf _ x)
  rw [eq_div_iff (sub_pos.mpr hv).ne'] at e
  refine ⟨v,hv',?_⟩
  have h : b < f v := by
    by_contra! h
    have ht := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv.le)
    linarith only [hd,ht,e,hε]
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (hu.trans hv)]
  linarith only [e,hd,mul_pos (sub_pos.mpr h) hu]

theorem peak (H : MagneticTail q g) (L : ∀ n, Laws 3 q (n+1) (g n)) :
    ∃ M δ η : ℝ, 1 ≤ M ∧ 0 < δ ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ u v, q/6 < u ∧ u < v ∧ v < M ∧
        q/3+δ < deficit (background 3 q (n+1)) (g n) u ∧
        background 3 q (n+1)+η < g n v := by
  have hq := (L 0).charge
  obtain ⟨c,C,U,hc,_,_,hr⟩ := H.recovery L
  obtain ⟨M,δ,hM,hδ,h⟩ := fixed_overshoot H L
  obtain ⟨T,hT,hT',ht⟩ := ((eventually_gt_atTop M).and ((eventually_ge_atTop U).and
    ((radial_limit (half_pos hc) (radialCost c C)).eventually
      (gt_mem_nhds (half_pos hδ))))).exists
  have hp := hM.trans hT.le
  have hp' := zero_lt_one.trans_le hp
  refine ⟨T,δ,(δ/2)/T,hp,hδ,by positivity,?_⟩
  filter_upwards [hr,h,growth.eventually (eventually_ge_atTop T)] with n hn Hn hn'
  obtain ⟨u,hu,hd⟩ := Hn
  have hl := (abs_le.mp (hn.charge_tail ⟨hT',hn'⟩)).2
  have hu' : 0 < u := (by positivity : 0 < q/6).trans hu.1
  have hx : deficit (background 3 q (n+1)) (g n) T + δ/2 <
      deficit (background 3 q (n+1)) (g n) u := by
    linarith only [hl,ht,hd]
  obtain ⟨v,hv,hv'⟩ := after_overshoot (L n).regular hu' (hu.2.trans_lt hT) (half_pos hδ) hx
  exact ⟨u,v,hu.1,hv.1,hv.2,hd,hv'⟩

end Laughlin.Guest
