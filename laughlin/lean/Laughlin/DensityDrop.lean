import Laughlin.DensityCrossing
import Laughlin.ProfileDerivative

/-!
# A negative logarithmic slope on a compact magnetic interval

The witnesses are ordered. First the integrated charge crosses its
plateau, then the density is high, then its logarithm decreases.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
variable {C U ε : ℝ} {g : ℕ → ℝ → ℝ}

theorem descent (hv : 0 < v) (hm : v < M) (hf : ∀ u ∈ Icc v M, 0 < f u)
    (hd : ∀ u ∈ Icc v M, DifferentiableAt ℝ f u)
    (hε : 0 < ε) (he : log (f M)+ε < log (f v)) :
    ∃ w ∈ Ioo v M, slope f w < -(ε/M) := by
  have hlog (u) (hu : u ∈ Icc v M) : DifferentiableAt ℝ (fun u ↦ log (f u)) u :=
    (hd u hu).log (hf u hu).ne'
  have hc : ContinuousOn (fun u ↦ log (f u)) (Icc v M) :=
    fun u hu ↦ (hlog u hu).continuousAt.continuousWithinAt
  obtain ⟨w,hw,e⟩ := exists_hasDerivAt_eq_slope _ (slope f) hm hc (fun x hx ↦
    (hlog x ⟨hx.1.le,hx.2.le⟩).hasDerivAt)
  rw [eq_div_iff (sub_pos.mpr hm).ne'] at e
  have hs : slope f w < 0 := by
    by_contra! h
    linarith only [mul_nonneg h (sub_nonneg.mpr hm.le),e,he,hε]
  refine ⟨w,hw,?_⟩
  rw [← neg_div,lt_div_iff₀ (hv.trans hm)]
  linarith only [mul_neg_of_neg_of_pos hs hv,he,e]

def Ordered (q : ℝ) (g : ℕ → ℝ → ℝ) :=
  ∃ M δ η ε : ℝ, 0 < M ∧ 0 < δ ∧ 0 < η ∧ 0 < ε ∧
    ∀ᶠ n in atTop, 2*M < (↑(n+1:ℕ):ℝ) ∧
      ∃ u v w : ℝ, q/6 < u ∧ u < v ∧ v < w ∧ w < M ∧
        q/3+δ < deficit (background 3 q (n+1)) (g n) u ∧
        background 3 q (n+1)+η < g n v ∧ slope (g n) w < -ε

theorem ordered (H : MagneticTail q g) (L : ∀ n, Laws 3 q (n+1) (g n))
    (D : ∀ n, ∀ u ∈ Ioo (0:ℝ) ↑(n+1:ℕ), DifferentiableAt ℝ (g n) u) :
    Ordered q g := by
  have hq := (L 0).charge
  obtain ⟨A,δ,η,hA,hδ,hη,hp⟩ := peak H L
  obtain ⟨c,C,U,hc,_,_,h⟩ := H
  let e := log (1+η)-log (1+η/2)
  have he : 0 < e := sub_pos.mpr
    (log_lt_log (by positivity) (by linarith only [hη]))
  obtain ⟨M,hM,hU,hm⟩ := ((eventually_gt_atTop A).and ((eventually_ge_atTop U).and
    ((radial_limit hc C).eventually (gt_mem_nhds (by positivity : 0 < η/4))))).exists
  have hM' := (zero_lt_one.trans_le hA).trans hM
  refine ⟨M,δ,η,e/M,hM',hδ,hη,div_pos he hM',?_⟩
  filter_upwards [growth.eventually (eventually_gt_atTop (2*M)),h,hp,
    (background_limit q).eventually_le_const (by linarith only [hη] : 1 < 1+η/4)]
    with n hn ht hn' hb
  obtain ⟨u,v,hu,hv,hv',hd,hf⟩ := hn'
  have hN : M < (↑(n+1:ℕ):ℝ) := by linarith only [hM',hn]
  have hl := (abs_le.mp (ht M ⟨hU,hN.le⟩)).2
  have hfM : g n M < 1+η/2 := by unfold scaleError at hm; linarith only [hb,hl,hm]
  have hvp := ((show 0 < q/6 by positivity).trans hu).trans hv
  have hs (x) (hx : x ∈ Icc v M) : x ∈ Ioo (0:ℝ) ↑(n+1:ℕ) :=
    ⟨hvp.trans_le hx.1,hx.2.trans_lt hN⟩
  have he' : log (g n M)+e < log (g n v) := by
    have h₁ := log_lt_log ((L n).pos M ⟨hM',hN.le⟩) hfM
    have h₂ := log_lt_log (by positivity : 0 < 1+η)
      ((add_le_add_right (L n).lower η).trans_lt hf)
    unfold e
    linarith only [h₁,h₂]
  obtain ⟨w,hw,hw'⟩ := descent hvp (hv'.trans hM)
    (fun x hx ↦ (L n).pos x ⟨(hs x hx).1,(hs x hx).2.le⟩)
    (fun x hx ↦ D n x (hs x hx)) he he'
  exact ⟨hn,u,v,w,hu,hv,hw.1,hw.2,hd,hf,hw'⟩

end Laughlin.Guest
