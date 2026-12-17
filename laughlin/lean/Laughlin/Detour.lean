import Laughlin.Bounds

/-!
# A scalar detour lemma

Choose the first and last crossing of a cap boundary, even if the original
path enters the cap many times. An estimate along the boundary bridges
the two crossings. Induction handles the two remaining path segments.
The number of caps is fixed, so an exponential constant is sufficient.
-/
noncomputable section
open Set Finset
namespace Laughlin.Tracer

theorem crossings {h : ℝ → ℝ} {r a b : ℝ} (hc : Continuous h)
    (ha : r ≤ h a) (hb : r ≤ h b) (hit : ∃ t ∈ Icc a b, h t < r) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ h u = r ∧ h v = r ∧
      (∀ t ∈ Icc a u, r ≤ h t) ∧ (∀ t ∈ Icc v b, r ≤ h t) := by
  let S := Icc a b ∩ {t | h t = r}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hn : S.Nonempty := by
    obtain ⟨t,ht,he⟩ := hit
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' ht.1 hc.continuousOn ⟨he.le,ha⟩
    exact ⟨x,⟨hx.1,hx.2.trans ht.2⟩,hx'⟩
  obtain ⟨u,hu⟩ := hs.exists_isLeast hn
  obtain ⟨v,hv⟩ := hs.exists_isGreatest hn
  refine ⟨u,v,hu.1.1.1,hu.2 hv.1,hv.1.1.2,hu.1.2,hv.1.2,?_,?_⟩
  · intro t ht
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' ht.1 hc.continuousOn ⟨h.le,ha⟩
    have hux := hu.2 (show x ∈ S from ⟨⟨hx.1,hx.2.trans (ht.2.trans hu.1.1.2)⟩, hx'⟩)
    exact h.ne (by rwa [le_antisymm (ht.2.trans hux) hx.2])
  · intro t ht
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc ht.2 hc.continuousOn ⟨h.le,hb⟩
    have hxv := hv.2 (show x ∈ S from ⟨⟨hv.1.1.1.trans (ht.1.trans hx.1),hx.2⟩, hx'⟩)
    exact h.ne (by rwa [le_antisymm hx.1 (hxv.trans ht.1)])

theorem arc_bound {f : ℝ → ℝ} {C a b : ℝ}
    (h : ∀ t ∈ Icc a b, ∃ z, HasDerivAt f z t ∧ |z| ≤ C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 ≤ C) :
    |f a - f b| ≤ C := by
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ C := by
    obtain ⟨z,hz,hz'⟩ := h t ht
    rw [hz.deriv]; exact ⟨hz,hz'⟩
  have h' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := deriv f)
    (s := Icc a b) (fun t ht ↦ (hd t ht).1.hasDerivWithinAt)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact (hd t ht).2) (convex_Icc _ _)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),abs_sub_comm] at h'
  exact h'.trans (mul_le_of_le_one_right hc (by linarith))

variable {ι : Type*} [DecidableEq ι]

def safe (I : Finset ι) (h : ι → ℝ → ℝ) (r t : ℝ) := ∀ i ∈ I, r ≤ h i t

theorem detour (I : Finset ι) {h : ι → ℝ → ℝ} {f : ℝ → ℝ} {C r : ℝ}
    (hc : 0 ≤ C) (hm : ∀ i ∈ I, Continuous (h i))
    (boundary : ∀ i ∈ I, ∀ u, h i u = r → safe I h r u)
    (edge : ∀ i ∈ I, ∀ u v, h i u = r → h i v = r → |f u - f v| ≤ C)
    (J : Finset ι) (hj : J ⊆ I) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : safe I h r a) (hr : safe I h r b)
    (seg : ∀ t ∈ Icc a b, ∀ i ∈ I, i ∉ J → r ≤ h i t)
    (localBound : ∀ t ∈ Icc a b, safe I h r t → ∃ z, HasDerivAt f z t ∧ |z| ≤ C) :
    |f a - f b| ≤ 3^J.card * C := by
  induction J using Finset.induction_on generalizing a b with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul]
    exact arc_bound (fun t ht ↦ localBound t ht
      (fun i hi ↦ seg t ht i hi (Finset.notMem_empty _))) ha hab hb hc
  | @insert i J hi ih =>
    have hsub : J ⊆ I := (Finset.subset_insert _ _).trans hj
    have hmem : i ∈ I := hj (mem_insert_self _ _)
    have old (t) (ht : t ∈ Icc a b) (ht' : r ≤ h i t) :
        ∀ j ∈ I, j ∉ J → r ≤ h j t := by
      intro j hj' hj''
      by_cases he : j = i
      · exact he.symm ▸ ht'
      · exact seg t ht j hj' (by simp [he,hj''])
    rw [card_insert_of_notMem hi, pow_succ]
    by_cases hit : ∃ t ∈ Icc a b, h i t < r
    · obtain ⟨u,v,hu,huv,hv,e₁,e₂,l,r'⟩ :=
        crossings (hm i hmem) (hl i hmem) (hr i hmem) hit
      have he := edge i hmem u v e₁ e₂
      have hh : C ≤ 3^J.card * C :=
        le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num))
      have h₁ := ih hsub ha hu (huv.trans (hv.trans hb)) hl (boundary i hmem u e₁)
        (fun t ht ↦ old t ⟨ht.1, ht.2.trans (huv.trans hv)⟩ (l t ht))
        (fun t ht ↦ localBound t ⟨ht.1, ht.2.trans (huv.trans hv)⟩)
      have h₂ := ih hsub (ha.trans (hu.trans huv)) hv hb (boundary i hmem v e₂) hr
        (fun t ht ↦ old t ⟨(hu.trans huv).trans ht.1,ht.2⟩ (r' t ht))
        (fun t ht ↦ localBound t ⟨(hu.trans huv).trans ht.1,ht.2⟩)
      linarith only [h₁,h₂,he,hh,abs_sub_le (f a) (f u) (f b),abs_sub_le (f u) (f v) (f b)]
    · push Not at hit
      have h₁ := ih hsub ha hab hb hl hr (fun t ht ↦ old t ht (hit t ht)) localBound
      exact h₁.trans (by gcongr; linarith [show 0 ≤ (3:ℝ)^J.card by positivity])

end Laughlin.Tracer

