import Laughlin.PinMotion

/-! # The kernel of the two moving tests and its restriction to a sector -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}
variable {q i j k : ℕ} {c : ℕ → Op E} {u : ℝ}
variable {B : Op E} {v : ℝ}

def kernel (B : Op E) (q : ℕ) (t : ℝ) (c : ℕ → Op E) (s : ℝ) :=
  LinearMap.ker B.toLinearMap ⊓
    (LinearMap.ker (pin q t c 0 s).toLinearMap ⊓ LinearMap.ker (pin q t c 1 s).toLinearMap)

omit [FiniteDimensional ℝ E] in
theorem membership : x ∈ kernel B q t c s ↔
    B x = 0 ∧ pin q t c 0 s x = 0 ∧ pin q t c 1 s x = 0 := Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem pin_zero (c : ℕ → Op E) (t) (hi : i ≤ q) : pin q t c i 0 = c i := by
  rw [pin,sum_eq_single_of_mem 0 (by simp),entry_zero _ _ hi,pow_zero,one_smul]
  intro j _ hj; rw [zero_pow hj,zero_smul]

/-- Number preservation for the bulk and number lowering for the
annihilation fields. V and W are successive number sectors. -/
structure Particle (V W : Submodule ℝ E) (B : Op E) (q : ℕ) (c : ℕ → Op E) : Prop where
  bulk : ∀ x, B (V.starProjection x) = V.starProjection (B x)
  down : ∀ j ≤ q, ∀ x, c j (V.starProjection x) = W.starProjection (c j x)

theorem project_back {Z : Submodule ℝ E}
    (h : ∀ z ∈ Z, V.starProjection z ∈ Z) (hx : x ∈ V) :
    Z.starProjection x ∈ V := by
  let y := Z.starProjection x
  let u := y - V.starProjection y
  have hy : y ∈ Z := Z.starProjection_apply_mem _
  have hu : u ∈ Z := Z.sub_mem hy (h _ hy)
  have hv : u ∈ Vᗮ := V.sub_starProjection_mem_orthogonal y
  have he : ⟪u,x⟫ = 0 := (Submodule.mem_orthogonal' V u).mp hv x hx
  have hw : ⟪u,V.starProjection y⟫ = 0 :=
    (Submodule.mem_orthogonal' V u).mp hv _ (V.starProjection_apply_mem y)
  have hj : ⟪u,y⟫ = 0 := by
    rw [show y = _ from rfl,← Z.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hu,he]
  have hz : u = 0 := inner_self_eq_zero.mp
    (by conv_rhs => rw [← sub_self (0:ℝ)]
        conv_lhs => rhs; unfold u
        rw [inner_sub_right,hj,hw] : ⟪u,u⟫ = 0)
  exact V.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm

theorem Particle.number (P : Particle V W B q c) (t s) (hx : x ∈ V) :
    (kernel B q t c s).starProjection x ∈ V := by
  apply project_back _ hx
  intro z hz
  have he (i) : pin q t c i s (V.starProjection z) = W.starProjection (pin q t c i s z) := by
    rw [pin_apply,pin_apply,map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i+2*j ≤ q
    · rw [entry,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
        P.down _ hi,map_smul,map_smul]
    rw [entry_past c t (lt_of_not_ge hi)]
    simp
  obtain ⟨hb,h₀,h₁⟩ := membership.mp hz
  rw [membership,P.bulk,hb,map_zero,he,he,h₀,h₁,map_zero]
  exact ⟨rfl,rfl,rfl⟩

end Laughlin.Split
