import Laughlin.Variational

/-!
# Building the resolvent from a closed graph

A graph vector has squared norm equal to the squared state norm plus
the energy. Orthogonal projection of the source gives the optimizer.
No spectral theorem or assumption of existence of a resolvent is needed.
-/
noncomputable section
namespace Laughlin.Forms
open Filter Set
open scoped Topology RealInnerProductSpace

variable {L E B α : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- If graph norm is lower semicontinuous as a function of the first
coordinate, a single-valued linear graph is closed. -/
theorem closed_graph_of_lower (F : Submodule ℝ E) (π : E →L[ℝ] B)
    (single : InjOn π F)
    (lower : ∀ x ∈ closure (F : Set E), ∃ y ∈ F, π y = π x ∧ ‖y‖ ≤ ‖x‖) :
    IsClosed (F : Set E) := by
  have vert (z : E) (hz : z ∈ F.topologicalClosure) (hz' : π z = 0) : z = 0 := by
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (show z ∈ closure (F : Set E) from hz)
    have h : ‖z‖ ≤ ‖z-z‖ := by
      apply le_of_tendsto_of_tendsto' ht.norm ((ht.sub_const z).norm)
      intro j
      obtain ⟨v,hv,he,hb⟩ := lower _ (F.topologicalClosure.sub_mem
        (F.le_topologicalClosure (hu j)) hz)
      rw [map_sub,hz',sub_zero] at he
      rwa [single hv (hu j) he] at hb
    rw [sub_self,norm_zero] at h
    exact norm_le_zero_iff.mp h
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y,hy,hp,_⟩ := lower _ hx
  have he := vert (x-y) (F.topologicalClosure.sub_mem hx (F.le_topologicalClosure hy))
    (by rw [map_sub,hp,sub_self])
  rwa [sub_eq_zero.mp he]

/-- The Hilbert realization of a graph. -/
structure Graph (L E α : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  dom : α → Prop
  state : α → L
  energy : α → ℝ
  nn : ∀ a, dom a → 0 ≤ energy a
  lift : α → E
  source : L →ₗᵢ[ℝ] E
  F : Submodule ℝ E
  closed : IsClosed (F : Set E)
  range : ∀ x, x ∈ F ↔ ∃ a, dom a ∧ lift a = x
  couples : ∀ h a, dom a → ⟪source h,lift a⟫ = ⟪h,state a⟫
  metric : ∀ a, dom a → ‖lift a‖^2 = ‖state a‖^2 + energy a

namespace Graph
variable [CompleteSpace E] (G : Graph L E α)

instance : G.F.HasOrthogonalProjection := by
  letI : IsClosed (G.F : Set E) := G.closed
  letI : CompleteSpace G.F := IsClosed.completeSpace_coe
  infer_instance

theorem project (h : L) : ∃ a, G.dom a ∧ G.lift a = G.F.starProjection (G.source h) :=
  (G.range _).mp (G.F.starProjection_apply_mem _)

def best (h : L) := (G.project h).choose

theorem best_mem (h : L) : G.dom (G.best h) := (G.project h).choose_spec.1

theorem best_lift (h : L) : G.lift (G.best h) = G.F.starProjection (G.source h) :=
  (G.project h).choose_spec.2

theorem represented (k h : L) :
    ⟪k,G.state (G.best h)⟫ = ⟪G.source k,G.F.starProjection (G.source h)⟫ := by
  rw [← G.couples _ _ (G.best_mem _),G.best_lift]

def linear : L →ₗ[ℝ] L where
  toFun h := G.state (G.best h)
  map_add' a b := by
    apply ext_inner_left ℝ
    intro k
    rw [inner_add_right,G.represented,G.represented,G.represented,
      map_add,map_add,inner_add_right]
  map_smul' r x := by
    apply ext_inner_left ℝ
    intro k
    rw [RingHom.id_apply,real_inner_smul_right,G.represented,G.represented,map_smul,map_smul,
      real_inner_smul_right]

def resolvent : L →L[ℝ] L := G.linear.mkContinuous 1 (fun h ↦ by
  have hs := (G.F.starProjection.le_opNorm (G.source h)).trans
    (mul_le_mul_of_nonneg_right G.F.starProjection_norm_le (norm_nonneg _))
  rw [← G.best_lift,G.source.norm_map] at hs
  apply le_trans _ hs
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [G.metric _ (G.best_mem _)]
  exact le_add_of_nonneg_right (G.nn _ (G.best_mem _)))

theorem action (h : L) : G.resolvent h = G.state (G.best h) := rfl

theorem symmetric : Symmetric G.resolvent := by
  intro x y
  rw [real_inner_comm y (G.resolvent x),G.action,G.action,G.represented,G.represented,
    ← G.F.inner_starProjection_left_eq_right,real_inner_comm]

theorem quadratic (h : L) : ⟪h,G.resolvent h⟫ = ‖G.lift (G.best h)‖^2 := by
  have hz := Submodule.starProjection_inner_eq_zero (K := G.F) (G.source h)
    _ (G.F.starProjection_apply_mem (G.source h))
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hz
  rw [G.action,G.represented,G.best_lift]
  exact sub_eq_zero.mp hz

theorem test (h : L) (a : α) (ha : G.dom a) :
    score h (G.state a) (G.energy a) ≤ ⟪h,G.resolvent h⟫ := by
  have hn := sq_nonneg ‖G.lift (G.best h) - G.lift a‖
  have hs := Submodule.starProjection_inner_eq_zero (K := G.F) (G.source h) (G.lift a)
    ((G.range _).mpr ⟨_,ha,rfl⟩)
  rw [inner_sub_left,G.couples _ a ha,← G.best_lift] at hs
  rw [norm_sub_sq_real,G.metric a ha] at hn
  rw [score,G.quadratic]
  linarith only [hs,hn]

theorem attained (h : L) :
    score h (G.state (G.best h)) (G.energy (G.best h)) = ⟪h,G.resolvent h⟫ := by
  rw [score,← G.action,G.quadratic,G.metric _ (G.best_mem _),G.action]
  ring

def form : Form L α where
  good := G.dom
  state := G.state
  energy := G.energy
  nonnegative := G.nn
  R := G.resolvent
  sym := G.symmetric
  positive h := (G.quadratic h).symm ▸ sq_nonneg _
  test := G.test
  supremum h _ t := (G.attained h).symm.trans_le (t _ (G.best_mem h))

end Graph
end Laughlin.Forms
