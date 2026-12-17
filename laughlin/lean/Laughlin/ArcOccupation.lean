import Laughlin.ArcProduct

/-! # Flux dependence of an arbitrary single pin -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}
open Chart Braid MeasureTheory Complex
variable {a b : ℝ → Pair} {t : ℝ} {p : ℝ → ℂ} {j : WithTop ℕ∞}
open Set
variable {B C : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pure_phase (q : ℕ) (r : ℂ) (z : ℂ) :
    ground q (r • spinor z) = fun σ ↦ r^q * tensor q z σ := by
  funext σ
  simp only [ground,word,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,tensor]

theorem occupancy {O : ℂ → Op E} (G : TensorFields q O) (hp : ContDiff ℝ 2 p)
    (hb : Budget (parallel (spinor ∘ p)) B) :
    Rates (O ∘ p) ((2*B)*√q) ((4*B+2*B^2)*q) := by
  let a := spinor ∘ p
  have hn (s) : br (a s) (a s) = 1 := normalized _
  have ha : ContDiff ℝ 2 a := regular hp
  have hu := parallel_norm hn
  have hv := horizontal ha hn
  have hd := parallel_smooth ha
  have hr := (rates G.up hd hu hv hb).mul (rates G.down hd hu hv hb)
    (bound G.up hu) (bound G.down hu)
  have he : O ∘ p = fun t ↦ path G.b (parallel a) t * path G.c (parallel a) t := by
    funext t
    unfold path parallel
    rw [Function.comp_apply,show a t = spinor (p t) from rfl,pure_phase]
    exact G.occupation _ _ (by rw [norm_pow,unit_norm,one_pow])
  rw [he]
  rw [show 2*B*√q = 2*(B*√q) by ring,show (4*B+2*B^2)*(q:ℝ) =
    2*(2*B*q)+2*(B*√q)^2 by rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]; ring]
  exact hr

end Laughlin.Spin.Arc
