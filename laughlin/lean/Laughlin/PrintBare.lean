import Laughlin.PrintSheet

/-! # The unnormalized chart without any spectral input -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open Transport Transport.Orbital Sphere MeasureTheory
open scoped ComplexConjugate InnerProductSpace
variable {n q k N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} (o : X) (D : Regular B) (g : Gap (k+2))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Cut Transport.Orbital.Interpolation

theorem scaled {x : Space q} (hx : x ∈ sector _ n) (c : ℂ) : c • x ∈ sector _ n := by
  rw [mem_sector,map_smul,(mem_sector ..).mp hx,smul_comm]

def images (q n : ℕ) : Submodule ℂ (Config n → ℂ) where
  carrier := {f | ∃ x ∈ sector (q+1) n, chart q n x = f}
  zero_mem' := ⟨0,(sector _ _).zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(sector _ _).add_mem hx hy,map_add ..⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_,scaled hx a,funext (chart_scale x a)⟩

theorem one (q : ℕ) : (fun _ ↦ 1) ∈ images q 0 := by
  refine ⟨ket ∅,?_,?_⟩
  · rw [mem_sector]
    apply PiLp.ext
    intro I
    rw [Q_apply,PiLp.smul_apply,ket_at]
    split
    next he => simp [he]
    simp
  funext z
  change ket (∅ : Jets.Occupation (q+1)) ∅ = 1
  simp [ket_at]

include D o in
theorem create (k r : ℕ) (f : Config r → ℂ) (hf : f ∈ images (k+2) r)
    (s : ℂ) : insertElectron f (fun t ↦ (1 + s*t)^(k+2)) ∈ images (k+2) (r+1) := by
  obtain ⟨w,hw,rfl⟩ := hf
  let t := conj s
  let x := Sphere.project B o t
  let c := ((normFactor t:ℂ)⁻¹)^(k+2)
  have hn : c ≠ 0 := pow_ne_zero _ (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Stereo.positive _).ne'))
  have heq : Encoding.reproducer (k+2) t = c • (fun b ↦ (1 + s*b)^(k+2)) := by
    funext b
    rw [Encoding.reproducer,Pi.smul_apply,smul_eq_mul,show conj t = s from starRingEnd_self_apply _]
  have hu : insertElectron (chart _ r w) (Encoding.reproducer (k+2) t) ∈
      images (k+2) (r+1) := by
    refine ⟨(system B o k).up x w,?_,funext fun y ↦ ?_⟩
    · rw [mem_sector,Nat.cast_succ]
      exact (grading B o k r).inc ((mem_sector ..).mp hw) false x
    rw [affine_read o D,show chart _ r w =
      (Transport.Orbital.evaluate (encoding B o k) (north D o) (Occupied.vacuum _) w : Config r → ℂ)
      from funext (affine_read o D w)]
    exact (vac B o k r).expansion D (exterior B o k) ((mem_sector ..).mp hw) t y
  rw [heq,map_smul] at hu
  simpa only [inv_smul_smul₀ hn] using (images _ _).smul_mem c⁻¹ hu

end Laughlin.Occupied.Print
