import Laughlin.Covariant

/-!
# The two components of the magnetic derivative

Divide the covariant derivative of exp(h/2) f by exp(h/2).
The oriented frame is (x,y), the connection is (−h_y,h_x)/2.
-/
noncomputable section
namespace Laughlin.Contact
open Complex

def dot (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im

def dx (u a : ℂ) (x y : ℝ) := -I*(a + ((x/2:ℝ):ℂ)*u) - ((y/2:ℝ):ℂ)*u
def dy (u b : ℂ) (x y : ℝ) := -I*(b + ((y/2:ℝ):ℂ)*u) + ((x/2:ℝ):ℂ)*u

def magnetic (u a b : ℂ) (x y : ℝ) := ‖dx u a x y‖^2 + ‖dy u b x y‖^2
def opposite (u a b : ℂ) (x y : ℝ) := (a-I*b) + (x-I*y)*u

/-- Real part of the difference between plus and minus pairings for
(f, exp(h) f), divided by exp(h). -/
def cross (u a b : ℂ) (x y : ℝ) :=
  dot (a+I*b) ((a+I*b)+(x+I*y)*u) - dot (a-I*b) (opposite u a b x y)

/-- div(exp(h) |f|² grad h) divided by exp(h). -/
def flux (u a b : ℂ) (x y L : ℝ) :=
  (x^2 + y^2 + L)*‖u‖^2 + 2*x*dot u a + 2*y*dot u b

variable (u a b : ℂ) (x y L : ℝ)

theorem plus : dx u a x y + I*dy u b x y = -I*(a+I*b) := by
  simp only [dx,dy,ofReal_div,ofReal_ofNat]; ring_nf; simp [I_sq]; ring

theorem minus : dx u a x y - I*dy u b x y = -I*opposite u a b x y := by
  simp only [dx,dy,opposite,ofReal_div,ofReal_ofNat]; ring_nf; simp [I_sq]; ring

theorem paired :
    2 * magnetic u a b x y = ‖a+I*b‖^2 + ‖opposite u a b x y‖^2 := by
  have aux (z w : ℂ) : 2 * (‖z‖^2 + ‖w‖^2) = ‖z+I*w‖^2 + ‖z-I*w‖^2 := by
    simp only [← normSq_eq_norm_sq,normSq_apply,add_re,add_im,sub_re,sub_im,I_mul_re,I_mul_im]
    ring
  rw [magnetic,aux,plus,minus,norm_mul,norm_mul,norm_neg,norm_I,one_mul,one_mul]

theorem pointwise :
    ‖a+I*b‖^2 - ‖opposite u a b x y‖^2 =
      cross u a b x y - flux u a b x y L + L*‖u‖^2 := by
  simp only [cross,flux,dot,opposite,← normSq_eq_norm_sq,normSq_apply,
    add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  ring

end Laughlin.Contact
