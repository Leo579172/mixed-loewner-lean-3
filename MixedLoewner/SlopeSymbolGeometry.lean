import MixedLoewner.SlopeOperator
import MixedLoewner.CharacteristicSymbol
import MixedLoewner.LaurentWinding

/-! # Stability of the physical slope symbol and global angular orientation

The actual symbol A(t)=b(−t,1) has lower-half-plane roots. Its normalized
subleading coefficient has positive imaginary part. The principal angular
symbol is defined on the whole circle and its winding equals minus the
number of admissible factors. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators Polynomial ComplexConjugate
namespace MixedLoewner.SlopeOperator
open Characteristic Analytic

def shift (β : ℂ) := cayley (-β)

theorem shift_pos {β : ℂ} (h : ‖β‖<1) : 0<(shift β).im :=
  cayley_im_pos (by simpa using h)

private theorem ax_ne {β : ℂ} (h : ‖β‖<1) : ax β≠0 := by
  apply div_ne_zero _ (by norm_num)
  intro hh
  have he : β= -1 := by linear_combination hh
  simp [he] at h

theorem affine_slope_factor {β : ℂ} (h : ‖β‖<1) :
    affine (ax β) (ay β)=C (-ax β)*(X+C (shift β)) := by
  have hden : 1+β≠0 := by intro hh; exact ax_ne h (by simp [ax,hh])
  have hc : (-ax β)*shift β=ay β := by
    simp only [ax,ay,shift,cayley,←sub_eq_add_neg,sub_neg_eq_add]
    field_simp [hden]; ring
  rw [affine,mul_add,←C_mul,hc,map_neg]; ring

theorem slopeSymbol_split (bs : List ℂ) (hbs : ∀ β∈bs, ‖β‖<1) :
    slopeSymbol bs = C ((bs.map (fun β => -ax β)).prod) *
      (bs.map (fun β => X+C (shift β))).prod := by
  induction bs with
  | nil => simp [slopeSymbol]
  | cons β bs ih =>
    rw [slopeSymbol,affine_slope_factor (hbs _ (by simp)),ih (fun b hb => hbs b (by simp [hb]))]
    simp only [List.map_cons,List.prod_cons,map_mul]; ring

theorem slopeSymbol_ne_upper (bs : List ℂ) (hbs : ∀ β∈bs, ‖β‖<1) (z : ℂ) (hz : 0≤z.im) :
    (slopeSymbol bs).eval z≠0 := by
  induction bs with
  | nil => simp [slopeSymbol]
  | cons β bs ih =>
    have hb := hbs β (by simp)
    rw [slopeSymbol,affine_slope_factor hb,eval_mul,eval_mul,eval_C,eval_add,eval_X,eval_C]
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ax_ne hb)) ?_) (ih (fun b hh => hbs b (by simp [hh])))
    intro hn
    have hv := congrArg Complex.im hn
    simp only [add_im,zero_im] at hv
    linarith [shift_pos hb]

theorem slope_log_derivative (bs : List ℂ) (hbs : ∀ β∈bs, ‖β‖<1) (t : ℝ) :
    (slopeSymbol bs).derivative.eval (t:ℂ)/(slopeSymbol bs).eval (t:ℂ) =
    (bs.map (fun β => ((t:ℂ)+shift β)⁻¹)).sum := by
  induction bs with
  | nil => simp [slopeSymbol]
  | cons β bs ih =>
    have hb := hbs β (by simp)
    have htail := fun b (hh : b∈bs) => hbs b (by simp [hh])
    have hw := slopeSymbol_ne_upper bs htail (t:ℂ) (by simp)
    have hn : (t:ℂ)+shift β≠0 := by
      intro hh
      have en := congrArg Complex.im hh
      simp only [add_im,ofReal_im,zero_add,zero_im] at en
      exact (shift_pos hb).ne' en
    simp only [List.map_cons,List.sum_cons,←ih htail,slopeSymbol,affine_slope_factor hb,derivative_mul,
      derivative_C,zero_mul,zero_add,derivative_add,derivative_X,add_zero,mul_one,eval_add,eval_mul,eval_C,eval_X]
    field_simp [hw,ax_ne hb,hn]
    ring

theorem slope_log_im_neg (bs : List ℂ) (hbs : ∀ β∈bs, ‖β‖<1) (hne : bs≠[]) (t : ℝ) :
    ((slopeSymbol bs).derivative.eval (t:ℂ)/(slopeSymbol bs).eval (t:ℂ)).im<0 := by
  rw [slope_log_derivative bs hbs]
  have hterm (β : ℂ) (hb : ‖β‖<1) : (((t:ℂ)+shift β)⁻¹).im<0 := by
    have ha := shift_pos hb
    have hn : (t:ℂ)+shift β≠0 := by intro h; have hh := congrArg Complex.im h; simp at hh; linarith
    simp only [Complex.inv_im,Complex.add_im,Complex.ofReal_im,zero_add]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) (Complex.normSq_pos.mpr hn)
  have hw (ls : List ℂ) (hh : ∀ a∈ls, ‖a‖<1) :
      ((ls.map (fun β => ((t:ℂ)+shift β)⁻¹)).sum).im≤0 := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      simp only [List.map_cons,List.sum_cons,Complex.add_im]
      exact add_nonpos (hterm a (hh _ (by simp))).le (ih (fun b hb => hh b (by simp [hb])))
  cases bs with
  | nil => contradiction
  | cons a bs =>
    simp only [List.map_cons,List.sum_cons,Complex.add_im]
    exact add_neg_of_neg_of_nonpos (hterm _ (hbs _ (by simp))) (hw _ (fun b hb => hbs b (by simp [hb])))

/-- The complex normalized coefficient at derivative order d-j. -/
def normalizedRow (A : ℂ[X]) (n j : ℕ) (t : ℝ) : ℂ :=
  weight n j*(hasseDeriv j A).eval (t:ℂ)/A.eval (t:ℂ)

theorem normalizedRow_orientation (bs : List ℂ) (hbs : ∀ β∈bs, ‖β‖<1) (hne : bs≠[])
    (n : ℕ) (hn : 0<n) (t : ℝ) :
    normalizedRow (slopeSymbol bs) n 0 t=1 ∧ 0<(normalizedRow (slopeSymbol bs) n 1 t).im := by
  have hA := slopeSymbol_ne_upper bs hbs (t:ℂ) (by simp)
  have hlog := slope_log_im_neg bs hbs hne t
  constructor
  · simp [normalizedRow,hA]
  · have hh : normalizedRow (slopeSymbol bs) n 1 t =
        -(n:ℂ)*((slopeSymbol bs).derivative.eval (t:ℂ)/(slopeSymbol bs).eval (t:ℂ)) := by
      simp [normalizedRow,weight,Nat.ascFactorial_succ]; ring
    rw [hh]
    simp only [mul_im,neg_re,natCast_re,neg_im,natCast_im,neg_zero,zero_mul,add_zero]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (Nat.cast_pos.mpr hn)) hlog

/-- Evaluate the homogeneous principal symbol on the angular covector (−y,x). -/
def angularPrincipal (bs : List ℂ) (z : ℂ) : ℂ :=
  (bs.map (fun b => -ax b*ycoord z+ay b*xcoord z)).prod

theorem angularPrincipal_slope (bs : List ℂ) {z : ℂ} (hz : xcoord z≠0) :
    angularPrincipal bs z=xcoord z^bs.length*(slopeSymbol bs).eval (ycoord z/xcoord z) := by
  induction bs with
  | nil => simp [angularPrincipal,slopeSymbol]
  | cons b bs ih =>
    change (-ax b*ycoord z+ay b*xcoord z)*angularPrincipal bs z=_
    rw [ih,List.length_cons,pow_succ,slopeSymbol,eval_mul,affine,eval_sub,eval_C,eval_mul,eval_C,eval_X]
    field_simp
    ring

private theorem angularFactor (β z : ℂ) :
    -ax β*ycoord z+ay β*xcoord z = conj (twoMode (I/2) (-conj β) 1 z) := by
  have hh : conj (I/2) = -I/2 := by rw [map_div₀,conj_I,map_ofNat]
  simp only [twoMode,pow_one,map_mul,map_add,map_neg,hh,Complex.conj_conj]
  apply Complex.ext <;> norm_num [xcoord,ycoord,ax,ay,mul_re,mul_im] <;> ring

theorem angularPrincipal_winding (bs : List ℂ) (hbs : ∀ β∈bs, ‖β‖<1) (r : ℝ) (hr : 0<r) :
    circleWinding (angularPrincipal bs) r (-(bs.length:ℤ)) := by
  induction bs with
  | nil => simpa [angularPrincipal] using circleWinding_const hr 1 one_ne_zero
  | cons b bs ih =>
    have hb := hbs b (by simp)
    have hw := circleWinding_conj (twoMode_circleWinding (I/2) (-conj b)
      (div_ne_zero I_ne_zero (by norm_num)) (by simpa using hb) 1 r hr)
    have hh := circleWinding_mul hw (ih (fun j hj => hbs j (by simp [hj])))
    convert hh using 1
    · funext z; simp only [angularPrincipal,List.map_cons,List.prod_cons,angularFactor b z]
    · simp

end MixedLoewner.SlopeOperator
