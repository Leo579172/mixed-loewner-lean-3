import MixedLoewner.AngularInputMultiplicity
import MixedLoewner.EffectiveAngleTrace
import MixedLoewner.CrossingNormalization

/-! Exact local contact of the angular mixed operator at an oriented input
tangent. Each admissible factor differentiates the leading term once, with
its nonzero transverse symbol as coefficient. -/
noncomputable section
open Complex Filter Set
open scoped Topology ComplexConjugate
namespace MixedLoewner.SlopeOperator
open Analytic Crossings

/-- A complex-valued real angular germ of exact order n and leading coefficient c. -/
def AngularContact (f : ℝ→ℂ) (x : ℝ) (n : ℕ) (c : ℂ) : Prop :=
  c≠0 ∧ ∃ V : ℝ→ℂ, AnalyticAt ℝ V x ∧ V x=c ∧
    ∀ᶠ t in 𝓝 x, f t=((t-x:ℝ):ℂ)^n*V t

private theorem step_angular_contact {f a v : ℝ→ℂ} {x : ℝ} {n : ℕ} {c : ℂ}
    (h : AngularContact f x (n+1) c) (ha : AnalyticAt ℝ a x) (hv : AnalyticAt ℝ v x) (vn : v x≠0) :
    AngularContact (fun t=>a t*f t+v t*deriv f t) x n (((n+1:ℕ):ℂ)*v x*c) := by
  obtain ⟨cn,U,hU,u0,fac⟩ := h
  let T := fun t : ℝ=>((t-x:ℝ):ℂ)
  let V := fun t=>a t*T t*U t+v t*(((n+1:ℕ):ℂ)*U t+T t*deriv U t)
  have dt (t : ℝ) : HasDerivAt T 1 t := by simpa [T] using ((hasDerivAt_id t).sub_const x).ofReal_comp
  have atT : AnalyticAt ℝ T x := (ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine ⟨mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) vn) cn,V,
    ((ha.mul atT).mul hU).add (hv.mul ((analyticAt_const.mul hU).add (atT.mul hU.deriv))),?_,?_⟩
  · simp [V,T,u0]; ring
  · change f =ᶠ[𝓝 x] (fun y=>T y^(n+1)*U y) at fac
    filter_upwards [fac,fac.deriv,hU.eventually_analyticAt] with t ft df hu
    have dp : HasDerivAt (fun y=>T y^(n+1)) (((n+1:ℕ):ℂ)*T t^n) t := by
      simpa [T,Complex.ofReal_pow,Complex.ofReal_mul] using ((((hasDerivAt_id t).sub_const x).pow (n+1)).ofReal_comp)
    have dh := (dp.mul hu.differentiableAt.hasDerivAt).deriv
    change deriv f t = deriv (fun y=>T y^(n+1)*U y) t at df
    change deriv (fun y=>T y^(n+1)*U y) t = _ at dh
    rw [ft,df,dh]
    change _ = T t^n*V t
    dsimp only [V]
    change a t*(T t^(n+1)*U t)+_ = _
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,pow_succ]
    ring

theorem polar_exact_contact (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (e m : ℕ)
    {f : ℝ→ℂ} {t : ℝ} {c : ℂ} (hm : bs.length≤m) (h : AngularContact f t m c) :
    AngularContact (polarApply bs e f) t (m-bs.length)
      ((m.descFactorial bs.length:ℂ)*angularPrincipal bs (angle t)*c) := by
  induction bs generalizing e with
  | nil => simpa [polarApply,angularPrincipal] using h
  | cons b bs ih =>
    have hh := ih (fun v hv=>hb v (List.mem_cons_of_mem _ hv)) (e+1) (by simp at hm; omega)
    let n := m-(b::bs).length
    have eq : m-bs.length=n+1 := by dsimp [n]; simp only [List.length_cons] at *; omega
    rw [eq] at hh
    have aa : AnalyticAt ℝ (fun s=>((e+1:ℕ):ℂ)*radialVelocity b s) t :=
      analyticAt_const.fun_mul ((((conjCLE.toContinuousLinearMap.analyticAt _).comp (angle_analytic t)).fun_add
        (analyticAt_const.fun_mul (angle_analytic t))).div analyticAt_const (by norm_num))
    have va : AnalyticAt ℝ (angularVelocity b) t :=
      (analyticAt_const.fun_mul ((ycoord.analyticAt _).comp (angle_analytic t))).fun_add
        (analyticAt_const.fun_mul ((xcoord.analyticAt _).comp (angle_analytic t)))
    have vn : angularVelocity b t≠0 := by
      have hb' : ∀ x∈[b], ‖x‖<1 := fun x hx=>hb x (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx)))
      simpa [angularPrincipal,angularVelocity] using angularPrincipal_ne [b] hb' t
    have out := step_angular_contact hh aa va vn
    convert out using 1
    change (m.descFactorial (bs.length+1):ℂ)*(angularVelocity b t*angularPrincipal bs (angle t))*c=_
    rw [Nat.descFactorial_succ,Nat.cast_mul,eq]
    ring

end MixedLoewner.SlopeOperator
