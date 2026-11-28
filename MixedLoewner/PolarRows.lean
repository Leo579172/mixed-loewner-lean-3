import MixedLoewner.PolarField
import MixedLoewner.AngularRowTests
import MixedLoewner.HomogeneousAngularAction

/-! Intrinsic, analytic periodic angular coefficient rows in the polar
coordinate θ. Their action represents the polar recursion on every analytic
real test function. -/
noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

def realAction (a : ℝ → ℂ) (p q : Row) : Row :=
  scale (fun t => (a t).re) p - scale (fun t => (a t).im) q

def imagAction (a : ℝ → ℂ) (p q : Row) : Row :=
  scale (fun t => (a t).im) p + scale (fun t => (a t).re) q

/-- The actual coefficient rows before division by the angular principal symbol. -/
def polarRows : List ℂ → ℕ → Row × Row
  | [], _ => (identityRow,0)
  | v::bs,m =>
    let (p,q) := polarRows bs (m+1)
    let a := fun t => (m+1:ℕ)*radialVelocity v t
    let V := angularVelocity v
    (delay (realAction a p q) + realAction V (prolong p) (prolong q),
     delay (imagAction a p q) + imagAction V (prolong p) (prolong q))

private def pair (x y : ℝ) := (x:ℂ)+I*(y:ℂ)
@[simp] private theorem pair_re (x y : ℝ) : (pair x y).re=x := by simp [pair]
@[simp] private theorem pair_im (x y : ℝ) : (pair x y).im=y := by simp [pair]

theorem angle_analytic (θ : ℝ) : AnalyticAt ℝ angle θ := by
  have he : angle = fun t => ((Real.cos t:ℝ):ℂ) + I*(Real.sin t:ℝ) := by
    funext t; exact (Complex.re_add_im (angle t)).symm.trans (by rw [mul_comm _ I]; rfl)
  rw [he]
  exact ((ofRealCLM.analyticAt _).comp Real.contDiff_cos.contDiffAt.analyticAt).fun_add
    (analyticAt_const.fun_mul ((ofRealCLM.analyticAt _).comp Real.contDiff_sin.contDiffAt.analyticAt))

private theorem velocity_an (b : ℂ) (θ : ℝ) :
    AnalyticAt ℝ (radialVelocity b) θ ∧ AnalyticAt ℝ (angularVelocity b) θ := by
  have h := angle_analytic θ
  exact ⟨(((conjCLE.toContinuousLinearMap.analyticAt _).comp h).fun_add (analyticAt_const.fun_mul h)).div analyticAt_const (by norm_num),
    (analyticAt_const.fun_mul ((ycoord.analyticAt _).comp h)).fun_add
      (analyticAt_const.fun_mul ((xcoord.analyticAt _).comp h))⟩

private theorem reg_smul {a : ℝ → ℝ} {p : Row} {t : ℝ} (ha : AnalyticAt ℝ a t) (hp : RegularAt p t) :
    RegularAt (scale a p) t := fun j => ha.fun_mul (hp j)

private theorem reg_pair {a : ℝ → ℂ} {p q : Row} {t : ℝ} (ha : AnalyticAt ℝ a t) (hp : RegularAt p t) (hq : RegularAt q t) :
    RegularAt (realAction a p q) t ∧ RegularAt (imagAction a p q) t := by
  have hr := (reCLM.analyticAt _).comp ha
  have hi := (imCLM.analyticAt _).comp ha
  exact ⟨fun j => (hr.fun_mul (hp j)).fun_sub (hi.fun_mul (hq j)),
    fun j => (hi.fun_mul (hp j)).fun_add (hr.fun_mul (hq j))⟩

theorem polarRows_regular (bs : List ℂ) (m : ℕ) (t : ℝ) :
    RegularAt (polarRows bs m).1 t ∧ RegularAt (polarRows bs m).2 t := by
  induction bs generalizing m with
  | nil => exact ⟨fun j => by cases j <;> exact analyticAt_const,fun _ => analyticAt_const⟩
  | cons b bs ih =>
    obtain ⟨hp,hq⟩ := ih (m+1)
    obtain ⟨ha,hV⟩ := velocity_an b t
    have hC := reg_pair ((analyticAt_const (v:=((m+1:ℕ):ℂ))).fun_mul ha) hp hq
    have hD := reg_pair hV (regular_prolong hp) (regular_prolong hq)
    exact ⟨fun i => ((regular_delay hC.1) i).fun_add (hD.1 i),fun i => ((regular_delay hC.2) i).fun_add (hD.2 i)⟩

private theorem bound_prolong {p : Row} {d : ℕ} (h : Bounded p d) : Bounded (prolong p) (d+1) := by
  intro j hj; cases j with
  | zero => omega
  | succ j => funext t; simp [prolong,h j (by omega),h (j+1) (by omega)]

theorem polarRows_bounded (bs : List ℂ) (m : ℕ) :
    Bounded (polarRows bs m).1 bs.length ∧ Bounded (polarRows bs m).2 bs.length := by
  induction bs generalizing m with
  | nil => exact ⟨fun j hj => by cases j with | zero => omega | succ j => rfl, fun _ _ => rfl⟩
  | cons b bs ih =>
    obtain ⟨hp,hq⟩ := ih (m+1)
    have usual (j : ℕ) (hj : (b::bs).length < j) :
        (polarRows (b::bs) m).1 j=0 ∧ (polarRows (b::bs) m).2 j=0 := by
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.length_cons] at hj
        constructor <;> funext t <;> simp [polarRows,realAction,imagAction,scale,delay,
          hp j (by omega),hq j (by omega),bound_prolong hp (j+1) hj,bound_prolong hq (j+1) hj]
    exact ⟨fun j h => (usual j h).1,fun j h => (usual j h).2⟩

private theorem linear_action (d : ℕ) (a : ℝ → ℂ) (p q : Row) (f : ℝ → ℝ) (t : ℝ) :
    applyRow d (realAction a p q) f t = (a t * pair (applyRow d p f t) (applyRow d q f t)).re ∧
    applyRow d (imagAction a p q) f t = (a t * pair (applyRow d p f t) (applyRow d q f t)).im := by
  simp only [realAction,imagAction,applyRow_add,applyRow_sub,applyRow_scale,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    Complex.mul_re,Complex.mul_im,pair_re,pair_im]
  exact ⟨trivial,add_comm _ _⟩

/-- At every real angle, with no excluded meridian, these coefficient rows
represent the intrinsic polar recursion. -/
theorem polarRows_action (bs : List ℂ) (m : ℕ) {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    polarApply bs m (fun u => (f u:ℂ)) t =
      pair (applyRow bs.length (polarRows bs m).1 f t) (applyRow bs.length (polarRows bs m).2 f t) := by
  induction bs generalizing m t with
  | nil => simp [polarApply,polarRows,applyRow,identityRow,pair]
  | cons b bs ih =>
    let p := (polarRows bs (m+1)).1
    let q := (polarRows bs (m+1)).2
    let F := applyRow bs.length p f
    let G := applyRow bs.length q f
    obtain ⟨rp,rq⟩ := polarRows_regular bs (m+1) t
    obtain ⟨bp,bq⟩ := polarRows_bounded bs (m+1)
    have hF := (applyRow_regular bs.length rp hf).differentiableAt.hasDerivAt
    have hG := (applyRow_regular bs.length rq hf).differentiableAt.hasDerivAt
    have he : polarApply bs (m+1) (fun u => (f u:ℂ)) =ᶠ[𝓝 t] fun u => pair (F u) (G u) :=
      hf.eventually_analyticAt.mono fun u hu => ih (m+1) hu
    have hD : deriv (polarApply bs (m+1) (fun u => (f u:ℂ))) t = pair (deriv F t) (deriv G t) := by
      rw [he.deriv_eq]
      exact ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t hF).add
        ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t hG).const_smul I)).deriv
    let a := fun u => ((m+1:ℕ):ℂ) * radialVelocity b u
    let V := angularVelocity b
    have pr := (applyRow_prolong bs.length (q:=p) rp bp hf).self_of_nhds
    have qr := (applyRow_prolong bs.length (q:=q) rq bq hf).self_of_nhds
    have ep := linear_action bs.length a p q f t
    have eq := linear_action (bs.length+1) V (prolong p) (prolong q) f t
    rw [pr,qr] at eq
    change a t * polarApply bs (m+1) _ t + V t*deriv (polarApply bs (m+1) _) t =
      pair (applyRow (bs.length+1) (delay (realAction a p q) + realAction V (prolong p) (prolong q)) f t)
        (applyRow (bs.length+1) (delay (imagAction a p q) + imagAction V (prolong p) (prolong q)) f t)
    rw [he.self_of_nhds,hD]
    simp only [applyRow_add,Pi.add_apply,applyRow_delay,ep.1,ep.2,eq.1,eq.2]
    apply Complex.ext <;> simp only [add_re,add_im,pair_re,pair_im] <;> rfl

theorem polarRows_principal (bs : List ℂ) (m : ℕ) (t : ℝ) :
    pair ((polarRows bs m).1 0 t) ((polarRows bs m).2 0 t) = angularPrincipal bs (angle t) := by
  induction bs generalizing m with
  | nil => simp [polarRows,identityRow,pair,angularPrincipal]
  | cons v bs ih =>
    let a := angularVelocity v t
    let p := (polarRows bs (m+1)).1 0 t
    let q := (polarRows bs (m+1)).2 0 t
    change pair (0 + (a.re*p-a.im*q)) (0+(a.im*p+a.re*q)) = a * angularPrincipal bs (angle t)
    rw [← ih (m+1)]
    apply Complex.ext <;> simp only [pair_re,pair_im,zero_add,mul_re,mul_im] <;> first | rfl | exact add_comm _ _

theorem angularPrincipal_ne (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (t : ℝ) : angularPrincipal bs (angle t) ≠ 0 := by
  let u := angle t
  have hue := angle_norm t
  have h := angularPrincipal_rotation u hue bs 1
  have hb' := rotateFactors_admissible u hue bs hb
  have hn := slopeSymbol_ne_upper _ hb' 0 (by simp)
  have hs := angularPrincipal_slope (rotateFactors u bs) (z:=1) (by simp [xcoord])
  simp [xcoord,ycoord] at hs
  intro e
  have hz : angularPrincipal (rotateFactors u bs) 1 = 0 := by simpa [u,e] using h
  exact hn (hs.symm.trans hz)

private theorem AP_an (bs : List ℂ) (θ : ℝ) : AnalyticAt ℝ (fun t => angularPrincipal bs (angle t)) θ := by
  induction bs with
  | nil => exact analyticAt_const
  | cons b bs ih => exact (velocity_an b θ).2.fun_mul ih

/-- Initial real and imaginary coefficient rows after division by the intrinsic
principal angular symbol. They are defined in one coordinate on all of ℝ. -/
def normalizedPolarRows (bs : List ℂ) (m : ℕ) : Row × Row :=
  let a := fun θ => (angularPrincipal bs (angle θ))⁻¹
  let R := polarRows bs m
  (realAction a R.1 R.2,imagAction a R.1 R.2)

theorem normalizedPolar_regular (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (m : ℕ) (t : ℝ) :
    RegularAt (normalizedPolarRows bs m).1 t ∧ RegularAt (normalizedPolarRows bs m).2 t :=
  reg_pair ((AP_an bs t).inv (angularPrincipal_ne bs hb t)) (polarRows_regular bs m t).1 (polarRows_regular bs m t).2

theorem normalizedPolar_bounded (bs : List ℂ) (m : ℕ) :
    Bounded (normalizedPolarRows bs m).1 bs.length ∧ Bounded (normalizedPolarRows bs m).2 bs.length := by
  obtain ⟨hp,hq⟩ := polarRows_bounded bs m
  constructor <;> intro j hj <;> funext t <;> simp [normalizedPolarRows,realAction,imagAction,scale,hp j hj,hq j hj]

theorem normalizedPolar_head (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (m : ℕ) :
    (normalizedPolarRows bs m).1 0 = 1 ∧ (normalizedPolarRows bs m).2 0=0 := by
  have h (t : ℝ) := mul_inv_cancel₀ (angularPrincipal_ne bs hb t)
  have he (t : ℝ) : (angularPrincipal bs (angle t))⁻¹ *
      pair ((polarRows bs m).1 0 t) ((polarRows bs m).2 0 t)=1 := by
    rw [polarRows_principal,inv_mul_cancel₀ (angularPrincipal_ne bs hb t)]
  constructor <;> funext t
  · exact (by simpa only [mul_re,pair_re,pair_im,one_re] using congrArg Complex.re (he t))
  · simpa only [mul_im,pair_re,pair_im,one_im,add_comm] using congrArg Complex.im (he t)

theorem normalizedPolar_action (bs : List ℂ) (m : ℕ) {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    let P := (normalizedPolarRows bs m).1
    let Q := (normalizedPolarRows bs m).2
    applyRow bs.length P f t = (polarApply bs m (fun u => (f u:ℂ)) t / angularPrincipal bs (angle t)).re ∧
    applyRow bs.length Q f t = (polarApply bs m (fun u => (f u:ℂ)) t / angularPrincipal bs (angle t)).im := by
  rw [polarRows_action bs m hf,div_eq_inv_mul]
  exact linear_action bs.length (fun t => (angularPrincipal bs (angle t))⁻¹) _ _ _ _

private theorem periodic_derivative {h : ℝ → ℝ} {p : ℝ} (hh : Function.Periodic h p) :
    Function.Periodic (deriv h) p := by
  intro x
  rw [← deriv_comp_add_const,show (fun y => h (y+p))=h from funext hh]

private theorem angle_periodic : Function.Periodic angle (2*Real.pi) := by
  intro x; simp [angle,Real.sin_add_two_pi,Real.cos_add_two_pi]

private theorem periodic_prolong {P : Row} {T : ℝ} (hP : ∀ i, Function.Periodic (P i) T) (j : ℕ) :
    Function.Periodic (prolong P j) T := by
  cases j with
  | zero => exact hP 0
  | succ j => exact (hP (j+1)).add (periodic_derivative (hP j))

private theorem periodic_actions {a : ℝ → ℂ} {P Q : Row} {T : ℝ} (ha : Function.Periodic a T)
    (hP : ∀ i, Function.Periodic (P i) T) (hQ : ∀ i, Function.Periodic (Q i) T) :
    (∀ i, Function.Periodic (realAction a P Q i) T) ∧ (∀ i, Function.Periodic (imagAction a P Q i) T) := by
  constructor <;> intro i x <;> simp only [realAction,imagAction,scale,Pi.sub_apply,Pi.add_apply,ha x,hP i x,hQ i x]

private theorem periodic_delay {P : Row} {T : ℝ} (hP : ∀ i, Function.Periodic (P i) T) (j : ℕ) :
    Function.Periodic (delay P j) T := by cases j with | zero => exact fun _ => rfl | succ j => exact hP j

theorem normalizedPolar_periodic (bs : List ℂ) (m : ℕ) :
    (∀i, Function.Periodic ((normalizedPolarRows bs m).1 i) (2*Real.pi)) ∧
    (∀i, Function.Periodic ((normalizedPolarRows bs m).2 i) (2*Real.pi)) := by
  have hp (l : List ℂ) (n : ℕ) : (∀i, Function.Periodic ((polarRows l n).1 i) (2*Real.pi)) ∧
      (∀i, Function.Periodic ((polarRows l n).2 i) (2*Real.pi)) := by
    induction l generalizing n with
    | nil => exact ⟨fun j x => by cases j <;> rfl,fun _ _ => rfl⟩
    | cons b l ih =>
      obtain ⟨pr,qr⟩ := ih (n+1)
      have du := periodic_actions (a:=fun x => ((n+1:ℕ):ℂ)*radialVelocity b x)
        (fun x => by simp only [radialVelocity,angle_periodic x]) pr qr
      have dv := periodic_actions (a:=angularVelocity b) (fun x => by simp only [angularVelocity,angle_periodic x])
        (periodic_prolong pr) (periodic_prolong qr)
      exact ⟨fun j => (periodic_delay du.1 j).add (dv.1 j), fun j => (periodic_delay du.2 j).add (dv.2 j)⟩
  exact periodic_actions (a:=fun t => (angularPrincipal bs (angle t))⁻¹) (fun x => by simp only [angle_periodic x])
    (hp bs m).1 (hp bs m).2

end MixedLoewner.SlopeOperator
