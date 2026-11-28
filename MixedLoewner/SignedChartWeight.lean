import MixedLoewner.WeightedChart
import MixedLoewner.ChartDivision
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Characteristic derivatives before the leading weight is identified

The analytic shape has a nonnegative power series even when the extracted
scalar power is temporarily negative. This permits comparison of an unknown
input order against the prescribed order of the projected field. -/

noncomputable section
open Complex Filter Set
open scoped Topology
namespace MixedLoewner.Characteristic

/-- Exact normalized profile for T−cX after removing the new weight. -/
def signedNext (e s : ℕ) (K : ℤ) (b' : ℝ → ℝ) (c : ℝ) (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  (1+c*b' z.1)*angular G z -
    c*z.1^(s-e)/(e:ℝ)*((K:ℝ)*G z + z.1*radial G z - s*z.2*angular G z)

theorem signedNext_analytic {G : ℝ × ℝ → ℝ} {b' : ℝ → ℝ} {v : ℝ}
    (hG : AnalyticAt ℝ G (0,v)) (hb : AnalyticAt ℝ b' 0) (c : ℝ) (e s : ℕ) (K : ℤ) :
    AnalyticAt ℝ (signedNext e s K b' c G) (0,v) := by
  have hD (w : ℝ × ℝ) : AnalyticAt ℝ (fun z => fderiv ℝ G z w) (0,v) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).analyticAt _).comp hG.fderiv
  have hbq : AnalyticAt ℝ (fun z : ℝ × ℝ => b' z.1) (0,v) := hb.comp_of_eq analyticAt_fst rfl
  have a₁ : AnalyticAt ℝ (fun z : ℝ × ℝ => (1+c*b' z.1)*angular G z) (0,v) := (analyticAt_const.add (analyticAt_const.mul hbq)).mul (hD (0,1))
  have a₂ : AnalyticAt ℝ (fun z : ℝ × ℝ => c*z.1^(s-e)/(e:ℝ)) (0,v) := by
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.mul (analyticAt_fst.pow _)).mul analyticAt_const
  exact a₁.sub (a₂.mul (((analyticAt_const.mul hG).add (analyticAt_fst.mul (hD (1,0)))).sub
    ((analyticAt_const.mul analyticAt_snd).mul (hD (0,1)))))

@[simp] theorem signedNext_boundary (e s : ℕ) (K : ℤ) (hes : e < s) {b' : ℝ → ℝ}
    (h0 : b' 0 = 0) (c : ℝ) (G : ℝ × ℝ → ℝ) (v : ℝ) :
    signedNext e s K b' c G (0,v) = angular G (0,v) := by
  simp [signedNext,h0,zero_pow (by omega : s-e ≠ 0)]

private theorem euler_pow (t : ℝ) (n : ℕ) : t*((n:ℝ)*t^(n-1)) = n*t^n := by
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]; ring

/-- The derivative formula at a point off the divisor. -/
theorem signed_transverse_step {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ} {B b' : ℝ → ℝ}
    {e s : ℕ} {K : ℤ} (he : 0 < e) (hes : e < s) {t v : ℝ} (ht : 0 < t)
    (hF : DifferentiableAt ℝ F (polyChart B e s (t,v))) (hG : DifferentiableAt ℝ G (t,v))
    (hB : HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    (hval : (fun z => F (polyChart B e s z)) =ᶠ[𝓝 (t,v)] fun z => z.1^K*G z)
    (c : ℝ) :
    (fderiv ℝ F (polyChart B e s (t,v))) (transDirection c) =
      t^(K-(s:ℤ)) * signedNext e s K b' c G (t,v) := by
  let D := fderiv ℝ F (polyChart B e s (t,v))
  have htu : HasDerivAt (fun a => polyChart B e s (a,v))
      (((e:ℝ)*t^(e-1)) • (1:ℂ) + ((e:ℝ)*t^(e-1)*b' t + (s:ℝ)*t^(s-1)*v) • I) t :=
    ((hasDerivAt_pow e t).smul_const (1:ℂ)).add ((hB.add ((hasDerivAt_pow s t).mul_const v)).smul_const I)
  have hva : HasDerivAt (fun a => polyChart B e s (t,a)) (t^s • I) v := by
    have lin : HasDerivAt (fun a : ℝ => B t + t^s*a) (t^s) v := by
      simpa using ((hasDerivAt_id v).const_mul (t^s)).const_add (B t)
    exact (lin.smul_const I).const_add (t^e • (1:ℂ))
  have tx : Tendsto (fun a : ℝ => (a,v)) (𝓝 t) (𝓝 (t,v)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have tv : Tendsto (fun a : ℝ => (t,a)) (𝓝 v) (𝓝 (t,v)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have gu : HasDerivAt (fun a => G (a,v)) (radial G (t,v)) t :=
    hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t v))
  have gv : HasDerivAt (fun a => G (t,a)) (angular G (t,v)) v :=
    hG.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v t).prodMk (hasDerivAt_id v))
  have h1 := (hF.hasFDerivAt.comp_hasDerivAt t htu).unique
    (((hasDerivAt_zpow K t (Or.inl ht.ne')).mul gu).congr_of_eventuallyEq (tx.eventually hval))
  have h2 := (hF.hasFDerivAt.comp_hasDerivAt v hva).unique
    ((gv.const_mul (t^K)).congr_of_eventuallyEq (tv.eventually hval))
  change D (_ • (1:ℂ) + _ • I) = _ at h1
  change D (_ • I) = _ at h2
  simp only [map_add,map_smul,smul_eq_mul] at h1 h2
  have hT : D I = t^(K-(s:ℤ))*angular G (t,v) := by
    apply (mul_left_cancel₀ (pow_pos ht s).ne')
    rw [h2,← zpow_natCast t s,← mul_assoc,← zpow_add₀ ht.ne']
    congr 2; omega
  have hE : (e:ℝ)*t^e*(D 1+b' t*D I) =
      t^K*((K:ℝ)*G (t,v) + t*radial G (t,v) - s*v*angular G (t,v)) := by
    calc
      _ = t*((e*t^(e-1))*D 1+(e*t^(e-1)*b' t+s*t^(s-1)*v)*D I) - s*v*(t^s*D I) := by
        linear_combination -(D 1+b' t*D I) * euler_pow t e - (v*D I)*euler_pow t s
      _ = _ := by
        rw [h1,h2]
        have hk : t*((K:ℝ)*t^(K-1))=(K:ℝ)*t^K := by rw [zpow_sub₀ ht.ne',zpow_one]; field_simp
        linear_combination G (t,v) * hk
  have te : t^s = t^e*t^(s-e) := by rw [← pow_add]; congr 1; omega
  have hs : D 1 + b' t*D I = t^(K-(s:ℤ))*t^(s-e)/(e:ℝ) *
      ((K:ℝ)*G (t,v) + t*radial G (t,v) - s*v*angular G (t,v)) := by
    have hcalc := congrArg (fun z : ℝ => z / ((e:ℝ)*t^e)) hE
    have hen : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    have hK : t^K = t^(K-(s:ℤ))*t^s := by rw [← zpow_natCast t s,← zpow_add₀ ht.ne',sub_add_cancel]
    rw [hK,te] at hcalc
    field_simp [hen,ht.ne'] at hcalc ⊢
    apply (mul_left_cancel₀ (pow_pos ht e).ne')
    linear_combination hcalc
  have hec : transDirection c = -c • (1:ℂ) + I := by simp [transDirection, Complex.real_smul]
  change D (transDirection c) = _
  rw [hec]
  simp only [map_add,map_smul,smul_eq_mul,signedNext]
  linear_combination -c*hs + (1+c*b' t)*hT

/-- The profile remaining after a list of characteristic derivatives.
Here k is the exponent of the output after all the listed derivatives. -/
def signedDerived (e s : ℕ) (b' : ℝ → ℝ) :
    List ℝ → ℤ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | [], _, G => G
  | c::cs, k, G => signedNext e s (k+s) b' c (signedDerived e s b' cs (k+s) G)

theorem signedDerived_analytic {G : ℝ × ℝ → ℝ} {b' : ℝ → ℝ} {v : ℝ}
    (hG : AnalyticAt ℝ G (0,v)) (hb : AnalyticAt ℝ b' 0) (cs : List ℝ) (e s : ℕ) (k : ℤ) :
    AnalyticAt ℝ (signedDerived e s b' cs k G) (0,v) := by
  induction cs generalizing k with
  | nil => exact hG
  | cons c cs ih => exact signedNext_analytic (ih (k+s)) hb c e s (k+s)

private theorem angular_restrict {G : ℝ × ℝ → ℝ} {t v : ℝ} (hG : AnalyticAt ℝ G (t,v)) :
    angular G (t,v) = deriv (fun w => G (t,w)) v :=
  (hG.differentiableAt.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v t).prodMk (hasDerivAt_id v))).deriv.symm

/-- The special-fiber profile is the ordinary angular derivative of the input,
with no dependence on which characteristic directions were used. -/
theorem signedDerived_boundary {e s : ℕ} (hes : e < s) {b' : ℝ → ℝ} (hb : AnalyticAt ℝ b' 0)
    (h0 : b' 0 = 0) (cs : List ℝ) (k : ℤ) {G : ℝ × ℝ → ℝ} {v : ℝ}
    (hG : AnalyticAt ℝ G (0,v)) :
    signedDerived e s b' cs k G (0,v) = iteratedDeriv cs.length (fun w => G (0,w)) v := by
  induction cs generalizing k v with
  | nil => simp [signedDerived]
  | cons c cs ih =>
    let H := signedDerived e s b' cs (k+s) G
    have heq : (fun w => H (0,w)) =ᶠ[𝓝 v] iteratedDeriv cs.length (fun w => G (0,w)) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id (x := 𝓝 v))).eventually hG.eventually_analyticAt
        |>.mono fun _ h => ih (k+s) h
    rw [signedDerived,signedNext_boundary e s _ hes h0,angular_restrict (signedDerived_analytic hG hb _ _ _ _),
      List.length_cons,iteratedDeriv_succ]
    exact heq.deriv_eq

/-- A positive-side germ equality of a jointly normalized chart. -/
def SignedCarries (B : ℝ → ℝ) (e s : ℕ) (k : ℤ) (v : ℝ) (F : ℂ → ℝ) (G : ℝ × ℝ → ℝ) : Prop :=
  ∀ᶠ z : ℝ × ℝ in 𝓝 (0,v), 0 < z.1 → F (polyChart B e s z) = z.1^k*G z

theorem signed_directions_normalized {B b' : ℝ → ℝ} {e s : ℕ} (he : 0 < e) (hes : e < s)
    (hb : AnalyticAt ℝ b' 0) (hB : ∀ᶠ t in 𝓝 0, HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ} {v : ℝ} (hG : AnalyticAt ℝ G (0,v))
    (hF : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,v), 0 < z.1 → AnalyticAt ℝ F (polyChart B e s z))
    (cs : List ℝ) (k : ℤ) (hval : SignedCarries B e s (k+(cs.length:ℤ)*s) v F G) :
    SignedCarries B e s k v (directions (cs.map transDirection) F) (signedDerived e s b' cs k G) := by
  induction cs generalizing k with
  | nil => simpa [directions,signedDerived] using hval
  | cons c cs ih =>
    have ht := ih (k+s) (by convert hval using 1; simp; ring)
    have han := signedDerived_analytic hG hb cs e s (k+s)
    have hBn : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,v), HasDerivAt B ((e:ℝ)*z.1^(e-1)*b' z.1) z.1 :=
      (show Tendsto Prod.fst (𝓝 ((0,v) : ℝ × ℝ)) (𝓝 0) from continuous_fst.continuousAt.tendsto).eventually hB
    unfold SignedCarries at ht ⊢
    filter_upwards [hF,han.eventually_analyticAt,hBn,eventually_eventually_nhds.mpr ht] with z hf hg hb' hlocal
    intro hz
    have hpos : ∀ᶠ y : ℝ × ℝ in 𝓝 z, 0 < y.1 :=
      continuous_fst.continuousAt.tendsto.eventually (lt_mem_nhds hz)
    have heq := (hlocal.and hpos).mono fun y h => h.1 h.2
    simpa only [add_sub_cancel_right] using signed_transverse_step he hes hz (directions_analyticAt (hf hz) _).differentiableAt hg.differentiableAt
      hb' heq c

end MixedLoewner.Characteristic
