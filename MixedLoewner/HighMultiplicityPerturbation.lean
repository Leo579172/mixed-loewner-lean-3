import MixedLoewner.ReciprocalDifferentialChart
import MixedLoewner.KernelJetPerturbation

/-! # High-multiplicity local replacement families

The input is replaced exactly by the polynomial model at the scaled
coordinate. Both input and output also possess nonzero reciprocal
profiles. These are the elementary two-chart form of the root confinement
step in the paper; they avoid introducing a separate complexification.
-/
noncomputable section
open Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant
open MixedLoewner.RamifiedTrace

/-- The same replacement on the complementary chart ε=tx. -/
def highReciprocalProfile (m : ℕ) (P : ℝ[X]) (c : ℝ) (R : ℝ→ℝ)
    (p : ℝ×ℝ) : ℝ := c+p.2*R p.2+c*∑ j∈Finset.range m, P.coeff j*p.1^(m-j)

theorem highReciprocalProfile_analytic (m : ℕ) (P : ℝ[X]) (c : ℝ)
    {R : ℝ→ℝ} (hR : AnalyticAt ℝ R 0) :
    AnalyticAt ℝ (highReciprocalProfile m P c R) (0,0) := by
  apply (analyticAt_const.add (analyticAt_snd.mul (hR.comp_of_eq analyticAt_snd rfl))).add
  apply analyticAt_const.mul
  apply Finset.analyticAt_sum
  intro j _
  exact analyticAt_const.mul (analyticAt_fst.pow (m-j))

theorem highReciprocalProfile_zero (m : ℕ) (P : ℝ[X]) (c : ℝ) (R : ℝ→ℝ) :
    highReciprocalProfile m P c R (0,0)=c := by
  have hz : ∑ j∈Finset.range m, P.coeff j*(0:ℝ)^(m-j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [zero_pow (by have := Finset.mem_range.mp hj; omega),mul_zero]
  simp only [highReciprocalProfile,zero_mul,add_zero,hz,mul_zero]

theorem highReciprocalProfile_chart (m : ℕ) (P : ℝ[X]) (c : ℝ) (g R : ℝ→ℝ)
    (remainder : g =ᶠ[𝓝 0] fun x=>c*x^m+x^(m+1)*R x) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0),
      highMultiplicityReplacement m P c g (p.1*p.2) p.2=p.2^m*highReciprocalProfile m P c R p := by
  filter_upwards [continuousAt_snd.tendsto.eventually remainder] with p hp
  have sum : (∑ j∈Finset.range m, P.coeff j*(p.1*p.2)^(m-j)*p.2^j)=
      p.2^m*∑ j∈Finset.range m, P.coeff j*p.1^(m-j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow]
    calc
      _ = P.coeff j*p.1^(m-j)*(p.2^(m-j)*p.2^j) := by ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (Finset.mem_range.mp hj).le]; ring
  change g p.2+c*(∑ j∈Finset.range m, P.coeff j*(p.1*p.2)^(m-j)*p.2^j)=_
  rw [hp,sum]
  simp only [highReciprocalProfile,pow_succ]
  ring

/-- The actual analytic remainder after the first nonzero input term. -/
theorem analytic_leading_remainder {g : ℝ→ℝ} (hg : AnalyticAt ℝ g 0)
    (m : ℕ) (c : ℝ) (low : ∀ j<m, iteratedDeriv j g 0=0)
    (top : iteratedDeriv m g 0=c*(m.factorial:ℝ)) :
    ∃ R : ℝ→ℝ, AnalyticAt ℝ R 0 ∧
      g =ᶠ[𝓝 0] fun x=>c*x^m+x^(m+1)*R x := by
  have powAna : AnalyticAt ℝ (fun x : ℝ=>c*x^m) 0 := analyticAt_const.mul (analyticAt_id.pow m)
  have jets (j : ℕ) (hj : j<m+1) : iteratedDeriv j (g-(fun x : ℝ=>c*x^m)) 0=0 := by
    rw [iteratedDeriv_sub hg.contDiffAt powAna.contDiffAt,
      iteratedDeriv_const_mul (analyticAt_id.pow m).contDiffAt,monomial_initial_jet]
    by_cases eq : j=m
    · subst j
      rw [if_pos rfl,top,sub_self]
    · rw [if_neg eq,low j (by omega),mul_zero,sub_self]
  obtain ⟨R,hR,_,factor⟩ := analytic_power_factor (hg.sub powAna) (m+1) jets
  refine ⟨R,hR,?_⟩
  filter_upwards [factor] with x hx
  change g x-c*x^m=x^(m+1)*R x at hx
  linarith

/-- The complete actual high-multiplicity input family, with its two
complementary analytic charts and its exact unperturbed parameter. -/
theorem exists_high_multiplicity_split (m : ℕ) (P : ℝ[X]) (monic : P.Monic)
    (degree : P.natDegree=m) (c : ℝ) {g : ℝ→ℝ} (hg : ∀ x, AnalyticAt ℝ g x)
    (low : ∀ j<m, iteratedDeriv j g 0=0)
    (top : iteratedDeriv m g 0=c*(m.factorial:ℝ)) :
    ∃ (f : ℝ→ℝ→ℝ) (G H : ℝ×ℝ→ℝ),
      (∀ ε x, AnalyticAt ℝ (f ε) x) ∧
      (∀ x, AnalyticAt ℝ (fun p : ℝ×ℝ=>f p.1 p.2) (0,x) ∧ f 0 x=g x) ∧
      (∀ u, AnalyticAt ℝ G (0,u) ∧ G (0,u)=c*P.eval u ∧
        ∀ᶠ p : ℝ×ℝ in 𝓝 (0,u), f p.1 (p.1*p.2)=p.1^m*G p) ∧
      AnalyticAt ℝ H (0,0) ∧ H (0,0)=c ∧
      ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), f (p.1*p.2) p.2=p.2^m*H p := by
  obtain ⟨R,hR,remainder⟩ := analytic_leading_remainder (hg 0) m c low top
  let f := highMultiplicityReplacement m P c g
  let G := highMultiplicityProfile m P c R
  let H := highReciprocalProfile m P c R
  refine ⟨f,G,H,?_,?_,?_,highReciprocalProfile_analytic m P c hR,
    highReciprocalProfile_zero m P c R,highReciprocalProfile_chart m P c g R remainder⟩
  · intro ε x
    exact (highMultiplicityReplacement_analytic m P c g (ε:=ε) (hg x)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  · intro x
    exact ⟨highMultiplicityReplacement_analytic m P c g (hg x),
      congrFun (highMultiplicityReplacement_zero m P c g) x⟩
  · intro u
    exact ⟨highMultiplicityProfile_analytic m P c hR u,
      highMultiplicityProfile_zero m P c R u,
      highMultiplicityReplacement_scaled m P monic degree c g R remainder u⟩

/-- The actual output shares the scaled polynomial derivative and a
nonvanishing reciprocal profile. -/
theorem high_family_output_charts {m k : ℕ} (hkm : k≤m) (A : Row)
    (hA : ∀ j≤k, AnalyticAt ℝ (A j) 0) (monic : A 0 0=1)
    (f : ℝ→ℝ→ℝ) (G H : ℝ×ℝ→ℝ)
    (hf : ∀ ε x, AnalyticAt ℝ (f ε) x)
    (joint : AnalyticAt ℝ (fun p : ℝ×ℝ=>f p.1 p.2) (0,0))
    (hG : ∀ u, AnalyticAt ℝ G (0,u))
    (scale : ∀ u, ∀ᶠ p : ℝ×ℝ in 𝓝 (0,u), f p.1 (p.1*p.2)=p.1^m*G p)
    (hH : AnalyticAt ℝ H (0,0))
    (recip : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), f (p.1*p.2) p.2=p.2^m*H p) :
    (∀ u, AnalyticAt ℝ (scaledRowProfile k A G) (0,u) ∧
      scaledRowProfile k A G (0,u)=angularDerivative G k (0,u) ∧
      ∀ᶠ p : ℝ×ℝ in 𝓝 (0,u), p.1≠0 →
        applyRow k A (f p.1) (p.1*p.2)=p.1^(m-k)*scaledRowProfile k A G p) ∧
    AnalyticAt ℝ (reciprocalRowProfile m k A H) (0,0) ∧
    reciprocalRowProfile m k A H (0,0)=(m.descFactorial k:ℝ)*H (0,0) ∧
    ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), p.2≠0 →
      applyRow k A (f (p.1*p.2)) p.2=p.2^(m-k)*reciprocalRowProfile m k A H p := by
  refine ⟨?_,reciprocalRowProfile_analytic m k A H hA hH,
    reciprocalRowProfile_zero m k A H monic,
    reciprocalRowProfile_chart joint hH m k hkm A (recip.mono fun p hp _=>hp)⟩
  intro u
  refine ⟨scaledRowProfile_analytic k A G hA u (hG u),scaledRowProfile_zero k A G monic u,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr (scale u),(hG u).eventually_analyticAt] with p hp hGp
  intro he
  have slice : (fun v=>f p.1 (p.1*v)) =ᶠ[𝓝 p.2] fun v=>p.1^m*G (p.1,v) := by
    have hc : ContinuousAt (fun v : ℝ=>(p.1,v)) p.2 := continuousAt_const.prodMk continuousAt_id
    exact hc.tendsto.eventually hp
  exact applyRow_of_scaled_profile he (hf p.1 (p.1*p.2)) hGp m k hkm A slice

end MixedLoewner.AngularSubresultant
