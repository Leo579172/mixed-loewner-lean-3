import MixedLoewner.HighMultiplicityPerturbation
import MixedLoewner.PolynomialWeightedModel
import MixedLoewner.ScaledPolynomialRootCount

/-! # The exact high-multiplicity local weighted counts

The polynomial model and both actual scaling charts give the two simple
zero counts on one fixed interval. The reciprocal-chart argument replaces
only the no-escape part of the paper's Rouché proof; the perturbation and
its leading polynomial are exactly the ones in §14.4.
-/
noncomputable section
open Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant
open MixedLoewner.RamifiedTrace MixedLoewner.Analytic
open private polynomial_eval_real_analytic from MixedLoewner.WeightedRolleScaling

/-- A generic scaled polynomial central value determines the output's
central polynomial by ordinary differentiation. -/
theorem scaledRowProfile_polynomial_zero (k : ℕ) (A : Row) (monic : A 0 0=1)
    (G : ℝ×ℝ→ℝ) (hG : ∀ u, AnalyticAt ℝ G (0,u)) (P : ℝ[X]) (c : ℝ)
    (model : ∀ u, G (0,u)=c*P.eval u) (u : ℝ) :
    scaledRowProfile k A G (0,u)=c*((Polynomial.derivative^[k]) P).eval u := by
  rw [scaledRowProfile_zero k A G monic,angularDerivative_slice (hG u) k]
  have central : (fun v=>G (0,v))=(fun v=>c*P.eval v) := funext model
  rw [central,iteratedDeriv_const_mul (polynomial_eval_real_analytic P u).contDiffAt,
    MixedLoewner.Crossings.iterated_polynomial_eval]

/-- The high-order local replacement simultaneously realizes the exact
weighted input and output credits. The radius remains freely shrinkable
before the single perturbation parameter is chosen. -/
theorem high_multiplicity_local_replacement (N k m : ℕ) (hN : 0<N) (hk : 0<k)
    (hkm : k<m) (hm : m≤k+2*N-1) (A : Row)
    (hA : ∀ j≤k, AnalyticAt ℝ (A j) 0) (monic : A 0 0=1)
    {g : ℝ→ℝ} (hg : ∀ x, AnalyticAt ℝ g x) (c : ℝ) (hc : c≠0)
    (low : ∀ j<m, iteratedDeriv j g 0=0)
    (top : iteratedDeriv m g 0=c*(m.factorial:ℝ)) (rmax : ℝ) (hrmax : 0<rmax) :
    ∃ f : ℝ→ℝ→ℝ,
      (∀ ε x, AnalyticAt ℝ (f ε) x) ∧
      (∀ ε x, AnalyticAt ℝ (fun p : ℝ×ℝ=>f p.1 p.2) (ε,x)) ∧
      f 0=g ∧ ∃ r₀ : ℝ, 0<r₀ ∧ r₀<rmax ∧ ∀ r : ℝ, 0<r → r≤r₀ →
      ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∃ S T : Finset ℝ,
        (∀ x, x∈S ↔ x∈Icc (-r) r ∧ f ε x=0) ∧
        (∀ x, x∈T ↔ x∈Icc (-r) r ∧ applyRow k A (f ε) x=0) ∧
        (S.card:ℤ)=min (m:ℤ) (2*((N+k:ℕ):ℤ)-m) ∧
        (T.card:ℤ)=min ((m-k:ℕ):ℤ) (2*(N:ℤ)-(m-k:ℕ)) ∧
        (∀ x∈S, x∈Ioo (-r/2) (r/2) ∧ deriv (f ε) x≠0) ∧
        (∀ x∈T, x∈Ioo (-r/2) (r/2) ∧ deriv (applyRow k A (f ε)) x≠0) := by
  obtain ⟨P,hP,degree,simpleP,countP,simpleD,countD⟩ :=
    PolynomialModel.polynomial_model N k m hN hk hkm hm
  obtain ⟨R,hR,remainder⟩ := analytic_leading_remainder (hg 0) m c low top
  let f := highMultiplicityReplacement m P c g
  let G := highMultiplicityProfile m P c R
  let H := highReciprocalProfile m P c R
  have fAnalytic (ε x : ℝ) : AnalyticAt ℝ (f ε) x :=
    (highMultiplicityReplacement_analytic m P c g (ε:=ε) (hg x)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have joint (ε x : ℝ) : AnalyticAt ℝ (fun p : ℝ×ℝ=>f p.1 p.2) (ε,x) :=
    highMultiplicityReplacement_analytic m P c g (hg x)
  have hG (u : ℝ) : AnalyticAt ℝ G (0,u) := highMultiplicityProfile_analytic m P c hR u
  have model (u : ℝ) : G (0,u)=c*P.eval u := highMultiplicityProfile_zero m P c R u
  have scale (u : ℝ) : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,u), f p.1 (p.1*p.2)=p.1^m*G p :=
    highMultiplicityReplacement_scaled m P hP degree c g R remainder u
  have hH : AnalyticAt ℝ H (0,0) := highReciprocalProfile_analytic m P c hR
  have Hzero : H (0,0)=c := highReciprocalProfile_zero m P c R
  have reciprocal : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), f (p.1*p.2) p.2=p.2^m*H p :=
    highReciprocalProfile_chart m P c g R remainder
  have output := high_family_output_charts hkm.le A hA monic f G H fAnalytic (joint 0 0)
    hG scale hH reciprocal
  have hD : (Polynomial.derivative^[k]) P≠0 := by
    intro zero
    have bad := simpleD 0 (by simp [zero,Polynomial.IsRoot])
    simpa [zero] using bad
  have Hout : reciprocalRowProfile m k A H (0,0)≠0 := by
    rw [output.2.2.1,Hzero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (fun he=>
      (Nat.not_lt_of_ge hkm.le) (Nat.descFactorial_eq_zero_iff_lt.mp he))) hc
  obtain ⟨rI,hrI,rImax,input⟩ := scaled_polynomial_root_count f G H m P c hP.ne_zero hc
    hG model simpleP (fun u=>(scale u).mono fun p hp _=>hp) hH.continuousAt (Hzero ▸ hc)
    (reciprocal.mono fun p hp _=>hp) rmax hrmax
  obtain ⟨rO,hrO,rOmax,out⟩ := scaled_polynomial_root_count (fun ε=>applyRow k A (f ε))
    (scaledRowProfile k A G) (reciprocalRowProfile m k A H) (m-k)
    ((Polynomial.derivative^[k]) P) c hD hc (fun u=>(output.1 u).1)
    (scaledRowProfile_polynomial_zero k A monic G hG P c model) simpleD
    (fun u=>(output.1 u).2.2) output.2.1.continuousAt Hout output.2.2.2 rmax hrmax
  refine ⟨f,fAnalytic,joint,highMultiplicityReplacement_zero m P c g,
    min rI rO,lt_min hrI hrO,(min_le_left rI rO).trans_lt rImax,?_⟩
  intro r hr hrr
  filter_upwards [input r hr (hrr.trans (min_le_left _ _)),
    out r hr (hrr.trans (min_le_right _ _))] with ε hi ho
  obtain ⟨S,hS,cardS,insideS,simpleS⟩ := hi
  obtain ⟨T,hT,cardT,insideT,simpleT⟩ := ho
  refine ⟨S,T,hS,hT,?_,?_,fun x hx=>⟨insideS x hx,simpleS x hx⟩,
    fun x hx=>⟨insideT x hx,simpleT x hx⟩⟩
  · rw [cardS]
    exact countP
  · rw [cardT]
    exact countD

end MixedLoewner.AngularSubresultant
