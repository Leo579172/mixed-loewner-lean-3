import MixedLoewner.WeightedRolleFamilies
import MixedLoewner.RamifiedF1Cap

/-! # The actual scaled polynomial replacement in weighted Rolle

For a monic degree-m model, the replacement adds only the lower polynomial
terms to the original analytic function. Its regular scaled profile is
`c P(u) + ε u^(m+1) R(εu)`, including at ε=0.
-/
noncomputable section
open Polynomial Filter Set Finset
open scoped Topology BigOperators ContDiff
namespace MixedLoewner.AngularSubresultant
open MixedLoewner.RamifiedTrace
open private analytic_affine from MixedLoewner.AngularRecenter


private theorem polynomial_eval_real_analytic (P : ℝ[X]) (u : ℝ) : AnalyticAt ℝ P.eval u := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using hP.add hQ
  | monomial j a => simpa only [Polynomial.eval_monomial] using
      ((analyticAt_const (𝕜:=ℝ) (v:=a) (x:=u)).mul (analyticAt_id.pow j))

/-- The literal local replacement from §14.4, expressed without division
by the small parameter so its smooth dependence is explicit. -/
def highMultiplicityReplacement (m : ℕ) (P : ℝ[X]) (c : ℝ) (g : ℝ→ℝ)
    (ε x : ℝ) : ℝ :=
  g x+c*∑ j∈Finset.range m, P.coeff j*ε^(m-j)*x^j

/-- The regular profile on the scaled coordinate x=εu. -/
def highMultiplicityProfile (m : ℕ) (P : ℝ[X]) (c : ℝ) (R : ℝ→ℝ)
    (p : ℝ×ℝ) : ℝ := c*P.eval p.2+p.1*p.2^(m+1)*R (p.1*p.2)

theorem highMultiplicityReplacement_zero (m : ℕ) (P : ℝ[X]) (c : ℝ) (g : ℝ→ℝ) :
    highMultiplicityReplacement m P c g 0=g := by
  funext x
  simp only [highMultiplicityReplacement]
  have h : ∑ j∈Finset.range m, P.coeff j*(0:ℝ)^(m-j)*x^j=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [zero_pow (by have := Finset.mem_range.mp hj; omega),mul_zero,zero_mul]
  rw [h,mul_zero,add_zero]

theorem highMultiplicityReplacement_analytic (m : ℕ) (P : ℝ[X]) (c : ℝ) (g : ℝ→ℝ)
    {ε x : ℝ} (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun p : ℝ×ℝ=>highMultiplicityReplacement m P c g p.1 p.2) (ε,x) := by
  apply (hg.comp analyticAt_snd).add
  apply analyticAt_const.mul
  apply Finset.analyticAt_sum
  intro j _
  exact (analyticAt_const.mul (analyticAt_fst.pow (m-j))).mul (analyticAt_snd.pow j)

theorem highMultiplicityReplacement_smooth (m : ℕ) (P : ℝ[X]) (c : ℝ) (g : ℝ→ℝ)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ=>highMultiplicityReplacement m P c g p.1 p.2) := by
  apply (hg.comp contDiff_snd).add
  apply contDiff_const.mul
  apply ContDiff.sum
  intro j _
  exact (contDiff_const.mul (contDiff_fst.pow (m-j))).mul (contDiff_snd.pow j)

theorem highMultiplicityProfile_analytic (m : ℕ) (P : ℝ[X]) (c : ℝ) {R : ℝ→ℝ}
    (hR : AnalyticAt ℝ R 0) (u : ℝ) :
    AnalyticAt ℝ (highMultiplicityProfile m P c R) (0,u) := by
  have hp : AnalyticAt ℝ (fun p : ℝ×ℝ=>P.eval p.2) (0,u) :=
    (polynomial_eval_real_analytic P u).comp_of_eq (analyticAt_snd (p:=(0,u))) rfl
  have hr : AnalyticAt ℝ (fun p : ℝ×ℝ=>R (p.1*p.2)) (0,u) :=
    hR.comp_of_eq (analyticAt_fst.mul analyticAt_snd) (by simp)
  exact (analyticAt_const.mul hp).add ((analyticAt_fst.mul (analyticAt_snd.pow (m+1))).mul hr)

theorem highMultiplicityProfile_zero (m : ℕ) (P : ℝ[X]) (c : ℝ) (R : ℝ→ℝ) (u : ℝ) :
    highMultiplicityProfile m P c R (0,u)=c*P.eval u := by simp [highMultiplicityProfile]

/-- Exact rescaling of the actual replacement, as a two-variable germ at
every finite point of the exceptional line. -/
theorem highMultiplicityReplacement_scaled (m : ℕ) (P : ℝ[X]) (monic : P.Monic)
    (degree : P.natDegree=m) (c : ℝ) (g R : ℝ→ℝ)
    (remainder : g =ᶠ[𝓝 0] fun x=>c*x^m+x^(m+1)*R x) (u : ℝ) :
    (fun p : ℝ×ℝ=>highMultiplicityReplacement m P c g p.1 (p.1*p.2)) =ᶠ[𝓝 (0,u)]
      (fun p=>p.1^m*highMultiplicityProfile m P c R p) := by
  have hc : Tendsto (fun p : ℝ×ℝ=>p.1*p.2) (𝓝 (0,u)) (𝓝 0) := by
    simpa using (continuous_fst.mul continuous_snd).continuousAt.tendsto (x:=(0,u))
  filter_upwards [hc.eventually remainder] with p hp
  have eval : P.eval p.2=(∑ j∈Finset.range m, P.coeff j*p.2^j)+p.2^m := by
    rw [Polynomial.eval_eq_sum_range,degree,Finset.sum_range_succ]
    rw [←degree,Polynomial.coeff_natDegree,monic.leadingCoeff,one_mul,degree]
  have sum : (∑ j∈Finset.range m, P.coeff j*p.1^(m-j)*(p.1*p.2)^j)=
      p.1^m*∑ j∈Finset.range m, P.coeff j*p.2^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j≤m := (Finset.mem_range.mp hj).le
    rw [mul_pow]
    calc
      _ = P.coeff j*(p.1^(m-j)*p.1^j)*p.2^j := by ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel hjm]; ring
  change g (p.1*p.2)+c*(∑ j∈Finset.range m, P.coeff j*p.1^(m-j)*(p.1*p.2)^j)=_
  rw [hp,sum]
  simp only [highMultiplicityProfile,eval,mul_pow,pow_succ]
  ring

/-- A scaled input identity gives the exact normalized physical derivative.
This is a chain-rule statement about the actual functions, not a formal jet. -/
theorem derivative_of_scaled_profile {f : ℝ→ℝ} {G : ℝ×ℝ→ℝ}
    {ε u : ℝ} (he : ε≠0) (hf : AnalyticAt ℝ f (ε*u))
    (hG : AnalyticAt ℝ G (ε,u)) (m j : ℕ) (hjm : j≤m)
    (scale : (fun v=>f (ε*v)) =ᶠ[𝓝 u] fun v=>ε^m*G (ε,v)) :
    iteratedDeriv j f (ε*u)=ε^(m-j)*angularDerivative G j (ε,u) := by
  have slice : AnalyticAt ℝ (fun v=>G (ε,v)) u :=
    hG.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have eq := scale.iteratedDeriv_eq j
  have affine : iteratedDeriv j (fun v=>f (ε*v)) u=ε^j*iteratedDeriv j f (ε*u) := by
    simpa using analytic_affine 0 ε u (by simpa using hf) j
  rw [affine,iteratedDeriv_const_mul slice.contDiffAt] at eq
  rw [angularDerivative_slice hG j]
  apply mul_left_cancel₀ (pow_ne_zero j he)
  calc
    _ = ε^m*iteratedDeriv j (fun v=>G (ε,v)) u := eq
    _ = _ := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hjm]


/-- The regular normalized output profile; each lower-order coefficient
receives its exact positive power of the scaling parameter. -/
def scaledRowProfile (k : ℕ) (A : Row) (G : ℝ×ℝ→ℝ) (p : ℝ×ℝ) : ℝ :=
  ∑ j∈Finset.range (k+1), p.1^j*A j (p.1*p.2)*angularDerivative G (k-j) p

theorem scaledRowProfile_analytic (k : ℕ) (A : Row) (G : ℝ×ℝ→ℝ)
    (hA : ∀ j≤k, AnalyticAt ℝ (A j) 0) (u : ℝ) (hG : AnalyticAt ℝ G (0,u)) :
    AnalyticAt ℝ (scaledRowProfile k A G) (0,u) := by
  apply Finset.analyticAt_sum
  intro j hj
  have hJ : AnalyticAt ℝ (fun p : ℝ×ℝ=>A j (p.1*p.2)) (0,u) :=
    (hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).comp_of_eq
      (analyticAt_fst.mul analyticAt_snd) (by simp)
  exact ((analyticAt_fst.pow j).mul hJ).mul (angularDerivative_analytic hG (k-j))

theorem scaledRowProfile_zero (k : ℕ) (A : Row) (G : ℝ×ℝ→ℝ)
    (monic : A 0 0=1) (u : ℝ) :
    scaledRowProfile k A G (0,u)=angularDerivative G k (0,u) := by
  classical
  unfold scaledRowProfile
  rw [Finset.sum_eq_single 0]
  · simp [monic]
  · intro j hj hj0
    rw [zero_pow hj0,zero_mul,zero_mul]
  · simp

/-- Exact rescaling of every finite-order monic differential row. -/
theorem applyRow_of_scaled_profile {f : ℝ→ℝ} {G : ℝ×ℝ→ℝ}
    {ε u : ℝ} (he : ε≠0) (hf : AnalyticAt ℝ f (ε*u))
    (hG : AnalyticAt ℝ G (ε,u)) (m k : ℕ) (hkm : k≤m) (A : Row)
    (scale : (fun v=>f (ε*v)) =ᶠ[𝓝 u] fun v=>ε^m*G (ε,v)) :
    applyRow k A f (ε*u)=ε^(m-k)*scaledRowProfile k A G (ε,u) := by
  unfold applyRow scaledRowProfile
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [derivative_of_scaled_profile he hf hG m (k-j) (by omega) scale]
  have power : m-(k-j)=m-k+j := by omega
  rw [power,pow_add]
  ring

/-- The central normalized output is the k-th derivative of the polynomial
model, with precisely the same nonzero leading multiplier as the input. -/
theorem scaledRowProfile_high_zero (m k : ℕ) (P : ℝ[X]) (c : ℝ) {R : ℝ→ℝ}
    (hR : AnalyticAt ℝ R 0) (A : Row) (monic : A 0 0=1) (u : ℝ) :
    scaledRowProfile k A (highMultiplicityProfile m P c R) (0,u)=
      c*((Polynomial.derivative^[k]) P).eval u := by
  rw [scaledRowProfile_zero k A _ monic,
    angularDerivative_slice (highMultiplicityProfile_analytic m P c hR u) k]
  have eq : (fun v=>highMultiplicityProfile m P c R (0,v))=(fun v=>c*P.eval v) := by
    funext v
    exact highMultiplicityProfile_zero m P c R v
  rw [eq,iteratedDeriv_const_mul (polynomial_eval_real_analytic P u).contDiffAt,
    MixedLoewner.Crossings.iterated_polynomial_eval]

end MixedLoewner.AngularSubresultant
