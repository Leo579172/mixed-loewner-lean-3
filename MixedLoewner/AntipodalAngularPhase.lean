import MixedLoewner.SlopeChart
import MixedLoewner.AngularLocalization

/-! Every Taylor angular polynomial is even. Its multiplicity and its normalized
leading coefficient transform explicitly under the antipodal map. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace MixedLoewner.Analytic

theorem angular_eval_neg (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (u : ℂ) :
    (initialAngular p e).eval (-u)=(initialAngular p e).eval u := by
  simp [initialAngular,angularInitial]

private theorem count_neg_of_even (Q : ℂ[X]) (he : ∀ z : ℂ, Q.eval (-z)=Q.eval z) (u : ℂ) :
    Q.roots.count (-u)=Q.roots.count u := by
  by_cases non : Q=0
  · simp [non]
  have le (a : ℂ) : Q.rootMultiplicity a ≤ Q.rootMultiplicity (-a) := by
    rw [Polynomial.le_rootMultiplicity_iff non]
    let m := Q.rootMultiplicity a
    obtain ⟨H,fac⟩ := pow_rootMultiplicity_dvd Q a
    refine ⟨C ((-1:ℂ)^m) * H.comp (-X),?_⟩
    apply Polynomial.funext
    intro z
    rw [←he z]
    conv_lhs => rw [fac]
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_comp,eval_neg]
    rw [show -z-a=(-1)*(z- -a) by ring,mul_pow]
    ring
  simpa only [Polynomial.count_roots] using le_antisymm (by simpa only [neg_neg] using le (-u)) (le u)

theorem initialAngular_antipodal_multiplicity (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (u : ℂ) :
    (initialAngular p e).roots.count (-u)=(initialAngular p e).roots.count u :=
  count_neg_of_even _ (angular_eval_neg p e) u

theorem angularLeading_antipode (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) {u : ℂ} (hu : ‖u‖=1)
    (hQ : initialAngular p e≠0) :
    angularLeading (initialAngular p e) e (slopeDirection (-u)) =
      (-1:ℂ)^e*angularLeading (initialAngular p e) e (slopeDirection u) := by
  let Q := initialAngular p e
  let h := slopeDirection u
  have hn : h 0≠0 := by rw [show h 0=u from slopeDirection_zero u]; exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v,hv,_,fac⟩ := angular_chart_factor Q hQ e (slopeDirection_analytic u)
    (slopeDirection_deriv_ne hu) hn
  have plus := angularLeading_eq_of_factor hv.continuousAt fac
  have opposite (z : ℂ) : slopeDirection (-u) z= -h z := by simp [h,slopeDirection]
  have mult : Q.roots.count (slopeDirection (-u) 0)=Q.roots.count (h 0) := by
    simpa only [h,slopeDirection_zero] using initialAngular_antipodal_multiplicity p e u
  rw [show angularLeading (initialAngular p e) e (slopeDirection u) = v 0 from plus]
  rcases Nat.even_or_odd e with even|odd
  · rw [even.neg_one_pow,one_mul]
    apply angularLeading_eq_of_factor hv.continuousAt
    intro z
    rw [show (initialAngular p e).roots.count (slopeDirection (-u) 0)=Q.roots.count (h 0) from mult,opposite,angular_eval_neg,even.neg_pow]
    exact fac z
  · rw [odd.neg_one_pow,neg_one_mul]
    apply angularLeading_eq_of_factor hv.continuousAt.neg
    intro z
    rw [show (initialAngular p e).roots.count (slopeDirection (-u) 0)=Q.roots.count (h 0) from mult,opposite,angular_eval_neg,odd.neg_pow,div_neg]
    change -(Q.eval (h z) / h z ^ e) = _
    rw [fac]; ring

/-- The normalized radial coefficient of offset j acquires exactly the sign
(-1)^j on the opposite ray. This includes vanishing intermediate coefficients. -/
theorem normalizedRayCoefficient_antipode (p : FormalMultilinearSeries ℝ ℂ ℂ) (e j : ℕ)
    {u : ℂ} (hu : ‖u‖=1) (hQ : initialAngular p e≠0) :
    (initialAngular p (e+j)).eval (-u) / (-u)^(e+j) /
      angularLeading (initialAngular p e) e (slopeDirection (-u)) =
    (-1:ℂ)^j * ((initialAngular p (e+j)).eval u / u^(e+j) /
      angularLeading (initialAngular p e) e (slopeDirection u)) := by
  rw [angular_eval_neg,angularLeading_antipode p e hu hQ]
  rcases Nat.even_or_odd e with he|he <;> rcases Nat.even_or_odd j with hj|hj
  · rw [(he.add hj).neg_pow,he.neg_one_pow,hj.neg_one_pow]; simp
  · rw [(he.add_odd hj).neg_pow,he.neg_one_pow,hj.neg_one_pow]; simp only [one_mul,neg_one_mul,div_neg,neg_div]
  · rw [(he.add_even hj).neg_pow,he.neg_one_pow,hj.neg_one_pow]; simp only [one_mul,neg_one_mul,div_neg,neg_div,neg_neg]
  · rw [(he.add_odd hj).neg_pow,he.neg_one_pow,hj.neg_one_pow]; simp only [neg_one_mul,div_neg]

end MixedLoewner.Analytic
