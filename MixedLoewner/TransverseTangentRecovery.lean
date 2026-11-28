import MixedLoewner.AntipodalOutputContact
import MixedLoewner.GlobalTangentRecovery
import MixedLoewner.TransverseNextJet

/-! # Mixed Loewner bounds for tangents with a transverse next coefficient

The two oriented rays of a real tangent have opposite normalized next-order
coefficients. Thus one transverse phase condition is intrinsic to the line. -/
noncomputable section
open Set Filter Real Complex Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator

private theorem initialAngular_eval_antipode (p : FormalMultilinearSeries ℝ ℂ ℂ)
    (e : ℕ) (w : ℂ) : (initialAngular p e).eval (-w) = (initialAngular p e).eval w := by
  simp [initialAngular,angularInitial]

/-- The normalized next Taylor coefficient reverses sign between the
two rays whenever the leading angular root multiplicities agree. -/
theorem nextRayCoefficient_antipode (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ)
    {u : ℂ} (hu : ‖u‖=1) (hQ : initialAngular p e≠0)
    (same : (initialAngular p e).roots.count (-u)=(initialAngular p e).roots.count u) :
    nextRayCoefficient p e (-u) = -nextRayCoefficient p e u := by
  let Q := initialAngular p e
  let h := slopeDirection u
  have hn : h 0≠0 := by rw [show h 0=u from slopeDirection_zero u]; exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v,hv,_,fac⟩ := angular_chart_factor Q hQ e (slopeDirection_analytic u)
    (slopeDirection_deriv_ne hu) hn
  have plus := angularLeading_eq_of_factor hv.continuousAt fac
  have opposite (z : ℂ) : slopeDirection (-u) z= -h z := by simp [h,slopeDirection]
  have mult : Q.roots.count (slopeDirection (-u) 0)=Q.roots.count (h 0) := by simpa only [h,slopeDirection_zero] using same
  rcases Nat.even_or_odd e with even|odd
  · have minus : angularLeading Q e (slopeDirection (-u)) = v 0 := by
      apply angularLeading_eq_of_factor hv.continuousAt
      intro z
      rw [mult,opposite,initialAngular_eval_antipode (e:=e),even.neg_pow]
      exact fac z
    change (initialAngular p (e+1)).eval (-u) / (-u)^(e+1) / angularLeading Q e (slopeDirection (-u)) =
      -((initialAngular p (e+1)).eval u / u^(e+1) / angularLeading Q e h)
    rw [initialAngular_eval_antipode,(even.add_odd odd_one).neg_pow,minus,plus]
    ring
  · have minus : angularLeading Q e (slopeDirection (-u)) = -v 0 := by
      apply angularLeading_eq_of_factor hv.continuousAt.neg
      intro z
      rw [mult,opposite,initialAngular_eval_antipode (e:=e),odd.neg_pow,div_neg,fac]
      ring
    change (initialAngular p (e+1)).eval (-u) / (-u)^(e+1) / angularLeading Q e (slopeDirection (-u)) =
      -((initialAngular p (e+1)).eval u / u^(e+1) / angularLeading Q e h)
    rw [initialAngular_eval_antipode,(odd.add_odd odd_one).neg_pow,minus,plus]
    ring

/-- The two oriented ray charges cancel. Thus the combined inward count
is the full contact order m-d, with arbitrary higher analytic terms. -/
theorem paired_mass_eq_of_transverse_next {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (l : List ℂ) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p l (e+l.length)) (hi : IsolatedZero (mixed l (asComplex u)))
    (t : ℝ) (high : l.length<(inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0)
    (ht : (nextRayCoefficient (outputTaylor p l) e (angle t)).im≠0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p l) e))
    :
    let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, pairedInwardMass (outputTaylor p l) e ρ W.rad t=m-l.length := by
  let q := outputTaylor p l
  let Q := initialAngular q e
  let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
  let w := angle t
  have equal : angle (t+π)= -w := by apply Complex.ext <;> simp [angle,w,Real.cos_add,Real.sin_add]
  have antipodal := antipodal_output_contact l hb e he t high.le
  obtain ⟨plus,hp',_⟩ := antipodal w (Or.inl rfl)
  obtain ⟨minus,hn',_⟩ := antipodal (-w) (Or.inr rfl)
  have wp : w∈boundaryRoots Q := hp'.mpr high
  have wn : -w∈boundaryRoots Q := hn'.mpr high
  have qne : Q≠0 := by intro h; have hroot := minus; change Q.roots.count (-w)=m-l.length at hroot; simp [h] at hroot; omega
  have flip : nextRayCoefficient q e (-w)= -nextRayCoefficient q e w := nextRayCoefficient_antipode q e (angle_norm t) qne (minus.trans plus.symm)
  have tn : (nextRayCoefficient q e (-w)).im≠0 := by rw [flip,Complex.neg_im]; exact neg_ne_zero.mpr ht
  obtain ⟨_,lo,first⟩ := effectiveDegree_output_order he
  have eq : e+l.length-l.length=e := by omega
  change (∃ z : ℂ, outputTaylor p l (e+l.length-l.length) (fun _=>z)≠0) at first
  rw [eq] at first
  have cross (v : ℂ) := transverse_next_charge_exact (u:=v) (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l)
    (fun j hj => lo j (eq.symm ▸ hj)) first hi W
  filter_upwards [cross w wp ht,cross (-w) wn tn] with ρ h₁ h₂
  change pairedInwardMass q e ρ W.rad t = m-l.length
  rw [pairedInwardMass,equal]
  change rayInwardMass q e ρ W.rad w+rayInwardMass q e ρ W.rad (-w)=m-l.length
  change w∈boundaryRoots (initialAngular q e) at wp
  change -w∈boundaryRoots (initialAngular q e) at wn
  simp only [rayInwardMass,if_pos wp,if_pos wn]
  change ((Q.roots.count w:ℕ):ℤ) - 2*(inwardAnalyticCount (analyticAngular q e ρ) w W.rad:ℤ) =
    Crossings.signedJump (decide (0<(nextRayCoefficient q e w).im)) ((-1:ℝ)^(Q.roots.count w)) 1 at h₁
  change ((Q.roots.count (-w):ℕ):ℤ) - 2*(inwardAnalyticCount (analyticAngular q e ρ) (-w) W.rad:ℤ) =
    Crossings.signedJump (decide (0<(nextRayCoefficient q e (-w)).im)) ((-1:ℝ)^(Q.roots.count (-w))) 1 at h₂
  rw [plus] at h₁
  rw [minus,flip,Complex.neg_im] at h₂
  change (nextRayCoefficient q e w).im≠0 at ht
  rcases lt_or_gt_of_ne ht with neg|pos
  · simp only [Crossings.signedJump,show ¬0<(nextRayCoefficient q e w).im by linarith,
      show 0< -(nextRayCoefficient q e w).im by linarith,decide_false,decide_true,
      Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul] at h₁ h₂
    omega
  · simp only [Crossings.signedJump,pos,show ¬0< -(nextRayCoefficient q e w).im by linarith,
      decide_false,decide_true,Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul] at h₁ h₂
    omega

/-- For every high tangent with transverse next coefficient the signed
contribution can be raised from 2d-m to d. Other tangent lines keep their
previous contribution, allowing compensation across lines. -/
theorem analytic_tangent_bound_with_transverse_lines {u : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt u p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ) (hm : bs.length≤e)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k) :
    let l := b::bs
    let P := p (e+l.length)
    let q := outputTaylor p l
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ Y : Finset ℝ,
      (∀ t, t∈Y ↔ t∈Ioo 0 π ∧ angularInput P (t+s)=0) ∧
      (∑ t∈Y, let m := (inputSlope P (angle (t+s))).rootMultiplicity 0
        if l.length<m ∧ (nextRayCoefficient q e (angle (t+s))).im ≠ 0 then (l.length:ℤ)
        else tangentCredit l.length m) ≤ k+(l.length:ℤ) := by
  classical
  let l := b::bs
  let q := outputTaylor p l
  let P := p (e+l.length)
  let m (t : ℝ) := (inputSlope P (angle t)).rootMultiplicity 0
  let tr (t : ℝ) := l.length<m t ∧ (nextRayCoefficient q e (angle t)).im≠0
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular q e) (by norm_num : (0:ℝ)<1)
  filter_upwards [analytic_paired_tangent_bound hp b bs hb e hm he hi hk W] with s h
  obtain ⟨Y,mem,hY⟩ := h
  refine ⟨Y,mem,?_⟩
  have per (t : ℝ) : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      (if tr (t+s) then (l.length:ℤ) else tangentCredit l.length (m (t+s))) ≤
        tangentCredit l.length (m (t+s))+(pairedInwardMass q e ρ W.rad (t+s):ℤ) := by
    by_cases good : tr (t+s)
    · rw [if_pos good]
      filter_upwards [paired_mass_eq_of_transverse_next hp l hb e he hi (t+s) good.1 good.2 W] with ρ eq
      change pairedInwardMass q e ρ W.rad (t+s)=m (t+s)-l.length at eq
      rw [eq]
      unfold tangentCredit
      have := good.1
      omega
    · rw [if_neg good]
      exact Eventually.of_forall (fun _ => by omega)
  obtain ⟨ρ,bound,est⟩ := (hY.and ((Filter.eventually_all_finset Y).mpr (fun t _ => per t))).exists
  exact (Finset.sum_le_sum est).trans bound

/-- The weak bound follows for every analytic germ whose tangents of
multiplicity above 2d have a transverse next coefficient. -/
theorem mixed_bound_of_transverse_high_tangents {u : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt u p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u)))
    (transverse : ∀ t : ℝ, angularInput (p (e+(b::bs).length)) t=0 →
      2*(b::bs).length < (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0 →
      (nextRayCoefficient (outputTaylor p (b::bs)) e (angle t)).im ≠ 0) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ)≤k := by
  apply mixed_bound_of_high_tangent_recovery hp b bs hb e he hi
  intro t
  dsimp only
  intro hz high
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p (b::bs)) e) (by norm_num : (0:ℝ)<1)
  refine ⟨W, Filter.Eventually.frequently ?_⟩
  have high' : (b::bs).length < (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0 := by omega
  filter_upwards [paired_mass_eq_of_transverse_next hp (b::bs) hb e he hi t high' (transverse t hz high) W] with ρ eq
  rw [eq]
  omega

end MixedLoewner.Analytic
