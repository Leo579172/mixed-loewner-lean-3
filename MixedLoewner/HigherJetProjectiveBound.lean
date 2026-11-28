import MixedLoewner.NewtonEdgeTaylor
import MixedLoewner.AntipodalAngularPhase
import MixedLoewner.AntipodalOutputContact
import MixedLoewner.GlobalTangentRecovery

/-! The degree gap controls whether the two local crossing signs agree
or cancel. This gives exact counts and a finite Taylor test for the global
bound on the original analytic germ. Different tangent lines may use
different Taylor orders. -/
noncomputable section
open Complex Filter Set Real Polynomial MixedLoewner.Crossings
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator

/-- A ray has a finite transverse Taylor coefficient on a strict Newton edge. -/
def HasHigherTransverseJet (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (u : ℂ) : Prop :=
  ∃ j : ℕ, 0<j ∧ strictAngularEdge p e j u ∧ (higherRayCoefficient p e j u).im≠0

private theorem jump_antiphase (v : ℂ) (hn : v.im≠0) (n : ℕ) :
    signedJump (decide (0<(-v).im)) ((-1:ℝ)^n) 1 =
      -signedJump (decide (0<v.im)) ((-1:ℝ)^n) 1 := by
  rcases lt_or_gt_of_ne hn with h|h <;> simp [signedJump,Complex.neg_im,h,
    not_lt.mpr h.le]

/-- For odd degree gap the inward multiplicities at the two rays add
to the original contact order. For even gap their sum differs from it
by the signed half-jump on one ray. -/
theorem higher_jet_paired_count {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (first : ∃ z : ℂ, p e (fun _=>z)≠0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) (t : ℝ)
    (hu : angle t∈boundaryRoots (initialAngular p e))
    (j : ℕ) (hj : 0<j) (keep : strictAngularEdge p e j (angle t))
    (ht : (higherRayCoefficient p e j (angle t)).im≠0) :
    let n := (initialAngular p e).roots.count (angle t)
    let s := decide (0<(higherRayCoefficient p e j (angle t)).im)
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (pairedInwardMass p e ρ W.rad t:ℤ) =
      (n:ℤ) - if Even j then signedJump s ((-1:ℝ)^n) 1 else 0 := by
  let u := angle t
  let Q := initialAngular p e
  let n := Q.roots.count u
  let V := higherRayCoefficient p e j u
  have uq : Q≠0 := initialAngular_ne_zero first
  have count : Q.roots.count (-u)=n := initialAngular_antipodal_multiplicity p e u
  have normu : ‖u‖=1 := angle_norm t
  have mem : -u∈boundaryRoots Q := by
    have spec := Finset.mem_filter.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ?_),by simpa using normu⟩
    rw [count]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp spec.1)
  have mem' : -u∈boundaryRoots (initialAngular p e) := mem
  have nk : strictAngularEdge p e j (-u) := by
    simpa only [strictAngularEdge,initialAngular_antipodal_multiplicity] using keep
  have flip : higherRayCoefficient p e j (-u)=(-1:ℂ)^j*V :=
    normalizedRayCoefficient_antipode p e j normu uq
  have dir : angle (t+π)= -u := by apply Complex.ext <;> simp [angle,u,Real.cos_add,Real.sin_add]
  have pos := strict_edge_charge_exact hp lower first hi W hu j hj keep ht
  let J := signedJump (decide (0<V.im)) ((-1:ℝ)^n) 1
  dsimp only
  rcases Nat.even_or_odd j with even|odd
  · rw [even.neg_pow,one_pow,one_mul] at flip
    have other := strict_edge_charge_exact hp lower first hi W mem j hj nk (flip ▸ ht)
    filter_upwards [pos,other] with ρ hp hn
    simp only [pairedInwardMass,dir,rayInwardMass,if_pos hu,if_pos mem',Nat.cast_add,if_pos even]
    change (n:ℤ)-2*_= _ at hp
    change (Q.roots.count (-u):ℤ)-2*_= _ at hn
    rw [count,flip] at hn
    let ap : ℤ := inwardAnalyticCount (analyticAngular p e ρ) u W.rad
    let an : ℤ := inwardAnalyticCount (analyticAngular p e ρ) (-u) W.rad
    change (n:ℤ)-2*ap=J at hp
    change (n:ℤ)-2*an=J at hn
    change ap+an=(n:ℤ)-J
    omega
  · rw [odd.neg_pow,one_pow,neg_one_mul] at flip
    have ht' : (higherRayCoefficient p e j (-u)).im≠0 := by
      rw [flip,Complex.neg_im]; exact neg_ne_zero.mpr ht
    have other := strict_edge_charge_exact hp lower first hi W mem j hj nk ht'
    filter_upwards [pos,other] with ρ hp hn
    simp only [pairedInwardMass,dir,rayInwardMass,if_pos hu,if_pos mem',Nat.cast_add,if_neg (Nat.not_even_iff_odd.mpr odd),sub_zero]
    change (n:ℤ)-2*_= _ at hp
    change (Q.roots.count (-u):ℤ)-2*_= _ at hn
    rw [count,flip,jump_antiphase V ht] at hn
    let ap : ℤ := inwardAnalyticCount (analyticAngular p e ρ) u W.rad
    let an : ℤ := inwardAnalyticCount (analyticAngular p e ρ) (-u) W.rad
    change (n:ℤ)-2*ap=J at hp
    change (n:ℤ)-2*an=-J at hn
    change ap+an=(n:ℤ)
    omega

private theorem jump_le_one (s : Bool) (v : ℝ) : signedJump s v 1≤1 := by
  unfold signedJump
  cases s <;> by_cases z : 0<v <;> simp [z]

/-- The pair of inward counts recovers all but at most one root of the
leading output contact, independently of its multiplicity. -/
theorem paired_mass_lower_of_higher_jet {u : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (l : List ℂ) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p l (e+l.length)) (hi : IsolatedZero (mixed l (asComplex u)))
    (t : ℝ) (high : l.length<(inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0)
    (test : HasHigherTransverseJet (outputTaylor p l) e (angle t))
    (W : AngularPacketWindow (initialAngular (outputTaylor p l) e)) :
    let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, m≤l.length+1+pairedInwardMass (outputTaylor p l) e ρ W.rad t := by
  let q := outputTaylor p l
  let Q := initialAngular q e
  let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
  obtain ⟨j,hj,inter,phase⟩ := test
  obtain ⟨hm,root,_⟩ := antipodal_output_contact l hb e he t high.le (angle t) (Or.inl rfl)
  have hu : angle t∈boundaryRoots Q := root.mpr high
  obtain ⟨_,lo,first⟩ := effectiveDegree_output_order he
  have first' : ∃ z : ℂ, q e (fun _=>z)≠0 :=
    (congrArg (fun i => ∃ z : ℂ, q i (fun _=>z)≠0) (show e+l.length-l.length=e by omega)).mp first
  simp only [show e+l.length-l.length=e by omega] at lo
  have series : HasFPowerSeriesAt (mixed l (asComplex u)) q 0 :=
    mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l
  have fct := higher_jet_paired_count series lo first' hi W t hu j hj inter phase
  filter_upwards [fct] with ρ hr
  let jj := signedJump (decide (0<(higherRayCoefficient q e j (angle t)).im)) ((-1:ℝ)^(m-l.length)) 1
  have jbound : jj≤1 := jump_le_one _ _
  change (Q.roots.count (angle t))=m-l.length at hm
  change (pairedInwardMass q e ρ W.rad t:ℤ)=(Q.roots.count (angle t):ℤ)-_ at hr
  have hr' : (pairedInwardMass q e ρ W.rad t:ℤ) = ((m-l.length:ℕ):ℤ) - (if Even j then jj else 0) := by
    simpa only [jj,←hm] using hr
  change m≤l.length+1+pairedInwardMass q e ρ W.rad t
  split at hr' <;> omega

/-- The weak analytic mixed inequality holds when every tangent above
twice the order admits a transverse strict Newton edge. The gap may
depend on the line. -/
theorem mixed_bound_of_higher_transverse_tangents {u : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u)))
    (test : ∀ t : ℝ, 2*(b::bs).length<(inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0 →
      HasHigherTransverseJet (outputTaylor p (b::bs)) e (angle t)) :
    ∃ I : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) I ∧ -((b::bs).length:ℤ)≤I := by
  apply mixed_bound_of_high_tangent_recovery hp b bs hb e he hi
  intro t
  dsimp only
  intro _ high
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p (b::bs)) e) (by norm_num : (0:ℝ)<1)
  refine ⟨W,Eventually.frequently ?_⟩
  have hh := paired_mass_lower_of_higher_jet hp (b::bs) hb e he hi t (by omega) (test t high) W
  filter_upwards [hh] with ρ h
  simp only [List.length_cons] at h ⊢
  omega

end MixedLoewner.Analytic
