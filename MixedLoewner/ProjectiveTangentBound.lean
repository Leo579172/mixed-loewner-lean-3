import MixedLoewner.EffectiveMultiplicityBound

/-! # The effective multiplicity estimate indexed by real tangent lines

One half-open real period in projective angle counts each unoriented line
once. A generic starting angle lets us use an open interval instead. -/
noncomputable section
open Set Real Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator Crossings

theorem antipode_input {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (t : ℝ) : angularInput P (t+π)=(-1:ℝ)^M*angularInput P t := by
  have a : angle (t+π)=(-1:ℝ) • angle t := by
    apply Complex.ext <;> simp [angle,Real.cos_add,Real.sin_add,Complex.real_smul]
  have h := P.map_smul_univ (fun _=> (-1:ℝ)) (fun _=>angle t)
  simpa [angularInput,a] using h

theorem antipode_order {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P ≠ 0) (t : ℝ) :
    (scalarData (angularInput P) (t+π)).1=(scalarData (angularInput P) t).1 := by
  let f := angularInput P
  have ha : AnalyticOnNhd ℝ f univ := fun z _=>P.analyticAt.comp (analyticAt_pi_iff.mpr fun _=>angle_analytic z)
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by by_contra! h; exact hn (funext h)
  have fin := ha.order_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ t)
    (by rw [(ha x (mem_univ x)).order_eq_zero_iff.mpr hx]; simp)
  obtain ⟨g⟩ := exists_scalar_jet (ha t (mem_univ _)) fin
  let h : ScalarJet f (t+π) := {
    order := g.order
    unit := fun y => (-1:ℝ)^M*g.unit (y-π)
    regular := analyticAt_const.mul (g.regular.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp))
    nonzero := by simpa using g.nonzero
    expansion := by
      have c : Tendsto (fun y : ℝ=>y-π) (𝓝 (t+π)) (𝓝 t) := by
        simpa using (continuous_id.sub (continuous_const (y:=π))).continuousAt (x:=t+π) |>.tendsto
      filter_upwards [c.eventually g.expansion] with y eq
      have pair := antipode_input P (y-π)
      change f (y-π+π)=(-1:ℝ)^M*f (y-π) at pair
      rw [sub_add_cancel,eq] at pair
      rw [pair,show y-π-t=y-(t+π) by ring]
      ring }
  change (scalarData f (t+π)).1=(scalarData f t).1
  rw [g.data,h.data]

theorem avoid_input_zero {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P≠0) : ∀ᶠ s : ℝ in 𝓝[>] 0, angularInput P s≠0 := by
  have ha : AnalyticOnNhd ℝ (angularInput P) univ := fun z _=>P.analyticAt.comp (analyticAt_pi_iff.mpr fun _=>angle_analytic z)
  rcases (ha 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with eq|ne
  · exact (hn (funext fun x => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ 0) eq (mem_univ x))).elim
  · exact ne.filter_mono (nhdsWithin_mono _ (fun x hx=>ne_of_gt hx))

/-- A weight invariant under the antipodal map sums to twice its projective total. -/
theorem projective_sum {f : ℝ → ℝ} (weight : ℝ → ℤ) {s : ℝ} (seam : f s≠0)
    (zero : ∀ t, f (t+π)=0 ↔ f t=0)
    (coeff : ∀ t, weight (t+π) = weight t)
    (X : Finset ℝ) (mem : ∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ f (t+s)=0) :
    ∃ Y : Finset ℝ, (∀ t, t ∈ Y ↔ t ∈ Ioo 0 π ∧ f (t+s)=0) ∧
      (∑ t ∈ X, weight (t+s))=2*∑ t ∈ Y, weight (t+s) := by
  classical
  let Y := X.filter (·<π)
  let Z := Y.image (·+π)
  have mY (t : ℝ) : t∈Y ↔ t∈Ioo 0 π ∧ f (t+s)=0 := by
    simp only [Y,Finset.mem_filter,mem,mem_Ioo]
    constructor
    · tauto
    · rintro ⟨⟨lo,hi⟩,hz⟩
      exact ⟨⟨⟨lo,by linarith [Real.pi_pos]⟩,hz⟩,hi⟩
  have mZ (t : ℝ) : t∈Z ↔ π<t ∧ t<2*π ∧ f (t+s)=0 := by
    simp only [Z,Finset.mem_image,mY]
    constructor
    · rintro ⟨u,⟨⟨lo,hi⟩,hz⟩,rfl⟩
      exact ⟨by linarith,by linarith,by simpa [add_right_comm u π s] using (zero (u+s)).mpr hz⟩
    · rintro ⟨lo,hi,hz⟩
      refine ⟨t-π,⟨⟨by linarith,by linarith⟩,(zero (t-π+s)).mp ?_⟩,sub_add_cancel ..⟩
      simpa [show t-π+s+π=t+s by ring] using hz
  have dis : Disjoint Y Z := Finset.disjoint_left.mpr (fun t hy hz =>
    lt_asymm ((mY t).mp hy).1.2 ((mZ t).mp hz).1)
  have split : X=Y∪Z := by
    ext t
    rw [Finset.mem_union,mem,mY,mZ]
    constructor
    · rintro ⟨⟨lo,hi⟩,hz⟩
      rcases lt_trichotomy t π with h|rfl|h
      · exact Or.inl ⟨⟨lo,h⟩,hz⟩
      · exact (seam ((zero s).mp (by simpa [add_comm] using hz))).elim
      · exact Or.inr ⟨h,hi,hz⟩
    · rintro (⟨⟨lo,hi⟩,h⟩|⟨lo,hi,h⟩)
      · exact ⟨⟨lo,by linarith [Real.pi_pos]⟩,h⟩
      · exact ⟨⟨by linarith [Real.pi_pos],hi⟩,h⟩
  let c (t : ℝ) := weight (t+s)
  have sumZ : ∑ t ∈ Z,c t=∑ t ∈ Y,c t := by
    rw [show Z=Y.image (·+π) from rfl,Finset.sum_image (by intro x _ y _ h; exact add_right_cancel h)]
    apply Finset.sum_congr rfl
    intro t _
    simp only [c,add_right_comm t π s,coeff]
  refine ⟨Y,mY,?_⟩
  change ∑ t ∈ X,c t=2*∑ t ∈ Y,c t
  rw [split,Finset.sum_union dis,sumZ,two_mul]

/-- The full analytic index bound from the first effective homogeneous
term, with each real tangent line counted exactly once. The multiplicity
is the polynomial root multiplicity of that line in its rotated chart. -/
theorem analytic_projective_tangent_bound {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hm : bs.length≤e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k) :
    let P := p (e+(b::bs).length)
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ Y : Finset ℝ,
      (∀ t, t∈Y ↔ t∈Ioo 0 π ∧ angularInput P (t+s)=0) ∧
      (∑ t ∈ Y, tangentCredit (b::bs).length ((inputSlope P (angle (t+s))).rootMultiplicity 0)) ≤
        k+((b::bs).length:ℤ) := by
  let P := p (e+(b::bs).length)
  have fn : angularInput P≠0 := effective_input_angle_ne_zero (p:=p) (bs:=b::bs) he
  filter_upwards [analytic_effective_multiplicity_bound hp b bs hb e hm he hi hk,avoid_input_zero P fn] with s hs hseam
  obtain ⟨X,mem,bound⟩ := hs
  have zero (t : ℝ) : angularInput P (t+π)=0 ↔ angularInput P t=0 := by simp [antipode_input]
  obtain ⟨Y,mY,eq⟩ := projective_sum
    (fun t => tangentCredit (b::bs).length (scalarData (angularInput P) t).1)
    hseam zero (fun t => congrArg (tangentCredit _) (antipode_order P fn t)) X mem
  change (∑ t ∈ X, tangentCredit (b::bs).length (scalarData (angularInput P) (t+s)).1)≤_ at bound
  rw [eq] at bound
  refine ⟨Y,mY,?_⟩
  have half : (∑ t ∈ Y, tangentCredit (b::bs).length (scalarData (angularInput P) (t+s)).1) ≤ k+((b::bs).length:ℤ) := by omega
  simpa only [angularInput_order_eq_rootMultiplicity P fn] using half

/-- Each inward root of the perturbed output angular polynomial family
adds one unit to the projective lower bound. It is counted with its
analytic multiplicity on the original output, for all small radii. -/
theorem analytic_projective_packet_bound {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hm : bs.length≤e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k)
    (W : AngularPacketWindow (initialAngular (outputTaylor p (b::bs)) e)) :
    let P := p (e+(b::bs).length)
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ Y : Finset ℝ,
      (∀ t, t∈Y ↔ t∈Ioo 0 π ∧ angularInput P (t+s)=0) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        (∑ t ∈ Y, tangentCredit (b::bs).length ((inputSlope P (angle (t+s))).rootMultiplicity 0)) +
          (inwardMass (outputTaylor p (b::bs)) e ρ W.rad:ℤ) ≤ k+((b::bs).length:ℤ) := by
  let P := p (e+(b::bs).length)
  have fn : angularInput P≠0 := effective_input_angle_ne_zero (p:=p) (bs:=b::bs) he
  filter_upwards [analytic_effective_packet_credit hp b bs hb e hm he hi hk W,avoid_input_zero P fn] with s hs hseam
  obtain ⟨X,mem,bounds⟩ := hs
  have zero (t : ℝ) : angularInput P (t+π)=0 ↔ angularInput P t=0 := by simp [antipode_input]
  obtain ⟨Y,mY,eq⟩ := projective_sum
    (fun t => tangentCredit (b::bs).length (scalarData (angularInput P) t).1)
    hseam zero (fun t => congrArg (tangentCredit _) (antipode_order P fn t)) X mem
  refine ⟨Y,mY,?_⟩
  filter_upwards [bounds] with ρ bound
  change (∑ t ∈ X, tangentCredit (b::bs).length (scalarData (angularInput P) (t+s)).1)+_≤_ at bound
  rw [eq] at bound
  have half : (∑ t ∈ Y, tangentCredit (b::bs).length (scalarData (angularInput P) (t+s)).1) +
      (inwardMass (outputTaylor p (b::bs)) e ρ W.rad:ℤ) ≤ k+((b::bs).length:ℤ) := by omega
  simpa only [angularInput_order_eq_rootMultiplicity P fn] using half

end MixedLoewner.Analytic
