import MixedLoewner.BoundaryJetFormula

/-! # Displaced winding directly from the Taylor data of both components -/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic MixedLoewner.HomogeneousBoundary

open scoped Classical in
/-- Intrinsic order and leading coefficient where a finite analytic jet exists. -/
def scalarData (h : ℝ → ℝ) (x : ℝ) : ℕ × ℝ :=
  if e : Nonempty (ScalarJet h x) then
    ((Classical.choice e).order, (Classical.choice e).unit x)
  else (0,0)

theorem ScalarJet.data {h x} (a : ScalarJet h x) :
    scalarData h x = (a.order,a.unit x) := by
  classical
  let e : Nonempty (ScalarJet h x) := ⟨a⟩
  rw [scalarData,dif_pos e]
  exact Prod.ext ((Classical.choice e).same a).1 ((Classical.choice e).same a).2

theorem local_jet_on_period {h : ℝ → ℝ} (ha : AnalyticOnNhd ℝ h (Icc 0 (2*π)))
    (hn : ∃ t ∈ Icc 0 (2*π), h t ≠ 0) (x : ℝ) (hx : x ∈ Icc 0 (2*π)) :
    Nonempty (ScalarJet h x) := by
  obtain ⟨t,ht,nz⟩ := hn
  apply exists_scalar_jet (ha _ hx)
  apply ha.order_ne_top_of_isPreconnected isPreconnected_Icc ht hx
  rw [(ha _ ht).order_eq_zero_iff.mpr nz]; simp

def lowerContribution (G H : ℝ → ℝ) (t : ℝ) : ℤ :=
  let g := scalarData G t
  let h := scalarData H t
  bottomTerm h.1 g.1 (g.2*h.2)

def upperContribution (F G : ℝ → ℝ) (t : ℝ) : ℤ :=
  let g := scalarData G t
  let f := scalarData F t
  topTerm f.1 g.1 (g.2*f.2)

/-- Formula (I2) for the pair G+iH, including arbitrary simultaneous zeros.
The sets, orders, signs, and multiplicity corrections are computed from the
original analytic functions. -/
theorem displaced_winding_lower_terms {f : ℂ → ℂ}
    (hf : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ f (t:ℂ))
    (h0 : (f 0).re ≠ 0) (hb : (f ((2*π:ℝ):ℂ)).re ≠ 0)
    (hi : ∃ t ∈ Icc 0 (2*π), (f (t:ℂ)).im ≠ 0)
    {k : ℤ} (hw : ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ => f ⟨t,s⟩) k) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ (f (t:ℂ)).re = 0) ∧
      2*k = ∑ t ∈ X, lowerContribution (fun y : ℝ => (f (y:ℂ)).re) (fun y : ℝ => (f (y:ℂ)).im) t := by
  classical
  obtain ⟨R⟩ := exists_boundary_removal hf (fun e => h0 (by rw [e]; rfl)) (fun e => hb (by rw [e]; rfl))
  obtain ⟨S,hS,hwind⟩ := R.displaced_winding h0 hb hw
  have restriction (u : ℂ → ℂ) (a : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ u (t:ℂ)) :
      AnalyticOnNhd ℝ (fun t : ℝ => u (t:ℂ)) (Icc 0 (2*π)) :=
    fun t ht => ((a t ht).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt _)
  have af := restriction f hf
  have ag := restriction R.unit R.regular
  have fr : ∃ t ∈ Icc 0 (2*π), (f (t:ℂ)).re ≠ 0 := ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,hb⟩
  have ur : ∃ t ∈ Icc 0 (2*π), (R.unit (t:ℂ)).re ≠ 0 := by
    obtain ⟨t,ht,h⟩ := fr
    exact ⟨t,ht,fun e => h (by rw [(R.factor_re_im t).1,e,mul_zero])⟩
  have ui : ∃ t ∈ Icc 0 (2*π), (R.unit (t:ℂ)).im ≠ 0 := by
    obtain ⟨t,ht,h⟩ := hi
    exact ⟨t,ht,fun e => h (by rw [(R.factor_re_im t).2,e,mul_zero])⟩
  obtain ⟨X,hX⟩ := real_analytic_projection_zeros two_pi_pos.le af hb
  refine ⟨X,hX,?_⟩
  have subT : R.zeros ⊆ X := by
    intro x hx
    obtain ⟨seg,e⟩ := (R.mem_zeros x).mp hx
    exact (hX x).mpr ⟨seg,by rw [e]; rfl⟩
  have subS : S ⊆ X := by
    intro x hx
    obtain ⟨seg,e⟩ := (hS x).mp hx
    exact (hX x).mpr ⟨seg,by rw [(R.factor_re_im x).1,e,mul_zero]⟩
  let G := fun t : ℝ => R.unit (t:ℂ)
  have eL (x : ℝ) (hx : x ∈ X) : lowerContribution (fun t : ℝ => (f (t:ℂ)).re) (fun t : ℝ => (f (t:ℂ)).im) x =
      -(R.factorOrder x:ℤ) - (if x ∈ S then crossingCharge G x else 0) := by
    have seg := ((hX x).mp hx).1
    have ix := Ioo_subset_Icc_self seg
    obtain ⟨A⟩ := local_jet_on_period (fun t ht => (Complex.reCLM.analyticAt _).comp (af t ht)) fr x ix
    obtain ⟨B⟩ := local_jet_on_period (fun t ht => (Complex.imCLM.analyticAt _).comp (af t ht)) hi x ix
    obtain ⟨a⟩ := local_jet_on_period (fun t ht => (Complex.reCLM.analyticAt _).comp (ag t ht)) ur x ix
    obtain ⟨b⟩ := local_jet_on_period (fun t ht => (Complex.imCLM.analyticAt _).comp (ag t ht)) ui x ix
    have ob := R.local_bottomTerm ix a b A B
    change ScalarJet (fun t : ℝ => (f (t:ℂ)).re) x at A
    change ScalarJet (fun t : ℝ => (f (t:ℂ)).im) x at B
    unfold lowerContribution
    rw [A.data,B.data]
    simpa only [hS x,seg,true_and,G] using ob
  have filter_eq {Q : Finset ℝ} (h : Q ⊆ X) : X.filter (· ∈ Q) = Q := by ext t; simp [and_iff_right_of_imp (fun ht => h ht)]
  have sumT : (∑ x ∈ X, (R.factorOrder x : ℤ)) = ∑ x ∈ R.zeros, (analyticMultiplicity f x:ℤ) := by
    simp only [BoundaryRemoval.factorOrder,apply_ite (Nat.cast : ℕ → ℤ),Nat.cast_zero,← Finset.sum_filter,filter_eq subT]
  have sumS : (∑ x ∈ X, if x ∈ S then crossingCharge G x else 0) = ∑ x ∈ S, crossingCharge G x := by
    rw [← Finset.sum_filter,filter_eq subS]
  rw [Finset.sum_congr rfl eL,Finset.sum_sub_distrib,Finset.sum_neg_distrib,sumT,sumS]
  exact hwind

end MixedLoewner.Crossings
