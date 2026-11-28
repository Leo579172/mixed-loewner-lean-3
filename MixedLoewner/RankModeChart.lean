import MixedLoewner.ChartDivision
import MixedLoewner.AngularRecenter
import MixedLoewner.FittedComparison

/-! # A mode with r vanishing lower traces begins with v^r on every finer chart -/
open Filter Set FormalMultilinearSeries
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem coefficient_jet {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    (n.factorial:ℝ)*p.coeff n = iteratedDeriv n f 0 := by
  obtain ⟨_,hb⟩ := hp
  simpa only [FormalMultilinearSeries.coeff,iteratedDeriv_eq_iteratedFDeriv,nsmul_eq_mul] using hb.factorial_smul 1 n

private theorem divide_slice_jets {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (r : ℕ)
    (jets : ∀ j < r, iteratedDeriv j f 0 = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = iteratedDeriv r f 0 / (r.factorial:ℝ) ∧
      f =ᶠ[𝓝 0] fun t => t^r * g t := by
  obtain ⟨p,hp⟩ := hf
  have low (j : ℕ) (hj : j < r) : p.coeff j = 0 := by
    have h := (coefficient_jet hp j).trans (jets j hj)
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (Nat.factorial_ne_zero j))
  let g := (Function.swap dslope (0:ℝ))^[r] f
  have hg := hp.has_fpower_series_iterate_dslope_fslope r
  have hg0 : g 0 = p.coeff r := by
    have hh := hg.coeff_zero (fun i => (1:ℝ))
    change (fslope^[r] p).coeff 0 = g 0 at hh
    simpa only [coeff_iterate_fslope,zero_add,Nat.add_zero] using hh.symm
  refine ⟨g,hg.analyticAt,?_,?_⟩
  · rw [hg0,← coefficient_jet hp r]
    field_simp
  · filter_upwards [hasFPowerSeriesAt_iff.mp hp, hasFPowerSeriesAt_iff.mp hg] with t ht ht'
    obtain ⟨v,hv,hs⟩ := HasSum.exists_hasSum_smul_of_apply_eq_zero ht low
    have hh : v = g t := hs.unique (by simpa only [coeff_iterate_fslope,zero_add,Nat.add_comm] using ht')
    simpa only [smul_eq_mul,zero_add,hh] using hv.symm

/-- The lower ordinary-scale angular derivatives vanish on the physical ray.
Analytic division supplies a single jointly analytic quotient and identifies
its value by the first surviving derivative. -/
theorem rank_division {W : ℝ × ℝ → ℝ} (hW : AnalyticAt ℝ W (0,0)) (r : ℕ)
    (jets : ∀ j < r, ∀ᶠ t : ℝ in 𝓝[>] 0, angularDerivative W j (t,0) = 0) :
    ∃ J : ℝ × ℝ → ℝ, AnalyticAt ℝ J (0,0) ∧
      J (0,0) = angularDerivative W r (0,0) / (r.factorial:ℝ) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), W p = p.2^r * J p := by
  let line := fun t : ℝ => (t,(0:ℝ))
  have hl : AnalyticAt ℝ line 0 := analyticAt_id.prod analyticAt_const
  have zero (j : Fin r) : (fun t : ℝ => angularDerivative W j (t,0)) =ᶠ[𝓝 0] fun _ => 0 :=
    analytic_germ_of_right ((angularDerivative_analytic hW _).comp_of_eq hl rfl) analyticAt_const (jets j j.isLt)
  have hswap : AnalyticAt ℝ (fun p : ℝ × ℝ => W p.swap) (0,0) :=
    hW.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  have hnear := hl.continuousAt.tendsto.eventually hW.eventually_analyticAt
  obtain ⟨G,hG,hdiv⟩ := MixedLoewner.ChartDivision.analytic_divide_from_slices hswap r (by
    filter_upwards [eventually_all.mpr zero,hnear] with t hzero ht
    have haa : AnalyticAt ℝ (fun u => W (t,u)) 0 := ht.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    obtain ⟨g,hg,_,hdiv⟩ := divide_slice_jets haa r (fun j hj => (angularDerivative_slice ht j).symm.trans (hzero ⟨j,hj⟩))
    exact ⟨g,hg,hdiv⟩)
  let J := fun p : ℝ × ℝ => G p.swap
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.swap) (0,0) := analyticAt_snd.prod analyticAt_fst
  have hJ : AnalyticAt ℝ J (0,0) := hG.comp_of_eq hs rfl
  have eqJ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), W p = p.2^r * J p := hs.continuousAt.tendsto.eventually hdiv
  refine ⟨J,hJ,?_,eqJ⟩
  let axis := fun u : ℝ => ((0:ℝ),u)
  have hac : AnalyticAt ℝ axis 0 := analyticAt_const.prod analyticAt_id
  have hjet0 (j : ℕ) (hj : j < r) : iteratedDeriv j (fun u => W (0,u)) 0 = 0 :=
    (angularDerivative_slice hW j).symm.trans (zero ⟨j,hj⟩).eq_of_nhds
  obtain ⟨g,hg,hg0,eg⟩ := divide_slice_jets (hW.comp_of_eq hac rfl) r hjet0
  have ej := hac.continuousAt.tendsto.eventually eqJ
  have agree : (fun u => J (0,u)) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [nhdsWithin_le_nhds eg,nhdsWithin_le_nhds ej,self_mem_nhdsWithin] with u he hE hpos
    exact mul_left_cancel₀ (pow_ne_zero r (ne_of_gt hpos)) (hE.symm.trans he)
  have hv := (analytic_germ_of_right (hJ.comp_of_eq hac rfl) hg agree).eq_of_nhds
  exact hv.trans (hg0.trans (by rw [angularDerivative_slice hW r]; rfl))

/-- On the finer chart u=t^delta v the mode has leading monomial
`v^r * W^(r)(0)/r!`. The formula holds jointly at every finite angle. -/
theorem fine_mode_monomial {W : ℝ × ℝ → ℝ} (hW : AnalyticAt ℝ W (0,0)) (r δ : ℕ) (hδ : 0 < δ)
    (jets : ∀ j < r, ∀ᶠ t : ℝ in 𝓝[>] 0, angularDerivative W j (t,0) = 0) :
    ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      G (0,a) = a^r * (angularDerivative W r (0,0)/(r.factorial:ℝ)) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), W (p.1,p.1^δ*p.2) = p.1^(δ*r)*G p := by
  obtain ⟨J,hJ,c,ef⟩ := rank_division hW r jets
  let map := fun p : ℝ × ℝ => (p.1,p.1^δ*p.2)
  let G := fun p : ℝ × ℝ => p.2^r * J (map p)
  refine ⟨G,fun a => ?_⟩
  have hm : AnalyticAt ℝ map (0,a) := analyticAt_fst.prod ((analyticAt_fst.pow _).mul analyticAt_snd)
  have h0 : map (0,a) = (0,0) := by simp [map,zero_pow hδ.ne']
  refine ⟨(analyticAt_snd.pow _).mul (hJ.comp_of_eq hm h0),by change a^r*J (map (0,a)) = _; rw [h0,c],?_⟩
  filter_upwards [hm.continuousAt.tendsto.eventually (h0.symm ▸ ef)] with p hp
  change W (map p) = _ at hp ⊢
  rw [hp]
  change (p.1^δ*p.2)^r * J (map p) = p.1^(δ*r)*(p.2^r*J (map p))
  rw [mul_pow,pow_mul,mul_assoc]

end
end MixedLoewner.RamifiedTrace
