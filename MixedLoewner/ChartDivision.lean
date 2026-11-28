import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod
import Mathlib.Tactic

/-! # Analytic division by one coordinate in a bivariate chart

The coefficients are obtained by expanding in the two coordinate axes. Every
monomial other than the pure second-coordinate monomial supplies a first
coordinate. Removing one such slot costs at most a geometric factor in the
norm of each multilinear coefficient. -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace MixedLoewner.ChartDivision

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
private abbrev E (𝕜 : Type*) := 𝕜 × 𝕜

private def axis {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : E 𝕜 :=
  if i ∈ s then (1,0) else (0,1)

private def coeffCLM {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : E 𝕜 →L[𝕜] 𝕜 :=
  if i ∈ s then ContinuousLinearMap.fst 𝕜 𝕜 𝕜 else ContinuousLinearMap.snd 𝕜 𝕜 𝕜

private def quotientTerm {n : ℕ} (P : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n+1) => E 𝕜) 𝕜)
    (s : Finset (Fin (n+1))) : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E 𝕜) 𝕜 :=
  if hs : s.Nonempty then
    (P (axis s)) • (ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin n) 𝕜).compContinuousLinearMap
      (fun j => coeffCLM s ((s.min' hs).succAbove j))
  else 0

private def quotientSeries (p : FormalMultilinearSeries 𝕜 (E 𝕜) 𝕜) :
    FormalMultilinearSeries 𝕜 (E 𝕜) 𝕜 := fun n => ∑ s, quotientTerm (p (n+1)) s

private theorem quotientTerm_bound {n : ℕ} (P : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n+1) => E 𝕜) 𝕜)
    (s : Finset (Fin (n+1))) : ‖quotientTerm P s‖ ≤ ‖P‖ := by
  rw [quotientTerm]
  split_ifs with hs
  · have hax (i : Fin (n+1)) : ‖(axis s i : E 𝕜)‖ = 1 := by
      by_cases hi : i ∈ s <;> simp [axis,hi,Prod.norm_def]
    have hc : ‖P (axis s)‖ ≤ ‖P‖ := by simpa [hax] using P.le_opNorm (axis s)
    have hcl (i : Fin (n+1)) : ‖(coeffCLM s i : E 𝕜 →L[𝕜] 𝕜)‖ ≤ 1 := by
      dsimp only [coeffCLM]; split_ifs
      · exact ContinuousLinearMap.norm_fst_le ..
      · exact ContinuousLinearMap.norm_snd_le ..
    have hm := (ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin n) 𝕜).norm_compContinuousLinearMap_le
      (fun j => coeffCLM s ((s.min' hs).succAbove j))
    have hp : ∏ j : Fin n, ‖(coeffCLM s ((s.min' hs).succAbove j) : E 𝕜 →L[𝕜] 𝕜)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hcl _)
    rw [ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul] at hm
    exact (norm_smul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (hm.trans hp)) |>.trans hc
  · simp

private theorem quotientSeries_radius {p : FormalMultilinearSeries 𝕜 (E 𝕜) 𝕜} (hp : 0 < p.radius) :
    0 < (quotientSeries p).radius := by
  obtain ⟨C,R,hC,hR,hb⟩ := p.le_mul_pow_of_radius_pos hp
  have hR' : 0 < 2*R := by positivity
  let r : NNReal := ⟨(2*R)⁻¹,inv_nonneg.mpr hR'.le⟩
  have hr : 0 < r := inv_pos.mpr hR'
  apply (ENNReal.coe_pos.mpr hr).trans_le ((quotientSeries p).le_radius_of_bound (C*(2*R)) ?_)
  intro n
  have hd : ‖quotientSeries p n‖ ≤ (2:ℝ)^(n+1)*‖p (n+1)‖ := by
    calc
      _ ≤ ∑ s, ‖quotientTerm (p (n+1)) s‖ := norm_sum_le ..
      _ ≤ ∑ _s : Finset (Fin (n+1)), ‖p (n+1)‖ := Finset.sum_le_sum fun s _ => quotientTerm_bound _ s
      _ = _ := by simp
  calc
    _ ≤ ((2:ℝ)^(n+1)*(C*R^(n+1))) * (↑r:ℝ)^n :=
      mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left (hb _) (by positivity))) (by positivity)
    _ = C*(2*R) := by
      change _ * ((2*R)⁻¹)^n = _
      rw [show (2:ℝ)^(n+1)*(C*R^(n+1))=C*(2*R)^(n+1) by rw [mul_pow]; ring, pow_succ',inv_pow]
      field_simp
      ring

private theorem expand_axis {n : ℕ} (P : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E 𝕜) 𝕜)
    (z : E 𝕜) : P (fun _ => z) = ∑ s : Finset (Fin n), (∏ i, coeffCLM s i z)*P (axis s) := by
  classical
  let x : Fin n → E 𝕜 := fun _ => (z.1,0)
  let y : Fin n → E 𝕜 := fun _ => (0,z.2)
  have hz : (fun _ : Fin n => z) = x+y := by funext i; simp [x,y,Prod.mk_add_mk]
  rw [hz,P.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have heq : s.piecewise x y = fun i => coeffCLM s i z • axis s i := by
    funext i
    by_cases hi : i ∈ s <;> simp [x,y,axis,coeffCLM,hi,Finset.piecewise]
  rw [heq,P.map_smul_univ,smul_eq_mul]

private theorem quotientSeries_diag (p : FormalMultilinearSeries 𝕜 (E 𝕜) 𝕜) (n : ℕ) (z : E 𝕜) :
    p (n+1) (fun _ => z) - p (n+1) (fun _ => (0,z.2)) = z.1*quotientSeries p n (fun _ => z) := by
  let P := p (n+1)
  have hz : P (fun _ => ((0,z.2):E 𝕜)) = (∏ i : Fin (n+1), coeffCLM ∅ i z)*P (axis ∅) := by
    have he : (fun _ : Fin (n+1) => ((0,z.2):E 𝕜)) = fun _ => z.2 • ((0,1):E 𝕜) := by simp
    rw [he,P.map_smul_univ]
    have he' : (axis (∅ : Finset (Fin (n+1))) : _ → E 𝕜) = fun _ => (0,1) := by funext i; simp [axis]
    simp [coeffCLM,he']
  apply sub_eq_iff_eq_add.mpr
  rw [show p (n+1) = P by rfl,expand_axis P z,hz]
  simp only [quotientSeries, ContinuousMultilinearMap.sum_apply, Finset.mul_sum]
  let base := (∏ i : Fin (n+1), coeffCLM ∅ i z)*P (axis ∅)
  have hone : (∑ s : Finset (Fin (n+1)), if s = ∅ then base else 0) = base := by simp
  change _ = (∑ s, z.1*quotientTerm P s (fun _ => z)) + base
  rw [← hone,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.Nonempty
  · have hm := Finset.min'_mem s hs
    rw [if_neg hs.ne_empty,add_zero]
    rw [Fin.prod_univ_succAbove (fun i => coeffCLM s i z) (s.min' hs)]
    simp only [quotientTerm,dif_pos hs,ContinuousMultilinearMap.smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousMultilinearMap.mkPiAlgebra_apply,smul_eq_mul]
    have hfirst : coeffCLM s (s.min' hs) z = z.1 := by simp [coeffCLM,hm]
    rw [hfirst]
    ring
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simp [quotientTerm,base]
variable [CompleteSpace 𝕜]

/-- Joint analytic divided difference in the first coordinate, with the
second coordinate as a parameter. This works over both real and complex
scalars. -/
theorem exists_analytic_radial_quotient {f : 𝕜 × 𝕜 → 𝕜} {v : 𝕜}
    (hf : AnalyticAt 𝕜 f (0,v)) :
    ∃ g : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 g (0,v) ∧
      ∀ᶠ z in 𝓝 ((0,v) : 𝕜 × 𝕜), f z = f (0,z.2)+z.1*g z := by
  obtain ⟨p,hp⟩ := hf
  let q := quotientSeries p
  have hq := (q.hasFPowerSeriesOnBall (quotientSeries_radius hp.radius_pos)).hasFPowerSeriesAt
  let ctr : 𝕜 × 𝕜 := (0,v)
  have shifted : AnalyticAt 𝕜 (fun z : 𝕜 × 𝕜 => z-ctr) ctr := analyticAt_id.sub analyticAt_const
  refine ⟨fun z => q.sum (z-ctr),hq.analyticAt.comp_of_eq shifted (sub_self _), ?_⟩
  have hshift : Tendsto (fun z : 𝕜 × 𝕜 => z-ctr) (𝓝 ctr) (𝓝 0) := by
    simpa only [sub_self] using shifted.continuousAt.tendsto
  have hproj : Tendsto (fun z : 𝕜 × 𝕜 => ((0,z.2):𝕜 × 𝕜)) (𝓝 ctr) (𝓝 ctr) :=
    tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt.tendsto
  filter_upwards [hp.eventually_hasSum_sub,hproj.eventually hp.eventually_hasSum_sub,
    hshift.eventually hq.eventually_hasSum_sub] with z hz hz₀ hquot
  let a (n : ℕ) := p n (fun _ => z-ctr) - p n (fun _ => (0,z.2)-ctr)
  have ha : HasSum a (f z-f (0,z.2)) := hz.sub hz₀
  have a0 : a 0 = 0 := sub_eq_zero.mpr (congrArg (p 0) (Subsingleton.elim _ _))
  have htail : HasSum (fun n => a (n+1)) (f z-f (0,z.2)) := by
    simpa [a0] using (hasSum_nat_add_iff' 1).mpr ha
  have harg : (0,z.2)-ctr = (0,(z-ctr).2) := by simp [ctr]
  have he (n : ℕ) : a (n+1) = z.1*q n (fun _ => z-ctr) := by
    simp only [a,harg,quotientSeries_diag]
    simp [q,ctr]
  have hquot' : HasSum (fun n => q n (fun _ => z-ctr)) (q.sum (z-ctr)) := by
    simpa only [sub_zero] using hquot
  have hdiff := htail.unique ((hquot'.mul_left z.1).congr_fun he)
  linear_combination hdiff

/-- If the restriction to the hyperplane vanishes as a germ, analytic
division by its defining coordinate yields a single joint analytic germ. -/
theorem exists_analytic_divide_of_boundary_zero {f : 𝕜 × 𝕜 → 𝕜} {v : 𝕜}
    (hf : AnalyticAt 𝕜 f (0,v)) (hz : ∀ᶠ w in 𝓝 v, f (0,w) = 0) :
    ∃ g : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 g (0,v) ∧
      ∀ᶠ z in 𝓝 ((0,v) : 𝕜 × 𝕜), f z = z.1*g z := by
  obtain ⟨g,hg,he⟩ := exists_analytic_radial_quotient hf
  refine ⟨g,hg,?_⟩
  have hproj : Tendsto (fun z : 𝕜 × 𝕜 => z.2) (𝓝 (0,v)) (𝓝 v) := continuous_snd.continuousAt.tendsto
  filter_upwards [hproj.eventually hz,he] with z hz he
  simpa [hz] using he

/-- Divide by any prescribed finite power up to the first nonzero angular
coefficient. The only alternative is that the specified cutoff is reached. -/
theorem radial_initial_through {f : 𝕜 × 𝕜 → 𝕜} {v : 𝕜}
    (hf : AnalyticAt 𝕜 f (0,v)) (N : ℕ) :
    ∃ n ≤ N, ∃ g : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 g (0,v) ∧
      (∀ᶠ z in 𝓝 ((0,v) : 𝕜 × 𝕜), f z = z.1^n*g z) ∧
      (n = N ∨ ¬ (∀ᶠ a in 𝓝 v, g (0,a) = 0)) := by
  induction N generalizing f with
  | zero => exact ⟨0,le_rfl,f,hf,by simp,Or.inl rfl⟩
  | succ N ih =>
    by_cases hz : ∀ᶠ a in 𝓝 v, f (0,a) = 0
    · obtain ⟨f',hf',hdiv⟩ := exists_analytic_divide_of_boundary_zero hf hz
      obtain ⟨n,hn,g,hg,he,hstop⟩ := ih hf'
      refine ⟨n+1,by omega,g,hg,?_,hstop.imp (fun h => by omega) id⟩
      filter_upwards [he,hdiv] with z h hd
      rw [hd,h,pow_succ]; ring
    · exact ⟨0,Nat.zero_le _,f,hf,by simp,Or.inr hz⟩

/-- Separate divisibility of all nearby radial slices by t^k yields one
jointly analytic quotient, with no uniform assumption on slice quotients. -/
theorem analytic_divide_from_slices {f : 𝕜 × 𝕜 → 𝕜} {v : 𝕜} (hf : AnalyticAt 𝕜 f (0,v)) (k : ℕ)
    (hs : ∀ᶠ a in 𝓝 v, ∃ h : 𝕜 → 𝕜, AnalyticAt 𝕜 h 0 ∧
      ∀ᶠ t in 𝓝 (0:𝕜), f (t,a) = t^k*h t) :
    ∃ g : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 g (0,v) ∧
      ∀ᶠ z in 𝓝 ((0,v) : 𝕜 × 𝕜), f z = z.1^k*g z := by
  induction k generalizing f with
  | zero => exact ⟨f,hf,by simp⟩
  | succ k ih =>
    have hz : ∀ᶠ a in 𝓝 v, f (0,a) = 0 := hs.mono fun _ ⟨h,_,he⟩ => by simpa using he.self_of_nhds
    obtain ⟨F,hF,hdiv⟩ := exists_analytic_divide_of_boundary_zero hf hz
    have hnear : Tendsto (fun a : 𝕜 => ((0,a):𝕜 × 𝕜)) (𝓝 v) (𝓝 (0,v)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hslice : ∀ᶠ a in 𝓝 v, ∃ h : 𝕜 → 𝕜, AnalyticAt 𝕜 h 0 ∧
      ∀ᶠ t in 𝓝 (0:𝕜), F (t,a) = t^k*h t := by
      filter_upwards [hs,hnear.eventually (eventually_eventually_nhds.mpr hdiv),hnear.eventually hF.eventually_analyticAt]
        with a h ha hFa
      obtain ⟨g,hg,he⟩ := h
      have hax : Tendsto (fun t : 𝕜 => (t,a)) (𝓝 0) (𝓝 (0,a)) := tendsto_id.prodMk_nhds tendsto_const_nhds
      have hF' : AnalyticAt 𝕜 (fun t => F (t,a)) 0 :=
        hFa.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      refine ⟨g,hg,(hF'.frequently_eq_iff_eventually_eq ((analyticAt_id.pow k).mul hg)).mp ?_⟩
      apply Filter.Eventually.frequently
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [hax.eventually ha,he] with t h₁ h₂ ht
      have hne : t ≠ 0 := ht
      change F (t,a) = t^k*g t
      apply mul_left_cancel₀ hne
      rw [← h₁,h₂,pow_succ]; ring
    obtain ⟨g,hg,he⟩ := ih hF hslice
    refine ⟨g,hg,?_⟩
    filter_upwards [he,hdiv] with z h hd
    rw [hd,h,pow_succ]; ring

end MixedLoewner.ChartDivision
