import MixedLoewner.PairedRayMass

/-! # Stability of the individual inward counts

Each boundary direction has an integer number of inward descendants, fixed
on every sufficiently small positive radius and independent of the packet
window. The constancy proof interpolates the physical radii on a straight
transverse segment. -/
noncomputable section
open Set Complex Filter Metric Real
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open MixedLoewner.Crossings

private theorem uniform_chart_cont {f : ℂ → ℂ} (hf : AnalyticAt ℝ f 0)
    (e : ℕ) (u c : ℂ) (r : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ t∈Icc (-r) r, ContinuousAt (Function.uncurry (straightChart f e c u)) (ρ,t) := by
  let Z (p : ℝ×ℝ) : ℂ := (p.1:ℂ)*u*(1+(p.2:ℂ)*I)
  have cont : Continuous Z := by dsimp [Z]; fun_prop
  have inside : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ t∈Icc (-r) r, ContinuousAt f (Z (ρ,t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    apply (cont.continuousAt (x:=(0,t))).tendsto.eventually
    simpa [Z] using hf.eventually_continuousAt
  filter_upwards [inside.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ρ h (hr : 0<ρ) t ht
  change ContinuousAt (fun p : ℝ×ℝ => f (Z p)/(p.1:ℂ)^e/c) (ρ,t)
  exact (((h t ht).comp cont.continuousAt).div
    ((continuous_ofReal.comp continuous_fst).pow e).continuousAt
    (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne'))).div_const _

theorem eventually_constant_inward_count {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j<e, ∀ z : ℂ,p j (fun _=>z)=0)
    (first : ∃ z : ℂ,p e (fun _=>z)≠0) (hi : IsolatedZero f) (W : AngularPacketWindow (initialAngular p e))
    {u : ℂ} (hu : u∈boundaryRoots (initialAngular p e)) :
    ∃ n : ℕ, ∀ᶠ ρ : ℝ in 𝓝[>] 0, inwardAnalyticCount (analyticAngular p e ρ) u W.rad=n := by
  obtain ⟨c,r,_,hr,_,h⟩ := straight_ray_packet_identity hp lower first hi W hu (by norm_num : (0:ℝ)<1)
  have together := eventually_nhdsWithin_iff.mp (h.and (uniform_chart_cont hp.analyticAt e u c r))
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp together
  have ready {ρ : ℝ} (hρ : ρ∈Ioo 0 δ) := good (y:=ρ) (by simpa [Real.dist_eq,abs_of_pos hρ.1] using hρ.2) hρ.1
  let a := δ/2
  have ha : a∈Ioo 0 δ := ⟨half_pos hδ,half_lt_self hδ⟩
  refine ⟨inwardAnalyticCount (analyticAngular p e a) u W.rad,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ (hρ : ρ∈Ioo 0 δ)
  let T (s : ℝ) := (1-s)*a+s*ρ
  have ct : Continuous T := by dsimp [T]; fun_prop
  have range (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : T s∈Ioo 0 δ :=
    convex_Ioo (0:ℝ) δ ha hρ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let H (s t : ℝ) := straightChart f e c u (T s) t
  have eq0 : H 0=straightChart f e c u a := by simp [H,T]
  have eq1 : H 1=straightChart f e c u ρ := by simp [H,T]
  obtain ⟨S,hS,eqS⟩ := (ready ha).1.2.2.2
  obtain ⟨V,hV,eqV⟩ := (ready hρ).1.2.2.2
  have ch := charge_sums_homotopy (H:=H) S V (by linarith : -r≤r) (by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (Function.uncurry (straightChart f e c u) ∘ (fun x : ℝ×ℝ => (T x.1,x.2))) (s,t)
    exact ContinuousAt.comp (f:=fun x : ℝ×ℝ => (T x.1,x.2)) ((ready (range s hs)).2 t ht)
      ((ct.comp continuous_fst).prodMk continuous_snd).continuousAt)
    (fun s hs t ht=>(ready (range s hs)).1.2.2.1 t ht)
    (fun s hs=>(ready (range s hs)).1.1) (fun s hs=>(ready (range s hs)).1.2.1)
    (by rwa [eq0]) (by rwa [eq1])
  rw [eq0,eq1,eqS,eqV] at ch
  omega

/-- Two packet radii enclose the same inward mass at a fixed direction. -/
theorem inward_count_windows_eq {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ,p j (fun _=>z)=0)
    (first : ∃ z : ℂ,p e (fun _=>z)≠0) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    (A B : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u∈boundaryRoots (initialAngular p e)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, inwardAnalyticCount (analyticAngular p e ρ) u A.rad =
      inwardAnalyticCount (analyticAngular p e ρ) u B.rad := by
  have both (W : AngularPacketWindow (initialAngular p e)) := (analytic_packet_formula_at hp lo first hi hk W).and
    ((analytic_packet_conservation p hp.radius_pos (initialAngular_ne_zero first) W).filter_mono nhdsWithin_le_nhds)
  filter_upwards [both A,both B] with ρ hA hB
  let G := analyticAngular p e ρ
  have bounds (V W : AngularPacketWindow (initialAngular p e)) (le : V.rad≤W.rad)
      (v : ∀ z, z∈analyticDiskZeros G u V.rad ↔ dist z u<V.rad ∧ G z=0)
      (w : ∀ z, z∈analyticDiskZeros G u W.rad ↔ dist z u<W.rad ∧ G z=0) :
      inwardAnalyticCount G u V.rad ≤ inwardAnalyticCount G u W.rad ∧
      outwardAnalyticCount G u V.rad ≤ outwardAnalyticCount G u W.rad := by
    have sub : analyticDiskZeros G u V.rad ⊆ analyticDiskZeros G u W.rad := fun z hz=>
      (w z).mpr ⟨((v z).mp hz).1.trans_le le,((v z).mp hz).2⟩
    exact ⟨Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ sub),
      Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ sub)⟩
  have ea := hA.1.2 u hu
  have eb := hB.1.2 u hu
  rcases le_total A.rad B.rad with le|le
  · obtain ⟨il,ol⟩ := bounds A B le (hA.2 u hu).2 (hB.2 u hu).2
    simp only [G] at il ol
    omega
  · obtain ⟨il,ol⟩ := bounds B A le (hB.2 u hu).2 (hA.2 u hu).2
    simp only [G] at il ol
    omega

end MixedLoewner.Analytic
