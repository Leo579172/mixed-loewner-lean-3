import MixedLoewner.PacketCoordinate

/-! # The same intrinsic integer in the local crossing and global index identities

The boundary point u and its packet window are fixed in advance. For this
window the upper roots in the slope plane match, with all multiplicities,
the roots that contribute to the actual global index. The diameter values are
the physical field at x=ρ/sqrt(1+t²), y=xt in the rotated frame u.
-/
noncomputable section
open Complex Set Metric Filter MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

theorem matched_slope_charge_with_coefficient {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count u
    ∃ (c : ℂ) (r : ℝ), c = angularLeading (initialAngular p e) e (slopeDirection u) ∧ c ≠ 0 ∧ 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let F := chartOutput p e (slopeDirection u) c ρ
      let g := fun t : ℝ => f ((ρ:ℂ)*u*((1/Real.sqrt (1+t^2) : ℝ):ℂ)*(1+(t:ℂ)*I))/(ρ:ℂ)^e/c
      (∀ t : ℝ, |t| = r → (g t).re ≠ 0) ∧
      upperSemidiskCount F r = inwardAnalyticCount (analyticAngular p e ρ) u W.rad ∧
      ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t =
          (m:ℤ) - 2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad : ℤ) := by
  classical
  let h := slopeDirection u
  have h0 : h 0 = u := slopeDirection_zero _
  have hun := (W.root_mem hu).2
  have hh : AnalyticAt ℂ h 0 := slopeDirection_analytic _
  have hd : deriv h 0 ≠ 0 := slopeDirection_deriv_ne hun
  have hreal := slopeDirection_on_real hun
  have hQ := initialAngular_ne_zero first
  obtain ⟨U,hU,hI⟩ := (coordinate_neighborhood hh hd).1
  have hdist : ∀ᶠ t : ℂ in 𝓝 0, dist (h t) (h 0) < W.rad :=
    hh.continuousAt.eventually (ball_mem_nhds _ W.rad_pos)
  obtain ⟨δ,hδ,hB⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ U from hU).and
      (hh.eventually_analyticAt.and (hh.deriv.continuousAt.eventually_ne hd |>.and hdist)))
  obtain ⟨c,r,hcoeff,hc,hr,hR,hcomp⟩ := angular_chart_comparison_with_coefficient p hp.radius_pos e hQ hh hd
    (h0 ▸ hun) (lt_min hε (lt_min hδ zero_lt_one))
  obtain ⟨hre,hr'⟩ := lt_min_iff.mp hR
  obtain ⟨hrδ,hr1⟩ := lt_min_iff.mp hr'
  have geom (t : ℂ) (ht : ‖t‖ < r) := hB (y := t) (by simpa using ht.trans hrδ : dist t 0 < δ)
  have hcons := angular_counts_in_chart p hp.radius_pos hQ W (h := h) (h0 ▸ hu) hh hd hc hr
    (fun t ht => ⟨(geom t ht).2.2.2,(geom t ht).2.1,(geom t ht).2.2.1,
      (slopeDirection_upper hun (ht.trans hr1)).symm⟩)
    (hI.mono (fun t ht => (geom t (by simpa using ht)).1))
    (hcomp.mono fun ρ hρ => ⟨hρ.1,fun z hz he => by
      have hh := hρ.2 z hz
      simp [he] at hh⟩)
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨_,R,hRpos,hn⟩ := hi
  refine ⟨c,r,hcoeff,hc,hr,hre,?_⟩
  filter_upwards [hcons.filter_mono nhdsWithin_le_nhds,hcomp.filter_mono nhdsWithin_le_nhds,
    chartOutput_real hp lower hreal c,hpos,(eventually_lt_nhds hRpos).filter_mono nhdsWithin_le_nhds]
    with ρ hcnt hρ heq hrho hsmall
  have hno (x : ℝ) (_ : |x| ≤ r) : chartOutput p e h c ρ x ≠ 0 := by
    rw [heq]
    have he : ‖(ρ:ℂ)*h (x:ℂ)‖ = ρ := by simp [h,norm_mul,hreal x,abs_of_pos hrho]
    exact div_ne_zero (div_ne_zero (hn ((ρ:ℂ)*h x) (by rwa [he]) (by rwa [he]))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hrho.ne'))) hc
  obtain ⟨S,hS,hD⟩ := semidisk_charge_identity hr _ hρ.1 hno hρ.2
  rw [h0] at hcnt
  have hact : (fun t : ℝ => chartOutput p e h c ρ t) =
      fun t : ℝ => f ((ρ:ℂ)*u*((1/Real.sqrt (1+t^2):ℝ):ℂ)*(1+(t:ℂ)*I))/(ρ:ℂ)^e/c := by
    funext t
    rw [heq,slopeDirection_cartesian]
    simp [mul_assoc]
  refine ⟨?_,hcnt,S,?_,?_⟩
  · intro t ht
    have hb := hρ.2 (t:ℂ) (by simpa using ht)
    let m := (initialAngular p e).roots.count (h 0)
    change ‖chartOutput p e h c ρ t - (t:ℂ)^m‖ < ‖(t:ℂ)^m‖ at hb
    intro hz
    have hre : (chartOutput p e h c ρ t).re = 0 := by
      rw [show chartOutput p e h c ρ t = _ from congrFun hact t]
      exact hz
    have hle := Complex.abs_re_le_norm (chartOutput p e h c ρ t-(t:ℂ)^m)
    rw [←Complex.ofReal_pow] at hb hle
    simp only [Complex.sub_re,hre,zero_sub,abs_neg,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs] at hb hle
    exact (not_lt_of_ge hle) hb
  · intro t
    exact (hS t).trans (by rw [show chartOutput p e h c ρ t = _ from congrFun hact t])
  · rw [←hact,←hcnt,←h0]
    exact hD

theorem matched_slope_charge_with_endpoints {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count u
    ∃ (c : ℂ) (r : ℝ), c ≠ 0 ∧ 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let F := chartOutput p e (slopeDirection u) c ρ
      let g := fun t : ℝ => f ((ρ:ℂ)*u*((1/Real.sqrt (1+t^2) : ℝ):ℂ)*(1+(t:ℂ)*I))/(ρ:ℂ)^e/c
      (∀ t : ℝ, |t| = r → (g t).re ≠ 0) ∧
      upperSemidiskCount F r = inwardAnalyticCount (analyticAngular p e ρ) u W.rad ∧
      ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t =
          (m:ℤ) - 2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad : ℤ) := by
  obtain ⟨c,r,_,hc,hr,he,h⟩ := matched_slope_charge_with_coefficient hp lower first hi W hu hε
  exact ⟨c,r,hc,hr,he,h⟩

theorem matched_slope_charge {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count u
    ∃ (c : ℂ) (r : ℝ), c ≠ 0 ∧ 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let F := chartOutput p e (slopeDirection u) c ρ
      let g := fun t : ℝ => f ((ρ:ℂ)*u*((1/Real.sqrt (1+t^2) : ℝ):ℂ)*(1+(t:ℂ)*I))/(ρ:ℂ)^e/c
      upperSemidiskCount F r = inwardAnalyticCount (analyticAngular p e ρ) u W.rad ∧
      ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t =
          (m:ℤ) - 2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad : ℤ) := by
  obtain ⟨c,r,hc,hr,hre,h⟩ := matched_slope_charge_with_endpoints hp lower first hi W hu hε
  exact ⟨c,r,hc,hr,hre,h.mono fun _ hh => hh.2⟩

end MixedLoewner.Analytic
