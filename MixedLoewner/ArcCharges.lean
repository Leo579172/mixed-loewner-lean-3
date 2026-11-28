import MixedLoewner.RealMassParity
import MixedLoewner.SpatialZeroExit

/-! # Sign-changing arcs are precisely the odd real germs of the projection -/
noncomputable section
open Filter Polynomial Complex Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open Crossings

def RealOrderAt (f : ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ V : ℝ → ℝ, ContinuousAt V a ∧ V a ≠ 0 ∧
    f =ᶠ[𝓝 a] fun y => (y-a)^m * V y

private theorem side_positive {L : Filter ℝ} [L.NeBot] {u V w : ℝ → ℝ} {v : ℝ}
    (hv : Tendsto V L (𝓝 v)) (hvn : v ≠ 0) (hw : ∀ᶠ x in L, 0<w x)
    (he : u =ᶠ[L] fun x => w x*V x) : (∀ᶠ x in L, 0<u x) ↔ 0<v := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hvn with hn | hp
    · obtain ⟨x,hx,hv',hw',he'⟩ := (h.and ((hv.eventually_lt_const hn).and (hw.and he))).exists
      exact False.elim ((not_lt_of_gt hx) (he' ▸ mul_neg_of_pos_of_neg hw' hv'))
    · exact hp
  · intro hp
    filter_upwards [hv.eventually_const_lt hp,hw,he] with x hV hw' he'
    exact he' ▸ mul_pos hw' hV

theorem charge_of_real_order (g : ℝ → ℂ) (m : ℕ) (a : ℝ)
    (h : RealOrderAt (fun x => (g x).re) m a) :
    (Odd m → crossingCharge g a=1 ∨ crossingCharge g a=(-1)) ∧
    (¬Odd m → crossingCharge g a=0) := by
  obtain ⟨V,hV,hn,he⟩ := h
  have right : (∀ᶠ x : ℝ in 𝓝[>] a, 0<(g x).re) ↔ 0<V a :=
    side_positive (hV.tendsto.mono_left nhdsWithin_le_nhds) hn
      ((show ∀ᶠ x : ℝ in 𝓝[>] a, a<x from self_mem_nhdsWithin).mono fun x hx => pow_pos (sub_pos.mpr hx) m)
      (he.filter_mono nhdsWithin_le_nhds)
  have left (s : ℝ) (hs : s=(-1:ℝ)^m) :
      (∀ᶠ x : ℝ in 𝓝[<] a, 0<(g x).re) ↔ 0 < s*V a := by
    have hsn : s ≠ 0 := hs ▸ (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0))
    have eq : (fun x : ℝ => (g x).re) =ᶠ[𝓝[<] a] fun x => (a-x)^m*(s*V x) := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx
      rw [hx,hs,show x-a=(-1)*(a-x) by ring,mul_pow]; ring
    exact side_positive (tendsto_const_nhds.mul (hV.tendsto.mono_left nhdsWithin_le_nhds)) (mul_ne_zero hsn hn)
      ((show ∀ᶠ x : ℝ in 𝓝[<] a, x<a from self_mem_nhdsWithin).mono fun x hx => pow_pos (sub_pos.mpr hx) m) eq
  unfold crossingCharge
  constructor
  · intro hodd
    have hl := left (-1) hodd.neg_one_pow.symm
    rcases lt_or_gt_of_ne hn with hn | hp
    · by_cases him : 0 < (g a).im <;> simp [right,hl,hn,not_lt_of_gt hn,him]
    · by_cases him : 0 < (g a).im <;> simp [right,hl,hp,not_lt_of_gt hp,him]
  · intro ho
    have hev : Even m := Nat.not_odd_iff_even.mp ho
    have hl := left 1 hev.neg_one_pow.symm
    simp [right,hl]

private theorem real_order_of_complex_unit {H V : ℝ → ℂ} (m : ℕ) (r : ℝ)
    (hV : ContinuousAt V r) (hn : V r ≠ 0)
    (he : H =ᶠ[𝓝 r] fun y => ((y-r:ℝ):ℂ)^m*V y)
    (hr : ∀ᶠ y in 𝓝 r, (H y).im=0) : RealOrderAt (fun y => (H y).re) m r := by
  have him : (V r).im=0 := by
    apply tendsto_nhds_unique_of_eventuallyEq ((continuous_im.continuousAt.tendsto.comp hV.tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi r))) tendsto_const_nhds
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with y h hy hp
    rw [h,← ofReal_pow,im_ofReal_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt (show r<y from hp))))
  have hne : (V r).re ≠ 0 := fun h => hn (Complex.ext h him)
  refine ⟨fun y => (V y).re,continuous_re.continuousAt.comp hV,hne,?_⟩
  exact he.mono fun y h => by
    change (H y).re = (y-r)^m*(V y).re
    change H y = ((y-r:ℝ):ℂ)^m*V y at h
    rw [h,← ofReal_pow,re_ofReal_mul]

/-- At a good slice the multiplicity of each real germ is the true local
one-variable order of the projected component; the remaining unit is
obtained directly from the other sheets and is nonzero at that point. -/
theorem PreparedGerm.slice_orders {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hr : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin P.system.sheets.length, P.system.realSheet i →
      RealOrderAt (fun y => realInput F ⟨t^P.e,y⟩) (P.system.identicalSheets i).card
        (P.system.sheets.get i (t:ℂ)).re := by
  let S := P.system
  apply eventually_all.mpr
  intro i
  by_cases hreal : S.realSheet i
  · let a := S.sheets.get i
    have ha : AnalyticAt ℂ a 0 := (S.convergent i).analyticAt
    have ha0 : a 0=0 := P.through_origin _ (List.get_mem P.roots i)
    have htc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have hal := ha0 ▸ ha.continuousAt.tendsto.comp htc
    have hxy := htc.prodMk_nhds hal
    have hx : Tendsto (fun t : ℝ => t^P.e) (𝓝[>] 0) (𝓝 0) := by
      have hc := (continuousAt_id.pow P.e : ContinuousAt (fun t : ℝ => t^P.e) 0).tendsto
      simpa [zero_pow P.positive.ne'] using hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have hrl := hx.prodMk_nhds (continuous_re.continuousAt.tendsto.comp hal)
    filter_upwards [S.good_slices,hxy.eventually (eventually_eventually_nhds.mpr P.factorization),
      hxy.eventually (P.analyticUnit.continuousAt.eventually_ne P.nonzeroUnit),
      hxy.eventually P.analyticUnit.eventually_analyticAt,
      hrl.eventually (eventually_eventually_nhds.mpr hr)] with t ht hfac hUn hUa hFr _
    let r := (a (t:ℂ)).re
    have har : (r:ℂ)=a (t:ℂ) := conj_eq_iff_re.mp (conj_eq_iff_im.mpr ((ht.2 i).mpr hreal))
    let I := S.identicalSheets i
    let V (y : ℝ) := P.unit ((t:ℂ),(y:ℂ))* ∏ j ∈ Iᶜ, ((y:ℂ)-S.sheets.get j (t:ℂ))
    let H (y : ℝ) := F (((t^P.e:ℝ):ℂ),(y:ℂ))
    have htend : Tendsto (fun y : ℝ => ((t:ℂ),(y:ℂ))) (𝓝 r) (𝓝 ((t:ℂ),a (t:ℂ))) :=
      tendsto_const_nhds.prodMk_nhds (har ▸ (continuous_ofReal.continuousAt (x := r)).tendsto)
    have hcu : ContinuousAt (fun y : ℝ => P.unit ((t:ℂ),(y:ℂ))) r := by
      change Tendsto _ (𝓝 r) (𝓝 (P.unit ((t:ℂ),(r:ℂ))))
      rw [har]
      exact hUa.continuousAt.tendsto.comp htend
    have hprodcont : Continuous (fun y : ℝ => ∏ j ∈ Iᶜ, ((y:ℂ)-S.sheets.get j (t:ℂ))) := by fun_prop
    have hcont : ContinuousAt V r := hcu.mul hprodcont.continuousAt
    have hn : V r ≠ 0 := by
      apply mul_ne_zero
      · simpa only [har] using hUn
      · apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        apply sub_ne_zero.mpr
        rw [har]
        intro hh
        exact (Finset.mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,(ht.1 j i).mp hh.symm⟩)
    have he : H =ᶠ[𝓝 r] fun y => ((y-r:ℝ):ℂ)^I.card*V y := by
      filter_upwards [htend.eventually hfac] with y hy
      have hprod : (P.roots.map (fun h => (y:ℂ)-h (t:ℂ))).prod = ∏ j : Fin S.sheets.length, ((y:ℂ)-S.sheets.get j (t:ℂ)) := by
        change (P.roots.map _).prod = ∏ j : Fin P.roots.length, ((y:ℂ)-P.roots.get j (t:ℂ))
        conv_lhs => rw [← List.ofFn_get P.roots,List.map_ofFn,List.prod_ofFn]
        rfl
      have hmm : ∏ j ∈ I, ((y:ℂ)-S.sheets.get j (t:ℂ)) = ((y-r:ℝ):ℂ)^I.card := by
        calc
          _ = ∏ _j ∈ I, ((y:ℂ)-a (t:ℂ)) := Finset.prod_congr rfl (fun j (hj : j∈I) =>
            congrArg ((y:ℂ)-·) ((ht.1 j i).mpr (mem_filter.mp hj).2))
          _ = _ := by simp [har]
      change F (((t^P.e:ℝ):ℂ),(y:ℂ)) = _
      rw [ofReal_pow,hy,hprod,← I.prod_mul_prod_compl,hmm]
      change P.unit _ * (_ * _) = _ * (P.unit _ * _)
      ring
    exact real_order_of_complex_unit _ r hcont hn he ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hFr)
  · exact Eventually.of_forall fun _ h => (hreal h).elim

end MixedLoewner.PuiseuxSheets
