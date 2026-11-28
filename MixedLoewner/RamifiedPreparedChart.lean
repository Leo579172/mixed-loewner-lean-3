import MixedLoewner.PreparedChart

/-! # Prepared charts with an analytic unit after ramification

Preparation may produce a joint unit U(t,y) directly in the ramification
parameter rather than in the original x coordinate. This interface accepts
that stronger generality and uses the same convergent sheet faces.
-/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

def System.fromSheets (hs : List (ℂ → ℂ)) (ha : ∀ h ∈ hs, AnalyticAt ℂ h 0) :
    System (RamifiedFactorization.splitPolynomial hs) hs.length where
  ramification := 1
  positive := by decide
  sheets := hs
  length_eq := rfl
  expansion i := (ha (hs.get i) (List.get_mem _ i)).choose
  convergent i := (ha (hs.get i) (List.get_mem _ i)).choose_spec
  factors := Eventually.of_forall fun t => by simp

/-- Actual bivariate chart equality and a nonzero special-fiber coefficient,
on a punctured or unpunctured complex neighborhood as appropriate. -/
theorem ramified_unit_chart {F u : ℂ × ℂ → ℂ} {e p : ℕ}
    (hs : List (ℂ → ℂ)) (ha : ∀ h ∈ hs, AnalyticAt ℂ h 0)
    (hfac : (fun z : ℂ × ℂ => F (z.1^e,z.2)) =ᶠ[𝓝 (0,0)]
      (fun z => u z * (hs.map (fun h => z.2-h z.1)).prod))
    (hu : AnalyticAt ℂ u (0,0)) (hunit : u (0,0) ≠ 0)
    (b : ℕ → ℂ) (hp : 0 < p) (hb : b 0 = 0) (v : ℂ) :
    let S := System.fromSheets hs ha
    let q := C (u (0,0)) * S.contactFace b p
    q.natDegree = (S.contactPacket b p).card ∧
    AnalyticAt ℂ (S.unitChart u b p) (0,v) ∧ S.unitChart u b p (0,v) = q.eval v ∧
    ∀ᶠ z in 𝓝 ((0,v) : ℂ × ℂ),
      F (chartMap e p b z) = z.1^(S.chartWeight b p) * S.unitChart u b p z := by
  let S := System.fromSheets hs ha
  let f := RamifiedFactorization.splitPolynomial hs
  let G (z : ℂ × ℂ) := F (z.1^e,z.2)
  have hf : G =ᶠ[𝓝 (0,0)] (fun z => u z * (f z.1).eval z.2) := by
    filter_upwards [hfac] with z hz
    simpa only [G,f,RamifiedFactorization.splitPolynomial,eval_list_prod,List.map_map,
      Function.comp_def,eval_sub,eval_X,eval_C] using hz
  obtain ⟨hA,hbnd,hcarry⟩ := S.prepared_chart hf hu hp hb v
  refine ⟨by rw [natDegree_C_mul hunit,S.contactFace_degree],hA,by simpa using hbnd,?_⟩
  have heq (z : ℂ × ℂ) : G (chartMap S.ramification p b z) = F (chartMap e p b z) := by
    simp [G,chartMap,S,System.fromSheets]
  simpa only [heq] using hcarry

private theorem realInput_analytic {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0)) :
    AnalyticAt ℝ (realInput F) 0 := by
  have h : AnalyticAt ℝ (fun z : ℂ => ((z.re:ℂ),(z.im:ℂ))) 0 :=
    ((ofRealCLM.analyticAt _).comp (reCLM.analyticAt _)).prod
      ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
  exact (reCLM.analyticAt _).comp ((hF.restrictScalars (𝕜 := ℝ)).comp_of_eq h (by simp))

/-- The d-fold real characteristic projection of the physical, unramified F.
Its normalized initial polynomial is differentiated exactly d times even
though the sheet factorization and the analytic unit were obtained only
after t ↦ t^e. -/
theorem ramified_projected_profile {F u : ℂ × ℂ → ℂ} {e p : ℕ} (he : 0 < e)
    (hF : AnalyticAt ℂ F (0,0)) (hs : List (ℂ → ℂ)) (ha : ∀ h ∈ hs, AnalyticAt ℂ h 0)
    (hfac : (fun z : ℂ × ℂ => F (z.1^e,z.2)) =ᶠ[𝓝 (0,0)]
      (fun z => u z * (hs.map (fun h => z.2-h z.1)).prod))
    (hu : AnalyticAt ℂ u (0,0)) (hunit : u (0,0) ≠ 0)
    (b : ℕ → ℝ) (hp : e < p) (hb : ∀ j ≤ e, b j = 0) (cs : List ℝ)
    (hc : cs.length ≤ ((System.fromSheets hs ha).contactPacket (fun j => (b j:ℂ)) p).card) (v : ℝ) :
    let S := System.fromSheets hs ha
    let bc := fun j => (b j:ℂ)
    let k := S.chartWeight bc p - cs.length*p
    ∃ H : ℝ × ℝ → ℝ, AnalyticAt ℝ H (0,v) ∧
      Characteristic.Carries (realCenter b p) e p k v
        (Characteristic.directions (cs.map Characteristic.transDirection) (realInput F)) H ∧
      H (0,v) = iteratedDeriv cs.length
        (fun a : ℝ => (u (0,0) * (S.contactFace bc p).eval (a:ℂ)).re) v := by
  let S := System.fromSheets hs ha
  let bc := fun j => (b j:ℂ)
  let G := S.realProfile u b p
  let k := S.chartWeight bc p - cs.length*p
  have hweight : k+cs.length*p = S.chartWeight bc p := Nat.sub_add_cancel (S.packet_weight_le bc p cs.length hc)
  have hp0 := he.trans hp
  have hb0 : bc 0 = 0 := by simp [bc,hb 0 (Nat.zero_le _)]
  have phys (w : ℝ) := ramified_unit_chart hs ha hfac hu hunit bc hp0 hb0 (w:ℂ)
  have h0 (w : ℝ) : embedPair (0,w) = (0,(w:ℂ)) := by simp [embedPair]
  have haP (w : ℝ) : AnalyticAt ℝ embedPair (0,w) :=
    ((ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((ofRealCLM.analyticAt _).comp analyticAt_snd)
  have hGa : AnalyticAt ℝ G (0,v) := (reCLM.analyticAt _).comp
    (((phys v).2.1.restrictScalars (𝕜 := ℝ)).comp_of_eq (haP v) (h0 v))
  have hphys : Characteristic.Carries (realCenter b p) e p (S.chartWeight bc p) v (realInput F) G := by
    have hcont : Tendsto embedPair (𝓝 (0,v)) (𝓝 (0,(v:ℂ))) := h0 v ▸ (haP v).continuousAt.tendsto
    filter_upwards [hcont.eventually (phys v).2.2.2] with z hz
    intro _
    have hmap : (let w := Characteristic.polyChart (realCenter b p) e p z
      ((w.re:ℂ),(w.im:ℂ))) = chartMap e p bc (embedPair z) := by
      exact map_real_center e p b z
    simpa only [realInput,hmap,G,System.realProfile,embedPair,← Complex.ofReal_pow,Complex.re_ofReal_mul]
      using congrArg Complex.re hz
  let D := centerSlope b p e
  have hD := centerSlope_analytic b p e
  let H := Characteristic.derivedProfile e p D cs k G
  refine ⟨H,Characteristic.derivedProfile_analytic hGa hD _ _ _ _,?_,?_⟩
  · refine Characteristic.directions_normalized he hp hD
      (Eventually.of_forall (realCenter_deriv p e he hb)) hGa ?_ cs k ?_
    · have hc' : ContinuousAt (Characteristic.polyChart (realCenter b p) e p) (0,v) := by
        unfold Characteristic.polyChart realCenter
        fun_prop
      have ht : Characteristic.polyChart (realCenter b p) e p (0,v) = 0 := by
        have hzero : realCenter b p 0 = 0 := by
          obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
          simp [realCenter,Finset.sum_range_succ',pow_succ,hb 0 (Nat.zero_le _)]
        simp [Characteristic.polyChart,hzero,zero_pow he.ne',zero_pow hp0.ne']
      have hT : Tendsto (Characteristic.polyChart (realCenter b p) e p) (𝓝 (0,v)) (𝓝 0) := ht ▸ hc'.tendsto
      exact (hT.eventually (realInput_analytic hF).eventually_analyticAt).mono fun _ h _ => h
    · simpa only [hweight] using hphys
  · have hbnd := Characteristic.derivedProfile_boundary hp hD (centerSlope_zero p e hb) cs k hGa
    have hface : (fun w => G (0,w)) =
        fun a : ℝ => (u (0,0) * (S.contactFace bc p).eval (a:ℂ)).re := by
      funext w
      simpa only [G,System.realProfile,h0,eval_mul,eval_C] using congrArg Complex.re (phys w).2.2.1
    exact hbnd.trans (congrArg (fun g : ℝ → ℝ => iteratedDeriv cs.length g v) hface)

end MixedLoewner.PuiseuxSheets
