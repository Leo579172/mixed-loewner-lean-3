import MixedLoewner.CarryProfile
import MixedLoewner.SheetPartition

/-! # Projected face equality for two independently prepared analytic germs -/
noncomputable section
open Filter Polynomial Complex
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

/-- Pull back all roots and the joint unit to a further ramification. -/
def PreparedGerm.refinePower {F : ℂ × ℂ → ℂ} (P : PreparedGerm F) (m : ℕ) (hm : 0 < m) :
    PreparedGerm F where
  e := m*P.e
  positive := Nat.mul_pos hm P.positive
  roots := P.roots.map fun h t => h (t^m)
  analytic := by
    intro g hg
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
    exact (P.analytic h hh).comp_of_eq (analyticAt_id.pow m) (zero_pow hm.ne')
  through_origin := by
    intro g hg
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
    simpa [zero_pow hm.ne'] using P.through_origin h hh
  unit := fun z => P.unit (z.1^m,z.2)
  analyticUnit := P.analyticUnit.comp_of_eq ((analyticAt_fst.pow m).prod analyticAt_snd) (by simp [zero_pow hm.ne'])
  nonzeroUnit := by simpa [zero_pow hm.ne'] using P.nonzeroUnit
  factorization := by
    have h : Tendsto (fun z : ℂ × ℂ => (z.1^m,z.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by
      have hc : Continuous (fun z : ℂ × ℂ => (z.1^m,z.2)) := by fun_prop
      simpa [zero_pow hm.ne'] using (hc.continuousAt (x := (0,0))).tendsto
    filter_upwards [h.eventually P.factorization] with z hz
    simpa only [pow_mul,List.map_map,Function.comp_def] using hz

theorem common_germ_preparations {F H : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hH : AnalyticAt ℂ H (0,0)) (hrF : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z) = 0)
    (hrH : ¬ ∀ᶠ z : ℂ in 𝓝 0, H (0,z) = 0) :
    ∃ (P : PreparedGerm F) (Q : PreparedGerm H), P.e = Q.e := by
  let P := prepareGerm hF hrF
  let Q := prepareGerm hH hrH
  exact ⟨P.refinePower Q.e Q.positive,Q.refinePower P.e P.positive,Nat.mul_comm _ _⟩

private theorem real_polyChart_tends (e p : ℕ) (he : 0 < e) (hp : 0 < p) (b : ℕ → ℝ)
    (hb : b 0 = 0) (v : ℝ) :
    Tendsto (Characteristic.polyChart (realCenter b p) e p) (𝓝 (0,v)) (𝓝 0) := by
  have hC : Continuous (Characteristic.polyChart (realCenter b p) e p) := by
    unfold Characteristic.polyChart realCenter
    fun_prop
  have hB : realCenter b p 0 = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [realCenter,Finset.sum_range_succ',pow_succ,hb]
  simpa [Characteristic.polyChart,zero_pow he.ne',zero_pow hp.ne',hB] using (hC.continuousAt (x := (0,v))).tendsto

theorem System.contactFace_ne {f : ℂ → ℂ[X]} {n : ℕ} (S : System f n) (b : ℕ → ℂ) (p : ℕ) :
    S.contactFace b p ≠ 0 := mul_ne_zero (C_ne_zero.mpr (S.outsideConstant_ne b p))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)

/-- The real chart polynomial of the independently prepared output is the
actual derivative of the real chart polynomial of the input, including its
unit. Thus the projected roots in each child disk are counted by the
ordinary derivative polynomial's multiplicity there. -/
theorem joint_derivative_faces {F H : ℂ × ℂ → ℂ} (P : PreparedGerm F) (Q : PreparedGerm H)
    (ee : P.e = Q.e) (hF : AnalyticAt ℂ F (0,0)) (hH : AnalyticAt ℂ H (0,0))
    (hrealF : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im = 0)
    (hrealH : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (H (embedPair z)).im = 0)
    (b : ℕ → ℝ) {p : ℕ} (hp : P.e < p) (hb : ∀ j ≤ P.e, b j = 0) (cs : List ℝ)
    (heq : Characteristic.directions (cs.map Characteristic.transDirection) (realInput F) =ᶠ[𝓝 0] realInput H)
    (hd : cs.length < (P.system.contactPacket (fun j => (b j:ℂ)) p).card) :
    let bc := fun j => (b j:ℂ)
    ∃ g : ℝ[X],
      g.map ofRealHom = C (P.unit (0,0))*P.system.contactFace bc p ∧
      (derivative^[cs.length] g).map ofRealHom = C (Q.unit (0,0))*Q.system.contactFace bc p ∧
      g.natDegree = (P.system.contactPacket bc p).card ∧
      Q.system.chartWeight bc p = P.system.chartWeight bc p - cs.length*p := by
  let bc := fun j => (b j:ℂ)
  obtain ⟨g,hgi,hgd,hgr⟩ := P.real_rows hF hrealF b hp hb
  obtain ⟨q,hqi,_,hqr⟩ := Q.real_rows hH hrealH b (ee ▸ hp) (ee ▸ hb)
  have dpos : cs.length < g.natDegree := by simpa [hgd] using hd
  let k := P.system.chartWeight bc p - cs.length*p
  have h1 : Characteristic.PolynomialProfile (realCenter b p) P.e p (realInput H) k
      (derivative^[cs.length] g) := by
    intro v
    obtain ⟨G,hG,hc,h0⟩ := hgr cs dpos.le v
    refine ⟨G,hG.continuousAt,?_,h0⟩
    filter_upwards [hc,(real_polyChart_tends _ _ P.positive (P.positive.trans hp) b (hb 0 (Nat.zero_le _)) v).eventually heq]
      with z hz he
    intro ht
    exact he.symm.trans (hz ht)
  have h2 : Characteristic.PolynomialProfile (realCenter b p) P.e p (realInput H)
      (Q.system.chartWeight bc p) q := by
    intro v
    obtain ⟨G,hG,hc,h0⟩ := hqr [] (Nat.zero_le _) v
    exact ⟨G,hG.continuousAt,by simpa [ee,Characteristic.directions] using hc,by simpa using h0⟩
  have hqn : q ≠ 0 := by
    intro hz
    have hn := mul_ne_zero (C_ne_zero.mpr Q.nonzeroUnit) (Q.system.contactFace_ne bc p)
    exact hn (hqi.symm.trans (by simp [hz]))
  have hgn : derivative^[cs.length] g ≠ 0 := by
    have hd0 := PolynomialSites.faceLevel_ne g cs.length 0 dpos
    simpa [PolynomialSites.faceLevel] using hd0
  obtain ⟨hk,hq⟩ := Characteristic.polynomialProfile_unique h1 h2 hgn hqn
  exact ⟨g,hgi,hq ▸ hqi,hgd,hk.symm⟩

end MixedLoewner.PuiseuxSheets
