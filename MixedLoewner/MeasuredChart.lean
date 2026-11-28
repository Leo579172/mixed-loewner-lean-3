import MixedLoewner.SpatialZeroExit
import MixedLoewner.WholeSheetWindow

/-! # Moving charts for a prepared projection and a physical companion -/
noncomputable section
open Complex Polynomial Set Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic Crossings

/-- Only the projection is prepared. This includes packets that contain no
input sheet. The real coefficients specify the center below the current slope. -/
structure MeasuredChart where
  F : ℂ × ℂ → ℂ
  P : PreparedGerm F
  realGerm : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0
  b : ℕ → ℝ
  p : ℕ
  positive : 1<p
  tangent : b 0=0

namespace MeasuredChart
variable (D : MeasuredChart)
def bc (j : ℕ) : ℂ := D.b j
def B := realCenter D.b D.p
def chart := polyChart D.B D.P.e D.p
def H := D.P.system.realProfile D.P.unit D.b D.p
def K := D.P.system.chartWeight D.bc D.p
def face := (D.P.real_face D.realGerm D.b (by have := D.positive; omega : 0<D.p) D.tangent).choose

theorem face_map : D.face.map ofRealHom = C (D.P.unit (0,0))*D.P.system.contactFace D.bc D.p :=
  (D.P.real_face D.realGerm D.b (by have := D.positive; omega : 0<D.p) D.tangent).choose_spec.1

theorem face_ne : D.face≠0 := by
  have hn := mul_ne_zero (C_ne_zero.mpr D.P.nonzeroUnit) (D.P.system.contactFace_ne D.bc D.p)
  exact fun h => hn (D.face_map.symm.trans (by simp [h]))

theorem profile (a : ℝ) :
    AnalyticAt ℝ D.H (0,a) ∧ D.H (0,a) = D.face.eval a ∧ Carries D.B D.P.e D.p D.K a (realInput D.F) D.H := by
  have ha := ramified_unit_chart D.P.roots D.P.analytic D.P.factorization D.P.analyticUnit D.P.nonzeroUnit
    D.bc (by have := D.positive; omega : 0<D.p) (by simp [bc,D.tangent]) (a:ℂ)
  have emb : AnalyticAt ℝ embedPair (0,a) :=
    ((ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((ofRealCLM.analyticAt _).comp analyticAt_snd)
  have h0 : embedPair (0,a)=(0,(a:ℂ)) := by simp [embedPair]
  have ag := (ha.2.1.restrictScalars (𝕜:=ℝ)).comp_of_eq emb h0
  have near := (h0 ▸ emb.continuousAt.tendsto).eventually ha.2.2.2
  refine ⟨(reCLM.analyticAt _).comp ag,?_,?_⟩
  · change (D.P.system.unitChart D.P.unit D.bc D.p (embedPair (0,a))).re = _
    have v0 : D.P.system.unitChart D.P.unit D.bc D.p (0,(a:ℂ)) = (C (D.P.unit (0,0))*D.P.system.contactFace D.bc D.p).eval (a:ℂ) := ha.2.2.1
    rw [h0,v0,←D.face_map,eval_map]
    change (eval₂ ofRealHom (ofRealHom a) _).re=_
    rw [eval₂_at_apply]; rfl
  · filter_upwards [near] with z hz
    intro _
    change (D.F _).re=_
    unfold B
    rw [map_real_center]
    simpa only [H,K,System.realProfile,embedPair,bc,←Complex.ofReal_pow,Complex.re_ofReal_mul] using congrArg Complex.re hz

def field (Y : ℂ → ℝ) (t y : ℝ) : ℂ :=
  let w : ℂ := ⟨t^D.P.e,y⟩
  ⟨realInput D.F w,Y w⟩

def measure (Y : ℂ → ℝ) (t : ℝ) : ℤ :=
  ∑ i ∈ D.P.system.realPacket D.bc D.p, D.P.system.sliceWeight t (D.field Y t) i

/-- Physical agreement is needed only at projected zeros; rank shears can
therefore be added freely to a companion without changing the conclusion. -/
def Fits (Y : ℂ → ℝ) (Z : ℝ × ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ a : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → realInput D.F (D.chart z)=0 → Y (D.chart z) = z.1^k*Z z

theorem chart_tends (a : ℝ) : Tendsto D.chart (𝓝 (0,a)) (𝓝 0) := by
  have hp : 0<D.p := by have := D.positive; omega
  have hb : D.B 0=0 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [B,realCenter,hm,Finset.sum_range_succ',pow_succ,D.tangent]
  have hc : Continuous D.chart := by unfold chart polyChart B realCenter; fun_prop
  simpa [chart,polyChart,zero_pow hp.ne',zero_pow D.P.positive.ne',hb] using
    hc.continuousAt (x:=((0,a):ℝ×ℝ)) |>.tendsto

/-- Uniformly on a large fixed interval, the normalized chart has no common
zeros. Every finite signed sum over its projection zeros equals the actual
measured packet charge on this slice. -/
theorem measure_on_interval {Y : ℂ → ℝ} {Z : ℝ × ℝ → ℝ} {k : ℕ} (fit : D.Fits Y Z k)
    (hi : ∀ᶠ w : ℂ in 𝓝 0, w≠0 → realInput D.F w=0 → Y w≠0) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∀ v ∈ Icc (-R) R, physicalPair D.H Z t v ≠ 0) ∧
      ∀ S : Finset ℝ, (∀ v, v ∈ S ↔ v ∈ Ioo (-R) R ∧ D.H (t,v)=0) →
        D.measure Y t = ∑ a ∈ S, crossingCharge (physicalPair D.H Z t) a := by
  classical
  filter_upwards [D.P.packet_chart_sites D.realGerm D.b D.positive D.tangent] with R hwin
  let J := Icc (-R) R
  let Fix (z : ℝ×ℝ) := 0<z.1 → realInput D.F (D.chart z)=0 → Y (D.chart z)=z.1^k*Z z
  let EqH (z : ℝ×ℝ) := 0<z.1 → realInput D.F (D.chart z)=z.1^D.K*D.H z
  let Iso (z : ℝ×ℝ) := D.chart z≠0 → realInput D.F (D.chart z)=0 → Y (D.chart z)≠0
  have ch : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ J, ∀ᶠ z in 𝓝 ((t,v):ℝ×ℝ), EqH z :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => eventually_eventually_nhds.mpr (D.profile v).2.2
  have cf : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ J, Fix (t,v) ∧ Iso (t,v) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => (fit v).and ((D.chart_tends v).eventually hi)
  filter_upwards [hwin,nhdsWithin_le_nhds ch,nhdsWithin_le_nhds cf,D.P.system.good_slices,self_mem_nhdsWithin]
    with t win germ fit good ht
  have ht0 : 0<t := ht
  have hp := pow_pos ht0 D.p
  let T (v : ℝ) := D.B t+t^D.p*v
  have scaled (v : ℝ) (hv : v ∈ J) : realInput D.F (D.chart (t,v))=t^D.K*D.H (t,v) :=
    (germ v hv).self_of_nhds ht0
  have zero (v : ℝ) (hv : v∈J) : realInput D.F (D.chart (t,v))=0 ↔ D.H (t,v)=0 := by
    rw [scaled v hv]; simp [ht0.ne']
  constructor
  · intro v hv hbad
    have h1 : D.H (t,v)=0 := congrArg Complex.re hbad
    have h2 : Z (t,v)=0 := congrArg Complex.im hbad
    have h3 := (zero _ hv).mpr h1
    have hw : D.chart (t,v)≠0 := by
      rw [chart,chart_spatial_point]
      exact fun hh => (pow_ne_zero _ ht0.ne') (congrArg Complex.re hh)
    exact (fit v hv).2 hw h3 (by rw [(fit v hv).1 ht0 h3,h2,mul_zero])
  · intro S hS
    have setEq : D.P.system.sliceSites D.bc D.p t = S.image T := by
      ext y
      obtain ⟨v,rfl⟩ : ∃v,T v=y := ⟨(y-D.B t)/t^D.p,by dsimp [T]; field_simp⟩
      have hinj : Function.Injective T := fun _ _ h => mul_left_cancel₀ hp.ne' (add_left_cancel h)
      have e : (∃ w∈S,T w=T v) ↔ v∈S := ⟨fun ⟨w,hw,hh⟩ => hinj hh ▸ hw,fun hv => ⟨v,hv,rfl⟩⟩
      rw [Finset.mem_image,e,hS]
      apply (win v).trans
      exact and_congr_right fun hv => zero _ (Ioo_subset_Icc_self hv)
    have hs := D.P.system.physical_sum good D.bc D.p (D.field Y t)
    rw [setEq] at hs
    apply hs.trans
    apply sum_charges_affine (b:=D.B t) hp S (pow_pos ht0 D.K) (pow_pos ht0 k)
    · intro v hv
      have pull := (continuousAt_const.prodMk (continuousAt_id (x:=v))).tendsto.eventually
        (germ v (Ioo_subset_Icc_self ((hS v).mp hv).1))
      filter_upwards [pull] with u hu
      simpa only [field,physicalPair,chart,chart_spatial_point] using hu ht0
    · intro v hv
      have h := (hS v).mp hv
      have hj := Ioo_subset_Icc_self h.1
      simpa only [field,physicalPair,chart,chart_spatial_point] using (fit v hj).1 ht0 ((zero v hj).mpr h.2)

end MeasuredChart
end MixedLoewner.PuiseuxSheets
