import MixedLoewner.AffineChartCharges
import MixedLoewner.SheetWindows

/-! # Identification of rank-zero signed terminals on prepared physical sheets -/
noncomputable section
open Complex Filter Set Metric Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic Crossings PolynomialSites

def GermPair.sliceField (A : GermPair) (Y : ℂ → ℝ) (t y : ℝ) : ℂ :=
  let w : ℂ := ⟨t^A.P.e,y⟩
  ⟨realInput A.output w, Y w⟩

theorem chart_spatial_point (B : ℝ → ℝ) (e p : ℕ) (t v : ℝ) :
    polyChart B e p (t,v) = (⟨t^e,B t+t^p*v⟩ : ℂ) := by
  apply Complex.ext <;> simp [polyChart,Complex.real_smul,←Complex.ofReal_pow]

def GermPair.Node.projectedProfile {A : GermPair} (x : A.Node) := A.Q.system.realProfile A.Q.unit x.b x.p

theorem GermPair.Node.projected_profile {A : GermPair} (x : A.Node) (a : ℝ) :
    AnalyticAt ℝ x.projectedProfile (0,a) ∧ x.projectedProfile (0,a) = (faceLevel x.g A.cs.length 0).eval a ∧
      Carries (realCenter x.b x.p) A.P.e x.p (A.Q.system.chartWeight x.bc x.p) a (realInput A.output) x.projectedProfile := by
  have ha := ramified_unit_chart A.Q.roots A.Q.analytic A.Q.factorization A.Q.analyticUnit A.Q.nonzeroUnit
    x.bc (A.P.positive.trans x.beyond) (by simp [GermPair.Node.bc,x.tangent 0 (Nat.zero_le _)]) (a:ℂ)
  have emb : AnalyticAt ℝ embedPair (0,a) :=
    ((ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((ofRealCLM.analyticAt _).comp analyticAt_snd)
  have h0 : embedPair (0,a)=(0,(a:ℂ)) := by simp [embedPair]
  have ag := (ha.2.1.restrictScalars (𝕜:=ℝ)).comp_of_eq emb h0
  have near := (h0 ▸ emb.continuousAt.tendsto).eventually ha.2.2.2
  refine ⟨(reCLM.analyticAt _).comp ag,?_,?_⟩
  · have hv : A.Q.system.unitChart A.Q.unit x.bc x.p (0,(a:ℂ)) =
        (C (A.Q.unit (0,0))*A.Q.system.contactFace x.bc x.p).eval (a:ℂ) := ha.2.2.1
    change (A.Q.system.unitChart A.Q.unit x.bc x.p (embedPair (0,a))).re = _
    rw [h0,hv,←x.projectedFace,eval_map]
    change (eval₂ ofRealHom (ofRealHom a) _).re=_
    rw [eval₂_at_apply]; simp [faceLevel]
  · filter_upwards [near] with z hz
    intro _
    change (A.output _).re=_
    rw [map_real_center,A.common]
    simpa only [projectedProfile,System.realProfile,embedPair,GermPair.Node.bc,←Complex.ofReal_pow,Complex.re_ofReal_mul] using congrArg Complex.re hz

/-- Field on a physical real slice of a prepared projection. -/
def PreparedGerm.cartesianSlice {F : ℂ × ℂ → ℂ} (W : PreparedGerm F) (Y : ℂ → ℝ) (t y : ℝ) : ℂ :=
  let z : ℂ := ⟨t^W.e,y⟩
  ⟨realInput F z,Y z⟩

theorem GermPair.cartesianSlice_eq (A : GermPair) (Y : ℂ → ℝ) (t : ℝ) :
    A.Q.cartesianSlice Y t = A.sliceField Y t := by
  funext y
  simp only [PreparedGerm.cartesianSlice,GermPair.sliceField,A.common]

/-- True child measure at the given limiting slope, on a fixed physical slice. -/
def PreparedGerm.childMeasure {F : ℂ × ℂ → ℂ} (W : PreparedGerm F) (b : ℕ → ℝ) (p : ℕ)
    (Y : ℂ → ℝ) (t a : ℝ) : ℤ :=
  ∑ i ∈ W.system.realPacket (nextCenter (fun j => (b j:ℂ)) p (a:ℂ)) (p+1),
    W.system.sliceWeight t (W.cartesianSlice Y t) i

theorem PreparedGerm.zero_terminal {F : ℂ × ℂ → ℂ} (W : PreparedGerm F) (b : ℕ → ℝ) {p : ℕ}
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0) (hp0 : 0<p) (hb : b 0=0)
    (P : ℝ[X]) (hP : P≠0) (H : ℝ×ℝ → ℝ) (K : ℕ)
    (proj : ∀ v : ℝ, AnalyticAt ℝ H (0,v) ∧ H (0,v)=P.eval v ∧ Carries (realCenter b p) W.e p K v (realInput F) H)
    (Y : ℂ → ℝ) (a : ℝ) (Z : ℝ × ℝ → ℝ) (k : ℕ) (hZ : AnalyticAt ℝ Z (0,a)) (hz : Z (0,a) ≠ 0)
    (hfit : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
        let w := polyChart (realCenter b p) W.e p z
        realInput F w = 0 → Y w = z.1^k*Z z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n : ℕ, n%2=P.rootMultiplicity a%2 →
      W.childMeasure b p Y t a = ChartAssembly.alternating n (posSign (unitValue P a)) (posSign (Z (0,a))) := by
  classical
  let B := realCenter b p
  let C := polyChart B W.e p
  have hpg : (fun w : ℝ => H (0,w)) =ᶠ[𝓝 a] P.eval :=
    Eventually.of_forall fun w => (proj w).2.1
  have range := zero_exit_profile (proj a).1 hZ P hP hpg hz
  obtain ⟨R,hR,window⟩ := W.child_chart_sites hreal b hp0 hb a
  let Fit (z : ℝ × ℝ) := 0<z.1 → realInput F (C z) = 0 → Y (C z) = z.1^k*Z z
  have hf : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), Fit z := hfit
  have hlocal : ∀ᶠ w in 𝓝 a, ∀ᶠ z in 𝓝 ((0,w):ℝ × ℝ), Fit z :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (eventually_eventually_nhds.mpr hf)
  obtain ⟨R',hR',hfor⟩ := Metric.eventually_nhds_iff.mp hlocal
  have near : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min R R' :=
    (eventually_lt_nhds (lt_min hR hR')).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδ',hpos⟩ := (range.and (near.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin))).exists
  let J := Icc (a-δ) (a+δ)
  have cf : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ J, Fit (t,v) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro v hv
    apply hfor
    rw [Real.dist_eq,abs_lt]
    have hl := (lt_min_iff.mp hδ').2
    constructor <;> linarith [hv.1,hv.2]
  let EqH (z : ℝ × ℝ) := 0<z.1 → realInput F (C z)=z.1^K*H z
  have ch : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ J, ∀ᶠ z in 𝓝 ((t,v):ℝ × ℝ), EqH z := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro v _
    exact eventually_eventually_nhds.mpr ((proj v).2.2)
  filter_upwards [hδ,window δ hpos (lt_min_iff.mp hδ').1.le,W.system.good_slices,
    nhdsWithin_le_nhds cf,nhdsWithin_le_nhds ch,self_mem_nhdsWithin] with t hs hw ht hf hH ht0
  have ht' : 0<t := ht0
  have htP := pow_pos ht' p
  let T (v : ℝ) := B t+t^p*v
  have hsur : Function.Surjective T := fun y => ⟨(y-B t)/t^p,by dsimp [T]; field_simp⟩
  have hinj : Function.Injective T := fun _ _ h => mul_left_cancel₀ htP.ne' (add_left_cancel h)
  have hw' (v : ℝ) := hw v
  obtain ⟨S,hS,hD⟩ := hs
  have hmem (v : ℝ) (hv : v ∈ J) : realInput F (C (t,v)) = t^K*H (t,v) :=
    (hH v hv).self_of_nhds ht'
  have hset : W.system.sliceSites (nextCenter (fun j => (b j:ℂ)) p (a:ℂ)) (p+1) t = S.image T := by
    ext y
    obtain ⟨v,rfl⟩ := hsur y
    rw [Finset.mem_image]
    have ie : (∃ w ∈ S, T w = T v) ↔ v ∈ S := ⟨fun ⟨w,hw,he⟩ => hinj he ▸ hw, fun hv => ⟨v,hv,rfl⟩⟩
    rw [ie,hS]
    apply (hw' v).trans
    apply and_congr_right
    intro hv
    change realInput F (C (t,v)) = 0 ↔ H (t,v)=0
    rw [hmem v (Ioo_subset_Icc_self hv)]
    simp [ht'.ne']
  have hsum := W.system.physical_sum ht (nextCenter (fun j => (b j:ℂ)) p (a:ℂ)) (p+1) (W.cartesianSlice Y t)
  rw [hset] at hsum
  have haff := sum_charges_affine (g:=W.cartesianSlice Y t) (f:=physicalPair H Z t) (b:=B t) htP S
    (pow_pos ht' K) (pow_pos ht' k) (fun v hv => ?_) (fun v hv => ?_)
  · intro n hn
    exact hsum.trans (haff.trans (hD n hn))
  · have h := (continuousAt_const.prodMk (continuousAt_id (x:=v))).tendsto.eventually
      (hH v (Ioo_subset_Icc_self ((hS v).mp hv).1))
    filter_upwards [h] with y hy
    simpa only [PreparedGerm.cartesianSlice,physicalPair,C,chart_spatial_point] using hy ht'
  · have hm := (hS v).mp hv
    have hvJ := Ioo_subset_Icc_self hm.1
    have hno : realInput F (C (t,v)) = 0 := by rw [hmem _ hvJ,show H (t,v)=0 from hm.2,mul_zero]
    have out := hf v hvJ ht' hno
    simpa only [PreparedGerm.cartesianSlice,physicalPair,C,chart_spatial_point] using out

/-- An analytic companion nonzero on the face turns the actual weighted sum
of sheet representatives into the alternating rank-zero terminal. Only its
physical values at projected zeros are supplied. -/
theorem GermPair.Node.spatial_zero_terminal (A : GermPair) (x : A.Node) (Y : ℂ → ℝ) (a : ℝ)
    (Z : ℝ × ℝ → ℝ) (k : ℕ) (hZ : AnalyticAt ℝ Z (0,a)) (hz : Z (0,a) ≠ 0)
    (hfit : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
        let w := polyChart (realCenter x.b x.p) A.P.e x.p z
        realInput A.output w = 0 → Y w = z.1^k*Z z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n : ℕ, n%2 = (faceLevel x.g A.cs.length 0).rootMultiplicity a%2 →
      x.charge (A.Q.system.sliceWeight t (A.sliceField Y t)) a =
      ChartAssembly.alternating n (posSign (unitValue (faceLevel x.g A.cs.length 0) a)) (posSign (Z (0,a))) := by
  let P := faceLevel x.g A.cs.length 0
  have hprof (v : ℝ) := x.projected_profile v
  have hc : ∀ v : ℝ, AnalyticAt ℝ x.projectedProfile (0,v) ∧ x.projectedProfile (0,v)=P.eval v ∧
      Carries (realCenter x.b x.p) A.Q.e x.p (A.Q.system.chartWeight x.bc x.p) v (realInput A.output) x.projectedProfile := by
    intro v; rw [←A.common]; exact hprof v
  have he := A.Q.zero_terminal x.b A.realOutputGerm (A.P.positive.trans x.beyond)
    (x.tangent 0 (Nat.zero_le _)) P (faceLevel_ne _ _ _ x.degree) x.projectedProfile _ hc Y a Z k hZ hz
    (by simpa only [←A.common] using hfit)
  simpa only [GermPair.Node.charge,PreparedGerm.childMeasure,GermPair.Node.bc,A.cartesianSlice_eq,P] using he

end MixedLoewner.PuiseuxSheets
