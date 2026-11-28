import MixedLoewner.CharacteristicSectorTransfer
import MixedLoewner.AngularInputMultiplicity
import MixedLoewner.PhysicalRegularWinding

/-! The endpoints of a tilted transverse slice stay away from the real
projection zero set. The first nonzero real Taylor diagonal and a uniform
rescaling estimate cover every intermediate tilt. -/
noncomputable section
open Complex Real Polynomial Filter Set Metric Asymptotics
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator

def tiltVector (b s v : ℝ) : ℂ := ⟨1+s*b*v,v⟩

theorem tiltVector_cont (b : ℝ) : Continuous (fun w : ℝ×ℝ=>tiltVector b w.1 w.2) := by
  simp_rw [tiltVector,Complex.mk_eq_add_mul_I]; fun_prop

private theorem firstRealDiagonal {g : ℂ→ℝ} (hg : AnalyticAt ℝ g 0)
    (hn : ¬g =ᶠ[𝓝 0] 0) :
    ∃ (p : FormalMultilinearSeries ℝ ℂ ℝ) (m : ℕ), HasFPowerSeriesAt g p 0 ∧
      (∃ w, p m (fun _=>w)≠0) ∧ ∀ j<m, ∀ w, p j (fun _=>w)=0 := by
  classical
  obtain ⟨p,hp⟩ := hg
  have he : ∃ j : ℕ, ∃ w, p j (fun _=>w)≠0 := by
    by_contra nz
    push_neg at nz
    apply hn
    filter_upwards [hp.eventually_hasSum] with z hz
    simp only [nz,zero_add] at hz
    exact hz.unique hasSum_zero
  refine ⟨p,Nat.find he,hp,Nat.find_spec he,fun j hj w=>?_⟩
  exact Classical.byContradiction (fun non=>Nat.find_min he hj ⟨w,non⟩)

private theorem angular_ne_of_diag {m : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin m=>ℂ) ℝ)
    (hn : ∃ w, A (fun _=>w)≠0) : angularInput A≠0 := by
  obtain ⟨w,hw⟩ := hn
  intro h
  have hx := congrFun h w.arg
  change A (fun _=>angle w.arg)=0 at hx
  have sm := A.map_smul_univ (fun _=>‖w‖) (fun _=>angle w.arg)
  rw [hx,smul_zero] at sm
  have polar : ‖w‖ • angle w.arg=w := by
    rw [Complex.real_smul,angle_eq_circle,circleMap_zero,Complex.ofReal_one,one_mul,norm_mul_exp_arg_mul_I]
  exact hw (by simpa only [polar] using sm)

private theorem diagonal_clean {m : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin m=>ℂ) ℝ)
    (non : ∃ w, A (fun _=>w)≠0) (b : ℝ) :
    ∀ᶠ v : ℝ in 𝓝[≠] 0, ∀ s∈Icc (0:ℝ) 1, A (fun _=>tiltVector b s v)≠0 := by
  let Q := inputSlope A 1
  have one : angle 0=1 := by apply Complex.ext <;> simp [angle]
  have hQ : Q≠0 := by simpa only [Q,one] using inputSlope_ne_zero_of_angular A (angular_ne_of_diag A non) 0
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, Q.eval t≠0 := by
    have closed := ((finite_setOf_isRoot hQ).diff (t:={0})).isClosed
    have h₀ : (0:ℝ)∈({x : ℝ | Q.IsRoot x}\{0})ᶜ := by simp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds h₀),self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t h1 h2
    exact fun h=>h1 ⟨h,h2⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let η := min (1/(2*(|b|+1))) (δ/2)
  have hη : 0<η := lt_min (by positivity) (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hη),self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with v hv hv'
  have vab : |v|<η := by simpa [Real.dist_eq] using hv
  have vn : v≠0 := hv'
  intro s hs
  let a := 1+s*b*v
  have hbv : |b| * |v| < 1/2 := by
    have ss := (lt_div_iff₀ (by positivity : 0<2*(|b|+1))).mp (vab.trans_le (min_le_left _ _))
    nlinarith [abs_nonneg v]
  have est : |s*b*v|<1/2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hs.1]
    nlinarith [mul_le_mul_of_nonneg_right hs.2 (mul_nonneg (abs_nonneg b) (abs_nonneg v))]
  have apos : 1/2<a := by dsimp [a]; linarith [(abs_lt.mp est).1]
  have positive_a : 0<a := lt_trans (by norm_num : (0:ℝ)<1/2) apos
  have an : a≠0 := positive_a.ne'
  have vlow : |v/a|<δ := by
    rw [abs_div,abs_of_pos positive_a,div_lt_iff₀ positive_a]
    calc
      |v| < δ/2 := vab.trans_le (min_le_right _ _)
      _ = δ*(1/2) := by ring
      _ < δ*a := mul_lt_mul_of_pos_left apos hδ
  have qr : Q.eval (v/a)≠0 := by
    apply hb
    exact ⟨by simpa only [mem_ball,Real.dist_eq,sub_zero] using vlow, div_ne_zero vn an⟩
  let w : ℂ := ⟨1,v/a⟩
  have tg : tiltVector b s v=a • w := by
    apply Complex.ext <;> simp [tiltVector,w,a,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> field_simp [an] <;> ring
  have weight := A.map_smul_univ (fun _=>a) (fun _=>w)
  rw [tg,weight]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  apply mul_ne_zero (pow_ne_zero _ an)
  simpa only [Q,inputSlope_line,one_mul,w] using qr

/-- At each clean leading direction the rescaled Taylor field tends
uniformly locally in the direction as the positive scale tends to zero. -/
private theorem rescaled_nonzero {g : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt g p 0) {m : ℕ} (low : ∀j<m, ∀z, p j (fun _=>z)=0)
    {V : ℝ→ℂ} (cV : Continuous V) {s : ℝ} (hV : p m (fun _=>V s)≠0) :
    ∀ᶠ w : ℝ×ℝ in 𝓝 (0,s), 0<w.1 → g ((w.1:ℂ)*V w.2)≠0 := by
  let A (z : ℂ) := p m (fun _=>z)
  have partials (z : ℂ) : p.partialSum (m+1) z=A z := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi=>low i (Finset.mem_range.mp hi) z),zero_add]
  have big := hp.isBigO_sub_partialSum_pow (m+1)
  simp only [zero_add,partials] at big
  have rem : (fun z=>g z-A z) =o[𝓝 0] (fun z : ℂ=>‖z‖^m) := big.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self m))
  let x (w : ℝ×ℝ) := (w.1:ℂ)*V w.2
  have cx : Continuous x := (continuous_ofReal.comp continuous_fst).mul (cV.comp continuous_snd)
  have tx : Tendsto x (𝓝 (0,s)) (𝓝 0) := by simpa [x] using (cx.continuousAt (x:=(0,s))).tendsto
  have cA : Continuous A := (p m).cont.comp (continuous_pi fun _=>continuous_id)
  have T := ((rem.tendsto_div_nhds_zero.comp tx).mul (((cV.comp continuous_snd).norm.pow m).continuousAt (x:=(0,s))).tendsto).add
    ((cA.comp (cV.comp continuous_snd)).continuousAt (x:=(0,s))).tendsto
  simp only [zero_mul,zero_add,Function.comp_apply] at T
  filter_upwards [T.eventually_ne hV] with w hw hw'
  have scale : A (x w)=w.1^m*A (V w.2) := by
    have hh := (p m).map_smul_univ (fun _=>w.1) (fun _=>V w.2)
    simpa [x,A,Complex.real_smul,smul_eq_mul] using hh
  have nx : ‖x w‖=w.1*‖V w.2‖ := by simp [x,norm_mul,abs_of_pos hw']
  by_cases hv : V w.2=0
  · have hx0 : x w=0 := by simp [x,hv]
    by_cases mm : m=0
    · subst m
      intro e
      apply hw
      change (g (x w)-A (x w))/‖x w‖^0*‖V w.2‖^0+A (V w.2)=0
      rw [scale,e]; simp
    · exfalso
      apply hw
      change (g (x w)-A (x w))/‖x w‖^m*‖V w.2‖^m+A (V w.2)=0
      have a0 : A 0=0 := (p m).map_coord_zero ⟨0,Nat.pos_of_ne_zero mm⟩ rfl
      simp [hv,mm,a0]
  · intro e
    apply hw
    change (g (x w)-A (x w))/‖x w‖^m*‖V w.2‖^m+A (V w.2)=0
    rw [nx,scale,e,mul_pow]
    field_simp [hw'.ne',norm_ne_zero_iff.mpr hv]
    <;> ring

theorem sheared_endpoints {g : ℂ→ℝ} (hg : AnalyticAt ℝ g 0) (hn : ¬g =ᶠ[𝓝 0] 0) (b : ℝ) :
    ∀ᶠ v : ℝ in 𝓝[≠] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀s∈Icc (0:ℝ) 1, g ((ρ:ℂ)*tiltVector b s v)≠0 := by
  obtain ⟨p,m,hp,h1,low⟩ := firstRealDiagonal hg hn
  filter_upwards [diagonal_clean (p m) h1 b] with v hv
  have near : ∀ᶠ ρ : ℝ in 𝓝 0, ∀s∈Icc (0:ℝ) 1, 0<ρ → g ((ρ:ℂ)*tiltVector b s v)≠0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact rescaled_nonzero hp low ((tiltVector_cont b).comp (continuous_id.prodMk continuous_const)) (hv s hs)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ρ h hρ s hs
  exact h s hs hρ

end MixedLoewner.Characteristic
