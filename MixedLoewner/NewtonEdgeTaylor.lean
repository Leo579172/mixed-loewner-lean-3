import MixedLoewner.NewtonEdgeDominance
import MixedLoewner.HigherJetTangentRecovery

/-! # A finite strict Newton-edge criterion for an actual angular packet

For each intervening homogeneous Taylor coefficient only its angular
vanishing order at the chosen ray enters the criterion. -/
noncomputable section
open Complex Set Metric Filter Asymptotics
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

def strictAngularEdge (p : FormalMultilinearSeries ℝ ℂ ℂ) (e j : ℕ) (u : ℂ) : Prop :=
  let n := (initialAngular p e).roots.count u
  ∀ i : ℕ, 0 < i → i<j → initialAngular p (e+i)=0 ∨
    n*j<n*i+j*(initialAngular p (e+i)).roots.count u

private theorem vanishing_edge_factor {n j : ℕ} {a g : ℝ×ℝ→ℂ}
    (ha : Tendsto a (𝓝 (0,0)) (𝓝 0)) (bound : ∀ v, ‖g v‖≤edgeSize n j v) :
    (fun v=>g v*a v) =o[𝓝 (0,0)] edgeSize n j := by
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ha ε hε] with v hv
  rw [dist_zero_right] at hv
  rw [norm_mul,mul_comm]
  apply mul_le_mul hv.le ((bound v).trans (le_abs_self _)) (norm_nonneg _) hε.le

/-- Error estimate for the angular field itself, certified by the
multiplicities of its finitely many intervening Taylor polynomials. -/
theorem angular_strict_edge_error (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0<p.radius) (e j : ℕ)
    (hj : 0<j) {u : ℂ} (hun : ‖u‖=1) (hQ : initialAngular p e≠0)
    (hn : 0<(initialAngular p e).roots.count u) (inter : strictAngularEdge p e j u) :
    let n := (initialAngular p e).roots.count u
    let c := angularLeading (initialAngular p e) e (slopeDirection u)
    let b := higherRayCoefficient p e j u
    (fun v : ℝ×ℝ => chartOutput p e (slopeDirection u) c v.1 v.2 - ((v.2^n:ℝ):ℂ) -
      ((v.1^j:ℝ):ℂ)*b) =o[𝓝 (0,0)] edgeSize n j := by
  let n := (initialAngular p e).roots.count u
  let h := slopeDirection u
  let c := angularLeading (initialAngular p e) e h
  let b := higherRayCoefficient p e j u
  let F (i : ℕ) (v : ℝ×ℝ) := chartOutput p (e+i) h c v.1 v.2
  let T (i : ℕ) (v : ℝ×ℝ) := (v.1:ℂ)^i*F i v
  let X (v : ℝ×ℝ) := ((v.2^n:ℝ):ℂ)
  have un : u≠0 := norm_pos_iff.mp (hun.symm ▸ zero_lt_one)
  have xc : Tendsto (fun v : ℝ×ℝ => (v.2:ℂ)) (𝓝 (0,0)) (𝓝 0) := by
    simpa using (continuous_ofReal.comp continuous_snd).continuousAt (x:=((0,0):ℝ×ℝ)) |>.tendsto
  obtain ⟨A,ac,an,fac⟩ := angular_chart_factor _ hQ e (slopeDirection_analytic u)
    (slopeDirection_deriv_ne hun) (by simpa [slopeDirection_zero] using un)
  have ca : c=A 0 := angularLeading_eq_of_factor ac.continuousAt fac
  have cn : c≠0 := ca ▸ an
  have al : Tendsto (fun v : ℝ×ℝ=>A (v.2:ℂ)/c-1) (𝓝 (0,0)) (𝓝 0) := by
    simpa only [←ca,div_self cn,sub_self] using ((ac.continuousAt.tendsto.comp xc).div_const c).sub_const 1
  have init : (fun v=>F 0 v-X v-T 1 v) =o[𝓝 (0,0)] edgeSize n j := by
    have small := vanishing_edge_factor (g:=X) al (n:=n) (j:=j) (fun v=>by
      simp only [X,Complex.norm_real,Real.norm_eq_abs,abs_pow,edgeSize]
      exact le_add_of_nonneg_right (by positivity))
    refine small.congr' ?_ (EventuallyEq.rfl)
    filter_upwards [chartOutput_radial_step p hp e hun c] with v hv
    dsimp only [F,T,Nat.add_zero] at *
    rw [hv,fac,slopeDirection_zero]
    simp only [X,Complex.ofReal_pow,pow_one,n]
    ring
  have mid (i : ℕ) (ip : 0 < i) (ij : i<j) :
      (fun v=>T i v-T (i+1) v) =o[𝓝 (0,0)] edgeSize n j := by
    let Q := initialAngular p (e+i)
    let l := if Q=0 then n else Q.roots.count u
    have retain : Q=0 ∨ l≤Q.roots.count u := by
      by_cases hz : Q=0
      · exact Or.inl hz
      · exact Or.inr (by simp [l,hz])
    have strict : n*j<n*i+j*l := by
      rcases inter i ip ij with hz|order
      · change Q=0 at hz
        have hpos : 0<n*i := Nat.mul_pos hn ip
        rw [show l=n by simp [l,hz],Nat.mul_comm j n]
        omega
      · by_cases hz : Q=0
        · have hpos : 0<n*i := Nat.mul_pos hn ip
          rw [show l=n by simp [l,hz],Nat.mul_comm j n]; omega
        · simpa only [l,if_neg hz] using order
    obtain ⟨V,hV,form⟩ := slope_polynomial_contact_factor Q (e+i) l hun retain c
    let C (v : ℝ×ℝ) := V (v.2:ℂ)
    have Ccont : ContinuousAt C (0,0) := by
      exact hV.comp_of_eq (continuous_ofReal.comp continuous_snd).continuousAt (by simp)
    have small := above_edge_term_littleO C Ccont hn hj strict
    refine small.congr' ?_ EventuallyEq.rfl
    filter_upwards [chartOutput_radial_step p hp (e+i) hun c] with v hv
    change _= (v.1:ℂ)^i*(chartOutput p (e+i) h c v.1 v.2)-(v.1:ℂ)^(i+1)*F (i+1) v
    rw [hv,form]
    simp only [F,C,Complex.ofReal_mul,Complex.ofReal_pow,pow_succ (v.1:ℂ) i,Nat.add_assoc,h]
    ring
  have accum (k : ℕ) (kp : 0<k) (kj : k≤j) : (fun v=>F 0 v-X v-T k v) =o[𝓝 (0,0)] edgeSize n j := by
    induction k with
    | zero => omega
    | succ i ih =>
      by_cases eq : i=0
      · simpa [eq] using init
      · have prev := ih (Nat.pos_of_ne_zero eq) (by omega)
        exact (prev.add (mid i (Nat.pos_of_ne_zero eq) (by omega))).congr' (Eventually.of_forall (fun v=>by
          dsimp only; abel)) EventuallyEq.rfl
  have wlim : Tendsto (fun v : ℝ×ℝ => h (v.2:ℂ)) (𝓝 (0,0)) (𝓝 u) := by
    simpa [h,slopeDirection_zero] using ((slope_chart_continuous u).comp continuous_snd).continuousAt (x:=((0,0):ℝ×ℝ)) |>.tendsto
  have fl : Tendsto (F j) (𝓝 (0,0)) (𝓝 b) :=
    ((angular_slope_joint p hp (e+j) hun).div (wlim.pow _) (pow_ne_zero _ un)).div_const c
  have bl : Tendsto (fun v=> F j v-b) (𝓝 (0,0)) (𝓝 0) := by simpa using fl.sub_const b
  have fin := vanishing_edge_factor (g:=fun v : ℝ×ℝ=>(v.1:ℂ)^j) bl (n:=n) (j:=j) (fun v=>by
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,edgeSize]
    exact le_add_of_nonneg_left (by positivity))
  refine ((accum j hj le_rfl).add fin).congr' (Eventually.of_forall (fun v=>?_)) EventuallyEq.rfl
  change (F 0 v-X v-T j v)+(v.1:ℂ)^j*(F j v-b)=_
  change _=F 0 v-X v-((v.1^j:ℝ):ℂ)*b
  simp only [T,Complex.ofReal_pow]
  ring

/-- The Newton polygon strictly above one transverse edge determines the
exact inward count from finitely many homogeneous Taylor coefficients. -/
theorem strict_edge_charge_exact {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ i < e, ∀ z : ℂ, p i (fun _=>z)=0)
    (first : ∃ z : ℂ, p e (fun _=>z)≠0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u∈boundaryRoots (initialAngular p e))
    (j : ℕ) (hj : 0<j) (inter : strictAngularEdge p e j u)
    (ht : (higherRayCoefficient p e j u).im≠0) :
    let n := (initialAngular p e).roots.count u
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (n:ℤ)-2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) =
      Crossings.signedJump (decide (0<(higherRayCoefficient p e j u).im)) ((-1:ℝ)^n) 1 := by
  apply inward_charge_of_transverse_edge hp lower first hi W hu j (higherRayCoefficient p e j u) ht
  have npos : 0<(initialAngular p e).roots.count u :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
  exact angular_strict_edge_error p hp.radius_pos e j hj (W.root_mem hu).2 (initialAngular_ne_zero first) npos inter

end MixedLoewner.Analytic
