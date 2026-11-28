import MixedLoewner.TransverseNextJet

/-! # Stability of a transverse Newton edge

Terms with exponent pair strictly above the edge joining (0,n) and (j,0)
are little-o of the sum of the two endpoint magnitudes in the full real
chart. At a crossing of the real projection the same errors are little-o
of the radial endpoint, so the inward-root formula is stable. -/
noncomputable section
open Complex Set Metric Filter Asymptotics MixedLoewner.Crossings
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

def edgeSize (n j : ℕ) (v : ℝ×ℝ) : ℝ := |v.2|^n+|v.1|^j

/-- Strict weighted degree suffices uniformly along all approaches to
the origin, including curved approaches of arbitrary order. -/
theorem above_edge_littleO {n j i l : ℕ} (hn : 0<n) (hj : 0<j)
    (above : n*j<n*i+j*l) :
    (fun v : ℝ×ℝ => v.1^i*v.2^l) =o[𝓝 (0,0)] edgeSize n j := by
  apply isLittleO_iff.mpr
  intro ε hε
  let q := n*j
  have hq : q≠0 := Nat.mul_ne_zero hn.ne' hj.ne'
  have cont : Continuous (edgeSize n j) := by unfold edgeSize; fun_prop
  have base : edgeSize n j (0,0)=0 := by simp [edgeSize,hn.ne',hj.ne']
  have small : ∀ᶠ v in 𝓝 ((0,0):ℝ×ℝ), edgeSize n j v<min 1 (ε^q) :=
    cont.continuousAt.eventually_lt continuousAt_const (by rw [base]; exact lt_min zero_lt_one (pow_pos hε _))
  filter_upwards [small] with v hv
  let S := edgeSize n j v
  have xpos : 0≤|v.2|^n := by positivity
  have rpos : 0≤|v.1|^j := by positivity
  have xle : |v.2|^n≤S := le_add_of_nonneg_right rpos
  have rle : |v.1|^j≤S := le_add_of_nonneg_left xpos
  have s0 : 0≤S := xpos.trans xle
  have vpos : 0≤ ε*S := mul_nonneg hε.le s0
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg s0]
  change |v.1|^i*|v.2|^l ≤ ε*|S|
  rw [abs_of_nonneg s0]
  apply le_of_pow_le_pow_left₀ hq vpos
  calc
    (|v.1|^i*|v.2|^l)^q=(|v.1|^j)^(n*i)*(|v.2|^n)^(j*l) := by
      simp only [mul_pow,←pow_mul,q]
      congr 2 <;> ring
    _ ≤ S^(n*i)*S^(j*l) := mul_le_mul (pow_le_pow_left₀ rpos rle _)
      (pow_le_pow_left₀ xpos xle _) (pow_nonneg xpos _) (pow_nonneg s0 _)
    _ = S^(n*i+j*l) := (pow_add _ _ _).symm
    _ ≤ S^(q+1) := pow_le_pow_of_le_one s0 (hv.le.trans (min_le_left _ _)) above
    _ = S^q*S := pow_succ _ _
    _ ≤ S^q*ε^q := mul_le_mul_of_nonneg_left (hv.le.trans (min_le_right _ _)) (pow_nonneg s0 _)
    _ = (ε*S)^q := by rw [mul_pow,mul_comm]

/-- The coefficient of a Newton monomial may itself vary with both
variables, provided it stays bounded at the center. -/
theorem above_edge_term_littleO (A : ℝ×ℝ→ℂ) (ha : ContinuousAt A (0,0)) {n j i l : ℕ}
    (hn : 0<n) (hj : 0<j) (above : n*j<n*i+j*l) :
    (fun v : ℝ×ℝ => ((v.1^i*v.2^l : ℝ):ℂ)*A v) =o[𝓝 (0,0)] edgeSize n j := by
  have h := above_edge_littleO hn hj above
  rw [isLittleO_iff] at h ⊢
  intro ε hε
  let K := ‖A (0,0)‖+1
  have kp : 0<K := by dsimp [K]; positivity
  have b : ∀ᶠ v in 𝓝 ((0,0):ℝ×ℝ), ‖A v‖ < K := ha.norm.eventually_lt continuousAt_const (by dsimp [K]; linarith)
  filter_upwards [b,h (div_pos hε kp)] with v hK hv
  rw [norm_mul,Complex.norm_real]
  calc
    _ ≤ (ε/K*‖edgeSize n j v‖)*K := mul_le_mul hv hK.le (norm_nonneg _) (by positivity)
    _ = ε*‖edgeSize n j v‖ := by field_simp

private theorem sign_of_edge_error {t b : ℝ} (ht : 0<t) {x : ℝ} {a L E : ℂ}
    (ha : a.im≠0) (hs : L=(x:ℂ)+(t:ℂ)*a+E) (hz : L.re=0)
    (err : ‖E‖≤b*(|x|+t)) (eb : b≤1/2)
    (ec : 2*b*(|a.re|+1)≤|a.im|/2) (b0 : 0≤b) :
    (0<L.im ↔ 0<a.im) := by
  have zero := hz
  rw [hs] at zero
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at zero
  have xe : x= -(t*a.re+E.re) := by linarith
  have xb : |x|≤t*|a.re|+‖E‖ := by
    rw [xe,abs_neg]
    have bnd := abs_add_le (t*a.re) E.re
    rw [abs_mul,abs_of_pos ht] at bnd
    exact bnd.trans (add_le_add_left (Complex.abs_re_le_norm E) _)
  have gain : ‖E‖ ≤ b*(t*|a.re|+‖E‖+t) :=
    err.trans (mul_le_mul_of_nonneg_left (add_le_add_right xb _) b0)
  have small : ‖E‖≤t*|a.im|/2 := by
    have tbound := mul_le_mul_of_nonneg_left ec ht.le
    have absorb := mul_le_mul_of_nonneg_right eb (norm_nonneg E)
    nlinarith
  have val : L.im=t*a.im+E.im := by simp [hs,Complex.mul_im]
  have y := Complex.abs_im_le_norm E
  rw [val]
  rcases lt_or_gt_of_ne ha with neg|pos
  · rw [abs_of_neg neg] at small
    have ne := (le_abs_self E.im).trans (y.trans small)
    exact iff_of_false (not_lt.mpr (by nlinarith [mul_neg_of_pos_of_neg ht neg])) (not_lt.mpr neg.le)
  · rw [abs_of_pos pos] at small
    have ne := (neg_abs_le E.im).trans' (neg_le_neg (y.trans small))
    exact iff_of_true (by nlinarith [mul_pos ht pos]) pos

/-- An error little-o of the two endpoint magnitudes preserves the
exact companion sign at every nearby zero of the real projection. -/
theorem crossing_sign_of_edge_error (G : ℝ×ℝ→ℂ) {n j : ℕ} (b : ℂ) (hb : b.im≠0)
    (error : (fun v : ℝ×ℝ => G v - ((v.2^n:ℝ):ℂ) - ((v.1^j:ℝ):ℂ)*b)
      =o[𝓝 (0,0)] edgeSize n j) :
    ∃ δ : ℝ, 0<δ ∧ ∀ ρ x : ℝ, 0<ρ → ρ<δ → |x|<δ → (G (ρ,x)).re=0 →
      (0<(G (ρ,x)).im ↔ 0<b.im) := by
  let ε := min (1/2:ℝ) (|b.im|/(4*(|b.re|+1)))
  have den : 0<4*(|b.re|+1) := by positivity
  have eps : 0<ε := lt_min (by norm_num) (div_pos (abs_pos.mpr hb) den)
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp error eps)
  refine ⟨δ,hδ,?_⟩
  intro ρ x hρ hr hx zero
  have E := near (y:=(ρ,x)) (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hρ] using max_lt hr hx)
  have bnd : 2*ε*(|b.re|+1)≤|b.im|/2 := by
    have hh := (le_div_iff₀ den).mp (min_le_right (1/2:ℝ) (|b.im|/(4*(|b.re|+1))))
    dsimp [ε]
    nlinarith
  apply sign_of_edge_error (t:=ρ^j) (x:=x^n) (a:=b) (E:=G (ρ,x)-((x^n:ℝ):ℂ)-((ρ^j:ℝ):ℂ)*b)
    (pow_pos hρ _) hb (by ring) zero _ (min_le_left _ _) bnd eps.le
  simpa [ε,edgeSize,Real.norm_eq_abs,abs_of_pos hρ,abs_of_nonneg (by positivity : 0≤|x|^n+ρ^j)] using E

/-- For the actual analytic angular packet, the Newton edge controls the
inward count on every sufficiently small circle. The radial order j is arbitrary. -/
theorem inward_charge_of_transverse_edge {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z)=0)
    (first : ∃ z : ℂ, p e (fun _=>z)≠0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u∈boundaryRoots (initialAngular p e))
    (j : ℕ) (b : ℂ) (hb : b.im≠0)
    (err : let n := (initialAngular p e).roots.count u
           let c := angularLeading (initialAngular p e) e (slopeDirection u)
           (fun v : ℝ×ℝ => chartOutput p e (slopeDirection u) c v.1 v.2 -
             ((v.2^n:ℝ):ℂ) - ((v.1^j:ℝ):ℂ)*b) =o[𝓝 (0,0)] edgeSize n j) :
    let n := (initialAngular p e).roots.count u
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (n:ℤ)-2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ)
      = signedJump (decide (0<b.im)) ((-1:ℝ)^n) 1 := by
  apply inward_charge_of_crossing_sign hp lower first hi W hu
  simpa only [decide_eq_true_eq] using crossing_sign_of_edge_error _ b hb err

end MixedLoewner.Analytic
