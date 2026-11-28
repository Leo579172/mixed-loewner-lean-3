import MixedLoewner.AngularSites

/-! The initial angular derivative pair contributes exactly the terminal
multiplicity correction in the displaced winding formula. -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.Crossings
open HomogeneousBoundary

/-- At an order-l zero of G, G′+aG has order l−1 and leading coefficient
l times the original one. Both the order and the unit are computed as germs. -/
theorem bottom_scalarJet {F G a : ℝ → ℝ} {t : ℝ} (g : ScalarJet G t) (gz : G t=0)
    (ha : AnalyticAt ℝ a t) (rec : F =ᶠ[𝓝 t] deriv G + a*G) :
    ∃ f : ScalarJet F t, f.order+1=g.order ∧ f.unit t = (g.order:ℝ)*g.unit t := by
  have ho : g.order ≠ 0 := by
    intro eq
    have hx := g.expansion.self_of_nhds; rw [eq,pow_zero,one_mul,gz] at hx
    exact g.nonzero hx.symm
  let m := g.order-1
  have em : m+1=g.order := by dsimp [m]; omega
  let u (x : ℝ) := (m+1:ℕ)*g.unit x+(x-t)*(deriv g.unit x+a x*g.unit x)
  have hu : AnalyticAt ℝ u t := by
    exact (analyticAt_const.fun_mul g.regular).fun_add
      ((analyticAt_id.fun_sub analyticAt_const).fun_mul (g.regular.deriv.fun_add (ha.fun_mul g.regular)))
  have hut : u t=(g.order:ℝ)*g.unit t := by simp [u,em]
  have hnu : u t≠0 := by rw [hut]; exact mul_ne_zero (Nat.cast_ne_zero.mpr ho) g.nonzero
  suffices hfun : ∀ᶠ x in 𝓝 t, F x=(x-t)^m * u x from ⟨⟨m,u,hu,hnu,hfun⟩,em,hut⟩
  have hG : G =ᶠ[𝓝 t] fun x => (x-t)^(m+1)*g.unit x := by simpa only [em] using g.expansion
  filter_upwards [rec,hG,hG.deriv,g.regular.eventually_analyticAt] with x hF hGx hD gu
  have hpow : HasDerivAt (fun x : ℝ => (x-t)^(m+1))
      ((m+1:ℕ)*(x-t)^m) x := by
    simpa using (((hasDerivAt_id x).sub_const t).pow (m+1))
  have hd := (hpow.mul gu.differentiableAt.hasDerivAt).deriv
  change F x = deriv G x + a x * G x at hF
  rw [hF,hD,hd,hGx]
  dsimp only [u]; rw [pow_succ]; ring

/-- Exact lower-endpoint term at a genuine zero of the terminal input. -/
theorem bottom_upperContribution {F G a : ℝ → ℝ} {t : ℝ} (g : ScalarJet G t) (gz : G t=0)
    (ha : AnalyticAt ℝ a t) (rec : F =ᶠ[𝓝 t] deriv G+a*G) :
    upperContribution F G t = 2 - (g.order:ℤ) := by
  obtain ⟨f,ef,hf⟩ := bottom_scalarJet g gz ha rec
  rw [upperContribution,g.data,f.data]
  change topTerm f.order g.order (g.unit t*f.unit t) = _
  have hlead : 0 < g.unit t*f.unit t := by
    rw [hf,mul_left_comm,← sq]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_ne_zero g.nonzero)
  rw [← ef]
  have hpos : 0 < ((f.order+1:ℕ):ℝ) := by positivity
  simpa only [topTerm,jump,if_pos hlead,if_pos hpos] using bottom_pair_credit f.order

/-- A term whose order is at least that of G cannot alter the leading
derivative in F=G′+aG−rho H. No positivity of rho is needed for this fact. -/
theorem exists_dominant_scalarJet {F G H a rho : ℝ → ℝ} {t : ℝ}
    (g : ScalarJet G t) (h : ScalarJet H t) (gz : G t=0)
    (ha : AnalyticAt ℝ a t) (hr : AnalyticAt ℝ rho t)
    (rec : F =ᶠ[𝓝 t] deriv G+a*G-rho*H) (cmp : g.order ≤ h.order) :
    ∃ f : ScalarJet F t, f.order+1=g.order ∧ f.unit t=(g.order:ℝ)*g.unit t := by
  obtain ⟨b,be,bu⟩ := bottom_scalarJet g gz ha (F:=deriv G+a*G) Filter.EventuallyEq.rfl
  let m := h.order-b.order
  have hm : m≠0 := by dsimp [m]; omega
  have es : h.order=b.order+m := by dsimp [m]; omega
  let v (x : ℝ) := b.unit x-rho x*((x-t)^m*h.unit x)
  have hv : AnalyticAt ℝ v t := b.regular.fun_sub (hr.fun_mul
    (((analyticAt_id.fun_sub analyticAt_const).pow m).fun_mul h.regular))
  have val : v t=b.unit t := by simp [v,hm]
  have e : ∀ᶠ x in 𝓝 t, F x=(x-t)^b.order * v x := by
    filter_upwards [rec,b.expansion,h.expansion] with x hx hb hH
    change F x=(deriv G+a*G) x-rho x*H x at hx
    rw [hx,hb,hH,es,pow_add]; dsimp [v]; ring
  let j : ScalarJet F t := ⟨b.order,v,hv,val ▸ b.nonzero,e⟩
  exact ⟨j,be,val.trans bu⟩

/-- A term whose order is at least that of G cannot alter the leading
derivative in F=G′+aG−rho H. No positivity of rho is needed for this fact. -/
theorem dominant_scalarJet {F G H a rho : ℝ → ℝ} {t : ℝ}
    (f : ScalarJet F t) (g : ScalarJet G t) (h : ScalarJet H t) (gz : G t=0)
    (ha : AnalyticAt ℝ a t) (hr : AnalyticAt ℝ rho t)
    (rec : F =ᶠ[𝓝 t] deriv G+a*G-rho*H) (cmp : g.order ≤ h.order) :
    f.order+1=g.order ∧ f.unit t=(g.order:ℝ)*g.unit t := by
  obtain ⟨j,ej,uj⟩ := exists_dominant_scalarJet g h gz ha hr rec cmp
  obtain ⟨e,u⟩ := f.same j
  exact ⟨e ▸ ej,u.trans uj⟩

end MixedLoewner.Crossings
