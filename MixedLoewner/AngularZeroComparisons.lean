import MixedLoewner.RealBoundaryWinding
import MixedLoewner.AngularBottom

/-! # Comparisons across an identically vanishing angular profile

These are identities for the actual displaced windings. A missing middle
profile costs no winding, and a missing lower profile makes every zero of
the middle profile give the full gain. -/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.HomogeneousBoundary

theorem ScalarJet.not_flat {h : ℝ → ℝ} {x : ℝ} (j : ScalarJet h x) :
    ¬h =ᶠ[𝓝 x] 0 := by
  intro e
  have positive := j.regular.continuousAt.eventually_ne j.nonzero
  obtain ⟨y,⟨⟨hy,hn⟩,he⟩,hgt⟩ := (((j.expansion.and positive).and e).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi x)) |>.and self_mem_nhdsWithin).exists
  exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (show x < y from hgt).ne')) hn)
    (hy.symm.trans he)

private def jet_of_product_germ {F H r : ℝ → ℝ} {x : ℝ} (h : ScalarJet H x)
    (hr : AnalyticAt ℝ r x) (nr : r x ≠ 0) (eg : F =ᶠ[𝓝 x] r*H) : ScalarJet F x where
  order := h.order
  unit := r*h.unit
  regular := hr.mul h.regular
  nonzero := mul_ne_zero nr h.nonzero
  expansion := by
    filter_upwards [eg,h.expansion] with y ey hy
    rw [ey,Pi.mul_apply,hy,Pi.mul_apply]; ring

/-- If the middle profile vanishes identically, F = −r H. Each true zero
of the two surviving profiles has the same order. -/
theorem zero_middle_comparison {F H r : ℝ → ℝ} (p : PeriodPair F 0) (q : PeriodPair 0 H)
    {j k : ℤ} (wp : p.Winds j) (wq : q.Winds k)
    (f₀ : F 0 ≠ 0) (f₁ : F (2*π) ≠ 0) (h₀ : H 0 ≠ 0) (h₁ : H (2*π) ≠ 0)
    (hr : AnalyticOnNhd ℝ r (Icc 0 (2*π))) (pos : ∀ t ∈ Icc 0 (2*π), 0 < r t)
    (rec : ∀ t ∈ Ioo 0 (2*π), F =ᶠ[𝓝 t] (-r)*H) : j=k := by
  obtain ⟨X,mX,eX⟩ := p.real_only wp f₀ f₁
  obtain ⟨Y,mY,eY⟩ := q.imag_only wq h₀ h₁
  have same : X=Y := by
    ext t
    rw [mX,mY]
    apply and_congr_right
    intro ht
    rw [(rec t ht).self_of_nhds,Pi.mul_apply,Pi.neg_apply,mul_eq_zero]
    simp [(pos t (Ioo_subset_Icc_self ht)).ne']
  subst Y
  have ords : ∀ t ∈ X, (scalarData F t).1=(scalarData H t).1 := by
    intro t ht
    have hi := ((mY t).mp ht).1
    have seg := Ioo_subset_Icc_self hi
    obtain ⟨h⟩ := local_jet_on_period q.real_analytic.2 ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,h₁⟩ t seg
    let f := jet_of_product_germ h (hr t seg).neg (neg_ne_zero.mpr (pos t seg).ne') (rec t hi)
    rw [h.data,f.data]; rfl
  have s : (∑ t ∈ X, ((scalarData F t).1:ℤ))=∑ t ∈ X, ((scalarData H t).1:ℤ) :=
    Finset.sum_congr rfl (fun t ht => by rw [ords t ht])
  rw [s] at eX
  omega

/-- The initial first-order formula, including an identically zero real
component. In that case the scalar ODE precludes any real input zero. -/
theorem bottom_winding_sum {F G a : ℝ → ℝ} (p : PeriodPair F G) {k : ℤ} (wp : p.Winds k)
    (g₀ : G 0 ≠ 0) (g₁ : G (2*π) ≠ 0) (active : F=0 ∨ ∃ t ∈ Icc 0 (2*π), F t ≠ 0)
    (ha : AnalyticOnNhd ℝ a (Icc 0 (2*π)))
    (rec : ∀ t ∈ Ioo 0 (2*π), F =ᶠ[𝓝 t] deriv G+a*G) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ G t=0) ∧
       2*k = ∑ t ∈ X, (2-(scalarData G t).1:ℤ) := by
  have germ {t : ℝ} (ht : t ∈ Ioo 0 (2*π)) :=
    local_jet_on_period p.real_analytic.2 ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,g₁⟩ t (Ioo_subset_Icc_self ht)
  rcases active with rfl|fn
  · obtain ⟨X,mX,eX⟩ := p.imag_only wp g₀ g₁
    have empty : X=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
      intro t ht
      obtain ⟨hi,hz⟩ := (mX t).mp ht
      obtain ⟨g⟩ := germ hi
      obtain ⟨f,_,_⟩ := bottom_scalarJet g hz (ha t (Ioo_subset_Icc_self hi)) (rec t hi)
      exact f.not_flat Filter.EventuallyEq.rfl)
    exact ⟨X,mX,by simpa [empty] using eX⟩
  · obtain ⟨X,mX,eX⟩ := p.upper_sum wp g₀ g₁ fn
    refine ⟨X,mX,eX.trans (Finset.sum_congr rfl ?_)⟩
    intro t ht
    obtain ⟨hi,hz⟩ := (mX t).mp ht
    obtain ⟨g⟩ := germ hi
    rw [bottom_upperContribution g hz (ha t (Ioo_subset_Icc_self hi)) (rec t hi),g.data]

/-- When H vanishes identically, the upper winding gains exactly one
turn at each distinct zero of G. -/
theorem zero_lower_comparison {F G a : ℝ → ℝ} (p : PeriodPair F G) (q : PeriodPair G 0)
    {j k : ℤ} (wp : p.Winds j) (wq : q.Winds k) (g₀ : G 0 ≠ 0) (g₁ : G (2*π) ≠ 0)
    (active : F=0 ∨ ∃ t ∈ Icc 0 (2*π), F t ≠ 0)
    (ha : AnalyticOnNhd ℝ a (Icc 0 (2*π)))
    (rec : ∀ t ∈ Ioo 0 (2*π), F =ᶠ[𝓝 t] deriv G+a*G) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ G t=0) ∧ j-k=X.card := by
  obtain ⟨X,mX,eX⟩ := bottom_winding_sum p wp g₀ g₁ active ha rec
  obtain ⟨Y,mY,eY⟩ := q.real_only wq g₀ g₁
  have same : X=Y := Finset.ext (fun t => (mX t).trans (mY t).symm)
  subst Y
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at eX
  exact ⟨X,mX,by omega⟩

/-- If the real component of the upper pair vanishes, the recurrence
makes the lower companion an oriented derivative at every middle zero.
Its local contribution is exactly minus the order of the middle zero. -/
theorem zero_upper_comparison {G H a r : ℝ → ℝ} (p : PeriodPair 0 G) (q : PeriodPair G H)
    {j k : ℤ} (wp : p.Winds j) (wq : q.Winds k) (g₀ : G 0 ≠ 0) (g₁ : G (2*π) ≠ 0)
    (hn : ∃ t ∈ Icc 0 (2*π), H t ≠ 0) (ha : AnalyticOnNhd ℝ a (Icc 0 (2*π)))
    (hr : AnalyticOnNhd ℝ r (Icc 0 (2*π))) (pos : ∀ t ∈ Icc 0 (2*π), 0 < r t)
    (rec : ∀ t ∈ Ioo 0 (2*π), r*H =ᶠ[𝓝 t] deriv G+a*G) :
    j=k ∧ ∀ t ∈ Ioo 0 (2*π), G t=0 → (scalarData H t).1+1=(scalarData G t).1 := by
  have localEq (t : ℝ) (ht : t ∈ Ioo 0 (2*π)) (hz : G t=0) :
      lowerContribution G H t = -((scalarData G t).1:ℤ) ∧ (scalarData H t).1+1=(scalarData G t).1 := by
    have seg := Ioo_subset_Icc_self ht
    obtain ⟨h⟩ := local_jet_on_period q.real_analytic.2 hn t seg
    obtain ⟨g⟩ := local_jet_on_period p.real_analytic.2 ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,g₁⟩ t seg
    obtain ⟨b,eo,eu⟩ := bottom_scalarJet g hz (ha t seg) (rec t ht)
    let v := jet_of_product_germ h (hr t seg) (pos t seg).ne' (F:=r*H) Filter.EventuallyEq.rfl
    obtain ⟨vo,vu⟩ := v.same b
    change h.order=b.order at vo
    change r t*h.unit t=b.unit t at vu
    rw [eu] at vu
    have oe : h.order+1=g.order := vo ▸ eo
    have hsgn : 0 < g.unit t * h.unit t := by
      apply (mul_pos_iff_of_pos_left (pos t seg)).mp
      rw [mul_left_comm,vu,mul_left_comm,← sq]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_ne_zero g.nonzero)
    unfold lowerContribution
    rw [h.data,g.data]
    refine ⟨?_,oe⟩
    change bottomTerm h.order g.order (g.unit t*h.unit t) = -(g.order:ℤ)
    have lt : h.order<g.order := by omega
    have par : (h.order+g.order)%2=1 := by omega
    simp only [bottomTerm,jump,if_pos lt,if_pos hsgn,if_pos par,min_eq_left lt.le]
    omega
  obtain ⟨X,mX,eX⟩ := p.imag_only wp g₀ g₁
  obtain ⟨Y,mY,eY⟩ := q.lower_sum wq g₀ g₁ hn
  have same : X=Y := Finset.ext (fun t => (mX t).trans (mY t).symm)
  subst Y
  have s : (∑ t ∈ X, lowerContribution G H t)=∑ t ∈ X, -((scalarData G t).1:ℤ) :=
    Finset.sum_congr rfl (fun t ht => (localEq t ((mX t).mp ht).1 ((mX t).mp ht).2).1)
  rw [s,Finset.sum_neg_distrib] at eY
  exact ⟨by omega,fun t ht hz => (localEq t ht hz).2⟩

end MixedLoewner.Crossings
