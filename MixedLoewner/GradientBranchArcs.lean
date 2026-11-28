import MixedLoewner.GradientBranchAngles

/-! A geometric enumeration of all half-branches of the original critical
level. Each branch has radius as its parameter; the open branches are
disjoint and real analytic, exhaust the level, and converge to the origin. -/
noncomputable section
open Complex Real Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

structure LevelHalfBranches (u : ℂ → ℝ) (count : ℕ) where
  radius : ℝ
  radius_pos : 0<radius
  arc : Fin count → ℝ → ℂ
  origin : ∀ i, arc i 0=0
  approaches : ∀ i, Tendsto (arc i) (𝓝[>] 0) (𝓝 0)
  regular : ∀ i, AnalyticOnNhd ℝ (arc i) (Ioo 0 radius)
  norm_eq : ∀ i r, r∈Ioo 0 radius → ‖arc i r‖=r
  level : ∀ i r, r∈Ioo 0 radius → u (arc i r)=u 0
  transverse : ∀ i r, r∈Ioo 0 radius → angularD u (arc i r)≠0
  exhausts : ∀ z : ℂ, ‖z‖∈Ioo 0 radius → u z=u 0 → ∃! i, arc i ‖z‖=z

/-- The strengthened one-factor bound is an equality. The 2b small-circle
points are realized by 2b disjoint analytic open arcs all the way to the
origin, for the original analytic potential. -/
theorem single_factor_half_branches {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {β : ℂ} (hb : ‖β‖<1)
    (hi : IsolatedZero (mixed [β] (asComplex u))) :
    ∃ b : ℕ, HasLocalIndex (mixed [β] (asComplex u)) ((b:ℤ)-1) ∧ Nonempty (LevelHalfBranches u (2*b)) := by
  classical
  obtain ⟨b,hk,R,hR,hlink⟩ := single_factor_exact_index hu hb hi
  obtain ⟨c,hc,seam⟩ := exists_nonzero_seam hu (isolated_gradient_of_single hb hi)
  obtain ⟨δ,hδ,hseam⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp seam)
  obtain ⟨η,hη,hreg⟩ := Metric.eventually_nhds_iff.mp hu.eventually_analyticAt
  let B := min R (min δ η)
  have Bp : 0<B := lt_min hR (lt_min hδ hη)
  let D := Ioo 0 B
  let W (r a : ℝ) := c*circleMap 0 r a
  have cn : c≠0 := by intro eq; simp [eq] at hc
  have normW (r a : ℝ) : ‖W r a‖=|r| := by simp [W,norm_mul,hc,norm_circleMap_zero]
  have control (r : ℝ) (hr : r∈D) : r<R ∧ r<δ ∧ r<η := by
    exact ⟨(lt_min_iff.mp hr.2).1,(lt_min_iff.mp (lt_min_iff.mp hr.2).2).1,(lt_min_iff.mp (lt_min_iff.mp hr.2).2).2⟩
  have allS (r : ℝ) (hr : r∈D) :
      ∃ S : Finset ℝ, (∀ x, x∈S ↔ x∈Ioo 0 (2*π) ∧ u (W r x)=u 0) ∧ S.card=2*b := by
    obtain ⟨X,mem,num,_⟩ := hlink r hr.1 (control r hr).1
    obtain ⟨S,memS,size⟩ := angular_section_fiber hc hr.1 X mem (hseam (y:=r) (by
      simpa [Real.dist_eq,abs_of_pos hr.1] using (control r hr).2.1) hr.1)
    exact ⟨S,memS,size.trans num⟩
  let S (r : ℝ) := if hr : r∈D then (allS r hr).choose else ∅
  have spec (r : ℝ) (hr : r∈D) : (∀ x, x∈S r ↔ x∈Ioo 0 (2*π) ∧ u (W r x)=u 0) ∧ (S r).card=2*b := by
    simpa [S,hr] using (allS r hr).choose_spec
  have trans (r : ℝ) (hr : r∈D) (t : ℝ) (uz : u (W r t)=u 0) : angularD u (W r t)≠0 := by
    obtain ⟨X,mem,_,H⟩ := hlink r hr.1 (control r hr).1
    exact H _ ((mem _).mpr ⟨by simp [mem_sphere,dist_zero_right,normW,abs_of_pos hr.1],uz⟩)
  have lift (r : ℝ) (hr : r∈D) (t : ℝ) (ht : t∈S r) :
      ∃ g : ℝ → ℝ, g r=t ∧ AnalyticAt ℝ g r ∧ ∀ᶠ x in 𝓝 r, g x∈S x := by
    obtain ⟨ht',uz⟩ := ((spec r hr).1 t).mp ht
    have au : AnalyticAt ℝ u (W r t) := hreg (by simpa [dist_zero_right,normW,abs_of_pos hr.1] using (control r hr).2.2)
    obtain ⟨g,gr,ga,eg⟩ := lift_angular_zero au uz (trans r hr t uz)
    have gn : ∀ᶠ x in 𝓝 r, g x∈Ioo 0 (2*π) :=
      ga.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds (gr ▸ ht'))
    refine ⟨g,gr,ga,?_⟩
    filter_upwards [eg,gn,isOpen_Ioo.mem_nhds hr] with x ex hx hD
    exact ((spec x hD).1 _).mpr ⟨hx,ex⟩
  obtain ⟨θ,hθ,orders⟩ := ordered_root_sections (D:=D) isOpen_Ioo S (2*b) (fun r hr => (spec r hr).2) lift
  let arc (i : Fin (2*b)) (r : ℝ) := W r (θ i r)
  have angle (r : ℝ) (hr : r∈D) (i : Fin (2*b)) :
      θ i r∈Ioo 0 (2*π) ∧ u (arc i r)=u 0 := by
    apply ((spec r hr).1 _).mp
    change θ i r ∈ (S r:Set ℝ); rw [← (orders r hr).2]; exact ⟨i,rfl⟩
  refine ⟨b,hk,⟨⟨B,Bp,arc,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i; simp [arc,W,circleMap_zero]
  · intro i
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [arc,normW,abs_zero] using ((_root_.continuous_abs.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0)).tendsto
  · intro i r hr
    have ca : AnalyticAt ℝ (fun s => Complex.exp ((θ i s:ℂ)*I)) r :=
      (analyticAt_cexp.restrictScalars (𝕜:=ℝ)).comp (((ofRealCLM.analyticAt _).comp (hθ i r hr)).mul analyticAt_const)
    simpa only [arc,W,circleMap_zero] using (analyticAt_const (v:=c)).fun_mul ((ofRealCLM.analyticAt r).fun_mul ca)
  · intro i r hr; simp [arc,normW,abs_of_pos hr.1]
  · intro i r hr; exact (angle r hr i).2
  · intro i r hr; exact trans r hr _ (angle r hr i).2
  · intro z hz uz
    have rev : c⁻¹*z∈sphere 0 |‖z‖| := by simp [mem_sphere,dist_zero_right,norm_mul,hc]
    rw [← image_circleMap_Ioc] at rev
    obtain ⟨t,ht,eq⟩ := rev
    have ez : W ‖z‖ t=z := by dsimp [W]; rw [eq,mul_inv_cancel_left₀ cn]
    have ht2 : t≠2*π := by
      rintro rfl
      have e : W ‖z‖ (2*π)=c*(‖z‖:ℝ) := by dsimp [W]; rw [(periodic_circleMap 0 _).eq]; simp [circleMap_zero]
      exact hseam (y:=‖z‖) (by simpa using (control ‖z‖ hz).2.1) hz.1 ((congrArg u e.symm).trans ((congrArg u ez).trans uz))
    have hit := ((spec ‖z‖ hz).1 t).mpr ⟨⟨ht.1,lt_of_le_of_ne ht.2 ht2⟩,(congrArg u ez).trans uz⟩
    change t∈(S ‖z‖:Set ℝ) at hit; rw [← (orders ‖z‖ hz).2] at hit
    obtain ⟨i,ei⟩ := hit
    change θ i ‖z‖=t at ei
    refine ⟨i,?_,?_⟩
    · change W ‖z‖ (θ i ‖z‖)=_; rw [ei,ez]
    · intro j ej
      apply (orders ‖z‖ hz).1.injective
      change θ j ‖z‖ = θ i ‖z‖
      rw [ei]
      have A := (angle ‖z‖ hz j).1
      exact injOn_circleMap_of_abs_sub_le' (c:=(0:ℂ)) hz.1.ne' (a:=0) (b:=2*π) (by simp)
        ⟨A.1.le,A.2⟩ ⟨ht.1.le,lt_of_le_of_ne ht.2 ht2⟩ (mul_left_cancel₀ cn (ej.trans ez.symm))

end MixedLoewner.Analytic.Gradient
