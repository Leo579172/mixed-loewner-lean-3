import MixedLoewner.BranchCountDefinitions
import MixedLoewner.BranchCountSum
import MixedLoewner.ShearRamification
import MixedLoewner.IntrinsicSheetOrder
import MixedLoewner.PhysicalAxisWindow

/-! # Uniqueness of the multiplicity-weighted real count at a tangent ray

Use the same physical vertical line in the two transverse preparations. Each
real sheet tangent to the ray crosses this line once. The ordinates coincide
because both preparations describe the same zero germ. At a repeated ordinate,
the number of coinciding sheets is the order of the *same physical restriction*
of that germ. Summing over the distinct ordinates compares the two counts. -/

noncomputable section
open Filter Set Complex Finset
open scoped Topology
namespace MixedLoewner.Characteristic
open PuiseuxSheets

private abbrev Labels (A : GermPair) := Fin A.P.system.sheets.length
private abbrev packet (A : GermPair) := A.P.system.realPacket 0 (A.P.e+1)
private abbrev ordinate (A : GermPair) (i : Labels A) (t : ℝ) :=
  (A.P.system.sheets.get i (t:ℂ)).re

/-- Local inverse parameters of the individual real sheets on a physical slice. -/
private structure Parameters (A : GermPair) (τ : ℝ) where
  atX : Labels A → ℝ → ℝ
  small : ∀ i ∈ packet A, Tendsto (atX i) (𝓝[>] 0) (𝓝[>] 0)
  right : ∀ i ∈ packet A, ∀ᶠ x : ℝ in 𝓝[>] 0,
    (atX i x)^A.P.e + τ * ordinate A i (atX i x) = x
  left : ∀ i ∈ packet A, ∀ᶠ t : ℝ in 𝓝[>] 0,
    atX i (t^A.P.e + τ * ordinate A i t) = t

private def parameters (A : GermPair) (τ : ℝ) : Parameters A τ := by
  classical
  let atX (i : Labels A) : ℝ → ℝ := if hi : i ∈ packet A then
    (A.P.exists_shear_parameter i (mem_filter.mp hi).1 τ).choose else 0
  refine ⟨atX, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [atX, dif_pos hi] using
      (A.P.exists_shear_parameter i (mem_filter.mp hi).1 τ).choose_spec.1
  · intro i hi
    simpa only [atX, dif_pos hi] using
      (A.P.exists_shear_parameter i (mem_filter.mp hi).1 τ).choose_spec.2.1
  · intro i hi
    simpa only [atX, dif_pos hi] using
      (A.P.exists_shear_parameter i (mem_filter.mp hi).1 τ).choose_spec.2.2

private abbrev Parameters.y {A : GermPair} {τ : ℝ} (p : Parameters A τ)
    (x : ℝ) (i : Labels A) := ordinate A i (p.atX i x)

private theorem Parameters.in_cone {A : GermPair} {τ : ℝ} (p : Parameters A τ)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i ∈ packet A, |p.y x i| < x * δ := by
  classical
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ packet A
  · have lim := (A.P.sheet_ordinate_ratio i (mem_filter.mp hi).1).comp (p.small i hi)
    let v (x : ℝ) := p.y x i / (p.atX i x)^A.P.e
    have hv : Tendsto v (𝓝[>] 0) (𝓝 0) := lim
    have hden : Tendsto (fun x => 1 + τ * v x) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hv.const_mul τ)
    have hr : Tendsto (fun x => v x / (1 + τ * v x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hv.div hden one_ne_zero
    have ratio : Tendsto (fun x => p.y x i / x) (𝓝[>] 0) (𝓝 0) := by
      apply hr.congr'
      filter_upwards [p.right i hi, (p.small i hi).eventually self_mem_nhdsWithin,
        self_mem_nhdsWithin] with x hx ht xpos
      have ht' := (pow_pos (show 0 < p.atX i x from ht) A.P.e).ne'
      have hx' := (show 0 < x from xpos).ne'
      have deneq : 1 + τ * v x = x / (p.atX i x)^A.P.e := by
        dsimp [v]; rw [eq_div_iff ht']; field_simp [ht']; linarith
      rw [deneq]
      dsimp [v]; field_simp
    have h := ratio.abs.eventually_lt_const (by simpa using hd : |(0:ℝ)| < δ)
    filter_upwards [h, self_mem_nhdsWithin] with x hx hp
    intro _
    have px : 0 < x := hp
    rw [abs_div, abs_of_pos px, div_lt_iff₀ px] at hx
    simpa [mul_comm] using hx
  · exact .of_forall fun _ h => (hi h).elim

private theorem Parameters.fibers {A : GermPair} {τ : ℝ} (p : Parameters A τ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i ∈ packet A,
      (packet A).filter (fun j => p.y x j = p.y x i) = A.P.system.identicalSheets i := by
  classical
  let S := A.P.system
  have left : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ packet A,
      p.atX j (t^A.P.e + τ * ordinate A j t) = t := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ packet A
    · exact (p.left j hj).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hj h).elim
  have right : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ j ∈ packet A,
      (p.atX j x)^A.P.e + τ * p.y x j = x ∧ 0 < p.atX j x := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ packet A
    · exact ((p.right j hj).and ((p.small j hj).eventually self_mem_nhdsWithin)).mono
        fun _ h _ => h
    · exact .of_forall fun _ h => (hj h).elim
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ packet A
  · filter_upwards [right, (p.small i hi).eventually (S.good_slices.and left)] with x hR hp
    intro _
    apply S.realPacket_fiber_eq_identicalSheets hi
    intro j hj
    constructor
    · intro eq
      have e : (p.atX j x)^A.P.e = (p.atX i x)^A.P.e := by
        linarith [((hR j hj).1), ((hR i hi).1), congrArg (τ * ·) eq]
      have same : p.atX j x = p.atX i x := by
        exact (pow_left_inj₀ (hR j hj).2.le (hR i hi).2.le A.P.positive.ne').mp e
      have re : ordinate A j (p.atX i x) = ordinate A i (p.atX i x) := by
        change ordinate A j (p.atX j x) = _ at eq
        rwa [same] at eq
      have him := ((hp.1.2 j).mpr (mem_filter.mp hj).2).trans
        ((hp.1.2 i).mpr (mem_filter.mp hi).2).symm
      exact (hp.1.1 j i).mp (Complex.ext re him)
    · intro co
      have re := congrArg Complex.re ((hp.1.1 j i).mpr co)
      have same := hp.2 j hj
      change p.atX j ((p.atX i x)^A.P.e + τ * ordinate A j (p.atX i x)) = p.atX i x at same
      change ordinate A j (p.atX i x) = ordinate A i (p.atX i x) at re
      rw [re, (hR i hi).1] at same
      change ordinate A j (p.atX j x) = _
      rw [same]; exact re
  · exact .of_forall fun _ h => (hi h).elim

private theorem Parameters.orders {A : GermPair} {τ : ℝ} (p : Parameters A τ)
    {F : ℂ → ℝ} (hA : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i ∈ packet A,
      RealOrderAt (fun y : ℝ => F ⟨x,y⟩) (A.P.system.identicalSheets i).card (p.y x i) := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ packet A
  · have zlim : Tendsto (fun t : ℝ => (⟨t^A.P.e, ordinate A i t⟩:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have htp : Tendsto (fun t : ℝ => t^A.P.e) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow A.P.positive.ne'] using
          ((continuousAt_id.pow A.P.e : ContinuousAt (fun t : ℝ => t^A.P.e) 0).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
      have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      have h0 : A.P.system.sheets.get i 0 = 0 := A.P.through_origin _ (List.get_mem A.P.roots i)
      have hs := (A.P.system.convergent i).analyticAt.continuousAt.tendsto.comp ht
      have hy : Tendsto (ordinate A i) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def,ordinate,h0,zero_re] using (continuous_re.continuousAt.tendsto.comp hs)
      simpa only [Complex.mk_eq_add_mul_I, ofReal_zero, zero_mul, add_zero] using
        htp.ofReal.add (hy.ofReal.mul_const I)
    filter_upwards [p.right i hi, (p.small i hi).eventually (A.axis_oblique_orders (-τ)),
      ((zlim.comp (p.small i hi)).eventually (eventually_eventually_nhds.mpr hA))] with x hR horder hlocal
    intro _
    let y₀ := p.y x i
    let t := p.atX i x
    obtain ⟨u,cu,un,hpow⟩ := horder i hi
    refine ⟨u,cu,un,?_⟩
    let line (v : ℝ) : ℂ := ⟨t^A.P.e+(-τ)*(v-y₀),v⟩
    have hc : Continuous line := by simp only [line, Complex.mk_eq_add_mul_I]; fun_prop
    have toward : Tendsto line (𝓝 y₀) (𝓝 (⟨t^A.P.e,y₀⟩:ℂ)) := by simpa [line] using (hc.tendsto y₀)
    filter_upwards [toward.eventually hlocal, hpow] with v hv ho
    change realInput A.input (line v) = F (tangentShear τ (line v)) at hv
    change realInput A.input (line v) = _ at ho
    have he : tangentShear τ (line v) = ⟨x,v⟩ := by
      rw [tangentShear_apply]; apply Complex.ext
      · change (t^A.P.e+(-τ)*(v-y₀)) + τ*v = x
        change t^A.P.e+τ*y₀ = x at hR
        linarith
      · simp [line]
    rw [he] at hv
    exact hv.symm.trans ho
  · exact .of_forall fun _ h => (hi h).elim

private theorem Parameters.image_subset {A B : GermPair} {τ σ : ℝ}
    (a : Parameters A τ) (b : Parameters B σ)
    {F : ℂ → ℝ} (ha : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hb : realInput B.input =ᶠ[𝓝 0] F ∘ tangentShear σ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (packet A).image (a.y x) ⊆ (packet B).image (b.y x) := by
  classical
  let Q (t : ℝ) := ∀ j ∈ packet B, b.atX j (t^B.P.e+σ*ordinate B j t)=t
  have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, Q t := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ packet B
    · exact (b.left j hj).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hj h).elim
  obtain ⟨δ,dp,cover⟩ := axis_physical_window B σ hb Q hq
  filter_upwards [cover δ dp le_rfl, a.in_cone δ dp, a.orders ha] with x hcov hcone horders
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have zero : F ⟨x,a.y x i⟩ = 0 := by
    obtain ⟨u,_,_,e⟩ := horders i hi
    have h := e.eq_of_nhds
    have hs : i ∈ A.P.system.identicalSheets i := by simp [System.identicalSheets]
    simpa [zero_pow (card_pos.mpr ⟨i,hs⟩).ne'] using h
  obtain ⟨t,_,hQ,ht,j,hj,hy⟩ := hcov (a.y x i) (hcone i hi) zero
  change ordinate B j t = a.y x i at hy
  have eq : t^B.P.e+σ*ordinate B j t = x := by rw [hy,ht]; ring
  have pick := hQ j hj
  rw [eq] at pick
  exact mem_image.mpr ⟨j,hj,by change ordinate B j (b.atX j x) = _; rw [pick]; exact hy⟩

/-- The real sheet count with multiplicity depends only on the real germ and the
oriented horizontal ray. Both preparations may choose the shear, factorization,
ramification and sheet labels independently. -/
theorem axisRealCount_eq_of_sheared_germs (A B : GermPair) (τ σ : ℝ)
    {F : ℂ → ℝ} (ha : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hb : realInput B.input =ᶠ[𝓝 0] F ∘ tangentShear σ) : A.axisRealCount = B.axisRealCount := by
  classical
  let a := parameters A τ
  let b := parameters B σ
  obtain ⟨x,ab,ba,fa,fb,oa,ob⟩ :=
    ((a.image_subset b ha hb).and ((b.image_subset a hb ha).and
      (a.fibers.and (b.fibers.and ((a.orders ha).and (b.orders hb)))))).exists
  apply Finset.card_eq_of_fiber_counts (ab.antisymm ba)
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,e⟩ := mem_image.mp (ab (mem_image.mpr ⟨i,hi,rfl⟩))
  rw [fa i hi, ← e, fb j hj]
  exact (oa i hi).unique (e ▸ ob j hj)

/-- Two witnesses for the same effective germ give the same count on every ray. -/
theorem actualRayBranches_unique {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    {l : List ℂ} {e : ℕ} {r s : ℝ → ℕ}
    (hr : ActualRayBranches U p l e r) (hs : ActualRayBranches U p l e s) : r = s := by
  funext t
  obtain ⟨τ,A,ha,_,ea⟩ := hr.2 t
  obtain ⟨σ,B,hb,_,eb⟩ := hs.2 t
  exact ea.symm.trans ((axisRealCount_eq_of_sheared_germs A B τ σ ha hb).trans eb)

end MixedLoewner.Characteristic
