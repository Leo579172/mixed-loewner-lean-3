import MixedLoewner.BranchCountDefinitions
import MixedLoewner.GeneralBranchEndpoint

/-! # Genuine normalized input branches on the low and high half-rays -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open PuiseuxSheets Analytic SlopeOperator

open private weighted_rotated_preparation from MixedLoewner.AnalyticHigherExit
open private dirSet from MixedLoewner.CharacteristicWaves

/-- Preparing the rotated input against itself handles low rays even when
the original characteristic derivative vanishes as a germ. -/
theorem exists_actual_ray_branches {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (l : List ℂ) (hd : 0<l.length) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p l (e+l.length)) (hi : IsolatedZero (mixed l (asComplex U))) :
    ∃ r, ActualRayBranches U p l e r := by
  classical
  let M := e+l.length
  let V := U-p.partialSum M
  let q := p-PowerSeriesJet.truncate p M
  have hq : HasFPowerSeriesAt V q 0 := hp.sub (PowerSeriesJet.hasFPowerSeriesAt_partialSum p M)
  have top : q M=p M := by simp [q,PowerSeriesJet.truncate]
  have low (j : ℕ) (hj : j<M) (z : ℂ) : q j (fun _=>z)=0 := by simp [q,PowerSeriesJet.truncate,hj]
  let m (t : ℝ) := (inputSlope (p M) (angle t)).rootMultiplicity 0
  obtain ⟨old,hold⟩ := exists_raySheetCounts hp l hd hb e he hi
  have choices (t : ℝ) : ∃ n : ℕ, n≤m t ∧
      (l.length<m t → ∃ (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) l).get i)))
         (P : TangentSheetPreparation (rotInput (angle t) V) D.c (m t)),
         P.pair.P.system.chartWeight 0 P.pair.P.e=P.pair.P.e*M ∧ P.pair.axisRealCount=n) ∧
      ∃ (τ : ℝ) (A : GermPair), realInput A.input =ᶠ[𝓝 0] rotInput (angle t) V ∘ tangentShear τ ∧
        A.axisMass=m t ∧ A.axisRealCount=n := by
    by_cases high : l.length<m t
    · obtain ⟨D,P,weight,count⟩ := (hold t).2 high
      exact ⟨old t,(hold t).1,fun _=>⟨D,P,weight,count⟩,P.shear,P.pair,P.input_eq,P.mass_eq,count⟩
    · let v := angle t
      let L := (v • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
      let q' := q.compContinuousLinearMap L
      have hq' : HasFPowerSeriesAt (rotInput v V) q' 0 := taylor_linear_pullback hq L
      have pzero : inputSlope (q M) v≠0 := top ▸ inputSlope_ne_zero_of_angular _ (effective_input_angle_ne_zero he) _
      have nonflat : ¬rotInput v V =ᶠ[𝓝 0] 0 := by
        intro flat
        apply pzero
        apply Polynomial.funext
        intro a
        have diag := (hq'.congr flat).apply_eq_zero M (⟨1,a⟩:ℂ)
        simpa only [inputSlope_line,eval_zero] using diag
      let c : Fin 0→ℝ := Fin.elim0
      have empty : characteristicH c (rotInput v V)=rotInput v V := by simp [characteristicH,dirSet,directions]
      obtain ⟨τ,A,_,ia,_,mass,_⟩ := weighted_rotated_preparation hq M low v c pzero nonflat (by simpa only [empty] using nonflat)
      rw [top] at mass
      exact ⟨A.axisRealCount,(axisRealCount_le_mass A).trans_eq mass,fun h=>(high h).elim,τ,A,ia,mass,rfl⟩
  choose r h using choices
  exact ⟨r,(fun t=>⟨(h t).1,(h t).2.1⟩),fun t=>(h t).2.2⟩


/-- Section 6 for the original normalized analytic germ. The choice of honest
branch counts exists simultaneously on all rays, and each such choice satisfies
the bound, at the unique local index and every sufficiently small seam shift. -/
theorem branch_index_of_effective_degree
    (rows : ∀ d, 3≤d → PhysicalPrimitiveRowsAtOrder d)
    {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt U p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    {M : ℕ} (he : EffectiveDegree p (b::bs) M) (deg : 2*(b::bs).length-1≤M)
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) :
    let d := (b::bs).length
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex U)) k ∧
      (∃ r, ActualRayBranches U p (b::bs) (M-d) r) ∧
      ∀ r, ActualRayBranches U p (b::bs) (M-d) r → ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
        (∀ t, t∈T ↔ t∈Set.Ioo 0 Real.pi ∧ angularInput (p M) (t+s)=0) ∧
        ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+(d:ℤ)) := by
  let d := (b::bs).length
  have hd : 0<d := by simp [d]
  let e := M-d
  have eq : e+d=M := by change 2*d-1≤M at deg; dsimp [e]; omega
  have eff : EffectiveDegree p (b::bs) (e+d) := eq.symm ▸ he
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt (b::bs) hi
  refine ⟨k,hk,exists_actual_ray_branches hp (b::bs) hd hb e eff hi,?_⟩
  intro r rr
  have threshold : bs.length≤e := by
    have len : d=bs.length+1 := rfl
    change 2*d-1≤M at deg
    omega
  have all := branches_of_physical_primitive_rows rows hp b bs hb e threshold eff hi hk r rr.1
  filter_upwards [all] with s hs
  obtain ⟨T,mem,bd⟩ := hs
  refine ⟨T,fun t=>?_,bd⟩
  have same := congrArg (fun n => angularInput (p n) (t+s)) eq
  change angularInput (p (e+(b::bs).length)) (t+s)=angularInput (p M) (t+s) at same
  rw [←same]
  exact mem t

end MixedLoewner.Characteristic
