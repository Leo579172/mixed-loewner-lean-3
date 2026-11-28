import MixedLoewner.AnalyticBranchSupport
import MixedLoewner.RayBranchUniqueness
import MixedLoewner.ActualRayBranches

/-! # Independence of the choices in the branch number of Theorem B

Two transverse shears and two Puiseux preparations of the same rotated germ
give the same multiplicity-weighted number of real half-branches. Consequently
every admissible family computes the same total and the same number b(F).
-/

noncomputable section
open Filter Set Complex
open scoped Topology BigOperators
namespace MixedLoewner
open Analytic Characteristic SlopeOperator PuiseuxSheets

/-- The count on an oriented ray is independent of the transverse shear and
of the Puiseux factorization, including its ramification and indexing. -/
theorem HasRealRayCount.unique {F : ℂ → ℝ} {t : ℝ} {a b : ℕ}
    (ha : HasRealRayCount F t a) (hb : HasRealRayCount F t b) : a = b := by
  obtain ⟨τ, A, hA, rfl⟩ := ha
  obtain ⟨σ, C, hC, rfl⟩ := hb
  exact axisRealCount_eq_of_sheared_germs A C τ σ hA hC

/-- Any actual preparation computes the selected count. -/
theorem rayBranchCount_eq {F : ℂ → ℝ} {t : ℝ} {h : ℕ} (hh : HasRealRayCount F t h) :
    rayBranchCount F t = h := by
  classical
  have ex : ∃ n, HasRealRayCount F t n := ⟨h, hh⟩
  rw [rayBranchCount, dif_pos ex]
  exact HasRealRayCount.unique (Nat.find_spec ex) hh

/-- On every oriented ray of an effective input all transverse preparations
compute one and the same count. Existence holds in every effective degree. -/
theorem existsUnique_realRayCount {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hd : 0 < bs.length)
    (hb : ∀ β ∈ bs, ‖β‖ < 1) {n : ℕ} (he : EffectiveDegree p bs n)
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ) :
    ∃! h : ℕ, HasRealRayCount (effectiveInput U p n) t h := by
  have en := Nat.sub_add_cancel (effectiveDegree_output_order he).1
  obtain ⟨r, hr⟩ := exists_actual_ray_branches hp bs hd hb (n - bs.length) (en.symm ▸ he) hi
  have h := actualRayBranches_hasRealRayCount he hr t
  exact ⟨r t, h, fun _ h' => h'.unique h⟩

/-- Every admissible Puiseux family gives the same total for the effective input.
This identity also handles repeated real factors and different finite enumerations
of the tangent lines. -/
theorem totalRealHalfBranches_eq_of_preparation {U : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} {bs : List ℂ} {n : ℕ}
    (he : EffectiveDegree p bs n) {r : ℝ → ℕ}
    (hr : ActualRayBranches U p bs (n - bs.length) r) (T : Finset ℝ)
    (hT : ∀ t, t ∈ T ↔ t ∈ Ioc 0 Real.pi ∧ angularInput (p n) t = 0) :
    totalRealHalfBranches (effectiveInput U p n) = ∑ t ∈ T, ((r t : ℤ) + r (t + Real.pi)) := by
  rw [totalRealHalfBranches_eq_on_tangents he hr T hT]
  apply Finset.sum_congr rfl
  intro t _
  rw [rayBranchCount_eq (actualRayBranches_hasRealRayCount he hr t),
      rayBranchCount_eq (actualRayBranches_hasRealRayCount he hr (t + Real.pi))]

/-- An actual real sheet would give nonzero points of the real zero set
arbitrarily close to the origin. This rules out every real half-branch
when the effective input itself has an isolated zero. -/
theorem HasRealRayCount.eq_zero_of_isolatedZero {F : ℂ → ℝ} (hi : IsolatedZero (asComplex F))
    {t : ℝ} {h : ℕ} (hh : HasRealRayCount F t h) : h = 0 := by
  classical
  obtain ⟨τ,A,hA,rfl⟩ := hh
  change (A.P.system.realPacket 0 (A.P.e+1)).card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro i hi'
  have axis := (Finset.mem_filter.mp hi').1
  obtain ⟨g, hg, hy⟩ := A.P.axis_sheet_factor i axis
  let y := fun t : ℝ => (A.P.system.sheets.get i (t:ℂ)).re
  let point := fun t : ℝ => ((t^A.P.e:ℝ):ℂ) + (y t : ℂ)*Complex.I
  have y0 : y 0 = 0 := by
    change (A.P.system.sheets.get i ((0:ℝ):ℂ)).re = 0
    rw [hy]; simp
  have yc : ContinuousAt y 0 := by
    change ContinuousAt (fun t : ℝ => (A.P.system.sheets.get i (t:ℂ)).re) 0
    rw [funext hy]
    exact (continuousAt_id.pow _).mul hg.continuousAt
  have zero : point 0 = 0 := by simp [point, y0, A.P.positive.ne']
  have pc : ContinuousAt point 0 :=
    (continuous_ofReal.continuousAt.comp (continuousAt_id.pow _)).add
      ((continuous_ofReal.continuousAt.comp yc).mul continuousAt_const)
  have pt : Tendsto point (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero] using pc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have limp : Tendsto (fun s => angle t * tangentShear τ (point s)) (𝓝[>] 0) (𝓝 0) := by
    have lim : Tendsto (fun z : ℂ => angle t * tangentShear τ z) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero,mul_zero] using
        ((continuous_const.mul (tangentShear τ).continuous).continuousAt (x := (0:ℂ))).tendsto
    exact lim.comp pt
  obtain ⟨_, ε, hε, isolated⟩ := hi
  obtain ⟨R, hR, window⟩ := axis_window A
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hwin, hagree, hz⟩ := (hpos.and
    ((window R hR le_rfl).and ((pt.eventually hA).and
      (limp.eventually (Metric.ball_mem_nhds _ hε))))).exists
  have pos : 0 < s^A.P.e := pow_pos (show 0 < s from hs) _
  have coord : point s = ⟨s^A.P.e, y s⟩ := Complex.re_add_im (⟨s^A.P.e, y s⟩ : ℂ)
  have zeroIn := ((hwin (y s)).mp ⟨i,hi',rfl⟩).2
  rw [← coord] at zeroIn
  have npoint : tangentShear τ (point s) ≠ 0 := by
    intro heq
    have iy := congrArg Complex.im heq
    simp [tangentShear_apply, coord] at iy
    have ix := congrArg Complex.re heq
    simp [tangentShear_apply, coord, iy] at ix
    exact hs.ne' ix.1
  have angleNZ : angle t ≠ 0 := norm_ne_zero_iff.mp (by simp [angle_norm])
  have outside := isolated _ (norm_pos_iff.mpr (mul_ne_zero angleNZ npoint))
    (by simpa using hz)
  apply outside
  change ((F (angle t * (tangentShear τ (point s))) : ℝ) : ℂ) = 0
  exact_mod_cast hagree.symm.trans zeroIn


/-- The convention b(F) = 0 for an isolated real zero follows from the sheet
definition of the branch number. -/
theorem branchNumber_eq_zero_of_isolatedZero {F : ℂ → ℝ}
    (hi : IsolatedZero (asComplex F)) : branchNumber F = 0 := by
  classical
  have zero (t : ℝ) : rayBranchCount F t = 0 := by
    unfold rayBranchCount
    split_ifs with ex
    · exact HasRealRayCount.eq_zero_of_isolatedZero hi (Nat.find_spec ex)
    · rfl
  simp [branchNumber, totalRealHalfBranches, zero]

end MixedLoewner
