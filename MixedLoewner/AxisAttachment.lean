import MixedLoewner.SheetWindows
import MixedLoewner.SpatialZeroExit
import MixedLoewner.TotalRayCharge

/-! # Attaching the first high input chart to the straight tangent sector

The first node on the positive x axis contains exactly the sheets with zero
coefficients through physical slope order E. Its real projected points
exhaust all real zeros in a fixed small angular interval on each slice.
-/
noncomputable section
open Filter Set Complex Finset Polynomial
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open Crossings

def GermPair.axisMass (A : GermPair) := (A.P.system.contactPacket 0 (A.P.e+1)).card

def GermPair.axisRealCount (A : GermPair) := (A.P.system.realPacket 0 (A.P.e+1)).card

def GermPair.axisNode (A : GermPair) (h : A.cs.length < A.axisMass) : A.Node where
  b := 0
  p := A.P.e+1
  beyond := Nat.lt_succ_self _
  tangent := by simp
  mass := by simpa [GermPair.axisMass] using h

/-- The slope-zero multiplicity in the input's outer chart is exactly the
initial child mass. This identity counts complex sheets before restricting
the refined index estimate to the real input sheets. -/
theorem GermPair.axis_multiplicity (A : GermPair) :
    ∃ g : ℝ[X], g.map ofRealHom = C (A.P.unit (0,0))*A.P.system.contactFace 0 A.P.e ∧
      g.rootMultiplicity 0 = A.axisMass := by
  obtain ⟨g,hg,_⟩ := A.P.real_face A.realInputGerm (fun _ => 0) A.P.positive rfl
  have hc : (fun _ : ℕ => ((0:ℝ):ℂ)) = 0 := by ext; simp
  rw [hc] at hg
  refine ⟨g,hg,?_⟩
  have h := A.P.system.child_card 0 A.P.e (0:ℂ) A.P.nonzeroUnit
  rw [← hg] at h
  have he : nextCenter (0 : ℕ → ℂ) A.P.e 0 = 0 := by ext j; simp [nextCenter]
  rw [he] at h
  exact (eq_rootMultiplicity_map ofRealHom.injective (p := g) (0:ℝ)).trans h

theorem eventually_of_power {e : ℕ} (he : 0<e) (p : ℝ → Prop)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, p (t^e)) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, p ρ := by
  have heR : 0 < (e:ℝ) := by exact_mod_cast he
  let T (r : ℝ) := r^((e:ℝ)⁻¹)
  have ht : Tendsto T (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc := Real.continuousAt_rpow_const 0 ((e:ℝ)⁻¹) (Or.inr (inv_nonneg.mpr heR.le))
      simpa [T,Real.zero_rpow (inv_ne_zero heR.ne')] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.rpow_pos_of_pos (show 0<x from hx) _
  filter_upwards [ht.eventually h,self_mem_nhdsWithin] with r hr hp
  simpa [T,Real.rpow_inv_natCast_pow (show 0≤r from le_of_lt hp) he.ne'] using hr

/-- Exact identity for the charge of every sufficiently small angular
window. Y is any real companion field, and only the actual projected
component of the complex slice is used to locate its zero set. -/
theorem axis_sector_charge (A : GermPair) (h : A.cs.length < A.axisMass) (Y : ℂ → ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ t : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ => A.sliceField Y t (t^A.P.e*v)) δ =
        ∑ y ∈ A.Q.system.sliceSites (A.axisNode h).bc (A.axisNode h).p t, crossingCharge (A.sliceField Y t) y := by
  obtain ⟨R,hR,hw⟩ := A.Q.child_chart_sites A.realOutputGerm (fun _ => 0) A.Q.positive rfl 0
  refine ⟨R,hR,fun δ hδ hd => ?_⟩
  filter_upwards [hw δ hδ hd,self_mem_nhdsWithin] with t hw' ht
  let e := A.P.e
  let b := A.axisNode h
  let S := A.Q.system.sliceSites b.bc b.p t
  let g := A.sliceField Y t
  let T := S.image fun y : ℝ => y / t^e
  have hp := pow_pos (show 0<t from ht) e
  have hbc : b.bc = (0 : ℕ → ℂ) := by ext; simp [b,GermPair.axisNode,GermPair.Node.bc]
  have hout : nextCenter (fun _ : ℕ => ((0:ℝ):ℂ)) A.Q.e (0:ℂ) = 0 := by ext; simp [nextCenter]
  have hwv (v : ℝ) : t^e*v ∈ S ↔ v ∈ Ioo (-δ) δ ∧ (g (t^e*v)).re=0 := by
    change t^e*v ∈ A.Q.system.sliceSites b.bc b.p t ↔ _
    rw [hbc]
    have hn : nextCenter (fun _ : ℕ => (0:ℂ)) A.P.e (0:ℂ) = 0 := by ext; simp [nextCenter]
    simpa only [realCenter,mul_zero,Finset.sum_const_zero,zero_add,← A.common,zero_sub,
      ofReal_zero,hn,chart_spatial_point,GermPair.sliceField,g,b,GermPair.axisNode,e] using hw' v
  have hv (v : ℝ) : v ∈ T ↔ t^e*v ∈ S := by
    constructor
    · intro hmem
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
      simpa [mul_div_cancel₀ _ hp.ne'] using hy
    · intro hmem
      exact mem_image.mpr ⟨_,hmem,by field_simp⟩
  have hT : T.image (fun v : ℝ => t^e*v) = S := by
    ext y
    constructor
    · rintro hmem
      obtain ⟨v,hv',rfl⟩ := mem_image.mp hmem
      exact (hv v).mp hv'
    · intro hy
      refine mem_image.mpr ⟨y/t^e,mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
      field_simp
  apply Analytic.actual_chartCharge
  refine ⟨T,fun v => (hv v).trans (hwv v),?_⟩
  change ∑ v ∈ T, crossingCharge (fun s => g (t^e*s)) v = ∑ y ∈ S, crossingCharge g y
  rw [← hT,Finset.sum_image (fun i _ j _ hij => mul_left_cancel₀ hp.ne' hij)]
  exact Finset.sum_congr rfl (fun v _ => by simpa using crossingCharge_affine g 0 hp v)

end MixedLoewner.PuiseuxSheets
