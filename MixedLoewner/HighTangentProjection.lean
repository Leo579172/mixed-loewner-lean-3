import MixedLoewner.HighTangentSector

/-! At a high tangent the real characteristic projection is a nonzero
analytic germ. A normalized endpoint off the imaginary axis witnesses its
nonvanishing arbitrarily close to the origin. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator

theorem high_tangent_projection_nonflat {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e))
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i)))
    : ¬characteristicH D.c (rotInput (angle t) U) =ᶠ[𝓝 0] 0 := by
  let u := angle t
  let q := outputTaylor p bs
  let Q := initialAngular q e
  let m := (inputSlope (p (e+bs.length)) u).rootMultiplicity 0
  obtain ⟨mass,τ,ht,ph⟩ := output_tangent_contact bs hb e he t high.le
  change Q.roots.count u=m-bs.length at mass
  have hc : 0<Q.roots.count u := by rw [mass]; exact Nat.sub_pos_of_lt high
  have hu : u∈boundaryRoots Q := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hc),angle_norm t⟩
  obtain ⟨_,lower,first⟩ := effectiveDegree_output_order he
  have deg : e+bs.length-bs.length=e := by omega
  rw [deg] at lower
  have first' : ∃ z : ℂ, q e (fun _ => z) ≠ 0 :=
    (congrArg (fun n => ∃ z : ℂ, q n (fun _ => z) ≠ 0) deg).mp first
  have hphase : angularLeading Q e (slopeDirection u)=(τ:ℂ)*rotPrefactor bs u := by
    simpa only [rotPrefactor,mul_div_assoc] using ph
  intro flat
  obtain ⟨c,r,coef,hc,hr,_,hs⟩ := straight_ray_packet_with_coefficient
    (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs) lower first' hi W hu (ε:=1) zero_lt_one
  have hz : ∀ᶠ w : ℂ in 𝓝 0, AnalyticAt ℝ U (u*w) := by
    have ct : Continuous (fun v : ℂ=>u*v) := continuous_const.mul continuous_id
    exact ct.continuousAt.tendsto.eventually (by simpa only [mul_zero] using hp.analyticAt.eventually_analyticAt)
  obtain ⟨ρ,hρ,near,hpos⟩ := (hs.and ((eventually_sector_germ (hz.and flat) r).and self_mem_nhdsWithin)).exists
  let z := (⟨ρ,ρ*r⟩ : ℂ)
  have hnear := near r (right_mem_Icc.mpr (by linarith))
  have eq := characteristic_in_rotation bs hb (angle_norm t) D hnear.1
  have zp : (ρ:ℂ)*u*(1+(r:ℂ)*I)=u*z := by
    have zz : z=(ρ:ℂ)*(1+(r:ℂ)*I) := by apply Complex.ext <;> simp [z,mul_re,mul_im]
    rw [zz]; ring
  have hrpos : 0<ρ := hpos
  have hv : straightChart (mixed bs (asComplex U)) e c u ρ r =
      ((τ*ρ^e:ℝ):ℂ)⁻¹*((D.scale*characteristicY D.c D.w (rotInput u U) z:ℝ)*I) := by
    rw [straightChart,zp,eq]
    change rotPrefactor bs u * D.field (rotInput u U) z / (ρ:ℂ)^e / c = _
    rw [show c=(τ:ℂ)*rotPrefactor bs u from coef.trans hphase]
    have heq : characteristicH D.c (rotInput u U) z=0 := hnear.2
    simp only [CharacteristicData.field,heq,Complex.zero_re,Complex.ofReal_zero,zero_add,Complex.ofReal_mul,Complex.ofReal_pow]
    have nz : rotPrefactor bs u≠0 := rotPrefactor_ne bs hb (angle_norm t)
    field_simp [nz,Complex.ofReal_ne_zero.mpr ht,Complex.ofReal_ne_zero.mpr hrpos.ne']
    ring
  apply hρ.2.2.1
  rw [hv,←Complex.ofReal_inv]
  simp only [Complex.re_ofReal_mul,Complex.mul_I_re,Complex.ofReal_im,neg_zero,mul_zero]

/-- A nonflat directional derivative forces nonflatness of its potential,
including when the direction list is empty. -/
theorem nonflat_of_directions_nonflat {u : ℂ→ℝ} {vs : List ℂ}
    (hn : ¬directions vs u =ᶠ[𝓝 0] 0) : ¬u =ᶠ[𝓝 0] 0 := by
  intro flat
  apply hn
  clear hn
  have zero : directions vs (0 : ℂ→ℝ) = 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      change (fun z => fderiv ℝ (directions vs (0 : ℂ→ℝ)) z v)=0
      rw [ih]
      simp; rfl
  simpa only [zero] using directions_congr_germ flat vs

end MixedLoewner.Characteristic
