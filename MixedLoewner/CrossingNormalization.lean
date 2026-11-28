import MixedLoewner.StraightRayIdentity

/-! # Characteristic component normalizations preserve straight-ray charge

The manuscript divides the transverse coefficient out of the complex
operator, scales its imaginary component by a positive number, and can add
a multiple of its real component to the imaginary one. A real transverse
coefficient can have either sign. These operations preserve the actual
crossing sum, including multiple contacts.
-/
noncomputable section
open Complex Set Filter MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Crossings

def componentChange (a b d : ℝ) (z : ℂ) : ℂ := ⟨a*z.re,b*z.re+d*z.im⟩

private theorem charge_positive {f : ℝ → ℂ} {x a d : ℝ} (b : ℝ → ℝ)
    (ha : 0<a) (hd : 0<d) (hx : (f x).re = 0) :
    crossingCharge (fun t => componentChange a (b t) d (f t)) x = crossingCharge f x := by
  have hpos (L : Filter ℝ) : (∀ᶠ t in L, 0 < a*(f t).re) ↔ (∀ᶠ t in L, 0 < (f t).re) :=
    eventually_congr (Eventually.of_forall fun t => mul_pos_iff_of_pos_left ha)
  unfold crossingCharge
  simp only [componentChange,hx,mul_zero,zero_add,mul_pos_iff_of_pos_left hd]
  by_cases hR : ∀ᶠ t in 𝓝[>] x, 0 < (f t).re <;> by_cases hL : ∀ᶠ t in 𝓝[<] x, 0 < (f t).re
  all_goals
    first | have hR' := (hpos _).mpr hR | have hR' := (hpos _).not.mpr hR
    first | have hL' := (hpos _).mpr hL | have hL' := (hpos _).not.mpr hL
    simp only [hR,hL,hR',hL',if_true,if_false]

private theorem jump_negated (s : Bool) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signedJump (!s) (-a) (-b) = signedJump s a b := by
  rcases lt_or_gt_of_ne ha with a'|a' <;> rcases lt_or_gt_of_ne hb with b'|b' <;> cases s <;>
    simp [signedJump,a',b',not_lt_of_gt a',not_lt_of_gt b']

theorem Segments.negate {f a b D} (h : Segments f a b D) :
    Segments (fun t => -f t) a b D := by
  induction h with
  | nil => exact .nil _
  | regular hab hbc hn _ ih =>
    exact .regular hab hbc (fun t ht => by simpa using hn t ht) ih
  | crossing hab hbc s hn ha hb _ ih =>
    have hc := Segments.crossing (f := fun t => -f t) hab hbc (!s)
      (fun t ht => by have ht' := hn t ht; cases s <;> simpa using ht')
      (by simpa using ha) (by simpa using hb) ih
    simpa only [Complex.neg_re,jump_negated s ha hb] using hc

theorem sum_crossings_negate (f : ℝ → ℂ) (S : Finset ℝ) {l r : ℝ} (hl : l ≤ r)
    (hc : ContinuousOn f (Icc l r)) (hn : ∀ x ∈ Icc l r, f x ≠ 0)
    (hL : (f l).re ≠ 0) (hR : (f r).re ≠ 0)
    (hs : ∀ x : ℝ, x ∈ S ↔ x ∈ Ioo l r ∧ (f x).re = 0) :
    ∑ x ∈ S, crossingCharge (fun t => -f t) x = ∑ x ∈ S, crossingCharge f x := by
  let g := fun t => -f t
  have hg : ContinuousOn g (Icc l r) := hc.neg
  have hng (x : ℝ) (hx : x ∈ Icc l r) : g x ≠ 0 := neg_ne_zero.mpr (hn x hx)
  have hl' : (g l).re ≠ 0 := by simpa [g] using hL
  have hr' : (g r).re ≠ 0 := by simpa [g] using hR
  have hgs (x : ℝ) : x ∈ S ↔ x ∈ Ioo l r ∧ (g x).re = 0 := by simpa [g] using hs x
  exact segments_homotopy (H := fun _ => g) hl (hg.comp continuous_snd.continuousOn (fun _ h => h.2))
    (fun _ _ => hng) (fun _ _ => hl') (fun _ _ => hr')
    (segments_of_finite_zeros g S hl hg hng hl' hr' hgs)
    (segments_of_finite_zeros f S hl hc hn hL hR hs).negate

/-- The real component may be scaled by either sign. Positive determinant
makes the companion scale have that same sign. The added multiple of the
real component can vary with t. -/
theorem sum_crossings_componentChange (f : ℝ → ℂ) (S : Finset ℝ) {l r : ℝ} (hl : l ≤ r)
    (hc : ContinuousOn f (Icc l r)) (hn : ∀ x ∈ Icc l r, f x ≠ 0)
    (hL : (f l).re ≠ 0) (hR : (f r).re ≠ 0)
    (hs : ∀ x : ℝ, x ∈ S ↔ x ∈ Ioo l r ∧ (f x).re = 0)
    {a d : ℝ} (had : 0 < a*d) (b : ℝ → ℝ) :
    ∑ x ∈ S, crossingCharge (fun t => componentChange a (b t) d (f t)) x =
      ∑ x ∈ S, crossingCharge f x := by
  rcases mul_pos_iff.mp had with ⟨ha,hd⟩|⟨ha,hd⟩
  · exact Finset.sum_congr rfl fun x hx => charge_positive b ha hd ((hs x).mp hx).2
  · trans ∑ x ∈ S, crossingCharge (fun t => -f t) x
    · have he : (fun t => componentChange a (b t) d (f t)) =
          fun t => componentChange (-a) (-b t) (-d) (-f t) := by
        funext t
        simp [componentChange]
      rw [he]
      exact Finset.sum_congr rfl fun x hx => charge_positive (fun t => -b t) (neg_pos.mpr ha) (neg_pos.mpr hd)
        (by simpa using ((hs x).mp hx).2)
    · exact sum_crossings_negate f S hl hc hn hL hR hs

end MixedLoewner.Crossings

namespace MixedLoewner.Analytic

/-- The same packet radius works simultaneously for all component changes
of positive determinant that preserve the real-projection zero line. -/
theorem normalized_straight_ray_packet {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count u
    let c := angularLeading (initialAngular p e) e (slopeDirection u)
    c ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∃ S : Finset ℝ, ∀ a d : ℝ, 0 < a*d → ∀ b : ℝ → ℝ,
        let g := fun t => componentChange a (b t) d (straightChart f e c u ρ t)
        (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t =
          (m:ℤ) - 2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad : ℤ) := by
  obtain ⟨c,r,rfl,hc,hr,hre,h⟩ := straight_ray_packet_with_coefficient hp lower first hi W hu hε
  refine ⟨hc,r,hr,hre,?_⟩
  filter_upwards [h] with ρ hh
  obtain ⟨hA,hL,hR,hn,S,hs,hD⟩ := hh
  refine ⟨S,fun a d had b => ⟨?_,?_⟩⟩
  · have ha : a ≠ 0 := by intro he; simp [he] at had
    intro t
    simpa [componentChange,ha] using hs t
  · exact (sum_crossings_componentChange _ _ (by linarith) hA.continuousOn hn hL hR hs had b).trans hD

/-- The intrinsic coefficient used for the target division is also the leading
coefficient on the Cartesian line through u of the first homogeneous term.
This permits direct comparison with the transverse characteristic symbol. -/
theorem angularLeading_cartesian {p : FormalMultilinearSeries ℝ ℂ ℂ} {e : ℕ}
    (hQ : initialAngular p e ≠ 0) {u : ℂ} (hu : ‖u‖ = 1) :
    let m := (initialAngular p e).roots.count u
    Tendsto (fun t : ℝ => p e (fun _ => u*(1+(t:ℂ)*I)) / (t:ℂ)^m) (𝓝[>] 0)
      (𝓝 (angularLeading (initialAngular p e) e (slopeDirection u))) := by
  let Q := initialAngular p e
  let h := slopeDirection u
  have hu0 : h 0 ≠ 0 := by intro he; change slopeDirection u 0 = 0 at he; rw [slopeDirection_zero] at he; simp [he] at hu
  obtain ⟨v,hv,_,hf⟩ := angular_chart_factor Q hQ e (slopeDirection_analytic u) (slopeDirection_deriv_ne hu) hu0
  have hcoef := angularLeading_eq_of_factor hv.continuousAt hf
  change Tendsto _ _ (𝓝 (angularLeading Q e h))
  rw [hcoef]
  let A (t : ℝ) := Real.sqrt (1+t^2)
  have hA : Continuous A := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hcv : ContinuousAt (fun t : ℝ => ((A t:ℝ):ℂ)^e*v (t:ℂ)) 0 :=
    ((Complex.continuous_ofReal.comp hA).pow e).continuousAt.mul
      (hv.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp))
  have ht : Tendsto (fun t : ℝ => ((A t:ℝ):ℂ)^e*v (t:ℂ)) (𝓝[>] 0) (𝓝 (v 0)) := by
    simpa [A] using hcv.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with t ht
  have ht0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have ha0 : (A t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hunit := slopeDirection_on_real hu t
  have hn : h (t:ℂ) ≠ 0 := by intro he; change ‖h t‖ = 1 at hunit; simp [he] at hunit
  have hgeom : (A t:ℂ)*h (t:ℂ) = u*(1+(t:ℂ)*I) := by
    dsimp only [h]
    rw [slopeDirection_cartesian]
    change _ * (u * (((1/A t : ℝ):ℂ) * _)) = _
    push_cast
    field_simp [ha0]
  have he := (realCoordinateForm_on_unit e (diagonalCoefficients (p e)) hunit).symm
  have he' : Q.eval (h t)/(h t)^e = realCoordinateForm e (diagonalCoefficients (p e)) (h t) := by
    apply (div_eq_iff (pow_ne_zero _ hn)).mpr
    simpa [Q,h,initialAngular,angularInitial,mul_comm] using he
  rw [←hgeom,diagonal_eq_realCoordinateForm,realCoordinateForm_scale,←he',hf]
  simp only [h,slopeDirection_zero]
  field_simp
  dsimp only [Q]
  ring

end MixedLoewner.Analytic
