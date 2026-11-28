import MixedLoewner.UpperAngularCoordinate
import MixedLoewner.EffectiveDegree
import MixedLoewner.PeriodPairGerms

/-! # The canonical upper winding of the first effective Taylor output

Its real trace is exactly the homogeneous Taylor output on the circle. The
open-disk count is its upper-parallel winding even when the trace vanishes
in a real direction. This winding bounds the index of the full analytic germ. -/
noncomputable section
open Set Complex Real Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

def effectiveAngleExtension (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (z : ℂ) : ℂ :=
  (anglePoint z)⁻¹^e * (initialAngular p e).eval (anglePoint z)

theorem effectiveAngleExtension_analytic (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (z : ℂ) :
    AnalyticAt ℂ (effectiveAngleExtension p e) z := by
  exact (((anglePoint_analytic z).inv (anglePoint_ne z)).pow e).mul
    ((polynomial_eval_analyticAt (initialAngular p e) _).comp (anglePoint_analytic z))

theorem effectiveAngleExtension_periodic (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) :
    Function.Periodic (effectiveAngleExtension p e) ((2*π:ℝ):ℂ) := by
  intro z
  have eq : anglePoint (z+((2*π:ℝ):ℂ)) = anglePoint z := by
    simp [anglePoint,add_mul,Complex.exp_add]
  simp only [effectiveAngleExtension,eq]

theorem effectiveAngleExtension_real (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (t : ℝ) :
    effectiveAngleExtension p e (t:ℂ) = p e (fun _ => circleMap 0 1 t) := by
  let w : ℂ := circleMap 0 1 t
  have ew : anglePoint (t:ℂ)=w := by simp [anglePoint,w,circleMap_zero]
  have n : w≠0 := ew ▸ anglePoint_ne _
  have norm : ‖w‖=1 := by simp [w]
  rw [diagonal_eq_realCoordinateForm]
  unfold effectiveAngleExtension initialAngular angularInitial
  rw [ew,eval_comp,eval_pow,eval_X,←realCoordinateForm_on_unit e _ norm,←mul_assoc,←mul_pow,inv_mul_cancel₀ n,one_pow,one_mul]

private theorem circleWinding_inverse {f : ℂ → ℂ} {r : ℝ} {k : ℤ} (hw : circleWinding f r k) :
    circleWinding (fun z => (f z)⁻¹) r (-k) := by
  obtain ⟨a,ca,ph,ei⟩ := hw
  refine ⟨-a,ca.neg,fun t ht => ?_,?_⟩
  · obtain ⟨hn,hf⟩ := ph t ht
    refine ⟨inv_ne_zero hn,?_⟩
    simp only [norm_inv,Complex.ofReal_inv,Pi.neg_apply,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    exact (congrArg Inv.inv hf).trans (mul_inv _ _)
  · simp only [Pi.neg_apply,Int.cast_neg,mul_neg]; linarith

theorem anglePoint_parallel_circle (t s : ℝ) :
    anglePoint ⟨t,s⟩ = circleMap 0 (Real.exp (-s)) t := by
  have eq : (⟨t,s⟩:ℂ)*I=(t:ℂ)*I+(-s:ℝ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [anglePoint,eq,Complex.exp_add,circleMap_zero,Complex.ofReal_exp,mul_comm]

theorem effectiveAngleExtension_winding {p : FormalMultilinearSeries ℝ ℂ ℂ} {e : ℕ}
    (first : ∃ z : ℂ, p e (fun _ => z)≠0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t => effectiveAngleExtension p e ⟨t,s⟩)
      ((enclosed (initialAngular p e) 1:ℤ)-e) := by
  let Q := initialAngular p e
  obtain ⟨W,_⟩ := exists_packetWindow Q (by norm_num : (0:ℝ)<1)
  have gap : ∀ᶠ s : ℝ in 𝓝 0, W.inner<Real.exp (-s) := by
    apply ContinuousAt.eventually_lt continuousAt_const (Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt)
    simpa using W.inner_lt
  filter_upwards [gap.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs (sp : 0<s)
  let r := Real.exp (-s)
  have rp : 0<r := Real.exp_pos _
  have r1 : r<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr sp)
  have cnt : enclosed Q r=enclosed Q 1 :=
    le_antisymm (enclosed_mono _ r1.le) (W.enclosed_eq ▸ enclosed_mono Q hs.le)
  have fw := polynomial_circle_winding Q rp (fun z hz n => by
    have h := W.open_gap z ((Polynomial.mem_roots (initialAngular_ne_zero first)).mpr n) (hz.trans_lt r1)
    linarith)
  have inv := circleWinding_inverse (circleWinding_zpow rp e)
  have pair := circleWinding_mul inv fw
  rw [cnt] at pair
  dsimp only [Q] at pair
  simp only [effectiveAngleExtension,anglePoint_parallel_circle,inv_pow]
  convert pair using 1 <;> first | rfl | omega

theorem index_ge_effective_upper_winding {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _ => z)=0)
    (first : ∃ z : ℂ, p e (fun _ => z)≠0) (hi : IsolatedZero f) {k w : ℤ} (hk : HasLocalIndex f k)
    (uw : ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t => effectiveAngleExtension p e ⟨t,s⟩) w) : w ≤ k := by
  obtain ⟨s,⟨a,ca,pa,ia⟩,⟨b,cb,pb,ib⟩⟩ := (uw.and (effectiveAngleExtension_winding first)).exists
  have he := Crossings.Lift.increment_unique two_pi_pos.le
    (⟨ca,pa⟩ : Crossings.Lift _ a 0 _) (⟨cb,pb⟩ : Crossings.Lift _ b 0 _)
  rw [ia,ib] at he
  have eq : w=(enclosed (initialAngular p e) 1:ℤ)-e := by exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' he
  exact eq ▸ (analytic_index_interval hp lo first hi hk).1

end MixedLoewner.Analytic
