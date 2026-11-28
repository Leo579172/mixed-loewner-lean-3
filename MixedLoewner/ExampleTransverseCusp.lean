import MixedLoewner.PolynomialOperator
import MixedLoewner.TangentSectorRecovery
import MixedLoewner.Homotopy
import MixedLoewner.LaurentWinding

/-! A high tangent with no real punctured level branches. The first transverse
correction comes at radial offset two. The mixed output has index one. -/
noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace MixedLoewner.Examples.TransverseCusp
open Analytic CartesianPolynomial Characteristic PuiseuxSheets

def potential (z : ℂ) : ℝ := z.im^8+z.re^10

def field (z : ℂ) : ℂ := ⟨90*z.re^7,42*z.im^5⟩

theorem level_zero_iff (z : ℂ) : potential z=0 ↔ z=0 := by
  constructor
  · intro h
    change z.im^8+z.re^10=0 at h
    have h₁ : z.im^8=0 := by linarith [show 0≤z.re^10 by positivity,show 0≤z.im^8 by positivity]
    have h₂ : z.re^10=0 := by linarith
    exact Complex.ext (pow_eq_zero h₂) (pow_eq_zero h₁)
  · rintro rfl; norm_num [potential]

theorem pure_third_output : mixed [0,0,0] (asComplex potential)=field := by
  let ts : List (ℝ×ℕ×ℕ) := [(1,0,8),(1,10,0)]
  have hu : polynomialInput ts=potential := by funext z; simp [ts,polynomialInput,potential]
  rw [←hu,←value_lift,←mixedTerms_correct]
  funext z
  change value (mixedTerms [0,0,0] (lift ts)) z=_
  simp [ts,CartesianPolynomial.lift,mixedTerms,differentiate,value,term,xpos,ypos,field,Complex.mk_eq_add_mul_I]
  ring_nf
  norm_num [pow_succ,Complex.I_sq]

private def deform (s : ℝ) (z : ℂ) : ℂ :=
  ⟨((1-s)+s*90*z.re^6)*z.re,((1-s)+s*42*z.im^4)*z.im⟩

private theorem nonzero_deform {s : ℝ} (hs : s∈Icc (0:ℝ) 1) {z : ℂ} (hz : z≠0) : deform s z≠0 := by
  intro he
  have eqx := congrArg Complex.re he
  have eqy := congrArg Complex.im he
  change ((1-s)+s*90*z.re^6)*z.re=0 at eqx
  change ((1-s)+s*42*z.im^4)*z.im=0 at eqy
  have first : 0 ≤ 1-s := by linarith [hs.2]
  by_cases h : s=0
  · subst s
    exact hz (Complex.ext (by simpa using eqx) (by simpa using eqy))
  · have sp : 0<s := lt_of_le_of_ne hs.1 (Ne.symm h)
    have left : z.re=0 := by
      by_contra ne
      have hx : 0<z.re^6 := (by positivity)
      exact (mul_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos first (by positivity))) ne) eqx
    have right : z.im=0 := by
      by_contra ne
      have hy : 0<z.im^4 := (by positivity)
      exact (mul_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos first (by positivity))) ne) eqy
    exact hz (Complex.ext left right)

private theorem deform_one : deform 1=field := by
  funext z; apply Complex.ext <;> simp [deform,field] <;> ring

theorem isolated_output : IsolatedZero (mixed [0,0,0] (asComplex potential)) := by
  rw [pure_third_output]
  refine ⟨by apply Complex.ext <;> simp [field],1,zero_lt_one,?_⟩
  intro z hpos _
  rw [←deform_one]
  exact nonzero_deform ⟨zero_le_one,le_rfl⟩ (norm_pos_iff.mp hpos)

theorem exact_index : HasLocalIndex (mixed [0,0,0] (asComplex potential)) 1 := by
  rw [pure_third_output]
  refine ⟨1,zero_lt_one,?_⟩
  intro r hr _
  have hu : Continuous (Function.uncurry deform) := by
    unfold Function.uncurry deform
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hom := circleWinding_iff_of_homotopy (H:=deform) hr hu.continuousOn (fun s hs z hz =>
    nonzero_deform hs (by have h := mem_sphere_zero_iff_norm.mp hz; exact norm_pos_iff.mp (h.symm ▸ hr))) 1
  rw [deform_one] at hom
  apply hom.mp
  have eq : deform 0=(fun z : ℂ=>z) := by funext z; apply Complex.ext <;> simp [deform]
  rw [eq]
  simpa using circleWinding_zpow hr 1

/-- The exact normalized straight chart on the positive x-axis. Its intermediate
radial coefficient vanishes and the offset-two correction is nonreal. -/
theorem transverse_profile (ρ v : ℝ) :
    mixed [0,0,0] (asComplex potential) ⟨ρ,ρ*v⟩ =
      ((42*ρ^5:ℝ):ℂ)*I*((v^5:ℝ)-((15/7*ρ^2:ℝ):ℂ)*I) := by
  rw [pure_third_output]
  apply Complex.ext <;> simp only [field,mul_re,mul_im,Complex.sub_re,Complex.sub_im,I_re,I_im,ofReal_re,ofReal_im] <;> ring

private theorem shear_zero {τ : ℝ} {z : ℂ} (eq : tangentShear τ z=0) : z=0 := by
  have hy := congrArg Complex.im eq
  have hx := congrArg Complex.re eq
  simp at hy
  apply Complex.ext _ hy
  simpa [hy] using hx

/-- Any actual preparation of any rotated and sheared copy of this input
has zero real sheets on the distinguished axis. -/
theorem no_prepared_real_sheets {a : ℂ} (ha : a≠0) (τ : ℝ) (A : GermPair)
    (hi : realInput A.input =ᶠ[𝓝 0] rotInput a potential ∘ tangentShear τ) : A.axisRealCount=0 := by
  classical
  have ih : IsolatedZero (asComplex (rotInput a potential ∘ tangentShear τ)) := by
    refine ⟨by simp [asComplex,rotInput,potential],1,zero_lt_one,?_⟩
    intro z hz _ h
    change (↑(potential (a*tangentShear τ z)):ℂ)=0 at h
    have ez := (level_zero_iff _).mp (Complex.ofReal_eq_zero.mp h)
    exact (norm_pos_iff.mp hz) (shear_zero ((mul_eq_zero.mp ez).resolve_left ha))
  have iso : IsolatedZero (asComplex (realInput A.input)) :=
    (isolatedZero_congr_germ (hi.mono fun z e=>congrArg Complex.ofReal e)).mpr ih
  have ext : asComplex (realInput A.input) =ᶠ[𝓝 0] fun z => A.input ((z.re:ℂ),(z.im:ℂ)) := by
    have ct : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0,0)) :=
      Complex.continuous_re.continuousAt.tendsto.prodMk_nhds Complex.continuous_im.continuousAt.tendsto
    filter_upwards [ct.eventually A.realInputGerm] with z hz
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_not_mem
  intro i h
  have realSheet : A.P.system.realSheet i := (Finset.mem_filter.mp h).2
  have cap := A.P.real_multiplicity_le [] ext iso i realSheet
  have self : i∈A.P.system.identicalSheets i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  exact (Nat.not_lt_of_ge cap) (Finset.card_pos.mpr ⟨i,self⟩)

end MixedLoewner.Examples.TransverseCusp
