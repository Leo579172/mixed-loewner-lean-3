import MixedLoewner.LowMultiplicityInput
import MixedLoewner.LowMultiplicityOutput

/-! The full low-multiplicity local replacement of §14.4. The fixed
interval is chosen before either perturbation parameter. First a polynomial
inhomogeneous perturbation resolves the output zero, preserving all lower
input jets; then an arbitrarily small analytic kernel perturbation splits
the input zero while preserving that resolved output exactly. Both actual
parameter families are jointly smooth, so compact cutoff annuli are handled
by sequential compact openness. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace MixedLoewner.AngularSubresultant

/-- Joint analyticity of the actual first perturbation, including parameter
zero. This supplies simultaneous C^j closeness for every finite j. -/
theorem particular_family_analytic (k : ℕ) {g : ℝ→ℝ}
    (hg : ∀x,AnalyticAt ℝ g x) (σ : ℝ) (p : ℝ×ℝ) :
    AnalyticAt ℝ (fun q : ℝ×ℝ=>g q.2+(σ*q.1)*polynomialParticular k q.2) p :=
  ((hg p.2).comp_of_eq analyticAt_snd rfl).add
    ((analyticAt_const.mul analyticAt_fst).mul
      ((polynomialParticular_analytic k p.2).comp_of_eq analyticAt_snd rfl))

/-- Fully constructed sequential local replacement when both input and
output vanish. It gives exact simple input and output zero counts on one
fixed interval, with all zeros inside its middle half. The second family
starts at the first perturbation and preserves its output for every value
of the second parameter. -/
theorem low_multiplicity_local_replacement {k m l : ℕ} (hmk : m≤k)
    {A : Row} (monic : A 0 0=1) (regular : RegularAt A 0) (bounded : Bounded A k)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A))
    {g : ℝ→ℝ} (hg : ∀x,AnalyticAt ℝ g x)
    (inputLow : ∀j<m,iteratedDeriv j g 0=0)
    (inputTop : iteratedDeriv m g 0≠0)
    (hl : 0<l)
    (outputLow : ∀j<l,iteratedDeriv j (applyRow k A g) 0=0)
    (outputTop : iteratedDeriv l (applyRow k A g) 0≠0)
    (rmax : ℝ) (hrmax : 0<rmax) :
    ∃σ : ℝ,(σ=1 ∨ σ=-1) ∧∃r,0<r ∧r<rmax ∧∃E,0<E ∧
      ∀η,0<η→η<E→∃(Z : Finset ℝ)(f : ℝ→ℝ→ℝ),
        Z.card=l%2 ∧(∀x∈Z,x∈Ioo (-r/2) (r/2)) ∧
        (∀p : ℝ×ℝ,AnalyticAt ℝ (fun q : ℝ×ℝ=>f q.1 q.2) p) ∧
        (∀x,f 0 x=g x+(σ*η)*polynomialParticular k x) ∧
        (∀ε,applyRow k A (f ε)=applyRow k A
          (fun x=>g x+(σ*η)*polynomialParticular k x)) ∧
        (∀ε x,x∈Icc (-r) r → (applyRow k A (f ε) x=0 ↔ x∈Z)) ∧
        (∀ε x,x∈Z → deriv (applyRow k A (f ε)) x≠0) ∧
        ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),∃S : Finset ℝ,
          S.card=m ∧(∀x∈S,x∈Ioo (-r/2) (r/2)) ∧
          (∀x,x∈S ↔ x∈Icc (-r) r ∧f ε x=0) ∧
          ∀x∈S,deriv (f ε) x≠0 := by
  have inputAnalytic : AnalyticAt ℝ (iteratedDeriv m g) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact (hg 0).iterated_deriv m
  obtain ⟨a,ha,away⟩ := Metric.eventually_nhds_iff.mp
    (inputAnalytic.continuousAt.eventually_ne inputTop)
  obtain ⟨σ,hσ,r,hr,hrcap,E0,hE0,resolve⟩ :=
    low_multiplicity_output_resolution monic regular hg hl outputLow outputTop
      (min rmax a) (lt_min hrmax ha)
  have hrmax' : r<rmax := lt_of_lt_of_le hrcap (min_le_left _ _)
  have hra : r<a := lt_of_lt_of_le hrcap (min_le_right _ _)
  let H := fun p : ℝ×ℝ=>g p.2+(σ*p.1)*polynomialParticular k p.2
  have smooth : ContDiff ℝ ∞ H :=
    contDiff_iff_contDiffAt.mpr (fun p=>(particular_family_analytic k hg σ p).contDiffAt)
  have centralTop (x : ℝ) (hx : x∈Icc (-r) r) : iteratedDeriv m g x≠0 := by
    apply away
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have preserveTop : ∀ᶠ η : ℝ in 𝓝 0,
      ∀x∈Icc (-r) r,iteratedDeriv m (fun y=>g y+(σ*η)*polynomialParticular k y) x≠0 := by
    apply compact_eventually_zero_free isCompact_Icc
      (fun _ _=>(smooth_spatial_jets smooth m).continuous.continuousAt)
    simpa only [H,mul_zero,zero_mul,add_zero] using centralTop
  obtain ⟨b,hb,keep⟩ := Metric.eventually_nhds_iff.mp preserveTop
  refine ⟨σ,hσ,r,hr,hrmax',min E0 b,lt_min hE0 hb,fun η hη hηE=>?_⟩
  have ηE0 : η<E0 := hηE.trans_le (min_le_left _ _)
  have ηb : η<b := hηE.trans_le (min_le_right _ _)
  have top := keep (show dist η (0:ℝ)<b by simpa only [Real.dist_eq,sub_zero,abs_of_pos hη] using ηb)
  obtain ⟨Z,cardZ,insideZ,zerosZ,simpleZ,_⟩ := resolve η hη ηE0
  have hgη (x : ℝ) : AnalyticAt ℝ (fun y=>g y+(σ*η)*polynomialParticular k y) x :=
    (hg x).add (analyticAt_const.mul (polynomialParticular_analytic k x))
  have lowη (j : ℕ) (hj : j<m) :
      iteratedDeriv j (fun y=>g y+(σ*η)*polynomialParticular k y) 0=0 := by
    rw [polynomialParticular_preserves_lower_jets (hg 0) (σ*η) j (hj.trans_le hmk)]
    exact inputLow j hj
  obtain ⟨f,joint,initial,output,roots⟩ :=
    exists_low_input_resolution_on hmk monic regular bounded dimension hgη lowη r hr top
  refine ⟨Z,f,cardZ,insideZ,joint,initial,output,?_,?_,roots⟩
  · intro ε x hx
    rw [output ε]
    exact zerosZ x hx
  · intro ε x hx
    rw [output ε]
    exact simpleZ x hx

/-- The same local input replacement when the original output is already
nonzero. There is no inhomogeneous step, and the genuine one-parameter
family starts at the original function itself. -/
theorem low_multiplicity_local_replacement_nonzero_output {k m : ℕ} (hmk : m≤k)
    {A : Row} (monic : A 0 0=1) (regular : RegularAt A 0) (bounded : Bounded A k)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A))
    {g : ℝ→ℝ} (hg : ∀x,AnalyticAt ℝ g x)
    (inputLow : ∀j<m,iteratedDeriv j g 0=0)
    (inputTop : iteratedDeriv m g 0≠0)
    (output : applyRow k A g 0≠0) (rmax : ℝ) (hrmax : 0<rmax) :
    ∃r,0<r ∧r<rmax ∧∃f : ℝ→ℝ→ℝ,
      (∀p : ℝ×ℝ,AnalyticAt ℝ (fun q : ℝ×ℝ=>f q.1 q.2) p) ∧
      (∀x,f 0 x=g x) ∧(∀ε,applyRow k A (f ε)=applyRow k A g) ∧
      (∀ε x,x∈Icc (-r) r → applyRow k A (f ε) x≠0) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),∃S : Finset ℝ,
        S.card=m ∧(∀x∈S,x∈Ioo (-r/2) (r/2)) ∧
        (∀x,x∈S ↔ x∈Icc (-r) r ∧f ε x=0) ∧
        ∀x∈S,deriv (f ε) x≠0 := by
  have inputAnalytic : AnalyticAt ℝ (iteratedDeriv m g) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact (hg 0).iterated_deriv m
  have outputAnalytic : AnalyticAt ℝ (applyRow k A g) 0 := by
    unfold applyRow
    apply Finset.analyticAt_sum
    intro j hj
    exact (regular j).mul (by rw [iteratedDeriv_eq_iterate]; exact (hg 0).iterated_deriv _)
  obtain ⟨a,ha,away⟩ := Metric.eventually_nhds_iff.mp
    ((inputAnalytic.continuousAt.eventually_ne inputTop).and
      (outputAnalytic.continuousAt.eventually_ne output))
  let r := min a rmax/2
  have hr : 0<r := by dsimp [r]; positivity
  have hra : r<a := by dsimp [r]; have := min_le_left a rmax; linarith
  have hrr : r<rmax := by dsimp [r]; have := min_le_right a rmax; linarith
  have facts (x : ℝ) (hx : x∈Icc (-r) r) :
      iteratedDeriv m g x≠0 ∧applyRow k A g x≠0 := by
    apply away
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨f,joint,initial,out,roots⟩ :=
    exists_low_input_resolution_on hmk monic regular bounded dimension hg inputLow r hr
      (fun x hx=>(facts x hx).1)
  refine ⟨r,hr,hrr,f,joint,initial,out,?_,roots⟩
  intro ε x hx
  rw [out ε]
  exact (facts x hx).2

end MixedLoewner.AngularSubresultant
