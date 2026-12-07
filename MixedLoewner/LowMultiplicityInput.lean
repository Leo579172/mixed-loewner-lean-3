import MixedLoewner.LowMultiplicityPerturbation
import MixedLoewner.ScaledRolleRootCount
import MixedLoewner.SimpleRealPolynomialProfile

/-! The kernel-preserving family in §14.4 resolves every input zero of
multiplicity at most the operator order into exactly that many simple
real zeros. Finite Rolle proves that none are missing from the scaled
chart or escaping within the fixed physical interval. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace MixedLoewner.AngularSubresultant

/-- An actual jointly analytic, output-preserving local input replacement.
The interval is fixed in advance, making it compatible with an earlier
resolution of the output zeros. -/
theorem exists_low_input_resolution_on {k m : ℕ} (hmk : m≤k)
    {A : Row} (monic : A 0 0=1) (regular : RegularAt A 0) (bounded : Bounded A k)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A))
    {g : ℝ→ℝ} (hg : ∀x,AnalyticAt ℝ g x)
    (low : ∀j<m,iteratedDeriv j g 0=0)
    (r : ℝ) (hr : 0<r)
    (top : ∀x∈Icc (-r) r,iteratedDeriv m g x≠0) :
    ∃ f : ℝ→ℝ→ℝ,
      (∀p : ℝ×ℝ,AnalyticAt ℝ (fun q : ℝ×ℝ=>f q.1 q.2) p) ∧
      (∀x,f 0 x=g x) ∧
      (∀ε,applyRow k A (f ε)=applyRow k A g) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∃S : Finset ℝ,
        S.card=m ∧ (∀x∈S,x∈Ioo (-r/2) (r/2)) ∧
        (∀x,x∈S ↔ x∈Icc (-r) r ∧ f ε x=0) ∧
        ∀x∈S,deriv (f ε) x≠0 := by
  let c := iteratedDeriv m g 0 / (m.factorial:ℝ)
  have cn : c≠0 := div_ne_zero
    (top 0 ⟨by linarith,hr.le⟩) (by exact_mod_cast Nat.factorial_ne_zero m)
  have value : iteratedDeriv m g 0=c*(m.factorial:ℝ) := by
    dsimp [c]
    exact (div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero m)).symm
  obtain ⟨P,hP,degree,L,hL,Z,hcard,zeros,inside,simple⟩ :=
    MixedLoewner.PolynomialModel.exists_simple_real_polynomial_profile m
  obtain ⟨f,G,hf,joint,output,initial,profile⟩ :=
    exists_low_multiplicity_kernel_split hmk monic regular bounded dimension hg low value P hP degree
  have smooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>f p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr (fun p=>(joint p).contDiffAt)
  have f0 : f 0=g := funext (fun x=>(initial x).2)
  refine ⟨f,joint,fun x=>congrFun f0 x,output,?_⟩
  apply MixedLoewner.Analytic.scaled_rolle_root_count f G m r L Z hr hL smooth
    (by simpa only [f0] using top) hcard (fun u _=>(profile u).1)
  · intro u
    rw [(profile u).2.1,mul_eq_zero]
    simp only [cn,false_or]
    exact ⟨fun hu=>⟨(abs_lt.mp (inside u hu)).imp le_of_lt le_of_lt,(zeros u).mp hu⟩,
      fun hu=>(zeros u).mpr hu.2⟩
  · intro u hu
    exact abs_lt.mp (inside u hu)
  · intro u hu
    have slice : (fun t=>G (0,t))=fun t=>c*P.eval t := funext (fun t=>(profile t).2.1)
    rw [←MixedLoewner.Analytic.spatial_deriv_of_analyticAt (profile u).1,slice]
    change deriv (fun t=>c*P.eval t) u≠0
    rw [(P.differentiableAt.hasDerivAt.const_mul c).deriv]
    exact mul_ne_zero cn (simple u hu)
  · intro u hu
    exact (profile u).2.2

end MixedLoewner.AngularSubresultant
