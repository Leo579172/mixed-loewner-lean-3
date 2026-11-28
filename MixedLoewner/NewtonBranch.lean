import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

/-! # Analytic lifting of simple roots in weighted Newton charts

The implicit graph is constructed by inverting `(t,v) ↦ (t,F(t,v))` analytically.
The result applies over the real and complex numbers. -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.NewtonBranch

variable {K : Type*} [RCLike K]

private theorem form_on_pair (A : K × K →L[K] K) (x y : K) :
    A (x,y) = x*A (1,0) + y*A (0,1) := by
  have he : (x,y) = x • ((1,0) : K × K) + y • (0,1) := by ext <;> simp
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Near a simple vertical root the zero set of an analytic two-variable
function is exactly one analytic graph. -/
theorem analytic_implicit_branch {F : K × K → K} {b : K} (hA : AnalyticAt K F (0,b))
    (hroot : F (0,b) = 0) (hvert : fderiv K F (0,b) (0,1) ≠ 0) :
    ∃ g : K → K, g 0 = b ∧ AnalyticAt K g 0 ∧ (∀ᶠ t in 𝓝 0, F (t,g t) = 0) ∧
      ∀ᶠ p : K × K in 𝓝 (0,b), F p = 0 → p.2 = g p.1 := by
  let A := fderiv K F (0,b)
  let L := (ContinuousLinearMap.fst K K K).prod A
  let T (p : K × K) := (p.1,F p)
  have hT : AnalyticAt K T (0,b) := analyticAt_fst.prod hA
  have hd : HasFDerivAt T L (0,b) := hasFDerivAt_fst.prodMk hA.differentiableAt.hasFDerivAt
  have hv : A (0,1) ≠ 0 := hvert
  have hinj : Function.Injective L := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain rfl : x = u := congrArg Prod.fst h
    have hh : A (x,y) = A (x,v) := congrArg Prod.snd h
    rw [form_on_pair A x y, form_on_pair A x v] at hh
    exact Prod.ext rfl (mul_right_cancel₀ hv (add_left_cancel hh))
  have hsur : Function.Surjective L := by
    rintro ⟨x,y⟩
    refine ⟨(x,(y-x*A (1,0))/A (0,1)), Prod.ext rfl ?_⟩
    change A (_,_) = y
    rw [form_on_pair, div_mul_cancel₀ _ hv]
    ring
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  have hs : HasStrictFDerivAt T (E : (K × K) →L[K] (K × K)) (0,b) :=
    (hT.contDiffAt (n := 1)).hasStrictFDerivAt' hd le_rfl
  let G := hs.localInverse T E (0,b)
  have h0 : T (0,b) = (0,0) := Prod.ext rfl hroot
  have hG : AnalyticAt K G (0,0) := by
    rw [← h0]
    exact (hs.toPartialHomeomorph T).analyticAt_symm' (i := E) hs.mem_toPartialHomeomorph_source hT hs.hasFDerivAt.fderiv
  have hG0 : G (0,0) = (0,b) := by rw [← h0]; exact hs.localInverse_apply_image
  let g (t : K) := (G (t,0)).2
  have hp : AnalyticAt K (fun t : K => (t,(0:K))) 0 := analyticAt_id.prod analyticAt_const
  have ha : AnalyticAt K g 0 := analyticAt_snd.comp (hG.comp_of_eq hp rfl)
  refine ⟨g,congrArg Prod.snd hG0,ha,?_,?_⟩
  · have hr : ∀ᶠ q in 𝓝 ((0,0) : K × K), T (G q) = q := by
      rw [← h0]; exact hs.eventually_right_inverse
    filter_upwards [hp.continuousAt.tendsto.eventually hr] with t ht
    have h1 : (G (t,0)).1 = t := congrArg Prod.fst ht
    have h2 : F (G (t,0)) = 0 := congrArg Prod.snd ht
    have hp : (t,g t) = G (t,0) := Prod.ext h1.symm rfl
    rw [hp]; exact h2
  · filter_upwards [hs.eventually_left_inverse] with p hv
    intro hp0
    have hfp : T p = (p.1,0) := Prod.ext rfl hp0
    have he : G (T p) = p := hv
    rw [hfp] at he
    exact (congrArg Prod.snd he).symm

end MixedLoewner.NewtonBranch
