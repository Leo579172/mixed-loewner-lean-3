import MixedLoewner.HighMultiplicityLocalCount
import MixedLoewner.LocalRolleCutoff
import MixedLoewner.EffectiveMultiplicityBound

/-! # The actual compactly supported high-multiplicity replacement

The cutoff parameter is chosen inside the intersection of the proved
local-count and compact-annulus zero-free neighborhoods. Hence the
result is a concrete smooth function with exactly the weighted counts.
-/
noncomputable section
open Polynomial Filter Set Metric
open scoped Topology ContDiff BigOperators
namespace MixedLoewner.AngularSubresultant
open Analytic

theorem high_multiplicity_local_patch (N k m : ℕ) (hN : 0<N) (hk : 0<k)
    (hkm : k<m) (hm : m≤k+2*N-1) (A : Row)
    (hA : ∀x,RegularAt A x) (monic : A 0 0=1)
    {g : ℝ→ℝ} (hg : ∀x,AnalyticAt ℝ g x) (c : ℝ) (hc : c≠0)
    (low : ∀j<m,iteratedDeriv j g 0=0)
    (top : iteratedDeriv m g 0=c*(m.factorial:ℝ)) (R : ℝ) (hR : 0<R)
    (isolated : ∀x∈closedBall (0:ℝ) R,x≠0 → g x≠0 ∧ applyRow k A g x≠0) :
    ∃r:ℝ,0<r ∧ r<R ∧ ∃P:LocalRollePatch k A g 0 r,
      (P.inputZeros.card:ℤ)=tangentCredit (N+k) m ∧
      (P.outputZeros.card:ℤ)=tangentCredit N (m-k) := by
  obtain ⟨f,hf,hF,f0,r,hr,hrR,counts⟩ := high_multiplicity_local_replacement
    N k m hN hk hkm hm A (fun j _=>hA 0 j) monic hg c hc low top (R/4) (by positivity)
  have smoothg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr (fun x=>(hg x).contDiffAt)
  have smoothF : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>f p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr (fun p=>(hF p.1 p.2).contDiffAt)
  have smoothf (ε : ℝ) : ContDiff ℝ ∞ (f ε) :=
    contDiff_iff_contDiffAt.mpr (fun x=>(hf ε x).contDiffAt)
  have zeroPatch : singleCutoffPatch g (localRolleBump r hr) (fun y=>f 0 y)=g := by
    rw [f0]
    funext x
    simp [singleCutoffPatch]
  have annulusFree (x : ℝ) (hx : x∈localRolleAnnulus r) : g x≠0 ∧ applyRow k A g x≠0 := by
    have inside : x∈closedBall (0:ℝ) R :=
      closedBall_subset_closedBall (by linarith : 2*r≤R) hx.1
    have nz : x≠0 := by
      intro hz
      subst x
      exact hx.2 (mem_ball_self (by positivity))
    exact isolated x inside nz
  have free := singleCutoffPatch_eventually_zero_free g (localRolleBump r hr)
    (fun p : ℝ×ℝ=>f p.1 p.2) smoothg smoothF k A
    (fun j _=>continuous_iff_continuousAt.mpr (fun x=>(hA x j).continuousAt))
    (localRolleAnnulus_compact r)
    (by intro x hx; rw [zeroPatch]; exact (annulusFree x hx).1)
    (by intro x hx; rw [zeroPatch]; exact (annulusFree x hx).2)
  have both := (counts r hr le_rfl).and (free.filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,hcounts,hfree⟩ := both.exists
  obtain ⟨S,T,hS,hT,cardS,cardT,simpleS,simpleT⟩ := hcounts
  have ballEq (x : ℝ) : x∈closedBall (0:ℝ) r ↔ x∈Icc (-r) r := by
    simp only [Real.closedBall_eq_Icc,zero_sub,zero_add]
  have halfBall (x : ℝ) : x∈Ioo (-r/2) (r/2) → x∈ball (0:ℝ) (r/2) := by
    intro hx
    rw [Real.ball_eq_Ioo]
    simpa only [zero_sub,zero_add,neg_div] using hx
  obtain ⟨P,pS,pT⟩ := cutoff_patch_of_local_zeros k A g (f ε) smoothg (smoothf ε) r hr S T
    (fun x=>(hS x).trans (and_congr (ballEq x).symm Iff.rfl))
    (fun x=>(hT x).trans (and_congr (ballEq x).symm Iff.rfl))
    (fun x hx=>halfBall x (simpleS x hx).1) (fun x hx=>halfBall x (simpleT x hx).1)
    (fun x hx=>(simpleS x hx).2) (fun x hx=>(simpleT x hx).2) hfree
  refine ⟨2*r,by positivity,by linarith,P,?_,?_⟩
  · rw [pS]
    exact cardS
  · rw [pT]
    exact cardT

end MixedLoewner.AngularSubresultant
