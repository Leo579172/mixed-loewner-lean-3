import MixedLoewner.LowMultiplicityReplacement
import MixedLoewner.LocalRolleCutoff

/-! Actual compactly supported low-multiplicity replacements. The first
parameter is chosen using zero-freeness of the genuine cutoff on the
compact annulus. The second parameter preserves that annulus condition
and realizes the exact input count, while leaving the resolved output
unchanged. No cutoff compatibility or zero-count assumption is left over. -/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace MixedLoewner.AngularSubresultant

private theorem annulus_nonzero {k : ℕ} {A : Row} {g : ℝ→ℝ} {r R : ℝ}
    (hr : 0<r) (hrR : 2*r≤R)
    (punctured : ∀x∈closedBall (0:ℝ) R,x≠0 → g x≠0 ∧applyRow k A g x≠0) :
    ∀x∈localRolleAnnulus r,g x≠0 ∧applyRow k A g x≠0 := by
  intro x hx
  apply punctured x (closedBall_subset_closedBall hrR hx.1)
  intro eq
  subst x
  exact hx.2 (mem_ball_self (half_pos hr))

private theorem zero_closedBall (r : ℝ) (x : ℝ) :
    x∈closedBall (0:ℝ) r ↔ x∈Icc (-r) r := by
  rw [Real.closedBall_eq_Icc]
  simp only [zero_sub,zero_add]

private theorem zero_half_ball (r : ℝ) (x : ℝ) :
    x∈ball (0:ℝ) (r/2) ↔ x∈Ioo (-r/2) (r/2) := by
  rw [Real.ball_eq_Ioo]
  simp only [zero_sub,zero_add,neg_div]

/-- The genuine local patch in the low case, with the exact input count
and the parity-minimal output count. Its support radius is arbitrarily
small within the prescribed punctured zero-free neighborhood. -/
theorem low_multiplicity_local_patch {k m l : ℕ} (hmk : m≤k)
    {A : Row} (monic : A 0 0=1) (regular : ∀x,RegularAt A x) (bounded : Bounded A k)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A))
    {g : ℝ→ℝ} (hg : ∀x,AnalyticAt ℝ g x)
    (inputLow : ∀j<m,iteratedDeriv j g 0=0) (inputTop : iteratedDeriv m g 0≠0)
    (hl : 0<l) (outputLow : ∀j<l,iteratedDeriv j (applyRow k A g) 0=0)
    (outputTop : iteratedDeriv l (applyRow k A g) 0≠0)
    (R : ℝ) (hR : 0<R)
    (punctured : ∀x∈closedBall (0:ℝ) R,x≠0 → g x≠0 ∧applyRow k A g x≠0) :
    ∃r : ℝ,0<r ∧r<R ∧∃P : LocalRollePatch k A g 0 r,
      P.inputZeros.card=m ∧P.outputZeros.card=l%2 := by
  obtain ⟨σ,hσ,r,hr,hrR,E,hE,families⟩ := low_multiplicity_local_replacement hmk
    monic (regular 0) bounded dimension hg inputLow inputTop hl outputLow outputTop
      (R/2) (half_pos hR)
  have radius : 2*r<R := by linarith
  have gsmooth : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr (fun x=>(hg x).contDiffAt)
  have coeff : ∀j≤k,Continuous (A j) :=
    fun j _=>continuous_iff_continuousAt.mpr (fun x=>(regular x j).continuousAt)
  let β := localRolleBump r hr
  let H := fun p : ℝ×ℝ=>g p.2+(σ*p.1)*polynomialParticular k p.2
  have Hsmooth : ContDiff ℝ ∞ H :=
    contDiff_iff_contDiffAt.mpr (fun p=>(particular_family_analytic k hg σ p).contDiffAt)
  have initialPatch : singleCutoffPatch g β (fun x=>H (0,x))=g := by
    funext x
    simp [singleCutoffPatch,H]
  have initialFree := annulus_nonzero hr radius.le punctured
  have firstFree := singleCutoffPatch_eventually_zero_free g β H gsmooth Hsmooth k A coeff
    (localRolleAnnulus_compact r)
    (by intro x hx; rw [initialPatch]; exact (initialFree x hx).1)
    (by intro x hx; rw [initialPatch]; exact (initialFree x hx).2)
  have small : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ),η<E :=
    (eventually_lt_nhds hE).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,freeη,ηE,ηpos⟩ :=
    ((firstFree.filter_mono nhdsWithin_le_nhds).and (small.and self_mem_nhdsWithin)).exists
  have ηpositive : 0<η := ηpos
  obtain ⟨Z,f,cardZ,insideZ,joint,initial,output,zerosZ,simpleZ,roots⟩ :=
    families η ηpositive ηE
  have fsmooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>f p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr (fun p=>(joint p).contDiffAt)
  have sameInitial : f 0=(fun x=>H (η,x)) := funext initial
  have secondFree := singleCutoffPatch_eventually_zero_free g β
    (fun p : ℝ×ℝ=>f p.1 p.2) gsmooth fsmooth k A coeff
    (localRolleAnnulus_compact r)
    (by simpa only [sameInitial] using fun x hx=>(freeη x hx).1)
    (by simpa only [sameInitial] using fun x hx=>(freeη x hx).2)
  obtain ⟨ε,freeε,S,cardS,insideS,zerosS,simpleS⟩ :=
    ((secondFree.filter_mono nhdsWithin_le_nhds).and roots).exists
  have hf : ContDiff ℝ ∞ (f ε) := fsmooth.comp (contDiff_const.prodMk contDiff_id)
  have inputExact (x : ℝ) : x∈S ↔ x∈closedBall (0:ℝ) r ∧f ε x=0 :=
    (zerosS x).trans (and_congr (zero_closedBall r x).symm Iff.rfl)
  have outputExact (x : ℝ) : x∈Z ↔ x∈closedBall (0:ℝ) r ∧applyRow k A (f ε) x=0 := by
    constructor
    · intro hx
      have hi := insideZ x hx
      have hc : x∈Icc (-r) r := ⟨by linarith [hi.1],by linarith [hi.2]⟩
      exact ⟨(zero_closedBall r x).mpr hc,(zerosZ ε x hc).mpr hx⟩
    · rintro ⟨hx,hz⟩
      exact (zerosZ ε x ((zero_closedBall r x).mp hx)).mp hz
  obtain ⟨P,hPI,hPO⟩ := cutoff_patch_of_local_zeros k A g (f ε) gsmooth hf r hr S Z
    inputExact outputExact
    (fun x hx=>(zero_half_ball r x).mpr (insideS x hx))
    (fun x hx=>(zero_half_ball r x).mpr (insideZ x hx)) simpleS (simpleZ ε) freeε
  exact ⟨2*r,by positivity,radius,P,by rw [hPI]; exact cardS,by rw [hPO]; exact cardZ⟩

/-- If the output is nonzero at the center, only the kernel perturbation
is needed. The actual cutoff has exactly m simple input zeros and no output
zeros anywhere on its closed support ball. -/
theorem low_multiplicity_local_patch_nonzero_output {k m : ℕ} (hmk : m≤k)
    {A : Row} (monic : A 0 0=1) (regular : ∀x,RegularAt A x) (bounded : Bounded A k)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A))
    {g : ℝ→ℝ} (hg : ∀x,AnalyticAt ℝ g x)
    (inputLow : ∀j<m,iteratedDeriv j g 0=0) (inputTop : iteratedDeriv m g 0≠0)
    (outputNonzero : applyRow k A g 0≠0) (R : ℝ) (hR : 0<R)
    (punctured : ∀x∈closedBall (0:ℝ) R,x≠0 → g x≠0 ∧applyRow k A g x≠0) :
    ∃r : ℝ,0<r ∧r<R ∧∃P : LocalRollePatch k A g 0 r,
      P.inputZeros.card=m ∧P.outputZeros.card=0 := by
  obtain ⟨r,hr,hrR,f,joint,initial,output,nonzero,roots⟩ :=
    low_multiplicity_local_replacement_nonzero_output hmk monic (regular 0) bounded
      dimension hg inputLow inputTop outputNonzero (R/2) (half_pos hR)
  have radius : 2*r<R := by linarith
  have gsmooth : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr (fun x=>(hg x).contDiffAt)
  have coeff : ∀j≤k,Continuous (A j) :=
    fun j _=>continuous_iff_continuousAt.mpr (fun x=>(regular x j).continuousAt)
  let β := localRolleBump r hr
  have fsmooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>f p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr (fun p=>(joint p).contDiffAt)
  have initialPatch : singleCutoffPatch g β (f 0)=g := by
    funext x
    simp only [singleCutoffPatch,initial,sub_self,mul_zero,add_zero]
  have initialFree := annulus_nonzero hr radius.le punctured
  have free := singleCutoffPatch_eventually_zero_free g β
    (fun p : ℝ×ℝ=>f p.1 p.2) gsmooth fsmooth k A coeff (localRolleAnnulus_compact r)
    (by intro x hx; rw [initialPatch]; exact (initialFree x hx).1)
    (by intro x hx; rw [initialPatch]; exact (initialFree x hx).2)
  obtain ⟨ε,freeε,S,cardS,insideS,zerosS,simpleS⟩ :=
    ((free.filter_mono nhdsWithin_le_nhds).and roots).exists
  have hf : ContDiff ℝ ∞ (f ε) := fsmooth.comp (contDiff_const.prodMk contDiff_id)
  have inputExact (x : ℝ) : x∈S ↔ x∈closedBall (0:ℝ) r ∧f ε x=0 :=
    (zerosS x).trans (and_congr (zero_closedBall r x).symm Iff.rfl)
  have outputExact (x : ℝ) : x∈(∅:Finset ℝ) ↔ x∈closedBall (0:ℝ) r ∧applyRow k A (f ε) x=0 := by
    constructor
    · simp
    · rintro ⟨hx,hz⟩
      exact False.elim (nonzero ε x ((zero_closedBall r x).mp hx) hz)
  obtain ⟨P,hPI,hPO⟩ := cutoff_patch_of_local_zeros k A g (f ε) gsmooth hf r hr S ∅
    inputExact outputExact (fun x hx=>(zero_half_ball r x).mpr (insideS x hx))
    (by simp) simpleS (by simp) freeε
  exact ⟨2*r,by positivity,radius,P,by rw [hPI]; exact cardS,by rw [hPO]; rfl⟩

end MixedLoewner.AngularSubresultant
