import MixedLoewner.PrimitiveAbsorption
import MixedLoewner.CompanionSum
import MixedLoewner.TangentSectorRecovery

/-! # The common family of physical cutoff kernels in (M2)–(M4)

Consecutive cutoffs are represented simultaneously by ordinary waves.
Both monomials belong to their actual difference, including at ties. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

/-- The input and companion of positive wave germs are unchanged on a
fine chart when each component is replaced by an equal positive germ. -/
theorem fine_chart_wave_germ {d e q : ℕ} (he : 0<e) (hq : e<q)
    (v w : Fin d → ℝ) {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    (φ ψ : Fin d→ℝ→ℝ) (wavesEq : ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i) (a : ℝ) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (0,a), 0<p.1 →
      let z := polyChart (centerHeight B e) e q p
      kernel v φ z=kernel v ψ z ∧ characteristicY v w (kernel v φ) z=characteristicY v w (kernel v ψ) z := by
  have localWave (i : Fin d) : ∀ᶠ x in 𝓝[>] (0:ℝ), φ i =ᶠ[𝓝 x] ψ i := by
    have hh := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (wavesEq i))
    filter_upwards [nhdsWithin_le_nhds hh,self_mem_nhdsWithin] with x hx hpos
    filter_upwards [hx,lt_mem_nhds (show 0<x from hpos)] with y hy hpy
    exact hy hpy
  filter_upwards [eventually_all.mpr (fun i=>fine_abscissa_eventually he hq hB (v i) a (localWave i))] with p all pos
  let z := polyChart (centerHeight B e) e q p
  have germs : kernel v φ =ᶠ[𝓝 z] kernel v ψ := by
    filter_upwards [eventually_all.mpr fun i => (coord (v i)).continuous.continuousAt.tendsto.eventually (all i pos)] with x eq
    unfold kernel waves
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((Interpolation.barycentric v i)*·) (eq i)
  exact ⟨germs.self_of_nhds,(characteristicY_germ v w germs).self_of_nhds⟩

/-- Input Taylor coefficient and measured companion coefficient of the
same nonzero rank mode. The scalar relating them is the indicial multiplier
at the actual degree, before Taylor factorials. -/
structure PhysicalRankPair {d : ℕ} (r : Fin d) (e k : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (B : ℝ→ℝ) (φ : Fin d→ℝ→ℝ) where
  order : ℕ
  inputCoeff : ℝ
  companionCoeff : ℝ
  input_ne : inputCoeff≠0
  companion_ne : companionCoeff≠0
  response : ∀ hE : ((2*d-1:ℕ):ℝ)≤((k+order:ℕ):ℝ)/e,
    companionCoeff=inputMultiplier (L:=d-1-r.val) (r:=r.val) (by have := r.isLt; omega)
      v w hv hw (((k+order:ℕ):ℝ)/e) hE * inputCoeff
  charts : ∀ δ : ℕ, 0<δ → ∃ A G : ℝ×ℝ→ℝ, ∀ a : ℝ,
    AnalyticAt ℝ A (0,a) ∧ A (0,a)=a^(d-1-r.val)*(inputCoeff/((d-1-r.val).factorial:ℝ)) ∧
    Carries (centerHeight B e) e (e+δ) (k+order+δ*(d-1-r.val)) a (kernel v φ) A ∧
    AnalyticAt ℝ G (0,a) ∧ G (0,a)=a^r.val*(companionCoeff/(r.val.factorial:ℝ)) ∧
    Carries (centerHeight B e) e (e+δ) (k+order-e*d+δ*r.val) a (characteristicY v w (kernel v φ)) G

/-- A single last mixed row, with all other rows zero, determines both
physical monomials on the prescribed ordinary wave or proves that the
ordinary wave vanishes as a germ. -/
theorem rank_pair_of_single_row {d e k : ℕ} (r : Fin d) (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    (D φ : Fin d→ℝ→ℝ) (hD : ∀ i, AnalyticAt ℝ (D i) 0)
    (pullD : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t)=t^k*D i t)
    (T : ℝ→ℝ) (hT : AnalyticAt ℝ T 0)
    (row : ∀ j : Fin d, mixedRow v w (r.val+1) e ((k:ℝ)/e)
      (fun i=>centerMultiplier e (v i) B) D j =ᶠ[𝓝 0] fun t=>if j.val=d-1 then T t else 0) :
    (∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (PhysicalRankPair r e k v w hv hw B φ) := by
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((2*d-1:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  have hH (i : Fin d) := (centerMultiplier_analytic hB e (v i)).1
  have h₀ (i : Fin d) : H i 0=1 := (centerMultiplier_analytic hB _ _).2
  by_cases hz : ∀ᶠ t in 𝓝 0, T t=0
  · left
    have horder (j : Fin d) : mixedOrder d (r.val+1) j ≤ 2*d-1 := by
      have hj := j.isLt
      unfold mixedOrder
      split <;> omega
    have hzero : ∀ i, D i =ᶠ[𝓝 0] fun _=>0 := by
      apply analytic_trace_unique (r:=r.val+1) (by have := r.isLt; omega) he v w hv hw _ E
        (fun j=>(Nat.cast_le.mpr (horder j)).trans hE) H D (fun _ _=>0) hH h₀ hD (fun _=>analyticAt_const)
      intro j
      have zer (i : Fin d) (s : ℕ) : normalizedIterate e E (H i) (fun _=>0) s = fun _=>0 := by
        induction s with
        | zero => rfl
        | succ s ih => funext t; simp [normalizedIterate,ih]
      filter_upwards [row j,hz] with t ht zero
      change mixedRow v w (r.val+1) e E H D j t=_
      rw [ht,zero]
      simp [zer]
    intro i
    apply characteristicAbscissa_cancel he hB (v i)
    filter_upwards [pullD i,nhdsWithin_le_nhds (hzero i)] with t h hz
    change φ i (characteristicAbscissa e (v i) B t)=0
    simp only [h,hz,mul_zero]
  · right
    obtain ⟨m,C,hC,cne,fac⟩ := hT.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have row' (j : Fin d) : mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝[>] 0]
        fun t=>if j.val=d-1 then t^m*C t else 0 := by
      filter_upwards [nhdsWithin_le_nhds (row j),nhdsWithin_le_nhds fac] with t ht f
      exact ht.trans (by simp only [f,sub_zero,smul_eq_mul])
    let L := d-1-r.val
    have dim : L+r.val+1=d := by have := r.isLt; dsimp [L]; omega
    obtain ⟨ψ,f,hψ,ratio,charts⟩ := paired_physical_mode dim he hk v w hv hw hB D hD C hC row'
    have valid : ((2*d-1:ℕ):ℝ)≤((k+m:ℕ):ℝ)/e := hE.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right k m) (Nat.cast_nonneg _))
    have fnz : f≠0 := fun h=>cne (by simp [ratio valid,h])
    have same (i : Fin d) : ψ i =ᶠ[𝓝[>] 0] φ i := by
      apply characteristicAbscissa_cancel he hB (v i)
      filter_upwards [hψ i,pullD i] with t h1 h2
      exact h1.trans h2.symm
    refine ⟨⟨m,f,C 0,fnz,cne,ratio,fun δ hδ=>?_⟩⟩
    obtain ⟨A,G,all⟩ := charts δ hδ
    refine ⟨A,G,fun a=>?_⟩
    obtain ⟨hA,valA,inp,hG,valG,out⟩ := all a
    have fields := fine_chart_wave_germ he (show e<e+δ by omega) v w hB ψ φ same a
    refine ⟨hA,valA,?_,hG,valG,?_⟩
    · filter_upwards [fields,inp] with p hf hp pos
      exact (hf pos).1.symm.trans (hp pos)
    · filter_upwards [fields,out] with p hf hp pos
      exact (hf pos).2.symm.trans (hp pos)

/-- The ordinary waves at all cutoffs. Adjacent subtraction in this family
is literal subtraction of functions, with both angular leading terms
realized by that one difference at all finer scales. -/
theorem coupled_cutoff_wave_family_with_shape {d e k : ℕ} (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0) (U : Fin d→ℝ→ℝ) (hU : ∀ i,AnalyticAt ℝ (U i) 0) :
    ∃ (K S : Fin (d+1)→Fin d→ℝ→ℝ),
      (∃ V : Fin (d+1)→Fin d→ℝ→ℝ, (∀ R i, AnalyticAt ℝ (V R i) 0) ∧
        ∀ R i x, S R i x=(x^(e:ℝ)⁻¹)^k*V R i (x^(e:ℝ)⁻¹)) ∧
      (∀ R j, j<d-R.val → ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v (S R)) (centerPoint e B t)=
        t^(k-e*j)*inputTrace v j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) U t) ∧
      (∀ R j, j<R.val → ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w (S R) j e B t=0) ∧
      (∀ R i, AnalyticAt ℝ (K R i) 0) ∧
      (∀ R i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (S R i) x) ∧
      (∀ R i, ∀ᶠ t in 𝓝[>] (0:ℝ), S R i (characteristicAbscissa e (v i) B t)=t^k*K R i t) ∧
      (∀ R j, j<d-R.val → inputTrace v j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] inputTrace v j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) U) ∧
      (∀ R j, j<R.val → nextOutput v w j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] fun _=>0) ∧
      (∀ i, K 0 i =ᶠ[𝓝 0] U i) ∧ (∀ i, S (Fin.last d) i =ᶠ[𝓝[>] 0] fun _=>0) ∧
      ∀ r : Fin d, let φ i x := S r.castSucc i x-S r.succ i x
        (∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (PhysicalRankPair r e k v w hv hw B φ) := by
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((2*d-1:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  have hH (i : Fin d) := (centerMultiplier_analytic hB e (v i)).1
  have h₀ (i : Fin d) : H i 0=1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨K,hK,inputs,outputs,first,last⟩ := cutoff_family he v w hv hw E hE H U hH h₀ hU
  choose V S hV shape pull read using fun R => physical_modes_of_amplitudes (k:=k) he v w hv hB (K R) (hK R)
  have last' (i : Fin d) : S (Fin.last d) i =ᶠ[𝓝[>] 0] fun _=>0 := by
    apply characteristicAbscissa_cancel he hB (v i)
    filter_upwards [pull (Fin.last d) i,nhdsWithin_le_nhds (last i)] with t hp hl
    simp only [Function.comp_apply,hp,hl,mul_zero]
  have inputRows (R : Fin (d+1)) (j : ℕ) (hj : j<d-R.val) := physical_input_of_pull he v hB (K R) (V R) (S R) (hK R) (hV R) (shape R) (pull R) j
    ((Nat.mul_le_mul_left e (show j≤2*d-1 by omega)).trans hk)
  have outputRows (R : Fin (d+1)) (j : ℕ) (hj : j<R.val) :=
    read R j ((Nat.mul_le_mul_left e (show d+j≤2*d-1 by have := R.isLt; omega)).trans hk)
  refine ⟨K,S,⟨V,hV,shape⟩,fun R j hj=>?_,fun R j hj=>?_,hK,fun R i=>ordinary_profile_analytic (hV R i) e he k (shape R i),pull,inputs,outputs,first,last',fun r=>?_⟩
  · filter_upwards [inputRows R j hj,nhdsWithin_le_nhds (inputs R j hj)] with t h i
    rw [h,i]
  · filter_upwards [outputRows R j hj,nhdsWithin_le_nhds (outputs R j hj)] with t h o
    change nextOutput v w j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) (K R) t=0 at o
    simpa only [o,mul_zero] using h
  let D := fun i t => K r.castSucc i t-K r.succ i t
  let φ := fun i x => S r.castSucc i x-S r.succ i x
  have pullD (i : Fin d) : ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t)=t^k*D i t := by
    filter_upwards [pull r.castSucc i,pull r.succ i] with t a b
    simp only [φ,D,a,b,mul_sub]
  let T := nextOutput v w r.val e E H (K r.castSucc)
  have hT : AnalyticAt ℝ T 0 := by
    unfold T nextOutput
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hK _ i) _ _ _)).mul analyticAt_const
  have hD (i : Fin d) : AnalyticAt ℝ (D i) 0 := (hK _ i).sub (hK _ i)
  have row (j : Fin d) : mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝 0] fun t=>if j.val=d-1 then T t else 0 :=
    cutoff_difference_rows (r:=r) v w E H U (K r.castSucc) (K r.succ) hH (hK _) (hK _)
      (inputs r.castSucc) (inputs r.succ) (outputs r.castSucc) (outputs r.succ) j
  exact rank_pair_of_single_row r he hk v w hv hw hB D φ hD pullD T hT row

theorem coupled_cutoff_wave_family {d e k : ℕ} (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0) (U : Fin d→ℝ→ℝ) (hU : ∀ i,AnalyticAt ℝ (U i) 0) :
    ∃ (K S : Fin (d+1)→Fin d→ℝ→ℝ),
      (∀ R i, AnalyticAt ℝ (K R i) 0) ∧
      (∀ R i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (S R i) x) ∧
      (∀ R i, ∀ᶠ t in 𝓝[>] (0:ℝ), S R i (characteristicAbscissa e (v i) B t)=t^k*K R i t) ∧
      (∀ R j, j<d-R.val → inputTrace v j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] inputTrace v j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) U) ∧
      (∀ R j, j<R.val → nextOutput v w j e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] fun _=>0) ∧
      (∀ i, K 0 i =ᶠ[𝓝 0] U i) ∧ (∀ i, S (Fin.last d) i =ᶠ[𝓝[>] 0] fun _=>0) ∧
      ∀ r : Fin d, let φ i x := S r.castSucc i x-S r.succ i x
        (∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (PhysicalRankPair r e k v w hv hw B φ) := by
  obtain ⟨K,S,_,_,_,spec⟩ := coupled_cutoff_wave_family_with_shape he hk v w hv hw hB U hU
  exact ⟨K,S,spec⟩

end MixedLoewner.RamifiedTrace
