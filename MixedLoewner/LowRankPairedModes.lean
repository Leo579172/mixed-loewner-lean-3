import MixedLoewner.LowRankPhysicalM5
import MixedLoewner.ManuscriptCutoffModes

/-! # Paired angular modes of the retained cutoff family

Both input and companion monomials arise from the same ordinary wave.
The last retained cutoff stays in the family as a residual.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

theorem pure_input_companion_ratio_lowRank {d L r e : ℕ} (dim : L+r+1=d) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0<w i) (E : ℝ) (hE : ((d+r:ℕ):ℝ)≤E)
    (H U : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0=1)
    (input : ∀ l<L, inputTrace v l e E H U =ᶠ[𝓝 0] fun _ => 0)
    (output : ∀ j<r, nextOutput v w j e E H U =ᶠ[𝓝 0] fun _ => 0) :
    nextOutput v w r e E H U 0 = inputMultiplier_lowRank dim v w hv hw E hE * inputTrace v L e E H U 0 := by
  let F := fun j => mixedRow v w r e E H U j
  let spec := PureMode.pureIndicialMode_lowRank dim v w hv hw E 0 hE
  obtain ⟨hm,hd,orth,_⟩ := spec.choose_spec
  apply nextOutput_of_top_data_exact_lowRank dim v w hv hw spec.choose hm hd orth e E _ hE H U F h₀ (fun _ => .rfl)
  intro j
  by_cases hj : j.val<d-r
  · change mixedRow v w r e E H U j 0 = _
    rw [row_input _ _ _ _ _ j hj]
    by_cases top : j.val=L
    · simp [top]
    · rw [if_neg top,(input _ (by omega)).eq_of_nhds]
  · have hl := j.isLt
    change mixedRow v w r e E H U j 0 = _
    rw [row_output _ _ _ _ _ j (le_of_not_gt hj),if_neg (by omega : j.val≠L),
      (output _ (by omega)).eq_of_nhds]

theorem paired_physical_mode_lowRank {d L r e k m : ℕ} (dim : L+r+1=d) (he : 0<e)
    (hk : e*(d+r)≤k) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (D : Fin d → ℝ → ℝ) (hD : ∀ i, AnalyticAt ℝ (D i) 0)
    (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (row : ∀ j : Fin d, mixedRow v w (r+1) e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) D j
      =ᶠ[𝓝[>] 0] fun t => if j.val=d-1 then t^m*C t else 0) :
    ∃ (φ : Fin d → ℝ → ℝ) (f : ℝ), (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ),
        φ i (characteristicAbscissa e (v i) B t)=t^k*D i t) ∧
      (∀ hE' : ((d+r:ℕ):ℝ) ≤ ((k+m:ℕ):ℝ)/e,
        C 0=inputMultiplier_lowRank dim v w hv hw (((k+m:ℕ):ℝ)/e) hE' * f) ∧
      ∀ δ, 0<δ → ∃ A G : ℝ × ℝ → ℝ, ∀ a : ℝ,
        AnalyticAt ℝ A (0,a) ∧ A (0,a)=a^L*(f/(L.factorial:ℝ)) ∧
          Carries (centerHeight B e) e (e+δ) (k+m+δ*L) a (kernel v φ) A ∧
        AnalyticAt ℝ G (0,a) ∧ G (0,a)=a^r*(C 0/(r.factorial:ℝ)) ∧
          Carries (centerHeight B e) e (e+δ) (k+m-e*d+δ*r) a (characteristicY v w (kernel v φ)) G := by
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  let E' := ((k+m:ℕ):ℝ)/e
  let R : Fin d := ⟨r,by omega⟩
  have hE : ((d+r:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  have eqE : E'=E+(m:ℝ)/e := by simp [E',E,add_div]
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0=1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨U,hU,fac,inp,out,top⟩ := pure_mode_of_measured_row_lowRank R he v w hv hw E hE H D hH h₀ hD C hC row
  rw [← eqE] at inp out top
  obtain ⟨V,φ,hV,shape,pull,output⟩ := physical_modes_of_amplitudes (k:=k+m) he v w hv hB U hU
  let I := inputTrace v L e E' H U
  have hi : AnalyticAt ℝ I 0 := by
    unfold I inputTrace
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul (normalizedIterate_analytic (hH i) (hU i) _ _ _)
  have valid (a : ℕ) (ha : a≤d+r) : e*a ≤ k+m := (Nat.mul_le_mul_left e ha).trans (by omega)
  have lower (j : ℕ) (hj : j<L) : inputTrace v j e E' H U =ᶠ[𝓝 0] fun _ => 0 :=
    inp j (by change j<d-(r+1); omega)
  refine ⟨φ,I 0,?_,?_,fun δ hδ => ?_⟩
  · intro i
    filter_upwards [pull i,nhdsWithin_le_nhds (fac i)] with t ht hd
    rw [ht,hd,pow_add,mul_assoc]
  · intro hE'
    rw [← top.eq_of_nhds]
    exact pure_input_companion_ratio_lowRank dim v w hv hw E' hE' H U h₀ lower out
  · obtain ⟨A,aG⟩ := physical_input_monomial he hδ (valid L (by omega)) v hB V φ hV shape I hi
      (by
        intro j hj
        filter_upwards [physical_input_of_pull he v hB U V φ hU hV shape pull j (valid _ (by omega)),
          nhdsWithin_le_nhds (lower _ hj)] with t h hz
        simpa only [H,E',hz,mul_zero] using h)
      (physical_input_of_pull he v hB U V φ hU hV shape pull L (valid _ (by omega)))
    obtain ⟨G,gG⟩ := physical_mode_monomial he hδ (valid (d+r) (by omega)) v w hv hB V φ hV shape C hC
      (by
        intro j hj
        filter_upwards [output j (valid _ (by omega)),nhdsWithin_le_nhds (out _ hj)] with t h hz
        change nextPhysical v w φ j e B t=0
        simpa only [H,E',hz,mul_zero] using h)
      (by
        filter_upwards [output r (valid _ (by omega)),nhdsWithin_le_nhds top] with t h hz
        change nextOutput v w r e E' H U t = C t at hz
        simpa only [H,E',hz] using h)
    exact ⟨A,G,fun a => ⟨(aG a).1,(aG a).2.1,(aG a).2.2,gG a⟩⟩

structure LowRankPhysicalRankPair {d : ℕ} (r : Fin d) (e k : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (B : ℝ→ℝ) (φ : Fin d→ℝ→ℝ) where
  order : ℕ
  inputCoeff : ℝ
  companionCoeff : ℝ
  input_ne : inputCoeff≠0
  companion_ne : companionCoeff≠0
  response : ∀ hE : ((d+r.val:ℕ):ℝ)≤((k+order:ℕ):ℝ)/e,
    companionCoeff=inputMultiplier_lowRank (L:=d-1-r.val) (r:=r.val) (by have := r.isLt; omega)
      v w hv hw (((k+order:ℕ):ℝ)/e) hE * inputCoeff
  charts : ∀ δ : ℕ, 0<δ → ∃ A G : ℝ×ℝ→ℝ, ∀ a : ℝ,
    AnalyticAt ℝ A (0,a) ∧ A (0,a)=a^(d-1-r.val)*(inputCoeff/((d-1-r.val).factorial:ℝ)) ∧
    Carries (centerHeight B e) e (e+δ) (k+order+δ*(d-1-r.val)) a (kernel v φ) A ∧
    AnalyticAt ℝ G (0,a) ∧ G (0,a)=a^r.val*(companionCoeff/(r.val.factorial:ℝ)) ∧
    Carries (centerHeight B e) e (e+δ) (k+order-e*d+δ*r.val) a (characteristicY v w (kernel v φ)) G

/-- A single last mixed row, with all other rows zero, determines both
physical monomials on the prescribed ordinary wave or proves that the
ordinary wave vanishes as a germ. -/
theorem rank_pair_of_single_row_lowRank {d e k : ℕ} (r : Fin d) (he : 0<e) (hk : e*(d+r.val)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    (D φ : Fin d→ℝ→ℝ) (hD : ∀ i, AnalyticAt ℝ (D i) 0)
    (pullD : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t)=t^k*D i t)
    (T : ℝ→ℝ) (hT : AnalyticAt ℝ T 0)
    (row : ∀ j : Fin d, mixedRow v w (r.val+1) e ((k:ℝ)/e)
      (fun i=>centerMultiplier e (v i) B) D j =ᶠ[𝓝 0] fun t=>if j.val=d-1 then T t else 0) :
    (∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (LowRankPhysicalRankPair r e k v w hv hw B φ) := by
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((d+r.val:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  have hH (i : Fin d) := (centerMultiplier_analytic hB e (v i)).1
  have h₀ (i : Fin d) : H i 0=1 := (centerMultiplier_analytic hB _ _).2
  by_cases hz : ∀ᶠ t in 𝓝 0, T t=0
  · left
    have horder (j : Fin d) : mixedOrder d (r.val+1) j ≤ d+r.val := by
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
    obtain ⟨ψ,f,hψ,ratio,charts⟩ := paired_physical_mode_lowRank dim he hk v w hv hw hB D hD C hC row'
    have valid : ((d+r.val:ℕ):ℝ)≤((k+m:ℕ):ℝ)/e := hE.trans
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



theorem retained_cutoff_wave_family_with_shape {d e k R : ℕ} (hR : R<d) (he : 0<e) (hk : e*(d+R)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0) (U : Fin d→ℝ→ℝ) (hU : ∀ i,AnalyticAt ℝ (U i) 0) :
    ∃ (K S : Fin (R+1)→Fin d→ℝ→ℝ),
      (∃ V : Fin (R+1)→Fin d→ℝ→ℝ, (∀ R i, AnalyticAt ℝ (V R i) 0) ∧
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
      (∀ i, K 0 i =ᶠ[𝓝 0] U i) ∧
      ∀ r : Fin R, let φ i x := S r.castSucc i x-S r.succ i x
        (∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (LowRankPhysicalRankPair ⟨r.val,by omega⟩ e k v w hv hw B φ) := by
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((d+R:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  have hH (i : Fin d) := (centerMultiplier_analytic hB e (v i)).1
  have h₀ (i : Fin d) : H i 0=1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨K,hK,inputs,outputs,first⟩ := truncated_cutoff_family hR he v w hv hw E hE H U hH h₀ hU
  choose V S hV shape pull read using fun R => physical_modes_of_amplitudes (k:=k) he v w hv hB (K R) (hK R)
  have inputRows (q : Fin (R+1)) (j : ℕ) (hj : j<d-q.val) := physical_input_of_pull he v hB (K q) (V q) (S q) (hK q) (hV q) (shape q) (pull q) j
    ((Nat.mul_le_mul_left e (show j≤d+R by omega)).trans hk)
  have outputRows (q : Fin (R+1)) (j : ℕ) (hj : j<q.val) :=
    read q j ((Nat.mul_le_mul_left e (show d+j≤d+R by have := q.isLt; omega)).trans hk)
  refine ⟨K,S,⟨V,hV,shape⟩,fun R j hj=>?_,fun R j hj=>?_,hK,fun R i=>ordinary_profile_analytic (hV R i) e he k (shape R i),pull,inputs,outputs,first,fun r=>?_⟩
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
    cutoff_difference_rows (r:=⟨r.val,by omega⟩) v w E H U (K r.castSucc) (K r.succ) hH (hK _) (hK _)
      (inputs r.castSucc) (inputs r.succ) (outputs r.castSucc) (outputs r.succ) j
  exact rank_pair_of_single_row_lowRank ⟨r.val,by omega⟩ he ((Nat.mul_le_mul_left e (by omega : d+r.val≤d+R)).trans hk) v w hv hw hB D φ hD pullD T hT row


end MixedLoewner.RamifiedTrace
