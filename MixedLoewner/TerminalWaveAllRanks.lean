import MixedLoewner.ChartM5
import MixedLoewner.DescendantRaw
import MixedLoewner.TerminalCompanionFace

/-! # Descendant companion faces at every rank with an inherited kernel

A fixed parent residual and its inherited companion determine two terms at a
candidate rank. Their first-weight sum decides the degree and leading sign of
the full fitted companion on every finer scale whenever that sum survives. -/

noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

def correctedRankCoefficient {d : ℕ} (L : Fin d) (e δ h n : ℕ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (g q : ℝ) : ℝ :=
  let m := h+(L.val+1)*δ
  let E : ℝ := ((2*d-1:ℕ):ℝ)+(m:ℝ)/e
  let C := inputMultiplier (L:=d-1-L.val) (r:=L.val) (by have := L.isLt; omega) v w hv hw E
    (by apply le_add_of_nonneg_right; positivity)
  (if m≤n then C*g else 0)+(if n≤m then q else 0)

private theorem strict_finer_rank {l r δ η h n : ℕ} (hr : l<r) (hη : δ<η) (valid : (r-l)*δ≤n) :
    min (h+(l+1)*δ) n+η*l < min (h+(r+1)*δ) (n-(r-l)*δ)+η*r := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr.le
  have sp : 0<s := by omega
  have strict := Nat.mul_lt_mul_of_pos_left hη sp
  have lo := min_le_left (h+(l+1)*δ) n
  have hi := min_le_right (h+(l+1)*δ) n
  have eq : r-l=s := by omega
  rw [eq] at valid ⊢
  rw [hs,Nat.mul_add,Nat.mul_comm η s]
  rcases le_total (h+(l+s+1)*δ) (n-s*δ) with h₁|h₁
  · rw [min_eq_left h₁]
    simp only [Nat.add_mul,Nat.one_mul] at *
    omega
  · rw [min_eq_right h₁]
    omega

/-- Compare a corrected rank of the parent on the supplied finer cutoff kernel.
The existing matched input rows determine the M5 transfer for every rank
at least L. -/
theorem corrected_terminal_companion_on_fit {d e δ h n s : ℕ} (L : Fin d) (hs : s≤L.val) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b path : ℝ→ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G)
    (prev : Carries (centerHeight b e) e (e+δ) (e*(d-1)+L.val*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (ψ W : Fin d→ℝ→ℝ) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (wshape : ∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*W i (x^(e:ℝ)⁻¹))
    (rows : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e (shiftedHeight b path δ) t)
      = verticalDerivs j U (centerPoint e (shiftedHeight b path δ) t)) :
    let B := shiftedHeight b path δ
    let c := correctedRankCoefficient L e δ h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    c≠0 → ∀ η, δ<η → ∃ (n' : ℕ) (P : ℝ[X]) (A : ℝ×ℝ→ℝ), P≠0 ∧ P.natDegree≤L.val ∧
        (P.natDegree=L.val → P.leadingCoeff=c/(L.val.factorial:ℝ)) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=P.eval u ∧
          Carries (centerHeight B e) e (e+η) n' u (characteristicY v w (kernel v ψ)) A := by
  dsimp only
  intro nz
  have hd : 0<d := by have := L.isLt; omega
  let B := shiftedHeight b path δ
  let k := e*(2*d-1)
  let m (r : Fin d) := h+(r.val+1)*δ
  let o (r : Fin d) := n-(r.val-L.val)*δ
  let C₁ := correctedRankCoefficient L e δ h n v w hv hw
    (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
  have hB := shiftedHeight_analytic hb hp δ
  have center (t) : centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,path t) :=
    shiftedHeight_point e δ hδ b path t
  have reg := old_chart_regular he (by omega : e<e+δ) v w hb a φ V hV shape hU
  have cont : Tendsto (fun t => (t,path t)) (𝓝 0) (𝓝 (0,a)) := by
    have ct : ContinuousAt (fun t : ℝ=> (t,path t)) 0 := continuousAt_id.prodMk hp.continuousAt
    simpa only [pa] using ct.tendsto
  have fit (j) (hj : j<d-s) : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e B t) -
      verticalDerivs j (kernel v φ) (centerPoint e B t) = verticalDerivs j (U-kernel v φ) (centerPoint e B t) := by
    filter_upwards [rows j (by omega),nhdsWithin_le_nhds (cont.eventually reg),self_mem_nhdsWithin] with t match' han ht
    have ht' : 0<t := ht
    rw [match',center]
    exact (directions_sub_analytic (han ht').1 (han ht').2.1 _).symm
  have assign (r : Fin d) (hr₁ : L.val≤r.val) (valid : (r.val-L.val)*δ≤n) :
      ∃ c : ℝ, (r=L → c=C₁) ∧ CarriesRank v w ψ r e k (min (m r) (o r)) B c := by
    have dim : (d-1-r.val)+r.val+1=d := by have := r.isLt; omega
    have prev' : Carries (centerHeight b e) e (e+δ) (e*(d-1)+r.val*δ+o r) a (characteristicY v w (kernel v φ)) Q := by
      have mult : r.val*δ=L.val*δ+(r.val-L.val)*δ := by
        conv_lhs => rw [show r.val=L.val+(r.val-L.val) by omega,Nat.add_mul]
      have exp : e*(d-1)+r.val*δ+o r = e*(d-1)+L.val*δ+n := by dsimp only [o]; omega
      rw [exp]; exact prev
    obtain ⟨_,T,C,_,hC,val,mode,_⟩ := m5_from_parent_charts dim he hδ v w hv hw hB hp pa
      (Eventually.of_forall center) φ ψ V W hV hW shape wshape hG hQ input prev'
      (reg.mono (fun _ hr h => (hr h).2.2.1)) (reg.mono (fun _ hr h => (hr h).2.2.2))
      (fun j hj => fit j (by omega))
    refine ⟨T 0,?_,mode⟩
    rintro rfl
    have weight : (k:ℝ)/e=((2*d-1:ℕ):ℝ) := by
      have en : (e:ℝ)≠0 := by exact_mod_cast he.ne'
      simp [k,en]
    have hE : ((2*d-1:ℕ):ℝ)≤(k:ℝ)/e+(m r:ℝ)/e := by rw [weight]; apply le_add_of_nonneg_right; positivity
    have pinned := hC.2 hE
    rw [val]
    dsimp only [C₁,correctedRankCoefficient]
    subst C
    simp only [k,m,weight,o,Nat.sub_self,zero_mul,Nat.sub_zero] at *
  obtain ⟨c,eqc,mode⟩ := assign L le_rfl (by simp)
  have hcn : c≠0 := (eqc rfl) ▸ nz
  obtain ⟨S,hS,pull,_⟩ := kernel_at_new_center_with_pull (r:=0) hd he v w hv k le_rfl hB W ψ hW wshape
  intro η later
  have higher (r : Fin d) (hr : L.val<r.val) : ∃ m' c', k+min (m L) (o L)-e*d+η*L.val < k+m'-e*d+η*r.val ∧
      CarriesRank v w ψ r e k m' B c' := by
    have ge : e*d≤k := Nat.mul_le_mul_left e (show d≤2*d-1 by omega)
    by_cases valid : (r.val-L.val)*δ≤n
    · obtain ⟨c',_,hc'⟩ := assign r hr.le valid
      refine ⟨_,_,?_,hc'⟩
      have incl := strict_finer_rank (h:=h) hr later valid
      dsimp only [m,o] at *
      simp only [Nat.sub_self,zero_mul,Nat.sub_zero] at *
      omega
    · obtain ⟨ms,cs,_,assigned,_⟩ := physical_rank_spectrum he (le_rfl : e*(2*d-1)≤k) v w hv hw hB
        S ψ (fun i => (hS i).1) pull
      refine ⟨ms r,cs r,?_,assigned r⟩
      have fgt := Nat.mul_lt_mul_of_pos_left later (Nat.sub_pos_of_lt hr)
      have mul : η*r.val=η*L.val+(r.val-L.val)*η := by
        conv_lhs => rw [show r.val=L.val+(r.val-L.val) by omega,Nat.mul_add,Nat.mul_comm η (r.val-L.val)]
      have top := min_le_right (m L) (o L)
      simp only [o,Nat.sub_self,zero_mul,Nat.sub_zero] at *
      omega
  obtain ⟨n',P,A,ne,deg,lead,carries⟩ := actual_rank_face L he le_rfl (hδ.trans later) v w hv hw hB S ψ
    (fun i => (hS i).1) pull hcn mode higher
  exact ⟨n',P,A,ne,deg,fun dg => (lead dg).trans (by rw [eqc rfl]),carries⟩


/-- A single physical kernel on the translated analytic center matches
the first d−s transverse input jets and has s vanishing complementary rows. Its companion face on *every* strictly finer chart
has degree at most L. At degree L its coefficient is exactly the signed
parent response divided by L!, even when the two contributions tie. -/
theorem corrected_terminal_companion_at_cutoff {d e δ h n s : ℕ} (L : Fin d) (hs : s≤L.val) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b path : ℝ→ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G)
    (prev : Carries (centerHeight b e) e (e+δ) (e*(d-1)+L.val*δ+n) a (characteristicY v w (kernel v φ)) Q) :
    let B := shiftedHeight b path δ
    let c := correctedRankCoefficient L e δ h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    c≠0 → ∃ ψ W : Fin d→ℝ→ℝ, (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*W i (x^(e:ℝ)⁻¹)) ∧
      (∀ j<d-s, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v ψ) (centerPoint e B t)=0) ∧
      (∀ j<s, ∀ᶠ t : ℝ in 𝓝[>] 0, nextPhysical v w ψ j e B t=0) ∧
      ∀ η, δ<η → ∃ (n' : ℕ) (P : ℝ[X]) (A : ℝ×ℝ→ℝ), P≠0 ∧ P.natDegree≤L.val ∧
        (P.natDegree=L.val → P.leadingCoeff=c/(L.val.factorial:ℝ)) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=P.eval u ∧
          Carries (centerHeight B e) e (e+η) n' u (characteristicY v w (kernel v ψ)) A := by
  dsimp only
  intro nz
  let B := shiftedHeight b path δ
  have hB := shiftedHeight_analytic hb hp δ
  obtain ⟨ψ,W,hW,wshape,_,rows,outputs⟩ := matching_kernel (s:=s) (hs.trans_lt L.isLt) he v w hv hw hU zero hB
  have regular := old_chart_regular he (Nat.lt_succ_self e) v w hB 0 ψ W hW wshape hU.analyticAt
  let line := fun t : ℝ => (t,(0:ℝ))
  have ht : Tendsto line (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have point (t : ℝ) : polyChart (centerHeight B e) e (e+1) (line t)=centerPoint e B t := by
    apply Complex.ext <;> simp only [polyChart,centerPoint,centerHeight,line,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  refine ⟨ψ,W,hW,wshape,?_,outputs,?_⟩
  · intro j hj
    filter_upwards [nhdsWithin_le_nhds (ht.eventually regular),rows j (by omega),self_mem_nhdsWithin] with t han eq tp
    have tp' : 0<t := tp
    have hu := (han tp').1
    have hk := (han tp').2.1
    rw [point] at hu hk
    change directions (List.replicate j I) (U-kernel v ψ) _=0
    rw [directions_sub_analytic hu hk]
    exact sub_eq_zero.mpr eq.symm
  · exact corrected_terminal_companion_on_fit L hs he hδ v w hv hw hb hp pa hU.analyticAt
      φ V hV shape hG hQ input prev ψ W hW wshape rows nz

/-- A single actual raw kernel on the translated analytic center matches all
d transverse input jets. Its companion face on *every* strictly finer chart
has degree at most L. At degree L its coefficient is exactly the signed
parent response divided by L!, even when the two contributions tie. -/
theorem corrected_terminal_companion_face {d e δ h n : ℕ} (L : Fin d) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b path : ℝ→ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G)
    (prev : Carries (centerHeight b e) e (e+δ) (e*(d-1)+L.val*δ+n) a (characteristicY v w (kernel v φ)) Q) :
    let B := shiftedHeight b path δ
    let c := correctedRankCoefficient L e δ h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    c≠0 → ∃ ψ W : Fin d→ℝ→ℝ, (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*W i (x^(e:ℝ)⁻¹)) ∧
      (∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v ψ) (centerPoint e B t)=0) ∧
      ∀ η, δ<η → ∃ (n' : ℕ) (P : ℝ[X]) (A : ℝ×ℝ→ℝ), P≠0 ∧ P.natDegree≤L.val ∧
        (P.natDegree=L.val → P.leadingCoeff=c/(L.val.factorial:ℝ)) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=P.eval u ∧
          Carries (centerHeight B e) e (e+η) n' u (characteristicY v w (kernel v ψ)) A := by
  intro B c nz
  obtain ⟨ψ,W,w₀,wShape,jets,_,faces⟩ := corrected_terminal_companion_at_cutoff (s:=0)
    L (Nat.zero_le _) he hδ v w hv hw hb hp pa hU zero φ V hV shape hG hQ input prev nz
  exact ⟨ψ,W,w₀,wShape,by simpa using jets,faces⟩

end MixedLoewner.RamifiedTrace
