import MixedLoewner.LowRankChartM5
import MixedLoewner.LowRankCoefficient
import MixedLoewner.LowRankFieldFace
import MixedLoewner.ResidualTransport
import MixedLoewner.RetainedResidualPhysical

/-! # Corrected companion faces with the transported residual retained

A surviving rank below R dominates every higher retained mode and the
rank-R residual on each strictly finer chart. The residual comparison is
the actual two-source estimate of Lemma 20.3, not an additional hypothesis.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

private theorem strict_finer_retained_rank {l r δ η h n : ℕ}
    (hr : l<r) (hη : δ<η) (valid : (r-l)*δ≤n) :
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

/-- The strict residual gap is the omitted rank times the strict increase
in chart scale. This holds also when either leading source vanishes. -/
theorem strict_residual_weight {L R δ η h n : ℕ} (hLR : L<R) (hη : δ<η) :
    min (h+(L+1)*δ) n+η*L <
      min (h+(R+1)*δ+η*R) (L*δ+n+R*(η-δ)) := by
  have lo := min_le_left (h+(L+1)*δ) n
  have hi := min_le_right (h+(L+1)*δ) n
  have rp : 0<R-L := Nat.sub_pos_of_lt hLR
  have ep : 0<η-δ := Nat.sub_pos_of_lt hη
  have pos := Nat.mul_pos rp ep
  have er := Nat.sub_add_cancel hLR.le
  have ee := Nat.sub_add_cancel hη.le
  apply lt_min
  · have hηp : 0<η := by omega
    have strict := Nat.mul_lt_mul_of_pos_left hLR hηp
    have more := Nat.mul_le_mul_right δ (Nat.add_le_add_right hLR.le 1)
    omega
  · nlinarith

/-- The corrected retained mode controls the complete fitted companion on
every narrower chart, including the characteristic residual. -/
theorem corrected_terminal_companion_on_fit_lowRank {d R e δ h n s : ℕ}
    (hR : R<d) (L : Fin d) (hLR : L.val<R) (hs : s≤L.val) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b path : ℝ→ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(d+R))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*R+h+d*(e+δ)) a (U-kernel v φ) G)
    (prev : Carries (centerHeight b e) e (e+δ) (e*R+L.val*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (ψ W : Fin d→ℝ→ℝ) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (wshape : ∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^(e*(d+R))*W i (x^(e:ℝ)⁻¹))
    (rows : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ)
      (centerPoint e (shiftedHeight b path δ) t)=verticalDerivs j U (centerPoint e (shiftedHeight b path δ) t)) :
    let B := shiftedHeight b path δ
    let c := correctedRankCoefficient_lowRank R L hLR.le e δ h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    c≠0 → ∀ η, δ<η → ∃ (n' : ℕ) (P : ℝ[X]) (A : ℝ×ℝ→ℝ), P≠0 ∧ P.natDegree≤L.val ∧
        (P.natDegree=L.val → P.leadingCoeff=c/(L.val.factorial:ℝ)) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=P.eval u ∧
          Carries (centerHeight B e) e (e+η) n' u (characteristicY v w (kernel v ψ)) A := by
  dsimp only
  intro nz
  let B := shiftedHeight b path δ
  let k := e*(d+R)
  let LR : Fin R := ⟨L.val,hLR⟩
  let m (r : Fin R) := h+(r.val+1)*δ
  let o (r : Fin R) := n-(r.val-L.val)*δ
  let C₁ := correctedRankCoefficient_lowRank R L hLR.le e δ h n v w hv hw
    (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
  have hB := shiftedHeight_analytic hb hp δ
  have center (t) : centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,path t) :=
    shiftedHeight_point e δ hδ b path t
  have reg := old_chart_regular he (by omega : e<e+δ) v w hb a φ V hV shape hU
  have cont : Tendsto (fun t => (t,path t)) (𝓝 0) (𝓝 (0,a)) := by
    have ct : ContinuousAt (fun t : ℝ=> (t,path t)) 0 := continuousAt_id.prodMk hp.continuousAt
    simpa only [pa] using ct.tendsto
  have fit (j) (hj : j<d-s) : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e B t)-
      verticalDerivs j (kernel v φ) (centerPoint e B t)=verticalDerivs j (U-kernel v φ) (centerPoint e B t) := by
    filter_upwards [rows j hj,nhdsWithin_le_nhds (cont.eventually reg),self_mem_nhdsWithin] with t match' han ht
    rw [match',center]
    exact (directions_sub_analytic (han ht).1 (han ht).2.1 _).symm
  have assign (r : Fin R) (hr₁ : L.val≤r.val) (valid : (r.val-L.val)*δ≤n) :
      ∃ c : ℝ, (r=LR → c=C₁) ∧ CarriesRetainedRank v w ψ r e k (min (m r) (o r)) B c := by
    have dim : (d-1-r.val)+r.val+1=d := by have := r.isLt; omega
    have prev' : Carries (centerHeight b e) e (e+δ) (e*R+r.val*δ+o r) a (characteristicY v w (kernel v φ)) Q := by
      have mult : r.val*δ=L.val*δ+(r.val-L.val)*δ := by
        conv_lhs => rw [show r.val=L.val+(r.val-L.val) by omega,Nat.add_mul]
      have exp : e*R+r.val*δ+o r=e*R+L.val*δ+n := by dsimp only [o]; omega
      rw [exp]; exact prev
    obtain ⟨C,hC,mode⟩ := m5_from_parent_charts_lowRank dim hR r.isLt he hδ v w hv hw hB hp pa
      (Eventually.of_forall center) φ ψ V W hV hW shape wshape hG hQ input prev'
      (reg.mono (fun _ hr h => (hr h).2.2.1)) (reg.mono (fun _ hr h => (hr h).2.2.2))
      (fun j hj => fit j (by omega))
    refine ⟨_,?_,mode⟩
    rintro rfl
    have weight : (k:ℝ)/e=((d+R:ℕ):ℝ) := by
      have en : (e:ℝ)≠0 := by exact_mod_cast he.ne'
      simp [k,en]
    have hE : ((d+L.val:ℕ):ℝ)≤(k:ℝ)/e+(m LR:ℝ)/e := by
      rw [weight]
      exact (Nat.cast_le.mpr (Nat.add_le_add_left hLR.le d)).trans
        (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have pinned := hC.2 hE
    rw [pinned]
    dsimp only [C₁,correctedRankCoefficient_lowRank]
    simp only [k,m,weight,o,LR,Nat.sub_self,zero_mul,Nat.sub_zero]
  obtain ⟨c,eqc,mode⟩ := assign LR le_rfl (by simp [LR])
  have hcn : c≠0 := (eqc rfl) ▸ nz
  obtain ⟨S,hS,pull,_⟩ := kernel_at_new_center_with_pull_at_rank hR he v w hv k le_rfl hB W ψ hW wshape
  obtain ⟨ρ,Z,hZ,inρ,outρ,isρ⟩ := exists_physical_retained_residual hR he v w hv hw k le_rfl hB W ψ hW wshape
  have inRes (j) (hj : j<d-R) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v ρ) (centerPoint e B t)-verticalDerivs j (kernel v φ) (centerPoint e B t)=
      verticalDerivs j (U-kernel v φ) (centerPoint e B t) := by
    filter_upwards [inρ j hj,fit j (by omega)] with t hi hf
    rw [hi]
    exact hf
  intro η later
  have higher (r : Fin R) (hr : L.val<r.val) : ∃ m' c', k+min (m LR) (o LR)-e*d+η*L.val < k+m'-e*d+η*r.val ∧
      CarriesRetainedRank v w ψ r e k m' B c' := by
    have ge : e*d≤k := Nat.mul_le_mul_left e (Nat.le_add_right d R)
    by_cases valid : (r.val-L.val)*δ≤n
    · obtain ⟨c',_,hc'⟩ := assign r hr.le valid
      refine ⟨_,_,?_,hc'⟩
      have incl := strict_finer_retained_rank (h:=h) hr later valid
      dsimp only [m,o,LR] at *
      simp only [Nat.sub_self,zero_mul,Nat.sub_zero] at *
      omega
    · obtain ⟨ms,cs,_,_,_,_,_,_,assigned,_⟩ := physical_retained_spectrum hR he le_rfl v w hv hw hB
        S ψ (fun i => (hS i).1) pull
      refine ⟨ms r,cs r,?_,assigned r⟩
      have fgt := Nat.mul_lt_mul_of_pos_left later (Nat.sub_pos_of_lt hr)
      have mul : η*r.val=η*L.val+(r.val-L.val)*η := by
        conv_lhs => rw [show r.val=L.val+(r.val-L.val) by omega,Nat.mul_add,Nat.mul_comm η (r.val-L.val)]
      have top := min_le_right (m LR) (o LR)
      simp only [o,LR,Nat.sub_self,zero_mul,Nat.sub_zero] at *
      omega
  obtain ⟨T,hT⟩ := residual_two_source_transport hR he (le_rfl : e*(d+R)≤k)
    (by dsimp [k]; rw [Nat.mul_add]; omega : k≤e*R+h+e*d) hδ later v w hv hw hb hp pa
    φ V ρ Z hV (fun i => (hZ i).1) shape (fun i => (hZ i).2) hG hQ input prev
    (reg.mono (fun _ hr h => (hr h).2.2.1)) inRes outρ
  have residual : ∃ (σ : Fin d→ℝ→ℝ) (N : ℕ) (T : ℝ×ℝ→ℝ), IsRetainedResidual v w ψ R e k B σ ∧
      k+min (m LR) (o LR)-e*d+η*L.val<N ∧ ∀ a, AnalyticAt ℝ T (0,a) ∧
      Carries (centerHeight B e) e (e+η) N a (characteristicY v w (kernel v σ)) T := by
    refine ⟨ρ,_,T,isρ,?_,hT⟩
    have gap := strict_residual_weight (h:=h) (n:=n) hLR later
    have eq : k+min (m LR) (o LR)-e*d=e*R+min (h+(L.val+1)*δ) n := by
      dsimp [k,m,o,LR]
      rw [Nat.mul_add]
      simp only [Nat.sub_self,zero_mul,Nat.sub_zero]
      omega
    rw [eq]
    rw [show e*R+h+(R+1)*δ+η*R=e*R+(h+(R+1)*δ+η*R) by omega,
      show e*R+L.val*δ+n+R*(η-δ)=e*R+(L.val*δ+n+R*(η-δ)) by omega,←Nat.add_min_add_left]
    omega
  obtain ⟨n',P,A,ne,deg,lead,carries⟩ := actual_retained_rank_face hR LR he le_rfl (hδ.trans later)
    v w hv hw hB S ψ (fun i => (hS i).1) pull hcn mode higher residual
  exact ⟨n',P,A,ne,deg,fun dg => (lead dg).trans (by rw [eqc rfl]),carries⟩

end MixedLoewner.RamifiedTrace
