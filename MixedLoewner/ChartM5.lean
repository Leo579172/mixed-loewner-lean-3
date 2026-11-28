import MixedLoewner.PhysicalRankM5
import MixedLoewner.CompanionReadings
import MixedLoewner.TerminalRawFit

/-! # Two-column M5 directly from carried parent input and companion fields -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- On the admissible weight side, the full physical M5 coefficient is
computed from the angular derivatives of the two parent fields. Its
input rows are specified only by the fit equation, and its output rows
are derived from the actual parent companion chart. Tied contributions
are both retained in the same coefficient. -/
theorem m5_from_parent_charts {d L r e δ h n : ℕ} (shape : L+r+1=d) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b B path : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (center : ∀ᶠ t in 𝓝[>] (0:ℝ), centerPoint e B t = polyChart b e (e+δ) (t,path t))
    (φ ψ V W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (oldShape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    (newShape : ∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^(e*(2*d-1))*W i (x^(e:ℝ)⁻¹))
    {F : ℂ → ℝ} {G Q : ℝ × ℝ → ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (car : Carries b e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (old : Carries b e (e+δ) (e*(d-1)+r*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (reg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart b e (e+δ) z))
    (regOld : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
      AnalyticAt ℝ (characteristicY v w (kernel v φ)) (polyChart b e (e+δ) z))
    (fit : ∀ j ≤ L, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e B t) -
       verticalDerivs j (kernel v φ) (centerPoint e B t) = verticalDerivs j F (centerPoint e B t)) :
    let m := h+(r+1)*δ
    ∃ (corr : Fin d → ℝ → ℝ) (T : ℝ → ℝ) (C : ℝ), AnalyticAt ℝ T 0 ∧ (0<C ∧ ∀ heig : ((2*d-1:ℕ):ℝ) ≤ ((e*(2*d-1):ℕ):ℝ)/e+(m:ℝ)/e,
        C = inputMultiplier shape v w hv hw (((e*(2*d-1):ℕ):ℝ)/e+(m:ℝ)/e) heig) ∧
      T 0 = (if m ≤ n then C*iteratedDeriv L (fun x => G (0,x)) a else 0) +
             (if n ≤ m then iteratedDeriv r (fun x => Q (0,x)) a else 0) ∧
      CarriesRank v w ψ ⟨r,by omega⟩ e (e*(2*d-1)) (min m n) B (T 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v corr) z=0) ∧
        (∀ j : Fin d, physicalRow v w r j (kernel v corr) (centerPoint e B t) =
           if j.val ≤ L then 0 else physicalRow v w r j (kernel v ψ) (centerPoint e B t)) ∧
        nextPhysical v w ψ r e B t - nextPhysical v w corr r e B t =
           t^(e*(2*d-1)-e*(d+r))*(t^(min m n)*T t) := by
  let m := h+(r+1)*δ
  have hr : r < d := by omega
  choose In hi vi ri using fun j : Fin (d+1) =>
    terminal_input_readings hp p0 hG car reg j.val (by omega)
  choose Out ho vo ro using fun j : Fin (r+1) =>
    old_companion_readings hr hp p0 hQ old regOld j.val (by omega)
  let A := fun j : ℕ => if hj : j ≤ d then In ⟨j,by omega⟩ else fun _ => 0
  let Z := fun j : ℕ => if hj : j ≤ r then Out ⟨j,by omega⟩ else fun _ => 0
  have hA (j : ℕ) (hj : j ≤ L) : AnalyticAt ℝ (A j) 0 := by simp only [A,dif_pos (by omega : j ≤ d)]; exact hi _
  have hZ (j : ℕ) (hj : j ≤ r) : AnalyticAt ℝ (Z j) 0 := by simp only [Z,dif_pos hj]; exact ho _
  have inrow (j : Fin d) (hj : j.val ≤ L) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), physicalRow v w r j (kernel v ψ) (centerPoint e B t) -
        physicalRow v w r j (kernel v φ) (centerPoint e B t) = t^(e*(2*d-1)-e*mixedOrder d r j) *
          (t^m*(t^((L-j.val)*((e+δ)-e))*A j.val t)) := by
    have hjd := j.isLt.le
    have hl : j.val < d-r := by omega
    filter_upwards [fit _ hj,center,ri ⟨j.val,by omega⟩] with t h c ab
    simp only [physicalRow,mixedOrder,if_pos hl,A,dif_pos hjd]
    rw [h,c,ab]
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,terminal_exponents shape hj]
  have outrow (j : Fin d) (hj : L < j.val) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), physicalRow v w r j (kernel v φ) (centerPoint e B t) =
        t^(e*(2*d-1)-e*mixedOrder d r j)*(t^n*(t^((r-(j.val-(L+1)))*((e+δ)-e))*Z (j.val-(L+1)) t)) := by
    have hlt := j.isLt
    have hle : d-r = L+1 := by omega
    have jl : j.val-(L+1) ≤ r := by omega
    have hnot : ¬j.val < d-r := by omega
    filter_upwards [center,ro ⟨j.val-(L+1),by omega⟩] with t c hab
    simpa only [physicalRow,mixedOrder,if_neg hnot,if_neg (show ¬j.val<L+1 by omega),hle,c,Z,dif_pos jl,Nat.add_sub_cancel_left] using hab
  have direct : ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ r e B t =
      t^(e*(2*d-1)-e*(d+r))*(t^n*Z r t) := by
    filter_upwards [center,ro (Fin.last r)] with t c hab
    simpa only [nextPhysical,c,Fin.val_last,Nat.sub_self,zero_mul,pow_zero,one_mul,Z,dif_pos le_rfl] using hab
  obtain ⟨corr,T,C,hT,hC,central,result⟩ := physical_descendant_comparison_pinned shape he (by omega : e < e+δ)
    v w hv hw _ m n le_rfl hB φ ψ V W hV hW oldShape newShape A Z hA hZ inrow outrow direct
  obtain ⟨C',hC',mode⟩ := physical_cutoff_m5_mode shape he (by omega : e < e+δ)
    v w hv hw _ m n le_rfl hB φ ψ V W hV hW oldShape newShape A Z hA hZ inrow outrow direct
  have heig : ((2*d-1:ℕ):ℝ) ≤ ((e*(2*d-1):ℕ):ℝ)/e+(m:ℝ)/e := by
    have en : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    simp only [Nat.cast_mul,mul_div_cancel_left₀ _ en]
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have ec : C'=C := (hC'.2 heig).trans (hC.2 heig).symm
  rw [ec,← central] at mode
  refine ⟨corr,T,C,hT,hC,?_,mode,result⟩
  have aI : A L 0 = iteratedDeriv L (fun x => G (0,x)) a := by
    simp only [A,dif_pos (by omega : L ≤ d)]; exact vi _
  have aO : Z r 0 = iteratedDeriv r (fun x => Q (0,x)) a := by
    simp only [Z,dif_pos le_rfl]; exact vo _
  simpa only [aI,aO] using central

end
end MixedLoewner.RamifiedTrace
