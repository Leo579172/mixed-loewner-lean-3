import MixedLoewner.LowRankPhysicalM5
import MixedLoewner.CompanionReadings

/-! # Parent-chart comparison at the effective normalization

The base degree is `d+R`; the projection weight offset is therefore `e*R`.
Every retained rank has the exact two-column coefficient from the actual
input and inherited companion, including cancellation at equal weights.
-/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem terminal_exponents_lowRank {d L r j R : ℕ} (shape : L+r+1=d)
    (hj : j≤L) (e δ h : ℕ) :
    e*(d+R)-e*j + (h+(r+1)*δ) + (L-j)*((e+δ)-e) =
      (e*R+h)+(d-j)*(e+δ) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hj
  subst L
  subst d
  have s₁ : j+u+r+1+R=j+(u+r+1+R) := by omega
  have s₂ : j+u+r+1-j=u+r+1 := by omega
  rw [s₁,s₂,Nat.mul_add,Nat.add_sub_cancel_left]
  simp only [Nat.add_sub_cancel_left]
  ring

theorem old_companion_readings_lowRank {d r R e δ n : ℕ} (hr : r≤R)
    {a : ℝ} {b path : ℝ→ℝ} {Z : ℂ→ℝ} {Q : ℝ×ℝ→ℝ}
    (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (hQ : AnalyticAt ℝ Q (0,a)) (car : Carries b e (e+δ) (e*R+r*δ+n) a Z Q)
    (regular : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ Z (polyChart b e (e+δ) z))
    (j : ℕ) (hj : j≤r) :
    ∃ C : ℝ→ℝ, AnalyticAt ℝ C 0 ∧ C 0=iteratedDeriv j (fun x=>Q (0,x)) a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j Z (polyChart b e (e+δ) (t,path t)) =
        t^(e*(d+R)-e*(d+j))*(t^n*(t^((r-j)*δ)*C t)) := by
  obtain ⟨C,hC,c0,fac⟩ := carried_descendant_trace hp p0 hQ car regular j
  refine ⟨C,hC,c0,?_⟩
  filter_upwards [fac,self_mem_nhdsWithin] with t ht hpos
  apply mul_left_cancel₀ (pow_ne_zero ((e+δ)*j) (ne_of_gt hpos))
  rw [ht,← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add]
  have eqExp : (e+δ)*j+(e*(d+R)-e*(d+j))+n+(r-j)*δ=e*R+r*δ+n := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr
    subst R
    subst r
    have s₁ : d+(j+u+s)=(d+j)+(u+s) := by omega
    rw [s₁,Nat.mul_add,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  rw [eqExp]

theorem m5_from_parent_charts_lowRank {d L r e δ h n R : ℕ} (shape : L+r+1=d)
    (hR : R<d) (hrR : r<R) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b B path : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (center : ∀ᶠ t in 𝓝[>] (0:ℝ), centerPoint e B t = polyChart b e (e+δ) (t,path t))
    (φ ψ V W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (oldShape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^(e*(d+R))*V i (x^(e:ℝ)⁻¹))
    (newShape : ∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^(e*(d+R))*W i (x^(e:ℝ)⁻¹))
    {F : ℂ → ℝ} {G Q : ℝ × ℝ → ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (car : Carries b e (e+δ) (e*R+h+d*(e+δ)) a F G)
    (old : Carries b e (e+δ) (e*R+r*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (reg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart b e (e+δ) z))
    (regOld : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
      AnalyticAt ℝ (characteristicY v w (kernel v φ)) (polyChart b e (e+δ) z))
    (fit : ∀ j ≤ L, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e B t) -
       verticalDerivs j (kernel v φ) (centerPoint e B t) = verticalDerivs j F (centerPoint e B t)) :
    let m := h+(r+1)*δ
    ∃ C : ℝ, (0<C ∧ ∀ heig : ((d+r:ℕ):ℝ) ≤ ((e*(d+R):ℕ):ℝ)/e+(m:ℝ)/e,
        C = inputMultiplier_lowRank shape v w hv hw (((e*(d+R):ℕ):ℝ)/e+(m:ℝ)/e) heig) ∧
      CarriesRetainedRank v w ψ ⟨r,hrR⟩ e (e*(d+R)) (min m n) B
        ((if m≤n then C*iteratedDeriv L (fun x=>G (0,x)) a else 0)+
         (if n≤m then iteratedDeriv r (fun x=>Q (0,x)) a else 0)) := by
  let m := h+(r+1)*δ
  have hr : r < d := by omega
  choose In hi vi ri using fun j : Fin (d+1) =>
    terminal_input_readings hp p0 hG car reg j.val (by omega)
  choose Out ho vo ro using fun j : Fin (r+1) =>
    old_companion_readings_lowRank (d:=d) (by omega : r≤R) hp p0 hQ old regOld j.val (by omega)
  let A := fun j : ℕ => if hj : j ≤ d then In ⟨j,by omega⟩ else fun _ => 0
  let Z := fun j : ℕ => if hj : j ≤ r then Out ⟨j,by omega⟩ else fun _ => 0
  have hA (j : ℕ) (hj : j ≤ L) : AnalyticAt ℝ (A j) 0 := by simp only [A,dif_pos (by omega : j ≤ d)]; exact hi _
  have hZ (j : ℕ) (hj : j ≤ r) : AnalyticAt ℝ (Z j) 0 := by simp only [Z,dif_pos hj]; exact ho _
  have inrow (j : Fin d) (hj : j.val ≤ L) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), physicalRow v w r j (kernel v ψ) (centerPoint e B t) -
        physicalRow v w r j (kernel v φ) (centerPoint e B t) = t^(e*(d+R)-e*mixedOrder d r j) *
          (t^m*(t^((L-j.val)*((e+δ)-e))*A j.val t)) := by
    have hjd := j.isLt.le
    have hl : j.val < d-r := by omega
    filter_upwards [fit _ hj,center,ri ⟨j.val,by omega⟩] with t h c ab
    simp only [physicalRow,mixedOrder,if_pos hl,A,dif_pos hjd]
    rw [h,c,ab]
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,terminal_exponents_lowRank shape hj]
  have outrow (j : Fin d) (hj : L < j.val) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), physicalRow v w r j (kernel v φ) (centerPoint e B t) =
        t^(e*(d+R)-e*mixedOrder d r j)*(t^n*(t^((r-(j.val-(L+1)))*((e+δ)-e))*Z (j.val-(L+1)) t)) := by
    have hlt := j.isLt
    have hle : d-r = L+1 := by omega
    have jl : j.val-(L+1) ≤ r := by omega
    have hnot : ¬j.val < d-r := by omega
    filter_upwards [center,ro ⟨j.val-(L+1),by omega⟩] with t c hab
    simpa only [physicalRow,mixedOrder,if_neg hnot,if_neg (show ¬j.val<L+1 by omega),hle,c,Z,dif_pos jl,Nat.add_sub_cancel_left] using hab
  have direct : ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ r e B t =
      t^(e*(d+R)-e*(d+r))*(t^n*Z r t) := by
    filter_upwards [center,ro (Fin.last r)] with t c hab
    simpa only [nextPhysical,c,Fin.val_last,Nat.sub_self,zero_mul,pow_zero,one_mul,Z,dif_pos le_rfl] using hab
  obtain ⟨C,hC,mode⟩ := physical_cutoff_m5_mode_lowRank shape hR hrR he (by omega : e<e+δ)
    v w hv hw _ m n le_rfl hB φ ψ V W hV hW oldShape newShape A Z hA hZ inrow outrow direct
  have aI : A L 0=iteratedDeriv L (fun x=>G (0,x)) a := by
    simp only [A,dif_pos (by omega : L≤d)]
    exact vi _
  have aO : Z r 0=iteratedDeriv r (fun x=>Q (0,x)) a := by
    simp only [Z,dif_pos le_rfl]
    exact vo _
  exact ⟨C,hC,by simpa only [aI,aO] using mode⟩

end
end MixedLoewner.RamifiedTrace
