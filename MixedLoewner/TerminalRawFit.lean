import MixedLoewner.TerminalSignedModes

/-! # Constructing the descendant raw fit directly from a terminal input chart -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem raw_exponent {d j : ℕ} (hj : j < d) (e h δ : ℕ) :
    e*(2*d-1)-e*j + (h+(d-j)*δ) = e*(d-1)+h+(d-j)*(e+δ) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ d from hj)
  subst d
  have s₁ : 2*(j+1+u)-1 = j+(j+2*u+1) := by omega
  have s₂ : j+1+u-1 = j+u := by omega
  have s₃ : j+1+u-j = u+1 := by omega
  rw [s₁,s₂,s₃,Nat.mul_add,Nat.add_sub_cancel_left]
  ring

/-- Translate the input chart by an arbitrary analytic arc, with the new
center and its ramified equation computed explicitly. Construct the physical
raw characteristic kernel matching every vertical derivative through d−1.
Its actual center amplitudes satisfy the single matching hypothesis used in
`terminal_signed_modes`. -/
theorem terminal_raw_fit_with_waves {d e h δ : ℕ} (hd : 0 < d) (he : 0 < e) (hδ : 0 < δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b path : ℝ → ℝ} {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ}
    (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (hG : AnalyticAt ℝ G (0,a)) (car : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart (centerHeight b e) e (e+δ) z)) :
    let k := e*(2*d-1)
    ∃ (B : ℝ → ℝ) (φ V U : Fin d → ℝ → ℝ), AnalyticAt ℝ B 0 ∧
      B = (fun t => b t+t^(δ-1)*path t) ∧
      (∀ i, AnalyticAt ℝ (V i) 0 ∧ ∀ x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t)=t^k*U i t) ∧ (∀ i, AnalyticAt ℝ (U i) 0) ∧
      (∀ t, centerPoint e B t = polyChart (centerHeight b e) e (e+δ) (t,path t)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v φ) z = 0) ∧
        ∀ j : Fin d, verticalDerivs j.val (kernel v φ) (centerPoint e B t) = verticalDerivs j.val F (centerPoint e B t)) ∧
      (∀ l, l<d → ∀ᶠ t in 𝓝[>] (0:ℝ), t^(k-e*l)*inputTrace v l e ((2*d-1:ℕ):ℝ)
        (fun i => centerMultiplier e (v i) B) U t = verticalDerivs l F (polyChart (centerHeight b e) e (e+δ) (t,path t))) := by
  let B := fun t : ℝ => b t + t^(δ-1)*path t
  have hB : AnalyticAt ℝ B 0 := hb.add ((analyticAt_id.pow _).mul hp)
  have center (t : ℝ) : centerPoint e B t = polyChart (centerHeight b e) e (e+δ) (t,path t) := by
    apply Complex.ext
    · simp only [centerPoint,polyChart,add_re,smul_re,one_re,I_re,smul_eq_mul,mul_zero,mul_one,add_zero]
    · simp only [centerPoint,polyChart,centerHeight,B,add_im,smul_im,one_im,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,mul_add]
      rw [← mul_assoc,← pow_add,show e+1+(δ-1) = e+δ by omega]
  let k := e*(2*d-1)
  have hE : (k:ℝ)/e = ((2*d-1:ℕ):ℝ) := by
    have en : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    simp [k,Nat.cast_mul,en]
  choose C hC c0 readings using fun j : Fin d => terminal_input_readings hp p0 hG car regular j.val j.isLt.le
  let data := fun (j : Fin d) (t : ℝ) => t^(h+(d-j.val)*δ)*C j t
  have hdata (j : Fin d) : AnalyticAt ℝ (data j) 0 := (analyticAt_id.pow _).mul (hC j)
  obtain ⟨φ,V,shape,raw⟩ := physical_mixed_kernel (r:=0) hd he v w hv hw k le_rfl hB data hdata
  obtain ⟨U,hU,pull,reading⟩ := kernel_at_new_center_with_pull (r:=0) hd he v w hv k le_rfl hB V φ
    (fun i => (shape i).1) (fun i => (shape i).2)
  have eqn : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin d,
      verticalDerivs j.val (kernel v φ) (centerPoint e B t) = verticalDerivs j.val F (centerPoint e B t) := by
    filter_upwards [raw,eventually_all.mpr readings] with t hr ht j
    have hj : j.val < d-0 := j.isLt
    have hraw := hr.2 j
    simp only [physicalRow,mixedOrder,if_pos hj,data] at hraw
    rw [hraw,← mul_assoc,← pow_add,center,ht j]
    congr 2
    exact raw_exponent j.isLt e h δ
  refine ⟨B,φ,V,U,hB,rfl,shape,pull,fun i => (hU i).1,center,raw.and eqn |>.mono (fun t hx => ⟨hx.1.1,hx.2⟩),fun l hl => ?_⟩
  let j : Fin d := ⟨l,hl⟩
  have hj : j.val < d-0 := hl
  filter_upwards [reading,eqn] with t hread hfit
  have hj' := hread.1 j
  simp only [physicalRow,mixedOrder,if_pos hj,row_input _ _ _ _ _ j hj,hE] at hj'
  rw [← center t]
  exact hj'.symm.trans (hfit j)

theorem terminal_raw_fit {d e h δ : ℕ} (hd : 0 < d) (he : 0 < e) (hδ : 0 < δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b path : ℝ → ℝ} {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ}
    (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (hG : AnalyticAt ℝ G (0,a)) (car : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart (centerHeight b e) e (e+δ) z)) :
    let k := e*(2*d-1)
    ∃ (B : ℝ → ℝ) (φ U : Fin d → ℝ → ℝ), AnalyticAt ℝ B 0 ∧ (∀ i, AnalyticAt ℝ (U i) 0) ∧
      (∀ t, centerPoint e B t = polyChart (centerHeight b e) e (e+δ) (t,path t)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v φ) z = 0) ∧
        ∀ j : Fin d, verticalDerivs j.val (kernel v φ) (centerPoint e B t) = verticalDerivs j.val F (centerPoint e B t)) ∧
      (∀ l, l<d → ∀ᶠ t in 𝓝[>] (0:ℝ), t^(k-e*l)*inputTrace v l e ((2*d-1:ℕ):ℝ)
        (fun i => centerMultiplier e (v i) B) U t = verticalDerivs l F (polyChart (centerHeight b e) e (e+δ) (t,path t))) := by
  obtain ⟨B,φ,V,U,hB,_,_,_,hU,center,fit,trace⟩ := terminal_raw_fit_with_waves hd he hδ v w hv hw hb hp p0 hG car regular
  exact ⟨B,φ,U,hB,hU,center,fit,trace⟩

end
end MixedLoewner.RamifiedTrace
