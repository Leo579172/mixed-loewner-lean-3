import MixedLoewner.InputResponse

/-! # The two complementary angular monomials of a single absorbed rank -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Starting from the measured rank-r row, the same physical wave kernel
has an input monomial of degree L=d−1−r and a companion monomial of degree
r. The central coefficients, before their Taylor factorials, are related
by the canonical positive multiplier. -/
theorem paired_physical_mode {d L r e k m : ℕ} (dim : L+r+1=d) (he : 0<e)
    (hk : e*(2*d-1)≤k) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (D : Fin d → ℝ → ℝ) (hD : ∀ i, AnalyticAt ℝ (D i) 0)
    (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (row : ∀ j : Fin d, mixedRow v w (r+1) e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) D j
      =ᶠ[𝓝[>] 0] fun t => if j.val=d-1 then t^m*C t else 0) :
    ∃ (φ : Fin d → ℝ → ℝ) (f : ℝ), (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ),
        φ i (characteristicAbscissa e (v i) B t)=t^k*D i t) ∧
      (∀ hE' : ((2*d-1:ℕ):ℝ) ≤ ((k+m:ℕ):ℝ)/e,
        C 0=inputMultiplier dim v w hv hw (((k+m:ℕ):ℝ)/e) hE' * f) ∧
      ∀ δ, 0<δ → ∃ A G : ℝ × ℝ → ℝ, ∀ a : ℝ,
        AnalyticAt ℝ A (0,a) ∧ A (0,a)=a^L*(f/(L.factorial:ℝ)) ∧
          Carries (centerHeight B e) e (e+δ) (k+m+δ*L) a (kernel v φ) A ∧
        AnalyticAt ℝ G (0,a) ∧ G (0,a)=a^r*(C 0/(r.factorial:ℝ)) ∧
          Carries (centerHeight B e) e (e+δ) (k+m-e*d+δ*r) a (characteristicY v w (kernel v φ)) G := by
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  let E' := ((k+m:ℕ):ℝ)/e
  let R : Fin d := ⟨r,by omega⟩
  have hE : ((2*d-1:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  have eqE : E'=E+(m:ℝ)/e := by simp [E',E,add_div]
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0=1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨U,hU,fac,inp,out,top⟩ := pure_mode_of_measured_row R he v w hv hw E hE H D hH h₀ hD C hC row
  rw [← eqE] at inp out top
  obtain ⟨V,φ,hV,shape,pull,output⟩ := physical_modes_of_amplitudes (k:=k+m) he v w hv hB U hU
  let I := inputTrace v L e E' H U
  have hi : AnalyticAt ℝ I 0 := by
    unfold I inputTrace
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul (normalizedIterate_analytic (hH i) (hU i) _ _ _)
  have valid (a : ℕ) (ha : a≤2*d-1) : e*a ≤ k+m := (Nat.mul_le_mul_left e ha).trans (by omega)
  have lower (j : ℕ) (hj : j<L) : inputTrace v j e E' H U =ᶠ[𝓝 0] fun _ => 0 :=
    inp j (by change j<d-(r+1); omega)
  refine ⟨φ,I 0,?_,?_,fun δ hδ => ?_⟩
  · intro i
    filter_upwards [pull i,nhdsWithin_le_nhds (fac i)] with t ht hd
    rw [ht,hd,pow_add,mul_assoc]
  · intro hE'
    rw [← top.eq_of_nhds]
    exact pure_input_companion_ratio dim v w hv hw E' hE' H U h₀ lower out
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
end
end MixedLoewner.RamifiedTrace
