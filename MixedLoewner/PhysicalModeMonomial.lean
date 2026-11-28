import MixedLoewner.BalancedModeChart
import MixedLoewner.PhysicalComparison

/-! # First monomial and sign of a pure characteristic mode on every finer chart -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- The measured vertical derivative and the derivative of the normalized
angular amplitude differ by exactly the chart and normalization powers. -/
theorem normalized_vertical_measurement {e s b j : ℕ} {B : ℝ → ℝ} {F : ℂ → ℝ} {W : ℝ × ℝ → ℝ}
    (hW : AnalyticAt ℝ W (0,0)) (chart : Carries B e s b 0 F W)
    (analytic : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0<p.1 → AnalyticAt ℝ F (polyChart B e s p)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t^(s*j)*verticalDerivs j F (polyChart B e s (t,0)) =
      t^b*angularDerivative W j (t,0) := by
  have line : ContinuousAt (fun t : ℝ => (t,(0:ℝ))) 0 := continuousAt_id.prodMk continuousAt_const
  have chart' := (show ∀ᶠ z : ℝ × ℝ in (𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ)), 0<z.1 →
      F (polyChart B e s z) = z.1^b*W z by simpa only [Carries,nhds_prod_eq] using chart).curry
  filter_upwards [nhdsWithin_le_nhds (line.tendsto.eventually analytic),
    nhdsWithin_le_nhds (line.tendsto.eventually hW.eventually_analyticAt),
    nhdsWithin_le_nhds chart', self_mem_nhdsWithin] with t hf hw heq ht
  let γ := fun u => polyChart B e s (t,u)
  have chain (u) : HasDerivAt γ (t^s • I) u := by
    have h : HasDerivAt (fun w : ℝ => B t + t^s*w) (t^s) u := by
      simpa using (hasDerivAt_const u (B t)).add ((hasDerivAt_id u).const_mul (t^s))
    simpa [γ,polyChart] using (hasDerivAt_const u (t^e • (1:ℂ))).add (h.smul_const I)
  have hs : AnalyticAt ℝ (fun w => W (t,w)) 0 := hw.comp (analyticAt_const.prod analyticAt_id)
  have rel : F ∘ γ =ᶠ[𝓝 0] fun w => t^b*W (t,w) := heq.mono (fun w h => h ht)
  have h := rel.iteratedDeriv_eq j
  rw [line_vertical (t^s) 0 chain (hf ht), iteratedDeriv_const_mul hs.contDiffAt (t^b)] at h
  simpa only [pow_mul,angularDerivative_slice hw j] using h

/-- A balanced analytic chart gives its rank monomial on each strict
child once its first surviving physical vertical derivative is specified.
This applies to either input or complementary fields. -/
theorem balanced_field_monomial {e k r δ : ℕ} {B : ℝ → ℝ} {F : ℂ → ℝ} {W : ℝ × ℝ → ℝ}
    (hδ : 0<δ) (hk : e*r≤k) (hW : AnalyticAt ℝ W (0,0))
    (chart : Carries (centerHeight B e) e e k 0 F W)
    (hF : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0<p.1 → AnalyticAt ℝ F (polyChart (centerHeight B e) e e p))
    (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (zero : ∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (centerPoint e B t)=0)
    (top : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs r F (centerPoint e B t)=t^(k-e*r)*C t) :
    ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a)=a^r*(C 0/(r.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+δ) (k+δ*r) a F G := by
  have center (t : ℝ) : polyChart (centerHeight B e) e e (t,0) = centerPoint e B t := by
    apply Complex.ext <;> simp only [polyChart,centerPoint,centerHeight,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
  have jets (j : ℕ) (hj : j < r) : ∀ᶠ t in 𝓝[>] (0:ℝ), angularDerivative W j (t,0) = 0 := by
    filter_upwards [normalized_vertical_measurement (j:=j) hW chart hF, zero j hj,
      self_mem_nhdsWithin] with t h hz ht
    rw [center,hz,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (ne_of_gt ht))
  have ag := (angularDerivative_analytic hW r).comp_of_eq (analyticAt_id.prod (analyticAt_const (v:=(0:ℝ)))) rfl
  have val : (fun t => angularDerivative W r (t,0)) =ᶠ[𝓝 0] C := by
    apply analytic_germ_of_right ag hC
    filter_upwards [normalized_vertical_measurement (j:=r) hW chart hF,top,self_mem_nhdsWithin] with t h hc ht
    rw [center] at h
    rw [hc,← mul_assoc,← pow_add] at h
    have heq : e*r+(k-e*r)=k := Nat.add_sub_of_le hk
    rw [heq] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt ht)) h.symm
  obtain ⟨G,g⟩ := fine_mode_monomial hW r δ hδ jets
  refine ⟨G,fun a => ⟨(g a).1,?_,?_⟩⟩
  · exact (g a).2.1.trans (by rw [show angularDerivative W r (0,0) = C 0 from val.eq_of_nhds])
  · let map := fun p : ℝ × ℝ => (p.1,p.1^δ*p.2)
    have hm : AnalyticAt ℝ map (0,a) := analyticAt_fst.prod ((analyticAt_fst.pow _).mul analyticAt_snd)
    have h0 : map (0,a) = (0,0) := by simp [map,zero_pow hδ.ne']
    have cm := chart
    unfold Carries at cm
    have eq' := hm.continuousAt.tendsto.eventually (h0.symm ▸ cm)
    filter_upwards [eq',(g a).2.2] with p hc hG ht
    have hchart : polyChart (centerHeight B e) e (e+δ) p = polyChart (centerHeight B e) e e (map p) := by
      simp only [polyChart,map,pow_add,mul_assoc]
    rw [hchart,hc ht]
    change p.1^k*W (p.1,p.1^δ*p.2) = _
    rw [hG,pow_add,mul_assoc]

/-- If the rank-r complementary derivative survives after ordinary derivative
losses and the lower complementary derivatives vanish on the center, the
actual companion field on *every* strictly finer chart starts with the
monomial determined by the surviving trace, including its sign. -/
theorem physical_mode_monomial {d e k r δ : ℕ} (he : 0 < e) (hδ : 0 < δ) (hk : e*(d+r) ≤ k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (zero : ∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v φ)) (centerPoint e B t) = 0)
    (top : ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ r e B t = t^(k-e*(d+r))*C t) :
    ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      G (0,a) = a^r * (C 0 / (r.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+δ) (k-e*d+δ*r) a (characteristicY v w (kernel v φ)) G := by
  have hk' : e*d ≤ k := (Nat.mul_le_mul_left e (Nat.le_add_right d r)).trans hk
  obtain ⟨W,hW,chart,hF⟩ := balanced_companion he hk' v w hv hB V φ hV shape
  apply balanced_field_monomial hδ (by rw [Nat.mul_add] at hk; omega) hW chart hF C hC zero
  simpa only [nextPhysical,Nat.mul_add,Nat.sub_sub] using top

end
end MixedLoewner.RamifiedTrace
