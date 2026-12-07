import MixedLoewner.ResidualKernelGerms
import MixedLoewner.ResidualTaylorTransport

/-! # Transport of the inherited characteristic residual

This is the K-part of the paper's Lemma 20.3. The correction has zero
input rows. Its old angular output rows improve its normalization by the
rank-dependent inverse trace theorem; cancellation of the matching Taylor
polynomials then gives the inherited weight on every strictly finer chart.
-/
noncomputable section
open Filter Set Complex MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace

/-- The residual with the old kernel's input rows and zero low output rows
inherits the coarse companion weight, with precisely the rank times the
change of chart scale. No nonvanishing of the old profile is required. -/
theorem residual_inherited_kernel_transport {d r e k δ η ω : ℕ}
    (hr : r<d) (he : 0<e) (hk : e*(d+r)≤k) (hδ : 0<δ) (hη : δ<η)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b path : ℝ → ℝ} (hb : AnalyticAt ℝ b 0)
    (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    (φ V ψ W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (shφ : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (shψ : ∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^k*W i (x^(e:ℝ)⁻¹))
    {Q : ℝ×ℝ → ℝ} (hQ : AnalyticAt ℝ Q (0,a))
    (coarse : Carries (centerHeight b e) e (e+δ) ω a
      (characteristicY v w (kernel v φ)) Q)
    (input : ∀ j<d-r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v ψ) (centerPoint e (shiftedHeight b path δ) t)=
      verticalDerivs j (kernel v φ) (centerPoint e (shiftedHeight b path δ) t))
    (output : ∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v ψ))
        (centerPoint e (shiftedHeight b path δ) t)=0) :
    ∃ G : ℝ×ℝ → ℝ, ∀ u : ℝ, AnalyticAt ℝ G (0,u) ∧
      Carries (centerHeight (shiftedHeight b path δ) e) e (e+η)
        (ω+r*(η-δ)) u (characteristicY v w (kernel v ψ)) G := by
  let B := shiftedHeight b path δ
  have hB : AnalyticAt ℝ B 0 := shiftedHeight_analytic hb hp δ
  let D := fun i x => φ i x-ψ i x
  let VD := fun i x => V i x-W i x
  have hVD (i) : AnalyticAt ℝ (VD i) 0 := (hV i).sub (hW i)
  have shD (i) (x : ℝ) : D i x=(x^(e:ℝ)⁻¹)^k*VD i (x^(e:ℝ)⁻¹) := by
    simp only [D,VD,shφ,shψ,mul_sub]
  have regφ := normalized_center_regular he v hB φ V hV shφ
  have regψ := normalized_center_regular he v hB ψ W hW shψ
  have inD (j : ℕ) (hj : j<d-r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v D) (centerPoint e B t)=0 := by
    filter_upwards [regφ,regψ,input j hj] with t hφ hψ hin
    rw [vertical_kernel_sub v φ ψ j _ hφ hψ,hin,sub_self]
  have outD (j : ℕ) (hj : j<r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v D)) (centerPoint e B t)=
      verticalDerivs j (characteristicY v w (kernel v φ)) (centerPoint e B t) := by
    filter_upwards [regφ,regψ,output j hj] with t hφ hψ hout
    rw [vertical_companion_sub v w hv φ ψ j _ hφ hψ,hout,sub_zero]
  have oldRegular : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,a), 0<p.1 →
      AnalyticAt ℝ (characteristicY v w (kernel v φ))
        (polyChart (centerHeight b e) e (e+δ) p) :=
    (old_chart_regular he (by omega) v w hb a φ V hV shφ
      (analyticAt_const (v:=(0:ℝ)))).mono (fun p h ht => (h ht).2.2.2)
  choose C hC c0 reading using fun j : ℕ =>
    carried_descendant_trace hp pa hQ coarse oldRegular j
  have measurements (j : ℕ) (hj : j<r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t^((e+δ)*j)*verticalDerivs j (characteristicY v w (kernel v D))
        (centerPoint e B t)=t^ω*C j t := by
    filter_upwards [outD j hj,reading j] with t hd hc
    rw [hd,show centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,path t)
      from shiftedHeight_point e δ hδ b path t]
    exact hc
  let κ := max k (ω+e*d-(r-1)*δ)
  obtain ⟨χ,Z,hκ,weight,hZ,shχ,same⟩ := zero_input_improved_normalization hr he hk v w hv hw
    hB D VD hVD shD C (fun j _ => hC j) inD measurements
  obtain ⟨T,hT,balanced,regular⟩ := balanced_companion he
    ((Nat.mul_le_mul_left e (Nat.le_add_right d r)).trans hκ) v w hv hB Z χ hZ shχ
  have jets (j : ℕ) (hj : j<r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v φ)) (centerPoint e B t)=
      verticalDerivs j (characteristicY v w (kernel v χ)) (centerPoint e B t) := by
    filter_upwards [outD j hj,companion_center_germ_congr he v w hB D χ same j] with t hd hc
    exact hd.symm.trans hc
  obtain ⟨G,hG⟩ := inherited_field_taylor_transport hδ hη weight hp pa hQ hT
    coarse balanced oldRegular regular jets
  refine ⟨G,fun u => ⟨(hG u).1,?_⟩⟩
  have sub := companion_chart_sub he (by omega : e<e+η) v w hv hB φ V ψ W hV hW shφ shψ u
  have eq := companion_chart_congr he (by omega : e<e+η) v w hB D χ same u
  filter_upwards [(hG u).2,sub,eq] with p hg hs hc ht
  have identity : characteristicY v w (kernel v ψ) (polyChart (centerHeight B e) e (e+η) p)=
      (characteristicY v w (kernel v φ)-characteristicY v w (kernel v χ))
        (polyChart (centerHeight B e) e (e+η) p) := by
    have hsub := hs ht
    have heq := hc ht
    change characteristicY v w (kernel v D) _ = _ at hsub
    change characteristicY v w (kernel v D) _ = _ at heq
    simp only [Pi.sub_apply]
    linarith
  exact identity.trans (hg ht)

end MixedLoewner.RamifiedTrace
