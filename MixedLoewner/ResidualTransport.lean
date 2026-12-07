import MixedLoewner.ResidualKernelTransport

/-! # The complete two-source residual estimate

The retained residual splits into the part driven by the carried input
remainder and the part inherited from the old characteristic kernel.
Both parts are constructed and identified using their actual physical rows.
This gives the minimum exponent in Lemma 20.3 of the updated paper.
-/
noncomputable section
open Filter Set Complex MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace

/-- Full residual transport. In the paper's notation the two exponents are
`μ_r+r*q` and `ω-r*p+r*q`; their ramified integer forms appear explicitly.
The carried fine profile is jointly analytic, even when it vanishes. -/
theorem residual_two_source_transport {d r e k H δ η ω : ℕ}
    (hr : r<d) (he : 0<e) (hk : e*(d+r)≤k) (floor : k≤H+e*d)
    (hδ : 0<δ) (hη : δ<η)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b path : ℝ → ℝ} (hb : AnalyticAt ℝ b 0)
    (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    (φ V ρ Z : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (hZ : ∀ i, AnalyticAt ℝ (Z i) 0)
    (shφ : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (shρ : ∀ i x, ρ i x=(x^(e:ℝ)⁻¹)^k*Z i (x^(e:ℝ)⁻¹))
    {F : ℂ → ℝ} {P Q : ℝ×ℝ → ℝ}
    (hP : AnalyticAt ℝ P (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (carInput : Carries (centerHeight b e) e (e+δ) (H+d*(e+δ)) a F P)
    (carOld : Carries (centerHeight b e) e (e+δ) ω a
      (characteristicY v w (kernel v φ)) Q)
    (regular : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,a), 0<p.1 →
      AnalyticAt ℝ F (polyChart (centerHeight b e) e (e+δ) p))
    (input : ∀ j<d-r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v ρ) (centerPoint e (shiftedHeight b path δ) t)-
      verticalDerivs j (kernel v φ) (centerPoint e (shiftedHeight b path δ) t)=
      verticalDerivs j F (centerPoint e (shiftedHeight b path δ) t))
    (output : ∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v ρ))
        (centerPoint e (shiftedHeight b path δ) t)=0) :
    ∃ G : ℝ×ℝ → ℝ, ∀ u : ℝ, AnalyticAt ℝ G (0,u) ∧
      Carries (centerHeight (shiftedHeight b path δ) e) e (e+η)
        (min (H+(r+1)*δ+η*r) (ω+r*(η-δ))) u
        (characteristicY v w (kernel v ρ)) G := by
  let B := shiftedHeight b path δ
  have hB : AnalyticAt ℝ B 0 := shiftedHeight_analytic hb hp δ
  have hfloor : e*r≤H := by rw [Nat.mul_add] at hk; omega
  obtain ⟨α,A,hA,inA,outA,fineA⟩ := residual_input_transfer_at_rank hr he hδ hfloor v w hv hw
    hb hp pa hP carInput regular
  let kA := H+e*d+(r+1)*δ
  have hkA : k≤kA := floor.trans (Nat.le_add_right _ _)
  let Alow := fun i (t : ℝ) => t^(kA-k)*A i t
  have hAlow (i) : AnalyticAt ℝ (Alow i) 0 := (analyticAt_id.pow _).mul (hA i).1
  have shAlow (i) (x : ℝ) : α i x=(x^(e:ℝ)⁻¹)^k*Alow i (x^(e:ℝ)⁻¹) := by
    rw [(hA i).2]
    change (x^(e:ℝ)⁻¹)^kA*A i (x^(e:ℝ)⁻¹)=_
    simp only [Alow,←mul_assoc,←pow_add,Nat.add_sub_of_le hkA]
  let β := fun i x => ρ i x-α i x
  let T := fun i x => Z i x-Alow i x
  have hT (i) : AnalyticAt ℝ (T i) 0 := (hZ i).sub (hAlow i)
  have shβ (i) (x : ℝ) : β i x=(x^(e:ℝ)⁻¹)^k*T i (x^(e:ℝ)⁻¹) := by
    simp only [β,T,shρ,shAlow,mul_sub]
  have regρ := normalized_center_regular he v hB ρ Z hZ shρ
  have regα := normalized_center_regular he v hB α Alow hAlow shAlow
  have inβ (j : ℕ) (hj : j<d-r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v β) (centerPoint e B t)=
      verticalDerivs j (kernel v φ) (centerPoint e B t) := by
    filter_upwards [regρ,regα,input j hj,inA j hj] with t hr ha hi hin
    rw [vertical_kernel_sub v ρ α j _ hr ha,hin]
    linarith
  have outβ (j : ℕ) (hj : j<r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v β)) (centerPoint e B t)=0 := by
    filter_upwards [regρ,regα,output j hj,outA j hj] with t hr ha hi hout
    rw [vertical_companion_sub v w hv ρ α j _ hr ha,hi,hout,sub_self]
  obtain ⟨GB,hGB⟩ := residual_inherited_kernel_transport hr he hk hδ hη v w hv hw hb hp pa
    φ V β T hV hT shφ shβ hQ carOld inβ outβ
  obtain ⟨c,GA,hGA⟩ := fineA η (hδ.trans hη)
  let NA := H+(r+1)*δ+η*r
  let NB := ω+r*(η-δ)
  let N := min NA NB
  let G := fun p : ℝ×ℝ => p.1^(NA-N)*GA p+p.1^(NB-N)*GB p
  have lowA : N≤NA := min_le_left _ _
  have lowB : N≤NB := min_le_right _ _
  refine ⟨G,fun u => ⟨((analyticAt_fst.pow _).mul (hGA u).1).add
    ((analyticAt_fst.pow _).mul (hGB u).1),?_⟩⟩
  have eq := companion_chart_sub he (by omega : e<e+η) v w hv hB
    ρ Z α Alow hZ hAlow shρ shAlow u
  filter_upwards [(hGA u).2.2,(hGB u).2,eq] with p ha hb heq ht
  have rel := heq ht
  change characteristicY v w (kernel v β) _ = _ at rel
  have suma : characteristicY v w (kernel v ρ) (polyChart (centerHeight B e) e (e+η) p)=
      p.1^NA*GA p+p.1^NB*GB p := by
    rw [ha ht,hb ht] at rel
    linarith
  change _=p.1^N*G p
  rw [suma]
  simp only [G,mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le lowA,Nat.add_sub_of_le lowB]

end MixedLoewner.RamifiedTrace
