import MixedLoewner.LowRankModes
import MixedLoewner.RankSpectrum

/-! # Actual retained spectrum and its characteristic residual

This is the finite version of Proposition 18.6: the decomposition ends
at the retained cutoff and keeps its last characteristic field. No
vanishing of that field is asserted.
-/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

def CarriesRetainedRank {d R : ℕ} (v w : Fin d → ℝ) (ψ : Fin d → ℝ → ℝ) (r : Fin R)
    (e k m : ℕ) (B : ℝ → ℝ) (c : ℝ) : Prop :=
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  ∃ (U : Fin d → ℝ → ℝ) (K : Fin (R+1) → Fin d → ℝ → ℝ) (χ : Fin d → ℝ → ℝ),
    (∀ i, AnalyticAt ℝ (U i) 0) ∧ (∀ R i, AnalyticAt ℝ (K R i) 0) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t)=t^k*U i t) ∧
    (∀ R j, j<d-R.val → inputTrace v j e E H (K R) =ᶠ[𝓝 0] inputTrace v j e E H U) ∧
    (∀ R j, j<R.val → nextOutput v w j e E H (K R) =ᶠ[𝓝 0] fun _ => 0) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), χ i (characteristicAbscissa e (v i) B t) =
        t^k*(K r.castSucc i t-K r.succ i t)) ∧
    ∀ η, 0<η → ∃ A : ℝ × ℝ → ℝ, ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧
      A (0,u) = u^r.val*(c/(r.val.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+η) (k+m-e*d+η*r.val) u (characteristicY v w (kernel v χ)) A

theorem telescoping_wave_germ_with_residual {d e k : ℕ} (he : 0 < e) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (c : ℝ) (K : Fin (d+1) → ℝ → ℝ) (U φ ρ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    (source : ∀ᶠ t in 𝓝[>] (0:ℝ), φ (characteristicAbscissa e c B t) = t^k * U t)
    (first : K 0 =ᶠ[𝓝 0] U) (residual : ∀ᶠ t in 𝓝[>] (0:ℝ), ρ (characteristicAbscissa e c B t) = t^k*K (Fin.last d) t)
    (modes : ∀ r, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ r (characteristicAbscissa e c B t) =
      t^k*(K r.castSucc t - K r.succ t)) :
    φ =ᶠ[𝓝[>] 0] fun x => (∑ r, ψ r x) + ρ x := by
  apply characteristicAbscissa_cancel he hB c
  filter_upwards [source,nhdsWithin_le_nhds first,residual,eventually_all.mpr modes]
    with t hs hf hl hm
  simp only [Function.comp_apply,hs,hm,hl,← Finset.mul_sum,Finset.sum_sub_distrib,← mul_add]
  have h₁ := Fin.sum_univ_succ (fun i => K i t)
  have h₂ := Fin.sum_univ_castSucc (fun i => K i t)
  rw [hf] at h₁
  congr 1
  linarith

private theorem retained_zero_mode_companion {d : ℕ} (v w : Fin d → ℝ) :
    characteristicY v w (kernel v (fun _ _ => 0)) = fun _ => 0 := by
  have ker : kernel v (fun _ _ => 0) = fun _ => 0 := by funext z; simp [kernel,waves]
  have dirs (vs : List ℂ) : directions vs (fun _ => 0) = fun _ => 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih => funext z; simp [directions,ih]
  funext z
  simp [ker,characteristicY,dirs]


theorem physical_retained_spectrum {d e k R : ℕ} (hR : R < d) (he : 0<e) (hk : e*(d+R)≤k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (U ψ : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (pull : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t)=t^k*U i t) :
    ∃ (m : Fin R → ℕ) (c : Fin R → ℝ) (χ : Fin R → Fin d → ℝ → ℝ) (Vρ ρ : Fin d → ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (Vρ i) 0) ∧
      (∀ i x, ρ i x=(x^(e:ℝ)⁻¹)^k * Vρ i (x^(e:ℝ)⁻¹)) ∧
      (∃ K : Fin (R+1) → Fin d → ℝ → ℝ,
        (∀ r i, AnalyticAt ℝ (K r i) 0) ∧
        (∀ r j, j<d-r.val → inputTrace v j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) (K r)
          =ᶠ[𝓝 0] inputTrace v j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U) ∧
        (∀ r j, j<r.val → nextOutput v w j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) (K r)
          =ᶠ[𝓝 0] fun _ => 0) ∧
        (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ρ i (characteristicAbscissa e (v i) B t)=t^k*K (Fin.last R) i t)) ∧
      (∀ r, CarriesRetainedRank v w ψ r e k (m r) B (c r)) ∧
      (∀ r, c r=0 → (∀ l, CarriesRetainedRank v w ψ r e k l B 0) ∧ χ r=fun _ _ => 0) ∧
      (∀ r η, 0<η → ∃ A : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧
        A (0,a)=a^r.val*(c r/(r.val.factorial:ℝ)) ∧
        Carries (centerHeight B e) e (e+η) (k+m r-e*d+η*r.val) a (characteristicY v w (kernel v (χ r))) A) ∧
      ∀ η, 0<η → ∀ a : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 →
        let z := polyChart (centerHeight B e) e (e+η) p
        characteristicY v w (kernel v ψ) z = (∑ r, characteristicY v w (kernel v (χ r)) z) + characteristicY v w (kernel v ρ) z := by
  obtain ⟨K,hK,inputs,outputs,first,modes⟩ := truncated_rank_modes hR he hk v w hv hw hB U hU
  let Tr := fun (r : Fin R) (χ : Fin d → ℝ → ℝ) => ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ),
    χ i (characteristicAbscissa e (v i) B t) = t^k * (K r.castSucc i t-K r.succ i t)
  let Chart := fun (r : Fin R) (m : ℕ) (c : ℝ) (χ : Fin d → ℝ → ℝ) =>
    ∀ η : ℕ, 0<η → ∃ A : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧
      A (0,a)=a^r.val*(c/(r.val.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+η) (k+m-e*d+η*r.val) a (characteristicY v w (kernel v χ)) A
  have allModes (r : Fin R) : ∃ (m : ℕ) (c : ℝ) (χ : Fin d → ℝ → ℝ), Tr r χ ∧
      (∀ i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (χ i) x) ∧ Chart r m c χ ∧
      (c=0 → (∀ l, Chart r l 0 χ) ∧ χ=fun _ _ => 0) := by
    by_cases hz : ∀ i, (fun t => K r.castSucc i t-K r.succ i t) =ᶠ[𝓝 0] fun _ => 0
    · let χ : Fin d → ℝ → ℝ := fun _ _ => 0
      have zchart (l : ℕ) : Chart r l 0 χ := by
        intro η hη
        refine ⟨fun _ => 0,fun a => ⟨analyticAt_const,by simp,?_⟩⟩
        have ker := retained_zero_mode_companion v w
        filter_upwards with p ht
        simp [χ,ker]
      refine ⟨0,0,χ,fun i => ?_,fun _ => Eventually.of_forall fun _ => analyticAt_const,zchart _,fun _ => ⟨zchart,rfl⟩⟩
      filter_upwards [nhdsWithin_le_nhds (hz i)] with t h
      simp [χ,h]
    · obtain ⟨m,c,χ,hn,reg,reading,ang⟩ := (modes r).resolve_left hz
      have hf : (r.val.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r.val
      refine ⟨m,c*r.val.factorial,χ,reading,reg,?_,fun h => (mul_ne_zero hn hf h).elim⟩
      simpa only [Chart,mul_div_cancel_right₀ _ hf] using ang
  choose m c χ reading reg charts absent using allModes
  obtain ⟨Vρ,ρ,hVρ,shapeρ,pullρ,_⟩ := physical_modes_of_amplitudes (k:=k) he v w hv hB (K (Fin.last R)) (hK _)
  refine ⟨m,c,χ,Vρ,ρ,hVρ,shapeρ,⟨K,hK,inputs,outputs,pullρ⟩,fun r => ⟨U,K,χ r,hU,hK,pull,inputs,outputs,reading r,charts r⟩,?_,charts,?_⟩
  · intro r hz
    exact ⟨fun l => ⟨U,K,χ r,hU,hK,pull,inputs,outputs,reading r,(absent r hz).1 l⟩,(absent r hz).2⟩
  · intro η hη a
    let fields : Option (Fin R) → Fin d → ℝ → ℝ := fun r => match r with
      | none => ρ
      | some r => χ r
    have total (i : Fin d) : ψ i =ᶠ[𝓝[>] 0] fun x => ∑ r, fields r i x := by
      have tel := telescoping_wave_germ_with_residual he hB (v i) (fun r => K r i)
        (U i) (ψ i) (ρ i) (fun r => χ r i) (pull i) (first i) (pullρ i) (fun r => reading r i)
      simpa [fields,add_comm] using tel
    have regular (r : Option (Fin R)) (i : Fin d) : ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (fields r i) x := by
      cases r with
      | none => exact ordinary_profile_analytic (hVρ i) e he k (shapeρ i)
      | some r => exact reg r i
    have hs := companion_chart_sum (q:=e+η) he (by omega) hB v w hv ψ fields total regular a
    simpa [fields,add_comm] using hs

end
end MixedLoewner.RamifiedTrace
