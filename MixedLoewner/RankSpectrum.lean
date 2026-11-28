import MixedLoewner.RankUniqueness

/-! # A common system of active physical modes for a kernel and all its finer charts -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem zero_mode_companion {d : ℕ} (v w : Fin d → ℝ) :
    characteristicY v w (kernel v (fun _ _ => 0)) = fun _ => 0 := by
  have ker : kernel v (fun _ _ => 0) = fun _ => 0 := by funext z; simp [kernel,waves]
  have dirs (vs : List ℂ) : directions vs (fun _ => 0) = fun _ => 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih => funext z; simp [directions,ih]
  funext z
  simp [ker,characteristicY,dirs]

/-- Each projected rank has a common physical representative on all child
charts. The inactive ranks are identically zero and admit every lower
bound. The actual companion of the original kernel is the sum of the
representatives on every fine chart. -/
theorem physical_rank_spectrum {d e k : ℕ} (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (U ψ : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (pull : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t)=t^k*U i t) :
    ∃ (m : Fin d → ℕ) (c : Fin d → ℝ) (χ : Fin d → Fin d → ℝ → ℝ),
      (∀ r, CarriesRank v w ψ r e k (m r) B (c r)) ∧
      (∀ r, c r=0 → (∀ l, CarriesRank v w ψ r e k l B 0) ∧ χ r=fun _ _ => 0) ∧
      (∀ r η, 0<η → ∃ A : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧
        A (0,a)=a^r.val*(c r/(r.val.factorial:ℝ)) ∧
        Carries (centerHeight B e) e (e+η) (k+m r-e*d+η*r.val) a (characteristicY v w (kernel v (χ r))) A) ∧
      ∀ η, 0<η → ∀ a : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 →
        let z := polyChart (centerHeight B e) e (e+η) p
        characteristicY v w (kernel v ψ) z = ∑ r, characteristicY v w (kernel v (χ r)) z := by
  obtain ⟨K,hK,inputs,outputs,first,last,modes⟩ := automatic_rank_modes he hk v w hv hw hB U hU
  let Tr := fun (r : Fin d) (χ : Fin d → ℝ → ℝ) => ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ),
    χ i (characteristicAbscissa e (v i) B t) = t^k * (K r.castSucc i t-K r.succ i t)
  let Chart := fun (r : Fin d) (m : ℕ) (c : ℝ) (χ : Fin d → ℝ → ℝ) =>
    ∀ η : ℕ, 0<η → ∃ A : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧
      A (0,a)=a^r.val*(c/(r.val.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+η) (k+m-e*d+η*r.val) a (characteristicY v w (kernel v χ)) A
  have allModes (r : Fin d) : ∃ (m : ℕ) (c : ℝ) (χ : Fin d → ℝ → ℝ), Tr r χ ∧
      (∀ i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (χ i) x) ∧ Chart r m c χ ∧
      (c=0 → (∀ l, Chart r l 0 χ) ∧ χ=fun _ _ => 0) := by
    by_cases hz : ∀ i, (fun t => K r.castSucc i t-K r.succ i t) =ᶠ[𝓝 0] fun _ => 0
    · let χ : Fin d → ℝ → ℝ := fun _ _ => 0
      have zchart (l : ℕ) : Chart r l 0 χ := by
        intro η hη
        refine ⟨fun _ => 0,fun a => ⟨analyticAt_const,by simp,?_⟩⟩
        have ker := zero_mode_companion v w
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
  refine ⟨m,c,χ,fun r => ⟨U,K,χ r,hU,hK,pull,inputs,outputs,reading r,charts r⟩,?_,charts,?_⟩
  · intro r hz
    exact ⟨fun l => ⟨U,K,χ r,hU,hK,pull,inputs,outputs,reading r,(absent r hz).1 l⟩,(absent r hz).2⟩
  · intro η hη a
    apply companion_chart_sum he (by omega) hB v w hv ψ χ _ reg a
    intro i
    exact telescoping_wave_germ he hB (v i) (fun R => K R i) (U i) (ψ i) (fun r => χ r i)
      (pull i) (first i) (last i) (fun r => reading r i)

end
end MixedLoewner.RamifiedTrace
