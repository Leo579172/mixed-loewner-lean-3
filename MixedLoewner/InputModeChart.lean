import MixedLoewner.PhysicalModeMonomial

/-! # Effect of absorbing one pure mode on the actual input chart -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Balanced analytic chart for an undifferentiated characteristic kernel. -/
theorem balanced_input {d e k : ℕ} (he : 0<e) (v : Fin d → ℝ) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) :
    ∃ W : ℝ × ℝ → ℝ, AnalyticAt ℝ W (0,0) ∧ Carries (centerHeight B e) e e k 0 (kernel v φ) W ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0<p.1 → AnalyticAt ℝ (kernel v φ) (polyChart (centerHeight B e) e e p) := by
  choose A hA eq' using fun i => balanced_wave_derivative hB (hV i) e he k 0 (by simp) (v i) (shape i)
  let W := fun p => ∑ i, Interpolation.barycentric v i*A i p
  refine ⟨W,Finset.analyticAt_sum _ (fun i _ => analyticAt_const.mul (hA i)),?_,?_⟩
  · filter_upwards [eventually_all.mpr eq'] with p h hp
    unfold kernel waves
    change _ = p.1^k * ∑ i, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := (h i hp).2
    simp only [iteratedDeriv_zero,Nat.mul_zero,Nat.sub_zero] at hi
    rw [hi]
    ring
  · filter_upwards [eventually_all.mpr eq'] with p h hp
    unfold kernel waves
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul ((h i hp).1.comp ((coord (v i)).analyticAt _))

/-- A pure mode with its first nonzero input row at L adds an input monomial
of degree L, on every finer angular chart, with its physical Taylor coefficient. -/
theorem physical_input_monomial {d e k L δ : ℕ} (he : 0<e) (hδ : 0<δ) (hk : e*L≤k)
    (v : Fin d → ℝ) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (V φ : Fin d → ℝ → ℝ)
    (hV : ∀ i, AnalyticAt ℝ (V i) 0) (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (zero : ∀ j<L, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v φ) (centerPoint e B t)=0)
    (top : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs L (kernel v φ) (centerPoint e B t)=t^(k-e*L)*C t) :
    ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a)=a^L*(C 0/(L.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+δ) (k+δ*L) a (kernel v φ) G := by
  obtain ⟨W,hW,c,hF⟩ := balanced_input he v hB V φ hV shape
  exact balanced_field_monomial hδ hk hW c hF C hC zero top

end
end MixedLoewner.RamifiedTrace
