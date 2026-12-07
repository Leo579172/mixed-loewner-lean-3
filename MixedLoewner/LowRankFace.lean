import MixedLoewner.LowRankUniqueness

/-! # Retained-rank faces with a strictly later residual

The finite rank condition must control the remaining characteristic field.
A later residual cannot change the initial angular polynomial or its sign.
-/
open Complex Filter Set Polynomial MixedLoewner.Characteristic
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- The actual rank-`R` residual, defined solely by its analytic center
amplitudes, matching input rows, and zero complementary rows. -/
def IsRetainedResidual {d : ℕ} (v w : Fin d → ℝ) (ψ : Fin d → ℝ → ℝ)
    (R e k : ℕ) (B : ℝ → ℝ) (ρ : Fin d → ℝ → ℝ) : Prop :=
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  ∃ U V : Fin d → ℝ → ℝ,
    (∀ i, AnalyticAt ℝ (U i) 0) ∧ (∀ i, AnalyticAt ℝ (V i) 0) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t)=t^k*U i t) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ρ i (characteristicAbscissa e (v i) B t)=t^k*V i t) ∧
    (∀ j, j<d-R → inputTrace v j e E H V =ᶠ[𝓝 0] inputTrace v j e E H U) ∧
    (∀ j, j<R → nextOutput v w j e E H V =ᶠ[𝓝 0] fun _ => 0)

/-- The residual is intrinsic as a physical germ; no choice of interpolation
amplitudes or ordinary representatives changes its companion. -/
theorem retained_residual_companion_congr {d e k R q : ℕ} (hR : R<d)
    (he : 0<e) (hq : e<q) (hk : e*(d+R)≤k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    (ψ ρ σ : Fin d → ℝ → ℝ) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (A : IsRetainedResidual v w ψ R e k B ρ)
    (D : IsRetainedResidual v w ψ R e k B σ) (a : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 →
      let z := polyChart (centerHeight B e) e q p
      characteristicY v w (kernel v ρ) z = characteristicY v w (kernel v σ) z := by
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((d+R:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  obtain ⟨U,V,au,av,pu,pv,iv,ov⟩ := A
  obtain ⟨U',V',au',av',pu',pv',iv',ov'⟩ := D
  have ue (i) : U i =ᶠ[𝓝 0] U' i := by
    apply analytic_germ_of_right (au i) (au' i)
    filter_upwards [pu i,pu' i,self_mem_nhdsWithin] with t ht ht' hpos
    exact mul_left_cancel₀ (pow_ne_zero k (ne_of_gt hpos)) (ht.symm.trans ht')
  have inputEq (j) : inputTrace v j e E H U =ᶠ[𝓝 0] inputTrace v j e E H U' := by
    filter_upwards [eventually_all.mpr (fun i => normalizedIterate_congr (H:=H i) (ue i) e E j)] with t h
    simp [inputTrace,h]
  have bound (j : Fin d) : mixedOrder d R j ≤ d+R := by
    have hj := j.isLt; unfold mixedOrder; split <;> omega
  have ve := cutoff_unique_bounded hR.le he v w hv hw E hE bound H V V'
    (fun i => (centerMultiplier_analytic hB _ _).1) (fun i => (centerMultiplier_analytic hB _ _).2)
    av av' (fun j hj => ((iv j hj).trans (inputEq j)).trans (iv' j hj).symm)
    (fun j hj => (ov j hj).trans (ov' j hj).symm)
  apply companion_chart_congr he hq v w hB ρ σ _ a
  intro i
  apply characteristicAbscissa_cancel he hB (v i)
  filter_upwards [pv i,pv' i,nhdsWithin_le_nhds (ve i)] with t h h' eq
  simp only [Function.comp_apply,h,h',eq]

/-- A finite sum of pure retained modes and a strictly later residual has
exactly the same initial polynomial as the finite sum. -/
theorem physical_cutoff_face_with_residual {I : Finset ℕ} {L low e q N : ℕ} {B : ℝ → ℝ}
    (hL : L ∈ I) (hlow : low ≤ L)
    (W : ℕ → ℕ) (c : ℕ → ℝ) (nonzero : ∀ i ∈ I, c i ≠ 0)
    (later : ∀ i ∈ I, L < i → W L < W i)
    (F : ℕ → ℂ → ℝ) (G : ℕ → ℝ × ℝ → ℝ)
    (modes : ∀ i ∈ I, ∀ a : ℝ, AnalyticAt ℝ (G i) (0,a) ∧ G i (0,a) = a^i*c i ∧
      Carries B e q (W i) a (F i) (G i))
    (ρ : ℂ → ℝ) (T : ℝ × ℝ → ℝ) (hN : W L < N)
    (residual : ∀ a : ℝ, AnalyticAt ℝ T (0,a) ∧ Carries B e q N a ρ T) :
    ∃ m : ℕ, ∃ Q : ℝ[X], ∃ A : ℝ × ℝ → ℝ,
      m≤W L ∧ Q ≠ 0 ∧ Q.natDegree ≤ L ∧ (Q.natDegree = L → Q.leadingCoeff = c L) ∧
      ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a) = Q.eval a ∧
        Carries B e q m a (fun z => (∑ i ∈ I.filter (fun i => low ≤ i), F i z)+ρ z) A := by
  classical
  obtain ⟨m,Q,minimal,-,evaluates,ne,deg,top⟩ := cutoff_face hL hlow W c nonzero later
  let J := I.filter (fun i => low ≤ i)
  let A := fun p : ℝ × ℝ => (∑ i ∈ J, p.1^(W i-m) * G i p) + p.1^(N-m)*T p
  have hmin : m ≤ W L := minimal L hL hlow
  have hn : m<N := hmin.trans_lt hN
  refine ⟨m,Q,A,hmin,ne,deg,top,fun a => ⟨?_,?_,?_⟩⟩
  · apply AnalyticAt.add
    · apply Finset.analyticAt_sum
      intro i hi
      exact (analyticAt_fst.pow _).mul (modes i (Finset.mem_filter.mp hi).1 a).1
    · exact (analyticAt_fst.pow _).mul (residual a).1
  · change (∑ i ∈ J, (0:ℝ)^(W i-m) * G i (0,a)) + (0:ℝ)^(N-m)*T (0,a) = _
    rw [zero_pow (by omega : N-m≠0),zero_mul,add_zero,evaluates]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hiI,hl⟩ := Finset.mem_filter.mp hi
    have h := minimal i hiI hl
    simp only [(modes i hiI a).2.1]
    split_ifs with heq
    · simp [heq]
    · simp [zero_pow (show W i-m ≠ 0 by omega)]
  · have together : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), ∀ i ∈ J, 0 < p.1 →
          F i (polyChart B e q p) = p.1^(W i)*G i p := by
      apply (Filter.eventually_all_finset J).mpr
      intro i hi
      exact (modes i (Finset.mem_filter.mp hi).1 a).2.2
    filter_upwards [together,(residual a).2] with p hp hr ht
    change (∑ i ∈ J, F i (polyChart B e q p))+ρ (polyChart B e q p) =
      p.1^m*((∑ i ∈ J, p.1^(W i-m)*G i p)+p.1^(N-m)*T p)
    rw [mul_add,Finset.mul_sum,hr ht]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiI,hl⟩ := Finset.mem_filter.mp hi
      rw [hp i hi ht,← mul_assoc,← pow_add,Nat.add_sub_of_le (minimal i hiI hl)]
    · rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hn.le]

end
end MixedLoewner.RamifiedTrace
