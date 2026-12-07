import MixedLoewner.WronskianGeometry

/-!
# Multiplicity Chebyshev bounds as bounds on actual zero jets

This formulation uses lower bounds on multiplicities, rather than choosing
the full zero set. It therefore applies directly to finite samples in the
relative Rolle induction and does not require a finiteness convention for
an identically zero function.
-/

noncomputable section
open Set Finset
open scoped BigOperators

namespace MixedLoewner.Analytic

/-- Vanishing derivatives of orders strictly less than `m`. -/
def ZeroJet (f : ℝ → ℝ) (t : ℝ) (m : ℕ) : Prop :=
  ∀ j < m, iteratedDeriv j f t = 0

/-- Every nonzero member has at most `k-1` zeros with multiplicity in each
half-open period. The finite-set formulation also covers arbitrary chosen
lower bounds on the multiplicities. -/
def ChebyshevJetBound (E : Submodule ℝ (ℝ → ℝ)) (k : ℕ) (T : ℝ) : Prop :=
  ∀ f : E, f ≠ 0 → ∀ (a : ℝ) (S : Finset ℝ) (m : ℝ → ℕ),
    (∀ t ∈ S, t ∈ Ico a (a+T)) → (∀ t ∈ S, ZeroJet f.val t (m t)) →
    ∑ t ∈ S, m t ≤ k-1

/-- The ordinary initial-jet linear map on a real analytic function space. -/
def analyticSpaceJet (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (k : ℕ) (t : ℝ) :
    E →ₗ[ℝ] (Fin k → ℝ) where
  toFun f j := iteratedDeriv j.val f.val t
  map_add' := by
    intro f g
    funext j
    exact iteratedDeriv_add ((hE f t).contDiffAt) ((hE g t).contDiffAt)
  map_smul' := by
    intro c f
    funext j
    exact iteratedDeriv_const_smul ((hE f t).contDiffAt) c

/-- The Chebyshev multiplicity bound forces uniqueness of the initial jet. -/
theorem analyticSpaceJet_injective (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) {k : ℕ} (hk : 0 < k)
    {T : ℝ} (hT : 0 < T) (hbound : ChebyshevJetBound E k T) (t : ℝ) :
    Function.Injective (analyticSpaceJet E hE k t) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro f hf
  by_contra hn
  have h := hbound f hn t {t} (fun _ => k)
    (by
      intro x hx
      have hx' := Finset.mem_singleton.mp hx
      subst x
      exact ⟨le_rfl, by linarith⟩)
    (by
      intro x hx
      have hx' := Finset.mem_singleton.mp hx
      subst x
      intro j hj
      exact congrFun hf ⟨j,hj⟩)
  simp only [sum_singleton] at h
  omega

/-- For a `k`-dimensional Chebyshev space, all `k` initial jets occur. -/
theorem analyticSpaceJet_bijective (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) {k : ℕ} (hk : 0 < k)
    {T : ℝ} (hT : 0 < T) (hbound : ChebyshevJetBound E k T)
    (B : Basis (Fin k) ℝ E) (t : ℝ) :
    Function.Bijective (analyticSpaceJet E hE k t) := by
  have hi := analyticSpaceJet_injective E hE hk hT hbound t
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_injective (analyticSpaceJet E hE k t) hi
  refine ⟨hi, ?_⟩
  have hr : Module.finrank ℝ (LinearMap.range (analyticSpaceJet E hE k t)) = k := by
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_eq_card_basis B]
    simp
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simpa using hr))

/-- A basis of a Chebyshev space has a nonsingular Wronskian everywhere. -/
theorem chebyshev_basis_wronskian_ne_zero (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) {k : ℕ} (hk : 0 < k)
    {T : ℝ} (hT : 0 < T) (hbound : ChebyshevJetBound E k T)
    (B : Basis (Fin k) ℝ E) (t : ℝ) :
    scalarWronskian (fun j => (B j).val) t ≠ 0 := by
  let e : E ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofBijective (analyticSpaceJet E hE k t)
    (analyticSpaceJet_bijective E hE hk hT hbound B t)
  have h := (e.isUnit_det B (Pi.basisFun ℝ (Fin k))).ne_zero
  have he : scalarJetMatrix (fun j => (B j).val) t =
      LinearMap.toMatrix B (Pi.basisFun ℝ (Fin k)) e := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  change (scalarJetMatrix (fun j => (B j).val) t).det ≠ 0
  rw [he]
  exact h

end MixedLoewner.Analytic
