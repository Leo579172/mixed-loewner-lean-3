import MixedLoewner.StraightRayIdentity
import MixedLoewner.IntrinsicMixedBound

/-! Global winding computed by summing actual signed crossings in the
individual boundary-root charts. The angular windows and rotations are
fixed before choosing the small physical radius. -/
noncomputable section
open Filter Set Polynomial MixedLoewner.Crossings
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

def boundaryMultiplicity (Q : ℂ[X]) : ℤ := ∑ u ∈ boundaryRoots Q, (Q.roots.count u : ℤ)

def realCrossingSites (g : ℝ → ℂ) (r : ℝ) : Finset ℝ := by
  classical
  exact if h : {t : ℝ | t ∈ Ioo (-r) r ∧ (g t).re = 0}.Finite then h.toFinset else ∅

def chartCharge (g : ℝ → ℂ) (r : ℝ) : ℤ :=
  ∑ t ∈ realCrossingSites g r, crossingCharge g t

theorem actual_chartCharge {g : ℝ → ℂ} {r : ℝ} {D : ℤ}
    (h : ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
      ∑ t ∈ S, crossingCharge g t = D) : chartCharge g r = D := by
  classical
  obtain ⟨S,hS,he⟩ := h
  have eq : {t : ℝ | t ∈ Ioo (-r) r ∧ (g t).re = 0} = (S : Set ℝ) := Set.ext fun t => (hS t).symm
  have hf : {t : ℝ | t ∈ Ioo (-r) r ∧ (g t).re = 0}.Finite := eq ▸ S.finite_toSet
  have hsites : realCrossingSites g r = S := by
    rw [realCrossingSites,dif_pos hf]
    ext t
    rw [Set.Finite.mem_toFinset]
    exact (hS t).symm
  simpa only [chartCharge,hsites] using he

/-- The sum can use actual straight or curved slice charges whenever their
individual crossing identities have been derived. -/
theorem sum_ray_charges {Q : ℂ[X]} {k : ℤ} (e : ℕ) (n : ℂ → ℕ) (D : ℂ → ℤ)
    (hw : k = (enclosed Q 1 : ℤ) - e + (∑ u ∈ boundaryRoots Q, n u : ℕ))
    (hi : ∀ u ∈ boundaryRoots Q, D u = (Q.roots.count u:ℤ) - 2*(n u:ℤ)) :
    2*k = 2*((enclosed Q 1 : ℤ)-e) + boundaryMultiplicity Q - ∑ u ∈ boundaryRoots Q, D u := by
  have sums := Finset.sum_congr (s₁:=boundaryRoots Q) rfl hi
  rw [sums,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Nat.cast_sum] at hw
  unfold boundaryMultiplicity
  omega

theorem global_straight_ray_formula {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    (W : AngularPacketWindow (initialAngular p e)) {ε : ℝ} (hε : 0 < ε) :
    let Q := initialAngular p e
    ∃ (c : ℂ → ℂ) (r : ℂ → ℝ), (∀ u ∈ boundaryRoots Q, c u ≠ 0 ∧ 0 < r u ∧ r u < ε) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, 2*k = 2*((enclosed Q 1 : ℤ)-e)+boundaryMultiplicity Q-
        ∑ u ∈ boundaryRoots Q, chartCharge (straightChart f e (c u) u ρ) (r u) := by
  classical
  let Q := initialAngular p e
  have one (u : ℂ) : ∃ (c : ℂ) (r : ℝ), u ∈ boundaryRoots Q → c ≠ 0 ∧ 0<r ∧ r<ε ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, chartCharge (straightChart f e c u ρ) r =
        (Q.roots.count u:ℤ)-2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) := by
    by_cases hu : u ∈ boundaryRoots Q
    · obtain ⟨c,r,hc,hr,he,hh⟩ := straight_ray_packet_identity hp lower first hi W hu hε
      exact ⟨c,r,fun _ => ⟨hc,hr,he,hh.mono fun _ h => actual_chartCharge h.2.2.2⟩⟩
    · exact ⟨1,1,fun h => (hu h).elim⟩
  choose c r prop using one
  refine ⟨c,r,fun u hu => ⟨(prop u hu).1,(prop u hu).2.1,(prop u hu).2.2.1⟩,?_⟩
  filter_upwards [analytic_packet_formula_at hp lower first hi hk W,
    (eventually_all_finset _).mpr (fun u hu => (prop u hu).2.2.2)] with ρ h he
  exact sum_ray_charges e _ _ h.1 he

/-- The remaining signed estimate can be posed directly on genuine straight
slices. The parameter b allows either the ordinary target (b=0) or a prescribed
branch refinement. Every geometric quantity in the right side is evaluated
on the given field or its actual leading polynomial. -/
theorem index_bound_iff_straight_charges {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    (W : AngularPacketWindow (initialAngular p e)) {ε : ℝ} (hε : 0 < ε) (b d : ℕ) :
    let Q := initialAngular p e
    ∃ (c : ℂ → ℂ) (r : ℂ → ℝ), (∀ u ∈ boundaryRoots Q, c u ≠ 0 ∧ 0 < r u ∧ r u < ε) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ((b : ℤ)-d ≤ k ↔
        ∑ u ∈ boundaryRoots Q, chartCharge (straightChart f e (c u) u ρ) (r u) ≤
          2*((enclosed Q 1 : ℤ)-e+d-b)+boundaryMultiplicity Q) := by
  obtain ⟨c,r,hs,hi⟩ := global_straight_ray_formula hp lower first hi hk W hε
  refine ⟨c,r,hs,hi.mono ?_⟩
  intro ρ h
  omega

end MixedLoewner.Analytic
