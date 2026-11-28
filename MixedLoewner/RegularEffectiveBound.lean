import MixedLoewner.RegularHomogeneousBound
import MixedLoewner.RegularTaylor

/-! The local index of an analytic field with regular first effective
homogeneous output is exactly the index of that homogeneous output.
The strengthened homogeneous inequality therefore transfers to every
analytic input with this regularity property. -/
noncomputable section
open Complex Filter Set Real Asymptotics
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open Analytic Crossings

/-- A regular first effective homogeneous output has exactly the same
local index as the mixed derivative of the complete analytic input. -/
theorem regular_effective_index_iff {u : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (bs : List ℂ) {M : ℕ} (he : EffectiveDegree p bs M)
    (hr : ∀ z : ℂ, ‖z‖=1 → mixed bs (inputDiagonal (p M)) z ≠ 0) (k : ℤ) :
    HasLocalIndex (mixed bs (asComplex u)) k ↔ HasLocalIndex (mixed bs (inputDiagonal (p M))) k := by
  let q := ofRealCLM.compFormalMultilinearSeries p
  let a := mixedSeries bs q
  let e := M-bs.length
  let H := mixed bs (inputDiagonal (p M))
  obtain ⟨ge,low,_⟩ := effectiveDegree_output_order he
  have act (z : ℂ) : H z = a e (fun _=>z) := by
    have h := mixed_homogeneous_component q M bs z
    simpa only [H,e,a,if_neg (not_lt.mpr ge)] using h
  let c := diagonalCoefficients (a e)
  have hform : H=realCoordinateForm e c := funext fun z=>(act z).trans (diagonal_eq_realCoordinateForm _ _)
  have hreg (z : ℂ) (hz : ‖z‖=1) : realCoordinateForm e c z≠0 := hform ▸ hr z hz
  have hz : (fun z => H z-realCoordinateForm e c z) =o[𝓝 0] (fun z : ℂ=> z^e) := by
    rw [hform]; simp
  have ha := mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs
  have hi := (index_of_regular_first_taylor ha low (fun z hz=>(act z) ▸ hr z hz)).1
  have hh := (index_of_realCoordinate_leading hreg (by
    exact (mixed_analyticAt (inputDiagonal_analytic (p M) 0) bs).eventually_continuousAt) hz).1
  constructor
  · intro h; exact localIndex_unique h hi ▸ hh
  · intro h; exact localIndex_unique h hh ▸ hi

set_option maxHeartbeats 800000 in
/-- Arbitrarily high effective degrees and arbitrary higher Taylor terms
are allowed; no separate isolated-zero hypothesis is necessary. -/
theorem regular_effective_mixed_bound {u : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    {M : ℕ} (he : EffectiveDegree p (b::bs) M)
    (hr : ∀ z : ℂ, ‖z‖=1 → mixed (b::bs) (inputDiagonal (p M)) z ≠ 0) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ) ≤ k := by
  let l := b::bs
  obtain ⟨ge,low,_⟩ := effectiveDegree_output_order he
  by_cases h : bs.length ≤ M-l.length
  · obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le ge
    have e : M=m+(b::bs).length := by omega
    clear eq; subst M
    obtain ⟨k,hk,lb,_⟩ := regular_homogeneous_multiplicity_bound b bs hb m (by dsimp [l] at h; omega)
      (p _) (fun t=>hr _ (angle_norm t))
    exact ⟨k,(regular_effective_index_iff hp l he hr k).mpr hk,lb⟩
  · let q := ofRealCLM.compFormalMultilinearSeries p
    have hreg (z : ℂ) (hz : ‖z‖=1) : mixedSeries l q (M-l.length) (fun _=>z)≠0 := by
      have e := mixed_homogeneous_component q M l z
      rw [if_neg (not_lt.mpr ge)] at e
      exact e ▸ hr z hz
    exact mixed_bound_of_regular_first_taylor (u:=u) (bs:=l) (p:=mixedSeries l q) (e:=M-l.length)
      (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l)
      ((Nat.le_of_lt (Nat.lt_of_not_ge h)).trans (Nat.le_succ bs.length)) low hreg

/-- The analytic angular-input multiplicity bound at a regular effective
degree in the high-degree range. The output index belongs to the complete
analytic germ and the counted roots belong to the first effective input. -/
theorem regular_effective_multiplicity_bound {u : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : bs.length≤m) (he : EffectiveDegree p (b::bs) (m+(b::bs).length))
    (hr : ∀ z : ℂ, ‖z‖=1 → mixed (b::bs) (inputDiagonal (p (m+(b::bs).length))) z ≠ 0) :
    let f := angularInput (p (m+(b::bs).length))
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ) ≤ k ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ,
        (∀t, t∈X ↔ t∈Ioo 0 (2*π) ∧ f (t+s)=0) ∧ (∑t∈X, ((scalarData f (t+s)).1:ℤ)) ≤ 2*(k+(b::bs).length) := by
  obtain ⟨k,hk,hbnd,hs⟩ := regular_homogeneous_multiplicity_bound b bs hb m hm (p _) (fun t=>hr _ (angle_norm t))
  exact ⟨k,(regular_effective_index_iff hp (b::bs) he hr k).mpr hk,hbnd,hs⟩

end MixedLoewner.SlopeOperator
