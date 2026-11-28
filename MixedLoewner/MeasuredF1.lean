import MixedLoewner.MeasuredChart
import Mathlib.Analysis.Analytic.Polynomial

/-! # The signed F1 alternatives for an actual prepared packet -/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open Characteristic Crossings PolynomialSites

private theorem positive_chain {a b c : ℝ} (h : 0<a*b) (h' : 0<b*c) : 0<a*c := by
  rcases mul_pos_iff.mp h with h|h <;> rcases mul_pos_iff.mp h' with h'|h'
  · exact mul_pos h.1 h'.2
  · linarith [h.2,h'.1]
  · linarith [h.2,h'.1]
  · exact mul_pos_of_neg_of_neg h.1 h'.2

theorem eventually_eval_leading {p : ℝ[X]} (hp : p≠0) :
    ∀ᶠ R : ℝ in atTop, 0<p.eval R*p.leadingCoeff := by
  have hn := leadingCoeff_ne_zero.mpr hp
  by_cases h0 : p.natDegree=0
  · have he := eq_C_of_natDegree_eq_zero h0
    have hR (R : ℝ) : p.eval R = p.leadingCoeff := by
      have h := congrArg (Polynomial.eval R) he
      simpa only [eval_C,leadingCoeff,h0] using h
    exact Eventually.of_forall fun R => (hR R).symm ▸ mul_self_pos.mpr hn
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
  rcases lt_or_gt_of_ne hn with h|h
  · exact ((p.tendsto_atBot_of_leadingCoeff_nonpos hd h.le).eventually (eventually_lt_atBot 0)).mono
      fun _ hv => mul_pos_of_neg_of_neg hv h
  · exact ((p.tendsto_atTop_of_leadingCoeff_nonneg hd h.le).eventually (eventually_gt_atTop 0)).mono
      fun _ hv => mul_pos hv h

private theorem left_nonzero {p : ℝ[X]} (hp : p≠0) : ∀ᶠ R : ℝ in atTop, p.eval (-R)≠0 := by
  filter_upwards [(eventually_all_finset p.roots.toFinset).mpr (fun a _ => eventually_gt_atTop (-a))] with R h
  intro he
  have mem : -R∈p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)
  have := h (-R) mem
  linarith

namespace MeasuredChart
variable (D : MeasuredChart) {Y : ℂ → ℝ} {Z : ℝ×ℝ → ℝ} {k : ℕ}

/-- Dominating polynomial companion. The equality case gives agreement of the
right exterior signs, computed from the actual leading coefficients. -/
theorem dominant_measured (fit : D.Fits Y Z k)
    (iso : ∀ᶠ w : ℂ in 𝓝 0, w≠0 → realInput D.F w=0 → Y w≠0)
    (Q : ℝ[X]) (hQ : Q≠0) (hz : ∀ v : ℝ, AnalyticAt ℝ Z (0,v) ∧ Z (0,v)=Q.eval v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t ≤ (Q.natDegree:ℤ)+1 ∧
      (D.measure Y t=(Q.natDegree:ℤ)+1 → 0<D.face.leadingCoeff*Q.leadingCoeff) := by
  obtain ⟨R,hR,h0,hP,hr,hq⟩ := ((D.measure_on_interval fit iso).and
    ((eventually_gt_atTop (0:ℝ)).and ((left_nonzero D.face_ne).and
    ((eventually_eval_leading D.face_ne).and (eventually_eval_leading hQ))))).exists
  have hlr : -R ≤ R := by linarith
  have hn := hR.mono fun _ h => h.1
  have nP := left_ne_zero_of_mul (ne_of_gt hr)
  have nh : D.H (0,R)≠0 := (D.profile R).2.1 ▸ nP
  have nh' : D.H (0,-R)≠0 := (D.profile (-R)).2.1 ▸ hP
  have cap := dominant_profile_charge hlr Q hQ (fun v _ => (D.profile v).1) (fun v _ => (hz v).1)
    (fun _ _ => Eventually.of_forall fun v => (hz v).2) nh' nh (left_ne_zero_of_mul hq.ne') hn
  have sr := profile_endpoint (D.profile R).1.continuousAt (D.profile R).2.1 nP
  filter_upwards [hR,cap,nhdsWithin_le_nhds sr] with t ht hcap hsg
  obtain ⟨S,hS,hbound,he⟩ := hcap
  rw [ht.2 S hS]
  refine ⟨hbound,fun hh => ?_⟩
  exact positive_chain ((mul_comm D.face.leadingCoeff _).symm ▸ hr) (positive_chain
    ((mul_comm (D.face.eval R) _).symm ▸ hsg) (positive_chain (he hh) hq))

/-- Tied companion a J+Q, J'=P. The zeros and signs of the drift derivative
come from the analytic chart; no sign-changing or variation premise is used. -/
theorem tied_measured (fit : D.Fits Y Z k)
    (iso : ∀ᶠ w : ℂ in 𝓝 0, w≠0 → realInput D.F w=0 → Y w≠0)
    {Q J : ℝ[X]} (hQ : 0<Q.natDegree) {a : ℝ} (ha : 0<a) (hJ : J.derivative=D.face)
    (hz : ∀ v : ℝ, AnalyticAt ℝ Z (0,v) ∧ Z (0,v)=a*J.eval v+Q.eval v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t ≤ (Q.natDegree:ℤ)+1 ∧
      (D.measure Y t=(Q.natDegree:ℤ)+1 → 0<D.face.leadingCoeff*Q.leadingCoeff) := by
  have hd := (derivative_degree_lc hQ).2
  have qnz : Q≠0 := fun h => by simp [h] at hQ
  have hnat : 0 < (Q.natDegree:ℝ) := by exact_mod_cast hQ
  have dn : Q.derivative≠0 := leadingCoeff_ne_zero.mp (hd ▸ mul_ne_zero (leadingCoeff_ne_zero.mpr qnz) hnat.ne')
  obtain ⟨R,hR,h0,hP,hr,hq⟩ := ((D.measure_on_interval fit iso).and
    ((eventually_gt_atTop (0:ℝ)).and ((left_nonzero D.face_ne).and
    ((eventually_eval_leading D.face_ne).and (eventually_eval_leading dn))))).exists
  have hlr : -R ≤ R := by linarith
  have hn := hR.mono fun _ h => h.1
  have nP := left_ne_zero_of_mul hr.ne'
  have nh : D.H (0,R)≠0 := (D.profile R).2.1 ▸ nP
  have nh' : D.H (0,-R)≠0 := (D.profile (-R)).2.1 ▸ hP
  have jder : ∀ v : ℝ, deriv J.eval v = D.H (0,v) := by
    intro v
    rw [(J.hasDerivAt v).deriv,hJ,(D.profile v).2.1]
  have cap := tied_profile_charge hlr Q hQ ha J.eval (fun v _ => (D.profile v).1)
    (fun v _ => (hz v).1) (fun v _ => AnalyticOnNhd.eval_polynomial (𝕜:=ℝ) J v (Set.mem_univ v)) (fun _ _ => Eventually.of_forall jder)
    (fun _ _ => Eventually.of_forall fun v => (hz v).2) nh' nh (left_ne_zero_of_mul hq.ne') hn
  have sr := profile_endpoint (D.profile R).1.continuousAt (D.profile R).2.1 nP
  filter_upwards [hR,cap,nhdsWithin_le_nhds sr] with t ht hcap hsg
  obtain ⟨S,hS,hbound,he⟩ := hcap
  rw [ht.2 S hS]
  refine ⟨hbound,fun hh => ?_⟩
  have hout := positive_chain ((mul_comm D.face.leadingCoeff _).symm ▸ hr) (positive_chain
    ((mul_comm (D.face.eval R) _).symm ▸ hsg) (positive_chain (he hh) hq))
  rw [hd,←mul_assoc] at hout
  exact pos_of_mul_pos_left hout hnat.le

end MeasuredChart
end MixedLoewner.PuiseuxSheets
