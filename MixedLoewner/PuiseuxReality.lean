import MixedLoewner.PuiseuxSheets
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Real Puiseux sheets and the parity of crossing counts

Real polynomial slices pair all nonreal roots by conjugation, including
multiplicity. Every conjugation-invariant subpacket therefore has the same
parity as its count of real roots of odd multiplicity. On sufficiently
small positive real slices the imaginary sign of each holomorphic Puiseux
sheet is constant.
-/
noncomputable section
open Polynomial Complex Filter
open scoped Topology ComplexConjugate
namespace MixedLoewner.PuiseuxSheets

theorem roots_conj {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p) :
    p.roots.map conj = p.roots := by
  have hc : p.roots.card = p.natDegree := by
    simpa using (natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  exact (roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective hc).trans
    (congrArg Polynomial.roots hp)

/-- All nonreal terms in a conjugation-invariant multiset form opposite pairs. -/
theorem count_conjugate_pairs (s : Multiset ℂ) (h : s.map conj = s) :
    s.card = (s.filter (fun z => z.im = 0)).card + 2 * (s.filter (fun z => 0 < z.im)).card := by
  have he : (s.filter (fun z => 0 < z.im)).card = (s.filter (fun z => z.im < 0)).card := by
    conv_lhs => rw [← h]
    simp [Multiset.filter_map,Function.comp_def]
  have hpartition (m : Multiset ℂ) : m.card = (m.filter (fun z => z.im=0)).card +
      (m.filter (fun z => 0 < z.im)).card + (m.filter (fun z => z.im < 0)).card := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      rcases lt_trichotomy z.im 0 with hlt | heq | hgt
      · simp [hlt,hlt.ne,not_lt_of_gt hlt]; omega
      · simp [heq]; omega
      · simp [hgt,hgt.ne',not_lt_of_gt hgt]; omega
  have := hpartition s
  omega

/-- The number of distinct real positions with odd multiplicity, as in
the list of sign-changing real crossings. -/
def oddRealSites (s : Multiset ℂ) : Finset ℂ :=
  let realRoots := s.filter (fun z => z.im = 0)
  realRoots.toFinset.filter (fun z => Odd (realRoots.count z))

theorem oddRealSites_parity (s : Multiset ℂ) (h : s.map conj = s) :
    (oddRealSites s).card % 2 = s.card % 2 := by
  classical
  let m := s.filter (fun z => z.im=0)
  have h2 : m.card%2 = s.card%2 := by have hcount := count_conjugate_pairs s h; dsimp [m]; omega
  apply Eq.trans _ h2
  rw [← Multiset.toFinset_sum_count_eq m,Finset.sum_nat_mod]
  apply congrArg (· % 2)
  change (m.toFinset.filter (fun z => Odd (m.count z))).card = _
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases ho : Odd (m.count z)
  · simp [ho,Nat.odd_iff.mp ho]
  · have hm : m.count z%2 = 0 := by have h' := mt Nat.odd_iff.mpr ho; omega
    simp [ho,hm]

/-- A disk centered on the real axis is conjugation-invariant, so the preceding
count and parity calculation applies to each local packet independently. -/
theorem disk_packet_conj {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p) (a r : ℝ) :
    let packet := p.roots.filter (fun z => ‖z-(a:ℂ)‖ < r)
    packet.map conj = packet := by
  have hnorm (z : ℂ) : ‖conj z-(a:ℂ)‖ = ‖z-(a:ℂ)‖ := by
    simpa using Complex.norm_conj (z-(a:ℂ))
  dsimp only
  conv_rhs => rw [← roots_conj hp]
  simp only [Multiset.filter_map,Function.comp_def,hnorm]

theorem analytic_real_sign {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    (∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), g r = 0) ∨
      (∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < g r) ∨ (∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), g r < 0) := by
  by_cases hinf : hg.order = ⊤
  · exact Or.inl ((hg.order_eq_top_iff.mp hinf).filter_mono nhdsWithin_le_nhds)
  obtain ⟨v,hv,hv0,hgerm⟩ := hg.order_ne_top_iff.mp hinf
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hv0 with hn | hp
  · right; right
    have hneg : ∀ᶠ r in 𝓝 (0:ℝ), v r < 0 := hv.continuousAt.eventually_lt_const hn
    filter_upwards [hgerm.filter_mono nhdsWithin_le_nhds,hneg.filter_mono nhdsWithin_le_nhds,hpos] with x h hx hxp
    simpa [h,smul_eq_mul] using mul_neg_of_pos_of_neg (pow_pos hxp hg.order.toNat) hx
  · right; left
    have hp' : ∀ᶠ r in 𝓝 (0:ℝ), 0 < v r := hv.continuousAt.eventually_const_lt hp
    filter_upwards [hgerm.filter_mono nhdsWithin_le_nhds,hp'.filter_mono nhdsWithin_le_nhds,hpos] with x h hx hxp
    simpa [h,smul_eq_mul] using mul_pos (pow_pos hxp hg.order.toNat) hx

/-- The real, upper, and lower classification stabilizes simultaneously for
all sheets on the oriented positive real ray. -/
theorem System.fixed_real_labels {f : ℂ → ℂ[X]} {n : ℕ} (S : System f n) :
    ∃ label : Fin S.sheets.length → SignType, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      ∀ i : Fin S.sheets.length, SignType.sign ((S.sheets.get i (r:ℂ)).im) = label i := by
  have one (i : Fin S.sheets.length) : ∃ k : SignType, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      SignType.sign ((S.sheets.get i (r:ℂ)).im) = k := by
    have hc : AnalyticAt ℝ (fun r : ℝ => (S.sheets.get i (r:ℂ)).im) 0 :=
      (Complex.imCLM.analyticAt _).comp
        (((S.convergent i).analyticAt.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt _) (by simp))
    rcases analytic_real_sign hc with h | h | h
    · exact ⟨0,h.mono (fun _ hr => sign_eq_zero_iff.mpr hr)⟩
    · exact ⟨1,h.mono (fun r hr => sign_eq_one_iff.mpr hr)⟩
    · exact ⟨-1,h.mono (fun r hr => sign_eq_neg_one_iff.mpr hr)⟩
  choose label h using one
  exact ⟨label,eventually_all.mpr h⟩

end MixedLoewner.PuiseuxSheets
