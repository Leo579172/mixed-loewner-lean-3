import MixedLoewner.LaurentWinding

/-! # Polynomial argument principle and Rouché on arbitrary disks

Root counts use the original polynomial's multiset of complex roots. A
uniform perturbation estimate is needed only on the boundary of each disk.
The approximating polynomial may change degree and its roots may split.
-/

noncomputable section
open Complex Polynomial Filter Set Metric
open scoped Topology

namespace MixedLoewner.Analytic

/-- Roots inside the open disk with the given center and radius, with multiplicity. -/
def rootsInDisk (p : Polynomial ℂ) (c : ℂ) (r : ℝ) : ℕ :=
  (p.roots.toList.filter (fun a => decide (‖a-c‖ < r))).length

theorem rootsInDisk_zero (p : Polynomial ℂ) (r : ℝ) : rootsInDisk p 0 r = enclosed p r := by
  simp [rootsInDisk, enclosed]

private theorem shiftedFactors_wind (c : ℂ) (r : ℝ) (hr : 0 < r) (xs : List ℂ)
    (h : ∀ a ∈ xs, ‖a-c‖ ≠ r) :
    circleWinding (fun z => (xs.map (fun a => c+z-a)).prod) r
      ((xs.filter (fun a => decide (‖a-c‖ < r))).length : ℤ) := by
  induction xs with
  | nil => simpa using circleWinding_const hr 1 one_ne_zero
  | cons a xs ih =>
    have hw := linear_circle_winding hr (a-c) (h a (by simp))
    have heq : (fun z : ℂ => z-(a-c)) = (fun z => c+z-a) := by funext; ring
    rw [heq] at hw
    have hm := circleWinding_mul hw (ih (fun b hb => h _ (List.mem_cons_of_mem _ hb)))
    by_cases hp : ‖a-c‖ < r <;> simpa [hp, add_comm] using hm

/-- Winding of z ↦ p(c+z) on |z|=r counts precisely the roots in the disk about c. -/
theorem polynomial_disk_winding (p : Polynomial ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z-c‖ = r → p.eval z ≠ 0) :
    circleWinding (fun z => p.eval (c+z)) r (rootsInDisk p c r : ℤ) := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hf (c+r) (by simp [abs_of_pos hr]) (by simp)
  have ht := shiftedFactors_wind c r hr p.roots.toList (by
    intro a ha he
    exact hf a he ((Polynomial.mem_roots hp).mp (Multiset.mem_toList.mp ha)))
  apply (circleWinding_congr_on ?_).mp
    (circleWinding_const_mul (Polynomial.leadingCoeff_ne_zero.mpr hp) ht)
  intro t
  rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p)]
  conv_rhs => rw [← Multiset.coe_toList p.roots]
  rfl

/-- Polynomial Rouché on an arbitrary circle. The single strict relative estimate
implies zero-freeness of both boundaries as well as equality of the counts. -/
theorem polynomial_rouche_disk (p q : Polynomial ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (close : ∀ z : ℂ, ‖z-c‖ = r → ‖q.eval z - p.eval z‖ < ‖p.eval z‖) :
    rootsInDisk q c r = rootsInDisk p c r := by
  have hp (z : ℂ) (hz : ‖z-c‖ = r) : p.eval z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (close z hz))
  have hq (z : ℂ) (hz : ‖z-c‖ = r) : q.eval z ≠ 0 := by
    intro h
    simpa [h] using close z hz
  have hm : Continuous (fun t => c + circleMap 0 r t) := by unfold circleMap; fun_prop
  have hfg (t : ℝ) := close (c+circleMap 0 r t) (by simp [abs_of_pos hr])
  have hw := (circleWinding_iff_of_close (f := fun z => p.eval (c+z))
    (g := fun z => q.eval (c+z)) (r := r) (p.continuous.comp hm) (q.continuous.comp hm) hfg).mp
    (polynomial_disk_winding p c hr hp)
  exact_mod_cast circleWinding_unique (polynomial_disk_winding q c hr hq) hw

/-- If the center is the only possible root in the disk, its multiplicity gives its count. -/
theorem rootsInDisk_eq_count (p : Polynomial ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ a ∈ p.roots, ‖a-c‖ < r → a = c) : rootsInDisk p c r = p.roots.count c := by
  classical
  have hl (xs : List ℂ) (hxs : ∀ a ∈ xs, ‖a-c‖ < r → a=c) :
      (xs.filter (fun a => decide (‖a-c‖<r))).length = xs.count c := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ht := ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
      by_cases ha : a=c
      · subst a
        simp [hr,ht]
      · have hn : ¬ ‖a-c‖<r := fun hh => ha (hxs a (by simp) hh)
        simp [hn,ha, ht]
  unfold rootsInDisk
  rw [hl p.roots.toList (fun a ha => hs a (Multiset.mem_toList.mp ha))]
  conv_rhs => rw [← Multiset.coe_toList p.roots]
  exact (Multiset.coe_count _ _).symm

/-- Uniform convergence on the boundary permits a common positive error threshold. -/
theorem eventual_rootsInDisk_eq {ι : Type*} {l : Filter ι} (P : ι → Polynomial ℂ)
    (p : Polynomial ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z-c‖ = r → p.eval z ≠ 0)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z : ℂ, ‖z-c‖ = r →
      ‖(P i).eval z - p.eval z‖ < ε) :
    ∀ᶠ i in l, rootsInDisk (P i) c r = rootsInDisk p c r := by
  have hne : (sphere c r).Nonempty := ⟨circleMap c r 0,circleMap_mem_sphere c hr.le 0⟩
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn hne p.continuous.norm.continuousOn
  have hpos : 0 < ‖p.eval w‖ := norm_pos_iff.mpr (hf w (by simpa [mem_sphere,dist_eq_norm] using hw))
  filter_upwards [hc _ hpos] with i hi
  apply polynomial_rouche_disk _ _ _ hr
  intro z hz
  exact (hi z hz).trans_le (hmin (show z ∈ sphere c r by simpa [mem_sphere,dist_eq_norm] using hz))

/-- Every disk in any finite packet collection has its original total count
eventually and simultaneously. Overlap is allowed for this coordinatewise assertion. -/
theorem eventual_rootsInDisks_eq {ι κ : Type*} {l : Filter ι} (P : ι → Polynomial ℂ)
    (p : Polynomial ℂ) (s : Finset κ) (c : κ → ℂ) (r : κ → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) (hf : ∀ a ∈ s, ∀ z : ℂ, ‖z-c a‖ = r a → p.eval z ≠ 0)
    (hc : ∀ a ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z : ℂ, ‖z-c a‖ = r a →
      ‖(P i).eval z - p.eval z‖ < ε) :
    ∀ᶠ i in l, ∀ a ∈ s, rootsInDisk (P i) (c a) (r a) = rootsInDisk p (c a) (r a) := by
  exact (Filter.eventually_all_finset s).mpr
    (fun a ha => eventual_rootsInDisk_eq P p (c a) (hr a ha) (hf a ha) (hc a ha))

/-- Arbitrarily small disks about a center contain no other root of a fixed
polynomial, even on the closed boundary. -/
theorem exists_isolating_disk (p : Polynomial ℂ) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ a ∈ p.roots, ‖a-c‖ ≤ r → a = c := by
  classical
  let T := p.roots.toFinset.erase c
  have hn : c ∉ (T : Set ℂ) := by simp [T]
  have he : (T : Set ℂ)ᶜ ∈ 𝓝 c := T.finite_toSet.isClosed.isOpen_compl.mem_nhds hn
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp he
  have hpos := half_pos (lt_min hR hd)
  have hlt := half_lt_self (lt_min hR hd)
  refine ⟨min R d / 2, hpos, hlt.trans_le (min_le_left _ _), ?_⟩
  intro a ha ha'
  by_contra hac
  have hT : a ∈ T := Finset.mem_erase.mpr ⟨hac, Multiset.mem_toFinset.mpr ha⟩
  have hball : a ∈ ball c d := by
    simpa [mem_ball,dist_eq_norm] using ha'.trans_lt (hlt.trans_le (min_le_right _ _))
  exact (hsub hball) hT

/-- Small disjoint packets can therefore be labelled by the *original*
root multiplicity, although the perturbed roots can split. -/
theorem eventual_root_packet {ι : Type*} {l : Filter ι} (P : ι → Polynomial ℂ)
    (p : Polynomial ℂ) (hp : p ≠ 0) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ a ∈ p.roots, ‖a-c‖ ≤ r → a=c)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z : ℂ, ‖z-c‖ = r →
      ‖(P i).eval z - p.eval z‖ < ε) :
    ∀ᶠ i in l, rootsInDisk (P i) c r = p.roots.count c := by
  have hf (z : ℂ) (hz : ‖z-c‖ = r) : p.eval z ≠ 0 := by
    intro he
    have h := hs z ((Polynomial.mem_roots hp).mpr he) hz.le
    subst z
    simp only [sub_self, norm_zero] at hz
    exact hr.ne hz
  filter_upwards [eventual_rootsInDisk_eq P p c hr hf hc] with i hi
  exact hi.trans (rootsInDisk_eq_count p c hr (fun a ha ha' => hs a ha ha'.le))

end MixedLoewner.Analytic
