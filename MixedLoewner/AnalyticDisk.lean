import MixedLoewner.AnalyticAnnulus

/-! # Analytic disk winding and Rouché

The integer counted in a disk is the sum of the analytic vanishing orders at
its actual interior zeros. Strict boundary closeness preserves that count.
-/
noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

private theorem disk_divisor_winding {r : ℝ} (hr : 0 < r) (c : ℂ) (T : Finset ℂ)
    (n : ℂ → ℕ) (hin : ∀ a ∈ T, ‖a-c‖<r) :
    circleWinding (fun z => ∏ a ∈ T, (c+z-a)^(n a)) r (∑ a ∈ T, (n a:ℤ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using circleWinding_const hr 1 one_ne_zero
  | @insert a T ha ih =>
    have h := hin a (by simp)
    have h1 := linear_circle_winding hr (a-c) h.ne
    rw [if_pos h, show (fun z : ℂ => z-(a-c)) = (fun z => c+z-a) by funext; ring] at h1
    have h2 := ih (fun b hb => hin b (Finset.mem_insert_of_mem hb))
    simpa [ha] using circleWinding_mul (pow_circle_winding hr h1 (n a)) h2

open scoped Classical in
/-- The zeros in the open disk, with each point listed once when the set is finite. -/
def analyticDiskZeros (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : Finset ℂ :=
  if h : {a : ℂ | ‖a-c‖<r ∧ f a=0}.Finite then h.toFinset else ∅

def analyticDiskCount (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℕ :=
  ∑ a ∈ analyticDiskZeros f c r, analyticMultiplicity f a

/-- Winding and the complete interior zero list, at arbitrary complex center. -/
theorem analytic_disk_winding {f : ℂ → ℂ} (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hn : ∀ z : ℂ, ‖z-c‖=r → f z≠0) :
    (∀ a, a ∈ analyticDiskZeros f c r ↔ ‖a-c‖<r ∧ f a=0) ∧
    circleWinding (fun z => f (c+z)) r (analyticDiskCount f c r : ℤ) := by
  classical
  have hb : (c+(r:ℂ)) ∈ closedBall c r := by simp [mem_closedBall,dist_eq_norm,abs_of_pos hr]
  have hgerm : (hf _ hb).order ≠ ⊤ := by
    rw [(hf _ hb).order_eq_zero_iff.mpr (hn _ (by simp [abs_of_pos hr]))]; simp
  have ord (a : ℂ) (ha : a ∈ closedBall c r) : (hf a ha).order ≠ ⊤ :=
    hf.order_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hb ha hgerm
  obtain ⟨Z,g,hZ,hg,hgn,he⟩ := factor_analytic_zeros (isCompact_closedBall c r) hf ord
  have hZ' (a : ℂ) : a ∈ Z ↔ ‖a-c‖<r ∧ f a=0 := by
    rw [hZ, mem_closedBall,dist_eq_norm]
    exact ⟨fun ⟨h,hz⟩ => ⟨h.lt_of_ne (fun eq => hn a eq hz),hz⟩, fun ⟨h,hz⟩ => ⟨h.le,hz⟩⟩
  have hset : {a : ℂ | ‖a-c‖<r ∧ f a=0} = (Z : Set ℂ) := Set.ext (fun z => (hZ' z).symm)
  have hfin : {a : ℂ | ‖a-c‖<r ∧ f a=0}.Finite := hset ▸ Z.finite_toSet
  have hZe : analyticDiskZeros f c r = Z := by
    ext a
    simp [analyticDiskZeros,hfin,hZ']
  have himg : MapsTo (fun z : ℂ => c+z) (closedAnnulus 0 r) (closedBall c r) := by
    intro z hz
    simpa [mem_closedBall,dist_eq_norm] using hz.2
  have hom := circleWinding_iff_on_zeroFree_annulus (r := 0) (R := r) le_rfl hr.le
    (hg.comp (continuous_const.add continuous_id).continuousOn himg)
    (fun z hz => hgn _ (himg hz)) 0
  have h0 : circleWinding (fun z => g (c+z)) 0 0 := by
    have hgc := hgn c (mem_closedBall_self hr.le)
    exact ⟨fun _ => (g c).arg, continuousOn_const, fun t _ => by
      simpa [circleMap_zero] using And.intro hgc (Complex.norm_mul_exp_arg_mul_I (g c)).symm,
      by simp⟩
  have wg := hom.mp h0
  have wp := disk_divisor_winding hr c Z (analyticMultiplicity f) (fun a ha => ((hZ' a).mp ha).1)
  refine ⟨fun a => hZe ▸ hZ' a, ?_⟩
  unfold analyticDiskCount
  rw [hZe, Nat.cast_sum]
  have heq (t : ℝ) := (he (c + circleMap 0 r t) (by simp [mem_closedBall,dist_eq_norm, abs_of_pos hr])).symm
  exact (circleWinding_congr_on heq).mp (by simpa using circleWinding_mul wp wg)

/-- Rouché's theorem for two genuine holomorphic functions on a disk. -/
theorem analytic_rouche_disk {f g : ℂ → ℂ} (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hc : ∀ z : ℂ, ‖z-c‖=r → ‖g z-f z‖ < ‖f z‖) :
    analyticDiskCount g c r = analyticDiskCount f c r := by
  have hfn (z : ℂ) (hz : ‖z-c‖=r) : f z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hc z hz))
  have hgn (z : ℂ) (hz : ‖z-c‖=r) : g z ≠ 0 := by
    intro h; simpa [h] using hc z hz
  have hmap (t : ℝ) : ‖c+circleMap 0 r t-c‖=r := by simp [abs_of_pos hr]
  have mapK (t : ℝ) : c+circleMap 0 r t ∈ closedBall c r := (mem_closedBall.mpr (by simpa [dist_eq_norm] using (hmap t).le))
  have cont : Continuous (fun t => c+circleMap 0 r t) := by unfold circleMap; fun_prop
  have hclose := (circleWinding_iff_of_close (f := fun z => f (c+z)) (g := fun z => g (c+z))
    (hf.continuousOn.comp_continuous cont mapK) (hg.continuousOn.comp_continuous cont mapK)
    (fun t => hc _ (hmap t))).mp (analytic_disk_winding c hr hf hfn).2
  exact_mod_cast circleWinding_unique (analytic_disk_winding c hr hg hgn).2 hclose

theorem polynomial_eval_analyticAt (q : Polynomial ℂ) (z : ℂ) : AnalyticAt ℂ q.eval z := by
  induction q using Polynomial.induction_on' with
  | add u v hu hv => simpa only [Polynomial.eval_add] using hu.add hv
  | monomial k a =>
    simpa only [Polynomial.eval_monomial] using
      ((analyticAt_const (𝕜 := ℂ) (v := a) (x := z)).mul (analyticAt_id.pow k))

/-- Analytic and algebraic counts coincide for any boundary-zero-free polynomial. -/
theorem analyticDiskCount_polynomial (p : Polynomial ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z-c‖=r → p.eval z ≠ 0) :
    analyticDiskCount p.eval c r = rootsInDisk p c r := by
  have h : AnalyticOnNhd ℂ p.eval (closedBall c r) := fun z _ => polynomial_eval_analyticAt p z
  exact_mod_cast circleWinding_unique (analytic_disk_winding c hr h hf).2
    (polynomial_disk_winding p c hr hf)

/-- A holomorphic perturbation of a polynomial has precisely the original
center multiplicity inside any disk isolating that root, as soon as the
boundary perturbation is strictly smaller than the polynomial there. -/
theorem analytic_root_packet {f : ℂ → ℂ} (p : Polynomial ℂ) (c : ℂ) {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hs : ∀ a ∈ p.roots, ‖a-c‖ < r → a=c)
    (hc : ∀ z : ℂ, ‖z-c‖=r → ‖f z-p.eval z‖ < ‖p.eval z‖) :
    analyticDiskCount f c r = p.roots.count c := by
  have hp : AnalyticOnNhd ℂ p.eval (closedBall c r) := fun z _ => polynomial_eval_analyticAt p z
  have hn (z : ℂ) (hz : ‖z-c‖=r) : p.eval z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hc z hz))
  exact (analytic_rouche_disk c hr hp hf hc).trans
    ((analyticDiskCount_polynomial p c hr hn).trans (rootsInDisk_eq_count p c hr hs))

end MixedLoewner.Analytic
