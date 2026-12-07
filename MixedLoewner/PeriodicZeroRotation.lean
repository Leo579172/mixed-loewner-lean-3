import MixedLoewner.FinitePeriodRotation
import Mathlib.Order.Interval.Set.Infinite

/-! # Removing the distinguished-cut restriction in weighted Rolle

The actual period bijection preserves the exact zero sets and all periodic
weights. The zero-free input case uses the nonnegative output credit.
-/
noncomputable section
open Set Finset
open scoped BigOperators
namespace MixedLoewner.Analytic

/-- A weighted inequality proved with an input zero at the left endpoint
holds at every cut. An empty input set only uses output nonnegativity. -/
theorem period_credit_of_anchored (f h : ℝ→ℝ) (vf vh : ℝ→ℤ) {T : ℝ}
    (hf : ∀t,f (t+T)=0 ↔ f t=0) (hh : ∀t,h (t+T)=0 ↔ h t=0)
    (pvf : Function.Periodic vf T) (pvh : Function.Periodic vh T)
    (pos : ∀t,h t=0 → 0≤vh t)
    (anchored : ∀a (S H : Finset ℝ), a∈S →
      (∀t,t∈S ↔ t∈Ico a (a+T) ∧ f t=0) →
      (∀t,t∈H ↔ t∈Ico a (a+T) ∧ h t=0) →
      ∑t∈S,vf t ≤ ∑t∈H,vh t)
    (a : ℝ) (S H : Finset ℝ)
    (hS : ∀t,t∈S ↔ t∈Ico a (a+T) ∧ f t=0)
    (hH : ∀t,t∈H ↔ t∈Ico a (a+T) ∧ h t=0) :
    ∑t∈S,vf t ≤ ∑t∈H,vh t := by
  classical
  rcases S.eq_empty_or_nonempty with he|⟨c,hc⟩
  · rw [he,Finset.sum_empty]
    exact Finset.sum_nonneg (fun t ht=>pos t ((hH t).mp ht).2)
  · let Sc := S.image (periodRotate T c)
    let Hc := H.image (periodRotate T c)
    have ac := ((hS c).mp hc).1.1
    have ct := ((hS c).mp hc).1.2
    have mc := periodRotate_exact ac ct S (fun t=>f t=0) hf hS
    have mh := periodRotate_exact ac ct H (fun t=>h t=0) hh hH
    have ec := periodRotate_sum ac ct S (fun t ht=>((hS t).mp ht).1) vf pvf
    have eh := periodRotate_sum ac ct H (fun t ht=>((hH t).mp ht).1) vh pvh
    rw [←ec,←eh]
    apply anchored c Sc Hc
    · exact (mc c).mpr ⟨⟨le_rfl,by linarith [((hS c).mp hc).1.1,((hS c).mp hc).1.2]⟩,((hS c).mp hc).2⟩
    · exact mc
    · exact mh

/-- A comparison proved at cuts avoiding both zero sets holds at arbitrary
cuts. The required regular cut exists because both zero sets are finite. -/
theorem period_credit_of_rootfree (f h : ℝ→ℝ) (vf vh : ℝ→ℤ) {T : ℝ}
    (hT : 0<T)
    (hf : ∀t,f (t+T)=0 ↔ f t=0) (hh : ∀t,h (t+T)=0 ↔ h t=0)
    (pvf : Function.Periodic vf T) (pvh : Function.Periodic vh T)
    (rootfree : ∀a (S H : Finset ℝ), f a≠0 → h a≠0 →
      (∀t,t∈S ↔ t∈Ico a (a+T) ∧ f t=0) →
      (∀t,t∈H ↔ t∈Ico a (a+T) ∧ h t=0) →
      ∑t∈S,vf t ≤ ∑t∈H,vh t)
    (a : ℝ) (S H : Finset ℝ)
    (hS : ∀t,t∈S ↔ t∈Ico a (a+T) ∧ f t=0)
    (hH : ∀t,t∈H ↔ t∈Ico a (a+T) ∧ h t=0) :
    ∑t∈S,vf t ≤ ∑t∈H,vh t := by
  classical
  obtain ⟨c,hc,hnot⟩ := (Set.Ioo_infinite (show a<a+T by linarith)).exists_not_mem_finset (S∪H)
  have fc : f c≠0 := fun hz=>hnot (Finset.mem_union_left H ((hS c).mpr ⟨⟨hc.1.le,hc.2⟩,hz⟩))
  have hcz : h c≠0 := fun hz=>hnot (Finset.mem_union_right S ((hH c).mpr ⟨⟨hc.1.le,hc.2⟩,hz⟩))
  have mc := periodRotate_exact hc.1.le hc.2 S (fun t=>f t=0) hf hS
  have mh := periodRotate_exact hc.1.le hc.2 H (fun t=>h t=0) hh hH
  have ec := periodRotate_sum hc.1.le hc.2 S (fun t ht=>((hS t).mp ht).1) vf pvf
  have eh := periodRotate_sum hc.1.le hc.2 H (fun t ht=>((hH t).mp ht).1) vh pvh
  rw [←ec,←eh]
  exact rootfree c _ _ fc hcz mc mh

end MixedLoewner.Analytic
