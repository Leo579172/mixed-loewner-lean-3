import MixedLoewner.PeriodicChainFunctions
import MixedLoewner.PeriodicHolomorphic
import MixedLoewner.AngularChainWinding

/-! # Displaced winding of the periodic monic-division profiles

A single shift avoids the zeros of every nontrivial level, simultaneously.
The shifted periodic profiles have holomorphic representatives with the
required seam closure. Their actual displaced winding satisfies the
multiplicity inequality of the positive differential chain. -/
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant
open Crossings
variable {n : ℕ} {p q : Row} {f : ℝ→ℝ}
variable (C : PeriodicChainFunctions n p q f (2*Real.pi))

theorem PeriodicChainFunctions.nearby_seams (hn : ∀ j≤n+1, ∃ t, C.F j t≠0) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, ∀ j≤n+1, C.F j s≠0 := by
  have h (j : ℕ) (hj : j≤n+1) : ∀ᶠ s in 𝓝[≠] t, C.F j s≠0 := by
    refine ((C.regular j hj t).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
    intro he
    obtain ⟨x,hx⟩ := hn j hj
    have hc : AnalyticOnNhd ℝ (C.F j) univ := fun z _=>C.regular j hj z
    exact hx (hc.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ t) he (mem_univ x))
  filter_upwards [(Filter.eventually_all_finset (Finset.range (n+2))).mpr (fun j hj => h j (by have := Finset.mem_range.mp hj; omega))] with s hs j hj
  exact hs _ (Finset.mem_range.mpr (by omega))

def phaseTranslate (v : ℝ→ℝ) (a : ℝ) (x : ℝ) := v (x+a)

theorem phaseTranslate_analytic {v : ℝ→ℝ} {a t : ℝ} (ha : AnalyticAt ℝ v (t+a)) :
    AnalyticAt ℝ (phaseTranslate v a) t := by
  have he : AnalyticAt ℝ (fun z : ℝ=>z+a) t := analyticAt_id.add analyticAt_const
  exact ha.comp_of_eq he rfl

theorem phaseTranslate_periodic {v : ℝ→ℝ} {a P : ℝ} (hv : Function.Periodic v P) :
    Function.Periodic (phaseTranslate v a) P := fun x=>by simpa [phaseTranslate,add_right_comm (x+P) a,add_right_comm x P] using hv (x+a)

theorem phaseTranslate_deriv (v : ℝ→ℝ) (a : ℝ) (x : ℝ) :
    deriv (phaseTranslate v a) x=deriv v (x+a) := deriv_comp_add_const _ _ _

/-- Reverse the descending order of the Euclidean chain to run the
multiplicity comparison from the order-zero input upwards. -/
def PeriodicChainFunctions.differentialChain (s : ℝ) (hs : ∀ j≤n+1, C.F j s≠0) :
    PeriodicDifferentialChain n where
  F j := phaseTranslate (C.F (n+1-j)) s
  a j := phaseTranslate (C.a (n-j)) s
  r j := phaseTranslate (C.r (n-1-j)) s
  pair j hj := (periodPair_of_analytic
    (fun t=>phaseTranslate_analytic (C.regular _ (by omega) (t+s)))
    (fun t=>phaseTranslate_analytic (C.regular _ (by omega) (t+s)))
    (phaseTranslate_periodic (C.perF _ (by omega))) (phaseTranslate_periodic (C.perF _ (by omega)))).some
  seam₀ j hj := by simpa [phaseTranslate] using hs (n+1-j) (by omega)
  seam₁ j hj := by
    change C.F (n+1-j) (2*Real.pi+s)≠0
    rw [add_comm (2*Real.pi) s,C.perF (n+1-j) (by omega) s]
    exact hs _ (by omega)
  regularA j hj t _ := phaseTranslate_analytic (C.along _ (by omega) _)
  regularR j hj t _ := phaseTranslate_analytic ((C.positive _ (by omega) _).1)
  positive j hj t _ := (C.positive _ (by omega) _).2
  bottom t _ := by
    have ht (v : ℝ) := congrFun C.terminal (v+s)
    have hv : n+1-1=n := by omega
    filter_upwards with x
    change phaseTranslate (C.F (n+1-1)) s x = deriv (phaseTranslate (C.F (n+1-0)) s) x + _
    simp only [hv,Nat.sub_zero,C.last,phaseTranslate_deriv,Pi.mul_apply,phaseTranslate]
    exact ht x
  comparison j hj t _ := by
    have hh := C.recurrence (n-1-j) (by omega)
    have e1 : n+1-(j+2)=n-1-j := by omega
    have e2 : n+1-(j+1)=n-1-j+1 := by omega
    have e3 : n+1-j=n-1-j+2 := by omega
    have e4 : n-(j+1)=n-1-j := by omega
    filter_upwards with x
    change phaseTranslate (C.F (n+1-(j+2))) s x = deriv (phaseTranslate (C.F (n+1-(j+1))) s) x + _ - _
    simp only [e1,e2,e3,e4,phaseTranslate_deriv,Pi.mul_apply,phaseTranslate]
    exact congrFun hh (x+s)

theorem shifted_data {g : ℝ→ℝ} {s t : ℝ} (J : ScalarJet g (t+s)) :
    scalarData (phaseTranslate g s) t=scalarData g (t+s) := by
  let V := phaseTranslate J.unit s
  let hg : ScalarJet (phaseTranslate g s) t := {
    order := J.order
    unit := V
    regular := phaseTranslate_analytic J.regular
    nonzero := J.nonzero
    expansion := by
      have hc : Continuous (fun z : ℝ=>z+s) := continuous_id.add continuous_const
      filter_upwards [hc.continuousAt.tendsto.eventually J.expansion] with z hz
      simpa [phaseTranslate,V] using hz }
  exact hg.data.trans J.data.symm

def relabelPeriodPair {F G F' G' : ℝ→ℝ} (B : PeriodPair F G) (hF : F=F') (hG : G=G') : PeriodPair F' G' :=
  hF ▸ hG ▸ B

theorem relabelPeriodPair_winds {F G F' G' : ℝ→ℝ} (B : PeriodPair F G) {k : ℤ}
    (hF : F=F') (hG : G=G') (hw : B.Winds k) : (relabelPeriodPair B hF hG).Winds k := by
  subst F' G'; exact hw

/-- The zero locations and orders refer to the original angular input f.
The real phase can be made arbitrarily close to zero on its positive side. -/
theorem PeriodicChainFunctions.shifted_winding_bound (hn : ∀ j≤n+1, ∃ t, C.F j t≠0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ (B : PeriodPair (fun t=>C.F 0 (t+s)) (fun t=>C.F 1 (t+s))) (k : ℤ) (X : Finset ℝ),
      B.Winds k ∧ (∀ t, t∈X ↔ t∈Ioo 0 (2*Real.pi) ∧ f (t+s)=0) ∧
      ∑ t∈X, PeriodicDifferentialChain.credit n (scalarData f (t+s)).1 ≤ 2*k := by
  have seam := (C.nearby_seams hn 0).filter_mono (nhdsWithin_mono _ (fun x hx=>ne_of_gt hx))
  filter_upwards [seam] with s hs
  let D := C.differentialChain s hs
  obtain ⟨k,hk⟩ := (D.pair n le_rfl).exists_winding (D.seam₀ n (by omega)) (D.seam₁ n (by omega))
  have hF : D.F (n+1)=(fun t=>C.F 0 (t+s)) := by
    funext t; simp [D,PeriodicChainFunctions.differentialChain,phaseTranslate]
  have hG : D.F n=(fun t=>C.F 1 (t+s)) := by
    funext t; simp [D,PeriodicChainFunctions.differentialChain,phaseTranslate]
  let hpair := relabelPeriodPair (D.pair n le_rfl) hF hG
  have hpairW : hpair.Winds k := relabelPeriodPair_winds _ _ _ hk
  obtain ⟨X,hX,hbound⟩ := D.winding_bound hk
  have hbase : D.F 0=phaseTranslate f s := by simp [D,PeriodicChainFunctions.differentialChain,C.last]
  have han (z : ℝ) : AnalyticAt ℝ f z := C.last ▸ C.regular (n+1) (by omega) z
  have hnon : ∃ t∈(univ: Set ℝ), f t≠0 := by simpa only [C.last,mem_univ,true_and] using hn (n+1) (by omega)
  have orders (t : ℝ) : D.order 0 t=(scalarData f (t+s)).1 := by
    obtain ⟨x,_,hx⟩ := hnon
    have hAll : AnalyticOnNhd ℝ f univ := fun z _=>han z
    have hfin := hAll.order_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ (t+s))
      (by rw [(han x).order_eq_zero_iff.mpr hx]; simp)
    obtain ⟨J⟩ := exists_scalar_jet (han (t+s)) hfin
    simp only [PeriodicDifferentialChain.order,hbase,shifted_data J]
  exact ⟨hpair,k,X,hpairW,by simpa only [hbase,phaseTranslate] using hX,by simpa only [orders] using hbound⟩

end MixedLoewner.AngularSubresultant
