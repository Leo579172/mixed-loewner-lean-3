import MixedLoewner.PeriodicChainAssembly
import MixedLoewner.SeamedChain

/-! # Seam selection with identically zero intermediate profiles allowed -/
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant
open Crossings
variable {n : ℕ} {p q : Row} {f : ℝ→ℝ}
variable (C : PeriodicChainFunctions n p q f (2*Real.pi))

/-- All identically nonzero germs avoid zero on one common punctured
neighborhood of the chosen phase. Identically zero functions are retained. -/
theorem PeriodicChainFunctions.relaxed_seams (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, ∀ j≤n+1, C.F j=0 ∨ C.F j s≠0 := by
  classical
  have h (j : ℕ) (hj : j≤n+1) : ∀ᶠ s in 𝓝[≠] t, C.F j=0 ∨ C.F j s≠0 := by
    rcases (C.regular j hj t).eventually_eq_zero_or_eventually_ne_zero with he|he
    · have hc : AnalyticOnNhd ℝ (C.F j) univ := fun z _=>C.regular j hj z
      have az := hc.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ t) he
      exact Eventually.of_forall fun _=>Or.inl (funext fun z=>az (mem_univ z))
    · exact he.mono fun _ hz=>Or.inr hz
  filter_upwards [(Filter.eventually_all_finset (Finset.range (n+2))).mpr (fun j hj => h j (by have := Finset.mem_range.mp hj; omega))] with s hs j hj
  exact hs _ (Finset.mem_range.mpr (by omega))

/-- Reverse the descending order of the Euclidean chain to run the
multiplicity comparison from the order-zero input upwards. -/
def PeriodicChainFunctions.seamedChain (s : ℝ)
    (hs : ∀ j≤n+1, C.F j=0 ∨ C.F j s≠0) (hf : f s≠0) :
    SeamedChain n where
  F j := phaseTranslate (C.F (n+1-j)) s
  a j := phaseTranslate (C.a (n-j)) s
  r j := phaseTranslate (C.r (n-1-j)) s
  pair j hj := (periodPair_of_analytic
    (fun t=>phaseTranslate_analytic (C.regular _ (by omega) (t+s)))
    (fun t=>phaseTranslate_analytic (C.regular _ (by omega) (t+s)))
    (phaseTranslate_periodic (C.perF _ (by omega))) (phaseTranslate_periodic (C.perF _ (by omega)))).some
  seam j hj := by
    rcases hs (n+1-j) (by omega) with hj|hj
    · exact Or.inl (funext fun x=>by simp [phaseTranslate,hj])
    · right
      constructor
      · simpa only [phaseTranslate,zero_add] using hj
      · change C.F (n+1-j) (2*Real.pi+s)≠0
        rw [add_comm (2*Real.pi) s,C.perF (n+1-j) (by omega) s]
        exact hj
  input := by simpa [phaseTranslate,C.last] using hf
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

/-- The zero locations and orders refer to the original angular input f.
The real phase can be made arbitrarily close to zero on its positive side. -/
theorem PeriodicChainFunctions.shifted_winding_bound_of_input (hf : f≠0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ (B : PeriodPair (fun t=>C.F 0 (t+s)) (fun t=>C.F 1 (t+s))) (k : ℤ) (X : Finset ℝ),
      B.Winds k ∧ (∀ t, t∈X ↔ t∈Ioo 0 (2*Real.pi) ∧ f (t+s)=0) ∧
      ∑ t∈X, PeriodicDifferentialChain.credit n (scalarData f (t+s)).1 ≤ 2*k := by
  have seam := (C.relaxed_seams 0).filter_mono (nhdsWithin_mono _ (fun x hx=>ne_of_gt hx))
  filter_upwards [seam] with s hs
  have hfs : f s≠0 := by
    simpa only [C.last] using (hs (n+1) (by omega)).resolve_left (by simpa only [C.last] using hf)
  let D := C.seamedChain s hs hfs
  obtain ⟨k,hk⟩ := D.top_exists_winding
  have hF : D.F (n+1)=(fun t=>C.F 0 (t+s)) := by
    funext t; simp [D,PeriodicChainFunctions.seamedChain,phaseTranslate]
  have hG : D.F n=(fun t=>C.F 1 (t+s)) := by
    funext t; simp [D,PeriodicChainFunctions.seamedChain,phaseTranslate]
  let hpair := relabelPeriodPair (D.pair n le_rfl) hF hG
  have hpairW : hpair.Winds k := relabelPeriodPair_winds _ _ _ hk
  obtain ⟨X,hX,hbound⟩ := D.winding_bound hk
  have hbase : D.F 0=phaseTranslate f s := by simp [D,PeriodicChainFunctions.seamedChain,C.last]
  have han (z : ℝ) : AnalyticAt ℝ f z := C.last ▸ C.regular (n+1) (by omega) z
  have hnon : ∃ t∈(univ: Set ℝ), f t≠0 := ⟨s,mem_univ s,hfs⟩
  have orders (t : ℝ) : D.order 0 t=(scalarData f (t+s)).1 := by
    obtain ⟨x,_,hx⟩ := hnon
    have hAll : AnalyticOnNhd ℝ f univ := fun z _=>han z
    have hfin := hAll.order_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ (t+s))
      (by rw [(han x).order_eq_zero_iff.mpr hx]; simp)
    obtain ⟨J⟩ := exists_scalar_jet (han (t+s)) hfin
    simp only [SeamedChain.order,hbase,shifted_data J]
  exact ⟨hpair,k,X,hpairW,by simpa only [hbase,phaseTranslate] using hX,by simpa only [orders] using hbound⟩

end MixedLoewner.AngularSubresultant
