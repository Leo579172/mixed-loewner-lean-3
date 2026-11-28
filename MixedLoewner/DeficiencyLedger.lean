import MixedLoewner.PairDeficiency

/-! # Count the real-root deficiency used by all free multiple critical points -/
noncomputable section
open Filter Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PolynomialSites

def criticalCost (p : ℝ[X]) (a : ℝ) : ℕ :=
  if p.rootMultiplicity a=0 then p.derivative.rootMultiplicity a-1 else 0

/-- Rolle's theorem counts the total excess at free critical points.
Any finite set of sites may be used. -/
theorem sum_critical_cost (p : ℝ[X]) (S : Finset ℝ) :
    p.roots.card + (∑ a ∈ S, criticalCost p a) ≤ p.derivative.roots.card+1 := by
  by_cases hp : p=0
  · simp [hp,criticalCost]
  let R := p.roots.toFinset
  let N := p.derivative.roots.toFinset \ R
  let v (z : ℝ) := p.derivative.roots.count z
  have noCost (a : ℝ) (ha : a∉N) : criticalCost p a=0 := by
    by_cases hr : a∈R
    · have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
      rw [count_roots] at hpos
      simp [criticalCost,hpos.ne']
    · have hp' : a∉p.derivative.roots.toFinset := fun h => ha (mem_sdiff.mpr ⟨h,hr⟩)
      have hz := Multiset.count_eq_zero.mpr (fun h => hp' (Multiset.mem_toFinset.mpr h))
      rw [count_roots] at hz
      simp [criticalCost,hz]
  have bound : (∑ a ∈ S,criticalCost p a) ≤ ∑ a ∈ N,criticalCost p a := by
    calc
      _ = ∑ a ∈ S ∩ N,criticalCost p a := by
        apply (Finset.sum_subset (Finset.inter_subset_left) (fun a ha hn => noCost a (fun h => hn (mem_inter.mpr ⟨ha,h⟩)))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _)
  have base : p.roots.card ≤ (∑ z ∈ R,v z) + N.card + 1 := calc
    p.roots.card = ∑ z ∈ R,p.roots.count z := (Multiset.toFinset_sum_count_eq _).symm
    _ = (∑ z ∈ R,(p.rootMultiplicity z-1)) + R.card := by
      rw [Finset.card_eq_sum_ones,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
      rw [count_roots] at pos ⊢
      omega
    _ ≤ (∑ z ∈ R,v z) + (N.card+1) :=
      Nat.add_le_add (Finset.sum_le_sum fun z _ => by
        simpa only [v,count_roots] using rootMultiplicity_sub_one_le_derivative_rootMultiplicity p z)
        p.card_roots_toFinset_le_card_roots_derivative_diff_roots_succ
    _ = _ := by omega
  have free : N.card+(∑ a ∈ N,criticalCost p a)=∑ a ∈ N,v a := by
    rw [Finset.card_eq_sum_ones,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨hq,hr⟩ := mem_sdiff.mp ha
    have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)
    have zero : p.roots.count a=0 := Multiset.count_eq_zero.mpr fun h => hr (Multiset.mem_toFinset.mpr h)
    simp only [criticalCost,← count_roots,zero,if_true,v]
    omega
  have total : (∑ z ∈ R,v z)+(∑ z ∈ N,v z) = p.derivative.roots.card := by
    dsimp only [R,N,v]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union, ←
      Multiset.toFinset_sum_count_eq, ← Finset.sum_subset Finset.subset_union_right]
    intro z _ hz
    simpa only [Multiset.mem_toFinset,Multiset.count_eq_zero] using hz
  omega

def faceCost (g : ℝ[X]) (d : ℕ) (a : ℝ) : ℕ :=
  ∑ i ∈ Finset.range d, criticalCost (faceLevel g d (i+1)) a

/-- All derivative rows together consume only the fall in the real-root
deficiency of the first and final polynomials. -/
theorem sum_face_cost (g : ℝ[X]) (d : ℕ) (S : Finset ℝ) :
    g.roots.card + (∑ a ∈ S,faceCost g d a) ≤ (faceLevel g d 0).roots.card+d := by
  have per (j : ℕ) (hj : j≤d) :
      (faceLevel g d j).roots.card + (∑ i ∈ Finset.range j, ∑ a ∈ S,criticalCost (faceLevel g d (i+1)) a) ≤
        (faceLevel g d 0).roots.card+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := sum_critical_cost (faceLevel g d (j+1)) S
      rw [faceLevel_derivative _ (by omega : j<d)] at hh
      have hx := ih (by omega)
      rw [Finset.sum_range_succ]
      omega
  have hh := per d le_rfl
  simp only [faceCost,Finset.sum_comm (s:=S) (t:=Finset.range d)]
  simpa only [faceLevel,Nat.sub_self,Function.iterate_zero_apply] using hh

end MixedLoewner.PolynomialSites
