import MixedLoewner.DeficiencyLedger

/-! # A single face estimate allowing deficits from nonreal input roots -/
noncomputable section
open Filter Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PolynomialSites

/-- Above a deep root every successive derivative reduces the order by one. -/
theorem face_order_down (g : ℝ[X]) {d i j : ℕ} (hij : i≤j) (hjd : j≤d) (a : ℝ)
    (hm : j<(faceLevel g d j).rootMultiplicity a) :
    (faceLevel g d i).rootMultiplicity a = (faceLevel g d j).rootMultiplicity a-(j-i) := by
  let q := faceLevel g d j
  have iterate (n : ℕ) (hn : n≤j) : ((derivative^[n]) q).rootMultiplicity a=q.rootMultiplicity a-n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by omega)
      change j<q.rootMultiplicity a at hm
      have hpos : 0<((derivative^[n]) q).rootMultiplicity a := by omega
      have ha := (derivative_order_and_unit hpos).1
      rw [Function.iterate_succ_apply']
      omega
  have eq : faceLevel g d i = (derivative^[j-i]) q := by
    change (derivative^[d-i]) g = _
    rw [show d-i=(j-i)+(d-j) by omega,Function.iterate_add_apply]
    rfl
  rw [eq]
  exact iterate _ (by omega)

private def deepExit (g : ℝ[X]) (d : ℕ) (a : ℝ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ i < d ∧ i < (faceLevel g d i).rootMultiplicity a ∧
    (faceLevel g d (i+1)).rootMultiplicity a=0

private theorem deep_primitive {g : ℝ[X]} {d : ℕ} {a : ℝ} (h : deepExit g d a) :
    0 < (faceLevel g d 1).rootMultiplicity a := by
  obtain ⟨i,hi,hd,hdeep,_⟩ := h
  have hh := face_order_down g (i:=1) hi hd.le a hdeep
  omega

private theorem high_not_deep {g : ℝ[X]} {d : ℕ} {a : ℝ} (high : d<g.rootMultiplicity a) :
    ¬ deepExit g d a := by
  rintro ⟨i,hi,hd,_,hz⟩
  have hmm : d<(faceLevel g d d).rootMultiplicity a := by simpa [faceLevel] using high
  have hh := face_order_down g (j:=d) (i:=i+1) (by omega) le_rfl a hmm
  omega

private def surrogate (g : ℝ[X]) (d : ℕ) (v : ℝ → ℤ) (a : ℝ) : ℤ :=
  if deepExit g d a then (((faceLevel g d 0).rootMultiplicity a % 2 : ℕ):ℤ) else v a

private def small : ChartAssembly.Comparisons where
  assigned P i _ := P.arcs ≤ i
  charts _ _ _ _ h h' := (Nat.not_lt_of_ge h h').elim

private theorem surrogate_terms {g : ℝ[X]} {d : ℕ} (v : ℝ→ℤ)
    (zeroExit : ∀ a, 0<(faceLevel g d 0).rootMultiplicity a → (faceLevel g d 1).rootMultiplicity a=0 →
      v a=ChartAssembly.alternating ((faceLevel g d 0).rootMultiplicity a)
        (posSign (unitValue (faceLevel g d 0) a)) (posSign ((faceLevel g d 1).eval a))) :
    FaceTerminals small g d (surrogate g d v) := by
  constructor
  · intro a hp hs
    exact ⟨_,rfl, by rw [surrogate,if_neg (fun h => (deep_primitive h).ne' hs),zeroExit a hp hs]⟩
  · intro i hi hd a hp hs
    let n := (faceLevel g d 0).rootMultiplicity a % 2
    let P : SignedInduction.Packet := ⟨n,n,posSign (unitValue (faceLevel g d 0) a),le_rfl,rfl⟩
    have hDeep : deepExit g d a := ⟨i,hi,hd,hp,hs⟩
    exact ⟨P, by simp [P,n,surrogate,hDeep],rfl,by simp [P,n],show n ≤ i by dsimp [n]; omega⟩

private theorem sumBy_map {α β : Type} (s : List α) (f : α → β) (w : β → ℤ) :
    Ray.sumBy w (s.map f) = (s.map fun x => w (f x)).sum := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [Ray.sumBy,ih]

theorem face_totalWeight_sum (g : ℝ[X]) (d i : ℕ) (v : ℝ → ℤ) (r : ℝ → ℕ) :
    Ray.totalWeight i (faceSites g d v r) =
      ∑ a ∈ faceRoots g d, Ray.weight i ((faceLevel g d i).rootMultiplicity a) (v a) := by
  rw [Ray.totalWeight,faceSites,sumBy_map]
  exact (((faceRoots g d).sort_perm_toList _).map _).sum_eq.trans ((faceRoots g d).sum_map_toList _)

theorem face_realCount_sum (g : ℝ[X]) (d : ℕ) (v : ℝ → ℤ) (r : ℝ → ℕ) :
    Ray.realCount (faceSites g d v r) = ∑ a ∈ faceRoots g d, (r a:ℤ) := by
  rw [Ray.realCount,faceSites,sumBy_map]
  exact (((faceRoots g d).sort_perm_toList _).map _).sum_eq.trans ((faceRoots g d).sum_map_toList _)

/-- Actual terminal signs at rank zero and the number of projected roots
at each site suffice with one unit of slack for each nonreal root of g. -/
theorem defective_face_bound {g : ℝ[X]} {d : ℕ} (hg : d<g.natDegree) (v : ℝ → ℤ)
    (zeroCharge : ∀ a, (faceLevel g d 0).rootMultiplicity a=0 → v a=0)
    (capacity : ∀ a, v a ≤ ((faceLevel g d 0).rootMultiplicity a:ℤ))
    (zeroExit : ∀ a, 0<(faceLevel g d 0).rootMultiplicity a → (faceLevel g d 1).rootMultiplicity a=0 →
      v a=ChartAssembly.alternating ((faceLevel g d 0).rootMultiplicity a)
        (posSign (unitValue (faceLevel g d 0) a)) (posSign ((faceLevel g d 1).eval a))) :
    (∑ a ∈ faceRoots g d,v a) ≤ (d:ℤ) + (∑ a ∈ faceRoots g d,Ray.weight d (g.rootMultiplicity a) (v a)) +
      ((g.natDegree-g.roots.card:ℕ):ℤ) := by
  let S := faceRoots g d
  let V := surrogate g d v
  let n (a : ℝ) := (faceLevel g d 0).rootMultiplicity a
  have first (a : ℝ) : v a ≤ Ray.weight 0 (n a) (V a) + (faceCost g d a:ℤ) := by
    by_cases hz : n a=0
    · simp [Ray.weight,hz,zeroCharge a hz]
    by_cases he : deepExit g d a
    · obtain ⟨i,hip,hid,hd,hs⟩ := he
      have hv : 0 ≤ V a := by
        rw [show V a=(((n a)%2:ℕ):ℤ) from if_pos ⟨i,hip,hid,hd,hs⟩]; positivity
      have ci : criticalCost (faceLevel g d (i+1)) a ≤ faceCost g d a :=
        Finset.single_le_sum (f:=fun j => criticalCost (faceLevel g d (j+1)) a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hid)
      rw [criticalCost,hs,if_pos rfl,faceLevel_derivative _ hid] at ci
      have hn : n a = (faceLevel g d i).rootMultiplicity a-i := (projected_order_sign g hid.le a hd).1
      have cap := capacity a
      change v a ≤ (n a:ℤ) at cap
      rw [Ray.weight,if_neg hz,if_neg (by omega)]
      omega
    · simp [Ray.weight,hz,V,surrogate,he]
  have last (a : ℝ) : Ray.weight d (g.rootMultiplicity a) (V a)=Ray.weight d (g.rootMultiplicity a) (v a) := by
    by_cases big : d<g.rootMultiplicity a
    · rw [show V a=v a by simp [V,surrogate,high_not_deep big]]
    · simp [Ray.weight,Nat.le_of_not_lt big]
  have hs := polynomial_face_weight_bound hg (fun _ => 0) (surrogate_terms v zeroExit)
  rw [face_totalWeight_sum,face_totalWeight_sum] at hs
  change (∑ a ∈ S,Ray.weight 0 (n a) (V a)) ≤ (d:ℤ) + ∑ a ∈ S,Ray.weight d ((faceLevel g d d).rootMultiplicity a) (V a) at hs
  simp only [faceLevel,Nat.sub_self,Function.iterate_zero_apply,last] at hs
  have ini := Finset.sum_le_sum (s:=S) (fun a _ => first a)
  rw [Finset.sum_add_distrib,←Nat.cast_sum] at ini
  have cost := sum_face_cost g d S
  have cap := (faceLevel g d 0).card_roots'
  have deg := faceLevel_degree g d 0 hg
  change (∑ a ∈ S,v a) ≤ (d:ℤ) + (∑ a ∈ S,Ray.weight d (g.rootMultiplicity a) (v a)) + _
  omega

end MixedLoewner.PolynomialSites
