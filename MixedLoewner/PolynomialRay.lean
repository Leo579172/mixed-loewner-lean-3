import MixedLoewner.OrderedPolynomialSites

/-! # Geometric derivative rows on an actual input face

All orders of zeros, right and left signs, sites, and their ordering come
from the single polynomial g. The remaining data at a deep exit are its
signed packet assignment (positive rank), or its actual alternating
crossings with constant companion sign (rank zero).
-/

noncomputable section
open Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.PolynomialSites

def faceLevel (g : ℝ[X]) (d i : ℕ) : ℝ[X] := derivative^[d-i] g

def faceRoots (g : ℝ[X]) (d : ℕ) : Finset ℝ :=
  (Finset.range (d+1)).biUnion (fun i => (faceLevel g d i).roots.toFinset)

def faceSite (g : ℝ[X]) (d : ℕ) (charge : ℝ → ℤ) (sheets : ℝ → ℕ) (a : ℝ) : Ray.Site where
  order i := (faceLevel g d i).rootMultiplicity a
  charge := charge a
  realSheets := sheets a
  rightPositive i := rightPositive (faceLevel g d i) (faceLevel g d (i+1)) a

def faceSites (g : ℝ[X]) (d : ℕ) (charge : ℝ → ℤ) (sheets : ℝ → ℕ) : List Ray.Site :=
  ((faceRoots g d).sort (· ≤ ·)).map (faceSite g d charge sheets)

theorem faceLevel_derivative (g : ℝ[X]) {d i : ℕ} (hi : i < d) :
    (faceLevel g d (i+1)).derivative = faceLevel g d i := by
  simp only [faceLevel, show d-i = d-(i+1)+1 by omega, Function.iterate_succ_apply']

theorem faceLevel_degree (g : ℝ[X]) (d i : ℕ) (hg : d < g.natDegree) :
    (faceLevel g d i).natDegree = g.natDegree-(d-i) := by
  have step (n : ℕ) (hn : n ≤ d) : ((derivative^[n]) g).natDegree = g.natDegree-n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by omega)
      rw [Function.iterate_succ_apply', (derivative_degree_lc (by omega :
        0 < ((derivative^[n]) g).natDegree)).1, h]
      omega
  exact step _ (by omega)

theorem faceLevel_ne (g : ℝ[X]) (d i : ℕ) (hg : d < g.natDegree) : faceLevel g d i ≠ 0 := by
  intro hz
  have h := faceLevel_degree g d i hg
  rw [hz,natDegree_zero] at h
  omega

private theorem product_sign_eq_signAgreement {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    posSign (u*v) = decide (posSign u = posSign v) := by
  rcases lt_or_gt_of_ne hu with a|a <;> rcases lt_or_gt_of_ne hv with b|b
  · simp [posSign, not_lt_of_gt a, not_lt_of_gt b, mul_pos_of_neg_of_neg a b]
  · simp [posSign, not_lt_of_gt a,b,not_lt_of_gt (mul_neg_of_neg_of_pos a b)]
  · simp [posSign,a,not_lt_of_gt b,not_lt_of_gt (mul_neg_of_pos_of_neg a b)]
  · simp [posSign,a,b,mul_pos a b]

theorem rightPositive_of_nonroot {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ}
    (hn : q.rootMultiplicity a = 0) :
    rightPositive p q a = decide (posSign (unitValue p a) = posSign (q.eval a)) := by
  have he : unitValue q a = q.eval a := by simp [unitValue,reduced,hn]
  rw [rightPositive,product_sign_eq_signAgreement (unitValue_ne hp a) (unitValue_ne hq a),he]

private theorem jump_at_exit {p q : ℝ[X]} {a : ℝ} (hn : q.rootMultiplicity a = 0) :
    Ray.jump (leftPositive p q a) (rightPositive p q a) =
      Ray.exitJump (p.rootMultiplicity a) (rightPositive p q a) := by
  unfold leftPositive Ray.jump Ray.exitJump Ray.positive
  by_cases odd : (p.rootMultiplicity a)%2 = 1 <;> cases h : rightPositive p q a <;> simp [hn,odd,h]

/-- The projected derivative of a root of multiplicity greater than i has
order m-i and the same right leading sign. -/
theorem projected_order_sign (g : ℝ[X]) {d i : ℕ} (hi : i ≤ d) (a : ℝ)
    (hdeep : i < (faceLevel g d i).rootMultiplicity a) :
    (faceLevel g d 0).rootMultiplicity a = (faceLevel g d i).rootMultiplicity a - i ∧
    posSign (unitValue (faceLevel g d 0) a) = posSign (unitValue (faceLevel g d i) a) := by
  induction i with
  | zero => simp
  | succ j ih =>
    have hd := faceLevel_derivative g (show j < d by omega)
    obtain ⟨hord,hunit⟩ := derivative_order_and_unit
      (show 0 < (faceLevel g d (j+1)).rootMultiplicity a by omega)
    rw [hd] at hord hunit
    obtain ⟨hnum,hsign⟩ := ih (by omega) (by omega)
    refine ⟨by omega,?_⟩
    rw [hsign,hunit]
    have hp : 0 < ((faceLevel g d (j+1)).rootMultiplicity a : ℝ) := by
      exact_mod_cast (show 0 < (faceLevel g d (j+1)).rootMultiplicity a by omega)
    simp only [posSign, mul_pos_iff_of_pos_left hp]

/-- At deep exits this is actual crossing/assignment information. The
common derivative sign and local product jump are determined by g. -/
structure FaceTerminals (c : ChartAssembly.Comparisons) (g : ℝ[X]) (d : ℕ)
    (charge : ℝ → ℤ) : Prop where
  zeroExit : ∀ a, 0 < (faceLevel g d 0).rootMultiplicity a →
    (faceLevel g d 1).rootMultiplicity a = 0 →
    ∃ n : ℕ, n%2 = (faceLevel g d 0).rootMultiplicity a % 2 ∧
      charge a = ChartAssembly.alternating n (posSign (unitValue (faceLevel g d 0) a))
        (posSign ((faceLevel g d 1).eval a))
  assignedExit : ∀ i, 0 < i → i < d → ∀ a, i < (faceLevel g d i).rootMultiplicity a →
    (faceLevel g d (i+1)).rootMultiplicity a = 0 →
    ∃ packet : SignedInduction.Packet,
      packet.charge = charge a ∧ packet.rightSign = posSign (unitValue (faceLevel g d 0) a) ∧
      (faceLevel g d 0).rootMultiplicity a % 2 = packet.arcs%2 ∧
      c.assigned packet i (posSign ((faceLevel g d (i+1)).eval a))

private theorem face_step {c : ChartAssembly.Comparisons} {g : ℝ[X]} {d : ℕ}
    (hg : d < g.natDegree) {charge : ℝ → ℤ} (terms : FaceTerminals c g d charge)
    {i : ℕ} (hi : i < d) (a : ℝ) :
    let p := faceLevel g d i
    let q := faceLevel g d (i+1)
    ChartAssembly.Step c i (charge a) (p.rootMultiplicity a) (q.rootMultiplicity a)
      (Ray.jump (leftPositive p q a) (rightPositive p q a)) := by
  let p := faceLevel g d i
  let q := faceLevel g d (i+1)
  change ChartAssembly.Step c i (charge a) (p.rootMultiplicity a) (q.rootMultiplicity a)
    (Ray.jump (leftPositive p q a) (rightPositive p q a))
  have hd : q.derivative = p := faceLevel_derivative _ hi
  by_cases hn : q.rootMultiplicity a = 0
  · rw [jump_at_exit hn,hn]
    by_cases hm : p.rootMultiplicity a = 0
    · rw [hm]
      exact ChartAssembly.Step.regular _ _
    by_cases short : p.rootMultiplicity a ≤ i
    · apply ChartAssembly.Step.shortExit _ _ _ _ (by omega) short
      rw [← jump_at_exit hn]
      exact Ray.jump_ge_neg_one _ _
    rw [rightPositive_of_nonroot (faceLevel_ne _ _ _ hg) (faceLevel_ne _ _ _ hg) hn]
    have hdeep : i < p.rootMultiplicity a := by omega
    cases i with
    | zero =>
      obtain ⟨n,hh,he⟩ := terms.zeroExit a hdeep hn
      rw [he]
      exact ChartAssembly.Step.alternatingExit _ n _ _ (by omega) hh
    | succ j =>
      obtain ⟨packet,hc,hs,hpar,ha⟩ := terms.assignedExit (j+1) (by omega) hi a hdeep hn
      obtain ⟨hnum,hsign⟩ := projected_order_sign g hi.le a hdeep
      rw [hnum] at hpar
      rw [hsign] at hs
      rw [← hc, ← hs]
      exact ChartAssembly.Step.assignedExit _ _ _ _ (by omega) (by omega) hpar ha
  · have hpos : 0 < q.rootMultiplicity a := by omega
    have ho := (derivative_order_and_unit hpos).1
    obtain ⟨hl,hr⟩ := primitive_signs hpos
    rw [hd] at ho hl hr
    rw [hl,hr,ho]
    exact ChartAssembly.Step.primitive _ _ _

/-- All real polynomial rows of a given face are realized in a single
geometrically ordered site list. No local jump, regular/primitive step,
root multiplicity, or endpoint sign is an assumption. -/
theorem ordered_face_rows {c : ChartAssembly.Comparisons} {g : ℝ[X]} {d : ℕ}
    (hg : d < g.natDegree) {charge : ℝ → ℤ} (sheets : ℝ → ℕ)
    (terms : FaceTerminals c g d charge) {i : ℕ} (hi : i < d) :
    ChartAssembly.Ordered c i false (faceSites g d charge sheets) := by
  let p := faceLevel g d i
  let q := faceLevel g d (i+1)
  have hd : q.derivative = p := faceLevel_derivative _ hi
  have hqdeg : 0 < q.natDegree := by
    have h := faceLevel_degree g d (i+1) hg
    change 0 < (faceLevel g d (i+1)).natDegree
    omega
  obtain ⟨neg,pos⟩ := derivative_product_exterior hqdeg
  rw [hd] at neg pos
  refine ordered_of_local_signs c i _ (leftPositive p q) _ (fun y => p.eval y*q.eval y)
    (p.continuous.mul q.continuous) (Finset.sort_sorted_lt _) ?_ neg pos ?_ ?_ ?_
  · intro y hy
    apply (Finset.mem_sort _).2
    apply Finset.mem_biUnion.mpr
    rcases mul_eq_zero.mp hy with h | h
    · exact ⟨i,Finset.mem_range.mpr (by omega),
        Multiset.mem_toFinset.mpr ((mem_roots (faceLevel_ne _ _ _ hg)).mpr h)⟩
    · exact ⟨i+1,Finset.mem_range.mpr (by omega),
        Multiset.mem_toFinset.mpr ((mem_roots (faceLevel_ne _ _ _ hg)).mpr h)⟩
  · exact fun a _ => leftPositive_near (faceLevel_ne _ _ _ hg) (faceLevel_ne _ _ _ hg) a
  · exact fun a _ => rightPositive_near (faceLevel_ne _ _ _ hg) (faceLevel_ne _ _ _ hg) a
  · exact fun a _ => face_step hg terms hi a

/-- The numerical derivative-face inequality now follows for an input
polynomial from its deep terminal comparisons alone. -/
theorem polynomial_face_weight_bound {c : ChartAssembly.Comparisons} {g : ℝ[X]} {d : ℕ}
    (hg : d < g.natDegree) {charge : ℝ → ℤ} (sheets : ℝ → ℕ)
    (terms : FaceTerminals c g d charge) :
    Ray.totalWeight 0 (faceSites g d charge sheets) ≤ d + Ray.totalWeight d (faceSites g d charge sheets) :=
  Ray.face_bound _ _ (fun _ hi => (ordered_face_rows hg sheets terms hi).valid)

/-- Construct the separation object from real polynomial faces. Its recursive
inputs concern actual child packets and the number of sheets they carry.
The rows of the separation are produced by the derivative-face theorem. -/
def separation_of_polynomial_faces {Node : Type} {d : ℕ} {r : Index.Ray}
    (c : ChartAssembly.Comparisons) (root : Node) (height : Node → ℕ)
    (g : Node → ℝ[X]) (charge : Node → ℝ → ℤ) (sheets : Node → ℝ → ℕ)
    (hdeg : ∀ p, d < (g p).natDegree)
    (terminal : ∀ p, FaceTerminals c (g p) d (charge p))
    (capacity : ∀ p a, a ∈ faceRoots (g p) d → sheets p a ≤ (g p).rootMultiplicity a)
    (child : ∀ p a, a ∈ faceRoots (g p) d → d < (g p).rootMultiplicity a →
      ∃ q, height q < height p ∧ charge p a = Ray.totalWeight 0 (faceSites (g q) d (charge q) (sheets q)) ∧
        (sheets p a : ℤ) = Ray.realCount (faceSites (g q) d (charge q) (sheets q)))
    (crossings : r.discrepancy = Ray.totalWeight 0 (faceSites (g root) d (charge root) (sheets root)))
    (branches : (r.realInput : ℤ) = Ray.realCount (faceSites (g root) d (charge root) (sheets root))) :
    ChartAssembly.Separation d r where
  comparisons := c
  Node := Node
  root := root
  sites p := faceSites (g p) d (charge p) (sheets p)
  height := height
  rows p _ hi := ordered_face_rows (hdeg p) (sheets p) (terminal p) hi
  capacity p s hs := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    simpa only [faceSite,faceLevel,Nat.sub_self,Function.iterate_zero_apply] using
      capacity p a ((Finset.mem_sort _).mp ha)
  child p s hs := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    simpa only [faceSite,faceLevel,Nat.sub_self,Function.iterate_zero_apply] using
      child p a ((Finset.mem_sort _).mp ha)
  crossings := crossings
  sheets := branches

end MixedLoewner.PolynomialSites
