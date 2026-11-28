import MixedLoewner.JointSheetFaces

/-! # The ray estimate on jointly prepared actual input and projected germs

The crossing charge may be any integer weight on the projected real sheets.
For the geometric estimate the weights are the signs at the odd real germs,
placed on one representative of each. All children and transport identities
below are constructed from the series of the given input and output.
-/
noncomputable section
open Complex Polynomial Filter Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites

structure GermPair where
  input : ℂ × ℂ → ℂ
  output : ℂ × ℂ → ℂ
  P : PreparedGerm input
  Q : PreparedGerm output
  common : P.e = Q.e
  analyticInput : AnalyticAt ℂ input (0,0)
  analyticOutput : AnalyticAt ℂ output (0,0)
  realInputGerm : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (input (embedPair z)).im = 0
  realOutputGerm : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (output (embedPair z)).im = 0
  cs : List ℝ
  projection : Characteristic.directions (cs.map Characteristic.transDirection)
    (realInput input) =ᶠ[𝓝 0] realInput output

structure GermPair.Node (A : GermPair) where
  b : ℕ → ℝ
  p : ℕ
  beyond : A.P.e < p
  tangent : ∀ j ≤ A.P.e, b j = 0
  mass : A.cs.length < (A.P.system.contactPacket (fun j => (b j:ℂ)) p).card

variable {A : GermPair}

def GermPair.Node.bc (x : A.Node) (j : ℕ) : ℂ := x.b j

private def GermPair.Node.face_exists (x : A.Node) :=
  joint_derivative_faces A.P A.Q A.common A.analyticInput A.analyticOutput
    A.realInputGerm A.realOutputGerm x.b x.beyond x.tangent A.cs A.projection x.mass

def GermPair.Node.g (x : A.Node) : ℝ[X] := x.face_exists.choose

theorem GermPair.Node.inputFace (x : A.Node) :
    x.g.map ofRealHom = C (A.P.unit (0,0))*A.P.system.contactFace x.bc x.p := x.face_exists.choose_spec.1

theorem GermPair.Node.projectedFace (x : A.Node) :
    (derivative^[A.cs.length] x.g).map ofRealHom =
      C (A.Q.unit (0,0))*A.Q.system.contactFace x.bc x.p := x.face_exists.choose_spec.2.1

theorem GermPair.Node.degree_eq_mass (x : A.Node) :
    x.g.natDegree = (A.P.system.contactPacket x.bc x.p).card := x.face_exists.choose_spec.2.2.1

theorem GermPair.Node.degree (x : A.Node) : A.cs.length < x.g.natDegree := by
  have hd := x.face_exists.choose_spec.2.2.1
  exact hd.symm ▸ x.mass

def GermPair.Node.outputSum (x : A.Node) (w : Fin A.Q.system.sheets.length → ℤ) :=
  ∑ i ∈ A.Q.system.realPacket x.bc x.p, w i

def GermPair.Node.inputCount (x : A.Node) := (A.P.system.realPacket x.bc x.p).card

def GermPair.Node.charge (x : A.Node) (w : Fin A.Q.system.sheets.length → ℤ) (a : ℝ) :=
  ∑ i ∈ A.Q.system.realPacket (nextCenter x.bc x.p (a:ℂ)) (x.p+1), w i

def GermPair.Node.sheets (x : A.Node) (a : ℝ) :=
  (A.P.system.realPacket (nextCenter x.bc x.p (a:ℂ)) (x.p+1)).card

theorem GermPair.Node.child_card (x : A.Node) (a : ℝ) :
    (A.P.system.contactPacket (nextCenter x.bc x.p (a:ℂ)) (x.p+1)).card =
      x.g.rootMultiplicity a := by
  rw [← A.P.system.child_card x.bc x.p _ A.P.nonzeroUnit,← x.inputFace]
  exact (eq_rootMultiplicity_map ofRealHom.injective a).symm

theorem GermPair.Node.projected_child_card (x : A.Node) (a : ℝ) :
    (A.Q.system.contactPacket (nextCenter x.bc x.p (a:ℂ)) (x.p+1)).card =
      (derivative^[A.cs.length] x.g).rootMultiplicity a := by
  rw [← A.Q.system.child_card x.bc x.p _ A.Q.nonzeroUnit,← x.projectedFace]
  exact (eq_rootMultiplicity_map ofRealHom.injective a).symm

theorem GermPair.Node.capacity (x : A.Node) (a : ℝ) : x.sheets a ≤ x.g.rootMultiplicity a := by
  rw [← x.child_card]
  exact card_le_card (filter_subset _ _)

private theorem sumBy_map {α β : Type} (s : List α) (f : α → β) (w : β → ℤ) :
    Ray.sumBy w (s.map f) = (s.map fun x => w (f x)).sum := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [Ray.sumBy,ih]

private theorem sum_sorted (s : Finset ℝ) (w : ℝ → ℤ) :
    ((s.sort (· ≤ ·)).map w).sum = ∑ a ∈ s, w a :=
  ((s.sort_perm_toList _).map w).sum_eq.trans (s.sum_map_toList w)

private theorem in_union {g : ℝ[X]} {d i : ℕ} (hi : i ≤ d) {a : ℝ}
    (ha : a ∈ (faceLevel g d i).roots.toFinset) : a ∈ faceRoots g d :=
  mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),ha⟩

theorem GermPair.Node.realCount_eq (x : A.Node) (w : Fin A.Q.system.sheets.length → ℤ) :
    Ray.realCount (faceSites x.g A.cs.length (x.charge w) x.sheets) = (x.inputCount:ℤ) := by
  rw [Ray.realCount,faceSites,sumBy_map,sum_sorted]
  have h := A.P.system.sum_real_children x.bc x.p (faceRoots x.g A.cs.length)
    (fun _ => (1:ℤ)) (by
    intro i hi
    apply in_union (i := A.cs.length) (le_refl _)
    simpa [faceLevel] using A.P.system.coeff_is_site x.bc x.p A.P.nonzeroUnit x.inputFace i hi)
  simpa [faceSite,GermPair.Node.sheets,GermPair.Node.inputCount] using h

theorem GermPair.Node.weight_eq (x : A.Node) (w : Fin A.Q.system.sheets.length → ℤ) :
    Ray.totalWeight 0 (faceSites x.g A.cs.length (x.charge w) x.sheets) = x.outputSum w := by
  rw [Ray.totalWeight,faceSites,sumBy_map,sum_sorted]
  have h := A.Q.system.sum_real_children x.bc x.p (faceRoots x.g A.cs.length) w (by
    intro i hi
    apply in_union (i := 0) (Nat.zero_le _)
    simpa [faceLevel] using A.Q.system.coeff_is_site x.bc x.p A.Q.nonzeroUnit x.projectedFace i hi)
  refine (Finset.sum_congr rfl fun a _ => ?_).trans h
  change Ray.weight 0 ((derivative^[A.cs.length-0] x.g).rootMultiplicity a) (x.charge w a) = x.charge w a
  simp only [Nat.sub_zero]
  by_cases h0 : (derivative^[A.cs.length] x.g).rootMultiplicity a = 0
  · have hp := x.projected_child_card a
    rw [h0,Finset.card_eq_zero] at hp
    simp [Ray.weight,h0,GermPair.Node.charge,System.realPacket,hp]
  · simp [Ray.weight,h0]

theorem nextCenter_coe (b : ℕ → ℝ) (p : ℕ) (a : ℝ) :
    (fun j => ((nextCenter b p a j : ℝ) : ℂ)) = nextCenter (fun j => (b j:ℂ)) p (a:ℂ) := by
  funext j
  by_cases hj : j = p <;> simp [nextCenter,hj]

def GermPair.Node.child (x : A.Node) (a : ℝ) (hm : A.cs.length < x.g.rootMultiplicity a) : A.Node where
  b := nextCenter x.b x.p a
  p := x.p+1
  beyond := x.beyond.trans (Nat.lt_succ_self _)
  tangent := fun j hj => by simp [nextCenter,(hj.trans_lt x.beyond).ne,x.tangent j hj]
  mass := by rw [nextCenter_coe]; exact (x.child_card a).symm ▸ hm

theorem GermPair.Node.child_bc (x : A.Node) (a : ℝ) (hm) :
    (x.child a hm).bc = nextCenter x.bc x.p (a:ℂ) := nextCenter_coe x.b x.p a

theorem GermPair.Node.child_degree (x : A.Node) (a : ℝ) (hm) :
    (x.child a hm).g.natDegree = x.g.rootMultiplicity a := by
  rw [(x.child a hm).degree_eq_mass,x.child_bc]
  exact x.child_card a

/-- The ray theorem uses the physical face polynomials and the actual input and
projected sheet groups. Child transport and capacity are conclusions. The
remaining hypotheses are finite resolution and the signed terminal comparisons. -/
theorem geometric_packet_bound (A : GermPair) (x : A.Node) (w : Fin A.Q.system.sheets.length → ℤ)
    (c : ChartAssembly.Comparisons)
    (terms : ∀ y : A.Node, FaceTerminals c y.g A.cs.length (y.charge w))
    (bounded : ∃ N : ℕ, ∀ y : A.Node, y.p < N) :
    x.outputSum w ≤ (A.cs.length:ℤ) - x.inputCount := by
  obtain ⟨N,hN⟩ := bounded
  let sites (y : A.Node) := faceSites y.g A.cs.length (y.charge w) y.sheets
  rw [← x.weight_eq w,← x.realCount_eq w]
  apply Ray.ray_bound A.cs.length sites (fun y => N-y.p) _ _ _ x
  · exact fun y i hi => (ordered_face_rows y.degree y.sheets (terms y) hi).valid
  · intro y s hs
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
    simpa [faceSite,faceLevel] using y.capacity a
  · intro y s hs hh
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
    have hm : A.cs.length < y.g.rootMultiplicity a := by simpa [faceSite,faceLevel] using hh
    let z := y.child a hm
    have hn := hN y
    refine ⟨z,?_,?_,?_⟩
    · change N-(y.p+1) < N-y.p
      omega
    · rw [show Ray.totalWeight 0 (sites z) = z.outputSum w from z.weight_eq w]
      simp only [z,GermPair.Node.outputSum,GermPair.Node.child_bc]
      rfl
    · rw [show Ray.realCount (sites z) = (z.inputCount:ℤ) from z.realCount_eq w]
      simp only [z,GermPair.Node.inputCount,GermPair.Node.child_bc]
      rfl

end MixedLoewner.PuiseuxSheets
