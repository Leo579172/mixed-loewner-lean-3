import MixedLoewner.RealGermFace
import MixedLoewner.PuiseuxReality
import MixedLoewner.PolynomialRay

/-! # Counting and partitioning true Puiseux sheets

A fiber of the current coefficient is precisely the next prefix packet.
Its size is the root multiplicity of the current face polynomial. Sheets
real on small positive parameters have real coefficients. Consequently
any signed mass supported on real sheets partitions over the real sites.
-/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
open Classical
namespace MixedLoewner.PuiseuxSheets

theorem contact_eq_iff {a b : ℕ → ℂ} {p : ℕ} :
    contact a b p = p ↔ ∀ j < p, a j = b j := by
  constructor
  · intro he j hj
    exact agree_before (he ▸ hj)
  · intro he
    by_contra h
    have hj := lt_of_le_of_ne (contact_le a b p) h
    exact differ_at_contact hj (he _ hj)

def nextCenter {K : Type*} (b : ℕ → K) (p : ℕ) (a : K) (j : ℕ) :=
  if j = p then a else b j

variable {f : ℂ → ℂ[X]} {n : ℕ}

theorem System.mem_packet (S : System f n) (b : ℕ → ℂ) (p : ℕ) (i : Fin S.sheets.length) :
    i ∈ S.contactPacket b p ↔ ∀ j < p, S.coefficients i j = b j := by
  simp [System.contactPacket,contact_eq_iff]

theorem System.child_packet (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℂ) :
    S.contactPacket (nextCenter b p a) (p+1) =
      (S.contactPacket b p).filter (fun i => S.coefficients i p = a) := by
  ext i
  simp only [S.mem_packet,mem_filter]
  constructor
  · intro h
    exact ⟨fun j hj => by simpa [nextCenter,hj.ne] using h j (by omega),
      by simpa [nextCenter] using h p (by omega)⟩
  · rintro ⟨h,hp⟩ j hj
    rcases Nat.lt_or_ge j p with hlt | hge
    · simpa [nextCenter,hlt.ne] using h j hlt
    · have : j = p := by omega
      simpa [this,nextCenter] using hp

private theorem product_multiplicity {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℂ) (a : ℂ) :
    (∏ i ∈ s, (X-C (c i))).rootMultiplicity a = (s.filter (fun i => c i = a)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hn : ∏ j ∈ s, (X-C (c j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _
    rw [Finset.prod_insert hi,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),
      rootMultiplicity_X_sub_C,ih]
    by_cases h : c i = a
    · simp [Finset.filter_insert,h,hi,Nat.add_comm]
    · simp [Finset.filter_insert,h,Ne.symm h,hi]

/-- The exact cardinality of a child packet, counting repeated sheets. -/
theorem System.child_card (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℂ) {u : ℂ}
    (hu : u ≠ 0) :
    (C u * S.contactFace b p).rootMultiplicity a =
      (S.contactPacket (nextCenter b p a) (p+1)).card := by
  have h1 : ∏ i ∈ S.contactPacket b p, (X-C (S.coefficients i p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  rw [System.contactFace,← mul_assoc,← Polynomial.C_mul,rootMultiplicity_mul
    (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hu (S.outsideConstant_ne b p))) h1),
    rootMultiplicity_C,zero_add,product_multiplicity,S.child_packet]

/-- Reality as a property of actual convergent branch values, not a label
assigned to the coefficients. -/
def System.realSheet (S : System f n) (i : Fin S.sheets.length) :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, (S.sheets.get i (r:ℂ)).im = 0

theorem System.real_coeff (S : System f n) (i : Fin S.sheets.length) (hi : S.realSheet i)
    (p : ℕ) : (S.coefficients i p).im = 0 := by
  let h := S.sheets.get i
  have hlim (j : ℕ) : Tendsto (fun r : ℝ => (tailAt h j (r:ℂ)).im) (𝓝[>] 0)
      (𝓝 (tailAt h j 0).im) := by
    have ht := Complex.continuous_ofReal.continuousAt (x := (0:ℝ))
    exact Complex.continuous_im.continuousAt.tendsto.comp
      ((tailAt_series (S.convergent i) j).analyticAt.continuousAt.tendsto.comp
        (by simpa using ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))))
  have tail (j : ℕ) : ∀ᶠ r : ℝ in 𝓝[>] 0, (tailAt h j (r:ℂ)).im = 0 := by
    induction j with
    | zero => simpa [h,tailAt] using hi
    | succ j ih =>
      have h0 := tendsto_nhds_unique_of_eventuallyEq (hlim j) (tendsto_const_nhds (x := (0:ℝ))) ih
      filter_upwards [ih,self_mem_nhdsWithin] with r hr hrpos
      have hd := sub_smul_dslope (tailAt h j) (0:ℂ) (r:ℂ)
      have he : tailAt h (j+1) = dslope (tailAt h j) 0 := Function.iterate_succ_apply' _ j h
      simp only [sub_zero,smul_eq_mul] at hd
      have him := congrArg Complex.im hd
      simp only [im_ofReal_mul,sub_im,hr,h0,sub_zero] at him
      rw [he]
      exact (mul_eq_zero.mp him).resolve_left (ne_of_gt (show 0 < r from hrpos))
  rw [System.coefficients,← tailAt_zero (S.convergent i)]
  exact tendsto_nhds_unique_of_eventuallyEq (hlim p) (tendsto_const_nhds (x := (0:ℝ))) (tail p)

theorem System.real_child_capacity (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℂ)
    {u : ℂ} (hu : u ≠ 0) :
    ((S.contactPacket (nextCenter b p a) (p+1)).filter S.realSheet).card ≤
      (C u*S.contactFace b p).rootMultiplicity a := by
  classical
  rw [S.child_card b p a hu]
  exact card_le_card (filter_subset _ _)

def System.realPacket (S : System f n) (b : ℕ → ℂ) (p : ℕ) :=
  (S.contactPacket b p).filter S.realSheet

theorem System.real_child (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℝ) :
    S.realPacket (nextCenter b p (a:ℂ)) (p+1) =
      (S.realPacket b p).filter (fun i => (S.coefficients i p).re = a) := by
  ext i
  simp only [System.realPacket,S.child_packet,mem_filter]
  constructor
  · rintro ⟨⟨h,ha⟩,hr⟩
    exact ⟨⟨h,hr⟩,by simp [ha]⟩
  · rintro ⟨⟨h,hr⟩,ha⟩
    exact ⟨⟨h,Complex.ext ha (by simpa using S.real_coeff i hr p)⟩,hr⟩

/-- Partition of any weight on the genuine real sheets, including signed
crossing charges and the unit weight for input multiplicity. -/
theorem System.sum_real_children {M : Type*} [AddCommMonoid M] (S : System f n)
    (b : ℕ → ℂ) (p : ℕ) (sites : Finset ℝ) (w : Fin S.sheets.length → M)
    (hs : ∀ i ∈ S.realPacket b p, (S.coefficients i p).re ∈ sites) :
    ∑ a ∈ sites, ∑ i ∈ S.realPacket (nextCenter b p (a:ℂ)) (p+1), w i =
      ∑ i ∈ S.realPacket b p, w i := by
  simp only [S.real_child]
  exact Finset.sum_fiberwise_of_maps_to hs w

theorem System.coeff_is_site (S : System f n) (b : ℕ → ℂ) (p : ℕ) {u : ℂ} (hu : u ≠ 0)
    {g : ℝ[X]} (hg : g.map ofRealHom = C u*S.contactFace b p) (i : Fin S.sheets.length)
    (hi : i ∈ S.realPacket b p) : (S.coefficients i p).re ∈ g.roots.toFinset := by
  let a := (S.coefficients i p).re
  have ha : S.coefficients i p = (a:ℂ) :=
    Complex.ext rfl (by simpa using S.real_coeff i (mem_filter.mp hi).2 p)
  have hmem : i ∈ S.contactPacket (nextCenter b p (a:ℂ)) (p+1) := by
    rw [S.child_packet]
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,ha⟩
  have hpos := card_pos.mpr (show (S.contactPacket (nextCenter b p (a:ℂ)) (p+1)).Nonempty from ⟨i,hmem⟩)
  rw [← S.child_card b p _ hu,← hg] at hpos
  change 0 < (g.map ofRealHom).rootMultiplicity (ofRealHom a) at hpos
  rw [← eq_rootMultiplicity_map ofRealHom.injective a] at hpos
  simpa [← Multiset.count_pos,Polynomial.count_roots] using hpos

/-- The real face supplies the covering of the sites. Only the polynomial
identity is used; in particular the packet conservation is not an assumption. -/
theorem System.sum_real_roots {M : Type*} [AddCommMonoid M] (S : System f n)
    (b : ℕ → ℂ) (p : ℕ) {u : ℂ} (hu : u ≠ 0) {g : ℝ[X]}
    (hg : g.map ofRealHom = C u*S.contactFace b p) (w : Fin S.sheets.length → M) :
    ∑ a ∈ g.roots.toFinset, ∑ i ∈ S.realPacket (nextCenter b p (a:ℂ)) (p+1), w i =
      ∑ i ∈ S.realPacket b p, w i :=
  S.sum_real_children b p _ w (S.coeff_is_site b p hu hg)

end MixedLoewner.PuiseuxSheets
