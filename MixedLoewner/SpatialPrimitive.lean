import MixedLoewner.SpatialZeroExit
import MixedLoewner.PolynomialJumpSum

/-! # The first primitive identity on true measured Puiseux packets -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic Crossings PolynomialSites

theorem PreparedGerm.primitive_sum {F : ℂ × ℂ → ℂ} (W : PreparedGerm F) (b : ℕ → ℝ) {p : ℕ}
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0) (hp0 : 0<p) (hb : b 0=0)
    (P : ℝ[X]) (hp : P≠0) (hface : P.map ofRealHom = C (W.unit (0,0))*W.system.contactFace (fun j => (b j:ℂ)) p)
    (H : ℝ × ℝ → ℝ) (K : ℕ)
    (proj : ∀ v : ℝ, AnalyticAt ℝ H (0,v) ∧ H (0,v)=P.eval v ∧ Carries (realCenter b p) W.e p K v (realInput F) H)
    (Y : ℂ → ℝ) (G : ℝ[X]) (Z : ℝ × ℝ → ℝ) (k : ℕ) {α : ℝ} (ha : 0<α)
    (hder : G.derivative = C α * P)
    (hZ : ∀ a : ℝ, AnalyticAt ℝ Z (0,a) ∧ Z (0,a)=G.eval a ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
        let w := polyChart (realCenter b p) W.e p z
        realInput F w = 0 → Y w = z.1^k*Z z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∑ i ∈ W.system.realPacket (fun j => (b j:ℂ)) p, W.system.sliceWeight t (W.cartesianSlice Y t) i) =
      1 + ∑ a ∈ G.roots.toFinset, (W.childMeasure b p Y t a-1) := by
  classical
  have hd : G.derivative≠0 := hder ▸ mul_ne_zero (C_ne_zero.mpr ha.ne') hp
  have hg : G≠0 := fun h => hd (by simp [h])
  have hdeg : 0<G.natDegree := Nat.pos_of_ne_zero fun h => hd (Polynomial.derivative_of_natDegree_zero h)
  let S := P.roots.toFinset ∪ G.roots.toFinset
  have hgt (a : ℝ) : a∈G.roots.toFinset ↔ G.eval a=0 := by simp [mem_roots hg,IsRoot]
  have hext := derivative_product_exterior hdeg
  have hl : ∀ᶠ a : ℝ in atBot, posSign (P.eval a*G.eval a)=false := by
    filter_upwards [hext.1] with a h
    rw [hder,eval_mul,eval_C,mul_assoc] at h
    exact decide_eq_false (not_lt_of_gt (neg_of_mul_neg_right h ha.le))
  have hr : ∀ᶠ a : ℝ in atTop, posSign (P.eval a*G.eval a)=true := by
    filter_upwards [hext.2] with a h
    rw [hder,eval_mul,eval_C,mul_assoc] at h
    simpa [posSign] using ((mul_pos_iff_of_pos_left ha).mp h)
  have hj : ∑ a ∈ S, faceJump P G a = 1 := by
    simpa [Ray.jump,Ray.positive] using faceJump_sum hp hg hl hr
  let w (t : ℝ) := W.system.sliceWeight t (W.cartesianSlice Y t)
  have at_site (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      W.childMeasure b p Y t a = faceJump P G a + (if a∈G.roots.toFinset then W.childMeasure b p Y t a - 1 else 0) := by
    by_cases hroot : a∈G.roots.toFinset
    · have hj1 := faceJump_primitive ha hder ((hgt a).mp hroot) hg
      exact Eventually.of_forall (fun t => by simp [hroot,hj1])
    · have hn : G.eval a ≠ 0 := fun h => hroot ((hgt a).mpr h)
      have hzg := hZ a
      have hmul := rootMultiplicity_eq_zero (show ¬G.IsRoot a from hn)
      have hunit : unitValue G a = G.eval a := by simp [unitValue,reduced,hmul]
      have actual := W.zero_terminal b hreal hp0 hb P hp H K proj Y a Z k hzg.1 (hzg.2.1 ▸ hn) hzg.2.2
      filter_upwards [actual] with t ht
      rw [if_neg hroot,add_zero,faceJump_eq_productJump hp hg a,hmul,hunit,hzg.2.1] at *
      have hh := ht (P.rootMultiplicity a) rfl
      simpa [w,ChartAssembly.alternating_eq,Ray.exitJump,Drift.productJump,hzg.2.1] using hh
  filter_upwards [(eventually_all_finset S).mpr (fun a _ => at_site a)] with t ht
  have hsum := W.system.sum_real_children (fun j => (b j:ℂ)) p S (w t)
    (fun i hi => mem_union_left _ (W.system.coeff_is_site _ p W.nonzeroUnit hface i hi))
  calc
    _ = ∑ a ∈ S,W.childMeasure b p Y t a := hsum.symm
    _ = ∑ a ∈ S,(faceJump P G a + if a∈G.roots.toFinset then W.childMeasure b p Y t a-1 else 0) :=
      sum_congr rfl ht
    _ = _ := by
      rw [sum_add_distrib,hj,sum_ite_mem]
      simp [S,w]

/-- A first primitive gives an exact conservation law. An individual real root
of the primitive contributes its actual child charge minus one. This includes
a simple root of the primitive with no projected child. -/
theorem GermPair.Node.spatial_primitive_identity (A : GermPair) (x : A.Node) (Y : ℂ → ℝ)
    (G : ℝ[X]) (Z : ℝ × ℝ → ℝ) (k : ℕ) {α : ℝ} (ha : 0<α)
    (hder : G.derivative = C α * faceLevel x.g A.cs.length 0)
    (hZ : ∀ a : ℝ, AnalyticAt ℝ Z (0,a) ∧ Z (0,a)=G.eval a ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
        let w := polyChart (realCenter x.b x.p) A.P.e x.p z
        realInput A.output w = 0 → Y w = z.1^k*Z z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, let w := A.Q.system.sliceWeight t (A.sliceField Y t)
      x.outputSum w = 1 + ∑ a ∈ G.roots.toFinset, (x.charge w a - 1) := by
  let P := faceLevel x.g A.cs.length 0
  have proj (v : ℝ) := x.projected_profile v
  have pf := A.Q.primitive_sum x.b A.realOutputGerm (A.P.positive.trans x.beyond)
    (x.tangent 0 (Nat.zero_le _)) P (faceLevel_ne _ _ _ x.degree) (by simpa only [P,faceLevel,Nat.sub_zero] using x.projectedFace)
    x.projectedProfile _ (by simpa only [←A.common] using proj) Y G Z k ha hder (by simpa only [←A.common] using hZ)
  simpa only [GermPair.Node.outputSum,GermPair.Node.charge,PreparedGerm.childMeasure,GermPair.Node.bc,
      A.cartesianSlice_eq] using pf

end MixedLoewner.PuiseuxSheets
