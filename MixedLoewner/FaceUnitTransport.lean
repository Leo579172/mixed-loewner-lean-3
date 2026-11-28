import MixedLoewner.RealMassParity

/-! # The right exterior sign at consecutive real charts

The leading coefficient on the child equals the parent's first nonzero
local coefficient, after including the same analytic unit. Hence the
outgoing signs used in the signed packet recursion agree.
-/
noncomputable section
open Polynomial Complex Finset Classical
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites

private theorem unchanged_contact {s b : ℕ → ℂ} {p : ℕ} (a : ℂ)
    (hlt : contact s b p < p) : contact s (nextCenter b p a) (p+1) = contact s b p := by
  let k := contact s b p
  let l := contact s (nextCenter b p a) (p+1)
  apply le_antisymm
  · by_contra! he
    have h := agree_before (a := s) (b := nextCenter b p a) (p := p+1) he
    exact differ_at_contact hlt (by simpa [nextCenter,hlt.ne] using h)
  · by_contra! he
    have hl : l < p := he.trans hlt
    have hn := differ_at_contact (a := s) (b := nextCenter b p a) (p := p+1) (hl.trans (Nat.lt_succ_self _))
    have ha := agree_before (a := s) (b := b) (p := p) he
    change s l ≠ nextCenter b p a l at hn
    exact hn (by simpa only [nextCenter,if_neg hl.ne] using ha)

private theorem fresh_contact {s b : ℕ → ℂ} {p : ℕ} (a : ℂ) (he : contact s b p=p)
    (h : s p ≠ a) : contact s (nextCenter b p a) (p+1)=p := by
  apply le_antisymm
  · by_contra! hn
    exact h (by simpa [nextCenter] using (agree_before (a := s) (b := nextCenter b p a) (p := p+1) hn))
  · by_contra! hl
    have hn := differ_at_contact (a := s) (b := nextCenter b p a) (p := p+1) (hl.trans (Nat.lt_succ_self _))
    have h0 := (contact_eq_iff.mp he) _ hl
    exact hn (by simpa [nextCenter,hl.ne] using h0)

variable {f : ℂ → ℂ[X]} {n : ℕ}

theorem System.outside_child (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℂ) :
    S.outsideConstant (nextCenter b p a) (p+1) = S.outsideConstant b p *
      ∏ i ∈ (S.contactPacket b p).filter (fun i => S.coefficients i p ≠ a), (a-S.coefficients i p) := by
  simp only [System.outsideConstant,System.contactPacket,Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hc : contact (S.coefficients i) b p = p
  · by_cases he : S.coefficients i p=a
    · have hn : contact (S.coefficients i) (nextCenter b p a) (p+1) = p+1 := by
        apply contact_eq_iff.mpr
        intro k hk
        by_cases hkp : k=p
        · simpa [hkp,nextCenter] using he
        · simpa [nextCenter,hkp] using (contact_eq_iff.mp hc) k (by omega)
      simp [hc,hn,he]
    · have hn := fresh_contact a hc he
      simp [hc,hn,he,nextCenter]
  · have hlt := lt_of_le_of_ne (contact_le (S.coefficients i) b p) hc
    have hn := unchanged_contact a hlt
    simp [hc,hn,nextCenter,hlt.ne,(hlt.trans (Nat.lt_succ_self _)).ne]

private theorem monic_linear_prod {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (∏ i ∈ s, (X-C (c i))).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)

theorem System.face_lc (S : System f n) (b : ℕ → ℂ) (p : ℕ) (u : ℂ) :
    (C u*S.contactFace b p).leadingCoeff = u*S.outsideConstant b p := by
  rw [System.contactFace,← mul_assoc,← C_mul,leadingCoeff_mul,leadingCoeff_C,
    (monic_linear_prod _ _).leadingCoeff, mul_one]

/-- The equality uses actual real polynomials, without assuming that
the selected list of ramified unit factors has real coefficients. -/
theorem System.unit_child {u : ℂ} (hu : u ≠ 0) (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℝ)
    {g h : ℝ[X]} (hg : g.map ofRealHom = C u*S.contactFace b p)
    (hh : h.map ofRealHom = C u*S.contactFace (nextCenter b p (a:ℂ)) (p+1)) :
    h.leadingCoeff = unitValue g a := by
  let K := S.contactPacket b p
  let L := K.filter (fun i => S.coefficients i p = (a:ℂ))
  let R := K.filter (fun i => S.coefficients i p ≠ (a:ℂ))
  let V := C (u*S.outsideConstant b p) * ∏ i ∈ R, (X-C (S.coefficients i p))
  have hcard : L.card=g.rootMultiplicity a := by
    dsimp only [L,K]
    rw [← S.child_packet b p (a:ℂ),← S.child_card b p (a:ℂ) hu,← hg]
    exact (eq_rootMultiplicity_map ofRealHom.injective a).symm
  have hleft : ∏ i ∈ L, (X-C (S.coefficients i p)) = (X-C (a:ℂ))^L.card := by
    calc
      _ = ∏ _i ∈ L, (X-C (a:ℂ)) := Finset.prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
      _ = _ := Finset.prod_const _
  have fac : g.map ofRealHom = (X-C (a:ℂ))^(g.rootMultiplicity a)*V := by
    have he := Finset.prod_filter_mul_prod_filter_not K (fun i => S.coefficients i p=(a:ℂ))
      (fun i => X-C (S.coefficients i p))
    change (∏ i ∈ L, _) * (∏ i ∈ R, _) = _ at he
    rw [hg,System.contactFace,← he,hleft,hcard]
    dsimp only [V]
    rw [C_mul]; ring
  have hred : (reduced g a).map ofRealHom = V := by
    apply mul_left_cancel₀ (pow_ne_zero (g.rootMultiplicity a) (X_sub_C_ne_zero (a:ℂ)))
    rw [← fac]
    have eq := congrArg (Polynomial.map ofRealHom) (g.pow_mul_divByMonic_rootMultiplicity_eq a)
    simpa [reduced] using eq
  have hleading := (leadingCoeff_map' ofRealHom.injective h).symm.trans
    ((congrArg Polynomial.leadingCoeff hh).trans (S.face_lc _ _ _))
  have heval : ofRealHom (unitValue g a) = V.eval (a:ℂ) := by
    rw [← hred,unitValue,show (a:ℂ) = ofRealHom a from rfl,eval_map,eval₂_at_apply]
  apply ofRealHom.injective
  rw [hleading,heval,S.outside_child]
  simp [V,R,K,mul_assoc,eval_prod]

end MixedLoewner.PuiseuxSheets
