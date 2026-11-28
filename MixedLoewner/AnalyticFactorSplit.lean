import MixedLoewner.NewtonBranch
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Holomorphic lifting of coprime factors of a monic polynomial

The derivative of the coefficient multiplication map at `(P,Q)` sends
`(u,v)` to `uQ+Pv`. Coprimality and the strict degree bounds force its kernel
to vanish, and the dimensions agree. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace MixedLoewner.AnalyticFactorSplit

/-- Lower coefficients are encoded by their finite coefficient vectors. -/
def lowerPol (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] ℂ[X] :=
  (degreeLT ℂ n).subtype.comp (degreeLTEquiv ℂ n).symm.toLinearMap

def low (n : ℕ) : ℂ[X] →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi (fun i => lcoeff ℂ i.val)

theorem low_lowerPol (n : ℕ) (u : Fin n → ℂ) : low n (lowerPol n u) = u :=
  (degreeLTEquiv ℂ n).apply_symm_apply u

theorem degree_lowerPol (n : ℕ) (u : Fin n → ℂ) : (lowerPol n u).degree < n :=
  mem_degreeLT.mp ((degreeLTEquiv ℂ n).symm u).2

theorem lowerPol_low {n : ℕ} {p : ℂ[X]} (h : p.degree < n) : lowerPol n (low n p) = p :=
  congrArg Subtype.val ((degreeLTEquiv ℂ n).symm_apply_apply ⟨p,mem_degreeLT.mpr h⟩)

private def linearPart (P Q : ℂ[X]) (m n : ℕ) : ((Fin m → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] (Fin (m+n) → ℂ) where
  toFun x := low (m+n) (lowerPol m x.1 * Q + P * lowerPol n x.2)
  map_add' x y := by simp [add_mul,mul_add]; abel
  map_smul' r x := by simp [smul_mul_assoc,mul_smul_comm,← smul_add]

private def quadraticPart (m n : ℕ) : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) →L[ℂ] (Fin (m+n) → ℂ) :=
  let B := LinearMap.mk₂ ℂ (fun x y => low (m+n) (lowerPol m x * lowerPol n y))
    (fun x y z => by simp [add_mul]) (fun r x y => by simp [smul_mul_assoc])
    (fun x y z => by simp [mul_add]) (fun r x y => by simp [mul_smul_comm])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

private theorem prod_degree_lt {m n : ℕ} {p q : ℂ[X]} (hp : p.degree < m) (hq : q.degree ≤ n) :
    (p*q).degree < ((m+n : ℕ) : WithBot ℕ) := by
  by_cases hz : p = 0
  · simpa only [hz,zero_mul,degree_zero] using WithBot.bot_lt_coe (m+n)
  by_cases hqz : q = 0
  · simpa only [hqz,mul_zero,degree_zero] using WithBot.bot_lt_coe (m+n)
  rw [degree_mul, degree_eq_natDegree hz, degree_eq_natDegree hqz, ← Nat.cast_add]
  rw [degree_eq_natDegree hz] at hp
  rw [degree_eq_natDegree hqz] at hq
  exact_mod_cast Nat.add_lt_add_of_lt_of_le (by exact_mod_cast hp) (by exact_mod_cast hq)

private theorem degree_linearPart (P Q : ℂ[X]) (x : (Fin P.natDegree → ℂ) × (Fin Q.natDegree → ℂ)) :
    (lowerPol _ x.1 * Q + P * lowerPol _ x.2).degree < ((P.natDegree+Q.natDegree : ℕ) : WithBot ℕ) := by
  apply lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact prod_degree_lt (degree_lowerPol _ _) degree_le_natDegree
  · rw [mul_comm, Nat.add_comm]; exact prod_degree_lt (degree_lowerPol _ _) degree_le_natDegree

private theorem linearPart_injective (P Q : ℂ[X]) (hP : P.Monic) (h : IsCoprime P Q) :
    Function.Injective (linearPart P Q P.natDegree Q.natDegree) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hlow := congrArg (lowerPol (P.natDegree+Q.natDegree)) hx
  change lowerPol _ (low _ (lowerPol _ x.1 * Q + P * lowerPol _ x.2)) = lowerPol _ 0 at hlow
  rw [lowerPol_low (degree_linearPart P Q x),map_zero] at hlow
  have hd : P ∣ lowerPol _ x.1 * Q := by
    rw [eq_neg_of_add_eq_zero_left hlow]; exact dvd_neg.mpr (dvd_mul_right _ _)
  have hu : lowerPol _ x.1 = 0 := by
    by_contra hne
    have hd := degree_le_of_dvd (h.dvd_of_dvd_mul_right hd) hne
    rw [degree_eq_natDegree hP.ne_zero] at hd
    exact (not_lt_of_ge hd) (degree_lowerPol _ _)
  rw [hu,zero_mul,zero_add] at hlow
  have hv := (mul_eq_zero.mp hlow).resolve_left hP.ne_zero
  exact Prod.ext (by simpa only [low_lowerPol,map_zero] using congrArg (low P.natDegree) hu)
    (by simpa only [low_lowerPol,map_zero] using congrArg (low Q.natDegree) hv)

/-- Coprime monic factors of the central polynomial of a holomorphic family
lift to actual holomorphic monic factors of the same degrees. -/
theorem exists_analytic_factor_split (P Q : ℂ[X]) (hP : P.Monic) (_hQ : Q.Monic)
    (hc : IsCoprime P Q) (h : ℂ → Fin (P.natDegree+Q.natDegree) → ℂ)
    (ha : AnalyticAt ℂ h 0) (h0 : h 0 = 0) :
    ∃ (a : ℂ → Fin P.natDegree → ℂ) (b : ℂ → Fin Q.natDegree → ℂ),
      AnalyticAt ℂ a 0 ∧ AnalyticAt ℂ b 0 ∧ a 0 = 0 ∧ b 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, (P+lowerPol _ (a t))*(Q+lowerPol _ (b t)) =
        P*Q+lowerPol _ (h t) := by
  let m := P.natDegree
  let n := Q.natDegree
  let A := (Fin m → ℂ) × (Fin n → ℂ)
  let D := Fin (m+n) → ℂ
  let L : A →L[ℂ] D := LinearMap.toContinuousLinearMap (linearPart P Q m n)
  let B := quadraticPart m n
  let Φ (x : A) : D := L x + B x.1 x.2
  have li := linearPart_injective P Q hP hc
  have had : Module.finrank ℂ A = Module.finrank ℂ D := by
    simp [A,D,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
  have lsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank had).mp li
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr li)
    (LinearMap.range_eq_top.mpr lsur)
  have hφ : AnalyticAt ℂ Φ 0 := (L.analyticAt 0).add (B.analyticAt_bilinear 0)
  have hB : B.isBoundedBilinearMap.deriv 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change B 0 x.2 + B x.1 0 = 0
    simp
  have hd : HasFDerivAt Φ (E : A →L[ℂ] D) 0 := by
    have ht := L.hasFDerivAt (x := 0) |>.add (B.isBoundedBilinearMap.hasFDerivAt 0)
    simpa only [hB,add_zero] using ht
  have hφ0 : Φ 0 = 0 := by simp [Φ]
  have hs := (hφ.contDiffAt (n := 1)).hasStrictFDerivAt' hd le_rfl
  let G := hs.localInverse Φ E 0
  have hG : AnalyticAt ℂ G 0 := by
    rw [← hφ0]
    exact (hs.toPartialHomeomorph Φ).analyticAt_symm' (i := E) hs.mem_toPartialHomeomorph_source hφ hd.fderiv
  have hG0 : G 0 = 0 := by rw [← hφ0]; exact hs.localInverse_apply_image
  let a (t : ℂ) := (G (h t)).1
  let b (t : ℂ) := (G (h t)).2
  have hab := hG.comp_of_eq ha h0
  refine ⟨a,b,analyticAt_fst.comp hab,analyticAt_snd.comp hab,by simp [a,h0,hG0],by simp [b,h0,hG0],?_⟩
  have hr : ∀ᶠ y in 𝓝 0, Φ (G y) = y := by rw [← hφ0]; exact hs.eventually_right_inverse
  have ht := ha.continuousAt.tendsto.eventually (h0.symm ▸ hr)
  filter_upwards [ht] with t heq
  let u := lowerPol m (a t)
  let v := lowerPol n (b t)
  change low _ (u*Q+P*v) + low _ (u*v) = h t at heq
  rw [← map_add] at heq
  have huv : (u*Q+P*v+u*v).degree < ((m+n:ℕ):WithBot ℕ) :=
    lt_of_le_of_lt (degree_add_le _ _) (max_lt (degree_linearPart P Q (G (h t)))
      (prod_degree_lt (degree_lowerPol _ _) (degree_lowerPol _ _).le))
  have hrec : u*Q+P*v+u*v = lowerPol _ (h t) := (lowerPol_low huv).symm.trans (congrArg _ heq)
  change (P+u)*(Q+v) = _
  rw [← hrec]
  ring

private theorem perturbed_shape (P : ℂ[X]) (hP : P.Monic) (a : ℂ → Fin P.natDegree → ℂ)
    (ha : AnalyticAt ℂ a 0) :
    (∀ t, (P+lowerPol _ (a t)).Monic) ∧
    (∀ t, (P+lowerPol _ (a t)).natDegree = P.natDegree) ∧
    ∀ j, AnalyticAt ℂ (fun t => (P+lowerPol _ (a t)).coeff j) 0 := by
  have hdeg t : (lowerPol _ (a t)).degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]; exact degree_lowerPol _ _
  refine ⟨fun t => hP.add_of_left (hdeg t), fun t => natDegree_add_eq_left_of_degree_lt (hdeg t),?_⟩
  intro j
  simp only [coeff_add]
  apply AnalyticAt.add analyticAt_const
  by_cases hj : j < P.natDegree
  · let i : Fin P.natDegree := ⟨j,hj⟩
    have hev (t : ℂ) : (lowerPol _ (a t)).coeff j = a t i := congrFun (low_lowerPol _ _) i
    simpa only [hev] using ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _).comp ha
  · have hev (t : ℂ) : (lowerPol _ (a t)).coeff j = 0 :=
      coeff_eq_zero_of_degree_lt ((degree_lowerPol _ _).trans_le (by exact_mod_cast le_of_not_gt hj))
    simp only [hev]; exact analyticAt_const

/-- Recursive family interface. Monicity and the degrees of both factors hold
at every parameter. The factorization identity is a germ identity at zero. -/
theorem split_family (f : ℂ → ℂ[X]) (n : ℕ) (hm : ∀ t, (f t).Monic)
    (hd : ∀ t, (f t).natDegree = n) (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (P Q : ℂ[X]) (hP : P.Monic) (hQ : Q.Monic) (hcop : IsCoprime P Q) (hf0 : f 0 = P*Q) :
    ∃ g h : ℂ → ℂ[X], g 0 = P ∧ h 0 = Q ∧
      (∀ t, (g t).Monic) ∧ (∀ t, (h t).Monic) ∧
      (∀ t, (g t).natDegree = P.natDegree) ∧ (∀ t, (h t).natDegree = Q.natDegree) ∧
      (∀ j, AnalyticAt ℂ (fun t => (g t).coeff j) 0) ∧
      (∀ j, AnalyticAt ℂ (fun t => (h t).coeff j) 0) ∧
      ∀ᶠ t in 𝓝 0, f t = g t * h t := by
  let N := P.natDegree+Q.natDegree
  have hn : N = n := by rw [← hd 0,hf0,natDegree_mul hP.ne_zero hQ.ne_zero]
  let u (t : ℂ) := low N (f t-f 0)
  have hu : AnalyticAt ℂ u 0 := by
    apply AnalyticAt.pi
    intro i
    simpa only [u,low,LinearMap.pi_apply,lcoeff_apply,coeff_sub] using (ha i.val).sub
      (analyticAt_const (v := (f 0).coeff i.val))
  have hu0 : u 0 = 0 := by simp [u]
  obtain ⟨a,b,hAa,hAb,ha0,hb0,heq⟩ := exists_analytic_factor_split P Q hP hQ hcop u hu hu0
  obtain ⟨am,ad,ac⟩ := perturbed_shape P hP a hAa
  obtain ⟨bm,bd,bc⟩ := perturbed_shape Q hQ b hAb
  refine ⟨fun t => P+lowerPol _ (a t),fun t => Q+lowerPol _ (b t),by simp [ha0],
    by simp [hb0],am,bm,ad,bd,ac,bc,?_⟩
  filter_upwards [heq] with t he
  rw [he,← hf0]
  have hdt (x : ℂ) : (f x).degree = N := by rw [degree_eq_natDegree (hm x).ne_zero,hd x,hn]
  have hsub := degree_sub_lt ((hdt t).trans (hdt 0).symm) (hm t).ne_zero
    ((hm t).trans (hm 0).symm)
  change f t = f 0 + lowerPol N (low N (f t - f 0))
  rw [lowerPol_low (lt_of_lt_of_eq hsub (hdt t))]; abel

end MixedLoewner.AnalyticFactorSplit
