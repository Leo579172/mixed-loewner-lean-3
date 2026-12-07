import MixedLoewner.ChebyshevOperatorFunctions
import MixedLoewner.RelativeRolleStep
import MixedLoewner.SmoothSimpleZeroDivision
import MixedLoewner.FinitePeriodRotation

/-!
# Relative cyclic Rolle for a projective Chebyshev kernel

The proof follows the scalar Wronskian induction in Proposition 14.1. All
kernel reductions and the distinguished-ray correction are constructed.
The finite sample formulation allows the output to have infinitely many
zeros, and needs simplicity only at the chosen input zeros.
-/

noncomputable section
open Set Finset
open scoped BigOperators ContDiff

namespace MixedLoewner.Analytic
open AngularSubresultant

def RelativeRolleProperty (k : ℕ) : Prop :=
  ∀ (E : Submodule ℝ (ℝ → ℝ)) (_hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t)
    (T : ℝ), 0 < T → ChebyshevJetBound E k T →
    (∀ f : E, ∀ t, f.val (t+T) = (-1:ℝ)^(k-1)*f.val t) →
    ∀ (_B : Basis (Fin k) ℝ E) (p : Row), p 0 = 1 → Bounded p k →
      (∀ t, RegularAt p t) → (∀ j, Function.Periodic (p j) T) →
      (∀ f : E, applyRow k p f.val = 0) →
      ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v →
        (∀ t, v (t+T) = (-1:ℝ)^(k-1)*v t) →
        ∀ (a : ℝ) (S : Finset ℝ),
          (∀ t ∈ S, t ∈ Ico a (a+T) ∧ v t = 0 ∧ deriv v t ≠ 0) →
          ∃ Q : Finset ℝ, Q.card = S.card ∧
            ∀ t ∈ Q, t ∈ Ico a (a+T) ∧ applyRow k p v t = 0

private theorem relative_rolle_one : RelativeRolleProperty 1 := by
  intro E hE T hT hbound hmono B p hp0 hpb hp hpp hker v hv hvp a S hS
  let φ := (B 0).val
  have hφ : ContDiff ℝ ∞ φ := analytic_everywhere_smooth (hE (B 0))
  have hφne (t : ℝ) : φ t ≠ 0 := by
    have hw := chebyshev_basis_wronskian_ne_zero E hE (by decide : 0 < 1) hT hbound B t
    simpa [scalarWronskian, scalarJetMatrix, Matrix.det_unique, φ] using hw
  have he (f : ℝ → ℝ) (t : ℝ) : applyRow 1 p f t = deriv f t + p 1 t * f t := by
    simp [applyRow, Finset.sum_range_succ, hp0]
  have hφker (t : ℝ) : deriv φ t + p 1 t * φ t = 0 := by
    rw [← he φ t]
    exact congrFun (hker (B 0)) t
  obtain ⟨Q, hQ, hQz⟩ := first_order_relative_rolle_any_period v φ (p 1) a T
    (hv.differentiable (by simp)) (hφ.differentiable (by simp)) hφne hφker
    (fun t => by simpa using hvp t) (fun t => by simpa [φ] using hmono (B 0) t)
    (hpp 1) S (fun t ht => ⟨(hS t ht).1, (hS t ht).2.1⟩)
  exact ⟨Q, hQ, fun t ht => ⟨(hQz t ht).1, (he v t).trans (hQz t ht).2⟩⟩

private theorem relative_rolle_anchored_step (n : ℕ) (ih : RelativeRolleProperty (n+1))
    (E : Submodule ℝ (ℝ → ℝ)) (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t)
    (T : ℝ) (hT : 0 < T) (hbound : ChebyshevJetBound E (n+2) T)
    (hmono : ∀ f : E, ∀ t, f.val (t+T) = (-1:ℝ)^(n+1)*f.val t)
    (B : Basis (Fin (n+2)) ℝ E) (p : Row) (hp0 : p 0 = 1) (hpb : Bounded p (n+2))
    (hp : ∀ t, RegularAt p t) (hker : ∀ f : E, applyRow (n+2) p f.val = 0)
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hvp : ∀ t, v (t+T) = (-1:ℝ)^(n+1)*v t)
    (a : ℝ) (S : Finset ℝ) (ha : a ∈ S)
    (hS : ∀ t ∈ S, t ∈ Ico a (a+T) ∧ v t = 0 ∧ deriv v t ≠ 0) :
    ∃ Q : Finset ℝ, Q.card = S.card ∧
      ∀ t ∈ Q, t ∈ Ico a (a+T) ∧ applyRow (n+2) p v t = 0 := by
  classical
  obtain ⟨R⟩ := exists_chebyshev_reduction E hE n hT hbound hmono B a
  let ρ := projectiveSine T a
  let ψ (j : Fin (n+1)) := (R.sourceBasis j).val
  let u (j : Fin (n+1)) := (R.basis j).val
  let φ := R.complement.val
  let w := simpleZeroQuotient v ρ
  let q := wronskianRow u
  let h := applyRow (n+1) q w
  let out := applyRow (n+2) p v
  have hρa : ∀ t, AnalyticAt ℝ ρ t := projectiveSine_analytic T a
  have hρs : ContDiff ℝ ∞ ρ := analytic_everywhere_smooth hρa
  have hvz : ∀ t, ρ t = 0 → v t = 0 := signed_periodic_zero_on_sine v hT.ne'
    (show ((-1:ℝ)^(n+1))^2=1 by rw [← pow_mul, mul_comm (n+1) 2, pow_mul]; norm_num)
    hvp (hS a ha).2.1
  have hws : ContDiff ℝ ∞ w := simpleZeroQuotient_smooth v ρ hv hρs hvz
    (projectiveSine_simple hT.ne' a)
  have hveq : v = fun t => ρ t * w t := funext fun t =>
    (simpleZeroQuotient_mul v ρ hvz t).symm
  have hwp (t : ℝ) : w (t+T) = (-1:ℝ)^n*w t := by
    change simpleZeroQuotient v ρ (t+T) = (-1:ℝ)^n*simpleZeroQuotient v ρ t
    rw [simpleZeroQuotient_monodromy v ρ T ((-1:ℝ)^(n+1)) hvp
      (projectiveSine_antiperiodic hT.ne' a), pow_succ]
    ring
  have hu (j : Fin (n+1)) (t : ℝ) : AnalyticAt ℝ (u j) t := R.regular (R.basis j) t
  have hψ (j : Fin (n+1)) (t : ℝ) : AnalyticAt ℝ (ψ j) t :=
    hE ⟨(R.sourceBasis j).val, (R.sourceBasis j).property.1⟩ t
  have hφ (t : ℝ) : AnalyticAt ℝ φ t := hE R.complement t
  have hWu (t : ℝ) : scalarWronskian u t ≠ 0 :=
    chebyshev_basis_wronskian_ne_zero R.space R.regular (by omega) hT R.bound R.basis t
  have hA (t : ℝ) : scalarWronskian (Fin.snoc ψ φ) t ≠ 0 := by
    change scalarWronskian (Fin.snoc (fun j => (R.sourceBasis j).val) R.complement.val) t ≠ 0
    rw [← R.full_eq]
    exact chebyshev_basis_wronskian_ne_zero E hE (by omega) hT hbound R.fullBasis t
  have hq (t : ℝ) : RegularAt q t := wronskianRow_regular u (fun j => hu j t) (hWu t)
  have hq0 : q 0 = 1 := funext fun t => wronskianRow_monic u t (hWu t)
  have hqb : Bounded q (n+1) := wronskianRow_bounded u
  have hqp (j : ℕ) : Function.Periodic (q j) T :=
    wronskianRow_periodic u T ((-1:ℝ)^n) (pow_ne_zero _ (by norm_num))
      (fun j t => R.monodromy (R.basis j) t) j
  have hqker (f : R.space) : applyRow (n+1) q f.val = 0 :=
    wronskianRow_annihilates_space R.space R.regular (n+1) R.basis f
  have hwS : ∀ t ∈ S.erase a, t ∈ Ico a (a+T) ∧ w t = 0 ∧ deriv w t ≠ 0 := by
    intro t ht
    have hta := (Finset.mem_erase.mp ht).1
    have htS := (Finset.mem_erase.mp ht).2
    have htI : t ∈ Ioo a (a+T) := ⟨lt_of_le_of_ne (hS t htS).1.1 hta.symm, (hS t htS).1.2⟩
    have hρt := projectiveSine_ne_zero_between hT a t htI
    change ρ t ≠ 0 at hρt
    have hwz : w t = 0 := by simp [w, simpleZeroQuotient, hρt, (hS t htS).2.1]
    refine ⟨(hS t htS).1, hwz, ?_⟩
    intro hdw
    have hd := congrArg (fun f : ℝ → ℝ => deriv f t) hveq
    dsimp only at hd
    rw [deriv_mul (hρs.differentiable (by simp) t) (hws.differentiable (by simp) t), hwz, hdw] at hd
    exact (hS t htS).2.2 (by simpa using hd)
  obtain ⟨H, hHcard, hH⟩ := ih R.space R.regular T hT R.bound
    (fun f t => by simpa using R.monodromy f t) R.basis q hq0 hqb hq hqp hqker
    w hws (fun t => by simpa using hwp t) a (S.erase a) hwS
  let A (t : ℝ) := scalarWronskian (Fin.snoc ψ φ) t
  let W (t : ℝ) := scalarWronskian u t
  let b (t : ℝ) := W t / A t
  let F (t : ℝ) := scalarWronskian (Fin.snoc ψ v) t / A t
  have hAa (t : ℝ) : AnalyticAt ℝ A t := by
    apply scalarWronskian_analytic
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [φ] using hφ t
    · simpa [ψ] using hψ i t
  have hWa (t : ℝ) : AnalyticAt ℝ W t := scalarWronskian_analytic u (fun j => hu j t)
  have hba (t : ℝ) : AnalyticAt ℝ b t := (hWa t).div (hAa t) (hA t)
  have hbs : ContDiff ℝ ∞ b := analytic_everywhere_smooth hba
  have hbn (t : ℝ) : b t ≠ 0 := div_ne_zero (hWu t) (hA t)
  have hhs : ContDiff ℝ ∞ h := applyRow_smooth (n+1) q w hq hws
  have houts : ContDiff ℝ ∞ out := applyRow_smooth (n+2) p v hp hv
  have hψeq : ψ = fun j t => ρ t * u j t := by
    funext j t
    exact R.factor j t
  have hWψ (t : ℝ) : scalarWronskian ψ t = ρ t^(n+1)*W t := by
    rw [hψeq]
    exact scalarWronskian_mul ρ u (hρa t) (fun j => hu j t)
  have hFeq (t : ℝ) : F t = ρ t^(n+2)*b t*h t := by
    have haug : Fin.snoc ψ v = fun j t => ρ t * (Fin.snoc u w : Fin (n+2) → ℝ → ℝ) j t := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hveq
      · simpa using congrFun hψeq i
    have hus : ∀ j, ContDiff ℝ ∞ ((Fin.snoc u w : Fin (n+2) → ℝ → ℝ) j) := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hws
      · simpa using analytic_everywhere_smooth (hu i)
    change scalarWronskian (Fin.snoc ψ v) t / A t = _
    rw [haug, scalarWronskian_mul_smooth ρ _ hρs hus]
    dsimp [b, h, q, W]
    rw [wronskianRow_apply]
    field_simp [hWu t, show A t ≠ 0 from hA t]
    ring
  have hpWr : p = wronskianRow (Fin.snoc ψ φ) := by
    have he := row_eq_wronskian_of_space E hE (by omega) hT hbound R.fullBasis p hp0 hpb hker
    rw [R.full_eq] at he
    exact he
  have hid (t : ℝ) (ht : t ∈ Ioo a (a+T)) :
      deriv (fun x => ρ x^(n+2)*b x*h x) t = ρ t^(n+1)*(b t*out t) := by
    have hWψn : scalarWronskian ψ t ≠ 0 := by
      rw [hWψ]
      exact mul_ne_zero (pow_ne_zero _ (projectiveSine_ne_zero_between hT a t ht)) (hWu t)
    have hefun : (fun x => ρ x^(n+2)*b x*h x) = F := (funext hFeq).symm
    rw [hefun]
    have hd := wronskian_ratio_derivative ψ φ v (fun j => hψ j t) (hφ t) hv hWψn (hA t)
    change deriv F t = _ at hd
    rw [← hpWr, hWψ] at hd
    change deriv F t = _
    rw [hd]
    dsimp [b, out, W, A]
    ring
  have hFp : Function.Periodic F T := wronskian_ratio_periodic ψ φ v T ((-1:ℝ)^(n+1))
    (pow_ne_zero _ (by norm_num))
    (fun j t => hmono ⟨(R.sourceBasis j).val, (R.sourceBasis j).property.1⟩ t)
    (hmono R.complement) hvp
  have hperiod : ρ (a+T)^(n+2)*b (a+T)*h (a+T) = ρ a^(n+2)*b a*h a := by
    rw [← hFeq, ← hFeq]
    exact hFp a
  obtain ⟨Q, hQcard, hQ⟩ := relative_rolle_step_samples (n+1) ρ b b h out hT
    (hρs.differentiable (by simp)) (hbs.differentiable (by simp)) (hhs.differentiable (by simp))
    (hρs.continuous_deriv (by simp)) (hbs.continuous_deriv (by simp))
    (hhs.continuous_deriv (by simp)) hbs.continuous houts.continuous
    (projectiveSine_center T a) (fun t _ => hbn t)
    (projectiveSine_ne_zero_between hT a) hperiod hid H hH
  refine ⟨Q, ?_, hQ⟩
  rw [hQcard, hHcard, Finset.card_erase_of_mem ha]
  have := Finset.card_pos.mpr ⟨a,ha⟩
  omega

private theorem relative_rolle_step (n : ℕ) (ih : RelativeRolleProperty (n+1)) :
    RelativeRolleProperty (n+2) := by
  intro E hE T hT hbound hmono B p hp0 hpb hp hpp hker v hv hvp a S hS
  classical
  by_cases he : S = ∅
  · subst S
    exact ⟨∅, rfl, by simp⟩
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have ba := (hS b hb).1.1
  have bt := (hS b hb).1.2
  let R := S.image (periodRotate T b)
  have hRcard : R.card = S.card := Finset.card_image_of_injOn
    ((periodRotate_injOn ba bt).mono (fun t ht => (hS t ht).1))
  have hbR : b ∈ R := Finset.mem_image.mpr ⟨b, hb, by simp [periodRotate]⟩
  have hσ : (-1:ℝ)^((n+2)-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hR : ∀ t ∈ R, t ∈ Ico b (b+T) ∧ v t = 0 ∧ deriv v t ≠ 0 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨periodRotate_mem ba bt (hS x hx).1,
      (periodRotate_preserves (P := fun t => v t = 0 ∧ deriv v t ≠ 0)
        (signed_period_simple_iff v (hv.differentiable (by simp)) hσ hvp)).mpr (hS x hx).2⟩
  obtain ⟨Q, hQcard, hQ⟩ := relative_rolle_anchored_step n ih E hE T hT hbound
    (fun f t => by simpa using hmono f t) B p hp0 hpb hp hker v hv
    (fun t => by simpa using hvp t) b R hbR hR
  have houtp := applyRow_signed_monodromy (n+2) p v T ((-1:ℝ)^((n+2)-1)) hpp hvp
  obtain ⟨Q', hQ'card, hQ'⟩ := unrotate_period_sample ba bt Q
    (fun t ht => (hQ t ht).1) (fun t => applyRow (n+2) p v t = 0)
    (signed_period_zero_iff _ hσ houtp) (fun t ht => (hQ t ht).2)
  exact ⟨Q', hQ'card.trans (hQcard.trans hRcard), hQ'⟩

theorem relative_rolle_order (n : ℕ) : RelativeRolleProperty (n+1) := by
  induction n with
  | zero => exact relative_rolle_one
  | succ n ih => exact relative_rolle_step n ih

/-- Proposition 14.1, in finite sample form, on an arbitrary half-open
period. Every hypothesis concerns the actual operator, analytic kernel,
and smooth input. The output zero sample is constructed by induction. -/
theorem relative_rolle_samples (k : ℕ) (hk : 0 < k) : RelativeRolleProperty k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  exact relative_rolle_order n

end MixedLoewner.Analytic
