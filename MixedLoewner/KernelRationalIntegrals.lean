import MixedLoewner.KernelMomentTransform
import MixedLoewner.HalfPlaneIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Convergence and the half-plane integral in Proposition 13.4

Polynomial estimates and Cauchy--Goursat on expanding rectangles supply the
integrability and vanishing rational integrals used by the kernel formula.
-/
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped BigOperators Topology
namespace MixedLoewner.KernelRational

lemma norm_eval_growth (p : ℂ[X]) : ∃ A > (0:ℝ), ∀ z : ℂ,
    ‖p.eval z‖ ≤ A * (1+‖z‖)^p.natDegree := by
  let A := 1 + ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖
  have hs : 0 ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨A, by dsimp [A]; positivity, fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc
    ‖∑ i ∈ Finset.range (p.natDegree+1), p.coeff i*z^i‖ ≤
        ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i*z^i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖*(1+‖z‖)^p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖z‖ ≤ 1+‖z‖) i).trans
        (pow_le_pow_right₀ (by have := norm_nonneg z; linarith) (by have := Finset.mem_range.mp hi; omega))
    _ ≤ A*(1+‖z‖)^p.natDegree := by rw [← Finset.sum_mul]; dsimp [A]; nlinarith [pow_nonneg (by positivity : 0 ≤ 1+‖z‖) p.natDegree]

lemma linear_growth_lower (a z : ℂ) (ε : ℝ) (he : 0<ε)
    (hsep : ε ≤ ‖z-a‖) :
    (ε/(ε+1+‖a‖))*(1+‖z‖) ≤ ‖z-a‖ := by
  have ht : ‖z‖ ≤ ‖z-a‖+‖a‖ := by simpa using norm_add_le (z-a) a
  have hd : 0<ε+1+‖a‖ := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).2
  nlinarith [mul_le_mul_of_nonneg_right hsep (show 0≤1+‖a‖ by positivity)]

lemma multiset_growth_lower (s : Multiset ℂ) (S : Set ℂ)
    (h : ∀ a∈s, ∃ c>0, ∀ z∈S, c*(1+‖z‖)≤‖z-a‖) :
    ∃ C>0, ∀ z∈S, C*(1+‖z‖)^s.card ≤ ‖(s.map (fun a => z-a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | cons a s ih =>
    obtain ⟨c,hc,ha⟩ := h a (by simp)
    obtain ⟨C,hC,hs⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨c*C,mul_pos hc hC,fun z hz => ?_⟩
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,pow_succ]
    have hh := mul_le_mul (ha z hz) (hs z hz)
      (by positivity : 0≤C*(1+‖z‖)^s.card) (norm_nonneg (z-a))
    nlinarith [hh]

lemma norm_eval_lower (p : ℂ[X]) (hp : p≠0) (S : Set ℂ)
    (h : ∀ a∈p.roots, ∃ c>0, ∀ z∈S, c*(1+‖z‖)≤‖z-a‖) :
    ∃ C>0, ∀ z∈S, C*(1+‖z‖)^p.natDegree ≤ ‖p.eval z‖ := by
  obtain ⟨C,hC,hg⟩ := multiset_growth_lower p.roots S h
  refine ⟨‖p.leadingCoeff‖*C,mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)) hC,fun z hz => ?_⟩
  have sp : p.Splits (RingHom.id ℂ) := IsAlgClosed.splits p
  rw [eval_eq_prod_roots_sub_of_splits_id sp,norm_mul]
  have card : p.roots.card=p.natDegree := by simpa using (natDegree_eq_card_roots sp).symm
  have hg' := hg z hz
  rw [card] at hg'
  nlinarith [mul_le_mul_of_nonneg_left hg' (norm_nonneg p.leadingCoeff)]

lemma norm_eval_lower_halfPlane (p : ℂ[X]) (hp : p≠0)
    (hroots : ∀ a∈p.roots, 0<a.im) :
    ∃ C>0, ∀ z : ℂ, z.im≤0 → C*(1+‖z‖)^p.natDegree ≤ ‖p.eval z‖ := by
  apply norm_eval_lower p hp {z | z.im≤0}
  intro a ha
  have hi := hroots a ha
  refine ⟨a.im/(a.im+1+‖a‖),div_pos hi (by positivity),fun z hz => ?_⟩
  apply linear_growth_lower a z a.im hi
  have hb := Complex.abs_im_le_norm (z-a)
  simp only [Complex.sub_im] at hb
  have hh : a.im ≤ |z.im-a.im| := by rw [abs_of_nonpos (by dsimp at hz; linarith)]; dsimp at hz; linarith
  exact hh.trans hb

lemma norm_eval_lower_real (p : ℂ[X]) (hp : p≠0)
    (hreal : ∀ t : ℝ, p.eval (t:ℂ)≠0) :
    ∃ C>0, ∀ t : ℝ, C*(1+|t|)^p.natDegree ≤ ‖p.eval (t:ℂ)‖ := by
  have hroot : ∀ a∈p.roots, a.im≠0 := by
    intro a ha hi
    have he : (a.re:ℂ)=a := by apply Complex.ext <;> simp [hi]
    exact hreal a.re (by rw [he]; exact (mem_roots hp).mp ha)
  obtain ⟨C,hC,hg⟩ := norm_eval_lower p hp {z | z.im=0} (by
    intro a ha
    have hi : 0 < |a.im| := abs_pos.mpr (hroot a ha)
    refine ⟨|a.im|/(|a.im|+1+‖a‖),div_pos hi (by positivity),fun z hz => ?_⟩
    apply linear_growth_lower a z |a.im| hi
    change z.im=0 at hz
    have hb := Complex.abs_im_le_norm (z-a)
    simpa only [Complex.sub_im,hz,zero_sub,abs_neg] using hb)
  exact ⟨C,hC,fun t => by simpa using hg (t:ℂ) (by simp)⟩

lemma decay_of_growth {u v t A C : ℝ} {m n : ℕ}
    (ht : 0≤t) (hA : 0<A) (hC : 0<C)
    (huA : u≤A*(1+t)^m) (hvC : C*(1+t)^n≤v) (hmn : m+2≤n) :
    u/v ≤ (A/C)/(1+t^2) := by
  have hx : 0<1+t := by positivity
  have hv : 0<v := lt_of_lt_of_le (mul_pos hC (pow_pos hx _)) hvC
  have hden : 0<1+t^2 := by positivity
  have hpow : (1+t)^m*(1+t^2)≤(1+t)^n := by
    calc
      (1+t)^m*(1+t^2) ≤ (1+t)^m*(1+t)^2 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx.le _); nlinarith
      _ = (1+t)^(m+2) := (pow_add _ _ _).symm
      _ ≤ (1+t)^n := pow_le_pow_right₀ (by linarith) hmn
  have hbound : u*C*(1+t^2)≤A*v := by
    calc
      u*C*(1+t^2) ≤ (A*(1+t)^m)*C*(1+t^2) := by gcongr
      _ = A*C*((1+t)^m*(1+t^2)) := by ring
      _ ≤ A*C*(1+t)^n := by gcongr
      _ ≤ A*v := by nlinarith [mul_le_mul_of_nonneg_left hvC hA.le]
  apply (div_le_div_iff₀ hv hden).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hC).2
  nlinarith [hbound]

lemma rational_real_decay (p r : ℂ[X]) (hp : p≠0)
    (hreal : ∀ t : ℝ, p.eval (t:ℂ)≠0) (hdeg : r.natDegree+2≤p.natDegree) :
    ∃ K>0, ∀ t : ℝ, ‖r.eval (t:ℂ)/p.eval (t:ℂ)‖ ≤ K/(1+t^2) := by
  obtain ⟨A,hA,ha⟩ := norm_eval_growth r
  obtain ⟨C,hC,hc⟩ := norm_eval_lower_real p hp hreal
  refine ⟨A/C,div_pos hA hC,fun t => ?_⟩
  rw [norm_div]
  have hn : ‖r.eval (t:ℂ)‖≤A*(1+|t|)^r.natDegree := by simpa using ha (t:ℂ)
  have hd := decay_of_growth (abs_nonneg t) hA hC hn (hc t) hdeg
  simpa only [sq_abs] using hd

lemma rational_real_integrable (p r : ℂ[X]) (hp : p≠0)
    (hreal : ∀ t : ℝ, p.eval (t:ℂ)≠0) (hdeg : r.natDegree+2≤p.natDegree) :
    Integrable (fun t : ℝ => r.eval (t:ℂ)/p.eval (t:ℂ)) := by
  obtain ⟨K,hK,hbound⟩ := rational_real_decay p r hp hreal hdeg
  have hc : Continuous (fun t : ℝ => r.eval (t:ℂ)/p.eval (t:ℂ)) :=
    (r.continuous.comp Complex.continuous_ofReal).div
      (p.continuous.comp Complex.continuous_ofReal) hreal
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa only [div_eq_mul_inv] using hbound t)

lemma rational_halfPlane_decay (p r : ℂ[X]) (hp : p≠0)
    (hroots : ∀ a∈p.roots, 0<a.im) (hdeg : r.natDegree+2≤p.natDegree) :
    ∃ K>0, ∀ z : ℂ, z.im≤0 → ‖r.eval z/p.eval z‖ ≤ K/(1+‖z‖^2) := by
  obtain ⟨A,hA,ha⟩ := norm_eval_growth r
  obtain ⟨C,hC,hc⟩ := norm_eval_lower_halfPlane p hp hroots
  refine ⟨A/C,div_pos hA hC,fun z hz => ?_⟩
  rw [norm_div]
  exact decay_of_growth (norm_nonneg _) hA hC (ha z) (hc z hz) hdeg

lemma stable_weight_moments (p : ℂ[X])
    (hreal : ∀ t : ℝ, p.eval (t:ℂ)≠0) (q : ℝ[X]) (n : ℕ)
    (hdeg : q.natDegree+n+2≤2*p.natDegree) :
    KernelMoment.MomentsIntegrable (fun t : ℝ => 1/‖p.eval (t:ℂ)‖^2) q n := by
  have hp : p≠0 := by intro h; simpa [h] using hreal 0
  intro j hj
  let r : ℂ[X] := (X^j*q).map (algebraMap ℝ ℂ)
  have hrdeg : r.natDegree+2≤(p^2).natDegree := by
    have hh := Polynomial.natDegree_mul_le (p := (X^j : ℝ[X])) (q := q)
    simp only [natDegree_pow,natDegree_X,one_mul] at hh
    dsimp [r]
    rw [natDegree_map,natDegree_pow]
    omega
  have hp2 : p^2≠0 := pow_ne_zero _ hp
  have hreal2 (t : ℝ) : (p^2).eval (t:ℂ)≠0 := by simpa using pow_ne_zero 2 (hreal t)
  have hint := rational_real_integrable (p^2) r hp2 hreal2 hrdeg
  have heval (t : ℝ) : r.eval (t:ℂ) = ((t^j*q.eval t : ℝ):ℂ) := by
    change Polynomial.eval ((algebraMap ℝ ℂ) t) ((X^j*q).map (algebraMap ℝ ℂ)) = _
    rw [Polynomial.eval_map,Polynomial.eval₂_at_apply]
    simp
  have hc : Continuous (fun t : ℝ => t^j*q.eval t*(1/‖p.eval (t:ℂ)‖^2)) := by
    apply (continuous_id.pow j |>.mul q.continuous).mul
    exact continuous_const.div ((p.continuous.comp Complex.continuous_ofReal).norm.pow 2)
      (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreal t)))
  apply Integrable.mono' hint.norm hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,norm_div,heval,Complex.norm_real,Polynomial.eval_pow,norm_pow]
  simp [abs_mul,abs_div,abs_inv,abs_of_nonneg (sq_nonneg ‖p.eval (t:ℂ)‖),div_eq_mul_inv]

/-- The contour step in Proposition 13.4: all poles are strictly above
 the real line and the rational function has at least quadratic decay. -/
theorem upper_poles_integral_eq_zero (p r : ℂ[X]) (hp : p≠0)
    (hroots : ∀ a∈p.roots, 0<a.im) (hdeg : r.natDegree+2≤p.natDegree) :
    Integrable (fun t : ℝ => r.eval (t:ℂ)/p.eval (t:ℂ)) ∧
      (∫ t : ℝ, r.eval (t:ℂ)/p.eval (t:ℂ))=0 := by
  obtain ⟨K,_hK,hbound⟩ := rational_halfPlane_decay p r hp hroots hdeg
  apply HalfPlane.integral_real_eq_zero (C:=K) _ hbound
  intro z hz
  apply r.differentiable.differentiableAt.div p.differentiable.differentiableAt
  intro he
  have hr := hroots z ((Polynomial.mem_roots hp).mpr he)
  linarith

end MixedLoewner.KernelRational
