import MixedLoewner.CyclicRolle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Transporting finite zero samples between periods

Moving the cut of a half-open period preserves distinct zero counts and
multiplicity sums. This permits the relative Rolle induction to choose an
input zero as its distinguished endpoint.
-/
noncomputable section
open Set Finset
open scoped BigOperators
namespace MixedLoewner.Analytic

def periodRotate (T b t : ℝ) : ℝ := if t<b then t+T else t

def periodUnrotate (T a t : ℝ) : ℝ := if a+T≤t then t-T else t

lemma periodRotate_mem {a b T t : ℝ} (hab : a≤b) (hb : b<a+T)
    (ht : t∈Ico a (a+T)) : periodRotate T b t∈Ico b (b+T) := by
  unfold periodRotate
  split_ifs with h <;> constructor <;> linarith [ht.1,ht.2]

lemma periodUnrotate_mem {a b T t : ℝ} (hab : a≤b) (hb : b<a+T)
    (ht : t∈Ico b (b+T)) : periodUnrotate T a t∈Ico a (a+T) := by
  unfold periodUnrotate
  split_ifs with h <;> constructor <;> linarith [ht.1,ht.2]

lemma periodUnrotate_rotate {a b T t : ℝ} (hab : a≤b) (hb : b<a+T)
    (ht : t∈Ico a (a+T)) : periodUnrotate T a (periodRotate T b t)=t := by
  unfold periodRotate periodUnrotate
  split_ifs <;> linarith [ht.1,ht.2]

lemma periodRotate_unrotate {a b T t : ℝ} (hab : a≤b) (hb : b<a+T)
    (ht : t∈Ico b (b+T)) : periodRotate T b (periodUnrotate T a t)=t := by
  unfold periodRotate periodUnrotate
  split_ifs <;> linarith [ht.1,ht.2]

lemma periodRotate_injOn {a b T : ℝ} (hab : a≤b) (hb : b<a+T) :
    Set.InjOn (periodRotate T b) (Ico a (a+T)) := by
  intro x hx y hy he
  have hh := congrArg (periodUnrotate T a) he
  simpa only [periodUnrotate_rotate hab hb hx,periodUnrotate_rotate hab hb hy] using hh

lemma periodUnrotate_injOn {a b T : ℝ} (hab : a≤b) (hb : b<a+T) :
    Set.InjOn (periodUnrotate T a) (Ico b (b+T)) := by
  intro x hx y hy he
  have hh := congrArg (periodRotate T b) he
  simpa only [periodRotate_unrotate hab hb hx,periodRotate_unrotate hab hb hy] using hh

lemma periodRotate_preserves {P : ℝ→Prop} {T b t : ℝ}
    (h : ∀x,P (x+T)↔P x) : P (periodRotate T b t)↔P t := by
  unfold periodRotate
  split_ifs <;> simp [h]

lemma periodUnrotate_preserves {P : ℝ→Prop} {T a t : ℝ}
    (h : ∀x,P (x+T)↔P x) : P (periodUnrotate T a t)↔P t := by
  unfold periodUnrotate
  split_ifs
  · simpa using (h (t-T)).symm
  · rfl

/-- A finite sample in a half-open period can be moved to a new cut,
without losing any point or any periodic property. -/
theorem rotate_period_sample {a b T : ℝ} (hab : a≤b) (hb : b<a+T)
    (S : Finset ℝ) (hS : ∀t∈S,t∈Ico a (a+T)) (P : ℝ→Prop)
    (hP : ∀t,P (t+T)↔P t) (hz : ∀t∈S,P t) :
    ∃R : Finset ℝ, R.card=S.card ∧ ∀t∈R,t∈Ico b (b+T) ∧ P t := by
  refine ⟨S.image (periodRotate T b),Finset.card_image_of_injOn
    ((periodRotate_injOn hab hb).mono hS),?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨periodRotate_mem hab hb (hS x hx),(periodRotate_preserves hP).mpr (hz x hx)⟩

theorem unrotate_period_sample {a b T : ℝ} (hab : a≤b) (hb : b<a+T)
    (S : Finset ℝ) (hS : ∀t∈S,t∈Ico b (b+T)) (P : ℝ→Prop)
    (hP : ∀t,P (t+T)↔P t) (hz : ∀t∈S,P t) :
    ∃R : Finset ℝ, R.card=S.card ∧ ∀t∈R,t∈Ico a (a+T) ∧ P t := by
  refine ⟨S.image (periodUnrotate T a),Finset.card_image_of_injOn
    ((periodUnrotate_injOn hab hb).mono hS),?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨periodUnrotate_mem hab hb (hS x hx),(periodUnrotate_preserves hP).mpr (hz x hx)⟩

lemma periodRotate_exact {a b T : ℝ} (hab : a≤b) (hb : b<a+T)
    (S : Finset ℝ) (P : ℝ→Prop) (hP : ∀t,P (t+T)↔P t)
    (hS : ∀t,t∈S↔t∈Ico a (a+T) ∧ P t) :
    ∀t,t∈S.image (periodRotate T b)↔t∈Ico b (b+T) ∧ P t := by
  intro t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨periodRotate_mem hab hb ((hS x).mp hx).1,
      (periodRotate_preserves hP).mpr ((hS x).mp hx).2⟩
  · rintro ⟨ht,hpt⟩
    exact Finset.mem_image.mpr ⟨periodUnrotate T a t,
      (hS _).mpr ⟨periodUnrotate_mem hab hb ht,(periodUnrotate_preserves hP).mpr hpt⟩,
      periodRotate_unrotate hab hb ht⟩

lemma periodRotate_sum {a b T : ℝ} (hab : a≤b) (hb : b<a+T)
    (S : Finset ℝ) (hS : ∀t∈S,t∈Ico a (a+T))
    {M : Type*} [AddCommMonoid M] (w : ℝ→M) (hw : ∀t,w (t+T)=w t) :
    ∑t∈S.image (periodRotate T b),w t = ∑t∈S,w t := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro t _
    unfold periodRotate
    split_ifs <;> simp [hw]
  · intro x hx y hy
    exact periodRotate_injOn hab hb (hS x hx) (hS y hy)

lemma signed_period_zero_iff (f : ℝ→ℝ) {σ T : ℝ} (hσ : σ≠0)
    (hp : ∀t,f (t+T)=σ*f t) (t : ℝ) : f (t+T)=0↔f t=0 := by
  rw [hp,mul_eq_zero]
  simp [hσ]

lemma signed_period_deriv (f : ℝ→ℝ) {σ T : ℝ} (hf : Differentiable ℝ f)
    (hp : ∀t,f (t+T)=σ*f t) (t : ℝ) : deriv f (t+T)=σ*deriv f t := by
  have he : (fun x=>f (x+T))=(fun x=>σ*f x) := funext hp
  have hl := ((hf (t+T)).hasDerivAt.comp t ((hasDerivAt_id t).add_const T)).deriv
  have hr := ((hf t).hasDerivAt.const_mul σ).deriv
  simp only [one_mul,mul_one,Function.comp_def,id_eq] at hl
  rw [he,hr] at hl
  exact hl.symm

lemma signed_period_simple_iff (f : ℝ→ℝ) {σ T : ℝ} (hf : Differentiable ℝ f)
    (hσ : σ≠0) (hp : ∀t,f (t+T)=σ*f t) (t : ℝ) :
    (f (t+T)=0 ∧ deriv f (t+T)≠0)↔(f t=0 ∧ deriv f t≠0) := by
  rw [signed_period_zero_iff f hσ hp,signed_period_deriv f hf hp,mul_ne_zero_iff]
  simp [hσ]

/-- The first-order relative Rolle theorem on any chosen half-open period.
The cut is moved to a sampled input zero and moved back after counting. -/
theorem first_order_relative_rolle_any_period (v φ c : ℝ→ℝ) (a T : ℝ)
    (hv : Differentiable ℝ v) (hφ : Differentiable ℝ φ)
    (hn : ∀t,φ t≠0) (hker : ∀t,deriv φ t+c t*φ t=0)
    (vp : ∀t,v (t+T)=v t) (φp : ∀t,φ (t+T)=φ t) (cp : ∀t,c (t+T)=c t)
    (S : Finset ℝ) (hS : ∀t∈S,t∈Ico a (a+T) ∧ v t=0) :
    ∃R : Finset ℝ, R.card=S.card ∧
      ∀t∈R,t∈Ico a (a+T) ∧ deriv v t+c t*v t=0 := by
  classical
  by_cases he : S=∅
  · subst S
    exact ⟨∅,rfl,by simp⟩
  obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have ba := (hS b hb).1.1
  have bt := (hS b hb).1.2
  let R := S.image (periodRotate T b)
  have rc : R.card=S.card := Finset.card_image_of_injOn
    ((periodRotate_injOn ba bt).mono (fun t ht=>(hS t ht).1))
  have rb : b∈R := by
    apply Finset.mem_image.mpr
    exact ⟨b,hb,by simp [periodRotate]⟩
  have rs : ∀t∈R,t∈Ico b (b+T) ∧ v t=0 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨periodRotate_mem ba bt (hS x hx).1,
      (periodRotate_preserves (P:=fun t=>v t=0) (T:=T) (b:=b) (t:=x) (fun t=>by dsimp only; rw [vp t])).mpr (hS x hx).2⟩
  obtain ⟨Q,hQ,hQz⟩ := first_order_relative_rolle v φ c hv hφ hn hker (vp b) (φp b) R rb rs
  have dp (t : ℝ) : deriv v (t+T)=deriv v t := by
    simpa using signed_period_deriv v (σ:=1) hv (fun t=>by simpa using vp t) t
  obtain ⟨R',hc,hz⟩ := unrotate_period_sample ba bt Q
    (fun t ht=>⟨(hQz t ht).1.1.le,(hQz t ht).1.2⟩)
    (fun t=>deriv v t+c t*v t=0) (fun t=>by dsimp only; rw [dp t,cp t,vp t])
    (fun t ht=>(hQz t ht).2)
  exact ⟨R',hc.trans (hQ.trans rc),hz⟩

end MixedLoewner.Analytic
