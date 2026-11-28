import MixedLoewner.NewtonCentering

/-! # Operations on convergent ramified factorizations of a monic family

Polynomial identities are maintained for one common ramification parameter.
At the final step continuity fills in the center of the punctured disk.
-/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace MixedLoewner.RamifiedFactorization

def branchProduct : List (ℂ → ℂ) → ℂ → ℂ → ℂ
  | [], _, _ => 1
  | h :: hs, t, y => (y-h t) * branchProduct hs t y

def splitPolynomial (hs : List (ℂ → ℂ)) (t : ℂ) : ℂ[X] :=
  (hs.map (fun h => X-C (h t))).prod

theorem eval_splitPolynomial (hs : List (ℂ → ℂ)) (t y : ℂ) :
    (splitPolynomial hs t).eval y = branchProduct hs t y := by
  induction hs with
  | nil => simp [splitPolynomial,branchProduct]
  | cons h hs ih => simpa [splitPolynomial,branchProduct] using congrArg (fun z => (y-h t)*z) ih

/-- The intermediate witness uses a punctured disk, allowing negative powers
when reversing a Newton rescaling. The final theorem extends it to the origin. -/
def HasRoots (f : ℂ → ℂ[X]) (m : ℕ) : Prop :=
  ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), hs.length = m ∧
    (∀ a ∈ hs, AnalyticAt ℂ a 0) ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ y : ℂ, (f (t^E)).eval y = branchProduct hs t y

private theorem power_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℂ => t^n) (𝓝 0) (𝓝 0) := by
  simpa [zero_pow hn.ne'] using (continuousAt_id.pow n : ContinuousAt (fun t : ℂ => t^n) 0).tendsto

private theorem power_punctured {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℂ => t^n) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(power_tendsto hn).mono_left nhdsWithin_le_nhds,
    (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).mono (fun _ ht => pow_ne_zero n ht)⟩

private theorem power_analytic {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) {n : ℕ} (hn : 0 < n) :
    AnalyticAt ℂ (fun t : ℂ => a (t^n)) 0 :=
  ha.comp_of_eq (analyticAt_id.pow n) (zero_pow hn.ne')

private theorem repower (hs : List (ℂ → ℂ)) (n : ℕ) (t y : ℂ) :
    branchProduct (hs.map fun a t => a (t^n)) t y = branchProduct hs (t^n) y := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [branchProduct,ih]

private theorem product_append (a b : List (ℂ → ℂ)) (t y : ℂ) :
    branchProduct (a++b) t y = branchProduct a t y * branchProduct b t y := by
  induction a with
  | nil => simp [branchProduct]
  | cons h hs ih => simp [branchProduct,ih,mul_assoc]

theorem roots_germ_congr {f g : ℂ → ℂ[X]} {m : ℕ} (hfg : f =ᶠ[𝓝 0] g) (hr : HasRoots g m) :
    HasRoots f m := by
  obtain ⟨E,hE,hs,hlen,ha,hh⟩ := hr
  refine ⟨E,hE,hs,hlen,ha,?_⟩
  filter_upwards [hh, ((power_tendsto hE).eventually hfg).filter_mono nhdsWithin_le_nhds] with t ht he
  simpa only [he] using ht

/-- Independent ramification denominators are made common by multiplication. -/
theorem roots_mul {f g h : ℂ → ℂ[X]} {m n : ℕ}
    (hfg : ∀ᶠ t in 𝓝 0, h t = f t*g t) (hf : HasRoots f m) (hg : HasRoots g n) :
    HasRoots h (m+n) := by
  obtain ⟨A,hA,as,ha,han,hae⟩ := hf
  obtain ⟨B,hB,bs,hb,hbn,hbe⟩ := hg
  let xs := as.map fun a t => a (t^B)
  let ys := bs.map fun b t => b (t^A)
  refine ⟨A*B,Nat.mul_pos hA hB,xs++ys,by simp [xs,ys,ha,hb],?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with x | y
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp x
      exact power_analytic (han a ha) hB
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp y
      exact power_analytic (hbn b hb) hA
  · filter_upwards [(power_punctured hB).eventually hae,(power_punctured hA).eventually hbe,
      ((power_tendsto (Nat.mul_pos hA hB)).eventually hfg).filter_mono nhdsWithin_le_nhds] with t h1 h2 h3
    intro y
    rw [h3,eval_mul,product_append]
    simp only [xs,ys,repower,←h1 y,←h2 y,←pow_mul,Nat.mul_comm B A]

private theorem zero_product (n : ℕ) (t y : ℂ) :
    branchProduct (List.replicate n (fun _ => 0)) t y = y^n := by
  induction n with
  | zero => simp [branchProduct]
  | succ n ih => simp [List.replicate_succ,branchProduct,pow_succ,ih,mul_comm]

theorem roots_monomial (n : ℕ) : HasRoots (fun _ => X^n) n := by
  refine ⟨1,by decide,List.replicate n (fun _ => 0),by simp,?_,?_⟩
  · intro a ha
    rw [List.eq_of_mem_replicate ha]
    exact analyticAt_const
  · exact Eventually.of_forall fun t y => by simp [zero_product]

private theorem shiftProduct (hs : List (ℂ → ℂ)) (c : ℂ → ℂ) (t y : ℂ) :
    branchProduct (hs.map fun a t => a t + c t) t y = branchProduct hs t (y-c t) := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [List.map_cons,branchProduct,ih]; ring

theorem roots_unshift {f : ℂ → ℂ[X]} {n : ℕ}
    (ha : ∀ j : ℕ, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hr : HasRoots (NewtonCentering.centered n f) n) : HasRoots f n := by
  obtain ⟨E,hE,hs,hlen,han,hh⟩ := hr
  let c (t : ℂ) := NewtonCentering.shift n f (t^E)
  refine ⟨E,hE,hs.map (fun a t => a t+c t),by simp [hlen],?_,?_⟩
  · intro a ha'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha'
    exact (han b hb).add (power_analytic (NewtonCentering.shift_analytic n ha) hE)
  · filter_upwards [hh] with t ht
    intro y
    rw [shiftProduct]
    simpa [NewtonCentering.centered_eval,c] using ht (y-c t)

private theorem scaleProduct (hs : List (ℂ → ℂ)) (c : ℂ → ℂ) (t y : ℂ) :
    branchProduct (hs.map fun a t => c t * a t) t (c t*y) = c t^hs.length * branchProduct hs t y := by
  induction hs with
  | nil => simp [branchProduct]
  | cons h hs ih => simp only [List.length_cons,List.map_cons,branchProduct,pow_succ,ih]; ring

/-- Undo the Newton substitution t ↦ t^E, y ↦ t^s y. -/
theorem roots_unscale {f g : ℂ → ℂ[X]} {E s n : ℕ} (hE : 0 < E)
    (hscale : ∀ᶠ t in 𝓝 0, ∀ y : ℂ, (f (t^E)).eval (t^s*y) = t^(s*n)*(g t).eval y)
    (hr : HasRoots g n) : HasRoots f n := by
  obtain ⟨B,hB,hs,hlen,han,hh⟩ := hr
  let c (t : ℂ) := (t^B)^s
  refine ⟨B*E,Nat.mul_pos hB hE,hs.map (fun a t => c t*a t),by simp [hlen],?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ((analyticAt_id.pow B).pow s).mul (han b hb)
  · filter_upwards [hh, ((power_tendsto hB).eventually hscale).filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)] with t ht hst htn
    intro y
    have hcn : c t ≠ 0 := pow_ne_zero _ (pow_ne_zero _ htn)
    obtain ⟨w,hw⟩ : ∃ w : ℂ, y = c t*w := ⟨y/(c t), by field_simp⟩
    rw [hw,scaleProduct,hlen,←ht w]
    simpa only [c,←pow_mul,Nat.mul_assoc] using hst w

/-- The identity continues to the central fiber, simultaneously for all
coefficient powers, by uniqueness of limits of polynomial evaluations. -/
theorem roots_on_full_neighborhood {f : ℂ → ℂ[X]} {n : ℕ}
    (ha : ∀ j : ℕ, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ t, (f t).natDegree ≤ n) (hr : HasRoots f n) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), hs.length = n ∧
      (∀ a ∈ hs, AnalyticAt ℂ a 0) ∧ ∀ᶠ t in 𝓝 0, f (t^E) = splitPolynomial hs t := by
  obtain ⟨E,hE,hs,hlen,han,hh⟩ := hr
  refine ⟨E,hE,hs,hlen,han,?_⟩
  have hcenter (y : ℂ) : (f ((0:ℂ)^E)).eval y = branchProduct hs 0 y := by
    have hleft : ContinuousAt (fun t : ℂ => (f (t^E)).eval y) 0 := by
      have heq (t : ℂ) := eval_eq_sum_range' (show (f (t^E)).natDegree < n+1 by have := hd (t^E); omega) y
      simp_rw [heq]
      apply AnalyticAt.continuousAt (𝕜 := ℂ)
      exact (Finset.range (n+1)).analyticAt_sum fun j _ =>
        (power_analytic (ha j) hE).mul analyticAt_const
    have hright : ContinuousAt (fun t => branchProduct hs t y) 0 := by
      clear hlen hh
      induction hs with
      | nil => exact continuousAt_const
      | cons h hs ih =>
        apply (continuousAt_const.sub (han h (by simp)).continuousAt).mul
        exact ih (fun a ha => han a (by simp [ha]))
    exact tendsto_nhds_unique_of_eventuallyEq (hleft.tendsto.mono_left nhdsWithin_le_nhds)
      (hright.tendsto.mono_left nhdsWithin_le_nhds) (hh.mono fun t h => h y)
  apply (eventually_nhdsWithin_iff.mp hh).mono
  intro t ht
  apply Polynomial.funext
  intro y
  rw [eval_splitPolynomial]
  by_cases hn : t = 0
  · simpa [hn] using hcenter y
  · exact ht hn y

end MixedLoewner.RamifiedFactorization
