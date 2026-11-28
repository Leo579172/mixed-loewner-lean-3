import MixedLoewner.OrderBounds
import MixedLoewner.AnalyticFiniteReduction
import MixedLoewner.PolynomialOperator
import MixedLoewner.LaurentWinding

/-! Reduction of the analytic mixed bound to an explicit one-variable
polynomial disk-count problem. The numerator is computed directly from the
input monomials and the operator list, with no analytic series as data. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology ComplexConjugate
namespace MixedLoewner.CartesianPolynomial
open Analytic

def ceiling : List Term → ℕ
  | [] => 0
  | t::ts => max (t.2.1+t.2.2) (ceiling ts)

def numeratorTerm (N : ℕ) (ρ : ℝ) (s : Term) : ℂ[X] :=
  C (s.1*(ρ:ℂ)^(s.2.1+s.2.2)) * X^(N-(s.2.1+s.2.2)) *
    (xPolynomial.comp (X^2))^s.2.1 * (yPolynomial.comp (X^2))^s.2.2

def numerator (N : ℕ) (ρ : ℝ) (ts : List Term) : ℂ[X] :=
  (ts.map (numeratorTerm N ρ)).sum

private theorem coords (w : ℂ) (hw : ‖w‖ = 1) :
    w*xpos w = xPolynomial.eval (w^2) ∧ w*ypos w = yPolynomial.eval (w^2) := by
  have hc : w*conj w = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num
  change w*(w.re:ℂ) = _ ∧ w*(w.im:ℂ) = _
  simp only [Complex.re_eq_add_conj, Complex.im_eq_sub_conj,xPolynomial,yPolynomial,
    eval_mul,eval_X,eval_add,eval_one,eval_C,eval_sub]
  constructor <;> field_simp <;> first | linear_combination hc | linear_combination -hc

theorem numerator_on_circle (ts : List Term) {N : ℕ} (hN : ceiling ts ≤ N)
    (ρ : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    (numerator N ρ ts).eval w = w^N*value ts (ρ*w) := by
  induction ts with
  | nil => simp [numerator,value]
  | cons t ts ih =>
    have hle := (max_le_iff.mp hN).1
    have hts := ih (max_le_iff.mp hN).2
    change (_+numerator N ρ ts).eval w = w^N*(term t (ρ*w)+value ts (ρ*w))
    rw [eval_add,mul_add,hts]
    apply congrArg (· + w^N*value ts (ρ*w))
    obtain ⟨hx,hy⟩ := coords w hw
    simp only [numeratorTerm,eval_mul,eval_C,eval_pow,eval_X,eval_comp,←hx,←hy,term]
    have sx : xpos (ρ*w) = ρ*xpos w := by simp [xpos]
    have sy : ypos (ρ*w) = ρ*ypos w := by simp [ypos]
    rw [sx,sy]
    have he : N-(t.2.1+t.2.2)+(t.2.1+t.2.2)=N := Nat.sub_add_cancel hle
    calc
      _ = w^(N-(t.2.1+t.2.2)+(t.2.1+t.2.2)) *
        (t.1 * (ρ*xpos w)^t.2.1 * (ρ*ypos w)^t.2.2) := by simp only [mul_pow,pow_add]; ring
      _ = _ := by rw [he]

theorem count_at_radius (ts : List Term) {N : ℕ} (hN : ceiling ts ≤ N) {ρ : ℝ} 
    (hn : ∀ w : ℂ, ‖w‖=1 → value ts (ρ*w) ≠ 0)
    {k : ℤ} (hw : circleWinding (value ts) ρ k) :
    (enclosed (numerator N ρ ts) 1 : ℤ) = N+k := by
  have free (w : ℂ) (h : ‖w‖=1) : (numerator N ρ ts).eval w ≠ 0 := by
    rw [numerator_on_circle ts hN ρ w h]
    exact mul_ne_zero (pow_ne_zero N (norm_ne_zero_iff.mp (h ▸ one_ne_zero))) (hn w h)
  have scaled : circleWinding (fun w : ℂ => value ts (ρ*w)) 1 k := by
    simpa only [circleWinding,circleMap_zero,Complex.ofReal_one,one_mul] using hw
  have he := (circleWinding_congr_on (r:=1) (f:=(numerator N ρ ts).eval)
    (g:=fun w => w^N*value ts (ρ*w)) (fun t => numerator_on_circle ts hN _ _ (by simp))).mp
      (polynomial_circle_winding _ zero_lt_one free)
  exact circleWinding_unique he (circleWinding_mul (circleWinding_zpow zero_lt_one N) scaled)

/-- Finite root-count formulation with actual coefficients computed by symbolic
differentiation of the given mixed input. The isolated-zero condition selects
the same admissible polynomial fields as the analytic formulation. -/
def FiniteDiskBound : Prop :=
  ∀ (terms : List (ℝ × ℕ × ℕ)) (bs : List ℂ), bs ≠ [] → (∀ β ∈ bs, ‖β‖ < 1) →
    let ts := mixedTerms bs (lift terms)
    IsolatedZero (value ts) → ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      ceiling ts ≤ bs.length + enclosed (numerator (ceiling ts) ρ ts) 1

private theorem eventual_count (ts : List Term) (hi : IsolatedZero (value ts))
    {k : ℤ} (hk : HasLocalIndex (value ts) k) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (enclosed (numerator (ceiling ts) ρ ts) 1 : ℤ) = ceiling ts+k := by
  obtain ⟨r,hr,h⟩ := hk
  obtain ⟨s,hs,hh⟩ := hi.2
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x),
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with ρ hp hρ hρs
  apply count_at_radius ts le_rfl _ (h ρ hp hρ)
  intro w hw
  have eq : ‖(ρ:ℂ)*w‖ = ρ := by rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  apply hh _ <;> rwa [eq]

theorem analytic_mixed_iff_finite_disk : MixedIndexBound ↔ FiniteDiskBound := by
  rw [analytic_mixed_iff_polynomial]
  constructor
  · intro h t bs hn hb
    dsimp only
    intro hi
    let ts := mixedTerms bs (lift t)
    have eq : value ts = mixed bs (asComplex (polynomialInput t)) := by simp only [ts,mixedTerms_correct,value_lift]
    obtain ⟨k,hk,hbound⟩ := h t bs hn hb (eq ▸ hi)
    apply Eventually.frequently
    filter_upwards [eventual_count ts hi (eq ▸ hk)] with ρ hid
    change ceiling ts ≤ bs.length + enclosed (numerator (ceiling ts) ρ ts) 1
    omega
  · intro h t bs hn hb hi
    let ts := mixedTerms bs (lift t)
    have eq : value ts = mixed bs (asComplex (polynomialInput t)) := by simp only [ts,mixedTerms_correct,value_lift]
    have hi' : IsolatedZero (value ts) := eq ▸ hi
    obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex (polynomialInput_analyticAt t 0) bs hi
    have hh := h t bs hn hb hi'
    obtain ⟨ρ,hρ,hnum⟩ := (hh.and_eventually (eventual_count ts hi' (eq ▸ hk))).exists
    change ceiling ts ≤ bs.length + enclosed (numerator (ceiling ts) ρ ts) 1 at hρ
    exact ⟨k,hk,by omega⟩

end MixedLoewner.CartesianPolynomial
