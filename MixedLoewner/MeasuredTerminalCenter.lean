import MixedLoewner.MeasuredChart
import MixedLoewner.TerminalCompanionFace

/-! # Exact translated arc between two finite measured Puiseux centers -/
open Complex Filter Set Polynomial MixedLoewner.Characteristic MixedLoewner.RamifiedTrace
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.PuiseuxSheets
noncomputable section

def centerTail (b : ℕ → ℝ) (l q : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q-l), t^j*b (l+j)

theorem centerTail_analytic (b : ℕ → ℝ) (l q : ℕ) : AnalyticAt ℝ (centerTail b l q) 0 := by
  apply Finset.analyticAt_sum
  exact fun i _ => (analyticAt_id.pow i).mul analyticAt_const

theorem centerTail_zero (b : ℕ → ℝ) {l q : ℕ} (h : l<q) : centerTail b l q 0=b l := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt h).ne'
  simp [centerTail,hm,Finset.sum_range_succ',zero_pow]

theorem realCenter_split_prefix (b : ℕ → ℝ) {l q : ℕ} (h : l≤q) (t : ℝ) :
    realCenter b q t = realCenter b l t+t^l*centerTail b l q t := by
  unfold realCenter centerTail
  conv_lhs => rw [← Nat.add_sub_of_le h,Finset.sum_range_add]
  rw [Finset.mul_sum]
  simp only [pow_add,mul_assoc]

theorem realCenter_tangent_factor (b : ℕ → ℝ) {e p : ℕ} (h : e<p) (hz : ∀ i≤e, b i=0) :
    realCenter b p = centerHeight (centerTail b (e+1) p) e := by
  funext t
  rw [realCenter_split_prefix b (show e+1≤p from h)]
  have z : realCenter b (e+1) t=0 := Finset.sum_eq_zero (fun i hi => by
    rw [hz i (by have hlt := Finset.mem_range.mp hi; omega),mul_zero])
  simp only [z,zero_add,centerHeight]

/-- A deeper measured center sharing the parent prefix is exactly the shifted
analytic arc used in the terminal rank theorem, with the prescribed angular
point as constant coefficient. -/
theorem measured_center_translation {b b' : ℕ → ℝ} {e p q : ℕ} (hep : e<p) (hpq : p<q)
    (tangent : ∀ i≤e, b i=0) («prefix» : ∀ j<p, b' j=b j) :
    realCenter b' q = centerHeight (shiftedHeight (centerTail b (e+1) p) (centerTail b' p q) (p-e)) e := by
  have old : realCenter b' p=realCenter b p := by
    funext t
    apply Finset.sum_congr rfl
    intro i hi
    rw [«prefix» i (Finset.mem_range.mp hi)]
  funext t
  rw [realCenter_split_prefix b' hpq.le,old,realCenter_tangent_factor b hep tangent]
  simp only [centerHeight,shiftedHeight,mul_add,← mul_assoc,← pow_add]
  rw [show e+1+(p-e-1)=p by omega]

end
end MixedLoewner.PuiseuxSheets
