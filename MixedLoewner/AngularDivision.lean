import MixedLoewner.AngularRowChange
import MixedLoewner.AngularRemainder
import MixedLoewner.AngularPivot

/-! Recursion of all principal differential subresultants under monic division. -/
noncomputable section
open Matrix Filter
open scoped Topology
namespace MixedLoewner.AngularSubresultant

private def slot (p : Row) (r c : ℕ) (t : ℝ) :=
  if r ≤ c then p (c-r) t else 0

private def line (k : ℕ) (p : Row) (t : ℝ) (r c : ℕ) :=
  slot (prolongN (k-1-r) p) r c t

private theorem line_det (k : ℕ) (p q : Row) (t : ℝ) :
    delta k p q t = (collate k (line k p t) (line k q t)).det := by
  rw [collate_det,delta]; congr 1; ext i j; cases i <;> rfl

private theorem slot_delay (p : Row) (r c : ℕ) (t : ℝ) :
    slot (delay p) r c t = slot p (r+1) c t := by
  unfold slot
  by_cases h : r+1 ≤ c
  · rw [if_pos (by omega),if_pos h,show c-r=(c-(r+1))+1 by omega,delay_succ]
  · rw [if_neg h]
    split_ifs with h'
    · rw [show c-r=0 by omega,delay_zero]; rfl
    · rfl

private theorem slot_succ (p : Row) (r c : ℕ) (t : ℝ) :
    slot p (r+1) (c+1) t = slot p r c t := by simp [slot]

private theorem prolong_head (n : ℕ) (p : Row) :
    prolongN n p 0 = p 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prolongN_succ]; exact ih

theorem regular_delay {p : Row} {t : ℝ} (h : RegularAt p t) : RegularAt (delay p) t := by
  intro i
  cases i with
  | zero => exact analyticAt_const
  | succ i => exact h i

theorem regular_prolong {p : Row} {t : ℝ} (h : RegularAt p t) : RegularAt (prolong p) t := by
  intro i
  cases i with
  | zero => exact h 0
  | succ i => exact (h (i+1)).fun_add (h i).deriv

/-- Division by D first, with the order-two raw remainder. -/
theorem delta_prolong_division (k : ℕ) (q s : Row) (t : ℝ) (h0 : q 0 t=1)
    (hq : RegularAt q t) (hs : RegularAt s t) :
    delta (k+1) (prolong q + delay (delay s)) (delay q) t = delta k q (delay s) t := by
  let A := line (k+1) (prolong q + delay (delay s)) t
  let B := line (k+1) (delay q) t
  let S (r c : ℕ) := line (k+1) (delay (delay s)) t (r+1) c
  have hB (r c : ℕ) : B r c = slot (prolongN (k-r) q) (r+1) c t := by
    simp [B,line,prolongN_delay,slot_delay]
  have hS (r c : ℕ) : S r c = slot (prolongN (k-(r+1)) s) (r+1+1+1) c t := by
    simp [S,line,prolongN_delay,slot_delay]
  have hb' (r c : ℕ) : B (r+1) (c+2) = line k q t r c := by
    rw [hB,slot_succ,slot_succ,line,show k-(r+1)=k-1-r by omega]
  have hs' (r c : ℕ) : S r (c+2) = line k (delay s) t r c := by
    rw [hS,slot_succ,slot_succ,line,prolongN_delay,slot_delay,show k-(r+1)=k-1-r by omega]
  rw [line_det,line_det]
  change (collate (k+1) A B).det = _
  rw [pivot k A B S]
  · simp only [hb',hs']
  · intro i hi c
    have ht := prolongN_add (regular_prolong hq) (regular_delay (regular_delay hs))
      (k-(i+1)) (c-(i+1))
    change slot (prolongN (k+1-1-(i+1)) _) (i+1) c t =
      slot (prolongN (k+1-1-(i+1)) _) (i+1) c t + B i c
    rw [hB]
    simp only [Nat.add_sub_cancel,slot]
    split_ifs with hh
    · rw [ht.self_of_nhds]
      change _ + _ = _ + _
      rw [show k-i=(k-(i+1))+1 by omega,
        show prolongN (k-(i+1)+1) q = prolongN (k-(i+1)) (prolong q) from
          Function.iterate_succ_apply prolong _ q]
      apply add_comm
    · simp
  · change slot _ 0 0 t = _
    simp [slot,prolong_head,prolong,h0]
  · intro i hi; rw [hB]; simp [slot]
  · rw [hB]; simp [slot,prolong_head,h0]
  · intro i _; rw [hB]; simp [slot]
  · intro i _; rw [hS]; simp [slot]
  · intro i _; rw [hS]; simp [slot]

theorem regular_quotient {p q : Row} {t : ℝ} (hp : RegularAt p t) (hq : RegularAt q t) :
    AnalyticAt ℝ (quotient p q) t := (hp 1).fun_sub (regular_prolong hq 1)

theorem regular_raw {p q : Row} {t : ℝ} (hp : RegularAt p t) (hq : RegularAt q t) :
    RegularAt (raw p q) t := fun j =>
  ((hp (j+2)).fun_sub (regular_prolong hq (j+2))).fun_sub ((regular_quotient hp hq).fun_mul (hq (j+1)))

theorem delay_scale (a : ℝ → ℝ) (p : Row) : delay (scale a p) = scale a (delay p) := by
  funext j t
  cases j with
  | zero => simp [delay,scale]
  | succ j => rfl

/-- Euclidean reduction before normalization. This detects a missing order
from the determinants even when the raw leading coefficient vanishes. -/
theorem delta_raw (k : ℕ) (p q : Row) (t : ℝ) (hp0 : p 0 = 1) (hq0 : q 0 = 1)
    (hp : RegularAt p t) (hq : RegularAt q t) :
    delta (k+1) p (delay q) t = delta k q (delay (raw p q)) t := by
  let s := raw p q
  let a := quotient p q
  let u := prolong q + delay (delay s)
  have hu : RegularAt u t := fun j =>
    (regular_prolong hq j).fun_add (regular_delay (regular_delay (regular_raw hp hq)) j)
  have he : p = u + scale a (delay q) := by
    calc
      _ = _ := division p q hp0 hq0
      _ = _ := by rw [delay_scale,add_right_comm]
  calc
    delta (k+1) p (delay q) t = delta (k+1) (u+scale a (delay q)) (delay q) t :=
      congrArg (fun v => delta (k+1) v (delay q) t) he
    _ = delta (k+1) u (delay q) t := by
      simpa [scale,Pi.add_def] using delta_change (k+1) 1 a 0 1 u (delay q) t
        analyticAt_const (regular_quotient hp hq) analyticAt_const analyticAt_const hu (regular_delay hq)
    _ = delta k q (delay s) t := delta_prolong_division k q s t (by rw [hq0]; rfl) hq (regular_raw hp hq)

private theorem prolong_congr {p q : Row} {t : ℝ} (h : ∀ j, p j =ᶠ[𝓝 t] q j) (n j : ℕ) :
    prolongN n p j =ᶠ[𝓝 t] prolongN n q j := by
  induction n generalizing j with
  | zero => exact h j
  | succ n ih =>
    rw [prolongN_succ,prolongN_succ]
    cases j with
    | zero => exact ih 0
    | succ j => exact (ih (j+1)).add (ih j).deriv

theorem delta_congr {p q a b : Row} {t : ℝ}
    (hp : ∀ j, p j =ᶠ[𝓝 t] a j) (hq : ∀ j, q j =ᶠ[𝓝 t] b j) (k : ℕ) :
    delta k p q t = delta k a b t := by
  unfold delta
  congr 1
  ext i j
  cases i with
  | inl r => change (if _ then _ else _) = (if _ then _ else _)
             split_ifs <;> first | rfl | exact (prolong_congr hp _ _).self_of_nhds
  | inr r => change (if _ then _ else _) = (if _ then _ else _)
             split_ifs <;> first | rfl | exact (prolong_congr hq _ _).self_of_nhds

/-- A globally monic representative of the normalized germ. -/
def normalize (s : Row) : Row
  | 0 => 1
  | j+1 => fun x => s (j+1) x / s 0 x

theorem regular_normalize {s : Row} {t : ℝ} (hs : RegularAt s t) (hz : s 0 t ≠ 0) :
    RegularAt (normalize s) t := by
  intro n
  cases n with
  | zero => exact analyticAt_const
  | succ n => exact (hs (n+1)).div (hs 0) hz

theorem scale_normalize {s : Row} {t : ℝ} (hs : RegularAt s t) (hz : s 0 t ≠ 0) (j : ℕ) :
    s j =ᶠ[𝓝 t] scale (s 0) (normalize s) j := by
  filter_upwards [(hs 0).continuousAt.eventually_ne hz] with x hx
  cases j with
  | zero => simp [normalize,scale]
  | succ j => change _ = _ * (_ / _); field_simp

/-- Signed principal-subresultant recursion for arbitrary differential order. -/
theorem delta_recursion (k : ℕ) (p q : Row) (t : ℝ) (hp0 : p 0 = 1) (hq0 : q 0 = 1)
    (hp : RegularAt p t) (hq : RegularAt q t) (hz : raw p q 0 t ≠ 0) :
    delta (k+1) p (delay q) t =
      (raw p q 0 t)^k * delta k q (delay (normalize (raw p q))) t := by
  rw [delta_raw k p q t hp0 hq0 hp hq]
  let s := raw p q
  have hreg := regular_raw hp hq
  have he (j : ℕ) : delay s j =ᶠ[𝓝 t] scale (s 0) (delay (normalize s)) j := by
    rw [← delay_scale]; cases j with
    | zero => rfl
    | succ j => exact scale_normalize hreg hz j
  calc
    _ = _ := delta_congr (fun _ => Filter.EventuallyEq.rfl) he k
    _ = _ := by
      simpa [scale,Pi.add_def] using delta_change k 1 0 0 (s 0) q (delay (normalize s)) t
        analyticAt_const analyticAt_const analyticAt_const (hreg 0) hq
        (regular_delay (regular_normalize hreg hz))

end MixedLoewner.AngularSubresultant
