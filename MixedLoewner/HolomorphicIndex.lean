import MixedLoewner.Perturbation
import MixedLoewner.CircleModes
import Mathlib.Analysis.Analytic.Order

/-!
# Local winding of a holomorphic field and its constant real-linear twists

At an isolated zero the analytic order is finite and positive. Mathlib's
local factorization expresses the germ as z^n times an analytic unit. Its
difference from the leading monomial is smaller in norm than that monomial
on a punctured disk. Thus its actual winding is exactly its vanishing order.
The same is true of C*(h + a*conjugate h) when C ≠ 0 and ‖a‖ < 1.
-/

noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace MixedLoewner.Analytic

theorem holomorphic_order_ne_top {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hi : IsolatedZero h) : hh.order ≠ ⊤ := by
  rintro ht
  obtain ⟨_, R, hR, hn⟩ := hi
  obtain ⟨δ, hδ, hzero⟩ := Metric.eventually_nhds_iff.mp (hh.order_eq_top_iff.mp ht)
  let x := min R δ / 2
  have hx : 0 < x := half_pos (lt_min hR hδ)
  have hxmin : x < min R δ := half_lt_self (lt_min hR hδ)
  have hnx : ‖(x : ℂ)‖ = x := by simp [Real.norm_eq_abs, abs_of_pos hx]
  apply hn (x : ℂ) (by rw [hnx]; exact hx) (by rw [hnx]; exact hxmin.trans_le (min_le_left _ _))
  apply hzero
  rw [dist_zero_right, hnx]
  exact hxmin.trans_le (min_le_right R δ)

theorem holomorphic_order_pos {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hi : IsolatedZero h) : 0 < hh.order.toNat := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hn := ENat.coe_toNat (holomorphic_order_ne_top hh hi)
  rw [hz, Nat.cast_zero] at hn
  exact (hh.order_eq_zero_iff.mp hn.symm) hi.1

theorem holomorphic_hasLocalIndex {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hi : IsolatedZero h) : HasLocalIndex h (hh.order.toNat : ℤ) := by
  let n := hh.order.toNat
  obtain ⟨v, hv, hv0, hvfac⟩ := hh.order_ne_top_iff.mp (holomorphic_order_ne_top hh hi)
  have hbase : HasLocalIndex (fun z : ℂ => v 0 * z^n) (n : ℤ) := by
    have hm : (fun z : ℂ => v 0 * z^n) = twoMode (v 0) 0 n := by
      funext z; simp [twoMode]
    rw [hm]
    exact twoMode_hasLocalIndex (v 0) 0 hv0 (by simp) n
  have hnorm := (Metric.tendsto_nhds.mp hv.continuousAt.tendsto)
    ‖v 0‖ (norm_pos_iff.mpr hv0)
  obtain ⟨R, hR, hall⟩ := Metric.eventually_nhds_iff.mp
    (hh.eventually_continuousAt.and (hvfac.and hnorm))
  apply (hasLocalIndex_iff_of_close (f := fun z : ℂ => v 0 * z^n) (g := h) ?_).mp hbase
  refine ⟨R, hR, ?_⟩
  intro z hz hzR
  obtain ⟨hcont, heq, hunit⟩ := hall (y := z) (by simpa using hzR)
  refine ⟨by fun_prop, hcont, ?_⟩
  have hfz : h z = z^n * v z := by simpa [n] using heq
  have hsmall : ‖v z - v 0‖ < ‖v 0‖ := by simpa [dist_eq_norm] using hunit
  calc
    ‖h z - v 0 * z^n‖ = ‖(v z - v 0) * z^n‖ := by rw [hfz]; ring_nf
    _ = ‖v z - v 0‖ * ‖z‖^n := by rw [norm_mul, norm_pow]
    _ < ‖v 0‖ * ‖z‖^n := mul_lt_mul_of_pos_right hsmall (pow_pos hz n)
    _ = ‖v 0 * z^n‖ := by rw [norm_mul, norm_pow]

/-- Invariance under multiplying by a fixed nonzero complex number. -/
theorem circleWinding_const_mul {h : ℂ → ℂ} {r : ℝ} {k : ℤ} {C : ℂ} (hC : C ≠ 0)
    (hk : circleWinding h r k) : circleWinding (fun z => C * h z) r k := by
  obtain ⟨A, hc, heq, hend⟩ := hk
  refine ⟨fun t => C.arg + A t, continuousOn_const.add hc, ?_, ?_⟩
  · intro t ht
    obtain ⟨hn, hp⟩ := heq t ht
    refine ⟨mul_ne_zero hC hn, ?_⟩
    change C * h (circleMap 0 r t) = _
    calc
      _ = ((‖C‖ : ℂ) * exp ((C.arg : ℂ)*I)) *
          ((‖h (circleMap 0 r t)‖ : ℂ) * exp ((A t : ℂ)*I)) :=
        congrArg₂ (· * ·) (Complex.norm_mul_exp_arg_mul_I C).symm hp
      _ = _ := by
        simp only [norm_mul, ofReal_mul, ofReal_add, add_mul, Complex.exp_add]
        ring
  · change C.arg + A (2 * Real.pi) - (C.arg + A 0) = _
    linarith

theorem hasLocalIndex_const_mul {h : ℂ → ℂ} {k : ℤ} {C : ℂ} (hC : C ≠ 0)
    (hk : HasLocalIndex h k) : HasLocalIndex (fun z => C * h z) k := by
  obtain ⟨R, hR, hs⟩ := hk
  exact ⟨R, hR, fun r hr hsR => circleWinding_const_mul hC (hs r hr hsR)⟩

theorem twist_scaled_eq_zero_iff {a C w : ℂ} (ha : ‖a‖ < 1) (hC : C ≠ 0) :
    C * (w + a * conj w) = 0 ↔ w = 0 := by
  constructor
  · intro he
    by_contra hne
    have hsum := (mul_eq_zero.mp he).resolve_left hC
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left hsum)
    simp only [norm_neg, norm_mul, norm_conj] at hn
    have hh := mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hne)
    rw [one_mul] at hh
    exact hh.ne hn.symm
  · rintro rfl
    simp

theorem isolatedZero_of_twist_scaled {h : ℂ → ℂ} {a C : ℂ}
    (ha : ‖a‖ < 1) (hC : C ≠ 0) :
    IsolatedZero (fun z => C * (h z + a * conj (h z))) ↔ IsolatedZero h := by
  constructor <;> rintro ⟨hn, R, hR, hnear⟩
  · exact ⟨(twist_scaled_eq_zero_iff ha hC).mp hn, R, hR,
        fun z hz hzR hh => hnear z hz hzR ((twist_scaled_eq_zero_iff ha hC).mpr hh)⟩
  · exact ⟨(twist_scaled_eq_zero_iff ha hC).mpr hn, R, hR,
        fun z hz hzR hh => hnear z hz hzR ((twist_scaled_eq_zero_iff ha hC).mp hh)⟩

theorem holomorphic_twist_hasLocalIndex {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hi : IsolatedZero h) {a : ℂ} (ha : ‖a‖ < 1) :
    HasLocalIndex (fun z => h z + a * conj (h z)) (hh.order.toNat : ℤ) := by
  apply (hasLocalIndex_iff_of_close (f := h) ?_).mp (holomorphic_hasLocalIndex hh hi)
  obtain ⟨R, hR, hc⟩ := Metric.eventually_nhds_iff.mp hh.eventually_continuousAt
  obtain ⟨_, δ, hδ, hn⟩ := hi
  refine ⟨min R δ, lt_min hR hδ, ?_⟩
  intro z hz hzR
  obtain ⟨hr, hd⟩ := lt_min_iff.mp hzR
  have hcc := hc (y := z) (by simpa using hr)
  refine ⟨hcc, hcc.add (continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp hcc)), ?_⟩
  change ‖h z + a * conj (h z) - h z‖ < ‖h z‖
  simpa only [add_sub_cancel_left, norm_mul, norm_conj, one_mul] using
    mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr (hn z hz hd))

theorem holomorphic_twist_scaled_hasLocalIndex {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hi : IsolatedZero h) {a C : ℂ} (ha : ‖a‖ < 1) (hC : C ≠ 0) :
    HasLocalIndex (fun z => C * (h z + a * conj (h z))) (hh.order.toNat : ℤ) :=
  hasLocalIndex_const_mul hC (holomorphic_twist_hasLocalIndex hh hi ha)

end MixedLoewner.Analytic
