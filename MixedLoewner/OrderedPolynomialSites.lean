import MixedLoewner.ChartAssembly
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Sort

/-! # Ordering the real sites of a polynomial derivative face

The roots of all derivative levels form one finite, increasing list.
Signs at consecutive sites agree across the open root-free gaps by the
intermediate value theorem. Local multiplicities and signs are computed
from the nonvanishing quotient after dividing by the maximal real linear
factor at the site.
-/
noncomputable section

open Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.PolynomialSites

def posSign (v : ℝ) : Bool := decide (0 < v)

private theorem sign_across {f : ℝ → ℝ} (hc : Continuous f) {x y : ℝ} (hxy : x ≤ y)
    (hn : ∀ w ∈ Icc x y, f w ≠ 0) : posSign (f x) = posSign (f y) := by
  by_cases hx : 0 < f x <;> by_cases hy : 0 < f y
  · simp [posSign,hx,hy]
  · obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hxy hc.continuousOn
      (show 0 ∈ Icc (f y) (f x) from ⟨le_of_not_gt hy,hx.le⟩)
    exact False.elim (hn z hz he)
  · obtain ⟨z,hz,he⟩ := intermediate_value_Icc hxy hc.continuousOn
      (show 0 ∈ Icc (f x) (f y) from ⟨le_of_not_gt hx,hy.le⟩)
    exact False.elim (hn z hz he)
  · simp [posSign,hx,hy]

private theorem eventually_before (xs : List ℝ) {x : ℝ} (h : ∀ b ∈ xs, x < b) :
    ∀ᶠ y in 𝓝 x, ∀ b ∈ xs, y < b := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    filter_upwards [Iio_mem_nhds (h b (by simp)), ih (fun a ha => h a (by simp [ha]))] with y hb ht
    exact fun a ha => (List.mem_cons.mp ha).elim (fun he => he ▸ hb) (ht a)

private theorem atBot_before (xs : List ℝ) : ∀ᶠ y : ℝ in atBot, ∀ b ∈ xs, y < b := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    filter_upwards [eventually_lt_atBot b, ih] with y hb ht
    exact fun a ha => (List.mem_cons.mp ha).elim (fun he => he ▸ hb) (ht a)

/-- A generic ordered row follows from actual one-sided local signs and local
steps, without assuming that any two recorded signs match across a gap. -/
theorem ordered_of_local_signs (c : ChartAssembly.Comparisons) (i : ℕ)
    (site : ℝ → Ray.Site) (left : ℝ → Bool) (xs : List ℝ) (f : ℝ → ℝ)
    (hc : Continuous f) (hsort : xs.Pairwise (· < ·))
    (hroots : ∀ y, f y = 0 → y ∈ xs)
    (hneg : ∀ᶠ y : ℝ in atBot, f y < 0) (hpos : ∀ᶠ y : ℝ in atTop, 0 < f y)
    (hl : ∀ a ∈ xs, ∀ᶠ y in 𝓝[<] a, posSign (f y) = left a)
    (hr : ∀ a ∈ xs, ∀ᶠ y in 𝓝[>] a, posSign (f y) = (site a).rightPositive i)
    (hstep : ∀ a ∈ xs, ChartAssembly.Step c i (site a).charge ((site a).order i)
      ((site a).order (i+1)) (Ray.jump (left a) ((site a).rightPositive i))) :
    ChartAssembly.Ordered c i false (xs.map site) := by
  have build (ys : List ℝ) (sorted : ys.Pairwise (· < ·)) (sub : ∀ b ∈ ys, b ∈ xs)
      (x : ℝ) (hx : f x ≠ 0) (bound : ∀ b ∈ ys, x < b)
      (allRoots : ∀ z, x ≤ z → f z = 0 → z ∈ ys) :
      ChartAssembly.Ordered c i (posSign (f x)) (ys.map site) := by
    induction ys generalizing x with
    | nil =>
      obtain ⟨y,hy,hxy⟩ := (hpos.and (eventually_ge_atTop x)).exists
      change posSign (f x) = true
      rw [sign_across hc hxy (fun z hz he => by simpa using allRoots z hz.1 he)]
      simp [posSign,hy]
    | cons a ys ih =>
      have ha : a ∈ xs := sub a (by simp)
      obtain ⟨hays,hys⟩ := List.pairwise_cons.mp sorted
      have hxa := bound a (by simp)
      have ml : ∀ᶠ y in 𝓝[<] a, x < y :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hxa)
      obtain ⟨y,hyl,hxy,hya⟩ := ((hl a ha).and
        (ml.and (self_mem_nhdsWithin : Iio a ∈ 𝓝[<] a))).exists
      have heq : posSign (f x) = left a := (sign_across hc hxy.le (by
        intro z hz hz0
        rcases List.mem_cons.mp (allRoots z hz.1 hz0) with rfl | hmem
        · exact (not_lt_of_ge hz.2) hya
        · exact (not_lt_of_ge hz.2) (hya.trans (hays z hmem)))).trans hyl
      rw [heq]
      refine ⟨hstep a ha,?_⟩
      have mr : ∀ᶠ y in 𝓝[>] a, ∀ b ∈ ys, y < b :=
        (eventually_before ys hays).filter_mono nhdsWithin_le_nhds
      obtain ⟨w,hw,haw,hwb⟩ := ((hr a ha).and
        ((show ∀ᶠ y in 𝓝[>] a, a < y from self_mem_nhdsWithin).and mr)).exists
      have gapRoots : ∀ z, w ≤ z → f z = 0 → z ∈ ys := by
        intro z hz hz0
        have haz : a < z := haw.trans_le hz
        exact (List.mem_cons.mp (allRoots z (hxa.trans haz).le hz0)).resolve_left haz.ne'
      have hwn : f w ≠ 0 := fun he => lt_irrefl w (hwb w (gapRoots w le_rfl he))
      rw [← hw]
      exact ih hys (fun b hb => sub b (List.mem_cons_of_mem _ hb)) w hwn hwb gapRoots
  obtain ⟨x,hx,hxs⟩ := (hneg.and (atBot_before xs)).exists
  simpa [posSign,not_lt_of_gt hx] using
    build xs hsort (fun _ h => h) x hx.ne hxs (fun y _ => hroots y)


/-- The nonvanishing polynomial left after removing all factors X-a. -/
def reduced (p : ℝ[X]) (a : ℝ) : ℝ[X] := p /ₘ (X - C a)^p.rootMultiplicity a

def unitValue (p : ℝ[X]) (a : ℝ) : ℝ := (reduced p a).eval a

theorem unitValue_ne {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) : unitValue p a ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero a hp

theorem eval_from_unit (p : ℝ[X]) (a y : ℝ) :
    p.eval y = (y-a)^p.rootMultiplicity a * (reduced p a).eval y := by
  simpa only [reduced, eval_mul, eval_pow, eval_sub, eval_X, eval_C] using
    congrArg (Polynomial.eval y) (p.pow_mul_divByMonic_rootMultiplicity_eq a).symm

def rightPositive (p q : ℝ[X]) (a : ℝ) := posSign (unitValue p a * unitValue q a)

def leftPositive (p q : ℝ[X]) (a : ℝ) : Bool :=
  if (p.rootMultiplicity a + q.rootMultiplicity a)%2 = 1 then
    !rightPositive p q a else rightPositive p q a

private theorem unitSign_near {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (a : ℝ) :
    ∀ᶠ y in 𝓝 a, posSign ((reduced p a).eval y * (reduced q a).eval y) = rightPositive p q a ∧
      (reduced p a).eval y * (reduced q a).eval y ≠ 0 := by
  let f (y : ℝ) := (reduced p a).eval y * (reduced q a).eval y
  have hc : Continuous f := (reduced p a).continuous.mul (reduced q a).continuous
  have hn : f a ≠ 0 := mul_ne_zero (unitValue_ne hp a) (unitValue_ne hq a)
  rcases lt_or_gt_of_ne hn with hh | hh
  · have he : ∀ᶠ y in 𝓝 a, f y < 0 := hc.continuousAt.eventually_lt_const hh
    filter_upwards [he] with y hy
    change posSign (f y) = posSign (f a) ∧ f y ≠ 0
    exact ⟨by simp [posSign,not_lt_of_gt hy,not_lt_of_gt hh],hy.ne⟩
  · have he : ∀ᶠ y in 𝓝 a, 0 < f y := hc.continuousAt.eventually_const_lt hh
    filter_upwards [he] with y hy
    change posSign (f y) = posSign (f a) ∧ f y ≠ 0
    exact ⟨by simp [posSign,hy,hh],hy.ne'⟩

private theorem prod_eval (p q : ℝ[X]) (a y : ℝ) :
    p.eval y * q.eval y = (y-a)^(p.rootMultiplicity a + q.rootMultiplicity a) *
        ((reduced p a).eval y * (reduced q a).eval y) := by
  rw [eval_from_unit p a, eval_from_unit q a, pow_add]
  ring

theorem rightPositive_near {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (a : ℝ) :
    ∀ᶠ y in 𝓝[>] a, posSign (p.eval y * q.eval y) = rightPositive p q a := by
  filter_upwards [(unitSign_near hp hq a).filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ y in 𝓝[>] a, a<y from self_mem_nhdsWithin)] with y hu hya
  rw [prod_eval p q a, ← hu.1]
  simp only [posSign, mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr hya) _)]

theorem leftPositive_near {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (a : ℝ) :
    ∀ᶠ y in 𝓝[<] a, posSign (p.eval y * q.eval y) = leftPositive p q a := by
  filter_upwards [(unitSign_near hp hq a).filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ y in 𝓝[<] a, y<a from self_mem_nhdsWithin)] with y hu hya
  rw [prod_eval p q a]
  unfold leftPositive
  rw [← hu.1]
  split_ifs with odd
  · have hneg := (Nat.odd_iff.mpr odd).pow_neg (sub_neg.mpr hya)
    rcases lt_or_gt_of_ne hu.2 with h | h
    · simp [posSign,mul_pos_of_neg_of_neg hneg h,not_lt_of_gt h]
    · simp [posSign,h,not_lt_of_gt (mul_neg_of_neg_of_pos hneg h)]
  · have hev : Even (p.rootMultiplicity a+q.rootMultiplicity a) := Nat.even_iff.mpr (by omega)
    simp only [posSign, mul_pos_iff_of_pos_left (hev.pow_pos (sub_ne_zero.mpr hya.ne))]

theorem derivative_order_and_unit {q : ℝ[X]} {a : ℝ} (hr : 0 < q.rootMultiplicity a) :
    q.rootMultiplicity a = q.derivative.rootMultiplicity a + 1 ∧
    unitValue q.derivative a = ((q.rootMultiplicity a : ℕ) : ℝ) * unitValue q a := by
  have h := derivative_rootMultiplicity_of_root (rootMultiplicity_pos'.mp hr).2
  let m := q.derivative.rootMultiplicity a
  have horder : q.rootMultiplicity a = m+1 := by dsimp [m]; omega
  refine ⟨horder,?_⟩
  have he := Polynomial.eval_iterate_derivative_rootMultiplicity (p := q) (t := a)
  change ((derivative^[q.rootMultiplicity a]) q).eval a =
    (q.rootMultiplicity a).factorial • unitValue q a at he
  have hd := Polynomial.eval_iterate_derivative_rootMultiplicity (p := q.derivative) (t := a)
  change ((derivative^[m]) q.derivative).eval a = m.factorial • unitValue q.derivative a at hd
  rw [horder, Function.iterate_succ_apply,hd, Nat.factorial_succ] at he
  simp only [nsmul_eq_mul, Nat.cast_mul] at he
  rw [horder]
  apply mul_left_cancel₀ (a := (m.factorial:ℝ)) (by positivity)
  linear_combination he

theorem primitive_signs {q : ℝ[X]} {a : ℝ} (hr : 0 < q.rootMultiplicity a) :
    leftPositive q.derivative q a = false ∧ rightPositive q.derivative q a = true := by
  obtain ⟨ho,hu⟩ := derivative_order_and_unit hr
  have hn := unitValue_ne (rootMultiplicity_pos'.mp hr).1 a
  have hpos : 0 < unitValue q.derivative a * unitValue q a := by
    rw [hu,mul_assoc]
    exact mul_pos (by exact_mod_cast hr) (mul_self_pos.mpr hn)
  have hright : rightPositive q.derivative q a = true := by simp [rightPositive,posSign,hpos]
  have hpar : (q.derivative.rootMultiplicity a + q.rootMultiplicity a)%2 = 1 := by omega
  exact ⟨by simp [leftPositive,hpar,hright],hright⟩


theorem derivative_degree_lc {q : ℝ[X]} (hq : 0 < q.natDegree) :
    q.derivative.natDegree = q.natDegree - 1 ∧
    q.derivative.leadingCoeff = q.leadingCoeff * (q.natDegree : ℝ) := by
  have h1 : q.natDegree - 1 + 1 = q.natDegree := by omega
  have hc : (q.derivative).coeff (q.natDegree-1) = q.leadingCoeff * (q.natDegree : ℝ) := by
    rw [coeff_derivative, ← Nat.cast_add_one, h1, coeff_natDegree]
  have hn : q.leadingCoeff * (q.natDegree : ℝ) ≠ 0 := mul_ne_zero
    (leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hq)) (by positivity)
  have hd := le_antisymm (natDegree_derivative_le q) (le_natDegree_of_ne_zero (hc ▸ hn))
  exact ⟨hd,by rwa [← hd,coeff_natDegree] at hc⟩

/-- For q nonconstant, q'q has odd degree and positive leading coefficient,
so its signs at the two ends are negative and positive respectively. -/
theorem derivative_product_exterior {q : ℝ[X]} (hq : 0 < q.natDegree) :
    (∀ᶠ y : ℝ in atBot, q.derivative.eval y * q.eval y < 0) ∧
    (∀ᶠ y : ℝ in atTop, 0 < q.derivative.eval y * q.eval y) := by
  let p := q.derivative * q
  obtain ⟨hdeg,hlc⟩ := derivative_degree_lc hq
  have hn : q ≠ 0 := fun h => by simp [h] at hq
  have hlead : 0 < p.leadingCoeff := by
    dsimp only [p]
    rw [leadingCoeff_mul,hlc]
    calc
      0 < q.leadingCoeff * q.leadingCoeff * (q.natDegree:ℝ) :=
        mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hn)) (by positivity)
      _ = _ := by ring
  have hdne : q.derivative ≠ 0 := by
    intro h
    simp [p,h] at hlead
  have hdegree : p.natDegree = q.natDegree-1+q.natDegree := by
    dsimp only [p]
    rw [natDegree_mul hdne hn,hdeg]
  have hpos : 0 < p.natDegree := by omega
  have hodd : Odd p.natDegree := Nat.odd_iff.mpr (by omega)
  have plus := p.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp hpos) hlead.le
  have minus : Tendsto (fun y : ℝ => (p.comp (-X)).eval y) atTop atBot := by
    apply (p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos
    · apply natDegree_pos_iff_degree_pos.mp
      simpa [natDegree_comp] using hpos
    · rw [leadingCoeff_comp (by simp : (-X:ℝ[X]).natDegree ≠ 0)]
      simpa [hodd.neg_one_pow] using hlead.le
  have hminus := (minus.comp (tendsto_neg_atBot_atTop (G := ℝ))).eventually (eventually_lt_atBot 0)
  exact ⟨by simpa [p,Function.comp_def,eval_comp] using hminus,
    by simpa [p] using plus.eventually (eventually_gt_atTop 0)⟩

end MixedLoewner.PolynomialSites
