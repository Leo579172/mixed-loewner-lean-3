import MixedLoewner.RealGermFace

/-! # Uniqueness of the first polynomial of a real characteristic chart

Input differentiation and independent preparation of the projected output
must give the same weight and polynomial, as soon as their leading
polynomials are nonzero.
-/
noncomputable section
open Filter Polynomial Set
open scoped Topology
namespace MixedLoewner.Characteristic

def PolynomialProfile (B : ℝ → ℝ) (e s : ℕ) (F : ℂ → ℝ) (k : ℕ) (q : ℝ[X]) : Prop :=
  ∀ v : ℝ, ∃ G : ℝ × ℝ → ℝ, ContinuousAt G (0,v) ∧ Carries B e s k v F G ∧ G (0,v) = q.eval v

private theorem transverse_point (v : ℝ) : Tendsto (fun t : ℝ => (t,v)) (𝓝[>] 0) (𝓝 (0,v)) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds

private theorem order_ge_of_boundary_ne {B : ℝ → ℝ} {e s a b : ℕ} {F : ℂ → ℝ} {q h : ℝ[X]}
    (ha : PolynomialProfile B e s F a q) (hb : PolynomialProfile B e s F b h) (hq : q ≠ 0) :
    b ≤ a := by
  by_contra! lt
  apply hq
  apply Polynomial.funext
  intro v
  obtain ⟨G,hG,hcarry,hG0⟩ := ha v
  obtain ⟨H,hH,hcarry',_⟩ := hb v
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have he : (fun t : ℝ => G (t,v)) =ᶠ[𝓝[>] 0] (fun t => t^(b-a)*H (t,v)) := by
    filter_upwards [(transverse_point v).eventually hcarry,(transverse_point v).eventually hcarry',hpos]
      with t ht ht' htpos
    apply mul_left_cancel₀ (pow_ne_zero a htpos.ne')
    calc
      t^a * G (t,v) = _ := (ht htpos).symm.trans (ht' htpos)
      _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le lt.le]
  have ht : Tendsto (fun t : ℝ => t^(b-a)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t^(b-a)) 0 := by fun_prop
    simpa [zero_pow (Nat.sub_ne_zero_of_lt lt)] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hv := tendsto_nhds_unique_of_eventuallyEq (hG.tendsto.comp (transverse_point v))
    (ht.mul (hH.tendsto.comp (transverse_point v))) he
  simpa [← hG0] using hv

theorem polynomialProfile_unique {B : ℝ → ℝ} {e s a b : ℕ} {F : ℂ → ℝ} {q h : ℝ[X]}
    (ha : PolynomialProfile B e s F a q) (hb : PolynomialProfile B e s F b h) (hq : q ≠ 0) (hh : h ≠ 0) :
    a = b ∧ q = h := by
  have hab := le_antisymm (order_ge_of_boundary_ne hb ha hh) (order_ge_of_boundary_ne ha hb hq)
  subst b
  refine ⟨rfl,Polynomial.funext fun v => ?_⟩
  obtain ⟨G,hG,hcarry,hG0⟩ := ha v
  obtain ⟨H,hH,hcarry',hH0⟩ := hb v
  rw [← hG0,← hH0]
  apply tendsto_nhds_unique_of_eventuallyEq (hG.tendsto.comp (transverse_point v)) (hH.tendsto.comp (transverse_point v))
  filter_upwards [(transverse_point v).eventually hcarry,(transverse_point v).eventually hcarry',self_mem_nhdsWithin]
    with t ht ht' hpos
  exact mul_left_cancel₀ (pow_ne_zero a (ne_of_gt (show 0<t from hpos))) ((ht hpos).symm.trans (ht' hpos))

end MixedLoewner.Characteristic
