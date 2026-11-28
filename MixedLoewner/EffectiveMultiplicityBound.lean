import MixedLoewner.EffectiveAngleTrace
import MixedLoewner.SingularPhysicalWinding
import MixedLoewner.AngularInputMultiplicity
import MixedLoewner.IntrinsicMixedBound

/-! # Analytical mixed-index bounds from the real zeros of the effective input

All higher Taylor terms are arbitrary. The singular homogeneous comparison
bounds the true index from below using only real directions of the first
effective input term. Opposite directions are counted separately. -/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open MixedLoewner.Crossings MixedLoewner.SlopeOperator

/-- The contribution of an input zero of order m in an oriented direction. -/
def tangentCredit (d m : ℕ) : ℤ := min (m:ℤ) (2*(d:ℤ)-m)

private theorem lower_credit (n m : ℕ) : tangentCredit (n+1) m ≤ PeriodicDifferentialChain.credit n m := by
  unfold tangentCredit PeriodicDifferentialChain.credit
  push_cast
  omega

private theorem effective_output_data {p : FormalMultilinearSeries ℝ ℂ ℝ} {l : List ℂ} {e : ℕ}
    (he : EffectiveDegree p l (e+l.length)) :
    (∀ j<e, ∀ z : ℂ, outputTaylor p l j (fun _=>z)=0) ∧
    (∃ z : ℂ, outputTaylor p l e (fun _=>z)≠0) := by
  have eq : e+l.length-l.length=e := by omega
  obtain ⟨_,hl,hf⟩ := effectiveDegree_output_order (p:=p) (bs:=l) (M:=e+l.length) he
  change (∃ z : ℂ, outputTaylor p l (e+l.length-l.length) (fun _=>z)≠0) at hf
  rw [eq] at hf
  exact ⟨fun j hj => hl j (eq.symm ▸ hj),hf⟩

/-- The signed tangent credit bounds the actual open-disk root count of
the leading-output angular polynomial. -/
theorem effective_disk_multiplicity_bound {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (e : ℕ) (hm : bs.length≤e)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) :
    let f := angularInput (p (e+(b::bs).length))
    let w := (enclosed (initialAngular (outputTaylor p (b::bs)) e) 1:ℤ)-e
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ f (t+s)=0) ∧
      ∑ t ∈ X, tangentCredit (b::bs).length (scalarData f (t+s)).1 ≤ 2*(w+((b::bs).length:ℤ)) := by
  let l := b::bs
  let q := outputTaylor p l
  let w : ℤ := (enclosed (initialAngular q e) 1:ℤ)-e
  have hf := (effective_output_data (p:=p) (l:=l) (e:=e) he).2
  have uw := effectiveAngleExtension_winding (p:=q) (e:=e) hf
  have fn := effective_input_angle_ne_zero (p:=p) (bs:=l) (M:=e+l.length) he
  have aw := singular_physical_winding b bs hb e hm (p (e+l.length)) fn
    (effectiveAngleExtension q e) (fun t=>effectiveAngleExtension_analytic q e (t:ℂ))
    (effectiveAngleExtension_periodic q e) (effectiveAngleExtension_mixed p l e) w uw
  filter_upwards [aw] with s hs
  obtain ⟨X,mem,bound⟩ := hs
  exact ⟨X,mem,(Finset.sum_le_sum (fun t _ => lower_credit bs.length ((scalarData (angularInput (p (e+l.length))) (t+s)).1))).trans bound⟩

/-- The full field, with any higher homogeneous terms, has at least the
signed winding credit of its effective homogeneous input. -/
theorem analytic_effective_multiplicity_bound {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hm : bs.length≤e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k) :
    let f := angularInput (p (e+(b::bs).length))
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ f (t+s)=0) ∧
      ∑ t ∈ X, tangentCredit (b::bs).length (scalarData f (t+s)).1 ≤ 2*(k+((b::bs).length:ℤ)) := by
  let l := b::bs
  let q := outputTaylor p l
  obtain ⟨hl,hf⟩ := effective_output_data (p:=p) (l:=l) (e:=e) he
  have lb : (enclosed (initialAngular q e) 1:ℤ)-e≤k :=
    (analytic_index_interval (p:=q) (e:=e) (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l) hl hf hi hk).1
  filter_upwards [effective_disk_multiplicity_bound b bs hb e hm he] with s hs
  obtain ⟨X,mem,bound⟩ := hs
  exact ⟨X,mem,bound.trans (mul_le_mul_of_nonneg_left (add_le_add_right lb _) (by norm_num))⟩

/-- For every order d, all tangent multiplicities at most 2d suffice.
Lower effective degrees are already covered without a multiplicity condition. -/
theorem mixed_bound_of_tangent_orders_le_twice {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    {M : ℕ} (he : EffectiveDegree p (b::bs) M) (hi : IsolatedZero (mixed (b::bs) (asComplex u)))
    (cap : ∀ t : ℝ, angularInput (p M) t=0 →
        (scalarData (angularInput (p M)) t).1≤2*(b::bs).length) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ)≤k := by
  by_cases small : M≤2*(b::bs).length
  · exact mixed_bound_of_effective_degree_le_two_order hp he small hi
  obtain ⟨e,rfl⟩ : ∃ e, M=e+(b::bs).length := ⟨M-(b::bs).length,by omega⟩
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt (b::bs) hi
  obtain ⟨s,X,mem,bound⟩ := (analytic_effective_multiplicity_bound hp b bs hb e
    (by simp only [List.length_cons] at small; omega) he hi hk).exists
  have pos : ∀ t ∈ X, 0≤tangentCredit (b::bs).length (scalarData (angularInput (p (e+(b::bs).length))) (t+s)).1 := by
    intro t ht
    have h := cap _ ((mem t).mp ht).2
    unfold tangentCredit
    omega
  have total := Finset.sum_nonneg pos
  exact ⟨k,hk,by omega⟩

/-- Keeping the individual inward-root corrections in the same comparison
gives the signed tangent credit plus twice the measured inward mass. -/
theorem analytic_effective_packet_credit {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hm : bs.length≤e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k)
    (W : AngularPacketWindow (initialAngular (outputTaylor p (b::bs)) e)) :
    let f := angularInput (p (e+(b::bs).length))
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ f (t+s)=0) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∑ t ∈ X, tangentCredit (b::bs).length (scalarData f (t+s)).1) +
        2*(inwardMass (outputTaylor p (b::bs)) e ρ W.rad:ℤ) ≤ 2*(k+((b::bs).length:ℤ)) := by
  let l := b::bs
  let q := outputTaylor p l
  obtain ⟨hl,hf⟩ := effective_output_data (p:=p) (l:=l) (e:=e) he
  have measured := analytic_packet_formula_at (p:=q) (e:=e)
    (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l) hl hf hi hk W
  filter_upwards [effective_disk_multiplicity_bound b bs hb e hm he] with s hs
  obtain ⟨X,mem,bound⟩ := hs
  refine ⟨X,mem,?_⟩
  filter_upwards [measured] with ρ hρ
  have eq : k=(enclosed (initialAngular q e) 1:ℤ)-e+(inwardMass q e ρ W.rad:ℤ) := hρ.1
  change _ ≤ 2*((enclosed (initialAngular q e) 1:ℤ)-e+(l.length:ℤ)) at bound
  change _ + 2*(inwardMass q e ρ W.rad:ℤ) ≤ 2*(k+(l.length:ℤ))
  omega

end MixedLoewner.Analytic
