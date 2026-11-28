import MixedLoewner.ProjectiveTangentBound

/-! # Allocating the inward mass to individual real tangent lines

The two directions of a projective tangent define distinct points of the
output unit circle. Their contributions can be added for all lines at once,
including families with several negative tangent credits. -/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator

/-- The mass in the disk at this direction if it is a boundary root
of the leading output. A direction outside the index sum contributes zero. -/
def rayInwardMass (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (ρ δ : ℝ) (u : ℂ) : ℕ :=
  if u ∈ boundaryRoots (initialAngular p e) then inwardAnalyticCount (analyticAngular p e ρ) u δ else 0

def pairedInwardMass (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (ρ δ c : ℝ) : ℕ :=
  rayInwardMass p e ρ δ (angle c)+rayInwardMass p e ρ δ (angle (c+π))

/-- On a half-open projective period, the opposite pairs are disjoint. -/
theorem sum_pairedInwardMass_le (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (ρ δ s : ℝ)
    (Y : Finset ℝ) (hy : ∀ t∈Y, t∈Ioo 0 π) :
    ∑ t ∈ Y, pairedInwardMass p e ρ δ (t+s) ≤ inwardMass p e ρ δ := by
  classical
  let u (t : ℝ) := angle (t+s)
  let v (t : ℝ) := angle (t+s+π)
  let Z := (Y.image u)∪(Y.image v)
  let B := boundaryRoots (initialAngular p e)
  let N := rayInwardMass p e ρ δ
  have inject : InjOn (fun t : ℝ=>angle (t+s)) (Ioo 0 (2*π)) := by
    intro a ha b hb eq
    have einj := injOn_circleMap_of_abs_sub_le' (c:=(0:ℂ)) (R:=1) one_ne_zero (a:=s) (b:=2*π+s) (by linarith)
    change angle (a+s)=angle (b+s) at eq
    simp only [angle_eq_circle] at eq
    have a' : a+s∈Ico s (2*π+s) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have b' : b+s∈Ico s (2*π+s) := ⟨by linarith [hb.1],by linarith [hb.2]⟩
    exact add_right_cancel (einj a' b' eq)
  have one (t : ℝ) (ht : t∈Y) : t∈Ioo 0 (2*π) :=
    ⟨(hy t ht).1,by linarith [(hy t ht).2,pi_pos]⟩
  have two (t : ℝ) (ht : t∈Y) : t+π∈Ioo 0 (2*π) :=
    ⟨by linarith [(hy t ht).1,pi_pos],by linarith [(hy t ht).2]⟩
  have ve (t : ℝ) : v t=u (t+π) := by simp [u,v,add_right_comm t s π]
  have iu : ∀ a∈Y, ∀ b∈Y, u a=u b → a=b := fun a ha b hb => inject (one a ha) (one b hb)
  have iv : ∀ a∈Y, ∀ b∈Y, v a=v b → a=b := by
    intro a ha b hb h
    rw [ve,ve] at h
    exact add_right_cancel (inject (two a ha) (two b hb) h)
  have ds : Disjoint (Y.image u) (Y.image v) := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hb
    rw [ve] at h
    have same := inject (one a ha) (two b hb) (eq.trans h.symm)
    linarith [(hy a ha).2,(hy b hb).1]
  have sum : ∑ t∈Y, pairedInwardMass p e ρ δ (t+s) = ∑ w∈Z,N w := by
    simp only [pairedInwardMass,Finset.sum_add_distrib,Z,Finset.sum_union ds,Finset.sum_image iu,Finset.sum_image iv,u,v,N]
  rw [sum]
  have remove : ∑ w∈Z,N w=∑ w∈Z∩B,N w := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro w hw h
    have out : w∉B := fun hb=>h (Finset.mem_inter.mpr ⟨hw,hb⟩)
    simp [N,rayInwardMass,B] at out ⊢
    exact fun h => (out h).elim
  rw [remove]
  calc
    _ ≤ ∑ w∈B,N w := Finset.sum_le_sum_of_subset (Finset.inter_subset_right)
    _ = _ := Finset.sum_congr rfl (fun w hw => if_pos hw)

/-- Each real line receives its own two inward counts. No local sign
inequality or prior grouping assumption is used here. -/
theorem analytic_paired_tangent_bound {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hm : bs.length≤e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k)
    (W : AngularPacketWindow (initialAngular (outputTaylor p (b::bs)) e)) :
    let P := p (e+(b::bs).length)
    let q := outputTaylor p (b::bs)
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ Y : Finset ℝ,
      (∀ t, t∈Y ↔ t∈Ioo 0 π ∧ angularInput P (t+s)=0) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∑ t ∈ Y,
        (tangentCredit (b::bs).length ((inputSlope P (angle (t+s))).rootMultiplicity 0) +
        (pairedInwardMass q e ρ W.rad (t+s):ℤ)) ≤ k+((b::bs).length:ℤ) := by
  filter_upwards [analytic_projective_packet_bound hp b bs hb e hm he hi hk W] with s hs
  obtain ⟨Y,mem,bounds⟩ := hs
  refine ⟨Y,mem,?_⟩
  filter_upwards [bounds] with ρ hρ
  rw [Finset.sum_add_distrib]
  have mass := sum_pairedInwardMass_le (outputTaylor p (b::bs)) e ρ W.rad s Y (fun t ht => ((mem t).mp ht).1)
  rw [←Nat.cast_sum]
  exact (add_le_add_left (Int.ofNat_le.mpr mass) _).trans hρ

end MixedLoewner.Analytic
