import MixedLoewner.PeriodPairGerms
import Mathlib.Topology.Piecewise

/-! Cyclic reparameterization preserves the angular winding of any
periodic path. The lift is joined using its integer increment at the cut. -/
noncomputable section
open Set Real Complex Filter
open scoped Topology
namespace MixedLoewner.Analytic

private theorem winding_translate {γ : ℝ→ℂ} {k : ℤ} {s : ℝ} (hs : 0<s) (hS : s<2*π)
    (hp : Function.Periodic γ (2*π)) (hw : angularWinding γ k) :
    angularWinding (fun t=>γ (t+s)) k := by
  obtain ⟨a,ca,phase,delta⟩ := hw
  let P := 2*π
  let D := P*(k:ℝ)
  let u (x : ℝ) := if x≤P-s then a (x+s) else a (x+s-P)+D
  have eg : Complex.exp ((D:ℂ)*I)=1 := by
    simpa [D,P,mul_assoc,mul_comm,mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I k
  refine ⟨u,?_,?_,?_⟩
  · apply ContinuousOn.if
    · intro x hx
      have hf : x∈frontier (Iic (P-s)) := hx.2
      rw [frontier_Iic] at hf
      have heq : x=P-s := hf
      subst x
      simp only [sub_add_cancel,sub_self]
      change a _=a 0+(2*π)*(k:ℝ)
      linarith
    · apply ca.comp (continuous_id.add continuous_const).continuousOn
      rintro x ⟨hx,hx'⟩
      change x∈closure (Iic (P-s)) at hx'
      rw [isClosed_Iic.closure_eq] at hx'
      exact ⟨by change 0≤x+s; linarith [hx.1],by change x+s≤P; linarith [mem_Iic.mp hx']⟩
    · apply ContinuousOn.add _ continuousOn_const
      apply ca.comp ((continuous_id.add continuous_const).sub continuous_const).continuousOn
      rintro x ⟨hx,hx'⟩
      have hset : {z : ℝ | ¬z≤P-s}=Ioi (P-s) := by ext z; simp
      rw [hset,closure_Ioi] at hx'
      exact ⟨by change 0≤x+s-P; linarith [mem_Ici.mp hx'],
        by change x+s-P≤P; have hv : x≤P := hx.2; change s<P at hS; linarith⟩
  · intro t ht
    by_cases h : t≤P-s
    · simp only [u,if_pos h]
      exact phase (t+s) ⟨by linarith [ht.1],by change t+s≤P; linarith⟩
    · have ht' : t+s-P∈Icc 0 P := ⟨by linarith,by have hv : t≤P := ht.2; change s<P at hS; linarith⟩
      have per : γ (t+s)=γ (t+s-P) := by simpa only [show 2*π=P from rfl,sub_add_cancel] using hp (t+s-P)
      simp only [u,if_neg h,per,Complex.ofReal_add,add_mul,Complex.exp_add,eg,mul_one]
      exact phase _ ht'
  · have h1 : (0:ℝ)≤P-s := by dsimp [P]; linarith
    have h2 : ¬P≤P-s := by linarith
    change u P-u 0=D
    simp [u,h1,h2,add_sub_cancel_left]

/-- Exact cyclic invariance on every positive shift shorter than one
period, including the upper parallel of a singular physical angular field. -/
theorem angularWinding_translate_iff {γ : ℝ→ℂ} {k : ℤ} {s : ℝ}
    (hs : 0<s) (hS : s<2*π) (hp : Function.Periodic γ (2*π)) :
    angularWinding (fun t=>γ (t+s)) k ↔ angularWinding γ k := by
  refine ⟨?_,winding_translate hs hS hp⟩
  intro hw
  have hd : Function.Periodic (fun t=>γ (t+s)) (2*π) := fun t=>by simpa only [add_right_comm t] using hp (t+s)
  have h := winding_translate (s:=2*π-s) (by linarith) (by linarith) hd hw
  exact (MixedLoewner.Crossings.angularWinding_congrOn
    (fun t _=>by simpa [add_assoc] using hp t : Set.EqOn (fun t => γ (t+(2*π-s)+s)) γ _) k).mp h

end MixedLoewner.Analytic
