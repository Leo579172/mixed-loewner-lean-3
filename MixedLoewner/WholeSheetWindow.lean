import MixedLoewner.SheetWindows

/-! # A fixed large slope interval captures exactly one true packet -/
noncomputable section
open Complex Polynomial Filter Finset Classical Set
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

theorem System.packet_contained {f : ℂ → ℂ[X]} {n : ℕ} (S : System f n) (b : ℕ → ℂ) (p : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ S.contactPacket b p,
      ‖centerSum b p (t:ℂ) - S.sheets.get i (t:ℂ)‖ < t^p*R := by
  have radii : ∀ᶠ R : ℝ in atTop, ∀ i : Fin S.sheets.length, ‖S.coefficients i p‖ < R :=
    eventually_all.mpr (fun i => eventually_gt_atTop _)
  filter_upwards [radii] with R hR
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ S.contactPacket b p
  · have hk : contact (S.coefficients i) b p=p := (mem_filter.mp hi).2
    let G := normalizedFactor (S.sheets.get i) b p p
    have ht : Tendsto (fun t : ℝ => ((t:ℂ),(0:ℂ))) (𝓝[>] 0) (𝓝 (0,0)) := by
      apply Tendsto.prodMk_nhds _ tendsto_const_nhds
      exact_mod_cast (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have lim := (((normalizedFactor_analytic (S.convergent i) b p p 0).continuousAt.tendsto.comp ht).norm)
    have h0 := normalizedFactor_zero (S.convergent i) b p 0
    change normalizedFactor _ _ _ (contact (S.coefficients i) b p) _ = (if contact (S.coefficients i) b p=p then 0-S.coefficients i p else _) at h0
    simp [hk] at h0
    have hlt : ‖G (0,0)‖<R := by simpa [G,h0] using hR i
    filter_upwards [lim.eventually_lt_const hlt,self_mem_nhdsWithin] with t hl hp _
    have ht0 : 0<t := hp
    have eqn := factor_identity (S.convergent i) b p (t:ℂ) 0
    change _ = (t:ℂ)^(contact (S.coefficients i) b p) * normalizedFactor _ _ _ (contact (S.coefficients i) b p) _ at eqn
    rw [hk,mul_zero,add_zero] at eqn
    rw [eqn,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    exact (mul_lt_mul_left (pow_pos ht0 _)).mpr hl
  · exact Eventually.of_forall fun _ hh => (hi hh).elim

/-- For a fixed chart and all sufficiently large R, all sufficiently small
positive slices meet the packet in precisely the true real zeros in |v|<R. -/
theorem PreparedGerm.packet_chart_sites {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0)
    (b : ℕ → ℝ) {p : ℕ} (hp : 1<p) (hb : b 0=0) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v : ℝ,
      realCenter b p t+t^p*v ∈ P.system.sliceSites (fun j => (b j:ℂ)) p t ↔
      v ∈ Ioo (-R) R ∧ realInput F (Characteristic.polyChart (realCenter b p) P.e p (t,v))=0 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  let B := realCenter b (p+1)
  let bc := fun j => (b j:ℂ)
  obtain ⟨δ,hδ,hw⟩ := P.child_chart_sites hreal b (by omega : 0<p) hb (b p)
  have heq : nextCenter bc p (b p:ℂ) = bc := by funext j; by_cases hh : j=p <;> simp_all [nextCenter,bc]
  have hbc (t v : ℝ) : realCenter b p t+t^p*(b p+t*v)=B t+t^(p+1)*v := by
    simp only [B,realCenter,sum_range_succ,pow_succ]; ring
  have hc (t v : ℝ) : Characteristic.polyChart (realCenter b p) P.e p (t,b p+t*v) =
      Characteristic.polyChart B P.e (p+1) (t,v) := by
    unfold Characteristic.polyChart
    simp only [hbc]
  filter_upwards [P.system.packet_contained bc (p+1),eventually_gt_atTop (0:ℝ)] with R hr hR
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t*R<δ := by
    have h : ContinuousAt (fun t : ℝ => t*R) 0 := continuousAt_id.mul_const R
    exact (h.eventually_lt_const (by simpa using hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hr,hw δ hδ le_rfl,P.system.good_slices,hsmall,self_mem_nhdsWithin] with t hbound hwin hgood hsm ht
  have ht0 : 0<t := ht
  intro v
  have hc' := hwin (b p+t*v)
  rw [show (fun j => (b j:ℂ))=bc from rfl,heq,hbc,hc] at hc'
  constructor
  · intro hy
    have hh := hc'.mp hy
    obtain ⟨i,hi,hiy⟩ := mem_image.mp hy
    have him := (hgood.2 i).mpr (mem_filter.mp hi).2
    have hz : P.system.sheets.get i (t:ℂ)=((B t+t^(p+1)*v:ℝ):ℂ) := Complex.ext hiy (by simpa only [Complex.ofReal_im] using him)
    have hv := hbound i (mem_filter.mp hi).1
    rw [hz,← ofReal_realCenter] at hv
    change ‖(B t:ℂ)-((B t+t^(p+1)*v:ℝ):ℂ)‖ < _ at hv
    rw [←ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hv
    have he : B t - (B t+t^(p+1)*v) = -(t^(p+1)*v) := by ring
    rw [he,abs_neg,abs_mul,abs_of_pos (pow_pos ht0 _),mul_lt_mul_left (pow_pos ht0 _),abs_lt] at hv
    exact ⟨hv,hh.2⟩
  · rintro ⟨hv,hz⟩
    apply hc'.mpr
    refine ⟨⟨?_,?_⟩,hz⟩ <;> nlinarith [hv.1,hv.2,mul_lt_mul_of_pos_left hv.1 ht0,mul_lt_mul_of_pos_left hv.2 ht0]

end MixedLoewner.PuiseuxSheets
