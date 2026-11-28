import MixedLoewner.CrossingNormalization
import MixedLoewner.AngularRotation
import MixedLoewner.CharacteristicOperator
import MixedLoewner.TotalRayCharge

/-! # Characteristic sector charges in physical rotated coordinates

On each oriented ray the admissible physical operator is one complex
constant times its real characteristic pair. When the tangent coefficient
has the transverse phase, the remaining component change has positive
determinant, including for a negative real leading coefficient. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator Crossings

def rotInput (u : ℂ) (U : ℂ→ℝ) (z : ℂ) := U (u*z)
def physicalSector (F : ℂ→ℂ) (ρ v : ℝ) := F ⟨ρ,ρ*v⟩
def rotPrefactor (bs : List ℂ) (u : ℂ) : ℂ :=
  ((rotateFactors u bs).map prefactor).prod/u^bs.length

theorem rotInput_analytic {U : ℂ→ℝ} {u z : ℂ} (h : AnalyticAt ℝ U (u*z)) :
    AnalyticAt ℝ (rotInput u U) z := h.comp (f:=fun z : ℂ=>u*z) (analyticAt_const.mul analyticAt_id)

def CharacteristicData.sectorField {d : ℕ} {α : Fin d→ℂ} (D : CharacteristicData α)
    (U : ℂ→ℝ) (z : ℂ) : ℂ := ⟨characteristicH D.c U z,characteristicY D.c D.w U z⟩

theorem rotPrefactor_ne (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) {u : ℂ} (hu : ‖u‖=1) :
    rotPrefactor bs u≠0 := div_ne_zero (prefactor_prod_ne _ (rotateFactors_admissible u hu _ hb))
      (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)))

theorem characteristic_in_rotation (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) {u : ℂ} (hu : ‖u‖=1)
    (D : CharacteristicData (fun i=>cayley ((rotateFactors u bs).get i))) {U : ℂ→ℝ} {z : ℂ}
    (h : AnalyticAt ℝ U (u*z)) :
    mixed bs (asComplex U) (u*z) = rotPrefactor bs u * D.field (rotInput u U) z := by
  have hr := mixed_rotation u hu bs ((ofRealCLM.analyticAt _).comp h)
  let l := rotateFactors u bs
  have hb' := rotateFactors_admissible u hu bs hb
  have eq := D.mixed_operator l.get (fun i=>hb' _ (List.get_mem _ _)) (rotInput_analytic h)
  simp only [List.ofFn_get] at eq
  change mixed l (asComplex (rotInput u U)) z = u^bs.length*mixed bs (asComplex U) (u*z) at hr
  rw [eq] at hr
  have hn : u^bs.length≠0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  apply mul_left_cancel₀ hn
  rw [←hr]
  unfold rotPrefactor
  change _=u^bs.length*((l.map prefactor).prod/u^bs.length*_)
  field_simp [CharacteristicData.field]

/-- Uniform pullback of a plane germ over a bounded transverse interval. -/
theorem eventually_sector_germ {P : ℂ→Prop} (h : ∀ᶠ z in 𝓝 (0:ℂ), P z) (r : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ v∈Icc (-r) r, P ⟨ρ,ρ*v⟩ := by
  have hc : Continuous (fun w : ℝ×ℝ=>(⟨w.1,w.1*w.2⟩:ℂ)) := by simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
  suffices e : ∀ᶠ ρ : ℝ in 𝓝 0, ∀v∈Icc (-r) r, P ⟨ρ,ρ*v⟩ from e.filter_mono nhdsWithin_le_nhds
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x _
  exact (hc.continuousAt (x:=(0,x))).tendsto.eventually (by simpa using h)

private theorem packet_sum_congr {g h : ℝ→ℂ} (r : ℝ) (e : EqOn g h (Ioo (-r) r))
    (S : Finset ℝ) (hs : ∀ x, x∈S ↔ x∈Ioo (-r) r ∧ (g x).re=0) (d : ℤ)
    (he : (∑x∈S,crossingCharge g x)=d) : chartCharge h r=d := by
  apply actual_chartCharge
  refine ⟨S,fun x=>?_,?_⟩
  · rw [hs]; exact and_congr_right fun hx=>by rw [e hx]
  · rw [←he]
    apply Finset.sum_congr rfl
    intro x hx
    have hi := ((hs x).mp hx).1
    have eu : g =ᶠ[𝓝 x] h := e.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hi)
    have el := eu.filter_mono (nhdsWithin_le_nhds (s:=Iio x))
    have er := eu.filter_mono (nhdsWithin_le_nhds (s:=Ioi x))
    have epR : (∀ᶠ t in 𝓝[>] x,0<(h t).re) ↔ ∀ᶠ t in 𝓝[>] x,0<(g t).re :=
      eventually_congr (er.mono fun x hh=>by rw [hh])
    have epL : (∀ᶠ t in 𝓝[<] x,0<(h t).re) ↔ ∀ᶠ t in 𝓝[<] x,0<(g t).re :=
      eventually_congr (el.mono fun x hh=>by rw [hh])
    by_cases hr : ∀ᶠ t in 𝓝[>] x,0<(g t).re <;> by_cases hl : ∀ᶠ t in 𝓝[<] x,0<(g t).re
    all_goals
      first | have hr' := epR.mpr hr | have hr' := epR.not.mpr hr
      first | have hl' := epL.mpr hl | have hl' := epL.not.mpr hl
      simp only [crossingCharge,hr,hl,hr',hl',if_pos,if_neg,eu.self_of_nhds]

/-- A single narrow interval computes the actual inward packet multiplicity
as the unweighted characteristic-sector crossing sum. -/
theorem characteristic_sector_packet {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt (mixed bs (asComplex U)) p 0) {e : ℕ}
    (lower : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0) (first : ∃ z : ℂ, p e (fun _=>z)≠0)
    (hi : IsolatedZero (mixed bs (asComplex U))) (W : AngularPacketWindow (initialAngular p e))
    {u : ℂ} (hu : u∈boundaryRoots (initialAngular p e))
    (D : CharacteristicData (fun i=>cayley ((rotateFactors u bs).get i)))
    {τ : ℝ} (ht : τ≠0)
    (phase : angularLeading (initialAngular p e) e (slopeDirection u)=(τ:ℂ)*rotPrefactor bs u)
    {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ r<ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField (rotInput u U)) ρ) r =
        ((initialAngular p e).roots.count u:ℤ)-2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) := by
  let c := angularLeading (initialAngular p e) e (slopeDirection u)
  have un := (W.root_mem hu).2
  obtain ⟨hc,r,hr,he,hs⟩ := normalized_straight_ray_packet hp lower first hi W hu hε
  have hz : ∀ᶠ w : ℂ in 𝓝 0, AnalyticAt ℝ U (u*w) := by
    have hcont : Continuous (fun z : ℂ=>u*z) := continuous_const.mul continuous_id
    exact hcont.continuousAt.tendsto.eventually (by simpa using hU.eventually_analyticAt)
  refine ⟨r,hr,he,?_⟩
  filter_upwards [hs,eventually_sector_germ hz r,self_mem_nhdsWithin] with ρ hρ hA hpos
  let a := τ*ρ^e
  have ha : a≠0 := mul_ne_zero ht (pow_ne_zero _ (show 0<ρ from hpos).ne')
  have hdet : 0<a*(a/D.scale) := by
    rw [←mul_div_assoc,←sq]
    exact div_pos (sq_pos_of_ne_zero ha) D.scale_pos
  obtain ⟨S,hs⟩ := hρ
  obtain ⟨zeros,summ⟩ := hs a (a/D.scale) hdet (fun _=>0)
  apply packet_sum_congr r _ S zeros _ summ
  intro v hv
  let z := (⟨ρ,ρ*v⟩:ℂ)
  have eq := characteristic_in_rotation bs hb un D (hA v (Ioo_subset_Icc_self hv))
  have zp : (ρ:ℂ)*u*(1+(v:ℂ)*I)=u*z := by
    have hz : z=(ρ:ℂ)*(1+(v:ℂ)*I) := by apply Complex.ext <;> simp [z,mul_re,mul_im]
    rw [hz]; ring
  let h := characteristicH D.c (rotInput u U) z
  let y := characteristicY D.c D.w (rotInput u U) z
  have val : straightChart (mixed bs (asComplex U)) e c u ρ v =
      (a:ℂ)⁻¹*(h+(D.scale*y:ℝ)*I) := by
    rw [straightChart,zp,eq]
    change rotPrefactor bs u * _ / _ / c = _
    dsimp only [c]; rw [phase]
    simp only [a,Complex.ofReal_mul,Complex.ofReal_pow,CharacteristicData.field,h,y,div_eq_mul_inv]
    field_simp [rotPrefactor_ne bs hb un,Complex.ofReal_ne_zero.mpr ht,Complex.ofReal_ne_zero.mpr (show 0<ρ from hpos).ne']
    <;> ring
  change componentChange a 0 (a/D.scale) (straightChart _ e c u ρ v)=_
  rw [val,←Complex.ofReal_inv]
  apply Complex.ext <;> simp [componentChange,physicalSector,CharacteristicData.sectorField,z,h,y,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,ha,D.scale_pos.ne'] <;> field_simp [ha,D.scale_pos.ne'] <;> ring

end MixedLoewner.Characteristic
