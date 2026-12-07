import MixedLoewner.RetainedCutoffWitness
import MixedLoewner.LowRankPairedModes
import MixedLoewner.ManuscriptConsecutiveFits

/-! # Paired modes of consecutive retained fits

The adjacent fits may have been constructed independently. Their
actual wave difference is either zero or the single paired rank mode.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
open Characteristic

theorem rank_pair_of_vanishing_traces_lowRank {d e k : ℕ} (r : Fin d) (he : 0<e) (hk : e*(d+r.val)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i) {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (inp : ∀ j<d-(r.val+1), ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v φ) (centerPoint e B t)=0)
    (out : ∀ j<r.val, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ j e B t=0) :
    (∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (LowRankPhysicalRankPair r e k v w hv hw B φ) := by
  obtain ⟨D,hD,pull,reading⟩ := kernel_at_new_center_with_pull_at_rank r.isLt he v w hv k hk hB V φ hV shape
  let E := (k:ℝ)/e
  let H := fun i=>centerMultiplier e (v i) B
  let M (s : ℕ) (j : Fin d) := mixedRow v w s e E H D j
  have hM (s : ℕ) (j : Fin d) : AnalyticAt ℝ (M s j) 0 :=
    mixedRow_analytic _ _ _ _ _ _ _ (fun i=>(centerMultiplier_analytic hB e (v i)).1) (fun i=>(hD i).1) _
  let top : Fin d := ⟨d-1,by have := r.isLt; omega⟩
  apply rank_pair_of_single_row_lowRank r he hk v w hv hw hB D φ (fun i=>(hD i).1) pull (M (r.val+1) top) (hM _ top)
  intro j
  by_cases last : j.val=d-1
  · have same : j=top := Fin.ext last
    simp only [if_pos last]
    subst j
    rfl
  simp only [if_neg last]
  apply analytic_germ_of_right (hM _ j) analyticAt_const
  by_cases lo : j.val<d-(r.val+1)
  · have lo' : j.val<d-r.val := by omega
    have eq : M (r.val+1) j=M r.val j :=
      (row_input v w E H D j lo).trans (row_input v w E H D j lo').symm
    filter_upwards [reading,inp j lo,self_mem_nhdsWithin] with t rows zero pos
    have read := rows.1 j
    simp only [physicalRow,if_pos lo',zero] at read
    change M (r.val+1) j t=0
    rw [eq]
    exact (mul_eq_zero.mp read.symm).resolve_left (pow_ne_zero _ (ne_of_gt pos))
  · let l := j.val-(d-(r.val+1))
    let j' : Fin d := ⟨j.val+1,by have := j.isLt; omega⟩
    have h₁ : d-(r.val+1)≤j.val := by omega
    have h₂ : d-r.val≤j'.val := by have := r.isLt; dsimp [j']; omega
    have hl : j'.val-(d-r.val)=l := by have := r.isLt; dsimp [j',l]; omega
    have hlt : l<r.val := by have := r.isLt; have := j.isLt; dsimp [l]; omega
    have eq : M (r.val+1) j=M r.val j' := by
      unfold M
      rw [row_output v w E H D j h₁,row_output v w E H D j' h₂,hl]
    filter_upwards [reading,out l hlt,self_mem_nhdsWithin] with t rows zero pos
    have read := rows.1 j'
    change verticalDerivs l (characteristicY v w (kernel v φ)) (centerPoint e B t)=0 at zero
    simp only [physicalRow,if_neg (not_lt.mpr h₂),hl,zero] at read
    change M (r.val+1) j t=0
    rw [eq]
    exact (mul_eq_zero.mp read.symm).resolve_left (pow_ne_zero _ (ne_of_gt pos))

end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace
open private input_rows_eq from MixedLoewner.ManuscriptCutoffUniqueness

/-- Two actual fits on the same measured center, even if selected
independently and with different face bounds, give one and the same
rank mode for their input/companion difference. -/
theorem retained_consecutive_cutoff_fit_pair {d R L L' : ℕ} {b b' : Bool} (r : Fin d) (hrR : r.val<R)
    {v w : Fin d→ℝ} (hv : Function.Injective v) (hw : ∀ i,0<w i)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0) {D : MeasuredChart} (tan : ∀ j≤D.P.e,D.b j=0)
    (T : RetainedCutoffFit R v w U D r.val L b) (T' : RetainedCutoffFit R v w U D (r.val+1) L' b') :
    (∀ i, T.waves i =ᶠ[𝓝[>] 0] T'.waves i) ∨ Nonempty (LowRankPhysicalRankPair r D.P.e (D.P.e*(d+R))
      v w hv hw D.baseHeight (fun i x=>T.waves i x-T'.waves i x)) := by
  let e := D.P.e
  let B := D.baseHeight
  let φ (i : Fin d) (x : ℝ) := T.waves i x-T'.waves i x
  let V (i : Fin d) (t : ℝ) := T.amplitudes i t-T'.amplitudes i t
  have hV (i) : AnalyticAt ℝ (V i) 0 := (T.analytic i).sub (T'.analytic i)
  have shape (i x) : φ i x=(x^(e:ℝ)⁻¹)^(e*(d+R))*V i (x^(e:ℝ)⁻¹) := by
    simp only [φ,V,T.shape,T'.shape,mul_sub,e]
  have center (t : ℝ) : D.chart (t,0)=centerPoint e B t := by
    have shift := (D.centerHeight_baseHeight tan).symm
    apply Complex.ext <;> simp only [chart,polyChart,centerPoint,shift,centerHeight,e,B,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  have regular (P : Fin d→ℝ→ℝ) (A : Fin d→ℝ→ℝ) (hA : ∀ i, AnalyticAt ℝ (A i) 0)
      (sh : ∀ i x, P i x=(x^(e:ℝ)⁻¹)^(e*(d+R))*A i (x^(e:ℝ)⁻¹)) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, AnalyticAt ℝ (P i) (coord (v i) (centerPoint e B t)) := by
    apply eventually_all.mpr
    intro i
    have reg := (characteristicAbscissa_tendsto D.baseHeight_analytic e D.P.positive (v i)).eventually
      (ordinary_profile_analytic (hA i) e D.P.positive _ (sh i))
    simpa only [coord_apply,centerPoint,characteristicAbscissa,mul_assoc,B] using reg
  have reg := regular T.waves T.amplitudes T.analytic T.shape
  have reg' := regular T'.waves T'.amplitudes T'.analytic T'.shape
  have delta (n : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let z := centerPoint e B t
      verticalDerivs n (kernel v φ) z=verticalDerivs n (kernel v T.waves) z-verticalDerivs n (kernel v T'.waves) z ∧
      nextPhysical v w φ n e B t=nextPhysical v w T.waves n e B t-nextPhysical v w T'.waves n e B t := by
    filter_upwards [reg,reg'] with t ht hs
    dsimp only
    have hφ (i) := (ht i).sub (hs i)
    have diff (i : Fin d) (j : ℕ) : iteratedDeriv j (φ i) (coord (v i) (centerPoint e B t))=
        iteratedDeriv j (T.waves i) _-iteratedDeriv j (T'.waves i) _ :=
      iteratedDeriv_sub (ht i).contDiffAt (hs i).contDiffAt
    constructor
    · rw [vertical_kernel v φ n _ hφ,vertical_kernel v T.waves n _ ht,vertical_kernel v T'.waves n _ hs]
      simp only [diff,mul_sub,Finset.sum_sub_distrib]
    · simp only [nextPhysical,vertical_characteristicY_kernel v w hv φ n _ hφ,
        vertical_characteristicY_kernel v w hv T.waves n _ ht,vertical_characteristicY_kernel v w hv T'.waves n _ hs,
        diff,mul_sub,Finset.sum_sub_distrib]
  have inp (j : ℕ) (hj : j<d-(r.val+1)) : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v φ) (centerPoint e B t)=0 := by
    have a := input_rows_eq D.P.positive v w D.baseHeight_analytic hU T.waves T.amplitudes T.analytic T.shape j
      (by simpa only [center] using T.jets j (by omega))
    have b := input_rows_eq D.P.positive v w D.baseHeight_analytic hU T'.waves T'.amplitudes T'.analytic T'.shape j
      (by simpa only [center] using T'.jets j hj)
    filter_upwards [delta j,a,b] with t hd h₁ h₂
    exact hd.1.trans (sub_eq_zero.mpr (h₁.trans h₂.symm))
  have out (j : ℕ) (hj : j<r.val) : ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ j e B t=0 := by
    filter_upwards [delta j,T.companionJets j hj,T'.companionJets j (by omega)] with t hd h₁ h₂
    simp only [center] at h₁ h₂
    exact hd.2.trans (sub_eq_zero.mpr (h₁.trans h₂.symm))
  rcases rank_pair_of_vanishing_traces_lowRank r D.P.positive (Nat.mul_le_mul_left _ (Nat.add_le_add_left hrR.le d)) v w hv hw D.baseHeight_analytic φ V hV shape inp out with z|nonzero
  · exact Or.inl (fun i=>(z i).mono (fun t eq=>sub_eq_zero.mp eq))
  · exact Or.inr nonzero

end MixedLoewner.PuiseuxSheets.MeasuredChart
