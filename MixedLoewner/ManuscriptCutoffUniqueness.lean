import MixedLoewner.RankUniqueness
import MixedLoewner.TerminalWaveAllRanks

/-! # Uniqueness of the polynomial face of a physical cutoff

The mixed trace equations determine the ordinary waves as positive germs.
Consequently an assigned child face and the face constructed from the
simultaneous cutoff family have the same order and polynomial, including
every coefficient and its sign.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.RamifiedTrace
open Characteristic

/-- At a fixed cutoff the physical rows identify the waves component by component. -/
theorem cutoff_waves_unique {d s e k : ℕ} (hs : s<d) (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V ψ W : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (shφ : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (shψ : ∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹))
    (rows : ∀ j, ∀ᶠ t in 𝓝[>] (0:ℝ), physicalRow v w s j (kernel v φ) (centerPoint e B t) =
      physicalRow v w s j (kernel v ψ) (centerPoint e B t)) :
    ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i := by
  obtain ⟨A,ha,pullA,rowA⟩ := kernel_at_new_center_with_pull hs he v w hv k hk hB V φ hV shφ
  obtain ⟨C,hc,pullC,rowC⟩ := kernel_at_new_center_with_pull hs he v w hv k hk hB W ψ hW shψ
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((2*d-1:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  have hH i := (centerMultiplier_analytic hB e (v i)).1
  have h₀ i := (centerMultiplier_analytic hB e (v i)).2
  have geom (j : Fin d) : mixedRow v w s e E H A j =ᶠ[𝓝 0] mixedRow v w s e E H C j := by
    apply analytic_germ_of_right (mixedRow_analytic _ _ _ _ _ _ _ hH (fun i => (ha i).1) j)
      (mixedRow_analytic _ _ _ _ _ _ _ hH (fun i => (hc i).1) j)
    filter_upwards [rowA,rowC,rows j,self_mem_nhdsWithin] with t a c row pos
    exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt pos)) (((a.1 j).symm.trans row).trans (c.1 j))
  have lim (j : Fin d) : mixedOrder d s j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have same := analytic_trace_unique hs.le he v w hv hw _ E
    (fun j => (Nat.cast_le.mpr (lim j)).trans hE) H A C hH h₀ (fun i => (ha i).1) (fun i => (hc i).1) geom
  intro i
  apply characteristicAbscissa_cancel he hB (v i)
  filter_upwards [pullA i,pullC i,nhdsWithin_le_nhds (same i)] with t a c eq'
  simp only [Function.comp_apply,a,c,eq']

private theorem input_rows_eq {d e k : ℕ} (he : 0<e) (v w : Fin d→ℝ) {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0) (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹)) (j : ℕ)
    (fit : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v φ) (centerPoint e B t)=0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v φ) (centerPoint e B t)=verticalDerivs j U (centerPoint e B t) := by
  let line := fun t : ℝ => (t,(0:ℝ))
  have ht : Tendsto line (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have point (t : ℝ) : polyChart (centerHeight B e) e (e+1) (line t)=centerPoint e B t := by
    apply Complex.ext <;> simp only [polyChart,centerPoint,centerHeight,line,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  have reg := old_chart_regular he (Nat.lt_succ_self e) v w hB 0 φ V hV shape hU
  filter_upwards [nhdsWithin_le_nhds (ht.eventually reg),fit,self_mem_nhdsWithin] with t han eq' tp
  have hu := (han (show 0<t from tp)).1
  have hk := (han (show 0<t from tp)).2.1
  rw [point] at hu hk
  change directions (List.replicate j I) (U-kernel v φ) _=0 at eq'
  rw [directions_sub_analytic hu hk] at eq'
  exact (sub_eq_zero.mp eq').symm

/-- Matching lower input residuals and zero complementary rows are sufficient
for uniqueness. This is the trace information carried by a child assignment. -/
theorem fitted_cutoff_waves_unique {d s e k : ℕ} (hs : s<d) (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    (φ V ψ W : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (shφ : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (shψ : ∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹))
    (inφ : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v φ) (centerPoint e B t)=0)
    (inψ : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v ψ) (centerPoint e B t)=0)
    (outφ : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ j e B t=0)
    (outψ : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w ψ j e B t=0) :
    ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i := by
  apply cutoff_waves_unique hs he hk v w hv hw hB φ V ψ W hV hW shφ shψ
  intro j
  by_cases lo : j.val<d-s
  · simp only [physicalRow,if_pos lo]
    filter_upwards [input_rows_eq he v w hB hU φ V hV shφ j (inφ j lo),
      input_rows_eq he v w hB hU ψ W hW shψ j (inψ j lo)] with t h g
    exact h.trans g.symm
  · have top := j.isLt
    filter_upwards [outφ (j.val-(d-s)) (by omega),outψ (j.val-(d-s)) (by omega)] with t h g
    simpa only [physicalRow,if_neg lo,nextPhysical] using h.trans g.symm

/-- Two nonzero polynomial faces of the same angular germ have equal
weights and exactly the same coefficients. -/
theorem angular_faces_unique {B : ℝ→ℝ} {e q m n : ℕ} {F G : ℂ→ℝ}
    {A T : ℝ×ℝ→ℝ} {P Q : ℝ[X]} (hp : P≠0) (hq : Q≠0)
    (faceP : ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=P.eval a ∧ Carries B e q m a F A)
    (faceQ : ∀ a : ℝ, AnalyticAt ℝ T (0,a) ∧ T (0,a)=Q.eval a ∧ Carries B e q n a G T)
    (same : ∀ a : ℝ, ∀ᶠ p : ℝ×ℝ in 𝓝 (0,a), 0<p.1 → F (polyChart B e q p)=G (polyChart B e q p)) :
    m=n ∧ P=Q := by
  have line (a : ℝ) : AnalyticAt ℝ (fun x : ℝ => (x,a)) 0 := analyticAt_id.prod analyticAt_const
  have eqAt (a : ℝ) : (fun t : ℝ => t^m*A (t,a)) =ᶠ[𝓝[>] 0] fun t => t^n*T (t,a) := by
    have lim := (line a).continuousAt.tendsto
    filter_upwards [nhdsWithin_le_nhds (lim.eventually (faceP a).2.2),
      nhdsWithin_le_nhds (lim.eventually (faceQ a).2.2),nhdsWithin_le_nhds (lim.eventually (same a)),self_mem_nhdsWithin]
      with t l r eq' ht
    exact ((l ht).symm.trans (eq' ht)).trans (r ht)
  have nzEval (p : ℝ[X]) (hn : p≠0) : ∃ x : ℝ, p.eval x≠0 := by
    by_contra! all
    exact hn (Polynomial.funext (fun x => by simp [all x]))
  obtain ⟨a,hnz⟩ := nzEval (P*Q) (mul_ne_zero hp hq)
  rw [eval_mul] at hnz
  have left := (faceP a).1.comp_of_eq (line a) rfl
  have right := (faceQ a).1.comp_of_eq (line a) rfl
  have ord := measured_order left right (show T (0,a) ≠ 0 by rw [(faceQ a).2.1]; exact right_ne_zero_of_mul hnz) (eqAt a)
  have deg := (ord.2 (show A (0,a) ≠ 0 by rw [(faceP a).2.1]; exact left_ne_zero_of_mul hnz)).1
  subst n
  refine ⟨rfl,Polynomial.funext fun x => ?_⟩
  have xy : (fun t : ℝ => A (t,x)) =ᶠ[𝓝[>] 0] fun t => T (t,x) := by
    filter_upwards [eqAt x,self_mem_nhdsWithin] with t ht pos
    exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt pos)) ht
  have val := (analytic_germ_of_right ((faceP x).1.comp_of_eq (line x) rfl) ((faceQ x).1.comp_of_eq (line x) rfl) xy).eq_of_nhds
  simpa only [Function.comp_apply,(faceP x).2.1,(faceQ x).2.1] using val

end MixedLoewner.RamifiedTrace
