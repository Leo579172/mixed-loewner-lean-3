import MixedLoewner.CrossingPartition
import MixedLoewner.SemidiskWinding

/-! Homotopy invariance of signed imaginary-axis crossings for open paths
whose endpoints stay off the imaginary axis, and of the upper semidisk
zero count for analytic slices. -/
noncomputable section
open Complex Set Metric
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

/-- A nonvanishing deformation from a constant on a compact metric space
lifts to an ordinary real argument, using finitely many principal arguments. -/
theorem argument_of_contraction {E : Type*} [PseudoMetricSpace E] {K : Set E}
    (hK : IsCompact K) {H : ℝ → E → ℂ} {w : ℂ}
    (hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ K))
    (hn : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ K, H s x ≠ 0)
    (hbase : ∀ x ∈ K, H 0 x = w) :
    ∃ v : E → ℝ, ContinuousOn v K ∧ ∀ x ∈ K,
      H 1 x = (‖H 1 x‖ : ℂ) * exp ((v x : ℂ) * I) := by
  let U (p : ℝ × E) := H p.1 p.2 / (‖H p.1 p.2‖:ℂ)
  have hden {s x} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ K) : (‖H s x‖:ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (hn s hs x hx)
  have hU : ContinuousOn U (Icc (0:ℝ) 1 ×ˢ K) :=
    hc.div (continuous_ofReal.comp_continuousOn hc.norm) (fun _ hp => hden hp.1 hp.2)
  have hu {s x} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ K) : ‖U (s,x)‖ = 1 := by
    simp [U, norm_div, abs_of_nonneg, div_self (norm_ne_zero_iff.mpr (hn s hs x hx))]
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hU) 1 zero_lt_one
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hNpos : (0:ℝ) < N := (one_div_pos.mpr hδ).trans hN
  have hmesh : 1/(N:ℝ) < δ := by
    apply (div_lt_iff₀ hNpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hN
  let s (i : ℕ) : ℝ := i/N
  have hs {i : ℕ} (hi : i ≤ N) : s i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hi)⟩
  have hc' {i : ℕ} (hi : i ≤ N) : ContinuousOn (fun x => U (s i,x)) K :=
    hU.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs hi,hx⟩)
  have step (i : ℕ) (hi : i+1 ≤ N) {x} (hx : x ∈ K) :
      U (s (i+1),x) / U (s i,x) ∈ slitPlane := by
    have hi' : i ≤ N := by omega
    have hn' : U (s i,x) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu (hs hi') hx]; norm_num)
    apply ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,div_sub_one hn',norm_div,hu (hs hi') hx,div_one,←dist_eq_norm]
    apply hclose _ ⟨hs hi,hx⟩ _ ⟨hs hi',hx⟩
    have hd : dist (s (i+1)) (s i) < δ := by
      rw [Real.dist_eq,show s (i+1) - s i = 1/N by dsimp [s]; push_cast; ring,
        abs_of_pos (one_div_pos.mpr hNpos)]
      exact hmesh
    simpa [Prod.dist_eq] using And.intro hd hδ
  have build (i : ℕ) : i ≤ N → ∃ v : E → ℝ, ContinuousOn v K ∧
      ∀ x ∈ K, exp ((v x : ℂ) * I) = U (s i,x) := by
    induction i with
    | zero =>
      intro _
      refine ⟨fun _ => arg w,continuousOn_const,fun x hx => ?_⟩
      have hw : (‖w‖:ℂ) ≠ 0 := by simpa [hbase x hx] using hden (s := 0) ⟨le_rfl,zero_le_one⟩ hx
      simp only [s,Nat.cast_zero,zero_div,U,hbase x hx]
      apply (eq_div_iff hw).mpr
      rw [mul_comm,norm_mul_exp_arg_mul_I]
    | succ i ih =>
      intro hi
      have hi' : i ≤ N := by omega
      obtain ⟨v,hv,he⟩ := ih hi'
      let q (x : E) := U (s (i+1),x) / U (s i,x)
      have hn' {x} (hx : x ∈ K) : U (s i,x) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu (hs hi') hx]; norm_num)
      have hq : ContinuousOn q K := (hc' hi).div (hc' hi') (fun _ hx => hn' hx)
      have ha : ContinuousOn (fun x => arg (q x)) K := fun x hx =>
        (continuousAt_arg (step i hi hx)).comp_continuousWithinAt (f := q) (hq x hx)
      refine ⟨fun x => v x + arg (q x),hv.add ha,fun x hx => ?_⟩
      have hqu : ‖q x‖ = 1 := by simp [q,norm_div,hu (hs hi) hx,hu (hs hi') hx]
      have hqe : exp ((arg (q x):ℂ)*I) = q x := by simpa [hqu] using norm_mul_exp_arg_mul_I (q x)
      rw [ofReal_add,add_mul,exp_add,he x hx,hqe]
      field_simp [q,hn' hx]
  obtain ⟨v,hv,he⟩ := build N le_rfl
  refine ⟨v,hv,fun x hx => ?_⟩
  have he' : exp ((v x:ℂ)*I) = U (1,x) := by simpa [s,div_self hNpos.ne'] using he x hx
  rw [he']
  dsimp [U]
  field_simp [hden (s:=1) ⟨zero_le_one,le_rfl⟩ hx]

/-- Signed crossing counts of two diameter paths agree if their nonvanishing
homotopy keeps the real parts of both endpoints away from zero. No conditions
on intermediate tangencies or finiteness of intermediate crossings are needed. -/
theorem segments_homotopy {H : ℝ → ℝ → ℂ} {a b : ℝ} {D₀ D₁ : ℤ}
    (hab : a ≤ b) (hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hn : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc a b, H s x ≠ 0)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, (H s a).re ≠ 0) (hb : ∀ s ∈ Icc (0:ℝ) 1, (H s b).re ≠ 0)
    (h₀ : Segments (H 0) a b D₀) (h₁ : Segments (H 1) a b D₁) : D₀ = D₁ := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc a b
  let c (t : ℝ) (p : ℝ × ℝ) := (t*p.1, (1-t)*a+t*p.2)
  have hcm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {p : ℝ×ℝ} (hp : p ∈ K) : c t p ∈ K := by
    refine ⟨⟨mul_nonneg ht.1 hp.1.1,(mul_le_mul_of_nonneg_left hp.1.2 ht.1).trans (by simpa using ht.2)⟩,?_,?_⟩
    · dsimp [c]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hp.2.1)]
    · dsimp [c]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hp.2.2), mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]
  have hcc : Continuous (Function.uncurry c) := by dsimp [Function.uncurry,c]; fun_prop
  obtain ⟨v,hv,phase⟩ := argument_of_contraction (K:=K) (H:=fun t p => Function.uncurry H (c t p))
    (w:=H 0 a) (isCompact_Icc.prod isCompact_Icc)
    (hc.comp hcc.continuousOn (fun _ hp => hcm hp.1 hp.2))
    (fun t ht p hp => hn _ (hcm ht hp).1 _ (hcm ht hp).2) (by simp [c])
  have ph (s x : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc a b) :
      H s x = (‖H s x‖:ℂ)*exp ((v (s,x):ℂ)*I) := by simpa [c] using phase (s,x) ⟨hs,hx⟩
  have side (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Lift (H s) (fun x => v (s,x)) a b :=
    ⟨hv.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩),
     fun x hx => ⟨hn s hs x hx,ph s x hs hx⟩⟩
  have edge (x : ℝ) (hx : x ∈ Icc a b) : Lift (fun s => H s x) (fun s => v (s,x)) 0 1 :=
    ⟨hv.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,hx⟩),
     fun s hs => ⟨hn s hs x hx,ph s x hs hx⟩⟩
  have ea := (Segments.regular zero_le_one le_rfl ha (.nil 1)).count (edge a ⟨le_rfl,hab⟩)
  have eb := (Segments.regular zero_le_one le_rfl hb (.nil 1)).count (edge b ⟨hab,le_rfl⟩)
  have e₀ := h₀.count (side 0 ⟨le_rfl,zero_le_one⟩)
  have e₁ := h₁.count (side 1 ⟨zero_le_one,le_rfl⟩)
  omega

/-- Invariance of the sums of one-sided charges at all actual projection zeros. -/
theorem charge_sums_homotopy {H : ℝ → ℝ → ℂ} {a b : ℝ} (S₀ S₁ : Finset ℝ)
    (hab : a ≤ b) (hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hn : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc a b, H s x ≠ 0)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, (H s a).re ≠ 0) (hb : ∀ s ∈ Icc (0:ℝ) 1, (H s b).re ≠ 0)
    (h₀ : ∀ x, x ∈ S₀ ↔ x ∈ Ioo a b ∧ (H 0 x).re = 0)
    (h₁ : ∀ x, x ∈ S₁ ↔ x ∈ Ioo a b ∧ (H 1 x).re = 0) :
    (∑ x ∈ S₀, crossingCharge (H 0) x) = ∑ x ∈ S₁, crossingCharge (H 1) x := by
  have cont (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContinuousOn (H s) (Icc a b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  exact segments_homotopy hab hc hn ha hb
    (segments_of_finite_zeros _ _ hab (cont _ h0) (hn _ h0) (ha _ h0) (hb _ h0) h₀)
    (segments_of_finite_zeros _ _ hab (cont _ h1) (hn _ h1) (ha _ h1) (hb _ h1) h₁)

end MixedLoewner.Crossings

namespace MixedLoewner.Analytic

/-- Analytic endpoint slices have the same number of upper roots, with
multiplicity, through any nonvanishing deformation of the upper semidisk
boundary. The intervening slices are only assumed continuous. -/
theorem upper_semidisk_count_homotopy {r : ℝ} (hr : 0 < r) {H : ℝ → ℂ → ℂ}
    (hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) r))
    (ha : ∀ s ∈ Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ = r → 0 ≤ z.im → H s z ≠ 0)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, ∀ x : ℝ, |x| ≤ r → H s x ≠ 0)
    (hf₀ : AnalyticOnNhd ℂ (H 0) (closedBall 0 r)) (hf₁ : AnalyticOnNhd ℂ (H 1) (closedBall 0 r))
    (hb₀ : ∀ z : ℂ, ‖z‖ = r → H 0 z ≠ 0) (hb₁ : ∀ z : ℂ, ‖z‖ = r → H 1 z ≠ 0) :
    upperSemidiskCount (H 0) r = upperSemidiskCount (H 1) r := by
  let G (s : ℝ) (z : ℂ) := H s (upperCollapse z)
  have co : ContinuousOn (Function.uncurry G) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) := by
    refine hc.comp (continuous_fst.prodMk (upperCollapse_cont.comp continuous_snd)).continuousOn ?_
    intro p hp
    refine ⟨hp.1,?_⟩
    have hnorm : ‖p.2‖ = r := by simpa [mem_sphere] using hp.2
    simpa [mem_closedBall] using (norm_upperCollapse_le p.2).trans hnorm.le
  have no (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : G s z ≠ 0 := by
    have hnorm : ‖z‖ = r := by simpa [mem_sphere] using hz
    rcases le_total 0 z.im with hi | hi
    · simpa [G,upperCollapse_of_nonneg hi] using ha s hs z hnorm hi
    · simpa [G,upperCollapse_of_nonpos hi] using hd s hs z.re ((abs_re_le_norm z).trans hnorm.le)
  have w₀ := upper_semidisk_winding hr hf₀ hb₀ (hd 0 ⟨le_rfl,zero_le_one⟩)
  have w₁ := upper_semidisk_winding hr hf₁ hb₁ (hd 1 ⟨zero_le_one,le_rfl⟩)
  exact_mod_cast circleWinding_unique ((circleWinding_iff_of_homotopy hr co no _).mp w₀) w₁

end MixedLoewner.Analytic
