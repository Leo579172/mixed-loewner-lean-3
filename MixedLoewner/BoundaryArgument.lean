import MixedLoewner.PhysicalCrossings

/-! # The argument of an analytic path above real boundary zeros

A real zero of multiplicity m changes the argument of the upper bypass
by exactly minus mπ in the limit. The proof removes the actual zeros on
the interval and takes the endpoint limits of a continuous argument. -/

noncomputable section
open Set Real Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

theorem Lift.increment_unique {f u v a b} (hab : a ≤ b)
    (h : Lift f u a b) (g : Lift f v a b) : u b - u a = v b - v a := by
  let p := 2 * π
  let diff := fun t => (u t - v t) / p
  have hd : ContinuousOn diff (Icc a b) := (h.cont.sub g.cont).div_const _
  have hz (t) (ht : t ∈ Icc a b) : ∃ n : ℤ, diff t = (n : ℝ) := by
    obtain ⟨hn,h1⟩ := h.phase t ht
    have h2 := (g.phase t ht).2
    have hnorm : (‖f t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
    have he : Circle.exp (u t) = Circle.exp (v t) :=
      Subtype.ext (mul_left_cancel₀ hnorm (h1.symm.trans h2))
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp he
    exact ⟨n,(div_eq_iff two_pi_pos.ne').mpr (by linarith)⟩
  let n := fun t => ⌊diff t⌋
  have hn {t} (ht : t ∈ Icc a b) : (n t : ℝ) = diff t := by
    obtain ⟨i,hi⟩ := hz t ht
    simp [n,hi]
  have hc : ContinuousOn n (Icc a b) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.mpr
      (hd.congr fun _ ht => hn ht)
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have ee := isPreconnected_Icc.constant hc hb ha
  have de : diff b = diff a := (hn hb).symm.trans ((congrArg ((↑) : ℤ → ℝ) ee).trans (hn ha))
  have := (div_left_inj' two_pi_pos.ne').mp de
  linarith

theorem Lift.mul {f g v u a b} (h : Lift f v a b) (j : Lift g u a b) :
    Lift (fun t => f t * g t) (fun t => v t + u t) a b := by
  refine ⟨h.cont.add j.cont,fun t ht => ⟨mul_ne_zero (h.phase t ht).1 (j.phase t ht).1,?_⟩⟩
  calc
    _ = _ := congrArg₂ (· * ·) (h.phase t ht).2 (j.phase t ht).2
    _ = _ := by simp only [norm_mul,Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add]; ring

theorem Lift.pow {f v a b} (h : Lift f v a b) (n : ℕ) :
    Lift (fun t => f t ^ n) (fun t => (n : ℝ) * v t) a b := by
  induction n with
  | zero => exact ⟨by simp; fun_prop,by simp⟩
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

theorem Lift.prod {ι : Type*} (T : Finset ι) {f : ι → ℝ → ℂ} {v : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ T, Lift (f i) (v i) a b) :
    Lift (fun t => ∏ i ∈ T, f i t) (fun t => ∑ i ∈ T, v i t) a b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨by simp; fun_prop,by simp⟩
  | insert i T hi ih =>
    simpa [Finset.prod_insert hi,Finset.sum_insert hi] using
      (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

private theorem lift_arg {g : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Icc a b, g t ∈ slitPlane) : Lift g (fun t => (g t).arg) a b :=
  ⟨fun t ht => (continuousAt_arg (h t ht)).comp_continuousWithinAt (hc t ht),
   fun t ht => ⟨slitPlane_ne_zero (h t ht),(norm_mul_exp_arg_mul_I _).symm⟩⟩

private theorem shifted_linear (x s a b : ℝ) (hs : 0 < s) :
    Lift (fun t : ℝ => (⟨t,s⟩ : ℂ) - (x:ℂ))
      (fun t : ℝ => ((⟨t,s⟩ : ℂ) - (x:ℂ)).arg) a b := by
  apply lift_arg
  · simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
  · intro t _
    exact Or.inr (by simpa using hs.ne' : ((⟨t,s⟩ : ℂ) - (x:ℂ)).im ≠ 0)

private theorem linear_end_limits {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun s : ℝ => ((⟨b,s⟩ : ℂ)-(x:ℂ)).arg - ((⟨a,s⟩ : ℂ)-(x:ℂ)).arg)
      (𝓝[>] 0) (𝓝 (-π)) := by
  have hc (t : ℝ) : Continuous (fun s : ℝ => (⟨t,s⟩ : ℂ)-(x:ℂ)) :=
    by simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
  have e (t : ℝ) : (⟨t,0⟩ : ℂ)-(x:ℂ) = ((t-x:ℝ):ℂ) := by apply Complex.ext <;> simp
  have right := (continuousAt_arg (Or.inl (by simpa using sub_pos.mpr hx.2) :
     ((b-x:ℝ):ℂ) ∈ slitPlane))
  have tr : Tendsto (fun s : ℝ => (⟨b,s⟩ : ℂ)-(x:ℂ)) (𝓝[>] 0) (𝓝 ((b-x:ℝ):ℂ)) := by
    rw [←e]; exact (hc b).continuousAt.continuousWithinAt
  have tl : Tendsto (fun s : ℝ => (⟨a,s⟩ : ℂ)-(x:ℂ)) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] ((a-x:ℝ):ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · rw [←e]; exact (hc a).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using (le_of_lt (show 0 < s from hs))
  have left := tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z:=((a-x:ℝ):ℂ)) (by simpa using sub_neg.mpr hx.1) (by simp)
  simpa only [Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr hx.2.le),zero_sub, Function.comp_def] using
    (right.tendsto.comp tr).sub (left.comp tl)


private theorem unit_on_shifts {g : ℂ → ℂ} {b : ℝ}
    (hc : ∀ t ∈ Icc 0 b, AnalyticAt ℂ g (t:ℂ)) (hn : ∀ t ∈ Icc 0 b, g (t:ℂ) ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ Icc 0 b, AnalyticAt ℂ g (⟨t,s⟩ : ℂ) ∧
      g (⟨t,s⟩ : ℂ) / g (t:ℂ) ∈ slitPlane := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  let z := fun p : ℝ × ℝ => (⟨p.2,p.1⟩ : ℂ)
  have cz : Continuous z := by dsimp [z]; simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
  have hzc : ContinuousAt (fun p : ℝ×ℝ => g (z p)) (0,t) :=
    (hc t ht).continuousAt.comp (f := z) (x := (0,t)) cz.continuousAt
  have htC : ContinuousAt (fun p : ℝ×ℝ => g (p.2:ℂ)) (0,t) :=
    (hc t ht).continuousAt.comp (f := fun p : ℝ×ℝ => (p.2:ℂ)) (x := (0,t)) (Complex.continuous_ofReal.comp continuous_snd).continuousAt
  have cq := hzc.div htC (hn t ht)
  have pos : g (z (0,t)) / g (t:ℂ) ∈ slitPlane := by
    change g (t:ℂ) / g (t:ℂ) ∈ slitPlane
    rw [div_self (hn t ht)]; exact one_mem_slitPlane
  exact ((cz.continuousAt.tendsto).eventually (hc t ht).eventually_analyticAt).and
    (cq (isOpen_slitPlane.mem_nhds pos))

/-- A family of lifts on the upper parallels, including its limiting
argument increment at a possibly singular real path. -/
theorem boundary_argument_family {f g : ℂ → ℂ} (T : Finset ℝ) (m : ℝ → ℕ)
    (ht : ∀ x ∈ T, x ∈ Ioo 0 (2*π))
    (hc : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ g (t:ℂ))
    (hn : ∀ t ∈ Icc 0 (2*π), g (t:ℂ) ≠ 0)
    (fac : ∀ z, f z = (∏ x ∈ T, (z-(x:ℂ)) ^ m x) * g z)
    : ∃ (v : ℝ → ℝ) (w : ℝ → ℝ → ℝ),
      Lift (fun t : ℝ => g (t:ℂ)) v 0 (2*π) ∧
      (∀ᶠ s : ℝ in 𝓝[>] 0, Lift (fun t : ℝ => f ⟨t,s⟩) (w s) 0 (2*π)) ∧
      Tendsto (fun s => w s (2*π) - w s 0) (𝓝[>] 0)
        (𝓝 (v (2*π) - v 0 - π * ∑ x ∈ T, (m x:ℝ))) := by
  let b := 2*π
  have baseC : ContinuousOn (fun t : ℝ => g (t:ℂ)) (Icc 0 b) := fun t ht =>
    ((hc t ht).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨v,hv⟩ := interval_argument two_pi_pos.le baseC hn
  let q := fun (s t : ℝ) => g (⟨t,s⟩ : ℂ) / g (t:ℂ)
  let A := fun (s t : ℝ) => ∑ x ∈ T, (m x : ℝ) * ((⟨t,s⟩ : ℂ)-(x:ℂ)).arg
  have uq := (unit_on_shifts hc hn).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  let w := fun (s t : ℝ) => A s t + ((q s t).arg + v t)
  refine ⟨v,w,hv,?_,?_⟩
  · filter_upwards [uq,self_mem_nhdsWithin] with s hs hp
    have sp : 0 < s := hp
    have cs : Continuous (fun t : ℝ => (⟨t,s⟩ : ℂ)) := by simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
    have qcont : ContinuousOn (q s) (Icc 0 b) :=
      (show ContinuousOn (fun t : ℝ => g (⟨t,s⟩ : ℂ)) (Icc 0 b) from fun t ht =>
        (((hs t ht).1.continuousAt).comp (f := fun r : ℝ => (⟨r,s⟩:ℂ)) cs.continuousAt).continuousWithinAt).div baseC hn
    have lq := lift_arg qcont (fun t h => (hs t h).2)
    have lp := Lift.prod T (fun x _ => (shifted_linear x s 0 b sp).pow (m x))
    have l := lp.mul (lq.mul hv)
    have lf : Lift (fun t : ℝ => f ⟨t,s⟩) (fun t => A s t + ((q s t).arg + v t)) 0 b := by
      refine ⟨l.cont,fun t h => ?_⟩
      have eq : f ⟨t,s⟩ = (∏ x ∈ T, ((⟨t,s⟩ : ℂ)-(x:ℂ)) ^ m x) * (q s t * g (t:ℂ)) := by
        rw [fac]; simp [q,div_mul_cancel₀ _ (hn t h)]
      rw [eq]; exact l.phase t h
    exact lf
  · have arg0 (t : ℝ) (h : t ∈ Icc 0 b) : Tendsto (fun s => (q s t).arg) (𝓝[>] 0) (𝓝 0) := by
      have cs : Continuous (fun s : ℝ => (⟨t,s⟩ : ℂ)) := by simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
      have cc : ContinuousAt (fun s => q s t) 0 :=
        ((hc t h).continuousAt.comp (f := fun s : ℝ => (⟨t,s⟩:ℂ)) cs.continuousAt).div_const _
      have e : q 0 t = 1 := div_self (hn t h)
      have hs := (continuousAt_arg one_mem_slitPlane).tendsto.comp ((e ▸ cc.tendsto).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
      simpa only [Function.comp_def,Complex.arg_one] using hs
    have lA : Tendsto (fun s => A s b - A s 0) (𝓝[>] 0)
        (𝓝 ((∑ x ∈ T, (m x:ℝ)) * (-π))) := by
      have ll := tendsto_finset_sum T (fun x hx =>
        (tendsto_const_nhds (x:=(m x:ℝ))).mul (linear_end_limits (ht x hx)))
      simpa only [A,Finset.sum_sub_distrib,← Finset.sum_mul,mul_sub] using ll
    have lim := (lA.add ((arg0 b ⟨two_pi_pos.le,le_rfl⟩).sub (arg0 0 ⟨le_rfl,two_pi_pos.le⟩))).add
      (tendsto_const_nhds (x:=v b-v 0))
    convert lim using 2
    · dsimp [w]; ring
    · ring

/-- The limiting loss of argument at a real zero of order m equals mπ. -/
theorem argument_after_removing_boundary_roots {f g : ℂ → ℂ} (T : Finset ℝ) (m : ℝ → ℕ)
    (ht : ∀ x ∈ T, x ∈ Ioo 0 (2*π))
    (hc : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ g (t:ℂ))
    (hn : ∀ t ∈ Icc 0 (2*π), g (t:ℂ) ≠ 0)
    (fac : ∀ z, f z = (∏ x ∈ T, (z-(x:ℂ)) ^ m x) * g z)
    {k : ℤ} (hw : ∀ᶠ s : ℝ in 𝓝[>] 0,
      MixedLoewner.Analytic.angularWinding (fun t : ℝ => f ⟨t,s⟩) k) :
    ∃ v, Lift (fun t : ℝ => g (t:ℂ)) v 0 (2*π) ∧
      v (2*π) - v 0 = π * (2*(k:ℝ) + ∑ x ∈ T, (m x : ℝ)) := by
  obtain ⟨v,w,hv,hs,hl⟩ := boundary_argument_family T m ht hc hn fac
  refine ⟨v,hv,?_⟩
  have eq : ∀ᶠ s : ℝ in 𝓝[>] 0, w s (2*π) - w s 0 = 2*π*(k:ℝ) := by
    filter_upwards [hs,hw] with s hh h
    obtain ⟨u,cu,pu,eu⟩ := h
    exact (hh.increment_unique two_pi_pos.le (⟨cu,pu⟩ : Lift _ u 0 (2*π))).trans eu
  have e := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (eq.mono fun _ h => h.symm))
  linarith

end MixedLoewner.Crossings
