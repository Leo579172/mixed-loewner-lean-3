import MixedLoewner.PuiseuxSheets

/-! # The polynomial input face from actual convergent Puiseux sheets

In y=b(t)+t^p v the sheets outside the chosen packet contribute nonzero
constants in the leading face. Every sheet whose earlier coefficients
agree with the center contributes exactly one linear factor v-a_i.
The normalized product extends analytically to t=0, with multiplicities.
-/
noncomputable section
open Polynomial Filter Complex Function
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

def centerSum (c : ℕ → ℂ) (p : ℕ) (t : ℂ) := ∑ j ∈ Finset.range p, t^j * c j

def tailAt (h : ℂ → ℂ) (k : ℕ) : ℂ → ℂ := (swap dslope (0:ℂ))^[k] h

theorem tailAt_series {h : ℂ → ℂ} {A : FormalMultilinearSeries ℂ ℂ ℂ}
    (hh : HasFPowerSeriesAt h A 0) (k : ℕ) :
    HasFPowerSeriesAt (tailAt h k) (FormalMultilinearSeries.fslope^[k] A) 0 :=
  hh.has_fpower_series_iterate_dslope_fslope k

theorem tailAt_zero {h : ℂ → ℂ} {A : FormalMultilinearSeries ℂ ℂ ℂ}
    (hh : HasFPowerSeriesAt h A 0) (k : ℕ) : tailAt h k 0 = A.coeff k := by
  have h := (tailAt_series hh k).coeff_zero (1 : Fin 0 → ℂ)
  change (FormalMultilinearSeries.fslope^[k] A).coeff 0 = _ at h
  simpa [FormalMultilinearSeries.coeff_iterate_fslope] using h.symm

theorem prefix_tailAt {h : ℂ → ℂ} {A : FormalMultilinearSeries ℂ ℂ ℂ}
    (hh : HasFPowerSeriesAt h A 0) (p : ℕ) (t : ℂ) :
    h t = centerSum A.coeff p t + t^p * tailAt h p t := by
  induction p with
  | zero => simp [centerSum,tailAt]
  | succ k ih =>
    have hd := sub_smul_dslope (tailAt h k) (0:ℂ) t
    simp only [sub_zero,smul_eq_mul,tailAt_zero hh] at hd
    have he : tailAt h (k+1) = dslope (tailAt h k) 0 :=
      Function.iterate_succ_apply' _ k h
    simp only [he,centerSum,Finset.sum_range_succ,pow_succ] at ih ⊢
    linear_combination ih - t^k * hd

def contact (a b : ℕ → ℂ) (p : ℕ) : ℕ :=
  if h : ∃ j, j < p ∧ a j ≠ b j then Nat.find h else p

theorem contact_le (a b : ℕ → ℂ) (p : ℕ) : contact a b p ≤ p := by
  classical
  unfold contact
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

theorem agree_before {a b : ℕ → ℂ} {p j : ℕ} (hj : j < contact a b p) : a j = b j := by
  classical
  unfold contact at hj
  split_ifs at hj with h
  · exact Classical.byContradiction fun hn => Nat.find_min h hj ⟨hj.trans (Nat.find_spec h).1,hn⟩
  · exact Classical.byContradiction fun hn => h ⟨j,hj,hn⟩

theorem differ_at_contact {a b : ℕ → ℂ} {p : ℕ} (h : contact a b p < p) :
    a (contact a b p) ≠ b (contact a b p) := by
  classical
  unfold contact at h ⊢
  split_ifs at h ⊢ with he
  · exact (Nat.find_spec he).2
  · omega

/-- The normalized factor for a single sheet whose first contact with the center
is k, with k=p if all the coefficients below p agree. -/
def normalizedFactor (h : ℂ → ℂ) (b : ℕ → ℂ) (p k : ℕ) (x : ℂ × ℂ) : ℂ :=
  x.1^(p-k)*x.2 + centerSum (fun j => b (k+j)) (p-k) x.1 - tailAt h k x.1

theorem factor_identity {h : ℂ → ℂ} {A : FormalMultilinearSeries ℂ ℂ ℂ}
    (hh : HasFPowerSeriesAt h A 0) (b : ℕ → ℂ) (p : ℕ) (t v : ℂ) :
    let k := contact A.coeff b p
    centerSum b p t + t^p*v - h t = t^k * normalizedFactor h b p k (t,v) := by
  let k := contact A.coeff b p
  have hkp : k ≤ p := contact_le _ _ _
  have he : k+(p-k)=p := by omega
  have hprefix : centerSum A.coeff k t = centerSum b k t :=
    Finset.sum_congr rfl fun j hj => by rw [agree_before (a := A.coeff) (b := b) (p := p) (Finset.mem_range.mp hj)]
  have hp : centerSum b p t = centerSum b k t + t^k * centerSum (fun j => b (k+j)) (p-k) t := by
    unfold centerSum
    conv_lhs => rw [←he,Finset.sum_range_add]
    simp only [Finset.mul_sum,pow_add,mul_assoc]
  have hd := prefix_tailAt hh k t
  rw [hprefix] at hd
  change _ = t^k * normalizedFactor h b p k (t,v)
  simp only [normalizedFactor, hp, hd]
  rw [show t^p = t^k*t^(p-k) by rw [←pow_add,he]]
  ring

theorem normalizedFactor_zero {h : ℂ → ℂ} {A : FormalMultilinearSeries ℂ ℂ ℂ}
    (hh : HasFPowerSeriesAt h A 0) (b : ℕ → ℂ) (p : ℕ) (v : ℂ) :
    let k := contact A.coeff b p
    normalizedFactor h b p k (0,v) =
      if k=p then v-A.coeff p else b k-A.coeff k := by
  let k := contact A.coeff b p
  change normalizedFactor h b p k (0,v) = _
  by_cases he : k=p
  · change normalizedFactor h b p k (0,v) = if k=p then _ else _
    simp [normalizedFactor,he,centerSum,tailAt_zero hh]
  · have hkp : k < p := lt_of_le_of_ne (contact_le _ _ _) he
    have hpos : p-k ≠ 0 := by omega
    have hp : centerSum (fun j => b (k+j)) (p-k) 0 = b k := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      simp [centerSum,hm,Finset.sum_range_succ',pow_succ]
    change normalizedFactor h b p k (0,v) = if k=p then _ else _
    simp [normalizedFactor,he,zero_pow hpos,hp,tailAt_zero hh]
    rfl

theorem normalizedFactor_analytic {h : ℂ → ℂ} {A : FormalMultilinearSeries ℂ ℂ ℂ}
    (hh : HasFPowerSeriesAt h A 0) (b : ℕ → ℂ) (p k : ℕ) (v : ℂ) :
    AnalyticAt ℂ (normalizedFactor h b p k) (0,v) := by
  apply AnalyticAt.sub
  · apply AnalyticAt.add ((analyticAt_fst.pow _).mul analyticAt_snd)
    exact (Finset.range (p-k)).analyticAt_sum fun j _ => (analyticAt_fst.pow j).mul analyticAt_const
  · exact (tailAt_series hh k).analyticAt.comp_of_eq analyticAt_fst rfl

variable {f : ℂ → ℂ[X]} {n : ℕ}

def System.contactPacket (S : System f n) (b : ℕ → ℂ) (p : ℕ) : Finset (Fin S.sheets.length) :=
  Finset.univ.filter (fun i => contact (S.coefficients i) b p = p)

def System.outsideConstant (S : System f n) (b : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i => ¬ contact (S.coefficients i) b p = p),
    (b (contact (S.coefficients i) b p) - S.coefficients i (contact (S.coefficients i) b p))

def System.contactFace (S : System f n) (b : ℕ → ℂ) (p : ℕ) : ℂ[X] :=
  C (S.outsideConstant b p) * ∏ i ∈ S.contactPacket b p, (X - C (S.coefficients i p))

def System.chart (S : System f n) (b : ℕ → ℂ) (p : ℕ) (x : ℂ × ℂ) : ℂ :=
  ∏ i : Fin S.sheets.length, normalizedFactor (S.sheets.get i) b p
    (contact (S.coefficients i) b p) x

theorem System.outsideConstant_ne (S : System f n) (b : ℕ → ℂ) (p : ℕ) :
    S.outsideConstant b p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hlt := lt_of_le_of_ne (contact_le (S.coefficients i) b p) (Finset.mem_filter.mp hi).2
  exact sub_ne_zero.mpr (differ_at_contact hlt).symm

theorem System.contactFace_degree (S : System f n) (b : ℕ → ℂ) (p : ℕ) :
    (S.contactFace b p).natDegree = (S.contactPacket b p).card := by
  rw [System.contactFace,natDegree_C_mul (S.outsideConstant_ne b p),natDegree_prod]
  · simp
  · exact fun i _ => (monic_X_sub_C _).ne_zero

theorem System.chart_specialization (S : System f n) (b : ℕ → ℂ) (p : ℕ) (v : ℂ) :
    S.chart b p (0,v) = (S.contactFace b p).eval v := by
  simp only [System.chart,System.coefficients,normalizedFactor_zero (S.convergent _),
    System.contactFace,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  rw [Finset.prod_ite]
  exact mul_comm _ _

theorem System.chart_analytic (S : System f n) (b : ℕ → ℂ) (p : ℕ) (v : ℂ) :
    AnalyticAt ℂ (S.chart b p) (0,v) :=
  Finset.univ.analyticAt_prod fun i _ => normalizedFactor_analytic (S.convergent i) _ _ _ _

/-- Exact normalization on an entire germ of parameter slices, uniformly as
an identity for all v. Its central specialization has degree precisely the
number of the sheets that share the prefix b below p. -/
theorem System.chart_identity (S : System f n) (b : ℕ → ℂ) (p : ℕ) :
    ∀ᶠ t in 𝓝 0, ∀ v : ℂ,
      (f (t^S.ramification)).eval (centerSum b p t + t^p * v) =
        t^(∑ i : Fin S.sheets.length, contact (S.coefficients i) b p) * S.chart b p (t,v) := by
  filter_upwards [S.factors] with t ht
  intro v
  rw [ht]
  have hprod (w : ℂ) : (RamifiedFactorization.splitPolynomial S.sheets t).eval w =
      ∏ i : Fin S.sheets.length, (w-S.sheets.get i t) := by
    unfold RamifiedFactorization.splitPolynomial
    conv_lhs => rw [← List.ofFn_get S.sheets,List.map_ofFn,List.prod_ofFn]
    simp [eval_prod,Function.comp_def]
  rw [hprod]
  calc
    _ = ∏ i : Fin S.sheets.length, (t^contact (S.coefficients i) b p *
        normalizedFactor (S.sheets.get i) b p (contact (S.coefficients i) b p) (t,v)) :=
      Finset.prod_congr rfl fun i _ => factor_identity (S.convergent i) b p t v
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]; rfl

end MixedLoewner.PuiseuxSheets
