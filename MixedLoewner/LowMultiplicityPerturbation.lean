import MixedLoewner.KernelJetPerturbation

/-! # The output-preserving split at a low-multiplicity input zero

The finite perturbation uses analytic solutions with monomial initial jets.
It preserves the differential output exactly, tends smoothly to the input,
and has the prescribed polynomial as its actual rescaled analytic profile.
-/
noncomputable section
open Filter Set Polynomial Finset
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant

private theorem monic_eval_split {m : ℕ} {E : ℝ[X]} (hm : E.Monic) (hd : E.natDegree=m) (u : ℝ) :
    E.eval u=u^m+∑ j : Fin m, E.coeff j.val*u^j.val := by
  rw [eval_eq_sum_range,hd,Finset.sum_range_succ,←Fin.sum_univ_eq_sum_range]
  rw [←hd,coeff_natDegree,hm.leadingCoeff,one_mul,hd]
  ring

/-- A genuine family splitting any multiplicity m≤k along a prescribed
monic degree-m polynomial. Joint analyticity includes the parameter zero,
so every derivative on a compact real subinterval converges to that of g.
The separate scaled profile is analytic at every finite rescaled point. -/
theorem exists_low_multiplicity_kernel_split {k m : ℕ} (hmk : m≤k)
    {A : Row} (monic : A 0 0=1) (regular : RegularAt A 0) (bounded : Bounded A k)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A))
    {g : ℝ→ℝ} (hg : ∀ x, AnalyticAt ℝ g x) {c : ℝ}
    (low : ∀ j<m, iteratedDeriv j g 0=0)
    (top : iteratedDeriv m g 0=c*(m.factorial:ℝ))
    (E : ℝ[X]) (hE : E.Monic) (degree : E.natDegree=m) :
    ∃ (f : ℝ→ℝ→ℝ) (G : ℝ×ℝ→ℝ),
      (∀ ε x, AnalyticAt ℝ (f ε) x) ∧
      (∀ p : ℝ×ℝ, AnalyticAt ℝ (fun q : ℝ×ℝ=>f q.1 q.2) p) ∧
      (∀ ε, applyRow k A (f ε)=applyRow k A g) ∧
      (∀ x, AnalyticAt ℝ (fun p : ℝ×ℝ=>f p.1 p.2) (0,x) ∧ f 0 x=g x) ∧
      ∀ u : ℝ, AnalyticAt ℝ G (0,u) ∧ G (0,u)=c*E.eval u ∧
        ∀ᶠ p : ℝ×ℝ in 𝓝 (0,u), f p.1 (p.1*p.2)=p.1^m*G p := by
  obtain ⟨ψ,R,hψ,kernel,hR,shape⟩ := kernel_monomial_interpolants monic regular bounded dimension
  let ix : Fin m → Fin k := fun j => ⟨j.val,j.isLt.trans_le hmk⟩
  let basis : Fin m → analyticKernel k A := fun j => ⟨ψ (ix j),hψ (ix j),kernel (ix j)⟩
  let shift := fun ε : ℝ => c • ∑ j : Fin m, (E.coeff j.val*ε^(m-j.val)) • basis j
  let f := fun ε : ℝ => g+(shift ε).val
  have formula (ε x : ℝ) : f ε x=g x+c*∑ j : Fin m, E.coeff j.val*ε^(m-j.val)*ψ (ix j) x := by
    simp [f,shift,basis,Pi.smul_apply,smul_eq_mul]
  have powAna : AnalyticAt ℝ (fun x : ℝ=>c*x^m) 0 := analyticAt_const.mul (analyticAt_id.pow m)
  have jets (j : ℕ) (hj : j<m+1) : iteratedDeriv j (g-(fun x : ℝ=>c*x^m)) 0=0 := by
    rw [iteratedDeriv_sub (hg 0).contDiffAt powAna.contDiffAt,
      iteratedDeriv_const_mul (analyticAt_id.pow m).contDiffAt,monomial_initial_jet]
    by_cases eq : j=m
    · subst j
      rw [if_pos rfl,top,sub_self]
    · rw [if_neg eq,low j (by omega),mul_zero,sub_self]
  obtain ⟨S,hS,_,remainder⟩ := analytic_power_factor ((hg 0).sub powAna) (m+1) jets
  have gshape : g=ᶠ[𝓝 0] fun x=>c*x^m+x^(m+1)*S x := by
    filter_upwards [remainder] with x hx
    change g x-c*x^m=x^(m+1)*S x at hx
    linarith
  let G := fun p : ℝ×ℝ => c*p.2^m+p.1*p.2^(m+1)*S (p.1*p.2)+
    c*∑ j : Fin m, E.coeff j.val*(p.2^j.val+p.1^(k-j.val)*p.2^k*R (ix j) (p.1*p.2))
  have joint (p : ℝ×ℝ) : AnalyticAt ℝ (fun p : ℝ×ℝ=>f p.1 p.2) p := by
    simp_rw [formula]
    apply (hg p.2).comp_of_eq analyticAt_snd rfl |>.add
    apply analyticAt_const.mul
    apply Finset.analyticAt_sum
    intro j hj
    exact (analyticAt_const.mul (analyticAt_fst.pow _)).mul
      ((hψ (ix j) p.2).comp_of_eq analyticAt_snd rfl)
  refine ⟨f,G,fun ε x=>(hg x).add ((shift ε).property.1 x),joint,?_,?_,?_⟩
  · intro ε
    change applyRow k A (g+(shift ε).val)=_
    rw [applyRow_input_add k A hg (shift ε).property.1,(shift ε).property.2,add_zero]
  · intro x
    refine ⟨joint (0,x),?_⟩
    rw [formula]
    have vanish : (∑ j : Fin m, E.coeff j.val*(0:ℝ)^(m-j.val)*ψ (ix j) x)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [zero_pow (Nat.sub_pos_of_lt j.isLt).ne',mul_zero,zero_mul]
    rw [vanish,mul_zero,add_zero]
  · intro u
    have prod : AnalyticAt ℝ (fun p : ℝ×ℝ=>p.1*p.2) (0,u) := analyticAt_fst.mul analyticAt_snd
    have prod0 : (0:ℝ)*u=0 := zero_mul _
    have gs : AnalyticAt ℝ (fun p : ℝ×ℝ=>S (p.1*p.2)) (0,u) := hS.comp_of_eq prod prod0
    have gr (j : Fin m) : AnalyticAt ℝ (fun p : ℝ×ℝ=>R (ix j) (p.1*p.2)) (0,u) :=
      (hR (ix j)).comp_of_eq prod prod0
    refine ⟨?_,?_,?_⟩
    · exact ((analyticAt_const.mul (analyticAt_snd.pow _)).add
        ((analyticAt_fst.mul (analyticAt_snd.pow _)).mul gs)).add
        (analyticAt_const.mul (Finset.analyticAt_sum _ fun j _=>analyticAt_const.mul
          ((analyticAt_snd.pow _).add (((analyticAt_fst.pow _).mul (analyticAt_snd.pow _)).mul (gr j)))))
    · have zero (j : Fin m) : (0:ℝ)^(k-j.val)=0 := zero_pow (by have := j.isLt; omega)
      simp [G,zero,monic_eval_split hE degree,mul_add]
    · have tend : Tendsto (fun p : ℝ×ℝ=>p.1*p.2) (𝓝 (0,u)) (𝓝 0) := by simpa only [zero_mul] using prod.continuousAt.tendsto
      filter_upwards [tend.eventually gshape,tend.eventually (eventually_all.mpr fun j : Fin m=>shape (ix j))]
        with p hgval hψval
      rw [formula,hgval]
      simp only [G,Finset.mul_sum]
      have terms (j : Fin m) :
          c*(E.coeff j.val*p.1^(m-j.val)*ψ (ix j) (p.1*p.2)) =
          p.1^m*(c*(E.coeff j.val*(p.2^j.val+p.1^(k-j.val)*p.2^k*R (ix j) (p.1*p.2)))) := by
        rw [hψval j]
        have first : p.1^(m-j.val)*p.1^j.val=p.1^m := by rw [←pow_add,Nat.sub_add_cancel j.isLt.le]
        have second : p.1^(m-j.val)*p.1^k=p.1^m*p.1^(k-j.val) := by
          rw [←pow_add,←pow_add]
          congr 1
          have := j.isLt
          omega
        simp only [ix,mul_pow]
        linear_combination c*E.coeff j.val*p.2^j.val*first+
          c*E.coeff j.val*p.2^k*R (ix j) (p.1*p.2)*second
      simp_rw [terms]
      simp only [mul_pow,pow_succ,mul_add,Finset.mul_sum]
      ring

end MixedLoewner.AngularSubresultant
