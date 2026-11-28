import MixedLoewner.Shear
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The first comparison on the logarithmic radial coordinate

With x=exp(u), the weighted Euler derivative x∂x becomes ∂u. Differentiating
the normalized cofactor chart in u and v gives the exact scaling identity
from which the first shear limit follows. -/

noncomputable section
open Complex Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

/-- The plane point x=exp u, y=B(u)+x^p v. -/
def chartPoint (B : ℝ → ℝ) (p u v : ℝ) : ℂ :=
  Real.exp u • (1:ℂ) + (B u + Real.exp (p*u)*v) • I

/-- An exact identity for a profile F(chart)=exp(q u)G(u,v). The equalities
of germs are required only along the two coordinate lines through (u,v). -/
theorem cofactor_euler_profile (B : ℝ → ℝ) (p q u v b' : ℝ)
    (F : ℂ → ℝ) (G : ℝ → ℝ → ℝ)
    (hF : DifferentiableAt ℝ F (chartPoint B p u v))
    (hB : HasDerivAt B (Real.exp u*b') u)
    (hu : DifferentiableAt ℝ (fun a => G a v) u) (hv : DifferentiableAt ℝ (G u) v)
    (hru : (fun a => F (chartPoint B p a v)) =ᶠ[𝓝 u] fun a => Real.exp (q*a)*G a v)
    (hrv : (fun a => F (chartPoint B p u a)) =ᶠ[𝓝 v] fun a => Real.exp (q*u)*G u a) :
    (Real.exp u/Real.exp (q*u)) * fderiv ℝ F (chartPoint B p u v) (shearDirection b') =
      q*G u v + deriv (fun a => G a v) u - p*v*deriv (G u) v := by
  let D := fderiv ℝ F (chartPoint B p u v)
  have hex (c : ℝ) : HasDerivAt (fun a => Real.exp (c*a)) (Real.exp (c*u)*c) u := by
    simpa using ((hasDerivAt_id u).const_mul c).exp
  have hcu : HasDerivAt (fun a => chartPoint B p a v)
      (Real.exp u • (1:ℂ) + (Real.exp u*b' + Real.exp (p*u)*p*v) • I) u :=
    ((Real.hasDerivAt_exp u).smul_const (1:ℂ)).add
      ((hB.add ((hex p).mul_const v)).smul_const I)
  have hcv : HasDerivAt (fun a => chartPoint B p u a) (Real.exp (p*u) • I) v := by
    have lin : HasDerivAt (fun a : ℝ => B u + Real.exp (p*u)*a) (Real.exp (p*u)) v := by
      simpa using ((hasDerivAt_id v).const_mul (Real.exp (p*u))).const_add (B u)
    exact (lin.smul_const I).const_add _
  have eqU := (hF.hasFDerivAt.comp_hasDerivAt u hcu).unique
    (((hex q).mul hu.hasDerivAt).congr_of_eventuallyEq hru)
  have eqV := (hF.hasFDerivAt.comp_hasDerivAt v hcv).unique
    ((hv.hasDerivAt.const_mul _).congr_of_eventuallyEq hrv)
  change D (_ • (1:ℂ) + _ • I) = _ at eqU
  change D (_ • I) = _ at eqV
  simp only [map_add,map_smul,smul_eq_mul] at eqU eqV
  change (Real.exp u / Real.exp (q*u)) * D (1+b' • I) = _
  simp only [map_add,map_smul,smul_eq_mul]
  field_simp
  linear_combination eqU - p*v*eqV

/-- A jointly analytic extension in τ=exp(δu), with δ>0, justifies both
differentiations in the first-comparison profile. -/
theorem ramified_profile_jet {g : ℝ × ℝ → ℝ} {δ v : ℝ} (hδ : 0 < δ)
    (hg : AnalyticAt ℝ g (0,v)) :
    let G (u a : ℝ) := g (Real.exp (δ*u), a)
    Tendsto (fun u => G u v) atBot (𝓝 (g (0,v))) ∧
    Tendsto (fun u => deriv (fun a => G a v) u) atBot (𝓝 0) ∧
    Tendsto (fun u => deriv (G u) v) atBot (𝓝 (fderiv ℝ g (0,v) (0,1))) ∧
    ∀ᶠ u in atBot, DifferentiableAt ℝ (fun a => G a v) u ∧ DifferentiableAt ℝ (G u) v := by
  let τ (u : ℝ) := Real.exp (δ*u)
  have hτ : Tendsto τ atBot (𝓝 0) := Real.tendsto_exp_atBot.comp (by
    simpa [mul_comm] using tendsto_id.atBot_mul_const hδ)
  have hpair := hτ.prodMk_nhds (tendsto_const_nhds (x := v))
  let D (u : ℝ) := fderiv ℝ g (τ u,v)
  have hlim (b : ℝ × ℝ) : Tendsto (fun u => D u b) atBot (𝓝 (fderiv ℝ g (0,v) b)) :=
    ((ContinuousLinearMap.apply ℝ ℝ b).continuous.continuousAt.tendsto.comp
      hg.fderiv.continuousAt.tendsto).comp hpair
  have hnear := hpair.eventually hg.eventually_analyticAt
  have sets : ∀ᶠ u in atBot,
      HasDerivAt (fun t => g (τ t,v)) ((τ u*δ)*D u (1,0)) u ∧
      HasDerivAt (fun a => g (τ u,a)) (D u (0,1)) v := by
    filter_upwards [hnear] with u hu
    have hrad : HasDerivAt τ (τ u*δ) u := by simpa [τ] using ((hasDerivAt_id u).const_mul δ).exp
    have h₁ := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u (hrad.prodMk (hasDerivAt_const u v))
    have h₂ := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v (τ u)).prodMk (hasDerivAt_id v))
    have he : (τ u*δ, (0:ℝ)) = (τ u*δ) • ((1,0) : ℝ × ℝ) := by simp
    exact ⟨by simpa only [he,map_smul,smul_eq_mul] using h₁,h₂⟩
  refine ⟨hg.continuousAt.tendsto.comp hpair, ?_, ?_,
    sets.mono (fun _ h => ⟨h.1.differentiableAt,h.2.differentiableAt⟩)⟩
  · apply Tendsto.congr' (sets.mono (fun _ h => h.1.deriv.symm))
    simpa only [zero_mul] using (hτ.mul_const δ).mul (hlim (1,0))
  · exact (hlim (0,1)).congr' (sets.mono fun _ h => h.2.deriv.symm)

/-- F1 at a fixed real angle. The supplied cofactor profiles are normalized
before differentiation. Their angular and Euler derivatives have the stated
limits, as follows for any joint analytic ramified extension from the previous
theorem. The data here allow a cofactor to vanish at the angle. -/
theorem firstShear_limit {d : ℕ} (c w : Fin d → ℝ) (hw : ∑ i, w i = 1)
    (B b' : ℝ → ℝ) (p q v J P : ℝ) (F : ℂ → ℝ) (G : Fin d → ℝ → ℝ → ℝ)
    (hb : Tendsto b' atBot (𝓝 0))
    (hp : Tendsto (fun u => characteristicH c F (chartPoint B p u v) / Real.exp ((q-p)*u))
      atBot (𝓝 P))
    (hg : ∀ i, Tendsto (fun u => G i u v) atBot (𝓝 J) ∧
      Tendsto (fun u => deriv (fun a => G i a v) u) atBot (𝓝 0) ∧
      Tendsto (fun u => deriv (G i u) v) atBot (𝓝 P))
    (hchart : ∀ᶠ u in atBot,
      AnalyticAt ℝ F (chartPoint B p u v) ∧ HasDerivAt B (Real.exp u*b' u) u ∧
      ∀ i, DifferentiableAt ℝ (fun a => G i a v) u ∧ DifferentiableAt ℝ (G i u) v ∧
      (fun a => cofactor c i F (chartPoint B p a v)) =ᶠ[𝓝 u] (fun a => Real.exp (q*a)*G i a v) ∧
      (fun a => cofactor c i F (chartPoint B p u a)) =ᶠ[𝓝 v] (fun a => Real.exp (q*u)*G i u a)) :
    Tendsto (fun u => (Real.exp u/Real.exp (q*u)) *
      (characteristicY c w F (chartPoint B p u v) +
       b' u * characteristicH c F (chartPoint B p u v) * (∑ i, w i/(1+c i*b' u))) +
       p*v*(characteristicH c F (chartPoint B p u v) / Real.exp ((q-p)*u)))
    atBot (𝓝 (q*J)) := by
  have hden (i : Fin d) : Tendsto (fun u => 1+c i*b' u) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hb.const_mul (c i))
  have hW (i : Fin d) : Tendsto (fun u => w i/(1+c i*b' u)) atBot (𝓝 (w i)) := by
    simpa using (tendsto_const_nhds (x := w i)).div (hden i) one_ne_zero
  let S (i : Fin d) (u : ℝ) := (w i/(1+c i*b' u)) *
    (q*G i u v + deriv (fun a => G i a v) u - p*v*deriv (G i u) v)
  have hS (i : Fin d) : Tendsto (S i) atBot (𝓝 (w i*(q*J-p*v*P))) := by
    obtain ⟨hval,hu,hv⟩ := hg i
    simpa only [S,add_zero] using (hW i).mul (((hval.const_mul q).add hu).sub (hv.const_mul (p*v)))
  have hsum := tendsto_finset_sum Finset.univ (fun i _ => hS i)
  have hh := hsum.add (hp.const_mul (p*v))
  have ht : (∑ i, w i*(q*J-p*v*P)) + p*v*P = q*J := by rw [← Finset.sum_mul,hw]; ring
  rw [ht] at hh
  apply hh.congr'
  have hn := eventually_all.mpr (fun i => (hden i).eventually_ne one_ne_zero)
  filter_upwards [hchart,hn] with u h hn
  obtain ⟨hf,hB,hi⟩ := h
  rw [characteristicY_shear c w hf _ hn, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hu,hv,hru,hrv⟩ := hi i
  have hco := cofactor_euler_profile B p q u v (b' u) (cofactor c i F) (G i)
    (cofactor_analyticAt c i hf).differentiableAt hB hu hv hru hrv
  dsimp only [S]
  rw [← hco]
  ring

private theorem cofactor_transverse_profile (B : ℝ → ℝ) (p q u v : ℝ)
    (F : ℂ → ℝ) (G : ℝ → ℝ → ℝ)
    (hF : DifferentiableAt ℝ F (chartPoint B p u v))
    (hv : DifferentiableAt ℝ (G u) v)
    (hrv : (fun a => F (chartPoint B p u a)) =ᶠ[𝓝 v] fun a => Real.exp (q*u)*G u a) :
    (Real.exp (p*u)/Real.exp (q*u)) * fderiv ℝ F (chartPoint B p u v) I = deriv (G u) v := by
  have hcv : HasDerivAt (fun a => chartPoint B p u a) (Real.exp (p*u) • I) v := by
    have lin : HasDerivAt (fun a : ℝ => B u + Real.exp (p*u)*a) (Real.exp (p*u)) v := by
      simpa using ((hasDerivAt_id v).const_mul (Real.exp (p*u))).const_add (B u)
    exact (lin.smul_const I).const_add _
  have eqV := (hF.hasFDerivAt.comp_hasDerivAt v hcv).unique ((hv.hasDerivAt.const_mul _).congr_of_eventuallyEq hrv)
  simp only [map_smul, smul_eq_mul] at eqV
  field_simp
  linear_combination eqV

private theorem projected_identity {d : ℕ} (c : Fin d → ℝ) (i : Fin d) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) (b' : ℝ) :
    characteristicH c F z = (1+c i*b') * fderiv ℝ (cofactor c i F) z I -
      c i * fderiv ℝ (cofactor c i F) z (shearDirection b') := by
  rw [← cofactor_characteristic_equation c i hf]
  have he : transDirection (c i) = -(c i) • (1 : ℂ) + I := by simp [transDirection,Complex.real_smul]
  rw [he,shearDirection]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

/-- F1 directly from analytic extensions of the normalized cofactors.
The projected field limit itself follows from the characteristic equation
when p>1. The analytic extension is required locally at the specified angle. -/
theorem firstShear_of_ramified_cofactors {d : ℕ} (hd : 0 < d) (c w : Fin d → ℝ) (hw : ∑ i, w i = 1)
    (B b' : ℝ → ℝ) {δ p : ℝ} (hδ : 0 < δ) (hlarge : 1 < p) (q v J P : ℝ)
    (F : ℂ → ℝ) (g : Fin d → ℝ × ℝ → ℝ) (hb : Tendsto b' atBot (𝓝 0))
    (han : ∀ i, AnalyticAt ℝ (g i) (0,v))
    (hJ : ∀ i, g i (0,v) = J) (hP : ∀ i, fderiv ℝ (g i) (0,v) (0,1) = P)
    (hfit : ∀ᶠ u in atBot,
      AnalyticAt ℝ F (chartPoint B p u v) ∧ HasDerivAt B (Real.exp u*b' u) u ∧
      ∀ i, (fun a : ℝ × ℝ => cofactor c i F (chartPoint B p a.1 a.2)) =ᶠ[𝓝 (u,v)]
        (fun a => Real.exp (q*a.1)*g i (Real.exp (δ*a.1),a.2))) :
    Tendsto (fun u => characteristicH c F (chartPoint B p u v) / Real.exp ((q-p)*u)) atBot (𝓝 P) ∧
    Tendsto (fun u => (Real.exp u/Real.exp (q*u)) *
      (characteristicY c w F (chartPoint B p u v) +
       b' u * characteristicH c F (chartPoint B p u v) * (∑ i, w i/(1+c i*b' u))) +
       p*v*(characteristicH c F (chartPoint B p u v) / Real.exp ((q-p)*u)))
    atBot (𝓝 (q*J)) := by
  let G (i : Fin d) (u a : ℝ) := g i (Real.exp (δ*u),a)
  have hj (i : Fin d) := ramified_profile_jet hδ (han i)
  have limits (i : Fin d) : Tendsto (fun u => G i u v) atBot (𝓝 J) ∧
      Tendsto (fun u => deriv (fun a => G i a v) u) atBot (𝓝 0) ∧
      Tendsto (fun u => deriv (G i u) v) atBot (𝓝 P) :=
    ⟨hJ i ▸ (hj i).1,(hj i).2.1,hP i ▸ (hj i).2.2.1⟩
  have hnear := eventually_all.mpr (fun i => (hj i).2.2.2)
  have hchart : ∀ᶠ u in atBot,
      AnalyticAt ℝ F (chartPoint B p u v) ∧ HasDerivAt B (Real.exp u*b' u) u ∧
      ∀ i, DifferentiableAt ℝ (fun a => G i a v) u ∧ DifferentiableAt ℝ (G i u) v ∧
      (fun a => cofactor c i F (chartPoint B p a v)) =ᶠ[𝓝 u] (fun a => Real.exp (q*a)*G i a v) ∧
      (fun a => cofactor c i F (chartPoint B p u a)) =ᶠ[𝓝 v] (fun a => Real.exp (q*u)*G i u a) := by
    filter_upwards [hfit,hnear] with u hu hdif
    obtain ⟨hf,hB,hh⟩ := hu
    have hx : Tendsto (fun a : ℝ => (a,v)) (𝓝 u) (𝓝 (u,v)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hy : Tendsto (fun a : ℝ => (u,a)) (𝓝 v) (𝓝 (u,v)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    refine ⟨hf,hB,fun i => ⟨(hdif i).1,(hdif i).2,?_,?_⟩⟩
    · exact hx.eventually (hh i)
    · exact hy.eventually (hh i)
  let i : Fin d := ⟨0,hd⟩
  let E (u : ℝ) := q*G i u v + deriv (fun a => G i a v) u - p*v*deriv (G i u) v
  have hE : Tendsto E atBot (𝓝 (q*J-p*v*P)) := by
    simpa only [E,add_zero] using (((limits i).1.const_mul q).add (limits i).2.1).sub ((limits i).2.2.const_mul (p*v))
  have hsmall : Tendsto (fun u : ℝ => Real.exp ((p-1)*u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (show Tendsto (fun u : ℝ => (p-1)*u) atBot atBot by
      simpa only [id_eq, mul_comm (p-1)] using tendsto_id.atBot_mul_const (sub_pos.mpr hlarge))
  have hcoeff : Tendsto (fun u => 1+c i*b' u) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hb.const_mul (c i))
  have hproj : Tendsto (fun u => characteristicH c F (chartPoint B p u v) / Real.exp ((q-p)*u))
      atBot (𝓝 P) := by
    have hlim := (hcoeff.mul (limits i).2.2).sub ((hsmall.const_mul (c i)).mul hE)
    simp only [one_mul,mul_zero,zero_mul,sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [hchart] with u h
    obtain ⟨hf,hB,hh⟩ := h
    obtain ⟨hu,hv,hru,hrv⟩ := hh i
    have hD := (cofactor_analyticAt c i hf).differentiableAt
    have h1 := cofactor_euler_profile B p q u v (b' u) _ (G i) hD hB hu hv hru hrv
    have h2 := cofactor_transverse_profile B p q u v _ (G i) hD hv hrv
    dsimp only [E]
    rw [← h1,← h2,projected_identity c i hf (b' u)]
    simp only [sub_mul, one_mul, Real.exp_sub]
    field_simp
    ring
  exact ⟨hproj,firstShear_limit c w hw B b' p q v J P F G hb hproj limits hchart⟩

end MixedLoewner.Characteristic
