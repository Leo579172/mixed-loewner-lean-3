import MixedLoewner.CharacteristicSymbol
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The action of the characteristic operators on genuine plane waves

All derivatives act on actual functions of the real plane. The hypotheses
are local analyticity of each wave profile at the argument in question. -/

noncomputable section
open Complex Filter
open scoped BigOperators Topology
namespace MixedLoewner.Characteristic

/-- The real linear form x+c*y. -/
def coord (c : ℝ) : ℂ →L[ℝ] ℝ := reCLM + c • imCLM

@[simp] theorem coord_apply (c : ℝ) (z : ℂ) : coord c z = z.re+c*z.im := rfl

/-- Successive real directional derivatives. The head of the list acts last. -/
def directions : List ℂ → (ℂ → ℝ) → ℂ → ℝ
  | [], F => F
  | v::vs, F => fun z => fderiv ℝ (directions vs F) z v

def waves {d : ℕ} (c a : Fin d → ℝ) (φ : Fin d → ℝ → ℝ) (z : ℂ) : ℝ :=
  ∑ i, a i * φ i (coord (c i) z)

private theorem analytic_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (n : ℕ) :
    AnalyticAt ℝ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem waves_analytic_near {d : ℕ} (c : Fin d → ℝ) (φ : Fin d → ℝ → ℝ) (z : ℂ)
    (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) :
    ∀ᶠ w in 𝓝 z, ∀ i, AnalyticAt ℝ (φ i) (coord (c i) w) :=
  eventually_all.mpr (fun i => (coord (c i)).continuous.continuousAt.tendsto.eventually (hφ i).eventually_analyticAt)

/-- Any product of real directions can be evaluated term by term on a sum of
waves. Its symbol on a wave is the product of the direction evaluations. -/
theorem directions_waves {d : ℕ} (c a : Fin d → ℝ) (φ : Fin d → ℝ → ℝ) (vs : List ℂ)
    (z : ℂ) (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) :
    directions vs (waves c a φ) z =
      ∑ i, (a i * (vs.map (coord (c i))).prod) * iteratedDeriv vs.length (φ i) (coord (c i) z) := by
  induction vs generalizing z with
  | nil => simp [directions,waves]
  | cons v vs ih =>
    let b (i : Fin d) := a i * (vs.map (coord (c i))).prod
    let ψ (i : Fin d) := iteratedDeriv vs.length (φ i)
    have he : directions vs (waves c a φ) =ᶠ[𝓝 z] waves c b ψ :=
      (waves_analytic_near c φ z hφ).mono (fun w hw => ih w hw)
    have hi (i : Fin d) := (analytic_iteratedDeriv (hφ i) vs.length).differentiableAt.hasDerivAt
    have H (i : Fin d) : HasFDerivAt (fun w => b i * ψ i (coord (c i) w))
        (b i • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (ψ i) (coord (c i) z))).comp
          (coord (c i)))) z :=
      (((hi i).hasFDerivAt.comp z (coord (c i)).hasFDerivAt).const_smul (b i))
    have hd := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => H i)).fderiv
    change fderiv ℝ (directions vs (waves c a φ)) z v = _
    rw [he.fderiv_eq]
    unfold waves
    rw [hd,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, List.length_cons, iteratedDeriv_succ,
      List.map_cons,List.prod_cons,b,ψ]
    change _ * (coord (c i) v * _) = _
    ring

/-- The vector corresponding to the operator T−cX. -/
def transDirection (c : ℝ) : ℂ := -(c:ℂ)+I

@[simp] theorem coord_transDirection (a c : ℝ) : coord a (transDirection c) = a-c := by
  simp [coord_apply,transDirection]; ring

private def dirSet {d : ℕ} (c : Fin d → ℝ) (s : Finset (Fin d)) : List ℂ :=
  s.toList.map (fun i => transDirection (c i))

private theorem dirSet_prod {d : ℕ} (c : Fin d → ℝ) (i : Fin d) (s : Finset (Fin d)) :
    ((dirSet c s).map (coord (c i))).prod = ∏ j ∈ s, (c i-c j) := by
  simp only [dirSet,List.map_map,Finset.prod_map_toList,Function.comp_apply,coord_transDirection]

def characteristicH {d : ℕ} (c : Fin d → ℝ) := directions (dirSet c Finset.univ)

def characteristicY {d : ℕ} (c w : Fin d → ℝ) (F : ℂ → ℝ) (z : ℂ) :=
  ∑ i, w i * directions (1 :: dirSet c (Finset.univ.erase i)) F z

/-- The kernel uses the same inverse nodal derivatives as the trace matrix. -/
def kernel {d : ℕ} (c : Fin d → ℝ) (φ : Fin d → ℝ → ℝ) :=
  waves c (Interpolation.barycentric c) φ

theorem characteristicH_kernel {d : ℕ} (c : Fin d → ℝ) (φ : Fin d → ℝ → ℝ)
    (z : ℂ) (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) :
    characteristicH c (kernel c φ) z = 0 := by
  rw [characteristicH,kernel,directions_waves c _ φ _ z hφ]
  apply Finset.sum_eq_zero
  intro i _
  rw [dirSet_prod, Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (sub_self _)]
  ring

private theorem cofactor_kernel {d : ℕ} (c : Fin d → ℝ) (hc : Function.Injective c)
    (φ : Fin d → ℝ → ℝ) (z : ℂ) (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) (i : Fin d) :
    directions (1::dirSet c (Finset.univ.erase i)) (kernel c φ) z =
      iteratedDeriv d (φ i) (coord (c i) z) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hlen : (1::dirSet c (Finset.univ.erase i)).length = d := by
    simp [dirSet,Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_univ i)]; omega
  rw [kernel,directions_waves c _ φ _ z hφ, hlen]
  simp only [List.map_cons,List.prod_cons, dirSet_prod,coord_apply,one_re,one_im,mul_zero,add_zero,one_mul]
  rw [Finset.sum_eq_single i]
  · have hne : (∏ j ∈ Finset.univ.erase i, (c i-c j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr
        (fun heq => (Finset.mem_erase.mp hj).1 (hc heq).symm))
    simp [Interpolation.barycentric,Lagrange.nodalWeight,Finset.prod_inv_distrib,hne]
  · intro j _ hji
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩) (sub_self _)]
    ring
  · simp

theorem characteristicY_kernel {d : ℕ} (c w : Fin d → ℝ) (hc : Function.Injective c)
    (φ : Fin d → ℝ → ℝ) (z : ℂ) (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) :
    characteristicY c w (kernel c φ) z = ∑ i, w i * iteratedDeriv d (φ i) (coord (c i) z) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [cofactor_kernel c hc φ z hφ i]

/-- Actual vertical differential of the stated order. -/
def verticalDerivs (n : ℕ) := directions (List.replicate n I)

theorem directions_congr_germ {z : ℂ} {F G : ℂ → ℝ} (h : F =ᶠ[𝓝 z] G) (vs : List ℂ) :
    directions vs F =ᶠ[𝓝 z] directions vs G := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun w hw => congrArg (fun D : ℂ →L[ℝ] ℝ => D v) hw

private theorem vertical_waves {d : ℕ} (c a : Fin d → ℝ) (φ : Fin d → ℝ → ℝ)
    (n : ℕ) (z : ℂ) (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) :
    verticalDerivs n (waves c a φ) z = ∑ i, a i*c i^n*iteratedDeriv n (φ i) (coord (c i) z) := by
  rw [verticalDerivs,directions_waves c a φ _ z hφ]
  simp [List.prod_replicate]

theorem vertical_kernel {d : ℕ} (c : Fin d → ℝ) (φ : Fin d → ℝ → ℝ)
    (n : ℕ) (z : ℂ) (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) :
    verticalDerivs n (kernel c φ) z =
      ∑ i, c i^n * Interpolation.barycentric c i * iteratedDeriv n (φ i) (coord (c i) z) := by
  simpa only [kernel,mul_comm (c _^n)] using vertical_waves c (Interpolation.barycentric c) φ n z hφ

/-- The second block of the moving-center trace matrix on a genuine kernel. -/
theorem vertical_characteristicY_kernel {d : ℕ} (c w : Fin d → ℝ) (hc : Function.Injective c)
    (φ : Fin d → ℝ → ℝ) (a : ℕ) (z : ℂ) (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (c i) z)) :
    verticalDerivs a (characteristicY c w (kernel c φ)) z =
      ∑ i, w i * c i^a * iteratedDeriv (d+a) (φ i) (coord (c i) z) := by
  let ψ (i : Fin d) := iteratedDeriv d (φ i)
  have he : characteristicY c w (kernel c φ) =ᶠ[𝓝 z] waves c w ψ :=
    (waves_analytic_near c φ z hφ).mono (fun z' hz' => characteristicY_kernel c w hc φ z' hz')
  have hψ (i : Fin d) : AnalyticAt ℝ (ψ i) (coord (c i) z) := analytic_iteratedDeriv (hφ i) d
  have hsum (f : ℝ → ℝ) : iteratedDeriv a (iteratedDeriv d f) = iteratedDeriv (d+a) f := by
    induction a with
    | zero => simp
    | succ a ih => rw [iteratedDeriv_succ, ih, ← Nat.add_assoc,iteratedDeriv_succ]
  calc
    _ = verticalDerivs a (waves c w ψ) z := (directions_congr_germ he _).self_of_nhds
    _ = _ := by rw [vertical_waves c w ψ a z hψ]; simp only [ψ,hsum]

end MixedLoewner.Characteristic
