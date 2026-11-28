import MixedLoewner.CutoffM5

/-! # The two parent columns determine the actual physical cutoff-difference mode -/
open Filter MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- A physical rank-r wave on the descendant, identified by its actual
ordinary center traces against the difference of successive projections
of the input kernel. A zero coefficient records an order bound. -/
def CarriesRank {d : ℕ} (v w : Fin d → ℝ) (ψ : Fin d → ℝ → ℝ) (r : Fin d)
    (e k m : ℕ) (B : ℝ → ℝ) (c : ℝ) : Prop :=
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  ∃ (U : Fin d → ℝ → ℝ) (K : Fin (d+1) → Fin d → ℝ → ℝ) (χ : Fin d → ℝ → ℝ),
    (∀ i, AnalyticAt ℝ (U i) 0) ∧ (∀ R i, AnalyticAt ℝ (K R i) 0) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t)=t^k*U i t) ∧
    (∀ R j, j<d-R.val → inputTrace v j e E H (K R) =ᶠ[𝓝 0] inputTrace v j e E H U) ∧
    (∀ R j, j<R.val → nextOutput v w j e E H (K R) =ᶠ[𝓝 0] fun _ => 0) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), χ i (characteristicAbscissa e (v i) B t) =
        t^k*(K r.castSucc i t-K r.succ i t)) ∧
    ∀ η, 0<η → ∃ A : ℝ × ℝ → ℝ, ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧
      A (0,u) = u^r.val*(c/(r.val.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+η) (k+m-e*d+η*r.val) u (characteristicY v w (kernel v χ)) A

theorem physical_cutoff_m5_mode {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (k m n : ℕ) (hk : e*(2*d-1) ≤ k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ ψ V W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (φV : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (ψW : ∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹))
    (input out : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0) (hout : ∀ a ≤ r, AnalyticAt ℝ (out a) 0)
    (inp : ∀ j : Fin d, j.val ≤ L → ∀ᶠ t in 𝓝[>] (0:ℝ),
      physicalRow v w r j (kernel v ψ) (centerPoint e B t) -
      physicalRow v w r j (kernel v φ) (centerPoint e B t) =
      t^(k-e*mixedOrder d r j) * (t^m * (t^((L-j.val)*(P-e))*input j.val t)))
    (lower : ∀ j : Fin d, L < j.val → ∀ᶠ t in 𝓝[>] (0:ℝ),
      physicalRow v w r j (kernel v φ) (centerPoint e B t) =
      t^(k-e*mixedOrder d r j)*(t^n*(t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)))
    (direct : ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ r e B t = t^(k-e*(d+r))*(t^n*out r t)) :
    ∃ C : ℝ, (0<C ∧ ∀ heig : ((2*d-1:ℕ):ℝ) ≤ (k:ℝ)/e+(m:ℝ)/e,
        C = inputMultiplier shape v w hv hw ((k:ℝ)/e+(m:ℝ)/e) heig) ∧
      CarriesRank v w ψ ⟨r,by omega⟩ e k (min m n) B
        ((if m ≤ n then C*input L 0 else 0)+(if n ≤ m then out r 0 else 0)) := by
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hE : ((2*d-1:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0 = 1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨U,Y,hu,hy,pull,_,im,om,dm⟩ := center_comparison_readings shape he v w hv k m n hk hB
    φ ψ V W hV hW φV ψW input out inp lower direct
  obtain ⟨K,hK,inputs,outputs,_,_⟩ := cutoff_family he v w hv hw E hE H Y hH h₀ hy
  let R : Fin d := ⟨r,by omega⟩
  let D := fun i t => K R.castSucc i t-K R.succ i t
  obtain ⟨T,hT,measure,c0⟩ := cutoff_m5_response shape he hP v w hv hw m n E hE H U Y (K R.castSucc)
    hH h₀ hu hy (hK _) (inputs R.castSucc) (outputs R.castSucc) input out hin hout im om dm
  have heig := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  let C := inputMultiplier shape v w hv hw (E+(m:ℝ)/e) heig
  have row (j : Fin d) : mixedRow v w (R.val+1) e E H D j =ᶠ[𝓝[>] 0] fun t =>
      if j.val=d-1 then t^(min m n)*T t else 0 := by
    have hd := cutoff_difference_rows (r:=R) v w E H Y (K R.castSucc) (K R.succ) hH
      (hK _) (hK _) (inputs R.castSucc) (inputs R.succ) (outputs R.castSucc) (outputs R.succ) j
    filter_upwards [nhdsWithin_le_nhds hd,nhdsWithin_le_nhds measure] with t h₁ h₂
    exact h₁.trans (by simp only [R,h₂])
  obtain ⟨χ,_,pw,charts⟩ := measured_physical_mode R he hk v w hv hw hB D
    (fun i => (hK _ i).sub (hK _ i)) T hT row
  refine ⟨C,⟨inputMultiplier_pos ..,fun _ => rfl⟩,Y,K,χ,hy,hK,pull,inputs,outputs,pw,?_⟩
  simpa only [c0] using charts
end
end MixedLoewner.RamifiedTrace
