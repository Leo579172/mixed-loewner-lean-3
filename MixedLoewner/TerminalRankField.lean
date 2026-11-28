import MixedLoewner.TerminalRawFit
import MixedLoewner.RankFieldFace

/-! # Actual rank witnesses from terminal descendant input rows -/
open Complex Filter Set Polynomial MixedLoewner.Characteristic
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem rank_of_terminal_rows {d e h δ : ℕ} (r : Fin d) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b B path : ℝ → ℝ} {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ}
    (hB : AnalyticAt ℝ B 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (hG : AnalyticAt ℝ G (0,a)) (car : Carries b e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart b e (e+δ) z))
    (U ψ : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (pull : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t)=t^(e*(2*d-1))*U i t)
    (matchInput : ∀ l<d-r.val, ∀ᶠ t in 𝓝[>] (0:ℝ), t^(e*(2*d-1)-e*l)*
      inputTrace v l e ((2*d-1:ℕ):ℝ) (fun i => centerMultiplier e (v i) B) U t =
        verticalDerivs l F (polyChart b e (e+δ) (t,path t))) :
    ∃ C : ℝ, 0<C ∧ CarriesRank v w ψ r e (e*(2*d-1)) (h+(r.val+1)*δ) B
      (C*iteratedDeriv (d-1-r.val) (fun x => G (0,x)) a) := by
  let H := fun i => centerMultiplier e (v i) B
  let E : ℝ := ((2*d-1:ℕ):ℝ)
  let k := e*(2*d-1)
  have hE : (k:ℝ)/e=E := by
    have en : (e:ℝ)≠0 := by exact_mod_cast he.ne'
    simp [k,E,Nat.cast_mul,en]
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0=1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨K,hK,inputs,outputs,_,_⟩ := cutoff_family he v w hv hw E le_rfl H U hH h₀ hU
  let D := fun i t => K r.castSucc i t-K r.succ i t
  let L := d-1-r.val
  have hrd := r.isLt
  have dim : L+r.val+1=d := by dsimp [L]; omega
  have matchK (l) (hl : l≤L) : ∀ᶠ t in 𝓝[>] (0:ℝ), t^(k-e*l)*inputTrace v l e E H (K r.castSucc) t =
      verticalDerivs l F (polyChart b e (e+δ) (t,path t)) := by
    have ll : l<d-r.val := by omega
    filter_upwards [nhdsWithin_le_nhds (inputs r.castSucc l ll),matchInput l ll] with t tel read
    rw [tel]; exact read
  obtain ⟨R,hR,resp,C,hC,central⟩ := terminal_rank_response dim he hδ v w hv hw hp p0 hG car regular H
    (K r.castSucc) hH h₀ (hK _) matchK (outputs r.castSucc)
  have hdrow (j : Fin d) := cutoff_difference_rows (r:=r) v w E H U (K r.castSucc) (K r.succ) hH
    (hK _) (hK _) (inputs r.castSucc) (inputs r.succ) (outputs r.castSucc) (outputs r.succ) j
  have row (j : Fin d) : mixedRow v w (r.val+1) e ((k:ℝ)/e) H D j =ᶠ[𝓝[>] 0] fun t =>
      if j.val=d-1 then t^(h+(r.val+1)*δ)*R t else 0 := by
    rw [hE]
    filter_upwards [nhdsWithin_le_nhds (hdrow j),nhdsWithin_le_nhds resp] with t h₁ h₂
    exact h₁.trans (by simp only [E,h₂])
  obtain ⟨φ,_,read,chart⟩ := measured_physical_mode r he (le_rfl : e*(2*d-1)≤k) v w hv hw hB D
    (fun i => (hK _ i).sub (hK _ i)) R hR row
  refine ⟨C,hC,U,K,φ,hU,hK,pull,?_,?_,read,?_⟩
  · simpa only [← hE] using inputs
  · simpa only [← hE] using outputs
  · simpa only [central] using chart

end
end MixedLoewner.RamifiedTrace
