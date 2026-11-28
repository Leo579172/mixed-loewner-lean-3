import MixedLoewner.TerminalRank
import MixedLoewner.MeasuredPhysicalMode

/-! # Positive physical rank and strict separation of all higher ranks at an input exit -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- On a descendant of a terminal input chart, all rank-r modes for r≥1 are
constructed in a single family. At a terminal derivative of nonzero sign the
coefficient of that rank is its positive multiple, and every higher rank has
strictly greater displayed weight (even if its displayed coefficient is zero).
The fitting data consist only of matching physical input rows through d−2. -/
theorem terminal_signed_modes {d e h δ : ℕ} (he : 0 < e) (hδ : 0 < δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b path B : ℝ → ℝ} {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ}
    (hB : AnalyticAt ℝ B 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0 = a)
    (hG : AnalyticAt ℝ G (0,a)) (car : Carries b e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart b e (e+δ) z))
    (U : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (matchInput : ∀ l, l+1 < d → ∀ᶠ t in 𝓝[>] (0:ℝ), t^(e*(2*d-1)-e*l)*
      inputTrace v l e ((2*d-1:ℕ):ℝ) (fun i => centerMultiplier e (v i) B) U t =
        verticalDerivs l F (polyChart b e (e+δ) (t,path t))) :
    let k := e*(2*d-1)
    let W := fun (r η : ℕ) => k+(h+(r+1)*δ)-e*d+η*r
    (∀ r s η, r < s → 0 < η → W r η < W s η) ∧
    ∃ K : Fin (d+1) → Fin d → ℝ → ℝ, (∀ i, K 0 i =ᶠ[𝓝 0] U i) ∧
      (∀ i, K (Fin.last d) i =ᶠ[𝓝 0] fun _ => 0) ∧
      ∀ r : Fin d, 0<r.val → ∃ (φ : Fin d → ℝ → ℝ) (c : ℝ), 0 < c ∧
        (∀ i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (φ i) x) ∧
        (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t) =
          t^k*(K r.castSucc i t-K r.succ i t)) ∧
        ∀ η, 0<η → ∃ A : ℝ × ℝ → ℝ, ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧
          A (0,u) = u^r.val * (c*iteratedDeriv (d-1-r.val) (fun x => G (0,x)) a) ∧
          Carries (centerHeight B e) e (e+η) (W r.val η) u (characteristicY v w (kernel v φ)) A := by
  let H := fun i => centerMultiplier e (v i) B
  let E : ℝ := ((2*d-1:ℕ):ℝ)
  let k := e*(2*d-1)
  have hE : (k:ℝ)/e = E := by
    have e0 : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    simp [k,E,Nat.cast_mul,e0]
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0 = 1 := (centerMultiplier_analytic hB _ _).2
  constructor
  · intro r s η hrs hη
    have hs : (r+1)*δ ≤ (s+1)*δ := Nat.mul_le_mul_right δ (Nat.succ_le_succ hrs.le)
    have hst := Nat.mul_lt_mul_of_pos_left hrs hη
    dsimp only
    omega
  obtain ⟨K,hK,inputs,outputs,first,last⟩ := cutoff_family he v w hv hw E le_rfl H U hH h₀ hU
  refine ⟨K,first,last,fun r hr => ?_⟩
  let D := fun i t => K r.castSucc i t-K r.succ i t
  let L := d-1-r.val
  have hrd := r.isLt
  have dim : L+r.val+1=d := by dsimp [L]; omega
  have matchK (j : ℕ) (hj : j ≤ L) : ∀ᶠ t in 𝓝[>] (0:ℝ), t^(k-e*j)*inputTrace v j e E H (K r.castSucc) t =
      verticalDerivs j F (polyChart b e (e+δ) (t,path t)) := by
    have hi := inputs r.castSucc j (by change j < d-r.val; omega)
    filter_upwards [nhdsWithin_le_nhds hi,matchInput j (by omega)] with t h hs
    rw [h]; exact hs
  obtain ⟨R,hR,resp,C,hC,central⟩ := terminal_rank_response dim he hδ v w hv hw hp p0 hG car regular H
    (K r.castSucc) hH h₀ (hK _) matchK (outputs r.castSucc)
  have hdrow (j : Fin d) := cutoff_difference_rows (r:=r) v w E H U (K r.castSucc) (K r.succ) hH
    (hK _) (hK _) (inputs r.castSucc) (inputs r.succ) (outputs r.castSucc) (outputs r.succ) j
  have row (j : Fin d) : mixedRow v w (r.val+1) e ((k:ℝ)/e) H D j =ᶠ[𝓝[>] 0] fun t =>
      if j.val=d-1 then t^(h+(r.val+1)*δ)*R t else 0 := by
    rw [hE]
    filter_upwards [nhdsWithin_le_nhds (hdrow j),nhdsWithin_le_nhds resp] with t h₁ h₂
    exact h₁.trans (by simp only [E,h₂])
  obtain ⟨φ,han,reading,modes⟩ := measured_physical_mode r he (le_rfl : e*(2*d-1) ≤ k) v w hv hw hB D
    (fun i => (hK _ i).sub (hK _ i)) R hR row
  refine ⟨φ,C/(r.val.factorial:ℝ),div_pos hC (by exact_mod_cast Nat.factorial_pos r.val),han,reading,fun η hη => ?_⟩
  obtain ⟨A,hA⟩ := modes η hη
  refine ⟨A,fun u => ⟨(hA u).1,?_,(hA u).2.2⟩⟩
  rw [(hA u).2.1,central]
  dsimp [L]
  ring

end
end MixedLoewner.RamifiedTrace
