import MixedLoewner.RankSpectrum
import MixedLoewner.RankFace

/-! # Signed initial polynomial of the actual physical companion -/
open Complex Filter Set Polynomial MixedLoewner.Characteristic
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- A surviving rank-L coefficient and lower bounds for all higher ranks
give a signed initial polynomial of the *entire* actual physical field.
Lower ranks can attain the same radial power and are retained. -/
theorem actual_rank_face {d e k base η : ℕ} (L : Fin d) (he : 0<e) (hk : e*(2*d-1)≤k) (hη : 0<η)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (U ψ : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (pull : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t)=t^k*U i t)
    {c₀ : ℝ} (hn : c₀≠0) (witness : CarriesRank v w ψ L e k base B c₀)
    (higher : ∀ r : Fin d, L.val<r.val → ∃ m c, k+base-e*d+η*L.val < k+m-e*d+η*r.val ∧
      CarriesRank v w ψ r e k m B c) :
    ∃ (n : ℕ) (Q : ℝ[X]) (A : ℝ × ℝ → ℝ), Q≠0 ∧ Q.natDegree≤L.val ∧
      (Q.natDegree=L.val → Q.leadingCoeff=c₀/(L.val.factorial:ℝ)) ∧
      ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=Q.eval a ∧
        Carries (centerHeight B e) e (e+η) n a (characteristicY v w (kernel v ψ)) A := by
  classical
  obtain ⟨m,c,χ,assigned,absent,charts,sum⟩ := physical_rank_spectrum he hk v w hv hw hB U ψ hU pull
  have top : c L≠0 := by
    intro h
    have ht := (absent L h).1 (base+1)
    have le := (carriesRank_order L he hk v w hv hw ψ hB hn ht witness).1
    omega
  obtain ⟨em,es⟩ := (carriesRank_order L he hk v w hv hw ψ hB top witness (assigned L)).2 hn
  choose G g using fun r => charts r η hη
  let asRank := fun (j : ℕ) => if hj : j<d then (⟨j,hj⟩ : Fin d) else L
  have ar (i : Fin d) : asRank i.val=i := by simp [asRank,i.isLt]
  let W := fun j : ℕ => k+m (asRank j)-e*d+η*j
  let coef := fun j : ℕ => c (asRank j)/(j.factorial:ℝ)
  let F := fun j : ℕ => characteristicY v w (kernel v (χ (asRank j)))
  let I := (Finset.range d).filter (fun j => c (asRank j) ≠ 0)
  have hl : L.val∈I := by simp [I,L.isLt,ar,top]
  have act (j) (hj : j∈I) : c (asRank j)≠0 := (Finset.mem_filter.mp hj).2
  have val (j) (hj : j∈I) : (asRank j).val=j := by
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    simp [asRank,lt]
  have later (j : ℕ) (hj : j∈I) (hlj : L.val<j) : W L.val<W j := by
    let R := asRank j
    obtain ⟨p,a,strict,claim⟩ := higher R (by simpa [R,val j hj] using hlj)
    have le := (carriesRank_order R he hk v w hv hw ψ hB (act j hj) claim (assigned R)).1
    have vr : R.val=j := val _ hj
    dsimp [W]
    rw [ar,← em]
    change _ < k+m R-e*d+η*j
    rw [vr] at strict
    omega
  have modes (j : ℕ) (hj : j∈I) (a : ℝ) : AnalyticAt ℝ (G (asRank j)) (0,a) ∧
      G (asRank j) (0,a)=a^j*coef j ∧ Carries (centerHeight B e) e (e+η) (W j) a (F j) (G (asRank j)) := by
    simpa only [val j hj,coef,W,F] using g (asRank j) a
  obtain ⟨n,Q,A,pn,deg,lead,carries⟩ := physical_cutoff_face (low:=0) hl (Nat.zero_le _) W coef
    (fun j hj => div_ne_zero (act j hj) (by exact_mod_cast Nat.factorial_ne_zero j)) later F (fun j => G (asRank j)) modes
  refine ⟨n,Q,A,pn,deg,fun h => (lead h).trans (by simp only [coef,ar,es]),fun a => ⟨(carries a).1,(carries a).2.1,?_⟩⟩
  have eqsum (z : ℂ) : (∑ r, characteristicY v w (kernel v (χ r)) z) =
      (∑ j ∈ I.filter (fun i : ℕ => 0 ≤ i), F j z) := by
    have e1 : (∑ r : Fin d, characteristicY v w (kernel v (χ r)) z) = ∑ j ∈ Finset.range d, F j z := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [F,ar]
    rw [e1]
    simp only [Nat.zero_le,Finset.filter_true_of_mem (fun _ _ => trivial)]
    rw [show I=(Finset.range d).filter (fun j => c (asRank j)≠0) from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : c (asRank j)=0
    · have zero := (absent (asRank j) h).2
      simp only [F,zero,h,ne_eq,not_true_eq_false,if_false]
      have ker : kernel v (fun _ _ => 0) = fun _ => 0 := by funext y; simp [kernel,waves]
      have dirs (vs : List ℂ) : directions vs (fun _ => 0) = fun _ => 0 := by
        induction vs with
        | nil => rfl
        | cons v vs ih => funext y; simp [directions,ih]
      simp [ker,characteristicY,dirs]
    · simp [h]
  filter_upwards [(carries a).2.2,sum η hη a] with p h hs ht
  exact ((hs ht).trans (eqsum _)).trans (h ht)

end
end MixedLoewner.RamifiedTrace
