import MixedLoewner.SlopeOperatorMinors

/-! # Signed slope minors and their adjacent quotient -/
noncomputable section
open Matrix Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open TaylorToeplitz AngularSubresultant Characteristic

private theorem factorialWeight_range (n k : ℕ) (hk : k ≤ n) :
    factorialWeight n k =
      (∏ i ∈ Finset.range k, ((n+i).factorial:ℝ)) / ∏ i ∈ Finset.range k, ((n-k+i).factorial:ℝ) := by
  rw [factorialWeight,← Finset.prod_div_distrib,← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [show n-k+(k+i.val)=n+i.val by omega]

theorem factorialWeight_succ (n k : ℕ) (hk : k<n) :
    factorialWeight n (k+1)=factorialWeight n k*((n+k).factorial:ℝ)/(n-(k+1)).factorial := by
  rw [factorialWeight_range n _ (by omega),factorialWeight_range n _ hk.le,Finset.prod_range_succ,
    Finset.prod_range_succ' (fun i => ((n-(k+1)+i).factorial:ℝ))]
  simp only [add_zero]
  have h : ∀ i : ℕ, n-(k+1)+(i+1)=n-k+i := by omega
  simp_rw [h]
  ring

theorem factorialWeight_adjacent (n k : ℕ) (hk : k+1<n) :
    factorialWeight n (k+2)*factorialWeight n k =
      ((n:ℝ)^2-(k+1:ℝ)^2)*(factorialWeight n (k+1))^2 := by
  rw [factorialWeight_succ n (k+1) hk,factorialWeight_succ n k (by omega)]
  have hd : n-k-1=(n-(k+2))+1 := by omega
  have hd' : n-(k+1)=(n-(k+2))+1 := by omega
  rw [hd',Nat.factorial_succ (n-(k+2)),show n+(k+1)=(n+k)+1 by omega,Nat.factorial_succ (n+k)]
  push_cast
  have hp : (n-(k+2):ℕ) = (n:ℝ)-(k+2) := by rw [Nat.cast_sub (by omega : k+2≤n)]; push_cast; ring
  field_simp
  rw [hp]
  ring

private def sig (k : ℕ) := (-1:ℝ)^(k+k.choose 2)

private theorem sig_rep (k : ℕ) : sig k=(-1:ℝ)^k*(-1)^(k*(k-1)/2) := by
  rw [sig,pow_add,Nat.choose_two_right]

private theorem sig_pair (k : ℕ) : sig (k+2)*sig k= -(sig (k+1))^2 := by
  simp only [sig,←pow_add,←pow_mul]
  have heq : k+2+(k+2).choose 2 + (k+k.choose 2)=((k+1)+(k+1).choose 2)*2+1 := by
    rw [Nat.choose_succ_succ (k+1) 1,Nat.choose_succ_succ k 1]
    simp; omega
  rw [heq,pow_succ]; ring

private theorem poly_analytic (p : ℝ[X]) (t : ℝ) : AnalyticAt ℝ p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=t)).fun_mul (analyticAt_id.pow n)

/-- At every non-pole, the signed determinant of the actual rows has the
strict Hankel sign prescribed by the appendix. -/
theorem slope_delta_signed {d : ℕ} {α : Fin d → ℂ} (data : CharacteristicData α)
    (n k : ℕ) (hn : k≤n) (hd : k≤d) (t : ℝ) (ht : ∀ i, t≠data.c i) :
    let Y := (symbolParts (List.ofFn α)).1.eval
    let X := fun t => -((symbolParts (List.ofFn α)).2.eval t)
    let h := fun t => X t/Y t
    0 < (taylorHankel h t k).det ∧
    delta k (slopeRow n Y) (slopeRow n X) t =
      (-1:ℝ)^(k+k.choose 2) * (factorialWeight n k*(Y t)^(k+k)*(taylorHankel h t k).det) := by
  dsimp only
  let Y := (symbolParts (List.ofFn α)).1.eval
  let X := fun t => -((symbolParts (List.ofFn α)).2.eval t)
  let h := fun t => X t/Y t
  have hY : AnalyticAt ℝ Y t := poly_analytic _ _
  have hX : AnalyticAt ℝ X t := (poly_analytic _ _).neg
  have hy : Y t≠0 := by dsimp [Y]; rw [data.real_eq]; exact Lagrange.eval_nodal_not_at_node (fun i _ => ht i)
  have hq := hX.div hY hy
  have he : X =ᶠ[𝓝 t] fun z => Y z*h z := by
    filter_upwards [hY.continuousAt.eventually_ne hy] with z hz
    dsimp only [h]; field_simp
  refine ⟨data.ratio_hankel_det_pos k hd t ht,?_⟩
  rw [delta_slopeRow n k hn Y X h t (jet_convolution hX hY hq he)]
  rw [pow_add,Nat.choose_two_right]; ring

/-- The adjacent determinant quotient of the real slope pair is the positive
Hankel quotient times n²−k² (here k is indexed from one). -/
theorem slope_delta_quotient {d : ℕ} {α : Fin d → ℂ} (data : CharacteristicData α)
    (n k : ℕ) (hn : k+1<n) (hd : k+1<d) (t : ℝ) (ht : ∀ i, t≠data.c i) :
    let Y := (symbolParts (List.ofFn α)).1.eval
    let X := fun t => -((symbolParts (List.ofFn α)).2.eval t)
    let D := fun j => delta j (slopeRow n Y) (slopeRow n X) t
    let H := fun j => (taylorHankel (fun x => X x/Y x) t j).det
    (-(D (k+2)*D k)/D (k+1)^2 = ((n:ℝ)^2-(k+1:ℝ)^2)*H (k+2)*H k/(H (k+1))^2) ∧
    0 < -(D (k+2)*D k)/D (k+1)^2 := by
  let Y := (symbolParts (List.ofFn α)).1.eval
  let X := fun t => -((symbolParts (List.ofFn α)).2.eval t)
  let D := fun j => delta j (slopeRow n Y) (slopeRow n X) t
  let H := fun j => (taylorHankel (fun x => X x/Y x) t j).det
  change -(D (k+2)*D k)/D (k+1)^2 = _ ∧ 0 < -(D (k+2)*D k)/D (k+1)^2
  have hy : Y t≠0 := by dsimp [Y]; rw [data.real_eq]; exact Lagrange.eval_nodal_not_at_node (fun i _ => ht i)
  have hw := factorialWeight_adjacent n k hn
  have hh (j : ℕ) (hj : j≤k+2) :
      0<H j ∧ D j = sig j*(factorialWeight n j*(Y t)^(j+j)*H j) :=
    slope_delta_signed data n j (by omega) (by omega) t ht
  have h₀ := hh k (by omega)
  have h₁ := hh (k+1) (by omega)
  have h₂ := hh (k+2) (by omega)
  have hdeg : 0<(n:ℝ)^2-(k+1:ℝ)^2 := by
    have ht : (k+1:ℝ)<n := by exact_mod_cast hn
    nlinarith [(show 0≤(k:ℝ) by positivity)]
  have hp : (Y t)^(k+2+(k+2))*(Y t)^(k+k)=((Y t)^(k+1+(k+1)))^2 := by
    rw [←pow_add,←pow_mul]; congr 1; omega
  have hnz : sig (k+1)≠0 := pow_ne_zero _ (by norm_num)
  have hwz := (factorialWeight_pos n (k+1)).ne'
  have heq : -(D (k+2)*D k)/D (k+1)^2 =
      ((n:ℝ)^2-(k+1:ℝ)^2)*H (k+2)*H k/(H (k+1))^2 := by
    rw [h₀.2,h₁.2,h₂.2]
    have hsig := sig_pair k
    field_simp [hnz,hwz,h₁.1.ne',hy]
    linear_combination (norm := ring_nf) -(H (k+1))^2 *
      (H k*H (k+2)) * (factorialWeight n k * factorialWeight n (k+2)) *
      ((Y t)^(k+2+(k+2))*(Y t)^(k+k)) * hsig -
      (H (k+1))^2*(H k*H (k+2))*(sig (k+1))^2 *
      ((Y t)^(k+2+(k+2))*(Y t)^(k+k))* (-hw) +
      (H (k+1))^2*(H k*H (k+2))*(sig (k+1))^2 *
      (((n:ℝ)^2-(k+1:ℝ)^2)*(factorialWeight n (k+1))^2) * hp
  exact ⟨heq,heq ▸ div_pos (mul_pos (mul_pos hdeg h₂.1) h₀.1) (sq_pos_of_pos h₁.1)⟩

end MixedLoewner.SlopeOperator
