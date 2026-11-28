import MixedLoewner.CharacteristicGeometry

/-! # Polynomial decomposition of the real and imaginary characteristic symbols

The real part is the monic nodal polynomial. The imaginary part is a positive
linear combination of the cofactors. The masses can be normalized to sum to one. -/

noncomputable section
open Complex Polynomial
open scoped BigOperators
namespace MixedLoewner.Characteristic

def symbolParts : List ℂ → ℝ[X] × ℝ[X]
  | [] => (1,0)
  | a::l =>
    let (A,B) := symbolParts l
    ((X+C a.re)*A - C a.im*B, C a.im*A + (X+C a.re)*B)

private theorem parts_eval_list (l : List ℂ) (t : ℝ) :
    let v := (l.map (fun a => (t:ℂ)+a)).prod
    (symbolParts l).1.eval t = v.re ∧ (symbolParts l).2.eval t = v.im := by
  induction l with
  | nil => simp [symbolParts]
  | cons a l ih =>
    simp only [symbolParts,List.map_cons,List.prod_cons,eval_sub,eval_add,eval_mul,eval_X,eval_C,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,ofReal_re,ofReal_im,zero_add,ih.1,ih.2]
    exact ⟨trivial,add_comm _ _⟩

theorem symbol_parts_eval {d : ℕ} (α : Fin d → ℂ) (t : ℝ) :
    (symbolParts (List.ofFn α)).1.eval t = (symbol α t).re ∧
    (symbolParts (List.ofFn α)).2.eval t = (symbol α t).im := by
  simpa [symbol,List.prod_ofFn] using parts_eval_list (List.ofFn α) t

theorem symbol_parts_degrees (l : List ℂ) :
    (symbolParts l).1.Monic ∧ (symbolParts l).1.degree = l.length ∧ (symbolParts l).2.degree < l.length := by
  induction l with
  | nil => simp [symbolParts]
  | cons a l ih =>
    let A := (symbolParts l).1
    let B := (symbolParts l).2
    obtain ⟨hA,hd,hB⟩ := ih
    change A.Monic at hA
    change A.degree = _ at hd
    change B.degree < _ at hB
    have h1 : ((X+C a.re)*A).degree = ((l.length+1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X_add_C, hd, Nat.cast_add, Nat.cast_one, add_comm]
    have hlt : (l.length : WithBot ℕ) < ((l.length+1:ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self _
    have hb' : (C a.im*B).degree < ((X+C a.re)*A).degree := by
      rw [h1]
      exact (by simpa [smul_eq_C_mul] using degree_smul_le a.im B : (C a.im*B).degree ≤ B.degree).trans_lt (hB.trans hlt)
    refine ⟨((monic_X_add_C a.re).mul hA).sub_of_left hb', (degree_sub_eq_left_of_degree_lt hb').trans h1, ?_⟩
    change (C a.im*A+(X+C a.re)*B).degree < ((l.length+1:ℕ) : WithBot ℕ)
    apply lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact (by simpa [smul_eq_C_mul] using degree_smul_le a.im A : (C a.im*A).degree ≤ A.degree).trans_lt (hd ▸ hlt)
    · rw [degree_mul, degree_X_add_C, Nat.cast_add, Nat.cast_one, add_comm (l.length:WithBot ℕ)]
      exact WithBot.add_lt_add_left (by simp) hB

/-- A certificate with characteristic nodes, normalized masses and both exact
real polynomial identities. -/
structure CharacteristicData {d : ℕ} (α : Fin d → ℂ) where
  c : Fin d → ℝ
  injective : Function.Injective c
  w : Fin d → ℝ
  positive : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  scale : ℝ
  scale_pos : 0 < scale
  real_eq : (symbolParts (List.ofFn α)).1 = Lagrange.nodal Finset.univ c
  imag_eq : (symbolParts (List.ofFn α)).2 =
    ∑ i, C (scale*w i) * Lagrange.nodal (Finset.univ.erase i) c

theorem stable_characteristic_data {d : ℕ} (hd : 0 < d) (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) :
    Nonempty (CharacteristicData α) := by
  classical
  let A := (symbolParts (List.ofFn α)).1
  let B := (symbolParts (List.ofFn α)).2
  obtain ⟨c,hc,hn⟩ := stable_nodes_residues hd α ha
  obtain ⟨hmon,hdeg,hB⟩ := symbol_parts_degrees (List.ofFn α)
  simp only [List.length_ofFn] at hdeg hB
  have hAnodal : A = Lagrange.nodal Finset.univ c := by
    apply Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hc.injOn
    · simp [A,hdeg]
    · simp [A,hdeg,Lagrange.degree_nodal]
    · exact hmon.trans Lagrange.nodal_monic.symm
    · intro i hi
      rw [Lagrange.eval_nodal_at_node hi]
      exact (symbol_parts_eval α _).1.trans (hn i).1
  let res (i : Fin d) := B.eval (c i) * Lagrange.nodalWeight Finset.univ c i
  have hres (i : Fin d) : 0 < res i := by
    have hh := (hn i).2
    have hfun : (fun t => (symbol α t).re) = fun t => A.eval t := funext fun t => (symbol_parts_eval α t).1.symm
    rw [hfun, Polynomial.deriv, ← (symbol_parts_eval α _).2] at hh
    change 0 < B.eval _ / A.derivative.eval _ at hh
    rw [hAnodal, div_eq_mul_inv, ← Lagrange.nodalWeight_eq_eval_nodal_derative (Finset.mem_univ i)] at hh
    exact hh
  let s := ∑ i, res i
  have hs : 0 < s := Finset.sum_pos (fun i _ => hres i) ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  let w (i : Fin d) := res i / s
  refine ⟨⟨c,hc,w,fun i => div_pos (hres i) hs, ?_, s,hs,hAnodal,?_⟩⟩
  · simp [w, ← Finset.sum_div,s,hs.ne',div_self hs.ne']
  · change B = _
    calc
      B = Lagrange.interpolate Finset.univ c (fun i => B.eval (c i)) :=
        Lagrange.eq_interpolate hc.injOn (by simpa [B] using hB)
      _ = _ := by
        rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Lagrange.nodal_erase_eq_nodal_div hi]
        have heq : s*w i = res i := by dsimp [w]; field_simp
        rw [heq]
        simp only [res, map_mul]
        ring

theorem mixed_characteristic_data {d : ℕ} (hd : 0 < d) (β : Fin d → ℂ) (hb : ∀ i, ‖β i‖ < 1) :
    Nonempty (CharacteristicData (fun i => cayley (β i))) :=
  stable_characteristic_data hd _ (fun i => cayley_im_pos (hb i))

theorem CharacteristicData.indicial_matrix_invertible {d : ℕ} {α : Fin d → ℂ}
    (data : CharacteristicData α) {r : ℕ} (hr : r ≤ d) :
    IsUnit (MixedLoewner.Interpolation.characteristicMatrix data.c data.w r) :=
  MixedLoewner.Interpolation.characteristicMatrix_isUnit hr _ _ data.injective data.positive

end MixedLoewner.Characteristic
