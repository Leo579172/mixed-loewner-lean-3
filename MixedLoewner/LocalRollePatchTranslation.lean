import MixedLoewner.WeightedRolleGlobalGluing
import MixedLoewner.RowTranslation

/-! Actual local cutoff patches transfer from the origin to every zero
center by translation. Both exact finite zero sets, their cardinalities,
the simple derivatives, and compact support are preserved. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace MixedLoewner.AngularSubresultant

/-- Translation of a fully constructed origin patch, including its actual
support and its two exact simple zero sets. -/
theorem localRollePatch_translate {k : ℕ} {A : Row} {g : ℝ→ℝ} (c r : ℝ)
    (P : LocalRollePatch k (translateRow c A) (translateInput c g) 0 r) :
    ∃Q : LocalRollePatch k A g c r,
      Q.inputZeros.card=P.inputZeros.card ∧Q.outputZeros.card=P.outputZeros.card := by
  classical
  let f : ℝ→ℝ := fun x=>P.function (x-c)
  have shifted : (fun x=>f (x+c))=P.function := by
    funext x
    simp [f]
  have outshift : (fun x=>applyRow k A f (x+c))=
      applyRow k (translateRow c A) P.function := by
    rw [←applyRow_translate,shifted]
  have ball0 (x : ℝ) : x∈closedBall (0:ℝ) r ↔ x∈Icc (-r) r := by
    rw [Real.closedBall_eq_Icc]
    simp only [zero_sub,zero_add]
  have ballc (x : ℝ) : x∈closedBall c r ↔ x∈Icc (c-r) (c+r) := by
    rw [Real.closedBall_eq_Icc]
  obtain ⟨S,cardS,exactS,simpleS⟩ := translate_simple_root_set f c r P.inputZeros
    (by intro x; rw [congrFun shifted x]; exact (P.input_exact x).trans (and_congr (ball0 x) Iff.rfl))
    (by simpa only [shifted] using P.input_simple)
  obtain ⟨T,cardT,exactT,simpleT⟩ := translate_simple_root_set (applyRow k A f) c r P.outputZeros
    (by intro x; rw [congrFun outshift x]; exact (P.output_exact x).trans (and_congr (ball0 x) Iff.rfl))
    (by simpa only [outshift] using P.output_simple)
  have support : tsupport (fun x=>f x-g x)⊆closedBall c r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have shiftedNot : x-c∉closedBall (0:ℝ) r := by
      intro h
      apply hn
      rw [ballc]
      have h' := (ball0 _).mp h
      constructor <;> linarith [h'.1,h'.2]
    have zero := image_eq_zero_of_nmem_tsupport
      (f:=fun y=>P.function y-translateInput c g y)
      (fun h=>shiftedNot (P.support h))
    have zero' : f x-g x=0 := by simpa [f,translateInput] using zero
    exact hx zero'
  refine ⟨⟨f,P.smooth.comp (contDiff_id.sub contDiff_const),support,S,T,?_,?_,simpleS,simpleT⟩,
    cardS,cardT⟩
  · intro x
    exact (exactS x).trans (and_congr (ballc x).symm Iff.rfl)
  · intro x
    exact (exactT x).trans (and_congr (ballc x).symm Iff.rfl)

end MixedLoewner.AngularSubresultant
