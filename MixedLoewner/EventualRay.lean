import MixedLoewner.PhysicalSheetCharges

/-! # Eventual ray recursion

Each individual terminal comparison may start at its own sufficiently
small slice. Only the finitely many sites in a given face must be
simultaneous, so no hypothesis of uniformity over all centers is needed.
-/
noncomputable section
open Filter Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites

private theorem local_face_bound (d : ℕ) (s : List Ray.Site)
    (hface : Ray.totalWeight 0 s ≤ d + Ray.totalWeight d s)
    (small : ∀ x ∈ s, x.realSheets ≤ x.order d)
    (big : ∀ x ∈ s, d < x.order d → x.charge ≤ (d:ℤ)-x.realSheets) :
    Ray.totalWeight 0 s ≤ (d:ℤ)-Ray.realCount s := by
  have h : ∀ xs : List Ray.Site, (∀ x ∈ xs, x ∈ s) →
      Ray.totalWeight d xs + Ray.realCount xs ≤ 0 := by
    intro xs
    induction xs with
    | nil => simp [Ray.totalWeight,Ray.realCount,Ray.sumBy]
    | cons x xs ih =>
      intro hmem
      have hx := hmem x (by simp)
      have htail := ih (fun y hy => hmem y (by simp [hy]))
      have hc := small x hx
      have hterm : Ray.weight d (x.order d) x.charge + x.realSheets ≤ 0 := by
        by_cases hz : x.order d = 0
        · simp [Ray.weight,hz,show x.realSheets=0 by omega]
        by_cases hs : x.order d ≤ d
        · simp [Ray.weight,hz,hs]; omega
        · have hh := big x hx (by omega)
          simp [Ray.weight,hz,hs]
          omega
      change (Ray.weight d (x.order d) x.charge + Ray.totalWeight d xs) +
        (x.realSheets+Ray.realCount xs) ≤ 0
      omega
  have ht := h s (fun _ hx => hx)
  omega

theorem eventual_geometric_packet_bound_on {ι : Type*} (l : Filter ι) (A : GermPair) (x : A.Node)
    (w : ι → Fin A.Q.system.sheets.length → ℤ) (c : ChartAssembly.Comparisons)
    (keep : A.Node → Prop) (start : keep x)
    (closed : ∀ y a hm, keep y → keep (y.child a hm))
    (terms : ∀ y : A.Node, keep y → ∀ᶠ t in l, FaceTerminals c y.g A.cs.length (y.charge (w t)))
    (bounded : ∃ N : ℕ, ∀ y : A.Node, y.p < N) :
    ∀ᶠ t in l, x.outputSum (w t) ≤ (A.cs.length:ℤ)-x.inputCount := by
  obtain ⟨N,hN⟩ := bounded
  have all (h : ℕ) : ∀ y : A.Node, N-y.p < h → keep y →
      ∀ᶠ t in l, y.outputSum (w t) ≤ (A.cs.length:ℤ)-y.inputCount := by
    induction h with
    | zero => intro y hy; omega
    | succ h ih =>
      intro y hy hykeep
      have each (a : ℝ) : ∀ᶠ t in l, A.cs.length < y.g.rootMultiplicity a →
          y.charge (w t) a ≤ (A.cs.length:ℤ)-y.sheets a := by
        by_cases hm : A.cs.length < y.g.rootMultiplicity a
        · let z := y.child a hm
          have hz : N-z.p < h := by
            have hbound := hN y
            change N-(y.p+1) < h
            omega
          apply (ih z hz (closed y a hm hykeep)).mono
          intro t ht _
          have he : z.bc = nextCenter y.bc y.p (a:ℂ) := by
            change (fun j => ((nextCenter y.b y.p a j:ℝ):ℂ)) = _
            exact nextCenter_coe _ _ _
          simpa only [GermPair.Node.outputSum,GermPair.Node.inputCount,he] using ht
        · exact Eventually.of_forall fun _ ha => (hm ha).elim
      filter_upwards [terms y hykeep,(Filter.eventually_all_finset (faceRoots y.g A.cs.length)).mpr (fun a _ => each a)]
        with t hterms hbig
      rw [← y.weight_eq (w t),← y.realCount_eq (w t)]
      apply local_face_bound _ _ (polynomial_face_weight_bound y.degree y.sheets hterms)
      · intro s hs
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
        simpa [faceSite,faceLevel] using y.capacity a
      · intro s hs hh
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
        exact hbig a ((Finset.mem_sort _).mp ha) (by simpa [faceSite,faceLevel] using hh)
  exact all (N-x.p+1) x (by omega) start

theorem eventual_geometric_packet_bound {ι : Type*} (l : Filter ι) (A : GermPair) (x : A.Node)
    (w : ι → Fin A.Q.system.sheets.length → ℤ) (c : ChartAssembly.Comparisons)
    (terms : ∀ y : A.Node, ∀ᶠ t in l, FaceTerminals c y.g A.cs.length (y.charge (w t)))
    (bounded : ∃ N : ℕ, ∀ y : A.Node, y.p < N) :
    ∀ᶠ t in l, x.outputSum (w t) ≤ (A.cs.length:ℤ)-x.inputCount :=
  eventual_geometric_packet_bound_on l A x w c (fun _ => True) trivial
    (fun _ _ _ _ => trivial) (fun y _ => terms y) bounded

theorem eventually_physical_ray_bound_on (A : GermPair) (x : A.Node)
    (bs : List ℂ) (horder : bs.length = A.cs.length)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (g : ℝ → ℝ → ℂ) (c : ChartAssembly.Comparisons)
    (keep : A.Node → Prop) (start : keep x)
    (closed : ∀ y a hm, keep y → keep (y.child a hm))
    (terms : ∀ y : A.Node, keep y → ∀ᶠ t : ℝ in 𝓝[>] 0, FaceTerminals c y.g A.cs.length
      (y.charge (A.Q.system.sliceWeight t (g t)))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, Crossings.crossingCharge (g t) z ≤
      (A.cs.length:ℤ)-x.inputCount := by
  have hext : Analytic.asComplex (realInput A.input) =ᶠ[𝓝 0] fun z => A.input ((z.re:ℂ),(z.im:ℂ)) := by
    have hcont : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0,0)) :=
      Complex.continuous_re.continuousAt.tendsto.prodMk_nhds Complex.continuous_im.continuousAt.tendsto
    filter_upwards [hcont.eventually A.realInputGerm] with z hz
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)
  obtain ⟨N,hN⟩ := A.P.system.depth_bound_of_real_multiplicity A.cs.length
    (fun i h => horder ▸ A.P.real_multiplicity_le bs hext hi i h)
  filter_upwards [A.Q.system.good_slices,eventual_geometric_packet_bound_on (𝓝[>] (0:ℝ)) A x _ c keep start closed terms
    ⟨N,fun y => hN y.b y.p y.mass⟩] with t ht h
  rw [← A.Q.system.physical_sum ht x.bc x.p (g t)]
  exact h

theorem eventually_physical_ray_bound (A : GermPair) (x : A.Node)
    (bs : List ℂ) (horder : bs.length = A.cs.length)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (g : ℝ → ℝ → ℂ) (c : ChartAssembly.Comparisons)
    (terms : ∀ y : A.Node, ∀ᶠ t : ℝ in 𝓝[>] 0, FaceTerminals c y.g A.cs.length
      (y.charge (A.Q.system.sliceWeight t (g t)))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, Crossings.crossingCharge (g t) z ≤
      (A.cs.length:ℤ)-x.inputCount :=
  eventually_physical_ray_bound_on A x bs horder hi g c (fun _ => True) trivial
    (fun _ _ _ _ => trivial) (fun y _ => terms y)

end MixedLoewner.PuiseuxSheets
