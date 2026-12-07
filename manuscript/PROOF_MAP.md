# Proof map for the updated mixed Loewner paper

This map refers to the newly supplied manuscript, included as [mixed-loewner.pdf](mixed-loewner.pdf). Theorems A and B are stated in §1.5. The public theorem B has no restriction `n ≥ 2*d-1`.

Both main statements are proved in [Proofs](../MixedLoewner/Proofs.lean): `MixedLoewner.MainTheorems.theoremA : TheoremA` and `MixedLoewner.MainTheorems.theoremB : TheoremB`. The final B proof combines the low-degree homogeneous estimate, the retained-rank analytic sector estimate, and the complementary high-degree proof. The map below distinguishes the mathematical steps from the proved implementation substitutions; it does not claim line-by-line identity with every argument in the manuscript.

## Public statements and definitions

| Paper | Lean file/declaration | Correspondence |
| --- | --- | --- |
| §1.2, mixed operator | [MainDefinitions](../MixedLoewner/MainDefinitions.lean): `dz`, `dbar`, `factor`, `mixed`, `asComplex` | Real Fréchet derivatives in directions `1` and `I`; ordered product of the specified factors |
| §§1.3, 2.1–2.2, isolated zero and index | Same file: `IsolatedZero`, `circleWinding`, `HasLocalIndex` | Nonzero punctured disk; continuous argument lifts on all sufficiently small counterclockwise circles |
| §1.4, Lemma 1.1, effective degree/tail | Same file: `EffectiveDegree`; [MainBranchDefinitions](../MixedLoewner/MainBranchDefinitions.lean): `effectiveInput`, `HasEffectiveInput` | First Taylor diagonal with nonzero mixed derivative; subtract the strictly earlier Taylor terms |
| §3.5, multiplicity-weighted half-branches | MainBranchDefinitions: `RealRayCount`, `IsRayCount`, `IsTangentSupport`, `halfBranchTotal` | Actual real sheets, counted with repetition; finite sum over both rays of each tangent line; divide by two |
| Data underlying those definitions | [MainCoordinateDefinitions](../MixedLoewner/MainCoordinateDefinitions.lean), [MainSheetDefinitions](../MixedLoewner/MainSheetDefinitions.lean) | Coordinates and actual sheet factorizations; no project proof imports. The prepared input/projection pair is needed only by the older proof-side count. |
| Theorems A and B, §1.5 | [MainStatements](../MixedLoewner/MainStatements.lean): `TheoremA`, `TheoremB` | Both statements assert index existence and uniqueness; B also asserts effective-input existence and uniqueness, intrinsic count existence and uniqueness, and finite support; B has no degree cutoff |

[MainPrerequisites](../MixedLoewner/MainPrerequisites.lean) lists the five definition modules imported by MainStatements (six project files in total). See the README and dependency JSON files for every direct and transitive import, including Mathlib/core dependencies. The proof endpoints are separate declarations in [Proofs](../MixedLoewner/Proofs.lean).

## Preparation, effective input, and intrinsic branches

| Paper step | Lean proof entry point | Correspondence |
| --- | --- | --- |
| Lemma 1.1: effective degree exists and is unique | [EffectiveDegree](../MixedLoewner/EffectiveDegree.lean): `exists_unique_effectiveDegree`; [EffectiveInputUniqueness](../MixedLoewner/EffectiveInputUniqueness.lean): `existsUnique_effectiveInput` | Proved; isolation gives `d < n` |
| Removing killed terms preserves the output germ | `HasEffectiveInput.analyticAt_and_mixed_eq` in EffectiveInputUniqueness | Proved |
| §§3.2–3.5: actual convergent Puiseux sheets | [NewtonPuiseux](../MixedLoewner/NewtonPuiseux.lean), [GermPreparation](../MixedLoewner/GermPreparation.lean), [ActualRayBranches](../MixedLoewner/ActualRayBranches.lean) | Existing geometric preparation infrastructure; branch preparations do not require the high-degree cutoff |
| Prepared counts are intrinsic | [RayBranchUniqueness](../MixedLoewner/RayBranchUniqueness.lean): `axisRealCount_eq_of_sheared_germs`; [BranchNumberUniqueness](../MixedLoewner/BranchNumberUniqueness.lean): `existsUnique_realRayCount`, `HasRealRayCount.unique` | Proved by comparing transverse preparations of the same germ |
| Finite tangent support and the half-total | [AnalyticBranchSupport](../MixedLoewner/AnalyticBranchSupport.lean), BranchNumberUniqueness: `totalRealHalfBranches_eq_of_preparation` | Proved; the `Nat.find`/`finsum` definitions coincide with actual finite counts under the theorem hypotheses |
| Integrality of `b` and isolated input case | [BranchNumberParity](../MixedLoewner/BranchNumberParity.lean): `branchNumber_eq_nat_of_effectiveInput`; BranchNumberUniqueness: `branchNumber_eq_zero_of_isolatedZero` | Proved; main statement uses an exact rational half-total |

## Bridge to the self-contained statements

[StatementBridge](../MixedLoewner/StatementBridge.lean) connects the existing proof-side
`branchNumber` to the public finite sum. `realRayCount_iff` removes the unused output germ
and projection from a ray-count witness. `isRayCount_existsUnique` proves the counts are
intrinsic; `exists_tangentSupport` supplies their finite support;
`branchNumber_eq_halfBranchTotal` identifies the value for every valid support.
`theoremB_of_branchNumber` also supplies the unique effective-input pair from
`existsUnique_effectiveInput`. The public statement does not assume any of these existence
results: it includes them in its conclusion.

The proof modules `Proofs` and `StatementBridge` are outside the `Main*` definition files.
`AnalyticBranchDefinitions`, `MainBranchPreparationDefinitions`, and
`MainPolynomialDefinitions` remain definition-only compatibility modules, but are not
needed for the minimal public statement closure. The Python and Lean boundary checks
reject project proof imports into that closure; the standalone isolation check compiles
it with the other project files absent from the search path.

## Stable algebra, full chains, and the retained high-degree proof

| Updated paper | Lean entry point | Correspondence |
| --- | --- | --- |
| §§7–9: stable symbol, affine operators, determinant signs | [StableShear](../MixedLoewner/StableShear.lean), [SlopeOperatorMinors](../MixedLoewner/SlopeOperatorMinors.lean), [AngularHankel](../MixedLoewner/AngularHankel.lean) | Actual operator coefficients, principal symbol, and positive minors used by both chain constructions |
| Theorem 10.3: complete angular chain | [GlobalPolarChain](../MixedLoewner/GlobalPolarChain.lean): `physical_global_angular_chain`; [AngularGlobalChain](../MixedLoewner/AngularGlobalChain.lean) | The full-chain argument supplies the retained high-degree route; the truncated construction below supplies the low-degree route |
| §11: positive-chain winding comparison | [AngularChainWinding](../MixedLoewner/AngularChainWinding.lean), [SeamedChainAssembly](../MixedLoewner/SeamedChainAssembly.lean), [AngularZeroComparisons](../MixedLoewner/AngularZeroComparisons.lean) | Sign-sensitive angular comparison, including the corrections at real zeros |
| Proposition 11.9, high-degree homogeneous estimate | [SingularPhysicalWinding](../MixedLoewner/SingularPhysicalWinding.lean): `singular_physical_winding` | The homogeneous boundary estimate for `n ≥ 2*d-1`; its low-degree counterpart is proved through the terminal quotient below |
| Theorem A, low effective degrees | [EffectiveDegree](../MixedLoewner/EffectiveDegree.lean): `index_bounds_by_effective_degree`, `mixed_bound_of_effective_degree_le_two_order` | The output-order bound closes the low-degree part of A |
| Theorem A, all positive orders | [AllOrderManuscript](../MixedLoewner/AllOrderManuscript.lean): `mixed_loewner_index` | Independent complete proof of A, retained as the main A endpoint |
| High-degree analytic branch estimate | [AnalyticBranchBound](../MixedLoewner/AnalyticBranchBound.lean): `analyticBranchBound`; [AllOrderBranches](../MixedLoewner/AllOrderBranches.lean): `all_order_branch_index` | Proves B for `n ≥ 2*d-1`, using the full-rank analytic crossing argument |

The high-degree development remains because it is used in the final degree split. Its stronger normalization hypotheses are not reused at low degree; the latter uses the retained-rank construction in §§18–22 below.

## Notation

The angular modules use `m = n-d`, `N = m+1`, and `s = d-N = bs.length-m`, with the nonempty operator-factor list written `b::bs` and `d = (b::bs).length`. For a homogeneous input of degree `n=d+m`, the low-degree condition `m < bs.length` is equivalent to `d ≤ n ≤ 2d-2`; isolation in the final analytic theorem further gives `m>0`. The actual terminal row is `D.terminal`, where `D` is the constructed `PrefixFactorization`. Coefficient rows are indexed in descending derivative order: `applyRow k A f = Σ(j=0,…,k) A_j f^(k-j)`.

## Terminal-factor construction (§13.1)

| Paper step | Checked Lean declaration and source | Exact correspondence |
| --- | --- | --- |
| Available angular minors through `N` | `physical_truncated_global_angular_chain`, [TruncatedPositivePrefix](../MixedLoewner/TruncatedPositivePrefix.lean) | Constructs a globally analytic positive Euclidean prefix; does not assert a full chain at this stage. |
| Lemma 13.1, algebraic dimension lower bound | `homogeneous_kernel_finrank_lower`, [HomogeneousKernelDimension](../MixedLoewner/HomogeneousKernelDimension.lean) | Rank-nullity of the actual mixed polynomial map gives dimension at least `d-N`. Its target degree bound is proved for the genuine operator. |
| Homogeneous polynomial realization | `homogeneousPolynomialForm_slope`, `polynomial_kernel_mem_angular_common`, [AngularPolynomialKernel](../MixedLoewner/AngularPolynomialKernel.lean) | A bounded real univariate polynomial is represented by an actual continuous multilinear homogeneous form. Its angular trace lies in both physical rows' kernels. |
| Lemma 13.1, angular dimension bound | `physical_angular_common_kernel_dimension`, [AngularTerminalKernel](../MixedLoewner/AngularTerminalKernel.lean) | The actual homogeneous kernel injects into the common analytic angular kernel. |
| Monic equation uniqueness and jet dimension | `monic_solution_all_jets`, `monic_solution_unique`, `kernelJet_injective`, `kernelJet_surjective_of_finrank`, [TerminalKernelJets](../MixedLoewner/TerminalKernelJets.lean) | Prolonged rows prove uniqueness from zero initial jets. Finite-dimensionality gives all initial jets once the lower dimension bound is known. |
| Proposition 13.2(i),(ii) | `physical_angular_terminal_common_factor`, [AngularTerminalKernel](../MixedLoewner/AngularTerminalKernel.lean) | The terminal kernel equals the common kernel, and the final raw remainder vanishes identically. |
| Exactness of terminal division | `terminal_division_exact`, `prefix_terminal_common_factor`, [TerminalCommonFactor](../MixedLoewner/TerminalCommonFactor.lean) | A lower-order remainder annihilating the full initial-jet space has every coefficient zero. |
| Proposition 13.2(iii) | `physical_angular_quotient_chain`, [TerminalQuotientChain](../MixedLoewner/TerminalQuotientChain.lean) | Constructs actual quotient coefficient rows, a complete positive chain of order `N`, and exact action identities on every analytic input. Periodicity is retained. |
| Every terminal solution is homogeneous | `angular_terminal_kernel_polynomial`, [AngularTerminalKernel](../MixedLoewner/AngularTerminalKernel.lean) | Surjectivity follows from equality of the algebraic and monic analytic kernel dimensions. |
| Corollary 13.3, output nonzero | `effective_terminal_ne_zero`, [EffectiveTerminalWinding](../MixedLoewner/EffectiveTerminalWinding.lean) | A zero terminal output would force both physical top components and hence the effective mixed output to vanish. |
| Corollary 13.3, order cap | `physical_terminal_order_bound`, [TerminalAngularOrder](../MixedLoewner/TerminalAngularOrder.lean) | Interpolate the initial `s`-jet by a terminal-kernel solution, subtract, and lift a putatively excessive output order to more than `n` zero input derivatives. This contradicts the genuine homogeneous degree bound. |
| Terminal periodicity and monodromy | `physical_terminal_pi_periodic`, `physical_terminal_kernel_monodromy`, `physical_terminal_output_monodromy`, [TerminalMonodromy](../MixedLoewner/TerminalMonodromy.lean) | The terminal row is `π`-periodic. All kernel functions have multiplier `(-1)^(s-1)`. The output inherits the input multiplier. |
| Concrete terminal basis and input parity | `physicalTerminalKernelBasis`, `physical_terminal_input_monodromy`, `physical_terminal_eq_wronskian`, [TerminalKernelBasis](../MixedLoewner/TerminalKernelBasis.lean) | The inverse initial-jet map supplies a genuine basis; its Wronskian row is exactly the physical terminal row. The homogeneous input has the same multiplier as the kernel. |

The initial-jet argument is a faithful algebraic implementation of the uniqueness/dimension part of Proposition 13.2. It avoids importing a general differential-equation existence theorem: existence of each required initial jet follows from the already constructed homogeneous solutions and finite-dimensional linear algebra.

## Integral representation and Chebyshev bound (Lemma 6.2 and §13.2)

| Paper step | Checked Lean declaration and source | Exact correspondence |
| --- | --- | --- |
| Integral transform and coefficient formula | `transform`, integral identities and injectivity in [KernelMomentTransform](../MixedLoewner/KernelMomentTransform.lean) | The transform is an actual polynomial whose coefficients are convergent moments; its evaluation agrees with the integral expression. |
| Moment convergence | `physical_density_moments`, [PhysicalIntegralKernelMap](../MixedLoewner/PhysicalIntegralKernelMap.lean), using [KernelRationalIntegrals](../MixedLoewner/KernelRationalIntegrals.lean) | The stable rational weight supplies the required integrability under the exact density-degree bound. |
| Operator action under the integral | `LA_transform_eval`, [KernelOperatorAction](../MixedLoewner/KernelOperatorAction.lean) | The actual differential operator applied to the transform is the falling-factorial multiple of the polynomial-weighted integral. |
| Actual contour integral | `HalfPlane.integral_real_eq_zero`, [HalfPlaneIntegral](../MixedLoewner/HalfPlaneIntegral.lean); `upper_poles_integral_eq_zero`, [KernelRationalIntegrals](../MixedLoewner/KernelRationalIntegrals.lean) | Expanding rectangles in the lower half-plane prove the vanishing integral under a quadratic decay bound; polynomial growth estimates verify that bound for the stable rational integrand. |
| Vanishing by lower-half-plane analyticity | `physical_transform_in_kernel`, [KernelStableRepresentation](../MixedLoewner/KernelStableRepresentation.lean) | The stable rational contour identity annihilates the genuine mixed polynomial image. |
| Proposition 13.4, injective representation | `physicalIntegralKernelMap`, `physicalIntegralKernelMap_injective`, [PhysicalIntegralKernelMap](../MixedLoewner/PhysicalIntegralKernelMap.lean) | Constructs a real linear injection from densities of degree at most `s-1` into the actual homogeneous kernel. Positivity of the square integral proves injectivity. |
| Proposition 13.4, surjectivity | `physicalIntegralKernelMap_surjective`, `homogeneous_kernel_integral_representation`, `angular_terminal_integral_representation`, [PhysicalIntegralKernelRange](../MixedLoewner/PhysicalIntegralKernelRange.lean) | Equality of dimensions proves that every algebraic and angular terminal solution has the integral representation. |
| Polynomial multiplicity Rolle | [PolynomialMultiplicityRolle](../MixedLoewner/PolynomialMultiplicityRolle.lean) | Counts derivative zeros with multiplicity, including zeros retained at multiple input roots and zeros between distinct roots. |
| Polar Rolle endpoint | `polar_rolle_endpoint`, [PolarRolleEndpoint](../MixedLoewner/PolarRolleEndpoint.lean) | The required real-root bound for `(X-c)P' - mP` is proved by reciprocal coordinate change and polynomial Rolle, with the endpoint leading-coefficient condition stated explicitly. |
| Reciprocal root bookkeeping | `translated_reflect_card_roots`, [PolynomialReciprocalRoots](../MixedLoewner/PolynomialReciprocalRoots.lean) | Exact root conservation includes the center multiplicity and any deficit in affine degree. |
| Lemma 6.2 | `polya_schoenberg`, [KernelSchoenbergInduction](../MixedLoewner/KernelSchoenbergInduction.lean) | Complete sign-change induction; the endpoint polar inequality is instantiated with its actual proof, not retained as a final assumption. |
| Parity sharpening | `transform_card_roots_le_degreeBound`, [KernelSchoenbergInduction](../MixedLoewner/KernelSchoenbergInduction.lean) | The common parity of the homogeneous degree and `s-1` gives the exact `s-1` bound. |
| Affine kernel root bound | `homogeneous_kernel_card_roots_le`, [PhysicalKernelRootBound](../MixedLoewner/PhysicalKernelRootBound.lean) | Applies the integral representation and parity-sharpened Pólya–Schoenberg theorem to every nonzero actual kernel polynomial. |
| Rotation invariance of the actual kernel | `mixed_circle_zero_of_angular_common`, `inputSlope_kernel_of_mixed_circle_zero`, [RotatedKernelSlope](../MixedLoewner/RotatedKernelSlope.lean) | Rotates the physical factors and the homogeneous input and proves the resulting slope polynomial still solves the actual operator equation. |
| Root bound in every rotated chart | `angular_common_slope_root_bound`, [PhysicalRotatedKernelRoots](../MixedLoewner/PhysicalRotatedKernelRoots.lean) | Every rotated affine slope polynomial satisfies the same root bound; no full affine-degree assumption is imposed. |
| Angular multiplicity transfer | `zeroJet_le_inputSlope_rootMultiplicity`, [AngularSlopeMultiplicity](../MixedLoewner/AngularSlopeMultiplicity.lean); `angular_zeroJet_sum_le_of_slope_root_bound`, [AngularChebyshevTransfer](../MixedLoewner/AngularChebyshevTransfer.lean) | A finite sample in a half-open projective period fits in a common centered tangent chart. Tangent is injective there, and the nonzero cosine factor preserves multiplicities. |
| Proposition 13.5 | `angular_terminal_kernel_chebyshev`, [TerminalKernelChebyshev](../MixedLoewner/TerminalKernelChebyshev.lean) | Proves `ChebyshevJetBound (analyticKernel s Q) s π` for the actual terminal row, with multiplicity, both parities, and arbitrary half-open projective periods. |

The projective transfer uses a finite-sample formulation. The midpoint of the smallest and largest sampled angles gives a single chart containing the sample because its diameter is strictly less than `π`. This replaces a choice of an exhaustive projective root list, while proving the exact multiplicity hypothesis needed in the paper's relative Rolle argument.

## Relative Rolle and multiplicity bookkeeping (§14)

`ChebyshevJetBound` in [ChebyshevJetSpace](../MixedLoewner/ChebyshevJetSpace.lean) means: for every nonzero member of the specified real analytic function space, every finite sample in a half-open period, and every prescribed vanishing initial jet at those points, the sum of the prescribed lengths is at most `k-1`. It therefore states multiplicity, not merely the number of distinct zeros.

The formal relative Rolle theorem uses analytic coefficient and kernel spaces with a smooth test function. Proposition 14.1 in the paper is stated more generally for smooth coefficients. The formalization does not claim that broader coefficient regularity: the analytic specialization supplies exactly the hypotheses needed by Theorem 14.4 and the physical operators in Theorem B, and those hypotheses are proved at the application.

| Paper step | Checked Lean declaration and source | Exact correspondence |
| --- | --- | --- |
| Nonsingular jet/Wronskian matrix | `chebyshev_basis_wronskian_ne_zero`, [ChebyshevJetSpace](../MixedLoewner/ChebyshevJetSpace.lean); `kernel_basis_wronskian_ne_zero`, [WronskianGeometry](../MixedLoewner/WronskianGeometry.lean) | Nonsingularity follows from the actual multiplicity bound or actual monic initial-jet bijectivity. |
| Wronskian multiplication | `scalarWronskian_mul`, `scalarWronskian_mul_smooth`, [WronskianGeometry](../MixedLoewner/WronskianGeometry.lean) | Multiplication of all columns by `ρ` multiplies the determinant by `ρ^k`, including where `ρ=0`. |
| Monic Wronskian operator | `wronskianRow`, `wronskianRow_apply`, `wronskianRow_annihilates`, [WronskianOperator](../MixedLoewner/WronskianOperator.lean) | The operator is explicitly constructed from cofactors. |
| Coefficient uniqueness | `row_eq_wronskianRow_at`, [WronskianRowUniqueness](../MixedLoewner/WronskianRowUniqueness.lean) | Any monic row annihilating the nonsingular family equals the constructed Wronskian row. |
| Reduced Chebyshev space | `exists_chebyshev_reduction`, [ChebyshevKernelReduction](../MixedLoewner/ChebyshevKernelReduction.lean) | Constructs the vanishing hyperplane, divides by the explicit projective sine, and derives the reduced basis, parity, and multiplicity bound. |
| Differentiated Wronskian quotient | `wronskian_ratio_derivative`, [WronskianReduction](../MixedLoewner/WronskianReduction.lean) | Proves the scalar differentiation identity used in the paper's induction. |
| Distinguished-ray correction | `relative_rolle_distinguished_zero`, `relative_rolle_step_samples`, [RelativeRolleStep](../MixedLoewner/RelativeRolleStep.lean) | Recovers the zero at the chosen ray when it would otherwise be lost in the cyclic count. |
| Proposition 14.1, analytic specialization in every positive order | `relative_rolle_samples`, [RelativeRolle](../MixedLoewner/RelativeRolle.lean) | Every finite sample of simple input zeros gives equally many distinct actual output zeros. It applies to smooth inputs and the specified actual analytic kernel. No Barner theorem is assumed. |
| Exact monic order drop | `monic_output_scalarJet`, `monic_output_order`, `monic_input_order_cap`, [MonicOutputMultiplicity](../MixedLoewner/MonicOutputMultiplicity.lean) | If input order is at least the differential order, output order is exactly their difference. The output cap implies the required local high-order range. |
| Period-cut bookkeeping | `period_credit_of_rootfree`, [PeriodicZeroRotation](../MixedLoewner/PeriodicZeroRotation.lean); `scalar_order_monodromy`, [ScalarMonodromy](../MixedLoewner/ScalarMonodromy.lean) | Moves a root-free cut to any half-open period and preserves actual multiplicity weights. |
| Weighted finite sums | `sum_credit_union_of_zero_sets`, [WeightedCreditSums](../MixedLoewner/WeightedCreditSums.lean) | The union of input and output zero centers preserves both weighted sums because the weight at a nonzero value is zero. |

## Polynomial models, local replacements, and weighted Rolle (§14.2: Lemma 14.3 and Theorem 14.4)

Write `χ_q(m)=min(m,2*q-m)`. The local constructions produce actual finite sets of simple real zeros and prove that those sets exhaust the whole closed interval. Their counts are subsequently transferred to actual smooth cutoff patches.

| Paper step | Lean entry point | Correspondence |
| --- | --- | --- |
| Polynomial Rolle and simplicity | `iterated_derivative_roots_simple_of_top_nonvanishing`, [PolynomialSimpleRolle](../MixedLoewner/PolynomialSimpleRolle.lean); `smooth_zero_sample_card_le`, [SmoothFiniteRolle](../MixedLoewner/SmoothFiniteRolle.lean) | Ordered Rolle samples and multiplicity bounds force the exact count and simplicity; the smooth interval version excludes additional low-case roots |
| Lemma 14.3, fully real model | `exists_monic_real_simple_derivatives`, [PolynomialSimpleRolle](../MixedLoewner/PolynomialSimpleRolle.lean); `exists_simple_real_polynomial_profile`, [SimpleRealPolynomialProfile](../MixedLoewner/SimpleRealPolynomialProfile.lean) | A monic polynomial with distinct real roots supplies the model for the low case |
| Lemma 14.3, general weighted model | `even_derivative_positive`, [PolynomialSymmetricModel](../MixedLoewner/PolynomialSymmetricModel.lean); `symmetricModel`, [PolynomialSymmetricSamples](../MixedLoewner/PolynomialSymmetricSamples.lean); `polynomial_model`, [PolynomialWeightedModel](../MixedLoewner/PolynomialWeightedModel.lean) | Constructs a monic degree-`m` polynomial whose input and `k`-th derivative have exactly `χ_(N+k)(m)` and `χ_N(m-k)` simple real roots |
| Persistence of simple roots | `compact_simple_root_persistence`, [AnalyticSimpleRootPersistence](../MixedLoewner/AnalyticSimpleRootPersistence.lean) | The analytic implicit-function theorem constructs the actual branches; compactness rules out additional roots in the chosen scaled interval |
| High-multiplicity perturbation and its charts | [HighMultiplicityPerturbation](../MixedLoewner/HighMultiplicityPerturbation.lean), [ReciprocalChartConfinement](../MixedLoewner/ReciprocalChartConfinement.lean), [ScaledPolynomialRootCount](../MixedLoewner/ScaledPolynomialRootCount.lean) | Constructs the paper's polynomial perturbation, its regular scaled profile, and its real reciprocal profile; proves confinement and exact unscaled counts |
| High-multiplicity local counts | `high_multiplicity_local_replacement`, [HighMultiplicityLocalCount](../MixedLoewner/HighMultiplicityLocalCount.lean) | For `m>k`, both exact simple counts hold simultaneously on every sufficiently small fixed interval, before the perturbation parameter is chosen |
| Low-multiplicity kernel interpolation | `kernel_monomial_interpolants`, [KernelJetPerturbation](../MixedLoewner/KernelJetPerturbation.lean); `exists_low_multiplicity_kernel_split`, [LowMultiplicityPerturbation](../MixedLoewner/LowMultiplicityPerturbation.lean) | Actual analytic kernel functions interpolate the monomial jets and split the input without changing its operator output |
| Low-case output resolution | `analytic_parity_shift`, [AnalyticParityShift](../MixedLoewner/AnalyticParityShift.lean); `low_multiplicity_output_resolution`, [LowMultiplicityOutput](../MixedLoewner/LowMultiplicityOutput.lean) | A signed small perturbation resolves an output zero of order `l` into exactly `l % 2` simple real zeros |
| Low-case input count | `scaled_rolle_root_count`, [ScaledRolleRootCount](../MixedLoewner/ScaledRolleRootCount.lean); `exists_low_input_resolution_on`, [LowMultiplicityInput](../MixedLoewner/LowMultiplicityInput.lean) | The real scaled model gives `m` simple roots, and a nonzero `m`-th derivative on the fixed interval proves these are all roots |
| Sequential low-case replacement | `low_multiplicity_local_replacement`, `low_multiplicity_local_replacement_nonzero_output`, [LowMultiplicityReplacement](../MixedLoewner/LowMultiplicityReplacement.lean) | Fixes a common radius before either parameter; resolves the output first and then splits the input while preserving that output exactly. The nonzero-output case needs only the kernel perturbation |
| Actual cutoff compatibility | `singleCutoffPatch_eventually_zero_free`, `cutoff_patch_of_local_zeros`, [LocalRolleCutoff](../MixedLoewner/LocalRolleCutoff.lean) | Proves zero-freeness of the genuine patched input and output on the compact transition annulus, including its boundaries |
| Actual low/high patches | `low_multiplicity_local_patch`, `low_multiplicity_local_patch_nonzero_output`, [LowMultiplicityLocalPatch](../MixedLoewner/LowMultiplicityLocalPatch.lean); `high_multiplicity_local_patch`, [HighMultiplicityLocalPatch](../MixedLoewner/HighMultiplicityLocalPatch.lean) | Constructs compactly supported smooth replacements with exact simple zero sets. The low patch chooses the output parameter before the kernel parameter, checking the actual cutoff annulus at both steps |
| Arbitrary zero centers | `analyticKernelTranslationEquiv`, initial-jet identities in [RowTranslation](../MixedLoewner/RowTranslation.lean); `localRollePatch_translate`, [LocalRollePatchTranslation](../MixedLoewner/LocalRollePatchTranslation.lean) | Translates the actual operator, analytic kernel, jets, support, and finite zero sets; preserves both cardinalities |
| Local weighted comparison | `weighted_rolle_local_patch`, [WeightedRolleLocalPatch](../MixedLoewner/WeightedRolleLocalPatch.lean) | Classifies low/high and nonzero cases, and proves the required input credit and output-credit upper bound at each center |
| Finite neighborhoods and global gluing | [FiniteZeroNeighborhoods](../MixedLoewner/FiniteZeroNeighborhoods.lean); `glue_local_rolle_patches`, [WeightedRolleGlobalGluing](../MixedLoewner/WeightedRolleGlobalGluing.lean); [SmoothPeriodization](../MixedLoewner/SmoothPeriodization.lean) | Chooses disjoint neighborhoods, sums actual compact corrections, and constructs a smooth signed-periodic perturbation with exact global zero sets |
| Finite weighted assembly | `relative_weighted_bound_of_local_patches`, [WeightedRollePatchAssembly](../MixedLoewner/WeightedRollePatchAssembly.lean) | Applies the proved relative Rolle theorem to that smooth perturbation and sums the actual local cardinalities |
| Theorem 14.4 | `weighted_rolle_anchored`, [WeightedRolle](../MixedLoewner/WeightedRolle.lean) | The complete weighted inequality for the actual monic operator and analytic Chebyshev kernel, with the paper's monodromy and output-order cap. No local-patch existence or smoothing premise remains |

Three proof substitutions in this section are explicit:

1. **Polynomial model verification.** The model is the paper's product of split real factors and powers of `1+x²`. The implementation chooses the split parameters symmetrically. Positivity of an appropriate derivative, which is an even polynomial, together with ordinary and multiplicity Rolle, proves the exact simple counts. This replaces the two-scale complex-root verification of the model.
2. **Excluding escaping roots.** The high-case perturbation is unchanged. A real reciprocal chart `ε=t*x` has a nonzero central coefficient. Under differentiation its regular profile transforms by `m*H+x*H_x-t*H_t`; the required output coefficient remains nonzero. This excludes roots between the scaled and fixed intervals. Compact analytic simple-root persistence then supplies the exact counts. This replaces the two-disk Rouché argument at this step; it does not replace the analytic preparation used elsewhere in the proof.
3. **Low-case particular solution.** Instead of solving `Av=1` throughout a neighborhood, take `v=x^k/k!`. Monicity gives `Av(0)=1`, so `Av` is a positive analytic unit nearby and `A(g+ηv)=Av*(Ag/Av+η)`. The parity argument applies to the actual quotient. Kernel-jet interpolation then preserves the resolved output exactly. The common interval is fixed before either small parameter is selected.

## Homogeneous completion (§15)

| Paper step | Checked Lean declaration and source | Exact correspondence |
| --- | --- | --- |
| Physical top pair after terminal factorization | `physical_quotient_periodic_profiles`, [LowDegreePeriodicProfiles](../MixedLoewner/LowDegreePeriodicProfiles.lean) | The complete quotient chain acts on `h=R_N g`; its first two profiles give the original complex mixed output divided by its angular principal symbol. The imaginary factor is positive in every degree. |
| Winding contribution of the principal symbol | `singular_quotient_physical_winding`, [SingularQuotientWinding](../MixedLoewner/SingularQuotientWinding.lean) | Uses the already proved principal-symbol winding `-d` and positive imaginary scaling. Real angular zeros are allowed through the prescribed upper holomorphic parallel. |
| Exact open-disk winding representative | `effective_terminal_multiplicity_bound`, [EffectiveTerminalWinding](../MixedLoewner/EffectiveTerminalWinding.lean) | Bounds the terminal weighted zero sum by `2*(enclosed(initialAngular,1)-e+d)`, where this is the actual leading-output upper winding. |
| Two projective periods give the full-turn sum | `full_period_credit_of_half`, [PeriodicZeroCreditTransfer](../MixedLoewner/PeriodicZeroCreditTransfer.lean) | Partitions translated finite zero sets into two half-open periods, avoiding a separate antipodal multiplicity argument. |
| Final homogeneous assembly helper | `homogeneousTangentEstimate_of_terminal_half_credit`, [LowDegreeHomogeneousEstimate](../MixedLoewner/LowDegreeHomogeneousEstimate.lean) | Combines the actual terminal winding estimate with a half-period weighted comparison. Its comparison premise is supplied by the proved weighted Rolle theorem and the actual terminal-kernel data. |
| Root-free period cut and final homogeneous estimate | `homogeneousTangentEstimate_of_terminal_rootfree_credit`, [LowDegreeRootFreeAssembly](../MixedLoewner/LowDegreeRootFreeAssembly.lean); `homogeneousTangentEstimate_low`, `homogeneousTangentEstimate_all`, [AllDegreeHomogeneousEstimate](../MixedLoewner/AllDegreeHomogeneousEstimate.lean) | Applies `weighted_rolle_anchored` to the constructed terminal operator and proves the actual homogeneous tangent-credit estimate; no weighted-comparison premise remains at the final endpoints. |

The winding comparison treats zeros of the homogeneous output on the real circle by upper parallel displacement. It does not infer a zero-free circle for a homogeneous output by shrinking its radius.

## Local analytic continuation and retained-rank induction (§§16–22)

The new low-degree argument uses the retained rank `R = n-d`. The normalizing inequality needed at rank `r` is `n ≥ d+r`, so every retained rank is legitimate. The terminal residual is kept as an actual field and transported to descendant charts; it is never set to zero by convention.

| Updated paper step | Checked Lean entry points | Mathematical content |
| --- | --- | --- |
| §§16–17, projection and preparation | [CharacteristicOperator](../MixedLoewner/CharacteristicOperator.lean), [RealGermPair](../MixedLoewner/RealGermPair.lean), [GeometricRay](../MixedLoewner/GeometricRay.lean), [MeasuredChart](../MixedLoewner/MeasuredChart.lean) | Actual real projections, Puiseux charts, and crossing data of the prepared analytic fields |
| §18, restriction at a retained rank | [LowRankRestriction](../MixedLoewner/LowRankRestriction.lean): `physical_mixed_kernel_at_rank`, `matching_kernel_at_degree`; [LowRankPositive](../MixedLoewner/LowRankPositive.lean): `recentered_input_response_lowRank`, `recentered_output_response_lowRank` | Actual convergent characteristic kernels and uniquely determined responses under `E ≥ d+r` |
| §18, truncated decomposition | [LowRankCutoff](../MixedLoewner/LowRankCutoff.lean): `truncated_cutoff_family`; [LowRankSpectrum](../MixedLoewner/LowRankSpectrum.lean): `physical_retained_spectrum`; [RetainedResidualPhysical](../MixedLoewner/RetainedResidualPhysical.lean): `exists_physical_retained_residual` | Analytic retained amplitudes and an actual endpoint residual, with all prescribed trace identities |
| §19, first comparison and absorption | [RetainedFirstPrimitive](../MixedLoewner/RetainedFirstPrimitive.lean): `RetainedCutoffFit.first_primitive_of_pair`; [RetainedConsecutiveFits](../MixedLoewner/RetainedConsecutiveFits.lean): `retained_consecutive_cutoff_fit_pair`; [RetainedAdjacentCoefficient](../MixedLoewner/RetainedAdjacentCoefficient.lean): `RetainedCutoffFit.absorption_coefficient` | The initial and consecutive fits use the actual primitive fields and positive absorption coefficients |
| §20, input contribution | [LowRankRestriction](../MixedLoewner/LowRankRestriction.lean): `residual_companion_profile_at_rank`, `residual_input_transfer_at_rank` | Constructs the actual zero-jet residual profile and transports the input contribution to the finer chart |
| §20, inherited kernel contribution | [ResidualNormalization](../MixedLoewner/ResidualNormalization.lean): `zero_input_improved_normalization`; [ResidualTaylorTransport](../MixedLoewner/ResidualTaylorTransport.lean): `inherited_field_taylor_transport`; [ResidualKernelTransport](../MixedLoewner/ResidualKernelTransport.lean): `residual_inherited_kernel_transport` | Improves the zero-input correction's normalization, cancels the matching Taylor polynomials, and obtains the inherited companion weight `ω+r*(η-δ)` |
| §20, combined residual estimate | [ResidualTransport](../MixedLoewner/ResidualTransport.lean): `residual_two_source_transport`; [LowRankTerminalCompanion](../MixedLoewner/LowRankTerminalCompanion.lean): `corrected_terminal_companion_on_fit_lowRank` | Proves the actual finer-chart minimum weight `min (H+(r+1)*δ+r*η) (ω+r*(η-δ))`; the terminal companion theorem proves that the residual lies strictly beyond the surviving retained rank |
| §§20–21, physical rank coefficients and faces | [LowRankChartM5](../MixedLoewner/LowRankChartM5.lean): `m5_from_parent_charts_lowRank`; [LowRankFieldFace](../MixedLoewner/LowRankFieldFace.lean): `actual_retained_rank_face` | Constructs the positive rank multiplier and actual leading companion face from retained modes, higher-order terms, and the transported residual |
| §21, realizing every descendant comparison | [LowRankFittedComparison](../MixedLoewner/LowRankFittedComparison.lean): `descendant_comparison_lowRank`; [RetainedPhysicalComparisons](../MixedLoewner/RetainedPhysicalComparisons.lean): `primitive_rows_of_retained_fits`; [LowRankRawCutoff](../MixedLoewner/LowRankRawCutoff.lean): `retainedCutoffWitness_of_raw` | Constructs all required physical comparisons, instead of assuming their existence in an induction certificate |
| §21, recursive split and moving children | [LowRankProperSplit](../MixedLoewner/LowRankProperSplit.lean): `proper_split_from_retained_comparisons`; [RetainedDriftChild](../MixedLoewner/RetainedDriftChild.lean): `retainedPolynomial_measured_child_on_assignment`, `retainedDrift_measured_child_on_assignment` | Performs the finite signed induction and realizes the moving polynomial and drift descendants using the retained physical comparisons |
| §§21–22, exit and sector counts | [RetainedSectorEndpoint](../MixedLoewner/RetainedSectorEndpoint.lean): `retained_exit_terms`, `ray_bound_of_retained_exits`, `sector_bound_of_retained_exits` | Long positive exits have rank below `R`; short exits close by actual count and parity. This includes rank one, without imposing the former high-degree floor |
| Theorem 16.3 / §22, low-degree local cap | [AllDegreeLocalCap](../MixedLoewner/AllDegreeLocalCap.lean): `prepared_sector_at_low_degree` | Proves `DegreePreparedSectorCap d (d+R) (d+R)` for `0<d`, `R<d`, with every local fit, comparison, and residual estimate supplied |
| §12, angular argument principle | [AllDegreeHomogeneousTransfer](../MixedLoewner/AllDegreeHomogeneousTransfer.lean): `analytic_effective_packet_credit_of_disk_credit` | Transfers the actual homogeneous boundary root count to the small-circle analytic index plus inward zero mass |
| §23, antipodal pairing and tangent lines | [AllDegreeHomogeneousTransfer](../MixedLoewner/AllDegreeHomogeneousTransfer.lean): `analytic_projective_packet_bound_of_disk_credit`, `analytic_paired_tangent_bound_of_disk_credit` | Counts both oriented rays and keeps the actual inward packet masses |
| §23, intrinsic branches | [AllDegreeAnalyticBridge](../MixedLoewner/AllDegreeAnalyticBridge.lean): `intrinsic_branch_index_of_estimates` | Applies the sector cap to the effective analytic tail and identifies the prepared counts with the proof-side `branchNumber`, subsequently identified with the public finite half-total |
| Degree split and final assembly | [AllDegreeFinalReduction](../MixedLoewner/AllDegreeFinalReduction.lean): `theoremB_of_homogeneous` | Combines `homogeneousTangentEstimate_low`, the proved local cap, and the retained high-degree theorem in the final public proof |

In the trace modules, `e` denotes the ramification index, not the effective excess `n-d`. A normalizing weight `k=e*n` satisfies `k ≥ e*(d+r)` precisely in the retained range. With old and new chart exponents `e+δ < e+η`, the integer weight `ω+r*(η-δ)` is the ramified version of the inherited residual term. The finite induction consumes actual sheet counts, orders, signs, and companion profiles.

The implementation retains the paper's analytic preparation and crossing strategy. The formal split between short and long exits makes the rank restriction explicit: at a long exit, `d+i` is strictly smaller than the node degree, which is at most `d+R`, so `i<R`. This supplies exactly the retained estimates that the recursive argument uses.

## Final theorem endpoints and audit

| Endpoint | Checked source | Scope and final dependency |
| --- | --- | --- |
| `MainTheorems.theoremA : TheoremA` | [Proofs](../MixedLoewner/Proofs.lean) | All positive orders, via `mixed_loewner_index` |
| `MainTheorems.theoremB_high_degree : TheoremBHighDegree` | [Proofs](../MixedLoewner/Proofs.lean) | The retained `n ≥ 2*d-1` branch of the final proof |
| `Analytic.homogeneousTangentEstimate_low` | [AllDegreeHomogeneousEstimate](../MixedLoewner/AllDegreeHomogeneousEstimate.lean) | The low-degree homogeneous estimate with the terminal weighted comparison fully supplied |
| `prepared_sector_at_low_degree` | [AllDegreeLocalCap](../MixedLoewner/AllDegreeLocalCap.lean) | The low-degree local sector estimate with every retained comparison and residual construction supplied |
| `MainTheorems.theoremB : TheoremB` | [Proofs](../MixedLoewner/Proofs.lean), via [AllDegreeFinalReduction](../MixedLoewner/AllDegreeFinalReduction.lean): `theoremB_of_homogeneous`, then StatementBridge: `theoremB_of_branchNumber` | The unrestricted public statement, including effective-input, index and branch-count existence and uniqueness and finite support |

The final theorem does not assume any terminal-kernel representation, Chebyshev bound, polar Rolle theorem, local replacement, or prepared sector estimate as an unproved certificate. The intermediate constructions listed above supply these results. The degree split is internal to the proof and adds no hypothesis to `TheoremB`.

[VerifyMainDefinitions](../VerifyMainDefinitions.lean) checks the complete six-file public definition boundary. [VerifyManuscript](../VerifyManuscript.lean) checks the exact main theorem types and fails on any nonstandard axiom dependency. [VerifyAll](../VerifyAll.lean) audits the retained kernel-safe declarations. The accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`; `sorryAx` and new postulated mathematical axioms are excluded.

Every project import is recorded in [PROJECT_IMPORTS.json](../verification/PROJECT_IMPORTS.json). The public definition edges and complete external closure are recorded in [MAIN_DEFINITION_DEPENDENCIES.json](../verification/MAIN_DEFINITION_DEPENDENCIES.json) and [MAIN_TRANSITIVE_IMPORTS.json](../verification/MAIN_TRANSITIVE_IMPORTS.json). Exact external revisions are in [lake-manifest.json](../lake-manifest.json). [CLEANUP.json](../verification/CLEANUP.json) records obsolete development files removed from the earlier package.

Some inherited source comments use numbering from the preceding exposition. This map uses the updated paper's section numbers and identifies the checked source declarations directly.

## Manuscript update correspondence

The updated introduction adds the Titus discussion in Remark 1.3 and Lemma 1.4. Theorem A and B in §1.5 retain the hypotheses and conclusions checked by the formalization. The proof sections remain §§2–24. The Titus equivalence lemma and historical discussion are not separate audited Lean endpoints. The Lean source files are unchanged from the verified release; see [MANUSCRIPT_UPDATE.json](../verification/MANUSCRIPT_UPDATE.json).
