module

public import PaperLib.Geometry.SymplecticFloer.ArnoldConjecture
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.Arnold
import PaperLib.Geometry.Symplectic.Cohomology
import Mathlib.Algebra.Field.ULift
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ModelWithCorners.ModelHomeomorph
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# Corollaries of the Hamiltonian Arnold Bound, Conley–Zehnder Torus Bounds, and Open Conjectures

This module develops four bodies of results complementing the canonical Hamiltonian Arnold
megatheorem `TauCeti.SmoothTwoForm.IsSymplectic.arnold_fixed_point_bound`:

1. **Under standard Lean axioms, universal Betti lower bounds**: on path-connected spaces $b_0(X;
   k) = 1$; on
   nonempty compact locally path-connected spaces (including all closed manifolds)
   $1 \le b_0(X; k) \le B_d(X; k)$; on every closed connected symplectic $2n$-manifold $(M, \sigma)$
   the symplectic orientation yields a rational fundamental class so $b_{2n}(M; \mathbb{Q}) = 1$
   and hence $2 \le B_{2n}(M; \mathbb{Q})$ whenever $n \ge 1$; and on any closed nonempty
   symplectic $2n$-manifold whose even de Rham cohomology groups are finite-dimensional,
   $1 \le \dim_{\mathbb{R}} H^{2r}_{\mathrm{dR}}(M)$ for all $r \le n$ and
   $n + 1 \le \sum_{j = 0}^{2n} \dim_{\mathbb{R}} H^j_{\mathrm{dR}}(M)$.
2. **standard Lean axioms $2n$-torus $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$**: for every $n
   \in \mathbb{N}$,
   the product torus `torusN n := Fin (2 * n) → AddCircle (1 : ℝ)` equipped with
   $\omega_{\mathrm{std}} = \sum_{i = 0}^{n - 1} dt_{2i} \wedge dt_{2i + 1}$ is a closed symplectic
   manifold with $b_m(\mathbb{T}^d; k) = \binom{d}{m}$ and $B_d(\mathbb{T}^d; k) = 2^d$ over any
   field $k$, and the irrational translation shifting coordinate $0$ by $\sqrt{2}$ is a smooth
   symplectomorphism whose positive iterates are all fixed-point free whenever $n \ge 1$.
3. **`@[megatheorem_corollary]` consequences of `arnold_fixed_point_bound`**: unconditional
   existence of a fixed point for *every* Hamiltonian diffeomorphism (with **no** nondegeneracy
   hypothesis) and of a $1$-periodic orbit for every smooth $1$-periodic Hamiltonian on every
   nonempty closed symplectic manifold; the lower bound $2 \le \#\mathrm{Fix}(\varphi)$ on every
   closed connected symplectic $2n$-manifold ($n \ge 1$); the Conley–Zehnder $2^{2n}$ fixed-point
   and $1$-periodic orbit lower bounds on $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$;
   non-Hamiltonicity of the higher-dimensional irrational toral translation for all $n \ge 1$; and
   the $n + 1$ fixed-point lower bound whenever all even Betti numbers up to $2n$ are positive.
4. **Canonical open-conjecture `Prop` definitions (proved under standard Lean axioms, never
   `megatheorem`)**: the
   minimum generating cardinality `minGeneratingCard`, the open `IntegralArnoldConjecture`
   (integral-coefficient homological lower bound for nondegenerate Hamiltonian diffeomorphisms),
   and the open `DegenerateArnoldConjecture` (minimal critical-point lower bound for arbitrary,
   possibly degenerate Hamiltonian diffeomorphisms via `DegenerateArnoldCriticalNumberStatement`),
   together with (under standard Lean axioms) conditional corollaries and the unconditional
   autonomous witness.

## Main declarations

- **standard Lean axioms Betti lower bounds**: `bettiNumber_zero_eq_one_of_pathConnectedSpace`,
  `bettiNumber_zero_eq_card_zerothHomotopy`, `one_le_bettiNumber_zero_of_compactSpace`,
  `one_le_totalBettiNumber_of_compactSpace`, `bettiNumber_top_eq_one_of_isSymplectic`,
  `two_le_totalBettiNumber_of_isSymplectic`, `one_le_finrank_deRhamCohomology_even`,
  `succ_le_totalDeRhamBetti_of_isSymplectic`, `succ_le_totalBettiNumber_of_even_betti_pos`.
- **standard Lean axioms $2n$-torus**: `torusN`, `torusSymplecticFormN`,
  `eval₂_torusSymplecticFormN`,
  `isSymplectic_torusSymplecticFormN`, `bettiNumber_torus_pi`, `totalBettiNumber_torus_pi`,
  `torusIrrationalTranslationN`, `contMDiff_torusIrrationalTranslationN`,
  `mpullback_torusIrrationalTranslationN_torusSymplecticFormN`,
  `fixedPoints_iterate_torusIrrationalTranslationN`, `fixedPoints_torusIrrationalTranslationN`,
  `encard_fixedPoints_torusIrrationalTranslationN_lt_totalBettiNumber`.
- **Megatheorem corollaries (`@[megatheorem_corollary]`)**:
  `SmoothTwoForm.IsSymplectic.nonempty_fixedPoints_of_isHamiltonianDiffeomorphism`,
  `SmoothTwoForm.IsSymplectic.exists_fixedPoint_of_isHamiltonianDiffeomorphism`,
  `SmoothTwoForm.IsSymplectic.exists_periodicSolution_of_isHamiltonianDiffeomorphism`,
  `SmoothTwoForm.IsSymplectic.two_le_encard_fixedPoints_of_isSymplectic`,
  `SmoothTwoForm.IsSymplectic.two_le_ncard_fixedPoints_of_isSymplectic`,
  `conley_zehnder_torus_fixed_point_bound`, `conley_zehnder_torus_fixed_point_ncard_bound`,
  `conley_zehnder_torus_periodicSolutions_bound`,
  `not_isHamiltonianDiffeomorphism_torusIrrationalTranslationN`,
  `SmoothTwoForm.IsSymplectic.succ_le_encard_fixedPoints_of_even_betti_pos`,
  `SmoothTwoForm.IsSymplectic.succ_le_ncard_fixedPoints_of_even_betti_pos`.
- **Canonical open conjectures ((under standard Lean axioms) `Prop`)**: `minGeneratingCard` (`_def`,
  `minGeneratingCard_le_of_span_eq_top`, `minGeneratingCard_eq_zero_of_subsingleton`,
  `LinearEquiv.minGeneratingCard_eq`), `SmoothTwoForm.IntegralArnoldBound`,
  `IntegralArnoldConjecture` (`_def`, `_iff`, `.encard_fixedPoints_ge`,
  `.encard_periodicSolutions_ge`), `DegenerateArnoldConjecture` (`_def`, `_iff`,
  `.degenerateArnoldCriticalNumberStatement`, `.minCriticalCount_le_encard_fixedPoints`,
  `.two_le_encard_fixedPoints_of_nontrivial`, `.lsCupLength_add_one_le_encard_fixedPoints`),
  and `SmoothTwoForm.IsSymplectic.degenerateArnoldCriticalNumberStatement_of_autonomous`.
-/

public section

noncomputable section

open CategoryTheory Function Module Set
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

/-! ### Under standard Lean axioms, universal Betti lower bounds -/

section UniversalBettiBounds

/-- On any path-connected topological space $X$ and any division ring $k$, the zeroth Betti
number satisfies $b_0(X; k) = 1$. -/
theorem bettiNumber_zero_eq_one_of_pathConnectedSpace
    (k : Type u) [DivisionRing k] (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] :
    bettiNumber k X 0 = 1 := by
  rw [bettiNumber_def,
    (asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of k k))).toLinearEquiv.finrank_eq]
  exact Module.finrank_self k

/-- On any compact locally path-connected space $X$ and any division ring $k$, the zeroth Betti
number equals the number of path components $\lvert \pi_0(X) \rvert$. -/
theorem bettiNumber_zero_eq_card_zerothHomotopy
    (k : Type u) [DivisionRing k] (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [LocallyPathConnectedSpace X] :
    bettiNumber k X 0 = Nat.card (ZerothHomotopy X) := by
  classical
  have : Fintype (ZerothHomotopy X) := Fintype.ofFinite _
  let e₁ := ((TopCat.of X).singularHomology₀Iso (ModuleCat.of k k) ≪≫
    ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  let e₂ := DirectSum.linearEquivFunOnFintype k (ZerothHomotopy X) (fun _ ↦ k)
  rw [bettiNumber_def, (e₁.trans e₂).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- On any nonempty compact locally path-connected space $X$ (in particular any nonempty compact
manifold) and any division ring $k$, the zeroth Betti number is at least $1$. -/
theorem one_le_bettiNumber_zero_of_compactSpace
    (k : Type u) [DivisionRing k] (X : Type u) [TopologicalSpace X]
    [Nonempty X] [CompactSpace X] [LocallyPathConnectedSpace X] :
    1 ≤ bettiNumber k X 0 := by
  have : Nonempty (ZerothHomotopy X) := ⟨ZerothHomotopy.mk (Classical.arbitrary X)⟩
  rw [bettiNumber_zero_eq_card_zerothHomotopy k X]
  exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

/-- On any nonempty compact locally path-connected space $X$, any division ring $k$, and any
degree bound $d \in \mathbb{N}$, the total Betti number satisfies $1 \le B_d(X; k)$. -/
theorem one_le_totalBettiNumber_of_compactSpace
    (k : Type u) [DivisionRing k] (X : Type u) [TopologicalSpace X]
    [Nonempty X] [CompactSpace X] [LocallyPathConnectedSpace X] (d : ℕ) :
    1 ≤ totalBettiNumber k X d :=
  (one_le_bettiNumber_zero_of_compactSpace k X).trans
    (bettiNumber_le_totalBettiNumber k X (Nat.zero_le d))

/-- A boundaryless charted space modelled on a real normed space is locally path-connected. -/
private theorem locallyPathConnectedSpace_of_boundaryless
    {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] :
    LocallyPathConnectedSpace M := by
  have : LocallyPathConnectedSpace H' := I.toHomeomorph.symm.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H' M

/-- Auxiliary type synonym used to rechart a boundaryless manifold onto a Euclidean model space
without introducing `ChartedSpace` instance diamonds. -/
private structure RechartedManifold (M : Type) where
  val : M

private def rechartedEquiv (M : Type) : RechartedManifold M ≃ M where
  toFun := RechartedManifold.val
  invFun := RechartedManifold.mk
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bettiNumber_top_eq_one_of_oriented_pos
    {E H' : Type*} {M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (o : Manifold.Orientation I M (Fin (m + 1))) :
    bettiNumber ℚ M (m + 1) = 1 := by
  let F := EuclideanSpace ℝ (Fin (m + 1))
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofFinrankEq E F (hm.trans finrank_euclideanSpace_fin.symm)).toContinuousLinearEquiv
  have hrange : e '' Set.range I = Set.range 𝓘(ℝ, F) := by
    rw [I.range_eq_univ, Set.image_univ, e.surjective.range_eq,
      ModelWithCorners.range_eq_univ]
  let Φ : H' ≃ₘ^∞⟮I, 𝓘(ℝ, F)⟯ F :=
    { toEquiv := (e.modelHomeomorph hrange).toEquiv
      contMDiff_toFun := e.contMDiff_modelHomeomorph hrange
      contMDiff_invFun := e.contMDiff_modelHomeomorph_symm hrange }
  let : TopologicalSpace (RechartedManifold M) :=
    TopologicalSpace.induced RechartedManifold.val ‹TopologicalSpace M›
  let homeo : RechartedManifold M ≃ₜ M :=
    { toEquiv := rechartedEquiv M
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  have : T2Space (RechartedManifold M) := homeo.isEmbedding.t2Space
  have : CompactSpace (RechartedManifold M) :=
    ⟨by
      rw [← Set.image_univ_of_surjective homeo.symm.surjective]
      exact isCompact_univ.image homeo.symm.continuous⟩
  have : ConnectedSpace (RechartedManifold M) :=
    { isPreconnected_univ := by
        rw [← Set.image_univ_of_surjective homeo.symm.surjective]
        exact isPreconnected_univ.image _ homeo.symm.continuous.continuousOn
      toNonempty := ⟨homeo.symm (Classical.arbitrary M)⟩ }
  let : ChartedSpace F H' :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let : ChartedSpace H' (RechartedManifold M) :=
    { atlas :=
        (fun c : OpenPartialHomeomorph M H' ↦ homeo.toOpenPartialHomeomorph ≫ₕ c) '' atlas H' M
      chartAt x := homeo.toOpenPartialHomeomorph ≫ₕ chartAt H' x.val
      mem_chart_source x := by simp [homeo, rechartedEquiv, mem_chart_source]
      chart_mem_atlas x := ⟨chartAt H' x.val, chart_mem_atlas H' x.val, rfl⟩ }
  let : ChartedSpace F (RechartedManifold M) := ChartedSpace.comp F H' (RechartedManifold M)
  have : IsManifold I ∞ (RechartedManifold M) := by
    refine { compatible := ?_ }
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    change (homeo.toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ
      (homeo.toOpenPartialHomeomorph ≫ₕ c') ∈ contDiffGroupoid ∞ I
    have heq : (homeo.toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ
        (homeo.toOpenPartialHomeomorph ≫ₕ c') = c.symm ≫ₕ c' := by
      ext y <;> simp [homeo, rechartedEquiv]
    rw [heq]
    exact HasGroupoid.compatible hc hc'
  have : IsManifold 𝓘(ℝ, F) ∞ (RechartedManifold M) :=
    Φ.isManifold_chartedSpaceComp (RechartedManifold M)
  have : IsManifold 𝓘(ℝ, F) 1 (RechartedManifold M) :=
    IsManifold.of_le (n := ∞) (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hval_chart (x : RechartedManifold M) :
      writtenInExtChartAt 𝓘(ℝ, F) I x RechartedManifold.val
        =ᶠ[𝓝 (extChartAt 𝓘(ℝ, F) x x)] e.symm := by
    have hopen : (extChartAt 𝓘(ℝ, F) x).target ∈ 𝓝 (extChartAt 𝓘(ℝ, F) x x) :=
      (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
    filter_upwards [hopen] with y hy
    have hΦmem : Φ.symm y ∈ (chartAt H' x.val).target := by
      rw [extChartAt_target, ModelWithCorners.range_eq_univ, Set.inter_univ,
        modelWithCornersSelf_coe_symm, Set.preimage_id] at hy
      exact hy.2.1
    have h1 : (extChartAt 𝓘(ℝ, F) x).symm y =
        RechartedManifold.mk ((chartAt H' x.val).symm (Φ.symm y)) := by
      rfl
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, h1]
    simp only [extChartAt_coe, Function.comp_apply, (chartAt H' x.val).right_inv hΦmem]
    exact e.model_modelHomeomorph_symm hrange y
  have hval_diff (x : RechartedManifold M) :
      HasMFDerivAt 𝓘(ℝ, F) I RechartedManifold.val x (e.symm : F →L[ℝ] E) := by
    refine ⟨homeo.continuous.continuousAt, ?_⟩
    have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, F) I x RechartedManifold.val)
        (e.symm : F →L[ℝ] E) (Set.range 𝓘(ℝ, F)) (extChartAt 𝓘(ℝ, F) x x) := by
      rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
      exact e.symm.hasFDerivAt.congr_of_eventuallyEq (hval_chart x)
    exact hfd
  have hval_smooth : ContMDiff 𝓘(ℝ, F) I 1 RechartedManifold.val := fun x ↦
    contMDiffAt_iff.mpr ⟨homeo.continuous.continuousAt, by
      rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
      exact e.symm.contDiff.contDiffAt.congr_of_eventuallyEq (hval_chart x)⟩
  have hval_inv (x : RechartedManifold M) :
      (mfderiv 𝓘(ℝ, F) I RechartedManifold.val x).IsInvertible :=
    ⟨e.symm, (hval_diff x).mfderiv.symm⟩
  let o' : Manifold.Orientation 𝓘(ℝ, F) (RechartedManifold M) (Fin (m + 1)) :=
    o.pullback hval_smooth hval_inv (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hbetti' : bettiNumber ℚ (RechartedManifold M) (m + 1) = 1 := by
    rw [bettiNumber_def,
      ((o'.toHomologicalOrientation finrank_euclideanSpace_fin).rationalFundamentalClassEquiv
        finrank_euclideanSpace_fin).symm.finrank_eq]
    exact Module.finrank_self ℚ
  exact (homeo.toHomotopyEquiv.bettiNumber_eq ℚ (m + 1)).symm.trans hbetti'

/-- On any compact connected boundaryless Hausdorff smooth $2n$-manifold $(M, \sigma)$ carrying a
symplectic form $\sigma$, the top rational Betti number satisfies $b_{2n}(M; \mathbb{Q}) = 1$. -/
theorem bettiNumber_top_eq_one_of_isSymplectic
    {E H' : Type*} {M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    bettiNumber ℚ M (2 * n) = 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_boundaryless I
    have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    simpa using bettiNumber_zero_eq_one_of_pathConnectedSpace ℚ M
  · have hm : Module.finrank ℝ E = (2 * n - 1) + 1 := by omega
    have hdeg : (2 * n - 1) + 1 = 2 * n := by omega
    rw [← hdeg]
    exact bettiNumber_top_eq_one_of_oriented_pos hm (hσ.isNondegenerate.orientation hm)

/-- On any compact connected boundaryless Hausdorff smooth $2n$-manifold ($n \ge 1$) carrying a
symplectic form $\sigma$, the total rational Betti number satisfies
$2 \le B_{2n}(M; \mathbb{Q})$. -/
theorem two_le_totalBettiNumber_of_isSymplectic
    {E H' : Type*} {M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    2 ≤ totalBettiNumber ℚ M (2 * n) := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_boundaryless I
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have h0 : bettiNumber ℚ M 0 = 1 := bettiNumber_zero_eq_one_of_pathConnectedSpace ℚ M
  have htop : bettiNumber ℚ M (2 * n) = 1 := bettiNumber_top_eq_one_of_isSymplectic hσ hn
  have hsub : ({0, 2 * n} : Finset ℕ) ⊆ Finset.range (2 * n + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    rcases hj with rfl | rfl <;> omega
  have hle : ∑ j ∈ ({0, 2 * n} : Finset ℕ), bettiNumber ℚ M j ≤ totalBettiNumber ℚ M (2 * n) := by
    rw [totalBettiNumber_def]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 2 * n), h0, htop] at hle
  exact hle

/-- On a closed nonempty symplectic $2n$-manifold $(M, \sigma)$, every finite-dimensional even de
Rham cohomology group $H^{2r}_{\mathrm{dR}}(M)$ ($r \le n$) has dimension at least $1$. -/
theorem one_le_finrank_deRhamCohomology_even
    {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    [TopologicalSpace M] [ChartedSpace H' M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) {r : ℕ} (hr : r ≤ n)
    [FiniteDimensional ℝ (deRhamCohomology I M (2 * r))] :
    1 ≤ Module.finrank ℝ (deRhamCohomology I M (2 * r)) := by
  have : Nontrivial (deRhamCohomology I M (2 * r)) := hσ.nontrivial_deRhamCohomology_even hn hr
  exact Module.finrank_pos

/-- On a closed nonempty symplectic $2n$-manifold $(M, \sigma)$ whose even de Rham cohomology
groups $H^{2r}_{\mathrm{dR}}(M)$ ($r \le n$) are finite-dimensional, the sum of de Rham Betti
numbers up to degree $2n$ is at least $n + 1$. -/
theorem succ_le_totalDeRhamBetti_of_isSymplectic
    {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    [TopologicalSpace M] [ChartedSpace H' M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {n : ℕ} (hn : Module.finrank ℝ E = 2 * n)
    (hfin : ∀ r ≤ n, FiniteDimensional ℝ (deRhamCohomology I M (2 * r))) :
    n + 1 ≤ ∑ j ∈ Finset.range (2 * n + 1), Module.finrank ℝ (deRhamCohomology I M j) := by
  have h1 : n + 1 ≤ ∑ r ∈ Finset.range (n + 1),
      Module.finrank ℝ (deRhamCohomology I M (2 * r)) := by
    calc n + 1 = ∑ _r ∈ Finset.range (n + 1), (1 : ℕ) := by simp
      _ ≤ ∑ r ∈ Finset.range (n + 1), Module.finrank ℝ (deRhamCohomology I M (2 * r)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have := hfin r hrn
        exact one_le_finrank_deRhamCohomology_even hσ hn hrn
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b h ↦ by dsimp at h; omega
  have himg : ∑ r ∈ Finset.range (n + 1), Module.finrank ℝ (deRhamCohomology I M (2 * r)) =
      ∑ j ∈ (Finset.range (n + 1)).image (fun r : ℕ ↦ 2 * r),
        Module.finrank ℝ (deRhamCohomology I M j) :=
    (Finset.sum_image (f := fun j ↦ Module.finrank ℝ (deRhamCohomology I M j))
      (g := fun r : ℕ ↦ 2 * r) (fun _ _ _ _ h ↦ hinj h)).symm
  have hsub : (Finset.range (n + 1)).image (fun r : ℕ ↦ 2 * r) ⊆ Finset.range (2 * n + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact Finset.mem_range.mpr (by omega)
  exact h1.trans (himg.le.trans (Finset.sum_le_sum_of_subset hsub))

/-- If every even singular Betti number $b_{2r}(X; k)$ ($r \le n$) is positive, then the total
Betti number up to degree $2n$ is at least $n + 1$. -/
theorem succ_le_totalBettiNumber_of_even_betti_pos
    (k : Type u) [DivisionRing k] (X : Type u) [TopologicalSpace X] {n : ℕ}
    (heven : ∀ r ≤ n, 0 < bettiNumber k X (2 * r)) :
    n + 1 ≤ totalBettiNumber k X (2 * n) := by
  rw [totalBettiNumber_def]
  have h1 : n + 1 ≤ ∑ r ∈ Finset.range (n + 1), bettiNumber k X (2 * r) := by
    calc n + 1 = ∑ _r ∈ Finset.range (n + 1), (1 : ℕ) := by simp
      _ ≤ ∑ r ∈ Finset.range (n + 1), bettiNumber k X (2 * r) :=
        Finset.sum_le_sum fun r hr ↦ heven r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b h ↦ by dsimp at h; omega
  have himg : ∑ r ∈ Finset.range (n + 1), bettiNumber k X (2 * r) =
      ∑ j ∈ (Finset.range (n + 1)).image (fun r : ℕ ↦ 2 * r), bettiNumber k X j :=
    (Finset.sum_image (f := fun j ↦ bettiNumber k X j) (g := fun r : ℕ ↦ 2 * r)
      (fun _ _ _ _ h ↦ hinj h)).symm
  have hsub : (Finset.range (n + 1)).image (fun r : ℕ ↦ 2 * r) ⊆ Finset.range (2 * n + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact Finset.mem_range.mpr (by omega)
  exact h1.trans (himg.le.trans (Finset.sum_le_sum_of_subset hsub))

end UniversalBettiBounds

/-! ### standard Lean axioms $2n$-torus $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$ -/

section HigherTorus

/-- Positivity fact for period `1` on the higher-dimensional standard torus. -/
local instance instFactZeroLtOneHigherTorus : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The $2n$-dimensional standard torus $\mathbb{T}^{2n} = (\mathbb{R}/\mathbb{Z})^{2n}$. -/
abbrev torusN (n : ℕ) : Type := Fin (2 * n) → AddCircle (1 : ℝ)

/-- The standard symplectic two-form $\omega_{\mathrm{std}} = \sum_{i = 0}^{n - 1}
dt_{2i} \wedge dt_{2i + 1}$ on $\mathbb{T}^{2n}$. -/
def torusSymplecticFormN (n : ℕ) :
    SmoothTwoForm (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) (torusN n) :=
  ∑ i : Fin n, SmoothForm.wedge
    (torusTimeForm (fun _ : Fin (2 * n) ↦ (1 : ℝ)) ⟨2 * i.1, by omega⟩)
    (torusTimeForm (fun _ : Fin (2 * n) ↦ (1 : ℝ)) ⟨2 * i.1 + 1, by omega⟩)

/-- Pointwise evaluation of `torusSymplecticFormN` on tangent vectors of $\mathbb{T}^{2n}$. -/
theorem eval₂_torusSymplecticFormN (n : ℕ) (x : torusN n)
    (v w : TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x) :
    SmoothBundleForm.eval₂ (torusSymplecticFormN n) x v w =
      ∑ i : Fin n,
        (v ⟨2 * i.1, by omega⟩ * w ⟨2 * i.1 + 1, by omega⟩ -
          w ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩) := by
  rw [SmoothBundleForm.eval₂_apply, torusSymplecticFormN, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_wedge_one_one, torusTimeForm_apply,
    torusTimeForm_apply, torusTimeForm_apply, torusTimeForm_apply]
  rfl

/-- The standard two-form `torusSymplecticFormN n` on $\mathbb{T}^{2n}$ is symplectic for every
$n \in \mathbb{N}$. -/
theorem isSymplectic_torusSymplecticFormN (n : ℕ) : (torusSymplecticFormN n).IsSymplectic := by
  refine ⟨?_, ?_⟩
  · rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, torusSymplecticFormN, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hclosed :
        SmoothForm.wedge
          (torusTimeForm (fun _ : Fin (2 * n) ↦ (1 : ℝ)) ⟨2 * i.1, by omega⟩)
          (torusTimeForm (fun _ : Fin (2 * n) ↦ (1 : ℝ)) ⟨2 * i.1 + 1, by omega⟩) ∈
          closedForms (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) (torusN n) 2 :=
      SmoothForm.wedge_mem_closedForms
        ((mem_closedForms _ _).mpr ((SmoothForm.isClosed_def _).mp (isClosed_torusTimeForm _ _)))
        ((mem_closedForms _ _).mpr ((SmoothForm.isClosed_def _).mp (isClosed_torusTimeForm _ _)))
    exact (mem_closedForms _ _).mp hclosed |> (SmoothForm.isClosed_def _).mpr |>
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
  · rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x v hv
    funext j
    let i : Fin n := ⟨j.1 / 2, by omega⟩
    by_cases hpar : j.1 % 2 = 0
    · have hj : j = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      let w : TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x :=
        Pi.single ⟨2 * i.1 + 1, by omega⟩ (1 : ℝ)
      have h0 := hv w
      rw [eval₂_torusSymplecticFormN] at h0
      have hsum : (∑ k : Fin n,
          (v ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ -
            w ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩)) = v ⟨2 * i.1, by omega⟩ := by
        rw [Finset.sum_eq_single i]
        · have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          simp [w, hne]
        · intro k _ hki
          have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
            intro h; apply hki; exact Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
          have h2 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          simp [w, h1, h2]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at h0
      exact hj ▸ h0
    · have hj : j = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      let w : TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x :=
        Pi.single ⟨2 * i.1, by omega⟩ (1 : ℝ)
      have h0 := hv w
      rw [eval₂_torusSymplecticFormN] at h0
      have hsum : (∑ k : Fin n,
          (v ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ -
            w ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩)) =
          -v ⟨2 * i.1 + 1, by omega⟩ := by
        rw [Finset.sum_eq_single i]
        · have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          simp [w, hne]
        · intro k _ hki
          have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          have h2 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1, by omega⟩ := by
            intro h; apply hki; exact Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
          simp [w, h1, h2]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, neg_eq_zero] at h0
      exact hj ▸ h0

/-- For any field $k$, dimension $d \in \mathbb{N}$, positive period $T > 0$, and degree
$m \in \mathbb{N}$, the $m$-th singular Betti number of the $d$-torus
$(\mathbb{R}/T\mathbb{Z})^d$ equals $\binom{d}{m}$. -/
theorem bettiNumber_torus_pi (k : Type) [Field k] (d : ℕ) (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    bettiNumber k (Fin d → AddCircle T) m = Nat.choose d m := by
  have : NeZero T := ⟨(Fact.out : 0 < T).ne'⟩
  rw [bettiNumber_def]
  simp [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For any field $k$, dimension $d \in \mathbb{N}$, and positive period $T > 0$, the total
singular Betti number of the $d$-torus $(\mathbb{R}/T\mathbb{Z})^d$ up to degree $d$ equals
$2^d$. -/
theorem totalBettiNumber_torus_pi (k : Type) [Field k] (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    totalBettiNumber k (Fin d → AddCircle T) d = 2 ^ d := by
  rw [totalBettiNumber_def]
  simp_rw [bettiNumber_torus_pi k d T]
  exact Nat.sum_range_choose d

/-- The irrational translation on $\mathbb{T}^{2n}$ shifting coordinate $0$ by $[\sqrt{2}]$ and
fixing all remaining coordinates. -/
def torusIrrationalTranslationN (n : ℕ) (p : torusN n) : torusN n :=
  fun j ↦ if j.1 = 0 then p j + (Real.sqrt 2 : AddCircle (1 : ℝ)) else p j

/-- Coordinate evaluation of `torusIrrationalTranslationN`. -/
@[simp]
theorem torusIrrationalTranslationN_apply (n : ℕ) (p : torusN n) (j : Fin (2 * n)) :
    torusIrrationalTranslationN n p j =
      if j.1 = 0 then p j + (Real.sqrt 2 : AddCircle (1 : ℝ)) else p j := (rfl)

/-- The irrational translation on $\mathbb{T}^{2n}$ is smooth. -/
theorem contMDiff_torusIrrationalTranslationN (n : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) ∞ (torusIrrationalTranslationN n) := by
  rw [contMDiff_pi_iff]
  intro j
  by_cases hj : j.1 = 0
  · simp only [torusIrrationalTranslationN_apply, hj, ite_true]
    exact contMDiff_apply.add contMDiff_const
  · simp only [torusIrrationalTranslationN_apply, hj, ite_false]
    exact contMDiff_apply

/-- The irrational translation on $\mathbb{T}^{2n}$ preserves `torusSymplecticFormN n`, hence is a
smooth symplectomorphism of $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$. -/
theorem mpullback_torusIrrationalTranslationN_torusSymplecticFormN (n : ℕ) :
    SmoothForm.mpullback (torusIrrationalTranslationN n)
      (contMDiff_torusIrrationalTranslationN n) (torusSymplecticFormN n) =
      torusSymplecticFormN n := by
  have htr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (· + (Real.sqrt 2 : AddCircle (1 : ℝ))) :=
    contMDiff_id.add contMDiff_const
  have hmf (x : torusN n)
      (v : TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x)
      (k : Fin (2 * n)) :
      mfderiv (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
        (torusIrrationalTranslationN n) x v k = v k := by
    have hcomp : ∀ j : Fin (2 * n),
        HasMFDerivAt (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) 𝓘(ℝ)
          (fun z : torusN n ↦ torusIrrationalTranslationN n z j) x
          (ContinuousLinearMap.proj (R := ℝ) j) := fun j ↦ by
      by_cases hj : j.1 = 0
      · have hfun : (fun z : torusN n ↦ torusIrrationalTranslationN n z j) =
            (· + (Real.sqrt 2 : AddCircle (1 : ℝ))) ∘ (fun z : torusN n ↦ z j) := by
          funext z; simp [torusIrrationalTranslationN_apply, hj]
        rw [hfun]
        have hd1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (· + (Real.sqrt 2 : AddCircle (1 : ℝ))) (x j)
            (ContinuousLinearMap.id ℝ ℝ) := by
          have h := ((htr (x j)).mdifferentiableAt (by simp)).hasMFDerivAt
          rwa [AddCircle.mfderiv_add_right] at h
        exact (hd1.comp x (hasMFDerivAt_apply (I := fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) j x)).congr_mfderiv
          (ContinuousLinearMap.id_comp _)
      · have hfun : (fun z : torusN n ↦ torusIrrationalTranslationN n z j) =
            (fun z : torusN n ↦ z j) := by
          funext z; simp [torusIrrationalTranslationN_apply, hj]
        rw [hfun]
        exact hasMFDerivAt_apply (I := fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) j x
    rw [(hasMFDerivAt_pi hcomp).mfderiv]
    rfl
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ← SmoothBundleForm.eval₂_apply _ x (v 0) (v 1),
    ← SmoothBundleForm.eval₂_apply (torusSymplecticFormN n) x (v 0) (v 1),
    SmoothForm.eval₂_mpullback, eval₂_torusSymplecticFormN, eval₂_torusSymplecticFormN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hmf]

private theorem iterate_torusIrrationalTranslationN_zero {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (p : torusN n) :
    (torusIrrationalTranslationN n)^[m] p ⟨0, by omega⟩ =
      p ⟨0, by omega⟩ + m • (Real.sqrt 2 : AddCircle (1 : ℝ)) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, torusIrrationalTranslationN_apply]
    simp only [ite_true, add_smul, one_smul, add_assoc]
    abel

/-- Every positive iterate of the irrational toral translation on $\mathbb{T}^{2n}$ ($n \ge 1$) is
fixed-point free. -/
theorem fixedPoints_iterate_torusIrrationalTranslationN {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 0 < m) :
    Function.fixedPoints ((torusIrrationalTranslationN n)^[m]) = ∅ := by
  ext p
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_empty_iff_false, iff_false]
  intro hp
  have hcoord := congrFun hp ⟨0, by omega⟩
  rw [iterate_torusIrrationalTranslationN_zero hn] at hcoord
  have h0 : m • (Real.sqrt 2 : AddCircle (1 : ℝ)) = 0 :=
    add_left_cancel (hcoord.trans (add_zero _).symm)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hk
  refine irrational_sqrt_two ⟨(k : ℚ) / (m : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff (Nat.cast_ne_zero.2 hm.ne')).2 (by rw [mul_comm]; exact hk)

/-- The irrational toral translation on $\mathbb{T}^{2n}$ ($n \ge 1$) has no fixed points. -/
@[simp]
theorem fixedPoints_torusIrrationalTranslationN {n : ℕ} (hn : 1 ≤ n) :
    Function.fixedPoints (torusIrrationalTranslationN n) = ∅ := by
  simpa using fixedPoints_iterate_torusIrrationalTranslationN hn one_pos

/-- **Sharpness (under standard Lean axioms) witness in dimension $2n$ ($n \ge 1$).** The irrational
translation on
$(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$ is a smooth symplectomorphism with $0$ fixed points
while $B_{2n}(\mathbb{T}^{2n}; \mathbb{Q}) = 2^{2n} \ge 4$. -/
theorem encard_fixedPoints_torusIrrationalTranslationN_lt_totalBettiNumber
    {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints (torusIrrationalTranslationN n)).encard <
      (totalBettiNumber ℚ (torusN n) (2 * n) : ℕ∞) := by
  rw [fixedPoints_torusIrrationalTranslationN hn, Set.encard_empty,
    totalBettiNumber_torus_pi ℚ (2 * n) (1 : ℝ)]
  exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero (2 * n) (by norm_num))

end HigherTorus

/-! ### Section contexts for symplectic manifolds and the standard $2n$-torus -/

namespace SmoothTwoForm.IsSymplectic

section NoNondegeneracy

variable {E H' : Type*} {M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

end NoNondegeneracy

section ConnectedSymplectic

variable {E H' : Type*} {M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold I ∞ M]

end ConnectedSymplectic

end SmoothTwoForm.IsSymplectic

section ConleyZehnderTorus

/-- Positivity fact for period `1` on the standard $2n$-torus. -/
local instance instFactZeroLtOneConleyZehnderTorus : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

end ConleyZehnderTorus

/-! ### Canonical open-conjecture `Prop` definitions (proved under standard Lean axioms) -/

section MinGeneratingCard

/-- The **minimum generating cardinality** of an $R$-module $M$, measured in $\mathbb{N}_\infty$:
the infimum of $\mathrm{encard}(S)$ over all generating sets $S \subseteq M$ with
$\mathrm{span}_R(S) = \top$. -/
def minGeneratingCard (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M] [Module R M] : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ S : Set M, S.encard = m ∧ Submodule.span R S = ⊤}

/-- Definitional expansion of `TauCeti.minGeneratingCard`. -/
theorem minGeneratingCard_def (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M]
    [Module R M] :
    minGeneratingCard R M =
      sInf {m : ℕ∞ | ∃ S : Set M, S.encard = m ∧ Submodule.span R S = ⊤} := (rfl)

/-- Every generating set of $M$ upper-bounds `minGeneratingCard R M`. -/
theorem minGeneratingCard_le_of_span_eq_top {R : Type*} [Semiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] {S : Set M} (hS : Submodule.span R S = ⊤) :
    minGeneratingCard R M ≤ S.encard :=
  sInf_le ⟨S, rfl, hS⟩

/-- Every subsingleton module has minimum generating cardinality $0$. -/
@[simp]
theorem minGeneratingCard_eq_zero_of_subsingleton (R : Type*) [Semiring R] (M : Type*)
    [AddCommMonoid M] [Module R M] [Subsingleton M] :
    minGeneratingCard R M = 0 :=
  le_antisymm
    ((minGeneratingCard_le_of_span_eq_top (R := R) (S := (∅ : Set M))
      (Subsingleton.elim _ _)).trans_eq Set.encard_empty)
    bot_le

private theorem minGeneratingCard_le_of_linearEquiv {R : Type*} [Semiring R]
    {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (f : A ≃ₗ[R] B) :
    minGeneratingCard R B ≤ minGeneratingCard R A :=
  le_sInf fun _ ⟨S, hS_card, hS⟩ ↦ by
    subst hS_card
    have hspan : Submodule.span R (f '' S) = ⊤ := by
      have hmap : Submodule.map f.toLinearMap (Submodule.span R S) =
          Submodule.span R (f '' S) :=
        Submodule.map_span f.toLinearMap S
      rw [← hmap, hS, Submodule.map_top, LinearMap.range_eq_top.mpr f.surjective]
    exact (minGeneratingCard_le_of_span_eq_top hspan).trans_eq f.injective.injOn.encard_image

/-- Linearly equivalent modules have the same minimum generating cardinality. -/
theorem _root_.LinearEquiv.minGeneratingCard_eq {R : Type*} [Semiring R]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    minGeneratingCard R M = minGeneratingCard R N :=
  le_antisymm (minGeneratingCard_le_of_linearEquiv e.symm) (minGeneratingCard_le_of_linearEquiv e)

end MinGeneratingCard

section OpenArnoldConjectures

/-- Object-wise **integral Arnold lower bound** up to degree $d$ for a map $\varphi : M \to M$ on a
smooth manifold $(M, \sigma)$: if $\varphi$ is a nondegenerate Hamiltonian diffeomorphism of
$(M, \sigma)$, then the sum of the minimum generating cardinalities of the integral singular
homology groups $H_i(M; \mathbb{Z})$ ($0 \le i \le d$) is at most $\#\mathrm{Fix}(\varphi)$. -/
def SmoothTwoForm.IntegralArnoldBound
    {E H' : Type*} {M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    (σ : SmoothTwoForm I M) (d : ℕ) (φ : M → M) : Prop :=
  σ.IsNondegenerateHamiltonianDiffeomorphism φ →
    ∑ i ∈ Finset.range (d + 1),
        minGeneratingCard ℤ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) ≤
      (Function.fixedPoints φ).encard

/-- Definitional expansion of `SmoothTwoForm.IntegralArnoldBound`. -/
theorem SmoothTwoForm.integralArnoldBound_def
    {E H' : Type*} {M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    (σ : SmoothTwoForm I M) (d : ℕ) (φ : M → M) :
    σ.IntegralArnoldBound d φ ↔
      (σ.IsNondegenerateHamiltonianDiffeomorphism φ →
        ∑ i ∈ Finset.range (d + 1),
            minGeneratingCard ℤ
              (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) ≤
          (Function.fixedPoints φ).encard) :=
  Iff.rfl

/-- **The Integral Arnold Conjecture** (open in full generality; Abouzaid–Blumberg 2021 proved the
finite-field analogue via Morava $K$-theory, while integral-coefficient Floer homology for general
closed symplectic manifolds remains open).

For every closed symplectic manifold $(M, \sigma)$ modelled on $E$ and every nondegenerate
Hamiltonian diffeomorphism $\varphi : M \to M$,
$\sum_{i = 0}^{\dim E} \mu_{\mathbb{Z}}(H_i(M; \mathbb{Z})) \le \#\mathrm{Fix}(\varphi)$, where
$\mu_{\mathbb{Z}}$ denotes the minimum generating cardinality `minGeneratingCard ℤ`. -/
def IntegralArnoldConjecture : Prop :=
  ∀ (E H' M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    (σ : SmoothTwoForm I M), σ.IsSymplectic →
      ∀ (φ : M → M), σ.IsNondegenerateHamiltonianDiffeomorphism φ →
        ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
            minGeneratingCard ℤ
              (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) ≤
          (Function.fixedPoints φ).encard

/-- Definitional expansion of `TauCeti.IntegralArnoldConjecture`. -/
theorem integralArnoldConjecture_def :
    IntegralArnoldConjecture ↔
      ∀ (E H' M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
        (σ : SmoothTwoForm I M), σ.IsSymplectic →
          ∀ (φ : M → M), σ.IsNondegenerateHamiltonianDiffeomorphism φ →
            ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
                minGeneratingCard ℤ
                  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
                    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) ≤
              (Function.fixedPoints φ).encard :=
  Iff.rfl

/-- Equivalence characterizing `IntegralArnoldConjecture` via the object-wise predicate
`SmoothTwoForm.IntegralArnoldBound`. -/
theorem integralArnoldConjecture_iff :
    IntegralArnoldConjecture ↔
      ∀ (E H' M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
        (σ : SmoothTwoForm I M), σ.IsSymplectic →
          ∀ (φ : M → M), σ.IntegralArnoldBound (Module.finrank ℝ E) φ :=
  Iff.rfl

/-- Under standard Lean axioms, conditional instantiation of `IntegralArnoldConjecture` on a
closed symplectic manifold
$(M, \sigma)$ and a nondegenerate Hamiltonian diffeomorphism $\varphi$. -/
theorem IntegralArnoldConjecture.encard_fixedPoints_ge (h : IntegralArnoldConjecture)
    {E H' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {φ : M → M} (hφ : σ.IsNondegenerateHamiltonianDiffeomorphism φ) :
    ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
        minGeneratingCard ℤ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) ≤
      (Function.fixedPoints φ).encard :=
  h E H' M I σ hσ φ hφ

/-- Under standard Lean axioms, conditional $1$-periodic orbit lower bound implied by
`IntegralArnoldConjecture`. -/
theorem IntegralArnoldConjecture.encard_periodicSolutions_ge (h : IntegralArnoldConjecture)
    {E H' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hP : Function.Periodic H 1)
    (hnd : ∀ x ∈ Function.fixedPoints
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1),
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) x) :
    ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
        minGeneratingCard ℤ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) ≤
      (periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1).encard := by
  set X : ℝ → (x : M) → TangentSpace I x := fun t ↦ σ.hamiltonianVectorField (H t)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hH.of_le (by simp))
  have hcomp : IsCompleteVectorField (timeDependentSuspensionField X) :=
    isCompleteVectorField_timeDependentSuspensionField hX isCompact_univ
      fun _ _ hy ↦ absurd (Set.mem_univ _) hy
  let e1 := periodicSolutionsEquivFixedPoints hX (fun t ↦ by simp only [X, hP t]) one_ne_zero 0
  let e2 : {x | ((0, 0 + 1), x) ∈ timeDependentFlowDomain X ∧
      Function.IsFixedPt (timeDependentFlowOf X 0 (0 + 1)) x} ≃
      Function.fixedPoints (timeDependentFlowOf X 0 1) :=
    { toFun := fun x ↦ ⟨x.1, by simpa only [Function.mem_fixedPoints, zero_add] using x.2.2⟩
      invFun := fun x ↦ ⟨x.1, by simp [timeDependentFlowDomain_eq_univ hcomp],
        by simpa only [zero_add] using Function.mem_fixedPoints.1 x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Set.encard_congr (e1.trans e2)]
  exact h.encard_fixedPoints_ge hσ
    (SmoothTwoForm.isNondegenerateHamiltonianDiffeomorphism_iff.mpr
      ⟨SmoothTwoForm.isHamiltonianDiffeomorphism_iff.mpr ⟨H, hH, hcomp, rfl⟩, hnd⟩)

/-- **The Degenerate Arnold Conjecture** (open in full generality for arbitrary closed symplectic
manifolds; the autonomous case holds unconditionally via
`SmoothTwoForm.IsNondegenerate.degenerateArnoldCriticalNumberStatement_timeDependentFlowOf`).

For every closed symplectic manifold $(M, \sigma)$ and every Hamiltonian diffeomorphism
$\varphi : M \to M$ (without any nondegeneracy assumption), the degenerate Arnold critical-number
comparison `σ.DegenerateArnoldCriticalNumberStatement φ` holds, i.e.
$c(M) = \mathrm{minCriticalCount}(M) \le \#\mathrm{Fix}(\varphi)$. -/
def DegenerateArnoldConjecture : Prop :=
  ∀ (E H' M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    (σ : SmoothTwoForm I M), σ.IsSymplectic →
      ∀ (φ : M → M), σ.IsHamiltonianDiffeomorphism φ →
        σ.DegenerateArnoldCriticalNumberStatement φ

/-- Definitional expansion of `TauCeti.DegenerateArnoldConjecture`. -/
theorem degenerateArnoldConjecture_def :
    DegenerateArnoldConjecture ↔
      ∀ (E H' M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
        (σ : SmoothTwoForm I M), σ.IsSymplectic →
          ∀ (φ : M → M), σ.IsHamiltonianDiffeomorphism φ →
            σ.DegenerateArnoldCriticalNumberStatement φ :=
  Iff.rfl

/-- Equivalence characterizing `DegenerateArnoldConjecture` directly as the lower bound
`minCriticalCount I M ≤ (Function.fixedPoints φ).encard` for every Hamiltonian diffeomorphism on
every closed symplectic manifold. -/
theorem degenerateArnoldConjecture_iff :
    DegenerateArnoldConjecture ↔
      ∀ (E H' M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
        (σ : SmoothTwoForm I M), σ.IsSymplectic →
          ∀ (φ : M → M), σ.IsHamiltonianDiffeomorphism φ →
            minCriticalCount I M ≤ (Function.fixedPoints φ).encard := by
  refine ⟨fun h E H' M _ _ _ _ I _ _ _ _ _ _ σ hσ φ hφ ↦ ?_,
    fun h E H' M _ _ _ _ I _ _ _ _ _ _ σ hσ φ hφ ↦
      .of_minCriticalCount_le_encard_fixedPoints (h E H' M I σ hσ φ hφ)⟩
  obtain ⟨H, hH, hcomp, rfl⟩ := SmoothTwoForm.isHamiltonianDiffeomorphism_iff.mp hφ
  have hst := h E H' M I σ hσ _
    (SmoothTwoForm.isHamiltonianDiffeomorphism_iff.mpr ⟨H, hH, hcomp, rfl⟩)
  exact hst.minCriticalCount_le_encard_fixedPoints hH hcomp

/-- Under standard Lean axioms, conditional instantiation of `DegenerateArnoldConjecture` yielding
`σ.DegenerateArnoldCriticalNumberStatement φ`. -/
theorem DegenerateArnoldConjecture.degenerateArnoldCriticalNumberStatement
    (h : DegenerateArnoldConjecture)
    {E H' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {φ : M → M} (hφ : σ.IsHamiltonianDiffeomorphism φ) :
    σ.DegenerateArnoldCriticalNumberStatement φ :=
  h E H' M I σ hσ φ hφ

/-- Under standard Lean axioms, conditional fixed-point lower bound $c(M) \le
\#\mathrm{Fix}(\varphi)$ implied by
`DegenerateArnoldConjecture`. -/
theorem DegenerateArnoldConjecture.minCriticalCount_le_encard_fixedPoints
    (h : DegenerateArnoldConjecture)
    {E H' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {φ : M → M} (hφ : σ.IsHamiltonianDiffeomorphism φ) :
    minCriticalCount I M ≤ (Function.fixedPoints φ).encard :=
  degenerateArnoldConjecture_iff.mp h E H' M I σ hσ φ hφ

/-- Under standard Lean axioms, conditional corollary: under `DegenerateArnoldConjecture`, every
Hamiltonian
diffeomorphism (possibly degenerate) of a nontrivial closed symplectic manifold has at least $2$
fixed points. -/
theorem DegenerateArnoldConjecture.two_le_encard_fixedPoints_of_nontrivial
    (h : DegenerateArnoldConjecture)
    {E H' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [Nontrivial M]
    [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {φ : M → M} (hφ : σ.IsHamiltonianDiffeomorphism φ) :
    (2 : ℕ∞) ≤ (Function.fixedPoints φ).encard :=
  two_le_minCriticalCount.trans (h.minCriticalCount_le_encard_fixedPoints hσ hφ)

/-- Under standard Lean axioms, conditional cup-length lower bound: under
`DegenerateArnoldConjecture`, every
Hamiltonian diffeomorphism (possibly degenerate) of a nonempty closed symplectic manifold has at
least $\mathrm{cl}(M; R) + 1$ fixed points for every commutative ring $R$. -/
theorem DegenerateArnoldConjecture.lsCupLength_add_one_le_encard_fixedPoints
    (h : DegenerateArnoldConjecture)
    {E H' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [Nonempty M]
    [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {φ : M → M} (hφ : σ.IsHamiltonianDiffeomorphism φ)
    (R : Type) [CommRing R] :
    lsCupLength M R + 1 ≤ (Function.fixedPoints φ).encard :=
  (lsCupLength_add_one_le_minCriticalCount R).trans
    (h.minCriticalCount_le_encard_fixedPoints hσ hφ)

/-- **Unconditional (under standard Lean axioms) autonomous case of the degenerate Arnold
comparison.** For any smooth
autonomous Hamiltonian $f : M \to \mathbb{R}$ on a closed symplectic manifold $(M, \sigma)$, the
time-$1$ Hamiltonian flow unconditionally satisfies `DegenerateArnoldCriticalNumberStatement` via
`SmoothTwoForm.IsNondegenerate.degenerateArnoldCriticalNumberStatement_timeDependentFlowOf`. -/
theorem SmoothTwoForm.IsSymplectic.degenerateArnoldCriticalNumberStatement_of_autonomous
    {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    σ.DegenerateArnoldCriticalNumberStatement
      (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField f) 0 1) :=
  hσ.isNondegenerate.degenerateArnoldCriticalNumberStatement_timeDependentFlowOf hf

end OpenArnoldConjectures

end TauCeti

end
