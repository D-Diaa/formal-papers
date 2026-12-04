module

public import PaperLib.Dynamics.Billiard.Wavefront
public import PaperLib.Dynamics.Billiard.HomogeneityStrip
public import PaperLib.Dynamics.IntervalMap.LorenzMap.FirstReturn
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Return Sections, Slope Cones, Focusing Wavefront Curvature, and Piecewise $C^4$ Boundaries

This module develops foundational tools for induced return maps and focusing billiard dynamics on
planar cross-sections:

- **Subsequent stay counts and singularity hierarchies (`\label{returnsection:stay-singularity}`,
  `\label{returnsection:def-stay-singularity}`, `\label{returnsection:thm-stay-singularity}`)**:
  the maximal consecutive stay count `Dynamics.subsequentCount` inside a region $A$ with its exact
  characterization and bridge to `PaperLib.Dynamics.firstReturnTime`, together with the full forward
  and backward singularity sets `Dynamics.forwardSingularitySet` and
  `Dynamics.backwardSingularitySet`
  built from `Dynamics.singularitySetIter`, and the bidirectional nonsingularity predicate
  `Dynamics.IsNonsingular` invariant under forward and inverse dynamics off the base locus.
- **Billiard $p$-metric, slope cones, and $2 \times 2$ shear and monotone matrix actions
  (`\label{returnsection:cones-matrices}`, `\label{returnsection:def-cones-matrices}`,
  `\label{returnsection:thm-cones-matrices}`)**: the pseudo-metric `Dynamics.billiardPMetric`,
  closed and open slope cones `Dynamics.slopeCone`, `Dynamics.strictSlopeCone`,
  `Dynamics.halfQuadrantCone`, and `Dynamics.strictHalfQuadrantCone`, norm-comparison bounds against
  `Dynamics.planarNorm`, the $2 \times 2$ linear action `Dynamics.billiardDiffAction`, the additive
  shear family `Dynamics.billiardShearMatrix`, cone preservation and $p$-metric monotonicity under
  shears, and strict cone contraction under entrywise-positive and entrywise-negative matrices
  (`Dynamics.isPosMatrix2`, `Dynamics.isNegMatrix2`).
- **Focusing-arc wavefront curvature and Riccati bridge (`\label{returnsection:focusing-riccati}`,
  `\label{returnsection:def-focusing-riccati}`, `\label{returnsection:thm-focusing-riccati}`)**:
  the focusing-arc wavefront curvature `Dynamics.focusingWavefrontCurvature` with its upper bound
  $-(r \sin \theta)^{-1}$ on `Dynamics.increasingCone`, and the specialization of
  `Dynamics.wavefrontCurvatureReflect` and `Dynamics.wavefrontCurvatureStep` to focusing arcs of
  curvature $K = -R^{-1}$ and grazing angle $\theta = \pi/2 - \varphi$, including the circular
  midpoint-focusing fixed point.
- **Piecewise $C^4$ planar billiard boundaries and Wojtkowski hyperbolicity criteria
  (`\label{returnsection:piecewise-c4}`, `\label{returnsection:def-piecewise-c4}`,
  `\label{returnsection:thm-piecewise-c4}`)**: the closed unit-speed planar curve carrier
  `Dynamics.PiecewiseC4BilliardBoundary`, derived tangent, acceleration, signed curvature, radius
  of curvature, vertex turn cross product, and interior vertex angles, proved single-arc periodicity
  of curvature and $\rho'$, the predicates `Dynamics.PiecewiseC4BilliardBoundary.IsStrictlyConvex`
  and `Dynamics.PiecewiseC4BilliardBoundary.SatisfiesWojtkowskiCriteria`, and genuine closed planar
  curve witnesses `Dynamics.circleBilliardBoundary` and `Dynamics.twoArcWojtkowskiBoundary`.

## Main declarations

- `Dynamics.subsequentCount`, `Dynamics.iterate_mem_of_le_subsequentCount`,
  `Dynamics.subsequentCount_eq_iff`, `Dynamics.subsequentCount_eq_zero_iff`,
  `Dynamics.subsequentCount_add_one_eq_firstReturnTime`: consecutive stay count and return-time
  bridge.
- `Dynamics.forwardSingularitySet`, `Dynamics.backwardSingularitySet`, `Dynamics.IsNonsingular`,
  `Dynamics.isNonsingular_apply_of_isNonsingular`, `Dynamics.isNonsingular_inv_of_isNonsingular`:
  full singularity sets and forward/backward nonsingularity invariance.
- `Dynamics.billiardPMetric`, `Dynamics.slopeCone`, `Dynamics.strictSlopeCone`,
  `Dynamics.halfQuadrantCone`, `Dynamics.strictHalfQuadrantCone`,
  `Dynamics.planarNorm_le_of_mem_slopeCone`, `Dynamics.billiardPMetric_ge_of_mem_slopeCone`:
  billiard $p$-metric, slope cones, and Euclidean-to-$p$-metric comparisons.
- `Dynamics.billiardDiffAction`, `Dynamics.billiardShearMatrix`, `Dynamics.isPosMatrix2`,
  `Dynamics.isNegMatrix2`, `Dynamics.billiardDiffAction_mul`, `Dynamics.billiardShearMatrix_mul`,
  `Dynamics.billiardDiffAction_shear_mem_increasingCone`,
  `Dynamics.billiardDiffAction_shear_mem_halfQuadrantCone`,
  `Dynamics.billiardDiffAction_shear_mem_strictSlopeCone`,
  `Dynamics.billiardDiffAction_shear_mem_strictHalfQuadrantCone`,
  `Dynamics.billiardPMetric_shear_ge`,
  `Dynamics.billiardDiffAction_posMatrix_mem_strictIncreasingCone`,
  `Dynamics.billiardDiffAction_negMatrix_mem_strictIncreasingCone`,
  `Dynamics.billiardDiffAction_posMatrix_mem_strictSlopeCone`,
  `Dynamics.billiardDiffAction_negMatrix_mem_strictSlopeCone`: $2 \times 2$ shear and monotone
  matrix cone contraction.
- `Dynamics.focusingWavefrontCurvature`, `Dynamics.focusingWavefrontCurvature_le_neg_inv`,
  `Dynamics.wavefrontCurvatureStep_focusing`,
  `Dynamics.wavefrontCurvatureStep_focusing_circle_fixedPt`: focusing wavefront curvature and
  Riccati bridge.
- `Dynamics.PiecewiseC4BilliardBoundary`, `Dynamics.PiecewiseC4BilliardBoundary.tangent`,
  `Dynamics.PiecewiseC4BilliardBoundary.accel`,
  `Dynamics.PiecewiseC4BilliardBoundary.curvature`,
  `Dynamics.PiecewiseC4BilliardBoundary.radiusOfCurvature`,
  `Dynamics.PiecewiseC4BilliardBoundary.vertexTurnCross`,
  `Dynamics.PiecewiseC4BilliardBoundary.vertexInteriorAngle`,
  `Dynamics.PiecewiseC4BilliardBoundary.vertexInteriorAngle_le_pi_iff`,
  `Dynamics.PiecewiseC4BilliardBoundary.pi_lt_vertexInteriorAngle_iff`,
  `Dynamics.PiecewiseC4BilliardBoundary.curvature_periodic_of_numArcs_eq_one`,
  `Dynamics.PiecewiseC4BilliardBoundary.radiusOfCurvature_periodic_of_numArcs_eq_one`,
  `Dynamics.PiecewiseC4BilliardBoundary.deriv_radiusOfCurvature_endpoints_eq_of_numArcs_eq_one`,
  `Dynamics.PiecewiseC4BilliardBoundary.IsFocusingArc`,
  `Dynamics.PiecewiseC4BilliardBoundary.IsStrictlyConvex`,
  `Dynamics.PiecewiseC4BilliardBoundary.SatisfiesWojtkowskiCriteria`,
  `Dynamics.circleBilliardBoundary`, `Dynamics.circleBilliardBoundary_curvature`,
  `Dynamics.circleBilliardBoundary_isStrictlyConvex`, `Dynamics.nephroidArc`,
  `Dynamics.twoArcWojtkowskiBoundary`, `Dynamics.twoArcWojtkowskiBoundary_isFocusingArc`,
  `Dynamics.twoArcWojtkowskiBoundary_satisfiesWojtkowskiCriteria`: piecewise $C^4$ closed planar
  billiard boundary carrier, derived differential geometry, strict convexity, Wojtkowski criteria,
  and closed planar curve witnesses.
-/

@[expose] public section

namespace Dynamics

/-! ### Section 1: Subsequent stay counts and singularity hierarchies -/

section StayCountAndSingularities

variable {X : Type*}

/-- Maximal number of consecutive forward iterates of `x` under `F` remaining in `A`
(taking the value `0` when all forward iterates stay in `A` or when `x ∉ A`). -/
noncomputable def subsequentCount (F : X → X) (A : Set X) (x : X) : ℕ :=
  sSup {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A}

/-- Definitional expansion of `Dynamics.subsequentCount`. -/
lemma subsequentCount_def (F : X → X) (A : Set X) (x : X) :
    subsequentCount F A x = sSup {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A} := rfl

/-- Boundedness of the consecutive-stay set is equivalent to eventual exit from `A`. -/
theorem bddAbove_staySet_iff {F : X → X} {A : Set X} {x : X} :
    BddAbove {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A} ↔ ∃ k : ℕ, F^[k] x ∉ A := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra hall
    push Not at hall
    have hmem : M + 1 ∈ {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A} := fun i _ ↦ hall i
    have hle : M + 1 ≤ M := hM hmem
    omega
  · rintro ⟨k, hk⟩
    refine ⟨k, fun m hm ↦ ?_⟩
    by_contra hlt
    have hkm : k ≤ m := by omega
    exact hk (hm k hkm)

/-- Every iterate up to `subsequentCount F A x` lies in `A` whenever `x ∈ A`. -/
theorem iterate_mem_of_le_subsequentCount {F : X → X} {A : Set X} {x : X} (hx : x ∈ A)
    {i : ℕ} (hi : i ≤ subsequentCount F A x) : F^[i] x ∈ A := by
  by_cases hBdd : BddAbove {m : ℕ | ∀ j ≤ m, F^[j] x ∈ A}
  · have hne : {m : ℕ | ∀ j ≤ m, F^[j] x ∈ A}.Nonempty :=
      ⟨0, fun j hj ↦ by rw [Nat.le_zero.mp hj]; exact hx⟩
    exact Nat.sSup_mem hne hBdd i hi
  · have h0 : subsequentCount F A x = 0 := by
      rw [subsequentCount_def, csSup_of_not_bddAbove hBdd]
      simp
    rw [h0] at hi
    rw [Nat.le_zero.mp hi]
    exact hx

/-- When the consecutive-stay set is bounded above, the iterate immediately after
`subsequentCount F A x` leaves `A`. -/
theorem iterate_succ_subsequentCount_notMem {F : X → X} {A : Set X} {x : X} (hx : x ∈ A)
    (hBdd : BddAbove {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A}) :
    F^[subsequentCount F A x + 1] x ∉ A := by
  intro hmem
  have hsucc : subsequentCount F A x + 1 ∈ {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A} := by
    intro i hi
    rcases Nat.le_succ_iff.mp hi with hle | rfl
    · exact iterate_mem_of_le_subsequentCount hx hle
    · exact hmem
  have hle : subsequentCount F A x + 1 ≤ subsequentCount F A x := le_csSup hBdd hsucc
  omega

/-- Direct equality criterion for `subsequentCount` when iterates up to `n` lie in `A` and
iterate `n + 1` leaves `A`. -/
theorem subsequentCount_eq_of_mem_of_notMem {F : X → X} {A : Set X} {x : X} {n : ℕ}
    (hmem : ∀ i ≤ n, F^[i] x ∈ A) (hnot : F^[n + 1] x ∉ A) :
    subsequentCount F A x = n := by
  have hBdd : BddAbove {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A} :=
    bddAbove_staySet_iff.mpr ⟨n + 1, hnot⟩
  have hne : {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A}.Nonempty := ⟨n, hmem⟩
  apply le_antisymm
  · refine csSup_le hne fun m hm ↦ ?_
    by_contra hgt
    have hle : n + 1 ≤ m := by omega
    exact hnot (hm (n + 1) hle)
  · exact le_csSup hBdd hmem

/-- Exact characterization of `subsequentCount F A x = n` for a point `x ∈ A` whose orbit
eventually leaves `A`. -/
theorem subsequentCount_eq_iff {F : X → X} {A : Set X} {x : X} (hx : x ∈ A)
    (hBdd : BddAbove {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A}) {n : ℕ} :
    subsequentCount F A x = n ↔ (∀ i ≤ n, F^[i] x ∈ A) ∧ F^[n + 1] x ∉ A := by
  constructor
  · rintro rfl
    exact ⟨fun i hi ↦ iterate_mem_of_le_subsequentCount hx hi,
      iterate_succ_subsequentCount_notMem hx hBdd⟩
  · rintro ⟨hmem, hnot⟩
    exact subsequentCount_eq_of_mem_of_notMem hmem hnot

/-- Exact characterization of `subsequentCount F A x = 0` for a point `x ∈ A` whose orbit
eventually leaves `A`. -/
theorem subsequentCount_eq_zero_iff {F : X → X} {A : Set X} {x : X} (hx : x ∈ A)
    (hBdd : BddAbove {m : ℕ | ∀ i ≤ m, F^[i] x ∈ A}) :
    subsequentCount F A x = 0 ↔ F x ∉ A := by
  rw [subsequentCount_eq_iff hx hBdd]
  constructor
  · intro h
    simpa using h.2
  · intro h
    refine ⟨fun i hi ↦ ?_, by simpa using h⟩
    rw [Nat.le_zero.mp hi]
    exact hx

/-- Bridge between `Dynamics.subsequentCount` inside `A` and `PaperLib.Dynamics.firstReturnTime`
to `Aᶜ`: for `x ∈ A` returning to `Aᶜ`, the first exit time equals
`subsequentCount F A x + 1`. -/
theorem subsequentCount_add_one_eq_firstReturnTime {F : X → X} {A : Set X} {x : X}
    (hx : x ∈ A) (hret : PaperLib.Dynamics.ReturnsTo F Aᶜ x) :
    subsequentCount F A x + 1 = PaperLib.Dynamics.firstReturnTime F Aᶜ x := by
  have hpos : 1 ≤ PaperLib.Dynamics.firstReturnTime F Aᶜ x := hret.firstReturnTime_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
  have hmem : ∀ i ≤ m, F^[i] x ∈ A := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hx
    · have hlt : i < PaperLib.Dynamics.firstReturnTime F Aᶜ x := by omega
      have hnot := hret.not_mem_of_lt_firstReturnTime hipos hlt
      simpa using hnot
  have hnot : F^[m + 1] x ∉ A := by
    have hhit := hret.iterate_firstReturnTime_mem
    rw [hm] at hhit
    simpa using hhit
  have heq : subsequentCount F A x = m := subsequentCount_eq_of_mem_of_notMem hmem hnot
  omega

/-- Full forward singularity set $\mathcal{S}^+ = \bigcup_{k=0}^\infty \mathcal{S}^{(k)}$
for a map `F` and base singularity locus `S₀`. -/
def forwardSingularitySet (F : X → X) (S₀ : Set X) : Set X :=
  ⋃ k : ℕ, singularitySetIter F S₀ k

/-- Definitional expansion of `Dynamics.forwardSingularitySet`. -/
lemma forwardSingularitySet_def (F : X → X) (S₀ : Set X) :
    forwardSingularitySet F S₀ = ⋃ k : ℕ, singularitySetIter F S₀ k := rfl

/-- Membership characterization for `Dynamics.forwardSingularitySet`. -/
@[simp, grind =]
lemma mem_forwardSingularitySet_iff (F : X → X) (S₀ : Set X) (x : X) :
    x ∈ forwardSingularitySet F S₀ ↔ ∃ k : ℕ, F^[k] x ∈ S₀ := by
  simp only [forwardSingularitySet, Set.mem_iUnion, mem_singularitySetIter_iff]
  exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩⟩

/-- Full backward singularity set $\mathcal{S}^- = \bigcup_{k=0}^\infty \mathcal{S}^{(-k)}$
for an inverse map `Finv` and base singularity locus `S₀`. -/
def backwardSingularitySet (Finv : X → X) (S₀ : Set X) : Set X :=
  ⋃ k : ℕ, singularitySetIter Finv S₀ k

/-- Definitional expansion of `Dynamics.backwardSingularitySet`. -/
lemma backwardSingularitySet_def (Finv : X → X) (S₀ : Set X) :
    backwardSingularitySet Finv S₀ = ⋃ k : ℕ, singularitySetIter Finv S₀ k := rfl

/-- Membership characterization for `Dynamics.backwardSingularitySet`. -/
@[simp, grind =]
lemma mem_backwardSingularitySet_iff (Finv : X → X) (S₀ : Set X) (x : X) :
    x ∈ backwardSingularitySet Finv S₀ ↔ ∃ k : ℕ, Finv^[k] x ∈ S₀ := by
  simp only [backwardSingularitySet, Set.mem_iUnion, mem_singularitySetIter_iff]
  exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩⟩

/-- Bidirectional nonsingularity predicate: `x` lies outside both the full forward and full
backward singularity sets. -/
def IsNonsingular (F Finv : X → X) (S₀ : Set X) (x : X) : Prop :=
  x ∉ forwardSingularitySet F S₀ ∧ x ∉ backwardSingularitySet Finv S₀

/-- Membership characterization for `Dynamics.IsNonsingular`. -/
@[simp, grind =]
lemma isNonsingular_iff (F Finv : X → X) (S₀ : Set X) (x : X) :
    IsNonsingular F Finv S₀ x ↔
      x ∉ forwardSingularitySet F S₀ ∧ x ∉ backwardSingularitySet Finv S₀ := Iff.rfl

/-- Symmetry of `Dynamics.IsNonsingular` upon exchanging `F` and `Finv`. -/
theorem isNonsingular_symm_iff (F Finv : X → X) (S₀ : Set X) (x : X) :
    IsNonsingular F Finv S₀ x ↔ IsNonsingular Finv F S₀ x :=
  and_comm

/-- The base singularity locus `S₀` is contained in `forwardSingularitySet F S₀`. -/
theorem subset_forwardSingularitySet (F : X → X) (S₀ : Set X) :
    S₀ ⊆ forwardSingularitySet F S₀ := fun _ hx ↦
  (mem_forwardSingularitySet_iff F S₀ _).mpr ⟨0, hx⟩

/-- Every finite-horizon iterated singularity set is contained in `forwardSingularitySet`. -/
theorem singularitySetIter_subset_forwardSingularitySet (F : X → X) (S₀ : Set X) (k : ℕ) :
    singularitySetIter F S₀ k ⊆ forwardSingularitySet F S₀ :=
  Set.subset_iUnion (fun n ↦ singularitySetIter F S₀ n) k

/-- The base singularity locus `S₀` is contained in `backwardSingularitySet Finv S₀`. -/
theorem subset_backwardSingularitySet (Finv : X → X) (S₀ : Set X) :
    S₀ ⊆ backwardSingularitySet Finv S₀ :=
  subset_forwardSingularitySet Finv S₀

/-- Every finite-horizon backward iterated singularity set is contained in
`backwardSingularitySet`. -/
theorem singularitySetIter_subset_backwardSingularitySet (Finv : X → X) (S₀ : Set X) (k : ℕ) :
    singularitySetIter Finv S₀ k ⊆ backwardSingularitySet Finv S₀ :=
  singularitySetIter_subset_forwardSingularitySet Finv S₀ k

/-- A bidirectionally nonsingular point does not belong to the base singularity locus `S₀`. -/
theorem notMem_base_of_isNonsingular {F Finv : X → X} {S₀ : Set X} {x : X}
    (hx : IsNonsingular F Finv S₀ x) : x ∉ S₀ :=
  fun hmem ↦ hx.1 (subset_forwardSingularitySet F S₀ hmem)

/-- Forward invariance of `Dynamics.IsNonsingular` when `Finv` is a left inverse to `F` off `S₀`. -/
theorem isNonsingular_apply_of_isNonsingular {F Finv : X → X} {S₀ : Set X} {x : X}
    (hinv : ∀ y, y ∉ S₀ → Finv (F y) = y) (hx : IsNonsingular F Finv S₀ x) :
    IsNonsingular F Finv S₀ (F x) := by
  refine ⟨?_, ?_⟩
  · intro hfwd
    obtain ⟨k, hk⟩ := (mem_forwardSingularitySet_iff F S₀ (F x)).mp hfwd
    rw [← Function.iterate_succ_apply F k x] at hk
    exact hx.1 ((mem_forwardSingularitySet_iff F S₀ x).mpr ⟨k + 1, hk⟩)
  · intro hbwd
    obtain ⟨k, hk⟩ := (mem_backwardSingularitySet_iff Finv S₀ (F x)).mp hbwd
    cases k with
    | zero =>
      exact hx.1 ((mem_forwardSingularitySet_iff F S₀ x).mpr ⟨1, hk⟩)
    | succ m =>
      rw [Function.iterate_succ_apply Finv m (F x), hinv x (notMem_base_of_isNonsingular hx)] at hk
      exact hx.2 ((mem_backwardSingularitySet_iff Finv S₀ x).mpr ⟨m, hk⟩)

/-- Backward invariance of `Dynamics.IsNonsingular` when `F` is a left inverse to `Finv`
off `S₀`. -/
theorem isNonsingular_inv_of_isNonsingular {F Finv : X → X} {S₀ : Set X} {x : X}
    (hinv : ∀ y, y ∉ S₀ → F (Finv y) = y) (hx : IsNonsingular F Finv S₀ x) :
    IsNonsingular F Finv S₀ (Finv x) :=
  (isNonsingular_symm_iff F Finv S₀ (Finv x)).mpr
    (isNonsingular_apply_of_isNonsingular hinv ((isNonsingular_symm_iff F Finv S₀ x).mp hx))

/-- Iterated forward invariance of `Dynamics.IsNonsingular`. -/
theorem isNonsingular_iterate_of_isNonsingular {F Finv : X → X} {S₀ : Set X} {x : X}
    (hinv : ∀ y, y ∉ S₀ → Finv (F y) = y) (hx : IsNonsingular F Finv S₀ x) :
    ∀ n : ℕ, IsNonsingular F Finv S₀ (F^[n] x)
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact isNonsingular_apply_of_isNonsingular hinv
      (isNonsingular_iterate_of_isNonsingular hinv hx n)

end StayCountAndSingularities

/-! ### Section 2: Billiard $p$-metric, slope cones, and $2 \times 2$ matrix actions -/

section PMetricConesAndMatrices

/-- Billiard $p$-metric $\|dx\|_p = r \sin\theta\, |dx_1|$ on tangent vectors `dx : ℝ × ℝ`
at radius of curvature `r` and grazing angle `θ`. -/
noncomputable def billiardPMetric (r θ : ℝ) (dx : ℝ × ℝ) : ℝ :=
  r * Real.sin θ * |dx.1|

/-- Evaluation formula for `Dynamics.billiardPMetric`. -/
@[simp, grind =]
lemma billiardPMetric_apply (r θ : ℝ) (dx : ℝ × ℝ) :
    billiardPMetric r θ dx = r * Real.sin θ * |dx.1| := rfl

/-- Nonnegativity of `Dynamics.billiardPMetric` for `0 ≤ r` and `0 ≤ Real.sin θ`. -/
theorem billiardPMetric_nonneg {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ Real.sin θ) (dx : ℝ × ℝ) :
    0 ≤ billiardPMetric r θ dx := by
  rw [billiardPMetric_apply]
  positivity

/-- Strict positivity of `Dynamics.billiardPMetric` for `0 < r`, `0 < Real.sin θ`, and
`dx.1 ≠ 0`. -/
theorem billiardPMetric_pos {r θ : ℝ} (hr : 0 < r) (hθ : 0 < Real.sin θ) {dx : ℝ × ℝ}
    (hdx : dx.1 ≠ 0) : 0 < billiardPMetric r θ dx := by
  rw [billiardPMetric_apply]
  have h1 : 0 < |dx.1| := abs_pos.mpr hdx
  positivity

/-- Absolute homogeneity of `Dynamics.billiardPMetric` under scalar multiplication. -/
theorem billiardPMetric_smul (r θ c : ℝ) (dx : ℝ × ℝ) :
    billiardPMetric r θ (c • dx) = |c| * billiardPMetric r θ dx := by
  simp only [billiardPMetric_apply, Prod.smul_fst, smul_eq_mul, abs_mul]
  ring

/-- Sign symmetry of `Dynamics.billiardPMetric`. -/
lemma billiardPMetric_neg (r θ : ℝ) (dx : ℝ × ℝ) :
    billiardPMetric r θ (-dx) = billiardPMetric r θ dx := by
  simp [billiardPMetric_apply]

/-- Upper bound `billiardPMetric r θ dx ≤ r * planarNorm dx` for `0 ≤ r`. -/
theorem billiardPMetric_le_mul_planarNorm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (dx : ℝ × ℝ) :
    billiardPMetric r θ dx ≤ r * planarNorm dx := by
  rw [billiardPMetric_apply]
  have hnorm : |dx.1| ≤ planarNorm dx := by
    rw [planarNorm_apply, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsin : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h1 : r * Real.sin θ * |dx.1| ≤ r * |dx.1| := by
    have hmul : r * Real.sin θ ≤ r * 1 := mul_le_mul_of_nonneg_left hsin hr
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg dx.1)
  have h2 : r * |dx.1| ≤ r * planarNorm dx := mul_le_mul_of_nonneg_left hnorm hr
  exact h1.trans h2

/-- Closed two-sided slope cone $\{v \in \mathbb{R}^2 : a \le v_2 / v_1 \le b\}$ (including $0$). -/
def slopeCone (a b : ℝ) : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | (0 ≤ v.1 ∧ a * v.1 ≤ v.2 ∧ v.2 ≤ b * v.1) ∨
    (v.1 ≤ 0 ∧ b * v.1 ≤ v.2 ∧ v.2 ≤ a * v.1)}

/-- Definitional expansion of `Dynamics.slopeCone`. -/
lemma slopeCone_def (a b : ℝ) :
    slopeCone a b = {v : ℝ × ℝ | (0 ≤ v.1 ∧ a * v.1 ≤ v.2 ∧ v.2 ≤ b * v.1) ∨
      (v.1 ≤ 0 ∧ b * v.1 ≤ v.2 ∧ v.2 ≤ a * v.1)} := rfl

/-- Membership characterization for `Dynamics.slopeCone`. -/
@[simp, grind =]
lemma mem_slopeCone_iff {a b : ℝ} {v : ℝ × ℝ} :
    v ∈ slopeCone a b ↔ (0 ≤ v.1 ∧ a * v.1 ≤ v.2 ∧ v.2 ≤ b * v.1) ∨
      (v.1 ≤ 0 ∧ b * v.1 ≤ v.2 ∧ v.2 ≤ a * v.1) := Iff.rfl

/-- Open two-sided strict slope cone $\{v \in \mathbb{R}^2 : v_1 \ne 0,\; a < v_2 / v_1 < b\}$. -/
def strictSlopeCone (a b : ℝ) : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | (0 < v.1 ∧ a * v.1 < v.2 ∧ v.2 < b * v.1) ∨
    (v.1 < 0 ∧ b * v.1 < v.2 ∧ v.2 < a * v.1)}

/-- Definitional expansion of `Dynamics.strictSlopeCone`. -/
lemma strictSlopeCone_def (a b : ℝ) :
    strictSlopeCone a b = {v : ℝ × ℝ | (0 < v.1 ∧ a * v.1 < v.2 ∧ v.2 < b * v.1) ∨
      (v.1 < 0 ∧ b * v.1 < v.2 ∧ v.2 < a * v.1)} := rfl

/-- Membership characterization for `Dynamics.strictSlopeCone`. -/
@[simp, grind =]
lemma mem_strictSlopeCone_iff {a b : ℝ} {v : ℝ × ℝ} :
    v ∈ strictSlopeCone a b ↔ (0 < v.1 ∧ a * v.1 < v.2 ∧ v.2 < b * v.1) ∨
      (v.1 < 0 ∧ b * v.1 < v.2 ∧ v.2 < a * v.1) := Iff.rfl

/-- Closed half-quadrant cone `slopeCone 0 1` ($0 \le v_2 / v_1 \le 1$). -/
def halfQuadrantCone : Set (ℝ × ℝ) := slopeCone 0 1

/-- Definitional expansion of `Dynamics.halfQuadrantCone`. -/
lemma halfQuadrantCone_def : halfQuadrantCone = slopeCone 0 1 := rfl

/-- Membership characterization for `Dynamics.halfQuadrantCone`. -/
@[simp, grind =]
lemma mem_halfQuadrantCone_iff {v : ℝ × ℝ} :
    v ∈ halfQuadrantCone ↔
      (0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.2 ≤ v.1) ∨ (v.1 ≤ 0 ∧ v.1 ≤ v.2 ∧ v.2 ≤ 0) := by
  simp [halfQuadrantCone]

/-- Open half-quadrant cone `strictSlopeCone 0 1` ($0 < v_2 / v_1 < 1$). -/
def strictHalfQuadrantCone : Set (ℝ × ℝ) := strictSlopeCone 0 1

/-- Definitional expansion of `Dynamics.strictHalfQuadrantCone`. -/
lemma strictHalfQuadrantCone_def : strictHalfQuadrantCone = strictSlopeCone 0 1 := rfl

/-- Membership characterization for `Dynamics.strictHalfQuadrantCone`. -/
@[simp, grind =]
lemma mem_strictHalfQuadrantCone_iff {v : ℝ × ℝ} :
    v ∈ strictHalfQuadrantCone ↔
      (0 < v.1 ∧ 0 < v.2 ∧ v.2 < v.1) ∨ (v.1 < 0 ∧ v.1 < v.2 ∧ v.2 < 0) := by
  simp [strictHalfQuadrantCone]

/-- Zero belongs to every closed slope cone. -/
lemma zero_mem_slopeCone (a b : ℝ) : (0 : ℝ × ℝ) ∈ slopeCone a b := by
  left
  simp

/-- Zero does not belong to any strict slope cone. -/
lemma zero_notMem_strictSlopeCone (a b : ℝ) : (0 : ℝ × ℝ) ∉ strictSlopeCone a b := by
  simp

/-- Central symmetry of `Dynamics.slopeCone`. -/
lemma neg_mem_slopeCone_iff {a b : ℝ} {v : ℝ × ℝ} :
    -v ∈ slopeCone a b ↔ v ∈ slopeCone a b := by
  simp only [mem_slopeCone_iff, Prod.fst_neg, Prod.snd_neg]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩

/-- Central symmetry of `Dynamics.strictSlopeCone`. -/
lemma neg_mem_strictSlopeCone_iff {a b : ℝ} {v : ℝ × ℝ} :
    -v ∈ strictSlopeCone a b ↔ v ∈ strictSlopeCone a b := by
  simp only [mem_strictSlopeCone_iff, Prod.fst_neg, Prod.snd_neg]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩

/-- Inclusion of `strictSlopeCone a b` in `slopeCone a b`. -/
theorem strictSlopeCone_subset_slopeCone (a b : ℝ) :
    strictSlopeCone a b ⊆ slopeCone a b := by
  intro v hv
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.le, h2.le, h3.le⟩
  · exact Or.inr ⟨h1.le, h2.le, h3.le⟩

/-- Monotonicity of `Dynamics.slopeCone` under widening slope intervals. -/
theorem slopeCone_mono {a' a b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    slopeCone a b ⊆ slopeCone a' b' := by
  intro v hv
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨h1, by nlinarith, by nlinarith⟩

/-- Monotonicity of `Dynamics.strictSlopeCone` under widening slope intervals. -/
theorem strictSlopeCone_mono {a' a b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    strictSlopeCone a b ⊆ strictSlopeCone a' b' := by
  intro v hv
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨h1, by nlinarith, by nlinarith⟩

/-- Inclusion of `Dynamics.halfQuadrantCone` in `Dynamics.increasingCone`. -/
theorem halfQuadrantCone_subset_increasingCone : halfQuadrantCone ⊆ increasingCone := by
  intro v hv
  rw [mem_halfQuadrantCone_iff] at hv
  rw [mem_increasingCone_iff]
  rcases hv with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ <;> nlinarith

/-- Inclusion of `Dynamics.strictHalfQuadrantCone` in `Dynamics.strictIncreasingCone`. -/
theorem strictHalfQuadrantCone_subset_strictIncreasingCone :
    strictHalfQuadrantCone ⊆ strictIncreasingCone := by
  intro v hv
  rw [mem_strictHalfQuadrantCone_iff] at hv
  rw [mem_strictIncreasingCone_iff]
  rcases hv with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ <;> nlinarith

/-- Euclidean norm bound on `slopeCone a b` for `0 ≤ a`:
$\|v\| \le \sqrt{1 + b^2}\, |v_1|$. -/
theorem planarNorm_le_of_mem_slopeCone {a b : ℝ} (ha : 0 ≤ a) {v : ℝ × ℝ}
    (hv : v ∈ slopeCone a b) :
    planarNorm v ≤ Real.sqrt (1 + b ^ 2) * |v.1| := by
  have hv2sq : v.2 ^ 2 ≤ (b * v.1) ^ 2 := by
    rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have h0 : 0 ≤ v.2 := le_trans (mul_nonneg ha h1) h2
      nlinarith
    · have h0 : v.2 ≤ 0 := le_trans h3 (mul_nonpos_of_nonneg_of_nonpos ha h1)
      nlinarith
  rw [planarNorm_apply, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith

/-- Lower bound comparing `Dynamics.billiardPMetric` against `Dynamics.planarNorm` on any
nonnegative slope cone `slopeCone a b` ($0 \le a$). -/
theorem billiardPMetric_ge_of_mem_slopeCone {r θ a b : ℝ} (hr : 0 ≤ r)
    (hθ : 0 ≤ Real.sin θ) (ha : 0 ≤ a) {v : ℝ × ℝ} (hv : v ∈ slopeCone a b) :
    r * Real.sin θ / Real.sqrt (1 + b ^ 2) * planarNorm v ≤ billiardPMetric r θ v := by
  have hden : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm := planarNorm_le_of_mem_slopeCone ha hv
  rw [billiardPMetric_apply, div_mul_eq_mul_div, div_le_iff₀ hden]
  have hrs : 0 ≤ r * Real.sin θ := mul_nonneg hr hθ
  calc r * Real.sin θ * planarNorm v
      ≤ r * Real.sin θ * (Real.sqrt (1 + b ^ 2) * |v.1|) :=
        mul_le_mul_of_nonneg_left hnorm hrs
    _ = r * Real.sin θ * |v.1| * Real.sqrt (1 + b ^ 2) := by ring

/-- Linear action of a $2 \times 2$ real matrix on `ℝ × ℝ`. -/
def billiardDiffAction (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- Evaluation formula for `Dynamics.billiardDiffAction`. -/
lemma billiardDiffAction_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    billiardDiffAction M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := rfl

/-- First coordinate of `Dynamics.billiardDiffAction`. -/
@[simp, grind =]
lemma billiardDiffAction_fst (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    (billiardDiffAction M v).1 = M 0 0 * v.1 + M 0 1 * v.2 := rfl

/-- Second coordinate of `Dynamics.billiardDiffAction`. -/
@[simp, grind =]
lemma billiardDiffAction_snd (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    (billiardDiffAction M v).2 = M 1 0 * v.1 + M 1 1 * v.2 := rfl

/-- Zero preservation of `Dynamics.billiardDiffAction`. -/
@[simp]
lemma billiardDiffAction_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    billiardDiffAction M 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.billiardDiffAction`. -/
lemma billiardDiffAction_add (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    billiardDiffAction M (u + v) = billiardDiffAction M u + billiardDiffAction M v := by
  ext <;> simp <;> ring

/-- Homogeneity of `Dynamics.billiardDiffAction`. -/
lemma billiardDiffAction_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ) :
    billiardDiffAction M (c • v) = c • billiardDiffAction M v := by
  ext <;> simp <;> ring

/-- Negation equivariance of `Dynamics.billiardDiffAction` in the vector argument. -/
@[simp]
lemma billiardDiffAction_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    billiardDiffAction M (-v) = -billiardDiffAction M v := by
  ext <;> simp <;> ring

/-- Negation equivariance of `Dynamics.billiardDiffAction` in the matrix argument. -/
@[simp]
lemma billiardDiffAction_neg_matrix (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    billiardDiffAction (-M) v = -billiardDiffAction M v := by
  ext <;> simp <;> ring

/-- Multiplicativity of `Dynamics.billiardDiffAction` under $2 \times 2$ matrix multiplication. -/
theorem billiardDiffAction_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    billiardDiffAction (A * B) v = billiardDiffAction A (billiardDiffAction B v) := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Upper-triangular shear matrix $\begin{pmatrix} 1 & 2k \\ 0 & 1 \end{pmatrix}$ arising from
consecutive reflections along a circular focusing arc. -/
def billiardShearMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 2 * k
    | 1, 0 => 0
    | 1, 1 => 1
    | _, _ => 0

/-- Definitional expansion of `Dynamics.billiardShearMatrix`. -/
lemma billiardShearMatrix_def (k : ℝ) :
    billiardShearMatrix k = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1
      | 0, 1 => 2 * k
      | 1, 0 => 0
      | 1, 1 => 1
      | _, _ => 0 := rfl

/-- `(0, 0)` entry of `Dynamics.billiardShearMatrix`. -/
@[simp, grind =]
lemma billiardShearMatrix_zero_zero (k : ℝ) : billiardShearMatrix k 0 0 = 1 := rfl

/-- `(0, 1)` entry of `Dynamics.billiardShearMatrix`. -/
@[simp, grind =]
lemma billiardShearMatrix_zero_one (k : ℝ) : billiardShearMatrix k 0 1 = 2 * k := rfl

/-- `(1, 0)` entry of `Dynamics.billiardShearMatrix`. -/
@[simp, grind =]
lemma billiardShearMatrix_one_zero (k : ℝ) : billiardShearMatrix k 1 0 = 0 := rfl

/-- `(1, 1)` entry of `Dynamics.billiardShearMatrix`. -/
@[simp, grind =]
lemma billiardShearMatrix_one_one (k : ℝ) : billiardShearMatrix k 1 1 = 1 := rfl

/-- At `k = 0`, `Dynamics.billiardShearMatrix` is the identity matrix. -/
@[simp]
lemma billiardShearMatrix_zero : billiardShearMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [billiardShearMatrix]

/-- Additive semigroup law for `Dynamics.billiardShearMatrix`. -/
theorem billiardShearMatrix_mul (k₁ k₂ : ℝ) :
    billiardShearMatrix k₁ * billiardShearMatrix k₂ = billiardShearMatrix (k₁ + k₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Predicate asserting that all four entries of a $2 \times 2$ real matrix are strictly
positive. -/
def isPosMatrix2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < M 0 0 ∧ 0 < M 0 1 ∧ 0 < M 1 0 ∧ 0 < M 1 1

/-- Characterization of `Dynamics.isPosMatrix2`. -/
@[simp, grind =]
lemma isPosMatrix2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    isPosMatrix2 M ↔ 0 < M 0 0 ∧ 0 < M 0 1 ∧ 0 < M 1 0 ∧ 0 < M 1 1 := Iff.rfl

/-- Predicate asserting that all four entries of a $2 \times 2$ real matrix are strictly
negative. -/
def isNegMatrix2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M 0 0 < 0 ∧ M 0 1 < 0 ∧ M 1 0 < 0 ∧ M 1 1 < 0

/-- Characterization of `Dynamics.isNegMatrix2`. -/
@[simp, grind =]
lemma isNegMatrix2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    isNegMatrix2 M ↔ M 0 0 < 0 ∧ M 0 1 < 0 ∧ M 1 0 < 0 ∧ M 1 1 < 0 := Iff.rfl

/-- Positive shear matrices preserve `Dynamics.increasingCone`. -/
theorem billiardDiffAction_shear_mem_increasingCone {k : ℝ} (hk : 0 ≤ k) {v : ℝ × ℝ}
    (hv : v ∈ increasingCone) :
    billiardDiffAction (billiardShearMatrix k) v ∈ increasingCone := by
  rw [mem_increasingCone_iff] at hv ⊢
  simp only [billiardDiffAction_fst, billiardDiffAction_snd, billiardShearMatrix_zero_zero,
    billiardShearMatrix_zero_one, billiardShearMatrix_one_zero, billiardShearMatrix_one_one,
    one_mul, zero_mul, zero_add]
  nlinarith [sq_nonneg v.2]

/-- Positive shear matrices preserve `Dynamics.halfQuadrantCone`. -/
theorem billiardDiffAction_shear_mem_halfQuadrantCone {k : ℝ} (hk : 0 ≤ k) {v : ℝ × ℝ}
    (hv : v ∈ halfQuadrantCone) :
    billiardDiffAction (billiardShearMatrix k) v ∈ halfQuadrantCone := by
  rw [mem_halfQuadrantCone_iff] at hv ⊢
  simp only [billiardDiffAction_fst, billiardDiffAction_snd, billiardShearMatrix_zero_zero,
    billiardShearMatrix_zero_one, billiardShearMatrix_one_zero, billiardShearMatrix_one_one,
    one_mul, zero_mul, zero_add]
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨by nlinarith, h2, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith, h3⟩

/-- A strictly positive shear maps `Dynamics.strictIncreasingCone` into
`strictSlopeCone 0 (1 / (2 * k))`. -/
theorem billiardDiffAction_shear_mem_strictSlopeCone {k : ℝ} (hk : 0 < k) {v : ℝ × ℝ}
    (hv : v ∈ strictIncreasingCone) :
    billiardDiffAction (billiardShearMatrix k) v ∈ strictSlopeCone 0 (1 / (2 * k)) := by
  rw [mem_strictIncreasingCone_iff] at hv
  rw [mem_strictSlopeCone_iff]
  simp only [billiardDiffAction_fst, billiardDiffAction_snd, billiardShearMatrix_zero_zero,
    billiardShearMatrix_zero_one, billiardShearMatrix_one_zero, billiardShearMatrix_one_one,
    one_mul, zero_mul, zero_add]
  have h2k : 0 < 2 * k := by positivity
  have hinv : 1 / (2 * k) * (2 * k) = 1 := one_div_mul_cancel h2k.ne'
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hv.ne') with h1 | h1
  · have h2 : v.2 < 0 := by nlinarith
    right
    refine ⟨by nlinarith, ?_, h2⟩
    have hmul : 1 / (2 * k) * (v.1 + 2 * k * v.2) = v.1 / (2 * k) + v.2 := by
      calc 1 / (2 * k) * (v.1 + 2 * k * v.2)
          = v.1 / (2 * k) + 1 / (2 * k) * (2 * k) * v.2 := by ring
        _ = v.1 / (2 * k) + v.2 := by rw [hinv, one_mul]
    rw [hmul]
    have hdiv : v.1 / (2 * k) < 0 := div_neg_of_neg_of_pos h1 h2k
    linarith
  · have h2 : 0 < v.2 := by nlinarith
    left
    refine ⟨by nlinarith, h2, ?_⟩
    have hmul : 1 / (2 * k) * (v.1 + 2 * k * v.2) = v.1 / (2 * k) + v.2 := by
      calc 1 / (2 * k) * (v.1 + 2 * k * v.2)
          = v.1 / (2 * k) + 1 / (2 * k) * (2 * k) * v.2 := by ring
        _ = v.1 / (2 * k) + v.2 := by rw [hinv, one_mul]
    rw [hmul]
    have hdiv : 0 < v.1 / (2 * k) := div_pos h1 h2k
    linarith

/-- For `1 ≤ k`, a shear maps `Dynamics.strictIncreasingCone` into
`Dynamics.strictHalfQuadrantCone`. -/
theorem billiardDiffAction_shear_mem_strictHalfQuadrantCone {k : ℝ} (hk : 1 ≤ k) {v : ℝ × ℝ}
    (hv : v ∈ strictIncreasingCone) :
    billiardDiffAction (billiardShearMatrix k) v ∈ strictHalfQuadrantCone := by
  have hkpos : 0 < k := by linarith
  have hsub := billiardDiffAction_shear_mem_strictSlopeCone hkpos hv
  have hle : 1 / (2 * k) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  exact strictSlopeCone_mono le_rfl hle hsub

/-- Non-contraction of `Dynamics.billiardPMetric` under positive shears on
`Dynamics.increasingCone`. -/
theorem billiardPMetric_shear_ge {r θ k : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ Real.sin θ) (hk : 0 ≤ k)
    {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    billiardPMetric r θ v ≤
      billiardPMetric r θ (billiardDiffAction (billiardShearMatrix k) v) := by
  rw [mem_increasingCone_iff] at hv
  simp only [billiardPMetric_apply, billiardDiffAction_fst, billiardShearMatrix_zero_zero,
    billiardShearMatrix_zero_one, one_mul]
  have habs : |v.1| ≤ |v.1 + 2 * k * v.2| := by
    rw [← sq_le_sq]
    nlinarith [sq_nonneg (k * v.2)]
  exact mul_le_mul_of_nonneg_left habs (mul_nonneg hr hθ)

private lemma mem_increasingCone_cases {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    (0 ≤ v.1 ∧ 0 ≤ v.2 ∧ (0 < v.1 ∨ 0 < v.2)) ∨
      (v.1 ≤ 0 ∧ v.2 ≤ 0 ∧ (v.1 < 0 ∨ v.2 < 0)) := by
  rw [mem_increasingCone_iff] at hv
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := by
      intro h2
      exact hv0 (Prod.ext h1 h2)
    rcases lt_or_gt_of_ne h2 with h2lt | h2gt
    · exact Or.inr ⟨h1.le, h2lt.le, Or.inr h2lt⟩
    · exact Or.inl ⟨h1.ge, h2gt.le, Or.inr h2gt⟩
  · rcases lt_or_gt_of_ne h1 with h1lt | h1gt
    · have h2 : v.2 ≤ 0 := by nlinarith
      exact Or.inr ⟨h1lt.le, h2, Or.inl h1lt⟩
    · have h2 : 0 ≤ v.2 := by nlinarith
      exact Or.inl ⟨h1gt.le, h2, Or.inl h1gt⟩

/-- Entrywise-positive $2 \times 2$ matrices map nonzero vectors in `Dynamics.increasingCone`
into `Dynamics.strictIncreasingCone`. -/
theorem billiardDiffAction_posMatrix_mem_strictIncreasingCone {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : isPosMatrix2 M) {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    billiardDiffAction M v ∈ strictIncreasingCone := by
  obtain ⟨h00, h01, h10, h11⟩ := hM
  rw [mem_strictIncreasingCone_iff, billiardDiffAction_fst, billiardDiffAction_snd]
  rcases mem_increasingCone_cases hv hv0 with ⟨h1, h2, hpos⟩ | ⟨h1, h2, hneg⟩
  · have hw1 : 0 < M 0 0 * v.1 + M 0 1 * v.2 := by
      rcases hpos with h1p | h2p <;> nlinarith
    have hw2 : 0 < M 1 0 * v.1 + M 1 1 * v.2 := by
      rcases hpos with h1p | h2p <;> nlinarith
    exact mul_pos hw1 hw2
  · have hw1 : M 0 0 * v.1 + M 0 1 * v.2 < 0 := by
      rcases hneg with h1n | h2n <;> nlinarith
    have hw2 : M 1 0 * v.1 + M 1 1 * v.2 < 0 := by
      rcases hneg with h1n | h2n <;> nlinarith
    exact mul_pos_of_neg_of_neg hw1 hw2

/-- Entrywise-negative $2 \times 2$ matrices map nonzero vectors in `Dynamics.increasingCone`
into `Dynamics.strictIncreasingCone`. -/
theorem billiardDiffAction_negMatrix_mem_strictIncreasingCone {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : isNegMatrix2 M) {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    billiardDiffAction M v ∈ strictIncreasingCone := by
  have hpos : isPosMatrix2 (-M) :=
    ⟨neg_pos.mpr hM.1, neg_pos.mpr hM.2.1, neg_pos.mpr hM.2.2.1, neg_pos.mpr hM.2.2.2⟩
  have hmem := billiardDiffAction_posMatrix_mem_strictIncreasingCone hpos hv hv0
  rw [billiardDiffAction_neg_matrix, neg_mem_strictIncreasingCone_iff] at hmem
  exact hmem

/-- Entrywise-positive $2 \times 2$ matrices map nonzero vectors in `Dynamics.increasingCone`
into `strictSlopeCone a b` whenever both column slope ratios lie in $(a, b)$. -/
theorem billiardDiffAction_posMatrix_mem_strictSlopeCone {M : Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ} (hM : isPosMatrix2 M)
    (ha0 : a < M 1 0 / M 0 0) (hb0 : M 1 0 / M 0 0 < b)
    (ha1 : a < M 1 1 / M 0 1) (hb1 : M 1 1 / M 0 1 < b)
    {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    billiardDiffAction M v ∈ strictSlopeCone a b := by
  obtain ⟨h00, h01, _, _⟩ := hM
  have ha0' : a * M 0 0 < M 1 0 := (lt_div_iff₀ h00).mp ha0
  have hb0' : M 1 0 < b * M 0 0 := (div_lt_iff₀ h00).mp hb0
  have ha1' : a * M 0 1 < M 1 1 := (lt_div_iff₀ h01).mp ha1
  have hb1' : M 1 1 < b * M 0 1 := (div_lt_iff₀ h01).mp hb1
  rw [mem_strictSlopeCone_iff, billiardDiffAction_fst, billiardDiffAction_snd]
  rcases mem_increasingCone_cases hv hv0 with ⟨h1, h2, hpos⟩ | ⟨h1, h2, hneg⟩
  · left
    rcases hpos with h1p | h2p
    · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · right
    rcases hneg with h1n | h2n
    · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Entrywise-negative $2 \times 2$ matrices map nonzero vectors in `Dynamics.increasingCone`
into `strictSlopeCone a b` whenever both column slope ratios lie in $(a, b)$. -/
theorem billiardDiffAction_negMatrix_mem_strictSlopeCone {M : Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ} (hM : isNegMatrix2 M)
    (ha0 : a < M 1 0 / M 0 0) (hb0 : M 1 0 / M 0 0 < b)
    (ha1 : a < M 1 1 / M 0 1) (hb1 : M 1 1 / M 0 1 < b)
    {v : ℝ × ℝ} (hv : v ∈ increasingCone) (hv0 : v ≠ 0) :
    billiardDiffAction M v ∈ strictSlopeCone a b := by
  have hpos : isPosMatrix2 (-M) :=
    ⟨neg_pos.mpr hM.1, neg_pos.mpr hM.2.1, neg_pos.mpr hM.2.2.1, neg_pos.mpr hM.2.2.2⟩
  have h0 : (-M) 1 0 / (-M) 0 0 = M 1 0 / M 0 0 := by simp [neg_div_neg_eq]
  have h1 : (-M) 1 1 / (-M) 0 1 = M 1 1 / M 0 1 := by simp [neg_div_neg_eq]
  have hmem := billiardDiffAction_posMatrix_mem_strictSlopeCone hpos
    (h0 ▸ ha0) (h0 ▸ hb0) (h1 ▸ ha1) (h1 ▸ hb1) hv hv0
  rw [billiardDiffAction_neg_matrix, neg_mem_strictSlopeCone_iff] at hmem
  exact hmem

end PMetricConesAndMatrices

/-! ### Section 3: Focusing-arc wavefront curvature and Riccati bridge -/

section FocusingWavefront

/-- Post-collision wavefront curvature
$\mathcal{B}^+ = \bigl(-dx_2 / (r\, dx_1) - 1 / r\bigr) / \sin \theta$
on a focusing arc of radius of curvature `r` at grazing angle `θ`. -/
noncomputable def focusingWavefrontCurvature (r θ : ℝ) (dx : ℝ × ℝ) : ℝ :=
  (-(dx.2 / (r * dx.1)) - 1 / r) / Real.sin θ

/-- Evaluation formula for `Dynamics.focusingWavefrontCurvature`. -/
@[simp, grind =]
lemma focusingWavefrontCurvature_apply (r θ : ℝ) (dx : ℝ × ℝ) :
    focusingWavefrontCurvature r θ dx = (-(dx.2 / (r * dx.1)) - 1 / r) / Real.sin θ := rfl

/-- On `Dynamics.increasingCone`, the focusing wavefront curvature satisfies
$\mathcal{B}^+ \le -(r \sin\theta)^{-1}$ whenever `0 < r`, `0 < Real.sin θ`, and `dx.1 ≠ 0`. -/
theorem focusingWavefrontCurvature_le_neg_inv {r θ : ℝ} (hr : 0 < r) (hθ : 0 < Real.sin θ)
    {dx : ℝ × ℝ} (hdx : dx ∈ increasingCone) (hdx1 : dx.1 ≠ 0) :
    focusingWavefrontCurvature r θ dx ≤ -(1 / (r * Real.sin θ)) := by
  rw [mem_increasingCone_iff] at hdx
  rw [focusingWavefrontCurvature_apply]
  have hratio : 0 ≤ dx.2 / (r * dx.1) := by
    have hmul : dx.2 / (r * dx.1) = (dx.1 * dx.2) / (r * dx.1 ^ 2) := by
      field_simp [hdx1, hr.ne']
    rw [hmul]
    exact div_nonneg hdx (by positivity)
  have hnum : -(dx.2 / (r * dx.1)) - 1 / r ≤ -(1 / r) := by linarith
  have hdiv : (-(dx.2 / (r * dx.1)) - 1 / r) / Real.sin θ ≤ -(1 / r) / Real.sin θ :=
    div_le_div_of_nonneg_right hnum hθ.le
  calc (-(dx.2 / (r * dx.1)) - 1 / r) / Real.sin θ
      ≤ -(1 / r) / Real.sin θ := hdiv
    _ = -(1 / (r * Real.sin θ)) := by rw [neg_div, div_div]

/-- Specialization of `Dynamics.wavefrontCurvatureReflect` to a focusing arc of signed curvature
$K = -R^{-1}$ and grazing angle $\theta = \pi/2 - \varphi$. -/
theorem wavefrontCurvatureReflect_focusing (Bminus R θ : ℝ) :
    wavefrontCurvatureReflect Bminus (-(1 / R)) (Real.pi / 2 - θ) =
      Bminus - 2 / (R * Real.sin θ) := by
  rw [wavefrontCurvatureReflect_apply, Real.cos_pi_div_two_sub]
  ring

/-- Specialization of the Riccati wavefront curvature step `Dynamics.wavefrontCurvatureStep` to a
focusing arc of signed curvature $K = -R^{-1}$ and grazing angle $\theta = \pi/2 - \varphi$. -/
theorem wavefrontCurvatureStep_focusing (B₀ τ R θ : ℝ) :
    wavefrontCurvatureStep B₀ τ (-(1 / R)) (Real.pi / 2 - θ) =
      B₀ / (1 + τ * B₀) - 2 / (R * Real.sin θ) := by
  rw [wavefrontCurvatureStep_apply, Real.cos_pi_div_two_sub]
  ring

/-- Along a circular focusing arc of radius `R` with chord length $\tau = 2 R \sin \theta$,
the midpoint-focusing curvature $B_0 = -(R \sin \theta)^{-1}$ is a fixed point of the focusing
Riccati step. -/
theorem wavefrontCurvatureStep_focusing_circle_fixedPt {R θ : ℝ} (hR : R ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    wavefrontCurvatureStep (-(1 / (R * Real.sin θ))) (2 * R * Real.sin θ)
        (-(1 / R)) (Real.pi / 2 - θ) =
      -(1 / (R * Real.sin θ)) := by
  rw [wavefrontCurvatureStep_focusing]
  have hden : R * Real.sin θ ≠ 0 := mul_ne_zero hR hθ
  have h1 : 1 + 2 * R * Real.sin θ * -(1 / (R * Real.sin θ)) = -1 := by
    field_simp [hden]
    ring
  rw [h1]
  ring

end FocusingWavefront

/-! ### Section 4: Piecewise $C^4$ planar billiard boundaries and Wojtkowski criteria -/

section PiecewiseC4Boundary

/-- A closed piecewise-$C^4$ planar billiard boundary parameterized by arc length along each
positively oriented (counterclockwise) $C^4$ component curve, closing cyclically at endpoints and
globally $C^4$-periodic when consisting of a single smooth curve. -/
structure PiecewiseC4BilliardBoundary where
  /-- Number of smooth $C^4$ boundary arcs. -/
  numArcs : ℕ
  /-- Positivity of the arc count. -/
  hnumArcs : 0 < numArcs
  /-- Arc length $\ell_i > 0$ of each boundary component. -/
  arcLength : Fin numArcs → ℝ
  /-- Positivity of every arc length. -/
  harcLength_pos : ∀ i, 0 < arcLength i
  /-- Positively oriented (counterclockwise) arc-length parameterized planar boundary curve
  $\gamma_i : \mathbb{R} \to \mathbb{R}^2$ for each component $i$. -/
  curve : Fin numArcs → ℝ → ℝ × ℝ
  /-- Each component curve is $C^4$ and unit-speed on an open neighborhood
  $(-\varepsilon, \ell_i + \varepsilon)$ of $[0, \ell_i]$. -/
  hregular : ∀ i, ∃ ε > 0,
    ContDiffOn ℝ 4 (curve i) (Set.Ioo (-ε) (arcLength i + ε)) ∧
      ∀ s ∈ Set.Ioo (-ε) (arcLength i + ε),
        (deriv (fun t ↦ (curve i t).1) s) ^ 2 +
          (deriv (fun t ↦ (curve i t).2) s) ^ 2 = 1
  /-- Cyclic closure: the terminal point of arc $i$ coincides with the initial point of its
  cyclic successor. -/
  hclosed : ∀ i : Fin numArcs,
    curve i (arcLength i) = curve ⟨(i.1 + 1) % numArcs, Nat.mod_lt _ hnumArcs⟩ 0
  /-- When the boundary consists of a single smooth closed curve (`numArcs = 1`), it is globally
  $C^4$ and $\ell_0$-periodic. -/
  hperiodic_single : numArcs = 1 → ∀ i : Fin numArcs,
    ContDiff ℝ 4 (curve i) ∧ Function.Periodic (curve i) (arcLength i)

namespace PiecewiseC4BilliardBoundary

/-- Cyclic successor index of arc `i` around the closed billiard boundary. -/
def nextArc (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) : Fin B.numArcs :=
  ⟨(i.1 + 1) % B.numArcs, Nat.mod_lt _ B.hnumArcs⟩

/-- Definitional value of the cyclic successor index `nextArc`. -/
@[simp]
lemma nextArc_val (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) :
    (B.nextArc i).1 = (i.1 + 1) % B.numArcs := rfl

/-- Unit tangent vector $T_i(s) = (x_i'(s), y_i'(s))$ along component `i` at arc length `s`. -/
noncomputable def tangent (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) (s : ℝ) :
    ℝ × ℝ :=
  (deriv (fun t ↦ (B.curve i t).1) s, deriv (fun t ↦ (B.curve i t).2) s)

/-- Definitional expansion of `Dynamics.PiecewiseC4BilliardBoundary.tangent`. -/
lemma tangent_def (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) (s : ℝ) :
    B.tangent i s =
      (deriv (fun t ↦ (B.curve i t).1) s, deriv (fun t ↦ (B.curve i t).2) s) := rfl

/-- Acceleration vector $A_i(s) = (x_i''(s), y_i''(s))$ along component `i` at arc length `s`. -/
noncomputable def accel (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) (s : ℝ) :
    ℝ × ℝ :=
  (deriv (fun t ↦ deriv (fun u ↦ (B.curve i u).1) t) s,
    deriv (fun t ↦ deriv (fun u ↦ (B.curve i u).2) t) s)

/-- Definitional expansion of `Dynamics.PiecewiseC4BilliardBoundary.accel`. -/
lemma accel_def (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) (s : ℝ) :
    B.accel i s =
      (deriv (fun t ↦ deriv (fun u ↦ (B.curve i u).1) t) s,
        deriv (fun t ↦ deriv (fun u ↦ (B.curve i u).2) t) s) := rfl

/-- Signed billiard curvature $\kappa_i(s) = y_i'(s) x_i''(s) - x_i'(s) y_i''(s)$ along component
`i`, negative on focusing arcs (for example, $\kappa \equiv -1$ on the unit circle
$(\cos s, \sin s)$). -/
noncomputable def curvature (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) (s : ℝ) : ℝ :=
  (B.tangent i s).2 * (B.accel i s).1 - (B.tangent i s).1 * (B.accel i s).2

/-- Definitional expansion of `Dynamics.PiecewiseC4BilliardBoundary.curvature`. -/
lemma curvature_def (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) (s : ℝ) :
    B.curvature i s =
      (B.tangent i s).2 * (B.accel i s).1 - (B.tangent i s).1 * (B.accel i s).2 := rfl

/-- Radius of curvature $\rho_i(s) = -1 / \kappa_i(s)$ along component `i`. -/
noncomputable def radiusOfCurvature (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs)
    (s : ℝ) : ℝ :=
  -(1 / B.curvature i s)

/-- Definitional expansion of `Dynamics.PiecewiseC4BilliardBoundary.radiusOfCurvature`. -/
lemma radiusOfCurvature_def (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) (s : ℝ) :
    B.radiusOfCurvature i s = -(1 / B.curvature i s) := rfl

/-- Strict positivity of the radius of curvature wherever the signed curvature is negative. -/
theorem radiusOfCurvature_pos (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) {s : ℝ}
    (hκ : B.curvature i s < 0) : 0 < B.radiusOfCurvature i s := by
  rw [radiusOfCurvature_def]
  have hneg : 1 / B.curvature i s < 0 := div_neg_of_pos_of_neg one_pos hκ
  linarith

/-- Planar cross product $T_i(\ell_i) \times T_{\mathrm{next}(i)}(0)$ measuring the signed turn
between the incoming tangent at the end of arc `i` and the outgoing tangent at the start of its
cyclic successor. -/
noncomputable def vertexTurnCross (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) : ℝ :=
  (B.tangent i (B.arcLength i)).1 * (B.tangent (B.nextArc i) 0).2 -
    (B.tangent i (B.arcLength i)).2 * (B.tangent (B.nextArc i) 0).1

/-- Definitional expansion of `Dynamics.PiecewiseC4BilliardBoundary.vertexTurnCross`. -/
lemma vertexTurnCross_def (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) :
    B.vertexTurnCross i =
      (B.tangent i (B.arcLength i)).1 * (B.tangent (B.nextArc i) 0).2 -
        (B.tangent i (B.arcLength i)).2 * (B.tangent (B.nextArc i) 0).1 := rfl

/-- Interior angle $\alpha_i = \pi - \arg(T_i(\ell_i) \cdot T_{\mathrm{next}(i)}(0) +
i (T_i(\ell_i) \times T_{\mathrm{next}(i)}(0)))$ at vertex `i` joining arc `i` to its cyclic
successor. -/
noncomputable def vertexInteriorAngle (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) :
    ℝ :=
  Real.pi - Complex.arg
    ⟨(B.tangent i (B.arcLength i)).1 * (B.tangent (B.nextArc i) 0).1 +
        (B.tangent i (B.arcLength i)).2 * (B.tangent (B.nextArc i) 0).2,
      B.vertexTurnCross i⟩

/-- Definitional expansion of `Dynamics.PiecewiseC4BilliardBoundary.vertexInteriorAngle`. -/
lemma vertexInteriorAngle_def (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) :
    B.vertexInteriorAngle i =
      Real.pi - Complex.arg
        ⟨(B.tangent i (B.arcLength i)).1 * (B.tangent (B.nextArc i) 0).1 +
            (B.tangent i (B.arcLength i)).2 * (B.tangent (B.nextArc i) 0).2,
          B.vertexTurnCross i⟩ := rfl

/-- The interior angle at vertex `i` is non-reflex ($\alpha_i \le \pi$) if and only if the
vertex turn cross product is nonnegative. -/
theorem vertexInteriorAngle_le_pi_iff (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) :
    B.vertexInteriorAngle i ≤ Real.pi ↔ 0 ≤ B.vertexTurnCross i := by
  rw [vertexInteriorAngle_def, sub_le_self_iff]
  exact Complex.arg_nonneg_iff

/-- The interior angle at vertex `i` is reflex ($\alpha_i > \pi$) if and only if the vertex turn
cross product is strictly negative. -/
theorem pi_lt_vertexInteriorAngle_iff (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) :
    Real.pi < B.vertexInteriorAngle i ↔ B.vertexTurnCross i < 0 := by
  rw [vertexInteriorAngle_def]
  exact (show Real.pi < Real.pi - Complex.arg _ ↔ Complex.arg _ < 0 by
    constructor <;> intro h <;> linarith).trans Complex.arg_neg_iff

/-- For a single-arc smooth closed billiard boundary, the signed curvature is periodic with
period $\ell_i$. -/
theorem curvature_periodic_of_numArcs_eq_one (B : PiecewiseC4BilliardBoundary)
    (h1 : B.numArcs = 1) (i : Fin B.numArcs) :
    Function.Periodic (B.curvature i) (B.arcLength i) := by
  have hper := (B.hperiodic_single h1 i).2
  have ht1 := Function.Periodic.deriv (f := fun t ↦ (B.curve i t).1)
    (fun t ↦ congrArg Prod.fst (hper t))
  have ht2 := Function.Periodic.deriv (f := fun t ↦ (B.curve i t).2)
    (fun t ↦ congrArg Prod.snd (hper t))
  intro s
  simp only [curvature_def, tangent_def, accel_def]
  rw [ht1 s, ht2 s, ht1.deriv s, ht2.deriv s]

/-- For a single-arc smooth closed billiard boundary, the radius of curvature is periodic with
period $\ell_i$. -/
theorem radiusOfCurvature_periodic_of_numArcs_eq_one (B : PiecewiseC4BilliardBoundary)
    (h1 : B.numArcs = 1) (i : Fin B.numArcs) :
    Function.Periodic (B.radiusOfCurvature i) (B.arcLength i) := by
  have hκ := B.curvature_periodic_of_numArcs_eq_one h1 i
  intro s
  simp only [radiusOfCurvature_def]
  rw [hκ s]

/-- For a single-arc smooth closed billiard boundary, the derivative of the radius of curvature
takes equal values at the two endpoints $0$ and $\ell_i$. -/
theorem deriv_radiusOfCurvature_endpoints_eq_of_numArcs_eq_one
    (B : PiecewiseC4BilliardBoundary) (h1 : B.numArcs = 1) (i : Fin B.numArcs) :
    deriv (B.radiusOfCurvature i) 0 = deriv (B.radiusOfCurvature i) (B.arcLength i) := by
  have hper := (B.radiusOfCurvature_periodic_of_numArcs_eq_one h1 i).deriv
  simpa using (hper 0).symm

/-- Predicate that boundary component `i` is strictly focusing ($\kappa_i(s) < 0$ on
$[0, \ell_i]$). -/
def IsFocusingArc (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) : Prop :=
  ∀ s ∈ Set.Icc 0 (B.arcLength i), B.curvature i s < 0

/-- Characterization of `Dynamics.PiecewiseC4BilliardBoundary.IsFocusingArc`. -/
lemma isFocusingArc_iff (B : PiecewiseC4BilliardBoundary) (i : Fin B.numArcs) :
    B.IsFocusingArc i ↔ ∀ s ∈ Set.Icc 0 (B.arcLength i), B.curvature i s < 0 := Iff.rfl

/-- Strict convexity of a piecewise-$C^4$ billiard boundary: every arc is strictly focusing
($\kappa_i < 0$) and every interior vertex angle satisfies $\alpha_i \le \pi$. -/
def IsStrictlyConvex (B : PiecewiseC4BilliardBoundary) : Prop :=
  (∀ i, B.IsFocusingArc i) ∧
    (2 ≤ B.numArcs → ∀ i, B.vertexInteriorAngle i ≤ Real.pi)

/-- Characterization of `Dynamics.PiecewiseC4BilliardBoundary.IsStrictlyConvex`. -/
@[simp, grind =]
lemma isStrictlyConvex_iff (B : PiecewiseC4BilliardBoundary) :
    B.IsStrictlyConvex ↔
      (∀ i, B.IsFocusingArc i) ∧
        (2 ≤ B.numArcs → ∀ i, B.vertexInteriorAngle i ≤ Real.pi) := Iff.rfl

/-- Wojtkowski hyperbolicity criteria for a piecewise-$C^4$ planar billiard boundary: at every
common endpoint of two focusing arcs (when `numArcs ≥ 2`), the interior vertex angle is reflex
($\alpha_i > \pi$), and along every focusing arc the derivative $\rho_i'$ of the radius of
curvature is strictly decreasing on $[0, \ell_i]$. -/
def SatisfiesWojtkowskiCriteria (B : PiecewiseC4BilliardBoundary) : Prop :=
  (2 ≤ B.numArcs → ∀ i, B.IsFocusingArc i → B.IsFocusingArc (B.nextArc i) →
      Real.pi < B.vertexInteriorAngle i) ∧
    (∀ i, B.IsFocusingArc i →
      StrictAntiOn (deriv (B.radiusOfCurvature i)) (Set.Icc 0 (B.arcLength i)))

/-- Characterization of `Dynamics.PiecewiseC4BilliardBoundary.SatisfiesWojtkowskiCriteria`. -/
@[simp, grind =]
lemma satisfiesWojtkowskiCriteria_iff (B : PiecewiseC4BilliardBoundary) :
    B.SatisfiesWojtkowskiCriteria ↔
      (2 ≤ B.numArcs → ∀ i, B.IsFocusingArc i → B.IsFocusingArc (B.nextArc i) →
          Real.pi < B.vertexInteriorAngle i) ∧
        (∀ i, B.IsFocusingArc i →
          StrictAntiOn (deriv (B.radiusOfCurvature i)) (Set.Icc 0 (B.arcLength i))) :=
  Iff.rfl

end PiecewiseC4BilliardBoundary

/-- Unit circle $(\cos s, \sin s)$ as a single-arc piecewise-$C^4$ planar billiard boundary. -/
noncomputable def circleBilliardBoundary : PiecewiseC4BilliardBoundary where
  numArcs := 1
  hnumArcs := Nat.one_pos
  arcLength := fun _ ↦ 2 * Real.pi
  harcLength_pos := fun _ ↦ by positivity
  curve := fun _ s ↦ (Real.cos s, Real.sin s)
  hregular := fun _ ↦ by
    refine ⟨1, one_pos,
      (ContDiff.prodMk Real.contDiff_cos Real.contDiff_sin).contDiffOn, fun s _ ↦ ?_⟩
    rw [(Real.hasDerivAt_cos s).deriv, (Real.hasDerivAt_sin s).deriv]
    nlinarith [Real.sin_sq_add_cos_sq s]
  hclosed := fun _ ↦ by simp [Real.cos_two_pi, Real.sin_two_pi]
  hperiodic_single := fun _ _ ↦ by
    exact ⟨ContDiff.prodMk Real.contDiff_cos Real.contDiff_sin,
      fun s ↦ Prod.ext (Real.cos_periodic s) (Real.sin_periodic s)⟩

/-- The signed curvature of `Dynamics.circleBilliardBoundary` is identically $-1$. -/
theorem circleBilliardBoundary_curvature (i : Fin circleBilliardBoundary.numArcs) (s : ℝ) :
    circleBilliardBoundary.curvature i s = -1 := by
  have hcos : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ (Real.hasDerivAt_cos t).deriv
  have hsin : deriv Real.sin = Real.cos := funext fun t ↦ (Real.hasDerivAt_sin t).deriv
  have hcos2 : deriv (fun t ↦ -Real.sin t) s = -Real.cos s :=
    ((Real.hasDerivAt_sin s).neg : HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos s) s).deriv
  rw [PiecewiseC4BilliardBoundary.curvature_def, PiecewiseC4BilliardBoundary.tangent_def,
    PiecewiseC4BilliardBoundary.accel_def]
  change deriv Real.sin s * deriv (deriv Real.cos) s -
      deriv Real.cos s * deriv (deriv Real.sin) s = -1
  rw [hcos, hsin, hcos2, (Real.hasDerivAt_cos s).deriv]
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- The unit circle boundary is strictly convex (non-vacuity witness for
`Dynamics.PiecewiseC4BilliardBoundary.IsStrictlyConvex`). -/
theorem circleBilliardBoundary_isStrictlyConvex :
    circleBilliardBoundary.IsStrictlyConvex := by
  refine ⟨fun i s _ ↦ ?_, fun h _ ↦ ?_⟩
  · rw [circleBilliardBoundary_curvature]
    norm_num
  · simp [circleBilliardBoundary] at h

/-- Arc-length parameterized planar nephroid branch shifted by $t = s - 4/5$, smooth and
unit-speed on $(-1/10, 17/10)$, used to construct the embedded two-arc focusing Wojtkowski
boundary. -/
noncomputable def nephroidArc (s : ℝ) : ℝ × ℝ :=
  ((2 / 3 : ℝ) * (1 - (s - 4 / 5) ^ 2) * Real.sqrt (1 - (s - 4 / 5) ^ 2) - 18 / 125,
    (s - 4 / 5) - (2 / 3 : ℝ) * (s - 4 / 5) ^ 3)

/-- Definitional expansion of `Dynamics.nephroidArc`. -/
lemma nephroidArc_def (s : ℝ) :
    nephroidArc s =
      ((2 / 3 : ℝ) * (1 - (s - 4 / 5) ^ 2) * Real.sqrt (1 - (s - 4 / 5) ^ 2) - 18 / 125,
        (s - 4 / 5) - (2 / 3 : ℝ) * (s - 4 / 5) ^ 3) := rfl

private lemma nephroid_one_sub_sq_pos {s : ℝ}
    (hs : s ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10)) :
    0 < 1 - (s - 4 / 5) ^ 2 := by
  have h1 : -(9 / 10 : ℝ) < s - 4 / 5 := by linarith [hs.1]
  have h2 : s - 4 / 5 < 9 / 10 := by linarith [hs.2]
  nlinarith

private lemma hasDerivAt_nephroid_u (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - (t - 4 / 5) ^ 2) (-(2 * (s - 4 / 5))) s := by
  have ht : HasDerivAt (fun t : ℝ ↦ t - 4 / 5) 1 s := (hasDerivAt_id s).sub_const (4 / 5 : ℝ)
  have h : HasDerivAt (fun t : ℝ ↦ 1 - (t - 4 / 5) ^ 2)
      (0 - (2 : ℕ) * (s - 4 / 5) ^ (2 - 1) * 1) s :=
    (hasDerivAt_const s (1 : ℝ)).sub (ht.pow 2)
  refine h.congr_deriv ?_
  ring

private lemma hasDerivAt_nephroid_sqrt {s : ℝ} (hpos : 0 < 1 - (s - 4 / 5) ^ 2) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - (t - 4 / 5) ^ 2))
      (-(s - 4 / 5) / Real.sqrt (1 - (s - 4 / 5) ^ 2)) s := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - (t - 4 / 5) ^ 2))
      (1 / (2 * Real.sqrt (1 - (s - 4 / 5) ^ 2)) * -(2 * (s - 4 / 5))) s :=
    (Real.hasDerivAt_sqrt hpos.ne').comp s (hasDerivAt_nephroid_u s)
  refine h.congr_deriv ?_
  set r := Real.sqrt (1 - (s - 4 / 5) ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hr]

private lemma hasDerivAt_nephroid_fst {s : ℝ} (hpos : 0 < 1 - (s - 4 / 5) ^ 2) :
    HasDerivAt (fun t ↦ (nephroidArc t).1)
      (-2 * (s - 4 / 5) * Real.sqrt (1 - (s - 4 / 5) ^ 2)) s := by
  have h : HasDerivAt (fun t ↦ (nephroidArc t).1)
      (2 / 3 * -(2 * (s - 4 / 5)) * Real.sqrt (1 - (s - 4 / 5) ^ 2) +
        2 / 3 * (1 - (s - 4 / 5) ^ 2) *
          (-(s - 4 / 5) / Real.sqrt (1 - (s - 4 / 5) ^ 2))) s :=
    (((hasDerivAt_nephroid_u s).const_mul (2 / 3 : ℝ)).mul
      (hasDerivAt_nephroid_sqrt hpos)).sub_const (18 / 125 : ℝ)
  refine h.congr_deriv ?_
  set r := Real.sqrt (1 - (s - 4 / 5) ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : 1 - (s - 4 / 5) ^ 2 = r ^ 2 := (Real.sq_sqrt hpos.le).symm
  rw [hsq]
  field_simp [hr]
  ring

private lemma hasDerivAt_nephroid_snd (s : ℝ) :
    HasDerivAt (fun t ↦ (nephroidArc t).2) (1 - 2 * (s - 4 / 5) ^ 2) s := by
  have ht : HasDerivAt (fun t : ℝ ↦ t - 4 / 5) 1 s := (hasDerivAt_id s).sub_const (4 / 5 : ℝ)
  have h : HasDerivAt (fun t ↦ (nephroidArc t).2)
      (1 - 2 / 3 * ((3 : ℕ) * (s - 4 / 5) ^ (3 - 1) * 1)) s :=
    ht.sub ((ht.pow 3).const_mul (2 / 3 : ℝ))
  refine h.congr_deriv ?_; ring

private lemma hasDerivAt_nephroid_fst_deriv {s : ℝ} (hpos : 0 < 1 - (s - 4 / 5) ^ 2) :
    HasDerivAt (fun t : ℝ ↦ -2 * (t - 4 / 5) * Real.sqrt (1 - (t - 4 / 5) ^ 2))
      ((4 * (s - 4 / 5) ^ 2 - 2) / Real.sqrt (1 - (s - 4 / 5) ^ 2)) s := by
  have ht : HasDerivAt (fun t : ℝ ↦ t - 4 / 5) 1 s := (hasDerivAt_id s).sub_const (4 / 5 : ℝ)
  have h : HasDerivAt (fun t : ℝ ↦ -2 * (t - 4 / 5) * Real.sqrt (1 - (t - 4 / 5) ^ 2))
      (-2 * 1 * Real.sqrt (1 - (s - 4 / 5) ^ 2) +
        -2 * (s - 4 / 5) * (-(s - 4 / 5) / Real.sqrt (1 - (s - 4 / 5) ^ 2))) s :=
    (ht.const_mul (-2 : ℝ)).mul (hasDerivAt_nephroid_sqrt hpos)
  refine h.congr_deriv ?_
  set r := Real.sqrt (1 - (s - 4 / 5) ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : r ^ 2 = 1 - (s - 4 / 5) ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hr]
  nlinarith [hsq]

private lemma hasDerivAt_nephroid_snd_deriv (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - 2 * (t - 4 / 5) ^ 2) (-4 * (s - 4 / 5)) s := by
  have ht : HasDerivAt (fun t : ℝ ↦ t - 4 / 5) 1 s := (hasDerivAt_id s).sub_const (4 / 5 : ℝ)
  have h : HasDerivAt (fun t : ℝ ↦ 1 - 2 * (t - 4 / 5) ^ 2)
      (0 - 2 * ((2 : ℕ) * (s - 4 / 5) ^ (2 - 1) * 1)) s :=
    (hasDerivAt_const s (1 : ℝ)).sub ((ht.pow 2).const_mul (2 : ℝ))
  refine h.congr_deriv ?_; ring

private lemma contDiffOn_nephroidArc :
    ContDiffOn ℝ 4 nephroidArc (Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10)) := by
  set I := Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10)
  have ht : ContDiffOn ℝ 4 (fun s : ℝ ↦ s - 4 / 5) I := contDiffOn_id.sub contDiffOn_const
  have hu : ContDiffOn ℝ 4 (fun s : ℝ ↦ 1 - (s - 4 / 5) ^ 2) I := contDiffOn_const.sub (ht.pow 2)
  have hsq : ContDiffOn ℝ 4 (fun s : ℝ ↦ Real.sqrt (1 - (s - 4 / 5) ^ 2)) I :=
    hu.sqrt (fun s hs ↦ (nephroid_one_sub_sq_pos hs).ne')
  have hfst : ContDiffOn ℝ 4 (fun s : ℝ ↦
      (2 / 3 : ℝ) * (1 - (s - 4 / 5) ^ 2) * Real.sqrt (1 - (s - 4 / 5) ^ 2) - 18 / 125) I :=
    ((contDiffOn_const.mul hu).mul hsq).sub contDiffOn_const
  have hsnd : ContDiffOn ℝ 4 (fun s : ℝ ↦ (s - 4 / 5) - (2 / 3 : ℝ) * (s - 4 / 5) ^ 3) I :=
    ht.sub (contDiffOn_const.mul (ht.pow 3))
  exact hfst.prodMk hsnd

private lemma nephroidArc_endpoints :
    nephroidArc 0 = (0, -(172 / 375 : ℝ)) ∧ nephroidArc (8 / 5) = (0, (172 / 375 : ℝ)) := by
  constructor <;>
    (simp only [nephroidArc_def]
     rw [show (1 : ℝ) - _ ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
     ext <;> norm_num)

/-- Embedded two-arc nephroid focusing billiard boundary with arc length $8/5$, signed curvature
$\kappa_i(s) = -2 / \sqrt{1 - (s - 4/5)^2}$, radius of curvature
$\rho_i(s) = \sqrt{1 - (s - 4/5)^2} / 2$, and reflex interior vertex angles at both vertices
($T_i(\ell_i) \times T_{\mathrm{next}(i)}(0) = -336/625 < 0$), witnessing the joint
satisfiability of `Dynamics.PiecewiseC4BilliardBoundary.SatisfiesWojtkowskiCriteria`. -/
noncomputable def twoArcWojtkowskiBoundary : PiecewiseC4BilliardBoundary where
  numArcs := 2
  hnumArcs := by decide
  arcLength := fun _ ↦ 8 / 5
  harcLength_pos := fun _ ↦ by norm_num
  curve := fun i s ↦
    if i.1 = 0 then nephroidArc s else (-(nephroidArc s).1, -(nephroidArc s).2)
  hregular := fun i ↦ by
    refine ⟨1 / 10, by norm_num, ?_, ?_⟩
    · fin_cases i
      · simpa using contDiffOn_nephroidArc
      · simpa using (contDiffOn_nephroidArc.fst.neg).prodMk (contDiffOn_nephroidArc.snd.neg)
    · intro s hs
      have hpos := nephroid_one_sub_sq_pos hs
      have hsqeq : Real.sqrt (1 - (s - 4 / 5) ^ 2) ^ 2 = 1 - (s - 4 / 5) ^ 2 :=
        Real.sq_sqrt hpos.le
      fin_cases i
      · simp only [↓reduceIte]
        rw [(hasDerivAt_nephroid_fst hpos).deriv, (hasDerivAt_nephroid_snd s).deriv]
        nlinarith [hsqeq]
      · simp only [one_ne_zero, ↓reduceIte]
        have hf1 : HasDerivAt (fun t ↦ -(nephroidArc t).1) _ s := (hasDerivAt_nephroid_fst hpos).neg
        have hf2 : HasDerivAt (fun t ↦ -(nephroidArc t).2) _ s := (hasDerivAt_nephroid_snd s).neg
        rw [hf1.deriv, hf2.deriv]
        nlinarith [hsqeq]
  hclosed := fun i ↦ by fin_cases i <;> simp [nephroidArc_endpoints.1, nephroidArc_endpoints.2]
  hperiodic_single := fun h ↦ by simp at h

private lemma twoArcWojtkowskiBoundary_tangent {i : Fin twoArcWojtkowskiBoundary.numArcs}
    {s : ℝ} (hs : s ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10)) :
    twoArcWojtkowskiBoundary.tangent i s =
      if i.1 = 0 then
        (-2 * (s - 4 / 5) * Real.sqrt (1 - (s - 4 / 5) ^ 2), 1 - 2 * (s - 4 / 5) ^ 2)
      else
        (2 * (s - 4 / 5) * Real.sqrt (1 - (s - 4 / 5) ^ 2), -(1 - 2 * (s - 4 / 5) ^ 2)) := by
  have hpos := nephroid_one_sub_sq_pos hs
  rw [PiecewiseC4BilliardBoundary.tangent_def]
  fin_cases i
  · simp only [↓reduceIte, twoArcWojtkowskiBoundary]
    rw [(hasDerivAt_nephroid_fst hpos).deriv, (hasDerivAt_nephroid_snd s).deriv]
  · simp only [one_ne_zero, ↓reduceIte, twoArcWojtkowskiBoundary]
    have hf1 : HasDerivAt (fun t ↦ -(nephroidArc t).1) _ s := (hasDerivAt_nephroid_fst hpos).neg
    have hf2 : HasDerivAt (fun t ↦ -(nephroidArc t).2) _ s := (hasDerivAt_nephroid_snd s).neg
    rw [hf1.deriv, hf2.deriv]
    ext <;> ring

private lemma twoArcWojtkowskiBoundary_curvature (i : Fin twoArcWojtkowskiBoundary.numArcs)
    {s : ℝ} (hs : s ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10)) :
    twoArcWojtkowskiBoundary.curvature i s = -(2 / Real.sqrt (1 - (s - 4 / 5) ^ 2)) := by
  have hpos := nephroid_one_sub_sq_pos hs
  have hnhds : Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10) ∈ nhds s := isOpen_Ioo.mem_nhds hs
  have hsqeq : Real.sqrt (1 - (s - 4 / 5) ^ 2) ^ 2 = 1 - (s - 4 / 5) ^ 2 := Real.sq_sqrt hpos.le
  rw [PiecewiseC4BilliardBoundary.curvature_def, PiecewiseC4BilliardBoundary.tangent_def,
    PiecewiseC4BilliardBoundary.accel_def]
  fin_cases i
  · simp only [↓reduceIte, twoArcWojtkowskiBoundary]
    have hd1 : deriv (fun t ↦ (nephroidArc t).1) =ᶠ[nhds s]
        fun t ↦ -2 * (t - 4 / 5) * Real.sqrt (1 - (t - 4 / 5) ^ 2) :=
      Filter.eventuallyEq_of_mem hnhds fun t ht ↦
        (hasDerivAt_nephroid_fst (nephroid_one_sub_sq_pos ht)).deriv
    have hd2 : deriv (fun t ↦ (nephroidArc t).2) = fun t ↦ 1 - 2 * (t - 4 / 5) ^ 2 :=
      funext fun t ↦ (hasDerivAt_nephroid_snd t).deriv
    rw [(hasDerivAt_nephroid_fst hpos).deriv, (hasDerivAt_nephroid_snd s).deriv, hd1.deriv_eq,
      (hasDerivAt_nephroid_fst_deriv hpos).deriv, hd2, (hasDerivAt_nephroid_snd_deriv s).deriv]
    set r := Real.sqrt (1 - (s - 4 / 5) ^ 2)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hr]; nlinarith [hsqeq]
  · simp only [one_ne_zero, ↓reduceIte, twoArcWojtkowskiBoundary]
    have hd1 : deriv (fun t ↦ -(nephroidArc t).1) =ᶠ[nhds s]
        fun t ↦ -(-2 * (t - 4 / 5) * Real.sqrt (1 - (t - 4 / 5) ^ 2)) :=
      Filter.eventuallyEq_of_mem hnhds fun t ht ↦
        ((hasDerivAt_nephroid_fst (nephroid_one_sub_sq_pos ht)).neg :
          HasDerivAt (fun u ↦ -(nephroidArc u).1) _ t).deriv
    have hd2 : deriv (fun t ↦ -(nephroidArc t).2) = fun t ↦ -(1 - 2 * (t - 4 / 5) ^ 2) :=
      funext fun t ↦ ((hasDerivAt_nephroid_snd t).neg :
        HasDerivAt (fun u ↦ -(nephroidArc u).2) _ t).deriv
    have hf1 : HasDerivAt (fun t ↦ -(nephroidArc t).1) _ s := (hasDerivAt_nephroid_fst hpos).neg
    have hf2 : HasDerivAt (fun t ↦ -(nephroidArc t).2) _ s := (hasDerivAt_nephroid_snd s).neg
    have ha1 : HasDerivAt (fun t ↦ -(-2 * (t - 4 / 5) * Real.sqrt (1 - (t - 4 / 5) ^ 2))) _ s :=
      (hasDerivAt_nephroid_fst_deriv hpos).neg
    have ha2 : HasDerivAt (fun t ↦ -(1 - 2 * (t - 4 / 5) ^ 2)) _ s :=
      (hasDerivAt_nephroid_snd_deriv s).neg
    rw [hf1.deriv, hf2.deriv, hd1.deriv_eq, ha1.deriv, hd2, ha2.deriv]
    set r := Real.sqrt (1 - (s - 4 / 5) ^ 2)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hr]; nlinarith [hsqeq]

private lemma twoArcWojtkowskiBoundary_radiusOfCurvature
    (i : Fin twoArcWojtkowskiBoundary.numArcs) {s : ℝ}
    (hs : s ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10)) :
    twoArcWojtkowskiBoundary.radiusOfCurvature i s =
      Real.sqrt (1 - (s - 4 / 5) ^ 2) / 2 := by
  rw [PiecewiseC4BilliardBoundary.radiusOfCurvature_def, twoArcWojtkowskiBoundary_curvature i hs]
  have hr : 0 < Real.sqrt (1 - (s - 4 / 5) ^ 2) := Real.sqrt_pos.mpr (nephroid_one_sub_sq_pos hs)
  field_simp [hr.ne']

/-- Every arc of `Dynamics.twoArcWojtkowskiBoundary` is strictly focusing (non-vacuity of the
focusing-arc hypotheses in `SatisfiesWojtkowskiCriteria`). -/
theorem twoArcWojtkowskiBoundary_isFocusingArc (i : Fin twoArcWojtkowskiBoundary.numArcs) :
    twoArcWojtkowskiBoundary.IsFocusingArc i := by
  intro s hs
  have hle : s ≤ 8 / 5 := hs.2
  have hsIoo : s ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10) := ⟨by linarith [hs.1], by linarith⟩
  rw [twoArcWojtkowskiBoundary_curvature i hsIoo]
  have hdiv : 0 < 2 / Real.sqrt (1 - (s - 4 / 5) ^ 2) :=
    div_pos two_pos (Real.sqrt_pos.mpr (nephroid_one_sub_sq_pos hsIoo))
  linarith

private lemma twoArcWojtkowskiBoundary_vertexTurnCross
    (i : Fin twoArcWojtkowskiBoundary.numArcs) :
    twoArcWojtkowskiBoundary.vertexTurnCross i = -(336 / 625 : ℝ) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10) := by constructor <;> norm_num
  have h85 : (8 / 5 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10) := by constructor <;> norm_num
  have hsq : Real.sqrt (1 - (0 - 4 / 5 : ℝ) ^ 2) = 3 / 5 ∧
      Real.sqrt (1 - (8 / 5 - 4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    constructor <;>
      rw [show (1 : ℝ) - _ ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [PiecewiseC4BilliardBoundary.vertexTurnCross_def]
  have hi0 : twoArcWojtkowskiBoundary.arcLength i = 8 / 5 := rfl
  rw [hi0, twoArcWojtkowskiBoundary_tangent h85, twoArcWojtkowskiBoundary_tangent h0]
  fin_cases i
  · simp only [PiecewiseC4BilliardBoundary.nextArc_val, twoArcWojtkowskiBoundary,
      Nat.zero_add, Nat.mod_succ, ↓reduceIte, one_ne_zero, hsq.1, hsq.2]; norm_num
  · simp only [PiecewiseC4BilliardBoundary.nextArc_val, twoArcWojtkowskiBoundary,
      Nat.reduceAdd, Nat.mod_self, ↓reduceIte, one_ne_zero, hsq.1, hsq.2]; norm_num

private lemma strictMono_div_sqrt_one_sub_sq {t₁ t₂ : ℝ} (h1 : 0 < 1 - t₁ ^ 2)
    (h2 : 0 < 1 - t₂ ^ 2) (hlt : t₁ < t₂) :
    t₁ / Real.sqrt (1 - t₁ ^ 2) < t₂ / Real.sqrt (1 - t₂ ^ 2) := by
  have ha1 : 0 < Real.sqrt (1 - t₁ ^ 2) := Real.sqrt_pos.mpr h1
  have ha2 : 0 < Real.sqrt (1 - t₂ ^ 2) := Real.sqrt_pos.mpr h2
  have hs1 : Real.sqrt (1 - t₁ ^ 2) ^ 2 = 1 - t₁ ^ 2 := Real.sq_sqrt h1.le
  have hs2 : Real.sqrt (1 - t₂ ^ 2) ^ 2 = 1 - t₂ ^ 2 := Real.sq_sqrt h2.le
  rw [div_lt_div_iff₀ ha1 ha2]
  by_cases ht1 : 0 < t₁
  · nlinarith [mul_pos ht1 ha2, mul_pos (lt_trans ht1 hlt) ha1]
  · by_cases ht2 : t₂ < 0
    · nlinarith [mul_neg_of_neg_of_pos (lt_trans hlt ht2) ha2, mul_neg_of_neg_of_pos ht2 ha1]
    · push Not at ht1 ht2
      rcases lt_or_eq_of_le ht1 with hlt1 | rfl
      · nlinarith [mul_neg_of_neg_of_pos hlt1 ha2, mul_nonneg ht2 ha1.le]
      · nlinarith [mul_pos hlt ha1]

/-- The two-arc nephroid focusing witness `Dynamics.twoArcWojtkowskiBoundary` satisfies
Wojtkowski's hyperbolicity criteria. -/
theorem twoArcWojtkowskiBoundary_satisfiesWojtkowskiCriteria :
    twoArcWojtkowskiBoundary.SatisfiesWojtkowskiCriteria := by
  refine ⟨fun _ i _ _ ↦ ?_, fun i _ ↦ ?_⟩
  · rw [PiecewiseC4BilliardBoundary.pi_lt_vertexInteriorAngle_iff,
      twoArcWojtkowskiBoundary_vertexTurnCross]; norm_num
  · have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) (8 / 5),
        deriv (twoArcWojtkowskiBoundary.radiusOfCurvature i) s =
          -((s - 4 / 5) / Real.sqrt (1 - (s - 4 / 5) ^ 2)) / 2 := by
      intro s hs
      have hsIoo : s ∈ Set.Ioo (-(1 / 10 : ℝ)) (8 / 5 + 1 / 10) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have heq : twoArcWojtkowskiBoundary.radiusOfCurvature i =ᶠ[nhds s]
          fun t ↦ Real.sqrt (1 - (t - 4 / 5) ^ 2) / 2 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hsIoo) fun t ht ↦
          twoArcWojtkowskiBoundary_radiusOfCurvature i ht
      rw [heq.deriv_eq, ((hasDerivAt_nephroid_sqrt (nephroid_one_sub_sq_pos hsIoo)).div_const
        (2 : ℝ)).deriv]; ring
    intro s₁ hs₁ s₂ hs₂ hlt
    have hle1 : s₁ ≤ 8 / 5 := hs₁.2
    have hle2 : s₂ ≤ 8 / 5 := hs₂.2
    rw [hderiv s₁ ⟨hs₁.1, hle1⟩, hderiv s₂ ⟨hs₂.1, hle2⟩]
    have hmono := strictMono_div_sqrt_one_sub_sq
      (nephroid_one_sub_sq_pos ⟨by linarith [hs₁.1], by linarith⟩)
      (nephroid_one_sub_sq_pos ⟨by linarith [hs₂.1], by linarith⟩)
      (by linarith : s₁ - 4 / 5 < s₂ - 4 / 5)
    linarith

end PiecewiseC4Boundary

end Dynamics
