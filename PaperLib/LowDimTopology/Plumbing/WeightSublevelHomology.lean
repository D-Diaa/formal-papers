/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.DiagonalDominance
public import TauCeti.LowDimTopology.Plumbing.E8
public import TauCeti.LowDimTopology.Plumbing.Filtration.Homology
public import TauCeti.LowDimTopology.Plumbing.Maslov.Basic
import PaperLib.LowDimTopology.Plumbing.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LowDimTopology.Plumbing.Tower
import TauCeti.LowDimTopology.Plumbing.Weight.MinusTwo
import TauCeti.LowDimTopology.Plumbing.Weight.Sublevel

/-!
# Weight-Sublevel Filtration and Lattice Homology Colimit Bridge

This module bridges characteristic-weight sublevel filtrations on plumbing lattice chain complexes,
their finite-rank sublevel invariants, Némethi's graded-root `U`-filtration shift relations, and
the filtered-colimit presentation of lattice homology over `𝔽₂[U]`. All results are proved under
standard Lean axioms.

## Main Definitions

* `PaperLib.LowDimTopology.Plumbing.WeightIntervalGap` and
  `PaperLib.LowDimTopology.Plumbing.WeightIntervalDegreeGap`: weight-interval gap
  predicates characterizing the absence of new cubes in `(N, M]`.
* `PaperLib.LowDimTopology.Plumbing.sublevelCubeFinset`,
  `PaperLib.LowDimTopology.Plumbing.sublevelCubeCard`, and
  `PaperLib.LowDimTopology.Plumbing.sublevelEulerChar`: finite cube counts and
  alternating cubical Euler characteristic of the weight-`≤ N` sublevel complex.
* `PaperLib.LowDimTopology.Plumbing.uSublevelEndo`,
  `PaperLib.LowDimTopology.Plumbing.uSublevelHomologyEndo`, and
  `PaperLib.LowDimTopology.Plumbing.weightNormalizedVertex`: the `U`-action
  endomorphisms and weight-normalized `0`-chains encoding graded-root shift relations.
* `PaperLib.LowDimTopology.Plumbing.latticeChainComplexColimitIso` and
  `PaperLib.LowDimTopology.Plumbing.latticeHomologyColimitIso`: canonical colimit
  isomorphisms for the weight-sublevel diagrams.

## Main Results

* `PaperLib.LowDimTopology.Plumbing.weightSublevel_monotone_inclusion`: monotonicity,
  injectivity, and chain-map compatibility of characteristic-weight sublevel inclusions.
* `PaperLib.LowDimTopology.Plumbing.latticeDifferential_preserves_weightSublevel`:
  preservation of weight sublevels by the lattice differential, restriction to sublevel degrees,
  square-zero, and commutativity with inclusions.
* `PaperLib.LowDimTopology.Plumbing.characteristicWeightDegreePart_eq_iff`,
  `PaperLib.LowDimTopology.Plumbing.isIso_latticeWeightSublevelInclusion_of_gap`,
  and `PaperLib.LowDimTopology.Plumbing.isIso_latticeWeightSublevelHomologyFunctor_map_of_gap`:
  exact stabilization and isomorphism criteria on weight intervals without new cubes.
* `PaperLib.LowDimTopology.Plumbing.minimalWeightLevel_eulerChar_simp`: evaluation
  of `sublevelEulerChar` at the minimal weight level when no adjacent minimal-weight lattice
  points exist, specializing to `1` for a unique minimizer.
* `PaperLib.LowDimTopology.Plumbing.weightNormalizedVertex_succ` and
  `PaperLib.LowDimTopology.Plumbing.weightNormalizedVertex_edge_sub_mem_range`:
  adjacent-level `U`-shift and graded-root edge boundary relations, with Maslov homogeneity and
  augmentation invariance.
* `PaperLib.LowDimTopology.Plumbing.latticeHomology_colimitIso_exhaustion`: colimit
  compatibility and elementwise lifting/identification exhaustion for degreewise lattice homology,
  paired with sharp non-stabilization and concrete witnesses on `A₂` and `E₈`.

## References

* A. Némethi, *Lattice Cohomology of Normal Surface Singularities*, Publ. RIMS **44** (2008),
  no. 2, 507–543, doi:10.2977/prims/1210167336.
* A. Némethi, *On the Ozsváth–Szabó invariant of negative definite plumbed 3-manifolds*,
  Geom. Topol. **9** (2005), 991–1042, doi:10.2140/gt.2005.9.991.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
* W. D. Neumann, *A calculus for plumbing applied to the topology of complex surface
  singularities and degenerating complex curves*, Trans. Amer. Math. Soc. **268** (1981),
  no. 2, 299–344, doi:10.1090/s0002-9947-1981-0632532-8.
-/

public section

namespace PaperLib.LowDimTopology.Plumbing

open CategoryTheory CategoryTheory.Limits TauCeti

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-! ### Section 1: Characteristic-Weight Sublevel Filtration, Monotonicity, and Vanishing -/

/-- Monotonicity, injectivity, and chain-map compatibility of characteristic-weight sublevel
inclusions. -/
theorem weightSublevel_monotone_inclusion (P : PlumbingGraph V) (k : P.characteristicVectors)
    {N M : ℤ} (hNM : N ≤ M) (q : ℕ) :
    PlumbingChain.supportedCharacteristicWeightSublevel P k N ≤
      PlumbingChain.supportedCharacteristicWeightSublevel P k M ∧
    PlumbingChain.characteristicWeightDegreePart P k N q ≤
      PlumbingChain.characteristicWeightDegreePart P k M q ∧
    Function.Injective (Submodule.inclusion
      (PlumbingChain.characteristicWeightDegreePart_mono P k hNM q)) ∧
    (P.latticeWeightSublevelInclusion k hNM).f q =
      eqToHom (P.latticeWeightSublevelComplex_X k N q) ≫
        ModuleCat.ofHom (Submodule.inclusion
          (PlumbingChain.characteristicWeightDegreePart_mono P k hNM q)) ≫
        eqToHom (P.latticeWeightSublevelComplex_X k M q).symm :=
  ⟨PlumbingChain.supportedCharacteristicWeightSublevel_mono P k hNM,
    PlumbingChain.characteristicWeightDegreePart_mono P k hNM q,
    Submodule.inclusion_injective _,
    P.latticeWeightSublevelInclusion_f k hNM q⟩

/-- Functorial composition of submodule inclusions and chain-complex inclusions across nested
characteristic-weight levels. -/
theorem weightSublevel_inclusion_comp_eq (P : PlumbingGraph V) (k : P.characteristicVectors)
    {N M L : ℤ} (hNM : N ≤ M) (hML : M ≤ L) (q : ℕ) :
    (Submodule.inclusion (PlumbingChain.characteristicWeightDegreePart_mono P k hML q)).comp
        (Submodule.inclusion (PlumbingChain.characteristicWeightDegreePart_mono P k hNM q)) =
      Submodule.inclusion
        (PlumbingChain.characteristicWeightDegreePart_mono P k (hNM.trans hML) q) ∧
    P.latticeWeightSublevelInclusion k hNM ≫ P.latticeWeightSublevelInclusion k hML =
      P.latticeWeightSublevelInclusion k (hNM.trans hML) :=
  ⟨by ext c; rfl, P.latticeWeightSublevelInclusion_comp k hNM hML⟩

/-- Every degree component of a characteristic-weight sublevel chain inclusion is a monomorphism. -/
theorem mono_latticeWeightSublevelInclusion_f (P : PlumbingGraph V) (k : P.characteristicVectors)
    {N M : ℤ} (hNM : N ≤ M) (q : ℕ) :
    Mono ((P.latticeWeightSublevelInclusion k hNM).f q) := by
  refine (ModuleCat.mono_iff_injective _).mpr fun a b hab => ?_
  have h1 := congrArg (fun u => ((eqToHom (P.latticeWeightSublevelComplex_X k M q) u :
    PlumbingChain.characteristicWeightDegreePart P k M q) : PlumbingChain V)) hab
  rw [P.latticeWeightSublevelInclusion_apply k hNM q a,
    P.latticeWeightSublevelInclusion_apply k hNM q b] at h1
  exact (ModuleCat.mono_iff_injective (eqToHom (P.latticeWeightSublevelComplex_X k N q))).mp
    inferInstance (Subtype.ext h1)

/-- The weighted lattice differential preserves characteristic-weight sublevels, restricts to
`latticeDifferentialWeightDegree`, squares to zero, and commutes with sublevel inclusions. -/
theorem latticeDifferential_preserves_weightSublevel (P : PlumbingGraph V)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ) :
    (∀ c ∈ PlumbingChain.supportedCharacteristicWeightSublevel P k N,
      P.latticeDifferential k c ∈ PlumbingChain.supportedCharacteristicWeightSublevel P k N) ∧
    (∀ c : PlumbingChain.characteristicWeightDegreePart P k N (q + 1),
      (P.latticeDifferentialWeightDegree k N q c : PlumbingChain V) =
        P.latticeDifferential k c) ∧
    (P.latticeDifferentialWeightDegree k N q).comp
      (P.latticeDifferentialWeightDegree k N (q + 1)) = 0 ∧
    (∀ {M : ℤ} (hNM : N ≤ M),
      (P.latticeDifferentialWeightDegree k M q).comp
        (Submodule.inclusion
          (PlumbingChain.characteristicWeightDegreePart_mono P k hNM (q + 1))) =
      (Submodule.inclusion
        (PlumbingChain.characteristicWeightDegreePart_mono P k hNM q)).comp
        (P.latticeDifferentialWeightDegree k N q)) :=
  ⟨fun _ hc => P.latticeDifferential_mem_supportedCharacteristicWeightSublevel k hc,
    fun c => P.latticeDifferentialWeightDegree_apply k N q c,
    P.latticeDifferentialWeightDegree_comp k N q,
    fun hNM => P.latticeDifferentialWeightDegree_comp_inclusion k hNM q⟩

/-- Every plumbing cube has characteristic weight at least the weight of its base lattice point. -/
theorem characteristicWeight_base_le_cube (P : PlumbingGraph V) (k : P.characteristicVectors)
    (C : PlumbingCube V) :
    P.characteristicWeight k C.base ≤ C.characteristicWeight P k := by
  have hbase := P.characteristicWeight_le_characteristicCubeWeight_base k C.base C.directions
  rwa [← PlumbingCube.characteristicWeight_mk] at hbase

/-- On a negative-definite plumbing, every cube has weight at least the minimal weight. -/
theorem sInfCharacteristicWeight_le_cube (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (C : PlumbingCube V) :
    P.sInfCharacteristicWeight k ≤ C.characteristicWeight P k :=
  (P.sInfCharacteristicWeight_le h k C.base).trans (characteristicWeight_base_le_cube P k C)

/-- Strictly below the minimal characteristic weight, the cube sublevel set is empty. -/
theorem characteristicCubeWeightSublevel_eq_empty_of_lt_sInf (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {N : ℤ}
    (hN : N < P.sInfCharacteristicWeight k) :
    P.characteristicCubeWeightSublevel k N = ∅ := by
  ext C
  simp only [P.mem_characteristicCubeWeightSublevel, Set.mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le hN (sInfCharacteristicWeight_le_cube P h k C)

/-- Strictly below the minimal characteristic weight, the supported chain submodule vanishes. -/
theorem supportedCharacteristicWeightSublevel_eq_bot_of_lt_sInf (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {N : ℤ}
    (hN : N < P.sInfCharacteristicWeight k) :
    PlumbingChain.supportedCharacteristicWeightSublevel P k N = ⊥ := by
  rw [PlumbingChain.supportedCharacteristicWeightSublevel_def,
    characteristicCubeWeightSublevel_eq_empty_of_lt_sInf P h k hN, Finsupp.supported_empty]

/-- Strictly below the minimal characteristic weight, every filtered degree chain group vanishes. -/
theorem characteristicWeightDegreePart_eq_bot_of_lt_sInf (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {N : ℤ}
    (hN : N < P.sInfCharacteristicWeight k) (q : ℕ) :
    PlumbingChain.characteristicWeightDegreePart P k N q = ⊥ := by
  rw [PlumbingChain.characteristicWeightDegreePart_def,
    supportedCharacteristicWeightSublevel_eq_bot_of_lt_sInf P h k hN, inf_bot_eq]

private theorem isZero_sublevelComplex_X_of_eq_bot (P : PlumbingGraph V)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ)
    (hbot : PlumbingChain.characteristicWeightDegreePart P k N q = ⊥) :
    Limits.IsZero ((P.latticeWeightSublevelComplex k N).X q) := by
  rw [P.latticeWeightSublevelComplex_X k N q, Limits.IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((Submodule.mem_bot PlumbingCoefficient).mp (hbot ▸ x.2))

/-- Strictly below the minimal characteristic weight, every chain object of the weight-sublevel
complex is zero. -/
theorem isZero_latticeWeightSublevelComplex_X_of_lt_sInf (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {N : ℤ}
    (hN : N < P.sInfCharacteristicWeight k) (q : ℕ) :
    Limits.IsZero ((P.latticeWeightSublevelComplex k N).X q) :=
  isZero_sublevelComplex_X_of_eq_bot P k N q
    (characteristicWeightDegreePart_eq_bot_of_lt_sInf P h k hN q)

/-- Strictly below the minimal characteristic weight, every sublevel homology module vanishes. -/
theorem isZero_latticeWeightSublevelHomology_of_lt_sInf (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {N : ℤ}
    (hN : N < P.sInfCharacteristicWeight k) (q : ℕ) :
    Limits.IsZero ((P.latticeWeightSublevelComplex k N).homology q) := by
  change Limits.IsZero ((P.latticeWeightSublevelComplex k N).sc q).homology
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_latticeWeightSublevelComplex_X_of_lt_sInf P h k hN q)

/-- At the minimal characteristic weight on a negative-definite plumbing, the cube sublevel set is
nonempty. -/
theorem nonempty_characteristicCubeWeightSublevel_sInf (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) :
    (P.characteristicCubeWeightSublevel k (P.sInfCharacteristicWeight k)).Nonempty := by
  obtain ⟨x, hx_min⟩ := P.exists_forall_characteristicWeight_le h k
  have hx : P.characteristicWeight k x = P.sInfCharacteristicWeight k :=
    le_antisymm (P.le_sInfCharacteristicWeight k hx_min) (P.sInfCharacteristicWeight_le h k x)
  refine ⟨⟨x, ∅⟩, (P.mem_characteristicCubeWeightSublevel k _ _).mpr ?_⟩
  rw [PlumbingCube.characteristicWeight_mk, P.characteristicCubeWeight_empty, hx]

/-- Above the vertex cardinality, every filtered cubical-degree chain group vanishes. -/
theorem characteristicWeightDegreePart_eq_bot_of_card_lt (P : PlumbingGraph V)
    (k : P.characteristicVectors) (N : ℤ) {q : ℕ} (hq : Fintype.card V < q) :
    PlumbingChain.characteristicWeightDegreePart P k N q = ⊥ := by
  rw [PlumbingChain.characteristicWeightDegreePart_def,
    (PlumbingChain.degreePart_eq_bot_iff_card_lt V q).mpr hq, bot_inf_eq]

/-- Above the vertex cardinality, every chain object of the weight-sublevel complex is zero. -/
theorem isZero_latticeWeightSublevelComplex_X_of_card_lt (P : PlumbingGraph V)
    (k : P.characteristicVectors) (N : ℤ) {q : ℕ} (hq : Fintype.card V < q) :
    Limits.IsZero ((P.latticeWeightSublevelComplex k N).X q) :=
  isZero_sublevelComplex_X_of_eq_bot P k N q
    (characteristicWeightDegreePart_eq_bot_of_card_lt P k N hq)

/-- Above the vertex cardinality, every sublevel homology module vanishes. -/
theorem isZero_latticeWeightSublevelHomology_of_card_lt (P : PlumbingGraph V)
    (k : P.characteristicVectors) (N : ℤ) {q : ℕ} (hq : Fintype.card V < q) :
    Limits.IsZero ((P.latticeWeightSublevelComplex k N).homology q) := by
  change Limits.IsZero ((P.latticeWeightSublevelComplex k N).sc q).homology
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_latticeWeightSublevelComplex_X_of_card_lt P k N hq)

/-! ### Section 2: Weight-Interval Gaps, Stabilization, and Sublevel Euler Characteristic -/

/-- No plumbing cube has characteristic weight strictly between `N` and `M`. -/
def WeightIntervalGap (P : PlumbingGraph V) (k : P.characteristicVectors) (N M : ℤ) : Prop :=
  ∀ C : PlumbingCube V, C.characteristicWeight P k ≤ M → C.characteristicWeight P k ≤ N

/-- Unfolding characterization of `WeightIntervalGap`. -/
theorem weightIntervalGap_iff (P : PlumbingGraph V) (k : P.characteristicVectors) (N M : ℤ) :
    WeightIntervalGap P k N M ↔
      ∀ C : PlumbingCube V, C.characteristicWeight P k ≤ M → C.characteristicWeight P k ≤ N :=
  Iff.rfl

/-- No `q`-dimensional plumbing cube has characteristic weight strictly between `N` and `M`. -/
def WeightIntervalDegreeGap (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N M : ℤ) (q : ℕ) : Prop :=
  ∀ C : PlumbingCube V, C.dimension = q → C.characteristicWeight P k ≤ M →
    C.characteristicWeight P k ≤ N

/-- Unfolding characterization of `WeightIntervalDegreeGap`. -/
theorem weightIntervalDegreeGap_iff (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N M : ℤ) (q : ℕ) :
    WeightIntervalDegreeGap P k N M q ↔
      ∀ C : PlumbingCube V, C.dimension = q → C.characteristicWeight P k ≤ M →
        C.characteristicWeight P k ≤ N :=
  Iff.rfl

/-- A total weight-interval gap is equivalent to a degreewise gap in every cubical degree. -/
theorem weightIntervalGap_iff_forall_degree (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N M : ℤ) :
    WeightIntervalGap P k N M ↔ ∀ q : ℕ, WeightIntervalDegreeGap P k N M q :=
  ⟨fun hgap _ C _ hC => hgap C hC, fun hgap C hC => hgap C.dimension C rfl hC⟩

/-- Every degenerate interval `[N, N]` satisfies `WeightIntervalGap`. -/
@[simp]
theorem weightIntervalGap_refl (P : PlumbingGraph V) (k : P.characteristicVectors) (N : ℤ) :
    WeightIntervalGap P k N N :=
  fun _ hC => hC

/-- Any interval lying strictly below the minimal characteristic weight on a negative-definite
plumbing satisfies `WeightIntervalGap`. -/
theorem weightIntervalGap_of_lt_sInf (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N M : ℤ} (hM : M < P.sInfCharacteristicWeight k) :
    WeightIntervalGap P k N M := fun C hC => by
  have hmin := sInfCharacteristicWeight_le_cube P h k C
  omega

/-- Equality of characteristic cube-weight sublevel sets for `N ≤ M` is equivalent to
`WeightIntervalGap`. -/
theorem characteristicCubeWeightSublevel_eq_iff (P : PlumbingGraph V)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) :
    P.characteristicCubeWeightSublevel k N = P.characteristicCubeWeightSublevel k M ↔
      WeightIntervalGap P k N M := by
  refine ⟨fun heq C hC => ?_, fun hgap =>
    Set.Subset.antisymm (P.characteristicCubeWeightSublevel_mono k hNM) fun C hC =>
      (P.mem_characteristicCubeWeightSublevel k N C).mpr
        (hgap C ((P.mem_characteristicCubeWeightSublevel k M C).mp hC))⟩
  have hmem : C ∈ P.characteristicCubeWeightSublevel k N := by
    rw [heq]; exact (P.mem_characteristicCubeWeightSublevel k M C).mpr hC
  exact (P.mem_characteristicCubeWeightSublevel k N C).mp hmem

/-- Exact stabilization criterion for filtered cubical-degree chain groups: for `N ≤ M`, the
degree-`q` chain groups coincide if and only if no `q`-cube has weight in `(N, M]`. -/
theorem characteristicWeightDegreePart_eq_iff (P : PlumbingGraph V)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) (q : ℕ) :
    PlumbingChain.characteristicWeightDegreePart P k N q =
      PlumbingChain.characteristicWeightDegreePart P k M q ↔
      WeightIntervalDegreeGap P k N M q := by
  constructor
  · intro heq C hdim hweight
    have hmem : Finsupp.single C (1 : PlumbingCoefficient) ∈
        PlumbingChain.characteristicWeightDegreePart P k N q := by
      rw [heq]
      exact PlumbingChain.single_mem_characteristicWeightDegreePart P k M q C 1 hdim hweight
    have hsupp : C ∈ (Finsupp.single C (1 : PlumbingCoefficient)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero
    exact ((PlumbingChain.mem_characteristicWeightDegreePart P k N q _).mp hmem C hsupp).2
  · intro hgap
    refine le_antisymm (PlumbingChain.characteristicWeightDegreePart_mono P k hNM q) fun c hc => ?_
    rw [PlumbingChain.mem_characteristicWeightDegreePart] at hc ⊢
    exact fun C hC => ⟨(hc C hC).1, hgap C (hc C hC).1 (hc C hC).2⟩

/-- Exact stabilization criterion for the total chain-level weight sublevel submodules. -/
theorem supportedCharacteristicWeightSublevel_eq_iff (P : PlumbingGraph V)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) :
    PlumbingChain.supportedCharacteristicWeightSublevel P k N =
      PlumbingChain.supportedCharacteristicWeightSublevel P k M ↔
      WeightIntervalGap P k N M := by
  constructor
  · intro heq C hweight
    have hmem : Finsupp.single C (1 : PlumbingCoefficient) ∈
        PlumbingChain.supportedCharacteristicWeightSublevel P k N := by
      rw [heq]
      exact PlumbingChain.single_mem_supportedCharacteristicWeightSublevel P k M C 1 hweight
    have hsupp : C ∈ (Finsupp.single C (1 : PlumbingCoefficient)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero
    exact (PlumbingChain.mem_supportedCharacteristicWeightSublevel P k N _).mp hmem C hsupp
  · intro hgap
    refine le_antisymm (PlumbingChain.supportedCharacteristicWeightSublevel_mono P k hNM)
      fun c hc => ?_
    rw [PlumbingChain.mem_supportedCharacteristicWeightSublevel] at hc ⊢
    exact fun C hC => hgap C (hc C hC)

/-- A weight-interval gap implies that the sublevel chain-complex inclusion is an isomorphism. -/
theorem isIso_latticeWeightSublevelInclusion_of_gap (P : PlumbingGraph V)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M)
    (hgap : WeightIntervalGap P k N M) :
    IsIso (P.latticeWeightSublevelInclusion k hNM) := by
  have hle : ∀ q, PlumbingChain.characteristicWeightDegreePart P k M q ≤
      PlumbingChain.characteristicWeightDegreePart P k N q := fun q =>
    ((characteristicWeightDegreePart_eq_iff P k hNM q).mpr
      ((weightIntervalGap_iff_forall_degree P k N M).mp hgap q)).ge
  let invMap : P.latticeWeightSublevelComplex k M ⟶ P.latticeWeightSublevelComplex k N :=
    ChainComplex.ofHom
      (fun q => eqToHom (P.latticeWeightSublevelComplex_X k M q) ≫
        ModuleCat.ofHom (Submodule.inclusion (hle q)) ≫
        eqToHom (P.latticeWeightSublevelComplex_X k N q).symm)
      (fun q => by
        rw [P.latticeWeightSublevelComplex_d k M q, P.latticeWeightSublevelComplex_d k N q]
        simp only [Category.assoc]
        apply (cancel_epi (eqToHom (P.latticeWeightSublevelComplex_X k M (q + 1)))).2
        simp only [← Category.assoc]
        apply (cancel_mono (eqToHom (P.latticeWeightSublevelComplex_X k N q).symm)).2
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
        apply congrArg ModuleCat.ofHom
        ext c
        simp only [LinearMap.comp_apply, Submodule.coe_inclusion,
          P.latticeDifferentialWeightDegree_apply])
  have hinvf : ∀ q, invMap.f q = eqToHom (P.latticeWeightSublevelComplex_X k M q) ≫
      ModuleCat.ofHom (Submodule.inclusion (hle q)) ≫
      eqToHom (P.latticeWeightSublevelComplex_X k N q).symm := fun _ => rfl
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply HomologicalComplex.hom_ext; intro q
    apply (cancel_mono (eqToHom (P.latticeWeightSublevelComplex_X k N q))).1
    apply ModuleCat.hom_ext; ext c
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      P.latticeWeightSublevelInclusion_f k hNM q, hinvf q]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
      Category.id_comp, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_inclusion]
  · apply HomologicalComplex.hom_ext; intro q
    apply (cancel_mono (eqToHom (P.latticeWeightSublevelComplex_X k M q))).1
    apply ModuleCat.hom_ext; ext c
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hinvf q,
      P.latticeWeightSublevelInclusion_f k hNM q]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
      Category.id_comp, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_inclusion]

/-- A weight-interval gap implies that every transition map in the weight-sublevel homology
diagram over `[N, M]` is an isomorphism. -/
theorem isIso_latticeWeightSublevelHomologyFunctor_map_of_gap (P : PlumbingGraph V)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M)
    (hgap : WeightIntervalGap P k N M) (q : ℕ) :
    IsIso ((P.latticeWeightSublevelHomologyFunctor k q).map (homOfLE hNM)) := by
  have : IsIso (P.latticeWeightSublevelInclusion k hNM) :=
    isIso_latticeWeightSublevelInclusion_of_gap P k hNM hgap
  have : IsIso (HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q) := by
    rw [← HomologicalComplex.homologyFunctor_map]
    exact Functor.map_isIso _ _
  have heq : (P.latticeWeightSublevelHomologyFunctor k q).map (homOfLE hNM) =
      eqToHom (P.latticeWeightSublevelHomologyFunctor_obj k q N) ≫
        HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q ≫
        eqToHom (P.latticeWeightSublevelHomologyFunctor_obj k q M).symm := by
    rw [← P.latticeWeightSublevelHomologyFunctor_map k q (homOfLE hNM)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp]
  rw [heq]
  infer_instance

/-- On a negative-definite plumbing, the set of `q`-dimensional cubes of characteristic weight at
most `N` is finite. -/
theorem finite_sublevelCubeSet (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ) :
    {C : PlumbingCube V | C.dimension = q ∧ C.characteristicWeight P k ≤ N}.Finite :=
  (P.finite_characteristicCubeWeightSublevel h k N).subset fun C hC =>
    (P.mem_characteristicCubeWeightSublevel k N C).mpr hC.2

/-- The finite set of `q`-dimensional plumbing cubes of characteristic weight at most `N`. -/
noncomputable def sublevelCubeFinset (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ) : Finset (PlumbingCube V) :=
  (finite_sublevelCubeSet P h k N q).toFinset

/-- Membership characterization of `sublevelCubeFinset`. -/
@[simp]
theorem mem_sublevelCubeFinset (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ) (C : PlumbingCube V) :
    C ∈ sublevelCubeFinset P h k N q ↔ C.dimension = q ∧ C.characteristicWeight P k ≤ N := by
  simp only [sublevelCubeFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Monotonicity of `sublevelCubeFinset` in the weight level. -/
theorem sublevelCubeFinset_mono (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) (q : ℕ) :
    sublevelCubeFinset P h k N q ⊆ sublevelCubeFinset P h k M q := fun C hC => by
  rw [mem_sublevelCubeFinset] at hC ⊢
  exact ⟨hC.1, hC.2.trans hNM⟩

/-- The number of `q`-dimensional cubes of characteristic weight at most `N`. -/
noncomputable def sublevelCubeCard (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ) : ℕ :=
  (sublevelCubeFinset P h k N q).card

/-- Definitional formula for `sublevelCubeCard`. -/
theorem sublevelCubeCard_def (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ) :
    sublevelCubeCard P h k N q = (sublevelCubeFinset P h k N q).card := by
  unfold sublevelCubeCard
  rfl

/-- Strictly below the minimal characteristic weight, the sublevel cube count vanishes. -/
theorem sublevelCubeCard_eq_zero_of_lt_sInf (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N : ℤ} (hN : N < P.sInfCharacteristicWeight k) (q : ℕ) :
    sublevelCubeCard P h k N q = 0 := by
  rw [sublevelCubeCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hweight := ((mem_sublevelCubeFinset P h k N q C).mp hC).2
  have hmin := sInfCharacteristicWeight_le_cube P h k C
  omega

/-- Above the vertex cardinality, the sublevel cube count vanishes. -/
theorem sublevelCubeCard_eq_zero_of_card_lt (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) {q : ℕ} (hq : Fintype.card V < q) :
    sublevelCubeCard P h k N q = 0 := by
  rw [sublevelCubeCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hdim := ((mem_sublevelCubeFinset P h k N q C).mp hC).1
  have hle := C.dimension_le_card
  omega

/-- Sublevel cube counts increase monotonically with the weight level. -/
theorem sublevelCubeCard_mono (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) (q : ℕ) :
    sublevelCubeCard P h k N q ≤ sublevelCubeCard P h k M q :=
  Finset.card_le_card (sublevelCubeFinset_mono P h k hNM q)

/-- A degreewise weight-interval gap implies equality of sublevel cube counts. -/
theorem sublevelCubeCard_eq_of_gap (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) (q : ℕ)
    (hgap : WeightIntervalDegreeGap P k N M q) :
    sublevelCubeCard P h k N q = sublevelCubeCard P h k M q := by
  rw [sublevelCubeCard_def, sublevelCubeCard_def]
  congr 1; ext C
  simp only [mem_sublevelCubeFinset]
  exact ⟨fun ⟨hd, hw⟩ => ⟨hd, hw.trans hNM⟩, fun ⟨hd, hw⟩ => ⟨hd, hgap C hd hw⟩⟩

/-- For `N ≤ M`, the increase in `sublevelCubeCard` from `N` to `M` equals the number of `q`-cubes
with characteristic weight strictly in `(N, M]`. -/
theorem sublevelCubeCard_sub_eq_ncard (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) (q : ℕ) :
    sublevelCubeCard P h k M q - sublevelCubeCard P h k N q =
      Set.ncard {C : PlumbingCube V |
        C.dimension = q ∧ N < C.characteristicWeight P k ∧ C.characteristicWeight P k ≤ M} := by
  classical
  have hsub := sublevelCubeFinset_mono P h k hNM q
  have hcard : (sublevelCubeFinset P h k M q \ sublevelCubeFinset P h k N q).card =
      sublevelCubeCard P h k M q - sublevelCubeCard P h k N q := by
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    rw [sublevelCubeCard_def, sublevelCubeCard_def]
    omega
  rw [← hcard, ← Set.ncard_coe_finset]
  congr 1
  ext C
  simp only [Finset.mem_coe, Finset.mem_sdiff, mem_sublevelCubeFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hdim, hM⟩, hnot⟩
    exact ⟨hdim, lt_of_not_ge fun hle => hnot ⟨hdim, hle⟩, hM⟩
  · rintro ⟨hdim, hN, hM⟩
    exact ⟨⟨hdim, hM⟩, fun ⟨_, hle⟩ => not_lt_of_ge hle hN⟩

/-- The alternating cubical Euler characteristic of the characteristic-weight sublevel complex
at level `N`. -/
noncomputable def sublevelEulerChar (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) : ℤ :=
  ∑ q ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ) ^ q * (sublevelCubeCard P h k N q : ℤ)

/-- Definitional formula for `sublevelEulerChar`. -/
theorem sublevelEulerChar_def (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (N : ℤ) :
    sublevelEulerChar P h k N =
      ∑ q ∈ Finset.range (Fintype.card V + 1),
        (-1 : ℤ) ^ q * (sublevelCubeCard P h k N q : ℤ) := by
  unfold sublevelEulerChar
  rfl

/-- Strictly below the minimal characteristic weight, the sublevel Euler characteristic is zero. -/
theorem sublevelEulerChar_eq_zero_of_lt_sInf (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N : ℤ} (hN : N < P.sInfCharacteristicWeight k) :
    sublevelEulerChar P h k N = 0 := by
  rw [sublevelEulerChar_def]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [sublevelCubeCard_eq_zero_of_lt_sInf P h k hN q]
  simp

/-- A weight-interval gap implies invariance of the sublevel Euler characteristic across `[N, M]`.
-/
theorem sublevelEulerChar_eq_of_gap (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M)
    (hgap : WeightIntervalGap P k N M) :
    sublevelEulerChar P h k N = sublevelEulerChar P h k M := by
  rw [sublevelEulerChar_def, sublevelEulerChar_def]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sublevelCubeCard_eq_of_gap P h k hNM q
    ((weightIntervalGap_iff_forall_degree P k N M).mp hgap q)]

/-- Step-difference formula expressing the change in `sublevelEulerChar` from `N` to `M` as the
alternating sum of newly appearing cubes with characteristic weight in `(N, M]`. -/
theorem sublevelEulerChar_sub (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) {N M : ℤ} (hNM : N ≤ M) :
    sublevelEulerChar P h k M - sublevelEulerChar P h k N =
      ∑ q ∈ Finset.range (Fintype.card V + 1),
        (-1 : ℤ) ^ q *
          (Set.ncard {C : PlumbingCube V |
            C.dimension = q ∧ N < C.characteristicWeight P k ∧
              C.characteristicWeight P k ≤ M} : ℤ) := by
  rw [sublevelEulerChar_def, sublevelEulerChar_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_sub, ← sublevelCubeCard_sub_eq_ncard P h k hNM q]
  have hle := sublevelCubeCard_mono P h k hNM q
  have hcast : ((sublevelCubeCard P h k M q - sublevelCubeCard P h k N q : ℕ) : ℤ) =
      (sublevelCubeCard P h k M q : ℤ) - (sublevelCubeCard P h k N q : ℤ) :=
    Nat.cast_sub hle
  rw [hcast]

private theorem characteristicWeight_subset_directions_le (P : PlumbingGraph V)
    (k : P.characteristicVectors) (x : V → ℤ) {S T : Finset V} (hST : S ⊆ T) :
    PlumbingCube.characteristicWeight P k ⟨x, S⟩ ≤
      PlumbingCube.characteristicWeight P k ⟨x, T⟩ := by
  classical
  induction hdiff : (T \ S).card generalizing T with
  | zero =>
    have hTeq : T = S :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff))
        hST
    subst hTeq; exact le_rfl
  | succ n ih =>
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (T \ S).card)
    rw [Finset.mem_sdiff] at hw
    have hST' : S ⊆ T.erase w := Finset.subset_erase.mpr ⟨hST, hw.2⟩
    have hcard' : (T.erase w \ S).card = n := by
      have herase : T.erase w \ S = (T \ S).erase w := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [herase, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hw), hdiff]; omega
    have hstep : PlumbingCube.characteristicWeight P k ⟨x, T.erase w⟩ ≤
        PlumbingCube.characteristicWeight P k ⟨x, T⟩ := by
      have hl := PlumbingCube.characteristicWeight_lowerFace_le P k (⟨x, T⟩ : PlumbingCube V) hw.1
      rwa [PlumbingCube.lowerFace_mk] at hl
    exact (ih hST' hcard').trans hstep

/-- Having no `1`-cube in a weight sublevel is equivalent to having no positive-dimensional cube. -/
theorem no_oneCube_le_iff_no_posCube_le (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) :
    (∀ C : PlumbingCube V, C.dimension = 1 → ¬ C.characteristicWeight P k ≤ N) ↔
      (∀ C : PlumbingCube V, 0 < C.dimension → ¬ C.characteristicWeight P k ≤ N) := by
  refine ⟨fun h1 C hpos hC => ?_, fun hpos C h1 => hpos C (by omega)⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hle := characteristicWeight_subset_directions_le P k C.base
    (Finset.singleton_subset_iff.mpr hv)
  exact h1 ⟨C.base, {v}⟩ (by simp [PlumbingCube.dimension]) (hle.trans hC)

/-- Evaluation of `sublevelEulerChar` at the minimal characteristic weight when no two adjacent
lattice points both achieve the minimal weight. -/
theorem minimalWeightLevel_eulerChar_simp (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors)
    (hnoEdge : ∀ (x : V → ℤ) (v : V),
      P.characteristicWeight k x ≤ P.sInfCharacteristicWeight k →
      ¬ P.characteristicWeight k (x + Pi.single v 1) ≤ P.sInfCharacteristicWeight k) :
    sublevelEulerChar P h k (P.sInfCharacteristicWeight k) =
      (sublevelCubeCard P h k (P.sInfCharacteristicWeight k) 0 : ℤ) := by
  have hno1 : ∀ C : PlumbingCube V, C.dimension = 1 →
      ¬ C.characteristicWeight P k ≤ P.sInfCharacteristicWeight k := by
    intro C hdim hle
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdim
    have hCeq : C = ⟨C.base, {v}⟩ := PlumbingCube.ext rfl hv
    rw [hCeq, PlumbingCube.characteristicWeight_mk_singleton] at hle
    exact hnoEdge C.base v (le_trans (le_max_left _ _) hle) (le_trans (le_max_right _ _) hle)
  have hnoPos := (no_oneCube_le_iff_no_posCube_le P k (P.sInfCharacteristicWeight k)).mp hno1
  rw [sublevelEulerChar_def, Finset.sum_range_succ']
  have hzero : ∑ q ∈ Finset.range (Fintype.card V),
      (-1 : ℤ) ^ (q + 1) * (sublevelCubeCard P h k (P.sInfCharacteristicWeight k) (q + 1) : ℤ) =
      0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    have hcard0 : sublevelCubeCard P h k (P.sInfCharacteristicWeight k) (q + 1) = 0 := by
      rw [sublevelCubeCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨hdim, hweight⟩ := (mem_sublevelCubeFinset P h k _ _ C).mp hC
      exact hnoPos C (by omega) hweight
    rw [hcard0]; simp
  rw [hzero, zero_add]; simp

/-- When the characteristic weight attains its minimum at a unique lattice point `x₀`, the sublevel
Euler characteristic at the minimal weight level equals `1`. -/
theorem minimalWeightLevel_eulerChar_eq_one_of_unique_minimizer (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) (x₀ : V → ℤ)
    (huniq : ∀ x : V → ℤ, P.characteristicWeight k x = P.sInfCharacteristicWeight k ↔ x = x₀) :
    sublevelEulerChar P h k (P.sInfCharacteristicWeight k) = 1 := by
  have hnoEdge : ∀ (x : V → ℤ) (v : V),
      P.characteristicWeight k x ≤ P.sInfCharacteristicWeight k →
      ¬ P.characteristicWeight k (x + Pi.single v 1) ≤ P.sInfCharacteristicWeight k := by
    intro x v hx hxv
    have hxEq : x = x₀ := (huniq x).mp (le_antisymm hx (P.sInfCharacteristicWeight_le h k x))
    have hxvEq : x + Pi.single v (1 : ℤ) = x₀ :=
      (huniq _).mp (le_antisymm hxv (P.sInfCharacteristicWeight_le h k _))
    have hv := congrFun (hxvEq.trans hxEq.symm) v
    simp at hv
  rw [minimalWeightLevel_eulerChar_simp P h k hnoEdge, sublevelCubeCard_def]
  have hset : sublevelCubeFinset P h k (P.sInfCharacteristicWeight k) 0 = {⟨x₀, ∅⟩} := by
    ext C
    simp only [mem_sublevelCubeFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hdim, hweight⟩ => ?_, ?_⟩
    · have hempty : C.directions = ∅ := Finset.card_eq_zero.mp hdim
      have hCeq : C = ⟨C.base, ∅⟩ := PlumbingCube.ext rfl hempty
      rw [hCeq, PlumbingCube.characteristicWeight_mk, P.characteristicCubeWeight_empty] at hweight
      exact PlumbingCube.ext
        ((huniq C.base).mp (le_antisymm hweight (P.sInfCharacteristicWeight_le h k C.base))) hempty
    · rintro rfl
      refine ⟨by simp [PlumbingCube.dimension], ?_⟩
      rw [PlumbingCube.characteristicWeight_mk, P.characteristicCubeWeight_empty,
        (huniq x₀).mpr rfl]
  rw [hset, Finset.card_singleton]; rfl

/-! ### Section 3: Némethi Graded-Root `U`-Filtration Shift Relations -/

/-- Multiplication by `U = Polynomial.X` as a linear endomorphism of a filtered degree chain
group. -/
noncomputable def uSublevelSubmoduleEndo (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) (q : ℕ) :
    PlumbingChain.characteristicWeightDegreePart P k N q →ₗ[PlumbingCoefficient]
      PlumbingChain.characteristicWeightDegreePart P k N q :=
  LinearMap.lsmul PlumbingCoefficient _ Polynomial.X

/-- On underlying chains, `uSublevelSubmoduleEndo` acts by scalar multiplication by `U`. -/
@[simp]
theorem uSublevelSubmoduleEndo_apply (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) (q : ℕ) (c : PlumbingChain.characteristicWeightDegreePart P k N q) :
    (uSublevelSubmoduleEndo P k N q c : PlumbingChain V) =
      (Polynomial.X : PlumbingCoefficient) • (c : PlumbingChain V) := by
  unfold uSublevelSubmoduleEndo
  rfl

private noncomputable def uModuleEndo (M : ModuleCat.{u} PlumbingCoefficient) : M ⟶ M :=
  ModuleCat.ofHom (LinearMap.lsmul PlumbingCoefficient M Polynomial.X)

private theorem uModuleEndo_naturality {M N : ModuleCat.{u} PlumbingCoefficient} (f : M ⟶ N) :
    uModuleEndo M ≫ f = f ≫ uModuleEndo N := by
  apply ModuleCat.hom_ext; ext x
  exact map_smul f.hom Polynomial.X x

private noncomputable def uComplexEndo (C : ChainComplex (ModuleCat.{u} PlumbingCoefficient) ℕ) :
    C ⟶ C where
  f q := uModuleEndo (C.X q)
  comm' i j _ := uModuleEndo_naturality (C.d i j)

private theorem uComplexEndo_naturality
    {C D : ChainComplex (ModuleCat.{u} PlumbingCoefficient) ℕ} (φ : C ⟶ D) :
    uComplexEndo C ≫ φ = φ ≫ uComplexEndo D := by
  apply HomologicalComplex.hom_ext; intro q; exact uModuleEndo_naturality (φ.f q)

/-- The `U`-action chain endomorphism on the weight-sublevel complex at level `N`. -/
noncomputable def uSublevelEndo (P : PlumbingGraph V) (k : P.characteristicVectors) (N : ℤ) :
    P.latticeWeightSublevelComplex k N ⟶ P.latticeWeightSublevelComplex k N :=
  uComplexEndo (P.latticeWeightSublevelComplex k N)

/-- The `U`-action chain endomorphism on the full lattice chain complex. -/
noncomputable def uFullChainEndo (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.latticeChainComplex k ⟶ P.latticeChainComplex k :=
  uComplexEndo (P.latticeChainComplex k)

/-- Naturality of the chain-level `U`-action with respect to weight-sublevel inclusions. -/
theorem uSublevelEndo_naturality (P : PlumbingGraph V) (k : P.characteristicVectors)
    {N M : ℤ} (hNM : N ≤ M) :
    uSublevelEndo P k N ≫ P.latticeWeightSublevelInclusion k hNM =
      P.latticeWeightSublevelInclusion k hNM ≫ uSublevelEndo P k M :=
  uComplexEndo_naturality (P.latticeWeightSublevelInclusion k hNM)

/-- Compatibility of the sublevel `U`-action with inclusion into the full lattice chain complex. -/
theorem uSublevelEndo_toChainComplex (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) :
    uSublevelEndo P k N ≫ P.latticeWeightSublevelToChainComplex k N =
      P.latticeWeightSublevelToChainComplex k N ≫ uFullChainEndo P k :=
  uComplexEndo_naturality (P.latticeWeightSublevelToChainComplex k N)

/-- The induced `U`-action endomorphism on degree-`q` weight-sublevel homology. -/
noncomputable def uSublevelHomologyEndo (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) (q : ℕ) :
    (P.latticeWeightSublevelComplex k N).homology q ⟶
      (P.latticeWeightSublevelComplex k N).homology q :=
  HomologicalComplex.homologyMap (uSublevelEndo P k N) q

/-- The induced `U`-action endomorphism on degree-`q` full lattice homology. -/
noncomputable def uFullHomologyEndo (P : PlumbingGraph V) (k : P.characteristicVectors)
    (q : ℕ) : P.latticeChainHomology k q ⟶ P.latticeChainHomology k q :=
  eqToHom (P.latticeChainHomology_def k q) ≫
    HomologicalComplex.homologyMap (uFullChainEndo P k) q ≫
    eqToHom (P.latticeChainHomology_def k q).symm

/-- Naturality of the homology-level `U`-action with respect to sublevel inclusions. -/
theorem uSublevelHomologyEndo_naturality (P : PlumbingGraph V) (k : P.characteristicVectors)
    {N M : ℤ} (hNM : N ≤ M) (q : ℕ) :
    uSublevelHomologyEndo P k N q ≫
        HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q =
      HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q ≫
        uSublevelHomologyEndo P k M q := by
  simp only [uSublevelHomologyEndo, ← HomologicalComplex.homologyMap_comp,
    uSublevelEndo_naturality]

/-- Compatibility of the sublevel homology `U`-action with the colimit cocone into full lattice
homology. -/
theorem uSublevelHomologyEndo_cocone_compat (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) (q : ℕ) :
    eqToHom (P.latticeWeightSublevelHomologyFunctor_obj k q N) ≫
        uSublevelHomologyEndo P k N q ≫
        eqToHom (P.latticeWeightSublevelHomologyFunctor_obj k q N).symm ≫
        (P.latticeWeightSublevelHomologyCocone k q).ι.app N ≫
        eqToHom (P.latticeWeightSublevelHomologyCocone_pt k q) =
      (P.latticeWeightSublevelHomologyCocone k q).ι.app N ≫
        eqToHom (P.latticeWeightSublevelHomologyCocone_pt k q) ≫
        uFullHomologyEndo P k q := by
  rw [P.latticeWeightSublevelHomologyCocone_ι_app k q N, uSublevelHomologyEndo, uFullHomologyEndo]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, eqToHom_trans_assoc, Category.id_comp]
  rw [← HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    uSublevelEndo_toChainComplex]

/-- The weight-normalized `0`-chain `U^(N - χ_k(x)) · ⟨x, ∅⟩` associated to a lattice point `x`
at filtration level `N`. -/
noncomputable def weightNormalizedVertex (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) (x : V → ℤ) : PlumbingChain V :=
  Finsupp.single (⟨x, ∅⟩ : PlumbingCube V)
    (Polynomial.X ^ (N - P.characteristicWeight k x).toNat)

/-- Definitional expansion of `weightNormalizedVertex`. -/
theorem weightNormalizedVertex_def (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) (x : V → ℤ) :
    weightNormalizedVertex P k N x =
      Finsupp.single (⟨x, ∅⟩ : PlumbingCube V)
        (Polynomial.X ^ (N - P.characteristicWeight k x).toNat) := by
  unfold weightNormalizedVertex
  rfl

/-- If `x` has characteristic weight at most `N`, its weight-normalized `0`-chain lies in the
degree-`0` weight-`≤ N` chain group. -/
theorem weightNormalizedVertex_mem_degreePart (P : PlumbingGraph V) (k : P.characteristicVectors)
    {N : ℤ} {x : V → ℤ} (hx : P.characteristicWeight k x ≤ N) :
    weightNormalizedVertex P k N x ∈ PlumbingChain.characteristicWeightDegreePart P k N 0 := by
  rw [weightNormalizedVertex_def]
  refine PlumbingChain.single_mem_characteristicWeightDegreePart P k N 0 ⟨x, ∅⟩ _
    (by simp [PlumbingCube.dimension]) ?_
  rwa [PlumbingCube.characteristicWeight_mk, P.characteristicCubeWeight_empty]

/-- Adjacent-level `U`-shift relation: stepping from weight level `N` to `N + 1` multiplies the
weight-normalized `0`-chain by `U = Polynomial.X`. -/
theorem weightNormalizedVertex_succ (P : PlumbingGraph V) (k : P.characteristicVectors)
    {N : ℤ} {x : V → ℤ} (hx : P.characteristicWeight k x ≤ N) :
    weightNormalizedVertex P k (N + 1) x =
      (Polynomial.X : PlumbingCoefficient) • weightNormalizedVertex P k N x := by
  rw [weightNormalizedVertex_def, weightNormalizedVertex_def, Finsupp.smul_single, smul_eq_mul]
  congr 1
  have hexp : (N + 1 - P.characteristicWeight k x).toNat =
      (N - P.characteristicWeight k x).toNat + 1 := by omega
  rw [hexp, pow_succ']

/-- Graded-root edge homology relation inside weight sublevel `N`: if two adjacent lattice points
`x` and `x + e_v` both have characteristic weight at most `N`, then the difference of their
weight-normalized `0`-chains is the boundary of a `1`-chain inside sublevel `N`. -/
theorem weightNormalizedVertex_edge_sub_mem_range (P : PlumbingGraph V)
    (k : P.characteristicVectors) {N : ℤ} {x : V → ℤ} (v : V)
    (hx : P.characteristicWeight k x ≤ N)
    (hxv : P.characteristicWeight k (x + Pi.single v 1) ≤ N) :
    (⟨weightNormalizedVertex P k N (x + Pi.single v 1) - weightNormalizedVertex P k N x,
      Submodule.sub_mem _ (weightNormalizedVertex_mem_degreePart P k hxv)
        (weightNormalizedVertex_mem_degreePart P k hx)⟩ :
      PlumbingChain.characteristicWeightDegreePart P k N 0) ∈
      LinearMap.range (P.latticeDifferentialWeightDegree k N 0) := by
  set w : ℤ := max (P.characteristicWeight k x) (P.characteristicWeight k (x + Pi.single v 1))
  have hwN : w ≤ N := max_le hx hxv
  have hE : (⟨x, {v}⟩ : PlumbingCube V).characteristicWeight P k ≤ N := by
    rwa [PlumbingCube.characteristicWeight_mk_singleton]
  let e : PlumbingChain V :=
    Finsupp.single (⟨x, {v}⟩ : PlumbingCube V) (Polynomial.X ^ (N - w).toNat)
  have he : e ∈ PlumbingChain.characteristicWeightDegreePart P k N 1 :=
    PlumbingChain.single_mem_characteristicWeightDegreePart P k N 1 ⟨x, {v}⟩ _
      (by simp [PlumbingCube.dimension]) hE
  refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
  rw [P.latticeDifferentialWeightDegree_apply k N 0]
  change P.latticeDifferential k e =
    weightNormalizedVertex P k N (x + Pi.single v 1) - weightNormalizedVertex P k N x
  have he_smul : e = (Polynomial.X ^ (N - w).toNat : PlumbingCoefficient) •
      Finsupp.single (⟨x, {v}⟩ : PlumbingCube V) 1 := by
    simp [e, Finsupp.smul_single]
  rw [he_smul, map_smul, P.latticeDifferential_single_mk_singleton k x v, smul_add,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, ← pow_add, ← pow_add]
  have hxw : P.characteristicWeight k x ≤ w := le_max_left _ _
  have hxvw : P.characteristicWeight k (x + Pi.single v 1) ≤ w := le_max_right _ _
  have hexp1 : (N - w).toNat + (w - P.characteristicWeight k x).toNat =
      (N - P.characteristicWeight k x).toNat := by omega
  have hexp2 : (N - w).toNat + (w - P.characteristicWeight k (x + Pi.single v 1)).toNat =
      (N - P.characteristicWeight k (x + Pi.single v 1)).toNat := by omega
  rw [hexp1, hexp2, ← weightNormalizedVertex_def, ← weightNormalizedVertex_def]
  ext C
  simp only [Finsupp.add_apply, Finsupp.sub_apply]
  rw [add_comm, sub_eq_add_neg, CharTwo.neg_eq]

/-- Every weight-normalized `0`-chain at level `N` is Maslov-homogeneous of relative degree
`-2 * N`. -/
theorem weightNormalizedVertex_mem_maslovGrading (P : PlumbingGraph V)
    (k : P.characteristicVectors) {N : ℤ} {x : V → ℤ} (hx : P.characteristicWeight k x ≤ N) :
    weightNormalizedVertex P k N x ∈ (P.latticeChainMaslovGrading k).piece (-2 * N) := by
  rw [weightNormalizedVertex_def, Polynomial.X_pow_eq_monomial]
  have hdeg : PlumbingCube.maslovDegree P k (⟨x, ∅⟩ : PlumbingCube V)
      (N - P.characteristicWeight k x).toNat = -2 * N := by
    rw [PlumbingCube.maslovDegree_mk_empty]; omega
  rw [← hdeg]
  exact P.single_monomial_mem_latticeChainMaslovGrading_piece k ⟨x, ∅⟩ _ 1

/-- Augmentation invariance: every weight-normalized `0`-chain at level `N` has augmentation
`U^(N - min χ_k)`, independent of the lattice point `x`. -/
theorem latticeAugmentation_weightNormalizedVertex (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {N : ℤ} {x : V → ℤ}
    (hx : P.characteristicWeight k x ≤ N) :
    P.latticeAugmentation k (weightNormalizedVertex P k N x) =
      Polynomial.X ^ (N - P.sInfCharacteristicWeight k).toNat := by
  rw [weightNormalizedVertex_def, P.latticeAugmentation_single,
    P.latticeAugmentationCoefficient_of_directions_eq_empty k rfl, ← pow_add]
  dsimp only
  congr 1
  have hmin := P.sInfCharacteristicWeight_le h k x
  omega

/-! ### Section 4: Colimit Isomorphisms and Exhaustion -/

/-- Canonical chain-level colimit isomorphism identifying the colimit of the weight-sublevel
complexes with the full lattice chain complex. -/
noncomputable def latticeChainComplexColimitIso (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    Limits.colimit (P.latticeWeightSublevelFunctor k) ≅ P.latticeChainComplex k :=
  (colimit.isColimit (P.latticeWeightSublevelFunctor k)).coconePointUniqueUpToIso
    (P.latticeWeightSublevelCoconeIsColimit k) ≪≫
    eqToIso (P.latticeWeightSublevelCocone_pt k)

/-- Compatibility of `latticeChainComplexColimitIso` with the canonical colimit cocone legs. -/
@[simp]
theorem latticeChainComplexColimitIso_ι_hom (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) :
    colimit.ι (P.latticeWeightSublevelFunctor k) N ≫ (latticeChainComplexColimitIso P k).hom =
      eqToHom (P.latticeWeightSublevelFunctor_obj k N) ≫
        P.latticeWeightSublevelToChainComplex k N := by
  unfold latticeChainComplexColimitIso
  rw [Iso.trans_hom, ← Category.assoc]
  have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (P.latticeWeightSublevelFunctor k))
    (P.latticeWeightSublevelCoconeIsColimit k) N
  change ((colimit.cocone (P.latticeWeightSublevelFunctor k)).ι.app N ≫
      ((colimit.isColimit (P.latticeWeightSublevelFunctor k)).coconePointUniqueUpToIso
        (P.latticeWeightSublevelCoconeIsColimit k)).hom) ≫
      (eqToIso (P.latticeWeightSublevelCocone_pt k)).hom = _
  rw [hfac, P.latticeWeightSublevelCocone_ι_app k N]
  simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Canonical homology-level colimit isomorphism identifying the filtered colimit of sublevel
homology modules in cubical degree `q` with degree-`q` full lattice homology. -/
noncomputable def latticeHomologyColimitIso (P : PlumbingGraph V) (k : P.characteristicVectors)
    (q : ℕ) :
    Limits.colimit (P.latticeWeightSublevelHomologyFunctor k q) ≅ P.latticeChainHomology k q :=
  (colimit.isColimit (P.latticeWeightSublevelHomologyFunctor k q)).coconePointUniqueUpToIso
    (P.latticeWeightSublevelHomologyCoconeIsColimit k q) ≪≫
    eqToIso (P.latticeWeightSublevelHomologyCocone_pt k q)

/-- Compatibility of `latticeHomologyColimitIso` with the canonical colimit cocone legs. -/
@[simp]
theorem latticeHomologyColimitIso_ι_hom (P : PlumbingGraph V) (k : P.characteristicVectors)
    (q : ℕ) (N : ℤ) :
    colimit.ι (P.latticeWeightSublevelHomologyFunctor k q) N ≫
        (latticeHomologyColimitIso P k q).hom =
      (P.latticeWeightSublevelHomologyCocone k q).ι.app N ≫
        eqToHom (P.latticeWeightSublevelHomologyCocone_pt k q) := by
  unfold latticeHomologyColimitIso
  rw [Iso.trans_hom, ← Category.assoc]
  have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (P.latticeWeightSublevelHomologyFunctor k q))
    (P.latticeWeightSublevelHomologyCoconeIsColimit k q) N
  change ((colimit.cocone (P.latticeWeightSublevelHomologyFunctor k q)).ι.app N ≫
      ((colimit.isColimit (P.latticeWeightSublevelHomologyFunctor k q)).coconePointUniqueUpToIso
        (P.latticeWeightSublevelHomologyCoconeIsColimit k q)).hom) ≫
      (eqToIso (P.latticeWeightSublevelHomologyCocone_pt k q)).hom = _
  rw [hfac]
  rfl

private theorem shortComplex_homologyπ_surjective {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat.{u} R)) : Function.Surjective S.homologyπ :=
  (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance

private theorem shortComplex_homologyπ_eq_zero_iff {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat.{u} R)) (x : S.cycles) :
    S.homologyπ x = 0 ↔ ∃ y : S.X₁, S.f y = S.iCycles x := by
  constructor
  · intro hx
    have hpi : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom x) = 0 := by
      rw [← CategoryTheory.comp_apply, ← S.π_moduleCatCyclesIso_hom, CategoryTheory.comp_apply,
        hx, map_zero]
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hpi
    refine ⟨y, ?_⟩
    have hi := congrArg S.moduleCatLeftHomologyData.i hy
    rwa [← CategoryTheory.comp_apply, S.moduleCatCyclesIso_hom_i] at hi
  · rintro ⟨y, hy⟩
    have hmem : S.moduleCatCyclesIso.hom x ∈ LinearMap.range S.moduleCatToCycles := by
      refine ⟨y, (ModuleCat.mono_iff_injective S.moduleCatLeftHomologyData.i).mp inferInstance ?_⟩
      rwa [← CategoryTheory.comp_apply, S.moduleCatCyclesIso_hom_i]
    apply (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.hom).mp inferInstance
    rw [map_zero, ← CategoryTheory.comp_apply, S.π_moduleCatCyclesIso_hom,
      CategoryTheory.comp_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

private theorem sublevel_chain_lift (P : PlumbingGraph V) (k : P.characteristicVectors)
    (q : ℕ) (z : (P.latticeChainComplex k).X q) :
    ∃ (N : ℤ) (w : (P.latticeWeightSublevelComplex k N).X q),
      (P.latticeWeightSublevelToChainComplex k N).f q w = z := by
  let cSub : PlumbingChain.degreePart V q := eqToHom (P.latticeChainComplex_X k q) z
  obtain ⟨N, hN⟩ := PlumbingChain.exists_mem_supportedCharacteristicWeightSublevel P k cSub.1
  have hwMem : cSub.1 ∈ PlumbingChain.characteristicWeightDegreePart P k N q := by
    rw [PlumbingChain.characteristicWeightDegreePart_def]; exact ⟨cSub.2, hN⟩
  let wSub : PlumbingChain.characteristicWeightDegreePart P k N q := ⟨cSub.1, hwMem⟩
  let w : (P.latticeWeightSublevelComplex k N).X q :=
    eqToHom (P.latticeWeightSublevelComplex_X k N q).symm wSub
  refine ⟨N, w, (ModuleCat.mono_iff_injective (eqToHom (P.latticeChainComplex_X k q))).mp
    inferInstance ?_⟩
  rw [P.latticeWeightSublevelToChainComplex_apply k N q w]
  apply Subtype.ext
  have hw : eqToHom (P.latticeWeightSublevelComplex_X k N q) w = wSub := by
    simp only [w, ← CategoryTheory.comp_apply, eqToHom_trans, eqToHom_refl, id_apply]
  rw [hw]; rfl

private theorem sublevel_chain_lift_ge (P : PlumbingGraph V) (k : P.characteristicVectors)
    (N : ℤ) (q : ℕ) (z : (P.latticeChainComplex k).X q) :
    ∃ (M : ℤ) (_hNM : N ≤ M) (w : (P.latticeWeightSublevelComplex k M).X q),
      (P.latticeWeightSublevelToChainComplex k M).f q w = z := by
  obtain ⟨L, wL, hwL⟩ := sublevel_chain_lift P k q z
  refine ⟨max N L, le_max_left N L,
    (P.latticeWeightSublevelInclusion k (le_max_right N L)).f q wL, ?_⟩
  rw [← CategoryTheory.comp_apply, ← HomologicalComplex.comp_f,
    P.latticeWeightSublevelInclusion_comp_toChainComplex k (le_max_right N L)]
  exact hwL

private theorem sublevel_toChainComplex_f_injective (P : PlumbingGraph V)
    (k : P.characteristicVectors) (N : ℤ) (q : ℕ) :
    Function.Injective ((P.latticeWeightSublevelToChainComplex k N).f q) := by
  intro a b hab
  have h1 := congrArg (fun u => ((eqToHom (P.latticeChainComplex_X k q) u :
    PlumbingChain.degreePart V q) : PlumbingChain V)) hab
  rw [P.latticeWeightSublevelToChainComplex_apply k N q a,
    P.latticeWeightSublevelToChainComplex_apply k N q b] at h1
  apply (ModuleCat.mono_iff_injective (eqToHom (P.latticeWeightSublevelComplex_X k N q))).mp
    inferInstance
  exact Subtype.ext h1

private noncomputable abbrev scF (q : ℕ) :=
  HomologicalComplex.shortComplexFunctor (ModuleCat.{u} PlumbingCoefficient)
    (ComplexShape.down ℕ) q

private noncomputable def shortComplex_mkCycle {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat.{u} R)) (x : S.X₂) (hx : S.g x = 0) : S.cycles :=
  let k : S.moduleCatLeftHomologyData.K := ⟨x, LinearMap.mem_ker.mpr hx⟩
  S.moduleCatCyclesIso.inv k

private theorem shortComplex_iCycles_mkCycle {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat.{u} R)) (x : S.X₂) (hx : S.g x = 0) :
    S.iCycles (shortComplex_mkCycle S x hx) = x := by
  let k : S.moduleCatLeftHomologyData.K := ⟨x, LinearMap.mem_ker.mpr hx⟩
  change S.iCycles (S.moduleCatCyclesIso.inv k) = x
  rw [← CategoryTheory.comp_apply, S.moduleCatCyclesIso_inv_iCycles]
  rfl

/-- Exhaustion (surjectivity): every element of degree-`q` full lattice homology lifts to some
finite characteristic-weight sublevel `N`. -/
theorem latticeHomology_exists_sublevel_preimage (P : PlumbingGraph V)
    (k : P.characteristicVectors) (q : ℕ) (y : P.latticeChainHomology k q) :
    ∃ (N : ℤ) (x : (P.latticeWeightSublevelComplex k N).homology q),
      (eqToHom (P.latticeChainHomology_def k q).symm)
        (HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q x) = y := by
  let T := (P.latticeChainComplex k).sc q
  let y' : T.homology := eqToHom (P.latticeChainHomology_def k q) y
  obtain ⟨z, hz⟩ := shortComplex_homologyπ_surjective T y'
  obtain ⟨N, w, hw⟩ := sublevel_chain_lift P k q (T.iCycles z)
  let S := (P.latticeWeightSublevelComplex k N).sc q
  let φ : S ⟶ T := (scF q).map (P.latticeWeightSublevelToChainComplex k N)
  let w' : S.X₂ := w
  have hsc_g : S.g w' = 0 := by
    apply sublevel_toChainComplex_f_injective P k N ((ComplexShape.down ℕ).next q)
    change φ.τ₃ (S.g w') = φ.τ₃ 0
    rw [map_zero]
    have hcomm := congrArg (fun f => f w') φ.comm₂₃
    have h23 : φ.τ₃ (S.g w') = T.g (φ.τ₂ w') := by
      simpa only [CategoryTheory.comp_apply] using hcomm.symm
    have hT0 : T.g (φ.τ₂ w') = 0 := by
      have hw' : φ.τ₂ w' = T.iCycles z := hw
      rw [hw', ← CategoryTheory.comp_apply, T.iCycles_g]; rfl
    exact h23.trans hT0
  let wCyc : S.cycles := shortComplex_mkCycle S w' hsc_g
  refine ⟨N, S.homologyπ wCyc, ?_⟩
  have hmap_cyc : ShortComplex.cyclesMap φ wCyc = z := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    rw [← CategoryTheory.comp_apply, ShortComplex.cyclesMap_i, CategoryTheory.comp_apply,
      shortComplex_iCycles_mkCycle]
    exact hw
  have hmap_hom : ShortComplex.homologyMap φ (S.homologyπ wCyc) = y' := by
    rw [← CategoryTheory.comp_apply, ShortComplex.homologyπ_naturality,
      CategoryTheory.comp_apply, hmap_cyc, hz]
  change (eqToHom (P.latticeChainHomology_def k q).symm)
    (ShortComplex.homologyMap φ (S.homologyπ wCyc)) = y
  rw [hmap_hom]
  simp only [y', ← CategoryTheory.comp_apply, eqToHom_trans, eqToHom_refl, id_apply]

/-- Exhaustion (identification in the limit): two homology classes at weight level `N` have the
same image in full lattice homology if and only if they become equal at some finite weight level
`M ≥ N`. -/
theorem latticeHomology_cocone_eq_iff_exists_level (P : PlumbingGraph V)
    (k : P.characteristicVectors) (q : ℕ) (N : ℤ)
    (a b : (P.latticeWeightSublevelComplex k N).homology q) :
    HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q a =
      HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q b ↔
      ∃ (M : ℤ) (hNM : N ≤ M),
        HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q a =
          HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q b := by
  constructor
  · intro heq
    let S := (P.latticeWeightSublevelComplex k N).sc q
    let T := (P.latticeChainComplex k).sc q
    let φN : S ⟶ T := (scF q).map (P.latticeWeightSublevelToChainComplex k N)
    let a' : S.homology := a
    let b' : S.homology := b
    have heq' : ShortComplex.homologyMap φN a' = ShortComplex.homologyMap φN b' := heq
    obtain ⟨za, hza⟩ := shortComplex_homologyπ_surjective S a'
    obtain ⟨zb, hzb⟩ := shortComplex_homologyπ_surjective S b'
    let dCyc : S.cycles := za - zb
    have ha_sub : S.homologyπ dCyc = a' - b' := by
      dsimp only [dCyc]; rw [map_sub, hza, hzb]
    have hdiff_zero : T.homologyπ (ShortComplex.cyclesMap φN dCyc) = 0 := by
      rw [← CategoryTheory.comp_apply, ← ShortComplex.homologyπ_naturality,
        CategoryTheory.comp_apply, ha_sub, map_sub, heq', sub_self]
    obtain ⟨bd, hbd⟩ := (shortComplex_homologyπ_eq_zero_iff T _).mp hdiff_zero
    obtain ⟨M, hNM, bdM, hbdM⟩ := sublevel_chain_lift_ge P k N ((ComplexShape.down ℕ).prev q) bd
    refine ⟨M, hNM, ?_⟩
    let SM := (P.latticeWeightSublevelComplex k M).sc q
    let ψ : S ⟶ SM := (scF q).map (P.latticeWeightSublevelInclusion k hNM)
    let φM : SM ⟶ T := (scF q).map (P.latticeWeightSublevelToChainComplex k M)
    let bdM' : SM.X₁ := bdM
    change ShortComplex.homologyMap ψ a' = ShortComplex.homologyMap ψ b'
    rw [← sub_eq_zero, ← map_sub, ← ha_sub, ← CategoryTheory.comp_apply,
      ShortComplex.homologyπ_naturality, CategoryTheory.comp_apply]
    refine (shortComplex_homologyπ_eq_zero_iff SM _).mpr ⟨bdM', ?_⟩
    apply sublevel_toChainComplex_f_injective P k M q
    have hleft : φM.τ₂ (SM.f bdM') = T.f bd := by
      rw [← CategoryTheory.comp_apply, ← φM.comm₁₂, CategoryTheory.comp_apply]
      exact congrArg T.f hbdM
    have hcomp_sc : ψ ≫ φM = φN := by
      dsimp only [ψ, φM, φN]
      rw [← Functor.map_comp, P.latticeWeightSublevelInclusion_comp_toChainComplex k hNM]
    have hright : φM.τ₂ (SM.iCycles (ShortComplex.cyclesMap ψ dCyc)) =
        T.iCycles (ShortComplex.cyclesMap φN dCyc) := by
      rw [← CategoryTheory.comp_apply, ← ShortComplex.cyclesMap_i φM, CategoryTheory.comp_apply,
        ← CategoryTheory.comp_apply (ShortComplex.cyclesMap ψ) (ShortComplex.cyclesMap φM),
        ← ShortComplex.cyclesMap_comp, hcomp_sc]
    exact hleft.trans (hbd.trans hright.symm)
  · rintro ⟨M, hNM, hM⟩
    have hcomp := congrArg (fun φ => HomologicalComplex.homologyMap φ q)
      (P.latticeWeightSublevelInclusion_comp_toChainComplex k hNM)
    rw [HomologicalComplex.homologyMap_comp] at hcomp
    calc HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q a
        = HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k M) q
            (HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q a) := by
          rw [← hcomp, CategoryTheory.comp_apply]
      _ = HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k M) q
            (HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q b) := by
          rw [hM]
      _ = HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q b := by
          rw [← hcomp, CategoryTheory.comp_apply]

/-- Combined colimit-isomorphism and exhaustion theorem for degreewise lattice homology. -/
theorem latticeHomology_colimitIso_exhaustion (P : PlumbingGraph V) (k : P.characteristicVectors)
    (q : ℕ) :
    (∀ N : ℤ,
      colimit.ι (P.latticeWeightSublevelHomologyFunctor k q) N ≫
          (latticeHomologyColimitIso P k q).hom =
        (P.latticeWeightSublevelHomologyCocone k q).ι.app N ≫
          eqToHom (P.latticeWeightSublevelHomologyCocone_pt k q)) ∧
    (∀ y : P.latticeChainHomology k q,
      ∃ (N : ℤ) (x : (P.latticeWeightSublevelComplex k N).homology q),
        (eqToHom (P.latticeChainHomology_def k q).symm)
          (HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q x) = y) ∧
    (∀ (N : ℤ) (a b : (P.latticeWeightSublevelComplex k N).homology q),
      HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q a =
        HomologicalComplex.homologyMap (P.latticeWeightSublevelToChainComplex k N) q b ↔
      ∃ (M : ℤ) (hNM : N ≤ M),
        HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q a =
          HomologicalComplex.homologyMap (P.latticeWeightSublevelInclusion k hNM) q b) :=
  ⟨fun N => latticeHomologyColimitIso_ι_hom P k q N,
    fun y => latticeHomology_exists_sublevel_preimage P k q y,
    fun N a b => latticeHomology_cocone_eq_iff_exists_level P k q N a b⟩

/-- Sharp non-stabilization on nonempty negative-definite plumbings: no finite weight level `N`
captures all cubes, and the degree-`0` chain filtration strictly grows beyond every level `N`. -/
theorem not_eventually_weightIntervalGap_of_nonempty (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) [Nonempty V] (k : P.characteristicVectors) (N : ℤ) :
    ∃ M : ℤ, N ≤ M ∧ ¬ WeightIntervalGap P k N M ∧
      PlumbingChain.characteristicWeightDegreePart P k N 0 <
        PlumbingChain.characteristicWeightDegreePart P k M 0 := by
  have hunb := PlumbingGraph.IsNegativeDefinite.not_bddAbove_range_characteristicWeight P h k
  rw [bddAbove_def] at hunb
  push Not at hunb
  obtain ⟨w, ⟨x, rfl⟩, hwx⟩ := hunb N
  refine ⟨P.characteristicWeight k x, hwx.le, ?_, ?_⟩
  · intro hgap
    have h0 := hgap (⟨x, ∅⟩ : PlumbingCube V)
    rw [PlumbingCube.characteristicWeight_mk, P.characteristicCubeWeight_empty] at h0
    have := h0 le_rfl; omega
  · refine lt_of_le_of_ne (PlumbingChain.characteristicWeightDegreePart_mono P k hwx.le 0) ?_
    intro heq
    have h0 := (characteristicWeightDegreePart_eq_iff P k hwx.le 0).mp heq
      (⟨x, ∅⟩ : PlumbingCube V) (by simp [PlumbingCube.dimension])
    rw [PlumbingCube.characteristicWeight_mk, P.characteristicCubeWeight_empty] at h0
    have := h0 le_rfl; omega

/-- On every negative-definite plumbing, the degree-`0` lattice homology is nonzero. -/
theorem not_isZero_latticeChainHomology_zero (P : PlumbingGraph V) (h : P.IsNegativeDefinite)
    (k : P.characteristicVectors) : ¬ Limits.IsZero (P.latticeChainHomology k 0) := by
  intro hzero
  have hzero' : Limits.IsZero ((P.latticeChainComplex k).homology 0) := by
    rwa [← P.latticeChainHomology_def k 0]
  obtain ⟨x₀, hx₀⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight k
  let c0 : PlumbingChain V := Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1
  have hc0_mem : c0 ∈ PlumbingChain.degreePart V 0 :=
    PlumbingChain.single_mem_degreePart V ⟨x₀, ∅⟩ 1 (by simp [PlumbingCube.dimension])
  let T := (P.latticeChainComplex k).sc 0
  let z0 : T.X₂ := eqToHom (P.latticeChainComplex_X k 0).symm ⟨c0, hc0_mem⟩
  have hg0 : T.g z0 = 0 := by
    change (P.latticeChainComplex k).d 0 ((ComplexShape.down ℕ).next 0) z0 = 0
    have hrel : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
      simp [ComplexShape.down_Rel]
    rw [HomologicalComplex.shape _ _ _ hrel]; rfl
  let cyc0 : T.cycles := shortComplex_mkCycle T z0 hg0
  have hpi0 : T.homologyπ cyc0 = 0 := by
    have hid : 𝟙 T.homology = 0 := (Limits.IsZero.iff_id_eq_zero T.homology).mp hzero'
    have h1 := congrArg (fun f => f (T.homologyπ cyc0)) hid
    simpa using h1
  obtain ⟨y, hy⟩ := (shortComplex_homologyπ_eq_zero_iff T cyc0).mp hpi0
  rw [shortComplex_iCycles_mkCycle] at hy
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  have hcomp : ∀ (p : ℕ) (hp : p = 1),
      eqToHom (congrArg (P.latticeChainComplex k).X hp) ≫ (P.latticeChainComplex k).d 1 0 =
        (P.latticeChainComplex k).d p 0 := by
    rintro _ rfl; simp
  let y' : (P.latticeChainComplex k).X ((ComplexShape.down ℕ).prev 0) := y
  let y1 : (P.latticeChainComplex k).X 1 := eqToHom (congrArg (P.latticeChainComplex k).X hprev) y'
  have hd_eq : (P.latticeChainComplex k).d 1 0 y1 = z0 := by
    have h := congrArg (fun f => f y') (hcomp _ hprev)
    rw [CategoryTheory.comp_apply] at h
    exact h.trans hy
  have hmem_range : c0 ∈ LinearMap.range (P.latticeDifferential k) := by
    let ySub : PlumbingChain.degreePart V (0 + 1) := eqToHom (P.latticeChainComplex_X k 1) y1
    refine ⟨ySub.1, ?_⟩
    have h1 : eqToHom (P.latticeChainComplex_X k 0) ((P.latticeChainComplex k).d 1 0 y1) =
        (⟨c0, hc0_mem⟩ : PlumbingChain.degreePart V 0) := by
      rw [hd_eq]
      simp only [z0, ← CategoryTheory.comp_apply, eqToHom_trans, eqToHom_refl, id_apply]
    rw [P.latticeChainComplex_d k 0] at h1
    have h2 : ModuleCat.ofHom (R := PlumbingCoefficient) (P.latticeDifferentialDegree k 0) ySub =
        (⟨c0, hc0_mem⟩ : PlumbingChain.degreePart V 0) := by
      simpa only [ySub, ← CategoryTheory.comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] using h1
    have h3 := congrArg Subtype.val h2
    simpa only [ConcreteCategory.hom_ofHom, P.latticeDifferentialDegree_apply] using h3
  have haug0 : P.latticeAugmentation k c0 = 0 :=
    P.latticeAugmentation_eq_zero_of_mem_range h k hmem_range
  have haug1 : P.latticeAugmentation k c0 = 1 := by
    rw [P.latticeAugmentation_single,
      P.latticeAugmentationCoefficient_of_directions_eq_empty k (C := ⟨x₀, ∅⟩) rfl]
    simp [hx₀]
  exact one_ne_zero (haug1.symm.trans haug0)

/-! ### Section 5: Concrete Non-Vacuity Witnesses on `A₂` and `E₈` -/

/-- The canonical characteristic vector of the `A₂` plumbing. -/
noncomputable abbrev a2CanonicalChar : a2Plumbing.characteristicVectors :=
  ⟨a2Plumbing.canonicalCharacteristic, a2Plumbing.isCharacteristicVector_canonicalCharacteristic⟩

/-- The canonical characteristic vector of the `E₈` plumbing. -/
noncomputable abbrev e8CanonicalChar : e8Plumbing.characteristicVectors :=
  ⟨e8Plumbing.canonicalCharacteristic, e8Plumbing.isCharacteristicVector_canonicalCharacteristic⟩

/-- The minimal canonical characteristic weight of the `A₂` plumbing is `0`. -/
theorem a2Plumbing_sInfCharacteristicWeight_canonical_eq_zero :
    a2Plumbing.sInfCharacteristicWeight a2CanonicalChar = 0 :=
  a2Plumbing.sInfCharacteristicWeight_canonical_eq_zero_of_weight_eq_neg_two
    a2Plumbing_isNegativeDefinite.intersectionForm_self_nonpos a2Plumbing_weight

/-- On the `A₂` plumbing with canonical characteristic vector, `x = 0` is the unique minimizer. -/
theorem a2Plumbing_characteristicWeight_canonical_eq_zero_iff (x : Fin 2 → ℤ) :
    a2Plumbing.characteristicWeight a2CanonicalChar x = 0 ↔ x = 0 :=
  a2Plumbing.characteristicWeight_canonical_eq_zero_iff_of_weight_eq_neg_two
    a2Plumbing_isNegativeDefinite a2Plumbing_weight x

/-- Concrete `A₂` witness: the sublevel Euler characteristic at the minimal weight level `0`
equals `1`. -/
theorem a2Plumbing_minimalWeightLevel_eulerChar :
    sublevelEulerChar a2Plumbing a2Plumbing_isNegativeDefinite a2CanonicalChar 0 = 1 := by
  rw [← a2Plumbing_sInfCharacteristicWeight_canonical_eq_zero]
  refine minimalWeightLevel_eulerChar_eq_one_of_unique_minimizer a2Plumbing
    a2Plumbing_isNegativeDefinite a2CanonicalChar 0 fun x => ?_
  rw [a2Plumbing_sInfCharacteristicWeight_canonical_eq_zero]
  exact a2Plumbing_characteristicWeight_canonical_eq_zero_iff x

private theorem weightIntervalGap_negTwo_negOne_of_sInf_eq_zero (P : PlumbingGraph V)
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors)
    (hsInf : P.sInfCharacteristicWeight k = 0) :
    WeightIntervalGap P k (-2) (-1) ∧
    IsIso (P.latticeWeightSublevelInclusion k (by norm_num : (-2 : ℤ) ≤ -1)) ∧
    (∀ q : ℕ, IsIso ((P.latticeWeightSublevelHomologyFunctor k q).map
      (homOfLE (by norm_num : (-2 : ℤ) ≤ -1)))) := by
  have hgap : WeightIntervalGap P k (-2) (-1) :=
    weightIntervalGap_of_lt_sInf P h k (by rw [hsInf]; norm_num)
  exact ⟨hgap,
    isIso_latticeWeightSublevelInclusion_of_gap P k (by norm_num) hgap,
    fun q => isIso_latticeWeightSublevelHomologyFunctor_map_of_gap P k (by norm_num) hgap q⟩

/-- Concrete `A₂` witness: the interval `[-2, -1]` satisfies `WeightIntervalGap`, making both the
chain-complex inclusion and every sublevel homology transition map isomorphisms. -/
theorem a2Plumbing_weightIntervalGap_negTwo_negOne :
    WeightIntervalGap a2Plumbing a2CanonicalChar (-2) (-1) ∧
    IsIso (a2Plumbing.latticeWeightSublevelInclusion a2CanonicalChar
      (by norm_num : (-2 : ℤ) ≤ -1)) ∧
    (∀ q : ℕ, IsIso ((a2Plumbing.latticeWeightSublevelHomologyFunctor a2CanonicalChar q).map
      (homOfLE (by norm_num : (-2 : ℤ) ≤ -1)))) :=
  weightIntervalGap_negTwo_negOne_of_sInf_eq_zero a2Plumbing a2Plumbing_isNegativeDefinite
    a2CanonicalChar a2Plumbing_sInfCharacteristicWeight_canonical_eq_zero

/-- Concrete `A₂` witness: explicit adjacent-level `U`-shift of the weight-normalized origin chain
from level `0` to level `1`, together with its augmentation `U`. -/
theorem a2Plumbing_weightNormalizedVertex_zero_shift :
    weightNormalizedVertex a2Plumbing a2CanonicalChar 1 0 =
      (Polynomial.X : PlumbingCoefficient) •
        weightNormalizedVertex a2Plumbing a2CanonicalChar 0 0 ∧
    a2Plumbing.latticeAugmentation a2CanonicalChar
      (weightNormalizedVertex a2Plumbing a2CanonicalChar 1 0) = Polynomial.X := by
  have h0 : a2Plumbing.characteristicWeight a2CanonicalChar 0 ≤ 0 := by
    rw [(a2Plumbing_characteristicWeight_canonical_eq_zero_iff 0).mpr rfl]
  refine ⟨weightNormalizedVertex_succ a2Plumbing a2CanonicalChar h0, ?_⟩
  rw [latticeAugmentation_weightNormalizedVertex a2Plumbing a2Plumbing_isNegativeDefinite
    a2CanonicalChar (h0.trans (by norm_num)), a2Plumbing_sInfCharacteristicWeight_canonical_eq_zero]
  simp

/-- Concrete `E₈` witness: the sublevel Euler characteristic at the minimal weight level `0`
equals `1`. -/
theorem e8Plumbing_minimalWeightLevel_eulerChar :
    sublevelEulerChar e8Plumbing e8Plumbing_isNegativeDefinite e8CanonicalChar 0 = 1 := by
  rw [← e8Plumbing_sInfCharacteristicWeight_canonical_eq_zero]
  refine minimalWeightLevel_eulerChar_eq_one_of_unique_minimizer e8Plumbing
    e8Plumbing_isNegativeDefinite e8CanonicalChar 0 fun x => ?_
  rw [e8Plumbing_sInfCharacteristicWeight_canonical_eq_zero]
  exact e8Plumbing_characteristicWeight_canonical_eq_zero_iff x

/-- Concrete `E₈` witness: the interval `[-2, -1]` satisfies `WeightIntervalGap`, making both the
chain-complex inclusion and every sublevel homology transition map isomorphisms. -/
theorem e8Plumbing_weightIntervalGap_negTwo_negOne :
    WeightIntervalGap e8Plumbing e8CanonicalChar (-2) (-1) ∧
    IsIso (e8Plumbing.latticeWeightSublevelInclusion e8CanonicalChar
      (by norm_num : (-2 : ℤ) ≤ -1)) ∧
    (∀ q : ℕ, IsIso ((e8Plumbing.latticeWeightSublevelHomologyFunctor e8CanonicalChar q).map
      (homOfLE (by norm_num : (-2 : ℤ) ≤ -1)))) :=
  weightIntervalGap_negTwo_negOne_of_sInf_eq_zero e8Plumbing e8Plumbing_isNegativeDefinite
    e8CanonicalChar e8Plumbing_sInfCharacteristicWeight_canonical_eq_zero

/- Concrete `E₈` witness: explicit adjacent-level `U`-shift of the weight-normalized origin chain
from level `0` to level `1`, and nonvanishing of both total and degree-`0` lattice homology on
`e8Plumbing`. -/
example :
    weightNormalizedVertex e8Plumbing e8CanonicalChar 1 0 =
      (Polynomial.X : PlumbingCoefficient) •
        weightNormalizedVertex e8Plumbing e8CanonicalChar 0 0 ∧
    ¬ Limits.IsZero (e8Plumbing.latticeHomology e8CanonicalChar) ∧
    ¬ Limits.IsZero (e8Plumbing.latticeChainHomology e8CanonicalChar 0) := by
  have h0 : e8Plumbing.characteristicWeight e8CanonicalChar 0 ≤ 0 := by
    rw [(e8Plumbing_characteristicWeight_canonical_eq_zero_iff 0).mpr rfl]
  exact ⟨weightNormalizedVertex_succ e8Plumbing e8CanonicalChar h0,
    e8Plumbing_not_isZero_latticeHomology e8CanonicalChar,
    not_isZero_latticeChainHomology_zero e8Plumbing e8Plumbing_isNegativeDefinite e8CanonicalChar⟩

end PaperLib.LowDimTopology.Plumbing
