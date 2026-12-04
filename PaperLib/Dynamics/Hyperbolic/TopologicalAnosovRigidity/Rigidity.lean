module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent
public import PaperLib.Meta.Megatheorem

import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalLeafIntersection
import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Covers
import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProductAssembly
import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.IndexConstancy
import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralConjugacy
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Covering.Clopen

/-!
# Aspherical Toral Rigidity, Franks–Manning–Hiraide Classification, and Codimension-One Elimination

This module declares the canonical aspherical toral rigidity megatheorem
(`PaperLib.Dynamics.nonempty_homeomorph_euclideanTorus_of_aspherical`), proves the
Franks–Manning–Hiraide toral topological Anosov classification theorem
(`PaperLib.Dynamics.franks_manning_hiraide_toral_anosov`) and the Franks–Newhouse–Hiraide
codimension-one global-product cover theorem
(`PaperLib.Dynamics.franks_newhouse_hiraide_codimensionOne_cover`) under standard Lean axioms, and
derives the five-way topological Anosov equivalence on Euclidean tori, closed aspherical manifold
classification (`@[megatheorem_corollary]`), codimension-one elimination, complete surface and
three-manifold uniform local product classification,
fundamental-group obstructions, and sphere obstructions on $S^2$ and $S^3$.

Unconditional toral universal-cover descent, codimension-one definitions and witnesses, and
low-dimensional rigidity live in
`PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent` and are publicly re-exported here.

## Main results

- `PaperLib.Dynamics.nonempty_homeomorph_euclideanTorus_of_aspherical`: canonical megatheorem for
  topological rigidity of closed aspherical $K(\mathbb{Z}^n, 1)$ manifolds.
- `PaperLib.Dynamics.franks_manning_hiraide_toral_anosov`,
  `PaperLib.Dynamics.franks_newhouse_hiraide_codimensionOne_cover`: Franks–Manning–Hiraide toral
  topological Anosov classification and Franks–Newhouse–Hiraide codimension-one global-product
  cover theorems (proved under standard Lean axioms).
- `PaperLib.Dynamics.isTopologicalAnosov_iff_isConjugateToLinearAnosov_torus`,
  `PaperLib.Dynamics.toral_topologicalAnosov_tfae`,
  `PaperLib.Dynamics.isTopologicalAnosov_iff_isConjugateToLinearAnosov_of_aspherical`,
  `PaperLib.Dynamics.isConjugateToLinearAnosov_of_globalProduct_cover`: five-way equivalence on
  Euclidean tori and classification on closed aspherical manifolds and arbitrary-split
  global-product covers.
- `PaperLib.Dynamics.HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov`,
  `PaperLib.Dynamics.hasUniformLocalProduct_two_iff_isConjugateToLinearAnosov`,
  `PaperLib.Dynamics.hasUniformLocalProduct_three_iff_isConjugateToLinearAnosov`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_finite_fundamentalGroup`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_simplyConnectedSpace`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_mul_ne_comm`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_sphere_two`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_sphere_three`: codimension-one elimination,
  complete surface and three-manifold classification, and fundamental-group and sphere obstructions.

## Implementation notes

- `\label{sec:tar-rigidity}`: aspherical toral rigidity, Franks–Manning–Hiraide and
  Franks–Newhouse–Hiraide classification theorems, and codimension-one obstructions.
- `\label{thm:tar-aspherical-toral-rigidity}`:
  `PaperLib.Dynamics.nonempty_homeomorph_euclideanTorus_of_aspherical`.
- `\label{thm:tar-franks-manning-hiraide}`:
  `PaperLib.Dynamics.franks_manning_hiraide_toral_anosov`.
- `\label{thm:tar-franks-newhouse-hiraide-cover}`:
  `PaperLib.Dynamics.franks_newhouse_hiraide_codimensionOne_cover`.
- `\label{thm:tar-five-way-and-aspherical}`:
  `PaperLib.Dynamics.isTopologicalAnosov_iff_isConjugateToLinearAnosov_torus`,
  `PaperLib.Dynamics.toral_topologicalAnosov_tfae`,
  `PaperLib.Dynamics.IsTopologicalAnosov.two_le_dim_of_homeomorph_euclideanTorus`,
  `PaperLib.Dynamics.IsTopologicalAnosov.dense_periodicPts_of_homeomorph_euclideanTorus`,
  `PaperLib.Dynamics.IsTopologicalAnosov.closure_periodicPts_of_homeomorph_euclideanTorus`,
  `PaperLib.Dynamics.isTopologicalAnosov_iff_isConjugateToLinearAnosov_of_aspherical`,
  `PaperLib.Dynamics.isConjugateToLinearAnosov_of_globalProduct_cover`.
- `\label{cor:tar-codim-one-obstructions}`:
  `PaperLib.Dynamics.HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov`,
  `PaperLib.Dynamics.HasCodimensionOneUniformLocalProduct.nonempty_homeomorph_euclideanTorus`,
  `PaperLib.Dynamics.HasCodimensionOneUniformLocalProduct.hasFreeAbelianFundamentalGroup`,
  `PaperLib.Dynamics.HasCodimensionOneUniformLocalProduct.closure_periodicPts`,
  `PaperLib.Dynamics.HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two`,
  `PaperLib.Dynamics.HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three`,
  `PaperLib.Dynamics.hasUniformLocalProduct_two_iff_isConjugateToLinearAnosov`,
  `PaperLib.Dynamics.hasUniformLocalProduct_three_iff_isConjugateToLinearAnosov`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_finite_fundamentalGroup`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_simplyConnectedSpace`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_mul_ne_comm`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_two_of_finite_fundamentalGroup`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_three_of_finite_fundamentalGroup`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_two_of_simplyConnectedSpace`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_three_of_simplyConnectedSpace`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_two_of_mul_ne_comm`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_three_of_mul_ne_comm`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_sphere_two`,
  `PaperLib.Dynamics.not_hasUniformLocalProduct_sphere_three`.

## References

- F. Waldhausen, "On irreducible 3-manifolds which are sufficiently large",
  *Ann. of Math.* (2) **87** (1968), 56–88, doi:10.2307/1970594.
- W. C. Hsiang and C. T. C. Wall, "On Homotopy Tori II",
  *Bull. London Math. Soc.* **1** (1969), 341–342, doi:10.1112/blms/1.3.341.
- C. T. C. Wall, *Surgery on Compact Manifolds*, London Math. Soc. Monographs 1, Academic Press
  (1970); 2nd ed. *Math. Surveys Monogr.* **69**, Amer. Math. Soc. (1999), doi:10.1090/surv/069.
- M. H. Freedman and F. Quinn, *Topology of 4-Manifolds*, Princeton Math. Series **39**,
  Princeton Univ. Press (1990), doi:10.1515/9781400861064.
- J. M. Franks, "Anosov Diffeomorphisms on Tori", *Trans. Amer. Math. Soc.* **145** (1969),
  117–124, doi:10.1090/s0002-9947-1969-0253352-7.
- J. M. Franks, "Anosov diffeomorphisms", *Proc. Symp. Pure Math.* **14** (1970), 61–93,
  doi:10.1090/pspum/014/0271990.
- S. E. Newhouse, "On Codimension One Anosov Diffeomorphisms", *Amer. J. Math.* **92** (1970),
  761–770, doi:10.2307/2373372.
- A. Manning, "There are No New Anosov Diffeomorphisms on Tori", *Amer. J. Math.* **96** (1974),
  422–429, doi:10.2307/2373551.
- K. Hiraide, "Expansive homeomorphisms with the pseudo-orbit tracing property of $n$-tori",
  *J. Math. Soc. Japan* **41** (1989), 357–389, doi:10.2969/jmsj/04130357.
- K. Hiraide, "Expansive homeomorphisms of compact surfaces are pseudo-Anosov",
  *Osaka J. Math.* **27** (1990), 117–162, doi:10.18910/7949.
- N. Aoki and K. Hiraide, *Topological Theory of Dynamical Systems: Recent Advances*,
  North-Holland Math. Library **52**, Amsterdam (1994).
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge Univ. Press (1995), doi:10.1017/cbo9780511809187.
- G. Perelman, "The entropy formula for the Ricci flow and its geometric applications",
  arXiv:math/0211159 (2002); "Ricci flow with surgery on three-manifolds",
  arXiv:math/0303109 (2003).
-/

public section

universe u

namespace PaperLib.Dynamics

open _root_.Dynamics Function Metric Set Topology

/-! ### 4. Aspherical toral rigidity megatheorem and unconditional classification theorems -/

section CanonicalMegatheorems

/-- **Aspherical Toral Rigidity Theorem** (Radó, Waldhausen–Perelman, Freedman–Quinn,
Hsiang–Wall, Wall): every compact, connected, Hausdorff topological `n`-manifold `M : Type u`
without boundary admitting a contractible universal cover
(`TopologicalSpace.AdmitsContractibleUniversalCover M`) and having free abelian fundamental group
of rank `n` (`TopologicalSpace.HasFreeAbelianFundamentalGroup n M`) is homeomorphic to the
`n`-dimensional Euclidean torus `EuclideanTorus n`.

This unifies the classical topological rigidity of closed aspherical `K(ℤ^n, 1)` manifolds across
all dimensions: `n = 0` (proved unconditionally in `nonempty_homeomorph_euclideanTorus_zero`),
`n = 1` (classification of closed 1-manifolds), `n = 2` (Radó's classification of closed
surfaces), `n = 3` (Waldhausen, *Ann. of Math.* (2) 87 (1968), 56–88, together with Perelman's
geometrization/Poincaré resolution), `n = 4` (Freedman–Quinn, *Topology of 4-Manifolds*,
Princeton Math. Series 39 (1990)), and `n ≥ 5` (Hsiang–Wall, *Bull. London Math. Soc.* 1 (1969),
341–342; Wall, *Surgery on Compact Manifolds* (1970/1999)). -/
megatheorem nonempty_homeomorph_euclideanTorus_of_aspherical (n : ℕ) (M : Type u)
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M) :
    Nonempty (M ≃ₜ EuclideanTorus n)

/-- **Franks–Manning–Hiraide Toral Topological Anosov Classification Theorem**: for every integer
`n ≥ 1`, every compact metric space `M : Type u` homeomorphic to `EuclideanTorus n`, and every
topological Anosov homeomorphism `f : M ≃ₜ M` (`IsTopologicalAnosov f`), `f` is topologically
conjugate to a linear Anosov toral automorphism in dimension `n`
(`IsConjugateToLinearAnosov n f`).

Proved for smooth Anosov diffeomorphisms on tori by Franks (*Trans. Amer. Math. Soc.* 145 (1969),
117–124; *Proc. Symp. Pure Math.* 14 (1970), 61–93) and Manning (*Amer. J. Math.* 96 (1974),
422–429), and extended to all topological Anosov homeomorphisms (two-sided expansive with the
two-sided shadowing property) on `n`-tori by Hiraide (*J. Math. Soc. Japan* 41 (1989), 357–389).
The boundary case `n = 1` is vacuously satisfied and proved unconditionally in
`isTopologicalAnosov_iff_isConjugateToLinearAnosov_one`. -/
theorem franks_manning_hiraide_toral_anosov {n : ℕ} (hn : 1 ≤ n) {M : Type u}
    [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) :
    IsConjugateToLinearAnosov n f :=
  franks_manning_hiraide_toral_anosov_proof hn he hf

/-- **Franks–Newhouse–Hiraide Codimension-One Global-Product Cover Theorem**: for every integer
`n ≥ 2`, every compact connected metric topological `n`-manifold `M : Type u` without boundary, and
every homeomorphism `f : M ≃ₜ M` satisfying codimension-one uniform local product structure in
dimension `n` (`HasCodimensionOneUniformLocalProduct n f`), `f` admits a codimension-one
global-product cover of rank `n` (`AdmitsCodimensionOneGlobalProductCover n f`): a covering map
`P : X → M` with deck transformation group isomorphic to `Multiplicative (Fin n → ℤ)` and a lifted
homeomorphism `f̃ : X ≃ₜ X` (`P ∘ f̃ = f ∘ P`) having global product structure of split
`(r, n - r)` with `r ∈ {1, n - 1}`.

Established for smooth codimension-one Anosov diffeomorphisms by Franks (*Proc. Symp. Pure Math.*
14 (1970), 61–93) and Newhouse (*Amer. J. Math.* 92 (1970), 761–770), and extended to topological
homeomorphisms with codimension-one uniform local product structure via foliation/leaf-space
analysis by Hiraide (*Osaka J. Math.* 27 (1990), 117–162; *Ergodic Theory Dynam. Systems* 21
(2001), 801–806). -/
theorem franks_newhouse_hiraide_codimensionOne_cover {n : ℕ} (hn : 2 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    AdmitsCodimensionOneGlobalProductCover n f := by
  refine admitsCodimensionOneGlobalProductCover_of_global_inter ?_ hn hf
  intro _ hn' _ _ _ _ _ _ _ _ _ _ _ _ hP _ hr₁ hP_lip hP_lift hP_loc_iso hdeck_iso hdeck_sep
    _ hhyp hsplit _ hsem _ _ _ hlam hε hr₀ hcon_s hcon_u hpos hh hinc
  exact global_leaf_intersection hn' hP hr₁ hP_lip hP_lift hP_loc_iso hdeck_iso hdeck_sep hhyp
    hsplit hsem hlam hε hr₀ hcon_s hcon_u hpos hh hinc

-- Joint non-vacuity and universe-polymorphic satisfiability witness (under standard Lean axioms):
-- `ULift.{u} (EuclideanTorus 2)` satisfies all hypotheses of
-- `nonempty_homeomorph_euclideanTorus_of_aspherical` in any universe `Type u`.
private theorem exists_aspherical_toral_rigidity_witness :
    ∃ (n : ℕ) (_ : 1 ≤ n) (M : Type u) (_ : TopologicalSpace M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M),
      Nontrivial M ∧
        TopologicalSpace.AdmitsContractibleUniversalCover M ∧
        TopologicalSpace.HasFreeAbelianFundamentalGroup n M := by
  let e : ULift.{u} (EuclideanTorus 2) ≃ₜ EuclideanTorus 2 := Homeomorph.ulift
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ULift.{u} (EuclideanTorus 2)) :=
    e.symm.chartedSpace
  have : PathConnectedSpace (ULift.{u} (EuclideanTorus 2)) := e.symm.pathConnectedSpace
  refine ⟨2, by norm_num, ULift.{u} (EuclideanTorus 2), inferInstance, e.symm.compactSpace,
    inferInstance, inferInstance, inferInstance, e.symm.injective.nontrivial, ?_, ?_⟩
  · exact (admitsContractibleUniversalCover_euclideanTorus 2).of_homeomorph e.symm
  · exact (hasFreeAbelianFundamentalGroup_euclideanTorus 2).of_homeomorph e.symm

-- Joint hypothesis-sharpness witness (under standard Lean axioms): dropping `hfg` on the
-- compact connected Hausdorff 2-manifold `S²` allows non-homeomorphism to `EuclideanTorus 2`.
private theorem not_hasFreeAbelianFundamentalGroup_sphere_two_witness :
    CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ TopologicalSpace.HasFreeAbelianFundamentalGroup 2
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by norm_num)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun hfg ↦ ?_⟩
  obtain ⟨-, hπ⟩ := TopologicalSpace.hasFreeAbelianFundamentalGroup_iff.mp hfg
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  obtain ⟨e⟩ := hπ x₀
  have : Subsingleton (Multiplicative (Fin 2 → ℤ)) := e.symm.injective.subsingleton
  have hne : Multiplicative.ofAdd (fun _ : Fin 2 ↦ (0 : ℤ)) ≠
      Multiplicative.ofAdd (fun _ : Fin 2 ↦ (1 : ℤ)) := fun heq ↦ by
    have hc := congrFun (Multiplicative.ofAdd.injective heq) 0
    omega
  exact hne (Subsingleton.elim _ _)

end CanonicalMegatheorems

/-! ### 5. Five-way equivalence on Euclidean tori and closed aspherical classification -/

section FiveWayAndAsphericalClassification

/-- **Toral Topological Anosov Classification Equivalence**: for every integer `n ≥ 1`, every
compact metric space `M` homeomorphic to `EuclideanTorus n`, and every homeomorphism `f : M ≃ₜ M`,
`f` is topological Anosov if and only if `f` is topologically conjugate to a linear Anosov toral
automorphism in dimension `n`. -/
theorem isTopologicalAnosov_iff_isConjugateToLinearAnosov_torus {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    (f : M ≃ₜ M) :
    IsTopologicalAnosov f ↔ IsConjugateToLinearAnosov n f :=
  ⟨franks_manning_hiraide_toral_anosov hn he, IsConjugateToLinearAnosov.isTopologicalAnosov⟩

/-- **Five-Way Topological Anosov Equivalence on Euclidean Tori**: for every `n ≥ 1`, every compact
metric space `M` homeomorphic to `EuclideanTorus n`, and every `f : M ≃ₜ M`, the following five
conditions are equivalent:
1. `IsConjugateToLinearAnosov n f`;
2. `IsTopologicalAnosov f`;
3. `IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f`;
4. `IsTwoSidedExpansive f ∧ localProductSingularSet n f = ∅`;
5. `HasUniformLocalProduct n f`. -/
theorem toral_topologicalAnosov_tfae {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    (f : M ≃ₜ M) :
    [IsConjugateToLinearAnosov n f,
      IsTopologicalAnosov f,
      IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f,
      IsTwoSidedExpansive f ∧ localProductSingularSet n f = ∅,
      HasUniformLocalProduct n f].TFAE := by
  tfae_have 1 → 5 := IsConjugateToLinearAnosov.hasUniformLocalProduct
  tfae_have 4 ↔ 5 :=
    ⟨fun ⟨hexp, hsing⟩ ↦
      (hexp.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing,
      fun h ↦ ⟨h.2.1,
        (h.2.1.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mp h⟩⟩
  tfae_have 5 → 2 := HasUniformLocalProduct.isTopologicalAnosov
  tfae_have 2 ↔ 3 := isTopologicalAnosov_iff_hasCanonicalCoordinates
  tfae_have 2 → 1 := franks_manning_hiraide_toral_anosov hn he
  tfae_finish

/-- Any topological Anosov homeomorphism on a compact metric space homeomorphic to
`EuclideanTorus n` (`n ≥ 1`) forces `2 ≤ n`. -/
theorem IsTopologicalAnosov.two_le_dim_of_homeomorph_euclideanTorus {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) : 2 ≤ n :=
  (franks_manning_hiraide_toral_anosov hn he hf).two_le_dim

/-- Any topological Anosov homeomorphism on a compact metric space homeomorphic to
`EuclideanTorus n` (`n ≥ 1`) has dense periodic points `Dense (Function.periodicPts ⇑f)`. -/
theorem IsTopologicalAnosov.dense_periodicPts_of_homeomorph_euclideanTorus {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) : Dense (Function.periodicPts ⇑f) :=
  (franks_manning_hiraide_toral_anosov hn he hf).dense_periodicPts

/-- Any topological Anosov homeomorphism on a compact metric space homeomorphic to
`EuclideanTorus n` (`n ≥ 1`) satisfies `closure (Function.periodicPts ⇑f) = Set.univ`. -/
theorem IsTopologicalAnosov.closure_periodicPts_of_homeomorph_euclideanTorus {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) :
    closure (Function.periodicPts ⇑f) = Set.univ :=
  (franks_manning_hiraide_toral_anosov hn he hf).closure_periodicPts

/-- **Closed Aspherical Topological Anosov Classification**: on a compact connected metric
topological `n`-manifold `M` (`n ≥ 1`) without boundary admitting a contractible universal cover
and free abelian `π₁` of rank `n`, a homeomorphism `f : M ≃ₜ M` is topological Anosov if and only
if `f` is topologically conjugate to a linear Anosov toral automorphism in dimension `n`. -/
@[megatheorem_corollary]
theorem isTopologicalAnosov_iff_isConjugateToLinearAnosov_of_aspherical {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M) (f : M ≃ₜ M) :
    IsTopologicalAnosov f ↔ IsConjugateToLinearAnosov n f :=
  ⟨franks_manning_hiraide_toral_anosov hn
      (nonempty_homeomorph_euclideanTorus_of_aspherical n M hcov hfg),
    IsConjugateToLinearAnosov.isTopologicalAnosov⟩

/-- **Global-Product Cover Rigidity**: if `f : M ≃ₜ M` is a topological Anosov homeomorphism on a
compact connected metric topological `n`-manifold `M` (`n ≥ 1`) without boundary, and `P : X → M`
is a covering map from a nonempty metric space `X` with `deck P ≃* Multiplicative (Fin n → ℤ)`
carrying some homeomorphism `f̃ : X ≃ₜ X` with global product structure of split `(r, v)`, then `f`
is topologically conjugate to a linear Anosov toral automorphism in dimension `n`, `M ≃ₜ 𝕋^n`,
`2 ≤ n`, and `closure (Function.periodicPts ⇑f) = Set.univ`. -/
@[megatheorem_corollary]
theorem isConjugateToLinearAnosov_of_globalProduct_cover {n r v : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M} (hf : IsTopologicalAnosov f)
    {X : Type*} [MetricSpace X] [Nonempty X] {P : X → M} (hP : IsCoveringMap P)
    (hdeck : Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)))
    {ftilde : X ≃ₜ X} (hglob : HasGlobalProductSplit r v ftilde) :
    IsConjugateToLinearAnosov n f ∧ Nonempty (M ≃ₜ EuclideanTorus n) ∧
      2 ≤ n ∧ closure (Function.periodicPts ⇑f) = Set.univ := by
  have hsurj : Function.Surjective P := IsCoveringMap.surjective hP
  have hcov : TopologicalSpace.AdmitsContractibleUniversalCover M :=
    hglob.admitsContractibleUniversalCover hP hsurj
  have hU := hglob.isUniversalCoveringMap hP hsurj
  have hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M :=
    hU.hasFreeAbelianFundamentalGroup_iff.mpr hdeck
  have he := nonempty_homeomorph_euclideanTorus_of_aspherical n M hcov hfg
  have hconj := franks_manning_hiraide_toral_anosov hn he hf
  exact ⟨hconj, he, hconj.two_le_dim, hconj.closure_periodicPts⟩

end FiveWayAndAsphericalClassification

/-! ### 6. Codimension-one elimination, surface/3-manifold classification, and π₁ obstructions -/

section CodimensionOneAndObstructions

/-- **Codimension-One Elimination Theorem**: every homeomorphism `f : M ≃ₜ M` with codimension-one
uniform local product structure in dimension `n ≥ 2` on a compact connected metric topological
`n`-manifold without boundary is topologically conjugate to a linear Anosov toral automorphism in
dimension `n`. -/
@[megatheorem_corollary]
theorem HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    IsConjugateToLinearAnosov n f := by
  obtain ⟨r, -, -, X, mX, hneX, P, ftilde, hP, -, hglob, hdeck⟩ :=
    franks_newhouse_hiraide_codimensionOne_cover hn hf
  let : MetricSpace X := mX; have : Nonempty X := hneX
  exact (isConjugateToLinearAnosov_of_globalProduct_cover (by omega)
    hf.isTopologicalAnosov hP hdeck hglob).1

/-- Codimension-one uniform local product structure in dimension `n ≥ 2` on a compact connected
metric topological `n`-manifold `M` without boundary forces `M` to be homeomorphic to
`EuclideanTorus n`. -/
@[megatheorem_corollary]
theorem HasCodimensionOneUniformLocalProduct.nonempty_homeomorph_euclideanTorus
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    Nonempty (M ≃ₜ EuclideanTorus n) :=
  (HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov hn
    hf).nonempty_homeomorph_euclideanTorus

/-- Codimension-one uniform local product structure in dimension `n ≥ 2` on a compact connected
metric topological `n`-manifold `M` without boundary forces `M` to have free abelian fundamental
group of rank `n`. -/
theorem HasCodimensionOneUniformLocalProduct.hasFreeAbelianFundamentalGroup
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    TopologicalSpace.HasFreeAbelianFundamentalGroup n M := by
  obtain ⟨r, -, -, X, mX, hneX, P, ftilde, hP, -, hglob, hdeck⟩ :=
    franks_newhouse_hiraide_codimensionOne_cover hn hf
  let : MetricSpace X := mX; have : Nonempty X := hneX
  exact (hglob.isUniversalCoveringMap hP
    (IsCoveringMap.surjective hP)).hasFreeAbelianFundamentalGroup_iff.mpr hdeck

/-- Codimension-one uniform local product structure in dimension `n ≥ 2` on a compact connected
metric topological `n`-manifold without boundary forces dense periodic points
`closure (Function.periodicPts ⇑f) = Set.univ`. -/
@[megatheorem_corollary]
theorem HasCodimensionOneUniformLocalProduct.closure_periodicPts
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    closure (Function.periodicPts ⇑f) = Set.univ :=
  (HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov hn hf).closure_periodicPts

/-- On a compact connected metric space, `2`-dimensional uniform local product structure implies
codimension-one uniform local product structure in dimension `2` (forcing index `r = 1`). -/
theorem HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two
    {M : Type*} [MetricSpace M] [CompactSpace M] [ConnectedSpace M] {f : M ≃ₜ M}
    (hf : HasUniformLocalProduct 2 f) : HasCodimensionOneUniformLocalProduct 2 f := by
  obtain ⟨r, hr_le, -, hr_idx⟩ := hf.exists_hasUniformLocalProductIndex_of_connectedSpace
  have hr0 : r ≠ 0 := fun h0 ↦ not_hasUniformLocalProductIndex_zero (by omega) f (h0 ▸ hr_idx)
  have hr2 : r ≠ 2 := fun h2 ↦ not_hasUniformLocalProductIndex_self (by omega) f (h2 ▸ hr_idx)
  have hr1 : r = 1 := by omega
  exact ⟨by norm_num, Or.inl (hr1 ▸ hr_idx)⟩

/-- On a compact connected metric space, `3`-dimensional uniform local product structure implies
codimension-one uniform local product structure in dimension `3` (forcing `r ∈ {1, 2}`). -/
theorem HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three
    {M : Type*} [MetricSpace M] [CompactSpace M] [ConnectedSpace M] {f : M ≃ₜ M}
    (hf : HasUniformLocalProduct 3 f) : HasCodimensionOneUniformLocalProduct 3 f := by
  obtain ⟨r, hr_le, -, hr_idx⟩ := hf.exists_hasUniformLocalProductIndex_of_connectedSpace
  have hr0 : r ≠ 0 := fun h0 ↦ not_hasUniformLocalProductIndex_zero (by omega) f (h0 ▸ hr_idx)
  have hr3 : r ≠ 3 := fun h3 ↦ not_hasUniformLocalProductIndex_self (by omega) f (h3 ▸ hr_idx)
  rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
  · exact ⟨by norm_num, Or.inl hr_idx⟩
  · exact ⟨by norm_num, Or.inr hr_idx⟩

/-- **Complete Surface Uniform Local Product Classification (`n = 2`)**: on a compact connected
metric topological `2`-manifold `M` without boundary, `f : M ≃ₜ M` has `2`-dimensional uniform
local product structure if and only if `f` is topologically conjugate to a linear Anosov toral
automorphism in dimension `2`. -/
@[megatheorem_corollary]
theorem hasUniformLocalProduct_two_iff_isConjugateToLinearAnosov
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (f : M ≃ₜ M) :
    HasUniformLocalProduct 2 f ↔ IsConjugateToLinearAnosov 2 f :=
  ⟨fun hf ↦ HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov (by norm_num)
      (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two hf),
    IsConjugateToLinearAnosov.hasUniformLocalProduct⟩

/-- **Complete Three-Manifold Uniform Local Product Classification (`n = 3`)**: on a compact
connected metric topological `3`-manifold `M` without boundary, `f : M ≃ₜ M` has `3`-dimensional
uniform local product structure if and only if `f` is topologically conjugate to a linear Anosov
toral automorphism in dimension `3`. -/
@[megatheorem_corollary]
theorem hasUniformLocalProduct_three_iff_isConjugateToLinearAnosov
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (f : M ≃ₜ M) :
    HasUniformLocalProduct 3 f ↔ IsConjugateToLinearAnosov 3 f :=
  ⟨fun hf ↦ HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov (by norm_num)
      (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three hf),
    IsConjugateToLinearAnosov.hasUniformLocalProduct⟩

private lemma infinite_multiplicative_pi_int {n : ℕ} (hn : 1 ≤ n) :
    Infinite (Multiplicative (Fin n → ℤ)) := by
  refine Infinite.of_injective (fun k : ℤ ↦ Multiplicative.ofAdd (fun _ : Fin n ↦ k)) ?_
  intro a b hab
  exact congrFun (Multiplicative.ofAdd.injective hab) ⟨0, hn⟩

/-- **Finite Fundamental-Group Obstruction**: no compact connected metric topological `n`-manifold
`M` without boundary (`n ≥ 2`) with finite fundamental group at some basepoint `x₀ : M` admits a
homeomorphism with codimension-one uniform local product structure in dimension `n`. -/
theorem not_hasCodimensionOneUniformLocalProduct_of_finite_fundamentalGroup
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {x₀ : M}
    (hfin : Finite (FundamentalGroup M x₀)) (f : M ≃ₜ M) :
    ¬ HasCodimensionOneUniformLocalProduct n f := by
  intro hf
  obtain ⟨-, hπ⟩ := HasCodimensionOneUniformLocalProduct.hasFreeAbelianFundamentalGroup hn hf
  obtain ⟨e⟩ := hπ x₀
  have : Infinite (Multiplicative (Fin n → ℤ)) := infinite_multiplicative_pi_int (by omega)
  have : Infinite (FundamentalGroup M x₀) := Infinite.of_injective _ e.symm.injective
  exact not_finite (FundamentalGroup M x₀)

/-- **Simply Connected Obstruction**: no compact simply connected metric topological `n`-manifold
`M` without boundary (`n ≥ 2`) admits a homeomorphism with codimension-one uniform local product
structure in dimension `n`. -/
theorem not_hasCodimensionOneUniformLocalProduct_of_simplyConnectedSpace
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M ≃ₜ M) :
    ¬ HasCodimensionOneUniformLocalProduct n f := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact not_hasCodimensionOneUniformLocalProduct_of_finite_fundamentalGroup hn (x₀ := x₀)
    inferInstance f

/-- **Non-Abelian Fundamental-Group Obstruction**: no compact connected metric topological
`n`-manifold `M` without boundary (`n ≥ 2`) whose fundamental group at some basepoint `x₀ : M`
contains non-commuting elements `g₁ * g₂ ≠ g₂ * g₁` admits a homeomorphism with codimension-one
uniform local product structure in dimension `n`. -/
theorem not_hasCodimensionOneUniformLocalProduct_of_mul_ne_comm
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {x₀ : M} {g₁ g₂ : FundamentalGroup M x₀}
    (hnc : g₁ * g₂ ≠ g₂ * g₁) (f : M ≃ₜ M) :
    ¬ HasCodimensionOneUniformLocalProduct n f := by
  intro hf
  obtain ⟨-, hπ⟩ := HasCodimensionOneUniformLocalProduct.hasFreeAbelianFundamentalGroup hn hf
  obtain ⟨e⟩ := hπ x₀
  exact hnc (e.injective (by rw [map_mul, map_mul, mul_comm]))

/-- **Surface Finite-`π₁` Obstruction (`n = 2`)**: no compact connected metric topological
`2`-manifold without boundary with finite fundamental group admits a homeomorphism with
`2`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_two_of_finite_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {x₀ : M}
    (hfin : Finite (FundamentalGroup M x₀)) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 2 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_finite_fundamentalGroup (by norm_num) hfin
    f (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two hf)

/-- **Three-Manifold Finite-`π₁` Obstruction (`n = 3`)**: no compact connected metric topological
`3`-manifold without boundary with finite fundamental group admits a homeomorphism with
`3`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_three_of_finite_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x₀ : M}
    (hfin : Finite (FundamentalGroup M x₀)) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 3 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_finite_fundamentalGroup (by norm_num) hfin
    f (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three hf)

/-- **Surface Simply Connected Obstruction (`n = 2`)**: no compact simply connected metric
topological `2`-manifold without boundary admits a homeomorphism with `2`-dimensional uniform
local product structure. -/
theorem not_hasUniformLocalProduct_two_of_simplyConnectedSpace
    {M : Type u} [MetricSpace M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 2 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_simplyConnectedSpace (by norm_num) f
    (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two hf)

/-- **Three-Manifold Simply Connected Obstruction (`n = 3`)**: no compact simply connected metric
topological `3`-manifold without boundary admits a homeomorphism with `3`-dimensional uniform
local product structure. -/
theorem not_hasUniformLocalProduct_three_of_simplyConnectedSpace
    {M : Type u} [MetricSpace M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 3 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_simplyConnectedSpace (by norm_num) f
    (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three hf)

/-- **Surface Non-Abelian-`π₁` Obstruction (`n = 2`)**: no compact connected metric topological
`2`-manifold without boundary with non-abelian fundamental group admits a homeomorphism with
`2`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_two_of_mul_ne_comm
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {x₀ : M} {g₁ g₂ : FundamentalGroup M x₀}
    (hnc : g₁ * g₂ ≠ g₂ * g₁) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 2 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_mul_ne_comm (by norm_num) hnc f
    (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two hf)

/-- **Three-Manifold Non-Abelian-`π₁` Obstruction (`n = 3`)**: no compact connected metric
topological `3`-manifold without boundary with non-abelian fundamental group admits a homeomorphism
with `3`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_three_of_mul_ne_comm
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x₀ : M} {g₁ g₂ : FundamentalGroup M x₀}
    (hnc : g₁ * g₂ ≠ g₂ * g₁) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 3 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_mul_ne_comm (by norm_num) hnc f
    (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three hf)

/-- **Two-Sphere Obstruction**: no homeomorphism of the unit `2`-sphere
`S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` admits `2`-dimensional uniform local product
structure. -/
theorem not_hasUniformLocalProduct_sphere_two
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ HasUniformLocalProduct 2 f := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by norm_num)
  exact not_hasUniformLocalProduct_two_of_simplyConnectedSpace f

/-- **Three-Sphere Obstruction**: no homeomorphism of the unit `3`-sphere
`S³ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` admits `3`-dimensional uniform local product
structure. -/
theorem not_hasUniformLocalProduct_sphere_three
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ HasUniformLocalProduct 3 f := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by norm_num)
  exact not_hasUniformLocalProduct_three_of_simplyConnectedSpace f

end CodimensionOneAndObstructions

end PaperLib.Dynamics
