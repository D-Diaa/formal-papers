module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicMetric
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent

import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Covers
import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.LinearLift
import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.IndexConstancy
import PaperLib.Dynamics.Hyperbolic.TopologicalAnosovRigidity.Rigidity
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Covering.Clopen

/-!
# Companion Corollaries for Topological Anosov Rigidity and Hyperbolic Metrics

Under standard Lean axioms, companion and hyperbolic-metric descent lemmas together with
`@[megatheorem_corollary]`
consequences of the three canonical rigidity megatheorems in
`PaperLib.Dynamics.Hyperbolic.TopologicalAnosovRigidity.Rigidity`:

1. Under standard Lean axioms, companions: indexed uniform local product promotion, global-product
   inversion and
   nontrivial realization, hyperbolic-metric admissibility for toral automorphisms, conjugates,
   and uniform/codimension-one local product systems, explicit zero-dimensional toral homeomorphism
   `homeomorphEuclideanTorusZero`, one-dimensional hyperbolic-metric classification, and
   free-abelian fundamental-group descent from global-product covers.
2. Toral six-way TFAE (`toral_topologicalAnosov_six_tfae`), individual `_iff` characterizations,
   and `EuclideanTorus n` / `UnitAddTorus (Fin n)` specializations.
3. Closed aspherical $K(\mathbb{Z}^n, 1)$ manifold six-way TFAE, `_iff` characterizations,
   dimension bounds, periodic-point density, and global-product cover rigidity.
4. Codimension-one universal-cover and periodic-density corollaries, direct index-`1` and
   index-`(n - 1)` elimination, three-way surface and three-manifold TFAE equivalences, torsion
   and mismatched-rank `π₁` obstructions, codimension-one sphere obstructions on $S^n$ ($n \ge 2$),
   and empty singular-set obstructions on closed surfaces, three-manifolds, $S^2$, and $S^3$.

## Main declarations

- Under standard Lean axioms, companions:
  `PaperLib.Dynamics.HasUniformLocalProductIndex.isTopologicalAnosov`,
  `PaperLib.Dynamics.hasGlobalProductSplit_symm_iff`,
  `PaperLib.Dynamics.exists_nontrivial_hasGlobalProductSplit_of_one_le`,
  `PaperLib.Dynamics.IsEuclideanHyperbolicMatrixWith.finrank_left_le_sub_one`,
  `IsEuclideanHyperbolicMatrixWith.hasUniformLocalProductSplit_euclideanLinearHomeomorph`,
  `PaperLib.Dynamics.IsEuclideanHyperbolicMatrix.admitsHyperbolicMetric_toralAuto`,
  `PaperLib.Dynamics.IsConjugateToLinearAnosov.admitsHyperbolicMetric`,
  `PaperLib.Dynamics.HasUniformLocalProduct.admitsHyperbolicMetric`,
  `PaperLib.Dynamics.HasCodimensionOneUniformLocalProduct.admitsHyperbolicMetric`,
  `PaperLib.Dynamics.homeomorphEuclideanTorusZero`,
  `PaperLib.Dynamics.not_admitsHyperbolicMetric_of_homeomorph_euclideanTorus_one`,
  `PaperLib.Dynamics.admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_one`,
  `PaperLib.Dynamics.hasFreeAbelianFundamentalGroup_of_globalProduct_cover`.
- Toral & aspherical six-way equivalences: `PaperLib.Dynamics.toral_topologicalAnosov_six_tfae`,
  `PaperLib.Dynamics.admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_torus`,
  `PaperLib.Dynamics.aspherical_topologicalAnosov_tfae`,
  `PaperLib.Dynamics.nonempty_homeomorph_euclideanTorus_of_globalProduct_cover`,
  `PaperLib.Dynamics.isTopologicalAnosov_iff_isConjugateToLinearAnosov_euclideanTorus`,
  `PaperLib.Dynamics.isTopologicalAnosov_iff_isConjugateToLinearAnosov_unitAddTorus`.
- Codimension-one, surface/three-manifold, and obstruction corollaries:
  `PaperLib.Dynamics.HasCodimensionOneUniformLocalProduct.admitsEuclideanUniversalCover`,
  `PaperLib.Dynamics.HasUniformLocalProductIndex.isConjugateToLinearAnosov_of_index_one`,
  `PaperLib.Dynamics.HasUniformLocalProductIndex.isConjugateToLinearAnosov_of_index_sub_one`,
  `PaperLib.Dynamics.surface_uniformLocalProduct_tfae`,
  `PaperLib.Dynamics.threeManifold_uniformLocalProduct_tfae`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_torsion_fundamentalGroup`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_of_hasFreeAbelianFundamentalGroup_ne`,
  `PaperLib.Dynamics.not_hasCodimensionOneUniformLocalProduct_sphere`,
  `PaperLib.Dynamics.not_localProductSingularSet_sphere_two`,
  `PaperLib.Dynamics.not_localProductSingularSet_sphere_three`.
-/

public section

universe u

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. Companion and hyperbolic-metric descent lemmas (under standard Lean axioms) -/

section StandardAxiomsCompanions

/-- On a compact metric space, uniform local product structure of index `r` in dimension `n`
implies the topological Anosov property. -/
theorem HasUniformLocalProductIndex.isTopologicalAnosov {M : Type*} [MetricSpace M]
    [CompactSpace M] {n r : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProductIndex n r f) :
    IsTopologicalAnosov f :=
  hf.2.isTopologicalAnosov

/-- Inversion symmetry of `Dynamics.HasGlobalProductSplit`: `f⁻¹` has global product structure of
split `(u, r)` if and only if `f` has global product structure of split `(r, u)`. -/
theorem hasGlobalProductSplit_symm_iff {X : Type*} [MetricSpace X] {r u : ℕ} {f : X ≃ₜ X} :
    HasGlobalProductSplit u r f.symm ↔ HasGlobalProductSplit r u f :=
  ⟨fun h ↦ h.symm, HasGlobalProductSplit.symm⟩

/-- For every split `(r, u)` with `1 ≤ r + u`, there exists a nontrivial metric space carrying a
homeomorphism with global product structure of split `(r, u)` (realized by
`Dynamics.linearHyperbolicModel r u`). -/
theorem exists_nontrivial_hasGlobalProductSplit_of_one_le {r u : ℕ} (h : 1 ≤ r + u) :
    ∃ (X : Type) (_ : MetricSpace X), Nontrivial X ∧
      ∃ f : X ≃ₜ X, HasGlobalProductSplit r u f := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) := by
    by_cases hr : 0 < r
    · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      exact ⟨⟨(0, 0), (WithLp.toLp 2 (fun _ : Fin r ↦ (1 : ℝ)), 0), fun heq ↦ by
        have h0 := congrArg (fun p ↦ p.1.ofLp ⟨0, hr⟩) heq
        norm_num at h0⟩⟩
    · have hu : 0 < u := by omega
      exact ⟨⟨(0, 0), (0, WithLp.toLp 2 (fun _ : Fin u ↦ (1 : ℝ))), fun heq ↦ by
        have h0 := congrArg (fun p ↦ p.2.ofLp ⟨0, hu⟩) heq
        norm_num at h0⟩⟩
  exact ⟨EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u), inferInstance, hnt,
    linearHyperbolicModel r u, hasGlobalProductSplit_linearHyperbolicModel r u⟩

/-- The stable subspace of any Euclidean hyperbolic splitting in dimension `d` satisfies
`Module.finrank ℝ Fs ≤ d - 1`. -/
theorem IsEuclideanHyperbolicMatrixWith.finrank_left_le_sub_one {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    Module.finrank ℝ Fs ≤ d - 1 := by
  have hsum := h.finrank_add_finrank
  have hu := h.one_le_finrank_right
  omega

/-- For every Euclidean hyperbolic integer matrix `A ∈ M_d(ℤ)` with splitting `E_d = F^s ⊕ F^u`,
the Euclidean linear lift `widetilde{F}_A` satisfies uniform local product structure of split
`(finrank ℝ F^s, finrank ℝ F^u)`. -/
theorem IsEuclideanHyperbolicMatrixWith.hasUniformLocalProductSplit_euclideanLinearHomeomorph
    {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {C lam : ℝ} (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    HasUniformLocalProductSplit (Module.finrank ℝ Fs) (Module.finrank ℝ Fu)
      (euclideanLinearHomeomorph h.abs_det_eq_one) :=
  h.hasGlobalProductSplit_euclideanLinearHomeomorph.hasUniformLocalProductSplit

/-- Every unimodular hyperbolic toral automorphism `F_A : 𝕋^d ≃ₜ 𝕋^d` admits a compatible
hyperbolic metric. -/
theorem IsEuclideanHyperbolicMatrix.admitsHyperbolicMetric_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A) :
    AdmitsHyperbolicMetric (toralAuto h.abs_det_eq_one) :=
  h.isTopologicalAnosov_toralAuto.admitsHyperbolicMetric

/-- Every homeomorphism of a topological space topologically conjugate to a linear Anosov toral
automorphism admits a compatible hyperbolic metric. -/
theorem IsConjugateToLinearAnosov.admitsHyperbolicMetric {d : ℕ} {M : Type*} [TopologicalSpace M]
    {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) : AdmitsHyperbolicMetric f := by
  obtain ⟨A, hA, e, hconj⟩ := hf
  exact (admitsHyperbolicMetric_iff_of_homeomorph hconj).mpr
    (IsEuclideanHyperbolicMatrix.admitsHyperbolicMetric_toralAuto hA)

/-- On a compact metric space, `n`-dimensional uniform local product structure implies existence
of a compatible hyperbolic metric. -/
theorem HasUniformLocalProduct.admitsHyperbolicMetric {M : Type*} [MetricSpace M] [CompactSpace M]
    {n : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProduct n f) : AdmitsHyperbolicMetric f :=
  hf.isTopologicalAnosov.admitsHyperbolicMetric

/-- On a compact metric space, codimension-one uniform local product structure implies existence of
a compatible hyperbolic metric. -/
theorem HasCodimensionOneUniformLocalProduct.admitsHyperbolicMetric {M : Type*} [MetricSpace M]
    [CompactSpace M] {n : ℕ} {f : M ≃ₜ M} (hf : HasCodimensionOneUniformLocalProduct n f) :
    AdmitsHyperbolicMetric f :=
  hf.isTopologicalAnosov.admitsHyperbolicMetric

/-- Explicit homeomorphism `M ≃ₜ EuclideanTorus 0` for any connected topological `0`-manifold
without boundary. -/
@[expose] noncomputable def homeomorphEuclideanTorusZero (M : Type*) [TopologicalSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] : M ≃ₜ EuclideanTorus 0 where
  toFun _ := 0
  invFun _ := Classical.arbitrary M
  left_inv x := (subsingleton_of_chartedSpace_zero M).elim (Classical.arbitrary M) x
  right_inv y := Subsingleton.elim 0 y
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Definitional unfolding of `PaperLib.Dynamics.homeomorphEuclideanTorusZero`. -/
lemma homeomorphEuclideanTorusZero_def (M : Type*) [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    homeomorphEuclideanTorusZero M =
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ Classical.arbitrary M
        left_inv := fun x ↦ (subsingleton_of_chartedSpace_zero M).elim (Classical.arbitrary M) x
        right_inv := fun y ↦ Subsingleton.elim 0 y
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const } := rfl

/-- Evaluation of `PaperLib.Dynamics.homeomorphEuclideanTorusZero` at any point of `M`. -/
@[simp, grind =]
lemma homeomorphEuclideanTorusZero_apply (M : Type*) [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] (x : M) :
    homeomorphEuclideanTorusZero M x = 0 := rfl

/-- Evaluation of the inverse of `PaperLib.Dynamics.homeomorphEuclideanTorusZero` on
`EuclideanTorus 0`. -/
@[simp, grind =]
lemma homeomorphEuclideanTorusZero_symm_apply (M : Type*) [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] (y : EuclideanTorus 0) :
    (homeomorphEuclideanTorusZero M).symm y = Classical.arbitrary M := rfl

/-- No homeomorphism of a topological space homeomorphic to `EuclideanTorus 1` admits a compatible
hyperbolic metric. -/
theorem not_admitsHyperbolicMetric_of_homeomorph_euclideanTorus_one {M : Type*}
    [TopologicalSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus 1)) (f : M ≃ₜ M) :
    ¬ AdmitsHyperbolicMetric f := by
  obtain ⟨e⟩ := he
  let g : EuclideanTorus 1 ≃ₜ EuclideanTorus 1 := e.symm.trans (f.trans e)
  have hconj : Function.Semiconj e f g := fun x ↦ by
    dsimp only [g, Homeomorph.trans_apply]; rw [e.symm_apply_apply]
  intro hf
  exact not_admitsHyperbolicMetric_of_chartedSpace_one g
    ((admitsHyperbolicMetric_iff_of_homeomorph hconj).mp hf)

/-- Unconditional one-dimensional hyperbolic-metric classification: on any topological space
homeomorphic to `EuclideanTorus 1`, admitting a compatible hyperbolic metric is equivalent to being
topologically conjugate to a linear Anosov toral automorphism in dimension `1` (both being
unconditionally false). -/
theorem admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_one {M : Type*} [TopologicalSpace M]
    (he : Nonempty (M ≃ₜ EuclideanTorus 1)) (f : M ≃ₜ M) :
    AdmitsHyperbolicMetric f ↔ IsConjugateToLinearAnosov 1 f :=
  ⟨fun hf ↦ (not_admitsHyperbolicMetric_of_homeomorph_euclideanTorus_one he f hf).elim,
    fun hc ↦ (not_isConjugateToLinearAnosov_one f hc).elim⟩

/-- If `P : X → M` is a covering map from a nonempty metric space `X` onto a connected space `M`
with `deck P ≃* Multiplicative (Fin n → ℤ)` and `X` carries a homeomorphism with global product
structure of split `(r, v)`, then `M` has free abelian fundamental group of rank `n`. -/
theorem hasFreeAbelianFundamentalGroup_of_globalProduct_cover {n r v : ℕ}
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {X : Type*} [MetricSpace X] [Nonempty X] {P : X → M} (hP : IsCoveringMap P)
    (hdeck : Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)))
    {ftilde : X ≃ₜ X} (hglob : HasGlobalProductSplit r v ftilde) :
    TopologicalSpace.HasFreeAbelianFundamentalGroup n M :=
  (hglob.isUniversalCoveringMap hP
    (IsCoveringMap.surjective hP)).hasFreeAbelianFundamentalGroup_iff.mpr hdeck

end StandardAxiomsCompanions

/-! ### 2. Toral six-way equivalence and `EuclideanTorus` / `UnitAddTorus` specializations -/

section ToralSixWayAndSpecializations

/-- On a compact metric space homeomorphic to `EuclideanTorus n` (`n ≥ 1`), being two-sided
expansive with canonical coordinates is equivalent to being topologically conjugate to a linear
Anosov toral automorphism in dimension `n`. -/
theorem expansive_hasCanonicalCoordinates_iff_isConjugateToLinearAnosov_torus
    {n : ℕ} (hn : 1 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M]
    (he : Nonempty (M ≃ₜ EuclideanTorus n)) (f : M ≃ₜ M) :
    (IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f) ↔ IsConjugateToLinearAnosov n f :=
  isTopologicalAnosov_iff_hasCanonicalCoordinates.symm.trans
    (isTopologicalAnosov_iff_isConjugateToLinearAnosov_torus hn he f)

/-- On any topological space homeomorphic to `EuclideanTorus n` (`n ≥ 1`), admitting a compatible
hyperbolic metric is equivalent to being topologically conjugate to a linear Anosov toral
automorphism in dimension `n`. -/
theorem admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_torus {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n)) (f : M ≃ₜ M) :
    AdmitsHyperbolicMetric f ↔ IsConjugateToLinearAnosov n f := by
  obtain ⟨e⟩ := he
  let g : EuclideanTorus n ≃ₜ EuclideanTorus n := e.symm.trans (f.trans e)
  have hconj : Function.Semiconj e f g := fun x ↦ by
    dsimp only [g, Homeomorph.trans_apply]; rw [e.symm_apply_apply]
  rw [admitsHyperbolicMetric_iff_of_homeomorph hconj,
    isConjugateToLinearAnosov_iff_of_homeomorph hconj,
    ← isTopologicalAnosov_iff_admitsHyperbolicMetric]
  exact isTopologicalAnosov_iff_isConjugateToLinearAnosov_torus hn ⟨Homeomorph.refl _⟩ g

/-- On a compact metric space homeomorphic to `EuclideanTorus n` (`n ≥ 1`), `n`-dimensional uniform
local product structure is equivalent to topological conjugacy to a linear Anosov toral
automorphism in dimension `n`. -/
theorem hasUniformLocalProduct_iff_isConjugateToLinearAnosov_torus {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    (f : M ≃ₜ M) :
    HasUniformLocalProduct n f ↔ IsConjugateToLinearAnosov n f :=
  (toral_topologicalAnosov_tfae hn he f).out 5 1

/-- On a compact metric space homeomorphic to `EuclideanTorus n` (`n ≥ 1`), being two-sided
expansive with empty `n`-dimensional local-product singular set is equivalent to topological
conjugacy to a linear Anosov toral automorphism in dimension `n`. -/
theorem expansive_singularSet_eq_empty_iff_isConjugateToLinearAnosov_torus
    {n : ℕ} (hn : 1 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M]
    (he : Nonempty (M ≃ₜ EuclideanTorus n)) (f : M ≃ₜ M) :
    (IsTwoSidedExpansive f ∧ localProductSingularSet n f = ∅) ↔ IsConjugateToLinearAnosov n f :=
  (toral_topologicalAnosov_tfae hn he f).out 4 1

/-- **Six-Way Topological Anosov Equivalence on Euclidean Tori**: for every `n ≥ 1`, every compact
metric space `M` homeomorphic to `EuclideanTorus n`, and every `f : M ≃ₜ M`, the following six
conditions are pairwise equivalent:
1. `IsConjugateToLinearAnosov n f`;
2. `IsTopologicalAnosov f`;
3. `IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f`;
4. `IsTwoSidedExpansive f ∧ localProductSingularSet n f = ∅`;
5. `HasUniformLocalProduct n f`;
6. `AdmitsHyperbolicMetric f`. -/
theorem toral_topologicalAnosov_six_tfae {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] (he : Nonempty (M ≃ₜ EuclideanTorus n))
    (f : M ≃ₜ M) :
    [IsConjugateToLinearAnosov n f,
      IsTopologicalAnosov f,
      IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f,
      IsTwoSidedExpansive f ∧ localProductSingularSet n f = ∅,
      HasUniformLocalProduct n f,
      AdmitsHyperbolicMetric f].TFAE := by
  have h5 := toral_topologicalAnosov_tfae hn he f
  tfae_have 1 ↔ 2 := h5.out 1 2
  tfae_have 2 ↔ 3 := h5.out 2 3
  tfae_have 3 ↔ 4 := h5.out 3 4
  tfae_have 4 ↔ 5 := h5.out 4 5
  tfae_have 2 ↔ 6 := isTopologicalAnosov_iff_admitsHyperbolicMetric
  tfae_finish

/-- On `EuclideanTorus n` (`n ≥ 1`), a homeomorphism `f` is topological Anosov if and only if it is
topologically conjugate to a linear Anosov toral automorphism in dimension `n`. -/
theorem isTopologicalAnosov_iff_isConjugateToLinearAnosov_euclideanTorus {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanTorus n ≃ₜ EuclideanTorus n) :
    IsTopologicalAnosov f ↔ IsConjugateToLinearAnosov n f :=
  isTopologicalAnosov_iff_isConjugateToLinearAnosov_torus hn ⟨Homeomorph.refl _⟩ f

/-- On `EuclideanTorus n` (`n ≥ 1`), a homeomorphism `f` admits a compatible hyperbolic metric if
and only if it is topologically conjugate to a linear Anosov toral automorphism in dimension `n`. -/
theorem admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_euclideanTorus {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanTorus n ≃ₜ EuclideanTorus n) :
    AdmitsHyperbolicMetric f ↔ IsConjugateToLinearAnosov n f :=
  admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_torus hn ⟨Homeomorph.refl _⟩ f

/-- On `EuclideanTorus n` (`n ≥ 1`), a homeomorphism `f` has `n`-dimensional uniform local product
structure if and only if it is topologically conjugate to a linear Anosov toral automorphism in
dimension `n`. -/
theorem hasUniformLocalProduct_iff_isConjugateToLinearAnosov_euclideanTorus {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanTorus n ≃ₜ EuclideanTorus n) :
    HasUniformLocalProduct n f ↔ IsConjugateToLinearAnosov n f :=
  hasUniformLocalProduct_iff_isConjugateToLinearAnosov_torus hn ⟨Homeomorph.refl _⟩ f

/-- On `UnitAddTorus (Fin n)` (`n ≥ 1`), a homeomorphism `f` is topological Anosov if and only if
it is topologically conjugate to a linear Anosov toral automorphism in dimension `n`. -/
theorem isTopologicalAnosov_iff_isConjugateToLinearAnosov_unitAddTorus {n : ℕ} (hn : 1 ≤ n)
    (f : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n)) :
    IsTopologicalAnosov f ↔ IsConjugateToLinearAnosov n f :=
  isTopologicalAnosov_iff_isConjugateToLinearAnosov_torus hn
    ⟨(euclideanTorusHomeomorphUnitAddTorus n).symm⟩ f

/-- On `UnitAddTorus (Fin n)` (`n ≥ 1`), a homeomorphism `f` admits a compatible hyperbolic metric
if and only if it is topologically conjugate to a linear Anosov toral automorphism in dimension
`n`. -/
theorem admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_unitAddTorus {n : ℕ} (hn : 1 ≤ n)
    (f : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n)) :
    AdmitsHyperbolicMetric f ↔ IsConjugateToLinearAnosov n f :=
  admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_torus hn
    ⟨(euclideanTorusHomeomorphUnitAddTorus n).symm⟩ f

/-- On `UnitAddTorus (Fin n)` (`n ≥ 1`), a homeomorphism `f` has `n`-dimensional uniform local
product structure if and only if it is topologically conjugate to a linear Anosov toral
automorphism in dimension `n`. -/
theorem hasUniformLocalProduct_iff_isConjugateToLinearAnosov_unitAddTorus {n : ℕ} (hn : 1 ≤ n)
    (f : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n)) :
    HasUniformLocalProduct n f ↔ IsConjugateToLinearAnosov n f :=
  hasUniformLocalProduct_iff_isConjugateToLinearAnosov_torus hn
    ⟨(euclideanTorusHomeomorphUnitAddTorus n).symm⟩ f

end ToralSixWayAndSpecializations

/-! ### 3. Closed aspherical $K(\mathbb{Z}^n, 1)$ manifold and global-product cover rigidity -/

section AsphericalAndGlobalProductCover

/-- **Six-Way Topological Anosov Equivalence on Closed Aspherical $K(\mathbb{Z}^n, 1)$ Manifolds**:
on a compact connected metric topological `n`-manifold `M` (`n ≥ 1`) without boundary admitting a
contractible universal cover and free abelian fundamental group of rank `n`, all six topological
hyperbolicity conditions are pairwise equivalent for every homeomorphism `f : M ≃ₜ M`. -/
@[megatheorem_corollary]
theorem aspherical_topologicalAnosov_tfae {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M) (f : M ≃ₜ M) :
    [IsConjugateToLinearAnosov n f,
      IsTopologicalAnosov f,
      IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f,
      IsTwoSidedExpansive f ∧ localProductSingularSet n f = ∅,
      HasUniformLocalProduct n f,
      AdmitsHyperbolicMetric f].TFAE :=
  toral_topologicalAnosov_six_tfae hn
    (nonempty_homeomorph_euclideanTorus_of_aspherical n M hcov hfg) f

/-- On a closed connected metric aspherical $K(\mathbb{Z}^n, 1)$ manifold (`n ≥ 1`), being
two-sided expansive with canonical coordinates is equivalent to topological conjugacy to a linear
Anosov toral automorphism in dimension `n`. -/
@[megatheorem_corollary]
theorem expansive_hasCanonicalCoordinates_iff_isConjugateToLinearAnosov_of_aspherical
    {n : ℕ} (hn : 1 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M) (f : M ≃ₜ M) :
    (IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f) ↔ IsConjugateToLinearAnosov n f :=
  (aspherical_topologicalAnosov_tfae hn hcov hfg f).out 3 1

/-- On a compact connected Hausdorff topological `n`-manifold `M` (`n ≥ 1`) without boundary
admitting a contractible universal cover and free abelian fundamental group of rank `n`, admitting
a compatible hyperbolic metric is equivalent to topological conjugacy to a linear Anosov toral
automorphism in dimension `n`. -/
@[megatheorem_corollary]
theorem admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_of_aspherical {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M) (f : M ≃ₜ M) :
    AdmitsHyperbolicMetric f ↔ IsConjugateToLinearAnosov n f :=
  admitsHyperbolicMetric_iff_isConjugateToLinearAnosov_torus hn
    (nonempty_homeomorph_euclideanTorus_of_aspherical n M hcov hfg) f

/-- On a closed connected metric aspherical $K(\mathbb{Z}^n, 1)$ manifold (`n ≥ 1`),
`n`-dimensional uniform local product structure is equivalent to topological conjugacy to a linear
Anosov toral automorphism in dimension `n`. -/
@[megatheorem_corollary]
theorem hasUniformLocalProduct_iff_isConjugateToLinearAnosov_of_aspherical {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M) (f : M ≃ₜ M) :
    HasUniformLocalProduct n f ↔ IsConjugateToLinearAnosov n f :=
  (aspherical_topologicalAnosov_tfae hn hcov hfg f).out 5 1

/-- On a closed connected metric aspherical $K(\mathbb{Z}^n, 1)$ manifold (`n ≥ 1`), being
two-sided expansive with empty `n`-dimensional local-product singular set is equivalent to
topological conjugacy to a linear Anosov toral automorphism in dimension `n`. -/
@[megatheorem_corollary]
theorem expansive_singularSet_eq_empty_iff_isConjugateToLinearAnosov_of_aspherical
    {n : ℕ} (hn : 1 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M) (f : M ≃ₜ M) :
    (IsTwoSidedExpansive f ∧ localProductSingularSet n f = ∅) ↔ IsConjugateToLinearAnosov n f :=
  (aspherical_topologicalAnosov_tfae hn hcov hfg f).out 4 1

/-- Any topological Anosov homeomorphism on a closed connected metric aspherical
$K(\mathbb{Z}^n, 1)$ manifold (`n ≥ 1`) forces `2 ≤ n`. -/
@[megatheorem_corollary]
theorem IsTopologicalAnosov.two_le_dim_of_aspherical {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M)
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) : 2 ≤ n :=
  ((isTopologicalAnosov_iff_isConjugateToLinearAnosov_of_aspherical hn hcov hfg f).mp hf).two_le_dim

/-- Any topological Anosov homeomorphism on a closed connected metric aspherical
$K(\mathbb{Z}^n, 1)$ manifold (`n ≥ 1`) has dense periodic points. -/
@[megatheorem_corollary]
theorem IsTopologicalAnosov.dense_periodicPts_of_aspherical {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M)
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) : Dense (Function.periodicPts ⇑f) :=
  ((isTopologicalAnosov_iff_isConjugateToLinearAnosov_of_aspherical hn hcov hfg f).mp
    hf).dense_periodicPts

/-- Any topological Anosov homeomorphism on a closed connected metric aspherical
$K(\mathbb{Z}^n, 1)$ manifold (`n ≥ 1`) satisfies `closure (Function.periodicPts ⇑f) = Set.univ`. -/
@[megatheorem_corollary]
theorem IsTopologicalAnosov.closure_periodicPts_of_aspherical {n : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : TopologicalSpace.AdmitsContractibleUniversalCover M)
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M)
    {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) : closure (Function.periodicPts ⇑f) = Set.univ :=
  ((isTopologicalAnosov_iff_isConjugateToLinearAnosov_of_aspherical hn hcov hfg f).mp
    hf).closure_periodicPts

/-- Any compact connected Hausdorff topological `n`-manifold without boundary admitting a covering
map `P : X → M` from a nonempty metric space carrying a homeomorphism with global product
structure and with `deck P ≃* Multiplicative (Fin n → ℤ)` is homeomorphic to `EuclideanTorus n`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_euclideanTorus_of_globalProduct_cover {n r v : ℕ}
    {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {X : Type*} [MetricSpace X] [Nonempty X] {P : X → M} (hP : IsCoveringMap P)
    (hdeck : Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)))
    {ftilde : X ≃ₜ X} (hglob : HasGlobalProductSplit r v ftilde) :
    Nonempty (M ≃ₜ EuclideanTorus n) :=
  nonempty_homeomorph_euclideanTorus_of_aspherical n M
    (hglob.admitsContractibleUniversalCover hP (IsCoveringMap.surjective hP))
    (hasFreeAbelianFundamentalGroup_of_globalProduct_cover hP hdeck hglob)

/-- Under the hypotheses of global-product cover rigidity (`n ≥ 1`), the ambient dimension
satisfies `2 ≤ n`. -/
@[megatheorem_corollary]
theorem two_le_dim_of_globalProduct_cover {n r v : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M} (hf : IsTopologicalAnosov f)
    {X : Type*} [MetricSpace X] [Nonempty X] {P : X → M} (hP : IsCoveringMap P)
    (hdeck : Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)))
    {ftilde : X ≃ₜ X} (hglob : HasGlobalProductSplit r v ftilde) : 2 ≤ n :=
  (isConjugateToLinearAnosov_of_globalProduct_cover hn hf hP hdeck hglob).2.2.1

/-- Under the hypotheses of global-product cover rigidity (`n ≥ 1`), `f` has dense periodic
points. -/
@[megatheorem_corollary]
theorem dense_periodicPts_of_globalProduct_cover {n r v : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M} (hf : IsTopologicalAnosov f)
    {X : Type*} [MetricSpace X] [Nonempty X] {P : X → M} (hP : IsCoveringMap P)
    (hdeck : Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)))
    {ftilde : X ≃ₜ X} (hglob : HasGlobalProductSplit r v ftilde) :
    Dense (Function.periodicPts ⇑f) :=
  (isConjugateToLinearAnosov_of_globalProduct_cover hn hf hP hdeck hglob).1.dense_periodicPts

/-- Under the hypotheses of global-product cover rigidity (`n ≥ 1`),
`closure (Function.periodicPts ⇑f) = Set.univ`. -/
@[megatheorem_corollary]
theorem closure_periodicPts_of_globalProduct_cover {n r v : ℕ} (hn : 1 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M} (hf : IsTopologicalAnosov f)
    {X : Type*} [MetricSpace X] [Nonempty X] {P : X → M} (hP : IsCoveringMap P)
    (hdeck : Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)))
    {ftilde : X ≃ₜ X} (hglob : HasGlobalProductSplit r v ftilde) :
    closure (Function.periodicPts ⇑f) = Set.univ :=
  (isConjugateToLinearAnosov_of_globalProduct_cover hn hf hP hdeck hglob).2.2.2

end AsphericalAndGlobalProductCover

/-! ### 4. Codimension-one elimination, surface/3-manifold equivalences, and obstructions -/

section CodimensionOneAndCompleteObstructions

/-- Codimension-one uniform local product structure in dimension `n ≥ 2` on a compact connected
metric topological `n`-manifold `M` without boundary forces `M` to admit an `n`-dimensional
Euclidean universal cover. -/
theorem HasCodimensionOneUniformLocalProduct.admitsEuclideanUniversalCover {n : ℕ} (hn : 2 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    TopologicalSpace.AdmitsEuclideanUniversalCover n M := by
  obtain ⟨r, hr, -, X, mX, hneX, P, ftilde, hP, -, hglob, -⟩ :=
    franks_newhouse_hiraide_codimensionOne_cover hn hf
  let : MetricSpace X := mX
  have : Nonempty X := hneX
  simpa only [Nat.add_sub_cancel' hr] using
    hglob.admitsEuclideanUniversalCover hP (IsCoveringMap.surjective hP)

/-- Codimension-one uniform local product structure in dimension `n ≥ 2` on a compact connected
metric topological `n`-manifold `M` without boundary forces `M` to admit a contractible universal
cover. -/
theorem HasCodimensionOneUniformLocalProduct.admitsContractibleUniversalCover {n : ℕ} (hn : 2 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    TopologicalSpace.AdmitsContractibleUniversalCover M :=
  (HasCodimensionOneUniformLocalProduct.admitsEuclideanUniversalCover hn
    hf).admitsContractibleUniversalCover

/-- Codimension-one uniform local product structure in dimension `n ≥ 2` on a compact connected
metric topological `n`-manifold without boundary forces dense periodic points. -/
@[megatheorem_corollary]
theorem HasCodimensionOneUniformLocalProduct.dense_periodicPts {n : ℕ} (hn : 2 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    Dense (Function.periodicPts ⇑f) :=
  (HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov hn hf).dense_periodicPts

/-- Uniform local product structure of index `1` in dimension `n ≥ 2` on a compact connected metric
topological `n`-manifold without boundary implies topological conjugacy to a linear Anosov toral
automorphism in dimension `n`. -/
@[megatheorem_corollary]
theorem HasUniformLocalProductIndex.isConjugateToLinearAnosov_of_index_one {n : ℕ} (hn : 2 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasUniformLocalProductIndex n 1 f) :
    IsConjugateToLinearAnosov n f :=
  HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov hn ⟨by omega, Or.inl hf⟩

/-- Uniform local product structure of index `n - 1` in dimension `n ≥ 2` on a compact connected
metric topological `n`-manifold without boundary implies topological conjugacy to a linear Anosov
toral automorphism in dimension `n`. -/
@[megatheorem_corollary]
theorem HasUniformLocalProductIndex.isConjugateToLinearAnosov_of_index_sub_one {n : ℕ} (hn : 2 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasUniformLocalProductIndex n (n - 1) f) :
    IsConjugateToLinearAnosov n f :=
  HasCodimensionOneUniformLocalProduct.isConjugateToLinearAnosov hn ⟨by omega, Or.inr hf⟩

/-- On a compact connected metric topological `2`-manifold without boundary, being two-sided
expansive with empty `2`-dimensional local-product singular set is equivalent to topological
conjugacy to a linear Anosov toral automorphism in dimension `2`. -/
@[megatheorem_corollary]
theorem expansive_singularSet_two_eq_empty_iff_isConjugateToLinearAnosov
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (f : M ≃ₜ M) :
    (IsTwoSidedExpansive f ∧ localProductSingularSet 2 f = ∅) ↔ IsConjugateToLinearAnosov 2 f :=
  ⟨fun ⟨hexp, hsing⟩ ↦
    (hasUniformLocalProduct_two_iff_isConjugateToLinearAnosov f).mp
      ((hexp.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing),
    fun hconj ↦
      have h := hconj.hasUniformLocalProduct
      ⟨h.2.1, (h.2.1.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mp h⟩⟩

/-- On a compact connected metric topological `3`-manifold without boundary, being two-sided
expansive with empty `3`-dimensional local-product singular set is equivalent to topological
conjugacy to a linear Anosov toral automorphism in dimension `3`. -/
@[megatheorem_corollary]
theorem expansive_singularSet_three_eq_empty_iff_isConjugateToLinearAnosov
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (f : M ≃ₜ M) :
    (IsTwoSidedExpansive f ∧ localProductSingularSet 3 f = ∅) ↔ IsConjugateToLinearAnosov 3 f :=
  ⟨fun ⟨hexp, hsing⟩ ↦
    (hasUniformLocalProduct_three_iff_isConjugateToLinearAnosov f).mp
      ((hexp.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing),
    fun hconj ↦
      have h := hconj.hasUniformLocalProduct
      ⟨h.2.1, (h.2.1.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mp h⟩⟩

/-- **Three-Way Surface Uniform Local Product Equivalence (`n = 2`)**: on a compact connected
metric topological `2`-manifold without boundary, `2`-dimensional uniform local product structure,
two-sided expansivity with empty `2`-dimensional singular set, and topological conjugacy to a
linear Anosov toral automorphism in dimension `2` are pairwise equivalent. -/
@[megatheorem_corollary]
theorem surface_uniformLocalProduct_tfae {M : Type u} [MetricSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (f : M ≃ₜ M) :
    [HasUniformLocalProduct 2 f,
      IsTwoSidedExpansive f ∧ localProductSingularSet 2 f = ∅,
      IsConjugateToLinearAnosov 2 f].TFAE := by
  tfae_have 1 ↔ 3 := hasUniformLocalProduct_two_iff_isConjugateToLinearAnosov f
  tfae_have 2 ↔ 3 := expansive_singularSet_two_eq_empty_iff_isConjugateToLinearAnosov f
  tfae_finish

/-- **Three-Way Three-Manifold Uniform Local Product Equivalence (`n = 3`)**: on a compact
connected metric topological `3`-manifold without boundary, `3`-dimensional uniform local product
structure, two-sided expansivity with empty `3`-dimensional singular set, and topological conjugacy
to a linear Anosov toral automorphism in dimension `3` are pairwise equivalent. -/
@[megatheorem_corollary]
theorem threeManifold_uniformLocalProduct_tfae {M : Type u} [MetricSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (f : M ≃ₜ M) :
    [HasUniformLocalProduct 3 f,
      IsTwoSidedExpansive f ∧ localProductSingularSet 3 f = ∅,
      IsConjugateToLinearAnosov 3 f].TFAE := by
  tfae_have 1 ↔ 3 := hasUniformLocalProduct_three_iff_isConjugateToLinearAnosov f
  tfae_have 2 ↔ 3 := expansive_singularSet_three_eq_empty_iff_isConjugateToLinearAnosov f
  tfae_finish

/-- **Torsion Fundamental-Group Obstruction**: no compact connected metric topological `n`-manifold
without boundary (`n ≥ 2`) whose fundamental group at some basepoint `x₀ : M` contains a nontrivial
torsion element (`g ≠ 1`, `g ^ k = 1`, `0 < k`) admits a homeomorphism with codimension-one uniform
local product structure in dimension `n`. -/
theorem not_hasCodimensionOneUniformLocalProduct_of_torsion_fundamentalGroup {n : ℕ} (hn : 2 ≤ n)
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {x₀ : M} {g : FundamentalGroup M x₀}
    (hg : g ≠ 1) {k : ℕ} (hk : 0 < k) (hpow : g ^ k = 1) (f : M ≃ₜ M) :
    ¬ HasCodimensionOneUniformLocalProduct n f := by
  intro hf
  obtain ⟨-, hπ⟩ := HasCodimensionOneUniformLocalProduct.hasFreeAbelianFundamentalGroup hn hf
  obtain ⟨e⟩ := hπ x₀
  apply hg
  refine e.injective ?_
  rw [map_one]
  have hepow : e g ^ k = 1 := by rw [← map_pow, hpow, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  ext i
  have hcoord : (k : ℤ) * Multiplicative.toAdd (e g) i = 0 := by
    have h0 := congrFun (congrArg Multiplicative.toAdd hepow) i
    simpa [toAdd_pow, Pi.smul_apply, nsmul_eq_mul] using h0
  exact (mul_eq_zero.mp hcoord).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

/-- **Surface Torsion-`π₁` Obstruction (`n = 2`)**: no compact connected metric topological
`2`-manifold without boundary with nontrivial torsion in `π₁` admits a homeomorphism with
`2`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_two_of_torsion_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {x₀ : M} {g : FundamentalGroup M x₀}
    (hg : g ≠ 1) {k : ℕ} (hk : 0 < k) (hpow : g ^ k = 1) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 2 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_torsion_fundamentalGroup (by norm_num)
    hg hk hpow f (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two hf)

/-- **Three-Manifold Torsion-`π₁` Obstruction (`n = 3`)**: no compact connected metric topological
`3`-manifold without boundary with nontrivial torsion in `π₁` admits a homeomorphism with
`3`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_three_of_torsion_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x₀ : M} {g : FundamentalGroup M x₀}
    (hg : g ≠ 1) {k : ℕ} (hk : 0 < k) (hpow : g ^ k = 1) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 3 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_torsion_fundamentalGroup (by norm_num)
    hg hk hpow f (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three hf)

/-- **Mismatched Free-Abelian Rank Obstruction**: no compact connected metric topological
`n`-manifold without boundary (`n ≥ 2`) with free abelian fundamental group of rank `m ≠ n` admits
a homeomorphism with codimension-one uniform local product structure in dimension `n`. -/
theorem not_hasCodimensionOneUniformLocalProduct_of_hasFreeAbelianFundamentalGroup_ne
    {m n : ℕ} (hn : 2 ≤ n) (hne : m ≠ n) {M : Type u} [MetricSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup m M) (f : M ≃ₜ M) :
    ¬ HasCodimensionOneUniformLocalProduct n f :=
  fun hf ↦ hne (hfg.eq_of_hasFreeAbelianFundamentalGroup
    (HasCodimensionOneUniformLocalProduct.hasFreeAbelianFundamentalGroup hn hf))

/-- **Surface Mismatched-Rank Obstruction (`n = 2`)**: no compact connected metric topological
`2`-manifold without boundary with free abelian fundamental group of rank `m ≠ 2` admits a
homeomorphism with `2`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_two_of_hasFreeAbelianFundamentalGroup_ne
    {m : ℕ} (hne : m ≠ 2) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup m M) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 2 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_hasFreeAbelianFundamentalGroup_ne
    (by norm_num) hne hfg f (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_two hf)

/-- **Three-Manifold Mismatched-Rank Obstruction (`n = 3`)**: no compact connected metric
topological `3`-manifold without boundary with free abelian fundamental group of rank `m ≠ 3`
admits a homeomorphism with `3`-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_three_of_hasFreeAbelianFundamentalGroup_ne
    {m : ℕ} (hne : m ≠ 3) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup m M) (f : M ≃ₜ M) :
    ¬ HasUniformLocalProduct 3 f :=
  fun hf ↦ not_hasCodimensionOneUniformLocalProduct_of_hasFreeAbelianFundamentalGroup_ne
    (by norm_num) hne hfg f (HasUniformLocalProduct.hasCodimensionOneUniformLocalProduct_three hf)

/-- **Higher-Dimensional Sphere Obstruction (`n ≥ 2`)**: for every `n ≥ 2`, no homeomorphism of the
unit `n`-sphere `S^n = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` satisfies
codimension-one uniform local product structure in dimension `n`. -/
theorem not_hasCodimensionOneUniformLocalProduct_sphere {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ¬ HasCodimensionOneUniformLocalProduct n f := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := n) hn
  exact not_hasCodimensionOneUniformLocalProduct_of_simplyConnectedSpace hn f

/-- **Surface Finite-`π₁` Singular-Set Obstruction (`n = 2`)**: no two-sided expansive
homeomorphism of a closed connected metric `2`-manifold with finite `π₁` has empty
`2`-dimensional local-product singular set. -/
theorem not_localProductSingularSet_two_eq_empty_of_finite_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {x₀ : M}
    (hfin : Finite (FundamentalGroup M x₀)) {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 2 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_two_of_finite_fundamentalGroup hfin f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Three-Manifold Finite-`π₁` Singular-Set Obstruction (`n = 3`)**: no two-sided expansive
homeomorphism of a closed connected metric `3`-manifold with finite `π₁` has empty
`3`-dimensional local-product singular set. -/
theorem not_localProductSingularSet_three_eq_empty_of_finite_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x₀ : M}
    (hfin : Finite (FundamentalGroup M x₀)) {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 3 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_three_of_finite_fundamentalGroup hfin f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Surface Simply Connected Singular-Set Obstruction (`n = 2`)**: no two-sided expansive
homeomorphism of a closed simply connected metric `2`-manifold has empty `2`-dimensional
local-product singular set. -/
theorem not_localProductSingularSet_two_eq_empty_of_simplyConnectedSpace
    {M : Type u} [MetricSpace M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 2 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_two_of_simplyConnectedSpace f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Three-Manifold Simply Connected Singular-Set Obstruction (`n = 3`)**: no two-sided expansive
homeomorphism of a closed simply connected metric `3`-manifold has empty `3`-dimensional
local-product singular set. -/
theorem not_localProductSingularSet_three_eq_empty_of_simplyConnectedSpace
    {M : Type u} [MetricSpace M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 3 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_three_of_simplyConnectedSpace f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Surface Non-Abelian-`π₁` Singular-Set Obstruction (`n = 2`)**: no two-sided expansive
homeomorphism of a closed connected metric `2`-manifold with non-abelian `π₁` has empty
`2`-dimensional local-product singular set. -/
theorem not_localProductSingularSet_two_eq_empty_of_mul_ne_comm
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {x₀ : M} {g₁ g₂ : FundamentalGroup M x₀}
    (hnc : g₁ * g₂ ≠ g₂ * g₁) {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 2 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_two_of_mul_ne_comm hnc f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Three-Manifold Non-Abelian-`π₁` Singular-Set Obstruction (`n = 3`)**: no two-sided expansive
homeomorphism of a closed connected metric `3`-manifold with non-abelian `π₁` has empty
`3`-dimensional local-product singular set. -/
theorem not_localProductSingularSet_three_eq_empty_of_mul_ne_comm
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x₀ : M} {g₁ g₂ : FundamentalGroup M x₀}
    (hnc : g₁ * g₂ ≠ g₂ * g₁) {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 3 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_three_of_mul_ne_comm hnc f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Surface Torsion-`π₁` Singular-Set Obstruction (`n = 2`)**: no two-sided expansive
homeomorphism of a closed connected metric `2`-manifold with nontrivial torsion in `π₁` has empty
`2`-dimensional local-product singular set. -/
theorem not_localProductSingularSet_two_eq_empty_of_torsion_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {x₀ : M} {g : FundamentalGroup M x₀}
    (hg : g ≠ 1) {k : ℕ} (hk : 0 < k) (hpow : g ^ k = 1) {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 2 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_two_of_torsion_fundamentalGroup hg hk hpow f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Three-Manifold Torsion-`π₁` Singular-Set Obstruction (`n = 3`)**: no two-sided expansive
homeomorphism of a closed connected metric `3`-manifold with nontrivial torsion in `π₁` has empty
`3`-dimensional local-product singular set. -/
theorem not_localProductSingularSet_three_eq_empty_of_torsion_fundamentalGroup
    {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x₀ : M} {g : FundamentalGroup M x₀}
    (hg : g ≠ 1) {k : ℕ} (hk : 0 < k) (hpow : g ^ k = 1) {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 3 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_three_of_torsion_fundamentalGroup hg hk hpow f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Two-Sphere Singular-Set Obstruction**: no two-sided expansive homeomorphism of the unit
`2`-sphere `S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` has empty `2`-dimensional
local-product singular set. -/
theorem not_localProductSingularSet_sphere_two
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 2 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_sphere_two f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

/-- **Three-Sphere Singular-Set Obstruction**: no two-sided expansive homeomorphism of the unit
`3`-sphere `S³ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` has empty `3`-dimensional
local-product singular set. -/
theorem not_localProductSingularSet_sphere_three
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : IsTwoSidedExpansive f) :
    ¬ localProductSingularSet 3 f = ∅ :=
  fun hsing ↦ not_hasUniformLocalProduct_sphere_three f
    ((hf.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty).mpr hsing)

end CodimensionOneAndCompleteObstructions

end PaperLib.Dynamics
