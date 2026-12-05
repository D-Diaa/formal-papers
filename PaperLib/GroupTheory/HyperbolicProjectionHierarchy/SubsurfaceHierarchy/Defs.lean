module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Annulus
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.WordMetric
public import TauCeti.LowDimTopology.Handlebody.Basic

/-!
# Annular Word-Metric Isometries, Subsurface Curve Graphs, and Orientable Surfaces

This module develops the word-metric, tight-geodesic curve-graph, and topological surface
foundations for `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy`:

1. **Cyclic word metrics and the annular Dehn-twist subgroup**: exact word-length and
   word-distance formulas on `Multiplicative ℤ` and `TopologicalSpace.annulusTwistHom.range`,
   `MulEquiv` invariance of `Group.signedWordLength` and `Group.signedWordDist`, and isometric /
   quasi-isometric embeddings onto $\mathrm{Cay}(\mathbb{Z}, \{1\})$ and into $\mathbb{R}$.
2. **Masur–Minsky tight-geodesic subsurface curve graphs**: `SimpleGraph.IsSubsurfaceCurveGraph`,
   connectivity, Rips and Gromov hyperbolicity, graph-isomorphism invariance, Buyalo metric
   tree-product embeddings and uniform finite-family simultaneous embeddings, plus concrete
   positive and negative `[Nontrivial]` witnesses.
3. **Orientable surfaces of type `(g, b, n)`**: `TopologicalSpace.IsOrientableSurfaceOfType`,
   homeomorphism invariance, closed-surface characterization via `frontier (TauCeti.handlebody g)`,
   the concrete once-punctured torus `TopologicalSpace.oncePuncturedTorus`, complexity checks, and
   a negative `[Nontrivial]` witness (`Fin 2`).

## Main declarations

- `Group.signedWordLength_multiplicative_int_singleton_one`,
  `Group.signedWordDist_multiplicative_int_singleton_one`, `MulEquiv.signedWordLength_image`,
  `MulEquiv.signedWordDist_image`
- `TopologicalSpace.annulusTwistGen`, `TopologicalSpace.closure_annulusTwistGen`,
  `TopologicalSpace.signedWordLength_annulusTwistGen`,
  `TopologicalSpace.signedWordDist_annulusTwistGen`,
  `TopologicalSpace.annulusTwistRangeEquivInt`,
  `TopologicalSpace.annulusTwistRangeIsometryEquivAddCayley`,
  `TopologicalSpace.isometry_annulusTwistRange_addCayley`,
  `TopologicalSpace.isQuasiIsometricEmbedding_annulusTwistRange_addCayley`,
  `TopologicalSpace.isQuasiIsometry_annulusTwistRange_addCayley`,
  `TopologicalSpace.isometry_annulusTwistRange_real`,
  `TopologicalSpace.isQuasiIsometricEmbedding_annulusTwistRange_real`
- `SimpleGraph.IsSubsurfaceCurveGraph`, `SimpleGraph.IsSubsurfaceCurveGraph.connected`,
  `SimpleGraph.IsSubsurfaceCurveGraph.isRipsHyperbolic`,
  `SimpleGraph.IsSubsurfaceCurveGraph.isGromovHyperbolic`,
  `SimpleGraph.Iso.isSubsurfaceCurveGraph_iff`,
  `SimpleGraph.IsSubsurfaceCurveGraph.exists_admitsTreeProductEmbedding`,
  `SimpleGraph.exists_simultaneous_treeProduct_of_subsurfaceCurveGraph_family`,
  `SimpleGraph.isSubsurfaceCurveGraph_addCayley_int_singleton_one`,
  `SimpleGraph.not_isSubsurfaceCurveGraph_addCayley_int_prod`,
  `TopologicalSpace.isSubsurfaceCurveGraph_annulusArcGraph`
- `TopologicalSpace.IsOrientableSurfaceOfType`, `Homeomorph.isOrientableSurfaceOfType_iff`,
  `TopologicalSpace.isOrientableSurfaceOfType_zero_zero_iff`,
  `TopologicalSpace.infinite_frontier_handlebody`,
  `TopologicalSpace.isOrientableSurfaceOfType_frontier_handlebody`,
  `TopologicalSpace.isOrientableSurfaceOfType_ulift_frontier_handlebody`,
  `TopologicalSpace.two_le_surfaceComplexity_genus_two`,
  `TopologicalSpace.oncePuncturedTorusPuncture`, `TopologicalSpace.oncePuncturedTorus`,
  `TopologicalSpace.infinite_oncePuncturedTorus`,
  `TopologicalSpace.isOrientableSurfaceOfType_oncePuncturedTorus`,
  `TopologicalSpace.surfaceComplexity_oncePuncturedTorus`,
  `TopologicalSpace.not_isOrientableSurfaceOfType_zero_fin_two`
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Cyclic Word Metrics on `Multiplicative ℤ` and the Annular Dehn-Twist Subgroup -/

namespace Group
private lemma natAbs_toAdd_prod_le_length : ∀ {l : List (Multiplicative ℤ)},
    (∀ s ∈ l, s ∈ ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ∪
      ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))⁻¹) →
    (Multiplicative.toAdd l.prod).natAbs ≤ l.length
  | [], _ => by simp [toAdd_one]
  | s :: l, hl => by
    have hhead : (Multiplicative.toAdd s).natAbs = 1 := by
      rcases hl s List.mem_cons_self with hs | hs
      · rw [Set.mem_singleton_iff.mp hs, toAdd_ofAdd]; rfl
      · rw [← inv_inv s, Set.mem_singleton_iff.mp (Set.mem_inv.mp hs), toAdd_inv, toAdd_ofAdd]
        rfl
    have htail := natAbs_toAdd_prod_le_length fun t ht ↦ hl t (List.mem_cons_of_mem s ht)
    have htri := Int.natAbs_add_le (Multiplicative.toAdd s) (Multiplicative.toAdd l.prod)
    rw [List.prod_cons, toAdd_mul, List.length_cons]; omega

/-- Signed word length on `Multiplicative ℤ` wrt `{Multiplicative.ofAdd 1}` equals `a.natAbs`. -/
theorem signedWordLength_multiplicative_int_singleton_one (a : ℤ) :
    signedWordLength ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
      (Multiplicative.ofAdd a) = a.natAbs := by
  apply le_antisymm
  · conv_lhs => rw [← mul_one a, ← smul_eq_mul, ofAdd_zsmul]
    have hle1 := signedWordLength_le_one_of_mem (Set.mem_singleton (Multiplicative.ofAdd (1 : ℤ)))
    exact (signedWordLength_zpow_le closure_multiplicative_int_singleton_one _ a).trans
      ((Nat.mul_le_mul_left a.natAbs hle1).trans (Nat.mul_one _).le)
  · obtain ⟨l, hl, hlen, hprod⟩ := exists_list_prod_eq_signedWordLength
      closure_multiplicative_int_singleton_one (Multiplicative.ofAdd a)
    have hbd := natAbs_toAdd_prod_le_length hl; rwa [hprod, toAdd_ofAdd, hlen] at hbd

/-- Word distance on `Multiplicative ℤ` wrt `{Multiplicative.ofAdd 1}` equals `(a - b).natAbs`. -/
theorem signedWordDist_multiplicative_int_singleton_one (a b : ℤ) :
    signedWordDist ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
      (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) = (a - b).natAbs := by
  rw [signedWordDist_def, ← ofAdd_neg, ← ofAdd_add,
    signedWordLength_multiplicative_int_singleton_one,
    show -a + b = -(a - b) by omega, Int.natAbs_neg]

/-- Group isomorphisms preserve `Group.signedWordLength` along imaged generating sets. -/
theorem _root_.MulEquiv.signedWordLength_image {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {P : Set G₁} (hP : Subgroup.closure P = ⊤) (x : G₁) :
    signedWordLength (e '' P) (e x) = signedWordLength P x := by
  have hPe : Subgroup.closure (e '' P) = ⊤ := by
    change Subgroup.closure (e.toMonoidHom '' P) = ⊤
    rw [← MonoidHom.map_closure, hP, Subgroup.map_top_of_surjective _ e.surjective]
  refine le_antisymm (by
    simpa only [Nat.one_mul, MulEquiv.coe_toMonoidHom] using
      e.toMonoidHom.signedWordLength_apply_le hP hPe
        (fun p hp ↦ signedWordLength_le_one_of_mem ⟨p, hp, rfl⟩) x) ?_
  have hle := e.symm.toMonoidHom.signedWordLength_apply_le hPe hP
    (fun q ⟨p, hp, hqp⟩ ↦ by
      rw [← hqp]; simpa [e.symm_apply_apply] using signedWordLength_le_one_of_mem hp) (e x)
  rwa [Nat.one_mul, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at hle

/-- Group isomorphisms preserve `Group.signedWordDist` along imaged generating sets. -/
theorem _root_.MulEquiv.signedWordDist_image {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {P : Set G₁} (hP : Subgroup.closure P = ⊤) (x y : G₁) :
    signedWordDist (e '' P) (e x) (e y) = signedWordDist P x y := by
  rw [signedWordDist_def, signedWordDist_def, ← map_inv, ← map_mul, e.signedWordLength_image hP]

end Group

namespace TopologicalSpace

/-- The fundamental annular Dehn twist $\tau(1)$ viewed as an element of `annulusTwistHom.range`. -/
noncomputable def annulusTwistGen : annulusTwistHom.range :=
  annulusTwistHom.rangeRestrict (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `TopologicalSpace.annulusTwistGen`. -/
theorem annulusTwistGen_def :
    annulusTwistGen = annulusTwistHom.rangeRestrict (Multiplicative.ofAdd 1) := rfl

/-- Coercion of `TopologicalSpace.annulusTwistGen` into `RelMappingClassGroup CompactAnnulus
annulusBoundary`. -/
@[simp, grind =]
theorem coe_annulusTwistGen :
    (annulusTwistGen : Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary) =
      annulusTwistHom (Multiplicative.ofAdd 1) := rfl

/-- Integer powers of `TopologicalSpace.annulusTwistGen` equal the range-restricted image of
`Multiplicative.ofAdd k` under `annulusTwistHom`. -/
@[simp, grind =]
theorem annulusTwistGen_zpow (k : ℤ) :
    annulusTwistGen ^ k = annulusTwistHom.rangeRestrict (Multiplicative.ofAdd k) := by
  rw [annulusTwistGen_def, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

private noncomputable def annulusTwistRangeMulEquiv :
    Multiplicative ℤ ≃* annulusTwistHom.range :=
  MonoidHom.ofInjective annulusTwistHom_injective

private lemma image_singleton_annulusTwistRangeMulEquiv :
    annulusTwistRangeMulEquiv '' ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) =
      {annulusTwistGen} := Set.image_singleton

/-- `annulusTwistHom.range` is nontrivial since `annulusTwistHom` is injective on `ℤ`. -/
instance instNontrivialAnnulusTwistRange : Nontrivial annulusTwistHom.range :=
  annulusTwistRangeMulEquiv.injective.nontrivial

/-- The singleton `{annulusTwistGen}` generates `annulusTwistHom.range`. -/
theorem closure_annulusTwistGen : Subgroup.closure {annulusTwistGen} = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro x
  obtain ⟨g, rfl⟩ := annulusTwistHom.rangeRestrict_surjective x
  rw [← ofAdd_toAdd g, ← annulusTwistGen_zpow]
  exact zpow_mem (Subgroup.subset_closure (Set.mem_singleton annulusTwistGen)) _

/-- Closed-form signed word length $|\tau(a)|_{\{\tau(1)\}} = |a|$ on `annulusTwistHom.range`. -/
theorem signedWordLength_annulusTwistGen (a : ℤ) :
    Group.signedWordLength {annulusTwistGen}
      (annulusTwistHom.rangeRestrict (Multiplicative.ofAdd a)) = a.natAbs :=
  image_singleton_annulusTwistRangeMulEquiv ▸
    (annulusTwistRangeMulEquiv.signedWordLength_image Group.closure_multiplicative_int_singleton_one
      (Multiplicative.ofAdd a)).trans (Group.signedWordLength_multiplicative_int_singleton_one a)

/-- Closed-form word distance $d_{\{\tau(1)\}}(\tau(a), \tau(b)) = |a - b|$ on
`annulusTwistHom.range`. -/
theorem signedWordDist_annulusTwistGen (a b : ℤ) :
    Group.signedWordDist {annulusTwistGen} (annulusTwistHom.rangeRestrict (Multiplicative.ofAdd a))
      (annulusTwistHom.rangeRestrict (Multiplicative.ofAdd b)) = (a - b).natAbs :=
  image_singleton_annulusTwistRangeMulEquiv ▸
    (annulusTwistRangeMulEquiv.signedWordDist_image Group.closure_multiplicative_int_singleton_one
      (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).trans
      (Group.signedWordDist_multiplicative_int_singleton_one a b)

/-- Coordinate equivalence `annulusTwistHom.range ≃ ℤ` sending `τ(a)` to `a`. -/
noncomputable def annulusTwistRangeEquivInt : annulusTwistHom.range ≃ ℤ :=
  (MonoidHom.ofInjective annulusTwistHom_injective).symm.toEquiv.trans Multiplicative.toAdd

/-- Definitional unfolding of `TopologicalSpace.annulusTwistRangeEquivInt`. -/
theorem annulusTwistRangeEquivInt_def : annulusTwistRangeEquivInt =
    (MonoidHom.ofInjective annulusTwistHom_injective).symm.toEquiv.trans Multiplicative.toAdd := rfl

/-- Evaluation of `annulusTwistRangeEquivInt` on `annulusTwistHom.rangeRestrict (ofAdd a)`. -/
@[simp, grind =]
theorem annulusTwistRangeEquivInt_apply_rangeRestrict_ofAdd (a : ℤ) :
    annulusTwistRangeEquivInt (annulusTwistHom.rangeRestrict (Multiplicative.ofAdd a)) = a := by
  change Multiplicative.toAdd ((MonoidHom.ofInjective annulusTwistHom_injective).symm
    ((MonoidHom.ofInjective annulusTwistHom_injective) (Multiplicative.ofAdd a))) = a
  rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- `annulusTwistRangeEquivInt` maps the generator `annulusTwistGen` to `1`. -/
@[simp, grind =]
theorem annulusTwistRangeEquivInt_annulusTwistGen :
    annulusTwistRangeEquivInt annulusTwistGen = 1 :=
  annulusTwistRangeEquivInt_apply_rangeRestrict_ofAdd 1

/-- Inverse evaluation of `annulusTwistRangeEquivInt` at an integer `a`. -/
@[simp, grind =]
theorem annulusTwistRangeEquivInt_symm_apply (a : ℤ) :
    annulusTwistRangeEquivInt.symm a = annulusTwistHom.rangeRestrict (Multiplicative.ofAdd a) := rfl

/-- Isometric equivalence `(annulusTwistHom.range, d_{{annulusTwistGen}}) ≃ᵢ Cay(ℤ, {1})`. -/
noncomputable def annulusTwistRangeIsometryEquivAddCayley :
    @IsometryEquiv annulusTwistHom.range ℤ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace.toPseudoEMetricSpace
      (@PseudoMetricSpace.toPseudoEMetricSpace ℤ
        SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace) :=
  @IsometryEquiv.mk annulusTwistHom.range ℤ
    (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace.toPseudoEMetricSpace
    (@PseudoMetricSpace.toPseudoEMetricSpace ℤ
      SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace)
    annulusTwistRangeEquivInt (@Isometry.of_dist_eq annulusTwistHom.range ℤ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace
      SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
      annulusTwistRangeEquivInt fun x y ↦ by
        obtain ⟨gx, rfl⟩ := annulusTwistHom.rangeRestrict_surjective x
        obtain ⟨gy, rfl⟩ := annulusTwistHom.rangeRestrict_surjective y
        rw [← ofAdd_toAdd gx, ← ofAdd_toAdd gy, SimpleGraph.Connected.metricSpace_dist_eq,
          Group.wordMetricSpace_dist_eq, annulusTwistRangeEquivInt_apply_rangeRestrict_ofAdd,
          annulusTwistRangeEquivInt_apply_rangeRestrict_ofAdd,
          SimpleGraph.addCayley_int_singleton_one_dist, signedWordDist_annulusTwistGen])

/-- Underlying equivalence of `TopologicalSpace.annulusTwistRangeIsometryEquivAddCayley`. -/
theorem annulusTwistRangeIsometryEquivAddCayley_def :
    @IsometryEquiv.toEquiv annulusTwistHom.range ℤ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace.toPseudoEMetricSpace
      (@PseudoMetricSpace.toPseudoEMetricSpace ℤ
        SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace)
      annulusTwistRangeIsometryEquivAddCayley = annulusTwistRangeEquivInt := rfl

/-- `annulusTwistRangeEquivInt` is an `Isometry` onto `(ℤ, d_{Cay(ℤ, {1})})`. -/
theorem isometry_annulusTwistRange_addCayley :
    @Isometry annulusTwistHom.range ℤ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace.toPseudoEMetricSpace
      (@PseudoMetricSpace.toPseudoEMetricSpace ℤ
        SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace)
      annulusTwistRangeEquivInt :=
  @IsometryEquiv.isometry annulusTwistHom.range ℤ
    (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace.toPseudoEMetricSpace
    (@PseudoMetricSpace.toPseudoEMetricSpace ℤ
      SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace)
    annulusTwistRangeIsometryEquivAddCayley

/-- `(1, 0)`-quasi-isometric embedding of `(annulusTwistHom.range, d_{{annulusTwistGen}})` into
`(ℤ, d_{Cay(ℤ, {1})})`. -/
theorem isQuasiIsometricEmbedding_annulusTwistRange_addCayley :
    @Metric.IsQuasiIsometricEmbedding annulusTwistHom.range ℤ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace
      SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
      1 0 annulusTwistRangeEquivInt :=
  @Isometry.isQuasiIsometricEmbedding _ _
    (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace
    SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
    _ isometry_annulusTwistRange_addCayley

/-- `(1, 0)`-quasi-isometry from `(annulusTwistHom.range, d_{{annulusTwistGen}})` onto
`(ℤ, d_{Cay(ℤ, {1})})`. -/
theorem isQuasiIsometry_annulusTwistRange_addCayley :
    @Metric.IsQuasiIsometry annulusTwistHom.range ℤ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace
      SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
      1 0 annulusTwistRangeEquivInt :=
  @IsometryEquiv.isQuasiIsometry _ _
    (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace
    SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
    annulusTwistRangeIsometryEquivAddCayley

/-- Isometric embedding `τ(a) ↦ (a : ℝ)` of `(annulusTwistHom.range, d_{{annulusTwistGen}})`
into `ℝ`. -/
theorem isometry_annulusTwistRange_real :
    @Isometry annulusTwistHom.range ℝ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace.toPseudoEMetricSpace
      inferInstance (fun x ↦ (annulusTwistRangeEquivInt x : ℝ)) :=
  @Isometry.of_dist_eq _ ℝ (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace
    inferInstance _ fun x y ↦ by
      obtain ⟨gx, rfl⟩ := annulusTwistHom.rangeRestrict_surjective x
      obtain ⟨gy, rfl⟩ := annulusTwistHom.rangeRestrict_surjective y
      rw [← ofAdd_toAdd gx, ← ofAdd_toAdd gy,
        annulusTwistRangeEquivInt_apply_rangeRestrict_ofAdd,
        annulusTwistRangeEquivInt_apply_rangeRestrict_ofAdd, Group.wordMetricSpace_dist_eq,
        signedWordDist_annulusTwistGen, Real.dist_eq, ← Int.cast_sub]
      obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg
        (Multiplicative.toAdd gx - Multiplicative.toAdd gy) <;> simp [hk]

/-- `(1, 0)`-quasi-isometric embedding `τ(a) ↦ (a : ℝ)` of
`(annulusTwistHom.range, d_{{annulusTwistGen}})` into `ℝ`. -/
theorem isQuasiIsometricEmbedding_annulusTwistRange_real :
    @Metric.IsQuasiIsometricEmbedding annulusTwistHom.range ℝ
      (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace inferInstance
      1 0 (fun x ↦ (annulusTwistRangeEquivInt x : ℝ)) :=
  @Isometry.isQuasiIsometricEmbedding _ ℝ
    (Group.wordMetricSpace closure_annulusTwistGen).toPseudoMetricSpace inferInstance
    _ isometry_annulusTwistRange_real

end TopologicalSpace

/-! ### 2. Masur–Minsky Tight-Geodesic Subsurface Curve Graphs -/

namespace SimpleGraph

/-- A simple graph `Γ : SimpleGraph V` is a *tight-geodesic subsurface curve graph* if `V` is
countable and `Γ` admits a Bowditch tight-geodesic family. -/
def IsSubsurfaceCurveGraph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  Countable V ∧ Γ.HasTightGeodesics

/-- Definitional unfolding of `SimpleGraph.IsSubsurfaceCurveGraph`. -/
theorem isSubsurfaceCurveGraph_def {V : Type*} (Γ : SimpleGraph V) :
    Γ.IsSubsurfaceCurveGraph = (Countable V ∧ Γ.HasTightGeodesics) := rfl

/-- Characterization of `SimpleGraph.IsSubsurfaceCurveGraph` by vertex countability and a Bowditch
tight-geodesic family. -/
@[simp, grind =] theorem isSubsurfaceCurveGraph_iff {V : Type*} {Γ : SimpleGraph V} :
    Γ.IsSubsurfaceCurveGraph ↔ Countable V ∧ Γ.HasTightGeodesics := Iff.rfl

/-- Vertex countability of a tight-geodesic subsurface curve graph. -/
theorem IsSubsurfaceCurveGraph.countable {V : Type*} {Γ : SimpleGraph V}
    (h : Γ.IsSubsurfaceCurveGraph) : Countable V := h.1

/-- Existence of a Bowditch tight-geodesic family on a subsurface curve graph. -/
theorem IsSubsurfaceCurveGraph.hasTightGeodesics {V : Type*} {Γ : SimpleGraph V}
    (h : Γ.IsSubsurfaceCurveGraph) : Γ.HasTightGeodesics := h.2

/-- Every tight-geodesic subsurface curve graph is connected. -/
theorem IsSubsurfaceCurveGraph.connected {V : Type*} {Γ : SimpleGraph V}
    (h : Γ.IsSubsurfaceCurveGraph) : Γ.Connected := h.hasTightGeodesics.connected

/-- Equivalence with vertex countability, connectivity, and `HasTightGeodesics`. -/
theorem isSubsurfaceCurveGraph_iff_countable_connected_hasTightGeodesics {V : Type*}
    {Γ : SimpleGraph V} :
    Γ.IsSubsurfaceCurveGraph ↔ Countable V ∧ Γ.Connected ∧ Γ.HasTightGeodesics :=
  ⟨fun h ↦ ⟨h.countable, h.connected, h.hasTightGeodesics⟩,
    fun ⟨hc, _, ht⟩ ↦ ⟨hc, ht⟩⟩

/-- Every tight-geodesic subsurface curve graph is Rips hyperbolic. -/
theorem IsSubsurfaceCurveGraph.isRipsHyperbolic {V : Type*} {Γ : SimpleGraph V}
    (h : Γ.IsSubsurfaceCurveGraph) : Γ.IsRipsHyperbolic := h.hasTightGeodesics.isRipsHyperbolic

/-- Shortest-walk Gromov hyperbolicity of any tight-geodesic subsurface curve graph `Γ`. -/
theorem IsSubsurfaceCurveGraph.isGromovHyperbolic {V : Type*} {Γ : SimpleGraph V}
    (h : Γ.IsSubsurfaceCurveGraph) :
    @Metric.IsGromovHyperbolic V h.connected.metricSpace.toPseudoMetricSpace :=
  h.hasTightGeodesics.isGromovHyperbolic

/-- Graph isomorphisms preserve `SimpleGraph.IsSubsurfaceCurveGraph`. -/
theorem Iso.isSubsurfaceCurveGraph_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (e : Γ₁ ≃g Γ₂) :
    Γ₁.IsSubsurfaceCurveGraph ↔ Γ₂.IsSubsurfaceCurveGraph :=
  ⟨fun ⟨hc, ht⟩ ↦ have : Countable V₁ := hc
      ⟨e.surjective.countable, e.hasTightGeodesics_iff.mp ht⟩,
    fun ⟨hc, ht⟩ ↦ have : Countable V₂ := hc
      ⟨e.symm.surjective.countable, e.hasTightGeodesics_iff.mpr ht⟩⟩

/-- By `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding`, every subsurface curve
graph in `Type u` quasi-isometrically embeds into a positive-rank product of metric trees. -/
theorem IsSubsurfaceCurveGraph.exists_admitsTreeProductEmbedding.{u} {V : Type u}
    {Γ : SimpleGraph V} (h : Γ.IsSubsurfaceCurveGraph) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m V h.connected.metricSpace.toPseudoMetricSpace := by
  have : Countable V := h.countable
  exact h.hasTightGeodesics.exists_admitsTreeProductEmbedding

/-- Simultaneous uniform rank-`ℓ` `(L', C')` metric-tree-product embeddings for any finite family
of subsurface curve graphs `(Γ_m)_{m ∈ M}` and uniform `(L₀, C₀)` piece spaces `(X_{a, i})`.
-/
theorem exists_simultaneous_treeProduct_of_subsurfaceCurveGraph_family.{u}
    {M : Type*} [Finite M] {V : M → Type u}
    {Γ : ∀ m : M, SimpleGraph (V m)} (hCurve : ∀ m : M, (Γ m).IsSubsurfaceCurveGraph)
    {A : Type*} {I : A → Type*} {X : ∀ a, I a → Type u} [∀ a i, PseudoMetricSpace (X a i)]
    {L₀ C₀ : ℝ} (hL₀ : 1 ≤ L₀) (hC₀ : 0 ≤ C₀) {μ : ∀ a, I a → M}
    {pieceEmb : ∀ a (i : I a), X a i → V (μ a i)}
    (hPiece : ∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i))
      inferInstance (hCurve (μ a i)).connected.metricSpace.toPseudoMetricSpace L₀ C₀
      (pieceEmb a i)) :
    ∃ (ℓ : ℕ) (L' C' : ℝ), 0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
      (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
        (hCurve m).connected.metricSpace.toPseudoMetricSpace) ∧
      (∀ (a : A) (i : I a), Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (X a i)) := by
  obtain ⟨ℓ, L₁, C₁, hℓ, hL₁, hC₁, hMod, hPull⟩ :=
    @Metric.exists_uniform_piece_treeProduct_of_finite M (Σ a : A, I a) _ V
      (fun m ↦ (hCurve m).connected.metricSpace.toPseudoMetricSpace) (fun p ↦ X p.1 p.2)
      (fun p ↦ inferInstance) (fun p ↦ μ p.1 p.2) L₀ C₀ (fun p ↦ pieceEmb p.1 p.2)
      (fun m ↦ (hCurve m).exists_admitsTreeProductEmbedding) (fun p ↦ hPiece p.1 p.2)
  have hL_le : L₁ ≤ L₁ * L₀ := le_mul_of_one_le_right (zero_le_one.trans hL₁) hL₀
  have hC_le : C₁ ≤ L₁ * C₀ + C₁ :=
    le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hL₁) hC₀)
  exact ⟨ℓ, L₁ * L₀, L₁ * C₀ + C₁, hℓ, hL₁.trans hL_le, hC₁.trans hC_le,
    fun m ↦ @Metric.AdmitsTreeProductEmbeddingWith.mono_params ℓ L₁ (L₁ * L₀) C₁
      (L₁ * C₀ + C₁) (V m) (hCurve m).connected.metricSpace.toPseudoMetricSpace
      (hMod m) hL_le hC_le,
    fun a i ↦ hPull ⟨a, i⟩⟩

/-- Positive `[Nontrivial]` witness: `addCayley {(1 : ℤ)}` is a subsurface curve graph. -/
theorem isSubsurfaceCurveGraph_addCayley_int_singleton_one :
    (addCayley {(1 : ℤ)}).IsSubsurfaceCurveGraph :=
  ⟨inferInstance, hasTightGeodesics_addCayley_int_singleton_one⟩

/-- Negative `[Nontrivial]` witness: `SimpleGraph.addCayley {(1, 0), (0, 1)}` is not a subsurface
curve graph. -/
theorem not_isSubsurfaceCurveGraph_addCayley_int_prod :
    ¬ (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).IsSubsurfaceCurveGraph :=
  fun h ↦ not_hasTightGeodesics_addCayley_int_prod h.hasTightGeodesics

end SimpleGraph

namespace TopologicalSpace

/-- `Set.range annulusArc` is nontrivial since `annulusArcGraphIso` is a bijection onto `ℤ`. -/
instance instNontrivialRangeAnnulusArc : Nontrivial (Set.range annulusArc) :=
  annulusArcGraphIso.symm.injective.nontrivial

/-- Concrete topological `[Nontrivial]` witness: `annulusArcGraph` is a subsurface curve graph. -/
theorem isSubsurfaceCurveGraph_annulusArcGraph : annulusArcGraph.IsSubsurfaceCurveGraph :=
  annulusArcGraphIso.isSubsurfaceCurveGraph_iff.mpr
    SimpleGraph.isSubsurfaceCurveGraph_addCayley_int_singleton_one

/-! ### 3. Orientable Surfaces of Type `(g, b, n)` -/

/-- A topological space `X` is a *connected orientable surface of topological type `(g, b, n)`*
($\Sigma_{g, b, n}$) if it is homeomorphic to `frontier (TauCeti.handlebody g)` minus `b` open
disjoint Euclidean disks and `n` distinct interior puncture points. -/
def IsOrientableSurfaceOfType (g b n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (δ : Fin b × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        frontier (TauCeti.handlebody g)) (p : Fin n → frontier (TauCeti.handlebody g)),
    Topology.IsEmbedding δ ∧ Function.Injective p ∧ Disjoint (Set.range δ) (Set.range p) ∧
    Nonempty (X ≃ₜ ↥((δ '' (Set.univ ×ˢ
      (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∪
      Set.range p)ᶜ : Set (frontier (TauCeti.handlebody g))))

/-- Definitional unfolding of `TopologicalSpace.IsOrientableSurfaceOfType`. -/
theorem isOrientableSurfaceOfType_def (g b n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsOrientableSurfaceOfType g b n X =
      ∃ (δ : Fin b × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
            frontier (TauCeti.handlebody g)) (p : Fin n → frontier (TauCeti.handlebody g)),
        Topology.IsEmbedding δ ∧ Function.Injective p ∧
        Disjoint (Set.range δ) (Set.range p) ∧
        Nonempty (X ≃ₜ ↥((δ '' (Set.univ ×ˢ
          (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∪
          Set.range p)ᶜ : Set (frontier (TauCeti.handlebody g)))) := rfl

/-- Characterization of `TopologicalSpace.IsOrientableSurfaceOfType` by removing `b` open
disjoint Euclidean disks and `n` disjoint punctures from `frontier (TauCeti.handlebody g)`. -/
@[grind =] theorem isOrientableSurfaceOfType_iff {g b n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsOrientableSurfaceOfType g b n X ↔
      ∃ (δ : Fin b × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
            frontier (TauCeti.handlebody g)) (p : Fin n → frontier (TauCeti.handlebody g)),
        Topology.IsEmbedding δ ∧ Function.Injective p ∧
        Disjoint (Set.range δ) (Set.range p) ∧
        Nonempty (X ≃ₜ ↥((δ '' (Set.univ ×ˢ
          (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∪
          Set.range p)ᶜ : Set (frontier (TauCeti.handlebody g)))) := Iff.rfl

/-- Homeomorphisms preserve `TopologicalSpace.IsOrientableSurfaceOfType g b n`. -/
theorem _root_.Homeomorph.isOrientableSurfaceOfType_iff {g b n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsOrientableSurfaceOfType g b n X ↔ IsOrientableSurfaceOfType g b n Y :=
  ⟨fun ⟨δ, p, hδ, hp, hdisj, ⟨φ⟩⟩ ↦
      ⟨δ, p, hδ, hp, hdisj, ⟨e.symm.trans φ⟩⟩,
    fun ⟨δ, p, hδ, hp, hdisj, ⟨φ⟩⟩ ↦
      ⟨δ, p, hδ, hp, hdisj, ⟨e.trans φ⟩⟩⟩

/-- Closed orientable genus-`g` surfaces (`b = 0`, `n = 0`) are those homeomorphic to
`frontier (TauCeti.handlebody g)`. -/
theorem isOrientableSurfaceOfType_zero_zero_iff {g : ℕ} {X : Type*} [TopologicalSpace X] :
    IsOrientableSurfaceOfType g 0 0 X ↔ Nonempty (X ≃ₜ frontier (TauCeti.handlebody g)) := by
  refine ⟨fun ⟨δ, p, _, _, _, ⟨e⟩⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hempty :
        (δ '' (Set.univ ×ˢ (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          ∪ Set.range p : Set (frontier (TauCeti.handlebody g))) = ∅ := by ext; simp
    exact ⟨(e.trans (Homeomorph.setCongr (congrArg Compl.compl hempty))).trans
      ((Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ _))⟩
  · let δ : Fin 0 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        frontier (TauCeti.handlebody g) := fun x ↦ Fin.elim0 x.1
    let p : Fin 0 → frontier (TauCeti.handlebody g) := Fin.elim0
    have hδ : Topology.IsEmbedding δ :=
      { toIsInducing := { eq_induced := Subsingleton.elim _ _ }
        injective := fun x ↦ Fin.elim0 x.1 }
    have huniv :
        (δ '' (Set.univ ×ˢ (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          ∪ Set.range p : Set (frontier (TauCeti.handlebody g)))ᶜ = Set.univ := by ext; simp [p]
    exact ⟨δ, p, hδ, fun x ↦ Fin.elim0 x, by simp [δ, p],
      ⟨e.trans ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr huniv.symm))⟩⟩

private lemma mem_frontier_handlebody_real_Icc (g : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (((g + 1 : ℝ) : ℂ), t) ∈ frontier (TauCeti.handlebody g) := by
  let z : ℂ := ((g + 1 : ℝ) : ℂ)
  have hz_mem : z ∈ TauCeti.planarSurface g := by
    rw [TauCeti.mem_planarSurface]
    refine ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)], fun k ↦ ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hk : (k : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast k.2
    have hlo : (2 : ℝ)⁻¹ ≤ (g + 1 : ℝ) - (2 * (k : ℝ) + 1 - (g : ℝ)) := by linarith
    exact hlo.trans (le_abs_self _)
  refine ⟨subset_closure (TauCeti.mem_handlebody.mpr ⟨hz_mem, ht⟩), fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hdist : dist (((g + 1 + ε / 2 : ℝ) : ℂ), t) (z, t) < ε := by
    rw [Prod.dist_eq, dist_self, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show (g + 1 + ε / 2 : ℝ) - (g + 1 : ℝ) = ε / 2 by ring,
      abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]; exact half_lt_self hε
  have hz'_mem := (TauCeti.mem_handlebody.mp (hball (Metric.mem_ball.mpr hdist))).1
  have hnorm := (TauCeti.mem_planarSurface.mp hz'_mem).1
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm; linarith

/-- Every standard closed genus-`g` surface `frontier (TauCeti.handlebody g)` is infinite. -/
theorem infinite_frontier_handlebody (g : ℕ) : Infinite (frontier (TauCeti.handlebody g)) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨(((g + 1 : ℝ) : ℂ), 1 / ((n : ℝ) + 1)),
      mem_frontier_handlebody_real_Icc g
        ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity],
          div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩ :
      frontier (TauCeti.handlebody g))) fun a b hab ↦ ?_
  have h2 := congrArg (fun x : frontier (TauCeti.handlebody g) ↦ x.1.2) hab
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  exact Nat.cast_inj.mp (add_right_cancel (by
    have := (div_eq_div_iff ha.ne' hb.ne').mp h2; linarith : (a : ℝ) + 1 = (b : ℝ) + 1))

/-- Every standard closed genus-`g` surface `frontier (TauCeti.handlebody g)` is nontrivial. -/
instance instNontrivialFrontierHandlebody (g : ℕ) :
    Nontrivial (frontier (TauCeti.handlebody g)) :=
  have := infinite_frontier_handlebody g; inferInstance

/-- Positive `[Nontrivial]` witness: `frontier (TauCeti.handlebody g)` has type `(g, 0, 0)`. -/
theorem isOrientableSurfaceOfType_frontier_handlebody (g : ℕ) :
    IsOrientableSurfaceOfType g 0 0 (frontier (TauCeti.handlebody g)) :=
  isOrientableSurfaceOfType_zero_zero_iff.mpr ⟨Homeomorph.refl _⟩

/-- Universe-polymorphic `[Nontrivial]` witness: `ULift.{u} (frontier (TauCeti.handlebody g))` has
surface type `(g, 0, 0)` in `Type u`. -/
theorem isOrientableSurfaceOfType_ulift_frontier_handlebody.{u} (g : ℕ) :
    IsOrientableSurfaceOfType g 0 0 (ULift.{u} (frontier (TauCeti.handlebody g))) :=
  isOrientableSurfaceOfType_zero_zero_iff.mpr ⟨Homeomorph.ulift⟩

/-- Active complexity witness for the closed genus-$2$ handlebody boundary
`frontier (TauCeti.handlebody 2)`: $\xi(2, 0, 0) = 3 \ge 2$. -/
theorem two_le_surfaceComplexity_genus_two : 2 ≤ surfaceComplexity 2 0 0 := by
  rw [two_le_surfaceComplexity_iff]; norm_num

/-- Concrete basepoint `(((2 : ℝ) : ℂ), (1 : ℝ))` on the closed genus-$1$ handlebody boundary
`frontier (TauCeti.handlebody 1)`. -/
noncomputable def oncePuncturedTorusPuncture : frontier (TauCeti.handlebody 1) :=
  ⟨(((2 : ℝ) : ℂ), (1 : ℝ)), by
    have h := mem_frontier_handlebody_real_Icc 1 (t := (1 : ℝ)) ⟨by norm_num, le_rfl⟩
    rwa [show (((1 : ℕ) + 1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at h⟩

/-- Underlying coordinates of `TopologicalSpace.oncePuncturedTorusPuncture` in `ℂ × ℝ`. -/
@[simp, grind =] theorem coe_oncePuncturedTorusPuncture :
    (oncePuncturedTorusPuncture : ℂ × ℝ) = (((2 : ℝ) : ℂ), (1 : ℝ)) := rfl

/-- The concrete once-punctured torus $\Sigma_{1, 0, 1}$, realized as the closed genus-$1$
handlebody boundary `frontier (TauCeti.handlebody 1)` minus `oncePuncturedTorusPuncture`. -/
abbrev oncePuncturedTorus : Type :=
  ↥(({oncePuncturedTorusPuncture}ᶜ : Set (frontier (TauCeti.handlebody 1))))

/-- Definitional unfolding of `TopologicalSpace.oncePuncturedTorus`. -/
theorem oncePuncturedTorus_def :
    oncePuncturedTorus =
      ↥(({oncePuncturedTorusPuncture}ᶜ : Set (frontier (TauCeti.handlebody 1)))) := rfl

/-- The concrete once-punctured torus `oncePuncturedTorus` is infinite. -/
theorem infinite_oncePuncturedTorus : Infinite oncePuncturedTorus := by
  have : Infinite (frontier (TauCeti.handlebody 1)) := infinite_frontier_handlebody 1
  have hinf :
      ({oncePuncturedTorusPuncture}ᶜ : Set (frontier (TauCeti.handlebody 1))).Infinite := by
    simpa [Set.compl_eq_univ_sdiff] using
      Set.infinite_univ.sdiff (Set.finite_singleton oncePuncturedTorusPuncture)
  exact hinf.to_subtype

/-- `oncePuncturedTorus` is nontrivial. -/
instance instNontrivialOncePuncturedTorus : Nontrivial oncePuncturedTorus :=
  have := infinite_oncePuncturedTorus; inferInstance

/-- Positive `[Nontrivial]` punctured witness: `oncePuncturedTorus` has surface type `(1, 0, 1)`. -/
theorem isOrientableSurfaceOfType_oncePuncturedTorus :
    IsOrientableSurfaceOfType 1 0 1 oncePuncturedTorus := by
  let δ : Fin 0 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      frontier (TauCeti.handlebody 1) := fun x ↦ Fin.elim0 x.1
  let p : Fin 1 → frontier (TauCeti.handlebody 1) := fun _ ↦ oncePuncturedTorusPuncture
  have hδ : Topology.IsEmbedding δ :=
    { toIsInducing := { eq_induced := Subsingleton.elim _ _ }
      injective := fun x ↦ Fin.elim0 x.1 }
  have hp : Function.Injective p := fun i j _ ↦ Subsingleton.elim i j
  have hset : ({oncePuncturedTorusPuncture}ᶜ : Set (frontier (TauCeti.handlebody 1))) =
      (δ '' (Set.univ ×ˢ (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∪
        Set.range p)ᶜ := by ext x; simp [δ, p]
  exact ⟨δ, p, hδ, hp, Set.disjoint_left.mpr fun _ ⟨x, _⟩ _ ↦ Fin.elim0 x.1,
    ⟨Homeomorph.setCongr hset⟩⟩

/-- Threshold complexity check for the once-punctured torus $\Sigma_{1, 0, 1}$:
$\xi(1, 0, 1) = 1$, sitting strictly below the $\xi \ge 2$ regime. -/
theorem surfaceComplexity_oncePuncturedTorus : surfaceComplexity 1 0 1 = 1 := by
  rw [surfaceComplexity_def]; norm_num

/-- Negative `[Nontrivial]` witness: `Fin 2` is not an orientable surface of type `(g, 0, 0)`. -/
theorem not_isOrientableSurfaceOfType_zero_fin_two (g : ℕ) :
    ¬ IsOrientableSurfaceOfType g 0 0 (Fin 2) := by
  intro h; obtain ⟨e⟩ := isOrientableSurfaceOfType_zero_zero_iff.mp h
  have : Infinite (frontier (TauCeti.handlebody g)) := infinite_frontier_handlebody g
  have : Finite (frontier (TauCeti.handlebody g)) := Finite.of_equiv (Fin 2) e.toEquiv
  exact not_finite (frontier (TauCeti.handlebody g))

end TopologicalSpace
