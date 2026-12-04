module

public import PaperLib.Geometry.Hyperbolic.CarrierGraph.Basic

/-!
# Relative Edge Length, Minimal-Length Carrier Graphs, and Single-Edge Chains

Subgraph and total geodesic lengths, essential cycles, relative edge lengths outside $1$-thickened
relative convex hulls, trivalent minimal-length carrier graphs, single-edge chains of spanning
subgraphs, rel-vertices Stallings $2$-core convex-hull control, White–Biringer–Souto carrier-graph
chain predicates, dimension-$1$ sharpness refutations under standard Lean axioms, and the explicit
single-loop `circleCarrierGraph` on `circleManifold L hL`.

## Main definitions

* `PaperLib.Geometry.Hyperbolic.CarrierGraph.subgraphLength`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.totalLength`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.HasEssentialCycles`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.relativeEdgeLength`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.HasRelativeLengthBound`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.HasCoreHullControl`
* `PaperLib.Geometry.Hyperbolic.CarrierGraph.IsLengthMinimal`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.IsMinimalCarrierGraph`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.IsSingleEdgeChain`
* `PaperLib.Geometry.Hyperbolic.CarrierGraph.HasMinimalCarrierGraphs`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.HasBoundedLengthChains`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.HasRelVerticesCoreControl`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.HasMinimalCarrierChainControl`
* `PaperLib.Geometry.Hyperbolic.CarrierGraph.circleBouquetOrientation`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.circleBoostGen`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.circleCarrierGraph`

## Main results

* `PaperLib.Geometry.Hyperbolic.CarrierGraph.smul_relThickenedConvexHull_conj`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.relativeEdgeLength_smulLift`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.exists_mem_cthickening_dist_le_relativeEdgeLength`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.edgeLength_le_of_relativeEdgeLength`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.edgeLift_mem_cthickening_of_relativeEdgeLength`
* `PaperLib.Geometry.Hyperbolic.CarrierGraph.IsMinimalCarrierGraph.two_le_rank`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.IsMinimalCarrierGraph.ncard_vertexSet_eq`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.IsMinimalCarrierGraph.cyclomaticNumber_eq_rank`
* `PaperLib.Geometry.Hyperbolic.CarrierGraph.hasMinimalCarrierChainControl_of_components`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.not_hasMinimalCarrierGraphs_zero`,
  `PaperLib.Geometry.Hyperbolic.CarrierGraph.not_hasMinimalCarrierChainControl_zero`
* `PaperLib.Geometry.Hyperbolic.CarrierGraph.circleCarrierGraph_hasEssentialCycles_and_chain`

## References

* M. E. White (2002), *Injectivity radius and fundamental groups of hyperbolic 3-manifolds*,
  *Comm. Anal. Geom.* **10**, no. 2, 377–395, DOI `10.4310/cag.2002.v10.n2.a6`.
* I. Biringer and J. Souto (2011), *A finiteness theorem for hyperbolic 3-manifolds*,
  *J. Lond. Math. Soc. (2)* **84**, no. 1, 227–242, DOI `10.1112/jlms/jdq106`.
* I. Biringer and J. Souto (2019), *Ranks of mapping tori via the curve complex*,
  *J. Reine Angew. Math.* **748**, 153–172, Propositions 2.2 and 5.8.
-/

public section

open Filter Metric Set Topology TauCeti
open scoped Graph InnerProductSpace Pointwise

namespace PaperLib.Geometry.Hyperbolic.CarrierGraph

section SubgraphAndRelativeLength

variable {m : ℕ} {M : ClosedHypManifold m} {V E : Type*} [Fintype V] [Fintype E]

/-- Total geodesic length of a subgraph $H$ inside a carrier graph $X$. -/
noncomputable def subgraphLength (X : CarrierGraph M V E) (H : Graph V E) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (· ∈ E(H)), X.edgeLength e

/-- Characterization of `subgraphLength` as a finite sum over `E(H)`. -/
theorem subgraphLength_def (X : CarrierGraph M V E) (H : Graph V E)
    [DecidablePred (· ∈ E(H))] :
    subgraphLength X H = ∑ e ∈ Finset.univ.filter (· ∈ E(H)), X.edgeLength e := by
  classical
  unfold subgraphLength
  congr 1
  ext e
  simp

/-- `subgraphLength` is always nonnegative. -/
theorem subgraphLength_nonneg (X : CarrierGraph M V E) (H : Graph V E) :
    0 ≤ subgraphLength X H := by
  classical
  rw [subgraphLength_def]
  exact Finset.sum_nonneg fun e _ ↦ X.edgeLength_nonneg e

/-- Monotonicity of `subgraphLength` with respect to subgraph inclusion. -/
theorem subgraphLength_mono (X : CarrierGraph M V E) {H₁ H₂ : Graph V E} (h : H₁ ≤ H₂) :
    subgraphLength X H₁ ≤ subgraphLength X H₂ := by
  classical
  rw [subgraphLength_def, subgraphLength_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ he ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact h.edgeSet_mono he)
    (fun e _ _ ↦ X.edgeLength_nonneg e)

/-- Any subgraph with empty edge set has length `0`. -/
theorem subgraphLength_of_edgeSet_empty (X : CarrierGraph M V E) {H : Graph V E}
    (hE : E(H) = ∅) : subgraphLength X H = 0 := by
  classical
  rw [subgraphLength_def]
  exact Finset.sum_eq_zero fun _ he ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE, mem_empty_iff_false] at he

/-- The empty subgraph `⊥` has length `0`. -/
@[simp] theorem subgraphLength_bot (X : CarrierGraph M V E) : subgraphLength X ⊥ = 0 :=
  subgraphLength_of_edgeSet_empty X Graph.edgeSet_bot

/-- Inserting a fresh edge $e \notin E(Y)$ adds `X.edgeLength e` to `subgraphLength`. -/
theorem subgraphLength_insert (X : CarrierGraph M V E) {H Y : Graph V E} {e : E}
    (hE : E(H) = insert e E(Y)) (he : e ∉ E(Y)) :
    subgraphLength X H = X.edgeLength e + subgraphLength X Y := by
  classical
  rw [subgraphLength_def, subgraphLength_def,
    show Finset.univ.filter (· ∈ E(H)) = insert e (Finset.univ.filter (· ∈ E(Y))) by
      ext f; simp [hE], Finset.sum_insert (by simp [he])]

/-- Subadditivity of `subgraphLength` when `E(H) ⊆ E(W₁) ∪ E(W₂)`. -/
theorem subgraphLength_le_add_of_edgeSet_subset_union (X : CarrierGraph M V E)
    {H W₁ W₂ : Graph V E} (hsub : E(H) ⊆ E(W₁) ∪ E(W₂)) :
    subgraphLength X H ≤ subgraphLength X W₁ + subgraphLength X W₂ := by
  classical
  rw [subgraphLength_def, subgraphLength_def, subgraphLength_def]
  set sH := Finset.univ.filter (· ∈ E(H))
  set s₁ := Finset.univ.filter (· ∈ E(W₁))
  set s₂ := Finset.univ.filter (· ∈ E(W₂))
  have hs : sH ⊆ s₁ ∪ s₂ := fun f hf ↦ by
    simp only [sH, s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hsub hf
  have h1 : ∑ e ∈ sH, X.edgeLength e ≤ ∑ e ∈ s₁ ∪ s₂, X.edgeLength e :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun e _ _ ↦ X.edgeLength_nonneg e
  have h2 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := X.edgeLength)
  have h3 : 0 ≤ ∑ e ∈ s₁ ∩ s₂, X.edgeLength e :=
    Finset.sum_nonneg fun e _ ↦ X.edgeLength_nonneg e
  linarith

/-- Total geodesic length of a carrier graph $X$, equal to the sum of geodesic lengths over
`E(X.graph)`. -/
noncomputable def totalLength (X : CarrierGraph M V E) : ℝ :=
  subgraphLength X X.graph

/-- Unfolding characterization of `totalLength`. -/
theorem totalLength_def (X : CarrierGraph M V E) :
    totalLength X = subgraphLength X X.graph := by rfl

/-- `totalLength` is always nonnegative. -/
theorem totalLength_nonneg (X : CarrierGraph M V E) : 0 ≤ totalLength X :=
  subgraphLength_nonneg X X.graph

/-- Every subgraph `H ≤ X.graph` has length at most `totalLength X`. -/
theorem subgraphLength_le_totalLength (X : CarrierGraph M V E) {H : Graph V E}
    (h : H ≤ X.graph) : subgraphLength X H ≤ totalLength X :=
  subgraphLength_mono X h

/-- Every non-tree connected subgraph $H \le X$ has, in every component elevation $C$ of $H$, a
nontrivial stabilizer element $\gamma \in \mathrm{compStab}(C)$ of translation length at most
`subgraphLength X H`. -/
@[expose] def HasEssentialCycles (X : CarrierGraph M V E) : Prop :=
  ∀ {H : Graph V E}, H ≤ X.graph → H.Connected → ¬ H.IsTree →
    ∀ {C : Graph (M.subgroup × V) (M.subgroup × E)}, X.IsLiftComp H C →
      ∃ γ ∈ X.compStab C, γ ≠ 1 ∧ translationLength γ ≤ subgraphLength X H

/-- Unfolding characterization of `HasEssentialCycles`. -/
theorem hasEssentialCycles_def (X : CarrierGraph M V E) :
    HasEssentialCycles X =
      (∀ {H : Graph V E}, H ≤ X.graph → H.Connected → ¬ H.IsTree →
        ∀ {C : Graph (M.subgroup × V) (M.subgroup × E)}, X.IsLiftComp H C →
          ∃ γ ∈ X.compStab C, γ ≠ 1 ∧ translationLength γ ≤ subgraphLength X H) := rfl

/-- Equivalence characterization of `HasEssentialCycles`. -/
theorem hasEssentialCycles_iff {X : CarrierGraph M V E} :
    HasEssentialCycles X ↔
      ∀ {H : Graph V E}, H ≤ X.graph → H.Connected → ¬ H.IsTree →
        ∀ {C : Graph (M.subgroup × V) (M.subgroup × E)}, X.IsLiftComp H C →
          ∃ γ ∈ X.compStab C, γ ≠ 1 ∧ translationLength γ ≤ subgraphLength X H := Iff.rfl

/-- Relative length of an edge lift $\sigma$ of $e$ outside the $1$-neighborhoods of the
$\varepsilon$-thickened convex hulls of component elevations $C_1, C_2$. -/
noncomputable def relativeEdgeLength (X : CarrierGraph M V E) (ε : ℝ) (e : E)
    (σ : ℝ → HypSpace m) (C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)) : ℝ :=
  geodesicOutsideLength σ (X.edgeLength e)
    (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₁) (X.compStab C₁) ε))
    (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₂) (X.compStab C₂) ε))

/-- Unfolding characterization of `relativeEdgeLength`. -/
theorem relativeEdgeLength_def (X : CarrierGraph M V E) (ε : ℝ) (e : E)
    (σ : ℝ → HypSpace m) (C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)) :
    relativeEdgeLength X ε e σ C₁ C₂ =
      geodesicOutsideLength σ (X.edgeLength e)
        (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₁) (X.compStab C₁) ε))
        (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₂) (X.compStab C₂) ε)) :=
  by rfl

/-- `relativeEdgeLength` is always nonnegative. -/
theorem relativeEdgeLength_nonneg (X : CarrierGraph M V E) (ε : ℝ) (e : E)
    (σ : ℝ → HypSpace m) (C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)) :
    0 ≤ relativeEdgeLength X ε e σ C₁ C₂ :=
  geodesicOutsideLength_nonneg (X.edgeLength_nonneg e) _ _

private lemma smul_minInvariantClosedConvexHull_conj
    (γ : OrthochronousLorentz (HypVec m))
    (Γ : Subgroup (OrthochronousLorentz (HypVec m))) :
    γ • Metric.minInvariantClosedConvexHull (X := HypSpace m) Γ =
      Metric.minInvariantClosedConvexHull (X := HypSpace m) (conjSubgroup γ Γ) := by
  by_cases hbot : Γ = ⊥
  · subst hbot
    have hcbot : conjSubgroup γ (⊥ : Subgroup _) = ⊥ := by
      ext g; simp only [mem_conjSubgroup_iff, Subgroup.mem_bot]
      exact ⟨fun h ↦ by have := congrArg (fun u ↦ γ * u * γ⁻¹) h; simpa [mul_assoc] using this,
        fun h ↦ by subst h; group⟩
    rw [hcbot, Metric.minInvariantClosedConvexHull_bot, Set.smul_set_empty]
  · have hcne : conjSubgroup γ Γ ≠ ⊥ := fun h0 ↦ hbot (by
      ext g; simp only [Subgroup.mem_bot]
      refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ Γ.one_mem⟩
      have h1 : γ * g * γ⁻¹ = 1 :=
        Subgroup.mem_bot.mp (h0 ▸ mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hg))
      have := congrArg (fun u ↦ γ⁻¹ * u * γ) h1; simpa [mul_assoc] using this)
    have hsub : ∀ (h : OrthochronousLorentz (HypVec m))
        (Λ : Subgroup (OrthochronousLorentz (HypVec m))),
        Λ ≠ ⊥ → conjSubgroup h Λ ≠ ⊥ →
        h • Metric.minInvariantClosedConvexHull (X := HypSpace m) Λ ⊆
          Metric.minInvariantClosedConvexHull (X := HypSpace m) (conjSubgroup h Λ) := by
      intro h Λ hΛ hΛ'; rw [Set.smul_set_subset_iff]; intro x hx
      rw [Metric.minInvariantClosedConvexHull_def] at hx ⊢
      split_ifs at hx with h1
      · exact (hΛ h1).elim
      · split_ifs with h2
        · exact (hΛ' h2).elim
        · simp only [mem_iInter] at hx ⊢; intro C hCne hCcl hCcvx hCinv
          have hC'inv : ∀ g ∈ Λ, (g • ·) '' (h⁻¹ • C) ⊆ h⁻¹ • C := by
            rintro g hg _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            exact ⟨(h * g * h⁻¹) • y,
              hCinv _ (mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hg))
                ⟨y, hy, rfl⟩, by simp [mul_smul]⟩
          obtain ⟨y, hyC, hxy⟩ := hx (h⁻¹ • C) (hCne.image _)
            ((IsometryEquiv.constSMul h⁻¹).toHomeomorph.isClosedMap C hCcl)
            (Metric.isGeodesicallyConvex_isometryEquiv_image (IsometryEquiv.constSMul h⁻¹) hCcvx)
            hC'inv
          simpa [← hxy] using hyC
    refine subset_antisymm (hsub γ Γ hbot hcne) ?_
    have hinv_eq : conjSubgroup γ⁻¹ (conjSubgroup γ Γ) = Γ := by
      ext x; simp [mem_conjSubgroup_iff, mul_assoc]
    have hback := hsub γ⁻¹ (conjSubgroup γ Γ) hcne (by rw [hinv_eq]; exact hbot)
    rw [hinv_eq] at hback; intro y hy; exact ⟨γ⁻¹ • y, hback ⟨y, hy, rfl⟩, smul_inv_smul γ y⟩

/-- Equivariance of `Metric.relThickenedConvexHull` under Lorentz isometries. -/
theorem smul_relThickenedConvexHull_conj
    (γ : OrthochronousLorentz (HypVec m)) (S : Set (HypSpace m))
    (Γ : Subgroup (OrthochronousLorentz (HypVec m))) (ε : ℝ) :
    γ • Metric.relThickenedConvexHull S Γ ε =
      Metric.relThickenedConvexHull (γ • S) (conjSubgroup γ Γ) ε := by
  rw [Metric.relThickenedConvexHull_def, Metric.relThickenedConvexHull_def,
    Metric.smul_closedGeodesicConvexHull, Set.smul_set_union,
    Metric.thickenedConvexHull_def, Metric.thickenedConvexHull_def,
    Metric.smul_closedGeodesicConvexHull, Set.smul_set_union,
    smul_minInvariantClosedConvexHull_conj, Metric.conj_thinPart]; rfl

/-- Deck-transformation invariance of `relativeEdgeLength`. -/
theorem relativeEdgeLength_smulLift (X : CarrierGraph M V E) (ε : ℝ) (e : E)
    (σ : ℝ → HypSpace m) (C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)) (γ : M.subgroup) :
    relativeEdgeLength X ε e (fun t ↦ γ.1 • σ t) (X.smulLift γ C₁) (X.smulLift γ C₂) =
      relativeEdgeLength X ε e σ C₁ C₂ := by
  rw [relativeEdgeLength_def, relativeEdgeLength_def, X.realize_smulLift, X.realize_smulLift,
    X.compStab_smulLift, X.compStab_smulLift,
    ← smul_relThickenedConvexHull_conj γ.1 (X.realize C₁) (X.compStab C₁) ε,
    ← smul_relThickenedConvexHull_conj γ.1 (X.realize C₂) (X.compStab C₂) ε,
    ← Metric.smul_cthickening γ.1 1 _, ← Metric.smul_cthickening γ.1 1 _,
    geodesicOutsideLength_smul]

private lemma cthickening_relHull_props (X : CarrierGraph M V E)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) (ε : ℝ) :
    IsClosed (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C) (X.compStab C) ε)) ∧
      Metric.IsGeodesicallyConvex
        (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C) (X.compStab C) ε)) ∧
      X.realize C ⊆
        Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C) (X.compStab C) ε) :=
  ⟨Metric.isClosed_cthickening,
    Metric.isGeodesicallyConvex_cthickening
      (Metric.isGeodesicallyConvex_relThickenedConvexHull _ _ _) zero_le_one,
    fun _ hx ↦ Metric.self_subset_cthickening _ (Metric.subset_relThickenedConvexHull _ _ _ hx)⟩

/-- Existence of points in the $1$-neighborhoods of the relative thickened convex hulls at
distance at most `relativeEdgeLength X ε e σ C₁ C₂`. -/
theorem exists_mem_cthickening_dist_le_relativeEdgeLength (X : CarrierGraph M V E)
    {ε : ℝ} {e : E} (he : e ∈ E(X.graph)) {σ : ℝ → HypSpace m} (hσ : X.IsEdgeLift e σ)
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)}
    (h0 : σ 0 ∈ X.realize C₁) (h1 : σ 1 ∈ X.realize C₂) :
    ∃ p₁ ∈ Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₁) (X.compStab C₁) ε),
      ∃ p₂ ∈ Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₂) (X.compStab C₂) ε),
        dist p₁ p₂ ≤ relativeEdgeLength X ε e σ C₁ C₂ :=
  let ⟨hc₁, hcv₁, hs₁⟩ := cthickening_relHull_props X C₁ ε
  let ⟨hc₂, hcv₂, hs₂⟩ := cthickening_relHull_props X C₂ ε
  exists_mem_dist_le_geodesicOutsideLength (hσ.isConstSpeedGeodesic he)
    hc₁ hcv₁ hc₂ hcv₂ (hs₁ h0) (hs₂ h1)

/-- Edge length upper bound in terms of diameters of the $1$-thickened relative convex hulls and
`relativeEdgeLength`. -/
theorem edgeLength_le_of_relativeEdgeLength (X : CarrierGraph M V E)
    {ε : ℝ} {e : E} (he : e ∈ E(X.graph)) {σ : ℝ → HypSpace m} (hσ : X.IsEdgeLift e σ)
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)}
    (h0 : σ 0 ∈ X.realize C₁) (h1 : σ 1 ∈ X.realize C₂)
    (hb₁ : Bornology.IsBounded
      (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₁) (X.compStab C₁) ε)))
    (hb₂ : Bornology.IsBounded
      (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₂) (X.compStab C₂) ε))) :
    X.edgeLength e ≤
      Metric.diam
        (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₁) (X.compStab C₁) ε)) +
      Metric.diam
        (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₂) (X.compStab C₂) ε)) +
      relativeEdgeLength X ε e σ C₁ C₂ :=
  let ⟨hc₁, hcv₁, hs₁⟩ := cthickening_relHull_props X C₁ ε
  let ⟨hc₂, hcv₂, hs₂⟩ := cthickening_relHull_props X C₂ ε
  length_le_diam_add_diam_add_geodesicOutsideLength (hσ.isConstSpeedGeodesic he)
    hc₁ hcv₁ hb₁ hc₂ hcv₂ hb₂ (hs₁ h0) (hs₂ h1)

/-- Every point on an edge lift lies in a controlled thickening of the first endpoint's
$1$-thickened relative convex hull. -/
theorem edgeLift_mem_cthickening_of_relativeEdgeLength (X : CarrierGraph M V E)
    {ε : ℝ} {e : E} (he : e ∈ E(X.graph)) {σ : ℝ → HypSpace m} (hσ : X.IsEdgeLift e σ)
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)}
    (h0 : σ 0 ∈ X.realize C₁) (h1 : σ 1 ∈ X.realize C₂)
    (hb₂ : Bornology.IsBounded
      (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₂) (X.compStab C₂) ε))) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      σ t ∈ Metric.cthickening
        (relativeEdgeLength X ε e σ C₁ C₂ +
          Metric.diam
            (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₂) (X.compStab C₂) ε)))
        (Metric.cthickening 1 (Metric.relThickenedConvexHull (X.realize C₁) (X.compStab C₁) ε)) :=
  let ⟨hc₁, hcv₁, hs₁⟩ := cthickening_relHull_props X C₁ ε
  let ⟨hc₂, hcv₂, hs₂⟩ := cthickening_relHull_props X C₂ ε
  geodesic_mem_cthickening_of_geodesicOutsideLength (hσ.isConstSpeedGeodesic he)
    hc₁ hcv₁ hc₂ hcv₂ hb₂ (hs₁ h0) (hs₂ h1)

/-- Elevation-independent relative length bound $< L$ for edge $e$ with respect to $Y \le X$: for
every lifted edge $\sigma$ topologically incident (`IsIncidentEdgeLift`) to component elevations
`C₁, C₂` of connected components `W₁, W₂` of `Y`, the relative edge length outside the
$1$-neighborhoods of their $\varepsilon$-thickened relative convex hulls is strictly less than
`L`. -/
@[expose] def HasRelativeLengthBound (X : CarrierGraph M V E) (Y : Graph V E) (ε L : ℝ)
    (e : E) : Prop :=
  ∀ {W₁ W₂ : Graph V E} {σ : ℝ → HypSpace m}
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)},
    W₁.IsConnectedComponentOf Y → W₂.IsConnectedComponentOf Y →
    X.IsLiftComp W₁ C₁ → X.IsLiftComp W₂ C₂ →
    X.IsIncidentEdgeLift e σ C₁ C₂ →
    relativeEdgeLength X ε e σ C₁ C₂ < L

/-- Unfolding characterization of `HasRelativeLengthBound`. -/
theorem hasRelativeLengthBound_def (X : CarrierGraph M V E) (Y : Graph V E) (ε L : ℝ) (e : E) :
    HasRelativeLengthBound X Y ε L e =
      (∀ {W₁ W₂ : Graph V E} {σ : ℝ → HypSpace m}
        {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)},
        W₁.IsConnectedComponentOf Y → W₂.IsConnectedComponentOf Y →
        X.IsLiftComp W₁ C₁ → X.IsLiftComp W₂ C₂ →
        X.IsIncidentEdgeLift e σ C₁ C₂ →
        relativeEdgeLength X ε e σ C₁ C₂ < L) := rfl

/-- Core hull control on a carrier graph $X$: every Stallings $2$-core component elevation $C'$ of
a non-tree connected subgraph $H \le X$ has geometric realization inside the
$C(|E(H^{\mathrm{core}})|)$-neighborhood of the $\varepsilon$-thickened convex hull of
`X.compStab C'`. -/
@[expose] def HasCoreHullControl (X : CarrierGraph M V E) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  (∀ d, 0 ≤ C d) ∧ Monotone C ∧
  ∀ {H : Graph V E}, H ≤ X.graph → H.Connected → ¬ H.IsTree →
    ∀ {C' : Graph (M.subgroup × V) (M.subgroup × E)}, X.IsLiftComp H.twoCore C' →
      X.realize C' ⊆ Metric.cthickening (C E(H.twoCore).ncard)
        (Metric.thickenedConvexHull (X := HypSpace m) (X.compStab C') ε)

/-- Unfolding characterization of `HasCoreHullControl`. -/
theorem hasCoreHullControl_def (X : CarrierGraph M V E) (ε : ℝ) (C : ℕ → ℝ) :
    HasCoreHullControl X ε C =
      ((∀ d, 0 ≤ C d) ∧ Monotone C ∧
        ∀ {H : Graph V E}, H ≤ X.graph → H.Connected → ¬ H.IsTree →
          ∀ {C' : Graph (M.subgroup × V) (M.subgroup × E)}, X.IsLiftComp H.twoCore C' →
            X.realize C' ⊆ Metric.cthickening (C E(H.twoCore).ncard)
              (Metric.thickenedConvexHull (X := HypSpace m) (X.compStab C') ε)) := rfl

/-- Length-minimality of a carrier graph $X$ on $M$ among all finite carrier graphs of $M$ with
cyclomatic number at most $\mathrm{rank}(M)$. -/
@[expose] def IsLengthMinimal (X : CarrierGraph M V E) : Prop :=
  ∀ (V' E' : Type) [Fintype V'] [Fintype E'] (Y : CarrierGraph M V' E'),
    Y.graph.cyclomaticNumber ≤ M.rank → totalLength X ≤ totalLength Y

/-- Unfolding characterization of `IsLengthMinimal`. -/
theorem isLengthMinimal_def (X : CarrierGraph M V E) :
    IsLengthMinimal X =
      (∀ (V' E' : Type) [Fintype V'] [Fintype E'] (Y : CarrierGraph M V' E'),
        Y.graph.cyclomaticNumber ≤ M.rank → totalLength X ≤ totalLength Y) := rfl

/-- Equivalence characterization of `IsLengthMinimal`. -/
theorem isLengthMinimal_iff {X : CarrierGraph M V E} :
    IsLengthMinimal X ↔
      ∀ (V' E' : Type) [Fintype V'] [Fintype E'] (Y : CarrierGraph M V' E'),
        Y.graph.cyclomaticNumber ≤ M.rank → totalLength X ≤ totalLength Y := Iff.rfl

/-- Minimal-length trivalent geodesic carrier graph on a closed hyperbolic manifold $M$
(White 2002; Biringer–Souto 2011): every non-tree connected subgraph has an essential cycle
(`HasEssentialCycles`), every vertex of `X.graph` is trivalent (`degree = 3`), `X.graph` has
$3 (\mathrm{rank}(M) - 1)$ edges, and `X` minimizes total geodesic length among all finite
carrier graphs of $M$ with cyclomatic number at most $\mathrm{rank}(M)$ (`IsLengthMinimal`). -/
@[expose] def IsMinimalCarrierGraph (X : CarrierGraph M V E) : Prop :=
  HasEssentialCycles X ∧
  (∀ v ∈ V(X.graph), X.graph.degree v = 3) ∧
  E(X.graph).ncard = 3 * (M.rank - 1) ∧
  IsLengthMinimal X

/-- Unfolding characterization of `IsMinimalCarrierGraph`. -/
theorem isMinimalCarrierGraph_def (X : CarrierGraph M V E) :
    IsMinimalCarrierGraph X =
      (HasEssentialCycles X ∧
        (∀ v ∈ V(X.graph), X.graph.degree v = 3) ∧
        E(X.graph).ncard = 3 * (M.rank - 1) ∧
        IsLengthMinimal X) := rfl

/-- Equivalence characterization of `IsMinimalCarrierGraph`. -/
theorem isMinimalCarrierGraph_iff {X : CarrierGraph M V E} :
    IsMinimalCarrierGraph X ↔
      HasEssentialCycles X ∧
      (∀ v ∈ V(X.graph), X.graph.degree v = 3) ∧
      E(X.graph).ncard = 3 * (M.rank - 1) ∧
      IsLengthMinimal X := Iff.rfl

private lemma three_mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet
    {X : CarrierGraph M V E} (hdeg : ∀ v ∈ V(X.graph), X.graph.degree v = 3) :
    3 * V(X.graph).ncard = 2 * E(X.graph).ncard := by
  have hsum := X.graph.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  let S := (Set.toFinite V(X.graph)).toFinset
  have hScard : S.card = V(X.graph).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum' : ∑ v ∈ S, X.graph.degree v = 2 * E(X.graph).ncard := by simpa [S] using hsum
  have h3 : ∑ v ∈ S, X.graph.degree v = 3 * S.card := by
    calc ∑ v ∈ S, X.graph.degree v
        = ∑ _v ∈ S, 3 := Finset.sum_congr rfl fun v hv ↦ hdeg v ((Set.Finite.mem_toFinset _).mp hv)
      _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every closed hyperbolic manifold admitting a minimal trivalent carrier graph has rank at least
$2$. -/
theorem IsMinimalCarrierGraph.two_le_rank {X : CarrierGraph M V E}
    (hX : IsMinimalCarrierGraph X) : 2 ≤ M.rank := by
  have hhandshake := three_mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet hX.2.1
  have hVpos : 0 < V(X.graph).ncard :=
    Set.ncard_pos (Set.toFinite V(X.graph)) |>.mpr X.connected.nonempty
  have hE := hX.2.2.1
  omega

/-- Every minimal trivalent carrier graph has exactly $2 (\mathrm{rank}(M) - 1)$ vertices. -/
theorem IsMinimalCarrierGraph.ncard_vertexSet_eq {X : CarrierGraph M V E}
    (hX : IsMinimalCarrierGraph X) : V(X.graph).ncard = 2 * (M.rank - 1) := by
  have hhandshake := three_mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet hX.2.1
  have hE := hX.2.2.1
  omega

/-- Every minimal trivalent carrier graph has cyclomatic number equal to $\mathrm{rank}(M)$. -/
theorem IsMinimalCarrierGraph.cyclomaticNumber_eq_rank {X : CarrierGraph M V E}
    (hX : IsMinimalCarrierGraph X) : X.graph.cyclomaticNumber = M.rank := by
  have hcomp : X.graph.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr X.connected
  have hcyc := X.graph.ncard_vertexSet_add_cyclomaticNumber
  rw [hcomp] at hcyc
  have hV := hX.ncard_vertexSet_eq
  have hE := hX.2.2.1
  have hr := hX.two_le_rank
  omega

/-- A single-edge chain $V(X) = Y_0 \subset Y_1 \subset \dots \subset Y_k = X$ of spanning
subgraphs of a carrier graph $X$, where each step inserts a fresh edge of relative length $< L$
with respect to $Y_i$ and $\varepsilon$. -/
@[expose] def IsSingleEdgeChain (X : CarrierGraph M V E) (ε L : ℝ) (k : ℕ)
    (Y : Fin (k + 1) → Graph V E) : Prop :=
  (Y 0 ≤s X.graph ∧ E(Y 0) = ∅) ∧
  Y (Fin.last k) = X.graph ∧
  ∀ i : Fin k, Y i.castSucc ≤s Y i.succ ∧
    ∃ e ∈ E(X.graph), e ∉ E(Y i.castSucc) ∧ E(Y i.succ) = insert e E(Y i.castSucc) ∧
      HasRelativeLengthBound X (Y i.castSucc) ε L e

/-- Unfolding characterization of `IsSingleEdgeChain`. -/
theorem isSingleEdgeChain_def (X : CarrierGraph M V E) (ε L : ℝ) (k : ℕ)
    (Y : Fin (k + 1) → Graph V E) :
    IsSingleEdgeChain X ε L k Y =
      ((Y 0 ≤s X.graph ∧ E(Y 0) = ∅) ∧
        Y (Fin.last k) = X.graph ∧
        ∀ i : Fin k, Y i.castSucc ≤s Y i.succ ∧
          ∃ e ∈ E(X.graph), e ∉ E(Y i.castSucc) ∧ E(Y i.succ) = insert e E(Y i.castSucc) ∧
            HasRelativeLengthBound X (Y i.castSucc) ε L e) := rfl

end SubgraphAndRelativeLength

/-! ### White–Biringer–Souto Minimal-Carrier Chain/Core Predicates and Dimension-1 Sharpness -/

section CarrierPredicates

/-- Existence of a minimal-length trivalent carrier graph for every closed hyperbolic
$(m + 1)$-manifold (White 2002). -/
@[expose] def HasMinimalCarrierGraphs (m : ℕ) : Prop :=
  ∀ M : ClosedHypManifold m,
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (X : CarrierGraph M V E),
      IsMinimalCarrierGraph X

/-- Unfolding characterization of `HasMinimalCarrierGraphs`. -/
theorem hasMinimalCarrierGraphs_def (m : ℕ) :
    HasMinimalCarrierGraphs m =
      (∀ M : ClosedHypManifold m,
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (X : CarrierGraph M V E),
          IsMinimalCarrierGraph X) := rfl

/-- Equivalence characterization of `HasMinimalCarrierGraphs`. -/
theorem hasMinimalCarrierGraphs_iff {m : ℕ} :
    HasMinimalCarrierGraphs m ↔
      ∀ M : ClosedHypManifold m,
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (X : CarrierGraph M V E),
          IsMinimalCarrierGraph X := Iff.rfl

/-- Uniform bounded-length single-edge chain property for all minimal-length trivalent carrier
graphs in dimension $m + 1$ at scale $\varepsilon$ (Biringer–Souto 2019, Prop. 2.2). -/
@[expose] def HasBoundedLengthChains (m : ℕ) (ε L : ℝ) : Prop :=
  0 < L ∧ ∀ (M : ClosedHypManifold m) (V E : Type) [Fintype V] [Fintype E]
    (X : CarrierGraph M V E), IsMinimalCarrierGraph X →
      ∃ (k : ℕ) (Y : Fin (k + 1) → Graph V E), IsSingleEdgeChain X ε L k Y

/-- Unfolding characterization of `HasBoundedLengthChains`. -/
theorem hasBoundedLengthChains_def (m : ℕ) (ε L : ℝ) :
    HasBoundedLengthChains m ε L =
      (0 < L ∧ ∀ (M : ClosedHypManifold m) (V E : Type) [Fintype V] [Fintype E]
        (X : CarrierGraph M V E), IsMinimalCarrierGraph X →
          ∃ (k : ℕ) (Y : Fin (k + 1) → Graph V E), IsSingleEdgeChain X ε L k Y) := rfl

/-- Equivalence characterization of `HasBoundedLengthChains`. -/
theorem hasBoundedLengthChains_iff {m : ℕ} {ε L : ℝ} :
    HasBoundedLengthChains m ε L ↔
      0 < L ∧ ∀ (M : ClosedHypManifold m) (V E : Type) [Fintype V] [Fintype E]
        (X : CarrierGraph M V E), IsMinimalCarrierGraph X →
          ∃ (k : ℕ) (Y : Fin (k + 1) → Graph V E), IsSingleEdgeChain X ε L k Y := Iff.rfl

/-- Monotonicity of `HasBoundedLengthChains` in the relative length bound $L$. -/
theorem HasBoundedLengthChains.mono {m : ℕ} {ε L₁ L₂ : ℝ} (hle : L₁ ≤ L₂)
    (h : HasBoundedLengthChains m ε L₁) : HasBoundedLengthChains m ε L₂ := by
  refine ⟨h.1.trans_le hle, fun M V E _ _ X hX ↦ ?_⟩
  obtain ⟨k, Y, hY⟩ := h.2 M V E X hX
  refine ⟨k, Y, hY.1, hY.2.1, fun i ↦ ?_⟩
  obtain ⟨hspan, e, heX, henot, heins, hrel⟩ := hY.2.2 i
  refine ⟨hspan, e, heX, henot, heins, ?_⟩
  intro W₁ W₂ σ C₁ C₂ hW₁ hW₂ hC₁ hC₂ hinc
  exact (hrel hW₁ hW₂ hC₁ hC₂ hinc).trans_le hle

/-- Uniform rel-vertices Stallings $2$-core convex-hull control for all minimal-length trivalent
carrier graphs in dimension $m + 1$ at scale $\varepsilon$ (Biringer–Souto 2019, Prop. 5.8). -/
@[expose] def HasRelVerticesCoreControl (m : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  (∀ d, 0 ≤ C d) ∧ Monotone C ∧
    ∀ (M : ClosedHypManifold m) (V E : Type) [Fintype V] [Fintype E]
      (X : CarrierGraph M V E), IsMinimalCarrierGraph X → HasCoreHullControl X ε C

/-- Unfolding characterization of `HasRelVerticesCoreControl`. -/
theorem hasRelVerticesCoreControl_def (m : ℕ) (ε : ℝ) (C : ℕ → ℝ) :
    HasRelVerticesCoreControl m ε C =
      ((∀ d, 0 ≤ C d) ∧ Monotone C ∧
        ∀ (M : ClosedHypManifold m) (V E : Type) [Fintype V] [Fintype E]
          (X : CarrierGraph M V E), IsMinimalCarrierGraph X → HasCoreHullControl X ε C) := rfl

/-- Equivalence characterization of `HasRelVerticesCoreControl`. -/
theorem hasRelVerticesCoreControl_iff {m : ℕ} {ε : ℝ} {C : ℕ → ℝ} :
    HasRelVerticesCoreControl m ε C ↔
      (∀ d, 0 ≤ C d) ∧ Monotone C ∧
        ∀ (M : ClosedHypManifold m) (V E : Type) [Fintype V] [Fintype E]
          (X : CarrierGraph M V E), IsMinimalCarrierGraph X → HasCoreHullControl X ε C := Iff.rfl

/-- Combined existence of minimal-length trivalent carrier graphs equipped with bounded-length
single-edge chains ($L > 0$) and rel-vertices Stallings $2$-core convex-hull control ($C$) in
dimension $m + 1$ at scale $\varepsilon$. -/
@[expose] def HasMinimalCarrierChainControl (m : ℕ) (ε L : ℝ) (C : ℕ → ℝ) : Prop :=
  0 < L ∧ ∀ M : ClosedHypManifold m,
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (X : CarrierGraph M V E),
      IsMinimalCarrierGraph X ∧ HasCoreHullControl X ε C ∧
        ∃ (k : ℕ) (Y : Fin (k + 1) → Graph V E), IsSingleEdgeChain X ε L k Y

/-- Unfolding characterization of `HasMinimalCarrierChainControl`. -/
theorem hasMinimalCarrierChainControl_def (m : ℕ) (ε L : ℝ) (C : ℕ → ℝ) :
    HasMinimalCarrierChainControl m ε L C =
      (0 < L ∧ ∀ M : ClosedHypManifold m,
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (X : CarrierGraph M V E),
          IsMinimalCarrierGraph X ∧ HasCoreHullControl X ε C ∧
            ∃ (k : ℕ) (Y : Fin (k + 1) → Graph V E), IsSingleEdgeChain X ε L k Y) := rfl

/-- Equivalence characterization of `HasMinimalCarrierChainControl`. -/
theorem hasMinimalCarrierChainControl_iff {m : ℕ} {ε L : ℝ} {C : ℕ → ℝ} :
    HasMinimalCarrierChainControl m ε L C ↔
      0 < L ∧ ∀ M : ClosedHypManifold m,
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (X : CarrierGraph M V E),
          IsMinimalCarrierGraph X ∧ HasCoreHullControl X ε C ∧
            ∃ (k : ℕ) (Y : Fin (k + 1) → Graph V E), IsSingleEdgeChain X ε L k Y := Iff.rfl

/-- Combining White's minimal-length carrier graph existence (`HasMinimalCarrierGraphs`),
Biringer–Souto's bounded-length chain existence (`HasBoundedLengthChains`), and Biringer–Souto's
rel-vertices core hull control (`HasRelVerticesCoreControl`) yields
`HasMinimalCarrierChainControl`. -/
theorem hasMinimalCarrierChainControl_of_components {m : ℕ} {ε L : ℝ} {C : ℕ → ℝ}
    (hMin : HasMinimalCarrierGraphs m) (hChain : HasBoundedLengthChains m ε L)
    (hCore : HasRelVerticesCoreControl m ε C) :
    HasMinimalCarrierChainControl m ε L C := by
  refine ⟨hChain.1, fun M ↦ ?_⟩
  obtain ⟨V, E, hFV, hFE, X, hX⟩ := hMin M
  exact ⟨V, E, hFV, hFE, X, hX, hCore.2.2 M V E X hX, hChain.2 M V E X hX⟩

private lemma isTree_of_connected_edgeSet_empty_aux {V E : Type*} {G : Graph V E} (hG : G.Connected)
    (hE : E(G) = ∅) : G.IsTree := by
  refine (Graph.isTree_def G).mpr ⟨hG, Graph.isForest_def.mpr fun x p hp ↦ ?_⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons e h _ =>
    have he : e ∈ E(G) := h.edge_mem
    rw [hE] at he
    exact he

/-- **Dimension-$1$ refutation of `HasMinimalCarrierGraphs`**: in dimension $n = 1$ ($m = 0$), the
hyperbolic circle `circleManifold 1 zero_lt_one` has rank $1$, contradicting `2 ≤ M.rank` for any
minimal trivalent carrier graph. -/
theorem not_hasMinimalCarrierGraphs_zero : ¬ HasMinimalCarrierGraphs 0 := by
  intro hMin
  let M : ClosedHypManifold 0 := circleManifold 1 zero_lt_one
  obtain ⟨V, E, hFV, hFE, X, hX⟩ := hMin M
  have hr : 2 ≤ M.rank := hX.two_le_rank
  rw [show M.rank = 1 from circleManifold_rank 1 zero_lt_one] at hr
  omega

/-- Dimension-$1$ refutation of `HasMinimalCarrierChainControl`. -/
theorem not_hasMinimalCarrierChainControl_zero {ε L : ℝ} {C : ℕ → ℝ} :
    ¬ HasMinimalCarrierChainControl 0 ε L C := fun h ↦
  not_hasMinimalCarrierGraphs_zero fun M ↦
    let ⟨V, E, hFV, hFE, X, hX, _, _⟩ := h.2 M
    ⟨V, E, hFV, hFE, X, hX⟩

end CarrierPredicates

/-! ### Explicit Single-Loop `circleCarrierGraph` on `circleManifold` -/

section CircleCarrierWitness

private lemma lorentzBoost_zpow_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : ℤ) :
    lorentzBoost (E := E) t ^ k = lorentzBoost (E := E) ((k : ℝ) * t) := by
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      lorentzBoost_pow (E := E) t n
  | negSucc n =>
    rw [zpow_negSucc, lorentzBoost_pow, lorentzBoost_inv]
    congr 1; simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring

private lemma dist_lorentzBoost_origin_zero (a b : ℝ) :
    dist (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) a •
        (HyperboloidSpace.origin : HypSpace 0))
      (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) b •
        (HyperboloidSpace.origin : HypSpace 0)) = |b - a| := by
  rw [← dist_smul (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (-a)),
    ← mul_smul, ← mul_smul, ← lorentzBoost_add, ← lorentzBoost_add,
    neg_add_cancel, lorentzBoost_zero, one_smul]
  refine Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr (abs_nonneg _)) ?_
  rw [HyperboloidSpace.cosh_dist, HyperboloidSpace.val_origin,
    HyperboloidSpace.toHyperboloid_smul, OrthochronousLorentz.coe_smul_hyperboloid,
    HyperboloidSpace.val_origin, lorentzBoost_apply_base, lorentzForm_apply]
  simp [neg_add_eq_sub, Real.cosh_abs]

private lemma circleGraph_trichotomy_aux {H : Graph (Fin 1) (Fin 1)}
    (hH : H ≤ Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))) (hconn : H.Connected) :
    (H = Graph.bouquet (0 : Fin 1) (∅ : Set (Fin 1)) ∧ E(H) = ∅ ∧ H.IsTree) ∨
      (H = Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1)) ∧ ¬ H.IsTree) := by
  have hV : V(H) = {0} := Set.Subset.antisymm (hH.vertexSet_mono.trans (by simp))
    (Set.singleton_subset_iff.mpr (by
      obtain ⟨v, hv⟩ := hconn.nonempty; rwa [Fin.eq_zero v] at hv))
  have hHb : H = Graph.bouquet 0 E(H) := Graph.eq_bouquet_iff.mpr hV
  by_cases h0 : (0 : Fin 1) ∈ E(H)
  · have hE : E(H) = {0} := Set.Subset.antisymm (hH.edgeSet_mono.trans (by simp))
      (Set.singleton_subset_iff.mpr h0)
    have hEq : H = Graph.bouquet 0 {0} := by rwa [← hE]
    exact Or.inr ⟨hEq, hEq ▸ (Graph.bouquet_singleton_existsUnique_isPath_and_not_isTree 0 0).2⟩
  · have hE : E(H) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ h0 (Fin.eq_zero e ▸ he)
    exact Or.inl ⟨by rwa [← hE], hE, isTree_of_connected_edgeSet_empty_aux hconn hE⟩

private lemma circleBouquet_twoCore_aux :
    (Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).twoCore =
      Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1)) :=
  Graph.twoCore_eq_self_iff.mpr fun v hv ↦ by
    rw [Graph.vertexSet_bouquet, Set.mem_singleton_iff] at hv; subst hv
    rw [Graph.eDegree_bouquet, Set.encard_singleton, mul_one]

/-- Canonical orientation of the single-vertex, single-loop bouquet `Graph.bouquet 0 {0}`. -/
def circleBouquetOrientation :
    (Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).Orientation where
  tail _ := ⟨0, by simp⟩
  head _ := ⟨0, by simp⟩
  isLink e := by
    obtain ⟨e, he⟩ := e
    fin_cases e
    simp

/-- Generator of `(circleManifold L hL).subgroup`. -/
noncomputable def circleBoostGen (L : ℝ) (hL : 0 < L) : (circleManifold L hL).subgroup :=
  ⟨(lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L : OrthochronousLorentz (HypVec 0)),
    Subgroup.mem_zpowers _⟩

/-- Concrete voltage/covering carrier-graph on the closed hyperbolic $1$-manifold
`circleManifold L hL`: a single-vertex, single-loop bouquet `Graph.bouquet 0 {0}` with vertex lift
`origin` and holonomy `circleBoostGen L hL`, whose universal-cover lift is a bi-infinite path over
$\mathbb{Z} \cong \langle b_L \rangle$. -/
noncomputable def circleCarrierGraph (L : ℝ) (hL : 0 < L) :
    CarrierGraph (circleManifold L hL) (Fin 1) (Fin 1) where
  graph := Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))
  connected := Graph.componentCount_eq_one_iff.mp
    (Graph.componentCount_banana (Set.singleton_nonempty 0))
  nonemptyV := ⟨0⟩
  orient := circleBouquetOrientation
  vertexLift _ := HyperboloidSpace.origin
  edgeHolonomy _ := circleBoostGen L hL
  liftConnected := by
    let G := Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))
    let g₀ : (circleManifold L hL).subgroup := circleBoostGen L hL
    let LG := liftGraphAux G circleBouquetOrientation (fun _ : Fin 1 ↦ g₀) G
    have hstep : ∀ γ : (circleManifold L hL).subgroup,
        LG.IsLink (γ, 0) (γ, 0) (γ * g₀, 0) := fun γ ↦
      ⟨by simp [G], by simp [G, circleBouquetOrientation],
        Or.inl ⟨by simp [circleBouquetOrientation], by simp [circleBouquetOrientation]⟩⟩
    have hzpow_reach : ∀ k : ℤ, LG.Reachable (1, 0) (g₀ ^ k, 0) := by
      intro k
      induction k using Int.induction_on with
      | zero => exact Graph.Reachable.refl (by simp [LG, G])
      | succ n ih =>
        rw [zpow_add, zpow_one]
        exact ih.trans (hstep (g₀ ^ (n : ℤ))).reachable
      | pred n ih =>
        have hstep_inv : LG.IsLink (g₀ ^ (-(n : ℤ) - 1), 0)
            (g₀ ^ (-(n : ℤ) - 1), 0) (g₀ ^ (-(n : ℤ)), 0) := by
          have hmul : g₀ ^ (-(n : ℤ) - 1) * g₀ = g₀ ^ (-(n : ℤ)) := by group
          simpa only [hmul] using hstep (g₀ ^ (-(n : ℤ) - 1))
        exact ih.trans hstep_inv.symm.reachable
    refine Graph.connected_iff_forall_reachable.mpr
      ⟨⟨(1, 0), by change (0 : Fin 1) ∈ V(G); simp [G]⟩, fun p q _ _ ↦ ?_⟩
    obtain ⟨γ₁, v₁⟩ := p
    obtain ⟨γ₂, v₂⟩ := q
    rw [Fin.eq_zero v₁, Fin.eq_zero v₂]
    obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp γ₁.2
    obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp γ₂.2
    have hγ₁ : γ₁ = g₀ ^ k₁ := Subtype.ext hk₁.symm
    have hγ₂ : γ₂ = g₀ ^ k₂ := Subtype.ext hk₂.symm
    rw [hγ₁, hγ₂]
    exact (hzpow_reach k₁).symm.trans (hzpow_reach k₂)

/-- Underlying graph of `circleCarrierGraph L hL`. -/
@[simp] theorem circleCarrierGraph_graph (L : ℝ) (hL : 0 < L) :
    (circleCarrierGraph L hL).graph = Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1)) := by rfl

/-- Vertex lift of `circleCarrierGraph L hL`. -/
@[simp] theorem circleCarrierGraph_vertexLift (L : ℝ) (hL : 0 < L) (v : Fin 1) :
    (circleCarrierGraph L hL).vertexLift v = HyperboloidSpace.origin := by rfl

/-- Edge holonomy of `circleCarrierGraph L hL`. -/
@[simp] theorem circleCarrierGraph_edgeHolonomy (L : ℝ) (hL : 0 < L) (e : Fin 1) :
    (circleCarrierGraph L hL).edgeHolonomy e = circleBoostGen L hL := by rfl

/-- Edge geodesic length of `circleCarrierGraph L hL`. -/
@[simp] theorem circleCarrierGraph_edgeLength (L : ℝ) (hL : 0 < L) (e : Fin 1) :
    (circleCarrierGraph L hL).edgeLength e = L := by
  rw [Fin.eq_zero e]
  have he : (0 : Fin 1) ∈ E((circleCarrierGraph L hL).graph) := by simp
  rw [CarrierGraph.edgeLength_of_mem _ he, circleCarrierGraph_vertexLift,
    circleCarrierGraph_vertexLift, circleCarrierGraph_edgeHolonomy]
  have horig : (HyperboloidSpace.origin : HypSpace 0) =
      lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) 0 • (HyperboloidSpace.origin : HypSpace 0) := by
    simp
  rw [horig]
  change dist (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) 0 •
      (HyperboloidSpace.origin : HypSpace 0))
    (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) L •
      (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) 0 •
        (HyperboloidSpace.origin : HypSpace 0))) = L
  rw [← mul_smul, ← lorentzBoost_add, add_zero, dist_lorentzBoost_origin_zero, sub_zero,
    abs_of_pos hL]

/-- Total geodesic length of `circleCarrierGraph L hL` equals `L`. -/
@[simp] theorem circleCarrierGraph_totalLength (L : ℝ) (hL : 0 < L) :
    totalLength (circleCarrierGraph L hL) = L := by
  classical
  rw [totalLength_def, subgraphLength_def]
  have hfilt :
      Finset.univ.filter (· ∈ E((circleCarrierGraph L hL).graph)) = ({0} : Finset (Fin 1)) := by
    ext e; fin_cases e; simp
  rw [hfilt, Finset.sum_singleton, circleCarrierGraph_edgeLength]

private lemma hypSpace_dim_one_eq_lorentzBoost_aux (p : HypSpace 0) :
    ∃ s : ℝ, p = lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) s •
      (HyperboloidSpace.origin : HypSpace 0) := by
  let s : ℝ := Real.arsinh (p.toHyperboloid.1.2.snd)
  have hfst : p.toHyperboloid.1.2.fst = 0 := Subsingleton.elim _ _
  have hsq := p.time_sq
  rw [WithLp.prod_norm_sq_eq_of_L2, hfst, norm_zero, zero_pow two_ne_zero, zero_add,
    Real.norm_eq_abs, sq_abs] at hsq
  have hch := Real.cosh_sq_sub_sinh_sq s; rw [Real.sinh_arsinh] at hch
  refine ⟨s, HyperboloidSpace.ext ?_⟩
  rw [HyperboloidSpace.toHyperboloid_smul,
    OrthochronousLorentz.coe_smul_hyperboloid, HyperboloidSpace.val_origin,
    lorentzBoost_apply_base]
  exact Prod.ext (by nlinarith [p.time_pos, Real.cosh_pos s])
    ((WithLp.ext_iff 2).mpr (Prod.ext hfst (Real.sinh_arsinh _).symm))

private lemma minInvariantClosedConvexHull_circleManifold_aux (L : ℝ) (hL : 0 < L) :
    Metric.minInvariantClosedConvexHull (X := HypSpace 0) (circleManifold L hL).subgroup =
      Set.univ := by
  let g₀ : OrthochronousLorentz (HypVec 0) :=
    lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L
  have hg₀_ne : g₀ ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun g : OrthochronousLorentz (HypVec 0) ↦ (g (1, 0)).2.snd) h1
    simp only [g₀, coe_lorentzBoostSO, lorentzBoost_apply_base, WithLp.toLp_snd] at h
    linarith [Real.sinh_pos_iff.mpr hL, (show Real.sinh L = 0 from h)]
  rw [eq_univ_iff_forall]
  intro x
  rw [Metric.minInvariantClosedConvexHull_def]
  split_ifs with hbot
  · exact absurd (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g₀)) hg₀_ne
  · simp only [Set.mem_iInter]
    intro C ⟨y, hyC⟩ _ hCcvx hCinv
    obtain ⟨sx, rfl⟩ := hypSpace_dim_one_eq_lorentzBoost_aux x
    obtain ⟨sy, rfl⟩ := hypSpace_dim_one_eq_lorentzBoost_aux y
    set k₁ : ℤ := Int.floor ((sx - sy) / L)
    have hk1_le : sy + (k₁ : ℝ) * L ≤ sx := by
      have := (le_div_iff₀ hL).mp (Int.floor_le ((sx - sy) / L)); linarith
    have hle_aL : sx ≤ (sy + (k₁ : ℝ) * L) + L := by
      have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((sx - sy) / L)); linarith
    have hmem : ∀ k : ℤ, lorentzBoost (E := EuclideanSpace ℝ (Fin 0))
        (sy + (k : ℝ) * L) • (HyperboloidSpace.origin : HypSpace 0) ∈ C :=
      fun k ↦ by
        have h1 := hCinv (g₀ ^ k) (Subgroup.zpow_mem_zpowers g₀ k) ⟨_, hyC, rfl⟩
        simpa only [g₀, coe_lorentzBoostSO, lorentzBoost_zpow_aux, ← mul_smul,
          ← lorentzBoost_add, add_comm] using h1
    set a : ℝ := sy + (k₁ : ℝ) * L
    let σ : ℝ → HypSpace 0 := fun t ↦
      lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (a + t * L) •
        (HyperboloidSpace.origin : HypSpace 0)
    have hσ : IsGeodesicSegment σ (σ 0) (σ 1) :=
      ⟨rfl, rfl, fun s _ t _ ↦ by
        rw [dist_lorentzBoost_origin_zero, dist_lorentzBoost_origin_zero]
        simp only [zero_mul, add_zero, one_mul, add_sub_cancel_left,
          show a + t * L - (a + s * L) = (t - s) * L by ring, abs_mul, abs_of_pos hL,
          abs_sub_comm]⟩
    have hσ0 : σ 0 ∈ C := by simpa [σ, a] using hmem k₁
    have hσ1 : σ 1 ∈ C := by
      have harg : sy + ((k₁ + 1 : ℤ) : ℝ) * L = a + 1 * L := by simp only [a]; push_cast; ring
      have h2 := hmem (k₁ + 1)
      rw [harg] at h2; exact h2
    have htIcc : (sx - a) / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).mpr (by linarith)⟩
    have hσt : σ ((sx - a) / L) =
        lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) sx •
          (HyperboloidSpace.origin : HypSpace 0) := by
      simp only [σ, div_mul_cancel₀ _ hL.ne', add_sub_cancel]
    exact hσt ▸ Metric.isGeodesicallyConvex_iff.1 hCcvx hσ hσ0 hσ1 _ htIcc

/-- **Positive non-vacuity properties of `circleCarrierGraph`**: on `circleManifold L hL` ($L > 0$),
`circleCarrierGraph L hL` satisfies essential cycles, rel-vertices core hull control with constant
`0`, and admits a $1$-step single-edge chain of relative length $< L + 1$ for every
$\varepsilon \in \mathbb{R}$, while failing `IsMinimalCarrierGraph` because
$\mathrm{rank}(S^1_L) = 1 < 2$. -/
theorem circleCarrierGraph_hasEssentialCycles_and_chain (L : ℝ) (hL : 0 < L) (ε : ℝ) :
    HasEssentialCycles (circleCarrierGraph L hL) ∧
    HasCoreHullControl (circleCarrierGraph L hL) ε (fun _ ↦ 0) ∧
    (∃ Y : Fin 2 → Graph (Fin 1) (Fin 1),
      IsSingleEdgeChain (circleCarrierGraph L hL) ε (L + 1) 1 Y) ∧
    ¬ IsMinimalCarrierGraph (circleCarrierGraph L hL) := by
  let g₀ : OrthochronousLorentz (HypVec 0) :=
    lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L
  have hg₀_ne : g₀ ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun g : OrthochronousLorentz (HypVec 0) ↦ (g (1, 0)).2.snd) h1
    simp only [g₀, coe_lorentzBoostSO, lorentzBoost_apply_base, WithLp.toLp_snd] at h
    linarith [Real.sinh_pos_iff.mpr hL, (show Real.sinh L = 0 from h)]
  have hg₀_len : translationLength g₀ = L := by
    rw [show g₀ = lorentzBoost L from rfl, lorentzBoost_eq_similarity,
      translationLength_lorentzSimilarity, Real.log_exp, abs_of_pos hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H hHle hHconn hHnt C hC
    rw [circleCarrierGraph_graph] at hHle
    rcases circleGraph_trichotomy_aux hHle hHconn with ⟨_, _, ht⟩ | ⟨rfl, _⟩
    · exact (hHnt ht).elim
    · rw [← circleCarrierGraph_graph L hL] at hC
      have hstab : (circleCarrierGraph L hL).compStab C = (circleManifold L hL).subgroup :=
        ((circleCarrierGraph L hL).compStab_eq_subgroup_of_isLiftComp_graph hC).2
      refine ⟨g₀, hstab ▸ Subgroup.mem_zpowers g₀, hg₀_ne, ?_⟩
      rw [hg₀_len, show subgraphLength (circleCarrierGraph L hL) (Graph.bouquet 0 {0}) =
        totalLength (circleCarrierGraph L hL) from rfl, circleCarrierGraph_totalLength]
  · refine ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun {H} hHle hHconn hHnt {C'} hC' ↦ ?_⟩
    rw [circleCarrierGraph_graph] at hHle
    rcases circleGraph_trichotomy_aux hHle hHconn with ⟨_, _, ht⟩ | ⟨rfl, _⟩
    · exact (hHnt ht).elim
    · rw [circleBouquet_twoCore_aux, ← circleCarrierGraph_graph L hL] at hC'
      have hstab : (circleCarrierGraph L hL).compStab C' = (circleManifold L hL).subgroup :=
        ((circleCarrierGraph L hL).compStab_eq_subgroup_of_isLiftComp_graph hC').2
      intro x _
      apply Metric.self_subset_cthickening
      rw [hstab]
      exact Metric.minInvariantClosedConvexHull_subset_thickenedConvexHull _ _
        (by rw [minInvariantClosedConvexHull_circleManifold_aux L hL]; exact mem_univ x)
  · let Y : Fin 2 → Graph (Fin 1) (Fin 1) := fun i ↦
      if i = 0 then Graph.bouquet (0 : Fin 1) (∅ : Set (Fin 1))
      else Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))
    have hY0 : Y 0 = Graph.bouquet 0 ∅ := rfl
    have hY1 : Y 1 = Graph.bouquet 0 {0} := rfl
    have hV0 : V(Y 0) = {0} := by rw [hY0, Graph.vertexSet_bouquet]
    have hV1 : V(Y 1) = {0} := by rw [hY1, Graph.vertexSet_bouquet]
    have hVG : V((circleCarrierGraph L hL).graph) = {0} := by
      rw [circleCarrierGraph_graph, Graph.vertexSet_bouquet]
    have hspan0 : Y 0 ≤s (circleCarrierGraph L hL).graph :=
      ⟨⟨by rw [hV0, hVG], fun _ _ _ h ↦ by rw [hY0] at h; simp at h⟩, by rw [hV0, hVG]⟩
    have hspan01 : Y 0 ≤s Y 1 :=
      ⟨⟨by rw [hV0, hV1], fun _ _ _ h ↦ by rw [hY0] at h; simp at h⟩, by rw [hV0, hV1]⟩
    refine ⟨Y, ⟨hspan0, by rw [hY0]; simp⟩, rfl, fun i ↦ ?_⟩
    rw [Fin.eq_zero i]
    refine ⟨hspan01, 0, by simp, by rw [Fin.castSucc_zero, hY0]; simp,
      by rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, hY0, hY1]; simp, ?_⟩
    intro W₁ W₂ σ C₁ C₂ _ _ _ _ hinc
    have h0' : σ 0 ∈ Metric.cthickening 1
        (Metric.relThickenedConvexHull ((circleCarrierGraph L hL).realize C₁)
          ((circleCarrierGraph L hL).compStab C₁) ε) :=
      (cthickening_relHull_props (circleCarrierGraph L hL) C₁ ε).2.2 hinc.zero_mem_realize
    have h1' : σ 1 ∈ Metric.cthickening 1
        (Metric.relThickenedConvexHull ((circleCarrierGraph L hL).realize C₂)
          ((circleCarrierGraph L hL).compStab C₂) ε) :=
      (cthickening_relHull_props (circleCarrierGraph L hL) C₂ ε).2.2 hinc.one_mem_realize
    have hb_le : sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ Metric.cthickening 1
        (Metric.relThickenedConvexHull ((circleCarrierGraph L hL).realize C₂)
          ((circleCarrierGraph L hL).compStab C₂) ε)} ≤ 1 :=
      csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ ⟨right_mem_Icc.2 zero_le_one, h1'⟩
    have ha_ge : 0 ≤ sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ Metric.cthickening 1
        (Metric.relThickenedConvexHull ((circleCarrierGraph L hL).realize C₁)
          ((circleCarrierGraph L hL).compStab C₁) ε)} :=
      le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ⟨left_mem_Icc.2 zero_le_one, h0'⟩
    have hmax : max 0 (sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ Metric.cthickening 1
        (Metric.relThickenedConvexHull ((circleCarrierGraph L hL).realize C₂)
          ((circleCarrierGraph L hL).compStab C₂) ε)} -
      sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ Metric.cthickening 1
        (Metric.relThickenedConvexHull ((circleCarrierGraph L hL).realize C₁)
          ((circleCarrierGraph L hL).compStab C₁) ε)}) ≤ 1 :=
      max_le zero_le_one (by linarith)
    have hle : relativeEdgeLength (circleCarrierGraph L hL) ε 0 σ C₁ C₂ ≤ L := by
      rw [relativeEdgeLength_def, geodesicOutsideLength_def, circleCarrierGraph_edgeLength]
      nlinarith
    linarith
  · intro hmin
    have hr := hmin.two_le_rank
    rw [circleManifold_rank L hL] at hr
    omega

end CircleCarrierWitness

end PaperLib.Geometry.Hyperbolic.CarrierGraph
