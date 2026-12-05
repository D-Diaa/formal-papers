module

public import PaperLib.Geometry.InformationGeometry.FisherRao.Simplex

/-!
# Product Probability Simplices and Exponential Coordinates

Differential-geometric foundations of the $n$-fold product probability simplex
$\mathcal{W} = (\mathcal{S}_c)^n$ (positive $n \times c$ row-stochastic matrices) in
`PaperLib.InformationGeometry`.

## Main definitions

- `coordProjProd`, `toProdEuclideanEquiv`, `rowSlice`, `TangentProductSimplex`,
  `tangentProductSimplexEquiv`, `TangentProductSimplex.toAmbient`,
  `TangentProductSimplex.toAmbientCLM`, `productTangentProj`, `productTangentProjAmbient`:
  product tangent model space and Frobenius orthogonal projection.
- `ProductSimplex`, `barycenterProductSimplex`, `ClosedProductSimplex`,
  `ClosedProductSimplex.ofOpen`: open and closed product simplices with induced topologies and dense
  embedding.
- `productSimplexChart`: global centered $m$-chart and manifold structure on `ProductSimplex n c`.
- `productExp`, `productLog`, `productECoord`, `productExpDiffeomorph`:
  exponential lifting and global $e$-coordinates on `ProductSimplex n c`.

## References

- S. Amari and H. Nagaoka, *Methods of Information Geometry*, AMS, 2007 (`10.1090/mmono/191`).
- S. Amari, *Information Geometry and Its Applications*, Springer, 2016
  (`10.1007/978-4-431-55978-8`).
- N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Springer, 2017
  (`10.1007/978-3-319-56478-4`).
-/

public section

open Bundle ChartedSpace Filter IsManifold Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace PaperLib.InformationGeometry

section TangentProductSpace

/-- Coordinate projection `EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] ℝ` onto entry `(i, j)`. -/
@[expose] def coordProjProd (n c : ℕ) (ij : Fin n × Fin c) :
    EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n × Fin c ↦ ℝ) ij

@[simp] theorem coordProjProd_apply (n c : ℕ) (ij : Fin n × Fin c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) : coordProjProd n c ij X = X ij := rfl

/-- Continuous linear equivalence `EuclideanSpace ℝ (Fin n × Fin c) ≃L[ℝ] (Fin n × Fin c → ℝ)`. -/
@[expose] def toProdEuclideanEquiv (n c : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin c) ≃L[ℝ] (Fin n × Fin c → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin c ↦ ℝ)

@[simp] theorem toProdEuclideanEquiv_apply (n c : ℕ) (X : EuclideanSpace ℝ (Fin n × Fin c))
    (ij : Fin n × Fin c) : toProdEuclideanEquiv n c X ij = X ij := rfl

@[simp] theorem toProdEuclideanEquiv_symm_apply (n c : ℕ) (f : Fin n × Fin c → ℝ)
    (ij : Fin n × Fin c) : (toProdEuclideanEquiv n c).symm f ij = f ij := rfl

/-- Row extraction map `EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] EuclideanSpace ℝ (Fin c)`. -/
@[expose] def rowSlice (n c : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] EuclideanSpace ℝ (Fin c) :=
  (toEuclideanEquiv c).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin c ↦ coordProjProd n c (i, j))

@[simp] theorem rowSlice_apply (n c : ℕ) (i : Fin n) (X : EuclideanSpace ℝ (Fin n × Fin c))
    (j : Fin c) : rowSlice n c i X j = X (i, j) := rfl

/-- Product tangent model space `(TangentSimplex c)^n` equipped with the `L²` Hilbert norm. -/
abbrev TangentProductSimplex (n c : ℕ) := PiLp 2 (fun _ : Fin n ↦ TangentSimplex c)

@[ext] theorem TangentProductSimplex.ext {n c : ℕ} {U V : TangentProductSimplex n c}
    (h : ∀ i j, (U i).1 j = (V i).1 j) : U = V := PiLp.ext fun i ↦ TangentSimplex.ext (h i)

theorem TangentProductSimplex.sum_coe {n c : ℕ} (U : TangentProductSimplex n c)
    (i : Fin n) : ∑ j : Fin c, (U i).1 j = 0 := (U i).2

/-- Continuous linear equivalence `TangentProductSimplex n c ≃L[ℝ] (Fin n → TangentSimplex c)`. -/
@[expose] def tangentProductSimplexEquiv (n c : ℕ) :
    TangentProductSimplex n c ≃L[ℝ] (Fin n → TangentSimplex c) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ TangentSimplex c)

@[simp] theorem tangentProductSimplexEquiv_apply (n c : ℕ) (U : TangentProductSimplex n c)
    (i : Fin n) : tangentProductSimplexEquiv n c U i = U i := rfl

@[simp] theorem tangentProductSimplexEquiv_symm_apply (n c : ℕ) (f : Fin n → TangentSimplex c)
    (i : Fin n) : (tangentProductSimplexEquiv n c).symm f i = f i := rfl

/-- Ambient Frobenius embedding of `V : TangentProductSimplex n c` into
`EuclideanSpace ℝ (Fin n × Fin c)`. -/
@[expose] def TangentProductSimplex.toAmbient {n c : ℕ} (V : TangentProductSimplex n c) :
    EuclideanSpace ℝ (Fin n × Fin c) := WithLp.toLp 2 fun ij ↦ (V ij.1).1 ij.2

@[simp] theorem TangentProductSimplex.toAmbient_apply {n c : ℕ} (V : TangentProductSimplex n c)
    (i : Fin n) (j : Fin c) : V.toAmbient (i, j) = (V i).1 j := rfl

@[simp] theorem TangentProductSimplex.toAmbient_zero {n c : ℕ} :
    (0 : TangentProductSimplex n c).toAmbient = 0 := rfl

@[simp] theorem TangentProductSimplex.inner_toAmbient {n c : ℕ} (U V : TangentProductSimplex n c) :
    inner ℝ U.toAmbient V.toAmbient = inner ℝ U V := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ (PiLp.inner_apply (U i).1 (V i).1).symm

@[simp] theorem TangentProductSimplex.norm_toAmbient {n c : ℕ} (V : TangentProductSimplex n c) :
    ‖V.toAmbient‖ = ‖V‖ := by
  have hsq : ‖V.toAmbient‖ ^ 2 = ‖V‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TangentProductSimplex.inner_toAmbient,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg V.toAmbient, norm_nonneg V]

/-- Isometric continuous linear embedding
`TangentProductSimplex n c →L[ℝ] EuclideanSpace ℝ (Fin n × Fin c)`. -/
@[expose] def TangentProductSimplex.toAmbientCLM (n c : ℕ) :
    TangentProductSimplex n c →L[ℝ] EuclideanSpace ℝ (Fin n × Fin c) :=
  LinearMap.mkContinuous
    { toFun := TangentProductSimplex.toAmbient
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun V ↦ by rw [one_mul]; exact (TangentProductSimplex.norm_toAmbient V).le

@[simp] theorem TangentProductSimplex.toAmbientCLM_apply (n c : ℕ) (V : TangentProductSimplex n c) :
    TangentProductSimplex.toAmbientCLM n c V = V.toAmbient := rfl

theorem TangentProductSimplex.toAmbientCLM_injective (n c : ℕ) :
    Function.Injective (TangentProductSimplex.toAmbientCLM n c) := fun _ _ h ↦
  TangentProductSimplex.ext fun i j ↦
    congrArg (fun X : EuclideanSpace ℝ (Fin n × Fin c) ↦ X (i, j)) h

end TangentProductSpace

section ProductSimplices

private def piCurryHomeomorph (n c : ℕ) : (Fin n × Fin c → ℝ) ≃ₜ (Fin n → Fin c → ℝ) where
  toEquiv := Equiv.curry (Fin n) (Fin c) ℝ
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
  continuous_invFun := continuous_pi fun ij ↦ (continuous_apply ij.2).comp (continuous_apply ij.1)

/-- Open `n × c` product probability simplex `(OpenSimplex c)^n` of positive row-stochastic
matrices. -/
@[ext]
structure ProductSimplex (n c : ℕ) where
  /-- Row distributions in `OpenSimplex c`. -/
  row : Fin n → OpenSimplex c

instance (n c : ℕ) : FunLike (ProductSimplex n c) (Fin n) (OpenSimplex c) where
  coe W := W.row; coe_injective _ _ h := ProductSimplex.ext h

@[ext] theorem ProductSimplex.ext_apply {n c : ℕ} {W₁ W₂ : ProductSimplex n c}
    (h : ∀ i : Fin n, W₁ i = W₂ i) : W₁ = W₂ := DFunLike.ext W₁ W₂ h

@[simp] theorem ProductSimplex.coe_mk {n c : ℕ} (row : Fin n → OpenSimplex c) (i : Fin n) :
    (⟨row⟩ : ProductSimplex n c) i = row i := rfl

@[simp] theorem ProductSimplex.row_apply {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) :
    W.row i = W i := rfl

/-- Entry `W i j` of `W : ProductSimplex n c`. -/
@[expose] def ProductSimplex.entry {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) (j : Fin c) :
    ℝ := (W i) j

@[simp] theorem ProductSimplex.entry_apply {n c : ℕ} (W : ProductSimplex n c) (i : Fin n)
    (j : Fin c) : W.entry i j = W i j := rfl

/-- Underlying vector of `W : ProductSimplex n c` in `EuclideanSpace ℝ (Fin n × Fin c)`. -/
@[expose] def ProductSimplex.val {n c : ℕ} (W : ProductSimplex n c) :
    EuclideanSpace ℝ (Fin n × Fin c) :=
  WithLp.toLp 2 fun ij ↦ W ij.1 ij.2

@[simp] theorem ProductSimplex.coe_val {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) (j : Fin c) :
    W.val (i, j) = W i j := rfl

theorem ProductSimplex.sum_row {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) :
    ∑ j : Fin c, W i j = 1 := (W i).sum_eq_one

theorem ProductSimplex.pos {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) (j : Fin c) :
    0 < W i j := (W i).pos j

theorem ProductSimplex.nonneg {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) (j : Fin c) :
    0 ≤ W i j := (W i).nonneg j

theorem ProductSimplex.ne_zero {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) (j : Fin c) :
    W i j ≠ 0 := (W i).ne_zero j

theorem ProductSimplex.le_one {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) (j : Fin c) :
    W i j ≤ 1 := (W i).le_one j

instance (n c : ℕ) : TopologicalSpace (ProductSimplex n c) :=
  TopologicalSpace.induced ProductSimplex.row inferInstance

theorem ProductSimplex.isEmbedding_row (n c : ℕ) : Topology.IsEmbedding
    (ProductSimplex.row : ProductSimplex n c → Fin n → OpenSimplex c) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ ProductSimplex.ext h⟩

/-- Canonical homeomorphism `ProductSimplex n c ≃ₜ (Fin n → OpenSimplex c)`. -/
@[expose] def ProductSimplex.rowHomeomorph (n c : ℕ) :
    ProductSimplex n c ≃ₜ (Fin n → OpenSimplex c) where
  toFun := ProductSimplex.row; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[continuity, fun_prop] theorem ProductSimplex.continuous_eval (n c : ℕ) (i : Fin n) :
    Continuous (fun W : ProductSimplex n c ↦ W i) :=
  (continuous_apply i).comp continuous_induced_dom

theorem ProductSimplex.isInducing_val (n c : ℕ) : Topology.IsInducing
    (ProductSimplex.val : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) := by
  rw [show (ProductSimplex.val : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) =
      (toProdEuclideanEquiv n c).symm.toHomeomorph ∘ (piCurryHomeomorph n c).symm ∘
        (Pi.map fun _ : Fin n ↦ (toEuclideanEquiv c : EuclideanSpace ℝ (Fin c) → Fin c → ℝ)) ∘
        (Pi.map fun _ : Fin n ↦ (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c))) ∘
        ProductSimplex.rowHomeomorph n c from by ext W ⟨i, j⟩; rfl]
  exact (toProdEuclideanEquiv n c).symm.toHomeomorph.isInducing.comp
    ((piCurryHomeomorph n c).symm.isInducing.comp
      ((Topology.IsInducing.piMap fun _ ↦ (toEuclideanEquiv c).toHomeomorph.isInducing).comp
        ((Topology.IsInducing.piMap fun _ ↦ OpenSimplex.isInducing_val c).comp
          (ProductSimplex.rowHomeomorph n c).isInducing)))

theorem ProductSimplex.isEmbedding_val (n c : ℕ) : Topology.IsEmbedding
    (ProductSimplex.val : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) :=
  ⟨ProductSimplex.isInducing_val n c, fun _ _ h ↦ ProductSimplex.ext_apply fun i ↦
    OpenSimplex.ext_apply fun j ↦ congrArg (fun X : EuclideanSpace ℝ (Fin n × Fin c) ↦ X (i, j)) h⟩

@[continuity, fun_prop] theorem ProductSimplex.continuous_val (n c : ℕ) :
    Continuous (ProductSimplex.val : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) :=
  (ProductSimplex.isInducing_val n c).continuous

instance (n c : ℕ) : T3Space (ProductSimplex n c) := (ProductSimplex.isEmbedding_row n c).t3Space

instance (n c : ℕ) : SecondCountableTopology (ProductSimplex n c) :=
  (ProductSimplex.isEmbedding_row n c).secondCountableTopology

/-- Uniform barycenter `(barycenterSimplex c, …, barycenterSimplex c)` in `ProductSimplex n c`. -/
@[expose] def barycenterProductSimplex (n c : ℕ) [NeZero c] : ProductSimplex n c where
  row _ := barycenterSimplex c

@[simp] theorem barycenterProductSimplex_apply (n c : ℕ) [NeZero c] (i : Fin n) :
    barycenterProductSimplex n c i = barycenterSimplex c := rfl

instance (n c : ℕ) [NeZero c] : Nonempty (ProductSimplex n c) := ⟨barycenterProductSimplex n c⟩

instance (n c : ℕ) [NeZero c] : PathConnectedSpace (ProductSimplex n c) :=
  (ProductSimplex.rowHomeomorph n c).symm.surjective.pathConnectedSpace
    (ProductSimplex.rowHomeomorph n c).symm.continuous

instance (n c : ℕ) [NeZero c] : PreconnectedSpace (ProductSimplex n c) := inferInstance

/-- Closed `n × c` product probability simplex `(ClosedSimplex c)^n` of row-stochastic matrices. -/
@[ext]
structure ClosedProductSimplex (n c : ℕ) where
  /-- Row distributions in `ClosedSimplex c`. -/
  row : Fin n → ClosedSimplex c

instance (n c : ℕ) : FunLike (ClosedProductSimplex n c) (Fin n) (ClosedSimplex c) where
  coe W := W.row; coe_injective _ _ h := ClosedProductSimplex.ext h

@[ext] theorem ClosedProductSimplex.ext_apply {n c : ℕ} {W₁ W₂ : ClosedProductSimplex n c}
    (h : ∀ i : Fin n, W₁ i = W₂ i) : W₁ = W₂ := DFunLike.ext W₁ W₂ h

@[simp] theorem ClosedProductSimplex.coe_mk {n c : ℕ} (row : Fin n → ClosedSimplex c)
    (i : Fin n) : (⟨row⟩ : ClosedProductSimplex n c) i = row i := rfl

@[simp] theorem ClosedProductSimplex.row_apply {n c : ℕ} (W : ClosedProductSimplex n c)
    (i : Fin n) : W.row i = W i := rfl

/-- Entry `W i j` of `W : ClosedProductSimplex n c`. -/
@[expose] def ClosedProductSimplex.entry {n c : ℕ} (W : ClosedProductSimplex n c)
    (i : Fin n) (j : Fin c) : ℝ := (W i) j

@[simp] theorem ClosedProductSimplex.entry_apply {n c : ℕ} (W : ClosedProductSimplex n c)
    (i : Fin n) (j : Fin c) : W.entry i j = W i j := rfl

/-- Underlying vector of `W : ClosedProductSimplex n c` in `EuclideanSpace ℝ (Fin n × Fin c)`. -/
@[expose] def ClosedProductSimplex.val {n c : ℕ} (W : ClosedProductSimplex n c) :
    EuclideanSpace ℝ (Fin n × Fin c) := WithLp.toLp 2 fun ij ↦ W ij.1 ij.2

@[simp] theorem ClosedProductSimplex.coe_val {n c : ℕ} (W : ClosedProductSimplex n c)
    (i : Fin n) (j : Fin c) : W.val (i, j) = W i j := rfl

theorem ClosedProductSimplex.sum_row {n c : ℕ} (W : ClosedProductSimplex n c)
    (i : Fin n) : ∑ j : Fin c, W i j = 1 := (W i).sum_eq_one

theorem ClosedProductSimplex.nonneg {n c : ℕ} (W : ClosedProductSimplex n c) (i : Fin n)
    (j : Fin c) : 0 ≤ W i j := (W i).nonneg j

theorem ClosedProductSimplex.le_one {n c : ℕ} (W : ClosedProductSimplex n c) (i : Fin n)
    (j : Fin c) : W i j ≤ 1 := (W i).le_one j

instance (n c : ℕ) : TopologicalSpace (ClosedProductSimplex n c) :=
  TopologicalSpace.induced ClosedProductSimplex.row inferInstance

theorem ClosedProductSimplex.isEmbedding_row (n c : ℕ) : Topology.IsEmbedding
    (ClosedProductSimplex.row : ClosedProductSimplex n c → Fin n → ClosedSimplex c) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ ClosedProductSimplex.ext h⟩

/-- Canonical homeomorphism `ClosedProductSimplex n c ≃ₜ (Fin n → ClosedSimplex c)`. -/
@[expose] def ClosedProductSimplex.rowHomeomorph (n c : ℕ) :
    ClosedProductSimplex n c ≃ₜ (Fin n → ClosedSimplex c) where
  toFun := ClosedProductSimplex.row; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

instance (n c : ℕ) : T3Space (ClosedProductSimplex n c) :=
  (ClosedProductSimplex.isEmbedding_row n c).t3Space

instance (n c : ℕ) : SecondCountableTopology (ClosedProductSimplex n c) :=
  (ClosedProductSimplex.isEmbedding_row n c).secondCountableTopology

instance (n c : ℕ) : CompactSpace (ClosedProductSimplex n c) :=
  (ClosedProductSimplex.rowHomeomorph n c).symm.compactSpace

/-- Inclusion of `ProductSimplex n c` into `ClosedProductSimplex n c`. -/
@[expose] def ClosedProductSimplex.ofOpen {n c : ℕ} (W : ProductSimplex n c) :
    ClosedProductSimplex n c where
  row i := ClosedSimplex.ofOpen (W i)

@[simp] theorem ClosedProductSimplex.ofOpen_apply {n c : ℕ} (W : ProductSimplex n c) (i : Fin n) :
    ClosedProductSimplex.ofOpen W i = ClosedSimplex.ofOpen (W i) := rfl

@[simp] theorem ClosedProductSimplex.coe_ofOpen {n c : ℕ} (W : ProductSimplex n c) :
    (ClosedProductSimplex.ofOpen W).val = W.val := rfl

/-- `ClosedProductSimplex.ofOpen` is a dense topological embedding of `ProductSimplex n c` into
`ClosedProductSimplex n c`. -/
theorem ClosedProductSimplex.isDenseInducing_ofOpen (n c : ℕ) [NeZero c] : IsDenseInducing
    (ClosedProductSimplex.ofOpen : ProductSimplex n c → ClosedProductSimplex n c) := by
  have hpi : IsDenseInducing
      (Pi.map fun _ : Fin n ↦ (ClosedSimplex.ofOpen : OpenSimplex c → ClosedSimplex c)) :=
    ⟨Topology.IsInducing.piMap fun _ ↦ (ClosedSimplex.isDenseInducing_ofOpen c).isInducing,
     DenseRange.piMap fun _ ↦ (ClosedSimplex.isDenseInducing_ofOpen c).dense⟩
  rw [show (ClosedProductSimplex.ofOpen : ProductSimplex n c → ClosedProductSimplex n c) =
      (ClosedProductSimplex.rowHomeomorph n c).symm ∘
        (Pi.map fun _ : Fin n ↦ (ClosedSimplex.ofOpen : OpenSimplex c → ClosedSimplex c)) ∘
        ProductSimplex.rowHomeomorph n c from by ext W i; rfl]
  exact ⟨(ClosedProductSimplex.rowHomeomorph n c).symm.isInducing.comp
      (hpi.isInducing.comp (ProductSimplex.rowHomeomorph n c).isInducing),
    (ClosedProductSimplex.rowHomeomorph n c).symm.surjective.denseRange.comp
      (hpi.dense.comp (ProductSimplex.rowHomeomorph n c).surjective.denseRange
        (continuous_pi fun i ↦
          (ClosedSimplex.isDenseInducing_ofOpen c).continuous.comp (continuous_apply i)))
      (ClosedProductSimplex.rowHomeomorph n c).symm.continuous⟩

end ProductSimplices

section ProductManifoldStructure

/-- Row-wise orthogonal projection
`EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] TangentProductSimplex n c`. -/
@[expose] def productTangentProj (n c : ℕ) [NeZero c] :
    EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] TangentProductSimplex n c where
  toFun X := WithLp.toLp 2 fun i ↦ tangentSimplexProj c (rowSlice n c i X)
  map_add' X Y := by ext i j; simp [map_add]
  map_smul' r X := by ext i j; simp [map_smul]
  cont := (tangentProductSimplexEquiv n c).symm.continuous.comp
    (continuous_pi fun i ↦ (tangentSimplexProj c).continuous.comp (rowSlice n c i).continuous)

@[simp] theorem productTangentProj_row (n c : ℕ) [NeZero c]
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) :
    productTangentProj n c X i = tangentSimplexProj c (rowSlice n c i X) := rfl

theorem productTangentProj_apply (n c : ℕ) [NeZero c]
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) (j : Fin c) :
    (productTangentProj n c X i).1 j = X (i, j) - (∑ k : Fin c, X (i, k)) * (c : ℝ)⁻¹ :=
  tangentSimplexProj_apply c (rowSlice n c i X) j

theorem norm_productTangentProj_le (n c : ℕ) [NeZero c]
    (X : EuclideanSpace ℝ (Fin n × Fin c)) : ‖productTangentProj n c X‖ ≤ ‖X‖ := by
  have hsq : ‖productTangentProj n c X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq_i : ‖tangentSimplexProj c (rowSlice n c i X)‖ ^ 2 ≤ ‖rowSlice n c i X‖ ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact norm_tangentSimplexProj_le c (rowSlice n c i X)
    rwa [EuclideanSpace.norm_sq_eq] at hsq_i
  nlinarith [norm_nonneg (productTangentProj n c X), norm_nonneg X]

/-- Ambient Frobenius orthogonal projection onto `TangentProductSimplex n c`. -/
@[expose] def productTangentProjAmbient (n c : ℕ) [NeZero c] :
    EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin c) :=
  (TangentProductSimplex.toAmbientCLM n c).comp (productTangentProj n c)

@[simp] theorem productTangentProj_coe (n c : ℕ) [NeZero c]
    (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    (productTangentProj n c X).toAmbient = productTangentProjAmbient n c X := rfl

@[simp] theorem productTangentProjAmbient_apply (n c : ℕ) [NeZero c]
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) (j : Fin c) :
    productTangentProjAmbient n c X (i, j) =
      X (i, j) - (∑ k : Fin c, X (i, k)) * (c : ℝ)⁻¹ := productTangentProj_apply n c X i j

@[simp] theorem productTangentProj_toAmbient (n c : ℕ) [NeZero c]
    (V : TangentProductSimplex n c) : productTangentProj n c V.toAmbient = V := by ext i j; simp

@[simp] theorem productTangentProj_productTangentProjAmbient (n c : ℕ) [NeZero c]
    (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    productTangentProj n c (productTangentProjAmbient n c X) = productTangentProj n c X := by
  rw [← productTangentProj_coe, productTangentProj_toAmbient]

theorem inner_productTangentProj_eq (n c : ℕ) [NeZero c]
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (V : TangentProductSimplex n c) :
    inner ℝ (productTangentProj n c X) V = inner ℝ X V.toAmbient := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [productTangentProj_row, inner_tangentSimplexProj_eq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

private def rowEvalCLM (n c : ℕ) (i : Fin n) : TangentProductSimplex n c →L[ℝ] TangentSimplex c :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ TangentSimplex c) i).comp
    (tangentProductSimplexEquiv n c).toContinuousLinearMap

@[simp] private theorem rowEvalCLM_apply (n c : ℕ) (i : Fin n) (V : TangentProductSimplex n c) :
    rowEvalCLM n c i V = V i := rfl

/-- Global centered $m$-chart `ProductSimplex n c → TangentProductSimplex n c`. -/
@[expose] def productSimplexChart (n c : ℕ) [NeZero c] :
    OpenPartialHomeomorph (ProductSimplex n c) (TangentProductSimplex n c) where
  toFun W := WithLp.toLp 2 fun i ↦ simplexChart c (W i)
  invFun V := ⟨fun i ↦ (simplexChart c).symm (V i)⟩; source := Set.univ
  target := {V : TangentProductSimplex n c | ∀ i : Fin n, V i ∈ (simplexChart c).target}
  map_source' W _ i := (simplexChart c).map_source (Set.mem_univ (W i))
  map_target' _ _ := Set.mem_univ _
  left_inv' W _ := ProductSimplex.ext_apply fun i ↦ (simplexChart c).left_inv (Set.mem_univ (W i))
  right_inv' V hV := PiLp.ext fun i ↦ (simplexChart c).right_inv (hV i); open_source := isOpen_univ
  open_target := by
    rw [show {V : TangentProductSimplex n c | ∀ i : Fin n, V i ∈ (simplexChart c).target} =
        ⋂ i : Fin n, (rowEvalCLM n c i) ⁻¹' (simplexChart c).target from by ext V; simp]
    exact isOpen_iInter_of_finite fun i ↦
      (simplexChart c).open_target.preimage (rowEvalCLM n c i).continuous
  continuousOn_toFun := ((tangentProductSimplexEquiv n c).symm.continuous.comp
    (continuous_pi fun i ↦ (continuousOn_univ.mp (simplexChart c).continuousOn).comp
      (ProductSimplex.continuous_eval n c i))).continuousOn
  continuousOn_invFun := by
    rw [(ProductSimplex.isEmbedding_row n c).isInducing.continuousOn_iff]
    exact continuousOn_pi.mpr fun i ↦ (simplexChart c).continuousOn_invFun.comp
      (rowEvalCLM n c i).continuous.continuousOn fun V hV ↦ hV i

@[simp] theorem productSimplexChart_source (n c : ℕ) [NeZero c] :
    (productSimplexChart n c).source = Set.univ := rfl

@[simp] theorem productSimplexChart_target (n c : ℕ) [NeZero c] :
    (productSimplexChart n c).target =
      {V : TangentProductSimplex n c | ∀ i : Fin n, V i ∈ (simplexChart c).target} := rfl

@[simp] theorem productSimplexChart_apply_row (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (i : Fin n) : productSimplexChart n c W i = simplexChart c (W i) := rfl

@[simp] theorem productSimplexChart_apply_coord (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (i : Fin n) (j : Fin c) :
    (productSimplexChart n c W i).1 j = W i j - (c : ℝ)⁻¹ := rfl

@[simp] theorem productSimplexChart_barycenter (n c : ℕ) [NeZero c] :
    productSimplexChart n c (barycenterProductSimplex n c) = 0 := by ext i j; simp

instance (n c : ℕ) [NeZero c] :
    ChartedSpace (TangentProductSimplex n c) (ProductSimplex n c) where
  atlas := {productSimplexChart n c}; chartAt _ := productSimplexChart n c
  mem_chart_source _ := Set.mem_univ _; chart_mem_atlas _ := Set.mem_singleton _

@[simp] theorem chartAt_productSimplex (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    chartAt (TangentProductSimplex n c) W = productSimplexChart n c := rfl

instance (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, TangentProductSimplex n c) r (ProductSimplex n c) where
  compatible := by
    rintro e₁ e₂ (rfl : e₁ = productSimplexChart n c) (rfl : e₂ = productSimplexChart n c)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]; refine ⟨?_, ?_⟩ <;>
    · simp only [mfld_simps]
      exact contDiffOn_id.congr fun V hV ↦ (productSimplexChart n c).right_inv hV.1.1

instance (n c : ℕ) [NeZero c] :
    BoundarylessManifold 𝓘(ℝ, TangentProductSimplex n c) (ProductSimplex n c) := inferInstance

theorem contMDiff_productSimplex_eval (n c : ℕ) [NeZero c] (r : ℕ∞ω) (i : Fin n) :
    ContMDiff 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, TangentSimplex c) r
      (fun W : ProductSimplex n c ↦ W i) := by
  rw [show (fun W : ProductSimplex n c ↦ W i) =
      (simplexChart c).symm ∘ (rowEvalCLM n c i) ∘ productSimplexChart n c from
    funext fun W ↦ ((simplexChart c).left_inv (Set.mem_univ (W i))).symm]
  intro W; exact (contMDiffAt_symm_of_mem_maximalAtlas (n := r)
    (chart_mem_maximalAtlas (I := 𝓘(ℝ, TangentSimplex c)) (n := r) (W i))
    ((simplexChart c).map_source (Set.mem_univ (W i)))).comp W
    ((rowEvalCLM n c i).contDiff.contMDiff.contMDiffAt.comp W (contMDiffAt_of_mem_maximalAtlas
      (n := r) (chart_mem_maximalAtlas (I := 𝓘(ℝ, TangentProductSimplex n c)) (n := r) W)
      (mem_chart_source _ W)))

theorem ProductSimplex.contMDiff_val (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) r
      (ProductSimplex.val : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) := by
  rw [show (ProductSimplex.val : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) =
      (fun V : TangentProductSimplex n c ↦
        TangentProductSimplex.toAmbientCLM n c V + (barycenterProductSimplex n c).val) ∘
        productSimplexChart n c from by ext W ⟨i, j⟩; simp]
  intro W; exact (((TangentProductSimplex.toAmbientCLM n c).contDiff.add
    contDiff_const).contMDiff (productSimplexChart n c W)).comp W
    (contMDiffAt_of_mem_maximalAtlas (n := r)
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, TangentProductSimplex n c)) (n := r) W)
      (mem_chart_source _ W))

private theorem productSimplexChart_comp_eq (n c : ℕ) [NeZero c]
    {M : Type*} (f : M → ProductSimplex n c) : productSimplexChart n c ∘ f =
    (fun X : EuclideanSpace ℝ (Fin n × Fin c) ↦
      productTangentProj n c (X - (barycenterProductSimplex n c).val)) ∘
      (ProductSimplex.val ∘ f) := by ext y i j; simp

section ChartEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
theorem contMDiffWithinAt_productSimplex_val_iff
    {n c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → ProductSimplex n c} {s : Set M} {x : M} :
    ContMDiffWithinAt I 𝓘(ℝ, TangentProductSimplex n c) r f s x ↔
      ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) r
        (ProductSimplex.val ∘ f) s x := by
  refine ⟨fun hf ↦ (ProductSimplex.contMDiff_val n c r (f x)).comp_contMDiffWithinAt x hf,
    fun hf ↦ ?_⟩
  have hchart : ContMDiffWithinAt I 𝓘(ℝ, TangentProductSimplex n c) r
      (productSimplexChart n c ∘ f) s x := by
    rw [productSimplexChart_comp_eq]; exact (((productTangentProj n c).contDiff.comp
      (contDiff_id.sub contDiff_const)).contMDiff _).comp_contMDiffWithinAt x hf
  exact ((contMDiffAt_symm_of_mem_maximalAtlas (n := r)
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, TangentProductSimplex n c)) (n := r) (f x))
      ((productSimplexChart n c).map_source (Set.mem_univ (f x)))).comp_contMDiffWithinAt x
      hchart).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ((productSimplexChart n c).left_inv (Set.mem_univ y)).symm)
    ((productSimplexChart n c).left_inv (Set.mem_univ (f x))).symm

theorem contMDiffAt_productSimplex_val_iff
    {n c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → ProductSimplex n c} {x : M} :
    ContMDiffAt I 𝓘(ℝ, TangentProductSimplex n c) r f x ↔
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) r (ProductSimplex.val ∘ f) x := by
  simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_productSimplex_val_iff]

theorem contMDiff_productSimplex_val_iff
    {n c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → ProductSimplex n c} :
    ContMDiff I 𝓘(ℝ, TangentProductSimplex n c) r f ↔
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) r (ProductSimplex.val ∘ f) :=
  forall_congr' fun _ ↦ contMDiffAt_productSimplex_val_iff

theorem contMDiffWithinAt_productSimplex_iff
    {n c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → ProductSimplex n c} {s : Set M} {x : M} :
    ContMDiffWithinAt I 𝓘(ℝ, TangentProductSimplex n c) r f s x ↔
      ∀ i : Fin n, ContMDiffWithinAt I 𝓘(ℝ, TangentSimplex c) r (fun y ↦ f y i) s x := by
  refine ⟨fun hf i ↦ (contMDiff_productSimplex_eval n c r i (f x)).comp_contMDiffWithinAt x hf,
    fun hf ↦ ?_⟩
  rw [contMDiffWithinAt_productSimplex_val_iff]
  exact (toProdEuclideanEquiv n c).symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x (by
    rw [contMDiffWithinAt_pi_module_iff]; rintro ⟨i, j⟩
    exact (coordProj c j).contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
      (contMDiffWithinAt_openSimplex_iff.mp (hf i)))

theorem contMDiffAt_productSimplex_iff
    {n c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → ProductSimplex n c} {x : M} :
    ContMDiffAt I 𝓘(ℝ, TangentProductSimplex n c) r f x ↔
      ∀ i : Fin n, ContMDiffAt I 𝓘(ℝ, TangentSimplex c) r (fun y ↦ f y i) x := by
  simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_productSimplex_iff]

theorem contMDiff_productSimplex_iff {n c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → ProductSimplex n c} :
    ContMDiff I 𝓘(ℝ, TangentProductSimplex n c) r f ↔
      ∀ i : Fin n, ContMDiff I 𝓘(ℝ, TangentSimplex c) r (fun y ↦ f y i) := by
  simp only [ContMDiff, contMDiffAt_productSimplex_iff]; exact forall_comm

theorem mdifferentiableAt_productSimplex_val_iff
    {n c : ℕ} [NeZero c] {f : M → ProductSimplex n c} {x : M} :
    MDifferentiableAt I 𝓘(ℝ, TangentProductSimplex n c) f x ↔
      MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) (ProductSimplex.val ∘ f) x := by
  refine ⟨fun hf ↦ ((ProductSimplex.contMDiff_val n c 1).mdifferentiableAt one_ne_zero).comp x hf,
    fun hf ↦ ?_⟩
  have hchart : MDifferentiableAt I 𝓘(ℝ, TangentProductSimplex n c)
      (productSimplexChart n c ∘ f) x := by
    rw [productSimplexChart_comp_eq]; exact (((productTangentProj n c).contDiff.comp
      (contDiff_id.sub contDiff_const)).contMDiff.mdifferentiable one_ne_zero _).comp x hf
  exact ((contMDiffAt_symm_of_mem_maximalAtlas (n := 1)
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, TangentProductSimplex n c)) (n := 1) (f x))
      ((productSimplexChart n c).map_source (Set.mem_univ (f x)))).mdifferentiableAt
      one_ne_zero |>.comp x hchart).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ((productSimplexChart n c).left_inv (Set.mem_univ y)).symm)

theorem mdifferentiableAt_productSimplex_iff
    {n c : ℕ} [NeZero c] {f : M → ProductSimplex n c} {x : M} :
    MDifferentiableAt I 𝓘(ℝ, TangentProductSimplex n c) f x ↔
      ∀ i : Fin n, MDifferentiableAt I 𝓘(ℝ, TangentSimplex c) (fun y ↦ f y i) x := by
  refine ⟨fun hf i ↦
    ((contMDiff_productSimplex_eval n c 1 i).mdifferentiableAt one_ne_zero).comp x hf,
    fun hf ↦ ?_⟩
  rw [mdifferentiableAt_productSimplex_val_iff]
  exact ((toProdEuclideanEquiv n c).symm.contDiff.contMDiff.mdifferentiableAt one_ne_zero).comp x
    (by rw [mdifferentiableAt_pi_space]; rintro ⟨i, j⟩
        exact ((coordProj c j).contDiff.contMDiff.mdifferentiableAt one_ne_zero).comp x
          (mdifferentiableAt_openSimplex_iff.mp (hf i)))

end ChartEquiv

private theorem clm_mfderiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    mfderiv I 𝓘(ℝ, G) (L ∘ f) x = L.comp (mfderiv I 𝓘(ℝ, F) f x) := by
  rw [mfderiv_comp x (L.contMDiff.mdifferentiableAt one_ne_zero) hf,
    L.hasFDerivAt.hasMFDerivAt.mfderiv]; ext v; rfl

theorem mfderiv_productSimplex_val (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    mfderiv 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c))
      ProductSimplex.val W = TangentProductSimplex.toAmbientCLM n c := by
  rw [show (ProductSimplex.val : ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) =
      (fun V ↦ TangentProductSimplex.toAmbientCLM n c V + (barycenterProductSimplex n c).val) ∘
        extChartAt 𝓘(ℝ, TangentProductSimplex n c) W from by ext W' ⟨i, j⟩; simp]
  rw [mfderiv_comp W (((TangentProductSimplex.toAmbientCLM n c).contDiff.add
      contDiff_const).contMDiff.mdifferentiable one_ne_zero _)
      (mdifferentiableAt_extChartAt (mem_chart_source _ W)),
    ((TangentProductSimplex.toAmbientCLM n c).hasFDerivAt.add_const _).hasMFDerivAt.mfderiv,
    mfderiv_extChartAt_self]
  ext V; rfl

theorem mvfderiv_productSimplex_val (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    mvfderiv 𝓘(ℝ, TangentProductSimplex n c) ProductSimplex.val W =
      TangentProductSimplex.toAmbientCLM n c := by
  ext V; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_productSimplex_val]; rfl

theorem mfderiv_comp_productSimplex_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n c : ℕ} [NeZero c] (f : M → ProductSimplex n c) (x : M) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) (ProductSimplex.val ∘ f) x =
      (TangentProductSimplex.toAmbientCLM n c).comp
        (mfderiv I 𝓘(ℝ, TangentProductSimplex n c) f x) := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, TangentProductSimplex n c) f x
  · rw [mfderiv_comp x ((ProductSimplex.contMDiff_val n c 1).mdifferentiableAt one_ne_zero) hf,
      mfderiv_productSimplex_val]; ext V; rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_productSimplex_val_iff.not.mp hf)]
    ext V; rfl

@[simp] theorem mfderiv_productSimplex_eval (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (i : Fin n) (V : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :
    mfderiv 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, TangentSimplex c)
      (fun W' : ProductSimplex n c ↦ W' i) W V =
      (tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex n c) W V) i := by
  have h1 := congrArg (fun L ↦ L V)
    (mfderiv_comp_openSimplex_val (fun W' : ProductSimplex n c ↦ W' i) W)
  rw [show (OpenSimplex.val ∘ (fun W' : ProductSimplex n c ↦ W' i)) =
      (rowSlice n c i) ∘ ProductSimplex.val from rfl, clm_mfderiv_comp (rowSlice n c i)
      ((ProductSimplex.contMDiff_val n c 1).mdifferentiableAt one_ne_zero)] at h1
  refine Subtype.ext (PiLp.ext fun j ↦ ?_)
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin c) ↦ x j) h1.symm
  rw [mfderiv_productSimplex_val] at hj; exact hj

theorem mfderiv_comp_productSimplex_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n c : ℕ} [NeZero c] {f : M → ProductSimplex n c} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, TangentProductSimplex n c) f x)
    (i : Fin n) (v : TangentSpace I x) : mfderiv I 𝓘(ℝ, TangentSimplex c) (fun y ↦ f y i) x v =
      (tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex n c) (f x)
        (mfderiv I 𝓘(ℝ, TangentProductSimplex n c) f x v)) i := by
  have hev := (contMDiff_productSimplex_eval n c 1 i).mdifferentiableAt one_ne_zero (x := f x)
  change mfderiv I 𝓘(ℝ, TangentSimplex c) ((fun W' : ProductSimplex n c ↦ W' i) ∘ f) x v = _
  rw [mfderiv_comp x hev hf, ContinuousLinearMap.comp_apply, mfderiv_productSimplex_eval]

end ProductManifoldStructure

section ProductExponentialCoordinates

/-- Row-wise exponential shift map `productExp W V` on `ProductSimplex n c`. -/
@[expose] def productExp {n c : ℕ} (W : ProductSimplex n c)
    (V : EuclideanSpace ℝ (Fin n × Fin c)) : ProductSimplex n c where
  row i := simplexExp (W i) (WithLp.toLp 2 fun j ↦ V (i, j))

@[simp] theorem productExp_row {n c : ℕ} (W : ProductSimplex n c)
    (V : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) :
    productExp W V i = simplexExp (W i) (WithLp.toLp 2 fun j ↦ V (i, j)) := rfl

@[simp] theorem productExp_apply {n c : ℕ} (W : ProductSimplex n c)
    (V : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) (j : Fin c) : productExp W V i j =
    W i j * Real.exp (V (i, j)) / ∑ k : Fin c, W i k * Real.exp (V (i, k)) := rfl

@[simp] theorem productExp_zero {n c : ℕ} (W : ProductSimplex n c) : productExp W 0 = W := by
  ext i j; simp

@[simp] theorem productExp_add {n c : ℕ} (W : ProductSimplex n c)
    (U V : EuclideanSpace ℝ (Fin n × Fin c)) :
    productExp (productExp W U) V = productExp W (U + V) := by
  ext i j; change simplexExp (simplexExp (W i) (WithLp.toLp 2 fun k ↦ U (i, k)))
      (WithLp.toLp 2 fun k ↦ V (i, k)) j =
    simplexExp (W i) (WithLp.toLp 2 fun k ↦ (U + V) (i, k)) j
  rw [simplexExp_add]; rfl

@[simp] theorem productExp_productTangentProjAmbient {n c : ℕ} [NeZero c]
    (W : ProductSimplex n c) (V : EuclideanSpace ℝ (Fin n × Fin c)) :
    productExp W (productTangentProjAmbient n c V) = productExp W V := by
  ext i; rw [productExp_row, show (WithLp.toLp 2 fun j ↦ productTangentProjAmbient n c V (i, j)) =
      (tangentSimplexProj c (rowSlice n c i V)).1 from by ext j; simp,
    simplexExp_tangentSimplexProj]; rfl

theorem productExp_productTangentProj {n c : ℕ} [NeZero c]
    (W : ProductSimplex n c) (V : EuclideanSpace ℝ (Fin n × Fin c)) :
    productExp W (productTangentProj n c V).toAmbient = productExp W V :=
  productExp_productTangentProjAmbient W V

/-- Row-wise logarithmic inverse `productLog W₁ W₂` of `productExp`. -/
@[expose] def productLog {n c : ℕ} [NeZero c] (W₁ W₂ : ProductSimplex n c) :
    TangentProductSimplex n c :=
  WithLp.toLp 2 fun i ↦ simplexLog (W₁ i) (W₂ i)

@[simp] theorem productLog_row {n c : ℕ} [NeZero c]
    (W₁ W₂ : ProductSimplex n c) (i : Fin n) : productLog W₁ W₂ i = simplexLog (W₁ i) (W₂ i) := rfl

theorem productLog_apply {n c : ℕ} [NeZero c]
    (W₁ W₂ : ProductSimplex n c) (i : Fin n) (j : Fin c) : (productLog W₁ W₂ i).1 j =
    Real.log (W₂ i j / W₁ i j) - (∑ k : Fin c, Real.log (W₂ i k / W₁ i k)) * (c : ℝ)⁻¹ :=
  simplexLog_apply (W₁ i) (W₂ i) j

@[simp] theorem productExp_productLog {n c : ℕ} [NeZero c]
    (W₁ W₂ : ProductSimplex n c) : productExp W₁ (productLog W₁ W₂).toAmbient = W₂ := by
  ext i j; change simplexExp (W₁ i) (simplexLog (W₁ i) (W₂ i)).1 j = W₂ i j
  rw [simplexExp_simplexLog]

@[simp] theorem productLog_productExp {n c : ℕ} [NeZero c]
    (W : ProductSimplex n c) (V : TangentProductSimplex n c) :
    productLog W (productExp W V.toAmbient) = V := by
  ext i j; change (simplexLog (W i) (simplexExp (W i) (V i).1)).1 j = (V i).1 j
  rw [simplexLog_simplexExp]

@[simp] theorem productLog_self {n c : ℕ} [NeZero c] (W : ProductSimplex n c) :
    productLog W W = 0 := by ext i j; simp

/-- Global product $e$-coordinate map `Θ(W) = (θ(W 0), …, θ(W (n - 1)))` on `ProductSimplex n c`.
-/
@[expose] def productECoord (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    TangentProductSimplex n c :=
  WithLp.toLp 2 fun i ↦ simplexECoord c (W i)

@[simp] theorem productECoord_row (n c : ℕ) [NeZero c] (W : ProductSimplex n c) (i : Fin n) :
    productECoord n c W i = simplexECoord c (W i) := rfl

theorem productECoord_apply (n c : ℕ) [NeZero c] (W : ProductSimplex n c)
    (i : Fin n) (j : Fin c) :
    (productECoord n c W i).1 j = Real.log (W i j) - (∑ k : Fin c, Real.log (W i k)) * (c : ℝ)⁻¹ :=
  simplexECoord_apply c (W i) j

theorem productECoord_eq_productLog_barycenter (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    productECoord n c W = productLog (barycenterProductSimplex n c) W := by
  ext i j
  change (simplexECoord c (W i)).1 j = (simplexLog (barycenterSimplex c) (W i)).1 j
  rw [simplexECoord_eq_simplexLog_barycenter]

theorem productLog_eq_sub_productECoord {n c : ℕ} [NeZero c] (W₁ W₂ : ProductSimplex n c) :
    productLog W₁ W₂ = productECoord n c W₂ - productECoord n c W₁ := by
  ext i j
  change (simplexLog (W₁ i) (W₂ i)).1 j = (simplexECoord c (W₂ i) - simplexECoord c (W₁ i)).1 j
  rw [simplexLog_eq_sub_simplexECoord]

@[simp] theorem productExp_barycenter_productECoord (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    productExp (barycenterProductSimplex n c) (productECoord n c W).toAmbient = W := by
  rw [productECoord_eq_productLog_barycenter, productExp_productLog]

@[simp] theorem productECoord_productExp_barycenter (n c : ℕ) [NeZero c]
    (V : TangentProductSimplex n c) :
    productECoord n c (productExp (barycenterProductSimplex n c) V.toAmbient) = V := by
  rw [productECoord_eq_productLog_barycenter, productLog_productExp]

@[simp] theorem productECoord_barycenter (n c : ℕ) [NeZero c] :
    productECoord n c (barycenterProductSimplex n c) = 0 := by
  rw [productECoord_eq_productLog_barycenter, productLog_self]

theorem contMDiff_productExp {n c : ℕ} [NeZero c] (W : ProductSimplex n c) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, TangentProductSimplex n c) r
      (fun V : TangentProductSimplex n c ↦ productExp W V.toAmbient) := by
  rw [contMDiff_productSimplex_iff]
  exact fun i ↦ (contMDiff_simplexExp (W i) r).comp (rowEvalCLM n c i).contDiff.contMDiff

theorem contMDiff_productLog {n c : ℕ} [NeZero c] (W : ProductSimplex n c) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, TangentProductSimplex n c) r
      (fun W' : ProductSimplex n c ↦ productLog W W') := by
  refine (tangentProductSimplexEquiv n c).symm.contDiff.contMDiff.comp ?_
  rw [contMDiff_pi_module_iff]
  exact fun i ↦ (contMDiff_simplexLog (W i) r).comp (contMDiff_productSimplex_eval n c r i)

theorem contMDiff_productECoord (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, TangentProductSimplex n c) r
      (productECoord n c) :=
  (contMDiff_productLog (barycenterProductSimplex n c) r).congr fun W ↦
    productECoord_eq_productLog_barycenter n c W

/-- Global exponential diffeomorphism
`TangentProductSimplex n c ≃ₘ^∞ ProductSimplex n c` centered at `W`. -/
@[expose] def productExpDiffeomorph {n c : ℕ} [NeZero c] (W : ProductSimplex n c) :
    Diffeomorph 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, TangentProductSimplex n c)
      (TangentProductSimplex n c) (ProductSimplex n c) ∞ where
  toFun V := productExp W V.toAmbient; invFun W' := productLog W W'
  left_inv := productLog_productExp W; right_inv := productExp_productLog W
  contMDiff_toFun := contMDiff_productExp W ∞; contMDiff_invFun := contMDiff_productLog W ∞

@[simp] theorem productExpDiffeomorph_apply {n c : ℕ} [NeZero c]
    (W : ProductSimplex n c) (V : TangentProductSimplex n c) :
    productExpDiffeomorph W V = productExp W V.toAmbient := rfl

@[simp] theorem productExpDiffeomorph_symm_apply {n c : ℕ} [NeZero c]
    (W₁ W₂ : ProductSimplex n c) : (productExpDiffeomorph W₁).symm W₂ = productLog W₁ W₂ := rfl

end ProductExponentialCoordinates

end PaperLib.InformationGeometry
