module

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic

/-!
# Hilbert–Schmidt Operator Ideal Bridges, Adjoint, Composition, and Tensor Isomorphism

Develops the operator-ideal, adjoint, two-sided composition, rank-one calculus, finite-rank
approximation, real completed Hilbert tensor isomorphism, and scalar/sequence-space benchmark
witnesses on the canonical Hilbert–Schmidt carrier `TauCeti.HilbertSchmidtOp 𝕜 E F`, building
directly on `PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt` and
`PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic`.

All carrier, Hilbert-space, completeness, separability, operator-norm contraction
(`TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le`), contractive bounded inclusion
(`TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL`), column isometry
(`TauCeti.HilbertSchmidtOp.columnEquiv`), and rank-one span density
(`TauCeti.HilbertSchmidtOp.dense_span_rankOne`) infrastructure is reused directly from upstream
`TauCeti` and `MultilinearHilbertSchmidt`.

## Main declarations

- Operator-norm pointwise bound, finite sums, trace identity, and compactness
  (`TauCeti.HilbertSchmidtOp`): `norm_apply_le`, `toContinuousLinearMap_sum`,
  `inner_eq_operatorTrace`, `isCompactOperator`.
- Column coordinate evaluation and inner-product preservation (`TauCeti.HilbertSchmidtOp`):
  `columnEquiv_apply`, `columnEquiv_apply_self`, `inner_columnEquiv`.
- Conjugate-linear isometric adjoint (`TauCeti.HilbertSchmidtOp`): `adjoint`, `adjoint_def`,
  `toContinuousLinearMap_adjoint`, `adjoint_symm`, `adjoint_adjoint`, `norm_adjoint`,
  `adjoint_inner_left`, `adjoint_inner_right`.
- Composition functoriality and pre-composition equivalence (`TauCeti.HilbertSchmidtOp`):
  `postComp_apply`, `postComp_id`, `postComp_comp`, `preComp_apply`, `preComp_id`,
  `preComp_comp`, `preCompEquiv`, `coe_preCompEquiv`, `toContinuousLinearMap_preCompEquiv`,
  `preCompEquiv_apply`, `preCompEquiv_symm`, `preCompEquiv_symm_apply`.
- Rank-one calculus and sequential finite-rank approximation (`TauCeti.HilbertSchmidtOp`):
  `rankOne_apply`, `inner_rankOne_left`, `inner_rankOne_right`, `adjoint_rankOne`,
  `postComp_rankOne`, `preComp_rankOne`, `topologicalClosure_span_rankOne`,
  `exists_seq_tendsto_finiteRank`.
- Completed real Hilbert tensor isomorphism (`TauCeti.HilbertSchmidtOp`): `inner_rankOne_real`,
  `tensorEquivReal`, `tensorEquivReal_tmul`, `tensorEquivReal_symm_rankOne`,
  `inner_tensorEquivReal`, `eq_tensorEquivReal_of_tmul`.
- Scalar and sequence-space benchmark witnesses (`ContinuousLinearMap`, `TauCeti.HilbertSchmidtOp`):
  `ContinuousLinearMap.isHilbertSchmidt_id_scalar`, `TauCeti.HilbertSchmidtOp.idScalar`,
  `TauCeti.HilbertSchmidtOp.idScalar_def`,
  `TauCeti.HilbertSchmidtOp.toContinuousLinearMap_idScalar`,
  `TauCeti.HilbertSchmidtOp.idScalar_apply`, `TauCeti.HilbertSchmidtOp.idScalar_eq_rankOne`,
  `TauCeti.HilbertSchmidtOp.norm_idScalar`, `ContinuousLinearMap.not_isHilbertSchmidt_id_lp`.
-/

public noncomputable section

open Filter
open scoped InnerProductSpace ENNReal lp Topology TensorProduct ComplexConjugate

namespace TauCeti.HilbertSchmidtOp

/-! ### Operator-norm pointwise bound, finite sums, trace identity, and compactness -/

section BasicBridge

variable {𝕜 E F ι α : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Pointwise operator-norm bound `‖T.toContinuousLinearMap x‖ ≤ ‖T‖ * ‖x‖`. -/
theorem norm_apply_le (T : HilbertSchmidtOp 𝕜 E F) (x : E) :
    ‖T.toContinuousLinearMap x‖ ≤ ‖T‖ * ‖x‖ :=
  (T.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right T.norm_toContinuousLinearMap_le (norm_nonneg x))

/-- Compatibility of `toContinuousLinearMap` with finite sums in `HilbertSchmidtOp 𝕜 E F`. -/
@[simp, grind =]
theorem toContinuousLinearMap_sum (s : Finset α) (f : α → HilbertSchmidtOp 𝕜 E F) :
    (∑ a ∈ s, f a).toContinuousLinearMap = ∑ a ∈ s, (f a).toContinuousLinearMap := by
  simpa only [OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
    map_sum (OperatorGauge.Carrier.toContinuousLinearMapL _) f s

/-- Trace representation
`⟪S, T⟫_𝕜 = (S.toContinuousLinearMap.adjoint ∘L T.toContinuousLinearMap).operatorTrace`. -/
theorem inner_eq_operatorTrace (S T : HilbertSchmidtOp 𝕜 E E) :
    ⟪S, T⟫_𝕜 =
      (S.toContinuousLinearMap.adjoint ∘L T.toContinuousLinearMap).operatorTrace := by
  rw [inner_def, ContinuousLinearMap.operatorTrace_adjoint_comp]

/-- Every Hilbert–Schmidt operator `T : HilbertSchmidtOp 𝕜 E F` defines a compact operator
`T.toContinuousLinearMap : E →L[𝕜] F`. -/
theorem isCompactOperator (T : HilbertSchmidtOp 𝕜 E F) :
    IsCompactOperator T.toContinuousLinearMap := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (T.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b)

/-- Series evaluation formula for `columnEquiv b f` at a vector `x : E`. -/
theorem columnEquiv_apply (b : HilbertBasis ι 𝕜 E) (f : ℓ²(ι, F)) (x : E) :
    (columnEquiv b f).toContinuousLinearMap x = ∑' i, ⟪b i, x⟫_𝕜 • f i := by
  rw [toContinuousLinearMap_columnEquiv, b.columnOperator_apply f x]

/-- Evaluating `columnEquiv b f` at the basis vector `b i` recovers `f i`. -/
theorem columnEquiv_apply_self (b : HilbertBasis ι 𝕜 E) (f : ℓ²(ι, F)) (i : ι) :
    (columnEquiv b f).toContinuousLinearMap (b i) = f i := by
  rw [toContinuousLinearMap_columnEquiv, b.columnOperator_apply_self f i]

/-- `columnEquiv b` preserves inner products between `ℓ²(ι, F)` and `HilbertSchmidtOp 𝕜 E F`. -/
theorem inner_columnEquiv (b : HilbertBasis ι 𝕜 E) (f g : ℓ²(ι, F)) :
    ⟪columnEquiv b f, columnEquiv b g⟫_𝕜 = ⟪f, g⟫_𝕜 :=
  (columnEquiv b).inner_map_map f g

end BasicBridge

/-! ### Conjugate-linear isometric adjoint -/

section Adjoint

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Conjugate-linear isometric adjoint** on `TauCeti.HilbertSchmidtOp`, restricting
`ContinuousLinearMap.adjoint` to `HilbertSchmidtOp 𝕜 E F ≃ₗᵢ⋆[𝕜] HilbertSchmidtOp 𝕜 F E`. -/
def adjoint : HilbertSchmidtOp 𝕜 E F ≃ₗᵢ⋆[𝕜] HilbertSchmidtOp 𝕜 F E where
  toFun T :=
    ofIsHilbertSchmidt T.toContinuousLinearMap.adjoint
      T.isHilbertSchmidt_toContinuousLinearMap.adjoint
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp [map_smulₛₗ ContinuousLinearMap.adjoint]
  invFun S :=
    ofIsHilbertSchmidt S.toContinuousLinearMap.adjoint
      S.isHilbertSchmidt_toContinuousLinearMap.adjoint
  left_inv _ := by ext x; simp
  right_inv _ := by ext x; simp
  norm_map' T := by
    change ‖ofIsHilbertSchmidt T.toContinuousLinearMap.adjoint
      T.isHilbertSchmidt_toContinuousLinearMap.adjoint‖ = ‖T‖
    rw [norm_eq_hilbertSchmidtNorm, norm_eq_hilbertSchmidtNorm,
      toContinuousLinearMap_ofIsHilbertSchmidt, ContinuousLinearMap.hilbertSchmidtNorm_adjoint]

/-- Definitional formula for `TauCeti.HilbertSchmidtOp.adjoint`. -/
theorem adjoint_def (T : HilbertSchmidtOp 𝕜 E F) :
    adjoint T =
      ofIsHilbertSchmidt T.toContinuousLinearMap.adjoint
        T.isHilbertSchmidt_toContinuousLinearMap.adjoint := by rfl

/-- Underlying continuous linear map of `adjoint T` is `T.toContinuousLinearMap.adjoint`. -/
@[simp, grind =]
theorem toContinuousLinearMap_adjoint (T : HilbertSchmidtOp 𝕜 E F) :
    (adjoint T).toContinuousLinearMap = T.toContinuousLinearMap.adjoint := by rfl

/-- The inverse of `adjoint` on `HilbertSchmidtOp 𝕜 E F` is `adjoint` on
`HilbertSchmidtOp 𝕜 F E`. -/
@[simp, grind =]
theorem adjoint_symm :
    (adjoint (𝕜 := 𝕜) (E := E) (F := F)).symm = adjoint := by rfl

/-- Taking the Hilbert–Schmidt adjoint twice is the identity. -/
@[simp, grind =]
theorem adjoint_adjoint (T : HilbertSchmidtOp 𝕜 E F) : adjoint (adjoint T) = T :=
  adjoint.symm_apply_apply T

/-- Taking the Hilbert-space adjoint preserves the Hilbert–Schmidt norm. -/
theorem norm_adjoint (T : HilbertSchmidtOp 𝕜 E F) : ‖adjoint T‖ = ‖T‖ :=
  adjoint.norm_map T

/-- Adjoint inner-product identity on the left for `HilbertSchmidtOp`. -/
theorem adjoint_inner_left (T : HilbertSchmidtOp 𝕜 E F) (x : E) (y : F) :
    ⟪(adjoint T).toContinuousLinearMap y, x⟫_𝕜 = ⟪y, T.toContinuousLinearMap x⟫_𝕜 := by
  rw [toContinuousLinearMap_adjoint, T.toContinuousLinearMap.adjoint_inner_left x y]

/-- Adjoint inner-product identity on the right for `HilbertSchmidtOp`. -/
theorem adjoint_inner_right (T : HilbertSchmidtOp 𝕜 E F) (x : E) (y : F) :
    ⟪x, (adjoint T).toContinuousLinearMap y⟫_𝕜 = ⟪T.toContinuousLinearMap x, y⟫_𝕜 := by
  rw [toContinuousLinearMap_adjoint, T.toContinuousLinearMap.adjoint_inner_right x y]

end Adjoint

/-! ### Two-sided composition functoriality and pre-composition equivalences -/

section Composition

variable {𝕜 D E E' F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [CompleteSpace D]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Pointwise evaluation of `postComp L T`. -/
theorem postComp_apply (L : F →L[𝕜] G) (T : HilbertSchmidtOp 𝕜 E F) (x : E) :
    (postComp L T).toContinuousLinearMap x = L (T.toContinuousLinearMap x) := by
  rw [toContinuousLinearMap_postComp, ContinuousLinearMap.comp_apply]

/-- Post-composition with the identity operator is the identity on `HilbertSchmidtOp 𝕜 E F`. -/
@[simp, grind =]
theorem postComp_id :
    postComp (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (HilbertSchmidtOp 𝕜 E F) := by
  ext T x; simp

/-- Covariant functoriality of `postComp` with respect to operator composition. -/
theorem postComp_comp (L₁ : G →L[𝕜] H) (L₂ : F →L[𝕜] G) :
    postComp (E := E) (L₁ ∘L L₂) = postComp L₁ ∘L postComp L₂ := by
  ext T x; simp

/-- Pointwise evaluation of `preComp R T`. -/
theorem preComp_apply (R : E' →L[𝕜] E) (T : HilbertSchmidtOp 𝕜 E F) (x : E') :
    (preComp R T).toContinuousLinearMap x = T.toContinuousLinearMap (R x) := by
  rw [toContinuousLinearMap_preComp, ContinuousLinearMap.comp_apply]

/-- Pre-composition with the identity operator is the identity on `HilbertSchmidtOp 𝕜 E F`. -/
@[simp, grind =]
theorem preComp_id :
    preComp (ContinuousLinearMap.id 𝕜 E) =
      ContinuousLinearMap.id 𝕜 (HilbertSchmidtOp 𝕜 E F) := by
  ext T x; simp

/-- Contravariant functoriality of `preComp` with respect to operator composition. -/
theorem preComp_comp (R₁ : E' →L[𝕜] E) (R₂ : D →L[𝕜] E') :
    preComp (F := F) (R₁ ∘L R₂) = preComp R₂ ∘L preComp R₁ := by
  ext T x; simp

/-- **Topological linear equivalence induced by pre-composition.** When `e : E' ≃L[𝕜] E` is a
topological `𝕜`-linear isomorphism, pre-composition `T ↦ T ∘ e` is a topological `𝕜`-linear
isomorphism `HilbertSchmidtOp 𝕜 E F ≃L[𝕜] HilbertSchmidtOp 𝕜 E' F` with inverse
`preComp e.symm`. -/
def preCompEquiv (e : E' ≃L[𝕜] E) :
    HilbertSchmidtOp 𝕜 E F ≃L[𝕜] HilbertSchmidtOp 𝕜 E' F :=
  ContinuousLinearEquiv.equivOfInverse
    (preComp (e : E' →L[𝕜] E)) (preComp (e.symm : E →L[𝕜] E'))
    (fun T ↦ by ext x; simp)
    (fun T ↦ by ext x; simp)

/-- Coercing `preCompEquiv e` to a continuous linear map recovers `preComp (e : E' →L[𝕜] E)`. -/
theorem coe_preCompEquiv (e : E' ≃L[𝕜] E) :
    (preCompEquiv (F := F) e :
      HilbertSchmidtOp 𝕜 E F →L[𝕜] HilbertSchmidtOp 𝕜 E' F) = preComp (e : E' →L[𝕜] E) := by rfl

/-- Underlying continuous linear map of `preCompEquiv e T`. -/
@[simp, grind =]
theorem toContinuousLinearMap_preCompEquiv (e : E' ≃L[𝕜] E) (T : HilbertSchmidtOp 𝕜 E F) :
    (preCompEquiv e T).toContinuousLinearMap = T.toContinuousLinearMap.comp (e : E' →L[𝕜] E) := by
  rfl

/-- Pointwise evaluation of `preCompEquiv e T`. -/
theorem preCompEquiv_apply (e : E' ≃L[𝕜] E) (T : HilbertSchmidtOp 𝕜 E F) (x : E') :
    (preCompEquiv e T).toContinuousLinearMap x = T.toContinuousLinearMap (e x) := by rfl

/-- The inverse of `preCompEquiv e` is `preCompEquiv e.symm`. -/
@[simp, grind =]
theorem preCompEquiv_symm (e : E' ≃L[𝕜] E) :
    (preCompEquiv (F := F) e).symm = preCompEquiv e.symm := by
  ext T x; rfl

/-- Pointwise evaluation of `(preCompEquiv e).symm T`. -/
theorem preCompEquiv_symm_apply (e : E' ≃L[𝕜] E) (T : HilbertSchmidtOp 𝕜 E' F) (x : E) :
    ((preCompEquiv e).symm T).toContinuousLinearMap x = T.toContinuousLinearMap (e.symm x) := by
  rfl

end Composition

/-! ### Rank-one calculus and sequential finite-rank approximation -/

section RankOne

variable {𝕜 E E' F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Pointwise evaluation of the rank-one operator `rankOne h y`: `z ↦ ⟪h, z⟫_𝕜 • y`. -/
theorem rankOne_apply (h : E) (y : F) (z : E) :
    (rankOne (𝕜 := 𝕜) h y).toContinuousLinearMap z = ⟪h, z⟫_𝕜 • y := by
  rw [toContinuousLinearMap_rankOne, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

/-- Inner product of `rankOne h y` on the left against an arbitrary Hilbert–Schmidt operator `T`
equals `⟪y, T.toContinuousLinearMap h⟫_𝕜`. -/
theorem inner_rankOne_left (h : E) (y : F) (T : HilbertSchmidtOp 𝕜 E F) :
    ⟪rankOne (𝕜 := 𝕜) h y, T⟫_𝕜 = ⟪y, T.toContinuousLinearMap h⟫_𝕜 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [inner_eq_tsum _ _ b]
  have hsum :
      HasSum (fun i ↦ ⟪(rankOne (𝕜 := 𝕜) h y).toContinuousLinearMap (b i),
        T.toContinuousLinearMap (b i)⟫_𝕜) ⟪y, T.toContinuousLinearMap h⟫_𝕜 := by
    refine (((innerSL 𝕜 y).comp T.toContinuousLinearMap).hasSum
      (b.hasSum_repr h)).congr_fun fun i ↦ ?_
    simp [b.repr_apply_apply, inner_smul_left, inner_conj_symm]
  exact hsum.tsum_eq

/-- Inner product of an arbitrary Hilbert–Schmidt operator `T` against `rankOne h y` on the
right equals `⟪T.toContinuousLinearMap h, y⟫_𝕜`. -/
theorem inner_rankOne_right (T : HilbertSchmidtOp 𝕜 E F) (h : E) (y : F) :
    ⟪T, rankOne (𝕜 := 𝕜) h y⟫_𝕜 = ⟪T.toContinuousLinearMap h, y⟫_𝕜 := by
  rw [← inner_conj_symm, inner_rankOne_left, inner_conj_symm]

/-- **Adjoint of a rank-one operator:** `(rankOne h y)* = rankOne y h`. -/
@[simp, grind =]
theorem adjoint_rankOne (h : E) (y : F) :
    adjoint (rankOne (𝕜 := 𝕜) h y) = rankOne y h := by
  apply OperatorGauge.Carrier.ext
  apply ContinuousLinearMap.ext
  intro w
  refine ext_inner_left 𝕜 fun z ↦ ?_
  rw [toContinuousLinearMap_adjoint, ContinuousLinearMap.adjoint_inner_right,
    rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

/-- Post-composition of a rank-one operator: `postComp L (rankOne h y) = rankOne h (L y)`. -/
@[simp, grind =]
theorem postComp_rankOne (L : F →L[𝕜] G) (h : E) (y : F) :
    postComp L (rankOne (𝕜 := 𝕜) h y) = rankOne h (L y) := by
  ext x; simp

/-- Pre-composition of a rank-one operator:
`preComp R (rankOne h y) = rankOne (R.adjoint h) y`. -/
@[simp, grind =]
theorem preComp_rankOne (R : E' →L[𝕜] E) (h : E) (y : F) :
    preComp R (rankOne (𝕜 := 𝕜) h y) = rankOne (R.adjoint h) y := by
  ext x; simp [ContinuousLinearMap.adjoint_inner_left]

/-- **Topological closure of the span of rank-one operators** equals `⊤` in
`HilbertSchmidtOp 𝕜 E F`. -/
theorem topologicalClosure_span_rankOne :
    (Submodule.span 𝕜
      {T : HilbertSchmidtOp 𝕜 E F | ∃ (h : E) (y : F), T = rankOne h y}).topologicalClosure =
        ⊤ := by
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, dense_span_rankOne.closure_eq, Submodule.top_coe]

private lemma finiteDimensional_range_of_mem_span_rankOne {B : HilbertSchmidtOp 𝕜 E F}
    (hB : B ∈ Submodule.span 𝕜
      {T : HilbertSchmidtOp 𝕜 E F | ∃ (h : E) (y : F), T = rankOne h y}) :
    FiniteDimensional 𝕜 (LinearMap.range B.toContinuousLinearMap.toLinearMap) := by
  refine Submodule.span_induction
    (p := fun B _ ↦ FiniteDimensional 𝕜 (LinearMap.range B.toContinuousLinearMap.toLinearMap))
    (fun B hmem ↦ ?_) ?_ (fun B₁ B₂ _ _ h₁ h₂ ↦ ?_) (fun c B _ h ↦ ?_) hB
  · obtain ⟨h, y, rfl⟩ := hmem
    have hsub :
        LinearMap.range (rankOne (𝕜 := 𝕜) h y).toContinuousLinearMap.toLinearMap ≤
          Submodule.span 𝕜 ({y} : Set F) := by
      rintro _ ⟨z, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({y} : Set F)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton y)
    exact Submodule.finiteDimensional_of_le hsub
  · have hbot : LinearMap.range (0 : HilbertSchmidtOp 𝕜 E F).toContinuousLinearMap.toLinearMap =
        ⊥ := by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_zero]; exact LinearMap.range_zero
    rw [hbot]; infer_instance
  · have hle : LinearMap.range (B₁ + B₂).toContinuousLinearMap.toLinearMap ≤
        LinearMap.range B₁.toContinuousLinearMap.toLinearMap ⊔
          LinearMap.range B₂.toContinuousLinearMap.toLinearMap := by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_add]
      exact LinearMap.range_add_le B₁.toContinuousLinearMap.toLinearMap
        B₂.toContinuousLinearMap.toLinearMap
    exact Submodule.finiteDimensional_of_le hle
  · have hle : LinearMap.range (c • B).toContinuousLinearMap.toLinearMap ≤
        LinearMap.range B.toContinuousLinearMap.toLinearMap := by
      rintro _ ⟨z, rfl⟩
      exact ⟨c • z, by simp⟩
    exact Submodule.finiteDimensional_of_le hle

/-- **Sequential finite-rank approximation.** Every Hilbert–Schmidt operator `T` is the norm limit
in `HilbertSchmidtOp 𝕜 E F` of a sequence of finite-rank Hilbert–Schmidt operators. -/
theorem exists_seq_tendsto_finiteRank (T : HilbertSchmidtOp 𝕜 E F) :
    ∃ B : ℕ → HilbertSchmidtOp 𝕜 E F,
      (∀ n, FiniteDimensional 𝕜 (LinearMap.range (B n).toContinuousLinearMap.toLinearMap)) ∧
        Tendsto B atTop (𝓝 T) := by
  obtain ⟨B, hBS, hBtendsto⟩ := mem_closure_iff_seq_limit.mp (dense_span_rankOne T)
  exact ⟨B, fun n ↦ finiteDimensional_range_of_mem_span_rankOne (hBS n), hBtendsto⟩

end RankOne

/-! ### Completed real Hilbert tensor isomorphism -/

section RealTensorIsomorphism

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Over `ℝ`, the Hilbert–Schmidt inner product of rank-one operators factors symmetrically as
`⟪y₁, y₂⟫_ℝ * ⟪x₁, x₂⟫_ℝ`. -/
theorem inner_rankOne_real (x₁ x₂ : E) (y₁ y₂ : F) :
    ⟪rankOne (𝕜 := ℝ) x₁ y₁, rankOne (𝕜 := ℝ) x₂ y₂⟫_ℝ = ⟪y₁, y₂⟫_ℝ * ⟪x₁, x₂⟫_ℝ := by
  rw [inner_rankOne, real_inner_comm x₂ x₁, mul_comm]

private def rankOneBilinearReal : F →ₗ[ℝ] E →ₗ[ℝ] HilbertSchmidtOp ℝ E F where
  toFun y :=
    { toFun x := rankOne (𝕜 := ℝ) x y
      map_add' x₁ x₂ := rankOne_add_left x₁ x₂ y
      map_smul' c x := by simp }
  map_add' y₁ y₂ := LinearMap.ext fun x ↦ rankOne_add_right x y₁ y₂
  map_smul' c y := LinearMap.ext fun x ↦ by simp

private def tensorToHilbertSchmidtAlg : F ⊗[ℝ] E →ₗᵢ[ℝ] HilbertSchmidtOp ℝ E F :=
  (TensorProduct.lift rankOneBilinearReal).isometryOfInner fun u v ↦ by
    refine TensorProduct.inductionOn u (fun y₁ x₁ ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ ?_)
    · refine TensorProduct.inductionOn v (fun y₂ x₂ ↦ ?_) (fun v₁ v₂ hv₁ hv₂ ↦ ?_)
      · simp only [TensorProduct.lift.tmul, rankOneBilinearReal, LinearMap.coe_mk,
          AddHom.coe_mk, TensorProduct.inner_tmul, inner_rankOne_real]
      · rw [map_add, inner_add_right, inner_add_right, hv₁, hv₂]
    · rw [map_add, inner_add_left, inner_add_left, hu₁, hu₂]

/-- **Canonical real completed Hilbert tensor isomorphism.** Over `ℝ`, the completed Hilbert tensor
product `HilbertTensor ℝ F E` is linearly isometrically isomorphic to
`TauCeti.HilbertSchmidtOp ℝ E F` via `HilbertTensor.tmul ℝ y x ↦ rankOne x y`. -/
def tensorEquivReal : HilbertTensor ℝ F E ≃ₗᵢ[ℝ] HilbertSchmidtOp ℝ E F :=
  LinearIsometryEquiv.ofSurjective
    (tensorToHilbertSchmidtAlg (E := E) (F := F)).fromCompletion <| by
      let L := (tensorToHilbertSchmidtAlg (E := E) (F := F)).fromCompletion
      have hclosed : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
      have hsub : Submodule.span ℝ
          {T : HilbertSchmidtOp ℝ E F | ∃ (h : E) (y : F), T = rankOne h y} ≤
            LinearMap.range L.toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, y, rfl⟩
        refine ⟨HilbertTensor.tmul ℝ y x, ?_⟩
        change L (HilbertTensor.tmul ℝ y x) = rankOne x y
        rw [HilbertTensor.tmul_def,
          (tensorToHilbertSchmidtAlg (E := E) (F := F)).fromCompletion_apply_coe]
        change TensorProduct.lift rankOneBilinearReal (y ⊗ₜ[ℝ] x) = rankOne x y
        rw [TensorProduct.lift.tmul]
        rfl
      have htop : LinearMap.range L.toLinearMap = ⊤ := by
        rw [← top_le_iff, ← topologicalClosure_span_rankOne]
        have hcl : (LinearMap.range L.toLinearMap).topologicalClosure =
            LinearMap.range L.toLinearMap :=
          hclosed.submodule_topologicalClosure_eq
        exact hcl ▸ Submodule.topologicalClosure_mono hsub
      exact LinearMap.range_eq_top.mp htop

/-- `tensorEquivReal` maps every completed pure tensor `HilbertTensor.tmul ℝ y x` to
`rankOne x y`. -/
@[simp, grind =]
theorem tensorEquivReal_tmul (y : F) (x : E) :
    tensorEquivReal (HilbertTensor.tmul ℝ y x) = rankOne x y := by
  change (tensorToHilbertSchmidtAlg (E := E) (F := F)).fromCompletion
    (HilbertTensor.tmul ℝ y x) = rankOne x y
  rw [HilbertTensor.tmul_def,
    (tensorToHilbertSchmidtAlg (E := E) (F := F)).fromCompletion_apply_coe]
  change TensorProduct.lift rankOneBilinearReal (y ⊗ₜ[ℝ] x) = rankOne x y
  rw [TensorProduct.lift.tmul]
  rfl

/-- `tensorEquivReal.symm` maps every rank-one operator `rankOne x y` to
`HilbertTensor.tmul ℝ y x`. -/
@[simp, grind =]
theorem tensorEquivReal_symm_rankOne (x : E) (y : F) :
    (tensorEquivReal (E := E) (F := F)).symm (rankOne x y) = HilbertTensor.tmul ℝ y x :=
  tensorEquivReal.injective (by simp)

/-- `tensorEquivReal` preserves inner products between `HilbertTensor ℝ F E` and
`HilbertSchmidtOp ℝ E F`. -/
theorem inner_tensorEquivReal (u v : HilbertTensor ℝ F E) :
    ⟪tensorEquivReal u, tensorEquivReal v⟫_ℝ = ⟪u, v⟫_ℝ :=
  tensorEquivReal.inner_map_map u v

/-- Uniqueness of `tensorEquivReal`: any linear isometric equivalence
`HilbertTensor ℝ F E ≃ₗᵢ[ℝ] HilbertSchmidtOp ℝ E F` mapping `HilbertTensor.tmul ℝ y x` to
`rankOne x y` coincides with `tensorEquivReal`. -/
theorem eq_tensorEquivReal_of_tmul
    (e : HilbertTensor ℝ F E ≃ₗᵢ[ℝ] HilbertSchmidtOp ℝ E F)
    (h : ∀ (y : F) (x : E), e (HilbertTensor.tmul ℝ y x) = rankOne x y) :
    e = tensorEquivReal :=
  HilbertTensor.isometryEquiv_ext fun y x ↦ by rw [h y x, tensorEquivReal_tmul]

end RealTensorIsomorphism

/-! ### Positive and negative benchmark witnesses -/

section Witnesses

/-- Bundled Hilbert–Schmidt identity operator on the one-dimensional scalar Hilbert space `𝕜`. -/
def idScalar (𝕜 : Type*) [RCLike 𝕜] : HilbertSchmidtOp 𝕜 𝕜 𝕜 :=
  ofIsHilbertSchmidt (ContinuousLinearMap.id 𝕜 𝕜)
    (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _)

/-- Definitional unfolding of `TauCeti.HilbertSchmidtOp.idScalar`. -/
theorem idScalar_def (𝕜 : Type*) [RCLike 𝕜] :
    idScalar 𝕜 =
      ofIsHilbertSchmidt (ContinuousLinearMap.id 𝕜 𝕜)
        (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _) := by rfl

/-- The underlying bounded linear map of `idScalar 𝕜` is `ContinuousLinearMap.id 𝕜 𝕜`. -/
@[simp, grind =]
theorem toContinuousLinearMap_idScalar (𝕜 : Type*) [RCLike 𝕜] :
    (idScalar 𝕜).toContinuousLinearMap = ContinuousLinearMap.id 𝕜 𝕜 := by rfl

/-- Pointwise evaluation of `idScalar 𝕜` is the identity on `𝕜`. -/
theorem idScalar_apply (𝕜 : Type*) [RCLike 𝕜] (z : 𝕜) :
    (idScalar 𝕜).toContinuousLinearMap z = z := by rfl

/-- `idScalar 𝕜` coincides with the rank-one operator `rankOne 1 1`. -/
theorem idScalar_eq_rankOne (𝕜 : Type*) [RCLike 𝕜] :
    idScalar 𝕜 = rankOne (𝕜 := 𝕜) (1 : 𝕜) (1 : 𝕜) := by
  ext; simp

/-- The Hilbert–Schmidt norm of the identity operator on `𝕜` equals `1`. -/
@[simp, grind =]
theorem norm_idScalar (𝕜 : Type*) [RCLike 𝕜] : ‖idScalar 𝕜‖ = 1 := by
  rw [idScalar_eq_rankOne, norm_rankOne, norm_one, mul_one]

end Witnesses

end TauCeti.HilbertSchmidtOp

namespace ContinuousLinearMap

/-- **Positive witness:** the identity operator on the scalar field `𝕜` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_id_scalar (𝕜 : Type*) [RCLike 𝕜] :
    (ContinuousLinearMap.id 𝕜 𝕜).IsHilbertSchmidt :=
  ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _

/-- **Negative witness:** on the infinite-dimensional separable Hilbert space `ℓ²(ℕ, 𝕜)`, the
bounded identity operator is not Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_id_lp (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (ContinuousLinearMap.id 𝕜 ℓ²(ℕ, 𝕜)).IsHilbertSchmidt := by
  let b : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜) := default
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, not_not]
  have hterm (n : ℕ) :
      ‖(ContinuousLinearMap.id 𝕜 ℓ²(ℕ, 𝕜)) (b n)‖ₑ ^ 2 = 1 := by
    simp [← ofReal_norm, b.orthonormal.1 n]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end ContinuousLinearMap

end
