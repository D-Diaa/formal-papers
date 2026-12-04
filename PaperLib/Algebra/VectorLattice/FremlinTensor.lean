module

public import PaperLib.Algebra.VectorLattice.OgasawaraMaeda
public import PaperLib.Algebra.VectorLattice.DenseOpenFun
public import PaperLib.Algebra.VectorLattice.RieszTensorUniqueness
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Existence, Universal Property, and Density of the Fremlin Tensor Product

This module constructs the Archimedean Riesz tensor product `VectorLattice.FremlinTensor E F`
($E \overline{\otimes} F$) for arbitrary Archimedean real vector lattices `E` and `F` and
establishes Fremlin's structural properties, following the representational approach of Fremlin
(1972), Schaefer (*Aspects of Banach Lattices*, 1980), Ogasawara–Maeda, and Wickstead:

1. **Ogasawara–Maeda representation and bi-injective bimorphisms
   (`VectorLattice.ogasawaraRieszHom`, `VectorLattice.ogasawaraProdBilin`,
   `VectorLattice.exists_archimedean_biInjective_rieszBimorphism`)**:
   packages the Ogasawara–Maeda representation `E → S(Ω(E))` as an injective `RieszHom` and
   composes with `DenseOpenFun.prodBilin` to construct a bi-injective Riesz bimorphism
   `E × F → S(Ω(E) × Ω(F))`.
2. **Construction and algebraic embedding (`VectorLattice.FremlinTensor`,
   `VectorLattice.fremlinTensorBilin`, `VectorLattice.fremlinTensorAlgebraicMap`)**:
   defines `FremlinTensor E F` as `rieszTensorProdOf (ogasawaraProdBilin E F)`, equips it with
   Archimedean vector-lattice instances, proves that `TensorProduct ℝ E F` embeds injectively
   (`VectorLattice.fremlinTensorAlgebraicMap_injective`) via principal-ideal continuous-function
   charts (`VectorLattice.exists_principalOrderIdeal_continuousMap_chart`), and shows that the
   algebraic tensor product generates `FremlinTensor E F` as a Riesz subspace
   (`VectorLattice.span_range_fremlinTensorAlgebraicMap_eq_top`).
3. **Sublattice tensor products and universal property
   (`VectorLattice.fremlinTensorSubspaceEquiv`, `VectorLattice.fremlinTensorSubspaceMap`,
   `VectorLattice.existsUnique_rieszHom_fremlinTensor`)**:
   identifies `FremlinTensor E₀ F₀` for Riesz subspaces `E₀ ⊆ E` and `F₀ ⊆ F` with the
   generated Riesz subspace in `FremlinTensor E F`, provides the canonical injective Riesz
   embedding `FremlinTensor E₀ F₀ → FremlinTensor E F`, and proves the universal property for
   Riesz bimorphisms into arbitrary Archimedean vector lattices `G`.
4. **Uniform approximation, supremum density, and scalar identification
   (`VectorLattice.exists_mem_range_algebraic_abs_le`, `VectorLattice.isLUB_pure_nonneg_le`,
   `VectorLattice.exists_pure_pos_le_of_pos_fremlinTensor`,
   `VectorLattice.exists_abs_le_pure_fremlinTensor`, `VectorLattice.fremlinTensorRealEquiv`)**:
   establishes relatively uniform approximation by algebraic tensors, supremum and order-ideal
   density of positive pure tensors, cofinality domination by pure tensors, and the canonical
   Riesz isomorphism `FremlinTensor E ℝ ≃ E`.
5. **Non-vacuity witness (`VectorLattice.nontrivial_fremlinTensor_realProd`)**:
   verifies nontriviality on `(ℝ × ℝ) × (ℝ × ℝ)`.

All results are proved under standard Lean axioms.

## Main declarations

- `VectorLattice.ogasawaraRieszHom`, `VectorLattice.ogasawaraRieszHom_def`,
  `VectorLattice.ogasawaraRieszHom_apply`, `VectorLattice.ogasawaraRieszHom_injective`,
  `VectorLattice.ogasawaraProdBilin`, `VectorLattice.ogasawaraProdBilin_def`,
  `VectorLattice.ogasawaraProdBilin_apply`, `VectorLattice.isRieszBimorphism_ogasawaraProdBilin`,
  `VectorLattice.isBiInjective_ogasawaraProdBilin`,
  `VectorLattice.exists_archimedean_biInjective_rieszBimorphism`
- `VectorLattice.FremlinTensor`, `VectorLattice.instAddCommGroupFremlinTensor`,
  `VectorLattice.instLatticeFremlinTensor`, `VectorLattice.instIsOrderedAddMonoidFremlinTensor`,
  `VectorLattice.instModuleRealFremlinTensor`, `VectorLattice.instPosSMulMonoRealFremlinTensor`,
  `VectorLattice.instIsArchimedeanLatticeGroupFremlinTensor`,
  `VectorLattice.fremlinTensorBilin`, `VectorLattice.isRieszBimorphism_fremlinTensorBilin`,
  `VectorLattice.isBiInjective_fremlinTensorBilin`, `VectorLattice.fremlinTensorAlgebraicMap`,
  `VectorLattice.fremlinTensorAlgebraicMap_def`, `VectorLattice.fremlinTensorAlgebraicMap_tmul`,
  `VectorLattice.span_range_fremlinTensorAlgebraicMap_eq_top`
- `VectorLattice.exists_principalOrderIdeal_continuousMap_chart`,
  `VectorLattice.fremlinTensorAlgebraicMap_injective`
- `VectorLattice.fremlinTensorSubspaceEquiv`, `VectorLattice.fremlinTensorSubspaceMap`,
  `VectorLattice.fremlinTensorSubspaceMap_def`,
  `VectorLattice.fremlinTensorSubspaceMap_injective`,
  `VectorLattice.fremlinTensorSubspaceMap_bilin`,
  `VectorLattice.existsUnique_rieszHom_fremlinTensor`
- `VectorLattice.exists_mem_range_algebraic_abs_le`, `VectorLattice.isLUB_pure_nonneg_le`,
  `VectorLattice.exists_pure_pos_le_of_pos_fremlinTensor`,
  `VectorLattice.exists_abs_le_pure_fremlinTensor`, `VectorLattice.fremlinTensorRealEquiv`,
  `VectorLattice.fremlinTensorRealEquiv_bilin`, `VectorLattice.fremlinTensorRealEquiv_symm_apply`
- `VectorLattice.nontrivial_fremlinTensor_realProd`
-/

public section

namespace VectorLattice

open PaperLib (RieszHom)

universe u v

/-! ### Section 1: Ogasawara–Maeda Representation and Bi-Injective Bimorphisms -/

section OgasawaraRepresentation

variable (E : Type u)
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- The Ogasawara–Maeda representation `E → S(Ω(E))` bundled as a `RieszHom`. -/
noncomputable def ogasawaraRieszHom :
    RieszHom ℝ E (DenseOpenFun (OgasawaraSpace E)) where
  toFun x := DenseOpenFun.mk
    { toFun := ogasawaraFun E x
      domain := ogasawaraDomain E x
      isOpen_domain' := isOpen_ogasawaraDomain x
      dense_domain' := dense_ogasawaraDomain x
      continuousOn' := continuousOn_ogasawaraFun x }
  map_add' _ _ := DenseOpenFun.mk_eq_mk_iff.mpr fun _ ⟨_, hσx, hσy⟩ ↦
    ogasawaraFun_add hσx hσy
  map_smul' c _ := DenseOpenFun.mk_eq_mk_iff.mpr fun _ ⟨_, hσx⟩ ↦
    ogasawaraFun_smul c hσx
  map_sup' _ _ := DenseOpenFun.mk_eq_mk_iff.mpr fun _ ⟨_, hσx, hσy⟩ ↦
    ogasawaraFun_sup hσx hσy

/-- Definitional unfolding of `VectorLattice.ogasawaraRieszHom`. -/
lemma ogasawaraRieszHom_def :
    ogasawaraRieszHom E =
      { toFun := fun x ↦ DenseOpenFun.mk
          { toFun := ogasawaraFun E x
            domain := ogasawaraDomain E x
            isOpen_domain' := isOpen_ogasawaraDomain x
            dense_domain' := dense_ogasawaraDomain x
            continuousOn' := continuousOn_ogasawaraFun x }
        map_add' := fun _ _ ↦ DenseOpenFun.mk_eq_mk_iff.mpr fun _ ⟨_, hσx, hσy⟩ ↦
          ogasawaraFun_add hσx hσy
        map_smul' := fun c _ ↦ DenseOpenFun.mk_eq_mk_iff.mpr fun _ ⟨_, hσx⟩ ↦
          ogasawaraFun_smul c hσx
        map_sup' := fun _ _ ↦ DenseOpenFun.mk_eq_mk_iff.mpr fun _ ⟨_, hσx, hσy⟩ ↦
          ogasawaraFun_sup hσx hσy } := by rfl

/-- Evaluation of `VectorLattice.ogasawaraRieszHom E` at `x : E`. -/
@[simp, grind =]
lemma ogasawaraRieszHom_apply (x : E) :
    ogasawaraRieszHom E x = DenseOpenFun.mk
      { toFun := ogasawaraFun E x
        domain := ogasawaraDomain E x
        isOpen_domain' := isOpen_ogasawaraDomain x
        dense_domain' := dense_ogasawaraDomain x
        continuousOn' := continuousOn_ogasawaraFun x } := by rfl

/-- The Ogasawara–Maeda representation `ogasawaraRieszHom E` is injective. -/
theorem ogasawaraRieszHom_injective : Function.Injective (ogasawaraRieszHom E) := by
  intro x y hxy
  have hsub : ogasawaraRieszHom E (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hzero : ∀ σ ∈ ogasawaraDomain E (x - y), ogasawaraFun E (x - y) σ = 0 :=
    fun σ hσ ↦ (DenseOpenFun.mk_eq_zero_iff.mp hsub) σ hσ
  exact sub_eq_zero.mp (eq_zero_of_ogasawaraFun_eq_zero hzero)

end OgasawaraRepresentation

section StartPoint

variable (E : Type u) (F : Type v)
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- Canonical bi-injective Riesz bimorphism `E × F → S(Ω(E) × Ω(F))` induced by the
Ogasawara–Maeda representations of `E` and `F`. -/
noncomputable def ogasawaraProdBilin :
    E →ₗ[ℝ] F →ₗ[ℝ] DenseOpenFun (OgasawaraSpace E × OgasawaraSpace F) :=
  (DenseOpenFun.prodBilin (OgasawaraSpace E) (OgasawaraSpace F)).compl₁₂
    (ogasawaraRieszHom E).toLinearMap (ogasawaraRieszHom F).toLinearMap

/-- Definitional unfolding of `VectorLattice.ogasawaraProdBilin`. -/
lemma ogasawaraProdBilin_def :
    ogasawaraProdBilin E F =
      (DenseOpenFun.prodBilin (OgasawaraSpace E) (OgasawaraSpace F)).compl₁₂
        (ogasawaraRieszHom E).toLinearMap (ogasawaraRieszHom F).toLinearMap := by rfl

/-- Evaluation of `ogasawaraProdBilin E F` at `(x, y)`. -/
@[simp, grind =]
lemma ogasawaraProdBilin_apply (x : E) (y : F) :
    ogasawaraProdBilin E F x y =
      DenseOpenFun.prodBilin (OgasawaraSpace E) (OgasawaraSpace F)
        (ogasawaraRieszHom E x) (ogasawaraRieszHom F y) := by rfl

/-- `ogasawaraProdBilin E F` is a Riesz bimorphism. -/
theorem isRieszBimorphism_ogasawaraProdBilin :
    (ogasawaraProdBilin E F).IsRieszBimorphism := by
  refine ⟨fun y hy x₁ x₂ ↦ ?_, fun x hx y₁ y₂ ↦ ?_⟩
  · change DenseOpenFun.prodBilin _ _ (ogasawaraRieszHom E (x₁ ⊔ x₂)) (ogasawaraRieszHom F y) =
      DenseOpenFun.prodBilin _ _ (ogasawaraRieszHom E x₁) (ogasawaraRieszHom F y) ⊔
      DenseOpenFun.prodBilin _ _ (ogasawaraRieszHom E x₂) (ogasawaraRieszHom F y)
    have hy' : 0 ≤ ogasawaraRieszHom F y :=
      (ogasawaraRieszHom F).isRieszHom_toLinearMap.nonneg_of_nonneg hy
    rw [map_sup (ogasawaraRieszHom E)]
    exact (DenseOpenFun.isRieszHom_prodBilin_left hy').map_sup
      (ogasawaraRieszHom E x₁) (ogasawaraRieszHom E x₂)
  · change DenseOpenFun.prodBilin _ _ (ogasawaraRieszHom E x) (ogasawaraRieszHom F (y₁ ⊔ y₂)) =
      DenseOpenFun.prodBilin _ _ (ogasawaraRieszHom E x) (ogasawaraRieszHom F y₁) ⊔
      DenseOpenFun.prodBilin _ _ (ogasawaraRieszHom E x) (ogasawaraRieszHom F y₂)
    have hx' : 0 ≤ ogasawaraRieszHom E x :=
      (ogasawaraRieszHom E).isRieszHom_toLinearMap.nonneg_of_nonneg hx
    rw [map_sup (ogasawaraRieszHom F)]
    exact (DenseOpenFun.isRieszHom_prodBilin_right hx').map_sup
      (ogasawaraRieszHom F y₁) (ogasawaraRieszHom F y₂)

/-- `ogasawaraProdBilin E F` is bi-injective. -/
theorem isBiInjective_ogasawaraProdBilin :
    (ogasawaraProdBilin E F).IsBiInjective := by
  intro x y h
  rw [ogasawaraProdBilin_apply, DenseOpenFun.prodBilin_eq_zero_iff] at h
  rcases h with hx | hy
  · left
    exact ogasawaraRieszHom_injective E (hx.trans (map_zero (ogasawaraRieszHom E)).symm)
  · right
    exact ogasawaraRieszHom_injective F (hy.trans (map_zero (ogasawaraRieszHom F)).symm)

/-- **Existence of bi-injective Riesz bimorphisms**: for all Archimedean Riesz spaces `E` and
`F`, there exist an Archimedean Riesz space `G` and a bi-injective Riesz bimorphism
`φ : E →ₗ[ℝ] F →ₗ[ℝ] G`. -/
theorem exists_archimedean_biInjective_rieszBimorphism :
    ∃ (G : Type (max u v))
      (_ : AddCommGroup G) (_ : Lattice G) (_ : IsOrderedAddMonoid G)
      (_ : Module ℝ G) (_ : PosSMulMono ℝ G) (_ : IsArchimedeanLatticeGroup G)
      (φ : E →ₗ[ℝ] F →ₗ[ℝ] G),
      φ.IsRieszBimorphism ∧ φ.IsBiInjective :=
  ⟨DenseOpenFun (OgasawaraSpace E × OgasawaraSpace F),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ogasawaraProdBilin E F,
    isRieszBimorphism_ogasawaraProdBilin E F,
    isBiInjective_ogasawaraProdBilin E F⟩

end StartPoint

/-! ### Section 2: The Fremlin Tensor Product `FremlinTensor E F` -/

section FremlinTensorDef

variable (E : Type u) (F : Type v)
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- The **Fremlin (Archimedean Riesz) tensor product** `E ⊽ F`, realized as the Riesz subspace
of `S(Ω(E) × Ω(F))` generated by the image of `ogasawaraProdBilin E F`. -/
noncomputable def FremlinTensor : Type (max u v) :=
  rieszTensorProdOf (ogasawaraProdBilin E F)

/-- Additive commutative group structure on `FremlinTensor E F`. -/
noncomputable instance instAddCommGroupFremlinTensor : AddCommGroup (FremlinTensor E F) :=
  inferInstanceAs (AddCommGroup (rieszTensorProdOf (ogasawaraProdBilin E F)))

/-- Lattice structure on `FremlinTensor E F`. -/
noncomputable instance instLatticeFremlinTensor : Lattice (FremlinTensor E F) :=
  inferInstanceAs (Lattice (rieszTensorProdOf (ogasawaraProdBilin E F)))

/-- Translation-invariant ordered additive monoid structure on `FremlinTensor E F`. -/
noncomputable instance instIsOrderedAddMonoidFremlinTensor :
    IsOrderedAddMonoid (FremlinTensor E F) :=
  inferInstanceAs (IsOrderedAddMonoid (rieszTensorProdOf (ogasawaraProdBilin E F)))

/-- Real vector space structure on `FremlinTensor E F`. -/
noncomputable instance instModuleRealFremlinTensor : Module ℝ (FremlinTensor E F) :=
  inferInstanceAs (Module ℝ (rieszTensorProdOf (ogasawaraProdBilin E F)))

/-- Positive scalar monotonicity on `FremlinTensor E F`. -/
noncomputable instance instPosSMulMonoRealFremlinTensor : PosSMulMono ℝ (FremlinTensor E F) :=
  inferInstanceAs (PosSMulMono ℝ (rieszTensorProdOf (ogasawaraProdBilin E F)))

/-- Archimedeanness of `FremlinTensor E F`. -/
noncomputable instance instIsArchimedeanLatticeGroupFremlinTensor :
    IsArchimedeanLatticeGroup (FremlinTensor E F) :=
  inferInstanceAs (IsArchimedeanLatticeGroup (rieszTensorProdOf (ogasawaraProdBilin E F)))

private noncomputable def fremlinTensorEquivOgasawara :
    RieszEquiv ℝ (FremlinTensor E F) (rieszTensorProdOf (ogasawaraProdBilin E F)) :=
  show RieszEquiv ℝ (rieszTensorProdOf (ogasawaraProdBilin E F))
      (rieszTensorProdOf (ogasawaraProdBilin E F)) from
    RieszEquiv.refl ℝ (rieszTensorProdOf (ogasawaraProdBilin E F))

/-- The canonical pure-tensor bilinear map `⊗ : E →ₗ[ℝ] F →ₗ[ℝ] FremlinTensor E F`. -/
noncomputable def fremlinTensorBilin : E →ₗ[ℝ] F →ₗ[ℝ] FremlinTensor E F where
  toFun x :=
    { toFun := fun y ↦ (⟨ogasawaraProdBilin E F x y,
        apply_mem_rieszTensorProdOf (ogasawaraProdBilin E F) x y⟩ :
        rieszTensorProdOf (ogasawaraProdBilin E F))
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (ogasawaraProdBilin E F x) y₁ y₂)
      map_smul' := fun r y ↦ Subtype.ext (map_smul (ogasawaraProdBilin E F x) r y) }
  map_add' x₁ x₂ := by
    ext y
    apply Subtype.ext
    exact DFunLike.congr_fun (map_add (ogasawaraProdBilin E F) x₁ x₂) y
  map_smul' r x := by
    ext y
    apply Subtype.ext
    exact DFunLike.congr_fun (map_smul (ogasawaraProdBilin E F) r x) y

/-- `fremlinTensorBilin E F` is a Riesz bimorphism. -/
theorem isRieszBimorphism_fremlinTensorBilin :
    (fremlinTensorBilin E F).IsRieszBimorphism := by
  refine ⟨fun y hy x₁ x₂ ↦ Subtype.ext ?_, fun x hx y₁ y₂ ↦ Subtype.ext ?_⟩
  · exact (isRieszBimorphism_ogasawaraProdBilin E F).map_sup_left x₁ x₂ hy
  · exact (isRieszBimorphism_ogasawaraProdBilin E F).map_sup_right hx y₁ y₂

/-- `fremlinTensorBilin E F` is bi-injective. -/
theorem isBiInjective_fremlinTensorBilin :
    (fremlinTensorBilin E F).IsBiInjective := fun x y h ↦
  isBiInjective_ogasawaraProdBilin E F x y
    (congrArg (Subtype.val : rieszTensorProdOf (ogasawaraProdBilin E F) → _) h)

/-- Canonical `ℝ`-linear map from the algebraic tensor product `TensorProduct ℝ E F` into
`FremlinTensor E F`. -/
noncomputable def fremlinTensorAlgebraicMap :
    TensorProduct ℝ E F →ₗ[ℝ] FremlinTensor E F :=
  TensorProduct.lift (fremlinTensorBilin E F)

/-- Definitional unfolding of `VectorLattice.fremlinTensorAlgebraicMap`. -/
lemma fremlinTensorAlgebraicMap_def :
    fremlinTensorAlgebraicMap E F = TensorProduct.lift (fremlinTensorBilin E F) := by rfl

/-- On pure tensors `x ⊗ₜ[ℝ] y`, `fremlinTensorAlgebraicMap E F` evaluates to
`fremlinTensorBilin E F x y`. -/
@[simp, grind =]
lemma fremlinTensorAlgebraicMap_tmul (x : E) (y : F) :
    fremlinTensorAlgebraicMap E F (x ⊗ₜ[ℝ] y) = fremlinTensorBilin E F x y :=
  TensorProduct.lift.tmul x y

/-- **Fremlin generation property**: the Riesz subspace of `FremlinTensor E F` generated by the
range of `fremlinTensorAlgebraicMap E F` is all of `FremlinTensor E F`. -/
theorem span_range_fremlinTensorAlgebraicMap_eq_top :
    RieszSubspace.span (Set.range (fremlinTensorAlgebraicMap E F)) = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_
  let S : RieszSubspace (FremlinTensor E F) :=
    RieszSubspace.span (Set.range (fremlinTensorAlgebraicMap E F))
  suffices h : ∀ (z : DenseOpenFun (OgasawaraSpace E × OgasawaraSpace F))
      (hz : z ∈ RieszSubspace.span
        (Set.range fun p : E × F ↦ ogasawaraProdBilin E F p.1 p.2)),
      (⟨z, (mem_rieszTensorProdOf_iff (ogasawaraProdBilin E F)).mpr hz⟩ :
        FremlinTensor E F) ∈ S from
    h w.1 ((mem_rieszTensorProdOf_iff (ogasawaraProdBilin E F)).mp w.2)
  intro z hz
  induction hz using RieszSubspace.span_induction with
  | mem u hu =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hu
    exact RieszSubspace.subset_span ⟨x ⊗ₜ[ℝ] y, fremlinTensorAlgebraicMap_tmul E F x y⟩
  | zero => exact S.zero_mem
  | add z₁ z₂ _ _ ih₁ ih₂ => exact S.add_mem ih₁ ih₂
  | smul r z₁ _ ih => exact S.smul_mem r ih
  | sup z₁ z₂ _ _ ih₁ ih₂ => exact S.sup_mem ih₁ ih₂

end FremlinTensorDef

/-! ### Section 3: Principal-Ideal Representation Chart and Algebraic Injectivity -/

section PrincipalIdealChart

private noncomputable abbrev resBilin {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]
    (u : E) (v : F) :
    principalOrderIdeal u →ₗ[ℝ] principalOrderIdeal v →ₗ[ℝ] FremlinTensor E F :=
  (fremlinTensorBilin E F).compl₁₂
    (principalOrderIdeal u).subtype.toLinearMap
    (principalOrderIdeal v).subtype.toLinearMap

private noncomputable abbrev resTensor {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]
    (u : E) (v : F) : RieszSubspace (FremlinTensor E F) :=
  rieszTensorProdOf (resBilin u v)

private lemma resTensor_def {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]
    (u : E) (v : F) :
    resTensor u v = RieszSubspace.span
      (Set.range fun p : principalOrderIdeal u × principalOrderIdeal v ↦
        fremlinTensorBilin E F p.1.1 p.2.1) :=
  rieszTensorProdOf_def (resBilin u v)

private lemma resTensor_mono {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]
    {u₁ u₂ : E} {v₁ v₂ : F}
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ ≤ v₂) :
    resTensor u₁ v₁ ≤ resTensor u₂ v₂ := by
  conv_lhs => rw [resTensor_def]
  rw [RieszSubspace.span_le]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact apply_mem_rieszTensorProdOf (resBilin u₂ v₂)
    ⟨x.1, principalOrderIdeal_mono hu₁ hu₁₂ x.2⟩
    ⟨y.1, principalOrderIdeal_mono hv₁ hv₁₂ y.2⟩

private noncomputable def principalIdealEmbedding {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]
    {u : E} (hu : 0 ≤ u) {v : F} (hv : 0 ≤ v) :
    Σ' (X : Type u) (Y : Type v) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (Eu : RieszSubspace C(X, ℝ)) (Fv : RieszSubspace C(Y, ℝ))
      (Φu : RieszHom ℝ (principalOrderIdeal u) C(X, ℝ))
      (Ψv : RieszHom ℝ (principalOrderIdeal v) C(Y, ℝ))
      (ι : RieszHom ℝ (resTensor u v) C(X × Y, ℝ)),
      Dense (Eu : Set C(X, ℝ)) ∧ Dense (Fv : Set C(Y, ℝ)) ∧
      (1 : C(X, ℝ)) ∈ Eu ∧ (1 : C(Y, ℝ)) ∈ Fv ∧
      Φu ⟨u, mem_principalOrderIdeal_self u⟩ = 1 ∧
      Ψv ⟨v, mem_principalOrderIdeal_self v⟩ = 1 ∧
      Eu = RieszSubspace.range Φu ∧
      Fv = RieszSubspace.range Ψv ∧
      Function.Injective Φu ∧ Function.Injective Ψv ∧ Function.Injective ι ∧
      (∀ (x : principalOrderIdeal u) (y : principalOrderIdeal v),
        ι ⟨fremlinTensorBilin E F x.1 y.1,
          apply_mem_rieszTensorProdOf ((fremlinTensorBilin E F).compl₁₂
            (principalOrderIdeal u).subtype.toLinearMap
            (principalOrderIdeal v).subtype.toLinearMap) x y⟩ =
          natProdBilin X Y (Φu x) (Ψv y)) := by
  let Iu := principalOrderIdeal u
  let Iv := principalOrderIdeal v
  have hu_unit := isStrongOrderUnit_principalOrderIdeal hu
  have hv_unit := isStrongOrderUnit_principalOrderIdeal hv
  let X : Type u := OrderUnitSpectrum hu_unit
  let Y : Type v := OrderUnitSpectrum hv_unit
  let Φu : RieszHom ℝ Iu C(X, ℝ) := kreinKakutaniMap hu_unit
  let Ψv : RieszHom ℝ Iv C(Y, ℝ) := kreinKakutaniMap hv_unit
  have hΦu_inj : Function.Injective Φu := kreinKakutaniMap_injective hu_unit
  have hΨv_inj : Function.Injective Ψv := kreinKakutaniMap_injective hv_unit
  let Eu := RieszSubspace.range Φu
  let Fv := RieszSubspace.range Ψv
  have hEu_dense : Dense (Eu : Set C(X, ℝ)) := denseRange_kreinKakutaniMap hu_unit
  have hFv_dense : Dense (Fv : Set C(Y, ℝ)) := denseRange_kreinKakutaniMap hv_unit
  have hEu_one : (1 : C(X, ℝ)) ∈ Eu :=
    ⟨⟨u, mem_principalOrderIdeal_self u⟩, kreinKakutaniMap_unit hu_unit⟩
  have hFv_one : (1 : C(Y, ℝ)) ∈ Fv :=
    ⟨⟨v, mem_principalOrderIdeal_self v⟩, kreinKakutaniMap_unit hv_unit⟩
  let eE : RieszEquiv ℝ Iu Eu := RieszSubspace.rangeEquiv Φu hΦu_inj
  let eF : RieszEquiv ℝ Iv Fv := RieszSubspace.rangeEquiv Ψv hΨv_inj
  let φ_res : Iu →ₗ[ℝ] Iv →ₗ[ℝ] FremlinTensor E F :=
    (fremlinTensorBilin E F).compl₁₂ Iu.subtype.toLinearMap Iv.subtype.toLinearMap
  have hφ_res : φ_res.IsRieszBimorphism := (isRieszBimorphism_fremlinTensorBilin E F).restrict Iu Iv
  have hφ_res_bi : φ_res.IsBiInjective :=
    fun x y h ↦ (isBiInjective_fremlinTensorBilin E F x.1 y.1 h).imp Subtype.ext Subtype.ext
  let φ_dense : Eu →ₗ[ℝ] Fv →ₗ[ℝ] FremlinTensor E F :=
    φ_res.compl₁₂ eE.symm.toLinearEquiv.toLinearMap eF.symm.toLinearEquiv.toLinearMap
  have hφ_dense : φ_dense.IsRieszBimorphism := by
    refine ⟨fun y hy x₁ x₂ ↦ ?_, fun x hx y₁ y₂ ↦ ?_⟩
    · change φ_res (eE.symm (x₁ ⊔ x₂)) (eF.symm y) =
        φ_res (eE.symm x₁) (eF.symm y) ⊔ φ_res (eE.symm x₂) (eF.symm y)
      have hy' : 0 ≤ eF.symm y := by
        simpa only [map_zero] using OrderHomClass.mono eF.symm hy
      rw [map_sup eE.symm, hφ_res.map_sup_left _ _ hy']
    · change φ_res (eE.symm x) (eF.symm (y₁ ⊔ y₂)) =
        φ_res (eE.symm x) (eF.symm y₁) ⊔ φ_res (eE.symm x) (eF.symm y₂)
      have hx' : 0 ≤ eE.symm x := by
        simpa only [map_zero] using OrderHomClass.mono eE.symm hx
      rw [map_sup eF.symm, hφ_res.map_sup_right hx' _ _]
  have hφ_dense_bi : φ_dense.IsBiInjective := by
    intro x y h
    rcases hφ_res_bi (eE.symm x) (eF.symm y) h with hx | hy
    · left
      calc x = eE (eE.symm x) := (eE.apply_symm_apply x).symm
        _ = eE 0 := by rw [hx]
        _ = 0 := map_zero eE
    · right
      calc y = eF (eF.symm y) := (eF.apply_symm_apply y).symm
        _ = eF 0 := by rw [hy]
        _ = 0 := map_zero eF
  have hspan_eq : rieszTensorProdOf φ_dense = resTensor u v := by
    refine le_antisymm ?_ ?_
    · rw [rieszTensorProdOf_def, RieszSubspace.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact apply_mem_rieszTensorProdOf φ_res (eE.symm x) (eF.symm y)
    · rw [resTensor_def, RieszSubspace.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      have hm := apply_mem_rieszTensorProdOf φ_dense (eE x) (eF y)
      change φ_res (eE.symm (eE x)) (eF.symm (eF y)) ∈ rieszTensorProdOf φ_dense at hm
      rwa [eE.symm_apply_apply, eF.symm_apply_apply] at hm
  have hmem_dense : ∀ {z : FremlinTensor E F},
      z ∈ resTensor u v → z ∈ rieszTensorProdOf φ_dense := fun hz ↦ hspan_eq.symm ▸ hz
  let iso : RieszEquiv ℝ (rieszTensorProdOf (natProdBilinSubspace Eu Fv))
      (rieszTensorProdOf φ_dense) :=
    (rieszEquiv_rieszTensorProdOf_natProdBilin
      hEu_dense hFv_dense hEu_one hFv_one hφ_dense hφ_dense_bi).choose
  have hiso : ∀ (f : Eu) (g : Fv),
      iso ⟨natProdBilinSubspace Eu Fv f g,
        apply_mem_rieszTensorProdOf (natProdBilinSubspace Eu Fv) f g⟩ =
        ⟨φ_dense f g, apply_mem_rieszTensorProdOf φ_dense f g⟩ :=
    (rieszEquiv_rieszTensorProdOf_natProdBilin
      hEu_dense hFv_dense hEu_one hFv_one hφ_dense hφ_dense_bi).choose_spec.1
  let ι : RieszHom ℝ (resTensor u v) C(X × Y, ℝ) :=
    { toFun := fun w ↦ (iso.symm ⟨w.1, hmem_dense w.2⟩).1
      map_add' := fun w₁ w₂ ↦ by
        have hadd : (⟨(w₁ + w₂).1, hmem_dense (w₁ + w₂).2⟩ : rieszTensorProdOf φ_dense) =
            ⟨w₁.1, hmem_dense w₁.2⟩ + ⟨w₂.1, hmem_dense w₂.2⟩ := rfl
        rw [hadd, map_add]
        rfl
      map_smul' := fun r w ↦ by
        have hsmul : (⟨(r • w).1, hmem_dense (r • w).2⟩ : rieszTensorProdOf φ_dense) =
            r • ⟨w.1, hmem_dense w.2⟩ := rfl
        rw [hsmul, map_smul]
        rfl
      map_sup' := fun w₁ w₂ ↦ by
        have hsup : (⟨(w₁ ⊔ w₂).1, hmem_dense (w₁ ⊔ w₂).2⟩ : rieszTensorProdOf φ_dense) =
            ⟨w₁.1, hmem_dense w₁.2⟩ ⊔ ⟨w₂.1, hmem_dense w₂.2⟩ := rfl
        rw [hsup, map_sup]
        rfl }
  have hι_inj : Function.Injective ι := by
    intro w₁ w₂ h12
    have hsub : iso.symm ⟨w₁.1, hmem_dense w₁.2⟩ = iso.symm ⟨w₂.1, hmem_dense w₂.2⟩ :=
      Subtype.ext h12
    exact Subtype.ext
      (congrArg (Subtype.val : rieszTensorProdOf φ_dense → FremlinTensor E F)
        (EquivLike.injective iso.symm hsub))
  refine ⟨X, Y, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    Eu, Fv, Φu, Ψv, ι, hEu_dense, hFv_dense, hEu_one, hFv_one,
    kreinKakutaniMap_unit hu_unit, kreinKakutaniMap_unit hv_unit,
    rfl, rfl, hΦu_inj, hΨv_inj, hι_inj, ?_⟩
  intro x y
  have hφ_eq : φ_dense (eE x) (eF y) = fremlinTensorBilin E F x.1 y.1 := by
    change φ_res (eE.symm (eE x)) (eF.symm (eF y)) = fremlinTensorBilin E F x.1 y.1
    rw [eE.symm_apply_apply, eF.symm_apply_apply]
    rfl
  have hsub : (⟨fremlinTensorBilin E F x.1 y.1,
      hmem_dense (apply_mem_rieszTensorProdOf φ_res x y)⟩ : rieszTensorProdOf φ_dense) =
      ⟨φ_dense (eE x) (eF y), apply_mem_rieszTensorProdOf φ_dense (eE x) (eF y)⟩ :=
    Subtype.ext hφ_eq.symm
  change (iso.symm ⟨fremlinTensorBilin E F x.1 y.1, _⟩).1 = natProdBilin X Y (Φu x) (Ψv y)
  rw [hsub, ← hiso (eE x) (eF y), iso.symm_apply_apply]
  exact natProdBilinSubspace_apply Eu Fv (eE x) (eF y)

/-- **Principal-ideal continuous-function chart**: for `0 ≤ u₀ : E` and `0 ≤ v₀ : F`, the
principal order ideals `principalOrderIdeal u₀` and `principalOrderIdeal v₀` embed as uniformly
dense unital Riesz subspaces of `C(X, ℝ)` and `C(Y, ℝ)` for compact Hausdorff spaces `X` and `Y`,
compatibly with an injective Riesz embedding of the generated Riesz tensor subspace into
`C(X × Y, ℝ)`. -/
theorem exists_principalOrderIdeal_continuousMap_chart {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]
    {u₀ : E} (hu₀ : 0 ≤ u₀) {v₀ : F} (hv₀ : 0 ≤ v₀) :
    ∃ (X : Type u) (Y : Type v) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (Φu : RieszHom ℝ (principalOrderIdeal u₀) C(X, ℝ))
      (Ψv : RieszHom ℝ (principalOrderIdeal v₀) C(Y, ℝ))
      (ι : RieszHom ℝ (rieszTensorProdOf
        ((fremlinTensorBilin E F).compl₁₂
          (principalOrderIdeal u₀).subtype.toLinearMap
          (principalOrderIdeal v₀).subtype.toLinearMap)) C(X × Y, ℝ)),
      Dense (RieszSubspace.range Φu : Set C(X, ℝ)) ∧
      Dense (RieszSubspace.range Ψv : Set C(Y, ℝ)) ∧
      (1 : C(X, ℝ)) ∈ RieszSubspace.range Φu ∧
      (1 : C(Y, ℝ)) ∈ RieszSubspace.range Ψv ∧
      Φu ⟨u₀, mem_principalOrderIdeal_self u₀⟩ = 1 ∧
      Ψv ⟨v₀, mem_principalOrderIdeal_self v₀⟩ = 1 ∧
      Function.Injective Φu ∧ Function.Injective Ψv ∧ Function.Injective ι ∧
      (∀ (x : principalOrderIdeal u₀) (y : principalOrderIdeal v₀),
        ι ⟨fremlinTensorBilin E F x.1 y.1,
          apply_mem_rieszTensorProdOf ((fremlinTensorBilin E F).compl₁₂
            (principalOrderIdeal u₀).subtype.toLinearMap
            (principalOrderIdeal v₀).subtype.toLinearMap) x y⟩ =
          natProdBilin X Y (Φu x) (Ψv y)) := by
  obtain ⟨X, Y, instTX, instCX, instT2X, instTY, instCY, instT2Y,
    Eu, Fv, Φu, Ψv, ι, hEu_dense, hFv_dense, hEu_one, hFv_one, hΦu_u, hΨv_v,
    hEu_range, hFv_range, hΦu_inj, hΨv_inj, hι_inj, hι_pure⟩ :=
    principalIdealEmbedding hu₀ hv₀
  subst hEu_range hFv_range
  exact ⟨X, Y, instTX, instCX, instT2X, instTY, instCY, instT2Y, Φu, Ψv, ι,
    hEu_dense, hFv_dense, hEu_one, hFv_one, hΦu_u, hΨv_v, hΦu_inj, hΨv_inj, hι_inj, hι_pure⟩

private lemma mem_principalOrderIdeal_sum_abs {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    (S : Finset E) (x : Submodule.span ℝ (S : Set E)) :
    (x : E) ∈ principalOrderIdeal (∑ z ∈ S, |z|) := by
  have hu : 0 ≤ ∑ z ∈ S, |z| := Finset.sum_nonneg fun z _ ↦ abs_nonneg z
  rcases x with ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rw [mem_principalOrderIdeal_iff_of_nonneg hu]
    refine ⟨1, zero_le_one, ?_⟩
    rw [one_smul]
    exact Finset.single_le_sum (fun a _ ↦ abs_nonneg a) hz
  | zero => exact (principalOrderIdeal _).zero_mem
  | add z₁ z₂ _ _ ih₁ ih₂ => exact (principalOrderIdeal _).add_mem ih₁ ih₂
  | smul r z _ ih => exact (principalOrderIdeal _).smul_mem r ih

/-- **Injectivity of the algebraic tensor product map**: the canonical `ℝ`-linear map
`fremlinTensorAlgebraicMap E F : TensorProduct ℝ E F →ₗ[ℝ] FremlinTensor E F` is injective. -/
theorem fremlinTensorAlgebraicMap_injective {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F] :
    Function.Injective (fremlinTensorAlgebraicMap E F) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro t ht
  rw [LinearMap.mem_ker] at ht
  have hex_fin : ∃ (SE : Finset E) (SF : Finset F),
      t ∈ LinearMap.range (TensorProduct.map
        (Submodule.span ℝ (SE : Set E)).subtype
        (Submodule.span ℝ (SF : Set F)).subtype) := by
    clear ht
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨{x}, {y},
        ⟨⟨x, Submodule.subset_span (Finset.mem_singleton_self x)⟩ ⊗ₜ[ℝ]
          ⟨y, Submodule.subset_span (Finset.mem_singleton_self y)⟩, ?_⟩⟩
      simp
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨SE₁, SF₁, ⟨u₁, hu₁⟩⟩ := ih₁
      obtain ⟨SE₂, SF₂, ⟨u₂, hu₂⟩⟩ := ih₂
      classical
      let SE := SE₁ ∪ SE₂
      let SF := SF₁ ∪ SF₂
      let iE₁ := Submodule.inclusion (Submodule.span_mono (R := ℝ)
        (Finset.coe_subset.mpr (Finset.subset_union_left : SE₁ ⊆ SE)))
      let iE₂ := Submodule.inclusion (Submodule.span_mono (R := ℝ)
        (Finset.coe_subset.mpr (Finset.subset_union_right : SE₂ ⊆ SE)))
      let iF₁ := Submodule.inclusion (Submodule.span_mono (R := ℝ)
        (Finset.coe_subset.mpr (Finset.subset_union_left : SF₁ ⊆ SF)))
      let iF₂ := Submodule.inclusion (Submodule.span_mono (R := ℝ)
        (Finset.coe_subset.mpr (Finset.subset_union_right : SF₂ ⊆ SF)))
      refine ⟨SE, SF, ⟨TensorProduct.map iE₁ iF₁ u₁ + TensorProduct.map iE₂ iF₂ u₂, ?_⟩⟩
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← TensorProduct.map_comp, ← TensorProduct.map_comp]
      have hE₁ : (Submodule.span ℝ (SE : Set E)).subtype.comp iE₁ =
          (Submodule.span ℝ (SE₁ : Set E)).subtype := rfl
      have hE₂ : (Submodule.span ℝ (SE : Set E)).subtype.comp iE₂ =
          (Submodule.span ℝ (SE₂ : Set E)).subtype := rfl
      have hF₁ : (Submodule.span ℝ (SF : Set F)).subtype.comp iF₁ =
          (Submodule.span ℝ (SF₁ : Set F)).subtype := rfl
      have hF₂ : (Submodule.span ℝ (SF : Set F)).subtype.comp iF₂ =
          (Submodule.span ℝ (SF₂ : Set F)).subtype := rfl
      rw [hE₁, hE₂, hF₁, hF₂, hu₁, hu₂]
  obtain ⟨SE, SF, ⟨u, rfl⟩⟩ := hex_fin
  let Usub : Submodule ℝ E := Submodule.span ℝ (SE : Set E)
  let Vsub : Submodule ℝ F := Submodule.span ℝ (SF : Set F)
  have : FiniteDimensional ℝ Vsub :=
    FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet SF)
  let b : Module.Basis (Fin (Module.finrank ℝ Vsub)) ℝ Vsub := Module.finBasis ℝ Vsub
  let e : Fin (Module.finrank ℝ Vsub) → Usub := fun k ↦
    ((TensorProduct.rid ℝ Usub).toLinearMap.comp
      (TensorProduct.map (LinearMap.id (R := ℝ) (M := Usub))
        ((Finsupp.lapply k).comp b.repr.toLinearMap))) u
  have hu_eq : u = ∑ k : Fin (Module.finrank ℝ Vsub), e k ⊗ₜ[ℝ] b k := by
    clear ht
    induction u using TensorProduct.inductionOn with
    | tmul x v =>
      have hv_sum : v = ∑ k, b.repr v k • b k := (b.sum_repr v).symm
      conv_lhs => rw [hv_sum]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hek : e k = b.repr v k • x := by simp [e]
      rw [hek, TensorProduct.smul_tmul]
    | add u₁ u₂ ih₁ ih₂ =>
      conv_lhs => rw [ih₁, ih₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_add, e]
      rw [TensorProduct.add_tmul]
  let u₀ : E := ∑ x ∈ SE, |x|
  let v₀ : F := ∑ y ∈ SF, |y|
  have hu₀ : 0 ≤ u₀ := Finset.sum_nonneg fun x _ ↦ abs_nonneg x
  have hv₀ : 0 ≤ v₀ := Finset.sum_nonneg fun y _ ↦ abs_nonneg y
  have hU_mem : ∀ x : Usub, (x : E) ∈ principalOrderIdeal u₀ := mem_principalOrderIdeal_sum_abs SE
  have hV_mem : ∀ y : Vsub, (y : F) ∈ principalOrderIdeal v₀ := mem_principalOrderIdeal_sum_abs SF
  obtain ⟨X, Y, _, _, _, _, _, _, _, _, Φu, Ψv, ι,
    _, _, _, _, _, _, _, _, hΦu_inj, hΨv_inj, _, hι_pure⟩ :=
    principalIdealEmbedding hu₀ hv₀
  let Iu := principalOrderIdeal u₀
  let Iv := principalOrderIdeal v₀
  have hsum_zero : ∑ k : Fin (Module.finrank ℝ Vsub),
      natProdBilin X Y (Φu ⟨(e k : E), hU_mem (e k)⟩) (Ψv ⟨(b k : F), hV_mem (b k)⟩) = 0 := by
    have hmem_k : ∀ k : Fin (Module.finrank ℝ Vsub),
        fremlinTensorBilin E F (e k : E) (b k : F) ∈ resTensor u₀ v₀ := fun k ↦
      apply_mem_rieszTensorProdOf (resBilin u₀ v₀)
        ⟨(e k : E), hU_mem (e k)⟩ ⟨(b k : F), hV_mem (b k)⟩
    have h0 : ∑ k : Fin (Module.finrank ℝ Vsub),
        (⟨fremlinTensorBilin E F (e k : E) (b k : F), hmem_k k⟩ : resTensor u₀ v₀) = 0 := by
      ext
      change (resTensor u₀ v₀).subtype (∑ k, _) = 0
      rw [map_sum]
      have ht' := ht
      rw [hu_eq, map_sum, map_sum] at ht'
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
        fremlinTensorAlgebraicMap_tmul] at ht'
      simpa only [RieszSubspace.subtype_apply] using ht'
    have hι0 : ι.toLinearMap
        (∑ k : Fin (Module.finrank ℝ Vsub),
          (⟨fremlinTensorBilin E F (e k : E) (b k : F), hmem_k k⟩ : resTensor u₀ v₀)) = 0 :=
      (congrArg ι h0).trans (map_zero ι)
    rw [map_sum] at hι0
    refine Eq.trans ?_ hι0
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (hι_pure ⟨(e k : E), hU_mem (e k)⟩ ⟨(b k : F), hV_mem (b k)⟩).symm
  have he_zero : ∀ k : Fin (Module.finrank ℝ Vsub), e k = 0 := by
    intro k
    have hIu0 : (⟨(e k : E), hU_mem (e k)⟩ : Iu) = 0 := by
      apply hΦu_inj
      rw [map_zero]
      ext x
      have hlin_C : ∑ j : Fin (Module.finrank ℝ Vsub),
          (Φu ⟨(e j : E), hU_mem (e j)⟩ x) • Ψv ⟨(b j : F), hV_mem (b j)⟩ = 0 := by
        ext y
        have hp := DFunLike.congr_fun hsum_zero (x, y)
        simpa only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
          natProdBilin_apply, smul_eq_mul, ContinuousMap.zero_apply] using hp
      have hlin_Iv : Ψv (∑ j : Fin (Module.finrank ℝ Vsub),
          (Φu ⟨(e j : E), hU_mem (e j)⟩ x) • ⟨(b j : F), hV_mem (b j)⟩) = 0 := by
        change Ψv.toLinearMap (∑ j, _) = 0
        rw [map_sum]
        have hlin_C' : ∑ j : Fin (Module.finrank ℝ Vsub),
            (Φu ⟨(e j : E), hU_mem (e j)⟩ x) •
              Ψv.toLinearMap ⟨(b j : F), hV_mem (b j)⟩ = 0 := hlin_C
        simpa only [map_smul] using hlin_C'
      have hlin_F : ∑ j : Fin (Module.finrank ℝ Vsub),
          (Φu ⟨(e j : E), hU_mem (e j)⟩ x) • (b j : Vsub) = 0 := by
        ext
        have hIv0 := congrArg (Subtype.val : Iv → F) (hΨv_inj (hlin_Iv.trans (map_zero Ψv).symm))
        change Iv.subtype (∑ j, _) = 0 at hIv0
        rw [map_sum] at hIv0
        have hIv0' : ∑ j : Fin (Module.finrank ℝ Vsub),
            (Φu ⟨(e j : E), hU_mem (e j)⟩ x) • (b j : F) = 0 := hIv0
        simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] using hIv0'
      exact Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j ↦ Φu ⟨(e j : E), hU_mem (e j)⟩ x) hlin_F k
    exact Subtype.ext (congrArg (Subtype.val : Iu → E) hIu0)
  rw [hu_eq]
  simp [he_zero]

end PrincipalIdealChart

/-! ### Section 4: Sublattice Tensor Product, Universal Property, and Density -/

section MainTensorTheorems

variable {E : Type u} {F : Type v}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- **Sublattice tensor product identification**: if `E₀` and `F₀` are Riesz subspaces of
Archimedean Riesz spaces `E` and `F`, then `FremlinTensor E₀ F₀` is uniquely Riesz isomorphic
to the Riesz subspace of `FremlinTensor E F` generated by `{x ⊗ y | x ∈ E₀, y ∈ F₀}` via a
map identifying `fremlinTensorBilin E₀ F₀ x y` with `fremlinTensorBilin E F x y`. -/
theorem fremlinTensorSubspaceEquiv
    (E₀ : RieszSubspace E) (F₀ : RieszSubspace F) :
    ∃! T : RieszEquiv ℝ (FremlinTensor E₀ F₀)
      (rieszTensorProdOf
        ((fremlinTensorBilin E F).compl₁₂ E₀.subtype.toLinearMap F₀.subtype.toLinearMap)),
      ∀ (x : E₀) (y : F₀),
        T (fremlinTensorBilin E₀ F₀ x y) =
          ⟨fremlinTensorBilin E F x y,
            apply_mem_rieszTensorProdOf
              ((fremlinTensorBilin E F).compl₁₂
                E₀.subtype.toLinearMap F₀.subtype.toLinearMap) x y⟩ := by
  let φ₂ : E₀ →ₗ[ℝ] F₀ →ₗ[ℝ] FremlinTensor E F :=
    (fremlinTensorBilin E F).compl₁₂ E₀.subtype.toLinearMap F₀.subtype.toLinearMap
  have hφ₂ : φ₂.IsRieszBimorphism := (isRieszBimorphism_fremlinTensorBilin E F).restrict E₀ F₀
  have hφ₂_bi : φ₂.IsBiInjective :=
    fun x y h ↦ (isBiInjective_fremlinTensorBilin E F x.1 y.1 h).imp Subtype.ext Subtype.ext
  obtain ⟨T₀, hT₀, hT₀_uniq⟩ := existsUnique_rieszEquiv_rieszTensorProdOf
    (isRieszBimorphism_ogasawaraProdBilin E₀ F₀)
    (isBiInjective_ogasawaraProdBilin E₀ F₀)
    hφ₂ hφ₂_bi
  let e₀ := fremlinTensorEquivOgasawara E₀ F₀
  refine ⟨e₀.trans T₀, fun x y ↦ hT₀ x y, fun T' hT' ↦ ?_⟩
  have hcomp : e₀.symm.trans T' = T₀ :=
    hT₀_uniq (e₀.symm.trans T') fun x y ↦ hT' x y
  refine DFunLike.ext T' (e₀.trans T₀) fun w ↦ ?_
  calc T' w = T' (e₀.symm (e₀ w)) := by rw [e₀.symm_apply_apply]
    _ = (e₀.symm.trans T') (e₀ w) := rfl
    _ = T₀ (e₀ w) := DFunLike.congr_fun hcomp (e₀ w)
    _ = (e₀.trans T₀) w := rfl

/-- Canonical injective Riesz homomorphism `FremlinTensor E₀ F₀ → FremlinTensor E F` induced by
Riesz subspaces `E₀ ≤ E` and `F₀ ≤ F`. -/
noncomputable def fremlinTensorSubspaceMap
    (E₀ : RieszSubspace E) (F₀ : RieszSubspace F) :
    RieszHom ℝ (FremlinTensor E₀ F₀) (FremlinTensor E F) :=
  (RieszSubspace.subtype _).comp (fremlinTensorSubspaceEquiv E₀ F₀).choose.toRieszHom

/-- Definitional unfolding of `VectorLattice.fremlinTensorSubspaceMap`. -/
lemma fremlinTensorSubspaceMap_def
    (E₀ : RieszSubspace E) (F₀ : RieszSubspace F) :
    fremlinTensorSubspaceMap E₀ F₀ =
      (RieszSubspace.subtype _).comp
        (fremlinTensorSubspaceEquiv E₀ F₀).choose.toRieszHom := by rfl

/-- The canonical sublattice tensor embedding `fremlinTensorSubspaceMap E₀ F₀` is injective. -/
theorem fremlinTensorSubspaceMap_injective
    (E₀ : RieszSubspace E) (F₀ : RieszSubspace F) :
    Function.Injective (fremlinTensorSubspaceMap E₀ F₀) :=
  (RieszSubspace.subtype_injective _).comp
    (EquivLike.injective (fremlinTensorSubspaceEquiv E₀ F₀).choose)

/-- `fremlinTensorSubspaceMap E₀ F₀` sends `fremlinTensorBilin E₀ F₀ x y` to
`fremlinTensorBilin E F x y`. -/
@[simp, grind =]
theorem fremlinTensorSubspaceMap_bilin
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F} (x : E₀) (y : F₀) :
    fremlinTensorSubspaceMap E₀ F₀ (fremlinTensorBilin E₀ F₀ x y) =
      fremlinTensorBilin E F x y :=
  congrArg Subtype.val ((fremlinTensorSubspaceEquiv E₀ F₀).choose_spec.1 x y)

private lemma mem_span_range_fremlinTensorBilin (w : FremlinTensor E F) :
    w ∈ RieszSubspace.span
      (Set.range fun p : E × F ↦ fremlinTensorBilin E F p.1 p.2) := by
  have hw_top : w ∈ (⊤ : RieszSubspace (FremlinTensor E F)) := trivial
  rw [← span_range_fremlinTensorAlgebraicMap_eq_top] at hw_top
  refine RieszSubspace.span_le.mpr ?_ hw_top
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [fremlinTensorAlgebraicMap_tmul]
    exact RieszSubspace.subset_span ⟨(x, y), rfl⟩
  | add t₁ t₂ ih₁ ih₂ =>
    rw [map_add]
    exact (RieszSubspace.span _).add_mem ih₁ ih₂

private lemma existsUnique_localRieszHom {G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G] [IsArchimedeanLatticeGroup G]
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism)
    {u : E} (hu : 0 ≤ u) {v : F} (hv : 0 ≤ v) :
    ∃! Tuv : RieszHom ℝ (resTensor u v) G,
      ∀ (x : principalOrderIdeal u) (y : principalOrderIdeal v),
        Tuv ⟨fremlinTensorBilin E F x.1 y.1,
          apply_mem_rieszTensorProdOf (resBilin u v) x y⟩ = φ x.1 y.1 := by
  obtain ⟨X, Y, _, _, _, _, _, _, Eu, Fv, Φu, Ψv, ι,
    hEu_dense, hFv_dense, hEu_one, hFv_one, _, _, hEu_range, hFv_range,
    hΦu_inj, hΨv_inj, _, hι_pure⟩ :=
    principalIdealEmbedding hu hv
  subst hEu_range hFv_range
  let Iu := principalOrderIdeal u
  let Iv := principalOrderIdeal v
  let eE : RieszEquiv ℝ Iu (RieszSubspace.range Φu) := RieszSubspace.rangeEquiv Φu hΦu_inj
  let eF : RieszEquiv ℝ Iv (RieszSubspace.range Ψv) := RieszSubspace.rangeEquiv Ψv hΨv_inj
  let φ_dense :
      RieszSubspace.range Φu →ₗ[ℝ] RieszSubspace.range Ψv →ₗ[ℝ] G :=
    (φ.compl₁₂ Iu.subtype.toLinearMap Iv.subtype.toLinearMap).compl₁₂
      eE.symm.toLinearEquiv.toLinearMap eF.symm.toLinearEquiv.toLinearMap
  have hφ_dense : φ_dense.IsRieszBimorphism := by
    refine ⟨fun y hy x₁ x₂ ↦ ?_, fun x hx y₁ y₂ ↦ ?_⟩
    · change φ (eE.symm (x₁ ⊔ x₂)).1 (eF.symm y).1 =
        φ (eE.symm x₁).1 (eF.symm y).1 ⊔ φ (eE.symm x₂).1 (eF.symm y).1
      have hy' : 0 ≤ (eF.symm y : F) := by
        change (0 : Iv) ≤ eF.symm y
        simpa only [map_zero] using OrderHomClass.mono eF.symm hy
      have hsupE : (eE.symm (x₁ ⊔ x₂) : E) = (eE.symm x₁ : E) ⊔ (eE.symm x₂ : E) :=
        congrArg Subtype.val (map_sup eE.symm x₁ x₂)
      rw [hsupE, hφ.map_sup_left _ _ hy']
    · change φ (eE.symm x).1 (eF.symm (y₁ ⊔ y₂)).1 =
        φ (eE.symm x).1 (eF.symm y₁).1 ⊔ φ (eE.symm x).1 (eF.symm y₂).1
      have hx' : 0 ≤ (eE.symm x : E) := by
        change (0 : Iu) ≤ eE.symm x
        simpa only [map_zero] using OrderHomClass.mono eE.symm hx
      have hsupF : (eF.symm (y₁ ⊔ y₂) : F) = (eF.symm y₁ : F) ⊔ (eF.symm y₂ : F) :=
        congrArg Subtype.val (map_sup eF.symm y₁ y₂)
      rw [hsupF, hφ.map_sup_right hx' _ _]
  let Tdense :
      RieszHom ℝ
        (rieszTensorProdOf
          (natProdBilinSubspace (RieszSubspace.range Φu) (RieszSubspace.range Ψv)))
        G :=
    (existsUnique_rieszHom_rieszTensorProdOf_natProdBilin
      hEu_dense hFv_dense hEu_one hFv_one hφ_dense).choose
  have hTdense :
      ∀ (f : RieszSubspace.range Φu) (g : RieszSubspace.range Ψv),
        Tdense ⟨natProdBilinSubspace _ _ f g,
          apply_mem_rieszTensorProdOf (natProdBilinSubspace _ _) f g⟩ = φ_dense f g :=
    (existsUnique_rieszHom_rieszTensorProdOf_natProdBilin
      hEu_dense hFv_dense hEu_one hFv_one hφ_dense).choose_spec.1
  let Tgt := rieszTensorProdOf
    (natProdBilinSubspace (RieszSubspace.range Φu) (RieszSubspace.range Ψv))
  have hι_mem : ∀ w : resTensor u v, ι w ∈ Tgt := by
    have hle : resTensor u v ≤ (Tgt.comap ι).map (resTensor u v).subtype := by
      conv_lhs => rw [resTensor_def]
      rw [RieszSubspace.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      rw [SetLike.mem_coe, RieszSubspace.mem_map]
      refine ⟨⟨resBilin u v x y, apply_mem_rieszTensorProdOf (resBilin u v) x y⟩, ?_,
        RieszSubspace.subtype_apply _ _⟩
      rw [RieszSubspace.mem_comap]
      have hm := apply_mem_rieszTensorProdOf
        (natProdBilinSubspace (RieszSubspace.range Φu) (RieszSubspace.range Ψv)) (eE x) (eF y)
      rw [natProdBilinSubspace_apply, RieszSubspace.coe_rangeEquiv_apply,
        RieszSubspace.coe_rangeEquiv_apply] at hm
      exact (hι_pure x y).symm ▸ hm
    intro w
    have hmem : (w : FremlinTensor E F) ∈ (Tgt.comap ι).map (resTensor u v).subtype := hle w.2
    rw [RieszSubspace.mem_map] at hmem
    obtain ⟨w', hw', hww'⟩ := hmem
    rw [RieszSubspace.subtype_apply] at hww'
    exact (Subtype.ext hww'.symm) ▸ hw'
  let Tuv : RieszHom ℝ (resTensor u v) G :=
    { toFun := fun w ↦ Tdense ⟨ι w, hι_mem w⟩
      map_add' := fun w₁ w₂ ↦ by
        have hadd : (⟨ι (w₁ + w₂), hι_mem (w₁ + w₂)⟩ : Tgt) =
            ⟨ι w₁, hι_mem w₁⟩ + ⟨ι w₂, hι_mem w₂⟩ := Subtype.ext (map_add ι w₁ w₂)
        rw [hadd, map_add]
      map_smul' := fun r w ↦ by
        have hsmul : (⟨ι (r • w), hι_mem (r • w)⟩ : Tgt) =
            r • ⟨ι w, hι_mem w⟩ := Subtype.ext (map_smul ι r w)
        rw [hsmul, map_smul]; rfl
      map_sup' := fun w₁ w₂ ↦ by
        have hsup : (⟨ι (w₁ ⊔ w₂), hι_mem (w₁ ⊔ w₂)⟩ : Tgt) =
            ⟨ι w₁, hι_mem w₁⟩ ⊔ ⟨ι w₂, hι_mem w₂⟩ := Subtype.ext (map_sup ι w₁ w₂)
        rw [hsup, map_sup] }
  have hTuv_pure : ∀ (x : Iu) (y : Iv),
      Tuv ⟨fremlinTensorBilin E F x.1 y.1,
        apply_mem_rieszTensorProdOf (resBilin u v) x y⟩ = φ x.1 y.1 := fun x y ↦ by
    have heq : ι ⟨fremlinTensorBilin E F x.1 y.1,
        apply_mem_rieszTensorProdOf (resBilin u v) x y⟩ =
        natProdBilinSubspace (RieszSubspace.range Φu) (RieszSubspace.range Ψv) (eE x) (eF y) := by
      rw [hι_pure x y, natProdBilinSubspace_apply, RieszSubspace.coe_rangeEquiv_apply,
        RieszSubspace.coe_rangeEquiv_apply]
    have hsub : (⟨ι ⟨fremlinTensorBilin E F x.1 y.1,
        apply_mem_rieszTensorProdOf (resBilin u v) x y⟩, hι_mem _⟩ : Tgt) =
        ⟨natProdBilinSubspace _ _ (eE x) (eF y),
          apply_mem_rieszTensorProdOf (natProdBilinSubspace _ _) (eE x) (eF y)⟩ :=
      Subtype.ext heq
    change Tdense ⟨ι ⟨fremlinTensorBilin E F x.1 y.1, _⟩, _⟩ = φ x.1 y.1
    rw [hsub, hTdense (eE x) (eF y)]
    change φ (eE.symm (eE x)).1 (eF.symm (eF y)).1 = φ x.1 y.1
    rw [eE.symm_apply_apply, eF.symm_apply_apply]
  exact ⟨Tuv, hTuv_pure, fun T' hT' ↦
    (eqOn_rieszTensorProdOf_iff (resBilin u v) T' Tuv).mpr fun x y ↦
      (hT' x y).trans (hTuv_pure x y).symm⟩

private lemma localRieszHom_compat {G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G] [IsArchimedeanLatticeGroup G]
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism)
    {u₁ u₂ : E} {v₁ v₂ : F}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₁₂ : u₁ ≤ u₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₁₂ : v₁ ≤ v₂)
    {w : FremlinTensor E F} (hw : w ∈ resTensor u₁ v₁) :
    (existsUnique_localRieszHom hφ hu₁ hv₁).choose ⟨w, hw⟩ =
      (existsUnique_localRieszHom hφ hu₂ hv₂).choose
        ⟨w, resTensor_mono hu₁ hu₁₂ hv₁ hv₁₂ hw⟩ := by
  let f₁ : RieszHom ℝ (resTensor u₁ v₁) G := (existsUnique_localRieszHom hφ hu₁ hv₁).choose
  let f₂ : RieszHom ℝ (resTensor u₁ v₁) G :=
    (existsUnique_localRieszHom hφ hu₂ hv₂).choose.comp
      (RieszSubspace.inclusion (resTensor_mono hu₁ hu₁₂ hv₁ hv₁₂))
  have hagree : f₁ = f₂ := (eqOn_rieszTensorProdOf_iff (resBilin u₁ v₁) f₁ f₂).mpr fun x y ↦ by
    have h1 := (existsUnique_localRieszHom hφ hu₁ hv₁).choose_spec.1 x y
    have h2 := (existsUnique_localRieszHom hφ hu₂ hv₂).choose_spec.1
      ⟨x.1, principalOrderIdeal_mono hu₁ hu₁₂ x.2⟩
      ⟨y.1, principalOrderIdeal_mono hv₁ hv₁₂ y.2⟩
    exact h1.trans h2.symm
  exact DFunLike.congr_fun hagree ⟨w, hw⟩

/-- **Universal property of `FremlinTensor E F`**: for every Archimedean Riesz space `G` and
every Riesz bimorphism `φ : E →ₗ[ℝ] F →ₗ[ℝ] G`, there exists a unique Riesz homomorphism
`T : RieszHom ℝ (FremlinTensor E F) G` such that `T (fremlinTensorBilin E F x y) = φ x y` for
all `x : E` and `y : F`. -/
theorem existsUnique_rieszHom_fremlinTensor {G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G] [IsArchimedeanLatticeGroup G]
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism) :
    ∃! T : RieszHom ℝ (FremlinTensor E F) G,
      ∀ (x : E) (y : F), T (fremlinTensorBilin E F x y) = φ x y := by
  have hex : ∀ w : FremlinTensor E F,
      ∃ (u : E) (v : F), 0 ≤ u ∧ 0 ≤ v ∧ w ∈ resTensor u v := fun w ↦ by
    obtain ⟨u, v, hu, hv, hw_span⟩ :=
      (isRieszBimorphism_fremlinTensorBilin E F).exists_mem_span_principalOrderIdeal
        (mem_span_range_fremlinTensorBilin w)
    refine ⟨u, v, hu, hv, ?_⟩
    rw [resTensor_def]
    exact hw_span
  let Tfun : FremlinTensor E F → G := fun w ↦
    let h := hex w
    (existsUnique_localRieszHom hφ h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2.1).choose ⟨w, h.choose_spec.choose_spec.2.2⟩
  have hTfun_spec : ∀ (w : FremlinTensor E F) {u : E} {v : F} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (hw : w ∈ resTensor u v),
      Tfun w = (existsUnique_localRieszHom hφ hu hv).choose ⟨w, hw⟩ := by
    intro w u v hu hv hw
    let h := hex w
    let u₀ := h.choose
    let v₀ := h.choose_spec.choose
    let hu₀ := h.choose_spec.choose_spec.1
    let hv₀ := h.choose_spec.choose_spec.2.1
    let hw₀ := h.choose_spec.choose_spec.2.2
    let u' := u₀ ⊔ u
    let v' := v₀ ⊔ v
    have hu' : 0 ≤ u' := le_sup_of_le_left hu₀
    have hv' : 0 ≤ v' := le_sup_of_le_left hv₀
    exact (localRieszHom_compat hφ hu₀ hu' le_sup_left hv₀ hv' le_sup_left hw₀).trans
      (localRieszHom_compat hφ hu hu' le_sup_right hv hv' le_sup_right hw).symm
  let T : RieszHom ℝ (FremlinTensor E F) G :=
    { toFun := Tfun
      map_add' := fun w₁ w₂ ↦ by
        obtain ⟨u₁, v₁, hu₁, hv₁, hw₁⟩ := hex w₁
        obtain ⟨u₂, v₂, hu₂, hv₂, hw₂⟩ := hex w₂
        let u := u₁ ⊔ u₂
        let v := v₁ ⊔ v₂
        have hu : 0 ≤ u := le_sup_of_le_left hu₁
        have hv : 0 ≤ v := le_sup_of_le_left hv₁
        have hw₁' : w₁ ∈ resTensor u v := resTensor_mono hu₁ le_sup_left hv₁ le_sup_left hw₁
        have hw₂' : w₂ ∈ resTensor u v := resTensor_mono hu₂ le_sup_right hv₂ le_sup_right hw₂
        have hw12 : w₁ + w₂ ∈ resTensor u v := (resTensor u v).add_mem hw₁' hw₂'
        rw [hTfun_spec (w₁ + w₂) hu hv hw12, hTfun_spec w₁ hu hv hw₁', hTfun_spec w₂ hu hv hw₂']
        have hadd : (⟨w₁ + w₂, hw12⟩ : resTensor u v) = ⟨w₁, hw₁'⟩ + ⟨w₂, hw₂'⟩ := rfl
        rw [hadd, map_add]
      map_smul' := fun r w ↦ by
        obtain ⟨u, v, hu, hv, hw⟩ := hex w
        have hrw : r • w ∈ resTensor u v := (resTensor u v).smul_mem r hw
        rw [hTfun_spec (r • w) hu hv hrw, hTfun_spec w hu hv hw]
        have hsmul : (⟨r • w, hrw⟩ : resTensor u v) = r • ⟨w, hw⟩ := rfl
        rw [hsmul, map_smul]
        rfl
      map_sup' := fun w₁ w₂ ↦ by
        obtain ⟨u₁, v₁, hu₁, hv₁, hw₁⟩ := hex w₁
        obtain ⟨u₂, v₂, hu₂, hv₂, hw₂⟩ := hex w₂
        let u := u₁ ⊔ u₂
        let v := v₁ ⊔ v₂
        have hu : 0 ≤ u := le_sup_of_le_left hu₁
        have hv : 0 ≤ v := le_sup_of_le_left hv₁
        have hw₁' : w₁ ∈ resTensor u v := resTensor_mono hu₁ le_sup_left hv₁ le_sup_left hw₁
        have hw₂' : w₂ ∈ resTensor u v := resTensor_mono hu₂ le_sup_right hv₂ le_sup_right hw₂
        have hw12 : w₁ ⊔ w₂ ∈ resTensor u v := (resTensor u v).sup_mem hw₁' hw₂'
        rw [hTfun_spec (w₁ ⊔ w₂) hu hv hw12, hTfun_spec w₁ hu hv hw₁', hTfun_spec w₂ hu hv hw₂']
        have hsup : (⟨w₁ ⊔ w₂, hw12⟩ : resTensor u v) = ⟨w₁, hw₁'⟩ ⊔ ⟨w₂, hw₂'⟩ := rfl
        rw [hsup, map_sup] }
  have hT_pure : ∀ (x : E) (y : F), T (fremlinTensorBilin E F x y) = φ x y := by
    intro x y
    have hx_mem : x ∈ principalOrderIdeal |x| := by
      rw [principalOrderIdeal_abs]
      exact mem_principalOrderIdeal_self x
    have hy_mem : y ∈ principalOrderIdeal |y| := by
      rw [principalOrderIdeal_abs]
      exact mem_principalOrderIdeal_self y
    have hmem : fremlinTensorBilin E F x y ∈ resTensor |x| |y| :=
      apply_mem_rieszTensorProdOf (resBilin |x| |y|) ⟨x, hx_mem⟩ ⟨y, hy_mem⟩
    change Tfun (fremlinTensorBilin E F x y) = φ x y
    rw [hTfun_spec _ (abs_nonneg x) (abs_nonneg y) hmem]
    exact (existsUnique_localRieszHom hφ (abs_nonneg x) (abs_nonneg y)).choose_spec.1
      ⟨x, hx_mem⟩ ⟨y, hy_mem⟩
  refine ⟨T, hT_pure, fun T' hT' ↦ ?_⟩
  ext w
  have hw_top : w ∈ (⊤ : RieszSubspace (FremlinTensor E F)) := trivial
  rw [← span_range_fremlinTensorAlgebraicMap_eq_top] at hw_top
  have hagree : Set.EqOn T' T (Set.range (fremlinTensorAlgebraicMap E F)) := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x y => rw [fremlinTensorAlgebraicMap_tmul, hT' x y, hT_pure x y]
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  exact RieszSubspace.eqOn_span hagree hw_top

/-- **Uniform approximation in principal ideals**: for every element `a : FremlinTensor E F`,
there exist `u : E` and `v : F` with `0 ≤ u` and `0 ≤ v` such that for every `ε > 0`, there
exists `b ∈ LinearMap.range (fremlinTensorAlgebraicMap E F)` with
`|a - b| ≤ ε • fremlinTensorBilin E F u v`. -/
theorem exists_mem_range_algebraic_abs_le (a : FremlinTensor E F) :
    ∃ (u : E) (v : F), 0 ≤ u ∧ 0 ≤ v ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ b ∈ LinearMap.range (fremlinTensorAlgebraicMap E F),
          |a - b| ≤ ε • fremlinTensorBilin E F u v := by
  obtain ⟨u, v, hu, hv, ha_span⟩ :=
    (isRieszBimorphism_fremlinTensorBilin E F).exists_mem_span_principalOrderIdeal
      (mem_span_range_fremlinTensorBilin a)
  have ha_res : a ∈ resTensor u v := by
    rw [resTensor_def]
    exact ha_span
  refine ⟨u, v, hu, hv, fun ε hε ↦ ?_⟩
  obtain ⟨X, Y, _, _, _, _, _, _, Eu, Fv, Φu, Ψv, ι,
    hEu_dense, hFv_dense, _, _, hΦu_u, hΨv_v, hEu_range, hFv_range, _, _, hι_inj, hι_pure⟩ :=
    principalIdealEmbedding hu hv
  let haC : C(X × Y, ℝ) := ι ⟨a, ha_res⟩
  obtain ⟨h₀, hh₀M, hh₀_dist⟩ := Metric.mem_closure_iff.mp
    (dense_span_natProdBilin_range hEu_dense hFv_dense haC) ε hε
  rw [dist_eq_norm] at hh₀_dist
  have hlift : ∀ h ∈ Submodule.span ℝ (Set.range fun p : Eu × Fv ↦ natProdBilin X Y p.1 p.2),
      ∃ (b₀ : resTensor u v),
        (b₀ : FremlinTensor E F) ∈ LinearMap.range (fremlinTensorAlgebraicMap E F) ∧
        ι b₀ = h := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨⟨f, hf⟩, ⟨g, hg⟩⟩, rfl⟩ := hz
      obtain ⟨x, hx⟩ := RieszSubspace.mem_range.mp (hEu_range ▸ hf)
      obtain ⟨y, hy⟩ := RieszSubspace.mem_range.mp (hFv_range ▸ hg)
      refine ⟨⟨fremlinTensorBilin E F x.1 y.1, apply_mem_rieszTensorProdOf (resBilin u v) x y⟩,
        ⟨x.1 ⊗ₜ[ℝ] y.1, fremlinTensorAlgebraicMap_tmul E F x.1 y.1⟩, ?_⟩
      rw [hι_pure x y]
      congr 2
    | zero => exact ⟨0, ⟨0, map_zero _⟩, map_zero ι⟩
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      obtain ⟨b₁, ⟨t₁, ht₁⟩, hι₁⟩ := ih₁
      obtain ⟨b₂, ⟨t₂, ht₂⟩, hι₂⟩ := ih₂
      refine ⟨b₁ + b₂, ⟨t₁ + t₂, ?_⟩, ?_⟩
      · rw [map_add, ht₁, ht₂]
        rfl
      · rw [map_add, hι₁, hι₂]
    | smul r z _ ih =>
      obtain ⟨b₁, ⟨t₁, ht₁⟩, hι₁⟩ := ih
      refine ⟨r • b₁, ⟨r • t₁, ?_⟩, ?_⟩
      · rw [map_smul, ht₁]
        rfl
      · rw [map_smul, hι₁]
  obtain ⟨b₀, hb₀_alg, hιb₀⟩ := hlift h₀ hh₀M
  refine ⟨(b₀ : FremlinTensor E F), hb₀_alg, ?_⟩
  let u_res : resTensor u v :=
    ⟨fremlinTensorBilin E F u v,
      apply_mem_rieszTensorProdOf (resBilin u v)
        ⟨u, mem_principalOrderIdeal_self u⟩ ⟨v, mem_principalOrderIdeal_self v⟩⟩
  have hι_u : ι u_res = 1 := by
    rw [hι_pure ⟨u, mem_principalOrderIdeal_self u⟩ ⟨v, mem_principalOrderIdeal_self v⟩,
      hΦu_u, hΨv_v, natProdBilin_one_one]
  have hle_C : ι |⟨a, ha_res⟩ - b₀| ≤ ι (ε • u_res) := by
    rw [ι.map_abs, map_sub, hιb₀, map_smul, hι_u]
    intro p
    change |haC p - h₀ p| ≤ ε * 1
    rw [mul_one]
    have hpt : |haC p - h₀ p| ≤ ‖haC - h₀‖ := by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        (haC - h₀).norm_coe_le_norm p
    exact hpt.trans hh₀_dist.le
  have hsup_eq : ι (|⟨a, ha_res⟩ - b₀| ⊔ (ε • u_res)) = ι (ε • u_res) := by
    rw [map_sup, sup_eq_right.mpr hle_C]
  have hle_res : |⟨a, ha_res⟩ - b₀| ≤ ε • u_res :=
    sup_eq_right.mp (hι_inj hsup_eq)
  exact Subtype.coe_le_coe.mpr hle_res

/-- **Supremum approximation by positive pure tensors**: for every nonzero positive element
`c : FremlinTensor E F` (`0 ≤ c` and `c ≠ 0`), `c` is the least upper bound (`IsLUB`) of the
set `{w : FremlinTensor E F | ∃ (a : E) (b : F), 0 ≤ a ∧ 0 ≤ b ∧ w = fremlinTensorBilin E F a b
∧ w ≤ c}`. -/
theorem isLUB_pure_nonneg_le {c : FremlinTensor E F} (hc0 : 0 ≤ c) (hcne : c ≠ 0) :
    IsLUB {w : FremlinTensor E F |
      ∃ (a : E) (b : F), 0 ≤ a ∧ 0 ≤ b ∧ w = fremlinTensorBilin E F a b ∧ w ≤ c} c := by
  have hc_pos : 0 < c := lt_of_le_of_ne hc0 hcne.symm
  let S : Set (FremlinTensor E F) :=
    {w : FremlinTensor E F |
      ∃ (a : E) (b : F), 0 ≤ a ∧ 0 ≤ b ∧ w = fremlinTensorBilin E F a b ∧ w ≤ c}
  refine ⟨fun w hw ↦ by rcases hw with ⟨_, _, _, _, _, hwc⟩; exact hwc, fun d hd ↦ ?_⟩
  obtain ⟨uc, vc, huc, hvc, hc_span⟩ :=
    (isRieszBimorphism_fremlinTensorBilin E F).exists_mem_span_principalOrderIdeal
      (mem_span_range_fremlinTensorBilin c)
  obtain ⟨ud, vd, hud, hvd, hd_span⟩ :=
    (isRieszBimorphism_fremlinTensorBilin E F).exists_mem_span_principalOrderIdeal
      (mem_span_range_fremlinTensorBilin d)
  let u := uc ⊔ ud
  let v := vc ⊔ vd
  have hu : 0 ≤ u := le_sup_of_le_left huc
  have hv : 0 ≤ v := le_sup_of_le_left hvc
  have hc_res : c ∈ resTensor u v := by
    rw [resTensor_def]
    refine RieszSubspace.span_mono ?_ hc_span
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(⟨x.1, principalOrderIdeal_mono huc le_sup_left x.2⟩,
      ⟨y.1, principalOrderIdeal_mono hvc le_sup_left y.2⟩), rfl⟩
  have hd_res : d ∈ resTensor u v := by
    rw [resTensor_def]
    refine RieszSubspace.span_mono ?_ hd_span
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(⟨x.1, principalOrderIdeal_mono hud le_sup_right x.2⟩,
      ⟨y.1, principalOrderIdeal_mono hvd le_sup_right y.2⟩), rfl⟩
  obtain ⟨X, Y, _, _, _, _, _, _, Eu, Fv, Φu, Ψv, ι,
    hEu_dense, hFv_dense, hEu_one, hFv_one, _, _, hEu_range, hFv_range, _, _, hι_inj, hι_pure⟩ :=
    principalIdealEmbedding hu hv
  let cC : C(X × Y, ℝ) := ι ⟨c, hc_res⟩
  let dC : C(X × Y, ℝ) := ι ⟨d, hd_res⟩
  have hle_pt : ∀ p : X × Y, cC p ≤ dC p := by
    rintro ⟨x, y⟩
    have hd0 : 0 ≤ dC (x, y) := by
      have h0S : (0 : FremlinTensor E F) ∈ S :=
        ⟨0, 0, le_rfl, le_rfl, (map_zero (fremlinTensorBilin E F 0)).symm, hc_pos.le⟩
      have h0d : (0 : FremlinTensor E F) ≤ d := hd h0S
      have hι0d : ι 0 ≤ ι ⟨d, hd_res⟩ :=
        ι.isRieszHom_toLinearMap.monotone (Subtype.coe_le_coe.mpr h0d)
      rw [map_zero] at hι0d
      exact hι0d (x, y)
    by_cases hcxy : cC (x, y) ≤ 0
    · exact hcxy.trans hd0
    · push Not at hcxy
      have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 1)) * cC (x, y) ≤ dC (x, y) := by
        intro n
        let r : ℝ := (1 - 1 / ((n : ℝ) + 1)) * cC (x, y)
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hr_lt : r < cC (x, y) := by
          have h1 : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_pos
          dsimp [r]
          nlinarith
        have hopen : IsOpen {p : X × Y | r < cC p} :=
          isOpen_lt continuous_const cC.continuous
        obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hopen x y hr_lt
        obtain ⟨f, hfEu, hf0, hf1, hfx, hfU⟩ :=
          exists_mem_rieszSubspace_urysohn hEu_dense hEu_one hU hxU
        obtain ⟨g, hgFv, hg0, hg1, hgy, hgV⟩ :=
          exists_mem_rieszSubspace_urysohn hFv_dense hFv_one hV hyV
        obtain ⟨a₀, ha₀⟩ := RieszSubspace.mem_range.mp (hEu_range ▸ hfEu)
        obtain ⟨b₀, hb₀⟩ := RieszSubspace.mem_range.mp (hFv_range ▸ hgFv)
        have ha₀_nonneg : 0 ≤ (a₀ : E) := by
          change (0 : principalOrderIdeal u) ≤ a₀
          have hle_Φ : Φu 0 ≤ Φu a₀ := by
            rw [map_zero, ha₀]
            exact hf0
          have hsup_Φ : Φu (0 ⊔ a₀) = Φu a₀ := by
            rw [map_sup, sup_eq_right.mpr hle_Φ]
          exact sup_eq_right.mp (‹Function.Injective Φu› hsup_Φ)
        have hb₀_nonneg : 0 ≤ (b₀ : F) := by
          change (0 : principalOrderIdeal v) ≤ b₀
          have hle_Ψ : Ψv 0 ≤ Ψv b₀ := by
            rw [map_zero, hb₀]
            exact hg0
          have hsup_Ψ : Ψv (0 ⊔ b₀) = Ψv b₀ := by
            rw [map_sup, sup_eq_right.mpr hle_Ψ]
          exact sup_eq_right.mp (‹Function.Injective Ψv› hsup_Ψ)
        have hr_nonneg : 0 ≤ r := by
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one hn_pos]
            linarith
          dsimp [r]
          nlinarith
        let w_res : resTensor u v :=
          ⟨fremlinTensorBilin E F a₀.1 (r • b₀).1,
            apply_mem_rieszTensorProdOf (resBilin u v) a₀ (r • b₀)⟩
        have hw_le_c_C : ι w_res ≤ cC := by
          intro p
          change ι w_res p ≤ cC p
          rw [hι_pure a₀ (r • b₀), map_smul, ha₀, hb₀,
            natProdBilin_apply, ContinuousMap.smul_apply, smul_eq_mul]
          by_cases hpUV : p ∈ U ×ˢ V
          · have hfp : f p.1 ≤ 1 := hf1 p.1
            have hgp : g p.2 ≤ 1 := hg1 p.2
            have hgp0 : 0 ≤ g p.2 := hg0 p.2
            have hcp : r ≤ cC p := le_of_lt (hUV hpUV)
            have h1 : r * g p.2 ≤ r * 1 := mul_le_mul_of_nonneg_left hgp hr_nonneg
            have h2 : f p.1 * (r * g p.2) ≤ 1 * r :=
              mul_le_mul hfp (h1.trans_eq (mul_one r)) (mul_nonneg hr_nonneg hgp0) zero_le_one
            exact h2.trans ((one_mul r).le.trans hcp)
          · rw [Set.mem_prod, not_and_or] at hpUV
            have hcp0 : 0 ≤ cC p := by
              have h0c : ι 0 ≤ ι ⟨c, hc_res⟩ :=
                ι.isRieszHom_toLinearMap.monotone (Subtype.coe_le_coe.mpr hc_pos.le)
              rw [map_zero] at h0c
              exact h0c p
            rcases hpUV with hp1 | hp2
            · rw [hfU p.1 hp1]
              linarith
            · rw [hgV p.2 hp2]
              linarith
        have hw_le_c : (w_res : FremlinTensor E F) ≤ c := by
          have hsup_ι : ι (w_res ⊔ ⟨c, hc_res⟩) = ι ⟨c, hc_res⟩ := by
            rw [map_sup, sup_eq_right.mpr hw_le_c_C]
          have hle_sub : w_res ≤ ⟨c, hc_res⟩ := sup_eq_right.mp (hι_inj hsup_ι)
          exact Subtype.coe_le_coe.mpr hle_sub
        have hw_in_S : (w_res : FremlinTensor E F) ∈ S :=
          ⟨a₀.1, (r • b₀).1, ha₀_nonneg, smul_nonneg hr_nonneg hb₀_nonneg, rfl, hw_le_c⟩
        have hw_le_d : (w_res : FremlinTensor E F) ≤ d := hd hw_in_S
        have hι_wd : ι w_res ≤ dC :=
          ι.isRieszHom_toLinearMap.monotone (Subtype.coe_le_coe.mpr hw_le_d)
        have hpt_wd : ι w_res (x, y) ≤ dC (x, y) := hι_wd (x, y)
        rw [hι_pure a₀ (r • b₀), map_smul, ha₀, hb₀,
          natProdBilin_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt_wd
        rw [hfx, hgy, one_mul, mul_one] at hpt_wd
        exact hpt_wd
      refine le_of_tendsto' (x := Filter.atTop)
        (f := fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * cC (x, y)) ?_ hseq
      have htend_inv :
          Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have htend_sub :
          Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub htend_inv
      simpa only [one_mul] using htend_sub.mul_const (cC (x, y))
  have hsup_cC : ι ((⟨c, hc_res⟩ : resTensor u v) ⊔ ⟨d, hd_res⟩) = ι ⟨d, hd_res⟩ := by
    rw [map_sup, sup_eq_right.mpr hle_pt]
  have hle_sub : (⟨c, hc_res⟩ : resTensor u v) ≤ ⟨d, hd_res⟩ :=
    sup_eq_right.mp (hι_inj hsup_cC)
  exact Subtype.coe_le_coe.mpr hle_sub

/-- **Order-ideal density of positive pure tensors**: every strictly positive `w` in
`FremlinTensor E F` dominates a strictly positive pure tensor `fremlinTensorBilin E F x y` with
`0 ≤ x` and `0 ≤ y`. -/
theorem exists_pure_pos_le_of_pos_fremlinTensor {w : FremlinTensor E F} (hw : 0 < w) :
    ∃ (x : E) (y : F), 0 ≤ x ∧ 0 ≤ y ∧
      0 < fremlinTensorBilin E F x y ∧ fremlinTensorBilin E F x y ≤ w := by
  have hnot_ub : ¬ ((0 : FremlinTensor E F) ∈ upperBounds
      {z : FremlinTensor E F | ∃ (a : E) (b : F), 0 ≤ a ∧ 0 ≤ b ∧
        z = fremlinTensorBilin E F a b ∧ z ≤ w}) :=
    fun h0 ↦ hw.not_ge ((isLUB_pure_nonneg_le hw.le hw.ne').2 h0)
  simp only [upperBounds, Set.mem_ofPred_eq, not_forall] at hnot_ub
  obtain ⟨_, ⟨x, y, hx, hy, rfl, hzw⟩, hznle⟩ := hnot_ub
  have hz0 : 0 ≤ fremlinTensorBilin E F x y :=
    (isRieszBimorphism_fremlinTensorBilin E F).nonneg_of_nonneg hx hy
  have hzne : fremlinTensorBilin E F x y ≠ 0 := mt le_of_eq hznle
  exact ⟨x, y, hx, hy, lt_of_le_of_ne hz0 hzne.symm, hzw⟩

/-- **Cofinal domination by pure tensors**: every element `h : FremlinTensor E F` satisfies
`|h| ≤ fremlinTensorBilin E F x y` for some `0 ≤ x : E` and `0 ≤ y : F`. -/
theorem exists_abs_le_pure_fremlinTensor (h : FremlinTensor E F) :
    ∃ (x : E) (y : F), 0 ≤ x ∧ 0 ≤ y ∧ |h| ≤ fremlinTensorBilin E F x y :=
  (isRieszBimorphism_fremlinTensorBilin E F).exists_abs_le_of_mem_span
    (mem_span_range_fremlinTensorBilin h)

end MainTensorTheorems

section ScalarEquiv

private def scalarMulBilin (E : Type u)
    [AddCommGroup E] [Module ℝ E] :
    E →ₗ[ℝ] ℝ →ₗ[ℝ] E :=
  (LinearMap.lsmul ℝ E).flip

private lemma isRieszBimorphism_scalarMulBilin (E : Type u)
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] :
    (scalarMulBilin E).IsRieszBimorphism := by
  refine ⟨fun r hr x₁ x₂ ↦ smul_sup_of_nonneg hr x₁ x₂, fun x hx r₁ r₂ ↦ ?_⟩
  change (r₁ ⊔ r₂) • x = r₁ • x ⊔ r₂ • x
  rcases le_total r₁ r₂ with h | h
  · have hle : r₁ • x ≤ r₂ • x := by
      have hsub : 0 ≤ (r₂ - r₁) • x := smul_nonneg (sub_nonneg.mpr h) hx
      rwa [sub_smul, sub_nonneg] at hsub
    rw [sup_of_le_right h, sup_of_le_right hle]
  · have hle : r₂ • x ≤ r₁ • x := by
      have hsub : 0 ≤ (r₁ - r₂) • x := smul_nonneg (sub_nonneg.mpr h) hx
      rwa [sub_smul, sub_nonneg] at hsub
    rw [sup_of_le_left h, sup_of_le_left hle]

private lemma isBiInjective_scalarMulBilin (E : Type u)
    [AddCommGroup E] [Module ℝ E] :
    (scalarMulBilin E).IsBiInjective := by
  intro x r h
  change r • x = 0 at h
  exact (smul_eq_zero.mp h).symm

private noncomputable def rieszTensorProdOfScalarEquiv (E : Type u)
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] :
    RieszEquiv ℝ (rieszTensorProdOf (scalarMulBilin E)) E :=
  have htop : rieszTensorProdOf (scalarMulBilin E) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : scalarMulBilin E x (1 : ℝ) = x := one_smul ℝ x
    exact hx ▸ apply_mem_rieszTensorProdOf (scalarMulBilin E) x (1 : ℝ)
  { toFun := fun w ↦ w.1
    invFun := fun x ↦ ⟨x, htop ▸ trivial⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    map_sup' := fun _ _ ↦ rfl }

/-- Canonical Riesz isomorphism `FremlinTensor E ℝ ≃ E` for any Archimedean real vector
lattice `E`, sending `fremlinTensorBilin E ℝ x r` to `r • x`. -/
noncomputable def fremlinTensorRealEquiv (E : Type u)
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] :
    RieszEquiv ℝ (FremlinTensor E ℝ) E :=
  let huniq := existsUnique_rieszEquiv_rieszTensorProdOf
    (isRieszBimorphism_ogasawaraProdBilin E ℝ) (isBiInjective_ogasawaraProdBilin E ℝ)
    (isRieszBimorphism_scalarMulBilin E) (isBiInjective_scalarMulBilin E)
  (fremlinTensorEquivOgasawara E ℝ).trans
    (huniq.choose.trans (rieszTensorProdOfScalarEquiv E))

/-- `fremlinTensorRealEquiv E` sends every pure tensor `fremlinTensorBilin E ℝ x r` to
`r • x`. -/
@[simp, grind =]
theorem fremlinTensorRealEquiv_bilin {E : Type u}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    (x : E) (r : ℝ) :
    fremlinTensorRealEquiv E (fremlinTensorBilin E ℝ x r) = r • x := by
  let huniq := existsUnique_rieszEquiv_rieszTensorProdOf
    (isRieszBimorphism_ogasawaraProdBilin E ℝ) (isBiInjective_ogasawaraProdBilin E ℝ)
    (isRieszBimorphism_scalarMulBilin E) (isBiInjective_scalarMulBilin E)
  exact congrArg Subtype.val (huniq.choose_spec.1 x r)

/-- The inverse of `fremlinTensorRealEquiv E` sends `x : E` to `fremlinTensorBilin E ℝ x 1`. -/
theorem fremlinTensorRealEquiv_symm_apply {E : Type u}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    (x : E) :
    (fremlinTensorRealEquiv E).symm x = fremlinTensorBilin E ℝ x 1 := by
  apply EquivLike.injective (fremlinTensorRealEquiv E)
  rw [RieszEquiv.apply_symm_apply, fremlinTensorRealEquiv_bilin, one_smul]

end ScalarEquiv

/-! ### Section 5: Joint Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- **Nontriviality and joint intended-domain witness**: `FremlinTensor (ℝ × ℝ) (ℝ × ℝ)` is
nontrivial, and `fremlinTensorBilin (ℝ × ℝ) (ℝ × ℝ) (1, 0) (0, 1) ≠ 0`. -/
theorem nontrivial_fremlinTensor_realProd :
    Nontrivial (FremlinTensor (ℝ × ℝ) (ℝ × ℝ)) ∧
      fremlinTensorBilin (ℝ × ℝ) (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
  have hne :
      fremlinTensorBilin (ℝ × ℝ) (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
    intro h
    rcases isBiInjective_fremlinTensorBilin (ℝ × ℝ) (ℝ × ℝ)
      ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) h with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)
  exact ⟨⟨fremlinTensorBilin (ℝ × ℝ) (ℝ × ℝ) (1, 0) (0, 1), 0, hne⟩, hne⟩

end Witnesses

end VectorLattice
