module

public import PaperLib.LowDimTopology.Plumbing.DisjointUnion.CubeProduct
public import TauCeti.LowDimTopology.Plumbing.E8

import PaperLib.LowDimTopology.Plumbing.DiscriminantGroup.SpinCOrbits
import TauCeti.LowDimTopology.Plumbing.DiagonalDominance
import TauCeti.LowDimTopology.Plumbing.Weight.MinusTwo

/-!
# External Chain Product, Leibniz Rule, and Homology Cross Product

This module constructs the `𝔽₂[U]`-bilinear external chain and homology cross products for the
disjoint union `P₁.disjointUnion P₂` of finite plumbing graphs and records concrete examples:

1. **External chain product (`PlumbingChain.externalProduct`)**: `𝔽₂[U]`-bilinear map on plumbing
   chains sending basis cubes `(a₁ • C₁, a₂ • C₂)` to `(a₁ * a₂) • (C₁.prod C₂)`, respecting both
   cubical degree and homogeneous pieces of the relative Maslov grading.
2. **External Leibniz rule, homology cross product, and augmentation multiplicativity**: the
   unsigned Leibniz rule `latticeDifferential_externalProduct`, induced `𝔽₂[U]`-bilinear homology
   cross product `latticeHomologyExternalProduct`, multiplicativity of `latticeAugmentation`, and
   free `𝔽₂[U]`-tower generation by minimal-weight zero-cube cross products on negative-definite
   plumbings.
3. **Concrete examples on $A_2 \sqcup E_8$ and `Fin 2 ⊕ Fin 2`**: negative-definiteness,
   determinant `3`, vanishing canonical minimal weight for `a2Plumbing.disjointUnion e8Plumbing`,
   and negative-definite versus non-negative-definite disjoint-union examples on `Fin 2 ⊕ Fin 2`.

## Main declarations

- `TauCeti.PlumbingChain.externalProduct`, `TauCeti.PlumbingChain.externalProduct_mem_degreePart`:
  `𝔽₂[U]`-bilinear external chain product and cubical-degree additivity.
- `TauCeti.PlumbingGraph.latticeDifferential_externalProduct`,
  `TauCeti.PlumbingGraph.externalProduct_mem_latticeChainMaslovGrading_piece`,
  `TauCeti.PlumbingGraph.latticeHomologyClass`,
  `TauCeti.PlumbingGraph.latticeHomologyExternalProduct`,
  `TauCeti.PlumbingGraph.latticeHomologyExternalProduct_class`,
  `TauCeti.PlumbingGraph.latticeAugmentation_externalProduct`,
  `TauCeti.PlumbingGraph.injective_smul_latticeHomologyExternalProduct_zeroCube`,
  `TauCeti.PlumbingGraph.exists_minimal_zeroCube_injective_externalProduct`,
  `TauCeti.PlumbingGraph.exists_injective_externalProduct_cycle`:
  unsigned Leibniz rule, Maslov homogeneity, homology cross product, augmentation multiplicativity,
  and injective `𝔽₂[U]`-tower generation on negative-definite plumbings.
- `TauCeti.a2Plumbing_disjointUnion_e8Plumbing_isNegativeDefinite`,
  `TauCeti.det_a2Plumbing_disjointUnion_e8Plumbing_intersectionMatrix`,
  `TauCeti.sInfCharacteristicWeight_a2Plumbing_disjointUnion_e8Plumbing_canonical`,
  `TauCeti.exists_isNegativeDefinite_and_not_disjointUnion_fin_two`:
  concrete ten-vertex $A_2 \sqcup E_8$ and `Fin 2 ⊕ Fin 2` examples.
-/

open CategoryTheory

public section

namespace TauCeti

namespace PlumbingChain

/-- The **external chain product** `c₁ ⊠ c₂` of plumbing chains over `𝔽₂[U]`, sending basis cubes
`(a₁ • C₁, a₂ • C₂)` to `(a₁ * a₂) • (C₁.prod C₂)`. -/
noncomputable def externalProduct {V₁ V₂ : Type*} :
    PlumbingChain V₁ →ₗ[PlumbingCoefficient]
      PlumbingChain V₂ →ₗ[PlumbingCoefficient]
        PlumbingChain (V₁ ⊕ V₂) :=
  Finsupp.lsum PlumbingCoefficient fun C₁ ↦
    LinearMap.smulRight
      (LinearMap.id : PlumbingCoefficient →ₗ[PlumbingCoefficient] PlumbingCoefficient)
      (Finsupp.lmapDomain PlumbingCoefficient PlumbingCoefficient (C₁.prod ·))

/-- Evaluation of `externalProduct` on single-cube basis elements. -/
@[simp]
theorem externalProduct_single_single {V₁ V₂ : Type*}
    (C₁ : PlumbingCube V₁) (a₁ : PlumbingCoefficient)
    (C₂ : PlumbingCube V₂) (a₂ : PlumbingCoefficient) :
    externalProduct (Finsupp.single C₁ a₁) (Finsupp.single C₂ a₂) =
      Finsupp.single (C₁.prod C₂) (a₁ * a₂) := by
  classical
  simp [externalProduct, Finsupp.lsum_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]

/-- `externalProduct` maps cubical degrees `(q₁, q₂)` into cubical degree `q₁ + q₂`. -/
theorem externalProduct_mem_degreePart {V₁ V₂ : Type*} {q₁ q₂ : ℕ}
    {c₁ : PlumbingChain V₁} {c₂ : PlumbingChain V₂}
    (hc₁ : c₁ ∈ degreePart V₁ q₁) (hc₂ : c₂ ∈ degreePart V₂ q₂) :
    externalProduct c₁ c₂ ∈ degreePart (V₁ ⊕ V₂) (q₁ + q₂) := by
  classical
  rw [← c₁.sum_single, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun C₁ hC₁ ↦ ?_
  rw [← c₂.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun C₂ hC₂ ↦ ?_
  rw [externalProduct_single_single]
  exact single_mem_degreePart (V₁ ⊕ V₂) (C₁.prod C₂) (c₁ C₁ * c₂ C₂) <| by
    rw [PlumbingCube.dimension_prod, (mem_degreePart V₁ q₁ c₁).mp hc₁ C₁ hC₁,
      (mem_degreePart V₂ q₂ c₂).mp hc₂ C₂ hC₂]

end PlumbingChain

/-! ### Part 1: External Leibniz Rule, Homology Cross Product, and Augmentation Multiplicativity -/

namespace PlumbingGraph

section ExternalLeibniz

private lemma sum_attach_prod_directions {V₁ V₂ M : Type*} [AddCommMonoid M]
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂)
    (g : {z // z ∈ (C₁.prod C₂).directions} → M) :
    (C₁.prod C₂).directions.attach.sum g =
      C₁.directions.attach.sum
          (fun u ↦ g ⟨Sum.inl u.1, PlumbingCube.mem_prod_directions_inl C₂ u.2⟩) +
        C₂.directions.attach.sum
          (fun v ↦ g ⟨Sum.inr v.1, PlumbingCube.mem_prod_directions_inr C₁ v.2⟩) := by
  classical
  rw [Finset.attach_eq_univ, Finset.attach_eq_univ, Finset.attach_eq_univ]
  let equiv : {u // u ∈ C₁.directions} ⊕ {v // v ∈ C₂.directions} ≃
      {z // z ∈ (C₁.prod C₂).directions} :=
    { toFun := Sum.elim
        (fun u ↦ ⟨Sum.inl u.1, PlumbingCube.mem_prod_directions_inl C₂ u.2⟩)
        (fun v ↦ ⟨Sum.inr v.1, PlumbingCube.mem_prod_directions_inr C₁ v.2⟩)
      invFun := fun z ↦ match z with
        | ⟨Sum.inl u, hu⟩ =>
          have hu' : Sum.inl u ∈ C₁.directions.disjSum C₂.directions := by simpa using hu
          Sum.inl ⟨u, Finset.inl_mem_disjSum.mp hu'⟩
        | ⟨Sum.inr v, hv⟩ =>
          have hv' : Sum.inr v ∈ C₁.directions.disjSum C₂.directions := by simpa using hv
          Sum.inr ⟨v, Finset.inr_mem_disjSum.mp hv'⟩
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun z ↦ by rcases z with ⟨u | v, _⟩ <;> rfl }
  rw [← equiv.sum_comp g, Fintype.sum_sum_type]
  rfl

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]

/-- Leibniz formula for `latticeDifferentialOnGenerator` on a product cube `C₁.prod C₂`. -/
theorem latticeDifferentialOnGenerator_prod
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (C₁ : PlumbingCube V₁) (C₂ : PlumbingCube V₂) :
    (P₁.disjointUnion P₂).latticeDifferentialOnGenerator
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (C₁.prod C₂) =
      PlumbingChain.externalProduct (P₁.latticeDifferentialOnGenerator k₁ C₁)
          (Finsupp.single C₂ 1) +
        PlumbingChain.externalProduct (Finsupp.single C₁ 1)
          (P₂.latticeDifferentialOnGenerator k₂ C₂) := by
  classical
  rw [latticeDifferentialOnGenerator_def, latticeDifferentialOnGenerator_def,
    latticeDifferentialOnGenerator_def, sum_attach_prod_directions,
    map_sum, LinearMap.sum_apply, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
  · exact Finset.sum_congr rfl fun v _ ↦ by simp [v.2]

/-- **Unsigned Leibniz rule** for the weighted lattice differential over `𝔽₂[U]` across
`PlumbingChain.externalProduct`:
`∂(c₁ ⊠ c₂) = (∂ c₁) ⊠ c₂ + c₁ ⊠ (∂ c₂)`. -/
theorem latticeDifferential_externalProduct
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (c₁ : PlumbingChain V₁) (c₂ : PlumbingChain V₂) :
    (P₁.disjointUnion P₂).latticeDifferential (P₁.sumElimCharacteristic P₂ k₁ k₂)
        (PlumbingChain.externalProduct c₁ c₂) =
      PlumbingChain.externalProduct (P₁.latticeDifferential k₁ c₁) c₂ +
        PlumbingChain.externalProduct c₁ (P₂.latticeDifferential k₂ c₂) := by
  classical
  let k₁₂ := P₁.sumElimCharacteristic P₂ k₁ k₂
  let mapL : PlumbingChain V₁ →ₗ[PlumbingCoefficient]
      PlumbingChain V₂ →ₗ[PlumbingCoefficient] PlumbingChain (V₁ ⊕ V₂) :=
    { toFun := fun d₁ ↦ ((P₁.disjointUnion P₂).latticeDifferential k₁₂).comp
        (PlumbingChain.externalProduct d₁)
      map_add' := fun x y ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun a x ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  let mapR : PlumbingChain V₁ →ₗ[PlumbingCoefficient]
      PlumbingChain V₂ →ₗ[PlumbingCoefficient] PlumbingChain (V₁ ⊕ V₂) :=
    { toFun := fun d₁ ↦ PlumbingChain.externalProduct (P₁.latticeDifferential k₁ d₁) +
        (PlumbingChain.externalProduct d₁).comp (P₂.latticeDifferential k₂)
      map_add' := fun x y ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun a x ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_add] }
  have heq : mapL = mapR := by
    refine Finsupp.lhom_ext' fun C₁ ↦ LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun C₂ ↦ LinearMap.ext_ring ?_
    simp only [mapL, mapR, k₁₂, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.add_apply, PlumbingChain.externalProduct_single_single, mul_one,
      latticeDifferential_single, one_smul]
    exact latticeDifferentialOnGenerator_prod P₁ P₂ k₁ k₂ C₁ C₂
  exact LinearMap.congr_fun (LinearMap.congr_fun heq c₁) c₂

/-- External product of two lattice cycles is a lattice cycle. -/
theorem latticeDifferential_externalProduct_eq_zero
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    {c₁ : PlumbingChain V₁} {c₂ : PlumbingChain V₂}
    (hc₁ : P₁.latticeDifferential k₁ c₁ = 0) (hc₂ : P₂.latticeDifferential k₂ c₂ = 0) :
    (P₁.disjointUnion P₂).latticeDifferential (P₁.sumElimCharacteristic P₂ k₁ k₂)
        (PlumbingChain.externalProduct c₁ c₂) = 0 := by
  rw [latticeDifferential_externalProduct, hc₁, hc₂, map_zero, LinearMap.zero_apply, map_zero,
    add_zero]

/-- `PlumbingChain.externalProduct` respects homogeneous pieces of the relative Maslov grading. -/
theorem externalProduct_mem_latticeChainMaslovGrading_piece
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    {p₁ p₂ : ℤ} {c₁ : PlumbingChain V₁} {c₂ : PlumbingChain V₂}
    (hc₁ : c₁ ∈ (P₁.latticeChainMaslovGrading k₁).piece p₁)
    (hc₂ : c₂ ∈ (P₂.latticeChainMaslovGrading k₂).piece p₂) :
    PlumbingChain.externalProduct c₁ c₂ ∈
      ((P₁.disjointUnion P₂).latticeChainMaslovGrading
        (P₁.sumElimCharacteristic P₂ k₁ k₂)).piece (p₁ + p₂) := by
  classical
  rw [mem_latticeChainMaslovGrading_piece_iff] at hc₁ hc₂
  nth_rw 1 [← c₁.sum_single]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun C₁ _ ↦ ?_
  nth_rw 1 [← Polynomial.sum_monomial_eq (c₁ C₁)]
  rw [Polynomial.sum, Finsupp.single_finsetSum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j₁ hj₁ ↦ ?_
  nth_rw 1 [← c₂.sum_single]
  rw [Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun C₂ _ ↦ ?_
  nth_rw 1 [← Polynomial.sum_monomial_eq (c₂ C₂)]
  rw [Polynomial.sum, Finsupp.single_finsetSum, map_sum]
  refine Submodule.sum_mem _ fun j₂ hj₂ ↦ ?_
  rw [PlumbingChain.externalProduct_single_single, Polynomial.monomial_mul_monomial,
    ← hc₁ C₁ j₁ (Polynomial.mem_support_iff.mp hj₁),
    ← hc₂ C₂ j₂ (Polynomial.mem_support_iff.mp hj₂),
    ← PlumbingCube.maslovDegree_prod]
  exact (P₁.disjointUnion P₂).single_monomial_mem_latticeChainMaslovGrading_piece _ _ _ _

private noncomputable def shortComplexQuotientEquivAux {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors)
    (S : ShortComplex (ModuleCat PlumbingCoefficient))
    (hX₁ : S.X₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain V))
    (hX₂ : S.X₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain V))
    (hX₃ : S.X₃ = ModuleCat.of PlumbingCoefficient (PlumbingChain V))
    (hf : HEq S.f (ModuleCat.ofHom (P.latticeDifferential k)))
    (hg : HEq S.g (ModuleCat.ofHom (P.latticeDifferential k))) :
    S.homology ≃ₗ[PlumbingCoefficient]
      (LinearMap.ker (P.latticeDifferential k) ⧸
        LinearMap.range ((P.latticeDifferential k).codRestrict
          (LinearMap.ker (P.latticeDifferential k)) fun x ↦
            LinearMap.mem_ker.mpr <|
              LinearMap.congr_fun (P.latticeDifferential_comp_self k) x)) := by
  cases S with
  | mk f g zero =>
    dsimp at hX₁ hX₂ hX₃ hf hg
    subst hX₁; subst hX₂; subst hX₃
    cases hf; cases hg
    exact (ShortComplex.mk (ModuleCat.ofHom (P.latticeDifferential k))
      (ModuleCat.ofHom (P.latticeDifferential k)) zero).moduleCatHomologyIso.toLinearEquiv

private noncomputable def latticeHomologyQuotientEquiv {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.latticeHomology k ≃ₗ[PlumbingCoefficient]
      (LinearMap.ker (P.latticeDifferential k) ⧸
        LinearMap.range ((P.latticeDifferential k).codRestrict
          (LinearMap.ker (P.latticeDifferential k)) fun x ↦
            LinearMap.mem_ker.mpr <|
              LinearMap.congr_fun (P.latticeDifferential_comp_self k) x)) :=
  (eqToIso (P.latticeHomology_def k)).toLinearEquiv.trans
    (shortComplexQuotientEquivAux P k (P.latticeShortComplex k)
      (P.latticeShortComplex_X₁ k) (P.latticeShortComplex_X₂ k) (P.latticeShortComplex_X₃ k)
      (P.latticeShortComplex_f k) (P.latticeShortComplex_g k))

/-- The homology class `[c] ∈ P.latticeHomology k` of a lattice cycle `c`. -/
noncomputable def latticeHomologyClass {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors)
    (c : PlumbingChain V) (hc : P.latticeDifferential k c = 0) : P.latticeHomology k :=
  (P.latticeHomologyQuotientEquiv k).symm
    (Submodule.Quotient.mk ⟨c, LinearMap.mem_ker.mpr hc⟩)

private lemma latticeHomologyClass_congr {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors)
    {c₁ c₂ : PlumbingChain V} (h : c₁ = c₂)
    (hc₁ : P.latticeDifferential k c₁ = 0) (hc₂ : P.latticeDifferential k c₂ = 0) :
    P.latticeHomologyClass k c₁ hc₁ = P.latticeHomologyClass k c₂ hc₂ := by
  subst h; rfl

/-- A lattice cycle represents zero in `latticeHomology` if and only if it is a boundary. -/
@[simp]
theorem latticeHomologyClass_eq_zero_iff {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors)
    (c : PlumbingChain V) (hc : P.latticeDifferential k c = 0) :
    P.latticeHomologyClass k c hc = 0 ↔ c ∈ LinearMap.range (P.latticeDifferential k) := by
  rw [latticeHomologyClass, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩

/-- Addition of homology classes of lattice cycles coincides with the class of their sum. -/
theorem latticeHomologyClass_add {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors)
    (c₁ c₂ : PlumbingChain V)
    (hc₁ : P.latticeDifferential k c₁ = 0) (hc₂ : P.latticeDifferential k c₂ = 0) :
    P.latticeHomologyClass k c₁ hc₁ + P.latticeHomologyClass k c₂ hc₂ =
      P.latticeHomologyClass k (c₁ + c₂) (by rw [map_add, hc₁, hc₂, add_zero]) := by
  rw [latticeHomologyClass, latticeHomologyClass, latticeHomologyClass, ← map_add]; rfl

/-- Scalar multiplication of a lattice homology class coincides with the class of the scaled
cycle. -/
@[simp]
theorem latticeHomologyClass_smul {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (k : P.characteristicVectors)
    (a : PlumbingCoefficient) (c : PlumbingChain V) (hc : P.latticeDifferential k c = 0) :
    a • P.latticeHomologyClass k c hc =
      P.latticeHomologyClass k (a • c) (by rw [map_smul, hc, smul_zero]) := by
  rw [latticeHomologyClass, latticeHomologyClass, ← map_smul]; rfl

/-- **Homology cross product** on characteristic-two lattice homology induced by
`PlumbingChain.externalProduct`:
`ℍ⁻(P₁, k₁) →ₗ[𝔽₂[U]] ℍ⁻(P₂, k₂) →ₗ[𝔽₂[U]] ℍ⁻(P₁ ⊔ P₂, k₁ ⊕ k₂)`. -/
noncomputable def latticeHomologyExternalProduct
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    P₁.latticeHomology k₁ →ₗ[PlumbingCoefficient]
      P₂.latticeHomology k₂ →ₗ[PlumbingCoefficient]
        (P₁.disjointUnion P₂).latticeHomology (P₁.sumElimCharacteristic P₂ k₁ k₂) := by
  let P₁₂ := P₁.disjointUnion P₂
  let k₁₂ := P₁.sumElimCharacteristic P₂ k₁ k₂
  let B₁ := LinearMap.range ((P₁.latticeDifferential k₁).codRestrict
    (LinearMap.ker (P₁.latticeDifferential k₁)) fun x ↦
      LinearMap.mem_ker.mpr <| LinearMap.congr_fun (P₁.latticeDifferential_comp_self k₁) x)
  let B₂ := LinearMap.range ((P₂.latticeDifferential k₂).codRestrict
    (LinearMap.ker (P₂.latticeDifferential k₂)) fun x ↦
      LinearMap.mem_ker.mpr <| LinearMap.congr_fun (P₂.latticeDifferential_comp_self k₂) x)
  let step₂ (z₁ : LinearMap.ker (P₁.latticeDifferential k₁)) :
      (LinearMap.ker (P₂.latticeDifferential k₂) ⧸ B₂) →ₗ[PlumbingCoefficient]
        P₁₂.latticeHomology k₁₂ :=
    Submodule.liftQ B₂
      { toFun := fun z₂ ↦ P₁₂.latticeHomologyClass k₁₂
          (PlumbingChain.externalProduct z₁.1 z₂.1)
          (latticeDifferential_externalProduct_eq_zero P₁ P₂ k₁ k₂
            (LinearMap.mem_ker.mp z₁.2) (LinearMap.mem_ker.mp z₂.2))
        map_add' := fun z₂ w₂ ↦ by
          rw [latticeHomologyClass_add]
          exact latticeHomologyClass_congr P₁₂ k₁₂ (map_add _ z₂.1 w₂.1) _ _
        map_smul' := fun a z₂ ↦ by
          simp only [RingHom.id_apply, latticeHomologyClass_smul]
          exact latticeHomologyClass_congr P₁₂ k₁₂ (map_smul _ a z₂.1) _ _ }
      (LinearMap.range_le_ker_iff.mpr <| LinearMap.ext fun b₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          latticeHomologyClass_eq_zero_iff]
        refine ⟨PlumbingChain.externalProduct z₁.1 b₂, ?_⟩
        rw [latticeDifferential_externalProduct, LinearMap.mem_ker.mp z₁.2, map_zero,
          LinearMap.zero_apply, zero_add]; rfl)
  let step₁ :
      (LinearMap.ker (P₁.latticeDifferential k₁) ⧸ B₁) →ₗ[PlumbingCoefficient]
        (LinearMap.ker (P₂.latticeDifferential k₂) ⧸ B₂) →ₗ[PlumbingCoefficient]
          P₁₂.latticeHomology k₁₂ :=
    Submodule.liftQ B₁
      { toFun := step₂
        map_add' := fun z₁ w₁ ↦ LinearMap.ext fun q₂ ↦ by
          induction q₂ using Submodule.Quotient.induction_on with
          | _ z₂ =>
            simp only [step₂, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.add_apply, latticeHomologyClass_add]
            exact latticeHomologyClass_congr P₁₂ k₁₂
              (by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]) _ _
        map_smul' := fun a z₁ ↦ LinearMap.ext fun q₂ ↦ by
          induction q₂ using Submodule.Quotient.induction_on with
          | _ z₂ =>
            simp only [step₂, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, RingHom.id_apply, latticeHomologyClass_smul]
            exact latticeHomologyClass_congr P₁₂ k₁₂
              (by simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply]) _ _ }
      (LinearMap.range_le_ker_iff.mpr <| LinearMap.ext fun b₁ ↦ LinearMap.ext fun q₂ ↦ by
        induction q₂ using Submodule.Quotient.induction_on with
        | _ z₂ =>
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, step₂,
            Submodule.liftQ_apply, LinearMap.zero_apply, latticeHomologyClass_eq_zero_iff]
          refine ⟨PlumbingChain.externalProduct b₁ z₂.1, ?_⟩
          rw [latticeDifferential_externalProduct, LinearMap.mem_ker.mp z₂.2, map_zero, add_zero]
          rfl)
  exact
    { toFun := fun α₁ ↦ (step₁ (P₁.latticeHomologyQuotientEquiv k₁ α₁)).comp
        (P₂.latticeHomologyQuotientEquiv k₂).toLinearMap
      map_add' := fun α₁ β₁ ↦ LinearMap.ext fun α₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun a α₁ ↦ LinearMap.ext fun α₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] }

/-- Evaluation of `latticeHomologyExternalProduct` on homology classes of cycles. -/
@[simp]
theorem latticeHomologyExternalProduct_class
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (c₁ : PlumbingChain V₁) (hc₁ : P₁.latticeDifferential k₁ c₁ = 0)
    (c₂ : PlumbingChain V₂) (hc₂ : P₂.latticeDifferential k₂ c₂ = 0) :
    P₁.latticeHomologyExternalProduct P₂ k₁ k₂
        (P₁.latticeHomologyClass k₁ c₁ hc₁) (P₂.latticeHomologyClass k₂ c₂ hc₂) =
      (P₁.disjointUnion P₂).latticeHomologyClass (P₁.sumElimCharacteristic P₂ k₁ k₂)
        (PlumbingChain.externalProduct c₁ c₂)
        (latticeDifferential_externalProduct_eq_zero P₁ P₂ k₁ k₂ hc₁ hc₂) := by
  simp [latticeHomologyExternalProduct, latticeHomologyClass]

/-- **Multiplicativity of `latticeAugmentation`** across `PlumbingChain.externalProduct` on
negative-definite plumbings. -/
theorem latticeAugmentation_externalProduct
    {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (h₁ : P₁.IsNegativeDefinite) (h₂ : P₂.IsNegativeDefinite)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (c₁ : PlumbingChain V₁) (c₂ : PlumbingChain V₂) :
    (P₁.disjointUnion P₂).latticeAugmentation (P₁.sumElimCharacteristic P₂ k₁ k₂)
        (PlumbingChain.externalProduct c₁ c₂) =
      P₁.latticeAugmentation k₁ c₁ * P₂.latticeAugmentation k₂ c₂ := by
  classical
  let k₁₂ := P₁.sumElimCharacteristic P₂ k₁ k₂
  let mapL : PlumbingChain V₁ →ₗ[PlumbingCoefficient]
      PlumbingChain V₂ →ₗ[PlumbingCoefficient] PlumbingCoefficient :=
    { toFun := fun d₁ ↦ ((P₁.disjointUnion P₂).latticeAugmentation k₁₂).comp
        (PlumbingChain.externalProduct d₁)
      map_add' := fun x y ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun a x ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply] }
  let mapR : PlumbingChain V₁ →ₗ[PlumbingCoefficient]
      PlumbingChain V₂ →ₗ[PlumbingCoefficient] PlumbingCoefficient :=
    { toFun := fun d₁ ↦ LinearMap.smulRight (P₂.latticeAugmentation k₂)
        (P₁.latticeAugmentation k₁ d₁)
      map_add' := fun x y ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.smulRight_apply, LinearMap.add_apply, map_add, smul_eq_mul, mul_add]
      map_smul' := fun a x ↦ LinearMap.ext fun d₂ ↦ by
        simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have heq : mapL = mapR := by
    refine Finsupp.lhom_ext' fun C₁ ↦ LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun C₂ ↦ LinearMap.ext_ring ?_
    simp only [mapL, mapR, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.coe_mk,
      AddHom.coe_mk, PlumbingChain.externalProduct_single_single, one_mul,
      latticeAugmentation_single, LinearMap.smulRight_apply, smul_eq_mul]
    by_cases hC₁ : C₁.directions = ∅
    · by_cases hC₂ : C₂.directions = ∅
      · have hC₁₂ : (C₁.prod C₂).directions = ∅ := by simp [hC₁, hC₂]
        rw [latticeAugmentationCoefficient_of_directions_eq_empty _ _ hC₁₂,
          latticeAugmentationCoefficient_of_directions_eq_empty _ _ hC₁,
          latticeAugmentationCoefficient_of_directions_eq_empty _ _ hC₂,
          PlumbingCube.prod_base, characteristicWeight_disjointUnion_sumElim,
          sInfCharacteristicWeight_disjointUnion h₁ h₂ k₁ k₂]
        have hle₁ := P₁.sInfCharacteristicWeight_le h₁ k₁ C₁.base
        have hle₂ := P₂.sInfCharacteristicWeight_le h₂ k₂ C₂.base
        have htoNat :
            (P₁.characteristicWeight k₁ C₁.base + P₂.characteristicWeight k₂ C₂.base -
                (P₁.sInfCharacteristicWeight k₁ + P₂.sInfCharacteristicWeight k₂)).toNat =
              (P₁.characteristicWeight k₁ C₁.base - P₁.sInfCharacteristicWeight k₁).toNat +
                (P₂.characteristicWeight k₂ C₂.base - P₂.sInfCharacteristicWeight k₂).toNat := by
          omega
        rw [htoNat, pow_add, mul_comm]
      · simp [hC₂]
    · simp [hC₁]
  simpa [mapL, mapR, LinearMap.smulRight_apply, smul_eq_mul, mul_comm] using
    LinearMap.congr_fun (LinearMap.congr_fun heq c₁) c₂

private theorem injective_smul_externalProduct_of_augmentation_eq_one
    {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (h₁ : P₁.IsNegativeDefinite) (h₂ : P₂.IsNegativeDefinite)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    {c₁ : PlumbingChain V₁} (hc₁ : P₁.latticeDifferential k₁ c₁ = 0)
    (hone₁ : P₁.latticeAugmentation k₁ c₁ = 1)
    {c₂ : PlumbingChain V₂} (hc₂ : P₂.latticeDifferential k₂ c₂ = 0)
    (hone₂ : P₂.latticeAugmentation k₂ c₂ = 1) :
    Function.Injective fun a : PlumbingCoefficient ↦
      a • P₁.latticeHomologyExternalProduct P₂ k₁ k₂
        (P₁.latticeHomologyClass k₁ c₁ hc₁) (P₂.latticeHomologyClass k₂ c₂ hc₂) := by
  have h₁₂ : (P₁.disjointUnion P₂).IsNegativeDefinite :=
    (isNegativeDefinite_disjointUnion_iff P₁ P₂).mpr ⟨h₁, h₂⟩
  intro a b hab
  dsimp only at hab
  rw [latticeHomologyExternalProduct_class] at hab
  let hcyc := latticeDifferential_externalProduct_eq_zero P₁ P₂ k₁ k₂ hc₁ hc₂
  have hsub : (a - b) • PlumbingChain.externalProduct c₁ c₂ ∈
      LinearMap.range ((P₁.disjointUnion P₂).latticeDifferential
        (P₁.sumElimCharacteristic P₂ k₁ k₂)) := by
    rw [← latticeHomologyClass_eq_zero_iff _ _ _ (by rw [map_smul, hcyc, smul_zero])]
    rw [← latticeHomologyClass_smul _ _ (a - b) _ hcyc, sub_smul, hab, sub_self]
  have hzero := (P₁.disjointUnion P₂).latticeAugmentation_eq_zero_of_mem_range h₁₂ _ hsub
  rw [map_smul, latticeAugmentation_externalProduct h₁ h₂ k₁ k₂, hone₁, hone₂, mul_one,
    smul_eq_mul, mul_one, sub_eq_zero] at hzero
  exact hzero

/-- **Free `𝔽₂[U]`-tower generation by minimal-weight zero-cube cross products**: for any minimal
characteristic-weight lattice points `x₁` on `P₁` and `x₂` on `P₂`, the external homology cross
product of the zero-cube classes `[1 · (x₁, ∅)]` and `[1 · (x₂, ∅)]` generates a free `𝔽₂[U]`-tower
in `(P₁.disjointUnion P₂).latticeHomology`. -/
theorem injective_smul_latticeHomologyExternalProduct_zeroCube
    {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (h₁ : P₁.IsNegativeDefinite) (h₂ : P₂.IsNegativeDefinite)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    {x₁ : V₁ → ℤ} (hx₁ : P₁.characteristicWeight k₁ x₁ = P₁.sInfCharacteristicWeight k₁)
    {x₂ : V₂ → ℤ} (hx₂ : P₂.characteristicWeight k₂ x₂ = P₂.sInfCharacteristicWeight k₂) :
    Function.Injective fun a : PlumbingCoefficient ↦
      a • P₁.latticeHomologyExternalProduct P₂ k₁ k₂
        (P₁.latticeHomologyClass k₁ (Finsupp.single (⟨x₁, ∅⟩ : PlumbingCube V₁) 1) (by simp))
        (P₂.latticeHomologyClass k₂ (Finsupp.single (⟨x₂, ∅⟩ : PlumbingCube V₂) 1) (by simp)) := by
  refine injective_smul_externalProduct_of_augmentation_eq_one h₁ h₂ k₁ k₂
    (by simp) ?_ (by simp) ?_
  · simp [hx₁]
  · simp [hx₂]

/-- Existence of minimal-weight zero-cubes on negative-definite plumbings `P₁` and `P₂` whose
zero-cube homology cross product generates an injective `𝔽₂[U]`-tower. -/
theorem exists_minimal_zeroCube_injective_externalProduct
    {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (h₁ : P₁.IsNegativeDefinite) (h₂ : P₂.IsNegativeDefinite)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    ∃ (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ),
      P₁.characteristicWeight k₁ x₁ = P₁.sInfCharacteristicWeight k₁ ∧
      P₂.characteristicWeight k₂ x₂ = P₂.sInfCharacteristicWeight k₂ ∧
      Function.Injective fun a : PlumbingCoefficient ↦
        a • P₁.latticeHomologyExternalProduct P₂ k₁ k₂
          (P₁.latticeHomologyClass k₁ (Finsupp.single (⟨x₁, ∅⟩ : PlumbingCube V₁) 1) (by simp))
          (P₂.latticeHomologyClass k₂ (Finsupp.single (⟨x₂, ∅⟩ : PlumbingCube V₂) 1)
            (by simp)) := by
  obtain ⟨x₁, hx₁⟩ := P₁.exists_characteristicWeight_eq_sInfCharacteristicWeight k₁
  obtain ⟨x₂, hx₂⟩ := P₂.exists_characteristicWeight_eq_sInfCharacteristicWeight k₂
  exact ⟨x₁, x₂, hx₁, hx₂,
    injective_smul_latticeHomologyExternalProduct_zeroCube h₁ h₂ k₁ k₂ hx₁ hx₂⟩

/-- **Nontriviality of the homology cross product** on negative-definite plumbings: there exist
cycles on `P₁` and `P₂` whose external product generates a free `𝔽₂[U]`-tower in
`(P₁.disjointUnion P₂).latticeHomology`. -/
theorem exists_injective_externalProduct_cycle
    {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (h₁ : P₁.IsNegativeDefinite) (h₂ : P₂.IsNegativeDefinite)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    ∃ (c₁ : PlumbingChain V₁) (hc₁ : P₁.latticeDifferential k₁ c₁ = 0)
      (c₂ : PlumbingChain V₂) (hc₂ : P₂.latticeDifferential k₂ c₂ = 0),
      Function.Injective fun a : PlumbingCoefficient ↦
        a • P₁.latticeHomologyExternalProduct P₂ k₁ k₂
          (P₁.latticeHomologyClass k₁ c₁ hc₁) (P₂.latticeHomologyClass k₂ c₂ hc₂) := by
  obtain ⟨x₁, x₂, -, -, hinj⟩ := exists_minimal_zeroCube_injective_externalProduct h₁ h₂ k₁ k₂
  exact ⟨_, by simp, _, by simp, hinj⟩

end ExternalLeibniz

end PlumbingGraph

/-! ### Part 2: Concrete Examples on $A_2 \sqcup E_8$ and Non-Definite Unions -/

/-- The ten-vertex disjoint union `a2Plumbing.disjointUnion e8Plumbing` is negative definite. -/
theorem a2Plumbing_disjointUnion_e8Plumbing_isNegativeDefinite :
    (a2Plumbing.disjointUnion e8Plumbing).IsNegativeDefinite :=
  (PlumbingGraph.isNegativeDefinite_disjointUnion_iff a2Plumbing e8Plumbing).mpr
    ⟨a2Plumbing_isNegativeDefinite, e8Plumbing_isNegativeDefinite⟩

/-- The intersection matrix of `a2Plumbing.disjointUnion e8Plumbing` has determinant `3`. -/
theorem det_a2Plumbing_disjointUnion_e8Plumbing_intersectionMatrix :
    (a2Plumbing.disjointUnion e8Plumbing).intersectionMatrix.det = 3 := by
  rw [PlumbingGraph.det_intersectionMatrix_disjointUnion, a2Plumbing_intersectionMatrix_det,
    e8Plumbing_intersectionMatrix_det, mul_one]

/-- The minimal canonical characteristic weight of `a2Plumbing.disjointUnion e8Plumbing` is `0`. -/
theorem sInfCharacteristicWeight_a2Plumbing_disjointUnion_e8Plumbing_canonical :
    (a2Plumbing.disjointUnion e8Plumbing).sInfCharacteristicWeight
        ⟨(a2Plumbing.disjointUnion e8Plumbing).canonicalCharacteristic,
          (a2Plumbing.disjointUnion e8Plumbing).isCharacteristicVector_canonicalCharacteristic⟩ =
      0 := by
  have ha2 : a2Plumbing.sInfCharacteristicWeight
      ⟨a2Plumbing.canonicalCharacteristic,
        a2Plumbing.isCharacteristicVector_canonicalCharacteristic⟩ = 0 :=
    PlumbingGraph.sInfCharacteristicWeight_canonical_eq_zero_of_weight_eq_neg_two a2Plumbing
      (fun x ↦ a2Plumbing_isNegativeDefinite.intersectionForm_self_nonpos x) a2Plumbing_weight
  rw [← PlumbingGraph.sumElimCharacteristic_canonicalCharacteristic,
    PlumbingGraph.sInfCharacteristicWeight_disjointUnion a2Plumbing_isNegativeDefinite
      e8Plumbing_isNegativeDefinite,
    ha2, e8Plumbing_sInfCharacteristicWeight_canonical_eq_zero, add_zero]

/-- Disjoint unions on `Fin 2 ⊕ Fin 2` admit both negative-definite and non-negative-definite
instances. -/
theorem exists_isNegativeDefinite_and_not_disjointUnion_fin_two :
    (∃ P₁ P₂ : PlumbingGraph (Fin 2), (P₁.disjointUnion P₂).IsNegativeDefinite) ∧
      ∃ P₁ P₂ : PlumbingGraph (Fin 2), ¬ (P₁.disjointUnion P₂).IsNegativeDefinite := by
  refine ⟨⟨a2Plumbing, a2Plumbing, ?_⟩, ⟨a2Plumbing, ⟨⊥, inferInstance, fun _ ↦ 2⟩, ?_⟩⟩
  · exact (PlumbingGraph.isNegativeDefinite_disjointUnion_iff _ _).mpr
      ⟨a2Plumbing_isNegativeDefinite, a2Plumbing_isNegativeDefinite⟩
  · rw [PlumbingGraph.isNegativeDefinite_disjointUnion_iff]
    rintro ⟨_, h₂⟩
    have hneg := PlumbingGraph.IsNegativeDefinite.weight_neg _ h₂ (0 : Fin 2)
    norm_num at hneg

end TauCeti
