/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.AlgebraicTopology.Cellular.Incidence

import PaperLib.AlgebraicTopology.Cellular.Coefficients

/-!
# Coordinate Presentation and Tensor Base Change of Module-Valued Cellular Chains

This module constructs the canonical finitely supported coordinate equivalences identifying
module-valued cellular chain groups `C_n^{\mathrm{cell}}(C, D; M)` with `cell C n →₀ M` over any
unital ring `R`, proves the incidence-sum formula for the cellular differential on single-cell
coordinate generators, and establishes the canonical tensor-product base-change isomorphism
`C_*^{\mathrm{cell}}(C, D; R) ⊗_R M ≅ C_*^{\mathrm{cell}}(C, D; M)` of chain complexes over any
commutative ring `R`, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Cellular.ModuleChains.cellularChainModuleLinearEquiv`,
  `PaperLib.Cellular.ModuleChains.cellularChainModuleAddEquiv`: finitely supported coordinate
  equivalences identifying `C_n^{\mathrm{cell}}(C, D; M)` with `cell C n →₀ M`.
- `PaperLib.Cellular.ModuleChains.cellularChainGroupTensorLinearEquiv`: degreewise `R`-linear
  tensor base-change isomorphism `(C_n^{\mathrm{cell}}(C, D; R) ⊗_R M) ≃ₗ[R]
  C_n^{\mathrm{cell}}(C, D; M)`.
- `PaperLib.Cellular.ModuleChains.cellularChainComplexTensorIso`: canonical chain-complex
  isomorphism `C_*^{\mathrm{cell}}(C, D; R) ⊗_R M ≅ C_*^{\mathrm{cell}}(C, D; M)`.

## Main results

- `PaperLib.Cellular.ModuleChains.cellularChainModuleLinearEquiv_symm_single`,
  `PaperLib.Cellular.ModuleChains.cellularChainModuleLinearEquiv_apply`,
  `PaperLib.Cellular.ModuleChains.cellularChainModuleAddEquiv_symm_single`,
  `PaperLib.Cellular.ModuleChains.cellularChainModuleAddEquiv_apply`: evaluation on single-cell
  coordinate generators and coproduct summand embeddings.
- `PaperLib.Cellular.ModuleChains.cellularChainModuleLinearEquiv_differential_symm_single`,
  `PaperLib.Cellular.ModuleChains.cellularChainModuleAddEquiv_differential_symm_single`: explicit
  cellular differential formula on single-cell generators in terms of `cellularBoundaryColumn`.
- `PaperLib.Cellular.ModuleChains.cellularChainGroupTensorLinearEquiv_tmul_basis`,
  `PaperLib.Cellular.ModuleChains.cellularChainComplexTensorIso_hom_f`,
  `PaperLib.Cellular.ModuleChains.cellularChainComplexTensorIso_inv_f`: evaluation on basis
  pure tensors and degreewise forward/inverse component formulas.

## References

- Albrecht Dold, *Lectures on Algebraic Topology*, Springer-Verlag, Berlin (1972),
  doi:10.1007/978-3-662-00756-3, ISBN 3-540-05777-3.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN 0-521-79540-0.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  doi:10.1017/cbo9781139644136, ISBN 0-521-43500-5.

## Tags

cellular homology, cellular chain complex, finitely supported functions, tensor base change
-/

public section

noncomputable section

universe w

namespace PaperLib.Cellular.ModuleChains

open CategoryTheory Limits Topology Topology.RelCWComplex HomologicalComplex TauCeti

/-! ### Module-valued coordinate chains and tensor base change -/

section ModuleCoordinates

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

section Ring

/-- The `R`-linear equivalence `C_n^{\mathrm{cell}}(C, D; M) ≃ₗ[R] (cell C n →₀ M)` identifying
the degree-`n` cellular chain module with finitely supported functions on the `n`-cells. -/
@[expose]
def cellularChainModuleLinearEquiv (R : Type w) [Ring R] (M : ModuleCat.{w} R) (n : ℕ) :
    (cellularChainGroup C M n : ModuleCat R) ≃ₗ[R] (cell C n →₀ M) :=
  let _ : DecidableEq (cell C n) := Classical.typeDecidableEq _
  (cellularChainGroupIso C M n ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv.trans
    (finsuppLEquivDirectSum R M (cell C n)).symm

/-- Definitional unfolding of `PaperLib.Cellular.ModuleChains.cellularChainModuleLinearEquiv`. -/
lemma cellularChainModuleLinearEquiv_def (R : Type w) [Ring R] (M : ModuleCat.{w} R) (n : ℕ) :
    cellularChainModuleLinearEquiv C R M n =
      (let _ : DecidableEq (cell C n) := Classical.typeDecidableEq _
       (cellularChainGroupIso C M n ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv.trans
         (finsuppLEquivDirectSum R M (cell C n)).symm) :=
  rfl

/-- The additive equivalence `C_n^{\mathrm{cell}}(C, D; M) ≃+ (cell C n →₀ M)` identifying the
degree-`n` cellular chain group with finitely supported functions on the `n`-cells. -/
@[expose]
def cellularChainModuleAddEquiv {R : Type w} [Ring R] (M : ModuleCat.{w} R) (n : ℕ) :
    (cellularChainGroup C M n : ModuleCat R) ≃+ (cell C n →₀ M) :=
  (cellularChainModuleLinearEquiv C R M n).toAddEquiv

/-- Definitional unfolding of `PaperLib.Cellular.ModuleChains.cellularChainModuleAddEquiv`. -/
lemma cellularChainModuleAddEquiv_def {R : Type w} [Ring R] (M : ModuleCat.{w} R) (n : ℕ) :
    cellularChainModuleAddEquiv C M n =
      (cellularChainModuleLinearEquiv C R M n).toAddEquiv :=
  rfl

/-- The inverse of `cellularChainModuleLinearEquiv` sends `Finsupp.single i m` to the `i`-th
coproduct summand embedding of `m` in `C_n^{\mathrm{cell}}(C, D; M)`. -/
@[simp]
lemma cellularChainModuleLinearEquiv_symm_single (R : Type w) [Ring R] (M : ModuleCat.{w} R)
    (n : ℕ) (i : cell C n) (m : M) :
    (cellularChainModuleLinearEquiv C R M n).symm (Finsupp.single i m) =
      (cellularChainGroupIso C M n).inv (Sigma.ι (fun _ : cell C n ↦ M) i m) := by
  let _ : DecidableEq (cell C n) := Classical.typeDecidableEq _
  apply (cellularChainModuleLinearEquiv C R M n).injective
  rw [LinearEquiv.apply_symm_apply, cellularChainModuleLinearEquiv, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, Iso.trans_hom, ModuleCat.comp_apply]
  simp only [Iso.inv_hom_id_apply,
    ModuleCat.ι_coprodIsoDirectSum_hom_apply (fun _ : cell C n ↦ M) i,
    finsuppLEquivDirectSum_symm_lof]

/-- `cellularChainModuleLinearEquiv` sends the `i`-th coproduct summand embedding of `m` to
`Finsupp.single i m`. -/
@[simp]
lemma cellularChainModuleLinearEquiv_apply (R : Type w) [Ring R] (M : ModuleCat.{w} R)
    (n : ℕ) (i : cell C n) (m : M) :
    cellularChainModuleLinearEquiv C R M n
        ((cellularChainGroupIso C M n).inv (Sigma.ι (fun _ : cell C n ↦ M) i m)) =
      Finsupp.single i m := by
  rw [← cellularChainModuleLinearEquiv_symm_single, LinearEquiv.apply_symm_apply]

/-- The inverse of `cellularChainModuleAddEquiv` sends `Finsupp.single i m` to the `i`-th
coproduct summand embedding of `m` in `C_n^{\mathrm{cell}}(C, D; M)`. -/
@[simp]
lemma cellularChainModuleAddEquiv_symm_single {R : Type w} [Ring R] (M : ModuleCat.{w} R)
    (n : ℕ) (i : cell C n) (m : M) :
    (cellularChainModuleAddEquiv C M n).symm (Finsupp.single i m) =
      (cellularChainGroupIso C M n).inv (Sigma.ι (fun _ : cell C n ↦ M) i m) :=
  cellularChainModuleLinearEquiv_symm_single C R M n i m

/-- `cellularChainModuleAddEquiv` sends the `i`-th coproduct summand embedding of `m` to
`Finsupp.single i m`. -/
@[simp]
lemma cellularChainModuleAddEquiv_apply {R : Type w} [Ring R] (M : ModuleCat.{w} R)
    (n : ℕ) (i : cell C n) (m : M) :
    cellularChainModuleAddEquiv C M n
        ((cellularChainGroupIso C M n).inv (Sigma.ι (fun _ : cell C n ↦ M) i m)) =
      Finsupp.single i m :=
  cellularChainModuleLinearEquiv_apply C R M n i m

private lemma coeffMap_toSpanSingleton_basis {R : Type w} [Ring R] (M : ModuleCat.{w} R)
    (m : M) (k : ℕ) (c : cell C k) :
    (cellularChainGroupCoeffMap C (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)) k).hom
        (cellularChainBasis C R k c) =
      (cellularChainModuleLinearEquiv C R M k).symm (Finsupp.single c m) := by
  let μ : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
  rw [cellularChainBasis_apply]
  have hι := ConcreteCategory.congr_hom
    (ι_cellularChainGroupIso_inv_comp_cellularChainGroupCoeffMap C μ k c) (1 : R)
  have hι' : (cellularChainGroupCoeffMap C μ k).hom
      ((cellularChainGroupIso C (ModuleCat.of R R) k).inv
        (Sigma.ι (fun _ : cell C k ↦ ModuleCat.of R R) c 1)) =
      (cellularChainGroupIso C M k).inv (Sigma.ι (fun _ : cell C k ↦ M) c (μ.hom 1)) := hι
  rw [hι', show μ.hom (1 : R) = m from one_smul R m, ← cellularChainModuleLinearEquiv_symm_single]

/-- Under `cellularChainModuleLinearEquiv`, the cellular differential sends a single-cell
generator `Finsupp.single j m` to `∑_{i ∈ supp(∂_n j)} ([j : i]_R • m) e_i`. -/
theorem cellularChainModuleLinearEquiv_differential_symm_single (R : Type w) [Ring R]
    (M : ModuleCat.{w} R) (n : ℕ) (j : cell C (n + 1)) (m : M) :
    cellularChainModuleLinearEquiv C R M n
        (cellularDifferential C M n
          ((cellularChainModuleLinearEquiv C R M (n + 1)).symm (Finsupp.single j m))) =
      (cellularBoundaryColumn C R n j).sum fun i a ↦ Finsupp.single i (a • m) := by
  let μ : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
  have hj : (cellularChainModuleLinearEquiv C R M (n + 1)).symm (Finsupp.single j m) =
      (cellularChainGroupCoeffMap C μ (n + 1)).hom (cellularChainBasis C R (n + 1) j) :=
    (coeffMap_toSpanSingleton_basis C M m (n + 1) j).symm
  have hd_comm := ConcreteCategory.congr_hom
    (cellularChainGroupCoeffMap_comp_cellularDifferential C μ n)
    (cellularChainBasis C R (n + 1) j)
  change cellularChainModuleLinearEquiv C R M n
    ((cellularDifferential C M n).hom
      ((cellularChainModuleLinearEquiv C R M (n + 1)).symm (Finsupp.single j m))) = _
  rw [hj, show (cellularDifferential C M n).hom
        ((cellularChainGroupCoeffMap C μ (n + 1)).hom (cellularChainBasis C R (n + 1) j)) =
      (cellularChainGroupCoeffMap C μ n).hom
        ((cellularDifferential C (ModuleCat.of R R) n).hom
          (cellularChainBasis C R (n + 1) j)) from hd_comm]
  rw [cellularDifferential_basis C R n j, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, coeffMap_toSpanSingleton_basis C M m n i, map_smul,
    LinearEquiv.apply_symm_apply, Finsupp.smul_single]

/-- Additive-equivalence version of the coordinate cellular differential formula on single-cell
generators. -/
theorem cellularChainModuleAddEquiv_differential_symm_single {R : Type w} [Ring R]
    (M : ModuleCat.{w} R) (n : ℕ) (j : cell C (n + 1)) (m : M) :
    cellularChainModuleAddEquiv C M n
        (cellularDifferential C M n
          ((cellularChainModuleAddEquiv C M (n + 1)).symm (Finsupp.single j m))) =
      (cellularBoundaryColumn C R n j).sum fun i a ↦ Finsupp.single i (a • m) :=
  cellularChainModuleLinearEquiv_differential_symm_single C R M n j m

end Ring

section CommRing

open MonoidalCategory TensorProduct

variable (R : Type w) [CommRing R] (M : ModuleCat.{w} R)

/-- Degree-`n` `R`-linear isomorphism `(C_n^{\mathrm{cell}}(C, D; R) ⊗_R M) ≃ₗ[R]
C_n^{\mathrm{cell}}(C, D; M)` sending `e_i^R ⊗ m` to the `i`-th cell generator with coefficient
`m`. -/
@[expose]
def cellularChainGroupTensorLinearEquiv (n : ℕ) :
    ((cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) ⊗[R] M) ≃ₗ[R]
      (cellularChainGroup C M n : ModuleCat R) :=
  let _ : DecidableEq (cell C n) := Classical.typeDecidableEq _
  TensorProduct.congr (cellularChainBasis C R n).repr (LinearEquiv.refl R M) ≪≫ₗ
    TensorProduct.finsuppLeft R R R M (cell C n) ≪≫ₗ
    Finsupp.mapRange.linearEquiv (TensorProduct.lid R M) ≪≫ₗ
    (cellularChainModuleLinearEquiv C R M n).symm

/-- Evaluating `cellularChainGroupTensorLinearEquiv` on `e_i^R ⊗ₜ m` produces the single-cell
generator `Finsupp.single i m` in `C_n^{\mathrm{cell}}(C, D; M)`. -/
lemma cellularChainGroupTensorLinearEquiv_tmul_basis (n : ℕ) (i : cell C n) (m : M) :
    cellularChainGroupTensorLinearEquiv C R M n (cellularChainBasis C R n i ⊗ₜ[R] m) =
      (cellularChainModuleLinearEquiv C R M n).symm (Finsupp.single i m) := by
  let _ : DecidableEq (cell C n) := Classical.typeDecidableEq _
  dsimp [cellularChainGroupTensorLinearEquiv]
  rw [Module.Basis.repr_self, TensorProduct.finsuppLeft_apply_tmul]
  simp

private lemma cellularDifferential_rTensor_comp_tensorLinearEquiv (j : ℕ) :
    (cellularChainGroupTensorLinearEquiv C R M j).toLinearMap.comp
        ((cellularDifferential C (ModuleCat.of R R) j).hom.rTensor M) =
      (cellularDifferential C M j).hom.comp
        (cellularChainGroupTensorLinearEquiv C R M (j + 1)).toLinearMap := by
  apply TensorProduct.ext'
  intro x m
  -- Expand `x` in the canonical basis of `C_{j+1}^{\mathrm{cell}}(C, D; R)`.
  have hx_sum : x = ∑ c ∈ ((cellularChainBasis C R (j + 1)).repr x).support,
      ((cellularChainBasis C R (j + 1)).repr x) c • cellularChainBasis C R (j + 1) c := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((cellularChainBasis C R (j + 1)).linearCombination_repr x).symm
  rw [hx_sum, sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let r := ((cellularChainBasis C R (j + 1)).repr x) c
  change (cellularChainGroupTensorLinearEquiv C R M j)
      ((cellularDifferential C (ModuleCat.of R R) j)
        (r • cellularChainBasis C R (j + 1) c) ⊗ₜ[R] m) =
    cellularDifferential C M j
      (cellularChainGroupTensorLinearEquiv C R M (j + 1)
        ((r • cellularChainBasis C R (j + 1) c) ⊗ₜ[R] m))
  -- Check commutation on an unscaled basis pure tensor `e_c^R ⊗ₜ m`.
  have hb : (cellularChainGroupTensorLinearEquiv C R M j)
      ((cellularDifferential C (ModuleCat.of R R) j)
        (cellularChainBasis C R (j + 1) c) ⊗ₜ[R] m) =
      cellularDifferential C M j
        (cellularChainGroupTensorLinearEquiv C R M (j + 1)
          (cellularChainBasis C R (j + 1) c ⊗ₜ[R] m)) := by
    rw [cellularChainGroupTensorLinearEquiv_tmul_basis,
      cellularDifferential_basis C R j c, Finsupp.sum, sum_tmul, map_sum]
    apply (cellularChainModuleLinearEquiv C R M j).injective
    rw [cellularChainModuleLinearEquiv_differential_symm_single C R M j c m,
      Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_tmul, cellularChainGroupTensorLinearEquiv_tmul_basis,
      LinearEquiv.apply_symm_apply]
  calc
    (cellularChainGroupTensorLinearEquiv C R M j)
        ((cellularDifferential C (ModuleCat.of R R) j)
          (r • cellularChainBasis C R (j + 1) c) ⊗ₜ[R] m)
      = r • (cellularChainGroupTensorLinearEquiv C R M j)
          ((cellularDifferential C (ModuleCat.of R R) j)
            (cellularChainBasis C R (j + 1) c) ⊗ₜ[R] m) := by
        rw [map_smul, ← TensorProduct.smul_tmul', map_smul]
    _ = r • cellularDifferential C M j
          (cellularChainGroupTensorLinearEquiv C R M (j + 1)
            (cellularChainBasis C R (j + 1) c ⊗ₜ[R] m)) := by rw [hb]
    _ = cellularDifferential C M j
          (cellularChainGroupTensorLinearEquiv C R M (j + 1)
            ((r • cellularChainBasis C R (j + 1) c) ⊗ₜ[R] m)) := by
        rw [← map_smul, ← map_smul, ← TensorProduct.smul_tmul']

private lemma cellularChainComplexTensorIso_comm {i j : ℕ}
    (hij : (ComplexShape.down ℕ).Rel i j) :
    ((tensorRight M).mapIso (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) i)) ≪≫
        (cellularChainGroupTensorLinearEquiv C R M i).toModuleIso ≪≫
        eqToIso (cellularChainComplex_X C M i).symm).hom ≫
        (cellularChainComplex C M).d i j =
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj
          (cellularChainComplex C (ModuleCat.of R R))).d i j ≫
        ((tensorRight M).mapIso (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) j)) ≪≫
          (cellularChainGroupTensorLinearEquiv C R M j).toModuleIso ≪≫
          eqToIso (cellularChainComplex_X C M j).symm).hom := by
  obtain rfl : j + 1 = i := hij
  change ((tensorRight M).map (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) (j + 1))) ≫
      (cellularChainGroupTensorLinearEquiv C R M (j + 1)).toModuleIso.hom ≫
      eqToHom (cellularChainComplex_X C M (j + 1)).symm) ≫
      (cellularChainComplex C M).d (j + 1) j =
    (tensorRight M).map ((cellularChainComplex C (ModuleCat.of R R)).d (j + 1) j) ≫
      ((tensorRight M).map (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j)) ≫
        (cellularChainGroupTensorLinearEquiv C R M j).toModuleIso.hom ≫
        eqToHom (cellularChainComplex_X C M j).symm)
  rw [cellularChainComplex_d, cellularChainComplex_d, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hrhs : (tensorRight M).map
        (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j).symm) ≫
      (tensorRight M).map (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j)) ≫
        (cellularChainGroupTensorLinearEquiv C R M j).toModuleIso.hom ≫
          eqToHom (cellularChainComplex_X C M j).symm =
      (cellularChainGroupTensorLinearEquiv C R M j).toModuleIso.hom ≫
        eqToHom (cellularChainComplex_X C M j).symm := by
    rw [← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hrhs]
  congr 1
  simp only [← Category.assoc _ _ (eqToHom (cellularChainComplex_X C M j).symm)]
  congr 1
  apply ModuleCat.hom_ext
  exact (cellularDifferential_rTensor_comp_tensorLinearEquiv C R M j).symm

/-- **Tensor base change for cellular chains**: over a commutative ring `R`, tensoring the free
cellular chain complex `C_*^{\mathrm{cell}}(C, D; R)` on the right with an `R`-module `M` yields
a canonical isomorphism of chain complexes with `C_*^{\mathrm{cell}}(C, D; M)`. -/
def cellularChainComplexTensorIso :
    ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj
        (cellularChainComplex C (ModuleCat.of R R)) ≅
      cellularChainComplex C M :=
  Hom.isoOfComponents
    (fun n ↦
      (tensorRight M).mapIso (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)) ≪≫
        (cellularChainGroupTensorLinearEquiv C R M n).toModuleIso ≪≫
        eqToIso (cellularChainComplex_X C M n).symm)
    fun _ _ hij ↦ cellularChainComplexTensorIso_comm C R M hij

/-- Degree-`n` component of the forward morphism of
`PaperLib.Cellular.ModuleChains.cellularChainComplexTensorIso`. -/
@[simp]
lemma cellularChainComplexTensorIso_hom_f (n : ℕ) :
    (cellularChainComplexTensorIso C R M).hom.f n =
      ((tensorRight M).mapIso (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)) ≪≫
        (cellularChainGroupTensorLinearEquiv C R M n).toModuleIso ≪≫
        eqToIso (cellularChainComplex_X C M n).symm).hom := by
  dsimp only [cellularChainComplexTensorIso]
  exact Hom.isoOfComponents_hom_f _ _ n

/-- Degree-`n` component of the inverse morphism of
`PaperLib.Cellular.ModuleChains.cellularChainComplexTensorIso`. -/
@[simp]
lemma cellularChainComplexTensorIso_inv_f (n : ℕ) :
    (cellularChainComplexTensorIso C R M).inv.f n =
      ((tensorRight M).mapIso (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)) ≪≫
        (cellularChainGroupTensorLinearEquiv C R M n).toModuleIso ≪≫
        eqToIso (cellularChainComplex_X C M n).symm).inv := by
  dsimp only [cellularChainComplexTensorIso]
  exact Hom.isoOfComponents_inv_f _ _ n

end CommRing

end ModuleCoordinates

end PaperLib.Cellular.ModuleChains
