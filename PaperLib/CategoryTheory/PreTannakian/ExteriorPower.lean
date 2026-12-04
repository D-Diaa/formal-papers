/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Basic
public import PaperLib.AlgebraicGeometry.Motives.SymmetricProjector
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric

/-!
# Categorical Exterior Powers and Normalized Antisymmetrizers

Over a field `k` of characteristic zero, every object `X` of a `k`-linear symmetric monoidal
abelian category `C` admits categorical exterior powers $\Lambda^N X$ defined as the categorical
images of the normalized alternating projectors

$$\mathrm{Alt}_X^{(N)} = \frac{1}{N!} \sum_{\sigma \in S_N} \mathrm{sgn}(\sigma)\, \sigma_{X, N}
  : X^{\otimes N} \longrightarrow X^{\otimes N}.$$

This file develops the strong-monoidal and braided functoriality of iterated tensor powers
`TauCeti.tensorPow` and symmetric-group actions `TauCeti.tensorPowPerm`, constructs the normalized
antisymmetrizer `CategoryTheory.antisymmetrizerLinear` over an arbitrary characteristic-zero field
`k` and the categorical exterior power `CategoryTheory.exteriorPowerObj`, establishes split
idempotence, degreewise monotonicity of exterior vanishing, and functorial preservation and
faithful reflection along `k`-linear braided strong monoidal functors, and proves the exact
dimension criterion $\Lambda^N V = 0 \iff \dim_k V < N$ in `FGModuleCat k`, `FDRep k G`, and
`TauCeti.FGComoduleCat k H`.

## Main declarations

* `CategoryTheory.Functor.Monoidal.mapTensorPowIso`: canonical isomorphism
  `F.obj (TauCeti.tensorPow X N) ≅ TauCeti.tensorPow (F.obj X) N` for a strong monoidal functor
  `F`, intertwining `TauCeti.tensorPowMap` and (when `F` is braided) `TauCeti.tensorPowPerm`.
* `CategoryTheory.antisymmetrizerLinear`: normalized alternating idempotent projector on
  `TauCeti.tensorPow X N` over a characteristic-zero field `k`, with equivariance
  `CategoryTheory.tensorPowPerm_comp_antisymmetrizerLinear`,
  `CategoryTheory.antisymmetrizerLinear_comp_tensorPowPerm`, idempotence
  `CategoryTheory.antisymmetrizerLinear_idem`, and braided monoidal functor transport
  `CategoryTheory.map_antisymmetrizerLinear`.
* `CategoryTheory.exteriorPowerObj`: the categorical exterior power
  `Limits.image (antisymmetrizerLinear k X N)` in a `k`-linear symmetric monoidal abelian category,
  with canonical split factors `CategoryTheory.exteriorPowerObjι` and
  `CategoryTheory.exteriorPowerObjπ`, functoriality `CategoryTheory.exteriorPowerObjMap` and
  `CategoryTheory.exteriorPowerObjMapIso`, base-degree isomorphisms
  `CategoryTheory.exteriorPowerObjZeroIso` and `CategoryTheory.exteriorPowerObjOneIso`, and
  functor preservation `CategoryTheory.mapExteriorPowerObjIso`.
* `CategoryTheory.isZero_exteriorPowerObj_iff`, `CategoryTheory.isZero_exteriorPowerObj_of_le`,
  `CategoryTheory.isZero_exteriorPowerObj_map`, `CategoryTheory.isZero_exteriorPowerObj_map_iff`:
  characterization, degreewise monotonicity, functorial preservation, and faithful reflection of
  vanishing of categorical exterior powers.
* `FGModuleCat.isZero_exteriorPowerObj_iff`, `FDRep.isZero_exteriorPowerObj_iff`,
  `TauCeti.FGComoduleCat.isZero_exteriorPowerObj_iff`: concrete rank characterizations
  `IsZero (exteriorPowerObj k V N) ↔ Module.finrank k V < N` for finite-dimensional vector spaces,
  monoid/group representations, and comodules over commutative bialgebras.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open scoped TensorProduct PaperLib.CategoryTheory

universe v₁ v₂ u u₁ u₂

/-! ### 1. Strong Monoidal and Braided Functor Compatibility with `TauCeti.tensorPow` -/

namespace CategoryTheory.Functor.Monoidal

section StrongMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Canonical isomorphism `F.obj (TauCeti.tensorPow X N) ≅ TauCeti.tensorPow (F.obj X) N` for a
strong monoidal functor `F : C ⥤ D`, constructed recursively from `εIso` and `μIso`. -/
noncomputable def mapTensorPowIso (F : C ⥤ D) [F.Monoidal] (X : C) :
    ∀ N : ℕ, F.obj (TauCeti.tensorPow X N) ≅ TauCeti.tensorPow (F.obj X) N
  | 0 => (εIso F).symm
  | n + 1 => (μIso F X (TauCeti.tensorPow X n)).symm ≪≫
      whiskerLeftIso (F.obj X) (mapTensorPowIso F X n)

/-- Recursive unfolding formula for `mapTensorPowIso`. -/
theorem mapTensorPowIso_def (F : C ⥤ D) [F.Monoidal] (X : C) (N : ℕ) :
    mapTensorPowIso F X N =
      match N with
      | 0 => (εIso F).symm
      | n + 1 => (μIso F X (TauCeti.tensorPow X n)).symm ≪≫
          whiskerLeftIso (F.obj X) (mapTensorPowIso F X n) := by
  cases N <;> rfl

/-- At `N = 0`, `mapTensorPowIso` is `(εIso F).symm`. -/
@[simp, grind =]
theorem mapTensorPowIso_zero (F : C ⥤ D) [F.Monoidal] (X : C) :
    mapTensorPowIso F X 0 = (εIso F).symm :=
  (rfl)

/-- Forward morphism of `mapTensorPowIso` at `N = 0`. -/
@[grind =]
theorem mapTensorPowIso_zero_hom (F : C ⥤ D) [F.Monoidal] (X : C) :
    (mapTensorPowIso F X 0).hom = OplaxMonoidal.η F :=
  (rfl)

/-- Inverse morphism of `mapTensorPowIso` at `N = 0`. -/
@[grind =]
theorem mapTensorPowIso_zero_inv (F : C ⥤ D) [F.Monoidal] (X : C) :
    (mapTensorPowIso F X 0).inv = LaxMonoidal.ε F :=
  (rfl)

/-- Recursive step of `mapTensorPowIso` at `n + 1`. -/
theorem mapTensorPowIso_succ (F : C ⥤ D) [F.Monoidal] (X : C) (n : ℕ) :
    mapTensorPowIso F X (n + 1) =
      (μIso F X (TauCeti.tensorPow X n)).symm ≪≫
        whiskerLeftIso (F.obj X) (mapTensorPowIso F X n) :=
  (rfl)

/-- Forward morphism of `mapTensorPowIso` at `n + 1`. -/
@[simp, grind =]
theorem mapTensorPowIso_succ_hom (F : C ⥤ D) [F.Monoidal] (X : C) (n : ℕ) :
    (mapTensorPowIso F X (n + 1)).hom =
      OplaxMonoidal.δ F X (TauCeti.tensorPow X n) ≫
        F.obj X ◁ (mapTensorPowIso F X n).hom :=
  (rfl)

/-- Inverse morphism of `mapTensorPowIso` at `n + 1`. -/
@[simp, grind =]
theorem mapTensorPowIso_succ_inv (F : C ⥤ D) [F.Monoidal] (X : C) (n : ℕ) :
    (mapTensorPowIso F X (n + 1)).inv =
      F.obj X ◁ (mapTensorPowIso F X n).inv ≫
        LaxMonoidal.μ F X (TauCeti.tensorPow X n) :=
  (rfl)

/-- `mapTensorPowIso` is natural in morphisms `f : X ⟶ Y` via `TauCeti.tensorPowMap`. -/
@[reassoc]
theorem map_tensorPowMap_comp_mapTensorPowIso_hom (F : C ⥤ D) [F.Monoidal] {X Y : C}
    (f : X ⟶ Y) (N : ℕ) :
    F.map (TauCeti.tensorPowMap f N) ≫ (mapTensorPowIso F Y N).hom =
      (mapTensorPowIso F X N).hom ≫ TauCeti.tensorPowMap (F.map f) N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.tensorPowMap_succ, TauCeti.tensorPowMap_succ, mapTensorPowIso_succ_hom,
      mapTensorPowIso_succ_hom, ← OplaxMonoidal.δ_natural_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, ih, Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]

/-- Inverse-intertwining form of `map_tensorPowMap_comp_mapTensorPowIso_hom`. -/
@[reassoc]
theorem mapTensorPowIso_inv_comp_map_tensorPowMap (F : C ⥤ D) [F.Monoidal] {X Y : C}
    (f : X ⟶ Y) (N : ℕ) :
    (mapTensorPowIso F X N).inv ≫ F.map (TauCeti.tensorPowMap f N) =
      TauCeti.tensorPowMap (F.map f) N ≫ (mapTensorPowIso F Y N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact map_tensorPowMap_comp_mapTensorPowIso_hom F f N

/-- Explicit conjugation formula for `F.map (TauCeti.tensorPowMap f N)`. -/
theorem map_tensorPowMap (F : C ⥤ D) [F.Monoidal] {X Y : C} (f : X ⟶ Y) (N : ℕ) :
    F.map (TauCeti.tensorPowMap f N) =
      (mapTensorPowIso F X N).hom ≫ TauCeti.tensorPowMap (F.map f) N ≫
        (mapTensorPowIso F Y N).inv := by
  rw [← map_tensorPowMap_comp_mapTensorPowIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

end StrongMonoidal

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

private theorem adjBraidingSwapHom_comp_mapTensorPowIso_inv (F : C ⥤ D) [F.Braided] (X : C) :
    ∀ (N : ℕ) (i : Fin (N - 1)),
      TauCeti.adjBraidingSwapHom (F.obj X) N i ≫ (mapTensorPowIso F X N).inv =
        (mapTensorPowIso F X N).inv ≫ F.map (TauCeti.adjBraidingSwapHom X N i)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => Fin.cases
      (by
        let M := TauCeti.tensorPow X m
        let M' := TauCeti.tensorPow (F.obj X) m
        let φ : M' ⟶ F.obj M := (mapTensorPowIso F X m).inv
        rw [TauCeti.adjBraidingSwapHom_zero, TauCeti.adjBraidingSwapHom_zero,
          mapTensorPowIso_succ_inv, mapTensorPowIso_succ_inv,
          MonoidalCategory.whiskerLeft_comp]
        have hcomm : ((α_ (F.obj X) (F.obj X) M').inv ≫ (β_ (F.obj X) (F.obj X)).hom ▷ M' ≫
            (α_ (F.obj X) (F.obj X) M').hom) ≫ F.obj X ◁ (F.obj X ◁ φ) =
            F.obj X ◁ (F.obj X ◁ φ) ≫ (α_ (F.obj X) (F.obj X) (F.obj M)).inv ≫
              (β_ (F.obj X) (F.obj X)).hom ▷ F.obj M ≫
                (α_ (F.obj X) (F.obj X) (F.obj M)).hom := by
          rw [Category.assoc, Category.assoc, ← MonoidalCategory.associator_naturality_right,
            ← whisker_exchange_assoc, ← MonoidalCategory.associator_inv_naturality_right_assoc]
        have hassoc_inv :
            (α_ (F.obj X) (F.obj X) (F.obj M)).inv ≫ LaxMonoidal.μ F X X ▷ F.obj M ≫
              LaxMonoidal.μ F (X ⊗ X) M =
            F.obj X ◁ LaxMonoidal.μ F X M ≫ LaxMonoidal.μ F X (X ⊗ M) ≫
              F.map (α_ X X M).inv := by
          rw [Iso.inv_comp_eq, ← LaxMonoidal.associativity_assoc, ← F.map_comp,
            Iso.hom_inv_id, F.map_id, Category.comp_id]
        calc
          ((α_ (F.obj X) (F.obj X) M').inv ≫ (β_ (F.obj X) (F.obj X)).hom ▷ M' ≫
              (α_ (F.obj X) (F.obj X) M').hom) ≫
              (F.obj X ◁ (F.obj X ◁ φ) ≫ F.obj X ◁ LaxMonoidal.μ F X M) ≫
                LaxMonoidal.μ F X (X ⊗ M)
            = F.obj X ◁ (F.obj X ◁ φ) ≫ (α_ (F.obj X) (F.obj X) (F.obj M)).inv ≫
                (β_ (F.obj X) (F.obj X)).hom ▷ F.obj M ≫
                  ((α_ (F.obj X) (F.obj X) (F.obj M)).hom ≫ F.obj X ◁ LaxMonoidal.μ F X M ≫
                    LaxMonoidal.μ F X (X ⊗ M)) := by
              simp only [Category.assoc] at hcomm ⊢
              rw [reassoc_of% hcomm]
          _ = F.obj X ◁ (F.obj X ◁ φ) ≫ (α_ (F.obj X) (F.obj X) (F.obj M)).inv ≫
                ((β_ (F.obj X) (F.obj X)).hom ▷ F.obj M ≫ LaxMonoidal.μ F X X ▷ F.obj M) ≫
                  LaxMonoidal.μ F (X ⊗ X) M ≫ F.map (α_ X X M).hom := by
              rw [← LaxMonoidal.associativity]
              simp only [Category.assoc]
          _ = F.obj X ◁ (F.obj X ◁ φ) ≫ (α_ (F.obj X) (F.obj X) (F.obj M)).inv ≫
                LaxMonoidal.μ F X X ▷ F.obj M ≫
                  (F.map (β_ X X).hom ▷ F.obj M ≫ LaxMonoidal.μ F (X ⊗ X) M) ≫
                    F.map (α_ X X M).hom := by
              rw [← comp_whiskerRight, ← LaxBraided.braided, comp_whiskerRight]
              simp only [Category.assoc]
          _ = F.obj X ◁ (F.obj X ◁ φ) ≫
                ((α_ (F.obj X) (F.obj X) (F.obj M)).inv ≫ LaxMonoidal.μ F X X ▷ F.obj M ≫
                  LaxMonoidal.μ F (X ⊗ X) M) ≫
                F.map ((β_ X X).hom ▷ M) ≫ F.map (α_ X X M).hom := by
              rw [LaxMonoidal.μ_natural_left]
              simp only [Category.assoc]
          _ = ((F.obj X ◁ F.obj X ◁ φ ≫ F.obj X ◁ LaxMonoidal.μ F X M) ≫
                LaxMonoidal.μ F X (X ⊗ M)) ≫
                  F.map ((α_ X X M).inv ≫ (β_ X X).hom ▷ M ≫ (α_ X X M).hom) := by
              rw [hassoc_inv]
              simp only [Category.assoc, F.map_comp])
      (fun j ↦ by
        rw [TauCeti.adjBraidingSwapHom_succ, TauCeti.adjBraidingSwapHom_succ,
          mapTensorPowIso_succ_inv, ← MonoidalCategory.whiskerLeft_comp_assoc,
          adjBraidingSwapHom_comp_mapTensorPowIso_inv F X (m + 1) j,
          MonoidalCategory.whiskerLeft_comp_assoc, LaxMonoidal.μ_natural_right,
          Category.assoc]) i

/-- Any braided strong monoidal functor between symmetric monoidal categories intertwines the
symmetric-group action `TauCeti.tensorPowPerm` via `mapTensorPowIso`. -/
@[reassoc]
theorem map_tensorPowPerm_comp_mapTensorPowIso_hom (F : C ⥤ D) [F.Braided] (X : C)
    (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    F.map (TauCeti.tensorPowPerm X N σ) ≫ (mapTensorPowIso F X N).hom =
      (mapTensorPowIso F X N).hom ≫ TauCeti.tensorPowPerm (F.obj X) N σ := by
  have hinv : TauCeti.tensorPowPerm (F.obj X) N σ ≫ (mapTensorPowIso F X N).inv =
      (mapTensorPowIso F X N).inv ≫ F.map (TauCeti.tensorPowPerm X N σ) :=
    (TauCeti.permCoxeterSystem N).simple_induction
      (p := fun τ ↦ TauCeti.tensorPowPerm (F.obj X) N τ ≫ (mapTensorPowIso F X N).inv =
        (mapTensorPowIso F X N).inv ≫ F.map (TauCeti.tensorPowPerm X N τ)) σ
      (fun i ↦ by
        rw [TauCeti.permCoxeterSystem_simple, TauCeti.tensorPowPerm_transposition,
          TauCeti.tensorPowPerm_transposition]
        exact adjBraidingSwapHom_comp_mapTensorPowIso_inv F X N i)
      (by simp)
      (fun _ _ h₁ h₂ ↦ by
        rw [TauCeti.tensorPowPerm_mul, TauCeti.tensorPowPerm_mul, F.map_comp,
          Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc])
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact hinv.symm

/-- Inverse-intertwining form of `map_tensorPowPerm_comp_mapTensorPowIso_hom`. -/
@[reassoc]
theorem mapTensorPowIso_inv_comp_map_tensorPowPerm (F : C ⥤ D) [F.Braided] (X : C)
    (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (mapTensorPowIso F X N).inv ≫ F.map (TauCeti.tensorPowPerm X N σ) =
      TauCeti.tensorPowPerm (F.obj X) N σ ≫ (mapTensorPowIso F X N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact map_tensorPowPerm_comp_mapTensorPowIso_hom F X N σ

/-- Explicit conjugation formula for `F.map (TauCeti.tensorPowPerm X N σ)` along a braided strong
monoidal functor `F`. -/
theorem map_tensorPowPerm (F : C ⥤ D) [F.Braided] (X : C) (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    F.map (TauCeti.tensorPowPerm X N σ) =
      (mapTensorPowIso F X N).hom ≫ TauCeti.tensorPowPerm (F.obj X) N σ ≫
        (mapTensorPowIso F X N).inv := by
  rw [← map_tensorPowPerm_comp_mapTensorPowIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

end Braided

end CategoryTheory.Functor.Monoidal

/-! ### 2. Normalized Antisymmetrizer (`CategoryTheory.antisymmetrizerLinear`) -/

namespace CategoryTheory

section AntisymmetrizerLinear

/-- The normalized alternating projector
`(N.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • tensorPowPerm X N σ`
on `TauCeti.tensorPow X N` in a `k`-linear symmetric monoidal category over a characteristic-zero
field `k`. -/
noncomputable def antisymmetrizerLinear (k : Type*) [Field k] [CharZero k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] (X : C) (N : ℕ) :
    TauCeti.tensorPow X N ⟶ TauCeti.tensorPow X N :=
  (((Units.mk0 (N.factorial : k) (Nat.cast_ne_zero.mpr N.factorial_ne_zero))⁻¹ : kˣ) : k) •
    ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm X N σ

variable (k : Type*) [Field k] [CharZero k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- Unfolding formula for `antisymmetrizerLinear`. -/
theorem antisymmetrizerLinear_def (X : C) (N : ℕ) :
    antisymmetrizerLinear k X N =
      (N.factorial : k)⁻¹ •
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm X N σ := by
  simp [antisymmetrizerLinear]

/-- Over `ℚ`, `antisymmetrizerLinear ℚ` agrees with `TauCeti.antisymmetrizer`. -/
@[simp, grind =]
theorem antisymmetrizerLinear_rat {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℚ D]
    [MonoidalCategory D] [SymmetricCategory D] (X : D) (N : ℕ) :
    antisymmetrizerLinear ℚ X N = TauCeti.antisymmetrizer X N := by
  rw [antisymmetrizerLinear_def, TauCeti.antisymmetrizer_def]

/-- In degree `0`, `antisymmetrizerLinear k X 0` is the identity of `𝟙_ C`. -/
@[simp, grind =]
theorem antisymmetrizerLinear_zero (X : C) : antisymmetrizerLinear k X 0 = 𝟙 (𝟙_ C) := by
  simp [antisymmetrizerLinear_def]

/-- In degree `1`, `antisymmetrizerLinear k X 1` is the identity of `TauCeti.tensorPow X 1`. -/
@[simp, grind =]
theorem antisymmetrizerLinear_one (X : C) :
    antisymmetrizerLinear k X 1 = 𝟙 (TauCeti.tensorPow X 1) := by
  simp [antisymmetrizerLinear_def, Finset.univ_unique]

/-- Left composition of `antisymmetrizerLinear k X N` with `TauCeti.tensorPowPerm X N τ` multiplies
by `Equiv.Perm.sign τ`. -/
@[reassoc (attr := simp)]
theorem tensorPowPerm_comp_antisymmetrizerLinear (X : C) (N : ℕ) (τ : Equiv.Perm (Fin N)) :
    TauCeti.tensorPowPerm X N τ ≫ antisymmetrizerLinear k X N =
      (Equiv.Perm.sign τ : ℤ) • antisymmetrizerLinear k X N := by
  rw [antisymmetrizerLinear_def, Linear.comp_smul, Preadditive.comp_sum,
    smul_comm (Equiv.Perm.sign τ : ℤ) (N.factorial : k)⁻¹]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv
    { toFun := (· * τ)
      invFun := (· * τ⁻¹)
      left_inv := fun σ ↦ by simp
      right_inv := fun σ ↦ by simp } _ _ fun σ ↦ ?_
  dsimp only [Equiv.coe_fn_mk]
  rw [Preadditive.comp_zsmul, ← TauCeti.tensorPowPerm_mul, ← mul_zsmul,
    ← Units.val_mul, map_mul, mul_comm (Equiv.Perm.sign σ) (Equiv.Perm.sign τ),
    ← mul_assoc, Int.units_mul_self, one_mul]

/-- Right composition of `antisymmetrizerLinear k X N` with `TauCeti.tensorPowPerm X N τ` multiplies
by `Equiv.Perm.sign τ`. -/
@[reassoc (attr := simp)]
theorem antisymmetrizerLinear_comp_tensorPowPerm (X : C) (N : ℕ) (τ : Equiv.Perm (Fin N)) :
    antisymmetrizerLinear k X N ≫ TauCeti.tensorPowPerm X N τ =
      (Equiv.Perm.sign τ : ℤ) • antisymmetrizerLinear k X N := by
  rw [antisymmetrizerLinear_def, Linear.smul_comp, Preadditive.sum_comp,
    smul_comm (Equiv.Perm.sign τ : ℤ) (N.factorial : k)⁻¹]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv
    { toFun := (τ * ·)
      invFun := (τ⁻¹ * ·)
      left_inv := fun σ ↦ by simp
      right_inv := fun σ ↦ by simp } _ _ fun σ ↦ ?_
  dsimp only [Equiv.coe_fn_mk]
  rw [Preadditive.zsmul_comp, ← TauCeti.tensorPowPerm_mul, ← mul_zsmul,
    ← Units.val_mul, map_mul, ← mul_assoc, Int.units_mul_self, one_mul]

/-- `antisymmetrizerLinear k X N` is an idempotent projector on `TauCeti.tensorPow X N`. -/
@[reassoc (attr := simp)]
theorem antisymmetrizerLinear_idem (X : C) (N : ℕ) :
    antisymmetrizerLinear k X N ≫ antisymmetrizerLinear k X N = antisymmetrizerLinear k X N := by
  have hcard : (N.factorial : k)⁻¹ • (Fintype.card (Equiv.Perm (Fin N)) : ℕ) •
      antisymmetrizerLinear k X N = antisymmetrizerLinear k X N := by
    rw [Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero), one_smul]
  calc
    antisymmetrizerLinear k X N ≫ antisymmetrizerLinear k X N
      = (N.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm X N σ) ≫
            antisymmetrizerLinear k X N := by
          rw [antisymmetrizerLinear_def, Linear.smul_comp, Preadditive.sum_comp]
    _ = (N.factorial : k)⁻¹ • ∑ _σ : Equiv.Perm (Fin N), antisymmetrizerLinear k X N := by
          congr 1
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Preadditive.zsmul_comp, tensorPowPerm_comp_antisymmetrizerLinear, ← mul_zsmul,
            ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
    _ = antisymmetrizerLinear k X N := by
          rw [Finset.sum_const, Finset.card_univ, hcard]

/-- `antisymmetrizerLinear` is natural with respect to `TauCeti.tensorPowMap`. -/
@[reassoc]
theorem tensorPowMap_comp_antisymmetrizerLinear {X Y : C} (f : X ⟶ Y) (N : ℕ) :
    TauCeti.tensorPowMap f N ≫ antisymmetrizerLinear k Y N =
      antisymmetrizerLinear k X N ≫ TauCeti.tensorPowMap f N := by
  rw [antisymmetrizerLinear_def, antisymmetrizerLinear_def, Linear.comp_smul, Linear.smul_comp,
    Preadditive.comp_sum, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, TauCeti.tensorPowMap_comp_tensorPowPerm]

/-- On the monoidal unit `𝟙_ C`, `antisymmetrizerLinear k (𝟙_ C) N = 0` for every `2 ≤ N`. -/
@[simp]
theorem antisymmetrizerLinear_tensorUnit {N : ℕ} (hN : 2 ≤ N) :
    antisymmetrizerLinear k (𝟙_ C) N = 0 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let τ : Equiv.Perm (Fin N) := Equiv.swap i₀ i₁
  have h := tensorPowPerm_comp_antisymmetrizerLinear k (𝟙_ C) N τ
  rw [TauCeti.tensorPowPerm_tensorUnit, Category.id_comp, Equiv.Perm.sign_swap hne,
    Units.val_neg, Units.val_one, neg_one_zsmul] at h
  have htwo : (2 : k) • antisymmetrizerLinear k (𝟙_ C) N = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp h]
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Vanishing of `antisymmetrizerLinear` passes to categorical retracts. -/
theorem Retract.antisymmetrizerLinear_eq_zero {Y X : C} (r : Retract Y X) {N : ℕ}
    (h : antisymmetrizerLinear k X N = 0) : antisymmetrizerLinear k Y N = 0 := by
  calc
    antisymmetrizerLinear k Y N
      = antisymmetrizerLinear k Y N ≫ TauCeti.tensorPowMap (r.i ≫ r.r) N := by
          rw [r.retract, TauCeti.tensorPowMap_id, Category.comp_id]
    _ = TauCeti.tensorPowMap r.i N ≫ antisymmetrizerLinear k X N ≫
          TauCeti.tensorPowMap r.r N := by
          rw [TauCeti.tensorPowMap_comp, ← Category.assoc,
            ← tensorPowMap_comp_antisymmetrizerLinear, Category.assoc]
    _ = 0 := by rw [h, zero_comp, comp_zero]

section FunctorTransport

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [SymmetricCategory D]

/-- Any `k`-linear braided strong monoidal functor `F : C ⥤ D` intertwines
`antisymmetrizerLinear` via `Functor.Monoidal.mapTensorPowIso`. -/
@[reassoc]
theorem map_antisymmetrizerLinear_comp_mapTensorPowIso_hom (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.Braided] (X : C) (N : ℕ) :
    F.map (antisymmetrizerLinear k X N) ≫ (Functor.Monoidal.mapTensorPowIso F X N).hom =
      (Functor.Monoidal.mapTensorPowIso F X N).hom ≫ antisymmetrizerLinear k (F.obj X) N := by
  rw [antisymmetrizerLinear_def, antisymmetrizerLinear_def, Functor.map_smul, F.map_sum,
    Linear.smul_comp, Linear.comp_smul, Preadditive.sum_comp, Preadditive.comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [F.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Functor.Monoidal.map_tensorPowPerm_comp_mapTensorPowIso_hom]

/-- Inverse-intertwining form of `map_antisymmetrizerLinear_comp_mapTensorPowIso_hom`. -/
@[reassoc]
theorem mapTensorPowIso_inv_comp_map_antisymmetrizerLinear (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.Braided] (X : C) (N : ℕ) :
    (Functor.Monoidal.mapTensorPowIso F X N).inv ≫ F.map (antisymmetrizerLinear k X N) =
      antisymmetrizerLinear k (F.obj X) N ≫ (Functor.Monoidal.mapTensorPowIso F X N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact map_antisymmetrizerLinear_comp_mapTensorPowIso_hom k F X N

/-- Explicit conjugation formula for `F.map (antisymmetrizerLinear k X N)` along a `k`-linear
braided strong monoidal functor `F`. -/
theorem map_antisymmetrizerLinear (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    (X : C) (N : ℕ) :
    F.map (antisymmetrizerLinear k X N) =
      (Functor.Monoidal.mapTensorPowIso F X N).hom ≫ antisymmetrizerLinear k (F.obj X) N ≫
        (Functor.Monoidal.mapTensorPowIso F X N).inv := by
  rw [← map_antisymmetrizerLinear_comp_mapTensorPowIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

end FunctorTransport

section Monotonicity

variable [MonoidalPreadditive C]

private theorem decomposeFin_symm_eq_swap_mul_permShiftSucc {m : ℕ}
    (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.decomposeFin.symm (p, τ) = Equiv.swap 0 p * TauCeti.permShiftSucc τ := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- If `antisymmetrizerLinear k X M = 0`, then `antisymmetrizerLinear k X (M + 1) = 0`. -/
theorem antisymmetrizerLinear_succ_eq_zero {X : C} {M : ℕ}
    (hM : antisymmetrizerLinear k X M = 0) :
    antisymmetrizerLinear k X (M + 1) = 0 := by
  have hsum : ∑ τ : Equiv.Perm (Fin M),
      (Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X M τ = 0 := by
    have hmul := congrArg ((M.factorial : k) • ·) hM
    rwa [antisymmetrizerLinear_def, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr M.factorial_ne_zero), one_smul, smul_zero] at hmul
  rw [antisymmetrizerLinear_def]
  have hbig : ∑ σ : Equiv.Perm (Fin (M + 1)),
      (Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm X (M + 1) σ = 0 := by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hinner : ∀ τ : Equiv.Perm (Fin M),
        (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p, τ)) : ℤ) •
            TauCeti.tensorPowPerm X (M + 1) (Equiv.Perm.decomposeFin.symm (p, τ)) =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin (M + 1)) p) : ℤ) •
            (((tensorLeft X).map ((Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X M τ)) ≫
              TauCeti.tensorPowPerm X (M + 1) (Equiv.swap 0 p)) := fun τ ↦ by
      rw [decomposeFin_symm_eq_swap_mul_permShiftSucc, map_mul, TauCeti.sign_permShiftSucc,
        Units.val_mul, mul_zsmul, TauCeti.tensorPowPerm_mul, TauCeti.tensorPowPerm_permShiftSucc,
        Functor.map_zsmul, Preadditive.zsmul_comp]
      rfl
    simp only [hinner, ← Finset.smul_sum, ← Preadditive.sum_comp, ← (tensorLeft X).map_sum,
      hsum, (tensorLeft X).map_zero, zero_comp, smul_zero]
  rw [hbig, smul_zero]

/-- Vanishing of `antisymmetrizerLinear` propagates upward in degree. -/
theorem antisymmetrizerLinear_eq_zero_of_le {X : C} {M N : ℕ} (hMN : M ≤ N)
    (hM : antisymmetrizerLinear k X M = 0) : antisymmetrizerLinear k X N = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  clear hMN
  induction d with
  | zero => simpa using hM
  | succ d ih => exact antisymmetrizerLinear_succ_eq_zero k ih

end Monotonicity

end AntisymmetrizerLinear

/-! ### 3. Categorical Exterior Power (`CategoryTheory.exteriorPowerObj`) -/

section ExteriorPowerObj

/-- The `N`-th categorical exterior power $\Lambda^N X$ of an object `X` in a `k`-linear symmetric
monoidal abelian category over a characteristic-zero field `k`, defined as the categorical image
`Limits.image (antisymmetrizerLinear k X N)`. -/
@[expose] noncomputable def exteriorPowerObj (k : Type*) [Field k] [CharZero k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] (X : C) (N : ℕ) : C :=
  Limits.image (antisymmetrizerLinear k X N)

variable (k : Type*) [Field k] [CharZero k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- Unfolding formula for `exteriorPowerObj`. -/
theorem exteriorPowerObj_def (X : C) (N : ℕ) :
    exteriorPowerObj k X N = Limits.image (antisymmetrizerLinear k X N) :=
  (rfl)

/-- Canonical split monomorphism `exteriorPowerObj k X N ⟶ TauCeti.tensorPow X N` from the
categorical exterior power into the `N`-th tensor power. -/
@[expose] noncomputable def exteriorPowerObjι (X : C) (N : ℕ) :
    exteriorPowerObj k X N ⟶ TauCeti.tensorPow X N :=
  Limits.image.ι (antisymmetrizerLinear k X N)

/-- Unfolding formula for `exteriorPowerObjι`. -/
theorem exteriorPowerObjι_def (X : C) (N : ℕ) :
    exteriorPowerObjι k X N = Limits.image.ι (antisymmetrizerLinear k X N) :=
  (rfl)

instance (X : C) (N : ℕ) : Mono (exteriorPowerObjι k X N) :=
  inferInstanceAs (Mono (Limits.image.ι (antisymmetrizerLinear k X N)))

/-- Canonical split epimorphism `TauCeti.tensorPow X N ⟶ exteriorPowerObj k X N` from the `N`-th
tensor power onto the categorical exterior power. -/
@[expose] noncomputable def exteriorPowerObjπ (X : C) (N : ℕ) :
    TauCeti.tensorPow X N ⟶ exteriorPowerObj k X N :=
  Limits.factorThruImage (antisymmetrizerLinear k X N)

/-- Unfolding formula for `exteriorPowerObjπ`. -/
theorem exteriorPowerObjπ_def (X : C) (N : ℕ) :
    exteriorPowerObjπ k X N = Limits.factorThruImage (antisymmetrizerLinear k X N) :=
  (rfl)

instance (X : C) (N : ℕ) : Epi (exteriorPowerObjπ k X N) :=
  inferInstanceAs (Epi (Limits.factorThruImage (antisymmetrizerLinear k X N)))

/-- `exteriorPowerObjπ` followed by `exteriorPowerObjι` factors `antisymmetrizerLinear k X N`. -/
@[reassoc (attr := simp)]
theorem exteriorPowerObjπ_comp_ι (X : C) (N : ℕ) :
    exteriorPowerObjπ k X N ≫ exteriorPowerObjι k X N = antisymmetrizerLinear k X N :=
  Limits.image.fac (antisymmetrizerLinear k X N)

/-- The canonical monomorphism `exteriorPowerObjι k X N` is fixed on the right by the idempotent
`antisymmetrizerLinear k X N`. -/
@[reassoc (attr := simp)]
theorem exteriorPowerObjι_comp_antisymmetrizerLinear (X : C) (N : ℕ) :
    exteriorPowerObjι k X N ≫ antisymmetrizerLinear k X N = exteriorPowerObjι k X N := by
  apply (cancel_epi (exteriorPowerObjπ k X N)).mp
  rw [exteriorPowerObjπ_comp_ι_assoc, antisymmetrizerLinear_idem, exteriorPowerObjπ_comp_ι]

/-- The canonical epimorphism `exteriorPowerObjπ k X N` absorbs `antisymmetrizerLinear k X N` on
the left. -/
@[reassoc (attr := simp)]
theorem antisymmetrizerLinear_comp_exteriorPowerObjπ (X : C) (N : ℕ) :
    antisymmetrizerLinear k X N ≫ exteriorPowerObjπ k X N = exteriorPowerObjπ k X N := by
  apply (cancel_mono (exteriorPowerObjι k X N)).mp
  rw [Category.assoc, exteriorPowerObjπ_comp_ι, antisymmetrizerLinear_idem]

/-- Because `antisymmetrizerLinear k X N` is idempotent, `exteriorPowerObjι` followed by
`exteriorPowerObjπ` is the identity on `exteriorPowerObj k X N`. -/
@[reassoc (attr := simp)]
theorem exteriorPowerObjι_comp_π (X : C) (N : ℕ) :
    exteriorPowerObjι k X N ≫ exteriorPowerObjπ k X N = 𝟙 (exteriorPowerObj k X N) := by
  apply (cancel_mono (exteriorPowerObjι k X N)).mp
  rw [Category.assoc, exteriorPowerObjπ_comp_ι, exteriorPowerObjι_comp_antisymmetrizerLinear,
    Category.id_comp]

/-- `exteriorPowerObj k X N` is canonically a retract of `TauCeti.tensorPow X N`. -/
noncomputable def exteriorPowerObjRetract (X : C) (N : ℕ) :
    Retract (exteriorPowerObj k X N) (TauCeti.tensorPow X N) where
  i := exteriorPowerObjι k X N
  r := exteriorPowerObjπ k X N
  retract := exteriorPowerObjι_comp_π k X N

/-- Vanishing of `exteriorPowerObj k X N` is equivalent to vanishing of the normalized
antisymmetrizer `antisymmetrizerLinear k X N`. -/
theorem isZero_exteriorPowerObj_iff (X : C) (N : ℕ) :
    IsZero (exteriorPowerObj k X N) ↔ antisymmetrizerLinear k X N = 0 := by
  constructor
  · intro hZ
    rw [← exteriorPowerObjπ_comp_ι k X N, hZ.eq_of_tgt (exteriorPowerObjπ k X N) 0, zero_comp]
  · intro h0
    rw [IsZero.iff_id_eq_zero, ← exteriorPowerObjι_comp_π k X N]
    have hfac : exteriorPowerObjπ k X N = 0 :=
      (cancel_mono (exteriorPowerObjι k X N)).mp (by rw [exteriorPowerObjπ_comp_ι, h0, zero_comp])
    rw [hfac, comp_zero]

/-- Canonical isomorphism $\Lambda^0 X \cong \mathbb{1}$ in degree `0`. -/
noncomputable def exteriorPowerObjZeroIso (X : C) : exteriorPowerObj k X 0 ≅ 𝟙_ C where
  hom := exteriorPowerObjι k X 0
  inv := exteriorPowerObjπ k X 0
  hom_inv_id := exteriorPowerObjι_comp_π k X 0
  inv_hom_id := by rw [exteriorPowerObjπ_comp_ι, antisymmetrizerLinear_zero]

/-- Forward morphism of `exteriorPowerObjZeroIso`. -/
@[simp, grind =]
theorem exteriorPowerObjZeroIso_hom (X : C) :
    (exteriorPowerObjZeroIso k X).hom = exteriorPowerObjι k X 0 :=
  (rfl)

/-- Inverse morphism of `exteriorPowerObjZeroIso`. -/
@[simp, grind =]
theorem exteriorPowerObjZeroIso_inv (X : C) :
    (exteriorPowerObjZeroIso k X).inv = exteriorPowerObjπ k X 0 :=
  (rfl)

/-- Vanishing of $\Lambda^0 X$ is equivalent to vanishing of the monoidal unit `𝟙_ C`. -/
@[simp, grind =]
theorem isZero_exteriorPowerObj_zero_iff (X : C) :
    IsZero (exteriorPowerObj k X 0) ↔ IsZero (𝟙_ C) :=
  (exteriorPowerObjZeroIso k X).isZero_iff

/-- Whenever the monoidal unit `𝟙_ C` is nonzero, $\Lambda^0 X$ is nonzero for every object `X`. -/
theorem not_isZero_exteriorPowerObj_zero (X : C) (h : ¬ IsZero (𝟙_ C)) :
    ¬ IsZero (exteriorPowerObj k X 0) :=
  mt (isZero_exteriorPowerObj_zero_iff k X).mp h

/-- Canonical isomorphism $\Lambda^1 X \cong X$ in degree `1`. -/
noncomputable def exteriorPowerObjOneIso (X : C) : exteriorPowerObj k X 1 ≅ X :=
  { hom := exteriorPowerObjι k X 1
    inv := exteriorPowerObjπ k X 1
    hom_inv_id := exteriorPowerObjι_comp_π k X 1
    inv_hom_id := by rw [exteriorPowerObjπ_comp_ι, antisymmetrizerLinear_one] } ≪≫ ρ_ X

/-- Forward morphism of `exteriorPowerObjOneIso`. -/
@[simp, grind =]
theorem exteriorPowerObjOneIso_hom (X : C) :
    (exteriorPowerObjOneIso k X).hom = exteriorPowerObjι k X 1 ≫ (ρ_ X).hom :=
  (rfl)

/-- Inverse morphism of `exteriorPowerObjOneIso`. -/
@[simp, grind =]
theorem exteriorPowerObjOneIso_inv (X : C) :
    (exteriorPowerObjOneIso k X).inv = (ρ_ X).inv ≫ exteriorPowerObjπ k X 1 :=
  (rfl)

/-- Vanishing of $\Lambda^1 X$ is equivalent to vanishing of `X`. -/
@[simp, grind =]
theorem isZero_exteriorPowerObj_one_iff (X : C) :
    IsZero (exteriorPowerObj k X 1) ↔ IsZero X :=
  (exteriorPowerObjOneIso k X).isZero_iff

/-- On the monoidal unit `𝟙_ C`, $\Lambda^N \mathbb{1} = 0$ for all `2 ≤ N`. -/
@[simp]
theorem isZero_exteriorPowerObj_tensorUnit {N : ℕ} (hN : 2 ≤ N) :
    IsZero (exteriorPowerObj k (𝟙_ C) N) :=
  (isZero_exteriorPowerObj_iff k (𝟙_ C) N).mpr (antisymmetrizerLinear_tensorUnit k hN)

/-- Functorial action $\Lambda^N f : \Lambda^N X \to \Lambda^N Y$ of a morphism `f : X ⟶ Y` on
categorical exterior powers. -/
noncomputable def exteriorPowerObjMap {X Y : C} (f : X ⟶ Y) (N : ℕ) :
    exteriorPowerObj k X N ⟶ exteriorPowerObj k Y N :=
  exteriorPowerObjι k X N ≫ TauCeti.tensorPowMap f N ≫ exteriorPowerObjπ k Y N

/-- Unfolding formula for `exteriorPowerObjMap`. -/
theorem exteriorPowerObjMap_def {X Y : C} (f : X ⟶ Y) (N : ℕ) :
    exteriorPowerObjMap k f N =
      exteriorPowerObjι k X N ≫ TauCeti.tensorPowMap f N ≫ exteriorPowerObjπ k Y N :=
  (rfl)

/-- `exteriorPowerObjMap` intertwines the canonical monomorphisms `exteriorPowerObjι`. -/
@[reassoc (attr := simp)]
theorem exteriorPowerObjMap_comp_ι {X Y : C} (f : X ⟶ Y) (N : ℕ) :
    exteriorPowerObjMap k f N ≫ exteriorPowerObjι k Y N =
      exteriorPowerObjι k X N ≫ TauCeti.tensorPowMap f N := by
  rw [exteriorPowerObjMap_def, Category.assoc, Category.assoc, exteriorPowerObjπ_comp_ι,
    tensorPowMap_comp_antisymmetrizerLinear, exteriorPowerObjι_comp_antisymmetrizerLinear_assoc]

/-- `exteriorPowerObjMap` intertwines the canonical epimorphisms `exteriorPowerObjπ`. -/
@[reassoc (attr := simp)]
theorem exteriorPowerObjπ_comp_map {X Y : C} (f : X ⟶ Y) (N : ℕ) :
    exteriorPowerObjπ k X N ≫ exteriorPowerObjMap k f N =
      TauCeti.tensorPowMap f N ≫ exteriorPowerObjπ k Y N := by
  rw [exteriorPowerObjMap_def, exteriorPowerObjπ_comp_ι_assoc,
    ← tensorPowMap_comp_antisymmetrizerLinear_assoc, antisymmetrizerLinear_comp_exteriorPowerObjπ]

/-- `exteriorPowerObjMap` sends identities to identities. -/
@[simp, grind =]
theorem exteriorPowerObjMap_id (X : C) (N : ℕ) :
    exteriorPowerObjMap k (𝟙 X) N = 𝟙 (exteriorPowerObj k X N) := by
  simp [exteriorPowerObjMap_def]

/-- `exteriorPowerObjMap` preserves composition of morphisms. -/
@[reassoc, simp]
theorem exteriorPowerObjMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (N : ℕ) :
    exteriorPowerObjMap k (f ≫ g) N =
      exteriorPowerObjMap k f N ≫ exteriorPowerObjMap k g N := by
  rw [exteriorPowerObjMap_def k f, Category.assoc, Category.assoc, exteriorPowerObjπ_comp_map,
    ← Category.assoc (TauCeti.tensorPowMap f N), ← TauCeti.tensorPowMap_comp,
    ← exteriorPowerObjMap_def]

/-- Isomorphism $\Lambda^N X \cong \Lambda^N Y$ induced by an isomorphism `e : X ≅ Y`. -/
noncomputable def exteriorPowerObjMapIso {X Y : C} (e : X ≅ Y) (N : ℕ) :
    exteriorPowerObj k X N ≅ exteriorPowerObj k Y N where
  hom := exteriorPowerObjMap k e.hom N
  inv := exteriorPowerObjMap k e.inv N
  hom_inv_id := by rw [← exteriorPowerObjMap_comp, e.hom_inv_id, exteriorPowerObjMap_id]
  inv_hom_id := by rw [← exteriorPowerObjMap_comp, e.inv_hom_id, exteriorPowerObjMap_id]

/-- Unfolding formula for `exteriorPowerObjMapIso`. -/
theorem exteriorPowerObjMapIso_def {X Y : C} (e : X ≅ Y) (N : ℕ) :
    exteriorPowerObjMapIso k e N =
      { hom := exteriorPowerObjMap k e.hom N
        inv := exteriorPowerObjMap k e.inv N
        hom_inv_id := by rw [← exteriorPowerObjMap_comp, e.hom_inv_id, exteriorPowerObjMap_id]
        inv_hom_id := by rw [← exteriorPowerObjMap_comp, e.inv_hom_id, exteriorPowerObjMap_id] } :=
  (rfl)

/-- Forward morphism of `exteriorPowerObjMapIso`. -/
@[simp, grind =]
theorem exteriorPowerObjMapIso_hom {X Y : C} (e : X ≅ Y) (N : ℕ) :
    (exteriorPowerObjMapIso k e N).hom = exteriorPowerObjMap k e.hom N :=
  (rfl)

/-- Inverse morphism of `exteriorPowerObjMapIso`. -/
@[simp, grind =]
theorem exteriorPowerObjMapIso_inv {X Y : C} (e : X ≅ Y) (N : ℕ) :
    (exteriorPowerObjMapIso k e N).inv = exteriorPowerObjMap k e.inv N :=
  (rfl)

/-- Isomorphic objects have equivalent exterior-power vanishing in every degree `N`. -/
theorem isZero_exteriorPowerObj_iff_of_iso {X Y : C} (e : X ≅ Y) (N : ℕ) :
    IsZero (exteriorPowerObj k X N) ↔ IsZero (exteriorPowerObj k Y N) :=
  (exteriorPowerObjMapIso k e N).isZero_iff

/-- Vanishing of `exteriorPowerObj` passes to categorical retracts. -/
theorem Retract.isZero_exteriorPowerObj {Y X : C} (r : Retract Y X) {N : ℕ}
    (h : IsZero (exteriorPowerObj k X N)) : IsZero (exteriorPowerObj k Y N) :=
  (isZero_exteriorPowerObj_iff k Y N).mpr <|
    r.antisymmetrizerLinear_eq_zero k ((isZero_exteriorPowerObj_iff k X N).mp h)

/-- Degreewise monotonicity of exterior-power vanishing: if $\Lambda^M X = 0$ and `M ≤ N`, then
$\Lambda^N X = 0$. -/
theorem isZero_exteriorPowerObj_of_le [MonoidalPreadditive C] {X : C} {M N : ℕ} (hMN : M ≤ N)
    (hM : IsZero (exteriorPowerObj k X M)) : IsZero (exteriorPowerObj k X N) :=
  (isZero_exteriorPowerObj_iff k X N).mpr <|
    antisymmetrizerLinear_eq_zero_of_le k hMN ((isZero_exteriorPowerObj_iff k X M).mp hM)

section FunctorPreservation

variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [SymmetricCategory D]

/-- Because `exteriorPowerObj` is the split image of an idempotent projector, every `k`-linear
braided strong monoidal functor `F : C ⥤ D` between abelian categories canonically preserves
categorical exterior powers (`F.obj (exteriorPowerObj k X N) ≅ exteriorPowerObj k (F.obj X) N`). -/
noncomputable def mapExteriorPowerObjIso (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    (X : C) (N : ℕ) :
    F.obj (exteriorPowerObj k X N) ≅ exteriorPowerObj k (F.obj X) N where
  hom := F.map (exteriorPowerObjι k X N) ≫
    (Functor.Monoidal.mapTensorPowIso F X N).hom ≫
      exteriorPowerObjπ k (F.obj X) N
  inv := exteriorPowerObjι k (F.obj X) N ≫
    (Functor.Monoidal.mapTensorPowIso F X N).inv ≫
      F.map (exteriorPowerObjπ k X N)
  hom_inv_id := by
    simp only [Category.assoc]
    rw [exteriorPowerObjπ_comp_ι_assoc,
      ← map_antisymmetrizerLinear_comp_mapTensorPowIso_hom_assoc, Iso.hom_inv_id_assoc,
      ← F.map_comp, ← F.map_comp, exteriorPowerObjι_comp_antisymmetrizerLinear_assoc,
      exteriorPowerObjι_comp_π, F.map_id]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, exteriorPowerObjπ_comp_ι,
      map_antisymmetrizerLinear_comp_mapTensorPowIso_hom_assoc,
      Iso.inv_hom_id_assoc, exteriorPowerObjι_comp_antisymmetrizerLinear_assoc,
      exteriorPowerObjι_comp_π]

/-- Forward morphism of `mapExteriorPowerObjIso`. -/
@[simp, grind =]
theorem mapExteriorPowerObjIso_hom (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    (X : C) (N : ℕ) :
    (mapExteriorPowerObjIso k F X N).hom =
      F.map (exteriorPowerObjι k X N) ≫
        (Functor.Monoidal.mapTensorPowIso F X N).hom ≫
          exteriorPowerObjπ k (F.obj X) N :=
  (rfl)

/-- Inverse morphism of `mapExteriorPowerObjIso`. -/
@[simp, grind =]
theorem mapExteriorPowerObjIso_inv (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    (X : C) (N : ℕ) :
    (mapExteriorPowerObjIso k F X N).inv =
      exteriorPowerObjι k (F.obj X) N ≫
        (Functor.Monoidal.mapTensorPowIso F X N).inv ≫
          F.map (exteriorPowerObjπ k X N) :=
  (rfl)

/-- Any `k`-linear braided strong monoidal functor `F : C ⥤ D` preserves vanishing of categorical
exterior powers. -/
theorem isZero_exteriorPowerObj_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    {X : C} {N : ℕ} (h : IsZero (exteriorPowerObj k X N)) :
    IsZero (exteriorPowerObj k (F.obj X) N) := by
  rw [isZero_exteriorPowerObj_iff] at h ⊢
  have hmap := map_antisymmetrizerLinear_comp_mapTensorPowIso_hom k F X N
  rw [h, F.map_zero, zero_comp] at hmap
  exact (cancel_epi (Functor.Monoidal.mapTensorPowIso F X N).hom).mp (by simpa using hmap.symm)

/-- Any faithful `k`-linear braided strong monoidal functor `F : C ⥤ D` both preserves and reflects
vanishing of categorical exterior powers. -/
theorem isZero_exteriorPowerObj_map_iff (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    [F.Faithful] (X : C) (N : ℕ) :
    IsZero (exteriorPowerObj k (F.obj X) N) ↔ IsZero (exteriorPowerObj k X N) := by
  refine ⟨fun hFX ↦ ?_, isZero_exteriorPowerObj_map k F⟩
  rw [isZero_exteriorPowerObj_iff] at hFX ⊢
  apply F.map_injective
  rw [map_antisymmetrizerLinear k F X N, hFX, zero_comp, comp_zero, F.map_zero]

end FunctorPreservation

end ExteriorPowerObj

end CategoryTheory

/-! ### 4. Concrete Rank Criterion in `FGModuleCat k`, `FDRep k G`, and `FGComoduleCat k H` -/

section ConcreteRank

namespace FGModuleCat

section ModuleHelpers

variable {k : Type u} [Field k]

private def pureTensorMod {M : Type u} [AddCommGroup M] [Module k M] :
    ∀ (n : ℕ), (Fin n → M) → (TauCeti.tensorPow (ModuleCat.of k M) n : ModuleCat.{u} k)
  | 0, _ => (1 : k)
  | n + 1, v => v 0 ⊗ₜ[k] pureTensorMod n (fun i ↦ v i.succ)

private noncomputable def evalTensorMod {M : Type u} [AddCommGroup M] [Module k M] :
    ∀ (n : ℕ), (Fin n → (M →ₗ[k] k)) →
      ((TauCeti.tensorPow (ModuleCat.of k M) n : ModuleCat.{u} k) →ₗ[k] k)
  | 0, _ => LinearMap.id
  | n + 1, φ => TensorProduct.lift ((φ 0).smulRight (evalTensorMod n (fun i ↦ φ i.succ)))

private theorem evalTensorMod_pureTensorMod {M : Type u} [AddCommGroup M] [Module k M] :
    ∀ (n : ℕ) (φ : Fin n → (M →ₗ[k] k)) (v : Fin n → M),
      evalTensorMod n φ (pureTensorMod n v) = ∏ i : Fin n, φ i (v i)
  | 0, _, _ => by simp [evalTensorMod, pureTensorMod]
  | n + 1, φ, v => by
      rw [evalTensorMod, pureTensorMod, TensorProduct.lift.tmul, LinearMap.smulRight_apply,
        LinearMap.smul_apply, smul_eq_mul, evalTensorMod_pureTensorMod n, Fin.prod_univ_succ]

private theorem adjBraidingSwapHom_pureTensorMod {M : Type u} [AddCommGroup M] [Module k M] :
    ∀ (n : ℕ) (i : Fin (n - 1)) (v : Fin n → M),
      (TauCeti.adjBraidingSwapHom (ModuleCat.of k M) n i).hom (pureTensorMod n v) =
        pureTensorMod n (v ∘ TauCeti.BraidGroup.transposition i)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | m + 2, i, v => Fin.cases
      (by
        rw [TauCeti.adjBraidingSwapHom_zero, ModuleCat.hom_comp, ModuleCat.hom_comp,
          LinearMap.comp_apply, LinearMap.comp_apply]
        dsimp only [pureTensorMod, Function.comp]
        rw [show TauCeti.BraidGroup.transposition (n := m + 2) (0 : Fin (m + 1)) =
            Equiv.swap 0 (Fin.succ 0) by
          rw [TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]; rfl,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          show (fun r : Fin m ↦
            v (Equiv.swap (0 : Fin (m + 2)) (Fin.succ 0) r.succ.succ)) =
            (fun r : Fin m ↦ v r.succ.succ) from funext fun r ↦
              congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
                ((Fin.succ_injective _).ne (Fin.succ_ne_zero r)))]
        rfl)
      (fun j ↦ by
        rw [TauCeti.adjBraidingSwapHom_succ, ← TauCeti.permShiftSucc_transposition]
        change v 0 ⊗ₜ[k] (TauCeti.adjBraidingSwapHom (ModuleCat.of k M) (m + 1) j).hom
            (pureTensorMod (m + 1) (fun r ↦ v r.succ)) =
          v (TauCeti.permShiftSucc (TauCeti.BraidGroup.transposition (n := m + 1) j) 0) ⊗ₜ[k]
            pureTensorMod (m + 1)
              (fun r ↦ v (TauCeti.permShiftSucc
                (TauCeti.BraidGroup.transposition (n := m + 1) j) r.succ))
        rw [adjBraidingSwapHom_pureTensorMod (m + 1) j (fun r ↦ v r.succ)]
        simp
        rfl) i

private theorem tensorPowPerm_pureTensorMod {M : Type u} [AddCommGroup M] [Module k M]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → M) :
    (TauCeti.tensorPowPerm (ModuleCat.of k M) n σ).hom (pureTensorMod n v) =
      pureTensorMod n (v ∘ ⇑(σ⁻¹)) :=
  (TauCeti.permCoxeterSystem n).simple_induction
    (p := fun σ ↦ ∀ w : Fin n → M,
      (TauCeti.tensorPowPerm (ModuleCat.of k M) n σ).hom (pureTensorMod n w) =
        pureTensorMod n (w ∘ ⇑(σ⁻¹)))
    σ
    (fun i w ↦ by
      rw [TauCeti.permCoxeterSystem_simple, TauCeti.tensorPowPerm_transposition,
        inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)]
      exact adjBraidingSwapHom_pureTensorMod n i w)
    (fun _ ↦ by rw [TauCeti.tensorPowPerm_one, inv_one]; rfl)
    (fun _ _ h₁ h₂ _ ↦ by
      rw [TauCeti.tensorPowPerm_mul, ModuleCat.hom_comp, LinearMap.comp_apply, h₂, h₁,
        mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_assoc]) v

private def basisVec (k : Type u) [Zero k] [One k] {d : ℕ} (a : Fin d) : Fin d → k :=
  Pi.single (M := fun _ ↦ k) a 1

private theorem tensorPow_fin_linearMap_eq_zero {d : ℕ} {P : Type u} [AddCommGroup P] [Module k P] :
    ∀ {n : ℕ} (L : (TauCeti.tensorPow (ModuleCat.of k (Fin d → k)) n : ModuleCat.{u} k) →ₗ[k] P),
      (∀ f : Fin n → Fin d, L (pureTensorMod n (fun r ↦ basisVec k (f r))) = 0) → L = 0
  | 0, L, h => LinearMap.ext fun x ↦ by
      have hx : x = x • pureTensorMod (M := Fin d → k) 0 Fin.elim0 := by
        change x = x * (1 : k)
        exact (mul_one x).symm
      have h0 : L (pureTensorMod (M := Fin d → k) 0 Fin.elim0) = 0 := by
        rw [show (Fin.elim0 : Fin 0 → Fin d → k) = fun r ↦ basisVec k (Fin.elim0 r) from
          funext fun r ↦ r.elim0]
        exact h Fin.elim0
      rw [LinearMap.zero_apply, hx, map_smul, h0, smul_zero]
  | n + 1, L, h => by
      apply TensorProduct.ext'
      intro (w : Fin d → k) z
      have hsingle : ∀ i : Fin d, L (basisVec k i ⊗ₜ[k] z) = 0 := fun i ↦ by
        let Li : (TauCeti.tensorPow (ModuleCat.of k (Fin d → k)) n : ModuleCat.{u} k) →ₗ[k] P :=
          L.comp (TensorProduct.mk k (Fin d → k) _ (basisVec k i))
        have hLi : Li = 0 := tensorPow_fin_linearMap_eq_zero Li fun g ↦ by
          change L (basisVec k i ⊗ₜ[k] pureTensorMod n (fun r ↦ basisVec k (g r))) = 0
          simpa [pureTensorMod] using h (Fin.cons i g)
        exact LinearMap.congr_fun hLi z
      have hw : w = ∑ i : Fin d, w i • basisVec k i := by
        ext j
        simp [basisVec, Pi.single_apply]
      rw [hw, TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change L (TensorProduct.mk k (Fin d → k) _ (w i • basisVec k i) z) = 0
      rw [LinearMap.map_smul₂, TensorProduct.mk_apply, map_smul, hsingle i, smul_zero]

private theorem antisymmetrizerLinear_fin_eq_zero_iff [CharZero k] (d N : ℕ) :
    antisymmetrizerLinear k (ModuleCat.of k (Fin d → k)) N = 0 ↔ d < N := by
  let W : ModuleCat.{u} k := ModuleCat.of k (Fin d → k)
  constructor
  · intro hzero
    by_contra! hNd
    let emb : Fin N → Fin d := Fin.castLE hNd
    have hemb : Function.Injective emb := Fin.castLE_injective hNd
    let v : Fin N → (Fin d → k) := fun i ↦ basisVec k (emb i)
    let φ : Fin N → ((Fin d → k) →ₗ[k] k) := fun i ↦ LinearMap.proj (emb i)
    have heval := congrArg (fun f : TauCeti.tensorPow W N ⟶ TauCeti.tensorPow W N ↦
      evalTensorMod N φ (f.hom (pureTensorMod N v))) hzero
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at heval
    rw [antisymmetrizerLinear_def, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul,
      ModuleCat.hom_sum, LinearMap.sum_apply, map_sum] at heval
    have hsum : ∑ σ : Equiv.Perm (Fin N), evalTensorMod N φ
        (((Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm W N σ).hom (pureTensorMod N v)) = 1 := by
      have hterm : ∀ σ : Equiv.Perm (Fin N), evalTensorMod N φ
          (((Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm W N σ).hom (pureTensorMod N v)) =
            if σ = 1 then 1 else 0 := fun σ ↦ by
        rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, tensorPowPerm_pureTensorMod,
          evalTensorMod_pureTensorMod]
        by_cases hσ : σ = 1
        · subst hσ
          simp [v, φ, basisVec]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hσ h).elim]
          obtain ⟨i, hi⟩ : ∃ i : Fin N, σ⁻¹ i ≠ i := by
            by_contra hall
            push Not at hall
            exact hσ (inv_eq_one.mp (Equiv.ext hall))
          rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
          simpa [v, φ, basisVec] using
            Pi.single_eq_of_ne (M := fun _ ↦ k) (Ne.symm fun h ↦ hi (hemb h)) (1 : k)
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
      simp
    rw [hsum, smul_eq_mul, mul_one, inv_eq_zero] at heval
    exact Nat.cast_ne_zero.mpr N.factorial_ne_zero heval
  · intro hdN
    ext1
    refine tensorPow_fin_linearMap_eq_zero (antisymmetrizerLinear k W N).hom fun f ↦ ?_
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hdN)
    let τ : Equiv.Perm (Fin N) := Equiv.swap i j
    let tf := pureTensorMod (k := k) N (fun r ↦ basisVec k (f r))
    have hfix : (TauCeti.tensorPowPerm W N τ).hom tf = tf := by
      rw [tensorPowPerm_pureTensorMod]
      congr 1
      funext r
      have hfr : f (τ⁻¹ r) = f r := by
        simp only [τ, Equiv.swap_inv]
        by_cases hri : r = i
        · subst hri; simp [hfij]
        · by_cases hrj : r = j
          · subst hrj; simp [hfij]
          · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
      dsimp only [Function.comp]
      exact congrArg (basisVec k) hfr
    have hanti := congrArg (fun g : TauCeti.tensorPow W N ⟶ TauCeti.tensorPow W N ↦ g.hom tf)
      (tensorPowPerm_comp_antisymmetrizerLinear k W N τ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hfix, τ, Equiv.Perm.sign_swap hij,
      Units.val_neg, Units.val_one, neg_one_zsmul, ModuleCat.hom_neg, LinearMap.neg_apply] at hanti
    have htwo : (2 : k) • (antisymmetrizerLinear k W N).hom tf = 0 := by
      rw [two_smul, eq_neg_iff_add_eq_zero.mp hanti]
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

end ModuleHelpers

/-- For any finite-dimensional `k`-vector space `V : FGModuleCat k` over a characteristic-zero
field `k` (note `Module.Finite k V` and `Module.Free k V` hold automatically), the `N`-th
categorical exterior power `exteriorPowerObj k V N` vanishes if and only if
`Module.finrank k V < N`. -/
@[simp, grind =]
theorem isZero_exteriorPowerObj_iff {k : Type u} [Field k] [CharZero k]
    (V : FGModuleCat.{u} k) (N : ℕ) :
    IsZero (exteriorPowerObj k V N) ↔ Module.finrank k V < N := by
  let e : (ModuleCat.isFG k).ι.obj V ≅ ModuleCat.of k (Fin (Module.finrank k V) → k) :=
    (Module.finBasis k V).equivFun.toModuleIso
  rw [← isZero_exteriorPowerObj_map_iff k (ModuleCat.isFG k).ι V N,
    isZero_exteriorPowerObj_iff_of_iso k e N,
    CategoryTheory.isZero_exteriorPowerObj_iff, antisymmetrizerLinear_fin_eq_zero_iff]

/-- The top exterior power `exteriorPowerObj k V (Module.finrank k V)` of any finite-dimensional
`k`-vector space `V : FGModuleCat k` in characteristic zero is nonzero. -/
theorem not_isZero_exteriorPowerObj_finrank {k : Type u} [Field k] [CharZero k]
    (V : FGModuleCat.{u} k) :
    ¬ IsZero (exteriorPowerObj k V (Module.finrank k V)) := by
  simp

/-- In degree `Module.finrank k V + 1`, the categorical exterior power of `V : FGModuleCat k`
vanishes. -/
theorem isZero_exteriorPowerObj_finrank_succ {k : Type u} [Field k] [CharZero k]
    (V : FGModuleCat.{u} k) :
    IsZero (exteriorPowerObj k V (Module.finrank k V + 1)) := by
  simp

end FGModuleCat

namespace FDRep

/-- For any finite-dimensional `k`-linear representation `V : FDRep k G` of a monoid (or group) `G`
over a characteristic-zero field `k`, the `N`-th categorical exterior power `exteriorPowerObj k V N`
vanishes if and only if `Module.finrank k V < N`. -/
@[simp, grind =]
theorem isZero_exteriorPowerObj_iff {k : Type u} [Field k] [CharZero k] {G : Type v₁} [Monoid G]
    (V : FDRep k G) (N : ℕ) :
    IsZero (exteriorPowerObj k V N) ↔ Module.finrank k V < N := by
  rw [← isZero_exteriorPowerObj_map_iff k (Action.forget (FGModuleCat.{u} k) G) V N,
    FGModuleCat.isZero_exteriorPowerObj_iff]
  rfl

/-- The top exterior power `exteriorPowerObj k V (Module.finrank k V)` of any `V : FDRep k G` in
characteristic zero is nonzero. -/
theorem not_isZero_exteriorPowerObj_finrank {k : Type u} [Field k] [CharZero k]
    {G : Type v₁} [Monoid G] (V : FDRep k G) :
    ¬ IsZero (exteriorPowerObj k V (Module.finrank k V)) := by
  simp

/-- In degree `Module.finrank k V + 1`, the categorical exterior power of `V : FDRep k G`
vanishes. -/
theorem isZero_exteriorPowerObj_finrank_succ {k : Type u} [Field k] [CharZero k]
    {G : Type v₁} [Monoid G] (V : FDRep k G) :
    IsZero (exteriorPowerObj k V (Module.finrank k V + 1)) := by
  simp

end FDRep

namespace TauCeti.FGComoduleCat

section ForgetModule

variable (k : Type u) [Field k] (H : Type v₁) [CommRing H] [Bialgebra k H]

private noncomputable def forgetToModuleCat :
    FGComoduleCat.{u, v₁, u} k H ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M
  map f := ModuleCat.ofHom f.hom.toLinearMap

private instance : (forgetToModuleCat k H).Faithful where
  map_injective h := InducedCategory.hom_ext <|
    Comodule.Hom.toLinearMap_injective (congrArg ModuleCat.Hom.hom h)

private instance : (forgetToModuleCat k H).Additive where
  map_add := by intros; rfl

private instance : (forgetToModuleCat k H).Linear k where
  map_smul := by intros; rfl

private noncomputable def forgetToModuleCatCoreMonoidal :
    (forgetToModuleCat k H).CoreMonoidal where
  εIso :=
    { hom := ModuleCat.ofHom LinearMap.id
      inv := ModuleCat.ofHom LinearMap.id }
  μIso _ _ :=
    { hom := ModuleCat.ofHom LinearMap.id
      inv := ModuleCat.ofHom LinearMap.id }
  μIso_hom_natural_left _ _ := by
    ext1
    exact TensorProduct.ext' fun _ _ ↦ rfl
  μIso_hom_natural_right _ _ := by
    ext1
    exact TensorProduct.ext' fun _ _ ↦ rfl
  associativity M N P := by
    ext1
    refine TensorProduct.ext_threefold fun m n p ↦ ?_
    change ((α_ M N P).hom (m ⊗ₜ[k] n ⊗ₜ[k] p)) = m ⊗ₜ[k] (n ⊗ₜ[k] p)
    exact associator_hom_apply m n p
  left_unitality M := by
    ext1
    refine TensorProduct.ext' fun r m ↦ ?_
    change r • m = (λ_ M).hom (r ⊗ₜ[k] m)
    exact (leftUnitor_hom_apply r m).symm
  right_unitality M := by
    ext1
    refine TensorProduct.ext' fun m r ↦ ?_
    change r • m = (ρ_ M).hom (m ⊗ₜ[k] r)
    exact (rightUnitor_hom_apply m r).symm

private noncomputable instance : (forgetToModuleCat k H).Monoidal :=
  (forgetToModuleCatCoreMonoidal k H).toMonoidal

private noncomputable instance : (forgetToModuleCat k H).Braided where
  braided M N := by
    ext1
    refine TensorProduct.ext' fun m n ↦ ?_
    change (β_ M N).hom (m ⊗ₜ[k] n) = n ⊗ₜ[k] m
    exact braiding_hom_apply m n

end ForgetModule

/-- For any finite-dimensional right comodule `M : FGComoduleCat k H` over a commutative
`k`-bialgebra (in particular, any commutative `k`-Hopf algebra) in characteristic zero, the `N`-th
categorical exterior power `exteriorPowerObj k M N` vanishes if and only if
`Module.finrank k M < N`. -/
@[simp, grind =]
theorem isZero_exteriorPowerObj_iff {k : Type u} [Field k] [CharZero k] {H : Type v₁}
    [CommRing H] [Bialgebra k H] (M : FGComoduleCat.{u, v₁, u} k H) (N : ℕ) :
    IsZero (exteriorPowerObj k M N) ↔ Module.finrank k M < N := by
  let F := forgetToModuleCat k H
  let e : F.obj M ≅ (ModuleCat.isFG k).ι.obj (FGModuleCat.of k M) := Iso.refl _
  rw [← isZero_exteriorPowerObj_map_iff k F M N, isZero_exteriorPowerObj_iff_of_iso k e N,
    isZero_exteriorPowerObj_map_iff k (ModuleCat.isFG k).ι (FGModuleCat.of k M) N,
    FGModuleCat.isZero_exteriorPowerObj_iff]

/-- The top exterior power `exteriorPowerObj k M (Module.finrank k M)` of any finite-dimensional
right comodule `M : FGComoduleCat k H` over a commutative `k`-bialgebra in characteristic zero is
nonzero. -/
theorem not_isZero_exteriorPowerObj_finrank {k : Type u} [Field k] [CharZero k] {H : Type v₁}
    [CommRing H] [Bialgebra k H] (M : FGComoduleCat.{u, v₁, u} k H) :
    ¬ IsZero (exteriorPowerObj k M (Module.finrank k M)) := by
  simp

/-- In degree `Module.finrank k M + 1`, the categorical exterior power of
`M : FGComoduleCat k H` vanishes. -/
theorem isZero_exteriorPowerObj_finrank_succ {k : Type u} [Field k] [CharZero k] {H : Type v₁}
    [CommRing H] [Bialgebra k H] (M : FGComoduleCat.{u, v₁, u} k H) :
    IsZero (exteriorPowerObj k M (Module.finrank k M + 1)) := by
  simp

end TauCeti.FGComoduleCat

end ConcreteRank

/-! ### 5. Infinite-Dimensional Separation Witness in `ModuleCat ℚ` -/

namespace CategoryTheory

/-- Unlike objects of `FGModuleCat ℚ`, `FDRep ℚ G`, and `TauCeti.FGComoduleCat ℚ H`, the
infinite-dimensional free module `ℕ →₀ ℚ` in `ModuleCat.{0} ℚ` has nonzero categorical exterior
powers in **every** degree `N : ℕ`. -/
theorem not_isZero_exteriorPowerObj_finsupp_nat_rat (N : ℕ) :
    ¬ IsZero (exteriorPowerObj ℚ (ModuleCat.of ℚ (ℕ →₀ ℚ)) N) := by
  rw [isZero_exteriorPowerObj_iff, antisymmetrizerLinear_rat]
  exact TauCeti.antisymmetrizer_finsupp_nat_rat_ne_zero N

end CategoryTheory

end
