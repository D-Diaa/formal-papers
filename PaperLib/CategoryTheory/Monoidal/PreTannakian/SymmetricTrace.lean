/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import PaperLib.CategoryTheory.Monoidal.Traced
public import PaperLib.CategoryTheory.PreTannakian.Basic
public import PaperLib.CategoryTheory.PreTannakian.ExteriorPower
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import PaperLib.CategoryTheory.Monoidal.YangBaxterDimension
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Scalar Categorical Traces, Partial Traces, and Permutation Cycle Counts

Over a field `k`, let `C` be a `k`-linear rigid symmetric monoidal category with `k`-bilinear
tensor product such that `algebraMap k (End (𝟙_ C))` is bijective (no finite-length hypothesis is
assumed). Equipped with its canonical Drinfeld spherical structure, categorical traces and quantum
dimensions descend canonically to elements of `k`.

This module develops:

1. **Scalar categorical traces and dimensions** (`unitEndEquiv`, `scalarTrace`, `scalarDim`):
   `k`-linearity, cyclicity, conjugation invariance, multiplicativity on tensor products, split
   idempotent dimension `scalarDim (Limits.image e) = scalarTrace e`, exact additivity across
   short exact sequences in abelian categories, and agreement with `IsPreTannakian.scalarDim`.
2. **Left partial trace** (`leftPartialTrace`) built from `CategoryTheory.compactClosedTrace`:
   left/right tightening, `k`-linearity, whiskering `leftPartialTrace X (X ◁ g) = scalarDim X • g`,
   full-trace compatibility `TauCeti.trace (leftPartialTrace X f) = TauCeti.trace f`, and leading
   adjacent-swap yanking.
3. **Symmetric-group algebra action and cycle-count trace formula** (`tensorPowAlgHom`,
   `scalarTrace_tensorPowPerm`, `scalarTrace_tensorPowAlgHom`,
   `leftPartialTrace_antisymmetrizerLinear`): the `k`-algebra homomorphism
   `k[S_n] →ₐ[k] End (TauCeti.tensorPow X n)`, the cycle-count formula
   `scalarTrace hbij (tensorPowPerm X n σ) = (scalarDim hbij X) ^ (orbitCount σ)`, and the
   antisymmetrizer partial-trace recursion
   `leftPartialTrace X (antisymmetrizerLinear k X (n + 1)) = ((d - n) / (n + 1)) • a_{X, n}`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions (in `namespace PaperLib.CategoryTheory.Monoidal.PreTannakian`)

* `unitEndEquiv`: canonical `k`-algebra equivalence `k ≃ₐ[k] End (𝟙_ C)`.
* `scalarTrace`: scalar categorical trace `k`-value of an endomorphism `f : X ⟶ X`.
* `scalarDim`: scalar categorical dimension of an object `X`.
* `leftPartialTrace`: left partial trace along `X` for morphisms `X ⊗ A ⟶ X ⊗ B`.
* `tensorPowAlgHom`: `k`-algebra homomorphism
  `MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k] End (TauCeti.tensorPow X n)`.

## Main results

* `scalarDim_of_splitIdempotent`, `scalarDim_image_idempotent`: categorical dimension of the image
  of an idempotent equals its scalar trace.
* `scalarTrace_shortExact`, `scalarDim_shortExact`: exact additivity across short exact sequences
  in abelian categories.
* `trace_leftPartialTrace`, `leftPartialTrace_adjBraidingSwapHom_zero`: full-trace compatibility
  and leading-swap yanking for `leftPartialTrace`.
* `scalarTrace_tensorPowPerm`, `scalarTrace_tensorPowAlgHom`: cycle-count categorical trace formula
  `tr(σ_{X, n}) = dim(X)^{orbitCount σ}`.
* `leftPartialTrace_antisymmetrizerLinear`: partial-trace recursion for normalized antisymmetrizers
  in characteristic zero.

## References

* P. Deligne, *Catégories tannakiennes*, in: The Grothendieck Festschrift, Vol. II, Progr. Math.
  87, Birkhäuser Boston (1990), Section 7, pp. 111–195, DOI `10.1007/978-0-8176-4575-5_3`.
* P. Deligne, *Catégories tensorielles*, Mosc. Math. J. 2 (2002), no. 2, Section 1, pp. 227–248,
  DOI `10.17323/1609-4514-2002-2-2-227-248`.
* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Math. Surveys Monogr.
  205, Amer. Math. Soc., Providence, RI (2015), DOI `10.1090/surv/205`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open scoped BigOperators ZeroObject

namespace PaperLib.CategoryTheory.Monoidal.PreTannakian

universe u v w v₂ u₂

/-! ### 1. Scalar Categorical Trace and Scalar Categorical Dimension -/

section ScalarTraceDim

variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Canonical `k`-algebra isomorphism `k ≃ₐ[k] End (𝟙_ C)` from bijectivity of
`algebraMap k (End (𝟙_ C))`. -/
noncomputable def unitEndEquiv
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) : k ≃ₐ[k] End (𝟙_ C) :=
  AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) hbij

/-- Unfolding formula for `unitEndEquiv`. -/
theorem unitEndEquiv_def
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    unitEndEquiv hbij = AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) hbij :=
  (rfl)

@[simp, grind =]
theorem unitEndEquiv_apply
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (c : k) :
    unitEndEquiv hbij c = c • (1 : End (𝟙_ C)) :=
  Algebra.algebraMap_eq_smul_one c

theorem unitEndEquiv_apply_asHom
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (c : k) :
    (unitEndEquiv hbij c).asHom = c • 𝟙 (𝟙_ C) := by
  simp

@[grind =]
theorem unitEndEquiv_symm_of_id
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    (unitEndEquiv hbij).symm (End.of (𝟙 (𝟙_ C))) = 1 :=
  map_one (unitEndEquiv hbij).symm

@[grind =]
theorem unitEndEquiv_symm_of_smul_id
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (c : k) :
    (unitEndEquiv hbij).symm (End.of (c • 𝟙 (𝟙_ C))) = c := by
  apply (unitEndEquiv hbij).injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  simp

theorem eq_smul_id_of_unitEndEquiv_symm
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (f : 𝟙_ C ⟶ 𝟙_ C) :
    f = (unitEndEquiv hbij).symm (End.of f) • 𝟙 (𝟙_ C) := by
  have h := (unitEndEquiv hbij).apply_symm_apply (End.of f)
  rw [unitEndEquiv_apply] at h
  exact (congrArg End.asHom h).symm

variable [SymmetricCategory C] [RigidCategory C]

/-- Scalar categorical trace `scalarTrace hbij f : k` of an endomorphism `f : X ⟶ X` in a
`k`-linear rigid symmetric monoidal category with `End (𝟙_ C) ≅ k`. -/
noncomputable def scalarTrace
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} (f : X ⟶ X) : k :=
  (unitEndEquiv hbij).symm (End.of (TauCeti.trace f))

/-- Unfolding formula for `scalarTrace`. -/
theorem scalarTrace_def
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} (f : X ⟶ X) :
    scalarTrace hbij f = (unitEndEquiv hbij).symm (End.of (TauCeti.trace f)) :=
  (rfl)

/-- Scalar categorical dimension `scalarDim hbij X : k` of an object `X` in a `k`-linear rigid
symmetric monoidal category with `End (𝟙_ C) ≅ k`. -/
noncomputable def scalarDim
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) : k :=
  (unitEndEquiv hbij).symm (End.of (TauCeti.quantumDim X))

/-- Unfolding formula for `scalarDim`. -/
theorem scalarDim_def
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    scalarDim hbij X = (unitEndEquiv hbij).symm (End.of (TauCeti.quantumDim X)) :=
  (rfl)

@[simp, grind =]
theorem scalarTrace_id
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    scalarTrace hbij (𝟙 X) = scalarDim hbij X := by
  rw [scalarTrace_def, scalarDim_def,
    ← Braided.RigidTrace.symmetricDual_categoricalTrace_eq_tauCeti_trace,
    Braided.RigidTrace.symmetricDual_categoricalTrace_id,
    Braided.RigidTrace.symmetricDualQuantumDim_eq_tauCeti_quantumDim]

/-- Categorical trace equals `scalarTrace hbij f • 𝟙 (𝟙_ C)`. -/
theorem trace_eq_scalarTrace_smul
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} (f : X ⟶ X) :
    TauCeti.trace f = scalarTrace hbij f • 𝟙 (𝟙_ C) :=
  eq_smul_id_of_unitEndEquiv_symm hbij (TauCeti.trace f)

/-- Quantum dimension equals `scalarDim hbij X • 𝟙 (𝟙_ C)`. -/
theorem quantumDim_eq_scalarDim_smul
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    TauCeti.quantumDim X = scalarDim hbij X • 𝟙 (𝟙_ C) :=
  eq_smul_id_of_unitEndEquiv_symm hbij (TauCeti.quantumDim X)

/-- Cyclicity of scalar categorical trace:
`scalarTrace hbij (f ≫ g) = scalarTrace hbij (g ≫ f)`. -/
theorem scalarTrace_comp
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    scalarTrace hbij (f ≫ g) = scalarTrace hbij (g ≫ f) := by
  rw [scalarTrace_def, scalarTrace_def,
    ← Braided.RigidTrace.symmetricDual_categoricalTrace_eq_tauCeti_trace,
    ← Braided.RigidTrace.symmetricDual_categoricalTrace_eq_tauCeti_trace,
    Braided.RigidTrace.symmetricDual_categoricalTrace_comm]

/-- Conjugation invariance of scalar categorical trace along an isomorphism. -/
theorem scalarTrace_conj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    scalarTrace hbij (e.hom ≫ f ≫ e.inv) = scalarTrace hbij f := by
  rw [← Category.assoc, scalarTrace_comp, ← Category.assoc, e.inv_hom_id, Category.id_comp]

@[simp, grind =]
theorem scalarDim_unit (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    scalarDim hbij (𝟙_ C) = 1 := by
  rw [scalarDim_def, TauCeti.quantumDim_unit, unitEndEquiv_symm_of_id]

theorem scalarDim_eq_of_iso
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C} (e : X ≅ Y) :
    scalarDim hbij X = scalarDim hbij Y := by
  rw [scalarDim_def, scalarDim_def, TauCeti.quantumDim_congr e]

@[simp, grind =]
theorem scalarDim_rightDual
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    scalarDim hbij Xᘁ = scalarDim hbij X := by
  rw [scalarDim_def, scalarDim_def, TauCeti.quantumDim_rightDual]

/-- Multiplicativity of scalar categorical trace on tensor products of endomorphisms. -/
@[simp, grind =]
theorem scalarTrace_tensorHom
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (f : X ⟶ X) (g : Y ⟶ Y) :
    scalarTrace hbij (f ⊗ₘ g) = scalarTrace hbij f * scalarTrace hbij g := by
  rw [scalarTrace_def, scalarTrace_def, scalarTrace_def, TauCeti.trace_tensorHom,
    ← End.mul_asHom, map_mul, mul_comm]

@[simp, grind =]
theorem scalarDim_tensor
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X Y : C) :
    scalarDim hbij (X ⊗ Y) = scalarDim hbij X * scalarDim hbij Y := by
  rw [scalarDim_def, scalarDim_def, scalarDim_def, TauCeti.quantumDim_tensor, ← End.mul_asHom,
    map_mul, mul_comm]

@[simp, grind =]
theorem scalarDim_tensorPow
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    ∀ n : ℕ, scalarDim hbij (TauCeti.tensorPow X n) = (scalarDim hbij X) ^ n
  | 0 => by simp [TauCeti.tensorPow]
  | n + 1 => by
    change scalarDim hbij (X ⊗ TauCeti.tensorPow X n) = _
    rw [scalarDim_tensor, scalarDim_tensorPow hbij X n, pow_succ']

/-- If an idempotent `e : X ⟶ X` splits through `Y` via `π : X ⟶ Y` and `ι : Y ⟶ X`
(`π ≫ ι = e` and `ι ≫ π = 𝟙 Y`), then `scalarDim hbij Y = scalarTrace hbij e`. -/
theorem scalarDim_of_splitIdempotent
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    {e : X ⟶ X} {π : X ⟶ Y} {ι : Y ⟶ X} (hcomp : π ≫ ι = e) (hsplit : ι ≫ π = 𝟙 Y) :
    scalarDim hbij Y = scalarTrace hbij e := by
  rw [← scalarTrace_id, ← hsplit, scalarTrace_comp, hcomp]

section MonoidalLinearTrace

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp, grind =]
theorem scalarTrace_zero
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    scalarTrace hbij (0 : X ⟶ X) = 0 := by
  have h0 : TauCeti.trace (0 : X ⟶ X) = 0 := by
    rw [TauCeti.trace_eq_braiding]
    simp
  rw [scalarTrace_def, h0]
  exact map_zero (unitEndEquiv hbij).symm

omit [MonoidalLinear k C] in
@[simp, grind =]
theorem scalarTrace_add
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} (f g : X ⟶ X) :
    scalarTrace hbij (f + g) = scalarTrace hbij f + scalarTrace hbij g := by
  have hadd : TauCeti.trace (f + g) = TauCeti.trace f + TauCeti.trace g := by
    simp only [TauCeti.trace_eq_braiding, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  rw [scalarTrace_def, scalarTrace_def, scalarTrace_def, hadd]
  exact map_add (unitEndEquiv hbij).symm (End.of (TauCeti.trace f)) (End.of (TauCeti.trace g))

@[simp, grind =]
theorem scalarTrace_smul
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} (c : k) (f : X ⟶ X) :
    scalarTrace hbij (c • f) = c * scalarTrace hbij f := by
  have hsmul : TauCeti.trace (c • f) = c • TauCeti.trace f := by
    simp only [TauCeti.trace_eq_braiding, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
  rw [scalarTrace_def, scalarTrace_def, hsmul]
  simp [smul_eq_mul]

theorem scalarTrace_zsmul
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} (m : ℤ) (f : X ⟶ X) :
    scalarTrace hbij (m • f) = (m : k) * scalarTrace hbij f := by
  have h : m • f = (m : k) • f := by rw [Int.cast_smul_eq_zsmul]
  rw [h, scalarTrace_smul]

omit [MonoidalLinear k C] in
theorem scalarTrace_sum
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ X)) :
    scalarTrace hbij (∑ i ∈ s, f i) = ∑ i ∈ s, scalarTrace hbij (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, scalarTrace_add, ih, Finset.sum_insert ha]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem scalarDim_zero_obj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {Z : C} (hZ : IsZero Z) :
    scalarDim hbij Z = 0 := by
  rw [← scalarTrace_id, hZ.eq_of_src (𝟙 Z) 0, scalarTrace_zero]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp, grind =]
theorem scalarDim_zero [HasZeroObject C]
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    scalarDim hbij (0 : C) = 0 :=
  scalarDim_zero_obj hbij (isZero_zero C)

end MonoidalLinearTrace

section FunctorInvariance

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [SymmetricCategory D] [RigidCategory D]

/-- Any `k`-linear braided strong monoidal functor preserves `scalarDim`. -/
theorem map_scalarDim
    (hbijC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hbijD : Function.Bijective (algebraMap k (End (𝟙_ D))))
    (F : C ⥤ D) [F.Linear k] [F.Braided] (X : C) :
    scalarDim hbijD (F.obj X) = scalarDim hbijC X := by
  rw [scalarDim_def,
    CategoryTheory.map_quantumDim_eq_smul F (quantumDim_eq_scalarDim_smul hbijC X),
    unitEndEquiv_symm_of_smul_id]

end FunctorInvariance

end ScalarTraceDim

section AbelianTrace

variable {k : Type u} [Field k]
variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [SymmetricCategory C] [RigidCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In an abelian `k`-linear rigid symmetric monoidal category, the scalar dimension of the
categorical image of any idempotent `e : X ⟶ X` equals `scalarTrace hbij e`. -/
theorem scalarDim_image_idempotent
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} {e : X ⟶ X}
    (he : e ≫ e = e) :
    scalarDim hbij (Limits.image e) = scalarTrace hbij e := by
  have hsplit : Limits.image.ι e ≫ Limits.factorThruImage e = 𝟙 (Limits.image e) := by
    rw [← cancel_mono (Limits.image.ι e), ← cancel_epi (Limits.factorThruImage e)]
    simp [Category.assoc, he]
  exact scalarDim_of_splitIdempotent hbij (Limits.image.fac e) hsplit

omit [MonoidalLinear k C] in
/-- Exact additivity of scalar categorical trace across any short exact sequence. -/
theorem scalarTrace_shortExact
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {S : ShortComplex C} (hS : S.ShortExact)
    (f₁ : S.X₁ ⟶ S.X₁) (f₂ : S.X₂ ⟶ S.X₂) (f₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ f₂ = f₁ ≫ S.f) (h₂₃ : S.g ≫ f₃ = f₂ ≫ S.g) :
    scalarTrace hbij f₂ = scalarTrace hbij f₁ + scalarTrace hbij f₃ := by
  rw [scalarTrace_def, scalarTrace_def, scalarTrace_def,
    CategoryTheory.trace_shortExact_of_symmetric hS f₁ f₂ f₃ h₁₂ h₂₃]
  exact map_add (unitEndEquiv hbij).symm (End.of (TauCeti.trace f₁)) (End.of (TauCeti.trace f₃))

omit [MonoidalLinear k C] in
/-- Exact additivity of scalar categorical dimension across any short exact sequence. -/
theorem scalarDim_shortExact
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {S : ShortComplex C} (hS : S.ShortExact) :
    scalarDim hbij S.X₂ = scalarDim hbij S.X₁ + scalarDim hbij S.X₃ := by
  rw [scalarDim_def, scalarDim_def, scalarDim_def,
    CategoryTheory.quantumDim_shortExact_of_symmetric hS]
  exact map_add (unitEndEquiv hbij).symm
    (End.of (TauCeti.quantumDim S.X₁)) (End.of (TauCeti.quantumDim S.X₃))

omit [MonoidalLinear k C] in
@[simp, grind =]
theorem scalarDim_biprod
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X Y : C) :
    scalarDim hbij (X ⊞ Y) = scalarDim hbij X + scalarDim hbij Y :=
  scalarDim_shortExact hbij (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

/-- Compatibility with `CategoryTheory.IsPreTannakian.scalarDim` whenever `[IsPreTannakian k C]`. -/
@[simp, grind =]
theorem scalarDim_eq_isPreTannakian_scalarDim [IsPreTannakian k C] (X : C) :
    scalarDim (IsPreTannakian.bijective_algebraMap_end_unit (k := k) (C := C)) X =
      IsPreTannakian.scalarDim k C X := by
  rw [scalarDim_def, IsPreTannakian.scalarDim_def, unitEndEquiv_def,
    IsPreTannakian.unitEndAlgEquiv_def]

end AbelianTrace

/-! ### 2. Left Partial Trace and Adjacent-Swap Yanking -/

section LeftPartialTrace

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  [RigidCategory C]

/-- Left partial trace along `X` for a morphism `f : X ⊗ A ⟶ X ⊗ B` in a rigid symmetric monoidal
category, defined by conjugating `CategoryTheory.compactClosedTrace X` with the symmetry. -/
noncomputable def leftPartialTrace (X : C) {A B : C} (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  compactClosedTrace X ((β_ A X).hom ≫ f ≫ (β_ X B).hom)

/-- Unfolding formula for `leftPartialTrace`. -/
theorem leftPartialTrace_def (X : C) {A B : C} (f : X ⊗ A ⟶ X ⊗ B) :
    leftPartialTrace X f = compactClosedTrace X ((β_ A X).hom ≫ f ≫ (β_ X B).hom) :=
  (rfl)

/-- Left tightening for `leftPartialTrace`: `tr_L^X ((X ◁ g) ≫ f) = g ≫ tr_L^X f`. -/
@[simp, reassoc]
theorem leftPartialTrace_tightening_left (X : C) {A' A B : C} (g : A' ⟶ A) (f : X ⊗ A ⟶ X ⊗ B) :
    leftPartialTrace X (X ◁ g ≫ f) = g ≫ leftPartialTrace X f := by
  let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
  change TracedSymmetricCategory.trace X ((β_ A' X).hom ≫ (X ◁ g ≫ f) ≫ (β_ X B).hom) =
    g ≫ TracedSymmetricCategory.trace X ((β_ A X).hom ≫ f ≫ (β_ X B).hom)
  rw [← Category.assoc, ← Category.assoc, ← braiding_naturality_left, Category.assoc,
    Category.assoc, TracedSymmetricCategory.tightening_left]

/-- Right tightening for `leftPartialTrace`: `tr_L^X (f ≫ (X ◁ h)) = tr_L^X f ≫ h`. -/
@[simp, reassoc]
theorem leftPartialTrace_tightening_right (X : C) {A B B' : C} (f : X ⊗ A ⟶ X ⊗ B) (h : B ⟶ B') :
    leftPartialTrace X (f ≫ X ◁ h) = leftPartialTrace X f ≫ h := by
  let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
  change TracedSymmetricCategory.trace X ((β_ A X).hom ≫ (f ≫ X ◁ h) ≫ (β_ X B').hom) =
    TracedSymmetricCategory.trace X ((β_ A X).hom ≫ f ≫ (β_ X B).hom) ≫ h
  rw [Category.assoc, braiding_naturality_right, ← Category.assoc, ← Category.assoc,
    TracedSymmetricCategory.tightening_right, Category.assoc]

private theorem compactClosedTrace_eq (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) :
    compactClosedTrace X f =
      (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫
        B ◁ (β_ X Xᘁ).hom ≫ B ◁ ε_ X Xᘁ ≫ (ρ_ B).hom :=
  rfl

private theorem compactClosedTrace_id_eq_whiskerLeft (X B : C) :
    compactClosedTrace X (𝟙 (B ⊗ X)) =
      (ρ_ B).inv ≫ B ◁ TauCeti.quantumDim X ≫ (ρ_ B).hom := by
  rw [compactClosedTrace_eq]
  simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
  rw [← Braided.RigidTrace.symmetricDualQuantumDim_eq_tauCeti_quantumDim,
    Braided.RigidTrace.symmetricDualQuantumDim_def]

private theorem compactClosedTrace_unit_leftUnitor {A : C} (g : A ⟶ A) :
    compactClosedTrace A ((λ_ A).hom ≫ g ≫ (λ_ A).inv) = TauCeti.trace g := by
  have h1 : (α_ (𝟙_ C) A Aᘁ).inv ≫ ((λ_ A).hom ≫ g ≫ (λ_ A).inv) ▷ Aᘁ ≫
      (α_ (𝟙_ C) A Aᘁ).hom = (𝟙_ C) ◁ (g ▷ Aᘁ) := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
    have hL : (α_ (𝟙_ C) A Aᘁ).inv ≫ (λ_ A).hom ▷ Aᘁ = (λ_ (A ⊗ Aᘁ)).hom :=
      (leftUnitor_tensor_hom A Aᘁ).symm
    have hR : (λ_ A).inv ▷ Aᘁ ≫ (α_ (𝟙_ C) A Aᘁ).hom = (λ_ (A ⊗ Aᘁ)).inv :=
      (leftUnitor_tensor_inv A Aᘁ).symm
    rw [← Category.assoc (α_ (𝟙_ C) A Aᘁ).inv, hL, hR, ← leftUnitor_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]
  calc
    compactClosedTrace A ((λ_ A).hom ≫ g ≫ (λ_ A).inv)
        = (ρ_ (𝟙_ C)).inv ≫
            (𝟙_ C) ◁ η_ A Aᘁ ≫
            ((α_ (𝟙_ C) A Aᘁ).inv ≫ ((λ_ A).hom ≫ g ≫ (λ_ A).inv) ▷ Aᘁ ≫
              (α_ (𝟙_ C) A Aᘁ).hom) ≫
            (𝟙_ C) ◁ (β_ A Aᘁ).hom ≫ (𝟙_ C) ◁ ε_ A Aᘁ ≫ (ρ_ (𝟙_ C)).hom := by
          rw [compactClosedTrace_eq]; simp only [Category.assoc]
    _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ (η_ A Aᘁ ≫ g ▷ Aᘁ ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ) ≫
          (ρ_ (𝟙_ C)).hom := by
          rw [h1]
          simp only [whiskerLeft_comp, Category.assoc]
    _ = η_ A Aᘁ ≫ g ▷ Aᘁ ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ := by
          rw [← unitors_inv_equal, ← unitors_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = TauCeti.trace g := (TauCeti.trace_eq_braiding g).symm

/-- Taking the full categorical trace after `leftPartialTrace X` recovers the full categorical
trace on `X ⊗ A`. -/
theorem trace_leftPartialTrace (X A : C) (f : X ⊗ A ⟶ X ⊗ A) :
    TauCeti.trace (leftPartialTrace X f) = TauCeti.trace f := by
  let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
  rw [← compactClosedTrace_unit_leftUnitor]
  change TracedSymmetricCategory.trace A
      ((λ_ A).hom ≫ TracedSymmetricCategory.trace X ((β_ A X).hom ≫ f ≫ (β_ X A).hom) ≫
        (λ_ A).inv) = TauCeti.trace f
  rw [← TracedSymmetricCategory.tightening_right, ← TracedSymmetricCategory.tightening_left]
  have hv := TracedSymmetricCategory.vanishing_tensor (A := 𝟙_ C) (B := 𝟙_ C) (X := A) (Y := X)
    ((λ_ (A ⊗ X)).hom ≫ ((β_ A X).hom ≫ f ≫ (β_ X A).hom) ≫ (λ_ (A ⊗ X)).inv)
  have hcoh : (α_ (𝟙_ C) A X).hom ≫
      ((λ_ (A ⊗ X)).hom ≫ ((β_ A X).hom ≫ f ≫ (β_ X A).hom) ≫ (λ_ (A ⊗ X)).inv) ≫
      (α_ (𝟙_ C) A X).inv =
      (λ_ A).hom ▷ X ≫ ((β_ A X).hom ≫ f ≫ (β_ X A).hom) ≫ (λ_ A).inv ▷ X := by
    have hL : (α_ (𝟙_ C) A X).hom ≫ (λ_ (A ⊗ X)).hom = (λ_ A).hom ▷ X := by
      rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
    have hR : (λ_ (A ⊗ X)).inv ≫ (α_ (𝟙_ C) A X).inv = (λ_ A).inv ▷ X := by
      rw [leftUnitor_tensor_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ (𝟙_ C) A X).hom, hL, hR]
  rw [← hcoh, ← hv]
  change compactClosedTrace (A ⊗ X)
      ((λ_ (A ⊗ X)).hom ≫ ((β_ A X).hom ≫ f ≫ (β_ X A).hom) ≫ (λ_ (A ⊗ X)).inv) = TauCeti.trace f
  rw [compactClosedTrace_unit_leftUnitor,
    ← Braided.RigidTrace.symmetricDual_categoricalTrace_eq_tauCeti_trace,
    ← Braided.RigidTrace.symmetricDual_categoricalTrace_eq_tauCeti_trace,
    ← Category.assoc, Braided.RigidTrace.symmetricDual_categoricalTrace_comm,
    ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- **Leading adjacent-swap yanking**: taking the left partial trace along `X` of the leading
braiding swap `(α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom` on `X ⊗ (X ⊗ Y)` yields
`𝟙 (X ⊗ Y)`. -/
theorem leftPartialTrace_leadingSwap (X Y : C) :
    leftPartialTrace X ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom) = 𝟙 (X ⊗ Y) := by
  let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
  have hhex :
      (β_ Y X).hom ▷ X ≫ (β_ (X ⊗ Y) X).hom ≫
        ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom) ≫
        (β_ X (X ⊗ Y)).hom ≫ (β_ X Y).hom ▷ X =
      (α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv := by
    have h1 : (β_ (X ⊗ Y) X).hom =
        (α_ X Y X).hom ≫ X ◁ (β_ Y X).hom ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫
          (α_ X X Y).hom := by
      have hr := BraidedCategory.hexagon_reverse X Y X
      have h' := congrArg (fun f ↦ (α_ X Y X).hom ≫ f ≫ (α_ X X Y).hom) hr
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h'
      exact h'
    have h2 : (β_ X (X ⊗ Y)).hom =
        (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫
          (α_ X Y X).inv := by
      have hf := BraidedCategory.hexagon_forward X X Y
      have h' := congrArg (fun f ↦ (α_ X X Y).inv ≫ f ≫ (α_ X Y X).inv) hf
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
      exact h'
    have h3 : (β_ Y X).hom ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (β_ Y X).hom =
        (α_ Y X X).hom ≫ (β_ Y (X ⊗ X)).hom ≫ (α_ X X Y).hom :=
      (BraidedCategory.hexagon_forward Y X X).symm
    have h3inv : (β_ Y (X ⊗ X)).hom ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫
        (α_ X Y X).inv ≫ (β_ X Y).hom ▷ X = (α_ Y X X).inv := by
      calc
        (β_ Y (X ⊗ X)).hom ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫
            (α_ X Y X).inv ≫ (β_ X Y).hom ▷ X
            = (α_ Y X X).inv ≫
                ((α_ Y X X).hom ≫ (β_ Y (X ⊗ X)).hom ≫ (α_ X X Y).hom) ≫
                X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv ≫ (β_ X Y).hom ▷ X := by
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = (α_ Y X X).inv ≫
              ((β_ Y X).hom ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (β_ Y X).hom) ≫
              X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv ≫ (β_ X Y).hom ▷ X := by
              rw [← h3]
        _ = (α_ Y X X).inv := by
              simp only [Category.assoc, ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
                whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
                ← comp_whiskerRight, id_whiskerRight, Category.comp_id]
    have hstep1 :
        (β_ (X ⊗ Y) X).hom ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom =
          (α_ X Y X).hom ≫ X ◁ (β_ Y X).hom := by
      rw [h1]
      simp [Category.assoc, ← comp_whiskerRight_assoc]
    calc
      (β_ Y X).hom ▷ X ≫ (β_ (X ⊗ Y) X).hom ≫
          ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom) ≫
          (β_ X (X ⊗ Y)).hom ≫ (β_ X Y).hom ▷ X
          = (β_ Y X).hom ▷ X ≫
              ((β_ (X ⊗ Y) X).hom ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom) ≫
              (β_ X (X ⊗ Y)).hom ≫ (β_ X Y).hom ▷ X := by
            simp only [Category.assoc]
      _ = ((β_ Y X).hom ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (β_ Y X).hom) ≫
            (β_ X (X ⊗ Y)).hom ≫ (β_ X Y).hom ▷ X := by
            rw [hstep1]
            simp only [Category.assoc]
      _ = (α_ Y X X).hom ≫ ((β_ Y (X ⊗ X)).hom ≫ (β_ X X).hom ▷ Y) ≫
            (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv ≫ (β_ X Y).hom ▷ X := by
            rw [h3, h2]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫
            ((β_ Y (X ⊗ X)).hom ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫
              (α_ X Y X).inv ≫ (β_ X Y).hom ▷ X) := by
            rw [← braiding_naturality_right]
            simp only [Category.assoc]
      _ = (α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv := by
            rw [h3inv]
  have hconj :
      (β_ Y X).hom ≫
        leftPartialTrace X ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom) ≫
        (β_ X Y).hom = 𝟙 (Y ⊗ X) := by
    change (β_ Y X).hom ≫
      TracedSymmetricCategory.trace X
        ((β_ (X ⊗ Y) X).hom ≫ ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom) ≫
          (β_ X (X ⊗ Y)).hom) ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X)
    rw [← TracedSymmetricCategory.tightening_right, ← TracedSymmetricCategory.tightening_left]
    simp only [Category.assoc] at hhex ⊢
    rw [hhex, TracedSymmetricCategory.superposing, TracedSymmetricCategory.yanking, whiskerLeft_id]
  calc
    leftPartialTrace X ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom)
        = (β_ X Y).hom ≫
            ((β_ Y X).hom ≫
              leftPartialTrace X ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom) ≫
              (β_ X Y).hom) ≫ (β_ Y X).hom := by
          simp [Category.assoc]
    _ = 𝟙 (X ⊗ Y) := by rw [hconj, Category.id_comp, SymmetricCategory.symmetry]

/-- Leading adjacent braiding swap `adjBraidingSwapHom X (n + 2) 0` has left partial trace
`𝟙 (TauCeti.tensorPow X (n + 1))`. -/
theorem leftPartialTrace_adjBraidingSwapHom_zero (X : C) (n : ℕ) :
    leftPartialTrace X (TauCeti.adjBraidingSwapHom X (n + 2) ⟨0, by omega⟩) =
      𝟙 (TauCeti.tensorPow X (n + 1)) := by
  have h := TauCeti.adjBraidingSwapHom_zero X n
  change leftPartialTrace X (TauCeti.adjBraidingSwapHom X (n + 2) (0 : Fin (n + 1))) =
    𝟙 (X ⊗ TauCeti.tensorPow X n)
  rw [h]
  exact leftPartialTrace_leadingSwap X (TauCeti.tensorPow X n)

section LinearPartialTrace

variable {k : Type u} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] in
@[simp, grind =]
theorem leftPartialTrace_zero (X A B : C) :
    leftPartialTrace X (0 : X ⊗ A ⟶ X ⊗ B) = 0 := by
  simp [leftPartialTrace_def, compactClosedTrace_eq]

@[simp, grind =]
theorem leftPartialTrace_add (X : C) {A B : C} (f g : X ⊗ A ⟶ X ⊗ B) :
    leftPartialTrace X (f + g) = leftPartialTrace X f + leftPartialTrace X g := by
  simp only [leftPartialTrace_def, compactClosedTrace_eq, Preadditive.add_comp,
    Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight]

@[simp, grind =]
theorem leftPartialTrace_smul (X : C) {A B : C} (c : k) (f : X ⊗ A ⟶ X ⊗ B) :
    leftPartialTrace X (c • f) = c • leftPartialTrace X f := by
  simp only [leftPartialTrace_def, compactClosedTrace_eq, Linear.smul_comp, Linear.comp_smul,
    MonoidalLinear.smul_whiskerRight]

theorem leftPartialTrace_zsmul (X : C) {A B : C} (m : ℤ) (f : X ⊗ A ⟶ X ⊗ B) :
    leftPartialTrace X (m • f) = (m : k) • leftPartialTrace X f := by
  have h : m • f = (m : k) • f := by rw [Int.cast_smul_eq_zsmul]
  rw [h, leftPartialTrace_smul]

theorem leftPartialTrace_sum (X : C) {A B : C} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⊗ A ⟶ X ⊗ B)) :
    leftPartialTrace X (∑ i ∈ s, f i) = ∑ i ∈ s, leftPartialTrace X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, leftPartialTrace_add, ih, Finset.sum_insert ha]

/-- Left partial trace of `X ◁ g` multiplies `g` by `scalarDim hbij X`. -/
theorem leftPartialTrace_whiskerLeft
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) {A B : C} (g : A ⟶ B) :
    leftPartialTrace X (X ◁ g) = scalarDim hbij X • g := by
  have h1 : leftPartialTrace X (X ◁ g) = g ≫ compactClosedTrace X (𝟙 (B ⊗ X)) := by
    rw [leftPartialTrace_def, ← Category.assoc, ← braiding_naturality_left, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id]
    let _ : TracedSymmetricCategory C := TracedSymmetricCategory.ofRightRigid
    change TracedSymmetricCategory.trace X (g ▷ X) =
      g ≫ TracedSymmetricCategory.trace X (𝟙 (B ⊗ X))
    have ht := TracedSymmetricCategory.tightening_left (C := C) (X := X) g (𝟙 (B ⊗ X))
    simpa only [Category.comp_id] using ht
  rw [h1, compactClosedTrace_id_eq_whiskerLeft, quantumDim_eq_scalarDim_smul hbij X,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Full scalar trace of `leftPartialTrace X f` equals `scalarTrace hbij f`. -/
@[simp, grind =]
theorem scalarTrace_leftPartialTrace
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X A : C) (f : X ⊗ A ⟶ X ⊗ A) :
    scalarTrace hbij (leftPartialTrace X f) = scalarTrace hbij f := by
  rw [scalarTrace_def, scalarTrace_def, trace_leftPartialTrace]

end LinearPartialTrace

end LeftPartialTrace

/-! ### 3. Symmetric-Group Algebra Action and Cycle-Count Trace Formula -/

section SymmetricGroupAction

variable (k : Type u) [CommSemiring k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- Canonical `k`-algebra homomorphism `k[S_n] →ₐ[k] End (TauCeti.tensorPow X n)` extending the
symmetric-group braiding representation `TauCeti.tensorPowPermEnd X n`. -/
noncomputable def tensorPowAlgHom (X : C) (n : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k] End (TauCeti.tensorPow X n) :=
  MonoidAlgebra.lift k (End (TauCeti.tensorPow X n)) (Equiv.Perm (Fin n))
    (TauCeti.tensorPowPermEnd X n)

/-- Unfolding formula for `tensorPowAlgHom`. -/
theorem tensorPowAlgHom_def (X : C) (n : ℕ) :
    tensorPowAlgHom k X n =
      MonoidAlgebra.lift k (End (TauCeti.tensorPow X n)) (Equiv.Perm (Fin n))
        (TauCeti.tensorPowPermEnd X n) :=
  (rfl)

@[simp, grind =]
theorem tensorPowAlgHom_single (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) (c : k) :
    (tensorPowAlgHom k X n (MonoidAlgebra.single σ c)).asHom =
      c • TauCeti.tensorPowPerm X n σ := by
  rw [tensorPowAlgHom_def, MonoidAlgebra.lift_single]
  simp [TauCeti.tensorPowPerm_def]

/-- Explicit finite-sum expansion of `(tensorPowAlgHom k X n a).asHom`. -/
theorem tensorPowAlgHom_apply_asHom (X : C) (n : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    (tensorPowAlgHom k X n a).asHom =
      ∑ σ : Equiv.Perm (Fin n), a.coeff σ • TauCeti.tensorPowPerm X n σ := by
  have ha : a = ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single σ (a.coeff σ) := by
    ext σ
    simp [MonoidAlgebra.coeff_sum]
  conv_lhs => rw [ha]
  rw [map_sum]
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin n)))
      (g : Equiv.Perm (Fin n) → End (TauCeti.tensorPow X n)),
      (∑ σ ∈ s, g σ).asHom = ∑ σ ∈ s, (g σ).asHom := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun σ _ ↦ tensorPowAlgHom_single k X n σ (a.coeff σ)

/-- Naturality of `tensorPowAlgHom` with respect to `TauCeti.tensorPowMap f n`. -/
@[reassoc]
theorem tensorPowMap_comp_tensorPowAlgHom {X Y : C} (f : X ⟶ Y) (n : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    TauCeti.tensorPowMap f n ≫ (tensorPowAlgHom k Y n a).asHom =
      (tensorPowAlgHom k X n a).asHom ≫ TauCeti.tensorPowMap f n := by
  rw [tensorPowAlgHom_apply_asHom, tensorPowAlgHom_apply_asHom, Preadditive.comp_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Linear.comp_smul, Linear.smul_comp, TauCeti.tensorPowMap_comp_tensorPowPerm]

/-- Any `k`-linear braided strong monoidal functor intertwines `tensorPowAlgHom` via
`Functor.Monoidal.mapTensorPowIso`. -/
@[reassoc]
theorem map_tensorPowAlgHom_comp_mapTensorPowIso_hom
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (X : C) (n : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    F.map (tensorPowAlgHom k X n a).asHom ≫ (Functor.Monoidal.mapTensorPowIso F X n).hom =
      (Functor.Monoidal.mapTensorPowIso F X n).hom ≫ (tensorPowAlgHom k (F.obj X) n a).asHom := by
  rw [tensorPowAlgHom_apply_asHom, tensorPowAlgHom_apply_asHom, F.map_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [F.map_smul, Linear.smul_comp, Linear.comp_smul,
    Functor.Monoidal.map_tensorPowPerm_comp_mapTensorPowIso_hom]

end SymmetricGroupAction

section CycleCountFormula

variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [SymmetricCategory C] [RigidCategory C]

/-- Left partial trace of `tensorPowPerm X (n + 1) (permShiftSucc τ)` multiplies
`tensorPowPerm X n τ` by `scalarDim hbij X`. -/
theorem leftPartialTrace_tensorPowPerm_permShiftSucc
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) :
    leftPartialTrace X (TauCeti.tensorPowPerm X (n + 1) (TauCeti.permShiftSucc τ)) =
      scalarDim hbij X • TauCeti.tensorPowPerm X n τ := by
  rw [TauCeti.tensorPowPerm_permShiftSucc, leftPartialTrace_whiskerLeft hbij]

private theorem permShiftSucc_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    TauCeti.permShiftSucc (σ * τ) = TauCeti.permShiftSucc σ * TauCeti.permShiftSucc τ := by
  ext x
  cases x using Fin.cases with
  | zero => simp
  | succ i => simp

private theorem permShiftSucc_one (n : ℕ) :
    TauCeti.permShiftSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  cases x using Fin.cases with
  | zero => simp
  | succ i => simp

private theorem permShiftSucc_conj_swap_zero_succ {m : ℕ} (j : Fin (m + 1)) :
    let γ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    TauCeti.permShiftSucc γ *
        TauCeti.BraidGroup.transposition (n := m + 2) ⟨0, by omega⟩ *
        TauCeti.permShiftSucc γ =
      Equiv.swap (0 : Fin (m + 2)) j.succ := by
  intro γ
  have htr : TauCeti.BraidGroup.transposition (n := m + 2) ⟨0, by omega⟩ =
      Equiv.swap (0 : Fin (m + 2)) (0 : Fin (m + 1)).succ := by
    rw [TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  rw [htr]
  ext x
  cases x using Fin.cases with
  | zero =>
    simp only [Equiv.Perm.mul_apply, TauCeti.permShiftSucc_apply_zero, Equiv.swap_apply_left,
      TauCeti.permShiftSucc_apply_succ, γ]
  | succ i =>
    by_cases hi : i = j
    · subst hi
      simp only [Equiv.Perm.mul_apply, TauCeti.permShiftSucc_apply_succ, γ,
        Equiv.swap_apply_right, TauCeti.permShiftSucc_apply_zero]
    · by_cases h0 : i = 0
      · subst h0
        have hne : (0 : Fin (m + 1)) ≠ j := hi
        simp only [Equiv.Perm.mul_apply, TauCeti.permShiftSucc_apply_succ, γ,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
            ((Fin.succ_injective _).ne hne.symm),
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0)
            ((Fin.succ_injective _).ne hne)]
      · have hne1 : i.succ ≠ (0 : Fin (m + 1)).succ := (Fin.succ_injective _).ne h0
        have hne2 : i.succ ≠ j.succ := (Fin.succ_injective _).ne hi
        simp only [Equiv.Perm.mul_apply, TauCeti.permShiftSucc_apply_succ, γ,
          Equiv.swap_apply_of_ne_of_ne h0 hi,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) hne1,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) hne2]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Left partial trace of `tensorPowPerm X (n + 1) (Equiv.swap 0 j.succ * permShiftSucc τ)` equals
`tensorPowPerm X n τ`. -/
@[simp, grind =]
theorem leftPartialTrace_tensorPowPerm_swap_succ (X : C) {n : ℕ}
    (j : Fin n) (τ : Equiv.Perm (Fin n)) :
    leftPartialTrace X
        (TauCeti.tensorPowPerm X (n + 1)
          (Equiv.swap (0 : Fin (n + 1)) j.succ * TauCeti.permShiftSucc τ)) =
      TauCeti.tensorPowPerm X n τ := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let γ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    have hγ2 : γ * γ = 1 := Equiv.swap_mul_self 0 j
    have hconj :
        Equiv.swap (0 : Fin (m + 2)) j.succ * TauCeti.permShiftSucc τ =
          TauCeti.permShiftSucc γ *
            (TauCeti.BraidGroup.transposition (n := m + 2) ⟨0, by omega⟩ *
              TauCeti.permShiftSucc (γ * τ * γ)) *
            TauCeti.permShiftSucc γ := by
      have hsw := permShiftSucc_conj_swap_zero_succ j
      calc
        Equiv.swap (0 : Fin (m + 2)) j.succ * TauCeti.permShiftSucc τ
            = (TauCeti.permShiftSucc γ *
                TauCeti.BraidGroup.transposition (n := m + 2) ⟨0, by omega⟩ *
                TauCeti.permShiftSucc γ) * TauCeti.permShiftSucc τ *
                (TauCeti.permShiftSucc γ * TauCeti.permShiftSucc γ) := by
              rw [hsw, ← permShiftSucc_mul, hγ2, permShiftSucc_one, mul_one]
        _ = TauCeti.permShiftSucc γ *
              (TauCeti.BraidGroup.transposition (n := m + 2) ⟨0, by omega⟩ *
                TauCeti.permShiftSucc (γ * τ * γ)) *
              TauCeti.permShiftSucc γ := by
              simp only [permShiftSucc_mul, mul_assoc]
    rw [hconj, TauCeti.tensorPowPerm_mul, TauCeti.tensorPowPerm_mul, TauCeti.tensorPowPerm_mul,
      TauCeti.tensorPowPerm_permShiftSucc, TauCeti.tensorPowPerm_permShiftSucc,
      TauCeti.tensorPowPerm_transposition X (m + 2) ⟨0, by omega⟩,
      leftPartialTrace_tightening_left, leftPartialTrace_tightening_right,
      leftPartialTrace_tightening_left, leftPartialTrace_adjBraidingSwapHom_zero,
      Category.comp_id, ← TauCeti.tensorPowPerm_mul, ← TauCeti.tensorPowPerm_mul]
    have hsimp : γ * (γ * τ * γ) * γ = τ := by
      calc γ * (γ * τ * γ) * γ = (γ * γ) * τ * (γ * γ) := by group
      _ = τ := by rw [hγ2, one_mul, mul_one]
    rw [hsimp]

private theorem orbitCount_permShiftSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (TauCeti.permShiftSucc τ) = TauCeti.orbitCount τ + 1 := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x ↦ by
        cases x with
        | inl a => fin_cases a; rfl
        | inr b => simp
      right_inv := fun x ↦ by
        cases x using Fin.cases with
        | zero => rfl
        | succ i => simp }
  have hcong : e.permCongr ((1 : Equiv.Perm (Fin 1)).sumCongr τ) = TauCeti.permShiftSucc τ := by
    ext x
    cases x using Fin.cases with
    | zero => simp [e]
    | succ i => simp [e]
  rw [← hcong, Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_sumCongr,
    TauCeti.orbitCount_one, Nat.card_fin, add_comm]

private theorem orbitCount_swap_succ_mul_permShiftSucc {n : ℕ} (j : Fin n)
    (τ : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (Equiv.swap (0 : Fin (n + 1)) j.succ * TauCeti.permShiftSucc τ) =
      TauCeti.orbitCount τ := by
  have hnot : ¬ (TauCeti.permShiftSucc τ).SameCycle (0 : Fin (n + 1)) j.succ := by
    rintro ⟨m, hm⟩
    have hfix : ∀ z : ℤ, ((TauCeti.permShiftSucc τ) ^ z) (0 : Fin (n + 1)) = 0 := by
      intro z
      induction z with
      | zero => rfl
      | succ k ih =>
        rw [zpow_add_one, Equiv.Perm.mul_apply, TauCeti.permShiftSucc_apply_zero, ih]
      | pred k ih =>
        have hinv : (TauCeti.permShiftSucc τ)⁻¹ (0 : Fin (n + 1)) = 0 := by
          apply (TauCeti.permShiftSucc τ).injective
          simp
        rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
    rw [hfix] at hm
    exact Fin.succ_ne_zero j hm.symm
  have hstep := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
  rw [orbitCount_permShiftSucc] at hstep
  omega

private theorem decomposeFin_symm_eq {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p, τ) = Equiv.swap 0 p * TauCeti.permShiftSucc τ := by
  ext x
  cases x using Fin.cases with
  | zero => simp
  | succ i =>
    simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- **Cycle-count categorical trace formula**: for any permutation `σ : Equiv.Perm (Fin n)`, the
scalar categorical trace of `TauCeti.tensorPowPerm X n σ` equals
`(scalarDim hbij X) ^ (TauCeti.orbitCount σ)`. -/
theorem scalarTrace_tensorPowPerm
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      scalarTrace hbij (TauCeti.tensorPowPerm X n σ) =
        (scalarDim hbij X) ^ (TauCeti.orbitCount σ)
  | 0, σ => by
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    simp [TauCeti.tensorPow, TauCeti.orbitCount_one]
  | n + 1, σ => by
    obtain ⟨⟨p, τ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    rw [decomposeFin_symm_eq]
    cases p using Fin.cases with
    | zero =>
      have hone : Equiv.swap (0 : Fin (n + 1)) 0 * TauCeti.permShiftSucc τ =
          TauCeti.permShiftSucc τ := by
        rw [Equiv.swap_self]
        exact one_mul _
      rw [hone, ← scalarTrace_leftPartialTrace hbij X (TauCeti.tensorPow X n),
        leftPartialTrace_tensorPowPerm_permShiftSucc hbij, scalarTrace_smul,
        scalarTrace_tensorPowPerm hbij X n τ, orbitCount_permShiftSucc, pow_succ']
    | succ j =>
      rw [← scalarTrace_leftPartialTrace hbij X (TauCeti.tensorPow X n),
        leftPartialTrace_tensorPowPerm_swap_succ,
        scalarTrace_tensorPowPerm hbij X n τ, orbitCount_swap_succ_mul_permShiftSucc]

/-- Scalar categorical trace of an arbitrary group-algebra element `a : k[S_n]` acting on
`X^{\otimes n}`. -/
theorem scalarTrace_tensorPowAlgHom
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) (n : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    scalarTrace hbij (tensorPowAlgHom k X n a).asHom =
      ∑ σ : Equiv.Perm (Fin n), a.coeff σ * (scalarDim hbij X) ^ (TauCeti.orbitCount σ) := by
  rw [tensorPowAlgHom_apply_asHom, scalarTrace_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [scalarTrace_smul, scalarTrace_tensorPowPerm]

/-- **Partial-trace recursion for normalized antisymmetrizers** (Deligne 1990 §7; Deligne 2002
§1.7): over a field `k` of characteristic zero,
`leftPartialTrace X (antisymmetrizerLinear k X (n + 1)) = ((scalarDim X - n) / (n + 1)) • a_{X, n}`.
-/
theorem leftPartialTrace_antisymmetrizerLinear [CharZero k]
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) (n : ℕ) :
    leftPartialTrace X (CategoryTheory.antisymmetrizerLinear k X (n + 1)) =
      ((scalarDim hbij X - (n : k)) / ((n + 1 : ℕ) : k)) •
        CategoryTheory.antisymmetrizerLinear k X n := by
  rw [CategoryTheory.antisymmetrizerLinear_def, CategoryTheory.antisymmetrizerLinear_def,
    leftPartialTrace_smul, leftPartialTrace_sum]
  have hsum :
      (∑ σ : Equiv.Perm (Fin (n + 1)),
          leftPartialTrace X
            ((Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm X (n + 1) σ)) =
        (scalarDim hbij X - (n : k)) •
          ∑ τ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X n τ := by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    rw [Fin.sum_univ_succ]
    have hzero :
        (∑ τ : Equiv.Perm (Fin n),
            leftPartialTrace X
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, τ)) : ℤ) •
                TauCeti.tensorPowPerm X (n + 1) (Equiv.Perm.decomposeFin.symm (0, τ)))) =
          scalarDim hbij X •
            ∑ τ : Equiv.Perm (Fin n),
              (Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X n τ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hone : Equiv.Perm.decomposeFin.symm (0, τ) = TauCeti.permShiftSucc τ := by
        rw [decomposeFin_symm_eq, Equiv.swap_self]
        exact one_mul _
      rw [hone, TauCeti.sign_permShiftSucc, leftPartialTrace_zsmul (k := k),
        leftPartialTrace_tensorPowPerm_permShiftSucc hbij, smul_smul, mul_comm, ← smul_smul,
        Int.cast_smul_eq_zsmul]
    have hsucc :
        (∑ j : Fin n, ∑ τ : Equiv.Perm (Fin n),
            leftPartialTrace X
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (j.succ, τ)) : ℤ) •
                TauCeti.tensorPowPerm X (n + 1) (Equiv.Perm.decomposeFin.symm (j.succ, τ)))) =
          (-(n : k)) •
            ∑ τ : Equiv.Perm (Fin n),
              (Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X n τ := by
      have hterm : ∀ (j : Fin n) (τ : Equiv.Perm (Fin n)),
          leftPartialTrace X
            ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (j.succ, τ)) : ℤ) •
              TauCeti.tensorPowPerm X (n + 1) (Equiv.Perm.decomposeFin.symm (j.succ, τ))) =
            -((Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X n τ) := by
        intro j τ
        rw [decomposeFin_symm_eq, map_mul,
          Equiv.Perm.sign_swap (Fin.succ_ne_zero j).symm, TauCeti.sign_permShiftSucc,
          Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
          leftPartialTrace_zsmul (k := k), leftPartialTrace_tensorPowPerm_swap_succ,
          Int.cast_neg, neg_smul, Int.cast_smul_eq_zsmul]
      calc
        (∑ j : Fin n, ∑ τ : Equiv.Perm (Fin n),
            leftPartialTrace X
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (j.succ, τ)) : ℤ) •
                TauCeti.tensorPowPerm X (n + 1) (Equiv.Perm.decomposeFin.symm (j.succ, τ))))
            = ∑ _j : Fin n,
                -(∑ τ : Equiv.Perm (Fin n),
                    (Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X n τ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun τ _ ↦ hterm j τ
        _ = (-(n : k)) •
              ∑ τ : Equiv.Perm (Fin n),
                (Equiv.Perm.sign τ : ℤ) • TauCeti.tensorPowPerm X n τ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, neg_smul,
                Nat.cast_smul_eq_nsmul]
    rw [hzero, hsucc, sub_eq_add_neg, add_smul]
  rw [hsum, smul_smul, smul_smul]
  congr 1
  have hfac : ((n + 1).factorial : k) = ((n + 1 : ℕ) : k) * (n.factorial : k) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfac, mul_inv, div_eq_mul_inv]
  ring

end CycleCountFormula

end PaperLib.CategoryTheory.Monoidal.PreTannakian
