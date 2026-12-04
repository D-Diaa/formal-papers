/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Basic
public import PaperLib.AlgebraicTopology.Duality.PoincareDuality

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Chart Local Orientations, Singular Cap-Cup-Intersection Algebra, and Poincaré Symmetry

Bridges local homological orientations (`TauCeti.LocalOrientation`,
`TauCeti.localOrientationOfChart`, `TauCeti.localOrientationOfZeroDimChart`) with singular
cap-product Poincaré duality (`TopCat.singularCapWith`, `TopCat.singularIntersectionPairing`,
`TopologicalSpace.IsPoincareDualitySpace`, `TopologicalSpace.poincareCapEquiv`,
`AlgebraicTopology.truncatedEulerChar`). All proofs use standard Lean axioms only.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory Module

universe w

namespace AlgebraicTopology.LocalOrientCechMVInterop

/-! ### 1. Pair-Isomorphism and Homeomorphism Transport of Local Orientations -/

section LocalOrientationEquiv
variable {M N P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- Successive pair-isomorphism transports of a local orientation compose functorially. -/
theorem localOrientation_map_comp_simp {x : M} {y : N} {p : P} {d : ℕ}
    (z : TauCeti.LocalOrientation M x d)
    (e₁ : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N)))
    (e₂ : TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N)) ≅
      TopPair.ofSubset ({p}ᶜ : Set (TopCat.of P))) :
    (z.map e₁).map e₂ = z.map (e₁ ≪≫ e₂) := (z.map_trans e₁ e₂).symm

/-- Transporting along a pair isomorphism and then its inverse recovers `z`. -/
theorem localOrientation_map_symm_cancel {x : M} {y : N} {d : ℕ}
    (z : TauCeti.LocalOrientation M x d)
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))) :
    (z.map e).map e.symm = z := by
  rw [localOrientation_map_comp_simp, Iso.self_symm_id]; exact TauCeti.LocalOrientation.map_refl z

/-- Transporting along an inverse pair isomorphism and then forward recovers `w`. -/
theorem localOrientation_symm_map_cancel {x : M} {y : N} {d : ℕ}
    (w : TauCeti.LocalOrientation N y d)
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))) :
    (w.map e.symm).map e = w := by
  rw [localOrientation_map_comp_simp, Iso.symm_self_id]; exact TauCeti.LocalOrientation.map_refl w

/-- **Equivalence of local orientations induced by a pair isomorphism**. -/
def localOrientationMapEquiv {x : M} {y : N} {d : ℕ}
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))) :
    TauCeti.LocalOrientation M x d ≃ TauCeti.LocalOrientation N y d where
  toFun z := z.map e; invFun w := w.map e.symm
  left_inv z := localOrientation_map_symm_cancel z e
  right_inv w := localOrientation_symm_map_cancel w e

/-- Evaluation of `localOrientationMapEquiv` on a local orientation. -/
theorem localOrientationMapEquiv_apply {x : M} {y : N} {d : ℕ}
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N)))
    (z : TauCeti.LocalOrientation M x d) : localOrientationMapEquiv e z = z.map e := by rfl

/-- The inverse of `localOrientationMapEquiv e` is `localOrientationMapEquiv e.symm`. -/
@[simp] theorem localOrientationMapEquiv_symm {x : M} {y : N} {d : ℕ}
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))) :
    (localOrientationMapEquiv (d := d) e).symm = localOrientationMapEquiv e.symm := by rfl

/-- Cancellation of forward and inverse pair-isomorphism transport of local orientations. -/
@[simp] theorem localOrientationMapEquiv_symm_apply {x : M} {y : N} {d : ℕ}
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))) (z : TauCeti.LocalOrientation M x d) :
    localOrientationMapEquiv e.symm (localOrientationMapEquiv e z) = z :=
  localOrientation_map_symm_cancel z e

/-- Cancellation of inverse and forward pair-isomorphism transport of local orientations. -/
@[simp] theorem localOrientationMapEquiv_apply_symm {x : M} {y : N} {d : ℕ}
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))) (w : TauCeti.LocalOrientation N y d) :
    localOrientationMapEquiv e (localOrientationMapEquiv e.symm w) = w :=
  localOrientation_symm_map_cancel w e

/-- Pair-isomorphism transport commutes with local orientation reversal. -/
@[simp] theorem localOrientationMapEquiv_neg {x : M} {y : N} {d : ℕ}
    (e : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))) (z : TauCeti.LocalOrientation M x d) :
    localOrientationMapEquiv e (-z) = -localOrientationMapEquiv e z :=
  TauCeti.LocalOrientation.map_neg z e

/-- Pair-isomorphism transport along the identity pair isomorphism is the identity equivalence. -/
@[simp] theorem localOrientationMapEquiv_refl (x : M) (d : ℕ) :
    localOrientationMapEquiv (d := d) (Iso.refl (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) =
      Equiv.refl _ := by
  ext z; exact congrArg Subtype.val (TauCeti.LocalOrientation.map_refl z)

/-- Composition of pair-isomorphism equivalences matches composition of pair isomorphisms. -/
@[simp] theorem localOrientationMapEquiv_trans {x : M} {y : N} {p : P} {d : ℕ}
    (e₁ : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N)))
    (e₂ : TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N)) ≅
      TopPair.ofSubset ({p}ᶜ : Set (TopCat.of P))) :
    (localOrientationMapEquiv (d := d) e₁).trans (localOrientationMapEquiv e₂) =
      localOrientationMapEquiv (e₁ ≪≫ e₂) := by
  ext z; exact congrArg Subtype.val (localOrientation_map_comp_simp z e₁ e₂)

/-- Punctured pair isomorphism `(M, M \ {x}) ≅ (N, N \ {e x})` induced by `e : M ≃ₜ N`. -/
def homeomorphComplPairIso (e : M ≃ₜ N) (x : M) :
    TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ≅
      TopPair.ofSubset ({e x}ᶜ : Set (TopCat.of N)) :=
  TopPair.ofSubsetIso (X := TopCat.of M) (Y := TopCat.of N) e fun _ ↦
    not_iff_not.mpr e.injective.eq_iff.symm

private theorem fst_homeomorphComplPairIso {A B : Type w} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (x : A) (z) :
    TopPair.Hom.fst (homeomorphComplPairIso e x).hom z = e z := by
  rw [homeomorphComplPairIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply (TopCat.ofHom (X := TopCat.of A) (Y := TopCat.of B) e) _ z

/-- The punctured pair isomorphism induced by the identity homeomorphism is the identity. -/
@[simp] theorem homeomorphComplPairIso_refl (x : M) :
    homeomorphComplPairIso (Homeomorph.refl M) x =
      Iso.refl (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) := by
  apply Iso.ext; apply TopPair.hom_ext_of_fst; ext z; simp [homeomorphComplPairIso]; rfl

/-- The punctured pair isomorphism induced by a composite homeomorphism factors as a composite. -/
@[simp] theorem homeomorphComplPairIso_trans (e₁ : M ≃ₜ N) (e₂ : N ≃ₜ P) (x : M) :
    homeomorphComplPairIso (e₁.trans e₂) x =
      homeomorphComplPairIso e₁ x ≪≫ homeomorphComplPairIso e₂ (e₁ x) := by
  apply Iso.ext; apply TopPair.hom_ext_of_fst; ext z; rw [Iso.trans_hom, TopPair.Hom.fst_comp]
  change TopPair.Hom.fst (homeomorphComplPairIso (e₁.trans e₂) x).hom z =
    TopPair.Hom.fst (homeomorphComplPairIso e₂ (e₁ x)).hom
      (TopPair.Hom.fst (homeomorphComplPairIso e₁ x).hom z)
  rw [fst_homeomorphComplPairIso, fst_homeomorphComplPairIso, fst_homeomorphComplPairIso]; rfl

/-- **Equivalence of local orientations induced by a homeomorphism** `e : M ≃ₜ N`. -/
def localOrientationHomeomorphEquiv (e : M ≃ₜ N) (x : M) (d : ℕ) :
    TauCeti.LocalOrientation M x d ≃ TauCeti.LocalOrientation N (e x) d :=
  localOrientationMapEquiv (homeomorphComplPairIso e x)

/-- Evaluation of `localOrientationHomeomorphEquiv` as pair-isomorphism transport. -/
theorem localOrientationHomeomorphEquiv_apply (e : M ≃ₜ N) (x : M) (d : ℕ)
    (z : TauCeti.LocalOrientation M x d) :
    localOrientationHomeomorphEquiv e x d z = z.map (homeomorphComplPairIso e x) := by rfl

/-- Homeomorphism transport of local orientations commutes with orientation reversal. -/
@[simp] theorem localOrientationHomeomorphEquiv_neg (e : M ≃ₜ N) (x : M) (d : ℕ)
    (z : TauCeti.LocalOrientation M x d) :
    localOrientationHomeomorphEquiv e x d (-z) = -localOrientationHomeomorphEquiv e x d z :=
  localOrientationMapEquiv_neg (homeomorphComplPairIso e x) z

/-- The identity homeomorphism induces the identity equivalence on local orientations. -/
@[simp] theorem localOrientationHomeomorphEquiv_refl (x : M) (d : ℕ) :
    localOrientationHomeomorphEquiv (Homeomorph.refl M) x d = Equiv.refl _ := by
  rw [localOrientationHomeomorphEquiv, homeomorphComplPairIso_refl]
  exact localOrientationMapEquiv_refl x d

/-- Composition of homeomorphisms induces the composite equivalence on local orientations. -/
@[simp] theorem localOrientationHomeomorphEquiv_trans (e₁ : M ≃ₜ N) (e₂ : N ≃ₜ P)
    (x : M) (d : ℕ) :
    (localOrientationHomeomorphEquiv e₁ x d).trans
        (localOrientationHomeomorphEquiv e₂ (e₁ x) d) =
      localOrientationHomeomorphEquiv (e₁.trans e₂) x d := by
  simp [localOrientationHomeomorphEquiv]

/-- Inverse of `localOrientationHomeomorphEquiv e x d` as pair-isomorphism transport. -/
theorem localOrientationHomeomorphEquiv_symm_eq_mapEquiv (e : M ≃ₜ N) (x : M) (d : ℕ) :
    (localOrientationHomeomorphEquiv e x d).symm =
      localOrientationMapEquiv (homeomorphComplPairIso e x).symm := by rfl

/-- Underlying local homology formula via `TauCeti.localHomologyMap`. -/
theorem localOrientationHomeomorphEquiv_coe_val (e : M ≃ₜ N) (x : M) (d : ℕ)
    (z : TauCeti.LocalOrientation M x d) :
    (localOrientationHomeomorphEquiv e x d z).val =
      (TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (e : C(M, N))
        (fun _ hy ↦ Set.mem_singleton_iff.mpr
          (e.injective (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy)))) d) z.val := by
  have hpre : (e : C(M, N)) ⁻¹' {e x} ⊆ {x} := fun _ hy ↦
    Set.mem_singleton_iff.mpr (e.injective (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy)))
  rw [localOrientationHomeomorphEquiv_apply, TauCeti.LocalOrientation.coe_map,
    TauCeti.localHomologyMap_def (ModuleCat.of ℤ (ULift.{w} ℤ)) (e : C(M, N)) hpre d,
    homeomorphComplPairIso, TopPair.ofSubsetIso_hom]

end LocalOrientationEquiv

/-! ### 2. Chart Local Orientations, Sign Uniqueness, Cardinality Two, and Witnesses -/

section ChartLocalOrientations

/-- Every degree-`n + 1` local orientation in a chart domain agrees with the chart orientation
up to sign. -/
theorem localOrientationOfChart_eq_or_eq_neg {M E : Type w} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n + 1)
    (z : TauCeti.LocalOrientation M x (n + 1)) :
    z = TauCeti.localOrientationOfChart φ hx hn ∨
      z = -TauCeti.localOrientationOfChart φ hx hn :=
  ((TauCeti.localOrientationOfChart φ hx hn).property.eq_or_eq_neg
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx hn)
    z.property).imp Subtype.ext Subtype.ext

/-- Two `(n + 1)`-dimensional charts covering `x` induce local orientations equal up to sign. -/
theorem localOrientationOfChart_pair_eq_or_eq_neg {M E₁ E₂ : Type w} [TopologicalSpace M]
    [T2Space M] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] (φ₁ : OpenPartialHomeomorph M E₁) (φ₂ : OpenPartialHomeomorph M E₂)
    {x : M} (hx₁ : x ∈ φ₁.source) (hx₂ : x ∈ φ₂.source) {n : ℕ}
    (hn₁ : finrank ℝ E₁ = n + 1) (hn₂ : finrank ℝ E₂ = n + 1) :
    TauCeti.localOrientationOfChart φ₁ hx₁ hn₁ = TauCeti.localOrientationOfChart φ₂ hx₂ hn₂ ∨
      TauCeti.localOrientationOfChart φ₁ hx₁ hn₁ = -TauCeti.localOrientationOfChart φ₂ hx₂ hn₂ :=
  localOrientationOfChart_eq_or_eq_neg φ₂ hx₂ hn₂ (TauCeti.localOrientationOfChart φ₁ hx₁ hn₁)

/-- Every degree-`0` local orientation in a `0`-dimensional chart agrees with the chart orientation
up to sign. -/
theorem localOrientationOfZeroDimChart_eq_or_eq_neg {M E : Type w} [TopologicalSpace M]
    [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) (hn : finrank ℝ E = 0)
    (z : TauCeti.LocalOrientation M x 0) :
    z = TauCeti.localOrientationOfZeroDimChart φ hx hn ∨
      z = -TauCeti.localOrientationOfZeroDimChart φ hx hn :=
  ((TauCeti.localOrientationOfZeroDimChart φ hx hn).property.eq_or_eq_neg
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero (ModuleCat.of ℤ (ULift.{w} ℤ))
      φ hx hn) z.property).imp Subtype.ext Subtype.ext

/-- The chart-induced local orientation of a positive-dimensional chart differs from `-z`. -/
theorem localOrientationOfChart_neg_ne {M E : Type w} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n + 1) :
    -TauCeti.localOrientationOfChart φ hx hn ≠ TauCeti.localOrientationOfChart φ hx hn :=
  fun h ↦ (TauCeti.localOrientationOfChart φ hx hn).property.neg_ne
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx hn)
    (congrArg Subtype.val h)

/-- The zero-dimensional chart-induced local orientation differs from its reversal. -/
theorem localOrientationOfZeroDimChart_neg_ne {M E : Type w} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) (hn : finrank ℝ E = 0) :
    -TauCeti.localOrientationOfZeroDimChart φ hx hn ≠
      TauCeti.localOrientationOfZeroDimChart φ hx hn :=
  fun h ↦ (TauCeti.localOrientationOfZeroDimChart φ hx hn).property.neg_ne
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero (ModuleCat.of ℤ (ULift.{w} ℤ))
      φ hx hn) (congrArg Subtype.val h)

/-- Any local orientation at a point in an `(n + 1)`-dimensional chart differs from `-z`. -/
theorem localOrientation_neg_ne_of_chart {M E : Type w} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n + 1)
    (z : TauCeti.LocalOrientation M x (n + 1)) : -z ≠ z :=
  fun h ↦ z.property.neg_ne (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq
    (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx hn) (congrArg Subtype.val h)

/-- A point in an `(n + 1)`-dimensional chart has two degree-`(n + 1)` local orientations. -/
theorem nat_card_localOrientation_of_chart {M E : Type w} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n + 1) :
    Nat.card (TauCeti.LocalOrientation M x (n + 1)) = 2 :=
  TauCeti.nat_card_localOrientation
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx hn)

/-- A point in a zero-dimensional chart has two degree-`0` local orientations. -/
theorem nat_card_localOrientation_of_zero_dim_chart {M E : Type w} [TopologicalSpace M]
    [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) (hn : finrank ℝ E = 0) :
    Nat.card (TauCeti.LocalOrientation M x 0) = 2 :=
  TauCeti.nat_card_localOrientation (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero
    (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx hn)

/-- Outside the chart dimension `n`, `TauCeti.LocalOrientation M x k` is a subsingleton. -/
theorem subsingleton_localOrientation_of_chart_ne {M E : Type w} [TopologicalSpace M] [T1Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n k : ℕ}
    (hn : finrank ℝ E = n) (hk : k ≠ n) : Subsingleton (TauCeti.LocalOrientation M x k) := by
  have : Subsingleton (TauCeti.localHomology (A := ModuleCat.{w} ℤ)
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) k) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomology_complSingleton_of_ne (ModuleCat.of ℤ (ULift.{w} ℤ))
      φ hx hn hk)
  exact inferInstance

/-- Outside the chart dimension `n`, `TauCeti.LocalOrientation M x k` has cardinality `1`. -/
theorem nat_card_localOrientation_of_chart_ne {M E : Type w} [TopologicalSpace M] [T1Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n k : ℕ}
    (hn : finrank ℝ E = n) (hk : k ≠ n) : Nat.card (TauCeti.LocalOrientation M x k) = 1 := by
  have : Subsingleton (TauCeti.localHomology (A := ModuleCat.{w} ℤ)
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) k) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomology_complSingleton_of_ne (ModuleCat.of ℤ (ULift.{w} ℤ))
      φ hx hn hk)
  have : Subsingleton (TauCeti.LocalOrientation M x k) := inferInstance
  have : Nonempty (TauCeti.LocalOrientation M x k) :=
    ⟨⟨0, (TauCeti.isLocalOrientation_iff x k 0).2 fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩⟩
  exact Nat.card_unique

/-- **Euclidean punctured-line local orientation witness**. -/
theorem euclideanPunctured_localOrient_witness :
    ∃ z : TauCeti.LocalOrientation ℝ (0 : ℝ) 1,
      -z ≠ z ∧ Nat.card (TauCeti.LocalOrientation ℝ (0 : ℝ) 1) = 2 :=
  let φ := OpenPartialHomeomorph.refl ℝ
  ⟨TauCeti.localOrientationOfChart φ (Set.mem_univ _) (Module.finrank_self ℝ),
    localOrientationOfChart_neg_ne φ (Set.mem_univ _) (Module.finrank_self ℝ),
    nat_card_localOrientation_of_chart φ (Set.mem_univ _) (Module.finrank_self ℝ)⟩

/-- **Universe-polymorphic `(n + 1)`-dimensional Euclidean chart witness**. -/
theorem euclideanSpace_succ_localOrient_witness (n : ℕ) :
    (∃ z : TauCeti.LocalOrientation (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 0 (n + 1),
      -z ≠ z ∧ Nat.card (TauCeti.LocalOrientation
        (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 0 (n + 1)) = 2) ∧
      Nat.card (TauCeti.LocalOrientation (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 0 0) = 1 :=
  let φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1))))
  let hn : finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) = n + 1 :=
    TauCeti.finrank_euclideanSpace_ulift_fin (n + 1)
  ⟨⟨TauCeti.localOrientationOfChart φ (Set.mem_univ _) hn,
    localOrientationOfChart_neg_ne φ (Set.mem_univ _) hn,
    nat_card_localOrientation_of_chart φ (Set.mem_univ _) hn⟩,
    nat_card_localOrientation_of_chart_ne φ (Set.mem_univ _) hn (Nat.zero_ne_add_one n)⟩

/-- **Zero-dimensional Euclidean chart witness**. -/
theorem zeroDimEuclidean_localOrient_witness (k : ℕ) :
    (∃ z : TauCeti.LocalOrientation (EuclideanSpace ℝ (ULift.{w} (Fin 0))) 0 0, -z ≠ z ∧
      Nat.card (TauCeti.LocalOrientation (EuclideanSpace ℝ (ULift.{w} (Fin 0))) 0 0) = 2) ∧
      Nat.card (TauCeti.LocalOrientation (EuclideanSpace ℝ (ULift.{w} (Fin 0))) 0 (k + 1)) = 1 :=
  let φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{w} (Fin 0)))
  let hn : finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin 0))) = 0 :=
    TauCeti.finrank_euclideanSpace_ulift_fin 0
  ⟨⟨TauCeti.localOrientationOfZeroDimChart φ (Set.mem_univ _) hn,
    localOrientationOfZeroDimChart_neg_ne φ (Set.mem_univ _) hn,
    nat_card_localOrientation_of_zero_dim_chart φ (Set.mem_univ _) hn⟩,
    nat_card_localOrientation_of_chart_ne φ (Set.mem_univ _) hn (Nat.add_one_ne_zero k)⟩

private def punitZeroDimChart :
    OpenPartialHomeomorph PUnit.{w + 1} (EuclideanSpace ℝ (ULift.{w} (Fin 0))) :=
  ({ toFun := fun _ ↦ 0, invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ Subsingleton.elim _ _,
     right_inv := fun _ ↦ Subsingleton.elim _ _, continuous_toFun := continuous_of_discreteTopology,
     continuous_invFun := continuous_of_discreteTopology } :
      PUnit.{w + 1} ≃ₜ EuclideanSpace ℝ (ULift.{w} (Fin 0))).toOpenPartialHomeomorph

/-- **Zero-dimensional `PUnit` local orientation witness**. -/
theorem punit_localOrient_witness (k : ℕ) :
    (∃ z : TauCeti.LocalOrientation PUnit.{w + 1} PUnit.unit 0,
      -z ≠ z ∧ Nat.card (TauCeti.LocalOrientation PUnit.{w + 1} PUnit.unit 0) = 2) ∧
      Nat.card (TauCeti.LocalOrientation PUnit.{w + 1} PUnit.unit (k + 1)) = 1 :=
  let hn : finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin 0))) = 0 :=
    TauCeti.finrank_euclideanSpace_ulift_fin 0
  ⟨⟨TauCeti.localOrientationOfZeroDimChart punitZeroDimChart (Set.mem_univ _) hn,
    localOrientationOfZeroDimChart_neg_ne punitZeroDimChart (Set.mem_univ _) hn,
    nat_card_localOrientation_of_zero_dim_chart punitZeroDimChart (Set.mem_univ _) hn⟩,
    nat_card_localOrientation_of_chart_ne punitZeroDimChart (Set.mem_univ _) hn
      (Nat.add_one_ne_zero k)⟩

end ChartLocalOrientations

/-! ### 3. Orientation Reversal, Associativity, and Homeomorphism Transport -/

section CapAndIntersectionSignTransport

variable (X : TopCat.{w}) (R : Type w) [CommRing R]

/-- Evaluation of `TopCat.singularCapWith` directly in terms of `TopCat.singularCap`. -/
theorem singularCapWith_apply_eq_singularCap (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    X.singularCapWith R p q n h μ α =
      X.singularCap R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h α μ :=
  TopCat.singularCapWith_apply X R p q n h μ α

/-- Negating the homology class negates `TopCat.singularCapWith`. -/
theorem singularCapWith_neg (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCapWith R p q n h (-μ) = -X.singularCapWith R p q n h μ := by ext α; simp

/-- Reversing the orientation class preserves bijectivity of `TopCat.singularCapWith`. -/
theorem singularCapWith_bijective_neg_iff (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    Function.Bijective (X.singularCapWith R p q n h (-μ)) ↔
      Function.Bijective (X.singularCapWith R p q n h μ) := by
  have hc : ⇑(-X.singularCapWith R p q n h μ) =
      Neg.neg ∘ ⇑(X.singularCapWith R p q n h μ) := by ext α; simp
  rw [singularCapWith_neg, hc]; exact neg_involutive.bijective.of_comp_iff' _

/-- Pairing with the zero homology class gives the zero intersection form. -/
theorem singularIntersectionPairing_zero (p q n : ℕ) (h : p + q = n) :
    X.singularIntersectionPairing R p q n h 0 = 0 := by ext α β; simp

/-- Negating the homology class negates the singular intersection pairing. -/
theorem singularIntersectionPairing_neg (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularIntersectionPairing R p q n h (-μ) =
      -X.singularIntersectionPairing R p q n h μ := by ext α β; simp

/-- `TopCat.singularIntersectionPairing` is additive in the homology class. -/
theorem singularIntersectionPairing_add (p q n : ℕ) (h : p + q = n)
    (μ ν : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularIntersectionPairing R p q n h (μ + ν) =
      X.singularIntersectionPairing R p q n h μ +
        X.singularIntersectionPairing R p q n h ν := by ext α β; simp

/-- `TopCat.singularIntersectionPairing` is $R$-homogeneous in the homology class. -/
theorem singularIntersectionPairing_smul (p q n : ℕ) (h : p + q = n) (r : R)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularIntersectionPairing R p q n h (r • μ) =
      r • X.singularIntersectionPairing R p q n h μ := by ext α β; simp

/-- Applied form of orientation-reversal negation for `TopCat.singularIntersectionPairing`. -/
theorem singularIntersectionPairing_neg_apply (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularIntersectionPairing R p q n h (-μ) α β =
      -X.singularIntersectionPairing R p q n h μ α β := by
  rw [singularIntersectionPairing_neg]; rfl

/-- Orientation reversal preserves perfectness of `TopCat.singularIntersectionPairing`. -/
theorem singularIntersectionPairing_isPerfPair_neg_iff (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    (X.singularIntersectionPairing R p q n h (-μ)).IsPerfPair ↔
      (X.singularIntersectionPairing R p q n h μ).IsPerfPair := by
  rw [singularIntersectionPairing_neg]
  let eNeg : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p ≃ₗ[R]
      X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p :=
    { toLinearMap := -LinearMap.id, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg }
  have aux : ∀ B : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p →ₗ[R]
      X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q →ₗ[R] R,
      B.IsPerfPair → (-B).IsPerfPair := fun B hB ↦ by
    have : B.IsPerfPair := hB
    exact LinearMap.IsPerfPair.congr (p := B) eNeg (LinearEquiv.refl R _) (-B)
      (by ext α β; simp [eNeg])
  exact ⟨fun hn ↦ neg_neg (X.singularIntersectionPairing R p q n h μ) ▸ aux _ hn, aux _⟩

/-- Direct cap–Kronecker composition representation of `TopCat.singularIntersectionPairing`. -/
theorem singularIntersectionPairing_eq_cap_comp_kronecker (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularIntersectionPairing R p q n h μ α β =
      (X.singularCap R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h α ≫
        X.singularKronecker R q β) μ := by
  rw [TopCat.singularIntersectionPairing_apply,
    ← TopCat.singularCap_comp_singularKronecker X R (λ_ (ModuleCat.of R R)).inv p q n h α β]

/-- **Koszul graded symmetry of `TopCat.singularIntersectionPairing`**. -/
theorem singularIntersectionPairing_swap_sign (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularIntersectionPairing R q p n h' μ β α =
      ((-1 : ℤ) ^ (p * q)) • X.singularIntersectionPairing R p q n h μ α β := by
  have hbr : (β_ (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R))).hom ≫
      (λ_ (𝟙_ (ModuleCat.{w} R))).hom = (λ_ (𝟙_ (ModuleCat.{w} R))).hom := by
    rw [braiding_tensorUnit_left, Category.assoc, ← unitors_inv_equal, Iso.inv_hom_id,
      Category.comp_id]
  have hcup : X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
      q p n h' β α = ((-1 : ℤ) ^ (p * q)) • X.singularCup R (λ_ (ModuleCat.of R R)).inv
        (λ_ (ModuleCat.of R R)).hom p q n h α β :=
    X.singularCup_gradedComm_tensorUnit R hbr h α β
  rw [TopCat.singularIntersectionPairing_apply, TopCat.singularIntersectionPairing_apply, hcup,
    map_zsmul]; rfl

/-- Pairing the degree-`0` unit cocycle on the left evaluates `β` on `μ` via Kronecker. -/
theorem singularIntersectionPairing_const_left (n : ℕ) (h : 0 + n = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n) :
    X.singularIntersectionPairing R 0 n n h μ
        ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
          (X.constSingularCocycle R (𝟙 (ModuleCat.of R R)))) β =
      X.singularKronecker R n β μ := by
  rw [TopCat.singularIntersectionPairing_eq_singularKronecker_singularCapWith,
    TopCat.singularCapWith_constSingularCocycle_one]

/-- Pairing the degree-`0` unit cocycle on the right evaluates `α` on `μ` via Kronecker. -/
theorem singularIntersectionPairing_const_right (n : ℕ) (h : n + 0 = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n) :
    X.singularIntersectionPairing R n 0 n h μ α
        ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
          (X.constSingularCocycle R (𝟙 (ModuleCat.of R R)))) =
      X.singularKronecker R n α μ := by
  have hcup : X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom n 0 n h α
      ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
        (X.constSingularCocycle R (𝟙 (ModuleCat.of R R)))) = α :=
    X.singularCup_constSingularCocycle_right R (R := 𝟙_ (ModuleCat.{w} R))
      (S := 𝟙_ (ModuleCat.{w} R)) (M := 𝟙_ (ModuleCat.{w} R)) (N := 𝟙_ (ModuleCat.{w} R))
      (u := (λ_ (𝟙_ (ModuleCat.{w} R))).inv) (μ := (λ_ (𝟙_ (ModuleCat.{w} R))).hom)
      (e := 𝟙 (𝟙_ (ModuleCat.{w} R))) (η := 𝟙 (𝟙_ (ModuleCat.{w} R)))
      (by rw [unitors_inv_equal]) (by rw [unitors_equal, whiskerLeft_id, Category.id_comp]) h α
  rw [TopCat.singularIntersectionPairing_apply, hcup]

end CapAndIntersectionSignTransport

section CapAssocAndNaturality

/-- **Cap–cup–intersection associativity**. -/
theorem singularCapWith_intersectionPairing_assoc {X : TopCat.{w}} {R : Type w} [CommRing R]
    {p q r m n : ℕ} (hp : p + m = n) (hq : q + r = m) (hpqr : (p + q) + r = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q)
    (γ : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r) :
    X.singularIntersectionPairing R q r m hq (X.singularCapWith R p m n hp μ α) β γ =
      X.singularIntersectionPairing R (p + q) r n hpqr μ
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q (p + q) rfl α β) γ := by
  rw [TopCat.singularIntersectionPairing_eq_singularKronecker_singularCapWith,
    TopCat.singularCapWith_assoc X R hp hq hpqr μ α β,
    ← TopCat.singularIntersectionPairing_eq_singularKronecker_singularCapWith]

/-- **Naturality of `TopCat.singularIntersectionPairing`** under continuous maps `f : X ⟶ Y`. -/
theorem singularIntersectionPairing_naturality {X Y : TopCat.{w}} {R : Type w} [CommRing R]
    (f : X ⟶ Y) (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularIntersectionPairing R p q n h μ
        (TopCat.singularCohomologyMap f p α) (TopCat.singularCohomologyMap f q β) =
      Y.singularIntersectionPairing R p q n h
        (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f μ) α β := by
  rw [TopCat.singularIntersectionPairing_apply, TopCat.singularIntersectionPairing_apply,
    TopCat.singularCup_naturality, TopCat.singularKronecker_naturality]; rfl

end CapAssocAndNaturality

section HomeomorphPoincareTransport

variable (R : Type w) [CommRing R] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]

/-- Cohomology pullback linear equivalence `H^p(N; R) ≃ₗ[R] H^p(M; R)` induced by `e : M ≃ₜ N`. -/
def singularCohomologyHomeomorphEquiv (p : ℕ) (e : M ≃ₜ N) :
    (TopCat.of N).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p ≃ₗ[R]
      (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p :=
  ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) p).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e).op).toLinearEquiv

/-- Evaluation of `singularCohomologyHomeomorphEquiv` as `TopCat.singularCohomologyMap`. -/
@[simp] theorem singularCohomologyHomeomorphEquiv_apply (p : ℕ) (e : M ≃ₜ N)
    (α : (TopCat.of N).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    singularCohomologyHomeomorphEquiv R p e α =
      TopCat.singularCohomologyMap
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e).hom p α := by rfl

/-- Homology pushforward linear equivalence `H_q(M; R) ≃ₗ[R] H_q(N; R)` induced by `e : M ≃ₜ N`. -/
def singularHomologyHomeomorphEquiv (q : ℕ) (e : M ≃ₜ N) :
    ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj (TopCat.of M) ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj (TopCat.of N) :=
  (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e)).toLinearEquiv

/-- Evaluation of `singularHomologyHomeomorphEquiv` as `singularHomologyFunctor.map`. -/
@[simp] theorem singularHomologyHomeomorphEquiv_apply (q : ℕ) (e : M ≃ₜ N)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of M)) :
    singularHomologyHomeomorphEquiv R q e x =
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e).hom x := by rfl

/-- Pushforward of a degree-`n` singular homology class along a homeomorphism `e : M ≃ₜ N`. -/
def homeomorphPushforwardClass (n : ℕ) (e : M ≃ₜ N)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of M)) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj (TopCat.of N) :=
  singularHomologyHomeomorphEquiv R n e μ

/-- Pushing forward a homology class along a homeomorphism commutes with negation. -/
@[simp] theorem homeomorphPushforwardClass_neg (n : ℕ) (e : M ≃ₜ N)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of M)) :
    homeomorphPushforwardClass R n e (-μ) = -homeomorphPushforwardClass R n e μ := map_neg _ μ

/-- Pushing forward a homology class along the identity homeomorphism is the identity. -/
@[simp] theorem homeomorphPushforwardClass_refl (n : ℕ)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of M)) :
    homeomorphPushforwardClass R n (Homeomorph.refl M) μ = μ := by simp [homeomorphPushforwardClass]

/-- Pushing forward a homology class along a composite homeomorphism factors successively. -/
theorem homeomorphPushforwardClass_trans {P : Type w} [TopologicalSpace P] (n : ℕ)
    (e₁ : M ≃ₜ N) (e₂ : N ≃ₜ P)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of M)) :
    homeomorphPushforwardClass R n (e₁.trans e₂) μ =
      homeomorphPushforwardClass R n e₂ (homeomorphPushforwardClass R n e₁ μ) := by
  have hcomp : TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of P) (e₁.trans e₂) =
      TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e₁ ≪≫
        TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) e₂ := by ext x; rfl
  simp only [homeomorphPushforwardClass, singularHomologyHomeomorphEquiv_apply, hcomp,
    Iso.trans_hom, Functor.map_comp, ModuleCat.comp_apply]

/-- **Homeomorphism transport of `TopCat.singularCapWith`**. -/
theorem singularCapWith_homeomorphPushforward {p q n : ℕ} (hpq : p + q = n) (e : M ≃ₜ N)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (α : (TopCat.of N).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    (TopCat.of N).singularCapWith R p q n hpq (homeomorphPushforwardClass R n e μ) α =
      singularHomologyHomeomorphEquiv R q e ((TopCat.of M).singularCapWith R p q n hpq μ
        (singularCohomologyHomeomorphEquiv R p e α)) := by
  simpa [homeomorphPushforwardClass] using (TopCat.singularHomologyMap_singularCapWith R
    (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e).hom p q n hpq μ α).symm

/-- Bijectivity of `TopCat.singularCapWith` is preserved by homeomorphism pushforward. -/
theorem singularCapWith_bijective_homeomorphPushforward_iff {p q n : ℕ} (hpq : p + q = n)
    (e : M ≃ₜ N)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of M)) :
    Function.Bijective ((TopCat.of N).singularCapWith R p q n hpq
        (homeomorphPushforwardClass R n e μ)) ↔
      Function.Bijective ((TopCat.of M).singularCapWith R p q n hpq μ) := by
  have hfun : ⇑((TopCat.of N).singularCapWith R p q n hpq (homeomorphPushforwardClass R n e μ)) =
      ⇑(singularHomologyHomeomorphEquiv R q e) ∘ ⇑((TopCat.of M).singularCapWith R p q n hpq μ) ∘
        ⇑(singularCohomologyHomeomorphEquiv R p e) :=
    funext (singularCapWith_homeomorphPushforward R hpq e μ)
  rw [hfun, (singularHomologyHomeomorphEquiv R q e).bijective.of_comp_iff',
    (singularCohomologyHomeomorphEquiv R p e).bijective.of_comp_iff]

/-- **Homeomorphism transport of `TopCat.singularIntersectionPairing`**. -/
theorem singularIntersectionPairing_homeomorphPushforward {p q n : ℕ} (hpq : p + q = n)
    (e : M ≃ₜ N)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj (TopCat.of M))
    (α : (TopCat.of N).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : (TopCat.of N).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    (TopCat.of N).singularIntersectionPairing R p q n hpq
        (homeomorphPushforwardClass R n e μ) α β =
      (TopCat.of M).singularIntersectionPairing R p q n hpq μ
        (singularCohomologyHomeomorphEquiv R p e α)
        (singularCohomologyHomeomorphEquiv R q e β) := by
  simpa [homeomorphPushforwardClass] using (singularIntersectionPairing_naturality
    (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e).hom p q n hpq μ α β).symm

/-- Perfectness of `TopCat.singularIntersectionPairing` is preserved under homeomorphism. -/
theorem singularIntersectionPairing_isPerfPair_homeomorphPushforward_iff {p q n : ℕ}
    (hpq : p + q = n) (e : M ≃ₜ N)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of M)) :
    ((TopCat.of N).singularIntersectionPairing R p q n hpq
        (homeomorphPushforwardClass R n e μ)).IsPerfPair ↔
      ((TopCat.of M).singularIntersectionPairing R p q n hpq μ).IsPerfPair := by
  let B := (TopCat.of M).singularIntersectionPairing R p q n hpq μ
  let f := singularCohomologyHomeomorphEquiv R p e
  let g := singularCohomologyHomeomorphEquiv R q e
  have heq : (TopCat.of N).singularIntersectionPairing R p q n hpq
        (homeomorphPushforwardClass R n e μ) = B.compl₁₂ f.toLinearMap g.toLinearMap := by
    ext α β; exact singularIntersectionPairing_homeomorphPushforward R hpq e μ α β
  rw [heq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (B.compl₁₂ f.toLinearMap g.toLinearMap).IsPerfPair := h
    have hb : (B.compl₁₂ f.toLinearMap g.toLinearMap).compl₁₂ f.symm.toLinearMap
        g.symm.toLinearMap = B := by ext α β; simp [f, g]
    have hperf := LinearMap.IsPerfPair.compl₁₂ (B.compl₁₂ f.toLinearMap g.toLinearMap) f.symm g.symm
    rwa [hb] at hperf
  · have : B.IsPerfPair := h; exact LinearMap.IsPerfPair.compl₁₂ _ f g

/-- **Transported Poincaré cap equivalence along a homeomorphism**. -/
def poincareCapHomeomorphEquiv (n : ℕ) [TopologicalSpace.IsPoincareDualitySpace R n M]
    (e : M ≃ₜ N) {p q : ℕ} (hpq : p + q = n) :
    (TopCat.of N).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj (TopCat.of N) :=
  LinearEquiv.ofBijective
    ((TopCat.of N).singularCapWith R p q n hpq
      (homeomorphPushforwardClass R n e (TopologicalSpace.fundamentalClass R n M)))
    ((singularCapWith_bijective_homeomorphPushforward_iff R hpq e
      (TopologicalSpace.fundamentalClass R n M)).mpr
      (TopologicalSpace.IsPoincareDualitySpace.bijective_singularCapWith R n M hpq))

/-- Evaluation of `poincareCapHomeomorphEquiv` via `TopologicalSpace.poincareCapEquiv`. -/
theorem poincareCapHomeomorphEquiv_apply (n : ℕ)
    [TopologicalSpace.IsPoincareDualitySpace R n M] (e : M ≃ₜ N) {p q : ℕ} (hpq : p + q = n)
    (α : (TopCat.of N).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    poincareCapHomeomorphEquiv R n e hpq α = singularHomologyHomeomorphEquiv R q e
      (TopologicalSpace.poincareCapEquiv R n M hpq
        (singularCohomologyHomeomorphEquiv R p e α)) := by
  change (TopCat.of N).singularCapWith R p q n hpq
      (homeomorphPushforwardClass R n e (TopologicalSpace.fundamentalClass R n M)) α = _
  rw [singularCapWith_homeomorphPushforward, TopologicalSpace.poincareCapEquiv_apply]

end HomeomorphPoincareTransport

/-! ### 4. Alternating Betti Symmetry, Euler Char Corollaries, and Concrete Witnesses -/

section BettiSymmetryAndEulerCorollaries

variable (K : Type w) [Field K]

/-- **Alternating Betti symmetry formula** for `AlgebraicTopology.truncatedEulerChar`. -/
theorem truncatedEulerChar_poincareSymmetry (n : ℕ) (M : Type w) [TopologicalSpace M]
    [TopologicalSpace.IsPoincareDualitySpace K n M] :
    AlgebraicTopology.truncatedEulerChar K n M =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (TauCeti.bettiNumber K M (n - k) : ℤ) := by
  rw [AlgebraicTopology.truncatedEulerChar_def]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [TopologicalSpace.IsPoincareDualitySpace.bettiNumber_eq_sub K n M
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Cohomological Betti equality on a $K$-oriented Poincaré duality space. -/
theorem finrank_singularCohomology_eq_bettiNumber_of_poincare (n : ℕ) (M : Type w)
    [TopologicalSpace M] [TopologicalSpace.IsPoincareDualitySpace K n M] {p q : ℕ}
    (hpq : p + q = n) :
    finrank K ((TopCat.of M).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) =
      TauCeti.bettiNumber K M q := by
  rw [TopCat.finrank_singularCohomology, ← TauCeti.bettiNumber_def,
    TopologicalSpace.IsPoincareDualitySpace.bettiNumber_eq_of_add_eq K n M hpq]

/-- **Reflection law** for `AlgebraicTopology.truncatedEulerChar`. -/
theorem truncatedEulerChar_poincareReflection (n : ℕ) (M : Type w) [TopologicalSpace M]
    [TopologicalSpace.IsPoincareDualitySpace K n M] :
    AlgebraicTopology.truncatedEulerChar K n M =
      (-1 : ℤ) ^ n * AlgebraicTopology.truncatedEulerChar K n M :=
  TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_eq_neg_one_pow_mul K n M

/-- **Odd-dimensional vanishing** of `AlgebraicTopology.truncatedEulerChar`. -/
theorem truncatedEulerChar_poincare_odd_eq_zero {n : ℕ} (hn : Odd n) (M : Type w)
    [TopologicalSpace M] [TopologicalSpace.IsPoincareDualitySpace K n M] :
    AlgebraicTopology.truncatedEulerChar K n M = 0 :=
  TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_eq_zero_of_odd K n M hn

/-- **Odd-dimensional vanishing** of `TauCeti.eulerChar` on finite-CW-type PD spaces. -/
theorem eulerChar_poincare_odd_eq_zero {n : ℕ} (hn : Odd n) (M : Type w) [TopologicalSpace M]
    [TauCeti.FiniteCWType M] [TopologicalSpace.IsPoincareDualitySpace K n M] :
    TauCeti.eulerChar M = 0 :=
  TopologicalSpace.IsPoincareDualitySpace.eulerChar_eq_zero_of_odd K n M hn

/-- **Even-dimensional middle-degree decomposition** of `AlgebraicTopology.truncatedEulerChar`. -/
theorem truncatedEulerChar_poincare_two_mul (m : ℕ) (M : Type w) [TopologicalSpace M]
    [TopologicalSpace.IsPoincareDualitySpace K (2 * m) M] :
    AlgebraicTopology.truncatedEulerChar K (2 * m) M =
      (-1 : ℤ) ^ m * (TauCeti.bettiNumber K M m : ℤ) +
        2 * ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (TauCeti.bettiNumber K M k : ℤ) :=
  TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_two_mul K m M

/-- **Even-dimensional middle-degree parity congruence**:
$\chi_{2m}(M; K) \equiv b_m(M; K) \pmod 2$. -/
theorem truncatedEulerChar_poincare_two_mul_emod_two (m : ℕ) (M : Type w) [TopologicalSpace M]
    [TopologicalSpace.IsPoincareDualitySpace K (2 * m) M] :
    AlgebraicTopology.truncatedEulerChar K (2 * m) M % 2 =
      (TauCeti.bettiNumber K M m : ℤ) % 2 :=
  TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_two_mul_emod_two K m M

/-- Homeomorphic spaces have equal singular Betti numbers in every degree. -/
theorem bettiNumber_eq_of_homeomorph {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (j : ℕ) : TauCeti.bettiNumber K M j = TauCeti.bettiNumber K N j :=
  e.toHomotopyEquiv.bettiNumber_eq K j

/-- Homeomorphic spaces have equal `AlgebraicTopology.truncatedEulerChar`. -/
theorem truncatedEulerChar_eq_of_homeomorph {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (n : ℕ) :
    AlgebraicTopology.truncatedEulerChar K n M = AlgebraicTopology.truncatedEulerChar K n N := by
  simp only [AlgebraicTopology.truncatedEulerChar_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bettiNumber_eq_of_homeomorph K e k]

/-- Homeomorphic transfer of Poincaré duality and truncated Euler characteristic. -/
theorem truncatedEulerChar_poincare_homeomorph (n : ℕ) {M N : Type w} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace.IsPoincareDualitySpace K n M] (e : M ≃ₜ N) :
    TopologicalSpace.IsPoincareDualitySpace K n N ∧
      AlgebraicTopology.truncatedEulerChar K n M = AlgebraicTopology.truncatedEulerChar K n N :=
  ⟨(TopologicalSpace.Homeomorph.isPoincareDualitySpace_iff e).mp ‹_›,
    truncatedEulerChar_eq_of_homeomorph K e n⟩

/-- Homeomorphism invariance of `TauCeti.eulerChar` and `truncatedEulerChar` on PD spaces. -/
theorem eulerChar_eq_truncatedEulerChar_of_homeomorph (n : ℕ) {M N : Type w} [TopologicalSpace M]
    [TopologicalSpace N] [TauCeti.FiniteCWType M] [TauCeti.FiniteCWType N]
    [TopologicalSpace.IsPoincareDualitySpace K n M] (e : M ≃ₜ N) :
    TauCeti.eulerChar N = AlgebraicTopology.truncatedEulerChar K n M := by
  rw [← e.eulerChar_eq,
    TopologicalSpace.IsPoincareDualitySpace.eulerChar_eq_truncatedEulerChar K n M]

end BettiSymmetryAndEulerCorollaries

section ConcretePoincareWitnesses

/-- **Zero-dimensional `PUnit` Poincaré duality witness**. -/
theorem punit_poincare_truncatedEulerChar_and_perfPair (K : Type w) [Field K] :
    AlgebraicTopology.truncatedEulerChar K 0 PUnit.{w + 1} = 1 ∧
      ((TopCat.of PUnit.{w + 1}).singularIntersectionPairing K 0 0 0 rfl
        (TopologicalSpace.fundamentalClass K 0 PUnit.{w + 1})).IsPerfPair := by
  have hb0 : TauCeti.bettiNumber K PUnit.{w + 1} 0 = 1 := by
    rw [TauCeti.bettiNumber_def, ModuleCat.finrank_singularHomology_of_contractibleSpace
      (ModuleCat.of K K) (TopCat.of PUnit.{w + 1}) 0]; simp
  refine ⟨?_, TopologicalSpace.IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing
      K 0 PUnit.{w + 1} rfl⟩
  rw [AlgebraicTopology.truncatedEulerChar_zero, hb0]; rfl

/-- Exact Betti-number formula for Euclidean spheres `TopCat.sphere d`. -/
theorem sphere_bettiNumber (K : Type w) [Field K] (d k : ℕ) :
    TauCeti.bettiNumber K (TopCat.sphere.{w} d) k =
      (if k = d then 1 else 0) + (if k = 0 then 1 else 0) := by
  rw [TauCeti.bettiNumber_def]
  exact (ModuleCat.finrank_singularHomology_sphere (ModuleCat.of K K) d k).trans (by simp)

/-- Homeomorphic transfer of compactness and Poincaré duality on `TopCat.sphere (m + 1)`. -/
theorem compactSpace_and_poincare_of_homeomorph_sphere {M : Type w} [TopologicalSpace M]
    (R : Type w) [CommRing R] (m : ℕ) (e : TopCat.sphere.{w} (m + 1) ≃ₜ M) :
    CompactSpace M ∧ TopologicalSpace.IsPoincareDualitySpace R (m + 1) M :=
  ⟨e.compactSpace, (TopologicalSpace.Homeomorph.isPoincareDualitySpace_iff e).mp inferInstance⟩

/-- **Odd-dimensional sphere Poincaré witness**. -/
theorem sphere_odd_poincare_witness (K : Type w) [Field K] (m : ℕ) {p q : ℕ}
    (hpq : p + q = 2 * m + 1) :
    AlgebraicTopology.truncatedEulerChar K (2 * m + 1) (TopCat.sphere.{w} (2 * m + 1)) = 0 ∧
      ((TopCat.of (TopCat.sphere.{w} (2 * m + 1))).singularIntersectionPairing K p q (2 * m + 1)
        hpq (TopologicalSpace.fundamentalClass K (2 * m + 1)
          (TopCat.sphere.{w} (2 * m + 1)))).IsPerfPair :=
  ⟨truncatedEulerChar_poincare_odd_eq_zero K ⟨m, rfl⟩ (TopCat.sphere.{w} (2 * m + 1)),
    TopologicalSpace.IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing_of_finiteCWType
      K (2 * m + 1) (TopCat.sphere.{w} (2 * m + 1)) hpq⟩

/-- **Even-dimensional positive sphere Poincaré witness**. -/
theorem sphere_even_poincare_witness (K : Type w) [Field K] (m : ℕ) {p q : ℕ}
    (hpq : p + q = 2 * (m + 1)) :
    AlgebraicTopology.truncatedEulerChar K (2 * (m + 1)) (TopCat.sphere.{w} (2 * (m + 1))) = 2 ∧
      ((TopCat.of (TopCat.sphere.{w} (2 * (m + 1)))).singularIntersectionPairing K p q
        (2 * (m + 1)) hpq (TopologicalSpace.fundamentalClass K (2 * (m + 1))
          (TopCat.sphere.{w} (2 * (m + 1))))).IsPerfPair := by
  let S := TopCat.sphere.{w} (2 * (m + 1))
  have hχ : AlgebraicTopology.truncatedEulerChar K (2 * (m + 1)) S = 2 := by
    rw [truncatedEulerChar_poincare_two_mul K (m + 1) S]
    have hmid : TauCeti.bettiNumber K S (m + 1) = 0 := by
      rw [sphere_bettiNumber]; simp [show m + 1 ≠ 2 * (m + 1) by omega]
    have hlow : (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (TauCeti.bettiNumber K S k : ℤ)) =
        1 := by
      rw [Finset.sum_range_succ']
      have hrest : (∑ k ∈ Finset.range m,
          (-1 : ℤ) ^ (k + 1) * (TauCeti.bettiNumber K S (k + 1) : ℤ)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkm := Finset.mem_range.mp hk
          rw [sphere_bettiNumber]; simp [show k + 1 ≠ 2 * (m + 1) by omega]
      rw [hrest, sphere_bettiNumber]; simp
    rw [hmid, hlow]; norm_num
  have : TopologicalSpace.IsPoincareDualitySpace K (2 * (m + 1)) S := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; infer_instance
  exact ⟨hχ,
    TopologicalSpace.IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing_of_finiteCWType
      K (2 * (m + 1)) S hpq⟩

/-- **Local orientability vs. global non-compactness separation witness**. -/
theorem real_localOrient_nonPoincare_witness (K : Type) [Field K] :
    (∃ z : TauCeti.LocalOrientation ℝ (0 : ℝ) 1,
      -z ≠ z ∧ Nat.card (TauCeti.LocalOrientation ℝ (0 : ℝ) 1) = 2) ∧
      ¬ TopologicalSpace.IsPoincareDualitySpace K 1 ℝ :=
  ⟨euclideanPunctured_localOrient_witness,
    TopologicalSpace.not_isPoincareDualitySpace_one_real K⟩

end ConcretePoincareWitnesses

end AlgebraicTopology.LocalOrientCechMVInterop

end
