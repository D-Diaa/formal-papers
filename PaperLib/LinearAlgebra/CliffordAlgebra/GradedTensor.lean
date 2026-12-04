/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Superalgebra.Defs
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct

import PaperLib.Algebra.Superalgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# `ZMod 2`-Graded Tensor Superalgebras and the Graded Chevalley Product Isomorphism

Over an arbitrary commutative ring `R`, this module builds on the canonical total-degree grading
`TauCeti.gradedTensorGrading` of the Koszul-signed graded tensor product `𝒜 ᵍ⊗[R] ℬ` to connect
superalgebra involutions, functoriality of the Clifford parity grading, Chevalley's orthogonal-sum
isomorphism `CliffordAlgebra.prodEquiv`, and parity-separation / Koszul non-commutativity results:

1. **Super-tensor `ZMod 2`-grading API (`PaperLib.GradedTensorProduct`)**:
   - Identification of the underlying `AlgHom`s of `TauCeti.gradedTensorIncludeLeft` and
     `TauCeti.gradedTensorIncludeRight` (`toAlgHom_gradedTensorIncludeLeft`,
     `toAlgHom_gradedTensorIncludeRight`).
   - Action of `Superalgebra.parityInvolution` on pure graded tensors
     (`parityInvolution_gradedTensorGrading_tmul`), general parity separation for the multiplicative
     unit (`one_notMem_gradedTensorGrading_one`), and Koszul non-commutativity of odd pure
     tensors (`tmul_one_mul_one_tmul_ne_comm`).
2. **Graded Chevalley orthogonal-sum homomorphisms and grade-involution intertwining
   (`PaperLib.CliffordAlgebra`)**:
   - Coincidence of `CliffordAlgebra.involute` with `Superalgebra.parityInvolution (evenOdd Q)`
     (`involute_eq_parityInvolution`), and parity preservation of `CliffordAlgebra.map` along any
     quadratic isometry (`map_evenOdd_le`, `map_mem_evenOdd`).
   - Parity preservation and bidirectional characterizations for `CliffordAlgebra.ofProd` and
     `CliffordAlgebra.toProd` (`ofProd_mem_gradedTensorGrading`, `toProd_mem_evenOdd`,
     `ofProd_mem_gradedTensorGrading_iff`, `toProd_mem_evenOdd_iff`), upgrading Chevalley's
     orthogonal-sum maps to mutually inverse graded `R`-algebra homomorphisms
     `ofProdGradedAlgHom` and `toProdGradedAlgHom`.
   - Grade-involution intertwining for `toProd` and `ofProd` (`toProd_involute_tmul`,
     `toProd_map_involute`, `ofProd_involute`).
3. **Exterior parity separation and Koszul non-commutativity**:
   - `[Nontrivial R]` parity separation of `1 ᵍ⊗ₜ[R] 1`
     (`one_tmul_one_mem_and_notMem_gradedTensorGrading`) and `(2 : R) ≠ 0` Koszul
     non-commutativity (`exterior_tmul_mul_ne_comm`) on `evenOdd 0 ᵍ⊗[R] evenOdd 0` over
     `ExteriorAlgebra R R`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CliffordAlgebra.ofProdGradedAlgHom`: Chevalley's forward orthogonal-sum map
  `CliffordAlgebra.ofProd Q₁ Q₂` upgraded to a `ZMod 2`-graded `R`-algebra homomorphism.
- `PaperLib.CliffordAlgebra.toProdGradedAlgHom`: Chevalley's reverse orthogonal-sum map
  `CliffordAlgebra.toProd Q₁ Q₂` upgraded to a `ZMod 2`-graded `R`-algebra homomorphism.

## Main results

- `PaperLib.GradedTensorProduct.toAlgHom_gradedTensorIncludeLeft`,
  `PaperLib.GradedTensorProduct.toAlgHom_gradedTensorIncludeRight`,
  `PaperLib.GradedTensorProduct.parityInvolution_gradedTensorGrading_tmul`,
  `PaperLib.GradedTensorProduct.one_notMem_gradedTensorGrading_one`,
  `PaperLib.GradedTensorProduct.tmul_one_mul_one_tmul_ne_comm`: underlying algebra inclusions,
  parity-involution action on pure tensors, unit parity separation, and odd Koszul
  non-commutativity.
- `PaperLib.CliffordAlgebra.involute_eq_parityInvolution`,
  `PaperLib.CliffordAlgebra.map_evenOdd_le`, `PaperLib.CliffordAlgebra.map_mem_evenOdd`:
  parity-involution coincidence and isometry functoriality of `CliffordAlgebra.evenOdd`.
- `PaperLib.CliffordAlgebra.ofProd_mem_gradedTensorGrading`,
  `PaperLib.CliffordAlgebra.toProd_mem_evenOdd`,
  `PaperLib.CliffordAlgebra.ofProd_mem_gradedTensorGrading_iff`,
  `PaperLib.CliffordAlgebra.toProd_mem_evenOdd_iff`,
  `PaperLib.CliffordAlgebra.toProdGradedAlgHom_comp_ofProdGradedAlgHom`,
  `PaperLib.CliffordAlgebra.ofProdGradedAlgHom_comp_toProdGradedAlgHom`: graded Chevalley
  orthogonal-sum isomorphism.
- `PaperLib.CliffordAlgebra.toProd_involute_tmul`,
  `PaperLib.CliffordAlgebra.toProd_map_involute`, `PaperLib.CliffordAlgebra.ofProd_involute`:
  grade-involution intertwining under Chevalley's orthogonal-sum isomorphism.
- `PaperLib.CliffordAlgebra.one_tmul_one_mem_and_notMem_gradedTensorGrading`,
  `PaperLib.CliffordAlgebra.exterior_tmul_mul_ne_comm`: concrete exterior-algebra parity
  separation and Koszul non-commutativity results.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  §4.7, example (2), ISBN 3-540-64243-9, Zbl 0904.00001.
* [N. Bourbaki, *Algèbre. Chapitre IX*][bourbaki2007] (2007), Springer, §9, ISBN 978-3-540-35338-6.

## Tags

Clifford algebra, superalgebra, graded tensor product, Koszul sign, Chevalley isomorphism,
grade involution
-/

public section

open scoped DirectSum TensorProduct

namespace PaperLib

namespace GradedTensorProduct

section SuperGradingAPI

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The underlying `R`-algebra homomorphism of `TauCeti.gradedTensorIncludeLeft 𝒜 ℬ` is
`GradedTensorProduct.includeLeft 𝒜 ℬ`. -/
theorem toAlgHom_gradedTensorIncludeLeft :
    (TauCeti.gradedTensorIncludeLeft 𝒜 ℬ : A →ₐ[R] (𝒜 ᵍ⊗[R] ℬ)) =
      _root_.GradedTensorProduct.includeLeft 𝒜 ℬ :=
  AlgHom.ext fun a ↦ (TauCeti.gradedTensorIncludeLeft_apply 𝒜 ℬ a).trans
    (_root_.GradedTensorProduct.includeLeft_apply 𝒜 ℬ a).symm

/-- The underlying `R`-algebra homomorphism of `TauCeti.gradedTensorIncludeRight 𝒜 ℬ` is
`GradedTensorProduct.includeRight 𝒜 ℬ`. -/
theorem toAlgHom_gradedTensorIncludeRight :
    (TauCeti.gradedTensorIncludeRight 𝒜 ℬ : B →ₐ[R] (𝒜 ᵍ⊗[R] ℬ)) =
      _root_.GradedTensorProduct.includeRight 𝒜 ℬ :=
  AlgHom.ext fun b ↦ (TauCeti.gradedTensorIncludeRight_apply 𝒜 ℬ b).trans
    (_root_.GradedTensorProduct.includeRight_apply 𝒜 ℬ b).symm

/-- The parity involution of `TauCeti.gradedTensorGrading 𝒜 ℬ` acts factorwise on pure graded
tensors `a ᵍ⊗ₜ[R] b`. -/
theorem parityInvolution_gradedTensorGrading_tmul (a : A) (b : B) :
    Superalgebra.parityInvolution (TauCeti.gradedTensorGrading 𝒜 ℬ) (a ᵍ⊗ₜ[R] b) =
      Superalgebra.parityInvolution 𝒜 a ᵍ⊗ₜ[R] Superalgebra.parityInvolution ℬ b := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp [TauCeti.gradedTensor_zero_tmul]
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [TauCeti.gradedTensor_add_tmul, map_add, ha₁, ha₂]
  | @homogeneous i a =>
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp [TauCeti.gradedTensor_tmul_zero]
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [TauCeti.gradedTensor_tmul_add, map_add, hb₁, hb₂]
    | @homogeneous j b =>
      have htmul :
          (a : A) ᵍ⊗ₜ[R] (b : B) ∈ TauCeti.gradedTensorGrading 𝒜 ℬ (i + j) :=
        TauCeti.tmul_mem_gradedTensorGrading 𝒜 ℬ a.2 b.2
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · rw [zero_add] at htmul
        rw [Superalgebra.parityInvolution_of_mem_zero _ htmul,
          Superalgebra.parityInvolution_of_mem_zero 𝒜 a.2,
          Superalgebra.parityInvolution_of_mem_zero ℬ b.2]
      · rw [zero_add] at htmul
        rw [Superalgebra.parityInvolution_of_mem_one _ htmul,
          Superalgebra.parityInvolution_of_mem_zero 𝒜 a.2,
          Superalgebra.parityInvolution_of_mem_one ℬ b.2]
        simp only [_root_.GradedTensorProduct.tmul, TensorProduct.tmul_neg, map_neg]
      · rw [add_zero] at htmul
        rw [Superalgebra.parityInvolution_of_mem_one _ htmul,
          Superalgebra.parityInvolution_of_mem_one 𝒜 a.2,
          Superalgebra.parityInvolution_of_mem_zero ℬ b.2]
        simp only [_root_.GradedTensorProduct.tmul, TensorProduct.neg_tmul, map_neg]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11] at htmul
        rw [Superalgebra.parityInvolution_of_mem_zero _ htmul,
          Superalgebra.parityInvolution_of_mem_one 𝒜 a.2,
          Superalgebra.parityInvolution_of_mem_one ℬ b.2]
        simp only [_root_.GradedTensorProduct.tmul, TensorProduct.neg_tmul,
          TensorProduct.tmul_neg, neg_neg]

/-- In any nontrivial `ZMod 2`-graded tensor product `𝒜 ᵍ⊗[R] ℬ`, the multiplicative unit `1`
does not lie in the odd graded piece `TauCeti.gradedTensorGrading 𝒜 ℬ 1`. -/
theorem one_notMem_gradedTensorGrading_one [Nontrivial (𝒜 ᵍ⊗[R] ℬ)] :
    (1 : 𝒜 ᵍ⊗[R] ℬ) ∉ TauCeti.gradedTensorGrading 𝒜 ℬ 1 := by
  intro hmem1
  have hmem0 : (1 : 𝒜 ᵍ⊗[R] ℬ) ∈ TauCeti.gradedTensorGrading 𝒜 ℬ 0 :=
    SetLike.one_mem_graded (TauCeti.gradedTensorGrading 𝒜 ℬ)
  have hzero : (1 : 𝒜 ᵍ⊗[R] ℬ) = 0 :=
    (Submodule.mem_bot R).mp
      (Superalgebra.inf_eq_bot (TauCeti.gradedTensorGrading 𝒜 ℬ) ▸ ⟨hmem0, hmem1⟩)
  exact one_ne_zero hzero

/-- Odd pure tensors `a ᵍ⊗ₜ[R] 1` and `1 ᵍ⊗ₜ[R] b` fail to commute in `𝒜 ᵍ⊗[R] ℬ` whenever
`(2 : ℤ) • (a ᵍ⊗ₜ[R] b) ≠ 0`. -/
theorem tmul_one_mul_one_tmul_ne_comm {a : A} {b : B} (ha : a ∈ 𝒜 1) (hb : b ∈ ℬ 1)
    (h2 : (2 : ℤ) • (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) ≠ 0) :
    ((a ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) * ((1 : A) ᵍ⊗ₜ[R] b)) ≠
      (((1 : A) ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) * (a ᵍ⊗ₜ[R] (1 : B))) := by
  have hL : ((a ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) * ((1 : A) ᵍ⊗ₜ[R] b)) = a ᵍ⊗ₜ[R] b :=
    _root_.GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ a b
  have hR : (((1 : A) ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) * (a ᵍ⊗ₜ[R] (1 : B))) = -(a ᵍ⊗ₜ[R] b) := by
    have hmul := _root_.GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (1 : A)
      (⟨b, hb⟩ : ℬ 1) (⟨a, ha⟩ : 𝒜 1) (1 : B)
    simpa only [one_mul, mul_one, uzpow_one, Units.neg_smul, one_smul] using hmul
  intro heq
  rw [hL, hR] at heq
  apply h2
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.mp heq

end SuperGradingAPI

end GradedTensorProduct

namespace CliffordAlgebra

section GradedProd

open _root_.CliffordAlgebra

variable {R M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N] [Module R N]

/-- Over any commutative ring, `CliffordAlgebra.involute` coincides pointwise with
`Superalgebra.parityInvolution (evenOdd Q)`. -/
theorem involute_eq_parityInvolution (Q : QuadraticForm R M₁) (x : CliffordAlgebra Q) :
    involute x = Superalgebra.parityInvolution (evenOdd Q) x := by
  have hlin : (involute (Q := Q)).toLinearMap = Superalgebra.parityInvolution (evenOdd Q) := by
    refine Superalgebra.linearMap_ext (evenOdd Q) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · rw [AlgHom.toLinearMap_apply, involute_eq_of_mem_even ha,
        Superalgebra.parityInvolution_of_mem_zero _ ha]
    · rw [AlgHom.toLinearMap_apply, involute_eq_of_mem_odd ha,
        Superalgebra.parityInvolution_of_mem_one _ ha]
  exact LinearMap.congr_fun hlin x

/-- Every quadratic isometry `f : Q₁ →qᵢ Qₙ` induces a parity-preserving algebra map on
`CliffordAlgebra.evenOdd`. -/
theorem map_mem_evenOdd {Q₁ : QuadraticForm R M₁} {Qₙ : QuadraticForm R N} (f : Q₁ →qᵢ Qₙ)
    {i : ZMod 2} {x : CliffordAlgebra Q₁} (hx : x ∈ evenOdd Q₁ i) :
    map f x ∈ evenOdd Qₙ i := by
  have h11 : ∀ c : ZMod 2, (1 : ZMod 2) + (1 + c) = c := by decide
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · obtain ⟨r, rfl⟩ := exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgHom.commutes]
      exact SetLike.algebraMap_mem_graded _ _
    · obtain ⟨m, rfl⟩ := exists_ι_of_mem_range_ι_pow_one hv
      rw [map_apply_ι]
      exact ι_mem_evenOdd_one Qₙ (f m)
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι, mul_assoc, ← h11 i]
    exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Qₙ (f m₁))
      (SetLike.mul_mem_graded (ι_mem_evenOdd_one Qₙ (f m₂)) ih)

/-- Every quadratic isometry `f : Q₁ →qᵢ Qₙ` maps each graded submodule `evenOdd Q₁ i` into
`evenOdd Qₙ i`. -/
theorem map_evenOdd_le {Q₁ : QuadraticForm R M₁} {Qₙ : QuadraticForm R N} (f : Q₁ →qᵢ Qₙ)
    (i : ZMod 2) :
    (evenOdd Q₁ i).map (map f).toLinearMap ≤ evenOdd Qₙ i :=
  Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ map_mem_evenOdd f hx

variable (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂)

private lemma ofProd_ι_mem_gradedTensorGrading_one (m : M₁ × M₂) :
    ofProd Q₁ Q₂ (ι (Q₁.prod Q₂) m) ∈
      TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂) 1 := by
  rcases m with ⟨m₁, m₂⟩
  rw [ofProd_ι_mk]
  refine add_mem ?_ ?_
  · simpa only [add_zero] using TauCeti.tmul_mem_gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂)
      (ι_mem_evenOdd_one Q₁ m₁) (SetLike.one_mem_graded (evenOdd Q₂))
  · simpa only [zero_add] using TauCeti.tmul_mem_gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂)
      (SetLike.one_mem_graded (evenOdd Q₁)) (ι_mem_evenOdd_one Q₂ m₂)

/-- Chevalley's forward orthogonal-sum map `CliffordAlgebra.ofProd Q₁ Q₂` preserves
`ZMod 2`-parity. -/
theorem ofProd_mem_gradedTensorGrading {i : ZMod 2} {x : CliffordAlgebra (Q₁.prod Q₂)}
    (hx : x ∈ evenOdd (Q₁.prod Q₂) i) :
    ofProd Q₁ Q₂ x ∈ TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂) i := by
  have h11 : ∀ c : ZMod 2, (1 : ZMod 2) + (1 + c) = c := by decide
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · obtain ⟨r, rfl⟩ := exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgHom.commutes]
      exact SetLike.algebraMap_mem_graded _ _
    · obtain ⟨m, rfl⟩ := exists_ι_of_mem_range_ι_pow_one hv
      exact ofProd_ι_mem_gradedTensorGrading_one Q₁ Q₂ m
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, map_mul, mul_assoc, ← h11 i]
    exact SetLike.mul_mem_graded (ofProd_ι_mem_gradedTensorGrading_one Q₁ Q₂ m₁)
      (SetLike.mul_mem_graded (ofProd_ι_mem_gradedTensorGrading_one Q₁ Q₂ m₂) ih)

private lemma toProd_tmul_eq_mul_map (a : CliffordAlgebra Q₁) (b : CliffordAlgebra Q₂) :
    toProd Q₁ Q₂ (a ᵍ⊗ₜ[R] b) = map (.inl Q₁ Q₂) a * map (.inr Q₁ Q₂) b :=
  _root_.GradedTensorProduct.lift_tmul _ _ _ _ _ a b

/-- Chevalley's reverse orthogonal-sum map `CliffordAlgebra.toProd Q₁ Q₂` preserves
`ZMod 2`-parity. -/
theorem toProd_mem_evenOdd {k : ZMod 2} {x : evenOdd Q₁ ᵍ⊗[R] evenOdd Q₂}
    (hx : x ∈ TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂) k) :
    toProd Q₁ Q₂ x ∈ evenOdd (Q₁.prod Q₂) k := by
  refine TauCeti.gradedTensorGrading_le (evenOdd Q₁) (evenOdd Q₂)
    (C := (evenOdd (Q₁.prod Q₂) k).comap (toProd Q₁ Q₂).toLinearMap)
    (fun i a ha b hb ↦ ?_) hx
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, toProd_tmul_eq_mul_map]
  exact (add_sub_cancel i k) ▸ SetLike.mul_mem_graded (map_mem_evenOdd (.inl Q₁ Q₂) ha)
    (map_mem_evenOdd (.inr Q₁ Q₂) hb)

/-- Chevalley's forward map `CliffordAlgebra.ofProd Q₁ Q₂` sends `x` into degree `i` if and only
if `x` has degree `i` in `CliffordAlgebra (Q₁.prod Q₂)`. -/
theorem ofProd_mem_gradedTensorGrading_iff {i : ZMod 2} {x : CliffordAlgebra (Q₁.prod Q₂)} :
    ofProd Q₁ Q₂ x ∈ TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂) i ↔
      x ∈ evenOdd (Q₁.prod Q₂) i := by
  refine ⟨fun hx ↦ ?_, ofProd_mem_gradedTensorGrading Q₁ Q₂⟩
  have hid := AlgHom.congr_fun (toProd_comp_ofProd Q₁ Q₂) x
  dsimp only [AlgHom.comp_apply, AlgHom.id_apply] at hid
  rw [← hid]
  exact toProd_mem_evenOdd Q₁ Q₂ hx

/-- Chevalley's reverse map `CliffordAlgebra.toProd Q₁ Q₂` sends `x` into degree `i` if and only if
`x` has degree `i` in `TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂)`. -/
theorem toProd_mem_evenOdd_iff {i : ZMod 2} {x : evenOdd Q₁ ᵍ⊗[R] evenOdd Q₂} :
    toProd Q₁ Q₂ x ∈ evenOdd (Q₁.prod Q₂) i ↔
      x ∈ TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂) i := by
  refine ⟨fun hx ↦ ?_, toProd_mem_evenOdd Q₁ Q₂⟩
  have hid := AlgHom.congr_fun (ofProd_comp_toProd Q₁ Q₂) x
  dsimp only [AlgHom.comp_apply, AlgHom.id_apply] at hid
  rw [← hid]
  exact ofProd_mem_gradedTensorGrading Q₁ Q₂ hx

/-- Chevalley's forward orthogonal-sum homomorphism `CliffordAlgebra.ofProd Q₁ Q₂` upgraded to a
`ZMod 2`-graded `R`-algebra homomorphism. -/
noncomputable def ofProdGradedAlgHom :
    evenOdd (Q₁.prod Q₂) →ₐᵍ[R]
      TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂) where
  toAlgHom := ofProd Q₁ Q₂
  map_mem hx := ofProd_mem_gradedTensorGrading Q₁ Q₂ hx

/-- Pointwise evaluation `ofProdGradedAlgHom Q₁ Q₂ x = ofProd Q₁ Q₂ x`. -/
@[simp, grind =]
theorem ofProdGradedAlgHom_apply (x : CliffordAlgebra (Q₁.prod Q₂)) :
    ofProdGradedAlgHom Q₁ Q₂ x = ofProd Q₁ Q₂ x :=
  (rfl)

/-- The underlying `AlgHom` of `ofProdGradedAlgHom Q₁ Q₂` is `ofProd Q₁ Q₂`. -/
@[simp, grind =]
theorem toAlgHom_ofProdGradedAlgHom :
    (ofProdGradedAlgHom Q₁ Q₂ :
      CliffordAlgebra (Q₁.prod Q₂) →ₐ[R] (evenOdd Q₁ ᵍ⊗[R] evenOdd Q₂)) = ofProd Q₁ Q₂ :=
  (rfl)

/-- Chevalley's reverse orthogonal-sum homomorphism `CliffordAlgebra.toProd Q₁ Q₂` upgraded to a
`ZMod 2`-graded `R`-algebra homomorphism. -/
noncomputable def toProdGradedAlgHom :
    TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂) →ₐᵍ[R]
      evenOdd (Q₁.prod Q₂) where
  toAlgHom := toProd Q₁ Q₂
  map_mem hx := toProd_mem_evenOdd Q₁ Q₂ hx

/-- Pointwise evaluation `toProdGradedAlgHom Q₁ Q₂ x = toProd Q₁ Q₂ x`. -/
@[simp, grind =]
theorem toProdGradedAlgHom_apply (x : evenOdd Q₁ ᵍ⊗[R] evenOdd Q₂) :
    toProdGradedAlgHom Q₁ Q₂ x = toProd Q₁ Q₂ x :=
  (rfl)

/-- The underlying `AlgHom` of `toProdGradedAlgHom Q₁ Q₂` is `toProd Q₁ Q₂`. -/
@[simp, grind =]
theorem toAlgHom_toProdGradedAlgHom :
    (toProdGradedAlgHom Q₁ Q₂ :
      (evenOdd Q₁ ᵍ⊗[R] evenOdd Q₂) →ₐ[R] CliffordAlgebra (Q₁.prod Q₂)) = toProd Q₁ Q₂ :=
  (rfl)

/-- `toProdGradedAlgHom` is a left inverse to `ofProdGradedAlgHom` as a `GradedAlgHom`. -/
@[simp, grind =]
theorem toProdGradedAlgHom_comp_ofProdGradedAlgHom :
    (toProdGradedAlgHom Q₁ Q₂).comp (ofProdGradedAlgHom Q₁ Q₂) =
      GradedAlgHom.id R (evenOdd (Q₁.prod Q₂)) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  simpa only [GradedAlgHom.comp_toAlgHom, toAlgHom_toProdGradedAlgHom,
    toAlgHom_ofProdGradedAlgHom, GradedAlgHom.id_toAlgHom] using toProd_comp_ofProd Q₁ Q₂

/-- `ofProdGradedAlgHom` is a left inverse to `toProdGradedAlgHom` as a `GradedAlgHom`. -/
@[simp, grind =]
theorem ofProdGradedAlgHom_comp_toProdGradedAlgHom :
    (ofProdGradedAlgHom Q₁ Q₂).comp (toProdGradedAlgHom Q₁ Q₂) =
      GradedAlgHom.id R (TauCeti.gradedTensorGrading (evenOdd Q₁) (evenOdd Q₂)) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  simpa only [GradedAlgHom.comp_toAlgHom, toAlgHom_toProdGradedAlgHom,
    toAlgHom_ofProdGradedAlgHom, GradedAlgHom.id_toAlgHom] using ofProd_comp_toProd Q₁ Q₂

/-- Pointwise left inverse identity `toProdGradedAlgHom Q₁ Q₂ (ofProdGradedAlgHom Q₁ Q₂ x) = x`. -/
theorem toProdGradedAlgHom_ofProdGradedAlgHom (x : CliffordAlgebra (Q₁.prod Q₂)) :
    toProdGradedAlgHom Q₁ Q₂ (ofProdGradedAlgHom Q₁ Q₂ x) = x :=
  GradedAlgHom.congr_fun (toProdGradedAlgHom_comp_ofProdGradedAlgHom Q₁ Q₂) x

/-- Pointwise right inverse identity
`ofProdGradedAlgHom Q₁ Q₂ (toProdGradedAlgHom Q₁ Q₂ x) = x`. -/
theorem ofProdGradedAlgHom_toProdGradedAlgHom (x : evenOdd Q₁ ᵍ⊗[R] evenOdd Q₂) :
    ofProdGradedAlgHom Q₁ Q₂ (toProdGradedAlgHom Q₁ Q₂ x) = x :=
  GradedAlgHom.congr_fun (ofProdGradedAlgHom_comp_toProdGradedAlgHom Q₁ Q₂) x

/-- `toProd Q₁ Q₂` intertwines `involute` on pure graded tensors with `involute` on
`Q₁.prod Q₂`. -/
theorem toProd_involute_tmul (x : CliffordAlgebra Q₁) (y : CliffordAlgebra Q₂) :
    toProd Q₁ Q₂ (involute x ᵍ⊗ₜ[R] involute y) = involute (toProd Q₁ Q₂ (x ᵍ⊗ₜ[R] y)) := by
  rw [toProd_tmul_eq_mul_map, toProd_tmul_eq_mul_map, map_mul,
    map_involute (.inl Q₁ Q₂), map_involute (.inr Q₁ Q₂)]

/-- `toProd Q₁ Q₂` intertwines `TensorProduct.map involute involute` with `involute` on
`CliffordAlgebra (Q₁.prod Q₂)`. -/
theorem toProd_map_involute (z : CliffordAlgebra Q₁ ⊗[R] CliffordAlgebra Q₂) :
    toProd Q₁ Q₂ (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂)
        (TensorProduct.map (involute (Q := Q₁)).toLinearMap (involute (Q := Q₂)).toLinearMap z)) =
      involute (toProd Q₁ Q₂ (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂) z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact toProd_involute_tmul Q₁ Q₂ x y
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

/-- `ofProd Q₁ Q₂` intertwines the grade involution `involute` on `CliffordAlgebra (Q₁.prod Q₂)`
with `TensorProduct.map involute involute` on the underlying tensor product. -/
theorem ofProd_involute (x : CliffordAlgebra (Q₁.prod Q₂)) :
    (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂)).symm (ofProd Q₁ Q₂ (involute x)) =
      TensorProduct.map (involute (Q := Q₁)).toLinearMap (involute (Q := Q₂)).toLinearMap
        ((_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂)).symm (ofProd Q₁ Q₂ x)) := by
  set z := (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂)).symm (ofProd Q₁ Q₂ x)
  have hx : x = toProd Q₁ Q₂ (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂) z) := by
    rw [_root_.GradedTensorProduct.symm_of_of]
    exact (AlgHom.congr_fun (toProd_comp_ofProd Q₁ Q₂) x).symm
  have hinv := congrArg (fun u ↦ (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂)).symm
      (ofProd Q₁ Q₂ u)) (toProd_map_involute Q₁ Q₂ z).symm
  have hcancel (w : CliffordAlgebra Q₁ ⊗[R] CliffordAlgebra Q₂) :
      (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂)).symm
        (ofProd Q₁ Q₂ (toProd Q₁ Q₂
          (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂) w))) = w := by
    have hcomp := AlgHom.congr_fun (ofProd_comp_toProd Q₁ Q₂)
      (_root_.GradedTensorProduct.of R (evenOdd Q₁) (evenOdd Q₂) w)
    dsimp only [AlgHom.comp_apply, AlgHom.id_apply] at hcomp
    rw [hcomp, _root_.GradedTensorProduct.of_symm_of]
  rw [← hx, hcancel] at hinv
  exact hinv

end GradedProd

section ExteriorExamples

open _root_.CliffordAlgebra

variable {R : Type*} [CommRing R]

private noncomputable def exteriorRetract (f : ExteriorAlgebra R R →ₗ[R] R) :
    (evenOdd (0 : QuadraticForm R R) ᵍ⊗[R] evenOdd (0 : QuadraticForm R R)) →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map f f ∘ₗ
    (_root_.GradedTensorProduct.of R (evenOdd (0 : QuadraticForm R R))
      (evenOdd (0 : QuadraticForm R R))).symm.toLinearMap

private lemma exteriorRetract_tmul (f : ExteriorAlgebra R R →ₗ[R] R)
    (x y : ExteriorAlgebra R R) :
    exteriorRetract f (x ᵍ⊗ₜ[R] y) = f x * f y := rfl

private lemma nontrivial_gradedTensor_exteriorAlgebra [Nontrivial R] :
    Nontrivial (evenOdd (0 : QuadraticForm R R) ᵍ⊗[R] evenOdd (0 : QuadraticForm R R)) := by
  refine ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R) ?_⟩⟩
  have hmap := congrArg
    (exteriorRetract (ExteriorAlgebra.algebraMapInv (R := R) (M := R)).toLinearMap) h
  change exteriorRetract _ ((1 : ExteriorAlgebra R R) ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R R)) =
    exteriorRetract _ 0 at hmap
  simp only [exteriorRetract_tmul, AlgHom.toLinearMap_apply, map_one, mul_one, map_zero] at hmap
  exact hmap

/-- Over any nontrivial commutative ring `R`, the unit graded tensor
`(1 : ExteriorAlgebra R R) ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R R)` lies in the even piece
`TauCeti.gradedTensorGrading _ _ 0` and does not lie in the odd piece
`TauCeti.gradedTensorGrading _ _ 1`. -/
theorem one_tmul_one_mem_and_notMem_gradedTensorGrading [Nontrivial R] :
    ((1 : ExteriorAlgebra R R) ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R R) :
        evenOdd (0 : QuadraticForm R R) ᵍ⊗[R] evenOdd (0 : QuadraticForm R R)) ∈
        TauCeti.gradedTensorGrading (evenOdd (0 : QuadraticForm R R))
          (evenOdd (0 : QuadraticForm R R)) 0 ∧
      ((1 : ExteriorAlgebra R R) ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R R) :
        evenOdd (0 : QuadraticForm R R) ᵍ⊗[R] evenOdd (0 : QuadraticForm R R)) ∉
        TauCeti.gradedTensorGrading (evenOdd (0 : QuadraticForm R R))
          (evenOdd (0 : QuadraticForm R R)) 1 := by
  let _ : Nontrivial (evenOdd (0 : QuadraticForm R R) ᵍ⊗[R] evenOdd (0 : QuadraticForm R R)) :=
    nontrivial_gradedTensor_exteriorAlgebra
  exact ⟨SetLike.one_mem_graded _,
    GradedTensorProduct.one_notMem_gradedTensorGrading_one _ _⟩

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, the odd graded generators
`ExteriorAlgebra.ι R 1 ᵍ⊗ₜ 1` and `1 ᵍ⊗ₜ ExteriorAlgebra.ι R 1` fail to commute in the Koszul
tensor product `evenOdd 0 ᵍ⊗[R] evenOdd 0`. -/
theorem exterior_tmul_mul_ne_comm (h2 : (2 : R) ≠ 0) :
    (((ExteriorAlgebra.ι R (1 : R) ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R R)) :
        evenOdd (0 : QuadraticForm R R) ᵍ⊗[R] evenOdd (0 : QuadraticForm R R)) *
      ((1 : ExteriorAlgebra R R) ᵍ⊗ₜ[R] ExteriorAlgebra.ι R (1 : R))) ≠
      (((1 : ExteriorAlgebra R R) ᵍ⊗ₜ[R] ExteriorAlgebra.ι R (1 : R)) :
        evenOdd (0 : QuadraticForm R R) ᵍ⊗[R] evenOdd (0 : QuadraticForm R R)) *
      (ExteriorAlgebra.ι R (1 : R) ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R R)) := by
  let e : ExteriorAlgebra R R := ExteriorAlgebra.ι R (1 : R)
  have he : e ∈ evenOdd (0 : QuadraticForm R R) 1 :=
    ι_mem_evenOdd_one (0 : QuadraticForm R R) (1 : R)
  refine GradedTensorProduct.tmul_one_mul_one_tmul_ne_comm
    (evenOdd (0 : QuadraticForm R R)) (evenOdd (0 : QuadraticForm R R)) he he fun hzero ↦ h2 ?_
  have hmap := congrArg (exteriorRetract (ExteriorAlgebra.ιInv (R := R) (M := R))) hzero
  rw [map_zsmul, exteriorRetract_tmul, ExteriorAlgebra.ι_leftInverse, one_mul, map_zero,
    ← Int.cast_smul_eq_zsmul R, smul_eq_mul, mul_one, Int.cast_ofNat] at hmap
  exact hmap

end ExteriorExamples

end CliffordAlgebra

end PaperLib
