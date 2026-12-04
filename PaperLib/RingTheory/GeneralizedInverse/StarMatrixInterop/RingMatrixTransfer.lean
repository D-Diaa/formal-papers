module

public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.Cline
public import PaperLib.RingTheory.CoreInverse.Basic
public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import PaperLib.RingTheory.CoreInverse.DrazinMoorePenrose
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Functorial Transfer, Duality, and Matrix Interoperability for Generalized Inverses

This module establishes algebraic interoperability and transfer theorems for inner, reflexive,
Drazin, group, `{1,3}`, `{1,4}`, Moore–Penrose, core, and dual core inverses across star-ring
homomorphisms, star-ring and star-algebra equivalences, opposite rings (`MulOpposite`), finite
and indexed products, and matrix reindexing equivalences (`Matrix.reindex`). All proofs rely solely
on standard Lean axioms.

## Main declarations

- **Projections and core–Drazin–Moore–Penrose bridge**:
  `RingTheory.StarMatrixInterop.starPenrose_mul_self_isSelfAdjointIdempotent`,
  `RingTheory.StarMatrixInterop.starPenrose_mul_self_isStarProjection`,
  `RingTheory.StarMatrixInterop.coreInverse_unique_bridge`,
  `RingTheory.StarMatrixInterop.dualCoreInverse_unique_bridge`,
  `RingTheory.StarMatrixInterop.coreInverse_eq_drazinInverse_mul_moorePenroseInverse`,
  `RingTheory.StarMatrixInterop.dualCoreInverse_eq_moorePenroseInverse_mul_drazinInverse`.
- **Star-preserving homomorphisms and equivalences**:
  preservation and injective reflection of `{1,3}`, `{1,4}`, Moore–Penrose, core, dual core, and
  Drazin inverses along star-preserving multiplicative/monoid homomorphisms; full bidirectional
  `_iff` and `map_*` formulas along `StarRingEquiv` (`≃⋆+*`) and `StarAlgEquiv` (`≃⋆ₐ[K]`).
- **Opposite rings (`MulOpposite`)**:
  exact duality between `{1,3}` and `{1,4}` inverses, between core and dual core inverses, and
  self-duality of Drazin, group, and Moore–Penrose inverses in `Rᵐᵒᵖ`.
- **Products and indexed products**:
  componentwise characterizations and canonical inverse/index formulas on `R × S` and `∀ i, P i`.
- **Matrix reindexing (`Matrix.reindex`)**:
  `RingTheory.StarMatrixInterop.reindexStarRingEquiv` and
  `RingTheory.StarMatrixInterop.matrixEquiv_preserves_starMoorePenrose`, together with transfer
  for inner, reflexive, Drazin, core, and dual core inverses of square matrices.
- **Cline's shift formula compatibility**:
  transfer of `drazinInverse (a * b) = a * drazinInverse (b * a) ^ 2 * b` under star-ring
  equivalences, homomorphisms, opposite rings, products, and matrix reindexing.
- **Concrete 4-way separation on `Matrix (Fin 2) (Fin 2) ℚ`**:
  explicit singular idempotent matrix whose group/Drazin, Moore–Penrose, core, and dual core
  inverses all exist and are pairwise distinct, together with reindexing and opposite-ring
  witnesses.
-/

public section

namespace RingTheory.StarMatrixInterop

open MulOpposite

section ProjectionsAndCoreBridge

/-- If `y` is a Moore–Penrose inverse of `a` in a `*`-semigroup, then both `a * y` and `y * a` are
self-adjoint idempotents. -/
theorem starPenrose_mul_self_isSelfAdjointIdempotent {R : Type*} [Semigroup R] [Star R]
    {a y : R} (h : StarRing.IsMoorePenroseInverse a y) :
    (IsSelfAdjoint (a * y) ∧ IsIdempotentElem (a * y)) ∧
      (IsSelfAdjoint (y * a) ∧ IsIdempotentElem (y * a)) :=
  ⟨⟨h.isOneThreeInverse.isSelfAdjoint_mul,
      h.isOneThreeInverse.isInnerInverse.isIdempotentElem_mul_right⟩,
    ⟨h.isOneFourInverse.isSelfAdjoint_mul,
      h.isOneFourInverse.isInnerInverse.isIdempotentElem_mul_left⟩⟩

/-- If `y` is a Moore–Penrose inverse of `a` in a `*`-semigroup, then both `a * y` and `y * a` are
star projections. -/
theorem starPenrose_mul_self_isStarProjection {R : Type*} [Semigroup R] [Star R]
    {a y : R} (h : StarRing.IsMoorePenroseInverse a y) :
    IsStarProjection (a * y) ∧ IsStarProjection (y * a) := by
  rcases starPenrose_mul_self_isSelfAdjointIdempotent h with ⟨⟨hsa1, hid1⟩, ⟨hsa2, hid2⟩⟩
  exact ⟨⟨hid1, hsa1⟩, ⟨hid2, hsa2⟩⟩

/-- Unique bridge between group, Moore–Penrose, and core inverses: if `d` is an index-`1` Drazin
(group) inverse of `a` and `y` is a Moore–Penrose inverse of `a`, then `x` is a core inverse of
`a` if and only if `x = d * a * y`. -/
theorem coreInverse_unique_bridge {R : Type*} [Monoid R] [StarMul R]
    {a d y x : R} (hd : IsDrazinInverseOf a d 1)
    (hmp : StarRing.IsMoorePenroseInverse a y) :
    StarRing.IsCoreInverseOf a x ↔ x = d * a * y := by
  have hcore : StarRing.IsCoreInverseOf a (d * a * y) :=
    StarRing.isCoreInverseOf_mul_of_isDrazinInverseOf_one hd hmp.isOneThreeInverse
  exact ⟨fun hx ↦ hx.unique hcore, fun hx ↦ hx ▸ hcore⟩

/-- Unique bridge between group, Moore–Penrose, and dual core inverses: if `d` is an index-`1`
Drazin (group) inverse of `a` and `y` is a Moore–Penrose inverse of `a`, then `x` is a dual core
inverse of `a` if and only if `x = y * a * d`. -/
theorem dualCoreInverse_unique_bridge {R : Type*} [Monoid R] [StarMul R]
    {a d y x : R} (hd : IsDrazinInverseOf a d 1)
    (hmp : StarRing.IsMoorePenroseInverse a y) :
    StarRing.IsDualCoreInverseOf a x ↔ x = y * a * d := by
  have hdual : StarRing.IsDualCoreInverseOf a (y * a * d) :=
    StarRing.isDualCoreInverseOf_mul_of_isDrazinInverseOf_one hd hmp.isOneFourInverse
  exact ⟨fun hx ↦ hx.unique hdual, fun hx ↦ hx ▸ hdual⟩

/-- Canonical formula expressing the core inverse via the Drazin (group) and Moore–Penrose
inverses whenever `a` is both group invertible and Moore–Penrose invertible. -/
theorem coreInverse_eq_drazinInverse_mul_moorePenroseInverse
    {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : StarRing.IsMoorePenroseInvertible a) :
    StarRing.coreInverse a = drazinInverse a * a * StarRing.moorePenroseInverse a := by
  have hd : IsDrazinInverseOf a (drazinInverse a) 1 := by
    rcases hg with ⟨d, hd⟩
    rwa [← hd.eq_drazinInverse]
  have hmp := hm.isMoorePenroseInverse_moorePenroseInverse
  have hc : StarRing.IsCoreInvertible a :=
    ⟨drazinInverse a * a * StarRing.moorePenroseInverse a,
      (coreInverse_unique_bridge hd hmp).mpr rfl⟩
  exact (coreInverse_unique_bridge hd hmp).mp hc.isCoreInverseOf_coreInverse

/-- Canonical formula expressing the dual core inverse via the Moore–Penrose and Drazin (group)
inverses whenever `a` is both group invertible and Moore–Penrose invertible. -/
theorem dualCoreInverse_eq_moorePenroseInverse_mul_drazinInverse
    {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : StarRing.IsMoorePenroseInvertible a) :
    StarRing.dualCoreInverse a = StarRing.moorePenroseInverse a * a * drazinInverse a := by
  have hd : IsDrazinInverseOf a (drazinInverse a) 1 := by
    rcases hg with ⟨d, hd⟩
    rwa [← hd.eq_drazinInverse]
  have hmp := hm.isMoorePenroseInverse_moorePenroseInverse
  have hc : StarRing.IsDualCoreInvertible a :=
    ⟨StarRing.moorePenroseInverse a * a * drazinInverse a,
      (dualCoreInverse_unique_bridge hd hmp).mpr rfl⟩
  exact (dualCoreInverse_unique_bridge hd hmp).mp hc.isDualCoreInverseOf_dualCoreInverse

end ProjectionsAndCoreBridge

section StarHomTransfer

/-- Any star-preserving multiplicative homomorphism preserves `{1,3}`-inverses. -/
theorem isOneThreeInverse_map {R S F : Type*} [Mul R] [Star R] [Mul S] [Star S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    (f : F) {a y : R} (h : StarRing.IsOneThreeInverse a y) :
    StarRing.IsOneThreeInverse (f a) (f y) := by
  rw [StarRing.isOneThreeInverse_iff] at h ⊢
  refine ⟨by simpa only [map_mul] using congrArg f h.1, ?_⟩
  rw [← map_mul, ← map_star, h.2, map_mul]

/-- Any star-preserving multiplicative homomorphism preserves `{1,4}`-inverses. -/
theorem isOneFourInverse_map {R S F : Type*} [Mul R] [Star R] [Mul S] [Star S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    (f : F) {a y : R} (h : StarRing.IsOneFourInverse a y) :
    StarRing.IsOneFourInverse (f a) (f y) := by
  rw [StarRing.isOneFourInverse_iff] at h ⊢
  refine ⟨by simpa only [map_mul] using congrArg f h.1, ?_⟩
  rw [← map_mul, ← map_star, h.2, map_mul]

/-- Any star-preserving multiplicative homomorphism preserves Moore–Penrose inverses. -/
theorem isMoorePenroseInverse_map {R S F : Type*} [Mul R] [Star R] [Mul S] [Star S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    (f : F) {a y : R} (h : StarRing.IsMoorePenroseInverse a y) :
    StarRing.IsMoorePenroseInverse (f a) (f y) := by
  rw [StarRing.isMoorePenroseInverse_iff] at h ⊢
  exact ⟨by simpa only [map_mul] using congrArg f h.1,
    by simpa only [map_mul] using congrArg f h.2.1,
    by rw [← map_mul, ← map_star, h.2.2.1, map_mul],
    by rw [← map_mul, ← map_star, h.2.2.2, map_mul]⟩

/-- Any star-preserving multiplicative homomorphism preserves Moore–Penrose invertibility. -/
theorem isMoorePenroseInvertible_map {R S F : Type*} [Mul R] [Star R] [Mul S] [Star S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    (f : F) {a : R} (h : StarRing.IsMoorePenroseInvertible a) :
    StarRing.IsMoorePenroseInvertible (f a) :=
  let ⟨y, hy⟩ := h; ⟨f y, isMoorePenroseInverse_map f hy⟩

/-- Any star-preserving multiplicative homomorphism commutes with `StarRing.moorePenroseInverse`
on Moore–Penrose invertible elements. -/
theorem map_moorePenroseInverse {R S F : Type*} [Semigroup R] [Zero R] [StarMul R]
    [Semigroup S] [Zero S] [StarMul S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    (f : F) {a : R} (h : StarRing.IsMoorePenroseInvertible a) :
    f (StarRing.moorePenroseInverse a) = StarRing.moorePenroseInverse (f a) :=
  (isMoorePenroseInverse_map f h.isMoorePenroseInverse_moorePenroseInverse).eq_moorePenroseInverse

/-- Any star-preserving monoid homomorphism preserves core inverses. -/
theorem isCoreInverseOf_map {R S F : Type*} [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    (f : F) {a x : R} (h : StarRing.IsCoreInverseOf a x) :
    StarRing.IsCoreInverseOf (f a) (f x) := by
  rw [StarRing.isCoreInverseOf_iff] at h ⊢
  exact ⟨by simpa only [map_mul] using congrArg f h.1,
    by simpa only [map_mul] using congrArg f h.2.1,
    by rw [← map_mul, ← map_star, h.2.2.1, map_mul],
    by simpa only [map_mul, map_pow] using congrArg f h.2.2.2.1,
    by simpa only [map_mul, map_pow] using congrArg f h.2.2.2.2⟩

/-- Any star-preserving monoid homomorphism preserves dual core inverses. -/
theorem isDualCoreInverseOf_map {R S F : Type*} [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    (f : F) {a x : R} (h : StarRing.IsDualCoreInverseOf a x) :
    StarRing.IsDualCoreInverseOf (f a) (f x) := by
  rw [StarRing.isDualCoreInverseOf_iff] at h ⊢
  exact ⟨by simpa only [map_mul] using congrArg f h.1,
    by simpa only [map_mul] using congrArg f h.2.1,
    by rw [← map_mul, ← map_star, h.2.2.1, map_mul],
    by simpa only [map_mul, map_pow] using congrArg f h.2.2.2.1,
    by simpa only [map_mul, map_pow] using congrArg f h.2.2.2.2⟩

/-- Any star-preserving monoid homomorphism preserves core invertibility. -/
theorem isCoreInvertible_map {R S F : Type*} [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    (f : F) {a : R} (h : StarRing.IsCoreInvertible a) :
    StarRing.IsCoreInvertible (f a) :=
  let ⟨x, hx⟩ := h; ⟨f x, isCoreInverseOf_map f hx⟩

/-- Any star-preserving monoid homomorphism preserves dual core invertibility. -/
theorem isDualCoreInvertible_map {R S F : Type*} [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    (f : F) {a : R} (h : StarRing.IsDualCoreInvertible a) :
    StarRing.IsDualCoreInvertible (f a) :=
  let ⟨x, hx⟩ := h; ⟨f x, isDualCoreInverseOf_map f hx⟩

/-- Any star-preserving monoid homomorphism commutes with `StarRing.coreInverse` on core-invertible
elements. -/
theorem map_coreInverse {R S F : Type*} [Monoid R] [Zero R] [StarMul R]
    [Monoid S] [Zero S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    (f : F) {a : R} (h : StarRing.IsCoreInvertible a) :
    f (StarRing.coreInverse a) = StarRing.coreInverse (f a) :=
  (isCoreInverseOf_map f h.isCoreInverseOf_coreInverse).eq_coreInverse

/-- Any star-preserving monoid homomorphism commutes with `StarRing.dualCoreInverse` on
dual-core-invertible elements. -/
theorem map_dualCoreInverse {R S F : Type*} [Monoid R] [Zero R] [StarMul R]
    [Monoid S] [Zero S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    (f : F) {a : R} (h : StarRing.IsDualCoreInvertible a) :
    f (StarRing.dualCoreInverse a) = StarRing.dualCoreInverse (f a) :=
  (isDualCoreInverseOf_map f h.isDualCoreInverseOf_dualCoreInverse).eq_dualCoreInverse

/-- Any monoid homomorphism preserves Drazin inverses of index `k`. -/
theorem isDrazinInverseOf_map {R S F : Type*} [Monoid R] [Monoid S]
    [FunLike F R S] [MonoidHomClass F R S]
    (f : F) {a x : R} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    IsDrazinInverseOf (f a) (f x) k := by
  rw [isDrazinInverseOf_iff] at h ⊢
  exact ⟨h.1.map f,
    by simpa only [map_mul] using congrArg f h.2.1,
    by simpa only [map_mul, map_pow] using congrArg f h.2.2⟩

/-- Any monoid homomorphism preserves Drazin invertibility. -/
theorem isDrazinInvertible_map {R S F : Type*} [Monoid R] [Monoid S]
    [FunLike F R S] [MonoidHomClass F R S]
    (f : F) {a : R} (h : IsDrazinInvertible a) :
    IsDrazinInvertible (f a) :=
  let ⟨x, k, hxk⟩ := h; ⟨f x, k, isDrazinInverseOf_map f hxk⟩

/-- Any monoid homomorphism commutes with `drazinInverse` on Drazin-invertible elements. -/
theorem map_drazinInverse {R S F : Type*} [Monoid R] [Zero R] [Monoid S] [Zero S]
    [FunLike F R S] [MonoidHomClass F R S]
    (f : F) {a : R} (h : IsDrazinInvertible a) :
    f (drazinInverse a) = drazinInverse (f a) :=
  (isDrazinInverseOf_map f h.isDrazinInverseOf_drazinInverse).eq_drazinInverse

/-- An injective star-preserving multiplicative homomorphism reflects `{1,3}`-inverses. -/
theorem isOneThreeInverse_map_iff_of_injective {R S F : Type*} [Mul R] [Star R] [Mul S] [Star S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    {f : F} (hf : Function.Injective f) {a y : R} :
    StarRing.IsOneThreeInverse (f a) (f y) ↔ StarRing.IsOneThreeInverse a y := by
  refine ⟨fun h ↦ ?_, isOneThreeInverse_map f⟩
  rw [StarRing.isOneThreeInverse_iff] at h ⊢
  exact ⟨hf (by simpa only [map_mul] using h.1),
    hf (by rw [map_star, map_mul, h.2, ← map_mul])⟩

/-- An injective star-preserving multiplicative homomorphism reflects `{1,4}`-inverses. -/
theorem isOneFourInverse_map_iff_of_injective {R S F : Type*} [Mul R] [Star R] [Mul S] [Star S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    {f : F} (hf : Function.Injective f) {a y : R} :
    StarRing.IsOneFourInverse (f a) (f y) ↔ StarRing.IsOneFourInverse a y := by
  refine ⟨fun h ↦ ?_, isOneFourInverse_map f⟩
  rw [StarRing.isOneFourInverse_iff] at h ⊢
  exact ⟨hf (by simpa only [map_mul] using h.1),
    hf (by rw [map_star, map_mul, h.2, ← map_mul])⟩

/-- An injective star-preserving multiplicative homomorphism reflects Moore–Penrose inverses. -/
theorem isMoorePenroseInverse_map_iff_of_injective {R S F : Type*}
    [Mul R] [Star R] [Mul S] [Star S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S]
    {f : F} (hf : Function.Injective f) {a y : R} :
    StarRing.IsMoorePenroseInverse (f a) (f y) ↔ StarRing.IsMoorePenroseInverse a y := by
  refine ⟨fun h ↦ ?_, isMoorePenroseInverse_map f⟩
  rw [StarRing.isMoorePenroseInverse_iff] at h ⊢
  exact ⟨hf (by simpa only [map_mul] using h.1),
    hf (by simpa only [map_mul] using h.2.1),
    hf (by rw [map_star, map_mul, h.2.2.1, ← map_mul]),
    hf (by rw [map_star, map_mul, h.2.2.2, ← map_mul])⟩

/-- An injective star-preserving monoid homomorphism reflects core inverses. -/
theorem isCoreInverseOf_map_iff_of_injective {R S F : Type*}
    [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    {f : F} (hf : Function.Injective f) {a x : R} :
    StarRing.IsCoreInverseOf (f a) (f x) ↔ StarRing.IsCoreInverseOf a x := by
  refine ⟨fun h ↦ ?_, isCoreInverseOf_map f⟩
  rw [StarRing.isCoreInverseOf_iff] at h ⊢
  exact ⟨hf (by simpa only [map_mul] using h.1),
    hf (by simpa only [map_mul] using h.2.1),
    hf (by rw [map_star, map_mul, h.2.2.1, ← map_mul]),
    hf (by simpa only [map_mul, map_pow] using h.2.2.2.1),
    hf (by simpa only [map_mul, map_pow] using h.2.2.2.2)⟩

/-- An injective star-preserving monoid homomorphism reflects dual core inverses. -/
theorem isDualCoreInverseOf_map_iff_of_injective {R S F : Type*}
    [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    [FunLike F R S] [MonoidHomClass F R S] [StarHomClass F R S]
    {f : F} (hf : Function.Injective f) {a x : R} :
    StarRing.IsDualCoreInverseOf (f a) (f x) ↔ StarRing.IsDualCoreInverseOf a x := by
  refine ⟨fun h ↦ ?_, isDualCoreInverseOf_map f⟩
  rw [StarRing.isDualCoreInverseOf_iff] at h ⊢
  exact ⟨hf (by simpa only [map_mul] using h.1),
    hf (by simpa only [map_mul] using h.2.1),
    hf (by rw [map_star, map_mul, h.2.2.1, ← map_mul]),
    hf (by simpa only [map_mul, map_pow] using h.2.2.2.1),
    hf (by simpa only [map_mul, map_pow] using h.2.2.2.2)⟩

/-- An injective monoid homomorphism reflects Drazin inverses of index `k`. -/
theorem isDrazinInverseOf_map_iff_of_injective {R S F : Type*} [Monoid R] [Monoid S]
    [FunLike F R S] [MonoidHomClass F R S]
    {f : F} (hf : Function.Injective f) {a x : R} {k : ℕ} :
    IsDrazinInverseOf (f a) (f x) k ↔ IsDrazinInverseOf a x k := by
  refine ⟨fun h ↦ ?_, isDrazinInverseOf_map f⟩
  rw [isDrazinInverseOf_iff] at h ⊢
  exact ⟨hf (by simpa only [map_mul] using h.1.eq),
    hf (by simpa only [map_mul] using h.2.1),
    hf (by simpa only [map_mul, map_pow] using h.2.2)⟩

end StarHomTransfer

section StarRingEquivTransfer

/-- A `StarRingEquiv` preserves and reflects inner inverses. -/
theorem starRingEquiv_isInnerInverse_iff {R S : Type*} [Add R] [Mul R] [Star R]
    [Add S] [Mul S] [Star S] (e : R ≃⋆+* S) {a y : R} :
    IsInnerInverse (e a) (e y) ↔ IsInnerInverse a y :=
  e.toRingEquiv.isInnerInverse_iff

/-- A `StarRingEquiv` preserves and reflects von Neumann regularity. -/
theorem starRingEquiv_isVonNeumannRegularElem_iff {R S : Type*} [Add R] [Mul R] [Star R]
    [Add S] [Mul S] [Star S] (e : R ≃⋆+* S) {a : R} :
    IsVonNeumannRegularElem (e a) ↔ IsVonNeumannRegularElem a :=
  e.toRingEquiv.isVonNeumannRegularElem_iff

/-- A `StarRingEquiv` preserves and reflects reflexive (semigroup) inverses. -/
theorem starRingEquiv_isSemigroupInverse_iff {R S : Type*} [Semigroup R] [Add R] [Star R]
    [Semigroup S] [Add S] [Star S] (e : R ≃⋆+* S) {a z : R} :
    IsSemigroupInverse (e a) (e z) ↔ IsSemigroupInverse a z :=
  e.toRingEquiv.isSemigroupInverse_iff

/-- A `StarRingEquiv` between semirings preserves and reflects index-`k` Drazin inverses. -/
theorem starRingEquiv_isDrazinInverseOf_iff {R S : Type*} [Semiring R] [Star R]
    [Semiring S] [Star S] (e : R ≃⋆+* S) {a x : R} {k : ℕ} :
    IsDrazinInverseOf (e a) (e x) k ↔ IsDrazinInverseOf a x k :=
  isDrazinInverseOf_map_iff_of_injective (f := e) e.injective

/-- A `StarRingEquiv` between semirings preserves and reflects Drazin invertibility. -/
theorem starRingEquiv_isDrazinInvertible_iff {R S : Type*} [Semiring R] [Star R]
    [Semiring S] [Star S] (e : R ≃⋆+* S) {a : R} :
    IsDrazinInvertible (e a) ↔ IsDrazinInvertible a := by
  refine ⟨fun ⟨y, k, hy⟩ ↦ ?_,
    fun ⟨x, k, hx⟩ ↦ ⟨e x, k, (starRingEquiv_isDrazinInverseOf_iff e).mpr hx⟩⟩
  refine ⟨e.symm y, k, (starRingEquiv_isDrazinInverseOf_iff e).mp ?_⟩
  simpa only [StarRingEquiv.apply_symm_apply] using hy

/-- A `StarRingEquiv` between semirings preserves and reflects group invertibility. -/
theorem starRingEquiv_isGroupInvertible_iff {R S : Type*} [Semiring R] [Star R]
    [Semiring S] [Star S] (e : R ≃⋆+* S) {a : R} :
    IsGroupInvertible (e a) ↔ IsGroupInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨e x, (starRingEquiv_isDrazinInverseOf_iff e).mpr hx⟩⟩
  refine ⟨e.symm y, (starRingEquiv_isDrazinInverseOf_iff e).mp ?_⟩
  simpa only [StarRingEquiv.apply_symm_apply] using hy

/-- A `StarRingEquiv` between semirings preserves the Drazin index. -/
theorem starRingEquiv_drazinIndex {R S : Type*} [Semiring R] [Star R]
    [Semiring S] [Star S] (e : R ≃⋆+* S) (a : R) :
    drazinIndex (e a) = drazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · have hea : IsDrazinInvertible (e a) := (starRingEquiv_isDrazinInvertible_iff e).mpr ha
    apply le_antisymm
    · rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
      exact ((starRingEquiv_isDrazinInverseOf_iff e).mpr hx).drazinIndex_le
    · rcases hea.exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
      have h' : IsDrazinInverseOf a (e.symm y) (drazinIndex (e a)) :=
        (starRingEquiv_isDrazinInverseOf_iff e).mp
          (by simpa only [StarRingEquiv.apply_symm_apply] using hy)
      exact h'.drazinIndex_le
  · have hnea : ¬ IsDrazinInvertible (e a) := by
      rwa [starRingEquiv_isDrazinInvertible_iff]
    rw [drazinIndex_eq_zero_of_not_isDrazinInvertible hnea,
      drazinIndex_eq_zero_of_not_isDrazinInvertible ha]

/-- A `StarRingEquiv` between semirings commutes with `drazinInverse` on all elements. -/
theorem starRingEquiv_drazinInverse {R S : Type*} [Semiring R] [Star R]
    [Semiring S] [Star S] (e : R ≃⋆+* S) (a : R) :
    drazinInverse (e a) = e (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact (map_drazinInverse e ha).symm
  · have hnea : ¬ IsDrazinInvertible (e a) := by
      rwa [starRingEquiv_isDrazinInvertible_iff]
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hnea,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha, map_zero]

/-- A `StarRingEquiv` preserves and reflects `{1,3}`-inverses. -/
theorem starRingEquiv_isOneThreeInverse_iff {R S : Type*} [Add R] [Mul R] [Star R]
    [Add S] [Mul S] [Star S] (e : R ≃⋆+* S) {a y : R} :
    StarRing.IsOneThreeInverse (e a) (e y) ↔ StarRing.IsOneThreeInverse a y :=
  isOneThreeInverse_map_iff_of_injective (f := e) e.injective

/-- A `StarRingEquiv` preserves and reflects `{1,4}`-inverses. -/
theorem starRingEquiv_isOneFourInverse_iff {R S : Type*} [Add R] [Mul R] [Star R]
    [Add S] [Mul S] [Star S] (e : R ≃⋆+* S) {a y : R} :
    StarRing.IsOneFourInverse (e a) (e y) ↔ StarRing.IsOneFourInverse a y :=
  isOneFourInverse_map_iff_of_injective (f := e) e.injective

/-- A `StarRingEquiv` preserves and reflects Moore–Penrose inverses. -/
theorem starRingEquiv_isMoorePenroseInverse_iff {R S : Type*} [Add R] [Mul R] [Star R]
    [Add S] [Mul S] [Star S] (e : R ≃⋆+* S) {a y : R} :
    StarRing.IsMoorePenroseInverse (e a) (e y) ↔ StarRing.IsMoorePenroseInverse a y :=
  isMoorePenroseInverse_map_iff_of_injective (f := e) e.injective

/-- A `StarRingEquiv` preserves and reflects Moore–Penrose invertibility. -/
theorem starRingEquiv_isMoorePenroseInvertible_iff {R S : Type*} [Add R] [Mul R] [Star R]
    [Add S] [Mul S] [Star S] (e : R ≃⋆+* S) {a : R} :
    StarRing.IsMoorePenroseInvertible (e a) ↔ StarRing.IsMoorePenroseInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, isMoorePenroseInvertible_map e⟩
  refine ⟨e.symm y, (starRingEquiv_isMoorePenroseInverse_iff e).mp ?_⟩
  simpa only [StarRingEquiv.apply_symm_apply] using hy

/-- A `StarRingEquiv` between non-unital `*`-semirings commutes with `StarRing.moorePenroseInverse`
on all elements. -/
theorem starRingEquiv_moorePenroseInverse {R S : Type*} [NonUnitalSemiring R] [StarMul R]
    [NonUnitalSemiring S] [StarMul S] (e : R ≃⋆+* S) (a : R) :
    StarRing.moorePenroseInverse (e a) = e (StarRing.moorePenroseInverse a) := by
  by_cases ha : StarRing.IsMoorePenroseInvertible a
  · exact (map_moorePenroseInverse e ha).symm
  · have hnea : ¬ StarRing.IsMoorePenroseInvertible (e a) := by
      rwa [starRingEquiv_isMoorePenroseInvertible_iff]
    rw [StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible hnea,
      StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible ha, map_zero]

/-- A `StarRingEquiv` between `*`-semirings preserves and reflects core inverses. -/
theorem starRingEquiv_isCoreInverseOf_iff {R S : Type*} [Semiring R] [StarMul R]
    [Semiring S] [StarMul S] (e : R ≃⋆+* S) {a x : R} :
    StarRing.IsCoreInverseOf (e a) (e x) ↔ StarRing.IsCoreInverseOf a x :=
  isCoreInverseOf_map_iff_of_injective (f := e) e.injective

/-- A `StarRingEquiv` between `*`-semirings preserves and reflects core invertibility. -/
theorem starRingEquiv_isCoreInvertible_iff {R S : Type*} [Semiring R] [StarMul R]
    [Semiring S] [StarMul S] (e : R ≃⋆+* S) {a : R} :
    StarRing.IsCoreInvertible (e a) ↔ StarRing.IsCoreInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, isCoreInvertible_map e⟩
  refine ⟨e.symm y, (starRingEquiv_isCoreInverseOf_iff e).mp ?_⟩
  simpa only [StarRingEquiv.apply_symm_apply] using hy

/-- A `StarRingEquiv` between `*`-semirings commutes with `StarRing.coreInverse` on all
elements. -/
theorem starRingEquiv_coreInverse {R S : Type*} [Semiring R] [StarMul R]
    [Semiring S] [StarMul S] (e : R ≃⋆+* S) (a : R) :
    StarRing.coreInverse (e a) = e (StarRing.coreInverse a) := by
  by_cases ha : StarRing.IsCoreInvertible a
  · exact (map_coreInverse e ha).symm
  · have hnea : ¬ StarRing.IsCoreInvertible (e a) := by
      rwa [starRingEquiv_isCoreInvertible_iff]
    rw [StarRing.coreInverse_eq_zero_of_not_isCoreInvertible hnea,
      StarRing.coreInverse_eq_zero_of_not_isCoreInvertible ha, map_zero]

/-- A `StarRingEquiv` between `*`-semirings preserves and reflects dual core inverses. -/
theorem starRingEquiv_isDualCoreInverseOf_iff {R S : Type*} [Semiring R] [StarMul R]
    [Semiring S] [StarMul S] (e : R ≃⋆+* S) {a x : R} :
    StarRing.IsDualCoreInverseOf (e a) (e x) ↔ StarRing.IsDualCoreInverseOf a x :=
  isDualCoreInverseOf_map_iff_of_injective (f := e) e.injective

/-- A `StarRingEquiv` between `*`-semirings preserves and reflects dual core invertibility. -/
theorem starRingEquiv_isDualCoreInvertible_iff {R S : Type*} [Semiring R] [StarMul R]
    [Semiring S] [StarMul S] (e : R ≃⋆+* S) {a : R} :
    StarRing.IsDualCoreInvertible (e a) ↔ StarRing.IsDualCoreInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, isDualCoreInvertible_map e⟩
  refine ⟨e.symm y, (starRingEquiv_isDualCoreInverseOf_iff e).mp ?_⟩
  simpa only [StarRingEquiv.apply_symm_apply] using hy

/-- A `StarRingEquiv` between `*`-semirings commutes with `StarRing.dualCoreInverse` on all
elements. -/
theorem starRingEquiv_dualCoreInverse {R S : Type*} [Semiring R] [StarMul R]
    [Semiring S] [StarMul S] (e : R ≃⋆+* S) (a : R) :
    StarRing.dualCoreInverse (e a) = e (StarRing.dualCoreInverse a) := by
  by_cases ha : StarRing.IsDualCoreInvertible a
  · exact (map_dualCoreInverse e ha).symm
  · have hnea : ¬ StarRing.IsDualCoreInvertible (e a) := by
      rwa [starRingEquiv_isDualCoreInvertible_iff]
    rw [StarRing.dualCoreInverse_eq_zero_of_not_isDualCoreInvertible hnea,
      StarRing.dualCoreInverse_eq_zero_of_not_isDualCoreInvertible ha, map_zero]

end StarRingEquivTransfer

section StarAlgEquivTransfer

/-- A `StarAlgEquiv` preserves and reflects inner inverses. -/
theorem starAlgEquiv_isInnerInverse_iff {K A B : Type*} [Add A] [Mul A] [SMul K A] [Star A]
    [Add B] [Mul B] [SMul K B] [Star B] (e : A ≃⋆ₐ[K] B) {a y : A} :
    IsInnerInverse (e a) (e y) ↔ IsInnerInverse a y :=
  starRingEquiv_isInnerInverse_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects von Neumann regularity. -/
theorem starAlgEquiv_isVonNeumannRegularElem_iff {K A B : Type*}
    [Add A] [Mul A] [SMul K A] [Star A] [Add B] [Mul B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a : A} :
    IsVonNeumannRegularElem (e a) ↔ IsVonNeumannRegularElem a :=
  starRingEquiv_isVonNeumannRegularElem_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects reflexive (semigroup) inverses. -/
theorem starAlgEquiv_isSemigroupInverse_iff {K A B : Type*}
    [Semigroup A] [Add A] [SMul K A] [Star A] [Semigroup B] [Add B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a z : A} :
    IsSemigroupInverse (e a) (e z) ↔ IsSemigroupInverse a z :=
  starRingEquiv_isSemigroupInverse_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects index-`k` Drazin inverses. -/
theorem starAlgEquiv_isDrazinInverseOf_iff {K A B : Type*}
    [Semiring A] [SMul K A] [Star A] [Semiring B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a x : A} {k : ℕ} :
    IsDrazinInverseOf (e a) (e x) k ↔ IsDrazinInverseOf a x k :=
  starRingEquiv_isDrazinInverseOf_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects Drazin invertibility. -/
theorem starAlgEquiv_isDrazinInvertible_iff {K A B : Type*}
    [Semiring A] [SMul K A] [Star A] [Semiring B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a : A} :
    IsDrazinInvertible (e a) ↔ IsDrazinInvertible a :=
  starRingEquiv_isDrazinInvertible_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects group invertibility. -/
theorem starAlgEquiv_isGroupInvertible_iff {K A B : Type*}
    [Semiring A] [SMul K A] [Star A] [Semiring B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a : A} :
    IsGroupInvertible (e a) ↔ IsGroupInvertible a :=
  starRingEquiv_isGroupInvertible_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves the Drazin index. -/
theorem starAlgEquiv_drazinIndex {K A B : Type*}
    [Semiring A] [SMul K A] [Star A] [Semiring B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) (a : A) :
    drazinIndex (e a) = drazinIndex a :=
  starRingEquiv_drazinIndex e.toStarRingEquiv a

/-- A `StarAlgEquiv` commutes with `drazinInverse`. -/
theorem starAlgEquiv_drazinInverse {K A B : Type*}
    [Semiring A] [SMul K A] [Star A] [Semiring B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) (a : A) :
    drazinInverse (e a) = e (drazinInverse a) :=
  starRingEquiv_drazinInverse e.toStarRingEquiv a

/-- A `StarAlgEquiv` preserves and reflects `{1,3}`-inverses. -/
theorem starAlgEquiv_isOneThreeInverse_iff {K A B : Type*}
    [Add A] [Mul A] [SMul K A] [Star A] [Add B] [Mul B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a y : A} :
    StarRing.IsOneThreeInverse (e a) (e y) ↔ StarRing.IsOneThreeInverse a y :=
  starRingEquiv_isOneThreeInverse_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects `{1,4}`-inverses. -/
theorem starAlgEquiv_isOneFourInverse_iff {K A B : Type*}
    [Add A] [Mul A] [SMul K A] [Star A] [Add B] [Mul B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a y : A} :
    StarRing.IsOneFourInverse (e a) (e y) ↔ StarRing.IsOneFourInverse a y :=
  starRingEquiv_isOneFourInverse_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects Moore–Penrose inverses. -/
theorem starAlgEquiv_isMoorePenroseInverse_iff {K A B : Type*}
    [Add A] [Mul A] [SMul K A] [Star A] [Add B] [Mul B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a y : A} :
    StarRing.IsMoorePenroseInverse (e a) (e y) ↔ StarRing.IsMoorePenroseInverse a y :=
  starRingEquiv_isMoorePenroseInverse_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects Moore–Penrose invertibility. -/
theorem starAlgEquiv_isMoorePenroseInvertible_iff {K A B : Type*}
    [Add A] [Mul A] [SMul K A] [Star A] [Add B] [Mul B] [SMul K B] [Star B]
    (e : A ≃⋆ₐ[K] B) {a : A} :
    StarRing.IsMoorePenroseInvertible (e a) ↔ StarRing.IsMoorePenroseInvertible a :=
  starRingEquiv_isMoorePenroseInvertible_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` commutes with `StarRing.moorePenroseInverse`. -/
theorem starAlgEquiv_moorePenroseInverse {K A B : Type*}
    [NonUnitalSemiring A] [SMul K A] [StarMul A]
    [NonUnitalSemiring B] [SMul K B] [StarMul B]
    (e : A ≃⋆ₐ[K] B) (a : A) :
    StarRing.moorePenroseInverse (e a) = e (StarRing.moorePenroseInverse a) :=
  starRingEquiv_moorePenroseInverse e.toStarRingEquiv a

/-- A `StarAlgEquiv` preserves and reflects core inverses. -/
theorem starAlgEquiv_isCoreInverseOf_iff {K A B : Type*}
    [Semiring A] [SMul K A] [StarMul A] [Semiring B] [SMul K B] [StarMul B]
    (e : A ≃⋆ₐ[K] B) {a x : A} :
    StarRing.IsCoreInverseOf (e a) (e x) ↔ StarRing.IsCoreInverseOf a x :=
  starRingEquiv_isCoreInverseOf_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects core invertibility. -/
theorem starAlgEquiv_isCoreInvertible_iff {K A B : Type*}
    [Semiring A] [SMul K A] [StarMul A] [Semiring B] [SMul K B] [StarMul B]
    (e : A ≃⋆ₐ[K] B) {a : A} :
    StarRing.IsCoreInvertible (e a) ↔ StarRing.IsCoreInvertible a :=
  starRingEquiv_isCoreInvertible_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` commutes with `StarRing.coreInverse`. -/
theorem starAlgEquiv_coreInverse {K A B : Type*}
    [Semiring A] [SMul K A] [StarMul A] [Semiring B] [SMul K B] [StarMul B]
    (e : A ≃⋆ₐ[K] B) (a : A) :
    StarRing.coreInverse (e a) = e (StarRing.coreInverse a) :=
  starRingEquiv_coreInverse e.toStarRingEquiv a

/-- A `StarAlgEquiv` preserves and reflects dual core inverses. -/
theorem starAlgEquiv_isDualCoreInverseOf_iff {K A B : Type*}
    [Semiring A] [SMul K A] [StarMul A] [Semiring B] [SMul K B] [StarMul B]
    (e : A ≃⋆ₐ[K] B) {a x : A} :
    StarRing.IsDualCoreInverseOf (e a) (e x) ↔ StarRing.IsDualCoreInverseOf a x :=
  starRingEquiv_isDualCoreInverseOf_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` preserves and reflects dual core invertibility. -/
theorem starAlgEquiv_isDualCoreInvertible_iff {K A B : Type*}
    [Semiring A] [SMul K A] [StarMul A] [Semiring B] [SMul K B] [StarMul B]
    (e : A ≃⋆ₐ[K] B) {a : A} :
    StarRing.IsDualCoreInvertible (e a) ↔ StarRing.IsDualCoreInvertible a :=
  starRingEquiv_isDualCoreInvertible_iff e.toStarRingEquiv

/-- A `StarAlgEquiv` commutes with `StarRing.dualCoreInverse`. -/
theorem starAlgEquiv_dualCoreInverse {K A B : Type*}
    [Semiring A] [SMul K A] [StarMul A] [Semiring B] [SMul K B] [StarMul B]
    (e : A ≃⋆ₐ[K] B) (a : A) :
    StarRing.dualCoreInverse (e a) = e (StarRing.dualCoreInverse a) :=
  starRingEquiv_dualCoreInverse e.toStarRingEquiv a

end StarAlgEquivTransfer

section MulOppositeTransfer

/-- Drazin invertibility of index `k` is invariant under passing to the opposite monoid. -/
theorem isDrazinInverseOf_op_iff {R : Type*} [Monoid R] {a x : R} {k : ℕ} :
    IsDrazinInverseOf (op a) (op x) k ↔ IsDrazinInverseOf a x k := by
  rw [isDrazinInverseOf_iff, isDrazinInverseOf_iff]
  refine ⟨fun ⟨hc, h1, h2⟩ ↦ ?_, fun ⟨hc, h1, h2⟩ ↦ ?_⟩
  · have hc' : Commute a x := by
      change a * x = x * a
      have h := congrArg unop hc.eq
      simpa only [unop_mul, unop_op] using h.symm
    have h1' : x * a * x = x := by
      have h := congrArg unop h1
      simpa only [unop_mul, unop_op, mul_assoc] using h
    have h2u : a * (x * a ^ k) = a ^ k := by
      have h := congrArg unop h2
      simpa only [unop_mul, unop_pow, unop_op, mul_assoc] using h
    have h2' : a ^ k * x * a = a ^ k := by
      calc a ^ k * x * a = x * a ^ k * a := by rw [hc'.symm.pow_right k]
        _ = x * (a ^ k * a) := mul_assoc x (a ^ k) a
        _ = x * (a * a ^ k) := by rw [← pow_succ, pow_succ']
        _ = (x * a) * a ^ k := (mul_assoc x a (a ^ k)).symm
        _ = (a * x) * a ^ k := by rw [hc'.symm.eq]
        _ = a * (x * a ^ k) := mul_assoc a x (a ^ k)
        _ = a ^ k := h2u
    exact ⟨hc', h1', h2'⟩
  · refine ⟨?_, ?_, ?_⟩
    · change op a * op x = op x * op a
      rw [← op_mul, ← op_mul, hc.eq]
    · rw [← op_mul, ← op_mul, ← mul_assoc, h1]
    · rw [← op_pow, ← op_mul, ← op_mul]
      congr 1
      calc a * (x * a ^ k) = (a * x) * a ^ k := (mul_assoc a x (a ^ k)).symm
        _ = (x * a) * a ^ k := by rw [hc.eq]
        _ = x * (a * a ^ k) := mul_assoc x a (a ^ k)
        _ = x * (a ^ k * a) := by rw [← pow_succ', pow_succ]
        _ = (x * a ^ k) * a := (mul_assoc x (a ^ k) a).symm
        _ = (a ^ k * x) * a := by rw [hc.symm.pow_right k]
        _ = a ^ k := h2

/-- Drazin invertibility is invariant under passing to the opposite monoid. -/
theorem isDrazinInvertible_op_iff {R : Type*} [Monoid R] {a : R} :
    IsDrazinInvertible (op a) ↔ IsDrazinInvertible a := by
  refine ⟨fun ⟨y, k, hy⟩ ↦ ?_, fun ⟨x, k, hx⟩ ↦ ⟨op x, k, isDrazinInverseOf_op_iff.mpr hx⟩⟩
  refine ⟨unop y, k, isDrazinInverseOf_op_iff.mp ?_⟩
  simpa only [op_unop] using hy

/-- Group invertibility is invariant under passing to the opposite monoid. -/
theorem isGroupInvertible_op_iff {R : Type*} [Monoid R] {a : R} :
    IsGroupInvertible (op a) ↔ IsGroupInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨op x, isDrazinInverseOf_op_iff.mpr hx⟩⟩
  refine ⟨unop y, isDrazinInverseOf_op_iff.mp ?_⟩
  simpa only [op_unop] using hy

/-- The Drazin index is invariant under passing to the opposite monoid. -/
theorem drazinIndex_op {R : Type*} [Monoid R] (a : R) :
    drazinIndex (op a) = drazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · have hop : IsDrazinInvertible (op a) := isDrazinInvertible_op_iff.mpr ha
    apply le_antisymm
    · rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
      exact (isDrazinInverseOf_op_iff.mpr hx).drazinIndex_le
    · rcases hop.exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
      have h' : IsDrazinInverseOf a (unop y) (drazinIndex (op a)) := by
        apply isDrazinInverseOf_op_iff.mp
        rwa [op_unop]
      exact h'.drazinIndex_le
  · have hnop : ¬ IsDrazinInvertible (op a) := by rwa [isDrazinInvertible_op_iff]
    rw [drazinIndex_eq_zero_of_not_isDrazinInvertible hnop,
      drazinIndex_eq_zero_of_not_isDrazinInvertible ha]

/-- The Drazin inverse commutes with `MulOpposite.op`. -/
theorem drazinInverse_op {R : Type*} [Monoid R] [Zero R] (a : R) :
    drazinInverse (op a) = op (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact (isDrazinInverseOf_op_iff.mpr ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hnop : ¬ IsDrazinInvertible (op a) := by rwa [isDrazinInvertible_op_iff]
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hnop,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha, op_zero]

/-- Passing to the opposite semigroup swaps `{1,3}`-inverses and `{1,4}`-inverses. -/
theorem isOneThreeInverse_op_iff {R : Type*} [Semigroup R] [Star R] {a y : R} :
    StarRing.IsOneThreeInverse (op a) (op y) ↔ StarRing.IsOneFourInverse a y := by
  rw [StarRing.isOneThreeInverse_iff, StarRing.isOneFourInverse_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h1
  · simpa only [unop_star, unop_mul, unop_op] using congrArg unop h2
  · rw [← op_mul, ← op_mul, ← mul_assoc, h1]
  · rw [← op_mul, ← op_star, h2]

/-- Passing to the opposite semigroup swaps `{1,4}`-inverses and `{1,3}`-inverses. -/
theorem isOneFourInverse_op_iff {R : Type*} [Semigroup R] [Star R] {a y : R} :
    StarRing.IsOneFourInverse (op a) (op y) ↔ StarRing.IsOneThreeInverse a y := by
  rw [StarRing.isOneFourInverse_iff, StarRing.isOneThreeInverse_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h1
  · simpa only [unop_star, unop_mul, unop_op] using congrArg unop h2
  · rw [← op_mul, ← op_mul, ← mul_assoc, h1]
  · rw [← op_mul, ← op_star, h2]

/-- Moore–Penrose inverses are self-dual under passing to the opposite semigroup. -/
theorem isMoorePenroseInverse_op_iff {R : Type*} [Semigroup R] [Star R] {a y : R} :
    StarRing.IsMoorePenroseInverse (op a) (op y) ↔ StarRing.IsMoorePenroseInverse a y := by
  rw [StarRing.isMoorePenroseInverse_iff, StarRing.isMoorePenroseInverse_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h1
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h2
  · simpa only [unop_star, unop_mul, unop_op] using congrArg unop h4
  · simpa only [unop_star, unop_mul, unop_op] using congrArg unop h3
  · rw [← op_mul, ← op_mul, ← mul_assoc, h1]
  · rw [← op_mul, ← op_mul, ← mul_assoc, h2]
  · rw [← op_mul, ← op_star, h4]
  · rw [← op_mul, ← op_star, h3]

/-- Moore–Penrose invertibility is invariant under passing to the opposite semigroup. -/
theorem isMoorePenroseInvertible_op_iff {R : Type*} [Semigroup R] [Star R] {a : R} :
    StarRing.IsMoorePenroseInvertible (op a) ↔ StarRing.IsMoorePenroseInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨op y, isMoorePenroseInverse_op_iff.mpr hy⟩⟩
  refine ⟨unop y, isMoorePenroseInverse_op_iff.mp ?_⟩
  rwa [op_unop]

/-- The Moore–Penrose inverse commutes with `MulOpposite.op`. -/
theorem moorePenroseInverse_op {R : Type*} [Semigroup R] [Zero R] [StarMul R] (a : R) :
    StarRing.moorePenroseInverse (op a) = op (StarRing.moorePenroseInverse a) := by
  by_cases ha : StarRing.IsMoorePenroseInvertible a
  · exact (isMoorePenroseInverse_op_iff.mpr
      ha.isMoorePenroseInverse_moorePenroseInverse).eq_moorePenroseInverse.symm
  · have hnop : ¬ StarRing.IsMoorePenroseInvertible (op a) := by
      rwa [isMoorePenroseInvertible_op_iff]
    rw [StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible hnop,
      StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible ha, op_zero]

/-- Passing to the opposite monoid swaps core inverses and dual core inverses. -/
theorem isCoreInverseOf_op_iff {R : Type*} [Monoid R] [StarMul R] {a x : R} :
    StarRing.IsCoreInverseOf (op a) (op x) ↔ StarRing.IsDualCoreInverseOf a x := by
  rw [StarRing.isCoreInverseOf_iff, StarRing.isDualCoreInverseOf_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h1
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h2
  · simpa only [unop_star, unop_mul, unop_op] using congrArg unop h3
  · simpa only [unop_mul, unop_pow, unop_op] using congrArg unop h4
  · simpa only [unop_mul, unop_pow, unop_op] using congrArg unop h5
  · rw [← op_mul, ← op_mul, ← mul_assoc, h1]
  · rw [← op_mul, ← op_mul, ← mul_assoc, h2]
  · rw [← op_mul, ← op_star, h3]
  · rw [← op_pow, ← op_mul, h4]
  · rw [← op_pow, ← op_mul, h5]

/-- Passing to the opposite monoid swaps dual core inverses and core inverses. -/
theorem isDualCoreInverseOf_op_iff {R : Type*} [Monoid R] [StarMul R] {a x : R} :
    StarRing.IsDualCoreInverseOf (op a) (op x) ↔ StarRing.IsCoreInverseOf a x := by
  rw [StarRing.isDualCoreInverseOf_iff, StarRing.isCoreInverseOf_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h1
  · simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop h2
  · simpa only [unop_star, unop_mul, unop_op] using congrArg unop h3
  · simpa only [unop_mul, unop_pow, unop_op] using congrArg unop h4
  · simpa only [unop_mul, unop_pow, unop_op] using congrArg unop h5
  · rw [← op_mul, ← op_mul, ← mul_assoc, h1]
  · rw [← op_mul, ← op_mul, ← mul_assoc, h2]
  · rw [← op_mul, ← op_star, h3]
  · rw [← op_pow, ← op_mul, h4]
  · rw [← op_pow, ← op_mul, h5]

/-- Passing to the opposite monoid swaps core invertibility and dual core invertibility. -/
theorem isCoreInvertible_op_iff {R : Type*} [Monoid R] [StarMul R] {a : R} :
    StarRing.IsCoreInvertible (op a) ↔ StarRing.IsDualCoreInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨op x, isCoreInverseOf_op_iff.mpr hx⟩⟩
  refine ⟨unop y, isCoreInverseOf_op_iff.mp ?_⟩
  rwa [op_unop]

/-- Passing to the opposite monoid swaps dual core invertibility and core invertibility. -/
theorem isDualCoreInvertible_op_iff {R : Type*} [Monoid R] [StarMul R] {a : R} :
    StarRing.IsDualCoreInvertible (op a) ↔ StarRing.IsCoreInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨op x, isDualCoreInverseOf_op_iff.mpr hx⟩⟩
  refine ⟨unop y, isDualCoreInverseOf_op_iff.mp ?_⟩
  rwa [op_unop]

/-- The core inverse of `op a` equals `op` of the dual core inverse of `a`. -/
theorem coreInverse_op {R : Type*} [Monoid R] [Zero R] [StarMul R] (a : R) :
    StarRing.coreInverse (op a) = op (StarRing.dualCoreInverse a) := by
  by_cases ha : StarRing.IsDualCoreInvertible a
  · exact (isCoreInverseOf_op_iff.mpr
      ha.isDualCoreInverseOf_dualCoreInverse).eq_coreInverse.symm
  · have hnop : ¬ StarRing.IsCoreInvertible (op a) := by rwa [isCoreInvertible_op_iff]
    rw [StarRing.coreInverse_eq_zero_of_not_isCoreInvertible hnop,
      StarRing.dualCoreInverse_eq_zero_of_not_isDualCoreInvertible ha, op_zero]

/-- The dual core inverse of `op a` equals `op` of the core inverse of `a`. -/
theorem dualCoreInverse_op {R : Type*} [Monoid R] [Zero R] [StarMul R] (a : R) :
    StarRing.dualCoreInverse (op a) = op (StarRing.coreInverse a) := by
  by_cases ha : StarRing.IsCoreInvertible a
  · exact (isDualCoreInverseOf_op_iff.mpr
      ha.isCoreInverseOf_coreInverse).eq_dualCoreInverse.symm
  · have hnop : ¬ StarRing.IsDualCoreInvertible (op a) := by rwa [isDualCoreInvertible_op_iff]
    rw [StarRing.dualCoreInverse_eq_zero_of_not_isDualCoreInvertible hnop,
      StarRing.coreInverse_eq_zero_of_not_isCoreInvertible ha, op_zero]

end MulOppositeTransfer

section ProductAndPiTransfer

/-- Componentwise characterization of index-`k` Drazin inverses in a direct product. -/
theorem isDrazinInverseOf_prod_iff {R S : Type*} [Monoid R] [Monoid S]
    {a x : R × S} {k : ℕ} :
    IsDrazinInverseOf a x k ↔ IsDrazinInverseOf a.1 x.1 k ∧ IsDrazinInverseOf a.2 x.2 k := by
  simp only [isDrazinInverseOf_iff, Commute, SemiconjBy, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.pow_fst, Prod.pow_snd]
  tauto

/-- Componentwise characterization of Drazin invertibility in a direct product. -/
theorem isDrazinInvertible_prod_iff {R S : Type*} [Monoid R] [Monoid S] {a : R × S} :
    IsDrazinInvertible a ↔ IsDrazinInvertible a.1 ∧ IsDrazinInvertible a.2 := by
  refine ⟨fun ⟨x, k, hx⟩ ↦ ?_, fun ⟨⟨x₁, k₁, h₁⟩, ⟨x₂, k₂, h₂⟩⟩ ↦ ?_⟩
  · rcases isDrazinInverseOf_prod_iff.mp hx with ⟨h1, h2⟩
    exact ⟨⟨x.1, k, h1⟩, ⟨x.2, k, h2⟩⟩
  · refine ⟨(x₁, x₂), max k₁ k₂, isDrazinInverseOf_prod_iff.mpr ?_⟩
    exact ⟨h₁.mono (le_max_left k₁ k₂), h₂.mono (le_max_right k₁ k₂)⟩

/-- Componentwise characterization of group invertibility in a direct product. -/
theorem isGroupInvertible_prod_iff {R S : Type*} [Monoid R] [Monoid S] {a : R × S} :
    IsGroupInvertible a ↔ IsGroupInvertible a.1 ∧ IsGroupInvertible a.2 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_,
    fun ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ ↦ ⟨(x₁, x₂), isDrazinInverseOf_prod_iff.mpr ⟨h₁, h₂⟩⟩⟩
  rcases isDrazinInverseOf_prod_iff.mp hx with ⟨h1, h2⟩
  exact ⟨⟨x.1, h1⟩, ⟨x.2, h2⟩⟩

/-- In a direct product, the Drazin index of a pair of Drazin-invertible elements is the maximum of
their Drazin indices. -/
theorem drazinIndex_prod {R S : Type*} [Monoid R] [Monoid S] {a : R} {b : S}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) :
    drazinIndex (a, b) = max (drazinIndex a) (drazinIndex b) := by
  have hab : IsDrazinInvertible (a, b) := isDrazinInvertible_prod_iff.mpr ⟨ha, hb⟩
  apply le_antisymm
  · rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
    rcases hb.exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
    have hxy : IsDrazinInverseOf (a, b) (x, y) (max (drazinIndex a) (drazinIndex b)) :=
      isDrazinInverseOf_prod_iff.mpr ⟨hx.mono (le_max_left _ _), hy.mono (le_max_right _ _)⟩
    exact hxy.drazinIndex_le
  · rcases hab.exists_isDrazinInverseOf_drazinIndex with ⟨z, hz⟩
    rcases isDrazinInverseOf_prod_iff.mp hz with ⟨h1, h2⟩
    exact max_le h1.drazinIndex_le h2.drazinIndex_le

/-- In a direct product, `drazinInverse (a, b) = (drazinInverse a, drazinInverse b)` whenever both
components are Drazin invertible. -/
theorem drazinInverse_prod {R S : Type*} [Monoid R] [Zero R] [Monoid S] [Zero S]
    {a : R} {b : S} (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) :
    drazinInverse (a, b) = (drazinInverse a, drazinInverse b) := by
  have h : IsDrazinInverseOf (a, b) (drazinInverse a, drazinInverse b)
      (max (drazinIndex a) (drazinIndex b)) :=
    isDrazinInverseOf_prod_iff.mpr
      ⟨ha.isDrazinInverseOf_drazinInverse.mono (le_max_left _ _),
        hb.isDrazinInverseOf_drazinInverse.mono (le_max_right _ _)⟩
  exact h.eq_drazinInverse.symm

/-- Componentwise characterization of `{1,3}`-inverses in a direct product. -/
theorem isOneThreeInverse_prod_iff {R S : Type*} [Mul R] [Star R] [Mul S] [Star S]
    {a y : R × S} :
    StarRing.IsOneThreeInverse a y ↔
      StarRing.IsOneThreeInverse a.1 y.1 ∧ StarRing.IsOneThreeInverse a.2 y.2 := by
  simp only [StarRing.isOneThreeInverse_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_star, Prod.snd_star]
  tauto

/-- Componentwise characterization of `{1,4}`-inverses in a direct product. -/
theorem isOneFourInverse_prod_iff {R S : Type*} [Mul R] [Star R] [Mul S] [Star S]
    {a y : R × S} :
    StarRing.IsOneFourInverse a y ↔
      StarRing.IsOneFourInverse a.1 y.1 ∧ StarRing.IsOneFourInverse a.2 y.2 := by
  simp only [StarRing.isOneFourInverse_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_star, Prod.snd_star]
  tauto

/-- Componentwise characterization of Moore–Penrose inverses in a direct product. -/
theorem isMoorePenroseInverse_prod_iff {R S : Type*} [Mul R] [Star R] [Mul S] [Star S]
    {a y : R × S} :
    StarRing.IsMoorePenroseInverse a y ↔
      StarRing.IsMoorePenroseInverse a.1 y.1 ∧ StarRing.IsMoorePenroseInverse a.2 y.2 := by
  simp only [StarRing.isMoorePenroseInverse_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_star, Prod.snd_star]
  tauto

/-- Componentwise characterization of Moore–Penrose invertibility in a direct product. -/
theorem isMoorePenroseInvertible_prod_iff {R S : Type*} [Mul R] [Star R] [Mul S] [Star S]
    {a : R × S} :
    StarRing.IsMoorePenroseInvertible a ↔
      StarRing.IsMoorePenroseInvertible a.1 ∧ StarRing.IsMoorePenroseInvertible a.2 := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_,
    fun ⟨⟨y₁, h₁⟩, ⟨y₂, h₂⟩⟩ ↦ ⟨(y₁, y₂), isMoorePenroseInverse_prod_iff.mpr ⟨h₁, h₂⟩⟩⟩
  rcases isMoorePenroseInverse_prod_iff.mp hy with ⟨h1, h2⟩
  exact ⟨⟨y.1, h1⟩, ⟨y.2, h2⟩⟩

/-- In a direct product, `moorePenroseInverse (a, b)` equals the componentwise pair whenever both
components are Moore–Penrose invertible. -/
theorem moorePenroseInverse_prod {R S : Type*} [Semigroup R] [Zero R] [StarMul R]
    [Semigroup S] [Zero S] [StarMul S] {a : R} {b : S}
    (ha : StarRing.IsMoorePenroseInvertible a) (hb : StarRing.IsMoorePenroseInvertible b) :
    StarRing.moorePenroseInverse (a, b) =
      (StarRing.moorePenroseInverse a, StarRing.moorePenroseInverse b) :=
  (isMoorePenroseInverse_prod_iff.mpr
    ⟨ha.isMoorePenroseInverse_moorePenroseInverse,
      hb.isMoorePenroseInverse_moorePenroseInverse⟩).eq_moorePenroseInverse.symm

/-- Componentwise characterization of core inverses in a direct product. -/
theorem isCoreInverseOf_prod_iff {R S : Type*} [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    {a x : R × S} :
    StarRing.IsCoreInverseOf a x ↔
      StarRing.IsCoreInverseOf a.1 x.1 ∧ StarRing.IsCoreInverseOf a.2 x.2 := by
  simp only [StarRing.isCoreInverseOf_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.pow_fst, Prod.pow_snd, Prod.fst_star, Prod.snd_star]
  tauto

/-- Componentwise characterization of dual core inverses in a direct product. -/
theorem isDualCoreInverseOf_prod_iff {R S : Type*} [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    {a x : R × S} :
    StarRing.IsDualCoreInverseOf a x ↔
      StarRing.IsDualCoreInverseOf a.1 x.1 ∧ StarRing.IsDualCoreInverseOf a.2 x.2 := by
  simp only [StarRing.isDualCoreInverseOf_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.pow_fst, Prod.pow_snd, Prod.fst_star, Prod.snd_star]
  tauto

/-- In a direct product, `coreInverse (a, b) = (coreInverse a, coreInverse b)` whenever both
components are core invertible. -/
theorem coreInverse_prod {R S : Type*} [Monoid R] [Zero R] [StarMul R]
    [Monoid S] [Zero S] [StarMul S] {a : R} {b : S}
    (ha : StarRing.IsCoreInvertible a) (hb : StarRing.IsCoreInvertible b) :
    StarRing.coreInverse (a, b) = (StarRing.coreInverse a, StarRing.coreInverse b) :=
  (isCoreInverseOf_prod_iff.mpr
    ⟨ha.isCoreInverseOf_coreInverse, hb.isCoreInverseOf_coreInverse⟩).eq_coreInverse.symm

/-- In a direct product, `dualCoreInverse (a, b) = (dualCoreInverse a, dualCoreInverse b)` whenever
both components are dual core invertible. -/
theorem dualCoreInverse_prod {R S : Type*} [Monoid R] [Zero R] [StarMul R]
    [Monoid S] [Zero S] [StarMul S] {a : R} {b : S}
    (ha : StarRing.IsDualCoreInvertible a) (hb : StarRing.IsDualCoreInvertible b) :
    StarRing.dualCoreInverse (a, b) =
      (StarRing.dualCoreInverse a, StarRing.dualCoreInverse b) :=
  (isDualCoreInverseOf_prod_iff.mpr
    ⟨ha.isDualCoreInverseOf_dualCoreInverse,
      hb.isDualCoreInverseOf_dualCoreInverse⟩).eq_dualCoreInverse.symm

/-- Pointwise characterization of Moore–Penrose inverses in an indexed product `∀ i, P i`. -/
theorem isMoorePenroseInverse_pi_iff {ι : Type*} {P : ι → Type*}
    [∀ i, Mul (P i)] [∀ i, Star (P i)] {a y : ∀ i, P i} :
    StarRing.IsMoorePenroseInverse a y ↔ ∀ i, StarRing.IsMoorePenroseInverse (a i) (y i) := by
  simp only [StarRing.isMoorePenroseInverse_iff, funext_iff, Pi.mul_apply, Pi.star_apply]
  aesop

/-- Pointwise characterization of core inverses in an indexed product `∀ i, P i`. -/
theorem isCoreInverseOf_pi_iff {ι : Type*} {P : ι → Type*}
    [∀ i, Monoid (P i)] [∀ i, StarMul (P i)] {a x : ∀ i, P i} :
    StarRing.IsCoreInverseOf a x ↔ ∀ i, StarRing.IsCoreInverseOf (a i) (x i) := by
  simp only [StarRing.isCoreInverseOf_iff, funext_iff, Pi.mul_apply, Pi.pow_apply, Pi.star_apply]
  aesop

/-- Pointwise characterization of index-`k` Drazin inverses in an indexed product `∀ i, P i`. -/
theorem isDrazinInverseOf_pi_iff {ι : Type*} {P : ι → Type*}
    [∀ i, Monoid (P i)] {a x : ∀ i, P i} {k : ℕ} :
    IsDrazinInverseOf a x k ↔ ∀ i, IsDrazinInverseOf (a i) (x i) k := by
  simp only [isDrazinInverseOf_iff, Commute, SemiconjBy, funext_iff, Pi.mul_apply, Pi.pow_apply]
  aesop

end ProductAndPiTransfer

section MatrixReindexTransfer

/-- Reindexing rows and columns of square matrices along a bijection `e : m ≃ n` as a
`StarRingEquiv`. -/
def reindexStarRingEquiv (R : Type*) {m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] (e : m ≃ n) :
    Matrix m m R ≃⋆+* Matrix n n R where
  __ := Matrix.reindexRingEquiv R e
  map_star' A := by
    change Matrix.reindex e e (star A) = star (Matrix.reindex e e A)
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]

/-- Definitional characterization of `reindexStarRingEquiv` as `Matrix.reindex e e`. -/
theorem reindexStarRingEquiv_def (R : Type*) {m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] (e : m ≃ n) :
    ⇑(reindexStarRingEquiv R e) = Matrix.reindex e e := by
  rfl

/-- Applying `reindexStarRingEquiv` to a square matrix computes `Matrix.reindex e e`. -/
@[simp]
theorem reindexStarRingEquiv_apply (R : Type*) {m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m R) :
    reindexStarRingEquiv R e A = A.reindex e e := by
  rfl

/-- Applying the inverse of `reindexStarRingEquiv` computes `Matrix.reindex e.symm e.symm`. -/
@[simp]
theorem reindexStarRingEquiv_symm_apply (R : Type*) {m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] (e : m ≃ n) (B : Matrix n n R) :
    (reindexStarRingEquiv R e).symm B = B.reindex e.symm e.symm := by
  rfl

/-- Reindexing along `Equiv.refl` is the identity `StarRingEquiv`. -/
@[simp]
theorem reindexStarRingEquiv_refl (R : Type*) {n : Type*} [Semiring R] [StarRing R]
    [Fintype n] :
    reindexStarRingEquiv R (Equiv.refl n) = StarRingEquiv.refl (A := Matrix n n R) := by
  ext A i j
  rfl

/-- Reindexing along a composition of equivalences is the composition of `reindexStarRingEquiv`s. -/
@[simp]
theorem reindexStarRingEquiv_trans (R : Type*) {m n o : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype o] (e : m ≃ n) (e' : n ≃ o) :
    (reindexStarRingEquiv R e).trans (reindexStarRingEquiv R e') =
      reindexStarRingEquiv R (e.trans e') := by
  ext A i j
  rfl

/-- Matrix reindexing preserves and reflects Moore–Penrose inverses. -/
theorem matrixEquiv_preserves_starMoorePenrose {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] (e : m ≃ n) {A X : Matrix m m R} :
    StarRing.IsMoorePenroseInverse (A.reindex e e) (X.reindex e e) ↔
      StarRing.IsMoorePenroseInverse A X :=
  starRingEquiv_isMoorePenroseInverse_iff (reindexStarRingEquiv R e)

/-- `StarRing.moorePenroseInverse` commutes with square matrix reindexing. -/
theorem moorePenroseInverse_reindex {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m R) :
    StarRing.moorePenroseInverse (A.reindex e e) =
      (StarRing.moorePenroseInverse A).reindex e e :=
  starRingEquiv_moorePenroseInverse (reindexStarRingEquiv R e) A

/-- Matrix reindexing preserves and reflects core inverses. -/
theorem isCoreInverseOf_reindex_iff {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    {A X : Matrix m m R} :
    StarRing.IsCoreInverseOf (A.reindex e e) (X.reindex e e) ↔
      StarRing.IsCoreInverseOf A X :=
  starRingEquiv_isCoreInverseOf_iff (reindexStarRingEquiv R e)

/-- `StarRing.coreInverse` commutes with square matrix reindexing. -/
theorem coreInverse_reindex {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (A : Matrix m m R) :
    StarRing.coreInverse (A.reindex e e) = (StarRing.coreInverse A).reindex e e :=
  starRingEquiv_coreInverse (reindexStarRingEquiv R e) A

/-- Matrix reindexing preserves and reflects dual core inverses. -/
theorem isDualCoreInverseOf_reindex_iff {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    {A X : Matrix m m R} :
    StarRing.IsDualCoreInverseOf (A.reindex e e) (X.reindex e e) ↔
      StarRing.IsDualCoreInverseOf A X :=
  starRingEquiv_isDualCoreInverseOf_iff (reindexStarRingEquiv R e)

/-- `StarRing.dualCoreInverse` commutes with square matrix reindexing. -/
theorem dualCoreInverse_reindex {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (A : Matrix m m R) :
    StarRing.dualCoreInverse (A.reindex e e) = (StarRing.dualCoreInverse A).reindex e e :=
  starRingEquiv_dualCoreInverse (reindexStarRingEquiv R e) A

/-- Matrix reindexing preserves and reflects inner inverses. -/
theorem isInnerInverse_reindex_iff {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n] (e : m ≃ n) {A X : Matrix m m R} :
    IsInnerInverse (A.reindex e e) (X.reindex e e) ↔ IsInnerInverse A X :=
  (Matrix.reindexRingEquiv R e).isInnerInverse_iff

/-- Matrix reindexing preserves and reflects reflexive (semigroup) inverses. -/
theorem isSemigroupInverse_reindex_iff {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n] (e : m ≃ n) {A X : Matrix m m R} :
    IsSemigroupInverse (A.reindex e e) (X.reindex e e) ↔ IsSemigroupInverse A X :=
  (Matrix.reindexRingEquiv R e).isSemigroupInverse_iff

/-- Matrix reindexing preserves and reflects index-`k` Drazin inverses. -/
theorem isDrazinInverseOf_reindex_iff {R m n : Type*} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    {A X : Matrix m m R} {k : ℕ} :
    IsDrazinInverseOf (A.reindex e e) (X.reindex e e) k ↔ IsDrazinInverseOf A X k :=
  isDrazinInverseOf_map_iff_of_injective (Matrix.reindexRingEquiv R e).injective

/-- `drazinInverse` commutes with square matrix reindexing. -/
theorem drazinInverse_reindex {R m n : Type*} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (A : Matrix m m R) :
    drazinInverse (A.reindex e e) = (drazinInverse A).reindex e e := by
  by_cases ha : IsDrazinInvertible A
  · exact (map_drazinInverse (Matrix.reindexRingEquiv R e) ha).symm
  · have hna : ¬ IsDrazinInvertible (A.reindex e e) := by
      rintro ⟨Y, k, hY⟩
      refine ha ⟨Y.reindex e.symm e.symm, k, (isDrazinInverseOf_reindex_iff e).mp ?_⟩
      simpa only [show (Y.reindex e.symm e.symm).reindex e e = Y from
        (Matrix.reindexRingEquiv R e).apply_symm_apply Y] using hY
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hna]
    exact (map_zero (Matrix.reindexRingEquiv R e)).symm

end MatrixReindexTransfer

section ClineCompatibility

/-- Compatibility of Cline's shift formula with a `StarRingEquiv`: `e (drazinInverse (a * b))`
equals `e a * drazinInverse (e b * e a) ^ 2 * e b`. -/
theorem starRingEquiv_cline_drazinInverse_mul {R S : Type*} [Semiring R] [Star R]
    [Semiring S] [Star S] (e : R ≃⋆+* S) (a b : R) :
    e (drazinInverse (a * b)) = e a * drazinInverse (e b * e a) ^ 2 * e b := by
  rw [← starRingEquiv_drazinInverse e (a * b), map_mul]
  exact Monoid.drazinInverse_mul_eq_mul_sq_mul (e a) (e b)

/-- Compatibility of Cline's shift formula with a monoid homomorphism on monoids with zero:
whenever `b * a` is Drazin invertible,
`f (drazinInverse (a * b)) = f a * drazinInverse (f b * f a) ^ 2 * f b`. -/
theorem map_cline_drazinInverse_mul {R S F : Type*} [MonoidWithZero R] [MonoidWithZero S]
    [FunLike F R S] [MonoidHomClass F R S] (f : F) {a b : R} (h : IsDrazinInvertible (b * a)) :
    f (drazinInverse (a * b)) = f a * drazinInverse (f b * f a) ^ 2 * f b := by
  have hab : IsDrazinInvertible (a * b) := Monoid.isDrazinInvertible_mul_comm.mpr h
  rw [map_drazinInverse f hab, map_mul]
  exact Monoid.drazinInverse_mul_eq_mul_sq_mul (f a) (f b)

/-- Compatibility of Cline's shift formula with `MulOpposite`: since `op a * op b = op (b * a)`,
`drazinInverse (op a * op b) = op (b * drazinInverse (a * b) ^ 2 * a)`. -/
theorem op_cline_drazinInverse_mul {R : Type*} [MonoidWithZero R] (a b : R) :
    drazinInverse (op a * op b) = op (b * drazinInverse (a * b) ^ 2 * a) := by
  rw [← op_mul, drazinInverse_op, Monoid.drazinInverse_mul_eq_mul_sq_mul b a]

/-- Compatibility of Cline's shift formula with direct products of monoids with zero. -/
theorem prod_cline_drazinInverse_mul {R S : Type*} [MonoidWithZero R] [MonoidWithZero S]
    (a b : R × S) :
    drazinInverse (a * b) = a * drazinInverse (b * a) ^ 2 * b :=
  Monoid.drazinInverse_mul_eq_mul_sq_mul a b

/-- Compatibility of Cline's shift formula with square matrix reindexing. -/
theorem reindex_cline_drazinInverse_mul {R m n : Type*} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (A B : Matrix m m R) :
    (drazinInverse (A * B)).reindex e e =
      A.reindex e e * drazinInverse (B.reindex e e * A.reindex e e) ^ 2 * B.reindex e e := by
  rw [← drazinInverse_reindex e (A * B)]
  have hmul : (A * B).reindex e e = A.reindex e e * B.reindex e e :=
    map_mul (Matrix.reindexRingEquiv R e) A B
  rw [hmul]
  exact Monoid.drazinInverse_mul_eq_mul_sq_mul (A.reindex e e) (B.reindex e e)

end ClineCompatibility

section ConcreteFourWaySeparation

/-- Concrete singular idempotent `2 × 2` rational matrix `[[1, 1], [0, 0]]` witnessing pairwise
separation of group/Drazin, Moore–Penrose, core, and dual core inverses. -/
def separationMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(1 : ℚ), 1], ![0, 0]]

/-- Definitional formula for `separationMatrix`. -/
theorem separationMatrix_def :
    separationMatrix = Matrix.of ![![(1 : ℚ), 1], ![0, 0]] := by
  rfl

/-- Explicit Moore–Penrose inverse candidate `[[1/2, 0], [1/2, 0]]` for `separationMatrix`. -/
def separationMPMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(1 / 2 : ℚ), 0], ![1 / 2, 0]]

/-- Definitional formula for `separationMPMatrix`. -/
theorem separationMPMatrix_def :
    separationMPMatrix = Matrix.of ![![(1 / 2 : ℚ), 0], ![1 / 2, 0]] := by
  rfl

/-- Explicit core inverse candidate `[[1, 0], [0, 0]]` for `separationMatrix`. -/
def separationCoreMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(1 : ℚ), 0], ![0, 0]]

/-- Definitional formula for `separationCoreMatrix`. -/
theorem separationCoreMatrix_def :
    separationCoreMatrix = Matrix.of ![![(1 : ℚ), 0], ![0, 0]] := by
  rfl

/-- Explicit dual core inverse candidate `[[1/2, 1/2], [1/2, 1/2]]` for `separationMatrix`. -/
def separationDualCoreMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]

/-- Definitional formula for `separationDualCoreMatrix`. -/
theorem separationDualCoreMatrix_def :
    separationDualCoreMatrix = Matrix.of ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]] := by
  rfl

/-- `separationMatrix` is singular (not a unit). -/
theorem not_isUnit_separationMatrix : ¬ IsUnit separationMatrix := by
  rintro ⟨u, hu⟩
  have h1 : (u : Matrix (Fin 2) (Fin 2) ℚ) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) = 1 := u.mul_inv
  rw [hu] at h1
  have hrow := congrFun (congrFun h1 1) 1
  simp only [separationMatrix_def, Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at hrow
  norm_num at hrow

/-- `separationMatrix` is idempotent. -/
theorem isIdempotentElem_separationMatrix : IsIdempotentElem separationMatrix := by
  rw [IsIdempotentElem, separationMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `separationMatrix` is group invertible with `drazinInverse` equal to itself. -/
theorem isGroupInvertible_and_drazinInverse_separationMatrix :
    IsGroupInvertible separationMatrix ∧ drazinInverse separationMatrix = separationMatrix :=
  ⟨isIdempotentElem_separationMatrix.isGroupInvertible,
    isIdempotentElem_separationMatrix.drazinInverse_eq_self⟩

/-- `StarRing.moorePenroseInverse separationMatrix = separationMPMatrix`. -/
theorem moorePenroseInverse_separationMatrix :
    StarRing.moorePenroseInverse separationMatrix = separationMPMatrix := by
  have hmp : StarRing.IsMoorePenroseInverse separationMatrix separationMPMatrix := by
    rw [StarRing.isMoorePenroseInverse_iff, separationMatrix_def, separationMPMatrix_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact hmp.eq_moorePenroseInverse.symm

/-- `StarRing.coreInverse separationMatrix = separationCoreMatrix`. -/
theorem coreInverse_separationMatrix :
    StarRing.coreInverse separationMatrix = separationCoreMatrix := by
  have hc : StarRing.IsCoreInverseOf separationMatrix separationCoreMatrix := by
    rw [StarRing.isCoreInverseOf_iff, separationMatrix_def, separationCoreMatrix_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  exact hc.eq_coreInverse.symm

/-- `StarRing.dualCoreInverse separationMatrix = separationDualCoreMatrix`. -/
theorem dualCoreInverse_separationMatrix :
    StarRing.dualCoreInverse separationMatrix = separationDualCoreMatrix := by
  have hdc : StarRing.IsDualCoreInverseOf separationMatrix separationDualCoreMatrix := by
    rw [StarRing.isDualCoreInverseOf_iff, separationMatrix_def, separationDualCoreMatrix_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact hdc.eq_dualCoreInverse.symm

/-- Non-vacuity and four-way separation theorem: on the singular rational `2 × 2` matrix
`separationMatrix`, the group/Drazin, Moore–Penrose, core, and dual core inverses all exist and are
pairwise distinct. -/
theorem four_way_generalizedInverse_separation :
    ¬ IsUnit separationMatrix ∧
      IsGroupInvertible separationMatrix ∧
      drazinInverse separationMatrix = separationMatrix ∧
      StarRing.moorePenroseInverse separationMatrix = separationMPMatrix ∧
      StarRing.coreInverse separationMatrix = separationCoreMatrix ∧
      StarRing.dualCoreInverse separationMatrix = separationDualCoreMatrix ∧
      drazinInverse separationMatrix ≠ StarRing.moorePenroseInverse separationMatrix ∧
      drazinInverse separationMatrix ≠ StarRing.coreInverse separationMatrix ∧
      drazinInverse separationMatrix ≠ StarRing.dualCoreInverse separationMatrix ∧
      StarRing.moorePenroseInverse separationMatrix ≠ StarRing.coreInverse separationMatrix ∧
      StarRing.moorePenroseInverse separationMatrix ≠ StarRing.dualCoreInverse separationMatrix ∧
      StarRing.coreInverse separationMatrix ≠ StarRing.dualCoreInverse separationMatrix := by
  have hgd := isGroupInvertible_and_drazinInverse_separationMatrix
  have hmp := moorePenroseInverse_separationMatrix
  have hc := coreInverse_separationMatrix
  have hdc := dualCoreInverse_separationMatrix
  refine ⟨not_isUnit_separationMatrix, hgd.1, hgd.2, hmp, hc, hdc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgd.2, hmp]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [separationMatrix_def, separationMPMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    norm_num at h00
  · rw [hgd.2, hc]; intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [separationMatrix_def, separationCoreMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  · rw [hgd.2, hdc]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [separationMatrix_def, separationDualCoreMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    norm_num at h00
  · rw [hmp, hc]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [separationMPMatrix_def, separationCoreMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    norm_num at h00
  · rw [hmp, hdc]; intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [separationMPMatrix_def, separationDualCoreMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  · rw [hc, hdc]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [separationCoreMatrix_def, separationDualCoreMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    norm_num at h00

/-- Concrete demonstration of `reindexStarRingEquiv` with `Equiv.swap (0 : Fin 2) 1` preserving
the Moore–Penrose and core inverses of `separationMatrix`. -/
theorem reindex_swap_separationMatrix_inverses :
    StarRing.moorePenroseInverse
        (reindexStarRingEquiv ℚ (Equiv.swap (0 : Fin 2) 1) separationMatrix) =
      reindexStarRingEquiv ℚ (Equiv.swap (0 : Fin 2) 1) separationMPMatrix ∧
    StarRing.coreInverse
        (reindexStarRingEquiv ℚ (Equiv.swap (0 : Fin 2) 1) separationMatrix) =
      reindexStarRingEquiv ℚ (Equiv.swap (0 : Fin 2) 1) separationCoreMatrix := by
  refine ⟨?_, ?_⟩
  · rw [starRingEquiv_moorePenroseInverse, moorePenroseInverse_separationMatrix]
  · rw [starRingEquiv_coreInverse, coreInverse_separationMatrix]

/-- Concrete demonstration of `MulOpposite.op` sending the core inverse of `separationMatrix` to
the dual core inverse of `op separationMatrix`. -/
theorem op_dualCoreInverse_separationMatrix :
    StarRing.dualCoreInverse (op separationMatrix) = op (StarRing.coreInverse separationMatrix) ∧
      StarRing.dualCoreInverse (op separationMatrix) = op separationCoreMatrix :=
  ⟨dualCoreInverse_op separationMatrix, by
    rw [dualCoreInverse_op, coreInverse_separationMatrix]⟩

end ConcreteFourWaySeparation

end RingTheory.StarMatrixInterop
