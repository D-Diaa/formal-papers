/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse

import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Symmetric Frobenius Structure, Dual Basis, and the Casimir Element of the Type-A Hecke Algebra

This module develops the symmetric Frobenius bilinear structure, dual Iwahori--Matsumoto basis,
self-duality isomorphism, and Frobenius Casimir element of the finite-strand type-$A$
Iwahori--Hecke algebra `TauCeti.TypeAHeckeAlgebra R q n` over an arbitrary commutative ring `R`
and unit parameter `q : Rˣ`, for any Coxeter system `cs` of type $A_{n-1}$ on a group `W`:

1. **Canonical Frobenius bilinear form and dual Iwahori--Matsumoto basis**:
   the $R$-bilinear multiplication pairing `canonicalBilinear q cs` sending `(x, y)` to
   `canonicalTrace cs (x * y)` is symmetric, associative, unital, and word-reversal invariant,
   making `canonicalTrace cs` a symmetric Frobenius functional
   (`LinearMap.IsSymmetricFrobeniusFunctional`) over every commutative ring `R`. Reindexing the
   basis `basisTw q cs` along group inversion `Equiv.inv W` yields the dual basis `dualBasisTw q cs`
   with `dualBasisTw q cs w = Tw q cs w⁻¹`, exact biorthogonality
   `canonicalBilinear q cs (dualBasisTw q cs v) (basisTw q cs w) = δ_{v,w}`, finitely supported and
   finite-`W` reconstruction formulas, and identically vanishing left and right radicals.
2. **Symmetric Frobenius self-duality isomorphism**:
   when `W` is finite, `canonicalToDualEquiv q cs` identifies `TypeAHeckeAlgebra R q n` $R$-linearly
   with `Module.Dual R (TypeAHeckeAlgebra R q n)` via `x ↦ canonicalBilinear q cs x` and explicit
   inverse `canonicalDualInv q cs` sending `φ ↦ ∑ w : W, φ (Tw q cs w) • Tw q cs w⁻¹`, intertwining
   both left and right multiplication actions, carrying `dualBasisTw q cs` to
   `(basisTw q cs).dualBasis`,
   and recovering `canonicalTrace cs` at `1`.
3. **Frobenius Casimir tensor and central Casimir element**:
   for finite `W`, the Casimir tensor `casimirTensor q cs = ∑ w : W, Tw q cs w ⊗ₜ[R] Tw q cs w⁻¹`
   is `TensorProduct.comm`-symmetric, satisfies the left and right Frobenius snake identities, and
   satisfies the two-sided bimodule intertwining identity
   `∑ w : W, (z * Tw q cs w) ⊗ₜ[R] Tw q cs w⁻¹ = ∑ w : W, Tw q cs w ⊗ₜ[R] (Tw q cs w⁻¹ * z)`.
   Its multiplication image `casimirElement q cs = ∑ w : W, Tw q cs w * Tw q cs w⁻¹` lies in
   `Subalgebra.center R (TypeAHeckeAlgebra R q n)` over every commutative ring `R`, is fixed by
   word reversal, has canonical trace and identity PBW coordinate `(Fintype.card W : R)`,
   specializes to `(Fintype.card W : R) • 1` when `q = q⁻¹`, and acts under the index and sign
   characters by the Poincaré evaluations `∑ w : W, q ^ (2 * cs.length w)` and
   `∑ w : W, (q⁻¹) ^ (2 * cs.length w)` (factoring into quantum factorials on
   `permCoxeterSystem n`).
   Explicit two-strand formulas and rational witnesses exhibit non-scalarity at `q = 2` alongside
   scalar specialization at `q = 1`.

## Main declarations

* `PaperLib.TypeAHeckeAlgebra.canonicalBilinear`: the canonical Frobenius $R$-bilinear form
  `(x, y) ↦ canonicalTrace cs (x * y)` on `TypeAHeckeAlgebra R q n`.
* `PaperLib.TypeAHeckeAlgebra.isSymmetricFrobeniusFunctional_canonicalTrace`,
  `PaperLib.TypeAHeckeAlgebra.isFrobeniusFunctional_canonicalTrace`: `canonicalTrace cs` is a
  symmetric Frobenius functional over every commutative ring `R`.
* `PaperLib.TypeAHeckeAlgebra.dualBasisTw`: the dual Iwahori--Matsumoto basis `w ↦ Tw q cs w⁻¹`,
  with biorthogonality `canonicalBilinear_dualBasisTw_basisTw`,
  `canonicalBilinear_basisTw_dualBasisTw`, and reconstruction formulas
  `finsuppSum_canonicalBilinear_Tw_inv_smul_Tw`, `finsuppSum_canonicalBilinear_Tw_smul_Tw_inv`,
  `sum_canonicalBilinear_Tw_inv_smul_Tw`, `sum_canonicalBilinear_Tw_smul_Tw_inv`.
* `PaperLib.TypeAHeckeAlgebra.forall_canonicalTrace_mul_eq_zero_iff_right`,
  `PaperLib.TypeAHeckeAlgebra.forall_canonicalBilinear_eq_zero_iff_left`,
  `PaperLib.TypeAHeckeAlgebra.forall_canonicalBilinear_eq_zero_iff_right`,
  `PaperLib.TypeAHeckeAlgebra.canonicalBilinear_injective`,
  `PaperLib.TypeAHeckeAlgebra.flip_canonicalBilinear_injective`: vanishing left and right radicals
  over every commutative ring `R`.
* `PaperLib.TypeAHeckeAlgebra.canonicalDualInv`,
  `PaperLib.TypeAHeckeAlgebra.canonicalToDualEquiv`: explicit $R$-linear Frobenius self-duality
  isomorphism `TypeAHeckeAlgebra R q n ≃ₗ[R] Module.Dual R (TypeAHeckeAlgebra R q n)` when
  `[Fintype W]`, with bimodule intertwining laws `canonicalToDualEquiv_mul_right` and
  `canonicalToDualEquiv_mul_left`.
* `PaperLib.TypeAHeckeAlgebra.casimirTensor`,
  `PaperLib.TypeAHeckeAlgebra.casimirElement`: the Frobenius Casimir tensor in
  `TypeAHeckeAlgebra R q n ⊗[R] TypeAHeckeAlgebra R q n` and central Casimir element in
  `TypeAHeckeAlgebra R q n` when `[Fintype W]`.
* `PaperLib.TypeAHeckeAlgebra.sum_mul_Tw_tmul_Tw_inv`,
  `PaperLib.TypeAHeckeAlgebra.commute_casimirElement`,
  `PaperLib.TypeAHeckeAlgebra.casimirElement_mem_center`: two-sided Casimir tensor intertwining and
  centrality of `casimirElement q cs`.
* `PaperLib.TypeAHeckeAlgebra.canonicalTrace_casimirElement`,
  `PaperLib.TypeAHeckeAlgebra.basisTw_repr_casimirElement_one`,
  `PaperLib.TypeAHeckeAlgebra.reverse_toInfinite_casimirElement`,
  `PaperLib.TypeAHeckeAlgebra.casimirElement_of_eq_inv`,
  `PaperLib.TypeAHeckeAlgebra.indexCharacter_toInfinite_casimirElement`,
  `PaperLib.TypeAHeckeAlgebra.signCharacter_toInfinite_casimirElement`,
  `PaperLib.TypeAHeckeAlgebra.indexCharacter_toInfinite_casimirElement_perm`,
  `PaperLib.TypeAHeckeAlgebra.signCharacter_toInfinite_casimirElement_perm`: trace, identity
  coordinate, reversal invariance, group-algebra specialization, and Poincaré / quantum-factorial
  eigenvalues of `casimirElement`.
* `PaperLib.TypeAHeckeAlgebra.casimirElement_perm_two`,
  `PaperLib.TypeAHeckeAlgebra.casimirElement_ne_algebraMap_perm_two_rat`,
  `PaperLib.TypeAHeckeAlgebra.casimirElement_eq_algebraMap_perm_two_one_rat`: explicit two-strand
  expansion and non-vacuity witnesses over `ℚ`.
-/

public section

namespace PaperLib

namespace TypeAHeckeAlgebra

open TauCeti TauCeti.TypeAHeckeAlgebra

open scoped TensorProduct

/-! ### Canonical Frobenius bilinear form and dual Iwahori--Matsumoto basis -/

section FrobeniusFormAndDualBasis

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

variable (q) in
/-- The **canonical Frobenius bilinear form** $B_\tau(x, y) = \tau(x y)$ on the finite-strand
type-$A$ Hecke algebra `TypeAHeckeAlgebra R q n`, induced by the canonical symmetrizing trace
`canonicalTrace cs`. -/
noncomputable def canonicalBilinear :
    TypeAHeckeAlgebra R q n →ₗ[R] TypeAHeckeAlgebra R q n →ₗ[R] R :=
  (LinearMap.mul R (TypeAHeckeAlgebra R q n)).compr₂ (canonicalTrace cs)

/-- Structural definition of `canonicalBilinear` as multiplication composed with
`canonicalTrace`. -/
theorem canonicalBilinear_def :
    canonicalBilinear q cs =
      (LinearMap.mul R (TypeAHeckeAlgebra R q n)).compr₂ (canonicalTrace cs) := by
  rfl

/-- Evaluation of `canonicalBilinear` on `x` and `y` is `canonicalTrace cs (x * y)`. -/
@[simp, grind =]
theorem canonicalBilinear_apply (x y : TypeAHeckeAlgebra R q n) :
    canonicalBilinear q cs x y = canonicalTrace cs (x * y) := by
  rfl

/-- The canonical Frobenius bilinear form is symmetric: $B_\tau(x, y) = B_\tau(y, x)$. -/
theorem canonicalBilinear_symm (x y : TypeAHeckeAlgebra R q n) :
    canonicalBilinear q cs x y = canonicalBilinear q cs y x :=
  canonicalTrace_mul_comm cs x y

/-- `canonicalBilinear q cs` is a symmetric bilinear form (`LinearMap.BilinForm.IsSymm`). -/
theorem isSymm_canonicalBilinear : (canonicalBilinear (R := R) q cs).IsSymm where
  eq := canonicalBilinear_symm cs

/-- Flipping the arguments of `canonicalBilinear` leaves it unchanged. -/
@[simp, grind =]
theorem flip_canonicalBilinear :
    (canonicalBilinear (R := R) q cs).flip = canonicalBilinear q cs := by
  ext x y
  exact canonicalBilinear_symm cs y x

/-- Associativity of the canonical Frobenius bilinear form:
$B_\tau(x y, z) = B_\tau(x, y z)$. -/
theorem canonicalBilinear_mul_left (x y z : TypeAHeckeAlgebra R q n) :
    canonicalBilinear q cs (x * y) z = canonicalBilinear q cs x (y * z) := by
  simp only [canonicalBilinear_apply, mul_assoc]

/-- Pairing with `1` on the left recovers `canonicalTrace cs`. -/
@[grind =]
theorem canonicalBilinear_one_left (y : TypeAHeckeAlgebra R q n) :
    canonicalBilinear q cs 1 y = canonicalTrace cs y := by
  simp

/-- Pairing with `1` on the right recovers `canonicalTrace cs`. -/
@[grind =]
theorem canonicalBilinear_one_right (x : TypeAHeckeAlgebra R q n) :
    canonicalBilinear q cs x 1 = canonicalTrace cs x := by
  simp

/-- Over any nontrivial commutative ring `R`, the canonical Frobenius bilinear form
`canonicalBilinear q cs` is nonzero (`canonicalBilinear q cs 1 1 = 1 ≠ 0`). -/
theorem canonicalBilinear_ne_zero [Nontrivial R] :
    canonicalBilinear (R := R) q cs ≠ 0 := by
  intro h
  have h1 : canonicalBilinear (R := R) q cs 1 1 = 0 := by rw [h]; rfl
  rw [canonicalBilinear_apply, mul_one, canonicalTrace_one] at h1
  exact one_ne_zero h1

/-- Word-reversal invariance of `canonicalBilinear` along the stage reversal isomorphism
`InfiniteTypeAHeckeAlgebra.stageReverse` transported across `stageEquiv`. -/
theorem canonicalBilinear_stageEquiv_symm_stageReverse
    (x y : TypeAHeckeAlgebra R q n) :
    canonicalBilinear q cs
        ((stageEquiv R q n).symm
          (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n x)))
        ((stageEquiv R q n).symm
          (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n y))) =
      canonicalBilinear q cs x y := by
  have hmul :
      (stageEquiv R q n).symm
          (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n x)) *
        (stageEquiv R q n).symm
          (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n y)) =
        (stageEquiv R q n).symm
          (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n (y * x))) := by
    apply toInfinite_injective R q n
    simp [map_mul]
  rw [canonicalBilinear_apply, hmul]
  have hrev :
      (stageEquiv R q n).symm
          (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n (y * x))) =
        reverse q n (y * x) := by
    apply toInfinite_injective R q n
    simp
  rw [hrev, canonicalTrace_reverse, canonicalTrace_mul_comm cs y x, ← canonicalBilinear_apply]

/-- Word-reversal invariance of `canonicalBilinear`: if `x'` and `y'` map to the infinite reversals
of `x` and `y` under `toInfinite`, then
`canonicalBilinear q cs x' y' = canonicalBilinear q cs x y`. -/
theorem canonicalBilinear_of_toInfinite_reverse
    {x y x' y' : TypeAHeckeAlgebra R q n}
    (hx : toInfinite R q n x' = InfiniteTypeAHeckeAlgebra.reverse q (toInfinite R q n x))
    (hy : toInfinite R q n y' = InfiniteTypeAHeckeAlgebra.reverse q (toInfinite R q n y)) :
    canonicalBilinear q cs x' y' = canonicalBilinear q cs x y := by
  have hx' :
      x' = (stageEquiv R q n).symm
        (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n x)) := by
    apply toInfinite_injective R q n
    simpa using hx
  have hy' :
      y' = (stageEquiv R q n).symm
        (InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n y)) := by
    apply toInfinite_injective R q n
    simpa using hy
  rw [hx', hy', canonicalBilinear_stageEquiv_symm_stageReverse]

/-- Evaluation of `canonicalBilinear` on standard basis elements `T_v` and `T_w`. -/
theorem canonicalBilinear_Tw_Tw [DecidableEq W] (v w : W) :
    canonicalBilinear q cs (Tw q cs v) (Tw q cs w) = if v * w = 1 then (1 : R) else 0 := by
  rw [canonicalBilinear_apply, canonicalTrace_Tw_mul_Tw]
  split_ifs <;> rfl

/-- Pairing `Tw q cs w⁻¹` on the left extracts the `w`-coordinate in `basisTw q cs`. -/
theorem canonicalBilinear_Tw_inv_left (w : W) (x : TypeAHeckeAlgebra R q n) :
    canonicalBilinear q cs (Tw q cs w⁻¹) x = (basisTw q cs).repr x w :=
  canonicalTrace_Tw_inv_mul cs w x

/-- Pairing `Tw q cs w⁻¹` on the right extracts the `w`-coordinate in `basisTw q cs`. -/
theorem canonicalBilinear_Tw_inv_right (x : TypeAHeckeAlgebra R q n) (w : W) :
    canonicalBilinear q cs x (Tw q cs w⁻¹) = (basisTw q cs).repr x w := by
  rw [canonicalBilinear_symm, canonicalBilinear_Tw_inv_left]

variable (q) in
/-- The **dual Iwahori--Matsumoto basis** $\{T^\vee_w\}_{w \in W}$ of `TypeAHeckeAlgebra R q n`,
given by $T^\vee_w = T_{w^{-1}}$ via reindexing `basisTw q cs` along group inversion
`Equiv.inv W`. -/
noncomputable def dualBasisTw : Module.Basis W R (TypeAHeckeAlgebra R q n) :=
  (basisTw q cs).reindex (Equiv.inv W)

/-- Structural definition of `dualBasisTw` as `(basisTw q cs).reindex (Equiv.inv W)`. -/
theorem dualBasisTw_def : dualBasisTw (R := R) q cs = (basisTw q cs).reindex (Equiv.inv W) := by
  rfl

/-- Each dual basis vector `dualBasisTw q cs w` is `Tw q cs w⁻¹`. -/
@[simp, grind =]
theorem coe_dualBasisTw_apply (w : W) :
    dualBasisTw (R := R) q cs w = Tw q cs w⁻¹ := by
  simp [dualBasisTw]

/-- The `w`-coordinate of `x` in `dualBasisTw q cs` is the Frobenius pairing
`canonicalBilinear q cs x (Tw q cs w)`. -/
theorem dualBasisTw_repr_apply (x : TypeAHeckeAlgebra R q n) (w : W) :
    (dualBasisTw q cs).repr x w = canonicalBilinear q cs x (Tw q cs w) := by
  rw [dualBasisTw, Module.Basis.repr_reindex_apply, Equiv.inv_symm, Equiv.inv_apply,
    ← canonicalBilinear_Tw_inv_right cs x w⁻¹, inv_inv]

/-- Exact biorthogonality $B_\tau(T^\vee_v, T_w) = \delta_{v, w}$ between `dualBasisTw` and
`basisTw`. -/
@[grind =]
theorem canonicalBilinear_dualBasisTw_basisTw [DecidableEq W] (v w : W) :
    canonicalBilinear (R := R) q cs (dualBasisTw q cs v) (basisTw q cs w) =
      if v = w then (1 : R) else 0 := by
  rw [canonicalBilinear_apply, coe_dualBasisTw_apply, coe_basisTw, canonicalTrace_Tw_mul_Tw]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (inv_injective (eq_inv_of_mul_eq_one_left h1))
  · subst h2; exact absurd (inv_mul_cancel v) h1
  · rfl

/-- Exact biorthogonality $B_\tau(T_v, T^\vee_w) = \delta_{v, w}$ between `basisTw` and
`dualBasisTw`. -/
@[grind =]
theorem canonicalBilinear_basisTw_dualBasisTw [DecidableEq W] (v w : W) :
    canonicalBilinear (R := R) q cs (basisTw q cs v) (dualBasisTw q cs w) =
      if v = w then (1 : R) else 0 := by
  rw [canonicalBilinear_apply, coe_basisTw, coe_dualBasisTw_apply, canonicalTrace_Tw_mul_Tw]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (by simpa using eq_inv_of_mul_eq_one_left h1)
  · subst h2; exact absurd (mul_inv_cancel v) h1
  · rfl

/-- Finitely supported reconstruction formula $x = \sum_{w \in W} B_\tau(T_{w^{-1}}, x)\, T_w$
valid for an arbitrary (possibly infinite) Coxeter group `W`. -/
theorem finsuppSum_canonicalBilinear_Tw_inv_smul_Tw (x : TypeAHeckeAlgebra R q n) :
    ((basisTw q cs).repr x).sum
        (fun w _ ↦ canonicalBilinear q cs (Tw q cs w⁻¹) x • Tw q cs w) = x := by
  have h := (basisTw q cs).linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at h
  refine Eq.trans (Finsupp.sum_congr fun w _ ↦ ?_) h
  rw [canonicalBilinear_Tw_inv_left, coe_basisTw]

/-- Finitely supported dual-basis reconstruction formula
$x = \sum_{w \in W} B_\tau(x, T_w)\, T_{w^{-1}}$ valid for an arbitrary Coxeter group `W`. -/
theorem finsuppSum_canonicalBilinear_Tw_smul_Tw_inv (x : TypeAHeckeAlgebra R q n) :
    ((dualBasisTw q cs).repr x).sum
        (fun w _ ↦ canonicalBilinear q cs x (Tw q cs w) • Tw q cs w⁻¹) = x := by
  have h := (dualBasisTw q cs).linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at h
  refine Eq.trans (Finsupp.sum_congr fun w _ ↦ ?_) h
  rw [dualBasisTw_repr_apply, coe_dualBasisTw_apply]

/-- Finite-group reconstruction formula $x = \sum_{w \in W} B_\tau(T_{w^{-1}}, x)\, T_w$. -/
theorem sum_canonicalBilinear_Tw_inv_smul_Tw [Fintype W] (x : TypeAHeckeAlgebra R q n) :
    ∑ w : W, canonicalBilinear q cs (Tw q cs w⁻¹) x • Tw q cs w = x := by
  simpa only [canonicalBilinear_Tw_inv_left, coe_basisTw] using (basisTw q cs).sum_repr x

/-- Finite-group dual-basis reconstruction formula
$x = \sum_{w \in W} B_\tau(x, T_w)\, T_{w^{-1}}$. -/
theorem sum_canonicalBilinear_Tw_smul_Tw_inv [Fintype W] (x : TypeAHeckeAlgebra R q n) :
    ∑ w : W, canonicalBilinear q cs x (Tw q cs w) • Tw q cs w⁻¹ = x := by
  simpa only [dualBasisTw_repr_apply, coe_dualBasisTw_apply] using (dualBasisTw q cs).sum_repr x

/-- The right multiplication pairing of `canonicalTrace cs` has zero radical over every
commutative ring `R`. -/
@[simp]
theorem forall_canonicalTrace_mul_eq_zero_iff_right {y : TypeAHeckeAlgebra R q n} :
    (∀ x, canonicalTrace cs (x * y) = 0) ↔ y = 0 := by
  simpa only [canonicalTrace_mul_comm cs _ y] using
    forall_canonicalTrace_mul_eq_zero_iff cs y

/-- The left radical of `canonicalBilinear q cs` vanishes identically over every commutative ring
`R`: $(\forall y,\, B_\tau(x, y) = 0) \iff x = 0$. -/
theorem forall_canonicalBilinear_eq_zero_iff_left {x : TypeAHeckeAlgebra R q n} :
    (∀ y, canonicalBilinear q cs x y = 0) ↔ x = 0 :=
  forall_canonicalTrace_mul_eq_zero_iff cs x

/-- The right radical of `canonicalBilinear q cs` vanishes identically over every commutative ring
`R`: $(\forall x,\, B_\tau(x, y) = 0) \iff y = 0$. -/
theorem forall_canonicalBilinear_eq_zero_iff_right {y : TypeAHeckeAlgebra R q n} :
    (∀ x, canonicalBilinear q cs x y = 0) ↔ y = 0 :=
  forall_canonicalTrace_mul_eq_zero_iff_right cs

/-- The left-evaluation map `x ↦ canonicalBilinear q cs x` into the dual module is injective over
every commutative ring `R`. -/
theorem canonicalBilinear_injective :
    Function.Injective (canonicalBilinear (R := R) q cs) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  exact (forall_canonicalBilinear_eq_zero_iff_left cs).mp fun y ↦
    LinearMap.congr_fun hx y

/-- The right-evaluation map `(canonicalBilinear q cs).flip` into the dual module is injective over
every commutative ring `R`. -/
theorem flip_canonicalBilinear_injective :
    Function.Injective (canonicalBilinear (R := R) q cs).flip := by
  rw [flip_canonicalBilinear]
  exact canonicalBilinear_injective cs

/-- `canonicalBilinear q cs` is nondegenerate (`LinearMap.Nondegenerate`) over every commutative
ring `R`. -/
theorem nondegenerate_canonicalBilinear :
    (canonicalBilinear (R := R) q cs).Nondegenerate :=
  ⟨fun _ hx ↦ (forall_canonicalBilinear_eq_zero_iff_left cs).mp hx,
   fun _ hy ↦ (forall_canonicalBilinear_eq_zero_iff_right cs).mp hy⟩

/-- The canonical symmetrizing trace `canonicalTrace cs` is a Frobenius functional over every
commutative ring `R`. -/
theorem isFrobeniusFunctional_canonicalTrace :
    (canonicalTrace (R := R) (q := q) cs).IsFrobeniusFunctional :=
  LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun _ hx ↦ (forall_canonicalBilinear_eq_zero_iff_left cs).mp hx,
     fun _ hy ↦ (forall_canonicalBilinear_eq_zero_iff_right cs).mp hy⟩

/-- The canonical symmetrizing trace `canonicalTrace cs` is a symmetric Frobenius functional over
every commutative ring `R`. -/
theorem isSymmetricFrobeniusFunctional_canonicalTrace :
    (canonicalTrace (R := R) (q := q) cs).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := isFrobeniusFunctional_canonicalTrace cs
  apply_mul_comm := canonicalTrace_mul_comm cs

end FrobeniusFormAndDualBasis

/-! ### Self-duality module isomorphism when `W` is finite -/

section SelfDuality

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) [Fintype W]

variable (q) in
/-- Explicit inverse $\Phi_\tau^{-1} \colon \mathrm{Hom}_R(\mathcal{H}_n(R, q), R) \to
\mathcal{H}_n(R, q)$ to `canonicalBilinear q cs` when `W` is finite, sending a linear functional
`φ` to `∑ w : W, φ (Tw q cs w) • Tw q cs w⁻¹`. -/
noncomputable def canonicalDualInv :
    Module.Dual R (TypeAHeckeAlgebra R q n) →ₗ[R] TypeAHeckeAlgebra R q n where
  toFun φ := ∑ w : W, φ (Tw q cs w) • Tw q cs w⁻¹
  map_add' φ ψ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r φ := by
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation of `canonicalDualInv q cs` on `φ`. -/
@[simp, grind =]
theorem canonicalDualInv_apply (φ : Module.Dual R (TypeAHeckeAlgebra R q n)) :
    canonicalDualInv q cs φ = ∑ w : W, φ (Tw q cs w) • Tw q cs w⁻¹ := by
  rfl

/-- Alternative inversion-reindexed formula
$\Phi_\tau^{-1}(\varphi) = \sum_{w \in W} \varphi(T_{w^{-1}})\, T_w$. -/
theorem canonicalDualInv_eq_sum_inv (φ : Module.Dual R (TypeAHeckeAlgebra R q n)) :
    canonicalDualInv q cs φ = ∑ w : W, φ (Tw q cs w⁻¹) • Tw q cs w := by
  rw [canonicalDualInv_apply,
    ← Equiv.sum_comp (Equiv.inv W) (fun w : W ↦ φ (Tw q cs w) • Tw q cs w⁻¹)]
  simp

variable (q) in
/-- The **symmetric Frobenius self-duality isomorphism**
$\Phi_\tau \colon \mathcal{H}_n(R, q) \xrightarrow{\sim} \mathrm{Hom}_R(\mathcal{H}_n(R, q), R)$
over an arbitrary commutative ring `R` when `W` is finite, sending `x` to
`y ↦ canonicalTrace cs (x * y)` with explicit inverse `canonicalDualInv q cs`. -/
noncomputable def canonicalToDualEquiv :
    TypeAHeckeAlgebra R q n ≃ₗ[R] Module.Dual R (TypeAHeckeAlgebra R q n) :=
  LinearEquiv.ofLinearMap (canonicalBilinear q cs) (canonicalDualInv q cs)
    (LinearMap.ext fun φ ↦ (basisTw q cs).ext fun v ↦ by
      classical
      rw [LinearMap.comp_apply, LinearMap.id_apply, canonicalBilinear_apply,
        canonicalDualInv_apply, Finset.sum_mul, map_sum, coe_basisTw]
      simp only [smul_mul_assoc, map_smul, canonicalTrace_Tw_mul_Tw, smul_eq_mul]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hw
        have hne : w⁻¹ * v ≠ 1 := fun h ↦ hw (inv_injective (eq_inv_of_mul_eq_one_left h))
        simp [hne]
      · simp)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, canonicalDualInv_apply]
      exact sum_canonicalBilinear_Tw_smul_Tw_inv cs x)

/-- Structural definition of `canonicalToDualEquiv` on elements. -/
theorem canonicalToDualEquiv_def (x : TypeAHeckeAlgebra R q n) :
    canonicalToDualEquiv q cs x = canonicalBilinear q cs x := by
  rfl

/-- Evaluation of `canonicalToDualEquiv q cs x` at `y` is `canonicalTrace cs (x * y)`. -/
@[simp, grind =]
theorem canonicalToDualEquiv_apply (x y : TypeAHeckeAlgebra R q n) :
    canonicalToDualEquiv q cs x y = canonicalTrace cs (x * y) := by
  rfl

/-- The inverse of `canonicalToDualEquiv q cs` expands a functional `φ` in the dual basis
`∑ w : W, φ (Tw q cs w) • Tw q cs w⁻¹`. -/
@[simp, grind =]
theorem canonicalToDualEquiv_symm_apply
    (φ : Module.Dual R (TypeAHeckeAlgebra R q n)) :
    (canonicalToDualEquiv q cs).symm φ = ∑ w : W, φ (Tw q cs w) • Tw q cs w⁻¹ := by
  rfl

/-- `canonicalToDualEquiv q cs` sends `1` to `canonicalTrace cs`. -/
@[simp, grind =]
theorem canonicalToDualEquiv_one :
    canonicalToDualEquiv (R := R) q cs 1 = canonicalTrace cs := by
  ext y
  simp

/-- Right-multiplication intertwining identity for `canonicalToDualEquiv`:
$\Phi_\tau(x a)(y) = \Phi_\tau(x)(a y)$. -/
theorem canonicalToDualEquiv_mul_right (x a y : TypeAHeckeAlgebra R q n) :
    canonicalToDualEquiv q cs (x * a) y = canonicalToDualEquiv q cs x (a * y) := by
  simp only [canonicalToDualEquiv_apply, mul_assoc]

/-- Left-multiplication intertwining identity for `canonicalToDualEquiv`:
$\Phi_\tau(a x)(y) = \Phi_\tau(x)(y a)$. -/
theorem canonicalToDualEquiv_mul_left (a x y : TypeAHeckeAlgebra R q n) :
    canonicalToDualEquiv q cs (a * x) y = canonicalToDualEquiv q cs x (y * a) := by
  rw [canonicalToDualEquiv_apply, canonicalToDualEquiv_apply, mul_assoc,
    canonicalTrace_mul_comm cs a (x * y), mul_assoc]

/-- `canonicalToDualEquiv q cs` carries each dual Iwahori--Matsumoto basis vector
`dualBasisTw q cs w`
to the algebraic dual basis functional `(basisTw q cs).dualBasis w`. -/
theorem canonicalToDualEquiv_dualBasisTw [DecidableEq W] (w : W) :
    canonicalToDualEquiv (R := R) q cs (dualBasisTw q cs w) = (basisTw q cs).dualBasis w := by
  apply (basisTw q cs).ext
  intro v
  rw [canonicalToDualEquiv_def, canonicalBilinear_dualBasisTw_basisTw,
    Module.Basis.dualBasis_apply_self]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

end SelfDuality

/-! ### Frobenius Casimir tensor and central Casimir element -/

section Casimir

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) [Fintype W]

variable (q) in
/-- The **Frobenius Casimir tensor**
$\Gamma_W = \sum_{w \in W} T_w \otimes T_{w^{-1}} \in \mathcal{H}_n(R, q) \otimes_R
\mathcal{H}_n(R, q)$ associated to a finite Coxeter system `cs` of type $A_{n-1}$. -/
noncomputable def casimirTensor :
    TypeAHeckeAlgebra R q n ⊗[R] TypeAHeckeAlgebra R q n :=
  ∑ w : W, Tw q cs w ⊗ₜ[R] Tw q cs w⁻¹

/-- Structural definition of `casimirTensor`. -/
theorem casimirTensor_def :
    casimirTensor (R := R) q cs = ∑ w : W, Tw q cs w ⊗ₜ[R] Tw q cs w⁻¹ := by
  rfl

/-- `casimirTensor` expressed as the canonical pairing sum over `basisTw` and `dualBasisTw`. -/
theorem casimirTensor_eq_sum_basisTw_dualBasisTw :
    casimirTensor (R := R) q cs = ∑ w : W, basisTw q cs w ⊗ₜ[R] dualBasisTw q cs w := by
  simp [casimirTensor_def]

/-- `casimirTensor` is symmetric under `TensorProduct.comm`. -/
@[simp, grind =]
theorem comm_casimirTensor :
    TensorProduct.comm R (TypeAHeckeAlgebra R q n) (TypeAHeckeAlgebra R q n)
      (casimirTensor q cs) = casimirTensor q cs := by
  rw [casimirTensor_def, map_sum]
  simp only [TensorProduct.comm_tmul]
  rw [← Equiv.sum_comp (Equiv.inv W) (fun w : W ↦ Tw q cs w ⊗ₜ[R] Tw q cs w⁻¹)]
  simp

variable (q) in
/-- The **Frobenius Casimir element** $\Omega_W = \sum_{w \in W} T_w\, T_{w^{-1}} \in
\mathcal{H}_n(R, q)$ associated to a finite Coxeter system `cs` of type $A_{n-1}$. -/
noncomputable def casimirElement : TypeAHeckeAlgebra R q n :=
  ∑ w : W, Tw q cs w * Tw q cs w⁻¹

/-- Structural definition of `casimirElement`. -/
theorem casimirElement_def :
    casimirElement (R := R) q cs = ∑ w : W, Tw q cs w * Tw q cs w⁻¹ := by
  rfl

/-- Contracting `casimirTensor q cs` along algebra multiplication `LinearMap.mul'` yields
`casimirElement q cs`. -/
@[simp, grind =]
theorem mul'_casimirTensor :
    LinearMap.mul' R (TypeAHeckeAlgebra R q n) (casimirTensor q cs) = casimirElement q cs := by
  simp [casimirTensor_def, casimirElement_def]

/-- Left Frobenius snake identity: pairing the left factor of `casimirTensor q cs` against `x` via
`canonicalBilinear q cs x` and applying `TensorProduct.lid` recovers `x`. -/
@[simp, grind =]
theorem lid_rTensor_canonicalBilinear_casimirTensor (x : TypeAHeckeAlgebra R q n) :
    TensorProduct.lid R (TypeAHeckeAlgebra R q n)
      (LinearMap.rTensor (TypeAHeckeAlgebra R q n) (canonicalBilinear q cs x)
        (casimirTensor q cs)) = x := by
  rw [casimirTensor_def, map_sum, map_sum]
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact sum_canonicalBilinear_Tw_smul_Tw_inv cs x

/-- Right Frobenius snake identity: pairing the right factor of `casimirTensor q cs` against `x`
via `canonicalBilinear q cs x` and applying `TensorProduct.rid` recovers `x`. -/
@[simp, grind =]
theorem rid_lTensor_canonicalBilinear_casimirTensor (x : TypeAHeckeAlgebra R q n) :
    TensorProduct.rid R (TypeAHeckeAlgebra R q n)
      (LinearMap.lTensor (TypeAHeckeAlgebra R q n) (canonicalBilinear q cs x)
        (casimirTensor q cs)) = x := by
  rw [casimirTensor_def, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, canonicalBilinear_symm cs x]
  exact sum_canonicalBilinear_Tw_inv_smul_Tw cs x

/-- **Two-sided Casimir tensor intertwining identity**: for every `z : TypeAHeckeAlgebra R q n`,
$\sum_{w \in W} (z\, T_w) \otimes T_{w^{-1}} = \sum_{w \in W} T_w \otimes (T_{w^{-1}}\, z)$. -/
theorem sum_mul_Tw_tmul_Tw_inv (z : TypeAHeckeAlgebra R q n) :
    ∑ w : W, (z * Tw q cs w) ⊗ₜ[R] Tw q cs w⁻¹ =
      ∑ w : W, Tw q cs w ⊗ₜ[R] (Tw q cs w⁻¹ * z) := by
  calc
    ∑ w : W, (z * Tw q cs w) ⊗ₜ[R] Tw q cs w⁻¹
        = ∑ w : W,
            (∑ u : W, canonicalBilinear q cs (Tw q cs u⁻¹) (z * Tw q cs w) • Tw q cs u) ⊗ₜ[R]
              Tw q cs w⁻¹ := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [sum_canonicalBilinear_Tw_inv_smul_Tw cs (z * Tw q cs w)]
    _ = ∑ w : W, ∑ u : W, canonicalBilinear q cs (Tw q cs u⁻¹) (z * Tw q cs w) •
          (Tw q cs u ⊗ₜ[R] Tw q cs w⁻¹) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [TensorProduct.smul_tmul']
    _ = ∑ u : W, ∑ w : W, canonicalBilinear q cs (Tw q cs u⁻¹ * z) (Tw q cs w) •
          (Tw q cs u ⊗ₜ[R] Tw q cs w⁻¹) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [canonicalBilinear_mul_left]
    _ = ∑ u : W, Tw q cs u ⊗ₜ[R]
          (∑ w : W, canonicalBilinear q cs (Tw q cs u⁻¹ * z) (Tw q cs w) • Tw q cs w⁻¹) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [TensorProduct.tmul_smul]
    _ = ∑ u : W, Tw q cs u ⊗ₜ[R] (Tw q cs u⁻¹ * z) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [sum_canonicalBilinear_Tw_smul_Tw_inv cs (Tw q cs u⁻¹ * z)]

/-- Bundled tensor-operator form of the Casimir intertwining identity:
`(mulLeft z ⊗ id) Γ_W = (id ⊗ mulRight z) Γ_W`. -/
theorem rTensor_mulLeft_casimirTensor_eq_lTensor_mulRight (z : TypeAHeckeAlgebra R q n) :
    LinearMap.rTensor (TypeAHeckeAlgebra R q n) (LinearMap.mulLeft R z) (casimirTensor q cs) =
      LinearMap.lTensor (TypeAHeckeAlgebra R q n) (LinearMap.mulRight R z)
        (casimirTensor q cs) := by
  simpa only [casimirTensor_def, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using sum_mul_Tw_tmul_Tw_inv cs z

/-- Every element `z : TypeAHeckeAlgebra R q n` commutes with `casimirElement q cs`, over an
arbitrary commutative ring `R`. -/
theorem commute_casimirElement (z : TypeAHeckeAlgebra R q n) :
    Commute z (casimirElement q cs) := by
  rw [commute_iff_eq, casimirElement_def, Finset.mul_sum, Finset.sum_mul]
  have h := congrArg (LinearMap.mul' R (TypeAHeckeAlgebra R q n)) (sum_mul_Tw_tmul_Tw_inv cs z)
  simp only [map_sum, LinearMap.mul'_apply] at h
  calc
    ∑ w : W, z * (Tw q cs w * Tw q cs w⁻¹)
        = ∑ w : W, (z * Tw q cs w) * Tw q cs w⁻¹ := by
          refine Finset.sum_congr rfl fun w _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ w : W, Tw q cs w * (Tw q cs w⁻¹ * z) := h
    _ = ∑ w : W, Tw q cs w * Tw q cs w⁻¹ * z := by
          refine Finset.sum_congr rfl fun w _ ↦ (mul_assoc _ _ _).symm

/-- `casimirElement q cs` belongs to the center `Subalgebra.center R (TypeAHeckeAlgebra R q n)`
over every commutative ring `R`. -/
theorem casimirElement_mem_center :
    casimirElement q cs ∈ Subalgebra.center R (TypeAHeckeAlgebra R q n) :=
  Subalgebra.mem_center_iff.mpr fun z ↦ commute_casimirElement cs z

/-- The canonical trace of `casimirElement q cs` equals `(Fintype.card W : R)`. -/
@[simp, grind =]
theorem canonicalTrace_casimirElement :
    canonicalTrace cs (casimirElement (R := R) q cs) = (Fintype.card W : R) := by
  classical
  simp [casimirElement_def]

/-- The identity PBW coordinate `(basisTw q cs).repr (casimirElement q cs) 1` equals
`(Fintype.card W : R)`. -/
@[simp, grind =]
theorem basisTw_repr_casimirElement_one :
    (basisTw q cs).repr (casimirElement (R := R) q cs) 1 = (Fintype.card W : R) := by
  rw [← canonicalTrace_apply, canonicalTrace_casimirElement]

/-- Word reversal in the infinite Hecke algebra fixes the embedded Casimir element
`toInfinite R q n (casimirElement q cs)`. -/
@[simp, grind =]
theorem reverse_toInfinite_casimirElement :
    InfiniteTypeAHeckeAlgebra.reverse q (toInfinite R q n (casimirElement q cs)) =
      toInfinite R q n (casimirElement q cs) := by
  rw [← toInfinite_reverse]
  congr 1
  rw [casimirElement_def, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [reverse_mul, reverse_Tw, reverse_Tw, inv_inv]

/-- Stage reversal fixes the image of `casimirElement q cs` in `stage R q n`. -/
@[simp, grind =]
theorem stageReverse_stageEquiv_casimirElement :
    InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n (casimirElement q cs)) =
      stageEquiv R q n (casimirElement q cs) := by
  ext
  simpa only [InfiniteTypeAHeckeAlgebra.coe_stageReverse, coe_stageEquiv_apply] using
    reverse_toInfinite_casimirElement (R := R) (q := q) cs

/-- At any group-algebra parameter `q = q⁻¹` (including `q = 1` and `q = -1` over every commutative
ring `R`), the Casimir element specializes to `(Fintype.card W : R) • 1`. -/
theorem casimirElement_of_eq_inv (hq : q = q⁻¹) :
    casimirElement (R := R) q cs = (Fintype.card W : R) • 1 := by
  apply (groupAlgebraEquiv cs hq).injective
  simp [casimirElement_def, MonoidAlgebra.one_def]

/-- Under the index character `T_i ↦ q`, `casimirElement q cs` acts by the Poincaré polynomial of
`cs` evaluated at `q²`: $\chi_+(\Omega_W) = \sum_{w \in W} q^{2\ell(w)}$. -/
@[simp, grind =]
theorem indexCharacter_toInfinite_casimirElement :
    InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q n (casimirElement q cs)) =
      ∑ w : W, (q : R) ^ (2 * cs.length w) := by
  rw [indexCharacter_toInfinite_eq, casimirElement_def, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_mul, indexCharacter_Tw, indexCharacter_Tw, cs.length_inv, ← pow_add, ← two_mul]

/-- Under the sign character `T_i ↦ -q⁻¹`, `casimirElement q cs` acts by the Poincaré polynomial of
`cs` evaluated at `q⁻²`: $\chi_-(\Omega_W) = \sum_{w \in W} (q^{-1})^{2\ell(w)}$. -/
@[simp, grind =]
theorem signCharacter_toInfinite_casimirElement :
    InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q n (casimirElement q cs)) =
      ∑ w : W, (↑q⁻¹ : R) ^ (2 * cs.length w) := by
  rw [signCharacter_toInfinite_eq, casimirElement_def, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_mul, signCharacter_Tw, signCharacter_Tw, cs.length_inv, ← pow_add, ← two_mul,
    pow_mul, neg_sq, ← pow_mul]

end Casimir

/-! ### Symmetric-group quantum-factorial specializations and two-strand witnesses -/

section PermSpecializations

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- On the symmetric group `permCoxeterSystem n`, the index-character eigenvalue of
`casimirElement` factors as the quantum factorial $\prod_{d=1}^n \sum_{j=0}^{d-1} q^{2 j}$. -/
theorem indexCharacter_toInfinite_casimirElement_perm (n : ℕ) :
    InfiniteTypeAHeckeAlgebra.indexCharacter R q
        (toInfinite R q n (casimirElement q (permCoxeterSystem n))) =
      ∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, (q : R) ^ (2 * j) := by
  rw [indexCharacter_toInfinite_casimirElement]
  simpa only [pow_mul] using sum_pow_permCoxeterSystem_length ((q : R) ^ 2) n

/-- On the symmetric group `permCoxeterSystem n`, the sign-character eigenvalue of
`casimirElement` factors as the inverse quantum factorial
$\prod_{d=1}^n \sum_{j=0}^{d-1} (q^{-1})^{2 j}$. -/
theorem signCharacter_toInfinite_casimirElement_perm (n : ℕ) :
    InfiniteTypeAHeckeAlgebra.signCharacter R q
        (toInfinite R q n (casimirElement q (permCoxeterSystem n))) =
      ∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, (↑q⁻¹ : R) ^ (2 * j) := by
  rw [signCharacter_toInfinite_casimirElement]
  simpa only [pow_mul] using sum_pow_permCoxeterSystem_length ((↑q⁻¹ : R) ^ 2) n

/-- Explicit expansion of the Frobenius Casimir element on `n = 2` strands:
$\Omega_{\mathfrak{S}_2} = 2 \cdot 1 + (q - q^{-1})\, T_0$. -/
theorem casimirElement_perm_two :
    casimirElement (R := R) q (permCoxeterSystem 2) =
      algebraMap R _ 2 + ((q : R) - ↑q⁻¹) • T q 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hsimple : (permCoxeterSystem 2).simple 0 = Equiv.swap 0 1 := by
    rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
    congr 1 <;> exact Fin.ext (by simp)
  rw [casimirElement_def, huniv, Finset.sum_pair hne, inv_one, Tw_one, one_mul, Equiv.swap_inv,
    ← hsimple, Tw_simple, T_mul_self, map_ofNat]
  exact (calc
    (1 : TypeAHeckeAlgebra R q 2) + (((q : R) - ↑q⁻¹) • T q 0 + 1)
        = (1 + 1) + ((q : R) - ↑q⁻¹) • T q 0 := by abel
    _ = 2 + ((q : R) - ↑q⁻¹) • T q 0 := by rw [one_add_one_eq_two])

/-- Non-vacuity witness over `ℚ` at `q = 2`: `casimirElement` on `n = 2` strands is a genuinely
non-scalar central element (`∀ r : ℚ, casimirElement ≠ algebraMap ℚ _ r`). -/
theorem casimirElement_ne_algebraMap_perm_two_rat (r : ℚ) :
    casimirElement (Units.mk0 (2 : ℚ) (by norm_num)) (permCoxeterSystem 2) ≠
      algebraMap ℚ _ r := by
  set q2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  intro h
  have hcas := (casimirElement_perm_two q2).symm.trans h
  have h1 := congrArg
    (fun z ↦ InfiniteTypeAHeckeAlgebra.indexCharacter ℚ q2 (toInfinite ℚ q2 2 z)) hcas
  have h2 := congrArg
    (fun z ↦ InfiniteTypeAHeckeAlgebra.signCharacter ℚ q2 (toInfinite ℚ q2 2 z)) hcas
  simp only [map_add, map_smul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    toInfinite_T, InfiniteTypeAHeckeAlgebra.indexCharacter_T,
    InfiniteTypeAHeckeAlgebra.signCharacter_T, smul_eq_mul, q2, Units.val_inv_eq_inv_val,
    Units.val_mk0] at h1 h2
  linarith

/-- Complementary scalar witness over `ℚ` at the group-algebra parameter `q = 1`: on `n = 2`
strands, `casimirElement 1 (permCoxeterSystem 2)` equals the scalar `algebraMap ℚ _ 2`. -/
theorem casimirElement_eq_algebraMap_perm_two_one_rat :
    casimirElement (1 : ℚˣ) (permCoxeterSystem 2) = algebraMap ℚ _ 2 := by
  rw [casimirElement_of_eq_inv (permCoxeterSystem 2) (inv_one.symm)]
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  rw [hcard, Nat.cast_ofNat, Algebra.algebraMap_eq_smul_one]

end PermSpecializations

end TypeAHeckeAlgebra

end PaperLib
