/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Balanced Product and Bivariate Bicycle CSS Codes

This module formalizes group-equivariant binary parity-check matrices, balanced product CSS
quantum error-correcting codes, abelian group-algebra CSS codes, and bivariate bicycle (BB) CSS
codes:

1. **Group-equivariant matrices (`RightEquivMatrix`, `LeftEquivMatrix`)**: right `G`-equivariance
   via `MulAction Gᵐᵒᵖ` and left `G`-equivariance via `MulAction G`, together with inversion and
   transposition properties.
2. **Balanced product quotients and orbit-sum matrices (`BalancedProd`, `balancedOrbitMatrix`)**:
   the diagonal quotient `(X × Y) / ~` identifying `(x, y)` with `(MulOpposite.op g • x, g⁻¹ • y)`,
   free balanced actions (`IsFreeBalancedAction`), orbit-sum descent of `G`-equivariant kernels,
   transposition compatibility, and multiplicative functoriality under free actions.
3. **Balanced product CSS codes (`balancedProductCode`)**: quotient parity-check matrices
   `balancedHX` and `balancedHZ` on qubits `BalancedProd G A A' ⊕ BalancedProd G B B'`, proof of
   `balancedProductCode_commutes`, and incidence preservation along the quotient projection from
   `hgpCode H H'` when the orbit projection is locally injective on check supports.
4. **Abelian group-algebra and bivariate bicycle CSS codes (`groupCirculant`,
   `abelianGroupCode`, `bivariateBicycleCode`)**: group convolution/circulant matrices over
   additive groups, commutativity over commutative additive groups, `abelianGroupCode_commutes`,
   specialization to `ZMod l × ZMod m`, and the concrete `[[18, 4, -]]` bivariate bicycle witness
   over `ZMod 3 × ZMod 3` (`bb18Code`).

## Main declarations

* `QuantumCoding.CSSCode.RightEquivMatrix`, `QuantumCoding.CSSCode.LeftEquivMatrix`.
* `QuantumCoding.CSSCode.balancedAct`, `QuantumCoding.CSSCode.balancedRel`,
  `QuantumCoding.CSSCode.balancedSetoid`, `QuantumCoding.CSSCode.BalancedProd`,
  `QuantumCoding.CSSCode.IsFreeBalancedAction`, `QuantumCoding.CSSCode.BalancedEquivKernel`,
  `QuantumCoding.CSSCode.balancedOrbitMatrix`,
  `QuantumCoding.CSSCode.balancedOrbitMatrix_transpose`,
  `QuantumCoding.CSSCode.balancedOrbitMatrix_mul`.
* `QuantumCoding.CSSCode.balancedHX`, `QuantumCoding.CSSCode.balancedHZ`,
  `QuantumCoding.CSSCode.balancedProductCode`,
  `QuantumCoding.CSSCode.balancedProductCode_commutes`,
  `QuantumCoding.CSSCode.balancedProductCode_commutes_of_right`,
  `QuantumCoding.CSSCode.balancedProductCode_commutes_of_left`,
  `QuantumCoding.CSSCode.balancedQubitProj`, `QuantumCoding.CSSCode.balancedXCheckProj`,
  `QuantumCoding.CSSCode.balancedZCheckProj`, `QuantumCoding.CSSCode.balancedHZ_proj_eq_sum`,
  `QuantumCoding.CSSCode.balancedHZ_proj_eq_of_injOn_support`,
  `QuantumCoding.CSSCode.balancedHX_proj_eq_sum`,
  `QuantumCoding.CSSCode.balancedHX_proj_eq_of_injOn_support`.
* `QuantumCoding.CSSCode.groupCirculant`, `QuantumCoding.CSSCode.groupCirculant_transpose`,
  `QuantumCoding.CSSCode.groupCirculant_mul`, `QuantumCoding.CSSCode.groupCirculant_comm`,
  `QuantumCoding.CSSCode.abelianGroupCode`, `QuantumCoding.CSSCode.abelianGroupCode_commutes`,
  `QuantumCoding.CSSCode.bivariateBicycleCode`,
  `QuantumCoding.CSSCode.bivariateBicycleCode_commutes`,
  `QuantumCoding.CSSCode.bbMonomial`, `QuantumCoding.CSSCode.bb18PolyA`,
  `QuantumCoding.CSSCode.bb18PolyB`, `QuantumCoding.CSSCode.bb18Code`,
  `QuantumCoding.CSSCode.bb18Code_commutes`, `QuantumCoding.CSSCode.bb18Code_logicalDim`.
-/

@[expose] public section

open Finset Matrix

namespace QuantumCoding.CSSCode

/-! ### 1. Group-Equivariant Matrices -/

section EquivariantMatrices

variable {B A B' A' R : Type*}

/-- A matrix `H : Matrix B A R` is right-equivariant under `G` (via `MulAction Gᵐᵒᵖ`) when
`H (MulOpposite.op g • b) (MulOpposite.op g • a) = H b a` for all `b`, `a`, and `g`. -/
def RightEquivMatrix (G : Type*) [Group G] {B A R : Type*}
    [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A] (H : Matrix B A R) : Prop :=
  ∀ (b : B) (a : A) (g : G), H (MulOpposite.op g • b) (MulOpposite.op g • a) = H b a

/-- Definitional expansion of `QuantumCoding.CSSCode.RightEquivMatrix`. -/
theorem rightEquivMatrix_def (G : Type*) [Group G] [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    (H : Matrix B A R) :
    RightEquivMatrix G H ↔
      ∀ (b : B) (a : A) (g : G), H (MulOpposite.op g • b) (MulOpposite.op g • a) = H b a :=
  Iff.rfl

/-- Characterization of `QuantumCoding.CSSCode.RightEquivMatrix`. -/
@[simp, grind =]
theorem rightEquivMatrix_iff (G : Type*) [Group G] [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    (H : Matrix B A R) :
    RightEquivMatrix G H ↔
      ∀ (b : B) (a : A) (g : G), H (MulOpposite.op g • b) (MulOpposite.op g • a) = H b a :=
  Iff.rfl

/-- Applying right-equivariance to shift both indices by `MulOpposite.op g`. -/
theorem RightEquivMatrix.apply {G : Type*} [Group G] [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    {H : Matrix B A R} (hH : RightEquivMatrix G H) (b : B) (a : A) (g : G) :
    H (MulOpposite.op g • b) (MulOpposite.op g • a) = H b a :=
  hH b a g

/-- Applying right-equivariance to shift both indices by `MulOpposite.op g⁻¹`. -/
theorem RightEquivMatrix.apply_inv {G : Type*} [Group G] [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    {H : Matrix B A R} (hH : RightEquivMatrix G H) (b : B) (a : A) (g : G) :
    H (MulOpposite.op g⁻¹ • b) (MulOpposite.op g⁻¹ • a) = H b a :=
  hH b a g⁻¹

/-- The transpose of a right-equivariant matrix is right-equivariant. -/
theorem RightEquivMatrix.transpose {G : Type*} [Group G] [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    {H : Matrix B A R} (hH : RightEquivMatrix G H) : RightEquivMatrix G Hᵀ :=
  fun a b g ↦ hH b a g

/-- A matrix `H' : Matrix B' A' R` is left-equivariant under `G` when
`H' (g • b') (g • a') = H' b' a'` for all `b'`, `a'`, and `g`. -/
def LeftEquivMatrix (G : Type*) [Group G] {B' A' R : Type*}
    [MulAction G B'] [MulAction G A'] (H' : Matrix B' A' R) : Prop :=
  ∀ (b' : B') (a' : A') (g : G), H' (g • b') (g • a') = H' b' a'

/-- Definitional expansion of `QuantumCoding.CSSCode.LeftEquivMatrix`. -/
theorem leftEquivMatrix_def (G : Type*) [Group G] [MulAction G B'] [MulAction G A']
    (H' : Matrix B' A' R) :
    LeftEquivMatrix G H' ↔ ∀ (b' : B') (a' : A') (g : G), H' (g • b') (g • a') = H' b' a' :=
  Iff.rfl

/-- Characterization of `QuantumCoding.CSSCode.LeftEquivMatrix`. -/
@[simp, grind =]
theorem leftEquivMatrix_iff (G : Type*) [Group G] [MulAction G B'] [MulAction G A']
    (H' : Matrix B' A' R) :
    LeftEquivMatrix G H' ↔ ∀ (b' : B') (a' : A') (g : G), H' (g • b') (g • a') = H' b' a' :=
  Iff.rfl

/-- Applying left-equivariance to shift both indices by `g`. -/
theorem LeftEquivMatrix.apply {G : Type*} [Group G] [MulAction G B'] [MulAction G A']
    {H' : Matrix B' A' R} (hH' : LeftEquivMatrix G H') (b' : B') (a' : A') (g : G) :
    H' (g • b') (g • a') = H' b' a' :=
  hH' b' a' g

/-- Applying left-equivariance to shift both indices by `g⁻¹`. -/
theorem LeftEquivMatrix.apply_inv {G : Type*} [Group G] [MulAction G B'] [MulAction G A']
    {H' : Matrix B' A' R} (hH' : LeftEquivMatrix G H') (b' : B') (a' : A') (g : G) :
    H' (g⁻¹ • b') (g⁻¹ • a') = H' b' a' :=
  hH' b' a' g⁻¹

/-- The transpose of a left-equivariant matrix is left-equivariant. -/
theorem LeftEquivMatrix.transpose {G : Type*} [Group G] [MulAction G B'] [MulAction G A']
    {H' : Matrix B' A' R} (hH' : LeftEquivMatrix G H') : LeftEquivMatrix G H'ᵀ :=
  fun a' b' g ↦ hH' b' a' g

end EquivariantMatrices

/-! ### 2. Balanced Product Quotients and Orbit-Sum Matrices -/

section BalancedProductQuotients

/-- Diagonal balanced action of `g : G` on `(x, y) : X × Y`, sending `(x, y)` to
`(MulOpposite.op g • x, g⁻¹ • y)`. -/
def balancedAct (G : Type*) [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (g : G) (p : X × Y) : X × Y :=
  (MulOpposite.op g • p.1, g⁻¹ • p.2)

/-- Definitional expansion of `QuantumCoding.CSSCode.balancedAct`. -/
theorem balancedAct_def (G : Type*) [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (g : G) (p : X × Y) :
    balancedAct G g p = (MulOpposite.op g • p.1, g⁻¹ • p.2) :=
  rfl

/-- The identity element acts trivially under `balancedAct`. -/
@[simp]
theorem balancedAct_one (G : Type*) [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (p : X × Y) :
    balancedAct G 1 p = p := by
  simp [balancedAct_def]

/-- Composition law for `balancedAct`:
`balancedAct G (g₁ * g₂) p = balancedAct G g₂ (balancedAct G g₁ p)`. -/
@[simp]
theorem balancedAct_mul (G : Type*) [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (g₁ g₂ : G) (p : X × Y) :
    balancedAct G (g₁ * g₂) p = balancedAct G g₂ (balancedAct G g₁ p) := by
  ext
  · simp [balancedAct_def, MulOpposite.op_mul, mul_smul]
  · simp [balancedAct_def, _root_.mul_inv_rev, mul_smul]

/-- Canceling `g` and `g⁻¹` under `balancedAct`. -/
@[simp]
theorem balancedAct_inv_self (G : Type*) [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (g : G) (p : X × Y) :
    balancedAct G g⁻¹ (balancedAct G g p) = p := by
  rw [← balancedAct_mul G g g⁻¹ p, mul_inv_cancel, balancedAct_one]

/-- Canceling `g⁻¹` and `g` under `balancedAct`. -/
@[simp]
theorem balancedAct_self_inv (G : Type*) [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (g : G) (p : X × Y) :
    balancedAct G g (balancedAct G g⁻¹ p) = p := by
  rw [← balancedAct_mul G g⁻¹ g p, inv_mul_cancel, balancedAct_one]

/-- The balanced-product equivalence relation on `X × Y`, relating `p₁` and `p₂` when
`p₂ = (MulOpposite.op g • p₁.1, g⁻¹ • p₁.2)` for some `g : G`. -/
def balancedRel (G : Type*) [Group G] (X Y : Type*)
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (p₁ p₂ : X × Y) : Prop :=
  ∃ g : G, p₂ = balancedAct G g p₁

/-- Definitional expansion of `QuantumCoding.CSSCode.balancedRel`. -/
theorem balancedRel_def (G : Type*) [Group G] (X Y : Type*)
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (p₁ p₂ : X × Y) :
    balancedRel G X Y p₁ p₂ ↔ ∃ g : G, p₂ = balancedAct G g p₁ :=
  Iff.rfl

/-- The setoid on `X × Y` induced by the balanced-product relation `balancedRel G X Y`. -/
def balancedSetoid (G : Type*) [Group G] (X Y : Type*)
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] : Setoid (X × Y) where
  r := balancedRel G X Y
  iseqv :=
    { refl := fun p ↦ ⟨1, (balancedAct_one G p).symm⟩
      symm := by
        rintro p₁ p₂ ⟨g, rfl⟩
        exact ⟨g⁻¹, (balancedAct_inv_self G g p₁).symm⟩
      trans := by
        rintro p₁ p₂ p₃ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₁ * g₂, (balancedAct_mul G g₁ g₂ p₁).symm⟩ }

/-- The balanced product `X ×_G Y` as the quotient of `X × Y` by `balancedSetoid G X Y`. -/
abbrev BalancedProd (G : Type*) [Group G] (X Y : Type*)
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] : Type _ :=
  Quotient (balancedSetoid G X Y)

/-- Canonical quotient constructor into `BalancedProd G X Y`. -/
def BalancedProd.mk {G : Type*} [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (x : X) (y : Y) : BalancedProd G X Y :=
  Quotient.mk (balancedSetoid G X Y) (x, y)

/-- Two representatives in the same `balancedAct` orbit define the same `BalancedProd` class. -/
theorem BalancedProd.sound {G : Type*} [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (g : G) (p : X × Y) :
    (Quotient.mk (balancedSetoid G X Y) (balancedAct G g p) : BalancedProd G X Y) =
      Quotient.mk (balancedSetoid G X Y) p :=
  Quotient.sound ⟨g⁻¹, (balancedAct_inv_self G g p).symm⟩

/-- Equality of classes in `BalancedProd G X Y` is existence of a connecting group element. -/
theorem BalancedProd.eq_iff {G : Type*} [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (p₁ p₂ : X × Y) :
    (Quotient.mk (balancedSetoid G X Y) p₁ : BalancedProd G X Y) =
      Quotient.mk (balancedSetoid G X Y) p₂ ↔ ∃ g : G, p₂ = balancedAct G g p₁ :=
  Quotient.eq''

/-- The balanced action of `G` on `X × Y` is free when only `1 : G` fixes any pair `p : X × Y`. -/
def IsFreeBalancedAction (G : Type*) [Group G] (X Y : Type*)
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] : Prop :=
  ∀ (g : G) (p : X × Y), balancedAct G g p = p → g = 1

/-- A free right `G`-action on `X` yields a free balanced action on `X × Y`. -/
theorem isFreeBalancedAction_of_right (G : Type*) [Group G] (X Y : Type*)
    [MulAction Gᵐᵒᵖ X] [MulAction G Y]
    (hfree : ∀ (g : G) (x : X), MulOpposite.op g • x = x → g = 1) :
    IsFreeBalancedAction G X Y := by
  intro g p hp
  exact hfree g p.1 (congrArg Prod.fst hp)

/-- A free left `G`-action on `Y` yields a free balanced action on `X × Y`. -/
theorem isFreeBalancedAction_of_left (G : Type*) [Group G] (X Y : Type*)
    [MulAction Gᵐᵒᵖ X] [MulAction G Y]
    (hfree : ∀ (g : G) (y : Y), g • y = y → g = 1) :
    IsFreeBalancedAction G X Y := by
  intro g p hp
  have hinv : g⁻¹ • p.2 = p.2 := congrArg Prod.snd hp
  have hg : g • p.2 = p.2 := by
    calc
      g • p.2 = g • (g⁻¹ • p.2) := by rw [hinv]
      _ = p.2 := smul_inv_smul g p.2
  exact hfree g p.2 hg

/-- Under `IsFreeBalancedAction G X Y`, the orbit map `g ↦ balancedAct G g p` is injective. -/
theorem IsFreeBalancedAction.balancedAct_injective {G : Type*} [Group G] {X Y : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] (hfree : IsFreeBalancedAction G X Y) (p : X × Y) :
    Function.Injective (fun g : G ↦ balancedAct G g p) := by
  intro g₁ g₂ h
  dsimp only at h
  have hfix : balancedAct G (g₂ * g₁⁻¹) p = p := by
    rw [balancedAct_mul, ← h, balancedAct_inv_self]
  have h1 : g₂ * g₁⁻¹ = 1 := hfree (g₂ * g₁⁻¹) p hfix
  exact (mul_inv_eq_one.mp h1).symm

/-- Summing a function over `X × Y` decomposes as the sum over `BalancedProd G X Y` orbits of
sums along each `G`-orbit when `G` acts freely. -/
theorem sum_balancedProd_orbit {G : Type*} [Group G] [Fintype G] {X Y M : Type*}
    [MulAction Gᵐᵒᵖ X] [MulAction G Y] [Fintype X] [Fintype Y]
    [Fintype (BalancedProd G X Y)] [AddCommMonoid M]
    (hfree : IsFreeBalancedAction G X Y) (f : X × Y → M) :
    (∑ q : BalancedProd G X Y,
      Quotient.liftOn q (fun p ↦ ∑ g : G, f (balancedAct G g p))
        (by
          rintro p₁ p₂ ⟨h, rfl⟩
          refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
          have hmul : Equiv.mulLeft h⁻¹ g = h⁻¹ * g := rfl
          rw [hmul, balancedAct_mul, balancedAct_inv_self])) =
      ∑ p : X × Y, f p := by
  classical
  let proj : X × Y → BalancedProd G X Y := Quotient.mk (balancedSetoid G X Y)
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  refine Quotient.inductionOn q fun p₀ ↦ ?_
  change (∑ g : G, f (balancedAct G g p₀)) =
    ∑ p ∈ Finset.univ.filter (fun p ↦ proj p = proj p₀), f p
  have hfilter : Finset.univ.filter (fun p ↦ proj p = proj p₀) =
      Finset.univ.image (fun g : G ↦ balancedAct G g p₀) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [eq_comm, BalancedProd.eq_iff p₀ p]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩
  rw [hfilter, Finset.sum_image]
  intro g₁ _ g₂ _ h
  exact hfree.balancedAct_injective p₀ h

/-- A matrix `K : Matrix (X₁ × Y₁) (X₂ × Y₂) R` is balanced-equivariant under `G` when it is
invariant under simultaneous `balancedAct G h` on rows and columns. -/
def BalancedEquivKernel (G : Type*) [Group G] {X₁ Y₁ X₂ Y₂ R : Type*}
    [MulAction Gᵐᵒᵖ X₁] [MulAction G Y₁] [MulAction Gᵐᵒᵖ X₂] [MulAction G Y₂]
    (K : Matrix (X₁ × Y₁) (X₂ × Y₂) R) : Prop :=
  ∀ (p₁ : X₁ × Y₁) (p₂ : X₂ × Y₂) (h : G),
    K (balancedAct G h p₁) (balancedAct G h p₂) = K p₁ p₂

/-- The transpose of a balanced-equivariant kernel is balanced-equivariant. -/
theorem BalancedEquivKernel.transpose {G : Type*} [Group G] {X₁ Y₁ X₂ Y₂ R : Type*}
    [MulAction Gᵐᵒᵖ X₁] [MulAction G Y₁] [MulAction Gᵐᵒᵖ X₂] [MulAction G Y₂]
    {K : Matrix (X₁ × Y₁) (X₂ × Y₂) R} (hK : BalancedEquivKernel G K) :
    BalancedEquivKernel G Kᵀ :=
  fun p₂ p₁ h ↦ hK p₁ p₂ h

/-- The matrix product of two balanced-equivariant kernels is balanced-equivariant. -/
theorem BalancedEquivKernel.mul {G : Type*} [Group G] {X₁ Y₁ X₂ Y₂ X₃ Y₃ R : Type*}
    [MulAction Gᵐᵒᵖ X₁] [MulAction G Y₁] [MulAction Gᵐᵒᵖ X₂] [MulAction G Y₂]
    [MulAction Gᵐᵒᵖ X₃] [MulAction G Y₃] [Fintype X₂] [Fintype Y₂]
    [NonUnitalNonAssocSemiring R]
    {K₁ : Matrix (X₁ × Y₁) (X₂ × Y₂) R} {K₂ : Matrix (X₂ × Y₂) (X₃ × Y₃) R}
    (hK₁ : BalancedEquivKernel G K₁) (hK₂ : BalancedEquivKernel G K₂) :
    BalancedEquivKernel G (K₁ * K₂) := by
  intro p₁ p₃ h
  simp only [Matrix.mul_apply]
  let e : (X₂ × Y₂) ≃ (X₂ × Y₂) :=
    { toFun := balancedAct G h⁻¹
      invFun := balancedAct G h
      left_inv := balancedAct_self_inv G h
      right_inv := balancedAct_inv_self G h }
  refine Fintype.sum_equiv e _ _ fun p₂ ↦ ?_
  have he : e p₂ = balancedAct G h⁻¹ p₂ := rfl
  rw [he, ← hK₁ p₁ (balancedAct G h⁻¹ p₂) h, ← hK₂ (balancedAct G h⁻¹ p₂) p₃ h,
    balancedAct_self_inv]

/-- Orbit-sum descent of a balanced-equivariant kernel `K` to a matrix between
`BalancedProd G X₁ Y₁` and `BalancedProd G X₂ Y₂`. -/
noncomputable def balancedOrbitMatrix (G : Type*) [Group G] [Fintype G] {X₁ Y₁ X₂ Y₂ R : Type*}
    [MulAction Gᵐᵒᵖ X₁] [MulAction G Y₁] [MulAction Gᵐᵒᵖ X₂] [MulAction G Y₂]
    [AddCommMonoid R] (K : Matrix (X₁ × Y₁) (X₂ × Y₂) R)
    (hK : BalancedEquivKernel G K) :
    Matrix (BalancedProd G X₁ Y₁) (BalancedProd G X₂ Y₂) R :=
  Matrix.of fun q₁ q₂ ↦
    Quotient.liftOn₂ q₁ q₂
      (fun p₁ p₂ ↦ ∑ g : G, K p₁ (balancedAct G g p₂))
      (by
        rintro p₁ p₂ p₁' p₂' ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
        symm
        calc
          (∑ g : G, K (balancedAct G h₁ p₁) (balancedAct G g (balancedAct G h₂ p₂)))
            = ∑ g : G, K p₁ (balancedAct G h₁⁻¹ (balancedAct G g (balancedAct G h₂ p₂))) := by
                refine Finset.sum_congr rfl fun g _ ↦ ?_
                have h :=
                  (hK (balancedAct G h₁ p₁) (balancedAct G g (balancedAct G h₂ p₂)) h₁⁻¹).symm
                rwa [balancedAct_inv_self] at h
          _ = ∑ g : G, K p₁ (balancedAct G (h₂ * g * h₁⁻¹) p₂) := by
                refine Finset.sum_congr rfl fun g _ ↦ ?_
                rw [← balancedAct_mul, ← balancedAct_mul, mul_assoc]
          _ = ∑ k : G, K p₁ (balancedAct G k p₂) := by
                let e : G ≃ G := (Equiv.mulLeft h₂).trans (Equiv.mulRight h₁⁻¹)
                exact Fintype.sum_equiv e _ _ fun g ↦ rfl)

/-- Evaluation of `balancedOrbitMatrix` on quotient representatives. -/
@[simp]
theorem balancedOrbitMatrix_mk (G : Type*) [Group G] [Fintype G] {X₁ Y₁ X₂ Y₂ R : Type*}
    [MulAction Gᵐᵒᵖ X₁] [MulAction G Y₁] [MulAction Gᵐᵒᵖ X₂] [MulAction G Y₂]
    [AddCommMonoid R] (K : Matrix (X₁ × Y₁) (X₂ × Y₂) R)
    (hK : BalancedEquivKernel G K) (p₁ : X₁ × Y₁) (p₂ : X₂ × Y₂) :
    balancedOrbitMatrix G K hK (Quotient.mk (balancedSetoid G X₁ Y₁) p₁)
      (Quotient.mk (balancedSetoid G X₂ Y₂) p₂) =
      ∑ g : G, K p₁ (balancedAct G g p₂) :=
  rfl

/-- Orbit-sum descent commutes with matrix transposition. -/
theorem balancedOrbitMatrix_transpose (G : Type*) [Group G] [Fintype G] {X₁ Y₁ X₂ Y₂ R : Type*}
    [MulAction Gᵐᵒᵖ X₁] [MulAction G Y₁] [MulAction Gᵐᵒᵖ X₂] [MulAction G Y₂]
    [AddCommMonoid R] (K : Matrix (X₁ × Y₁) (X₂ × Y₂) R)
    (hK : BalancedEquivKernel G K) :
    (balancedOrbitMatrix G K hK)ᵀ = balancedOrbitMatrix G Kᵀ hK.transpose := by
  ext q₂ q₁
  refine Quotient.inductionOn₂ q₂ q₁ fun p₂ p₁ ↦ ?_
  simp only [Matrix.transpose_apply, balancedOrbitMatrix_mk]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  have hinv : Equiv.inv G g = g⁻¹ := rfl
  rw [hinv]
  have h := (hK p₁ (balancedAct G g p₂) g⁻¹).symm
  rwa [balancedAct_inv_self] at h

/-- Orbit-sum descent commutes with matrix multiplication whenever `G` acts freely on the
intermediate product `X₂ × Y₂`. -/
theorem balancedOrbitMatrix_mul (G : Type*) [Group G] [Fintype G] {X₁ Y₁ X₂ Y₂ X₃ Y₃ R : Type*}
    [MulAction Gᵐᵒᵖ X₁] [MulAction G Y₁] [MulAction Gᵐᵒᵖ X₂] [MulAction G Y₂]
    [MulAction Gᵐᵒᵖ X₃] [MulAction G Y₃] [Fintype X₂] [Fintype Y₂]
    [Fintype (BalancedProd G X₂ Y₂)] [NonUnitalNonAssocSemiring R]
    (hfree : IsFreeBalancedAction G X₂ Y₂)
    (K₁ : Matrix (X₁ × Y₁) (X₂ × Y₂) R) (hK₁ : BalancedEquivKernel G K₁)
    (K₂ : Matrix (X₂ × Y₂) (X₃ × Y₃) R) (hK₂ : BalancedEquivKernel G K₂) :
    balancedOrbitMatrix G K₁ hK₁ * balancedOrbitMatrix G K₂ hK₂ =
      balancedOrbitMatrix G (K₁ * K₂) (hK₁.mul hK₂) := by
  ext q₁ q₃
  refine Quotient.inductionOn₂ q₁ q₃ fun p₁ p₃ ↦ ?_
  simp only [Matrix.mul_apply, balancedOrbitMatrix_mk]
  let f : X₂ × Y₂ → R := fun p₂ ↦
    K₁ p₁ p₂ * balancedOrbitMatrix G K₂ hK₂
      (Quotient.mk (balancedSetoid G X₂ Y₂) p₂)
      (Quotient.mk (balancedSetoid G X₃ Y₃) p₃)
  have hsum : (∑ q₂ : BalancedProd G X₂ Y₂,
      balancedOrbitMatrix G K₁ hK₁ (Quotient.mk (balancedSetoid G X₁ Y₁) p₁) q₂ *
        balancedOrbitMatrix G K₂ hK₂ q₂ (Quotient.mk (balancedSetoid G X₃ Y₃) p₃)) =
      ∑ q₂ : BalancedProd G X₂ Y₂,
        Quotient.liftOn q₂ (fun p₂ ↦ ∑ g : G, f (balancedAct G g p₂))
          (by
            rintro p₂ p₂' ⟨h, rfl⟩
            refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
            have hmul : Equiv.mulLeft h⁻¹ g = h⁻¹ * g := rfl
            rw [hmul, balancedAct_mul, balancedAct_inv_self]) := by
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    refine Quotient.inductionOn q₂ fun p₂ ↦ ?_
    dsimp only [f]
    rw [balancedOrbitMatrix_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [BalancedProd.sound]
  rw [hsum, sum_balancedProd_orbit hfree f]
  dsimp only [f]
  simp_rw [balancedOrbitMatrix_mk, Finset.mul_sum]
  rw [Finset.sum_comm]

end BalancedProductQuotients

/-! ### 3. Balanced Product CSS Codes and Quotient Projection -/

section BalancedProductCSS

/-- Left-hand `X`-check hypergraph-product kernel `(a, b') ↦ (a₁, a') ↦ δ_{a, a₁} H'(b', a')`. -/
def bpHXLeftKernel {B' A' R : Type*} (A : Type*) [DecidableEq A] [Zero R]
    (H' : Matrix B' A' R) : Matrix (A × B') (A × A') R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then H' p.2 q.2 else 0

/-- Right-hand `X`-check hypergraph-product kernel `(a, b') ↦ (b, b₁') ↦ δ_{b', b₁'} H(b, a)`. -/
def bpHXRightKernel {B A R : Type*} (B' : Type*) [DecidableEq B'] [Zero R]
    (H : Matrix B A R) : Matrix (A × B') (B × B') R :=
  Matrix.of fun p q ↦ if p.2 = q.2 then H q.1 p.1 else 0

/-- Left-hand `Z`-check hypergraph-product kernel `(b, a') ↦ (a, a₁') ↦ δ_{a', a₁'} H(b, a)`. -/
def bpHZLeftKernel {B A R : Type*} (A' : Type*) [DecidableEq A'] [Zero R]
    (H : Matrix B A R) : Matrix (B × A') (A × A') R :=
  Matrix.of fun p q ↦ if p.2 = q.2 then H p.1 q.1 else 0

/-- Right-hand `Z`-check hypergraph-product kernel `(b, a') ↦ (b₁, b') ↦ δ_{b, b₁} H'(b', a')`. -/
def bpHZRightKernel {B' A' R : Type*} (B : Type*) [DecidableEq B] [Zero R]
    (H' : Matrix B' A' R) : Matrix (B × A') (B × B') R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then H' q.2 p.2 else 0

/-- Balanced equivariance of `bpHXLeftKernel`. -/
theorem bpHXLeftKernel_balancedEquiv (G : Type*) [Group G] {B' A' R : Type*}
    {A : Type*} [MulAction Gᵐᵒᵖ A] [MulAction G B'] [MulAction G A']
    [DecidableEq A] [Zero R] {H' : Matrix B' A' R} (hH' : LeftEquivMatrix G H') :
    BalancedEquivKernel G (bpHXLeftKernel A H') := by
  rintro ⟨a, b'⟩ ⟨a₁, a'⟩ h
  simp only [bpHXLeftKernel, Matrix.of_apply, balancedAct_def]
  have heq : (MulOpposite.op h • a = MulOpposite.op h • a₁) ↔ a = a₁ :=
    (MulAction.injective (MulOpposite.op h)).eq_iff
  by_cases ha : a = a₁ <;> simp [ha, heq, hH'.apply_inv]

/-- Balanced equivariance of `bpHXRightKernel`. -/
theorem bpHXRightKernel_balancedEquiv (G : Type*) [Group G] {B A R : Type*}
    {B' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A] [MulAction G B']
    [DecidableEq B'] [Zero R] {H : Matrix B A R} (hH : RightEquivMatrix G H) :
    BalancedEquivKernel G (bpHXRightKernel B' H) := by
  rintro ⟨a, b'⟩ ⟨b, b₁'⟩ h
  simp only [bpHXRightKernel, Matrix.of_apply, balancedAct_def]
  have heq : (h⁻¹ • b' = h⁻¹ • b₁') ↔ b' = b₁' :=
    (MulAction.injective h⁻¹).eq_iff
  by_cases hb' : b' = b₁' <;> simp [hb', heq, hH.apply]

/-- Balanced equivariance of `bpHZLeftKernel`. -/
theorem bpHZLeftKernel_balancedEquiv (G : Type*) [Group G] {B A R : Type*}
    {A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A] [MulAction G A']
    [DecidableEq A'] [Zero R] {H : Matrix B A R} (hH : RightEquivMatrix G H) :
    BalancedEquivKernel G (bpHZLeftKernel A' H) := by
  rintro ⟨b, a'⟩ ⟨a, a₁'⟩ h
  simp only [bpHZLeftKernel, Matrix.of_apply, balancedAct_def]
  have heq : (h⁻¹ • a' = h⁻¹ • a₁') ↔ a' = a₁' :=
    (MulAction.injective h⁻¹).eq_iff
  by_cases ha' : a' = a₁' <;> simp [ha', heq, hH.apply]

/-- Balanced equivariance of `bpHZRightKernel`. -/
theorem bpHZRightKernel_balancedEquiv (G : Type*) [Group G] {B' A' R : Type*}
    {B : Type*} [MulAction Gᵐᵒᵖ B] [MulAction G B'] [MulAction G A']
    [DecidableEq B] [Zero R] {H' : Matrix B' A' R} (hH' : LeftEquivMatrix G H') :
    BalancedEquivKernel G (bpHZRightKernel B H') := by
  rintro ⟨b, a'⟩ ⟨b₁, b'⟩ h
  simp only [bpHZRightKernel, Matrix.of_apply, balancedAct_def]
  have heq : (MulOpposite.op h • b = MulOpposite.op h • b₁) ↔ b = b₁ :=
    (MulAction.injective (MulOpposite.op h)).eq_iff
  by_cases hb : b = b₁ <;> simp [hb, heq, hH'.apply_inv]

/-- The `X`-parity-check matrix of the balanced product CSS code `H ⊗_G H'`. -/
noncomputable def balancedHX (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A'] [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H') :
    Matrix (BalancedProd G A B') (BalancedProd G A A' ⊕ BalancedProd G B B') (ZMod 2) :=
  Matrix.fromCols
    (balancedOrbitMatrix G (bpHXLeftKernel A H') (bpHXLeftKernel_balancedEquiv G hH'))
    (balancedOrbitMatrix G (bpHXRightKernel B' H) (bpHXRightKernel_balancedEquiv G hH))

/-- The `Z`-parity-check matrix of the balanced product CSS code `H ⊗_G H'`. -/
noncomputable def balancedHZ (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A'] [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H') :
    Matrix (BalancedProd G B A') (BalancedProd G A A' ⊕ BalancedProd G B B') (ZMod 2) :=
  Matrix.fromCols
    (balancedOrbitMatrix G (bpHZLeftKernel A' H) (bpHZLeftKernel_balancedEquiv G hH))
    (balancedOrbitMatrix G (bpHZRightKernel B H') (bpHZRightKernel_balancedEquiv G hH'))

/-- Explicit orbit-sum evaluation of `balancedHX` on left-block qubits `.inl ⟦(a₁, a')⟧`. -/
theorem balancedHX_mk_inl (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A'] [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (a a₁ : A) (b' : B') (a' : A') :
    balancedHX G H H' hH hH'
      (Quotient.mk (balancedSetoid G A B') (a, b'))
      (.inl (Quotient.mk (balancedSetoid G A A') (a₁, a'))) =
      ∑ g : G, if a = MulOpposite.op g • a₁ then H' b' (g⁻¹ • a') else 0 :=
  rfl

/-- Equivalent left-shifted orbit-sum evaluation of `balancedHX` on left-block qubits. -/
theorem balancedHX_mk_inl_left (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A'] [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (a a₁ : A) (b' : B') (a' : A') :
    balancedHX G H H' hH hH'
      (Quotient.mk (balancedSetoid G A B') (a, b'))
      (.inl (Quotient.mk (balancedSetoid G A A') (a₁, a'))) =
      ∑ g : G, if MulOpposite.op g • a = a₁ then H' (g⁻¹ • b') a' else 0 := by
  rw [balancedHX_mk_inl]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  have hinv : Equiv.inv G g = g⁻¹ := rfl
  rw [hinv]
  have heq : (a = MulOpposite.op g • a₁) ↔ MulOpposite.op g⁻¹ • a = a₁ := by
    constructor
    · rintro rfl
      rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
    · rintro rfl
      rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul]
  split_ifs
  all_goals first
    | rfl
    | exact absurd (heq.mp ‹_›) ‹_›
    | exact absurd (heq.mpr ‹_›) ‹_›
    | (have hact := hH'.apply b' (g⁻¹ • a') g; simpa only [smul_inv_smul, inv_inv] using hact.symm)

/-- Explicit orbit-sum evaluation of `balancedHX` on right-block qubits `.inr ⟦(b, b₁')⟧`. -/
theorem balancedHX_mk_inr (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A'] [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (a : A) (b : B) (b' b₁' : B') :
    balancedHX G H H' hH hH'
      (Quotient.mk (balancedSetoid G A B') (a, b'))
      (.inr (Quotient.mk (balancedSetoid G B B') (b, b₁'))) =
      ∑ g : G, if b' = g⁻¹ • b₁' then H (MulOpposite.op g • b) a else 0 :=
  rfl

/-- Explicit orbit-sum evaluation of `balancedHZ` on left-block qubits `.inl ⟦(a, a₁')⟧`. -/
theorem balancedHZ_mk_inl (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A'] [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (b : B) (a : A) (a' a₁' : A') :
    balancedHZ G H H' hH hH'
      (Quotient.mk (balancedSetoid G B A') (b, a'))
      (.inl (Quotient.mk (balancedSetoid G A A') (a, a₁'))) =
      ∑ g : G, if a' = g⁻¹ • a₁' then H b (MulOpposite.op g • a) else 0 :=
  rfl

/-- Explicit orbit-sum evaluation of `balancedHZ` on right-block qubits `.inr ⟦(b₁, b')⟧`. -/
theorem balancedHZ_mk_inr (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A'] [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (b b₁ : B) (a' : A') (b' : B') :
    balancedHZ G H H' hH hH'
      (Quotient.mk (balancedSetoid G B A') (b, a'))
      (.inr (Quotient.mk (balancedSetoid G B B') (b₁, b'))) =
      ∑ g : G, if b = MulOpposite.op g • b₁ then H' (g⁻¹ • b') a' else 0 :=
  rfl

/-- The balanced product CSS code `H ⊗_G H'` on qubits `BalancedProd G A A' ⊕ BalancedProd G B B'`,
`X`-checks `BalancedProd G A B'`, and `Z`-checks `BalancedProd G B A'`. -/
noncomputable def balancedProductCode (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H') :
    CSSCode (BalancedProd G A A' ⊕ BalancedProd G B B')
      (BalancedProd G A B') (BalancedProd G B A') where
  hX := balancedHX G H H' hH hH'
  hZ := balancedHZ G H H' hH hH'

/-- The balanced product CSS code satisfies `(balancedProductCode ...).Commutes` whenever the
balanced actions on `A × A'` and `B × B'` are free. -/
theorem balancedProductCode_commutes (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [Finite A] [Finite B] [Finite A'] [Finite B']
    [Fintype (BalancedProd G A A')] [Fintype (BalancedProd G B B')]
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (hfreeA : IsFreeBalancedAction G A A') (hfreeB : IsFreeBalancedAction G B B') :
    (balancedProductCode G H H' hH hH').Commutes := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype A' := Fintype.ofFinite A'
  let _ : Fintype B' := Fintype.ofFinite B'
  rw [commutes_def]
  change balancedHX G H H' hH hH' * (balancedHZ G H H' hH hH')ᵀ = 0
  rw [balancedHX, balancedHZ, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    balancedOrbitMatrix_transpose, balancedOrbitMatrix_transpose,
    balancedOrbitMatrix_mul G hfreeA, balancedOrbitMatrix_mul G hfreeB]
  have hsum :
      (bpHXLeftKernel A H' * (bpHZLeftKernel A' H)ᵀ +
        bpHXRightKernel B' H * (bpHZRightKernel B H')ᵀ) = 0 := by
    have h0 : (hgpCode H H').Commutes := hgpCode_commutes H H'
    rw [commutes_def, hgpCode_hX, hgpCode_hZ] at h0
    ext ⟨a, b'⟩ ⟨b, a'⟩
    have h0' := congrFun (congrFun h0 (a, b')) (b, a')
    simpa only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.transpose_apply, hgpHX_apply_inl, hgpHX_apply_inr, hgpHZ_apply_inl, hgpHZ_apply_inr,
      Matrix.add_apply, bpHXLeftKernel, bpHXRightKernel, bpHZLeftKernel, bpHZRightKernel,
      Matrix.of_apply, Matrix.zero_apply] using h0'
  ext q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun p₁ p₂ ↦ ?_
  simp only [Matrix.add_apply, balancedOrbitMatrix_mk, Matrix.zero_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hg := congrFun (congrFun hsum p₁) (balancedAct G g p₂)
  simpa only [Matrix.add_apply, Matrix.zero_apply] using hg

/-- Corollary: `balancedProductCode` commutes when `Gᵐᵒᵖ` acts freely on `A` and `B`. -/
theorem balancedProductCode_commutes_of_right (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [Finite A] [Finite B] [Finite A'] [Finite B']
    [Fintype (BalancedProd G A A')] [Fintype (BalancedProd G B B')]
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (hfreeA : ∀ (g : G) (a : A), MulOpposite.op g • a = a → g = 1)
    (hfreeB : ∀ (g : G) (b : B), MulOpposite.op g • b = b → g = 1) :
    (balancedProductCode G H H' hH hH').Commutes :=
  balancedProductCode_commutes G H H' hH hH'
    (isFreeBalancedAction_of_right G A A' hfreeA)
    (isFreeBalancedAction_of_right G B B' hfreeB)

/-- Corollary: `balancedProductCode` commutes when `G` acts freely on `A'` and `B'`. -/
theorem balancedProductCode_commutes_of_left (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [Finite A] [Finite B] [Finite A'] [Finite B']
    [Fintype (BalancedProd G A A')] [Fintype (BalancedProd G B B')]
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (hfreeA' : ∀ (g : G) (a' : A'), g • a' = a' → g = 1)
    (hfreeB' : ∀ (g : G) (b' : B'), g • b' = b' → g = 1) :
    (balancedProductCode G H H' hH hH').Commutes :=
  balancedProductCode_commutes G H H' hH hH'
    (isFreeBalancedAction_of_left G A A' hfreeA')
    (isFreeBalancedAction_of_left G B B' hfreeB')

/-- Quotient projection on qubits from `(A × A') ⊕ (B × B')` to
`BalancedProd G A A' ⊕ BalancedProd G B B'`. -/
def balancedQubitProj (G : Type*) [Group G] {A B A' B' : Type*}
    [MulAction Gᵐᵒᵖ A] [MulAction Gᵐᵒᵖ B] [MulAction G A'] [MulAction G B'] :
    (A × A') ⊕ (B × B') → BalancedProd G A A' ⊕ BalancedProd G B B'
  | .inl p => .inl (Quotient.mk (balancedSetoid G A A') p)
  | .inr q => .inr (Quotient.mk (balancedSetoid G B B') q)

/-- Quotient projection on `X`-checks from `A × B'` to `BalancedProd G A B'`. -/
def balancedXCheckProj (G : Type*) [Group G] {A B' : Type*}
    [MulAction Gᵐᵒᵖ A] [MulAction G B'] (p : A × B') : BalancedProd G A B' :=
  Quotient.mk (balancedSetoid G A B') p

/-- Quotient projection on `Z`-checks from `B × A'` to `BalancedProd G B A'`. -/
def balancedZCheckProj (G : Type*) [Group G] {B A' : Type*}
    [MulAction Gᵐᵒᵖ B] [MulAction G A'] (p : B × A') : BalancedProd G B A' :=
  Quotient.mk (balancedSetoid G B A') p

/-- Exact orbit-sum formula relating `(balancedProductCode ...).hZ` to `(hgpCode H H').hZ`. -/
theorem balancedHZ_proj_eq_sum (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (c : B × A') (q : (A × A') ⊕ (B × B')) :
    (balancedProductCode G H H' hH hH').hZ (balancedZCheckProj G c) (balancedQubitProj G q) =
      ∑ g : G, (hgpCode H H').hZ c (Sum.map (balancedAct G g) (balancedAct G g) q) := by
  rcases c with ⟨b, a'⟩
  rcases q with ⟨a, a₁'⟩ | ⟨b₁, b'⟩
  · rfl
  · rfl

/-- When `G` acts freely on qubit orbits and `balancedQubitProj G` is injective on the support of
`Z`-check `c` in `(hgpCode H H').hZ`, `balancedHZ` preserves every incident `Z`-check entry. -/
theorem balancedHZ_proj_eq_of_injOn_support (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (hfreeA : IsFreeBalancedAction G A A') (hfreeB : IsFreeBalancedAction G B B')
    (c : B × A')
    (hinj : Set.InjOn (balancedQubitProj G) {q | (hgpCode H H').hZ c q ≠ 0})
    (q : (A × A') ⊕ (B × B')) (hq : (hgpCode H H').hZ c q ≠ 0) :
    (balancedProductCode G H H' hH hH').hZ (balancedZCheckProj G c) (balancedQubitProj G q) =
      (hgpCode H H').hZ c q := by
  rw [balancedHZ_proj_eq_sum]
  rw [Finset.sum_eq_single (1 : G)]
  · rcases q with p | p <;> simp
  · intro g _ hg1
    by_contra hne
    let qg : (A × A') ⊕ (B × B') := Sum.map (balancedAct G g) (balancedAct G g) q
    have hmem : qg ∈ {q' | (hgpCode H H').hZ c q' ≠ 0} := hne
    have hproj : balancedQubitProj G qg = balancedQubitProj G q := by
      rcases q with p | p
      · exact congrArg Sum.inl (BalancedProd.sound g p)
      · exact congrArg Sum.inr (BalancedProd.sound g p)
    have heq := hinj hmem hq hproj
    rcases q with p | p
    · exact hg1 (hfreeA g p (Sum.inl.inj heq))
    · exact hg1 (hfreeB g p (Sum.inr.inj heq))
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Exact orbit-sum formula relating `(balancedProductCode ...).hX` to `(hgpCode H H').hX`. -/
theorem balancedHX_proj_eq_sum (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (c : A × B') (q : (A × A') ⊕ (B × B')) :
    (balancedProductCode G H H' hH hH').hX (balancedXCheckProj G c) (balancedQubitProj G q) =
      ∑ g : G, (hgpCode H H').hX c (Sum.map (balancedAct G g) (balancedAct G g) q) := by
  rcases c with ⟨a, b'⟩
  rcases q with ⟨a₁, a'⟩ | ⟨b, b₁'⟩
  · rfl
  · rfl

/-- When `G` acts freely on qubit orbits and `balancedQubitProj G` is injective on the support of
`X`-check `c` in `(hgpCode H H').hX`, `balancedHX` preserves every incident `X`-check entry. -/
theorem balancedHX_proj_eq_of_injOn_support (G : Type*) [Group G] [Fintype G]
    {B A B' A' : Type*} [MulAction Gᵐᵒᵖ B] [MulAction Gᵐᵒᵖ A]
    [MulAction G B'] [MulAction G A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hH : RightEquivMatrix G H) (hH' : LeftEquivMatrix G H')
    (hfreeA : IsFreeBalancedAction G A A') (hfreeB : IsFreeBalancedAction G B B')
    (c : A × B')
    (hinj : Set.InjOn (balancedQubitProj G) {q | (hgpCode H H').hX c q ≠ 0})
    (q : (A × A') ⊕ (B × B')) (hq : (hgpCode H H').hX c q ≠ 0) :
    (balancedProductCode G H H' hH hH').hX (balancedXCheckProj G c) (balancedQubitProj G q) =
      (hgpCode H H').hX c q := by
  rw [balancedHX_proj_eq_sum]
  rw [Finset.sum_eq_single (1 : G)]
  · rcases q with p | p <;> simp
  · intro g _ hg1
    by_contra hne
    let qg : (A × A') ⊕ (B × B') := Sum.map (balancedAct G g) (balancedAct G g) q
    have hmem : qg ∈ {q' | (hgpCode H H').hX c q' ≠ 0} := hne
    have hproj : balancedQubitProj G qg = balancedQubitProj G q := by
      rcases q with p | p
      · exact congrArg Sum.inl (BalancedProd.sound g p)
      · exact congrArg Sum.inr (BalancedProd.sound g p)
    have heq := hinj hmem hq hproj
    rcases q with p | p
    · exact hg1 (hfreeA g p (Sum.inl.inj heq))
    · exact hg1 (hfreeB g p (Sum.inr.inj heq))
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end BalancedProductCSS

/-! ### 4. Abelian Group-Algebra and Bivariate Bicycle (BB) CSS Codes -/

section AbelianAndBB

/-- Group-circulant (convolution) matrix indexed by `G` associated with `h : G → R`, having
`(x, y)`-entry `h (x - y)`. -/
def groupCirculant {G R : Type*} [Sub G] (h : G → R) : Matrix G G R :=
  Matrix.of fun x y ↦ h (x - y)

/-- Definitional expansion of `QuantumCoding.CSSCode.groupCirculant`. -/
theorem groupCirculant_def {G R : Type*} [Sub G] (h : G → R) :
    groupCirculant h = Matrix.of fun x y ↦ h (x - y) :=
  rfl

/-- Entrywise evaluation of `QuantumCoding.CSSCode.groupCirculant`. -/
@[simp, grind =]
theorem groupCirculant_apply {G R : Type*} [Sub G] (h : G → R) (x y : G) :
    groupCirculant h x y = h (x - y) :=
  rfl

/-- Transposing `groupCirculant h` negates the argument:
`(groupCirculant h)ᵀ = groupCirculant (fun x ↦ h (-x))`. -/
theorem groupCirculant_transpose {G R : Type*} [AddGroup G] (h : G → R) :
    (groupCirculant h)ᵀ = groupCirculant (fun x ↦ h (-x)) := by
  ext x y
  simp [neg_sub]

/-- Multiplication of group-circulant matrices corresponds to group convolution. -/
theorem groupCirculant_mul {G R : Type*} [AddGroup G] [Fintype G]
    [NonUnitalNonAssocSemiring R] (h h' : G → R) :
    groupCirculant h * groupCirculant h' =
      groupCirculant (fun x ↦ ∑ w : G, h (x - w) * h' w) := by
  ext x y
  simp only [Matrix.mul_apply, groupCirculant_apply]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun z ↦ ?_
  have hsub : Equiv.subRight y z = z - y := rfl
  rw [hsub]
  simp

/-- Group-circulant matrices over a finite commutative additive group and commutative semiring
commute with one another. -/
theorem groupCirculant_comm {G R : Type*} [AddCommGroup G] [Fintype G]
    [NonUnitalCommSemiring R] (h h' : G → R) :
    groupCirculant h * groupCirculant h' = groupCirculant h' * groupCirculant h := by
  rw [groupCirculant_mul, groupCirculant_mul]
  ext x y
  simp only [groupCirculant_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (x - y)) _ _ fun w ↦ ?_
  have hsub : Equiv.subLeft (x - y) w = (x - y) - w := rfl
  rw [hsub, sub_sub_cancel, mul_comm]

/-- Abelian group-algebra two-block CSS code on `G ⊕ G` qubits with `X`-checks
`[circ(h) | circ(h')]` and `Z`-checks `[circ(h')ᵀ | circ(h)ᵀ]`. -/
def abelianGroupCode {G : Type*} [Sub G] (h h' : G → ZMod 2) : CSSCode (G ⊕ G) G G where
  hX := Matrix.fromCols (groupCirculant h) (groupCirculant h')
  hZ := Matrix.fromCols (groupCirculant h')ᵀ (groupCirculant h)ᵀ

/-- Every `abelianGroupCode h h'` over a finite commutative additive group satisfies `.Commutes`. -/
theorem abelianGroupCode_commutes {G : Type*} [AddCommGroup G] [Fintype G]
    (h h' : G → ZMod 2) : (abelianGroupCode h h').Commutes := by
  rw [commutes_def]
  change Matrix.fromCols (groupCirculant h) (groupCirculant h') *
    (Matrix.fromCols (groupCirculant h')ᵀ (groupCirculant h)ᵀ)ᵀ = 0
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_transpose,
    Matrix.transpose_transpose, groupCirculant_comm h h']
  ext x y
  simp only [Matrix.add_apply, Matrix.zero_apply]
  generalize (groupCirculant h' * groupCirculant h) x y = a
  fin_cases a <;> decide

/-- Bivariate bicycle (BB) CSS code over `ZMod l × ZMod m` specified by two binary group-algebra
polynomials `h h' : ZMod l × ZMod m → ZMod 2`. -/
def bivariateBicycleCode (l m : ℕ) (h h' : ZMod l × ZMod m → ZMod 2) :
    CSSCode ((ZMod l × ZMod m) ⊕ (ZMod l × ZMod m)) (ZMod l × ZMod m) (ZMod l × ZMod m) :=
  abelianGroupCode h h'

/-- Every bivariate bicycle CSS code satisfies `.Commutes`. -/
theorem bivariateBicycleCode_commutes (l m : ℕ) [NeZero l] [NeZero m]
    (h h' : ZMod l × ZMod m → ZMod 2) :
    (bivariateBicycleCode l m h h').Commutes :=
  abelianGroupCode_commutes h h'

/-- Monomial `x^a y^b` in the binary group algebra `𝔽₂[ZMod l × ZMod m]`. -/
def bbMonomial (l m : ℕ) (a : ZMod l) (b : ZMod m) : ZMod l × ZMod m → ZMod 2 :=
  Pi.single (a, b) 1

/-- First defining polynomial `A(x, y) = x + y + y^2` of the `[[18, 4, -]]` bivariate bicycle
code over `ZMod 3 × ZMod 3`. -/
def bb18PolyA : ZMod 3 × ZMod 3 → ZMod 2 :=
  bbMonomial 3 3 1 0 + bbMonomial 3 3 0 1 + bbMonomial 3 3 0 2

/-- Second defining polynomial `B(x, y) = y + x^2 + x y^2` of the `[[18, 4, -]]` bivariate bicycle
code over `ZMod 3 × ZMod 3`. -/
def bb18PolyB : ZMod 3 × ZMod 3 → ZMod 2 :=
  bbMonomial 3 3 0 1 + bbMonomial 3 3 2 0 + bbMonomial 3 3 1 2

/-- Concrete `[[18, 4, -]]` bivariate bicycle CSS code over `ZMod 3 × ZMod 3`. -/
def bb18Code :
    CSSCode ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) :=
  bivariateBicycleCode 3 3 bb18PolyA bb18PolyB

/-- The concrete `[[18, 4, -]]` bivariate bicycle code satisfies CSS commutativity. -/
theorem bb18Code_commutes : bb18Code.Commutes :=
  bivariateBicycleCode_commutes 3 3 bb18PolyA bb18PolyB

/-- `bb18Code` has `18` physical qubits. -/
theorem bb18Code_card_qubits :
    Fintype.card ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) = 18 := by
  decide

/-- Every `X`-check of `bb18Code` has Hamming weight `6`. -/
theorem bb18Code_xCheckWeight (j : ZMod 3 × ZMod 3) : bb18Code.xCheckWeight j = 6 := by
  fin_cases j <;> decide

/-- Every `Z`-check of `bb18Code` has Hamming weight `6`. -/
theorem bb18Code_zCheckWeight (k : ZMod 3 × ZMod 3) : bb18Code.zCheckWeight k = 6 := by
  fin_cases k <;> decide

private def bb18NullVec1 : ZMod 3 × ZMod 3 → ZMod 2 :=
  fun p ↦ if p.2 ≠ 2 then 1 else 0

private def bb18NullVec2 : ZMod 3 × ZMod 3 → ZMod 2 :=
  fun p ↦ if p.2 ≠ 0 then 1 else 0

private def bb18IndepRows : Fin 7 → ZMod 3 × ZMod 3 :=
  ![(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]

private def bb18SubColsX : Fin 7 → (ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3) :=
  ![.inl (0, 0), .inl (0, 1), .inl (0, 2), .inl (1, 0), .inl (1, 1), .inl (1, 2), .inl (2, 0)]

private def bb18SubInvX : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of
    ![![0, 1, 1, 1, 1, 1, 0],
      ![0, 1, 1, 1, 0, 1, 0],
      ![0, 1, 0, 1, 1, 1, 0],
      ![1, 1, 0, 0, 1, 1, 1],
      ![1, 0, 0, 1, 0, 1, 1],
      ![1, 0, 1, 0, 1, 0, 1],
      ![1, 0, 1, 0, 1, 0, 0]]

private def bb18SubColsZ : Fin 7 → (ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3) :=
  ![.inl (0, 0), .inl (0, 1), .inl (0, 2), .inr (0, 0), .inr (0, 1), .inr (0, 2), .inr (1, 0)]

private def bb18SubInvZ : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of
    ![![0, 1, 0, 0, 0, 0, 0],
      ![1, 1, 1, 0, 1, 1, 0],
      ![1, 1, 1, 1, 1, 0, 0],
      ![0, 0, 1, 1, 0, 1, 1],
      ![0, 1, 1, 1, 1, 1, 1],
      ![1, 1, 1, 0, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1, 0]]

private theorem bb18NullVecs_linearIndependent :
    LinearIndependent (ZMod 2) ![bb18NullVec1, bb18NullVec2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrFun hc (0, 0)
  have h02 := congrFun hc (0, 2)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, bb18NullVec1, bb18NullVec2,
    ne_eq] at h00 h02
  intro i
  fin_cases i
  · decide +revert
  · decide +revert

private theorem bb18_hX_rows_linearIndependent :
    LinearIndependent (ZMod 2) (fun i : Fin 7 ↦ bb18Code.hX.row (bb18IndepRows i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M7 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
    Matrix.of fun i j ↦ bb18Code.hX (bb18IndepRows i) (bb18SubColsX j)
  have hmul_inv : M7 * bb18SubInvX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hcM : c ᵥ* M7 = 0 := by
    ext j
    have hj := congrFun hc (bb18SubColsX j)
    simpa [Matrix.vecMul, dotProduct, M7] using hj
  have hce : c = 0 := by
    calc
      c = c ᵥ* (1 : Matrix (Fin 7) (Fin 7) (ZMod 2)) := (Matrix.vecMul_one c).symm
      _ = c ᵥ* (M7 * bb18SubInvX) := by rw [hmul_inv]
      _ = (c ᵥ* M7) ᵥ* bb18SubInvX := (Matrix.vecMul_vecMul c M7 bb18SubInvX).symm
      _ = (0 : Fin 7 → ZMod 2) ᵥ* bb18SubInvX := by rw [hcM]
      _ = 0 := Matrix.zero_vecMul bb18SubInvX
  intro i
  exact congrFun hce i

private theorem bb18_hZ_rows_linearIndependent :
    LinearIndependent (ZMod 2) (fun i : Fin 7 ↦ bb18Code.hZ.row (bb18IndepRows i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M7 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
    Matrix.of fun i j ↦ bb18Code.hZ (bb18IndepRows i) (bb18SubColsZ j)
  have hmul_inv : M7 * bb18SubInvZ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hcM : c ᵥ* M7 = 0 := by
    ext j
    have hj := congrFun hc (bb18SubColsZ j)
    simpa [Matrix.vecMul, dotProduct, M7] using hj
  have hce : c = 0 := by
    calc
      c = c ᵥ* (1 : Matrix (Fin 7) (Fin 7) (ZMod 2)) := (Matrix.vecMul_one c).symm
      _ = c ᵥ* (M7 * bb18SubInvZ) := by rw [hmul_inv]
      _ = (c ᵥ* M7) ᵥ* bb18SubInvZ := (Matrix.vecMul_vecMul c M7 bb18SubInvZ).symm
      _ = (0 : Fin 7 → ZMod 2) ᵥ* bb18SubInvZ := by rw [hcM]
      _ = 0 := Matrix.zero_vecMul bb18SubInvZ
  intro i
  exact congrFun hce i

private theorem bb18Code_hX_rank_eq : bb18Code.hX.rank = 7 := by
  have hle : bb18Code.hX.rank ≤ 7 := by
    have h1 : bb18NullVec1 ∈ LinearMap.ker bb18Code.hX.vecMulLinear := by
      rw [LinearMap.mem_ker]
      ext q
      fin_cases q <;> decide
    have h2 : bb18NullVec2 ∈ LinearMap.ker bb18Code.hX.vecMulLinear := by
      rw [LinearMap.mem_ker]
      ext q
      fin_cases q <;> decide
    have hspan : Submodule.span (ZMod 2) (Set.range ![bb18NullVec1, bb18NullVec2]) ≤
        LinearMap.ker bb18Code.hX.vecMulLinear := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h1
      · exact h2
    have hker_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker bb18Code.hX.vecMulLinear) := by
      calc
        2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) (Set.range ![bb18NullVec1, bb18NullVec2])) :=
            (finrank_span_eq_card bb18NullVecs_linearIndependent).symm
        _ ≤ Module.finrank (ZMod 2) (LinearMap.ker bb18Code.hX.vecMulLinear) :=
            Submodule.finrank_mono hspan
    have hrk := LinearMap.finrank_range_add_finrank_ker bb18Code.hX.vecMulLinear
    rw [Module.finrank_pi, Fintype.card_prod, ZMod.card] at hrk
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
    omega
  have hge : 7 ≤ bb18Code.hX.rank := by
    have hspan : Submodule.span (ZMod 2)
        (Set.range (fun i : Fin 7 ↦ bb18Code.hX.row (bb18IndepRows i))) ≤
        bb18Code.hX.generatedBy := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [Matrix.generatedBy_def, SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨Pi.single (bb18IndepRows i) 1, ?_⟩
      ext q
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    calc
      7 = Fintype.card (Fin 7) := (Fintype.card_fin 7).symm
      _ = Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2)
              (Set.range (fun i : Fin 7 ↦ bb18Code.hX.row (bb18IndepRows i)))) :=
          (finrank_span_eq_card bb18_hX_rows_linearIndependent).symm
      _ ≤ Module.finrank (ZMod 2) bb18Code.hX.generatedBy := Submodule.finrank_mono hspan
      _ = bb18Code.hX.rank := Matrix.finrank_generatedBy bb18Code.hX
  omega

private theorem bb18Code_hZ_rank_eq : bb18Code.hZ.rank = 7 := by
  have hle : bb18Code.hZ.rank ≤ 7 := by
    have h1 : bb18NullVec1 ∈ LinearMap.ker bb18Code.hZ.vecMulLinear := by
      rw [LinearMap.mem_ker]
      ext q
      fin_cases q <;> decide
    have h2 : bb18NullVec2 ∈ LinearMap.ker bb18Code.hZ.vecMulLinear := by
      rw [LinearMap.mem_ker]
      ext q
      fin_cases q <;> decide
    have hspan : Submodule.span (ZMod 2) (Set.range ![bb18NullVec1, bb18NullVec2]) ≤
        LinearMap.ker bb18Code.hZ.vecMulLinear := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h1
      · exact h2
    have hker_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker bb18Code.hZ.vecMulLinear) := by
      calc
        2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) (Set.range ![bb18NullVec1, bb18NullVec2])) :=
            (finrank_span_eq_card bb18NullVecs_linearIndependent).symm
        _ ≤ Module.finrank (ZMod 2) (LinearMap.ker bb18Code.hZ.vecMulLinear) :=
            Submodule.finrank_mono hspan
    have hrk := LinearMap.finrank_range_add_finrank_ker bb18Code.hZ.vecMulLinear
    rw [Module.finrank_pi, Fintype.card_prod, ZMod.card] at hrk
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
    omega
  have hge : 7 ≤ bb18Code.hZ.rank := by
    have hspan : Submodule.span (ZMod 2)
        (Set.range (fun i : Fin 7 ↦ bb18Code.hZ.row (bb18IndepRows i))) ≤
        bb18Code.hZ.generatedBy := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [Matrix.generatedBy_def, SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨Pi.single (bb18IndepRows i) 1, ?_⟩
      ext q
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    calc
      7 = Fintype.card (Fin 7) := (Fintype.card_fin 7).symm
      _ = Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2)
              (Set.range (fun i : Fin 7 ↦ bb18Code.hZ.row (bb18IndepRows i)))) :=
          (finrank_span_eq_card bb18_hZ_rows_linearIndependent).symm
      _ ≤ Module.finrank (ZMod 2) bb18Code.hZ.generatedBy := Submodule.finrank_mono hspan
      _ = bb18Code.hZ.rank := Matrix.finrank_generatedBy bb18Code.hZ
  omega

/-- `bb18Code` encodes `4` logical qubits (`k = 18 - 7 - 7 = 4`). -/
theorem bb18Code_logicalDim : bb18Code.logicalDim = 4 := by
  rw [logicalDim_def, bb18Code_card_qubits, bb18Code_hX_rank_eq, bb18Code_hZ_rank_eq]

end AbelianAndBB

end QuantumCoding.CSSCode
