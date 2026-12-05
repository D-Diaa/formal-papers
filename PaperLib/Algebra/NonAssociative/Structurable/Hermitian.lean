module

public import PaperLib.Algebra.NonAssociative.Structurable
public import Mathlib.Algebra.Star.Rat
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Noncommutative Hermitian Structurable Algebras and Direct-Sum Splittings

This module extends `PaperLib.Algebra.NonAssociative.Structurable` from commutative ground rings
to arbitrary unital associative rings with involution `(E, star)` (Allison's general Hermitian
structurable algebra, Example S3 of Kaygorodov--Okhapkina).

Over a commutative ring `R`, any `R`-module `A` with an `R`-linear involution and `2 ∈ R^\times`
splits as a direct sum of its hermitian and skew-hermitian submodules
(`isCompl_hermitianSubmodule_skewSubmodule`). Given any unital associative ring `E` with
involution `star`, left `E`-module `W`, and `E`-valued hermitian form `h : AssocHermitianForm E W`
satisfying $h(w_1 + w_2, w_3) = h(w_1, w_3) + h(w_2, w_3)$, $h(e \cdot w_1, w_2) = e\,h(w_1, w_2)$,
and $\overline{h(w_1, w_2)} = h(w_2, w_1)$, we construct the nonassociative unital ring with
involution `HermitianAlgebra h` on $E \oplus W$ with product
\[
  (e_1, w_1)(e_2, w_2) = (e_1 e_2 + h(w_2, w_1),\; e_2 \cdot w_1 + \bar{e}_1 \cdot w_2),
  \qquad \overline{(e, w)} = (\bar{e}, w),
\]
prove the structurable identity `HermitianAlgebra.instIsStructurable` without assuming
commutativity of `E`, establish the canonical star-preserving isomorphism with
`HermitianStructurable h` when `E` is commutative, and furnish concrete noncommutative
(`Matrix (Fin 2) (Fin 2) ℚ`) and degenerate-form / characteristic-2 witnesses.

## Main declarations

- `StructurableAlgebra.isCompl_hermitianSubmodule_skewSubmodule`,
  `StructurableAlgebra.not_isCompl_hermitianSubmodule_skewSubmodule_of_two_eq_zero`
- `StructurableAlgebra.AssocHermitianForm`, `StructurableAlgebra.AssocHermitianForm.map_smul_right`,
  `StructurableAlgebra.AssocHermitianForm.IsNondegenerate`,
  `StructurableAlgebra.AssocHermitianForm.IsNondegenerate.iff_right`,
  `StructurableAlgebra.AssocHermitianForm.selfForm`,
  `StructurableAlgebra.AssocHermitianForm.selfForm_isNondegenerate`,
  `StructurableAlgebra.AssocHermitianForm.not_isNondegenerate_zero`
- `StructurableAlgebra.HermitianAlgebra`, `StructurableAlgebra.HermitianAlgebra.inl`,
  `StructurableAlgebra.HermitianAlgebra.inr`,
  `StructurableAlgebra.HermitianAlgebra.tripleOp_fst`,
  `StructurableAlgebra.HermitianAlgebra.tripleOp_snd`,
  `StructurableAlgebra.HermitianAlgebra.leftOp_fst`,
  `StructurableAlgebra.HermitianAlgebra.leftOp_snd`,
  `StructurableAlgebra.HermitianAlgebra.instIsStructurable`
- `StructurableAlgebra.HermitianForm.toAssocHermitianForm`,
  `StructurableAlgebra.AssocHermitianForm.toHermitianForm`,
  `StructurableAlgebra.HermitianStructurable.toHermitianAlgebraRingEquiv`,
  `StructurableAlgebra.HermitianStructurable.toHermitianAlgebraLinearEquiv`
- `StructurableAlgebra.isNondegenerate_selfForm_matrixRat2`,
  `StructurableAlgebra.not_commutative_matrixRat2`,
  `StructurableAlgebra.isSimpleRing_matrixRat2`,
  `StructurableAlgebra.isStructurable_hermitianAlgebra_matrixRat2`,
  `StructurableAlgebra.not_isNondegenerate_zero_rat`
-/

@[expose] public section

namespace StructurableAlgebra

open PaperLib.StructurableAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Hermitian and skew-hermitian direct-sum splitting -/

section DirectSumSplitting

/-- When `2` is invertible in `R`, any `R`-module `A` with an `R`-linear involution splits as the
direct sum of its hermitian and skew-hermitian submodules: $A = \mathcal{H}(A) \oplus
\mathcal{S}(A)$. -/
theorem isCompl_hermitianSubmodule_skewSubmodule (R A : Type*) [Semiring R] [Invertible (2 : R)]
    [AddCommGroup A] [StarAddMonoid A] [Module R A] [IsLinearStar R A] :
    IsCompl (hermitianSubmodule R A) (skewSubmodule R A) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxH hxS
    rw [mem_hermitianSubmodule_iff] at hxH
    rw [mem_skewSubmodule_iff] at hxS
    have h2 : (2 : R) • x = 0 := by
      calc
        (2 : R) • x = x + x := two_smul R x
        _ = x + star x := by rw [hxH]
        _ = x + -x := by rw [hxS]
        _ = 0 := add_neg_cancel x
    have h1 := congrArg (⅟(2 : R) • ·) h2
    simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h1
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let h : A := ⅟(2 : R) • (x + star x)
    let s : A := ⅟(2 : R) • (x - star x)
    have hh : h ∈ hermitianSubmodule R A := by
      rw [mem_hermitianSubmodule_iff]
      simp only [h, IsLinearStar.star_smul, star_add, star_star, add_comm]
    have hs : s ∈ skewSubmodule R A := by
      rw [mem_skewSubmodule_iff]
      simp only [s, IsLinearStar.star_smul, star_sub, star_star, ← smul_neg, neg_sub]
    have hsum : h + s = x := by
      have hadd : (x + star x) + (x - star x) = (2 : R) • x := by
        rw [two_smul]; abel
      calc
        h + s = ⅟(2 : R) • ((x + star x) + (x - star x)) := (smul_add _ _ _).symm
        _ = ⅟(2 : R) • ((2 : R) • x) := by rw [hadd]
        _ = x := by rw [smul_smul, invOf_mul_self, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hh hs

/-- When `2 = 0` in `R`, any nontrivial unital ring with `R`-linear involution has
`1 ∈ hermitianSubmodule R A ⊓ skewSubmodule R A`, so the hermitian and skew-hermitian submodules
are not complementary (witnessing necessity of `Invertible (2 : R)`). -/
theorem not_isCompl_hermitianSubmodule_skewSubmodule_of_two_eq_zero (R A : Type*) [Semiring R]
    [NonAssocRing A] [StarRing A] [Nontrivial A] [Module R A] [IsLinearStar R A]
    (h2 : (2 : R) = 0) :
    ¬ IsCompl (hermitianSubmodule R A) (skewSubmodule R A) := by
  intro hc
  have h1H : (1 : A) ∈ hermitianSubmodule R A := by
    rw [mem_hermitianSubmodule_iff, star_one]
  have h1S : (1 : A) ∈ skewSubmodule R A := by
    rw [mem_skewSubmodule_iff, star_one]
    have hadd : (1 : A) + 1 = 0 := by
      rw [← two_smul R (1 : A), h2, zero_smul]
    exact eq_neg_of_add_eq_zero_left hadd
  exact one_ne_zero (Submodule.disjoint_def.mp hc.disjoint (1 : A) h1H h1S)

end DirectSumSplitting

/-! ### 2. Hermitian forms over arbitrary associative rings with involution -/

/-- An `E`-valued hermitian form $h : W \times W \to E$ on a left `E`-module `W` over an arbitrary
(not necessarily commutative) unital associative ring `E` with involution `star`, linear in the
first variable and conjugate-symmetric: $\overline{h(w_1, w_2)} = h(w_2, w_1)$. -/
structure AssocHermitianForm (E W : Type*) [Ring E] [StarRing E] [AddCommGroup W]
    [Module E W] where
  /-- Underlying two-variable map $W \times W \to E$. -/
  toFun : W → W → E
  /-- Additivity in the first slot. -/
  map_add_left' (w₁ w₂ w₃ : W) : toFun (w₁ + w₂) w₃ = toFun w₁ w₃ + toFun w₂ w₃
  /-- Left `E`-linearity in the first slot: $h(e \cdot w_1, w_2) = e\,h(w_1, w_2)$. -/
  map_smul_left' (e : E) (w₁ w₂ : W) : toFun (e • w₁) w₂ = e * toFun w₁ w₂
  /-- Hermitian conjugate symmetry: $\overline{h(w_1, w_2)} = h(w_2, w_1)$. -/
  star_apply' (w₁ w₂ : W) : star (toFun w₁ w₂) = toFun w₂ w₁

namespace AssocHermitianForm

section Basic

variable {E W : Type*} [Ring E] [StarRing E] [AddCommGroup W] [Module E W]

/-- `FunLike` instance identifying an `AssocHermitianForm` with its underlying function
`W → W → E`. -/
instance instFunLike : FunLike (AssocHermitianForm E W) W (W → E) where
  coe := toFun
  coe_injective f g hfg := by
    cases f; cases g; congr

/-- Two `AssocHermitianForm`s are equal if they agree pointwise on all pairs `w₁, w₂ : W`. -/
@[ext] theorem ext {h₁ h₂ : AssocHermitianForm E W}
    (H : ∀ w₁ w₂, h₁ w₁ w₂ = h₂ w₁ w₂) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ fun w₁ ↦ funext fun w₂ ↦ H w₁ w₂

/-- Evaluation of a constructed `AssocHermitianForm`. -/
@[simp] theorem coe_mk (f : W → W → E) (hadd hsmul hstar) (w₁ w₂ : W) :
    (⟨f, hadd, hsmul, hstar⟩ : AssocHermitianForm E W) w₁ w₂ = f w₁ w₂ := rfl

/-- Evaluation definition relating `h.toFun` to function coercion. -/
theorem toFun_eq_coe (h : AssocHermitianForm E W) (w₁ w₂ : W) :
    h.toFun w₁ w₂ = h w₁ w₂ := rfl

/-- Additivity of an `AssocHermitianForm` in its first argument. -/
@[simp, grind =] theorem map_add_left (h : AssocHermitianForm E W) (w₁ w₂ w₃ : W) :
    h (w₁ + w₂) w₃ = h w₁ w₃ + h w₂ w₃ :=
  h.map_add_left' w₁ w₂ w₃

/-- Left `E`-linearity of an `AssocHermitianForm` in its first argument. -/
@[simp, grind =] theorem map_smul_left (h : AssocHermitianForm E W) (e : E) (w₁ w₂ : W) :
    h (e • w₁) w₂ = e * h w₁ w₂ :=
  h.map_smul_left' e w₁ w₂

/-- Conjugate symmetry $\overline{h(w_1, w_2)} = h(w_2, w_1)$ of an `AssocHermitianForm`. -/
@[simp, grind =] theorem star_apply (h : AssocHermitianForm E W) (w₁ w₂ : W) :
    star (h w₁ w₂) = h w₂ w₁ :=
  h.star_apply' w₁ w₂

/-- Additivity of an `AssocHermitianForm` in its second argument. -/
@[simp, grind =] theorem map_add_right (h : AssocHermitianForm E W) (w₁ w₂ w₃ : W) :
    h w₁ (w₂ + w₃) = h w₁ w₂ + h w₁ w₃ :=
  star_injective <| by rw [star_apply, map_add_left, star_add, star_apply, star_apply]

/-- Right conjugate `E`-sesquilinearity $h(w_1, e \cdot w_2) = h(w_1, w_2)\,\bar{e}$ without
commutativity of `E`. -/
@[simp, grind =] theorem map_smul_right (h : AssocHermitianForm E W) (e : E) (w₁ w₂ : W) :
    h w₁ (e • w₂) = h w₁ w₂ * star e :=
  star_injective <| by rw [star_apply, map_smul_left, star_mul, star_star, star_apply]

/-- Vanishing of an `AssocHermitianForm` when its first argument is `0`. -/
@[simp, grind =] theorem map_zero_left (h : AssocHermitianForm E W) (w : W) : h 0 w = 0 := by
  simpa only [zero_smul, zero_mul] using h.map_smul_left 0 0 w

/-- Vanishing of an `AssocHermitianForm` when its second argument is `0`. -/
@[simp, grind =] theorem map_zero_right (h : AssocHermitianForm E W) (w : W) : h w 0 = 0 := by
  simpa only [zero_smul, star_zero, mul_zero] using h.map_smul_right 0 w 0

/-- Negation compatibility in the first argument. -/
@[simp, grind =] theorem map_neg_left (h : AssocHermitianForm E W) (w₁ w₂ : W) :
    h (-w₁) w₂ = -h w₁ w₂ := by
  simpa only [neg_one_smul, neg_one_mul] using h.map_smul_left (-1) w₁ w₂

/-- Negation compatibility in the second argument. -/
@[simp, grind =] theorem map_neg_right (h : AssocHermitianForm E W) (w₁ w₂ : W) :
    h w₁ (-w₂) = -h w₁ w₂ := by
  simpa only [neg_one_smul, star_neg, star_one, mul_neg, mul_one] using
    h.map_smul_right (-1) w₁ w₂

/-- Subtraction compatibility in the first argument. -/
@[simp, grind =] theorem map_sub_left (h : AssocHermitianForm E W) (w₁ w₂ w₃ : W) :
    h (w₁ - w₂) w₃ = h w₁ w₃ - h w₂ w₃ := by
  rw [sub_eq_add_neg, map_add_left, map_neg_left, ← sub_eq_add_neg]

/-- Subtraction compatibility in the second argument. -/
@[simp, grind =] theorem map_sub_right (h : AssocHermitianForm E W) (w₁ w₂ w₃ : W) :
    h w₁ (w₂ - w₃) = h w₁ w₂ - h w₁ w₃ := by
  rw [sub_eq_add_neg, map_add_right, map_neg_right, ← sub_eq_add_neg]

/-- Base-ring `R`-linearity in the first variable along a scalar tower `R → E → W`. -/
theorem map_smul_left_base {R : Type*} [Semiring R] [Module R E] [IsScalarTower R E E]
    [Module R W] [IsScalarTower R E W] (h : AssocHermitianForm E W) (r : R) (w₁ w₂ : W) :
    h (r • w₁) w₂ = r • h w₁ w₂ := by
  calc
    h (r • w₁) w₂ = h ((r • (1 : E)) • w₁) w₂ := by rw [smul_assoc, one_smul]
    _ = (r • (1 : E)) * h w₁ w₂ := h.map_smul_left _ _ _
    _ = r • h w₁ w₂ := by rw [smul_mul_assoc, one_mul]

/-- Base-ring `R`-linearity in the second variable when `star` on `E` is `R`-linear. -/
theorem map_smul_right_base {R : Type*} [Semiring R] [Module R E] [IsScalarTower R E E]
    [IsLinearStar R E] [Module R W] [IsScalarTower R E W]
    (h : AssocHermitianForm E W) (r : R) (w₁ w₂ : W) :
    h w₁ (r • w₂) = r • h w₁ w₂ :=
  star_injective <| by rw [star_apply, map_smul_left_base, IsLinearStar.star_smul, star_apply]

/-- The identically zero `AssocHermitianForm` on `(E, W)`. -/
instance instZero : Zero (AssocHermitianForm E W) where
  zero :=
    { toFun := fun _ _ ↦ 0
      map_add_left' := fun _ _ _ ↦ (add_zero 0).symm
      map_smul_left' := fun _ _ _ ↦ (mul_zero _).symm
      star_apply' := fun _ _ ↦ star_zero E }

/-- Definition of the zero `AssocHermitianForm`. -/
theorem zero_def (w₁ w₂ : W) : (0 : AssocHermitianForm E W) w₁ w₂ = 0 := rfl

/-- Pointwise evaluation of the zero `AssocHermitianForm`. -/
@[simp, grind =] theorem zero_apply (w₁ w₂ : W) :
    (0 : AssocHermitianForm E W) w₁ w₂ = 0 := rfl

/-- An `AssocHermitianForm` is *nondegenerate* if its left radical vanishes:
`∀ w, (∀ u, h w u = 0) → w = 0`. -/
def IsNondegenerate (h : AssocHermitianForm E W) : Prop :=
  ∀ w, (∀ u, h w u = 0) → w = 0

/-- Definitional unfolding of `AssocHermitianForm.IsNondegenerate`. -/
theorem isNondegenerate_def (h : AssocHermitianForm E W) :
    h.IsNondegenerate ↔ ∀ w, (∀ u, h w u = 0) → w = 0 := Iff.rfl

/-- By conjugate symmetry, left nondegeneracy and right nondegeneracy are equivalent. -/
theorem IsNondegenerate.iff_right (h : AssocHermitianForm E W) :
    h.IsNondegenerate ↔ ∀ w, (∀ u, h u w = 0) → w = 0 := by
  constructor
  · intro hnd w hw
    exact hnd w fun u ↦ by rw [← h.star_apply u w, hw u, star_zero]
  · intro hnd w hw
    exact hnd w fun u ↦ by rw [← h.star_apply w u, hw u, star_zero]

/-- On any nontrivial module `W`, the zero hermitian form is degenerate. -/
theorem not_isNondegenerate_zero [Nontrivial W] :
    ¬ (0 : AssocHermitianForm E W).IsNondegenerate := by
  intro hnd
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact hw (hnd w fun _ ↦ rfl)

end Basic

/-- The canonical self-hermitian form $h(u, v) = u \bar{v}$ on any unital associative ring `E`
with involution, viewed as a rank-1 free left `E`-module. -/
def selfForm (E : Type*) [Ring E] [StarRing E] : AssocHermitianForm E E where
  toFun u v := u * star v
  map_add_left' u₁ u₂ v := add_mul u₁ u₂ (star v)
  map_smul_left' e u v := mul_assoc e u (star v)
  star_apply' u v := by rw [star_mul, star_star]

/-- Definition of `AssocHermitianForm.selfForm`. -/
theorem selfForm_def (E : Type*) [Ring E] [StarRing E] (u v : E) :
    selfForm E u v = u * star v := rfl

/-- Pointwise evaluation of `AssocHermitianForm.selfForm`. -/
@[simp, grind =] theorem selfForm_apply {E : Type*} [Ring E] [StarRing E] (u v : E) :
    selfForm E u v = u * star v := rfl

/-- The canonical form `selfForm E` is nondegenerate on every unital associative ring `E` with
involution. -/
theorem selfForm_isNondegenerate (E : Type*) [Ring E] [StarRing E] :
    (selfForm E).IsNondegenerate := fun w hw ↦ by
  simpa only [selfForm_apply, star_one, mul_one] using hw 1

end AssocHermitianForm

/-! ### 3. General noncommutative Hermitian algebra `HermitianAlgebra h` -/

/-- **Allison's general Hermitian algebra** $A(E, W, h) = E \oplus W$ over an arbitrary (not
necessarily commutative) associative unital ring `E` with involution `star` and `E`-valued
hermitian form `h : AssocHermitianForm E W`. Multiplication and involution are given by
$(e_1, w_1)(e_2, w_2) = (e_1 e_2 + h(w_2, w_1),\; e_2 \cdot w_1 + \bar{e}_1 \cdot w_2)$ and
$\overline{(e, w)} = (\bar{e}, w)$. -/
@[ext] structure HermitianAlgebra {E W : Type*} [Ring E] [StarRing E] [AddCommGroup W]
    [Module E W] (h : AssocHermitianForm E W) where
  /-- Scalar component in the associative ring `E`. -/
  fst : E
  /-- Module component in the left `E`-module `W`. -/
  snd : W

namespace HermitianAlgebra

section RingStructure

variable {E W : Type*} [Ring E] [StarRing E] [AddCommGroup W] [Module E W]
  {h : AssocHermitianForm E W}

/-- Zero element `(0, 0)` of `HermitianAlgebra h`. -/
instance instZero : Zero (HermitianAlgebra h) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity `(1, 0)` of `HermitianAlgebra h`. -/
instance instOne : One (HermitianAlgebra h) := ⟨⟨1, 0⟩⟩

/-- Componentwise addition on `HermitianAlgebra h`. -/
instance instAdd : Add (HermitianAlgebra h) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise negation on `HermitianAlgebra h`. -/
instance instNeg : Neg (HermitianAlgebra h) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `HermitianAlgebra h`. -/
instance instSub : Sub (HermitianAlgebra h) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Componentwise scalar action on `HermitianAlgebra h`. -/
instance instSMul {S : Type*} [SMul S E] [SMul S W] : SMul S (HermitianAlgebra h) :=
  ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩

/-- Noncommutative Hermitian algebra product
$(e_1, w_1)(e_2, w_2) = (e_1 e_2 + h(w_2, w_1),\; e_2 \cdot w_1 + \bar{e}_1 \cdot w_2)$. -/
instance instMul : Mul (HermitianAlgebra h) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + h y.snd x.snd, y.fst • x.snd + star x.fst • y.snd⟩⟩

/-- Involution $\overline{(e, w)} = (\bar{e}, w)$ on `HermitianAlgebra h`. -/
instance instStar : Star (HermitianAlgebra h) := ⟨fun x ↦ ⟨star x.fst, x.snd⟩⟩

/-- First coordinate of `0 : HermitianAlgebra h`. -/
@[simp, grind =] theorem zero_fst : (0 : HermitianAlgebra h).fst = 0 := rfl

/-- Second coordinate of `0 : HermitianAlgebra h`. -/
@[simp, grind =] theorem zero_snd : (0 : HermitianAlgebra h).snd = 0 := rfl

/-- First coordinate of `1 : HermitianAlgebra h`. -/
@[simp, grind =] theorem one_fst : (1 : HermitianAlgebra h).fst = 1 := rfl

/-- Second coordinate of `1 : HermitianAlgebra h`. -/
@[simp, grind =] theorem one_snd : (1 : HermitianAlgebra h).snd = 0 := rfl

/-- First coordinate of a sum in `HermitianAlgebra h`. -/
@[simp, grind =] theorem add_fst (x y : HermitianAlgebra h) : (x + y).fst = x.fst + y.fst := rfl

/-- Second coordinate of a sum in `HermitianAlgebra h`. -/
@[simp, grind =] theorem add_snd (x y : HermitianAlgebra h) : (x + y).snd = x.snd + y.snd := rfl

/-- First coordinate of a negation in `HermitianAlgebra h`. -/
@[simp, grind =] theorem neg_fst (x : HermitianAlgebra h) : (-x).fst = -x.fst := rfl

/-- Second coordinate of a negation in `HermitianAlgebra h`. -/
@[simp, grind =] theorem neg_snd (x : HermitianAlgebra h) : (-x).snd = -x.snd := rfl

/-- First coordinate of a difference in `HermitianAlgebra h`. -/
@[simp, grind =] theorem sub_fst (x y : HermitianAlgebra h) : (x - y).fst = x.fst - y.fst := rfl

/-- Second coordinate of a difference in `HermitianAlgebra h`. -/
@[simp, grind =] theorem sub_snd (x y : HermitianAlgebra h) : (x - y).snd = x.snd - y.snd := rfl

/-- First coordinate of a scalar multiple in `HermitianAlgebra h`. -/
@[simp, grind =] theorem smul_fst {S : Type*} [SMul S E] [SMul S W] (s : S)
    (x : HermitianAlgebra h) : (s • x).fst = s • x.fst := rfl

/-- Second coordinate of a scalar multiple in `HermitianAlgebra h`. -/
@[simp, grind =] theorem smul_snd {S : Type*} [SMul S E] [SMul S W] (s : S)
    (x : HermitianAlgebra h) : (s • x).snd = s • x.snd := rfl

/-- First coordinate of a product in `HermitianAlgebra h`. -/
@[simp, grind =] theorem mul_fst (x y : HermitianAlgebra h) :
    (x * y).fst = x.fst * y.fst + h y.snd x.snd := rfl

/-- Second coordinate of a product in `HermitianAlgebra h`. -/
@[simp, grind =] theorem mul_snd (x y : HermitianAlgebra h) :
    (x * y).snd = y.fst • x.snd + star x.fst • y.snd := rfl

/-- First coordinate of `star x` in `HermitianAlgebra h`. -/
@[simp, grind =] theorem star_fst (x : HermitianAlgebra h) : (star x).fst = star x.fst := rfl

/-- Second coordinate of `star x` in `HermitianAlgebra h` is unchanged. -/
@[simp, grind =] theorem star_snd (x : HermitianAlgebra h) : (star x).snd = x.snd := rfl

/-- Componentwise additive commutative group structure on `HermitianAlgebra h`. -/
instance instAddCommGroup : AddCommGroup (HermitianAlgebra h) :=
  Function.Injective.addCommGroup (fun x : HermitianAlgebra h ↦ (x.fst, x.snd))
    (fun _ _ hxy ↦ HermitianAlgebra.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unital nonassociative ring structure on `HermitianAlgebra h`. -/
instance instNonAssocRing : NonAssocRing (HermitianAlgebra h) where
  left_distrib x y z := HermitianAlgebra.ext
    (by simp only [mul_fst, add_fst, add_snd, mul_add, h.map_add_left]; abel)
    (by simp only [mul_snd, add_fst, add_snd, add_smul, smul_add]; abel)
  right_distrib x y z := HermitianAlgebra.ext
    (by simp only [mul_fst, add_fst, add_snd, add_mul, h.map_add_right]; abel)
    (by simp only [mul_snd, add_fst, add_snd, star_add, add_smul, smul_add]; abel)
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

/-- `StarRing` involution structure on `HermitianAlgebra h` for arbitrary noncommutative `E`. -/
instance instStarRing : StarRing (HermitianAlgebra h) where
  star_involutive x := HermitianAlgebra.ext (star_star x.fst) rfl
  star_mul x y := HermitianAlgebra.ext
    (by simp only [star_fst, star_snd, mul_fst, star_add, star_mul, h.star_apply])
    (by simp only [star_snd, mul_snd, star_fst, star_star]; exact add_comm _ _)
  star_add x y := HermitianAlgebra.ext (star_add x.fst y.fst) rfl

/-- `HermitianAlgebra h` is nontrivial whenever `E` is nontrivial. -/
instance instNontrivialOfLeft [Nontrivial E] : Nontrivial (HermitianAlgebra h) :=
  ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg fst h01)⟩⟩

/-- `HermitianAlgebra h` is nontrivial whenever `W` is nontrivial. -/
instance (priority := 100) instNontrivialOfRight [Nontrivial W] :
    Nontrivial (HermitianAlgebra h) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact ⟨⟨⟨0, 0⟩, ⟨0, w⟩, fun h0 ↦ hw (congrArg snd h0).symm⟩⟩

end RingStructure

section LinearAndAlgebraStructure

variable (R : Type*) {E W : Type*} [Ring E] [StarRing E] [AddCommGroup W] [Module E W]
  {h : AssocHermitianForm E W}

/-- `R`-linearity of `star` on `HermitianAlgebra h` when `star` on `E` is `R`-linear. -/
instance instIsLinearStar [SMul R E] [SMul R W] [IsLinearStar R E] :
    IsLinearStar R (HermitianAlgebra h) where
  star_smul r x := HermitianAlgebra.ext (star_smul r x.fst) rfl

/-- Componentwise `R`-module structure on `HermitianAlgebra h`. -/
instance instModule [Semiring R] [Module R E] [Module R W] : Module R (HermitianAlgebra h) :=
  Function.Injective.module R ⟨⟨fun x ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ hxy ↦ HermitianAlgebra.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
    (fun _ _ ↦ rfl)

/-- Left scalar tower compatibility $(r \cdot x) y = r \cdot (x y)$ on `HermitianAlgebra h`. -/
instance instIsScalarTower [Semiring R] [Module R E] [IsScalarTower R E E] [IsLinearStar R E]
    [Module R W] [IsScalarTower R E W] [SMulCommClass R E W] :
    IsScalarTower R (HermitianAlgebra h) (HermitianAlgebra h) where
  smul_assoc r x y := HermitianAlgebra.ext
    (by simp only [smul_eq_mul, mul_fst, smul_fst, smul_snd, smul_mul_assoc,
          h.map_smul_right_base, smul_add])
    (by simp only [smul_eq_mul, mul_snd, smul_fst, smul_snd, IsLinearStar.star_smul, smul_assoc,
          ← smul_comm r y.fst x.snd, smul_add])

/-- Right scalar commutativity $x (r \cdot y) = r \cdot (x y)$ on `HermitianAlgebra h`. -/
instance instSMulCommClass [Semiring R] [Module R E] [IsScalarTower R E E] [SMulCommClass R E E]
    [Module R W] [IsScalarTower R E W] [SMulCommClass R E W] :
    SMulCommClass R (HermitianAlgebra h) (HermitianAlgebra h) where
  smul_comm r x y := HermitianAlgebra.ext
    (by simp only [smul_eq_mul, mul_fst, smul_fst, smul_snd, mul_smul_comm,
          h.map_smul_left_base, smul_add])
    (by simp only [smul_eq_mul, mul_snd, smul_fst, smul_snd, smul_assoc,
          ← smul_comm r (star x.fst) y.snd, smul_add])

variable [Semiring R] [Module R E] [Module R W]

/-- Canonical `R`-linear embedding $e \mapsto (e, 0)$ of `E` into `HermitianAlgebra h`. -/
def inl (h : AssocHermitianForm E W) : E →ₗ[R] HermitianAlgebra h where
  toFun e := ⟨e, 0⟩
  map_add' _ _ := HermitianAlgebra.ext rfl (add_zero 0).symm
  map_smul' _ _ := HermitianAlgebra.ext rfl (smul_zero _).symm

/-- Definitional characterization of `HermitianAlgebra.inl`. -/
theorem inl_def (h : AssocHermitianForm E W) (e : E) : inl R h e = ⟨e, 0⟩ := rfl

/-- First coordinate of `inl R h e`. -/
@[simp, grind =] theorem inl_fst (e : E) : (inl R h e).fst = e := rfl

/-- Second coordinate of `inl R h e`. -/
@[simp, grind =] theorem inl_snd (e : E) : (inl R h e).snd = 0 := rfl

/-- Canonical `R`-linear embedding $w \mapsto (0, w)$ of `W` into `HermitianAlgebra h`. -/
def inr (h : AssocHermitianForm E W) : W →ₗ[R] HermitianAlgebra h where
  toFun w := ⟨0, w⟩
  map_add' _ _ := HermitianAlgebra.ext (add_zero 0).symm rfl
  map_smul' _ _ := HermitianAlgebra.ext (smul_zero _).symm rfl

/-- Definitional characterization of `HermitianAlgebra.inr`. -/
theorem inr_def (h : AssocHermitianForm E W) (w : W) : inr R h w = ⟨0, w⟩ := rfl

/-- First coordinate of `inr R h w`. -/
@[simp, grind =] theorem inr_fst (w : W) : (inr R h w).fst = 0 := rfl

/-- Second coordinate of `inr R h w`. -/
@[simp, grind =] theorem inr_snd (w : W) : (inr R h w).snd = w := rfl

/-- Injectivity of `HermitianAlgebra.inl`. -/
@[simp, grind =] theorem inl_inj {e₁ e₂ : E} : inl R h e₁ = inl R h e₂ ↔ e₁ = e₂ :=
  ⟨fun he ↦ congrArg fst he, fun he ↦ by rw [he]⟩

/-- Injectivity of `HermitianAlgebra.inr`. -/
@[simp, grind =] theorem inr_inj {w₁ w₂ : W} : inr R h w₁ = inr R h w₂ ↔ w₁ = w₂ :=
  ⟨fun hw ↦ congrArg snd hw, fun hw ↦ by rw [hw]⟩

/-- Direct-sum decomposition of an element of `HermitianAlgebra h` via `inl` and `inr`. -/
@[simp, grind =] theorem inl_add_inr (x : HermitianAlgebra h) :
    inl R h x.fst + inr R h x.snd = x :=
  HermitianAlgebra.ext (add_zero x.fst) (zero_add x.snd)

/-- `inl` sends `1 : E` to `1 : HermitianAlgebra h`. -/
@[simp, grind =] theorem inl_one : inl R h 1 = 1 := rfl

/-- Involution on the `E`-summand: $\overline{\mathrm{inl}(e)} = \mathrm{inl}(\bar{e})$. -/
@[simp, grind =] theorem star_inl (e : E) : star (inl R h e) = inl R h (star e) := rfl

/-- Involution on the `W`-summand fixes every element: $\overline{\mathrm{inr}(w)} =
\mathrm{inr}(w)$. -/
@[simp, grind =] theorem star_inr (w : W) : star (inr R h w) = inr R h w := by
  ext <;> simp

/-- Product of two `E`-summand elements inside `HermitianAlgebra h`. -/
@[simp, grind =] theorem inl_mul_inl (e₁ e₂ : E) :
    inl R h e₁ * inl R h e₂ = inl R h (e₁ * e₂) := by
  ext <;> simp

/-- Product of an `E`-summand element on the left with a `W`-summand element on the right. -/
@[simp, grind =] theorem inl_mul_inr (e : E) (w : W) :
    inl R h e * inr R h w = inr R h (star e • w) := by
  ext <;> simp

/-- Product of a `W`-summand element on the left with an `E`-summand element on the right. -/
@[simp, grind =] theorem inr_mul_inl (w : W) (e : E) :
    inr R h w * inl R h e = inr R h (e • w) := by
  ext <;> simp

/-- Product of two `W`-summand elements inside `HermitianAlgebra h`. -/
@[simp, grind =] theorem inr_mul_inr (w₁ w₂ : W) :
    inr R h w₁ * inr R h w₂ = inl R h (h w₂ w₁) := by
  ext <;> simp

end LinearAndAlgebraStructure

/-! ### 4. Allison operators and the structurable identity for noncommutative `E` -/

section StructurableIdentity

variable (R : Type*) {E W : Type*} [CommRing R] [Ring E] [StarRing E] [AddCommGroup W]
  [Module E W] [Module R E] [IsScalarTower R E E] [SMulCommClass R E E] [IsLinearStar R E]
  [Module R W] [IsScalarTower R E W] [SMulCommClass R E W] {h : AssocHermitianForm E W}

/-- Explicit `E`-coordinate formula for Allison's triple operator $V_{x, y}(z)$ on
`HermitianAlgebra h` (without assuming commutativity of `E`). -/
theorem tripleOp_fst (x y z : HermitianAlgebra h) :
    (tripleOp R x y z).fst =
      x.fst * star y.fst * z.fst + z.fst * star y.fst * x.fst - z.fst * star x.fst * y.fst +
        h x.snd y.snd * z.fst + h z.snd x.snd * y.fst + h z.snd y.snd * x.fst := by
  simp only [tripleOp_apply, sub_fst, add_fst, mul_fst, mul_snd, star_fst,
    star_snd, h.map_add_right, h.map_smul_right, star_star, add_mul]
  abel

/-- Explicit `W`-coordinate formula for Allison's triple operator $V_{x, y}(z)$ on
`HermitianAlgebra h` (without assuming commutativity of `E`). -/
theorem tripleOp_snd (x y z : HermitianAlgebra h) :
    (tripleOp R x y z).snd =
      (x.fst * star y.fst + h x.snd y.snd) • z.snd +
        (z.fst * star y.fst + h z.snd y.snd) • x.snd +
        (z.fst * star x.fst - h z.snd x.snd) • y.snd := by
  simp only [tripleOp_apply, sub_snd, add_snd, mul_snd, mul_fst, star_fst,
    star_snd, star_add, star_mul, star_star, h.star_apply, smul_add, add_smul, sub_smul, smul_smul]
  abel

/-- Explicit `E`-coordinate formula for $T_x(z) = V_{x, 1}(z)$ on `HermitianAlgebra h`. -/
theorem leftOp_fst (x z : HermitianAlgebra h) :
    (leftOp R x z).fst =
      x.fst * z.fst + z.fst * x.fst - z.fst * star x.fst + h z.snd x.snd := by
  simp only [leftOp_def, tripleOp_fst, one_fst, one_snd, star_one, mul_one,
    h.map_zero_right, zero_mul, add_zero]

/-- Explicit `W`-coordinate formula for $T_x(z) = V_{x, 1}(z)$ on `HermitianAlgebra h`. -/
theorem leftOp_snd (x z : HermitianAlgebra h) :
    (leftOp R x z).snd = x.fst • z.snd + z.fst • x.snd := by
  simp only [leftOp_def, tripleOp_snd, one_fst, one_snd, star_one, mul_one,
    h.map_zero_right, add_zero, smul_zero]

private lemma lie_leftOp_tripleOp_inl (x y : HermitianAlgebra h) (d : E) :
    ⁅leftOp R (inl R h d), tripleOp R x y⁆ =
      tripleOp R (leftOp R (inl R h d) x) y - tripleOp R x (leftOp R (star (inl R h d)) y) := by
  ext ⟨c, w⟩
  · simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, sub_fst, leftOp_fst,
      leftOp_snd, tripleOp_fst, star_inl, inl_fst, inl_snd, smul_zero, add_zero,
      h.map_zero_right, h.map_smul_left, h.map_smul_right, star_add, star_sub,
      star_mul, star_star, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel
  · simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, sub_snd, leftOp_fst,
      leftOp_snd, tripleOp_snd, star_inl, inl_fst, inl_snd, smul_zero, add_zero,
      h.map_zero_right, h.map_smul_left, h.map_smul_right, star_add, star_sub,
      star_mul, star_star, smul_add, smul_sub, add_smul, sub_smul, smul_smul,
      mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel

private lemma lie_leftOp_tripleOp_inr (x y : HermitianAlgebra h) (r : W) :
    ⁅leftOp R (inr R h r), tripleOp R x y⁆ =
      tripleOp R (leftOp R (inr R h r) x) y - tripleOp R x (leftOp R (star (inr R h r)) y) := by
  ext ⟨c, w⟩
  · simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, sub_fst, leftOp_fst,
      leftOp_snd, tripleOp_fst, tripleOp_snd, star_inr, inr_fst, inr_snd, zero_mul, mul_zero,
      star_zero, sub_zero, zero_add, zero_smul, h.star_apply, h.map_add_left,
      h.map_smul_left, h.map_smul_right, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel
  · simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, sub_snd, leftOp_fst,
      leftOp_snd, tripleOp_fst, tripleOp_snd, star_inr, inr_fst, inr_snd, zero_mul, mul_zero,
      star_zero, sub_zero, zero_add, zero_smul, h.star_apply,
      h.map_smul_left, h.map_smul_right, smul_add, smul_sub, add_smul, sub_smul, smul_smul,
      add_mul, sub_mul, mul_assoc]
    abel

/-- **Allison's general Hermitian structurability theorem**: for any associative unital ring `E`
with `R`-linear involution `star` (not necessarily commutative!) and `E`-valued hermitian form
`h : AssocHermitianForm E W`, the algebra `HermitianAlgebra h` is structurable over `R`. -/
instance instIsStructurable : IsStructurable R (HermitianAlgebra h) where
  lie_leftOp_tripleOp x y z := by
    rw [← inl_add_inr R z, leftOp_add, star_add, leftOp_add, LinearMap.add_apply,
      LinearMap.add_apply, tripleOp_add_left, tripleOp_add_right]
    have hlie : ⁅leftOp R (inl R h z.fst) + leftOp R (inr R h z.snd), tripleOp R x y⁆ =
        ⁅leftOp R (inl R h z.fst), tripleOp R x y⁆ +
          ⁅leftOp R (inr R h z.snd), tripleOp R x y⁆ := by
      simp only [Ring.lie_def, add_mul, mul_add]; abel
    rw [hlie, lie_leftOp_tripleOp_inl R x y z.fst, lie_leftOp_tripleOp_inr R x y z.snd]
    abel

end StructurableIdentity

end HermitianAlgebra

/-! ### 5. Canonical bridge to `HermitianStructurable` over commutative rings -/

section CommutativeBridge

variable {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]

/-- View a commutative-base `HermitianForm E W` as an `AssocHermitianForm E W`. -/
def HermitianForm.toAssocHermitianForm (h : HermitianForm E W) : AssocHermitianForm E W where
  toFun := h.toFun
  map_add_left' := h.add_left'
  map_smul_left' := h.smul_left'
  star_apply' := h.conj_symm'

/-- Definitional equality for `HermitianForm.toAssocHermitianForm`. -/
theorem HermitianForm.toAssocHermitianForm_def (h : HermitianForm E W) (u v : W) :
    HermitianForm.toAssocHermitianForm h u v = h u v := rfl

/-- Pointwise evaluation of `HermitianForm.toAssocHermitianForm`. -/
@[simp, grind =] theorem HermitianForm.toAssocHermitianForm_apply (h : HermitianForm E W)
    (u v : W) : HermitianForm.toAssocHermitianForm h u v = h u v := rfl

/-- View an `AssocHermitianForm E W` over a commutative ring `E` as a `HermitianForm E W`. -/
def AssocHermitianForm.toHermitianForm (h : AssocHermitianForm E W) : HermitianForm E W where
  toFun := h.toFun
  add_left' := h.map_add_left'
  smul_left' := h.map_smul_left'
  conj_symm' := h.star_apply'

/-- Definitional equality for `AssocHermitianForm.toHermitianForm`. -/
theorem AssocHermitianForm.toHermitianForm_def (h : AssocHermitianForm E W) (u v : W) :
    h.toHermitianForm u v = h u v := rfl

/-- Pointwise evaluation of `AssocHermitianForm.toHermitianForm`. -/
@[simp, grind =] theorem AssocHermitianForm.toHermitianForm_apply (h : AssocHermitianForm E W)
    (u v : W) : h.toHermitianForm u v = h u v := rfl

/-- Round-trip identity `toHermitianForm ∘ toAssocHermitianForm = id`. -/
@[simp] theorem HermitianForm.toHermitianForm_toAssocHermitianForm (h : HermitianForm E W) :
    (HermitianForm.toAssocHermitianForm h).toHermitianForm = h := by
  ext u v; rfl

/-- Round-trip identity `toAssocHermitianForm ∘ toHermitianForm = id`. -/
@[simp] theorem AssocHermitianForm.toAssocHermitianForm_toHermitianForm
    (h : AssocHermitianForm E W) :
    HermitianForm.toAssocHermitianForm h.toHermitianForm = h := by
  ext u v; rfl

/-- Over a commutative ring `E`, the map $(a, u) \mapsto (\bar{a}, u)$ is a ring isomorphism
between `HermitianStructurable h` and `HermitianAlgebra h.toAssocHermitianForm`. -/
def HermitianStructurable.toHermitianAlgebraRingEquiv (h : HermitianForm E W) :
    HermitianStructurable h ≃+* HermitianAlgebra (HermitianForm.toAssocHermitianForm h) where
  toFun x := ⟨star x.scalar, x.vec⟩
  invFun y := ⟨star y.fst, y.snd⟩
  left_inv x := HermitianStructurable.ext (star_star x.scalar) rfl
  right_inv y := HermitianAlgebra.ext (star_star y.fst) rfl
  map_mul' x y := HermitianAlgebra.ext
    (by simp only [HermitianStructurable.mul_scalar, HermitianAlgebra.mul_fst, star_add,
          star_mul', h.conj_symm, HermitianForm.toAssocHermitianForm_apply])
    (by simp only [HermitianStructurable.mul_vec, HermitianAlgebra.mul_snd, star_star])
  map_add' x y := HermitianAlgebra.ext (star_add x.scalar y.scalar) rfl

/-- Definitional formula for `HermitianStructurable.toHermitianAlgebraRingEquiv`. -/
theorem HermitianStructurable.toHermitianAlgebraRingEquiv_def (h : HermitianForm E W)
    (x : HermitianStructurable h) :
    HermitianStructurable.toHermitianAlgebraRingEquiv h x = ⟨star x.scalar, x.vec⟩ := rfl

/-- First coordinate of `toHermitianAlgebraRingEquiv h x`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraRingEquiv_fst
    (h : HermitianForm E W) (x : HermitianStructurable h) :
    (HermitianStructurable.toHermitianAlgebraRingEquiv h x).fst = star x.scalar := rfl

/-- Second coordinate of `toHermitianAlgebraRingEquiv h x`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraRingEquiv_snd
    (h : HermitianForm E W) (x : HermitianStructurable h) :
    (HermitianStructurable.toHermitianAlgebraRingEquiv h x).snd = x.vec := rfl

/-- Scalar coordinate of the inverse of `toHermitianAlgebraRingEquiv`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraRingEquiv_symm_scalar
    (h : HermitianForm E W) (y : HermitianAlgebra (HermitianForm.toAssocHermitianForm h)) :
    ((HermitianStructurable.toHermitianAlgebraRingEquiv h).symm y).scalar = star y.fst := rfl

/-- Vector coordinate of the inverse of `toHermitianAlgebraRingEquiv`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraRingEquiv_symm_vec
    (h : HermitianForm E W) (y : HermitianAlgebra (HermitianForm.toAssocHermitianForm h)) :
    ((HermitianStructurable.toHermitianAlgebraRingEquiv h).symm y).vec = y.snd := rfl

/-- `toHermitianAlgebraRingEquiv` preserves `star`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraRingEquiv_star
    (h : HermitianForm E W) (x : HermitianStructurable h) :
    HermitianStructurable.toHermitianAlgebraRingEquiv h (star x) =
      star (HermitianStructurable.toHermitianAlgebraRingEquiv h x) := rfl

/-- Over a commutative ring `E` with an `R`-linear involution `star`, $(a, u) \mapsto (\bar{a}, u)$
is an `R`-linear equivalence
`HermitianStructurable h ≃ₗ[R] HermitianAlgebra h.toAssocHermitianForm`
preserving `1`, multiplication, and `star`. -/
def HermitianStructurable.toHermitianAlgebraLinearEquiv (R : Type*) [CommRing R] [Algebra R E]
    [IsLinearStar R E] [Module R W] (h : HermitianForm E W) :
    HermitianStructurable h ≃ₗ[R] HermitianAlgebra (HermitianForm.toAssocHermitianForm h) where
  toFun x := ⟨star x.scalar, x.vec⟩
  invFun y := ⟨star y.fst, y.snd⟩
  left_inv x := HermitianStructurable.ext (star_star x.scalar) rfl
  right_inv y := HermitianAlgebra.ext (star_star y.fst) rfl
  map_add' x y := HermitianAlgebra.ext (star_add x.scalar y.scalar) rfl
  map_smul' r x := HermitianAlgebra.ext (star_smul r x.scalar) rfl

/-- Definitional formula for `toHermitianAlgebraLinearEquiv`. -/
theorem HermitianStructurable.toHermitianAlgebraLinearEquiv_def (R : Type*) [CommRing R]
    [Algebra R E] [IsLinearStar R E] [Module R W] (h : HermitianForm E W)
    (x : HermitianStructurable h) :
    HermitianStructurable.toHermitianAlgebraLinearEquiv R h x = ⟨star x.scalar, x.vec⟩ := rfl

/-- First coordinate of `toHermitianAlgebraLinearEquiv R h x`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraLinearEquiv_fst (R : Type*)
    [CommRing R] [Algebra R E] [IsLinearStar R E] [Module R W]
    (h : HermitianForm E W) (x : HermitianStructurable h) :
    (HermitianStructurable.toHermitianAlgebraLinearEquiv R h x).fst = star x.scalar := rfl

/-- Second coordinate of `toHermitianAlgebraLinearEquiv R h x`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraLinearEquiv_snd (R : Type*)
    [CommRing R] [Algebra R E] [IsLinearStar R E] [Module R W]
    (h : HermitianForm E W) (x : HermitianStructurable h) :
    (HermitianStructurable.toHermitianAlgebraLinearEquiv R h x).snd = x.vec := rfl

/-- `toHermitianAlgebraLinearEquiv` preserves `1`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraLinearEquiv_one (R : Type*)
    [CommRing R] [Algebra R E] [IsLinearStar R E] [Module R W]
    (h : HermitianForm E W) :
    HermitianStructurable.toHermitianAlgebraLinearEquiv R h 1 = 1 :=
  HermitianAlgebra.ext (star_one E) rfl

/-- `toHermitianAlgebraLinearEquiv` preserves multiplication. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraLinearEquiv_mul (R : Type*)
    [CommRing R] [Algebra R E] [IsLinearStar R E] [Module R W]
    (h : HermitianForm E W) (x y : HermitianStructurable h) :
    HermitianStructurable.toHermitianAlgebraLinearEquiv R h (x * y) =
      HermitianStructurable.toHermitianAlgebraLinearEquiv R h x *
        HermitianStructurable.toHermitianAlgebraLinearEquiv R h y :=
  (HermitianStructurable.toHermitianAlgebraRingEquiv h).map_mul x y

/-- `toHermitianAlgebraLinearEquiv` preserves `star`. -/
@[simp, grind =] theorem HermitianStructurable.toHermitianAlgebraLinearEquiv_star (R : Type*)
    [CommRing R] [Algebra R E] [IsLinearStar R E] [Module R W]
    (h : HermitianForm E W) (x : HermitianStructurable h) :
    HermitianStructurable.toHermitianAlgebraLinearEquiv R h (star x) =
      star (HermitianStructurable.toHermitianAlgebraLinearEquiv R h x) := rfl

end CommutativeBridge

/-! ### 6. Concrete noncommutative matrix witness and degenerate negative witness -/

section ConcreteWitnesses

/-- The canonical form $h(u, v) = u v^{\mathsf{T}}$ on $M_2(\mathbb{Q})$ is nondegenerate. -/
theorem isNondegenerate_selfForm_matrixRat2 :
    (AssocHermitianForm.selfForm (Matrix (Fin 2) (Fin 2) ℚ)).IsNondegenerate :=
  AssocHermitianForm.selfForm_isNondegenerate (Matrix (Fin 2) (Fin 2) ℚ)

/-- Multiplication in $M_2(\mathbb{Q})$ is genuinely noncommutative. -/
theorem not_commutative_matrixRat2 :
    ¬ Std.Commutative
      ((· * ·) : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ → _) := by
  intro hcomm
  let a : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h := congrFun (congrFun (hcomm.comm a b) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, a, b] at h
  norm_num at h

/-- $M_2(\mathbb{Q})$ is a simple ring (positive simplicity witness for the base ring `E`). -/
theorem isSimpleRing_matrixRat2 : IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  inferInstance

/-- The Hermitian algebra built from $M_2(\mathbb{Q})$ with its transpose involution and canonical
form $h(u, v) = u v^{\mathsf{T}}$ is structurable over $\mathbb{Q}$. -/
theorem isStructurable_hermitianAlgebra_matrixRat2 :
    IsStructurable ℚ
      (HermitianAlgebra (AssocHermitianForm.selfForm (Matrix (Fin 2) (Fin 2) ℚ))) :=
  inferInstance

/-- Negative witness: the zero hermitian form on $\mathbb{Q}$ is not nondegenerate. -/
theorem not_isNondegenerate_zero_rat : ¬ (0 : AssocHermitianForm ℚ ℚ).IsNondegenerate :=
  AssocHermitianForm.not_isNondegenerate_zero

end ConcreteWitnesses

end StructurableAlgebra
