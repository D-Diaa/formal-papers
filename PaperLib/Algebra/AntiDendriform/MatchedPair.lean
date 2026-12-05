module

public import PaperLib.Algebra.AntiDendriform.Representation
public import PaperLib.Algebra.AntiDendriform.AssocMatchedPair
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Tactic.Abel

/-!
# Matched Pairs, Bicrossed Products, and Factorization of Anti-Dendriform Algebras

Matched pairs and bicrossed products of anti-dendriform algebras over a commutative ring `R`,
the induced matched pair of associated associative algebras, unique factorization into
complementary anti-dendriform subalgebras, and nontrivial positive and negative witnesses.

## Main declarations

- `AntiDendriformModule.IsHalfMatchedPair`, `AntiDendriformModule.IsMatchedPair`,
  `AntiDendriformModule.isMatchedPair_def`, `AntiDendriformModule.isMatchedPair_iff`,
  `AntiDendriformModule.isMatchedPair_zero`, `AntiDendriformModule.IsMatchedPair.symm`: matched
  pairs via representations and compatibility families `(M1)`–`(M12)`.
- `AntiDendriformModule.bicrossedSucc`, `AntiDendriformModule.bicrossedPrec`,
  `AntiDendriformModule.bicrossedDot`, `AntiDendriformModule.isMatchedPair_iff_bicrossed`:
  `R`-bilinear bicrossed operations on `A₁ × A₂` and characterization of matched pairs.
- `AntiDendriform.Bicrossed`, `AntiDendriform.Bicrossed.toProdEquiv`,
  `AntiDendriform.Bicrossed.inl`, `AntiDendriform.Bicrossed.inr`,
  `AntiDendriform.Bicrossed.isCompl_range_inl_range_inr`: pure-data bicrossed carrier, instances
  under `[Fact (IsMatchedPair ...)]`, subalgebra embeddings, and complementarity.
- `AntiDendriformTotal.liftTotalEnd`, `AntiDendriformModule.IsMatchedPair.isAssocMatchedPair_dot`,
  `AntiDendriform.Bicrossed.totalAssocBicrossedEquiv`,
  `AntiDendriform.Bicrossed.totalAssocBicrossedHom`,
  `AntiDendriform.Bicrossed.totalAssocBicrossedInv`: induced associative matched pair and
  `R`-linear ring isomorphism with `NonUnitalAlgebra.AssocBicrossed`.
- `AntiDendriform.bicrossedAddEquiv`,
  `AntiDendriform.existsUnique_isMatchedPair_of_isCompl_range`,
  `AntiDendriform.existsUnique_isMatchedPair_of_isCompl_subalgebra`: unique factorization into
  complementary anti-dendriform subalgebras.
- `AntiDendriform.exists_nonzero_isMatchedPair`, `AntiDendriform.exists_not_isMatchedPair`:
  nontrivial positive and negative witnesses over `ℚ`.
-/

@[expose] public section

namespace AntiDendriformModule

open AntiDendriformRing

/-! ### 1. Matched Pairs of Anti-Dendriform Algebras -/

section MatchedPairDefs
variable {R A₁ A₂ : Type*} [CommRing R]
  [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
  [AntiDendriformRing A₂] [AntiDendriformModule R A₂]

/-- Directed compatibility half-system `(M1)`, `(M2)`, `(M3)`, `(M7)`, `(M8)`, `(M9)` valued in
`A₁` for operator families `lSucc₁, ..., rPrec₁` and `lSucc₂, ..., rPrec₂`. -/
def IsHalfMatchedPair (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) : Prop :=
  (∀ x y c, succ x (rSucc₂ c y) + rSucc₂ (lSucc₁ y c) x = -rSucc₂ c (dot x y) ∧
    -rSucc₂ c (dot x y) =
      -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x ∧
    -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x =
      rPrec₂ c (prec x y)) ∧
  (∀ x z b, succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
      -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z ∧
    -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z =
      -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x ∧
    -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x =
      prec (rPrec₂ b x) z + lPrec₂ (lPrec₁ x b) z) ∧
  (∀ y z a, lSucc₂ a (succ y z) =
      -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z ∧
    -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z =
      -lPrec₂ a (dot y z) ∧
    -lPrec₂ a (dot y z) = prec (lPrec₂ a y) z + lPrec₂ (rPrec₁ y a) z) ∧
  (∀ x y c, rPrec₂ c (succ x y) = succ x (rPrec₂ c y) + rSucc₂ (lPrec₁ y c) x) ∧
  (∀ x z b, prec (rSucc₂ b x) z + lPrec₂ (lSucc₁ x b) z =
    succ x (lPrec₂ b z) + rSucc₂ (rPrec₁ z b) x) ∧
  (∀ y z a, prec (lSucc₂ a y) z + lPrec₂ (rSucc₁ y a) z = lSucc₂ a (prec y z))

/-- Definitional formula for `AntiDendriformModule.IsHalfMatchedPair`. -/
theorem isHalfMatchedPair_def
    (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) :
    IsHalfMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ =
      ((∀ x y c, succ x (rSucc₂ c y) + rSucc₂ (lSucc₁ y c) x = -rSucc₂ c (dot x y) ∧
        -rSucc₂ c (dot x y) =
          -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x ∧
        -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x =
          rPrec₂ c (prec x y)) ∧
      (∀ x z b, succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
          -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z ∧
        -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z =
          -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x ∧
        -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x =
          prec (rPrec₂ b x) z + lPrec₂ (lPrec₁ x b) z) ∧
      (∀ y z a, lSucc₂ a (succ y z) =
          -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z ∧
        -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z =
          -lPrec₂ a (dot y z) ∧
        -lPrec₂ a (dot y z) = prec (lPrec₂ a y) z + lPrec₂ (rPrec₁ y a) z) ∧
      (∀ x y c, rPrec₂ c (succ x y) = succ x (rPrec₂ c y) + rSucc₂ (lPrec₁ y c) x) ∧
      (∀ x z b, prec (rSucc₂ b x) z + lPrec₂ (lSucc₁ x b) z =
        succ x (lPrec₂ b z) + rSucc₂ (rPrec₁ z b) x) ∧
      (∀ y z a, prec (lSucc₂ a y) z + lPrec₂ (rSucc₁ y a) z = lSucc₂ a (prec y z))) := rfl

/-- Two anti-dendriform `R`-algebras `A₁` and `A₂` with `R`-linear operator families
`lSucc₁, ..., rPrec₁` and `lSucc₂, ..., rPrec₂` form a *matched pair* if both quadruples
satisfy `IsRepresentation` and all twelve compatibility families `(M1)`–`(M12)` hold. -/
def IsMatchedPair (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) : Prop :=
  IsRepresentation lSucc₁ rSucc₁ lPrec₁ rPrec₁ ∧
  IsRepresentation lSucc₂ rSucc₂ lPrec₂ rPrec₂ ∧
  IsHalfMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ ∧
  IsHalfMatchedPair lSucc₂ rSucc₂ lPrec₂ rPrec₂ lSucc₁ rSucc₁ lPrec₁ rPrec₁

/-- Definitional formula for `AntiDendriformModule.IsMatchedPair`. -/
theorem isMatchedPair_def (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) :
    IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ =
      (IsRepresentation lSucc₁ rSucc₁ lPrec₁ rPrec₁ ∧
       IsRepresentation lSucc₂ rSucc₂ lPrec₂ rPrec₂ ∧
       IsHalfMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ ∧
       IsHalfMatchedPair lSucc₂ rSucc₂ lPrec₂ rPrec₂ lSucc₁ rSucc₁ lPrec₁ rPrec₁) := rfl

/-- Explicit twelve-family characterization of `AntiDendriformModule.IsMatchedPair`. -/
@[simp, grind =] theorem isMatchedPair_iff
    {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
    {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁} :
    IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ ↔
      IsRepresentation lSucc₁ rSucc₁ lPrec₁ rPrec₁ ∧ IsRepresentation lSucc₂ rSucc₂ lPrec₂ rPrec₂ ∧
      (∀ x y c, succ x (rSucc₂ c y) + rSucc₂ (lSucc₁ y c) x = -rSucc₂ c (dot x y) ∧
        -rSucc₂ c (dot x y) =
          -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x ∧
        -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x =
          rPrec₂ c (prec x y)) ∧
      (∀ x z b, succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
          -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z ∧
        -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z =
          -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x ∧
        -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x =
          prec (rPrec₂ b x) z + lPrec₂ (lPrec₁ x b) z) ∧
      (∀ y z a, lSucc₂ a (succ y z) =
          -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z ∧
        -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z =
          -lPrec₂ a (dot y z) ∧
        -lPrec₂ a (dot y z) = prec (lPrec₂ a y) z + lPrec₂ (rPrec₁ y a) z) ∧
      (∀ x b c, lSucc₁ x (succ b c) =
          -succ ((lSucc₁ + lPrec₁) x b) c - lSucc₁ ((rSucc₂ + rPrec₂) b x) c ∧
        -succ ((lSucc₁ + lPrec₁) x b) c - lSucc₁ ((rSucc₂ + rPrec₂) b x) c =
          -lPrec₁ x (dot b c) ∧
        -lPrec₁ x (dot b c) = prec (lPrec₁ x b) c + lPrec₁ (rPrec₂ b x) c) ∧
      (∀ y a c, succ a (lSucc₁ y c) + rSucc₁ (rSucc₂ c y) a =
          -succ ((rSucc₁ + rPrec₁) y a) c - lSucc₁ ((lSucc₂ + lPrec₂) a y) c ∧
        -succ ((rSucc₁ + rPrec₁) y a) c - lSucc₁ ((lSucc₂ + lPrec₂) a y) c =
          -prec a ((lSucc₁ + lPrec₁) y c) - rPrec₁ ((rSucc₂ + rPrec₂) c y) a ∧
        -prec a ((lSucc₁ + lPrec₁) y c) - rPrec₁ ((rSucc₂ + rPrec₂) c y) a =
          prec (rPrec₁ y a) c + lPrec₁ (lPrec₂ a y) c) ∧
      (∀ z a b, succ a (rSucc₁ z b) + rSucc₁ (lSucc₂ b z) a = -rSucc₁ z (dot a b) ∧
        -rSucc₁ z (dot a b) =
          -prec a ((rSucc₁ + rPrec₁) z b) - rPrec₁ ((lSucc₂ + lPrec₂) b z) a ∧
        -prec a ((rSucc₁ + rPrec₁) z b) - rPrec₁ ((lSucc₂ + lPrec₂) b z) a =
          rPrec₁ z (prec a b)) ∧
      (∀ x y c, rPrec₂ c (succ x y) = succ x (rPrec₂ c y) + rSucc₂ (lPrec₁ y c) x) ∧
      (∀ x z b, prec (rSucc₂ b x) z + lPrec₂ (lSucc₁ x b) z =
        succ x (lPrec₂ b z) + rSucc₂ (rPrec₁ z b) x) ∧
      (∀ y z a, prec (lSucc₂ a y) z + lPrec₂ (rSucc₁ y a) z = lSucc₂ a (prec y z)) ∧
      (∀ x b c, prec (lSucc₁ x b) c + lPrec₁ (rSucc₂ b x) c = lSucc₁ x (prec b c)) ∧
      (∀ y a c, prec (rSucc₁ y a) c + lPrec₁ (lSucc₂ a y) c =
        succ a (lPrec₁ y c) + rSucc₁ (rPrec₂ c y) a) ∧
      (∀ z a b, rPrec₁ z (succ a b) = succ a (rPrec₁ z b) + rSucc₁ (lPrec₂ b z) a) :=
  ⟨fun ⟨hr₁, hr₂, ⟨m1, m2, m3, m7, m8, m9⟩, ⟨m6, m5, m4, m12, m11, m10⟩⟩ ↦
    ⟨hr₁, hr₂, m1, m2, m3, fun x b c ↦ m4 b c x, fun y a c ↦ m5 a c y,
     fun z a b ↦ m6 a b z, m7, m8, m9, fun x b c ↦ m10 b c x,
     fun y a c ↦ m11 a c y, fun z a b ↦ m12 a b z⟩,
   fun ⟨hr₁, hr₂, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ ↦
    ⟨hr₁, hr₂, ⟨m1, m2, m3, m7, m8, m9⟩,
     ⟨fun a b z ↦ m6 z a b, fun a c y ↦ m5 y a c, fun b c x ↦ m4 x b c,
      fun a b z ↦ m12 z a b, fun a c y ↦ m11 y a c, fun b c x ↦ m10 x b c⟩⟩⟩

/-- Trivial zero actions form a matched pair of anti-dendriform algebras (direct product). -/
theorem isMatchedPair_zero :
    IsMatchedPair (0 : A₁ →ₗ[R] Module.End R A₂) 0 0 0
      (0 : A₂ →ₗ[R] Module.End R A₁) 0 0 0 :=
  ⟨isRepresentation_zero, isRepresentation_zero,
   ⟨fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩,
    fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp⟩,
   ⟨fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩,
    fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp⟩⟩

namespace IsMatchedPair
variable {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
  {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
local notation "MP" =>
  IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂

/-- First representation `(lSucc₁, rSucc₁, lPrec₁, rPrec₁)` of `A₁` on `A₂`. -/
theorem rep₁ (h : MP) : IsRepresentation lSucc₁ rSucc₁ lPrec₁ rPrec₁ := h.1

/-- Second representation `(lSucc₂, rSucc₂, lPrec₂, rPrec₂)` of `A₂` on `A₁`. -/
theorem rep₂ (h : MP) : IsRepresentation lSucc₂ rSucc₂ lPrec₂ rPrec₂ := h.2.1

/-- Compatibility family `(M1)` of an anti-dendriform matched pair. -/
theorem m1 (h : MP) (x y : A₁) (c : A₂) :
    succ x (rSucc₂ c y) + rSucc₂ (lSucc₁ y c) x = -rSucc₂ c (dot x y) ∧
    -rSucc₂ c (dot x y) =
      -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x ∧
    -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x =
      rPrec₂ c (prec x y) := h.2.2.1.1 x y c

/-- Compatibility family `(M2)` of an anti-dendriform matched pair. -/
theorem m2 (h : MP) (x z : A₁) (b : A₂) :
    succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
      -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z ∧
    -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z =
      -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x ∧
    -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x =
      prec (rPrec₂ b x) z + lPrec₂ (lPrec₁ x b) z := h.2.2.1.2.1 x z b

/-- Compatibility family `(M3)` of an anti-dendriform matched pair. -/
theorem m3 (h : MP) (y z : A₁) (a : A₂) :
    lSucc₂ a (succ y z) =
      -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z ∧
    -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z =
      -lPrec₂ a (dot y z) ∧
    -lPrec₂ a (dot y z) = prec (lPrec₂ a y) z + lPrec₂ (rPrec₁ y a) z := h.2.2.1.2.2.1 y z a

/-- Compatibility family `(M4)` of an anti-dendriform matched pair. -/
theorem m4 (h : MP) (x : A₁) (b c : A₂) :
    lSucc₁ x (succ b c) =
      -succ ((lSucc₁ + lPrec₁) x b) c - lSucc₁ ((rSucc₂ + rPrec₂) b x) c ∧
    -succ ((lSucc₁ + lPrec₁) x b) c - lSucc₁ ((rSucc₂ + rPrec₂) b x) c =
      -lPrec₁ x (dot b c) ∧
    -lPrec₁ x (dot b c) = prec (lPrec₁ x b) c + lPrec₁ (rPrec₂ b x) c := h.2.2.2.2.2.1 b c x

/-- Compatibility family `(M5)` of an anti-dendriform matched pair. -/
theorem m5 (h : MP) (y : A₁) (a c : A₂) :
    succ a (lSucc₁ y c) + rSucc₁ (rSucc₂ c y) a =
      -succ ((rSucc₁ + rPrec₁) y a) c - lSucc₁ ((lSucc₂ + lPrec₂) a y) c ∧
    -succ ((rSucc₁ + rPrec₁) y a) c - lSucc₁ ((lSucc₂ + lPrec₂) a y) c =
      -prec a ((lSucc₁ + lPrec₁) y c) - rPrec₁ ((rSucc₂ + rPrec₂) c y) a ∧
    -prec a ((lSucc₁ + lPrec₁) y c) - rPrec₁ ((rSucc₂ + rPrec₂) c y) a =
      prec (rPrec₁ y a) c + lPrec₁ (lPrec₂ a y) c := h.2.2.2.2.1 a c y

/-- Compatibility family `(M6)` of an anti-dendriform matched pair. -/
theorem m6 (h : MP) (z : A₁) (a b : A₂) :
    succ a (rSucc₁ z b) + rSucc₁ (lSucc₂ b z) a = -rSucc₁ z (dot a b) ∧
    -rSucc₁ z (dot a b) =
      -prec a ((rSucc₁ + rPrec₁) z b) - rPrec₁ ((lSucc₂ + lPrec₂) b z) a ∧
    -prec a ((rSucc₁ + rPrec₁) z b) - rPrec₁ ((lSucc₂ + lPrec₂) b z) a =
      rPrec₁ z (prec a b) := h.2.2.2.1 a b z

/-- Compatibility identity `(M7)` of an anti-dendriform matched pair. -/
theorem m7 (h : MP) (x y : A₁) (c : A₂) :
    rPrec₂ c (succ x y) =
      succ x (rPrec₂ c y) + rSucc₂ (lPrec₁ y c) x := h.2.2.1.2.2.2.1 x y c

/-- Compatibility identity `(M8)` of an anti-dendriform matched pair. -/
theorem m8 (h : MP) (x z : A₁) (b : A₂) :
    prec (rSucc₂ b x) z + lPrec₂ (lSucc₁ x b) z =
      succ x (lPrec₂ b z) + rSucc₂ (rPrec₁ z b) x := h.2.2.1.2.2.2.2.1 x z b

/-- Compatibility identity `(M9)` of an anti-dendriform matched pair. -/
theorem m9 (h : MP) (y z : A₁) (a : A₂) :
    prec (lSucc₂ a y) z + lPrec₂ (rSucc₁ y a) z =
      lSucc₂ a (prec y z) := h.2.2.1.2.2.2.2.2 y z a

/-- Compatibility identity `(M10)` of an anti-dendriform matched pair. -/
theorem m10 (h : MP) (x : A₁) (b c : A₂) :
    prec (lSucc₁ x b) c + lPrec₁ (rSucc₂ b x) c =
      lSucc₁ x (prec b c) := h.2.2.2.2.2.2.2.2 b c x

/-- Compatibility identity `(M11)` of an anti-dendriform matched pair. -/
theorem m11 (h : MP) (y : A₁) (a c : A₂) :
    prec (rSucc₁ y a) c + lPrec₁ (lSucc₂ a y) c =
      succ a (lPrec₁ y c) + rSucc₁ (rPrec₂ c y) a := h.2.2.2.2.2.2.2.1 a c y

/-- Compatibility identity `(M12)` of an anti-dendriform matched pair. -/
theorem m12 (h : MP) (z : A₁) (a b : A₂) :
    rPrec₁ z (succ a b) =
      succ a (rPrec₁ z b) + rSucc₁ (lPrec₂ b z) a := h.2.2.2.2.2.2.1 a b z

/-- Symmetry of `IsMatchedPair` swapping `(A₁, lSucc₁, ...)` and `(A₂, lSucc₂, ...)`. -/
theorem symm (h : MP) :
    IsMatchedPair lSucc₂ rSucc₂ lPrec₂ rPrec₂ lSucc₁ rSucc₁ lPrec₁ rPrec₁ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end IsMatchedPair
end MatchedPairDefs

/-! ### 2. Bicrossed Product Operations and Matched Pair Characterization -/

section BicrossedOps
variable {R A₁ A₂ : Type*} [CommRing R]
  [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
  [AntiDendriformRing A₂] [AntiDendriformModule R A₂]

/-- The bicrossed `R`-bilinear `succ` operation on `A₁ × A₂`. -/
def bicrossedSucc (lSucc₁ rSucc₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ : A₂ →ₗ[R] Module.End R A₁) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) :=
  LinearMap.mk₂ R (fun u v ↦ (succ u.1 v.1 + lSucc₂ u.2 v.1 + rSucc₂ v.2 u.1,
      succ u.2 v.2 + lSucc₁ u.1 v.2 + rSucc₁ v.1 u.2))
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add, add_succ, map_add,
      LinearMap.add_apply] <;> abel)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_succ, map_smul,
      LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add, succ_add, map_add,
      LinearMap.add_apply] <;> abel)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, succ_smul, map_smul,
      LinearMap.smul_apply, smul_add])

/-- Definitional formula for `AntiDendriformModule.bicrossedSucc`. -/
theorem bicrossedSucc_def (lSucc₁ rSucc₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ : A₂ →ₗ[R] Module.End R A₁) (x y : A₁) (a b : A₂) :
    bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ (x, a) (y, b) =
      (succ x y + lSucc₂ a y + rSucc₂ b x, succ a b + lSucc₁ x b + rSucc₁ y a) := rfl

@[simp, grind =] theorem bicrossedSucc_apply (lSucc₁ rSucc₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ : A₂ →ₗ[R] Module.End R A₁) (u v : A₁ × A₂) :
    bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u v =
      (succ u.1 v.1 + lSucc₂ u.2 v.1 + rSucc₂ v.2 u.1,
       succ u.2 v.2 + lSucc₁ u.1 v.2 + rSucc₁ v.1 u.2) := rfl

/-- The bicrossed `R`-bilinear `prec` operation on `A₁ × A₂`. -/
def bicrossedPrec (lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) :=
  LinearMap.mk₂ R (fun u v ↦ (prec u.1 v.1 + lPrec₂ u.2 v.1 + rPrec₂ v.2 u.1,
      prec u.2 v.2 + lPrec₁ u.1 v.2 + rPrec₁ v.1 u.2))
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add, add_prec, map_add,
      LinearMap.add_apply] <;> abel)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_prec, map_smul,
      LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add, prec_add, map_add,
      LinearMap.add_apply] <;> abel)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, prec_smul, map_smul,
      LinearMap.smul_apply, smul_add])

/-- Definitional formula for `AntiDendriformModule.bicrossedPrec`. -/
theorem bicrossedPrec_def (lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) (x y : A₁) (a b : A₂) :
    bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ (x, a) (y, b) =
      (prec x y + lPrec₂ a y + rPrec₂ b x, prec a b + lPrec₁ x b + rPrec₁ y a) := rfl

@[simp, grind =] theorem bicrossedPrec_apply (lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) (u v : A₁ × A₂) :
    bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ u v =
      (prec u.1 v.1 + lPrec₂ u.2 v.1 + rPrec₂ v.2 u.1,
       prec u.2 v.2 + lPrec₁ u.1 v.2 + rPrec₁ v.1 u.2) := rfl

/-- Total bicrossed multiplication `bicrossedSucc + bicrossedPrec` on `A₁ × A₂`. -/
def bicrossedDot (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) :=
  bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ +
    bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂

/-- Definitional formula for `AntiDendriformModule.bicrossedDot`. -/
theorem bicrossedDot_def (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) :
    bicrossedDot lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ =
      bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ +
        bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ := rfl

@[simp, grind =] theorem bicrossedDot_apply
    (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) (u v : A₁ × A₂) :
    bicrossedDot lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ u v =
      (dot u.1 v.1 + (lSucc₂ + lPrec₂) u.2 v.1 + (rSucc₂ + rPrec₂) v.2 u.1,
       dot u.2 v.2 + (lSucc₁ + lPrec₁) u.1 v.2 + (rSucc₁ + rPrec₁) v.1 u.2) := by
  ext <;> simp only [bicrossedDot_def, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
    bicrossedSucc_apply, bicrossedPrec_apply, dot_def] <;> abel

end BicrossedOps

private lemma add6_rearrange {M : Type*} [AddCommGroup M] (p l₁ r₁ s l₂ r₂ : M) :
    (p + l₁ + r₁) + (s + l₂ + r₂) = (p + s) + (l₂ + l₁) + (r₂ + r₁) := by abel

section BicrossedFirstComponent
variable {R : Type*} [CommRing R]

private theorem bicrossed_succ_succ_fst {A₁ A₂ : Type*}
    [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
    [AntiDendriformRing A₂] [AntiDendriformModule R A₂]
    {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
    {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
    (h : IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂)
    (u v w : A₁ × A₂) :
    (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w)).1 =
    -(bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂
      (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ u v +
        bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u v) w).1 := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  have hxy : prec x y + succ x y = dot x y := by rw [dot_def, add_comm]
  have hab : prec a b + succ a b = dot a b := by rw [dot_def, add_comm]
  simp only [bicrossedSucc_apply, bicrossedPrec_apply, Prod.fst_add, Prod.snd_add]
  rw [add6_rearrange, add6_rearrange, hxy, hab]
  simp only [add_succ, succ_add, map_add, LinearMap.add_apply]
  rw [← hxy, succ_succ x y z, hxy, (h.m3 y z a).1, h.rep₂.lSucc_lSucc_apply a b z,
    h.rep₂.rSucc_succ_apply b c x, h.rep₂.lSucc_rSucc_apply a c y,
    eq_sub_of_add_eq (h.m1 x y c).1, eq_sub_of_add_eq (h.m2 x z b).1]
  simp only [LinearMap.add_apply, add_succ, map_add]; abel

private theorem bicrossed_succ_eq_neg_prec_dot_fst {A₁ A₂ : Type*}
    [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
    [AntiDendriformRing A₂] [AntiDendriformModule R A₂]
    {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
    {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
    (h : IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂)
    (u v w : A₁ × A₂) :
    (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w)).1 =
    -(bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ u
      (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ v w +
        bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w)).1 := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  have hyz : prec y z + succ y z = dot y z := by rw [dot_def, add_comm]
  have hbc : prec b c + succ b c = dot b c := by rw [dot_def, add_comm]
  have hr1 : lSucc₂ a (lSucc₂ b z) = -lPrec₂ a (lSucc₂ b z + lPrec₂ b z) := by
    rw [h.rep₂.lSucc_lSucc_apply a b z, ← h.rep₂.lPrec_lDot_apply a b z]
  simp only [bicrossedSucc_apply, bicrossedPrec_apply, Prod.fst_add, Prod.snd_add]
  rw [add6_rearrange, add6_rearrange, hyz, hbc]
  simp only [prec_add, succ_add, map_add, LinearMap.add_apply]
  rw [← hyz, succ_eq_neg_prec_dot x y z, hyz, (h.m3 y z a).1.trans (h.m3 y z a).2.1, hr1,
    h.rep₂.rSucc_succ_eq_neg_rPrec_dot_apply b c x,
    h.rep₂.lSucc_rSucc_eq_neg_lPrec_rDot_apply a c y,
    eq_sub_of_add_eq ((h.m1 x y c).1.trans (h.m1 x y c).2.1),
    eq_sub_of_add_eq ((h.m2 x z b).1.trans (h.m2 x z b).2.1)]
  simp only [LinearMap.add_apply, prec_add, map_add]; abel

private theorem bicrossed_prec_prec_fst {A₁ A₂ : Type*}
    [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
    [AntiDendriformRing A₂] [AntiDendriformModule R A₂]
    {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
    {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
    (h : IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂)
    (u v w : A₁ × A₂) :
    (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w)).1 =
    (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂
      (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ u v) w).1 := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  simp only [bicrossedSucc_apply, bicrossedPrec_apply, succ_add, add_prec, map_add,
    LinearMap.add_apply]
  rw [prec_prec x y z, ((h.m3 y z a).1.trans (h.m3 y z a).2.1).trans (h.m3 y z a).2.2,
    h.rep₂.lSucc_lSucc_eq_lPrec_prec_apply a b z, h.rep₂.rSucc_succ_eq_rPrec_rPrec_apply b c x,
    h.rep₂.lSucc_rSucc_eq_rPrec_lPrec_apply a c y,
    eq_sub_of_add_eq (((h.m1 x y c).1.trans (h.m1 x y c).2.1).trans (h.m1 x y c).2.2),
    eq_sub_of_add_eq (((h.m2 x z b).1.trans (h.m2 x z b).2.1).trans (h.m2 x z b).2.2)]; abel

private theorem bicrossed_succ_prec_fst {A₁ A₂ : Type*}
    [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
    [AntiDendriformRing A₂] [AntiDendriformModule R A₂]
    {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
    {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
    (h : IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂)
    (u v w : A₁ × A₂) :
    (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u v) w).1 =
    (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
      (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ v w)).1 := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  simp only [bicrossedSucc_apply, bicrossedPrec_apply, succ_add, add_prec, map_add,
    LinearMap.add_apply]
  rw [succ_prec x y z, h.m7 x y c, h.rep₂.lPrec_succ_apply a b z,
    h.rep₂.rPrec_rSucc_apply b c x, h.rep₂.rPrec_lSucc_apply a c y,
    eq_sub_of_add_eq (h.m8 x z b), eq_sub_of_add_eq (h.m9 y z a)]; abel

private theorem isHalfMatchedPair_of_bicrossed_axioms {A₁ A₂ : Type*}
    [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
    [AntiDendriformRing A₂] [AntiDendriformModule R A₂]
    {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
    {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
    (ha1_1 : ∀ u v w : A₁ × A₂, bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w) =
      -bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂
        (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ u v +
          bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u v) w)
    (ha1_2 : ∀ u v w : A₁ × A₂, bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w) =
      -bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ u
        (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ v w +
          bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w))
    (ha1_3 : ∀ u v w : A₁ × A₂, bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ v w) =
      bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂
        (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ u v) w)
    (ha2 : ∀ u v w : A₁ × A₂, bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂
      (bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u v) w =
      bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂ u
        (bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂ v w)) :
    IsRepresentation lSucc₁ rSucc₁ lPrec₁ rPrec₁ ∧
      IsHalfMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ := by
  have hsemi : IsRepresentation lSucc₁ rSucc₁ lPrec₁ rPrec₁ := by
    rw [isRepresentation_iff_semidirect]
    refine ⟨fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ Prod.ext (succ_succ x y z) ?_,
      fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ Prod.ext (succ_eq_neg_prec_dot x y z) ?_,
      fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ Prod.ext (prec_prec x y z) ?_,
      fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ Prod.ext (succ_prec x y z) ?_⟩
    · have h1 := congrArg Prod.snd (ha1_1 (x, 0) (y, 0) (0, c))
      have h2 := congrArg Prod.snd (ha1_1 (x, 0) (0, b) (z, 0))
      have h3 := congrArg Prod.snd (ha1_1 (0, a) (y, 0) (z, 0))
      simp only [bicrossedSucc_apply, bicrossedPrec_apply, semidirectSucc_apply,
        semidirectPrec_apply, LinearMap.add_apply, Prod.snd_add, Prod.snd_neg, zero_succ,
        succ_zero, zero_prec, prec_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        map_add] at h1 h2 h3 ⊢; rw [h1, h2, h3]; abel
    · have h1 := congrArg Prod.snd (ha1_2 (x, 0) (y, 0) (0, c))
      have h2 := congrArg Prod.snd (ha1_2 (x, 0) (0, b) (z, 0))
      have h3 := congrArg Prod.snd (ha1_2 (0, a) (y, 0) (z, 0))
      simp only [bicrossedSucc_apply, bicrossedPrec_apply, semidirectSucc_apply,
        semidirectPrec_apply, Prod.snd_add, Prod.snd_neg, zero_succ, succ_zero, zero_prec,
        prec_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add, map_add] at h1 h2 h3 ⊢
      rw [h1, h2, h3]; abel
    · have h1 := congrArg Prod.snd (ha1_3 (x, 0) (y, 0) (0, c))
      have h2 := congrArg Prod.snd (ha1_3 (x, 0) (0, b) (z, 0))
      have h3 := congrArg Prod.snd (ha1_3 (0, a) (y, 0) (z, 0))
      simp only [bicrossedSucc_apply, bicrossedPrec_apply, semidirectSucc_apply,
        semidirectPrec_apply, zero_succ, succ_zero, zero_prec, prec_zero, map_zero,
        LinearMap.zero_apply, add_zero, zero_add, map_add] at h1 h2 h3 ⊢; rw [h1, h2, h3]; abel
    · have h1 := congrArg Prod.snd (ha2 (x, 0) (y, 0) (0, c))
      have h2 := congrArg Prod.snd (ha2 (x, 0) (0, b) (z, 0))
      have h3 := congrArg Prod.snd (ha2 (0, a) (y, 0) (z, 0))
      simp only [bicrossedSucc_apply, bicrossedPrec_apply, semidirectSucc_apply,
        semidirectPrec_apply, zero_succ, succ_zero, zero_prec, prec_zero, map_zero,
        LinearMap.zero_apply, add_zero, zero_add, map_add] at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]; abel
  have hf1 (x y z : A₁) (a b c : A₂) := congrArg Prod.fst (ha1_1 (x, a) (y, b) (z, c))
  have hf2 (x y z : A₁) (a b c : A₂) := congrArg Prod.fst (ha1_2 (x, a) (y, b) (z, c))
  have hf3 (x y z : A₁) (a b c : A₂) := congrArg Prod.fst (ha1_3 (x, a) (y, b) (z, c))
  have hf4 (x y z : A₁) (a b c : A₂) := congrArg Prod.fst (ha2 (x, a) (y, b) (z, c))
  refine ⟨hsemi, fun x y c ↦ ?_, fun x z b ↦ ?_, fun y z a ↦ ?_,
    fun x y c ↦ by simpa using hf4 x y 0 0 0 c, fun x z b ↦ by simpa using hf4 x 0 z 0 b 0,
    fun y z a ↦ by simpa using hf4 0 y z a 0 0⟩
  · have e1 : succ x (rSucc₂ c y) + rSucc₂ (lSucc₁ y c) x = -rSucc₂ c (dot x y) := by
      rw [dot_def, ← add_comm (prec x y)]; simpa using hf1 x y 0 0 0 c
    have e2 : succ x (rSucc₂ c y) + rSucc₂ (lSucc₁ y c) x =
        -prec x ((rSucc₂ + rPrec₂) c y) - rPrec₂ ((lSucc₁ + lPrec₁) y c) x := by
      have h0 : succ x (rSucc₂ c y) + rSucc₂ (lSucc₁ y c) x =
          -(prec x (rPrec₂ c y + rSucc₂ c y) + rPrec₂ (lPrec₁ y c + lSucc₁ y c) x) := by
        simpa using hf2 x y 0 0 0 c
      rw [h0]; simp only [LinearMap.add_apply, prec_add, map_add]; abel
    exact ⟨e1, e1.symm.trans e2, e2.symm.trans (by simpa using hf3 x y 0 0 0 c)⟩
  · have e1 : succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
        -succ ((rSucc₂ + rPrec₂) b x) z - lSucc₂ ((lSucc₁ + lPrec₁) x b) z := by
      have h0 : succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
          -(succ (rPrec₂ b x + rSucc₂ b x) z + lSucc₂ (lPrec₁ x b + lSucc₁ x b) z) := by
        simpa using hf1 x 0 z 0 b 0
      rw [h0]; simp only [LinearMap.add_apply, add_succ, map_add]; abel
    have e2 : succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
        -prec x ((lSucc₂ + lPrec₂) b z) - rPrec₂ ((rSucc₁ + rPrec₁) z b) x := by
      have h0 : succ x (lSucc₂ b z) + rSucc₂ (rSucc₁ z b) x =
          -(prec x (lPrec₂ b z + lSucc₂ b z) + rPrec₂ (rPrec₁ z b + rSucc₁ z b) x) := by
        simpa using hf2 x 0 z 0 b 0
      rw [h0]; simp only [LinearMap.add_apply, prec_add, map_add]; abel
    exact ⟨e1, e1.symm.trans e2, e2.symm.trans (by simpa using hf3 x 0 z 0 b 0)⟩
  · have e1 : lSucc₂ a (succ y z) =
        -succ ((lSucc₂ + lPrec₂) a y) z - lSucc₂ ((rSucc₁ + rPrec₁) y a) z := by
      have h0 : lSucc₂ a (succ y z) =
          -(succ (lPrec₂ a y + lSucc₂ a y) z + lSucc₂ (rPrec₁ y a + rSucc₁ y a) z) := by
        simpa using hf1 0 y z a 0 0
      rw [h0]; simp only [LinearMap.add_apply, add_succ, map_add]; abel
    have e2 : lSucc₂ a (succ y z) = -lPrec₂ a (dot y z) := by
      rw [dot_def, ← add_comm (prec y z)]; simpa using hf2 0 y z a 0 0
    exact ⟨e1, e1.symm.trans e2, e2.symm.trans (by simpa using hf3 0 y z a 0 0)⟩

end BicrossedFirstComponent

section BicrossedAxioms
variable {R A₁ A₂ : Type*} [CommRing R]
  [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
  [AntiDendriformRing A₂] [AntiDendriformModule R A₂]
  {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
  {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
local notation "bS" => bicrossedSucc lSucc₁ rSucc₁ lSucc₂ rSucc₂
local notation "bP" => bicrossedPrec lPrec₁ rPrec₁ lPrec₂ rPrec₂
local notation "MP" =>
  IsMatchedPair lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂

/-- Explicit `AntiDendriformRing` constructor on `A₁ × A₂` from a matched pair `h`. -/
@[instance_reducible] def IsMatchedPair.prodAntiDendriformRing (h : MP) :
    AntiDendriformRing (A₁ × A₂) where
  prec u v := (bP) u v
  succ u v := (bS) u v
  add_prec u v w := congrArg (· w) (map_add (bP) u v)
  prec_add u v w := map_add ((bP) u) v w
  add_succ u v w := congrArg (· w) (map_add (bS) u v)
  succ_add u v w := map_add ((bS) u) v w
  succ_succ u v w := by
    exact Prod.ext (bicrossed_succ_succ_fst h u v w)
      (bicrossed_succ_succ_fst h.symm u.swap v.swap w.swap)
  succ_eq_neg_prec_dot u v w := by
    exact Prod.ext (bicrossed_succ_eq_neg_prec_dot_fst h u v w)
      (bicrossed_succ_eq_neg_prec_dot_fst h.symm u.swap v.swap w.swap)
  prec_prec u v w := by
    exact Prod.ext (bicrossed_prec_prec_fst h u v w)
      (bicrossed_prec_prec_fst h.symm u.swap v.swap w.swap)
  succ_prec u v w := by
    exact Prod.ext (bicrossed_succ_prec_fst h u v w)
      (bicrossed_succ_prec_fst h.symm u.swap v.swap w.swap)

/-- Explicit `AntiDendriformModule R` constructor on `A₁ × A₂` from a matched pair `h`. -/
@[instance_reducible] def IsMatchedPair.prodAntiDendriformModule (h : MP) :
    @AntiDendriformModule R (A₁ × A₂) _ h.prodAntiDendriformRing :=
  let _ := h.prodAntiDendriformRing
  { toModule := inferInstance
    smul_prec r u v := congrArg (· v) (map_smul (bP) r u)
    prec_smul r u v := map_smul ((bP) u) r v
    smul_succ r u v := congrArg (· v) (map_smul (bS) r u)
    succ_smul r u v := map_smul ((bS) u) r v }

/-- **Matched pair and bicrossed product characterization**: the bicrossed operations
`bicrossedSucc` and `bicrossedPrec` equip `A₁ × A₂` with an `AntiDendriformRing` structure
compatible with `Prod.instAddCommGroup` if and only if `(lSucc₁, ..., rPrec₂)` is a matched
pair. -/
theorem isMatchedPair_iff_bicrossed :
    MP ↔ ∃ inst : AntiDendriformRing (A₁ × A₂),
      inst.toAddCommGroup = Prod.instAddCommGroup ∧
      (∀ u v : A₁ × A₂, @AntiDendriformRing.succ (A₁ × A₂) inst u v = (bS) u v) ∧
      (∀ u v : A₁ × A₂, @AntiDendriformRing.prec (A₁ × A₂) inst u v = (bP) u v) := by
  refine ⟨fun h ↦ ⟨h.prodAntiDendriformRing, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨inst, hgrp, hsucc, hprec⟩
  cases inst with
  | mk precOp succOp add_prec prec_add add_succ succ_add hss hsnpd hpp hsp =>
    dsimp at hgrp; subst hgrp
    change ∀ u v, succOp u v = (bS) u v at hsucc; change ∀ u v, precOp u v = (bP) u v at hprec
    have swapEq {f g : A₁ × A₂ → A₁ × A₂ → A₁ × A₂ → A₁ × A₂} (hf : ∀ u v w, f u v w = g u v w)
        (u v w : A₂ × A₁) : (f u.swap v.swap w.swap).swap = (g u.swap v.swap w.swap).swap :=
      congrArg Prod.swap (hf u.swap v.swap w.swap)
    have ha1_1 (u v w : A₁ × A₂) : (bS) u ((bS) v w) = -(bS) ((bP) u v + (bS) u v) w := by
      simpa only [hsucc, hprec] using hss u v w
    have ha1_2 (u v w : A₁ × A₂) : (bS) u ((bS) v w) = -(bP) u ((bP) v w + (bS) v w) := by
      simpa only [hsucc, hprec] using hsnpd u v w
    have ha1_3 (u v w : A₁ × A₂) : (bS) u ((bS) v w) = (bP) ((bP) u v) w := by
      simpa only [hsucc, hprec] using hpp u v w
    have ha2 (u v w : A₁ × A₂) : (bP) ((bS) u v) w = (bS) u ((bP) v w) := by
      simpa only [hsucc, hprec] using hsp u v w
    have hL := isHalfMatchedPair_of_bicrossed_axioms ha1_1 ha1_2 ha1_3 ha2
    have hR := isHalfMatchedPair_of_bicrossed_axioms
      (lSucc₁ := lSucc₂) (rSucc₁ := rSucc₂) (lPrec₁ := lPrec₂) (rPrec₁ := rPrec₂)
      (lSucc₂ := lSucc₁) (rSucc₂ := rSucc₁) (lPrec₂ := lPrec₁) (rPrec₂ := rPrec₁)
      (swapEq ha1_1) (swapEq ha1_2) (swapEq ha1_3) (swapEq ha2)
    exact ⟨hL.1, hR.1, hL.2, hR.2⟩

end BicrossedAxioms
end AntiDendriformModule

/-! ### 3. Bundled Bicrossed Product Carrier (`A₁ ⋈ A₂`) -/

namespace AntiDendriform

section BicrossedCarrier
variable {R A₁ A₂ : Type*} [CommRing R]
  [AntiDendriformRing A₁] [AntiDendriformModule R A₁]
  [AntiDendriformRing A₂] [AntiDendriformModule R A₂]

/-- Bundled bicrossed product carrier `A₁ ⋈ A₂` associated to operator families
`lSucc₁, ..., rPrec₁` and `lSucc₂, ..., rPrec₂`. -/
@[ext] structure Bicrossed (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
    (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁) where
  /-- First component in `A₁`. -/
  fst : A₁
  /-- Second component in `A₂`. -/
  snd : A₂

namespace Bicrossed
variable {lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂}
  {lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁}
local notation "B" =>
  Bicrossed lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂

instance instZero : Zero B := ⟨⟨0, 0⟩⟩

instance instInhabited : Inhabited B := ⟨0⟩

instance instAdd : Add B := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

instance instNeg : Neg B := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

instance instSub : Sub B := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

instance instSMulNat : SMul ℕ B := ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩

instance instSMulInt : SMul ℤ B := ⟨fun z u ↦ ⟨z • u.fst, z • u.snd⟩⟩

instance instSMul : SMul R B := ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : B).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : B).snd = 0 := rfl

@[simp, grind =] theorem add_fst (u v : B) : (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =] theorem add_snd (u v : B) : (u + v).snd = u.snd + v.snd := rfl

@[simp, grind =] theorem neg_fst (u : B) : (-u).fst = -u.fst := rfl

@[simp, grind =] theorem neg_snd (u : B) : (-u).snd = -u.snd := rfl

@[simp, grind =] theorem sub_fst (u v : B) : (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =] theorem sub_snd (u v : B) : (u - v).snd = u.snd - v.snd := rfl

@[simp] theorem nsmul_fst (n : ℕ) (u : B) : (n • u).fst = n • u.fst := rfl

@[simp] theorem nsmul_snd (n : ℕ) (u : B) : (n • u).snd = n • u.snd := rfl

@[simp] theorem zsmul_fst (z : ℤ) (u : B) : (z • u).fst = z • u.fst := rfl

@[simp] theorem zsmul_snd (z : ℤ) (u : B) : (z • u).snd = z • u.snd := rfl

@[simp, grind =] theorem smul_fst (c : R) (u : B) : (c • u).fst = c • u.fst := rfl

@[simp, grind =] theorem smul_snd (c : R) (u : B) : (c • u).snd = c • u.snd := rfl

/-- Equality in `Bicrossed` from equality of underlying pairs in `A₁ × A₂`. -/
theorem ext_of_prod {u v : B} (h : (u.fst, u.snd) = (v.fst, v.snd)) : u = v :=
  Bicrossed.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Additive abelian group structure on `Bicrossed`. -/
instance instAddCommGroup : AddCommGroup B :=
  Function.Injective.addCommGroup (fun u ↦ (u.fst, u.snd)) (fun _ _ ↦ ext_of_prod)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Bicrossed`. -/
instance instModule : Module R B :=
  Function.Injective.module R
    { toFun := fun u ↦ (u.fst, u.snd), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ext_of_prod) (fun _ _ ↦ rfl)

section Maps
variable (lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂)

/-- Canonical `R`-linear equivalence `Bicrossed ... ≃ₗ[R] A₁ × A₂`. -/
def toProdEquiv : B ≃ₗ[R] A₁ × A₂ where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical left `R`-linear inclusion `x ↦ (x, 0)` of `A₁` into `Bicrossed`. -/
def inl : A₁ →ₗ[R] B :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Canonical right `R`-linear inclusion `a ↦ (0, a)` of `A₂` into `Bicrossed`. -/
def inr : A₂ →ₗ[R] B :=
  { toFun := fun a ↦ ⟨0, a⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

end Maps

local notation "eP" =>
  toProdEquiv lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂
local notation "iL" => inl lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂
local notation "iR" => inr lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂

@[simp, grind =] theorem toProdEquiv_apply (u : B) : (eP) u = (u.fst, u.snd) := rfl

@[simp, grind =] theorem toProdEquiv_symm_fst (p : A₁ × A₂) : ((eP).symm p).fst = p.1 := rfl

@[simp, grind =] theorem toProdEquiv_symm_snd (p : A₁ × A₂) : ((eP).symm p).snd = p.2 := rfl

@[simp, grind =] theorem inl_fst (x : A₁) : ((iL) x).fst = x := rfl

@[simp, grind =] theorem inl_snd (x : A₁) : ((iL) x).snd = 0 := rfl

@[simp, grind =] theorem inr_fst (a : A₂) : ((iR) a).fst = 0 := rfl

@[simp, grind =] theorem inr_snd (a : A₂) : ((iR) a).snd = a := rfl

/-- Injectivity of the left inclusion `inl`. -/
theorem inl_injective : Function.Injective (iL) := fun _ _ h ↦ congrArg fst h

/-- Injectivity of the right inclusion `inr`. -/
theorem inr_injective : Function.Injective (iR) := fun _ _ h ↦ congrArg snd h

/-- Decomposition `u = inl u.fst + inr u.snd` in `Bicrossed`. -/
theorem inl_fst_add_inr_snd (u : B) : (iL) u.fst + (iR) u.snd = u := by ext <;> simp

/-- `LinearMap.range inl` and `LinearMap.range inr` are complementary `R`-submodules. -/
theorem isCompl_range_inl_range_inr : IsCompl (LinearMap.range (iL)) (LinearMap.range (iR)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext u; simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨fun ⟨⟨x, hx⟩, ⟨a, ha⟩⟩ ↦ ?_, fun hu ↦ ⟨⟨0, by simp [hu]⟩, ⟨0, by simp [hu]⟩⟩⟩
    ext <;> [rw [← ha]; rw [← hx]] <;> simp
  · ext u; simp only [Submodule.mem_top, iff_true]
    exact inl_fst_add_inr_snd u ▸ Submodule.add_mem_sup ⟨u.fst, rfl⟩ ⟨u.snd, rfl⟩

/-- Explicit `AntiDendriformRing` constructor on `AntiDendriform.Bicrossed` from `h`. -/
@[instance_reducible] def _root_.AntiDendriformModule.IsMatchedPair.bicrossedAntiDendriformRing
    (h : AntiDendriformModule.IsMatchedPair
      lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂) :
    AntiDendriformRing B where
  prec u v :=
    ⟨AntiDendriformRing.prec u.fst v.fst + lPrec₂ u.snd v.fst + rPrec₂ v.snd u.fst,
     AntiDendriformRing.prec u.snd v.snd + lPrec₁ u.fst v.snd + rPrec₁ v.fst u.snd⟩
  succ u v :=
    ⟨AntiDendriformRing.succ u.fst v.fst + lSucc₂ u.snd v.fst + rSucc₂ v.snd u.fst,
     AntiDendriformRing.succ u.snd v.snd + lSucc₁ u.fst v.snd + rSucc₁ v.fst u.snd⟩
  add_prec _ _ _ := ext_of_prod <| h.prodAntiDendriformRing.add_prec (_, _) (_, _) (_, _)
  prec_add _ _ _ := ext_of_prod <| h.prodAntiDendriformRing.prec_add (_, _) (_, _) (_, _)
  add_succ _ _ _ := ext_of_prod <| h.prodAntiDendriformRing.add_succ (_, _) (_, _) (_, _)
  succ_add _ _ _ := ext_of_prod <| h.prodAntiDendriformRing.succ_add (_, _) (_, _) (_, _)
  succ_succ _ _ _ := ext_of_prod <| h.prodAntiDendriformRing.succ_succ (_, _) (_, _) (_, _)
  succ_eq_neg_prec_dot _ _ _ :=
    ext_of_prod <| h.prodAntiDendriformRing.succ_eq_neg_prec_dot (_, _) (_, _) (_, _)
  prec_prec _ _ _ := ext_of_prod <| h.prodAntiDendriformRing.prec_prec (_, _) (_, _) (_, _)
  succ_prec _ _ _ := ext_of_prod <| h.prodAntiDendriformRing.succ_prec (_, _) (_, _) (_, _)

/-- Explicit `AntiDendriformModule R` constructor on `AntiDendriform.Bicrossed` from `h`. -/
@[instance_reducible] def _root_.AntiDendriformModule.IsMatchedPair.bicrossedAntiDendriformModule
    (h : AntiDendriformModule.IsMatchedPair
      lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂) :
    @AntiDendriformModule R B _ h.bicrossedAntiDendriformRing :=
  let _ := h.bicrossedAntiDendriformRing
  { toModule := inferInstance
    smul_prec r _ _ := ext_of_prod <| h.prodAntiDendriformModule.smul_prec r (_, _) (_, _)
    prec_smul r _ _ := ext_of_prod <| h.prodAntiDendriformModule.prec_smul r (_, _) (_, _)
    smul_succ r _ _ := ext_of_prod <| h.prodAntiDendriformModule.smul_succ r (_, _) (_, _)
    succ_smul r _ _ := ext_of_prod <| h.prodAntiDendriformModule.succ_smul r (_, _) (_, _) }

section AlgebraInstances
variable [hMP : Fact (AntiDendriformModule.IsMatchedPair
  lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂)]

/-- Automatic `AntiDendriformRing` instance on `Bicrossed` under `[Fact (IsMatchedPair ...)]`. -/
instance instAntiDendriformRing : AntiDendriformRing B := hMP.out.bicrossedAntiDendriformRing

/-- Automatic `AntiDendriformModule R` instance on `Bicrossed` under `[Fact (IsMatchedPair ...)]`.
-/
instance instAntiDendriformModule : AntiDendriformModule R B :=
  hMP.out.bicrossedAntiDendriformModule

@[simp, grind =] theorem succ_fst (u v : B) : (AntiDendriformRing.succ u v).fst =
    AntiDendriformRing.succ u.fst v.fst + lSucc₂ u.snd v.fst + rSucc₂ v.snd u.fst := rfl

@[simp, grind =] theorem succ_snd (u v : B) : (AntiDendriformRing.succ u v).snd =
    AntiDendriformRing.succ u.snd v.snd + lSucc₁ u.fst v.snd + rSucc₁ v.fst u.snd := rfl

@[simp, grind =] theorem prec_fst (u v : B) : (AntiDendriformRing.prec u v).fst =
    AntiDendriformRing.prec u.fst v.fst + lPrec₂ u.snd v.fst + rPrec₂ v.snd u.fst := rfl

@[simp, grind =] theorem prec_snd (u v : B) : (AntiDendriformRing.prec u v).snd =
    AntiDendriformRing.prec u.snd v.snd + lPrec₁ u.fst v.snd + rPrec₁ v.fst u.snd := rfl

@[simp, grind =] theorem dot_fst (u v : B) :
    (AntiDendriformRing.dot u v).fst = AntiDendriformRing.dot u.fst v.fst +
      (lSucc₂ + lPrec₂) u.snd v.fst + (rSucc₂ + rPrec₂) v.snd u.fst := by
  simp only [AntiDendriformRing.dot_def, add_fst, succ_fst, prec_fst, LinearMap.add_apply]; abel

@[simp, grind =] theorem dot_snd (u v : B) :
    (AntiDendriformRing.dot u v).snd = AntiDendriformRing.dot u.snd v.snd +
      (lSucc₁ + lPrec₁) u.fst v.snd + (rSucc₁ + rPrec₁) v.fst u.snd := by
  simp only [AntiDendriformRing.dot_def, add_snd, succ_snd, prec_snd, LinearMap.add_apply]; abel

/-- The left inclusion `inl` is an anti-dendriform algebra homomorphism. -/
theorem inl_isAntiDendriformHom : (iL).IsAntiDendriformHom :=
  ⟨fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩

/-- The right inclusion `inr` is an anti-dendriform algebra homomorphism. -/
theorem inr_isAntiDendriformHom : (iR).IsAntiDendriformHom :=
  ⟨fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩

/-- `LinearMap.range inl` is an anti-dendriform subalgebra of `A₁ ⋈ A₂`. -/
theorem range_inl_isAntiDendriformSubalgebra :
    (LinearMap.range (iL)).IsAntiDendriformSubalgebra :=
  LinearMap.isAntiDendriformSubalgebra_range inl_isAntiDendriformHom

/-- `LinearMap.range inr` is an anti-dendriform subalgebra of `A₁ ⋈ A₂`. -/
theorem range_inr_isAntiDendriformSubalgebra :
    (LinearMap.range (iR)).IsAntiDendriformSubalgebra :=
  LinearMap.isAntiDendriformSubalgebra_range inr_isAntiDendriformHom

@[simp, grind =] theorem inl_succ_inr (x : A₁) (a : A₂) :
    AntiDendriformRing.succ ((iL) x) ((iR) a) = ⟨rSucc₂ a x, lSucc₁ x a⟩ := by ext <;> simp

@[simp, grind =] theorem inr_succ_inl (a : A₂) (x : A₁) :
    AntiDendriformRing.succ ((iR) a) ((iL) x) = ⟨lSucc₂ a x, rSucc₁ x a⟩ := by ext <;> simp

@[simp, grind =] theorem inl_prec_inr (x : A₁) (a : A₂) :
    AntiDendriformRing.prec ((iL) x) ((iR) a) = ⟨rPrec₂ a x, lPrec₁ x a⟩ := by ext <;> simp

@[simp, grind =] theorem inr_prec_inl (a : A₂) (x : A₁) :
    AntiDendriformRing.prec ((iR) a) ((iL) x) = ⟨lPrec₂ a x, rPrec₁ x a⟩ := by ext <;> simp

end AlgebraInstances

/-! ### 4. Induced Matched Pair of Associated Associative Algebras -/

/-- Transport an `R`-linear operator family `A →ₗ[R] Module.End R V` across `ofTotalLinearEquiv`
to `AntiDendriformTotal A →ₗ[R] Module.End R (AntiDendriformTotal V)`. -/
def _root_.AntiDendriformTotal.liftTotalEnd {A V : Type*} [AntiDendriformRing A]
    [AntiDendriformModule R A] [AntiDendriformRing V] [AntiDendriformModule R V]
    (f : A →ₗ[R] Module.End R V) :
    AntiDendriformTotal A →ₗ[R] Module.End R (AntiDendriformTotal V) :=
  (AntiDendriformTotal.ofTotalLinearEquiv R V).conj.toLinearMap ∘ₗ
    f ∘ₗ (AntiDendriformTotal.ofTotalLinearEquiv R A).symm.toLinearMap

/-- Definitional formula for `AntiDendriformTotal.liftTotalEnd`. -/
theorem _root_.AntiDendriformTotal.liftTotalEnd_def {A V : Type*} [AntiDendriformRing A]
    [AntiDendriformModule R A] [AntiDendriformRing V] [AntiDendriformModule R V]
    (f : A →ₗ[R] Module.End R V) (x : AntiDendriformTotal A) (v : AntiDendriformTotal V) :
    AntiDendriformTotal.liftTotalEnd f x v =
      AntiDendriformTotal.ofTotal
        (f (AntiDendriformTotal.ofTotal.symm x) (AntiDendriformTotal.ofTotal.symm v)) := rfl

@[simp, grind =] theorem _root_.AntiDendriformTotal.liftTotalEnd_apply {A V : Type*}
    [AntiDendriformRing A] [AntiDendriformModule R A]
    [AntiDendriformRing V] [AntiDendriformModule R V]
    (f : A →ₗ[R] Module.End R V) (x : AntiDendriformTotal A) (v : AntiDendriformTotal V) :
    AntiDendriformTotal.liftTotalEnd f x v =
      AntiDendriformTotal.ofTotal
        (f (AntiDendriformTotal.ofTotal.symm x) (AntiDendriformTotal.ofTotal.symm v)) := rfl

local notation "AB" =>
  NonUnitalAlgebra.AssocBicrossed (AntiDendriformTotal.liftTotalEnd (lSucc₁ + lPrec₁))
    (AntiDendriformTotal.liftTotalEnd (rSucc₁ + rPrec₁))
    (AntiDendriformTotal.liftTotalEnd (lSucc₂ + lPrec₂))
    (AntiDendriformTotal.liftTotalEnd (rSucc₂ + rPrec₂))

private theorem bicrossedMul_total_eq (u v : AntiDendriformTotal A₁ × AntiDendriformTotal A₂) :
    NonUnitalAlgebra.bicrossedMul (AntiDendriformTotal.liftTotalEnd (lSucc₁ + lPrec₁))
      (AntiDendriformTotal.liftTotalEnd (rSucc₁ + rPrec₁))
      (AntiDendriformTotal.liftTotalEnd (lSucc₂ + lPrec₂))
      (AntiDendriformTotal.liftTotalEnd (rSucc₂ + rPrec₂)) u v =
    (let q := AntiDendriformModule.bicrossedDot
        lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂
        (AntiDendriformTotal.ofTotal.symm u.1, AntiDendriformTotal.ofTotal.symm u.2)
        (AntiDendriformTotal.ofTotal.symm v.1, AntiDendriformTotal.ofTotal.symm v.2)
     (AntiDendriformTotal.ofTotal q.1, AntiDendriformTotal.ofTotal q.2)) := by
  ext <;> apply AntiDendriformTotal.ofTotal.symm.injective <;>
    simp only [NonUnitalAlgebra.bicrossedMul_apply, AntiDendriformTotal.symm_add,
      AntiDendriformTotal.symm_mul, AntiDendriformTotal.liftTotalEnd_apply,
      AntiDendriformTotal.ofTotal_symm_ofTotal, AntiDendriformModule.bicrossedDot_apply]

/-- **Induced associative matched pair**: for an anti-dendriform matched pair
`(lSucc₁, ..., rPrec₂)`, the total actions `(lSucc₁ + lPrec₁, ..., rSucc₂ + rPrec₂)`
form a matched pair of `AntiDendriformTotal A₁` and `AntiDendriformTotal A₂`. -/
theorem _root_.AntiDendriformModule.IsMatchedPair.isAssocMatchedPair_dot
    (h : AntiDendriformModule.IsMatchedPair
      lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂) :
    NonUnitalAlgebra.IsAssocMatchedPair (AntiDendriformTotal.liftTotalEnd (lSucc₁ + lPrec₁))
      (AntiDendriformTotal.liftTotalEnd (rSucc₁ + rPrec₁))
      (AntiDendriformTotal.liftTotalEnd (lSucc₂ + lPrec₂))
      (AntiDendriformTotal.liftTotalEnd (rSucc₂ + rPrec₂)) := by
  rw [NonUnitalAlgebra.isAssocMatchedPair_iff_assoc]; intro u v w
  let _ : Fact (AntiDendriformModule.IsMatchedPair
    lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂) := ⟨h⟩
  have hassoc := AntiDendriformRing.dot_assoc
    (⟨AntiDendriformTotal.ofTotal.symm u.1, AntiDendriformTotal.ofTotal.symm u.2⟩ : B)
    ⟨AntiDendriformTotal.ofTotal.symm v.1, AntiDendriformTotal.ofTotal.symm v.2⟩
    ⟨AntiDendriformTotal.ofTotal.symm w.1, AntiDendriformTotal.ofTotal.symm w.2⟩
  have h1 := congrArg fst hassoc; have h2 := congrArg snd hassoc
  simp only [dot_fst, dot_snd] at h1 h2
  rw [bicrossedMul_total_eq, bicrossedMul_total_eq, bicrossedMul_total_eq, bicrossedMul_total_eq]
  simp only [AntiDendriformTotal.ofTotal_symm_ofTotal, AntiDendriformModule.bicrossedDot_apply]
  exact Prod.ext (congrArg AntiDendriformTotal.ofTotal h1)
    (congrArg AntiDendriformTotal.ofTotal h2)

section WithFact
variable [hMP : Fact (AntiDendriformModule.IsMatchedPair
  lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂)]

/-- Canonical ring isomorphism (`≃+*`) identifying `AntiDendriformTotal (Bicrossed ...)`
with `NonUnitalAlgebra.AssocBicrossed` of `AntiDendriformTotal A₁` and
`AntiDendriformTotal A₂`. -/
def totalAssocBicrossedEquiv : AntiDendriformTotal B ≃+* AB where
  toFun u := ⟨(AntiDendriformTotal.ofTotal (AntiDendriformTotal.ofTotal.symm u).fst,
    AntiDendriformTotal.ofTotal (AntiDendriformTotal.ofTotal.symm u).snd)⟩
  invFun w := AntiDendriformTotal.ofTotal
    ⟨AntiDendriformTotal.ofTotal.symm w.val.1, AntiDendriformTotal.ofTotal.symm w.val.2⟩
  left_inv u := AntiDendriformTotal.ofTotal.symm.injective <| by
    rw [AntiDendriformTotal.ofTotal_symm_ofTotal]
    ext <;> exact AntiDendriformTotal.ofTotal_symm_ofTotal _
  right_inv w := NonUnitalAlgebra.AssocBicrossed.ext <| by
    ext <;> simp only [AntiDendriformTotal.ofTotal_symm_ofTotal,
      AntiDendriformTotal.ofTotal_ofTotal_symm]
  map_mul' u v := by
    refine NonUnitalAlgebra.AssocBicrossed.ext ?_
    ext <;> apply AntiDendriformTotal.ofTotal.symm.injective
    · change (AntiDendriformRing.dot (AntiDendriformTotal.ofTotal.symm u)
        (AntiDendriformTotal.ofTotal.symm v)).fst = _
      simp only [dot_fst, NonUnitalAlgebra.AssocBicrossed.mul_val,
        NonUnitalAlgebra.bicrossedMul_apply, AntiDendriformTotal.symm_add,
        AntiDendriformTotal.symm_mul, AntiDendriformTotal.liftTotalEnd_apply,
        AntiDendriformTotal.ofTotal_symm_ofTotal]
    · change (AntiDendriformRing.dot (AntiDendriformTotal.ofTotal.symm u)
        (AntiDendriformTotal.ofTotal.symm v)).snd = _
      simp only [dot_snd, NonUnitalAlgebra.AssocBicrossed.mul_val,
        NonUnitalAlgebra.bicrossedMul_apply, AntiDendriformTotal.symm_add,
        AntiDendriformTotal.symm_mul, AntiDendriformTotal.liftTotalEnd_apply,
        AntiDendriformTotal.ofTotal_symm_ofTotal]
  map_add' u v := NonUnitalAlgebra.AssocBicrossed.ext <| Prod.ext
    ((AntiDendriformTotal.ofTotalLinearEquiv R A₁).map_add _ _)
    ((AntiDendriformTotal.ofTotalLinearEquiv R A₂).map_add _ _)

@[simp, grind =] theorem totalAssocBicrossedEquiv_apply_val (u : AntiDendriformTotal B) :
    (totalAssocBicrossedEquiv u).val =
      (AntiDendriformTotal.ofTotal (AntiDendriformTotal.ofTotal.symm u).fst,
       AntiDendriformTotal.ofTotal (AntiDendriformTotal.ofTotal.symm u).snd) := rfl

@[simp, grind =] theorem totalAssocBicrossedEquiv_symm_apply (w : AB) :
    AntiDendriformTotal.ofTotal.symm (totalAssocBicrossedEquiv.symm w) =
      ⟨AntiDendriformTotal.ofTotal.symm w.val.1, AntiDendriformTotal.ofTotal.symm w.val.2⟩ :=
  AntiDendriformTotal.ofTotal_symm_ofTotal _

/-- `totalAssocBicrossedEquiv` preserves scalar multiplication by `R`. -/
theorem totalAssocBicrossedEquiv_map_smul (r : R) (u : AntiDendriformTotal B) :
    totalAssocBicrossedEquiv (r • u) = r • totalAssocBicrossedEquiv u :=
  NonUnitalAlgebra.AssocBicrossed.ext <| Prod.ext
    ((AntiDendriformTotal.ofTotalLinearEquiv R A₁).map_smul r _)
    ((AntiDendriformTotal.ofTotalLinearEquiv R A₂).map_smul r _)

/-- `totalAssocBicrossedEquiv` bundled as a non-unital `R`-algebra homomorphism. -/
def totalAssocBicrossedHom : AntiDendriformTotal B →ₙₐ[R] AB where
  toFun := totalAssocBicrossedEquiv
  map_zero' := map_zero totalAssocBicrossedEquiv
  map_add' := map_add totalAssocBicrossedEquiv
  map_mul' := map_mul totalAssocBicrossedEquiv
  map_smul' := totalAssocBicrossedEquiv_map_smul

/-- Inverse of `totalAssocBicrossedEquiv` bundled as a non-unital `R`-algebra homomorphism. -/
def totalAssocBicrossedInv : AB →ₙₐ[R] AntiDendriformTotal B where
  toFun := totalAssocBicrossedEquiv.symm
  map_zero' := map_zero totalAssocBicrossedEquiv.symm
  map_add' := map_add totalAssocBicrossedEquiv.symm
  map_mul' := map_mul totalAssocBicrossedEquiv.symm
  map_smul' r w := totalAssocBicrossedEquiv.injective <| by
    simp only [MonoidHom.id_apply, RingEquiv.apply_symm_apply, totalAssocBicrossedEquiv_map_smul]

@[simp, grind =] theorem totalAssocBicrossedHom_apply (u : AntiDendriformTotal B) :
    totalAssocBicrossedHom u = totalAssocBicrossedEquiv u := rfl

@[simp, grind =] theorem totalAssocBicrossedInv_apply (w : AB) :
    totalAssocBicrossedInv w = totalAssocBicrossedEquiv.symm w := rfl

@[simp] theorem totalAssocBicrossedInv_comp_hom :
    totalAssocBicrossedInv.comp
      (totalAssocBicrossedHom : AntiDendriformTotal B →ₙₐ[R] AB) =
      NonUnitalAlgHom.id R (AntiDendriformTotal B) :=
  NonUnitalAlgHom.ext fun u ↦ totalAssocBicrossedEquiv.symm_apply_apply u

@[simp] theorem totalAssocBicrossedHom_comp_inv :
    (totalAssocBicrossedHom : AntiDendriformTotal B →ₙₐ[R] AB).comp
      totalAssocBicrossedInv = NonUnitalAlgHom.id R AB :=
  NonUnitalAlgHom.ext fun w ↦ totalAssocBicrossedEquiv.apply_symm_apply w

end WithFact
end Bicrossed

/-! ### 5. Factorization into Bicrossed Products -/

section Factorization
variable {C : Type*} [AntiDendriformRing C] [AntiDendriformModule R C]

private theorem add_proj_eq_self {f : A₁ →ₗ[R] C} (hf_inj : Function.Injective f)
    {g : A₂ →ₗ[R] C} (hg_inj : Function.Injective g)
    (hCompl : IsCompl (LinearMap.range f) (LinearMap.range g)) (u : C) :
    f (LinearMap.linearProjOfIsCompl (LinearMap.range g) f hf_inj hCompl u) +
      g (LinearMap.linearProjOfIsCompl (LinearMap.range f) g hg_inj hCompl.symm u) = u := by
  rcases Submodule.existsUnique_add_of_isCompl hCompl u with
    ⟨⟨_, ⟨x, rfl⟩⟩, ⟨_, ⟨a, rfl⟩⟩, rfl, -⟩
  simp [map_add, LinearMap.linearProjOfIsCompl_apply_left,
    LinearMap.linearProjOfIsCompl_apply_right']

section BicrossedAddEquiv
variable (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A₁ →ₗ[R] Module.End R A₂)
  (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A₂ →ₗ[R] Module.End R A₁)
  (f : A₁ →ₗ[R] C) (hf_inj : Function.Injective f)
  (g : A₂ →ₗ[R] C) (hg_inj : Function.Injective g)
  (hCompl : IsCompl (LinearMap.range f) (LinearMap.range g))
local notation "B" =>
  Bicrossed lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂

/-- Canonical `R`-linear isomorphism `Bicrossed ... ≃ₗ[R] C` sending `(x, a) ↦ f x + g a` for
injective `f : A₁ →ₗ[R] C` and `g : A₂ →ₗ[R] C` with complementary ranges. -/
noncomputable def bicrossedAddEquiv : B ≃ₗ[R] C where
  toFun u := f u.fst + g u.snd
  invFun c := ⟨LinearMap.linearProjOfIsCompl (LinearMap.range g) f hf_inj hCompl c,
    LinearMap.linearProjOfIsCompl (LinearMap.range f) g hg_inj hCompl.symm c⟩
  left_inv u := by
    ext <;> simp [map_add, LinearMap.linearProjOfIsCompl_apply_left,
      LinearMap.linearProjOfIsCompl_apply_right']
  right_inv c := by exact add_proj_eq_self hf_inj hg_inj hCompl c
  map_add' u v := by simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add]; abel
  map_smul' r u := by
    simp only [Bicrossed.smul_fst, Bicrossed.smul_snd, map_smul, RingHom.id_apply, smul_add]

@[simp, grind =] theorem bicrossedAddEquiv_apply (u : B) :
    bicrossedAddEquiv lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂
      f hf_inj g hg_inj hCompl u = f u.fst + g u.snd := rfl

@[simp, grind =] theorem bicrossedAddEquiv_symm_fst (c : C) :
    ((bicrossedAddEquiv lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂
      f hf_inj g hg_inj hCompl).symm c).fst =
    LinearMap.linearProjOfIsCompl (LinearMap.range g) f hf_inj hCompl c := rfl

@[simp, grind =] theorem bicrossedAddEquiv_symm_snd (c : C) :
    ((bicrossedAddEquiv lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂
      f hf_inj g hg_inj hCompl).symm c).snd =
    LinearMap.linearProjOfIsCompl (LinearMap.range f) g hg_inj hCompl.symm c := rfl

end BicrossedAddEquiv

private def compressAct {D E : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] (p : C →ₗ[R] E) (i : D →ₗ[R] C) (j : E →ₗ[R] C)
    (act : C →ₗ[R] Module.End R C) : D →ₗ[R] Module.End R E where
  toFun d := p ∘ₗ act (i d) ∘ₗ j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] private theorem compressAct_apply {D E : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] (p : C →ₗ[R] E) (i : D →ₗ[R] C) (j : E →ₗ[R] C)
    (act : C →ₗ[R] Module.End R C) (d : D) (e : E) :
    compressAct p i j act d e = p (act (i d) (j e)) := rfl

/-- **Factorization theorem for complementary anti-dendriform embeddings**: given injective
anti-dendriform homomorphisms `f : A₁ →ₗ[R] C` and `g : A₂ →ₗ[R] C` with
`IsCompl (LinearMap.range f) (LinearMap.range g)`, there exists a unique matched pair structure on
`(A₁, A₂)` for which `(x, a) ↦ f x + g a` is an isomorphism `Bicrossed ... ≃ₗ[R] C`. -/
theorem existsUnique_isMatchedPair_of_isCompl_range
    {f : A₁ →ₗ[R] C} (hf : f.IsAntiDendriformHom) (hf_inj : Function.Injective f)
    {g : A₂ →ₗ[R] C} (hg : g.IsAntiDendriformHom) (hg_inj : Function.Injective g)
    (hCompl : IsCompl (LinearMap.range f) (LinearMap.range g)) :
    ∃! mp : (A₁ →ₗ[R] Module.End R A₂) × (A₁ →ₗ[R] Module.End R A₂) ×
        (A₁ →ₗ[R] Module.End R A₂) × (A₁ →ₗ[R] Module.End R A₂) ×
        (A₂ →ₗ[R] Module.End R A₁) × (A₂ →ₗ[R] Module.End R A₁) ×
        (A₂ →ₗ[R] Module.End R A₁) × (A₂ →ₗ[R] Module.End R A₁),
      ∃ hMP : AntiDendriformModule.IsMatchedPair mp.1 mp.2.1 mp.2.2.1 mp.2.2.2.1 mp.2.2.2.2.1
          mp.2.2.2.2.2.1 mp.2.2.2.2.2.2.1 mp.2.2.2.2.2.2.2,
        let _ : Fact (AntiDendriformModule.IsMatchedPair mp.1 mp.2.1 mp.2.2.1 mp.2.2.2.1
          mp.2.2.2.2.1 mp.2.2.2.2.2.1 mp.2.2.2.2.2.2.1 mp.2.2.2.2.2.2.2) := ⟨hMP⟩
        (bicrossedAddEquiv mp.1 mp.2.1 mp.2.2.1 mp.2.2.2.1 mp.2.2.2.2.1 mp.2.2.2.2.2.1
          mp.2.2.2.2.2.2.1 mp.2.2.2.2.2.2.2 f hf_inj g hg_inj hCompl).IsAntiDendriformEquiv := by
  let p₁ := LinearMap.linearProjOfIsCompl (LinearMap.range g) f hf_inj hCompl
  let p₂ := LinearMap.linearProjOfIsCompl (LinearMap.range f) g hg_inj hCompl.symm
  let ls₁ := compressAct p₂ f g (AntiDendriformModule.lSucc R)
  let rs₁ := compressAct p₂ f g (AntiDendriformModule.rSucc R)
  let lp₁ := compressAct p₂ f g (AntiDendriformModule.lPrec R)
  let rp₁ := compressAct p₂ f g (AntiDendriformModule.rPrec R)
  let ls₂ := compressAct p₁ g f (AntiDendriformModule.lSucc R)
  let rs₂ := compressAct p₁ g f (AntiDendriformModule.rSucc R)
  let lp₂ := compressAct p₁ g f (AntiDendriformModule.lPrec R)
  let rp₂ := compressAct p₁ g f (AntiDendriformModule.rPrec R)
  let eProd : (A₁ × A₂) ≃ₗ[R] C :=
    (Bicrossed.toProdEquiv ls₁ rs₁ lp₁ rp₁ ls₂ rs₂ lp₂ rp₂).symm.trans
      (bicrossedAddEquiv ls₁ rs₁ lp₁ rp₁ ls₂ rs₂ lp₂ rp₂ f hf_inj g hg_inj hCompl)
  have he_succ (u v : A₁ × A₂) :
      eProd (AntiDendriformModule.bicrossedSucc ls₁ rs₁ ls₂ rs₂ u v) =
        AntiDendriformRing.succ (eProd u) (eProd v) := by
    rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩
    dsimp only [ls₁, rs₁, ls₂, rs₂]
    simp only [eProd, LinearEquiv.trans_apply, AntiDendriformModule.bicrossedSucc_apply,
      Bicrossed.toProdEquiv_symm_fst, Bicrossed.toProdEquiv_symm_snd, bicrossedAddEquiv_apply,
      compressAct_apply, AntiDendriformModule.lSucc_apply, AntiDendriformModule.rSucc_apply,
      map_add, hf.map_succ, hg.map_succ, AntiDendriformRing.add_succ, AntiDendriformRing.succ_add]
    have hxa := add_proj_eq_self hf_inj hg_inj hCompl (AntiDendriformRing.succ (f x) (g b))
    have hay := add_proj_eq_self hf_inj hg_inj hCompl (AntiDendriformRing.succ (g a) (f y))
    dsimp only [p₁, p₂]; conv_rhs => rw [← hxa, ← hay]
    abel
  have he_prec (u v : A₁ × A₂) :
      eProd (AntiDendriformModule.bicrossedPrec lp₁ rp₁ lp₂ rp₂ u v) =
        AntiDendriformRing.prec (eProd u) (eProd v) := by
    rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩
    dsimp only [lp₁, rp₁, lp₂, rp₂]
    simp only [eProd, LinearEquiv.trans_apply, AntiDendriformModule.bicrossedPrec_apply,
      Bicrossed.toProdEquiv_symm_fst, Bicrossed.toProdEquiv_symm_snd, bicrossedAddEquiv_apply,
      compressAct_apply, AntiDendriformModule.lPrec_apply, AntiDendriformModule.rPrec_apply,
      map_add, hf.map_prec, hg.map_prec, AntiDendriformRing.add_prec, AntiDendriformRing.prec_add]
    have hxa := add_proj_eq_self hf_inj hg_inj hCompl (AntiDendriformRing.prec (f x) (g b))
    have hay := add_proj_eq_self hf_inj hg_inj hCompl (AntiDendriformRing.prec (g a) (f y))
    dsimp only [p₁, p₂]; conv_rhs => rw [← hxa, ← hay]
    abel
  have hMP : AntiDendriformModule.IsMatchedPair ls₁ rs₁ lp₁ rp₁ ls₂ rs₂ lp₂ rp₂ := by
    rw [AntiDendriformModule.isMatchedPair_iff_bicrossed]
    refine ⟨{
      toAddCommGroup := Prod.instAddCommGroup
      prec := fun u v ↦ AntiDendriformModule.bicrossedPrec lp₁ rp₁ lp₂ rp₂ u v
      succ := fun u v ↦ AntiDendriformModule.bicrossedSucc ls₁ rs₁ ls₂ rs₂ u v
      add_prec := fun u v w ↦
        congrArg (· w) (map_add (AntiDendriformModule.bicrossedPrec lp₁ rp₁ lp₂ rp₂) u v)
      prec_add := fun u v w ↦
        map_add (AntiDendriformModule.bicrossedPrec lp₁ rp₁ lp₂ rp₂ u) v w
      add_succ := fun u v w ↦
        congrArg (· w) (map_add (AntiDendriformModule.bicrossedSucc ls₁ rs₁ ls₂ rs₂) u v)
      succ_add := fun u v w ↦
        map_add (AntiDendriformModule.bicrossedSucc ls₁ rs₁ ls₂ rs₂ u) v w
      succ_succ := fun u v w ↦ eProd.injective <| by
        rw [he_succ, he_succ, map_neg, he_succ, map_add, he_prec, he_succ,
          AntiDendriformRing.succ_succ]
      succ_eq_neg_prec_dot := fun u v w ↦ eProd.injective <| by
        rw [he_succ, he_succ, map_neg, he_prec, map_add, he_prec, he_succ,
          AntiDendriformRing.succ_eq_neg_prec_dot]
      prec_prec := fun u v w ↦ eProd.injective <| by
        rw [he_succ, he_succ, he_prec, he_prec, AntiDendriformRing.prec_prec]
      succ_prec := fun u v w ↦ eProd.injective <| by
        rw [he_prec, he_succ, he_succ, he_prec, AntiDendriformRing.succ_prec] },
      rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨(ls₁, rs₁, lp₁, rp₁, ls₂, rs₂, lp₂, rp₂), ⟨hMP, ?_⟩, ?_⟩
  · let _ : Fact (AntiDendriformModule.IsMatchedPair
      ls₁ rs₁ lp₁ rp₁ ls₂ rs₂ lp₂ rp₂) := ⟨hMP⟩
    exact ⟨fun u v ↦ he_succ (u.fst, u.snd) (v.fst, v.snd),
      fun u v ↦ he_prec (u.fst, u.snd) (v.fst, v.snd)⟩
  · rintro ⟨ls₁', rs₁', lp₁', rp₁', ls₂', rs₂', lp₂', rp₂'⟩ ⟨hMP', he'⟩
    let _ : Fact (AntiDendriformModule.IsMatchedPair
      ls₁' rs₁' lp₁' rp₁' ls₂' rs₂' lp₂' rp₂') := ⟨hMP'⟩
    let inl' := Bicrossed.inl ls₁' rs₁' lp₁' rp₁' ls₂' rs₂' lp₂' rp₂'
    let inr' := Bicrossed.inr ls₁' rs₁' lp₁' rp₁' ls₂' rs₂' lp₂' rp₂'
    have hp (x : A₁) (a : A₂) (c : C) (hc : f x + g a = c) : p₁ c = x ∧ p₂ c = a := by
      subst hc; exact ⟨by simp [p₁, map_add, LinearMap.linearProjOfIsCompl_apply_right'],
        by simp [p₂, map_add, LinearMap.linearProjOfIsCompl_apply_right']⟩
    have hux (x : A₁) (b : A₂) :
        f (rs₂' b x) + g (ls₁' x b) = AntiDendriformRing.succ (f x) (g b) := by
      simpa [inl', inr'] using he'.map_succ (inl' x) (inr' b)
    have huy (a : A₂) (y : A₁) :
        f (ls₂' a y) + g (rs₁' y a) = AntiDendriformRing.succ (g a) (f y) := by
      simpa [inl', inr'] using he'.map_succ (inr' a) (inl' y)
    have hpx (x : A₁) (b : A₂) :
        f (rp₂' b x) + g (lp₁' x b) = AntiDendriformRing.prec (f x) (g b) := by
      simpa [inl', inr'] using he'.map_prec (inl' x) (inr' b)
    have hpy (a : A₂) (y : A₁) :
        f (lp₂' a y) + g (rp₁' y a) = AntiDendriformRing.prec (g a) (f y) := by
      simpa [inl', inr'] using he'.map_prec (inr' a) (inl' y)
    refine Prod.ext (LinearMap.ext₂ fun x b ↦ (hp _ _ _ (hux x b)).2.symm)
      (Prod.ext (LinearMap.ext₂ fun y a ↦ (hp _ _ _ (huy a y)).2.symm)
      (Prod.ext (LinearMap.ext₂ fun x b ↦ (hp _ _ _ (hpx x b)).2.symm)
      (Prod.ext (LinearMap.ext₂ fun y a ↦ (hp _ _ _ (hpy a y)).2.symm)
      (Prod.ext (LinearMap.ext₂ fun a y ↦ (hp _ _ _ (huy a y)).1.symm)
      (Prod.ext (LinearMap.ext₂ fun b x ↦ (hp _ _ _ (hux x b)).1.symm)
      (Prod.ext (LinearMap.ext₂ fun a y ↦ (hp _ _ _ (hpy a y)).1.symm)
        (LinearMap.ext₂ fun b x ↦ (hp _ _ _ (hpx x b)).1.symm)))))))

/-- **Subalgebra factorization corollary**: if an anti-dendriform `R`-algebra `C` decomposes as an
internal direct sum `IsCompl U W` of two anti-dendriform subalgebras `U, W : Submodule R C`, then
there exists a unique matched pair structure on `(U, W)` such that `(x, a) ↦ x + a` is an
isomorphism `Bicrossed ... ≃ₗ[R] C`. -/
theorem existsUnique_isMatchedPair_of_isCompl_subalgebra
    {U W : Submodule R C} (hU : U.IsAntiDendriformSubalgebra) (hW : W.IsAntiDendriformSubalgebra)
    (hUW : IsCompl U W) :
    let _ := hU.toAntiDendriformRing; let _ := hU.toAntiDendriformModule
    let _ := hW.toAntiDendriformRing; let _ := hW.toAntiDendriformModule
    ∃! mp : (U →ₗ[R] Module.End R W) × (U →ₗ[R] Module.End R W) ×
        (U →ₗ[R] Module.End R W) × (U →ₗ[R] Module.End R W) ×
        (W →ₗ[R] Module.End R U) × (W →ₗ[R] Module.End R U) ×
        (W →ₗ[R] Module.End R U) × (W →ₗ[R] Module.End R U),
      ∃ hMP : AntiDendriformModule.IsMatchedPair mp.1 mp.2.1 mp.2.2.1 mp.2.2.2.1 mp.2.2.2.2.1
          mp.2.2.2.2.2.1 mp.2.2.2.2.2.2.1 mp.2.2.2.2.2.2.2,
        let _ : Fact (AntiDendriformModule.IsMatchedPair mp.1 mp.2.1 mp.2.2.1 mp.2.2.2.1
          mp.2.2.2.2.1 mp.2.2.2.2.2.1 mp.2.2.2.2.2.2.1 mp.2.2.2.2.2.2.2) := ⟨hMP⟩
        ∃ e : Bicrossed mp.1 mp.2.1 mp.2.2.1 mp.2.2.2.1 mp.2.2.2.2.1 mp.2.2.2.2.2.1
            mp.2.2.2.2.2.2.1 mp.2.2.2.2.2.2.2 ≃ₗ[R] C,
          (∀ u, e u = (u.fst : C) + (u.snd : C)) ∧ e.IsAntiDendriformEquiv := by
  let _ := hU.toAntiDendriformRing; let _ := hU.toAntiDendriformModule
  let _ := hW.toAntiDendriformRing; let _ := hW.toAntiDendriformModule
  have hCompl : IsCompl (LinearMap.range U.subtype) (LinearMap.range W.subtype) := by
    simpa only [Submodule.range_subtype] using hUW
  rcases existsUnique_isMatchedPair_of_isCompl_range ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      Subtype.val_injective ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ Subtype.val_injective hCompl
    with ⟨mp, ⟨hMP, he⟩, huniq⟩
  refine ⟨mp, ⟨hMP, ⟨bicrossedAddEquiv mp.1 mp.2.1 mp.2.2.1 mp.2.2.2.1 mp.2.2.2.2.1
    mp.2.2.2.2.2.1 mp.2.2.2.2.2.2.1 mp.2.2.2.2.2.2.2 U.subtype Subtype.val_injective
    W.subtype Subtype.val_injective hCompl, fun _ ↦ rfl, he⟩⟩, ?_⟩
  rintro mp' ⟨hMP', e', he'_apply, he'_iso⟩; refine huniq mp' ⟨hMP', ?_⟩
  let _ : Fact (AntiDendriformModule.IsMatchedPair mp'.1 mp'.2.1 mp'.2.2.1 mp'.2.2.2.1
    mp'.2.2.2.2.1 mp'.2.2.2.2.2.1 mp'.2.2.2.2.2.2.1 mp'.2.2.2.2.2.2.2) := ⟨hMP'⟩
  rwa [show bicrossedAddEquiv mp'.1 mp'.2.1 mp'.2.2.1 mp'.2.2.2.1 mp'.2.2.2.2.1 mp'.2.2.2.2.2.1
      mp'.2.2.2.2.2.2.1 mp'.2.2.2.2.2.2.2 U.subtype Subtype.val_injective
      W.subtype Subtype.val_injective hCompl = e' from LinearEquiv.ext fun u ↦ (he'_apply u).symm]

end Factorization
end BicrossedCarrier

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private abbrev WitnessCarrier :=
  Semidirect (0 : TruncatedCubic →ₗ[ℚ] Module.End ℚ TruncatedCubic) 0 0 0

private instance instWitnessFact :
    Fact (AntiDendriformModule.IsRepresentation
      (0 : TruncatedCubic →ₗ[ℚ] Module.End ℚ TruncatedCubic) 0 0 0) :=
  ⟨AntiDendriformModule.isRepresentation_zero⟩

private def liftWitnessAct (f : TruncatedCubic →ₗ[ℚ] Module.End ℚ TruncatedCubic) :
    WitnessCarrier →ₗ[ℚ] Module.End ℚ WitnessCarrier :=
  LinearMap.mk₂ ℚ (fun u v ↦ Semidirect.inr 0 0 0 0 (f u.fst v.snd))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])

/-- Positive `[Nontrivial]` witness for `AntiDendriformModule.IsMatchedPair`: two copies of a
non-abelian anti-dendriform `ℚ`-algebra carry a matched pair in which all eight action maps are
nonzero. -/
theorem exists_nonzero_isMatchedPair :
    ∃ (A : Type) (_ : AntiDendriformRing A) (_ : AntiDendriformModule ℚ A) (_ : Nontrivial A)
      (lSucc₁ rSucc₁ lPrec₁ rPrec₁ : A →ₗ[ℚ] Module.End ℚ A)
      (lSucc₂ rSucc₂ lPrec₂ rPrec₂ : A →ₗ[ℚ] Module.End ℚ A),
      (∃ x y : A, AntiDendriformRing.dot x y ≠ 0) ∧
      lSucc₁ ≠ 0 ∧ rSucc₁ ≠ 0 ∧ lPrec₁ ≠ 0 ∧ rPrec₁ ≠ 0 ∧
      lSucc₂ ≠ 0 ∧ rSucc₂ ≠ 0 ∧ lPrec₂ ≠ 0 ∧ rPrec₂ ≠ 0 ∧
      AntiDendriformModule.IsMatchedPair
        lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ := by
  let lS := liftWitnessAct (AntiDendriformModule.lSucc ℚ)
  let rS := liftWitnessAct (AntiDendriformModule.rSucc ℚ)
  let lP := liftWitnessAct (AntiDendriformModule.lPrec ℚ)
  let rP := liftWitnessAct (AntiDendriformModule.rPrec ℚ)
  have hdot := TruncatedCubic.dot_e₀_e₀_ne_zero
  have hnonab : ∃ x y : WitnessCarrier, AntiDendriformRing.dot x y ≠ 0 :=
    ⟨Semidirect.inl 0 0 0 0 TruncatedCubic.e₀, Semidirect.inl 0 0 0 0 TruncatedCubic.e₀,
      fun h ↦ hdot.2.2.1 (hdot.1 ▸ by simpa using congrArg Semidirect.fst h)⟩
  have hne {f : TruncatedCubic →ₗ[ℚ] Module.End ℚ TruncatedCubic} (hf : f ≠ 0) :
      liftWitnessAct f ≠ 0 := fun h0 ↦ hf <| LinearMap.ext₂ fun x y ↦ by
    simpa [liftWitnessAct] using congrArg Semidirect.snd
      (LinearMap.congr_fun (LinearMap.congr_fun h0 (Semidirect.inl 0 0 0 0 x))
        (Semidirect.inr 0 0 0 0 y))
  have hsucc_ne :
      AntiDendriformRing.succ TruncatedCubic.e₀ TruncatedCubic.e₀ ≠ 0 := fun hs ↦ by
    have hp : AntiDendriformRing.prec TruncatedCubic.e₀ TruncatedCubic.e₀ = 0 := by
      rw [← TruncatedCubic.isAntiZinbiel, hs]
    exact hdot.2.2.1 (hdot.1 ▸ by rw [AntiDendriformRing.dot_def, hs, hp, add_zero])
  have hprec_ne :
      AntiDendriformRing.prec TruncatedCubic.e₀ TruncatedCubic.e₀ ≠ 0 := fun hp ↦
    hsucc_ne (by rw [TruncatedCubic.isAntiZinbiel, hp])
  have hlS : lS ≠ 0 := hne fun h ↦
    hsucc_ne (by rw [← AntiDendriformModule.lSucc_apply ℚ, h]; rfl)
  have hrS : rS ≠ 0 := hne fun h ↦
    hsucc_ne (by rw [← AntiDendriformModule.rSucc_apply ℚ, h]; rfl)
  have hlP : lP ≠ 0 := hne fun h ↦
    hprec_ne (by rw [← AntiDendriformModule.lPrec_apply ℚ, h]; rfl)
  have hrP : rP ≠ 0 := hne fun h ↦
    hprec_ne (by rw [← AntiDendriformModule.rPrec_apply ℚ, h]; rfl)
  have hsemi := AntiDendriformModule.isRepresentation_iff_semidirect.mp
    (AntiDendriformModule.isRepresentation_regular ℚ TruncatedCubic)
  have hrep : AntiDendriformModule.IsRepresentation lS rS lP rP := by
    rw [AntiDendriformModule.isRepresentation_iff_semidirect]
    refine ⟨fun ⟨u, a⟩ ⟨v, b⟩ ⟨w, c⟩ ↦ Prod.ext (AntiDendriformRing.succ_succ u v w)
        (Semidirect.ext (by simp [lS, rS, liftWitnessAct])
          (by simpa [lS, rS, lP, rP, liftWitnessAct] using
            congrArg Prod.snd (hsemi.1 (u.fst, a.snd) (v.fst, b.snd) (w.fst, c.snd)))),
      fun ⟨u, a⟩ ⟨v, b⟩ ⟨w, c⟩ ↦ Prod.ext (AntiDendriformRing.succ_eq_neg_prec_dot u v w)
        (Semidirect.ext (by simp [lS, rS, lP, rP, liftWitnessAct])
          (by simpa [lS, rS, lP, rP, liftWitnessAct] using
            congrArg Prod.snd (hsemi.2.1 (u.fst, a.snd) (v.fst, b.snd) (w.fst, c.snd)))),
      fun ⟨u, a⟩ ⟨v, b⟩ ⟨w, c⟩ ↦ Prod.ext (AntiDendriformRing.prec_prec u v w)
        (Semidirect.ext (by simp [lS, rS, lP, rP, liftWitnessAct])
          (by simpa [lS, rS, lP, rP, liftWitnessAct] using
            congrArg Prod.snd (hsemi.2.2.1 (u.fst, a.snd) (v.fst, b.snd) (w.fst, c.snd)))),
      fun ⟨u, a⟩ ⟨v, b⟩ ⟨w, c⟩ ↦ Prod.ext (AntiDendriformRing.succ_prec u v w)
        (Semidirect.ext (by simp [lS, rS, lP, rP, liftWitnessAct])
          (by simpa [lS, rS, lP, rP, liftWitnessAct] using
            congrArg Prod.snd (hsemi.2.2.2 (u.fst, a.snd) (v.fst, b.snd) (w.fst, c.snd))))⟩
  have hnt : Nontrivial WitnessCarrier :=
    ⟨⟨TruncatedCubic.e₀, 0⟩, 0, fun h ↦ hdot.2.2.1 <| by
      have hx : TruncatedCubic.e₀ = 0 := congrArg Semidirect.fst h
      rw [← hdot.1, hx, AntiDendriformRing.dot_zero]⟩
  have hhalf : AntiDendriformModule.IsHalfMatchedPair lS rS lP rP lS rS lP rP := by
    refine ⟨fun _ _ _ ↦ ⟨?_, ?_, ?_⟩, fun _ _ _ ↦ ⟨?_, ?_, ?_⟩,
      fun _ _ _ ↦ ⟨?_, ?_, ?_⟩, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;>
      (apply Semidirect.ext <;> simp [lS, rS, lP, rP, liftWitnessAct])
  exact ⟨WitnessCarrier, inferInstance, inferInstance, hnt, lS, rS, lP, rP, lS, rS, lP, rP,
    hnonab, hlS, hrS, hlP, hrP, hlS, hrS, hlP, hrP, hrep, hrep, hhalf, hhalf⟩

/-- Negative `[Nontrivial]` witness for `AntiDendriformModule.IsMatchedPair` proving sharpness of
`(M1)`–`(M12)` beyond individual representation axioms: two copies of the regular representation
of `TruncatedCubic` each satisfy `IsRepresentation`, yet fail `IsMatchedPair`. -/
theorem exists_not_isMatchedPair :
    ∃ (lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ :
        TruncatedCubic →ₗ[ℚ] Module.End ℚ TruncatedCubic),
      AntiDendriformModule.IsRepresentation lSucc₁ rSucc₁ lPrec₁ rPrec₁ ∧
      AntiDendriformModule.IsRepresentation lSucc₂ rSucc₂ lPrec₂ rPrec₂ ∧
      ¬ AntiDendriformModule.IsMatchedPair
          lSucc₁ rSucc₁ lPrec₁ rPrec₁ lSucc₂ rSucc₂ lPrec₂ rPrec₂ := by
  refine ⟨AntiDendriformModule.lSucc ℚ, AntiDendriformModule.rSucc ℚ,
    AntiDendriformModule.lPrec ℚ, AntiDendriformModule.rPrec ℚ,
    AntiDendriformModule.lSucc ℚ, AntiDendriformModule.rSucc ℚ,
    AntiDendriformModule.lPrec ℚ, AntiDendriformModule.rPrec ℚ,
    AntiDendriformModule.isRepresentation_regular ℚ TruncatedCubic,
    AntiDendriformModule.isRepresentation_regular ℚ TruncatedCubic, fun hMP ↦ ?_⟩
  let e := TruncatedCubic.e₀
  have h1 := congrArg AntiDendriformTotal.ofTotal.symm <| hMP.isAssocMatchedPair_dot.am3
    (AntiDendriformTotal.ofTotal e) (AntiDendriformTotal.ofTotal e)
    (AntiDendriformTotal.ofTotal e)
  simp only [AntiDendriformTotal.symm_add, AntiDendriformTotal.symm_mul,
    AntiDendriformTotal.liftTotalEnd_apply, AntiDendriformTotal.ofTotal_symm_ofTotal,
    LinearMap.add_apply, AntiDendriformModule.lSucc_apply, AntiDendriformModule.lPrec_apply,
    AntiDendriformModule.rSucc_apply, AntiDendriformModule.rPrec_apply,
    ← AntiDendriformRing.dot_def, ← AntiDendriformRing.dot_assoc] at h1
  have hsub : AntiDendriformRing.dot (AntiDendriformRing.dot e e) e =
      (AntiDendriformRing.dot (AntiDendriformRing.dot e e) e +
        AntiDendriformRing.dot (AntiDendriformRing.dot e e) e) -
      AntiDendriformRing.dot (AntiDendriformRing.dot e e) e := by abel
  rw [← h1, sub_self] at hsub
  exact TruncatedCubic.dot_e₀_e₀_ne_zero.2.2.2
    (TruncatedCubic.dot_e₀_e₀_ne_zero.2.1 ▸ hsub)

end Witnesses
end AntiDendriform

end
