module

public import PaperLib.Algebra.NonAssociative.HomLeibniz.Basic
public import PaperLib.Algebra.Lie.HomLieSuperalgebra.Defs
public import PaperLib.Algebra.NonAssociative.HomSuperalgebra.Basic

/-!
# Left, Right, and Symmetric Hom-Leibniz Superalgebras

Foundational characteristic-free theory of left, right, and symmetric (two-sided) Hom-Leibniz
superalgebras over an arbitrary commutative ring `R`, without building multiplicativity into the
base structures.

## Main declarations

- `Superalgebra.LeftHomLeibnizSuperalgebra`, `Superalgebra.RightHomLeibnizSuperalgebra`,
  `Superalgebra.SymmetricHomLeibnizSuperalgebra`: structures extending `HomModule R L` on an
  internally `ZMod 2`-graded `R`-module `(L, ℒ)` with an even `R`-linear twisting endomorphism
  and an even `R`-bilinear bracket satisfying the graded left, right, or two-sided Hom-Leibniz
  identity.
- `Superalgebra.LeftHomLeibnizSuperalgebra.IsMultiplicative`,
  `Superalgebra.LeftHomLeibnizSuperalgebra.IsAbelian`,
  `Superalgebra.LeftHomLeibnizSuperalgebra.IsSymmetric`,
  `Superalgebra.RightHomLeibnizSuperalgebra.IsMultiplicative`: structural mixins, canonical
  constructions (`abelian`, `toSymmetric`), and the graded symmetry characterization
  `Superalgebra.LeftHomLeibnizSuperalgebra.isSymmetric_iff_mem`.
- `Superalgebra.LeftHomLeibnizSuperalgebra.Hom`,
  `Superalgebra.LeftHomLeibnizSuperalgebra.Equiv`: bundled morphisms and equivalences preserving
  homogeneous components, twists, and superbrackets, together with invariance of
  `IsMultiplicative`, `IsAbelian`, and `IsSymmetric`.
- Bridges to `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra`,
  `PaperLib.Superalgebra.HomLieSuperalgebra`, and `LeftHomLeibnizAlgebra` (via `purelyEvenGrading`
  and `evenSubalgebra`).
- Endomorphism commutant Hom-Lie superalgebra: `Superalgebra.twistCommutantSubmodule`,
  `Superalgebra.isGradedSubmodule_twistCommutantSubmodule`,
  `Superalgebra.twistCommutantGrading`, `Superalgebra.decompositionTwistCommutantGrading`,
  `Superalgebra.twistCommutantLieSuperalgebra`, `Superalgebra.twistCommutantLeftMul`,
  `Superalgebra.twistCommutantHomLieSuperalgebra`, and the non-multiplicativity sharpness theorem
  `Superalgebra.not_isMultiplicative_twistCommutantHomLieSuperalgebra`.
-/

public section

universe u v w w₁

namespace Superalgebra

open _root_.PaperLib.Superalgebra (HomLieSuperalgebra)

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma proj_even_linearMap {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (𝒩 : ZMod 2 → Submodule R N) [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → f x ∈ 𝒩 i) (i : ZMod 2) (x : M) :
    proj 𝒩 i (f x) = f (proj ℳ i x) := by
  have h0 : f (proj ℳ 0 x) ∈ 𝒩 0 := hf (proj_mem ℳ 0 x)
  have h1 : f (proj ℳ 1 x) ∈ 𝒩 1 := hf (proj_mem ℳ 1 x)
  conv_lhs => rw [← proj_zero_add_proj_one ℳ x, map_add, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒩 h0, proj_of_mem_ne 𝒩 h1 (by decide), add_zero]
  · rw [proj_of_mem_ne 𝒩 h0 (by decide), proj_of_mem_same 𝒩 h1, zero_add]

/-! ### 1. Left, Right, and Symmetric Hom-Leibniz Superalgebras -/

section HomLeibnizSuperStructures

/-- A *left Hom-Leibniz superalgebra* over a commutative ring `R` is an internally
`ZMod 2`-graded Hom-module `(L, ℒ, α)` equipped with an even `R`-bilinear bracket `[·, ·]`
satisfying `[α(x), [y, z]] = [[x, y], α(z)] + (-1)^{|x||y|} [α(y), [x, z]]`. -/
@[ext]
structure LeftHomLeibnizSuperalgebra (R : Type u) {L : Type v}
    [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    extends HomModule R L where
  /-- The `R`-bilinear superbracket `L × L → L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The superbracket preserves the `ZMod 2`-grading: `[ℒ i, ℒ j] ⊆ ℒ (i + j)`. -/
  bracket_mem_grading' : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j)
  /-- The twisting endomorphism is even: `α(ℒ i) ⊆ ℒ i`. -/
  twist_mem_grading' : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i
  /-- Graded left Hom-Leibniz identity:
  `[α(x), [y, z]] = [[x, y], α(z)] + (-1)^{ij} [α(y), [x, z]]` for `x ∈ ℒ i`, `y ∈ ℒ j`. -/
  left_leibniz' : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (z : L), x ∈ ℒ i → y ∈ ℒ j →
    bracket (twist x) (bracket y z) =
      bracket (bracket x y) (twist z) + koszulSign i j • bracket (twist y) (bracket x z)

/-- A *right Hom-Leibniz superalgebra* over a commutative ring `R` is an internally
`ZMod 2`-graded Hom-module `(L, ℒ, α)` equipped with an even `R`-bilinear bracket `[·, ·]`
satisfying `[α(x), [y, z]] = [[x, y], α(z)] - (-1)^{|y||z|} [[x, z], α(y)]`. -/
@[ext]
structure RightHomLeibnizSuperalgebra (R : Type u) {L : Type v}
    [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    extends HomModule R L where
  /-- The `R`-bilinear superbracket `L × L → L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The superbracket preserves the `ZMod 2`-grading: `[ℒ i, ℒ j] ⊆ ℒ (i + j)`. -/
  bracket_mem_grading' : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j)
  /-- The twisting endomorphism is even: `α(ℒ i) ⊆ ℒ i`. -/
  twist_mem_grading' : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i
  /-- Graded right Hom-Leibniz identity:
  `[α(x), [y, z]] = [[x, y], α(z)] - (-1)^{jk} [[x, z], α(y)]` for `y ∈ ℒ j`, `z ∈ ℒ k`. -/
  right_leibniz' : ∀ ⦃j k : ZMod 2⦄ (x : L) ⦃y z : L⦄, y ∈ ℒ j → z ∈ ℒ k →
    bracket (twist x) (bracket y z) =
      bracket (bracket x y) (twist z) - koszulSign j k • bracket (bracket x z) (twist y)

/-- A *symmetric (two-sided) Hom-Leibniz superalgebra* over a commutative ring `R` is a left
Hom-Leibniz superalgebra that also satisfies the graded right Hom-Leibniz identity. -/
@[ext]
structure SymmetricHomLeibnizSuperalgebra (R : Type u) {L : Type v}
    [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    extends LeftHomLeibnizSuperalgebra R ℒ where
  /-- Graded right Hom-Leibniz identity:
  `[α(x), [y, z]] = [[x, y], α(z)] - (-1)^{jk} [[x, z], α(y)]` for `y ∈ ℒ j`, `z ∈ ℒ k`. -/
  right_leibniz' : ∀ ⦃j k : ZMod 2⦄ (x : L) ⦃y z : L⦄, y ∈ ℒ j → z ∈ ℒ k →
    bracket (twist x) (bracket y z) =
      bracket (bracket x y) (twist z) - koszulSign j k • bracket (bracket x z) (twist y)

end HomLeibnizSuperStructures

namespace LeftHomLeibnizSuperalgebra

section Basic

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

/-- The superbracket of a left Hom-Leibniz superalgebra preserves the `ZMod 2`-grading. -/
theorem bracket_mem_grading (H : LeftHomLeibnizSuperalgebra R ℒ)
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) : H.bracket x y ∈ ℒ (i + j) :=
  H.bracket_mem_grading' hx hy

/-- The twisting endomorphism of a left Hom-Leibniz superalgebra preserves each component `ℒ i`. -/
theorem twist_mem_grading (H : LeftHomLeibnizSuperalgebra R ℒ)
    {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : H.twist x ∈ ℒ i :=
  H.twist_mem_grading' hx

/-- The twisting endomorphism of a left Hom-Leibniz superalgebra is homogeneous of parity `0`. -/
theorem isHomogeneous_twist (H : LeftHomLeibnizSuperalgebra R ℒ) :
    TauCeti.LinearMap.IsHomogeneous H.twist ℒ ℒ 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]; exact H.twist_mem_grading hx

/-- The superbracket of a left Hom-Leibniz superalgebra is homogeneous of parity `0`. -/
theorem isHomogeneous_bracket (H : LeftHomLeibnizSuperalgebra R ℒ) :
    IsHomogeneousBilinearMap ℒ 0 H.bracket :=
  fun _ _ _ _ hx hy ↦ by rw [add_zero]; exact H.bracket_mem_grading hx hy

/-- The graded left Hom-Leibniz identity. -/
theorem left_leibniz (H : LeftHomLeibnizSuperalgebra R ℒ)
    {i j : ZMod 2} {x y : L} (z : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) +
        koszulSign i j • H.bracket (H.twist y) (H.bracket x z) :=
  H.left_leibniz' z hx hy

/-- The graded left Hom-Leibniz identity with homogeneous hypotheses first. -/
theorem left_leibniz_of_mem (H : LeftHomLeibnizSuperalgebra R ℒ)
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (z : L) :
    H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) +
        koszulSign i j • H.bracket (H.twist y) (H.bracket x z) :=
  H.left_leibniz' z hx hy

/-- Construct a `LeftHomLeibnizSuperalgebra` by verifying the graded left Hom-Leibniz identity
on homogeneous triples `(x, y, z)`. -/
@[expose] def mkOfMem (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j))
    (htw : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i)
    (hleib : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      bracket (twist x) (bracket y z) =
        bracket (bracket x y) (twist z) + koszulSign i j • bracket (twist y) (bracket x z)) :
    LeftHomLeibnizSuperalgebra R ℒ where
  twist := twist
  bracket := bracket
  bracket_mem_grading' := hbr
  twist_mem_grading' := htw
  left_leibniz' := fun {_ _ _ _} z hx hy ↦ by
    rw [← proj_zero_add_proj_one ℒ z]
    simp only [map_add, smul_add, hleib hx hy (proj_mem ℒ 0 z), hleib hx hy (proj_mem ℒ 1 z)]
    abel

@[simp, grind =] theorem mkOfMem_twist (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j))
    (htw : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i)
    (hleib : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      bracket (twist x) (bracket y z) =
        bracket (bracket x y) (twist z) + koszulSign i j • bracket (twist y) (bracket x z)) :
    (mkOfMem (ℒ := ℒ) twist bracket hbr htw hleib).twist = twist := rfl

@[simp, grind =] theorem mkOfMem_bracket (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j))
    (htw : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i)
    (hleib : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      bracket (twist x) (bracket y z) =
        bracket (bracket x y) (twist z) + koszulSign i j • bracket (twist y) (bracket x z)) :
    (mkOfMem (ℒ := ℒ) twist bracket hbr htw hleib).bracket = bracket := rfl

/-- Left zero bracket vanishes. -/
theorem bracket_zero_left (H : LeftHomLeibnizSuperalgebra R ℒ) (y : L) :
    H.bracket 0 y = 0 := by simp

/-- Right zero bracket vanishes. -/
@[simp] theorem bracket_zero_right (H : LeftHomLeibnizSuperalgebra R ℒ) (x : L) :
    H.bracket x 0 = 0 := by simp

/-- Homogeneous projections commute with the twisting map of a left Hom-Leibniz superalgebra. -/
@[simp, grind =] theorem proj_twist (H : LeftHomLeibnizSuperalgebra R ℒ) (i : ZMod 2) (x : L) :
    proj ℒ i (H.twist x) = H.twist (proj ℒ i x) :=
  proj_even_linearMap ℒ ℒ (fun _ _ hx ↦ H.twist_mem_grading hx) i x

/-- A left Hom-Leibniz superalgebra is *multiplicative* if `α([x, y]) = [α(x), α(y)]`. -/
class IsMultiplicative (H : LeftHomLeibnizSuperalgebra R ℒ) : Prop where
  /-- Multiplicativity of the twisting map with respect to the superbracket. -/
  map_bracket' : ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y)

/-- Characterization of `LeftHomLeibnizSuperalgebra.IsMultiplicative`. -/
@[grind =] theorem isMultiplicative_iff (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.IsMultiplicative ↔
      ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  ⟨fun h ↦ h.map_bracket', fun h ↦ ⟨h⟩⟩

/-- Multiplicativity of the twisting map in a multiplicative left Hom-Leibniz superalgebra. -/
@[simp, grind =] theorem IsMultiplicative.map_bracket {H : LeftHomLeibnizSuperalgebra R ℒ}
    [H.IsMultiplicative] (x y : L) :
    H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  IsMultiplicative.map_bracket' x y

/-- Iterates `α^n` preserve the superbracket in a multiplicative left Hom-Leibniz superalgebra. -/
@[simp, grind =] theorem IsMultiplicative.map_twistPow_bracket
    {H : LeftHomLeibnizSuperalgebra R ℒ} [H.IsMultiplicative] (n : ℕ) (x y : L) :
    H.twistPow n (H.bracket x y) = H.bracket (H.twistPow n x) (H.twistPow n y) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- A left Hom-Leibniz superalgebra is *abelian* if `[x, y] = 0` for all `x, y : L`. -/
class IsAbelian (H : LeftHomLeibnizSuperalgebra R ℒ) : Prop where
  /-- Vanishing of all superbrackets. -/
  bracket_eq_zero : ∀ x y : L, H.bracket x y = 0

/-- Characterization of `LeftHomLeibnizSuperalgebra.IsAbelian`. -/
@[grind =] theorem isAbelian_iff (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.IsAbelian ↔ ∀ x y : L, H.bracket x y = 0 := ⟨fun h ↦ h.bracket_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Evaluation of the superbracket in an abelian left Hom-Leibniz superalgebra. -/
theorem IsAbelian.bracket_apply {H : LeftHomLeibnizSuperalgebra R ℒ} [H.IsAbelian] (x y : L) :
    H.bracket x y = 0 := IsAbelian.bracket_eq_zero x y

/-- Every abelian left Hom-Leibniz superalgebra is multiplicative. -/
instance (priority := 100) IsAbelian.instIsMultiplicative {H : LeftHomLeibnizSuperalgebra R ℒ}
    [H.IsAbelian] : H.IsMultiplicative where
  map_bracket' x y := by simp [IsAbelian.bracket_apply]

/-- A left Hom-Leibniz superalgebra is *symmetric* (two-sided) if it also satisfies the graded
right Hom-Leibniz identity. -/
@[expose] def IsSymmetric (H : LeftHomLeibnizSuperalgebra R ℒ) : Prop :=
  ∀ ⦃j k : ZMod 2⦄ (x : L) ⦃y z : L⦄, y ∈ ℒ j → z ∈ ℒ k →
    H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) -
        koszulSign j k • H.bracket (H.bracket x z) (H.twist y)

/-- Definitional unfolding of `LeftHomLeibnizSuperalgebra.IsSymmetric`. -/
theorem isSymmetric_def (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.IsSymmetric =
      (∀ ⦃j k : ZMod 2⦄ (x : L) ⦃y z : L⦄, y ∈ ℒ j → z ∈ ℒ k →
        H.bracket (H.twist x) (H.bracket y z) =
          H.bracket (H.bracket x y) (H.twist z) -
            koszulSign j k • H.bracket (H.bracket x z) (H.twist y)) := rfl

/-- Characterization of `LeftHomLeibnizSuperalgebra.IsSymmetric` with explicit binders. -/
@[grind =] theorem isSymmetric_iff (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.IsSymmetric ↔
      ∀ (j k : ZMod 2) (x y z : L), y ∈ ℒ j → z ∈ ℒ k →
        H.bracket (H.twist x) (H.bracket y z) =
          H.bracket (H.bracket x y) (H.twist z) -
            koszulSign j k • H.bracket (H.bracket x z) (H.twist y) :=
  ⟨fun h _ _ x _ _ hy hz ↦ h x hy hz, fun h _ _ x _ _ hy hz ↦ h _ _ x _ _ hy hz⟩

/-- Characterization of symmetry for left Hom-Leibniz superalgebras on homogeneous triples:
`H.IsSymmetric` holds iff `[α(y), [x, z]] = -((-1)^{(i + k) j} [[x, z], α(y)])` for all
homogeneous `x ∈ ℒ i`, `y ∈ ℒ j`, `z ∈ ℒ k`. -/
theorem isSymmetric_iff_mem (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.IsSymmetric ↔
      ∀ (i j k : ZMod 2) (x y z : L), x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
        H.bracket (H.twist y) (H.bracket x z) =
          -(koszulSign (i + k) j • H.bracket (H.bracket x z) (H.twist y)) := by
  rw [isSymmetric_iff]
  refine ⟨fun hs i j k x y z hx hy hz ↦ ?_, fun hk j k x y z hy hz ↦ ?_⟩
  · have hl := H.left_leibniz z hx hy
    have hr := hs j k x y z hy hz
    rw [hr, sub_eq_add_neg] at hl
    have hsmul := congrArg (koszulSign i j • ·) (add_left_cancel hl).symm
    simp only [smul_smul, smul_neg, koszulSign_mul_self, one_smul] at hsmul
    have hsign : koszulSign i j * koszulSign j k = koszulSign (i + k) j := by
      rw [koszulSign_add_left, koszulSign_comm k j]
    rwa [hsign] at hsmul
  · have hhom : ∀ {i : ZMod 2} {a : L}, a ∈ ℒ i →
        H.bracket (H.twist a) (H.bracket y z) =
          H.bracket (H.bracket a y) (H.twist z) -
            koszulSign j k • H.bracket (H.bracket a z) (H.twist y) := fun {i a} ha ↦ by
      have hl := H.left_leibniz z ha hy
      have hsign : koszulSign i j * koszulSign (i + k) j = koszulSign j k := by
        rw [koszulSign_add_left, ← mul_assoc, koszulSign_mul_self, one_mul, koszulSign_comm k j]
      rw [hk i j k a y z ha hy hz, smul_neg, smul_smul, hsign, ← sub_eq_add_neg] at hl
      exact hl
    rw [← proj_zero_add_proj_one ℒ x]
    simp only [map_add, LinearMap.add_apply, smul_add,
      hhom (proj_mem ℒ 0 x), hhom (proj_mem ℒ 1 x)]
    abel

/-- Every abelian left Hom-Leibniz superalgebra is symmetric. -/
theorem IsAbelian.isSymmetric {H : LeftHomLeibnizSuperalgebra R ℒ} [H.IsAbelian] :
    H.IsSymmetric :=
  (H.isSymmetric_iff).mpr fun _ _ _ _ _ _ _ ↦ by simp [IsAbelian.bracket_apply]

/-- View a symmetric left Hom-Leibniz superalgebra as a `SymmetricHomLeibnizSuperalgebra`. -/
@[expose] def toSymmetric (H : LeftHomLeibnizSuperalgebra R ℒ) (hs : H.IsSymmetric) :
    SymmetricHomLeibnizSuperalgebra R ℒ where
  toLeftHomLeibnizSuperalgebra := H
  right_leibniz' := hs

@[simp, grind =] theorem toSymmetric_twist (H : LeftHomLeibnizSuperalgebra R ℒ)
    (hs : H.IsSymmetric) (x : L) : (H.toSymmetric hs).twist x = H.twist x := rfl

@[simp, grind =] theorem toSymmetric_bracket (H : LeftHomLeibnizSuperalgebra R ℒ)
    (hs : H.IsSymmetric) (x y : L) : (H.toSymmetric hs).bracket x y = H.bracket x y := rfl

variable (ℒ) in
/-- The abelian left Hom-Leibniz superalgebra on `(L, ℒ)` with even twist `α` and zero bracket. -/
@[expose] def abelian (α : L →ₗ[R] L) (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) :
    LeftHomLeibnizSuperalgebra R ℒ where
  twist := α
  bracket := 0
  bracket_mem_grading' := fun _ _ _ _ _ _ ↦ zero_mem _
  twist_mem_grading' := hα
  left_leibniz' _ _ _ _ _ := by simp

@[simp, grind =] theorem abelian_twist (α : L →ₗ[R] L)
    (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) (x : L) :
    (abelian ℒ α hα).twist x = α x := rfl

@[simp, grind =] theorem abelian_bracket (α : L →ₗ[R] L)
    (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) (x y : L) :
    (abelian ℒ α hα).bracket x y = 0 := rfl

instance instIsAbelianAbelian (α : L →ₗ[R] L)
    (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) :
    (abelian ℒ α hα).IsAbelian where
  bracket_eq_zero _ _ := rfl

instance instInhabited : Inhabited (LeftHomLeibnizSuperalgebra R ℒ) :=
  ⟨abelian ℒ LinearMap.id fun _ _ hx ↦ hx⟩

end Basic

end LeftHomLeibnizSuperalgebra

namespace RightHomLeibnizSuperalgebra

section Basic

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

/-- The superbracket of a right Hom-Leibniz superalgebra preserves the `ZMod 2`-grading. -/
theorem bracket_mem_grading (H : RightHomLeibnizSuperalgebra R ℒ)
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) : H.bracket x y ∈ ℒ (i + j) :=
  H.bracket_mem_grading' hx hy

/-- The twisting endomorphism of a right Hom-Leibniz superalgebra preserves each component `ℒ i`. -/
theorem twist_mem_grading (H : RightHomLeibnizSuperalgebra R ℒ)
    {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : H.twist x ∈ ℒ i :=
  H.twist_mem_grading' hx

/-- The twisting endomorphism of a right Hom-Leibniz superalgebra is homogeneous of parity `0`. -/
theorem isHomogeneous_twist (H : RightHomLeibnizSuperalgebra R ℒ) :
    TauCeti.LinearMap.IsHomogeneous H.twist ℒ ℒ 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]; exact H.twist_mem_grading hx

/-- The superbracket of a right Hom-Leibniz superalgebra is homogeneous of parity `0`. -/
theorem isHomogeneous_bracket (H : RightHomLeibnizSuperalgebra R ℒ) :
    IsHomogeneousBilinearMap ℒ 0 H.bracket :=
  fun _ _ _ _ hx hy ↦ by rw [add_zero]; exact H.bracket_mem_grading hx hy

/-- The graded right Hom-Leibniz identity. -/
theorem right_leibniz (H : RightHomLeibnizSuperalgebra R ℒ)
    {j k : ZMod 2} (x : L) {y z : L} (hy : y ∈ ℒ j) (hz : z ∈ ℒ k) :
    H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) -
        koszulSign j k • H.bracket (H.bracket x z) (H.twist y) :=
  H.right_leibniz' x hy hz

/-- Construct a `RightHomLeibnizSuperalgebra` by verifying the graded right Hom-Leibniz identity
on homogeneous triples `(x, y, z)`. -/
@[expose] def mkOfMem (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j))
    (htw : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i)
    (hleib : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      bracket (twist x) (bracket y z) =
        bracket (bracket x y) (twist z) - koszulSign j k • bracket (bracket x z) (twist y)) :
    RightHomLeibnizSuperalgebra R ℒ where
  twist := twist
  bracket := bracket
  bracket_mem_grading' := hbr
  twist_mem_grading' := htw
  right_leibniz' := fun {_ _} x {_ _} hy hz ↦ by
    rw [← proj_zero_add_proj_one ℒ x]
    simp only [map_add, LinearMap.add_apply, smul_add,
      hleib (proj_mem ℒ 0 x) hy hz, hleib (proj_mem ℒ 1 x) hy hz]
    abel

@[simp, grind =] theorem mkOfMem_twist (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j))
    (htw : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i)
    (hleib : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      bracket (twist x) (bracket y z) =
        bracket (bracket x y) (twist z) - koszulSign j k • bracket (bracket x z) (twist y)) :
    (mkOfMem (ℒ := ℒ) twist bracket hbr htw hleib).twist = twist := rfl

@[simp, grind =] theorem mkOfMem_bracket (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j))
    (htw : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i)
    (hleib : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      bracket (twist x) (bracket y z) =
        bracket (bracket x y) (twist z) - koszulSign j k • bracket (bracket x z) (twist y)) :
    (mkOfMem (ℒ := ℒ) twist bracket hbr htw hleib).bracket = bracket := rfl

/-- Left zero bracket vanishes. -/
theorem bracket_zero_left (H : RightHomLeibnizSuperalgebra R ℒ) (y : L) :
    H.bracket 0 y = 0 := by simp

/-- Right zero bracket vanishes. -/
@[simp] theorem bracket_zero_right (H : RightHomLeibnizSuperalgebra R ℒ) (x : L) :
    H.bracket x 0 = 0 := by simp

/-- Homogeneous projections commute with the twisting map of a right Hom-Leibniz superalgebra. -/
@[simp, grind =] theorem proj_twist (H : RightHomLeibnizSuperalgebra R ℒ) (i : ZMod 2) (x : L) :
    proj ℒ i (H.twist x) = H.twist (proj ℒ i x) :=
  proj_even_linearMap ℒ ℒ (fun _ _ hx ↦ H.twist_mem_grading hx) i x

/-- A right Hom-Leibniz superalgebra is *multiplicative* if `α([x, y]) = [α(x), α(y)]`. -/
class IsMultiplicative (H : RightHomLeibnizSuperalgebra R ℒ) : Prop where
  /-- Multiplicativity of the twisting map with respect to the superbracket. -/
  map_bracket' : ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y)

/-- Characterization of `RightHomLeibnizSuperalgebra.IsMultiplicative`. -/
@[grind =] theorem isMultiplicative_iff (H : RightHomLeibnizSuperalgebra R ℒ) :
    H.IsMultiplicative ↔
      ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  ⟨fun h ↦ h.map_bracket', fun h ↦ ⟨h⟩⟩

/-- Multiplicativity of the twisting map in a multiplicative right Hom-Leibniz superalgebra. -/
@[simp, grind =] theorem IsMultiplicative.map_bracket {H : RightHomLeibnizSuperalgebra R ℒ}
    [H.IsMultiplicative] (x y : L) :
    H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  IsMultiplicative.map_bracket' x y

/-- Iterates `α^n` preserve the superbracket in a multiplicative right Hom-Leibniz superalgebra. -/
@[simp, grind =] theorem IsMultiplicative.map_twistPow_bracket
    {H : RightHomLeibnizSuperalgebra R ℒ} [H.IsMultiplicative] (n : ℕ) (x y : L) :
    H.twistPow n (H.bracket x y) = H.bracket (H.twistPow n x) (H.twistPow n y) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

variable (ℒ) in
/-- The abelian right Hom-Leibniz superalgebra on `(L, ℒ)` with even twist `α` and zero bracket. -/
@[expose] def abelian (α : L →ₗ[R] L) (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) :
    RightHomLeibnizSuperalgebra R ℒ where
  twist := α
  bracket := 0
  bracket_mem_grading' := fun _ _ _ _ _ _ ↦ zero_mem _
  twist_mem_grading' := hα
  right_leibniz' _ _ _ _ _ := by simp

@[simp, grind =] theorem abelian_twist (α : L →ₗ[R] L)
    (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) (x : L) :
    (abelian ℒ α hα).twist x = α x := rfl

@[simp, grind =] theorem abelian_bracket (α : L →ₗ[R] L)
    (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) (x y : L) :
    (abelian ℒ α hα).bracket x y = 0 := rfl

/-- Every abelian right Hom-Leibniz superalgebra is multiplicative. -/
instance instIsMultiplicativeAbelian (α : L →ₗ[R] L)
    (hα : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i) :
    (abelian ℒ α hα).IsMultiplicative where
  map_bracket' _ _ := by simp

instance instInhabited : Inhabited (RightHomLeibnizSuperalgebra R ℒ) :=
  ⟨abelian ℒ LinearMap.id fun _ _ hx ↦ hx⟩

end Basic

end RightHomLeibnizSuperalgebra

namespace SymmetricHomLeibnizSuperalgebra

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

/-- View a symmetric Hom-Leibniz superalgebra as a right Hom-Leibniz superalgebra. -/
@[expose] def toRightHomLeibnizSuperalgebra (H : SymmetricHomLeibnizSuperalgebra R ℒ) :
    RightHomLeibnizSuperalgebra R ℒ where
  toHomModule := H.toHomModule
  bracket := H.bracket
  bracket_mem_grading' := H.bracket_mem_grading'
  twist_mem_grading' := H.twist_mem_grading'
  right_leibniz' := H.right_leibniz'

@[simp, grind =] theorem toRightHomLeibnizSuperalgebra_twist
    (H : SymmetricHomLeibnizSuperalgebra R ℒ) (x : L) :
    H.toRightHomLeibnizSuperalgebra.twist x = H.twist x := rfl

@[simp, grind =] theorem toRightHomLeibnizSuperalgebra_bracket
    (H : SymmetricHomLeibnizSuperalgebra R ℒ) (x y : L) :
    H.toRightHomLeibnizSuperalgebra.bracket x y = H.bracket x y := rfl

/-- Every symmetric Hom-Leibniz superalgebra satisfies `IsSymmetric` on its underlying left
Hom-Leibniz superalgebra. -/
theorem isSymmetric (H : SymmetricHomLeibnizSuperalgebra R ℒ) :
    H.toLeftHomLeibnizSuperalgebra.IsSymmetric := H.right_leibniz'

instance instInhabited : Inhabited (SymmetricHomLeibnizSuperalgebra R ℒ) :=
  ⟨(LeftHomLeibnizSuperalgebra.abelian ℒ LinearMap.id fun _ _ hx ↦ hx).toSymmetric
    LeftHomLeibnizSuperalgebra.IsAbelian.isSymmetric⟩

end SymmetricHomLeibnizSuperalgebra

/-! ### 2. Morphisms and Equivalences of Left Hom-Leibniz Superalgebras -/

namespace LeftHomLeibnizSuperalgebra

/-- A homomorphism of left Hom-Leibniz superalgebras over `R` is an even `R`-linear map
intertwining the twisting endomorphisms and preserving the superbrackets. -/
structure Hom {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    (H₁ : LeftHomLeibnizSuperalgebra R ℒ₁) (H₂ : LeftHomLeibnizSuperalgebra R ℒ₂)
    extends HomModuleHom H₁.toHomModule H₂.toHomModule where
  /-- The homomorphism preserves homogeneous components `ℒ₁ i`. -/
  map_mem_grading' : ∀ ⦃i : ZMod 2⦄ ⦃x : L₁⦄, x ∈ ℒ₁ i → toLinearMap x ∈ ℒ₂ i
  /-- Compatibility with superbrackets: `f([x, y]) = [f(x), f(y)]`. -/
  map_bracket' : ∀ x y : L₁,
    toLinearMap (H₁.bracket x y) = H₂.bracket (toLinearMap x) (toLinearMap y)

namespace Hom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
variable {H₁ : LeftHomLeibnizSuperalgebra R ℒ₁} {H₂ : LeftHomLeibnizSuperalgebra R ℒ₂}
variable {H₃ : LeftHomLeibnizSuperalgebra R ℒ₃}

instance instFunLike : FunLike (Hom H₁ H₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (Hom H₁ H₂) R L₁ L₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two left Hom-Leibniz superalgebra homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : Hom H₁ H₂} (h : ∀ x : L₁, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem coe_toHomModuleHom (f : Hom H₁ H₂) (x : L₁) :
    f.toHomModuleHom x = f x := rfl

theorem coe_toLinearMap (f : Hom H₁ H₂) (x : L₁) : f.toLinearMap x = f x := rfl

/-- A left Hom-Leibniz superalgebra homomorphism preserves homogeneous components `ℒ₁ i`. -/
theorem map_mem_grading (f : Hom H₁ H₂) {i : ZMod 2} {x : L₁} (hx : x ∈ ℒ₁ i) : f x ∈ ℒ₂ i :=
  f.map_mem_grading' hx

/-- A left Hom-Leibniz superalgebra homomorphism intertwines the twisting endomorphisms. -/
@[simp, grind =] theorem map_twist (f : Hom H₁ H₂) (x : L₁) :
    f (H₁.twist x) = H₂.twist (f x) := f.map_twist' x

/-- A left Hom-Leibniz superalgebra homomorphism preserves the superbracket. -/
@[simp, grind =] theorem map_bracket (f : Hom H₁ H₂) (x y : L₁) :
    f (H₁.bracket x y) = H₂.bracket (f x) (f y) := f.map_bracket' x y

/-- A left Hom-Leibniz superalgebra homomorphism commutes with homogeneous projections. -/
@[simp, grind =] theorem map_proj (f : Hom H₁ H₂) (i : ZMod 2) (x : L₁) :
    proj ℒ₂ i (f x) = f (proj ℒ₁ i x) :=
  proj_even_linearMap ℒ₁ ℒ₂ (f := f.toLinearMap) (fun _ _ hx ↦ f.map_mem_grading hx) i x

/-- The underlying `R`-linear map of a homomorphism is homogeneous of parity `0`. -/
theorem isHomogeneous (f : Hom H₁ H₂) :
    TauCeti.LinearMap.IsHomogeneous f.toLinearMap ℒ₁ ℒ₂ 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by rw [add_zero]; exact f.map_mem_grading hx

/-- Identity homomorphism on a left Hom-Leibniz superalgebra. -/
@[expose] def id (H : LeftHomLeibnizSuperalgebra R ℒ₁) : Hom H H where
  toHomModuleHom := HomModuleHom.id H.toHomModule
  map_mem_grading' _ _ hx := hx
  map_bracket' _ _ := rfl

@[simp, grind =] theorem id_apply (H : LeftHomLeibnizSuperalgebra R ℒ₁) (x : L₁) :
    id H x = x := rfl

/-- Zero homomorphism between left Hom-Leibniz superalgebras. -/
instance instZero : Zero (Hom H₁ H₂) where
  zero :=
    { toLinearMap := 0
      map_twist' := fun _ ↦ by simp
      map_mem_grading' := fun _ _ _ ↦ zero_mem _
      map_bracket' := fun _ _ ↦ by simp }

@[simp, grind =] theorem zero_apply (x : L₁) : (0 : Hom H₁ H₂) x = 0 := rfl

instance instInhabited : Inhabited (Hom H₁ H₂) := ⟨0⟩

/-- Composition of left Hom-Leibniz superalgebra homomorphisms. -/
@[expose] def comp (g : Hom H₂ H₃) (f : Hom H₁ H₂) : Hom H₁ H₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_mem_grading' := fun _ _ hx ↦ g.map_mem_grading (f.map_mem_grading hx)
  map_bracket' x y := by
    change g (f (H₁.bracket x y)) = H₃.bracket (g (f x)) (g (f y)); simp

@[simp, grind =] theorem comp_apply (g : Hom H₂ H₃) (f : Hom H₁ H₂) (x : L₁) :
    (g.comp f) x = g (f x) := rfl

end Hom

/-- An isomorphism (equivalence) of left Hom-Leibniz superalgebras over `R` is an even `R`-linear
equivalence intertwining the twisting endomorphisms and preserving the superbrackets. -/
structure Equiv {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    (H₁ : LeftHomLeibnizSuperalgebra R ℒ₁) (H₂ : LeftHomLeibnizSuperalgebra R ℒ₂)
    extends HomModuleEquiv H₁.toHomModule H₂.toHomModule where
  /-- The equivalence preserves homogeneous components `ℒ₁ i`. -/
  map_mem_grading' : ∀ ⦃i : ZMod 2⦄ ⦃x : L₁⦄, x ∈ ℒ₁ i → toLinearEquiv x ∈ ℒ₂ i
  /-- Compatibility with superbrackets: `e([x, y]) = [e(x), e(y)]`. -/
  map_bracket' : ∀ x y : L₁,
    toLinearEquiv (H₁.bracket x y) = H₂.bracket (toLinearEquiv x) (toLinearEquiv y)

namespace Equiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
variable {H₁ : LeftHomLeibnizSuperalgebra R ℒ₁} {H₂ : LeftHomLeibnizSuperalgebra R ℒ₂}
variable {H₃ : LeftHomLeibnizSuperalgebra R ℒ₃}

instance instEquivLike : EquivLike (Equiv H₁ H₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

instance instLinearEquivClass : LinearEquivClass (Equiv H₁ H₂) R L₁ L₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Two left Hom-Leibniz superalgebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Equiv H₁ H₂} (h : ∀ x : L₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem coe_toLinearEquiv (e : Equiv H₁ H₂) (x : L₁) :
    e.toLinearEquiv x = e x := rfl

/-- A left Hom-Leibniz superalgebra equivalence preserves homogeneous components `ℒ₁ i`. -/
theorem map_mem_grading (e : Equiv H₁ H₂) {i : ZMod 2} {x : L₁} (hx : x ∈ ℒ₁ i) : e x ∈ ℒ₂ i :=
  e.map_mem_grading' hx

/-- A left Hom-Leibniz superalgebra equivalence intertwines the twisting endomorphisms. -/
@[simp, grind =] theorem map_twist (e : Equiv H₁ H₂) (x : L₁) :
    e (H₁.twist x) = H₂.twist (e x) := e.map_twist' x

/-- A left Hom-Leibniz superalgebra equivalence preserves the superbracket. -/
@[simp, grind =] theorem map_bracket (e : Equiv H₁ H₂) (x y : L₁) :
    e (H₁.bracket x y) = H₂.bracket (e x) (e y) := e.map_bracket' x y

/-- Underlying left Hom-Leibniz superalgebra homomorphism. -/
@[expose] def toHom (e : Equiv H₁ H₂) : Hom H₁ H₂ where
  toHomModuleHom := e.toHomModuleEquiv.toHomModuleHom
  map_mem_grading' := e.map_mem_grading'
  map_bracket' := e.map_bracket'

@[simp, grind =] theorem toHom_apply (e : Equiv H₁ H₂) (x : L₁) : e.toHom x = e x := rfl

/-- A left Hom-Leibniz superalgebra equivalence commutes with homogeneous projections. -/
@[simp, grind =] theorem map_proj (e : Equiv H₁ H₂) (i : ZMod 2) (x : L₁) :
    proj ℒ₂ i (e x) = e (proj ℒ₁ i x) := e.toHom.map_proj i x

/-- Reflexive isomorphism. -/
@[refl, expose] def refl (H : LeftHomLeibnizSuperalgebra R ℒ₁) : Equiv H H where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_twist' _ := rfl
  map_mem_grading' _ _ hx := hx
  map_bracket' _ _ := rfl

@[simp, grind =] theorem refl_apply (H : LeftHomLeibnizSuperalgebra R ℒ₁) (x : L₁) :
    refl H x = x := rfl

instance instInhabited (H : LeftHomLeibnizSuperalgebra R ℒ₁) : Inhabited (Equiv H H) := ⟨refl H⟩

/-- Inverse isomorphism. -/
@[symm, expose] def symm (e : Equiv H₁ H₂) : Equiv H₂ H₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_mem_grading' {i y} hy := by
    have hp := e.map_proj i (e.toLinearEquiv.symm y)
    rw [← coe_toLinearEquiv, ← coe_toLinearEquiv, e.toLinearEquiv.apply_symm_apply,
      proj_of_mem_same ℒ₂ hy] at hp
    have heq : e.toLinearEquiv.symm y = proj ℒ₁ i (e.toLinearEquiv.symm y) :=
      e.toLinearEquiv.injective ((e.toLinearEquiv.apply_symm_apply y).trans hp)
    exact heq ▸ proj_mem ℒ₁ i _
  map_bracket' x y := e.toLinearEquiv.injective (by
    have h1 : ∀ z : L₂, e.toLinearEquiv (e.toHomModuleEquiv.symm.toLinearEquiv z) = z :=
      fun z ↦ e.toLinearEquiv.apply_symm_apply z
    rw [h1, e.map_bracket', h1, h1])

@[simp, grind =] theorem symm_apply_apply (e : Equiv H₁ H₂) (x : L₁) :
    (Equiv.symm e) (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : Equiv H₁ H₂) (y : L₂) :
    e ((Equiv.symm e) y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Membership in `ℒ₂ i` is preserved and reflected by a left Hom-Leibniz superalgebra
equivalence. -/
theorem map_mem_grading_iff (e : Equiv H₁ H₂) {i : ZMod 2} {x : L₁} :
    e x ∈ ℒ₂ i ↔ x ∈ ℒ₁ i :=
  ⟨fun hx ↦ by simpa only [e.symm_apply_apply] using (Equiv.symm e).map_mem_grading hx,
    e.map_mem_grading⟩

/-- Composition of left Hom-Leibniz superalgebra isomorphisms. -/
@[trans, expose] def trans (e₁ : Equiv H₁ H₂) (e₂ : Equiv H₂ H₃) : Equiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' x := by change e₂ (e₁ (H₁.twist x)) = H₃.twist (e₂ (e₁ x)); simp
  map_mem_grading' := fun _ _ hx ↦ e₂.map_mem_grading (e₁.map_mem_grading hx)
  map_bracket' x y := by change e₂ (e₁ (H₁.bracket x y)) = H₃.bracket (e₂ (e₁ x)) (e₂ (e₁ y)); simp

@[simp, grind =] theorem trans_apply (e₁ : Equiv H₁ H₂) (e₂ : Equiv H₂ H₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct an equivalence from a bijective left Hom-Leibniz superalgebra homomorphism. -/
@[expose] noncomputable def ofBijective (f : Hom H₁ H₂) (hf : Function.Bijective f) :
    Equiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' := f.map_twist'
  map_mem_grading' := f.map_mem_grading'
  map_bracket' := f.map_bracket'

@[simp, grind =] theorem ofBijective_apply (f : Hom H₁ H₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := rfl

/-- Isomorphism preserves and reflects multiplicativity. -/
theorem isMultiplicative_iff (e : Equiv H₁ H₂) :
    H₁.IsMultiplicative ↔ H₂.IsMultiplicative := by
  rw [LeftHomLeibnizSuperalgebra.isMultiplicative_iff,
    LeftHomLeibnizSuperalgebra.isMultiplicative_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa [e.map_twist, e.map_bracket] using congrArg e (h ((Equiv.symm e) x) ((Equiv.symm e) y))
  · simpa [(Equiv.symm e).map_twist, (Equiv.symm e).map_bracket] using
      congrArg (Equiv.symm e) (h (e x) (e y))

/-- Isomorphism preserves and reflects abelianness. -/
theorem isAbelian_iff (e : Equiv H₁ H₂) : H₁.IsAbelian ↔ H₂.IsAbelian := by
  rw [LeftHomLeibnizSuperalgebra.isAbelian_iff, LeftHomLeibnizSuperalgebra.isAbelian_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa [e.map_bracket] using congrArg e (h ((Equiv.symm e) x) ((Equiv.symm e) y))
  · simpa [(Equiv.symm e).map_bracket] using congrArg (Equiv.symm e) (h (e x) (e y))

/-- Isomorphism preserves and reflects symmetry. -/
theorem isSymmetric_iff (e : Equiv H₁ H₂) : H₁.IsSymmetric ↔ H₂.IsSymmetric := by
  rw [LeftHomLeibnizSuperalgebra.isSymmetric_iff_mem,
    LeftHomLeibnizSuperalgebra.isSymmetric_iff_mem]
  refine ⟨fun h i j k x y z hx hy hz ↦ ?_, fun h i j k x y z hx hy hz ↦ ?_⟩
  · have hstep := congrArg e (h i j k ((Equiv.symm e) x) ((Equiv.symm e) y) ((Equiv.symm e) z)
      ((Equiv.symm e).map_mem_grading hx) ((Equiv.symm e).map_mem_grading hy)
      ((Equiv.symm e).map_mem_grading hz))
    simpa [e.map_twist, e.map_bracket, map_units_smul] using hstep
  · have hstep := congrArg (Equiv.symm e) (h i j k (e x) (e y) (e z)
      (e.map_mem_grading hx) (e.map_mem_grading hy) (e.map_mem_grading hz))
    simpa [(Equiv.symm e).map_twist, (Equiv.symm e).map_bracket, map_units_smul] using hstep

end Equiv

end LeftHomLeibnizSuperalgebra

/-! ### 3. Bridges to Hom-superalgebras, Hom-Lie superalgebras, and `LeftHomLeibnizAlgebra` -/

section Bridges

namespace LeftHomLeibnizSuperalgebra

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

section HomSuperalgebraBridge

/-- View a `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra` predicate as a bundled
`LeftHomLeibnizSuperalgebra`. -/
@[expose] def ofIsLeftHomLeibnizSuperalgebra {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra ℒ mul α) :
    LeftHomLeibnizSuperalgebra R ℒ where
  twist := α
  bracket := mul
  bracket_mem_grading' := fun _ _ _ _ hx hy ↦ h.mul_mem hx hy
  twist_mem_grading' := fun _ _ hx ↦ h.alpha_mem hx
  left_leibniz' := fun _ _ _ _ z hx hy ↦ h.leibniz z hx hy

@[simp, grind =]
theorem ofIsLeftHomLeibnizSuperalgebra_twist {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra ℒ mul α) :
    (ofIsLeftHomLeibnizSuperalgebra h).twist = α := rfl

@[simp, grind =]
theorem ofIsLeftHomLeibnizSuperalgebra_bracket {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra ℒ mul α) :
    (ofIsLeftHomLeibnizSuperalgebra h).bracket = mul := rfl

/-- Any `LeftHomLeibnizSuperalgebra` induced by
`PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra` is multiplicative. -/
theorem isMultiplicative_ofIsLeftHomLeibnizSuperalgebra {mul : L →ₗ[R] L →ₗ[R] L}
    {α : L →ₗ[R] L} (h : PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra ℒ mul α) :
    (ofIsLeftHomLeibnizSuperalgebra h).IsMultiplicative where
  map_bracket' := h.map_mul

/-- A multiplicative `LeftHomLeibnizSuperalgebra` satisfies
`PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra`. -/
theorem toIsLeftHomLeibnizSuperalgebra (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] :
    PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra ℒ H.bracket H.twist :=
  ⟨⟨H.isHomogeneous_bracket, H.isHomogeneous_twist, IsMultiplicative.map_bracket⟩,
    H.left_leibniz'⟩

end HomSuperalgebraBridge

section HomLieSuperalgebraBridge

section
variable (ℒ)

/-- Every `HomLieSuperalgebra R ℒ` is a symmetric (in particular left) Hom-Leibniz superalgebra
with the same bracket and twisting endomorphism. -/
@[expose] def ofHomLieSuperalgebra [HomLieSuperalgebra R ℒ] : LeftHomLeibnizSuperalgebra R ℒ where
  twist := HomLieSuperalgebra.twist ℒ
  bracket := HomLieSuperalgebra.bracket ℒ
  bracket_mem_grading' := HomLieSuperalgebra.bracket_mem_grading
  twist_mem_grading' := HomLieSuperalgebra.twist_mem_grading
  left_leibniz' := fun {_ _ _ _} z hx hy ↦ HomLieSuperalgebra.bracket_twist_bracket ℒ z hx hy

@[simp, grind =]
theorem ofHomLieSuperalgebra_twist [HomLieSuperalgebra R ℒ] :
    (ofHomLieSuperalgebra ℒ).twist = HomLieSuperalgebra.twist ℒ := rfl

@[simp, grind =]
theorem ofHomLieSuperalgebra_bracket [HomLieSuperalgebra R ℒ] :
    (ofHomLieSuperalgebra ℒ).bracket = HomLieSuperalgebra.bracket ℒ := rfl

/-- Multiplicativity passes from `HomLieSuperalgebra` to `ofHomLieSuperalgebra`. -/
theorem isMultiplicative_ofHomLieSuperalgebra [HomLieSuperalgebra R ℒ]
    [HomLieSuperalgebra.IsMultiplicative R ℒ] :
    (ofHomLieSuperalgebra ℒ).IsMultiplicative where
  map_bracket' := HomLieSuperalgebra.IsMultiplicative.map_bracket

/-- Every `HomLieSuperalgebra` is symmetric as a left Hom-Leibniz superalgebra. -/
theorem isSymmetric_ofHomLieSuperalgebra [HomLieSuperalgebra R ℒ] :
    (ofHomLieSuperalgebra ℒ).IsSymmetric := by
  rw [isSymmetric_iff_mem]
  intro i j k x y z hx hy hz
  simpa only [ofHomLieSuperalgebra_twist, ofHomLieSuperalgebra_bracket,
    koszulSign_comm j (i + k)] using HomLieSuperalgebra.bracket_skew
      (HomLieSuperalgebra.twist_mem_grading hy) (HomLieSuperalgebra.bracket_mem_grading hx hz)

end

/-- A left Hom-Leibniz superalgebra whose superbracket is graded skew-symmetric carries a
`HomLieSuperalgebra` structure with the same superbracket and twist. -/
@[expose, instance_reducible]
def toHomLieSuperalgebraOfSkew (H : LeftHomLeibnizSuperalgebra R ℒ)
    (hskew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      H.bracket x y = -(koszulSign i j • H.bracket y x)) :
    HomLieSuperalgebra R ℒ where
  bracket := H.bracket
  twist := H.twist
  bracket_mem_grading := H.bracket_mem_grading'
  twist_mem_grading := H.twist_mem_grading'
  bracket_skew := hskew
  bracket_homJacobi := fun {i j k x y z} hx hy hz ↦ by
    have h1 : koszulSign i k • H.bracket (H.twist x) (H.bracket y z) =
        koszulSign i k • H.bracket (H.bracket x y) (H.twist z) +
          (koszulSign i k * koszulSign i j) • H.bracket (H.twist y) (H.bracket x z) := by
      rw [H.left_leibniz z hx hy, smul_add, smul_smul]
    have h2 : koszulSign i k • H.bracket (H.bracket x y) (H.twist z) =
        -(koszulSign k j • H.bracket (H.twist z) (H.bracket x y)) := by
      rw [hskew (H.bracket_mem_grading hx hy) (H.twist_mem_grading hz), smul_neg, smul_smul,
        koszulSign_add_left, ← mul_assoc, koszulSign_mul_self, one_mul, koszulSign_comm j k]
    have h3 : (koszulSign i k * koszulSign i j) • H.bracket (H.twist y) (H.bracket x z) =
        -(koszulSign j i • H.bracket (H.twist y) (H.bracket z x)) := by
      have hsm : ∀ (u : ℤˣ) (a : L), H.bracket (H.twist y) (u • a) = u • H.bracket (H.twist y) a :=
        fun u a ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      rw [hskew hx hz, map_neg, hsm, smul_neg, smul_smul, mul_right_comm,
        koszulSign_mul_self, one_mul, koszulSign_comm i j]
    rw [h1, h2, h3]
    abel

@[simp]
theorem toHomLieSuperalgebraOfSkew_bracket (H : LeftHomLeibnizSuperalgebra R ℒ)
    (hskew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      H.bracket x y = -(koszulSign i j • H.bracket y x)) :
    (H.toHomLieSuperalgebraOfSkew hskew).bracket = H.bracket := rfl

@[simp]
theorem toHomLieSuperalgebraOfSkew_twist (H : LeftHomLeibnizSuperalgebra R ℒ)
    (hskew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      H.bracket x y = -(koszulSign i j • H.bracket y x)) :
    (H.toHomLieSuperalgebraOfSkew hskew).twist = H.twist := rfl

end HomLieSuperalgebraBridge

section LeftHomLeibnizAlgebraBridge

/-- Every ordinary `LeftHomLeibnizAlgebra R L` is a purely even `LeftHomLeibnizSuperalgebra`
on `purelyEvenGrading R L`. -/
@[expose] def ofLeftHomLeibnizAlgebra (H : LeftHomLeibnizAlgebra R L) :
    LeftHomLeibnizSuperalgebra R (purelyEvenGrading R L) where
  twist := H.twist
  bracket := H.bracket
  bracket_mem_grading' := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact mem_purelyEvenGrading_zero R L _
    all_goals
      try rw [(mem_purelyEvenGrading_one_iff R L).mp hx]
      try rw [(mem_purelyEvenGrading_one_iff R L).mp hy]
      simp
  twist_mem_grading' := fun {i x} hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact mem_purelyEvenGrading_zero R L _
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx, map_zero]; exact zero_mem _
  left_leibniz' := fun {i j x y} z hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simpa only [koszulSign_zero_left, one_smul] using H.left_leibniz x y z
    all_goals
      try rw [(mem_purelyEvenGrading_one_iff R L).mp hx]
      try rw [(mem_purelyEvenGrading_one_iff R L).mp hy]
      simp

@[simp, grind =]
theorem ofLeftHomLeibnizAlgebra_twist (H : LeftHomLeibnizAlgebra R L) :
    (ofLeftHomLeibnizAlgebra H).twist = H.twist := rfl

@[simp, grind =]
theorem ofLeftHomLeibnizAlgebra_bracket (H : LeftHomLeibnizAlgebra R L) :
    (ofLeftHomLeibnizAlgebra H).bracket = H.bracket := rfl

/-- Multiplicativity on `ofLeftHomLeibnizAlgebra H` is equivalent to multiplicativity of `H`. -/
theorem isMultiplicative_ofLeftHomLeibnizAlgebra_iff (H : LeftHomLeibnizAlgebra R L) :
    (ofLeftHomLeibnizAlgebra H).IsMultiplicative ↔ H.IsMultiplicative := by
  rw [isMultiplicative_iff, LeftHomLeibnizAlgebra.isMultiplicative_iff]; rfl

/-- Symmetry on `ofLeftHomLeibnizAlgebra H` is equivalent to symmetry of `H`. -/
theorem isSymmetric_ofLeftHomLeibnizAlgebra_iff (H : LeftHomLeibnizAlgebra R L) :
    (ofLeftHomLeibnizAlgebra H).IsSymmetric ↔ H.IsSymmetric := by
  rw [isSymmetric_iff, LeftHomLeibnizAlgebra.isSymmetric_def]
  refine ⟨fun h x y z ↦ ?_, fun h j k x y z hy hz ↦ ?_⟩
  · simpa only [ofLeftHomLeibnizAlgebra_twist, ofLeftHomLeibnizAlgebra_bracket,
      koszulSign_zero_left, one_smul] using
      h 0 0 x y z (mem_purelyEvenGrading_zero R L y) (mem_purelyEvenGrading_zero R L z)
  · rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
    · simpa only [ofLeftHomLeibnizAlgebra_twist, ofLeftHomLeibnizAlgebra_bracket,
        koszulSign_zero_left, one_smul] using h x y z
    all_goals
      try rw [(mem_purelyEvenGrading_one_iff R L).mp hy]
      try rw [(mem_purelyEvenGrading_one_iff R L).mp hz]
      simp

/-- The even part `ℒ 0` of any `LeftHomLeibnizSuperalgebra` inherits an ordinary
`LeftHomLeibnizAlgebra` structure. -/
@[expose] def evenSubalgebra (H : LeftHomLeibnizSuperalgebra R ℒ) :
    LeftHomLeibnizAlgebra R ↥(ℒ 0) where
  twist := H.twist.restrict fun _ hx ↦ H.twist_mem_grading hx
  bracket := LinearMap.mk₂ R
    (fun x y ↦ ⟨H.bracket x y, by simpa only [zero_add] using H.bracket_mem_grading x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
  left_leibniz' x y z := Subtype.ext <| by
    change H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) + H.bracket (H.twist y) (H.bracket x z)
    simpa only [koszulSign_zero_left, one_smul] using H.left_leibniz (z : L) x.2 y.2

@[simp, grind =] theorem coe_evenSubalgebra_twist (H : LeftHomLeibnizSuperalgebra R ℒ)
    (x : ↥(ℒ 0)) : ((H.evenSubalgebra.twist x : ↥(ℒ 0)) : L) = H.twist x := rfl

@[simp, grind =] theorem coe_evenSubalgebra_bracket (H : LeftHomLeibnizSuperalgebra R ℒ)
    (x y : ↥(ℒ 0)) : ((H.evenSubalgebra.bracket x y : ↥(ℒ 0)) : L) = H.bracket x y := rfl

end LeftHomLeibnizAlgebraBridge

end LeftHomLeibnizSuperalgebra

namespace RightHomLeibnizSuperalgebra

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

/-- View a `PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra` predicate as a bundled
`RightHomLeibnizSuperalgebra`. -/
@[expose] def ofIsRightHomLeibnizSuperalgebra {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra ℒ mul α) :
    RightHomLeibnizSuperalgebra R ℒ where
  twist := α
  bracket := mul
  bracket_mem_grading' := fun _ _ _ _ hx hy ↦ h.toIsHomSuperalgebra.mul_mem hx hy
  twist_mem_grading' := fun _ _ hx ↦ h.toIsHomSuperalgebra.alpha_mem hx
  right_leibniz' := fun _ _ x _ _ hy hz ↦ eq_sub_of_add_eq (h.leibniz x hy hz).symm

@[simp, grind =] theorem ofIsRightHomLeibnizSuperalgebra_twist {mul : L →ₗ[R] L →ₗ[R] L}
    {α : L →ₗ[R] L} (h : PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra ℒ mul α) :
    (ofIsRightHomLeibnizSuperalgebra h).twist = α := rfl

@[simp, grind =] theorem ofIsRightHomLeibnizSuperalgebra_bracket {mul : L →ₗ[R] L →ₗ[R] L}
    {α : L →ₗ[R] L} (h : PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra ℒ mul α) :
    (ofIsRightHomLeibnizSuperalgebra h).bracket = mul := rfl

/-- Any `RightHomLeibnizSuperalgebra` induced by
`PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra` is multiplicative. -/
theorem isMultiplicative_ofIsRightHomLeibnizSuperalgebra {mul : L →ₗ[R] L →ₗ[R] L}
    {α : L →ₗ[R] L} (h : PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra ℒ mul α) :
    (ofIsRightHomLeibnizSuperalgebra h).IsMultiplicative where
  map_bracket' := h.toIsHomSuperalgebra.map_mul

/-- A multiplicative `RightHomLeibnizSuperalgebra` satisfies
`PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra`. -/
theorem toIsRightHomLeibnizSuperalgebra (H : RightHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] :
    PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra ℒ H.bracket H.twist :=
  ⟨⟨H.isHomogeneous_bracket, H.isHomogeneous_twist, IsMultiplicative.map_bracket⟩,
    fun _ _ x _ _ hy hz ↦ eq_add_of_sub_eq (H.right_leibniz x hy hz).symm⟩

end RightHomLeibnizSuperalgebra

end Bridges

/-! ### 4. Endomorphism Commutant Hom-Lie Superalgebra and Non-Multiplicativity Witness -/

section TwistCommutant

section SubmoduleDef

variable {R : Type u} {L : Type v} [CommSemiring R] [AddCommMonoid L] [Module R L]

/-- The `R`-submodule `Ω = {u ∈ End_R(L) | u ∘ α = α ∘ u}` of endomorphisms commuting with `α`. -/
@[expose] def twistCommutantSubmodule (α : L →ₗ[R] L) : Submodule R (L →ₗ[R] L) where
  carrier := {u | u.comp α = α.comp u}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_comp, LinearMap.comp_add] at hu hv ⊢
    rw [hu, hv]
  smul_mem' r {u} hu := by
    simp only [Set.mem_ofPred_eq, LinearMap.smul_comp, LinearMap.comp_smul] at hu ⊢
    rw [hu]

theorem twistCommutantSubmodule_def (α : L →ₗ[R] L) :
    (twistCommutantSubmodule α : Set (L →ₗ[R] L)) = {u | u.comp α = α.comp u} := rfl

@[simp, grind =]
theorem mem_twistCommutantSubmodule_iff {α u : L →ₗ[R] L} :
    u ∈ twistCommutantSubmodule α ↔ u.comp α = α.comp u := Iff.rfl

/-- The identity endomorphism belongs to `twistCommutantSubmodule α`. -/
theorem one_mem_twistCommutantSubmodule (α : L →ₗ[R] L) :
    (LinearMap.id : L →ₗ[R] L) ∈ twistCommutantSubmodule α := by simp

/-- `twistCommutantSubmodule α` is closed under endomorphism composition. -/
theorem comp_mem_twistCommutantSubmodule {α u v : L →ₗ[R] L}
    (hu : u ∈ twistCommutantSubmodule α) (hv : v ∈ twistCommutantSubmodule α) :
    u.comp v ∈ twistCommutantSubmodule α := by
  rw [mem_twistCommutantSubmodule_iff] at hu hv ⊢
  rw [LinearMap.comp_assoc, hv, ← LinearMap.comp_assoc, hu, LinearMap.comp_assoc]

/-- Left multiplication `u ↦ α ∘ u` on `twistCommutantSubmodule α`. -/
@[expose] def twistCommutantLeftMul (α : L →ₗ[R] L) :
    ↥(twistCommutantSubmodule α) →ₗ[R] ↥(twistCommutantSubmodule α) where
  toFun u := ⟨α.comp (u : L →ₗ[R] L),
    comp_mem_twistCommutantSubmodule (mem_twistCommutantSubmodule_iff.mpr rfl) u.2⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)

theorem twistCommutantLeftMul_def (α : L →ₗ[R] L) (u : ↥(twistCommutantSubmodule α)) :
    (twistCommutantLeftMul α u : L →ₗ[R] L) = α.comp (u : L →ₗ[R] L) := rfl

@[simp, grind =]
theorem coe_twistCommutantLeftMul_apply (α : L →ₗ[R] L) (u : ↥(twistCommutantSubmodule α)) :
    ((twistCommutantLeftMul α u : ↥(twistCommutantSubmodule α)) : L →ₗ[R] L) =
      α.comp (u : L →ₗ[R] L) := rfl

end SubmoduleDef

section Grading

variable {R : Type u} {L : Type v} [CommSemiring R] [AddCommMonoid L] [Module R L]

/-- When `α` is an even `R`-linear endomorphism of `(L, ℒ)`, the commutant submodule
`twistCommutantSubmodule α` is a graded submodule of `End_R(L)`. -/
theorem isGradedSubmodule_twistCommutantSubmodule
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) :
    IsGradedSubmodule (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ)
      (twistCommutantSubmodule α) := by
  intro d u hu
  rw [mem_twistCommutantSubmodule_iff] at hu ⊢
  rw [proj_homogeneousSubmodule_apply]
  refine linearMap_ext_of_mem ℒ fun i x hx ↦ ?_
  have hα_even : ∀ ⦃j : ZMod 2⦄ ⦃y : L⦄, y ∈ ℒ j → α y ∈ ℒ j := fun {j y} hy ↦ by
    simpa only [add_zero] using hα.map_mem hy
  have hcomm : u (α x) = α (u x) := LinearMap.congr_fun hu x
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    homogeneousPart_apply_of_mem ℒ ℒ d u (hα_even hx),
    homogeneousPart_apply_of_mem ℒ ℒ d u hx,
    ← proj_even_linearMap ℒ ℒ hα_even (i + d) (u x), hcomm]

/-- The induced `ZMod 2`-grading on `twistCommutantSubmodule α`. -/
@[expose] def twistCommutantGrading (ℒ : ZMod 2 → Submodule R L) (α : L →ₗ[R] L) :
    ZMod 2 → Submodule R ↥(twistCommutantSubmodule α) :=
  subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ)
    (twistCommutantSubmodule α)

theorem twistCommutantGrading_def (ℒ : ZMod 2 → Submodule R L) (α : L →ₗ[R] L) (i : ZMod 2) :
    twistCommutantGrading ℒ α i =
      subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ)
        (twistCommutantSubmodule α) i := rfl

@[simp, grind =]
theorem mem_twistCommutantGrading_iff {ℒ : ZMod 2 → Submodule R L} {α : L →ₗ[R] L}
    {i : ZMod 2} {u : ↥(twistCommutantSubmodule α)} :
    u ∈ twistCommutantGrading ℒ α i ↔
      TauCeti.LinearMap.IsHomogeneous (u : L →ₗ[R] L) ℒ ℒ i := by
  rw [twistCommutantGrading_def, mem_subGrading_iff, TauCeti.LinearMap.mem_homogeneousSubmodule]

/-- The commutant `twistCommutantSubmodule α` inherits an internal `ZMod 2`-superspace
decomposition along `twistCommutantGrading ℒ α` whenever `α` is even. -/
@[expose, instance_reducible]
def decompositionTwistCommutantGrading
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) :
    DirectSum.Decomposition (twistCommutantGrading ℒ α) :=
  decompositionSubGrading (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ)
    (isGradedSubmodule_twistCommutantSubmodule ℒ hα)

/-- Left multiplication by an even endomorphism `α` preserves `twistCommutantGrading ℒ α`. -/
theorem twistCommutantLeftMul_mem_grading
    (ℒ : ZMod 2 → Submodule R L) {α : L →ₗ[R] L}
    (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0)
    {i : ZMod 2} {u : ↥(twistCommutantSubmodule α)}
    (hu : u ∈ twistCommutantGrading ℒ α i) :
    twistCommutantLeftMul α u ∈ twistCommutantGrading ℒ α i := by
  rw [mem_twistCommutantGrading_iff] at hu ⊢
  rw [coe_twistCommutantLeftMul_apply]
  simpa only [add_zero] using hα.comp hu

/-- Left multiplication by an even endomorphism `α` is an even endomorphism of `Ω`. -/
theorem isHomogeneous_twistCommutantLeftMul
    (ℒ : ZMod 2 → Submodule R L) {α : L →ₗ[R] L}
    (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) :
    TauCeti.LinearMap.IsHomogeneous (twistCommutantLeftMul α)
      (twistCommutantGrading ℒ α) (twistCommutantGrading ℒ α) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hu ↦ by
    rw [add_zero]; exact twistCommutantLeftMul_mem_grading ℒ hα hu

end Grading

section LieAndHomLie

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The Lie superalgebra structure on the twist commutant `Ω = {u ∈ End_R(L) | u ∘ α = α ∘ u}`,
induced by restriction from the endomorphism Lie superalgebra `LieSuperalgebra.ofGradedAlgebra`. -/
@[instance_reducible]
def twistCommutantLieSuperalgebra
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) :
    let _ := decompositionTwistCommutantGrading ℒ hα
    LieSuperalgebra R (twistCommutantGrading ℒ α) :=
  let ℋ := TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ
  let _ : LieSuperalgebra R ℋ := LieSuperalgebra.ofGradedAlgebra ℋ
  LieSuperalgebra.subalgebra ℋ (isGradedSubmodule_twistCommutantSubmodule ℒ hα) fun u hu v hv ↦ by
    have hsc : ∀ (i j : ZMod 2) {a b : L →ₗ[R] L},
        a ∈ twistCommutantSubmodule α → b ∈ twistCommutantSubmodule α →
        supercommutator i j a b ∈ twistCommutantSubmodule α := fun i j {a b} ha hb ↦ by
      rw [supercommutator_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      have hab := comp_mem_twistCommutantSubmodule ha hb
      have hba := comp_mem_twistCommutantSubmodule hb ha
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs
      · simpa only [hs, one_smul] using Submodule.sub_mem _ hab hba
      · simpa only [hs, Units.neg_smul, one_smul, sub_neg_eq_add] using
          Submodule.add_mem _ hab hba
    have hsub :
        (LieSuperalgebra.ofGradedAlgebra ℋ).bracket u v =
          supercommutator 0 0 (proj ℋ 0 u) (proj ℋ 0 v) +
          supercommutator 0 1 (proj ℋ 0 u) (proj ℋ 1 v) +
          supercommutator 1 0 (proj ℋ 1 u) (proj ℋ 0 v) +
          supercommutator 1 1 (proj ℋ 1 u) (proj ℋ 1 v) := rfl
    have hgrad : IsGradedSubmodule ℋ (twistCommutantSubmodule α) :=
      isGradedSubmodule_twistCommutantSubmodule ℒ hα
    rw [hsub]
    exact add_mem (add_mem (add_mem
      (hsc 0 0 (hgrad 0 u hu) (hgrad 0 v hv))
      (hsc 0 1 (hgrad 0 u hu) (hgrad 1 v hv)))
      (hsc 1 0 (hgrad 1 u hu) (hgrad 0 v hv)))
      (hsc 1 1 (hgrad 1 u hu) (hgrad 1 v hv))

@[simp]
theorem coe_twistCommutantLieSuperalgebra_bracket
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0)
    (u v : ↥(twistCommutantSubmodule α)) :
    (((twistCommutantLieSuperalgebra ℒ hα).bracket u v :
        ↥(twistCommutantSubmodule α)) : L →ₗ[R] L) =
      (LieSuperalgebra.ofGradedAlgebra
        (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ)).bracket
        (u : L →ₗ[R] L) (v : L →ₗ[R] L) := by
  rw [twistCommutantLieSuperalgebra.eq_1]; rfl

/-- On homogeneous commutant elements `u ∈ Ω_i` and `v ∈ Ω_j`, the Lie superbracket evaluates to
`[u, v]' = u ∘ v - (-1)^{ij} v ∘ u`. -/
theorem twistCommutantLieSuperalgebra_bracket_apply_of_mem
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0)
    {i j : ZMod 2} {u v : ↥(twistCommutantSubmodule α)}
    (hu : u ∈ twistCommutantGrading ℒ α i) (hv : v ∈ twistCommutantGrading ℒ α j) :
    (((twistCommutantLieSuperalgebra ℒ hα).bracket u v :
        ↥(twistCommutantSubmodule α)) : L →ₗ[R] L) =
      (u : L →ₗ[R] L).comp (v : L →ₗ[R] L) -
        koszulSign i j • ((v : L →ₗ[R] L).comp (u : L →ₗ[R] L)) := by
  rw [coe_twistCommutantLieSuperalgebra_bracket]
  have hu' : (u : L →ₗ[R] L) ∈
      TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ i := hu
  have hv' : (v : L →ₗ[R] L) ∈
      TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ j := hv
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ hu' hv', supercommutator_def]
  rfl

/-- Left multiplication by `α` intertwines the first argument of the Lie superbracket on the
twist commutant: `[α ∘ u, v]' = α ∘ [u, v]'`. -/
theorem twistCommutantLieSuperalgebra_bracket_twist_left
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0)
    {i j : ZMod 2} {u v : ↥(twistCommutantSubmodule α)}
    (hu : u ∈ twistCommutantGrading ℒ α i) (hv : v ∈ twistCommutantGrading ℒ α j) :
    (twistCommutantLieSuperalgebra ℒ hα).bracket (twistCommutantLeftMul α u) v =
      twistCommutantLeftMul α ((twistCommutantLieSuperalgebra ℒ hα).bracket u v) := by
  apply Subtype.ext
  have hau : twistCommutantLeftMul α u ∈ twistCommutantGrading ℒ α i :=
    twistCommutantLeftMul_mem_grading ℒ hα hu
  rw [twistCommutantLieSuperalgebra_bracket_apply_of_mem ℒ hα hau hv,
    coe_twistCommutantLeftMul_apply, coe_twistCommutantLeftMul_apply,
    twistCommutantLieSuperalgebra_bracket_apply_of_mem ℒ hα hu hv]
  have hv_comm : (v : L →ₗ[R] L).comp α = α.comp (v : L →ₗ[R] L) :=
    mem_twistCommutantSubmodule_iff.mp v.2
  have hright : (v : L →ₗ[R] L).comp (α.comp (u : L →ₗ[R] L)) =
      α.comp ((v : L →ₗ[R] L).comp (u : L →ₗ[R] L)) := by
    rw [← LinearMap.comp_assoc, hv_comm, LinearMap.comp_assoc]
  rw [LinearMap.comp_assoc, hright, LinearMap.comp_sub, LinearMap.comp_smul]

theorem twistCommutantHomLieSuperalgebra_homJacobi
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0)
    {i j k : ZMod 2} {u v w : ↥(twistCommutantSubmodule α)}
    (hu : u ∈ twistCommutantGrading ℒ α i)
    (hv : v ∈ twistCommutantGrading ℒ α j)
    (hw : w ∈ twistCommutantGrading ℒ α k) :
    koszulSign i k • (twistCommutantLieSuperalgebra ℒ hα).bracket
        (twistCommutantLeftMul α u) ((twistCommutantLieSuperalgebra ℒ hα).bracket v w) +
      koszulSign k j • (twistCommutantLieSuperalgebra ℒ hα).bracket
        (twistCommutantLeftMul α w) ((twistCommutantLieSuperalgebra ℒ hα).bracket u v) +
      koszulSign j i • (twistCommutantLieSuperalgebra ℒ hα).bracket
        (twistCommutantLeftMul α v) ((twistCommutantLieSuperalgebra ℒ hα).bracket w u) = 0 := by
  have hbw : (twistCommutantLieSuperalgebra ℒ hα).bracket v w ∈
      twistCommutantGrading ℒ α (j + k) :=
    (twistCommutantLieSuperalgebra ℒ hα).bracket_mem_grading hv hw
  have hbu : (twistCommutantLieSuperalgebra ℒ hα).bracket u v ∈
      twistCommutantGrading ℒ α (i + j) :=
    (twistCommutantLieSuperalgebra ℒ hα).bracket_mem_grading hu hv
  have hbv : (twistCommutantLieSuperalgebra ℒ hα).bracket w u ∈
      twistCommutantGrading ℒ α (k + i) :=
    (twistCommutantLieSuperalgebra ℒ hα).bracket_mem_grading hw hu
  rw [twistCommutantLieSuperalgebra_bracket_twist_left ℒ hα hu hbw,
    twistCommutantLieSuperalgebra_bracket_twist_left ℒ hα hw hbu,
    twistCommutantLieSuperalgebra_bracket_twist_left ℒ hα hv hbv,
    ← map_units_smul (twistCommutantLeftMul α),
    ← map_units_smul (twistCommutantLeftMul α),
    ← map_units_smul (twistCommutantLeftMul α),
    ← map_add, ← map_add, add_right_comm]
  have hjac := @LieSuperalgebra.bracket_jacobi_cyclic R ↥(twistCommutantSubmodule α) _ _ _
    (twistCommutantGrading ℒ α) (decompositionTwistCommutantGrading ℒ hα)
    (twistCommutantLieSuperalgebra ℒ hα) i j k u v w hu hv hw
  exact (congrArg (twistCommutantLeftMul α) hjac).trans (map_zero _)

/-- The Hom-Lie superalgebra structure on `twistCommutantSubmodule α` with superbracket `[u, v]'`
and twisting map `α̃(u) = α ∘ u`. -/
@[expose, instance_reducible]
def twistCommutantHomLieSuperalgebra
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) :
    let _ := decompositionTwistCommutantGrading ℒ hα
    HomLieSuperalgebra R (twistCommutantGrading ℒ α) :=
  let _ := decompositionTwistCommutantGrading ℒ hα
  { bracket := (twistCommutantLieSuperalgebra ℒ hα).bracket
    twist := twistCommutantLeftMul α
    bracket_mem_grading := (twistCommutantLieSuperalgebra ℒ hα).bracket_mem_grading
    twist_mem_grading := fun _ _ hx ↦ twistCommutantLeftMul_mem_grading ℒ hα hx
    bracket_skew := (twistCommutantLieSuperalgebra ℒ hα).bracket_skew
    bracket_homJacobi := fun {_ _ _ _ _ _} hu hv hw ↦
      twistCommutantHomLieSuperalgebra_homJacobi ℒ hα hu hv hw }

@[simp]
theorem twistCommutantHomLieSuperalgebra_bracket
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) :
    (twistCommutantHomLieSuperalgebra ℒ hα).bracket =
      (twistCommutantLieSuperalgebra ℒ hα).bracket := rfl

@[simp]
theorem twistCommutantHomLieSuperalgebra_twist
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) :
    (twistCommutantHomLieSuperalgebra ℒ hα).twist = twistCommutantLeftMul α := rfl

theorem twistCommutantHomLieSuperalgebra_bracket_apply_of_mem
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0)
    {i j : ZMod 2} {u v : ↥(twistCommutantSubmodule α)}
    (hu : u ∈ twistCommutantGrading ℒ α i) (hv : v ∈ twistCommutantGrading ℒ α j) :
    (((twistCommutantHomLieSuperalgebra ℒ hα).bracket u v :
        ↥(twistCommutantSubmodule α)) : L →ₗ[R] L) =
      (u : L →ₗ[R] L).comp (v : L →ₗ[R] L) -
        koszulSign i j • ((v : L →ₗ[R] L).comp (u : L →ₗ[R] L)) :=
  twistCommutantLieSuperalgebra_bracket_apply_of_mem ℒ hα hu hv

@[simp]
theorem coe_twistCommutantHomLieSuperalgebra_twist_apply
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0)
    (u : ↥(twistCommutantSubmodule α)) :
    (((twistCommutantHomLieSuperalgebra ℒ hα).twist u :
        ↥(twistCommutantSubmodule α)) : L →ₗ[R] L) =
      α.comp (u : L →ₗ[R] L) := rfl

end LieAndHomLie

section Witness

/-- Sharpness witness over any commutative ring `R` with `(2 : R) ≠ 0`: on `R × R` with
`prodGrading R R R` and `α = (2 : R) • LinearMap.id`, the commutant Hom-Lie superalgebra
`twistCommutantHomLieSuperalgebra` is not multiplicative. -/
theorem not_isMultiplicative_twistCommutantHomLieSuperalgebra
    (R : Type u) [CommRing R] (h2 : (2 : R) ≠ 0) :
    let α : (R × R) →ₗ[R] (R × R) := (2 : R) • LinearMap.id
    let hα : TauCeti.LinearMap.IsHomogeneous α (prodGrading R R R) (prodGrading R R R) 0 :=
      (TauCeti.LinearMap.isHomogeneous_id (prodGrading R R R)).smul (2 : R)
    let _ := decompositionTwistCommutantGrading (prodGrading R R R) hα
    let _ := twistCommutantHomLieSuperalgebra (prodGrading R R R) hα
    ¬ HomLieSuperalgebra.IsMultiplicative (L := ↥(twistCommutantSubmodule α))
        R (twistCommutantGrading (prodGrading R R R) α) := by
  intro α hα _ _ hmult
  have mem_comm : ∀ f : (R × R) →ₗ[R] (R × R), f ∈ twistCommutantSubmodule α := fun f ↦ by
    rw [mem_twistCommutantSubmodule_iff]
    exact LinearMap.ext fun x ↦ by simp [α]
  let u : ↥(twistCommutantSubmodule α) := ⟨oddNilpotentProdMap R, mem_comm _⟩
  let v : ↥(twistCommutantSubmodule α) := ⟨(LinearEquiv.prodComm R R R).toLinearMap, mem_comm _⟩
  have hu : u ∈ twistCommutantGrading (prodGrading R R R) α 1 :=
    mem_twistCommutantGrading_iff.mpr (isHomogeneous_one_oddNilpotentProdMap R)
  have hv : v ∈ twistCommutantGrading (prodGrading R R R) α 1 :=
    mem_twistCommutantGrading_iff.mpr (isHomogeneous_one_prodComm R)
  have hau : twistCommutantLeftMul α u ∈ twistCommutantGrading (prodGrading R R R) α 1 :=
    twistCommutantLeftMul_mem_grading (prodGrading R R R) hα hu
  have hav : twistCommutantLeftMul α v ∈ twistCommutantGrading (prodGrading R R R) α 1 :=
    twistCommutantLeftMul_mem_grading (prodGrading R R R) hα hv
  have huv : (((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).bracket u v :
      ↥(twistCommutantSubmodule α)) : (R × R) →ₗ[R] (R × R)) = LinearMap.id := by
    rw [twistCommutantHomLieSuperalgebra_bracket_apply_of_mem _ hα hu hv, koszulSign_one_one,
      Units.neg_smul, one_smul, sub_neg_eq_add]
    have hsc := supercommutator_oddNilpotentProdMap_prodComm R
    rw [supercommutator_def, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
      Module.End.mul_eq_comp, Module.End.mul_eq_comp] at hsc
    exact hsc
  have hlhs : (((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).twist
      ((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).bracket u v) :
      ↥(twistCommutantSubmodule α)) : (R × R) →ₗ[R] (R × R)) = α := by
    rw [coe_twistCommutantHomLieSuperalgebra_twist_apply, huv, LinearMap.comp_id]
  have hrhs : (((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).bracket
      ((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).twist u)
      ((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).twist v) :
      ↥(twistCommutantSubmodule α)) : (R × R) →ₗ[R] (R × R)) = α.comp α := by
    rw [twistCommutantHomLieSuperalgebra_twist,
      twistCommutantHomLieSuperalgebra_bracket_apply_of_mem _ hα hau hav, koszulSign_one_one,
      Units.neg_smul, one_smul, sub_neg_eq_add,
      coe_twistCommutantLeftMul_apply, coe_twistCommutantLeftMul_apply]
    refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
    simp [α, u, v, two_mul]
  have heq := congrArg
    (fun z : ↥(twistCommutantSubmodule α) ↦ ((z : (R × R) →ₗ[R] (R × R)) (1, 0)))
    (hmult.map_bracket u v)
  have hL : (((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).twist
      ((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).bracket u v) :
      ↥(twistCommutantSubmodule α)) : (R × R) →ₗ[R] (R × R)) (1, 0) = α (1, 0) :=
    LinearMap.congr_fun hlhs (1, 0)
  have hR : (((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).bracket
      ((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).twist u)
      ((twistCommutantHomLieSuperalgebra (prodGrading R R R) hα).twist v) :
      ↥(twistCommutantSubmodule α)) : (R × R) →ₗ[R] (R × R)) (1, 0) = (α.comp α) (1, 0) :=
    LinearMap.congr_fun hrhs (1, 0)
  have hfst := congrArg Prod.fst (hL.symm.trans (heq.trans hR))
  simp only [α, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Prod.smul_fst, smul_eq_mul, mul_one] at hfst
  apply h2
  have h4 : (2 : R) + 2 = (2 : R) * 2 := by ring
  calc (2 : R) = (2 : R) * 2 - 2 := by rw [← h4, add_sub_cancel_right]
    _ = 2 - 2 := by rw [← hfst]
    _ = 0 := sub_self 2

/-- Over `ℤ` on `prodGrading ℤ ℤ ℤ` with `α = (2 : ℤ) • LinearMap.id`, the commutant Hom-Lie
superalgebra `twistCommutantHomLieSuperalgebra` is not multiplicative. -/
theorem not_isMultiplicative_twistCommutantHomLieSuperalgebra_int :
    let α : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (2 : ℤ) • LinearMap.id
    let hα : TauCeti.LinearMap.IsHomogeneous α (prodGrading ℤ ℤ ℤ) (prodGrading ℤ ℤ ℤ) 0 :=
      (TauCeti.LinearMap.isHomogeneous_id (prodGrading ℤ ℤ ℤ)).smul (2 : ℤ)
    let _ := decompositionTwistCommutantGrading (prodGrading ℤ ℤ ℤ) hα
    let _ := twistCommutantHomLieSuperalgebra (prodGrading ℤ ℤ ℤ) hα
    ¬ HomLieSuperalgebra.IsMultiplicative (L := ↥(twistCommutantSubmodule α))
        ℤ (twistCommutantGrading (prodGrading ℤ ℤ ℤ) α) :=
  not_isMultiplicative_twistCommutantHomLieSuperalgebra ℤ (by norm_num)

end Witness

end TwistCommutant

end Superalgebra
