module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.KoszulBraiding
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.DirectSum.HomogeneousExtend

import Mathlib.Tactic.Abel

/-!
# Color Hom-Algebras: Commutation Factors, Gradings, and Core Structures

This module develops the foundational theory of $\Gamma$-graded color Hom-algebras over a
commutative ring $R$ with respect to an abelian grading group $\Gamma$ and a skew-involutive
bicharacter (commutation factor) $\varepsilon : \Gamma \times \Gamma \to R^{\times}$:

1. **Commutation factor calculus**: auxiliary unit and scalar-action identities for
   `IsSkewInvolutiveBicharacter`, together with standard bicharacters on `ZMod 2`,
   `Fin n → ZMod 2`, `ZMod 2 × ZMod 2` (dot and symplectic), and `ℤ × ℤ`.
2. **Even linear/bilinear maps, homogeneous extension, and product gradings**:
   `PaperLib.ColorHom.IsEvenLinearMap`, `PaperLib.ColorHom.IsEvenBilinearMap`,
   `PaperLib.ColorHom.bilinearMap_ext_of_mem`, `PaperLib.ColorHom.bilinearHomogeneousExtend`, the
   direct-sum grading `PaperLib.ColorHom.prodGrading` on `A × B`, the color commutator
   `PaperLib.ColorHom.colorBracket`, and graded/even color derivations
   `PaperLib.ColorHom.IsColorDerivation` and `PaperLib.ColorHom.IsEvenDerivation`.
3. **Core color Hom-algebra structures**: `PaperLib.ColorHom.Algebra`,
   `PaperLib.ColorHom.HomAssociative`, `PaperLib.ColorHom.CommHomAssociative`,
   `PaperLib.ColorHom.HomNovikov`, and `PaperLib.ColorHom.HomLie`, together with multiplicativity
   predicates and canonical constructions:
   - `PaperLib.ColorHom.CommHomAssociative.toHomNovikov`: every $\varepsilon$-commutative
     Hom-associative color algebra is Hom-Novikov;
   - `PaperLib.ColorHom.HomNovikov.toHomLie`: the color commutator of a Hom-Novikov color algebra
     is a Hom-Lie color algebra;
   - `PaperLib.ColorHom.HomNovikov.yauTwist`, `PaperLib.ColorHom.HomNovikov.yauTwistOfId`,
     `PaperLib.ColorHom.HomLie.yauTwist`, `PaperLib.ColorHom.HomLie.yauTwistOfId`: Yau twists along
     multiplicative even endomorphisms;
   - `PaperLib.ColorHom.CommHomAssociative.novikovOfDerivation`: differential Hom-Novikov color
     algebra $x \diamond y = x \cdot D(y)$ from an even derivation $D$ commuting with $\alpha$.

## Main declarations

- `PaperLib.ColorHom.IsEvenLinearMap`, `PaperLib.ColorHom.IsEvenBilinearMap`,
  `PaperLib.ColorHom.bilinearMap_ext_of_mem`, `PaperLib.ColorHom.bilinearHomogeneousExtend`.
- `PaperLib.ColorHom.prodGrading`, `PaperLib.ColorHom.instDecompositionProdGrading`.
- `PaperLib.ColorHom.colorBracket`, `PaperLib.ColorHom.IsColorDerivation`,
  `PaperLib.ColorHom.IsEvenDerivation`.
- `PaperLib.ColorHom.Algebra`, `PaperLib.ColorHom.homAssociator`,
  `PaperLib.ColorHom.HomAssociative`, `PaperLib.ColorHom.CommHomAssociative`,
  `PaperLib.ColorHom.HomNovikov`, `PaperLib.ColorHom.HomLie`.
- `PaperLib.ColorHom.zmod2Bichar`, `PaperLib.ColorHom.zmod2PowBichar`,
  `PaperLib.ColorHom.zmod2ProdDotBichar`, `PaperLib.ColorHom.zmod2SympBichar`,
  `PaperLib.ColorHom.intProdBichar`.
- `PaperLib.ColorHom.CommHomAssociative.toHomNovikov`, `PaperLib.ColorHom.HomNovikov.toHomLie`,
  `PaperLib.ColorHom.HomNovikov.yauTwist`, `PaperLib.ColorHom.HomNovikov.yauTwistOfId`,
  `PaperLib.ColorHom.HomLie.yauTwist`, `PaperLib.ColorHom.HomLie.yauTwistOfId`,
  `PaperLib.ColorHom.CommHomAssociative.novikovOfDerivation`.
-/

public section

open scoped DirectSum

namespace PaperLib.ColorHom

/-! ### 1. Commutation factor (skew-involutive bicharacter) calculus -/

section Bicharacter

variable {Γ R : Type*} [AddCommGroup Γ] [CommRing R]
variable (ε : Γ → Γ → Rˣ) [IsSkewInvolutiveBicharacter ε]

/-- Left additivity of a commutation factor `ε : Γ → Γ → Rˣ`. -/
theorem eps_add_left (a b c : Γ) : ε (a + b) c = ε a c * ε b c :=
  IsMulBicharacter.map_add_left a b c

/-- Right additivity of a commutation factor `ε : Γ → Γ → Rˣ`. -/
theorem eps_add_right (a b c : Γ) : ε a (b + c) = ε a b * ε a c :=
  IsMulBicharacter.map_add_right a b c

/-- Skew-involutivity `ε a b * ε b a = 1`. -/
theorem eps_mul_swap (a b : Γ) : ε a b * ε b a = 1 :=
  IsSkewInvolutiveBicharacter.mul_swap a b

/-- Normalization `ε 0 a = 1`. -/
theorem eps_zero_left (a : Γ) : ε 0 a = 1 :=
  IsMulBicharacter.map_zero_left ε a

/-- Normalization `ε a 0 = 1`. -/
theorem eps_zero_right (a : Γ) : ε a 0 = 1 :=
  IsMulBicharacter.map_zero_right ε a

/-- Diagonal square `ε a a * ε a a = 1`. -/
theorem eps_self_mul_self (a : Γ) : ε a a * ε a a = 1 :=
  eps_mul_swap ε a a

/-- Over an integral domain `R`, every diagonal value `ε a a` is `1` or `-1`. -/
theorem eps_self_eq_one_or_neg_one [IsDomain R] (a : Γ) :
    (ε a a : R) = 1 ∨ (ε a a : R) = -1 := by
  have h : (ε a a : R) * (ε a a : R) = 1 := by
    rw [← Units.val_mul, eps_self_mul_self ε a, Units.val_one]
  exact mul_self_eq_one_iff.mp h

/-- Negation in the first argument inverts the commutation factor. -/
theorem eps_neg_left (a b : Γ) : ε (-a) b = (ε a b)⁻¹ := by
  apply mul_left_cancel (a := ε a b)
  rw [← eps_add_left ε, add_neg_cancel, eps_zero_left ε, mul_inv_cancel]

/-- Negation in the second argument inverts the commutation factor. -/
theorem eps_neg_right (a b : Γ) : ε a (-b) = (ε a b)⁻¹ := by
  apply mul_left_cancel (a := ε a b)
  rw [← eps_add_right ε, add_neg_cancel, eps_zero_right ε, mul_inv_cancel]

/-- Action of `ε a b` followed by `ε b a` is the identity on any `R`-module. -/
theorem eps_smul_swap_smul {M : Type*} [AddCommMonoid M] [Module R M]
    (a b : Γ) (v : M) : ε a b • (ε b a • v) = v := by
  rw [smul_smul, eps_mul_swap ε, one_smul]

end Bicharacter

/-! ### 2. Standard examples of commutation factors -/

section StandardBicharacters

variable (R : Type*) [CommRing R]

/-- The super bicharacter `ε(i, j) = (-1)^(i * j)` on `ZMod 2`. -/
def zmod2Bichar (i j : ZMod 2) : Rˣ :=
  Units.map (Int.castRingHom R).toMonoidHom (Superalgebra.koszulSign i j)

/-- Definitional unfolding of `zmod2Bichar`. -/
theorem zmod2Bichar_def (i j : ZMod 2) :
    zmod2Bichar R i j = Units.map (Int.castRingHom R).toMonoidHom (Superalgebra.koszulSign i j) :=
  by rfl

/-- `zmod2Bichar R` is a skew-involutive bicharacter on `ZMod 2`. -/
instance instIsSkewInvolutiveBicharacterZMod2 :
    IsSkewInvolutiveBicharacter (zmod2Bichar R) where
  map_add_left i i' j := by
    simp only [zmod2Bichar, Superalgebra.koszulSign_add_left, map_mul]
  map_add_right i j j' := by
    simp only [zmod2Bichar, Superalgebra.koszulSign_add_right, map_mul]
  mul_swap i j := by
    simp only [zmod2Bichar, ← map_mul, IsSkewInvolutiveBicharacter.mul_swap, map_one]

/-- The dot-product bicharacter `ε(α, β) = (-1)^(∑ k, α_k β_k)` on `Fin n → ZMod 2`. -/
def zmod2PowBichar (n : ℕ) (a b : Fin n → ZMod 2) : Rˣ :=
  ∏ k : Fin n, zmod2Bichar R (a k) (b k)

/-- Definitional unfolding of `zmod2PowBichar`. -/
theorem zmod2PowBichar_def (n : ℕ) (a b : Fin n → ZMod 2) :
    zmod2PowBichar R n a b = ∏ k : Fin n, zmod2Bichar R (a k) (b k) := by rfl

/-- `zmod2PowBichar R n` is a skew-involutive bicharacter on `Fin n → ZMod 2`. -/
instance instIsSkewInvolutiveBicharacterZMod2Pow (n : ℕ) :
    IsSkewInvolutiveBicharacter (zmod2PowBichar R n) where
  map_add_left a a' b := by
    simp only [zmod2PowBichar, Pi.add_apply, eps_add_left, Finset.prod_mul_distrib]
  map_add_right a b b' := by
    simp only [zmod2PowBichar, Pi.add_apply, eps_add_right, Finset.prod_mul_distrib]
  mul_swap a b := by
    simp only [zmod2PowBichar, ← Finset.prod_mul_distrib, eps_mul_swap, Finset.prod_const_one]

/-- The dot-product bicharacter `ε((i₁, i₂), (j₁, j₂)) = (-1)^(i₁ j₁ + i₂ j₂)` on
`ZMod 2 × ZMod 2`. -/
def zmod2ProdDotBichar (a b : ZMod 2 × ZMod 2) : Rˣ :=
  zmod2Bichar R a.1 b.1 * zmod2Bichar R a.2 b.2

/-- Definitional unfolding of `zmod2ProdDotBichar`. -/
theorem zmod2ProdDotBichar_def (a b : ZMod 2 × ZMod 2) :
    zmod2ProdDotBichar R a b = zmod2Bichar R a.1 b.1 * zmod2Bichar R a.2 b.2 := by rfl

/-- `zmod2ProdDotBichar R` is a skew-involutive bicharacter on `ZMod 2 × ZMod 2`. -/
instance instIsSkewInvolutiveBicharacterZMod2ProdDot :
    IsSkewInvolutiveBicharacter (zmod2ProdDotBichar R) where
  map_add_left a a' b := by
    simp only [zmod2ProdDotBichar, Prod.fst_add, Prod.snd_add, eps_add_left]
    exact _root_.mul_mul_mul_comm _ _ _ _
  map_add_right a b b' := by
    simp only [zmod2ProdDotBichar, Prod.fst_add, Prod.snd_add, eps_add_right]
    exact _root_.mul_mul_mul_comm _ _ _ _
  mul_swap a b := by
    simp only [zmod2ProdDotBichar]
    rw [_root_.mul_mul_mul_comm, eps_mul_swap, eps_mul_swap, mul_one]

/-- The symplectic bicharacter `ε((i₁, i₂), (j₁, j₂)) = (-1)^(i₁ j₂ - i₂ j₁)` on
`ZMod 2 × ZMod 2`. -/
def zmod2SympBichar (a b : ZMod 2 × ZMod 2) : Rˣ :=
  zmod2Bichar R a.1 b.2 * (zmod2Bichar R a.2 b.1)⁻¹

/-- Definitional unfolding of `zmod2SympBichar`. -/
theorem zmod2SympBichar_def (a b : ZMod 2 × ZMod 2) :
    zmod2SympBichar R a b = zmod2Bichar R a.1 b.2 * (zmod2Bichar R a.2 b.1)⁻¹ := by rfl

/-- `zmod2SympBichar R` is a skew-involutive bicharacter on `ZMod 2 × ZMod 2`. -/
instance instIsSkewInvolutiveBicharacterZMod2Symp :
    IsSkewInvolutiveBicharacter (zmod2SympBichar R) where
  map_add_left a a' b := by
    simp only [zmod2SympBichar, Prod.fst_add, Prod.snd_add, eps_add_left, mul_inv]
    exact _root_.mul_mul_mul_comm _ _ _ _
  map_add_right a b b' := by
    simp only [zmod2SympBichar, Prod.fst_add, Prod.snd_add, eps_add_right, mul_inv]
    exact _root_.mul_mul_mul_comm _ _ _ _
  mul_swap a b := by
    simp only [zmod2SympBichar]
    have h1 : zmod2Bichar R a.1 b.2 * (zmod2Bichar R b.2 a.1)⁻¹ = 1 := by
      have hs : zmod2Bichar R b.2 a.1 = zmod2Bichar R a.1 b.2 := by
        simp only [zmod2Bichar, Superalgebra.koszulSign_comm]
      rw [hs, mul_inv_cancel]
    have h2 : (zmod2Bichar R a.2 b.1)⁻¹ * zmod2Bichar R b.1 a.2 = 1 := by
      have hs : zmod2Bichar R b.1 a.2 = zmod2Bichar R a.2 b.1 := by
        simp only [zmod2Bichar, Superalgebra.koszulSign_comm]
      rw [hs, inv_mul_cancel]
    calc
      zmod2Bichar R a.1 b.2 * (zmod2Bichar R a.2 b.1)⁻¹ *
          (zmod2Bichar R b.1 a.2 * (zmod2Bichar R b.2 a.1)⁻¹)
          = (zmod2Bichar R a.1 b.2 * (zmod2Bichar R b.2 a.1)⁻¹) *
            ((zmod2Bichar R a.2 b.1)⁻¹ * zmod2Bichar R b.1 a.2) := by
          ac_rfl
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := mul_one 1

/-- The bicharacter `ε((i₁, i₂), (j₁, j₂)) = (-1)^((i₁ + i₂)(j₁ + j₂))` on `ℤ × ℤ`. -/
def intProdBichar (a b : ℤ × ℤ) : Rˣ :=
  Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ ((a.1 + a.2) * (b.1 + b.2)))

/-- Definitional unfolding of `intProdBichar`. -/
theorem intProdBichar_def (a b : ℤ × ℤ) :
    intProdBichar R a b =
      Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ ((a.1 + a.2) * (b.1 + b.2))) := by
  rfl

/-- `intProdBichar R` is a skew-involutive bicharacter on `ℤ × ℤ`. -/
instance instIsSkewInvolutiveBicharacterIntProd :
    IsSkewInvolutiveBicharacter (intProdBichar R) where
  map_add_left a a' b := by
    simp only [intProdBichar, Prod.fst_add, Prod.snd_add, ← map_mul, ← zpow_add]
    congr 2; ring
  map_add_right a b b' := by
    simp only [intProdBichar, Prod.fst_add, Prod.snd_add, ← map_mul, ← zpow_add]
    congr 2; ring
  mul_swap a b := by
    simp only [intProdBichar, ← map_mul, ← zpow_add]
    have hmul : (a.1 + a.2) * (b.1 + b.2) + (b.1 + b.2) * (a.1 + a.2) =
        2 * ((a.1 + a.2) * (b.1 + b.2)) := by ring
    rw [hmul, zpow_mul]
    have hsq : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
    rw [hsq, one_zpow, map_one]

end StandardBicharacters

/-! ### 3. Even linear/bilinear maps, homogeneous extension, and product gradings -/

section EvenLinear

variable {Γ R M N P : Type*} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear map `f : M →ₗ[R] N` is even (homogeneous of degree `0`) if `f (ℳ i) ⊆ 𝒩 i`
for all `i : Γ`. -/
@[expose] def IsEvenLinearMap (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N)
    (f : M →ₗ[R] N) : Prop :=
  ∀ ⦃i : Γ⦄ ⦃x : M⦄, x ∈ ℳ i → f x ∈ 𝒩 i

/-- Definitional unfolding of `IsEvenLinearMap`. -/
theorem isEvenLinearMap_def (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N) (f : M →ₗ[R] N) :
    IsEvenLinearMap ℳ 𝒩 f = ∀ ⦃i : Γ⦄ ⦃x : M⦄, x ∈ ℳ i → f x ∈ 𝒩 i := rfl

/-- Characterization of `IsEvenLinearMap`. -/
@[grind =]
theorem isEvenLinearMap_iff {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N} {f : M →ₗ[R] N} :
    IsEvenLinearMap ℳ 𝒩 f ↔ ∀ ⦃i : Γ⦄ ⦃x : M⦄, x ∈ ℳ i → f x ∈ 𝒩 i := Iff.rfl

/-- The identity linear map is even. -/
theorem isEvenLinearMap_id (ℳ : Γ → Submodule R M) :
    IsEvenLinearMap ℳ ℳ (LinearMap.id : Module.End R M) :=
  fun _ _ hx ↦ hx

/-- The zero linear map is even. -/
theorem isEvenLinearMap_zero (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N) :
    IsEvenLinearMap ℳ 𝒩 (0 : M →ₗ[R] N) :=
  fun _ _ _ ↦ Submodule.zero_mem _

/-- Composition of even linear maps is even. -/
theorem IsEvenLinearMap.comp {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {Pgr : Γ → Submodule R P} {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : IsEvenLinearMap 𝒩 Pgr g) (hf : IsEvenLinearMap ℳ 𝒩 f) :
    IsEvenLinearMap ℳ Pgr (g.comp f) :=
  fun _ _ hx ↦ hg (hf hx)

/-- Iterated powers of an even endomorphism are even. -/
theorem IsEvenLinearMap.pow {ℳ : Γ → Submodule R M} {f : Module.End R M}
    (hf : IsEvenLinearMap ℳ ℳ f) : ∀ n : ℕ, IsEvenLinearMap ℳ ℳ (f ^ n)
  | 0 => isEvenLinearMap_id ℳ
  | n + 1 => by
    rw [pow_succ']
    exact IsEvenLinearMap.comp hf (hf.pow n)

end EvenLinear

section EvenBilinear

variable {Γ R M N P : Type*} [AddCommGroup Γ] [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A bilinear map `f : M →ₗ[R] N →ₗ[R] P` is even (degree `0`) if `f (ℳ i) (𝒩 j) ⊆ Pgr (i + j)`
for all `i, j : Γ`. -/
@[expose] def IsEvenBilinearMap (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N)
    (Pgr : Γ → Submodule R P) (f : M →ₗ[R] N →ₗ[R] P) : Prop :=
  ∀ ⦃i j : Γ⦄ ⦃x : M⦄ ⦃y : N⦄, x ∈ ℳ i → y ∈ 𝒩 j → f x y ∈ Pgr (i + j)

/-- Definitional unfolding of `IsEvenBilinearMap`. -/
theorem isEvenBilinearMap_def (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N)
    (Pgr : Γ → Submodule R P) (f : M →ₗ[R] N →ₗ[R] P) :
    IsEvenBilinearMap ℳ 𝒩 Pgr f =
      ∀ ⦃i j : Γ⦄ ⦃x : M⦄ ⦃y : N⦄, x ∈ ℳ i → y ∈ 𝒩 j → f x y ∈ Pgr (i + j) := rfl

/-- Characterization of `IsEvenBilinearMap`. -/
@[grind =]
theorem isEvenBilinearMap_iff {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N}
    {Pgr : Γ → Submodule R P} {f : M →ₗ[R] N →ₗ[R] P} :
    IsEvenBilinearMap ℳ 𝒩 Pgr f ↔
      ∀ ⦃i j : Γ⦄ ⦃x : M⦄ ⦃y : N⦄, x ∈ ℳ i → y ∈ 𝒩 j → f x y ∈ Pgr (i + j) := Iff.rfl

/-- Post-composition of an even bilinear map with an even linear map is even. -/
theorem IsEvenBilinearMap.compLeft {Q : Type*} [AddCommGroup Q] [Module R Q]
    {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N} {Pgr : Γ → Submodule R P}
    {Qgr : Γ → Submodule R Q} {g : P →ₗ[R] Q} {f : M →ₗ[R] N →ₗ[R] P}
    (hg : IsEvenLinearMap Pgr Qgr g) (hf : IsEvenBilinearMap ℳ 𝒩 Pgr f) :
    IsEvenBilinearMap ℳ 𝒩 Qgr (LinearMap.llcomp R N P Q g ∘ₗ f) :=
  fun _ _ _ _ hx hy ↦ hg (hf hx hy)

end EvenBilinear

section HomogeneousExt

variable {Γ R M N P : Type*} [DecidableEq Γ] [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Extensionality for linear maps on a `Γ`-graded module: equality on all homogeneous elements
suffices. -/
theorem linearMap_ext_of_mem {ℳ : Γ → Submodule R M} [DirectSum.Decomposition ℳ]
    {f g : M →ₗ[R] N} (h : ∀ ⦃i : Γ⦄ ⦃x : M⦄, x ∈ ℳ i → f x = g x) : f = g := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous i m => exact h m.2
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Extensionality for bilinear maps on `Γ`-graded modules: equality on all pairs of homogeneous
elements suffices. -/
theorem bilinearMap_ext_of_mem {ℳ : Γ → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝒩 : Γ → Submodule R N} [DirectSum.Decomposition 𝒩] {f g : M →ₗ[R] N →ₗ[R] P}
    (h : ∀ ⦃i j : Γ⦄ ⦃x : M⦄ ⦃y : N⦄, x ∈ ℳ i → y ∈ 𝒩 j → f x y = g x y) : f = g :=
  linearMap_ext_of_mem (ℳ := ℳ) fun _ _ hx ↦
    linearMap_ext_of_mem (ℳ := 𝒩) fun _ _ hy ↦ h hx hy

/-- Unique extension of a family of bilinear maps defined on homogeneous summands `ℳ i × 𝒩 j`
to a bilinear map `M →ₗ[R] N →ₗ[R] P`. -/
noncomputable def bilinearHomogeneousExtend
    (ℳ : Γ → Submodule R M) [DirectSum.Decomposition ℳ]
    (𝒩 : Γ → Submodule R N) [DirectSum.Decomposition 𝒩]
    (f : ∀ i j : Γ, ℳ i →ₗ[R] 𝒩 j →ₗ[R] P) : M →ₗ[R] N →ₗ[R] P :=
  DirectSum.homogeneousExtend ℳ fun i ↦
    { toFun := fun x ↦ DirectSum.homogeneousExtend 𝒩 fun j ↦ f i j x
      map_add' := fun x₁ x₂ ↦ linearMap_ext_of_mem (ℳ := 𝒩) fun j y hy ↦ by
        simp [DirectSum.homogeneousExtend_of_mem 𝒩 _ hy]
      map_smul' := fun r x ↦ linearMap_ext_of_mem (ℳ := 𝒩) fun j y hy ↦ by
        simp [DirectSum.homogeneousExtend_of_mem 𝒩 _ hy] }

/-- Evaluation of `bilinearHomogeneousExtend` on homogeneous elements. -/
theorem bilinearHomogeneousExtend_of_mem
    (ℳ : Γ → Submodule R M) [DirectSum.Decomposition ℳ]
    (𝒩 : Γ → Submodule R N) [DirectSum.Decomposition 𝒩]
    (f : ∀ i j : Γ, ℳ i →ₗ[R] 𝒩 j →ₗ[R] P)
    {i j : Γ} {x : M} {y : N} (hx : x ∈ ℳ i) (hy : y ∈ 𝒩 j) :
    bilinearHomogeneousExtend ℳ 𝒩 f x y = f i j ⟨x, hx⟩ ⟨y, hy⟩ := by
  unfold bilinearHomogeneousExtend
  rw [DirectSum.homogeneousExtend_of_mem ℳ _ hx]
  exact DirectSum.homogeneousExtend_of_mem 𝒩 _ hy

/-- Uniqueness of `bilinearHomogeneousExtend`. -/
theorem bilinearHomogeneousExtend_unique
    (ℳ : Γ → Submodule R M) [DirectSum.Decomposition ℳ]
    (𝒩 : Γ → Submodule R N) [DirectSum.Decomposition 𝒩]
    (f : ∀ i j : Γ, ℳ i →ₗ[R] 𝒩 j →ₗ[R] P) (g : M →ₗ[R] N →ₗ[R] P)
    (hg : ∀ ⦃i j : Γ⦄ ⦃x : M⦄ ⦃y : N⦄ (hx : x ∈ ℳ i) (hy : y ∈ 𝒩 j),
      g x y = f i j ⟨x, hx⟩ ⟨y, hy⟩) :
    g = bilinearHomogeneousExtend ℳ 𝒩 f :=
  bilinearMap_ext_of_mem (ℳ := ℳ) (𝒩 := 𝒩) fun _ _ _ _ hx hy ↦ by
    rw [hg hx hy, bilinearHomogeneousExtend_of_mem ℳ 𝒩 f hx hy]

end HomogeneousExt

/-! ### 4. Direct-sum grading on a product of two `Γ`-graded modules -/

section ProdGradingBasic

variable {Γ R A B : Type*} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The componentwise `Γ`-grading `(𝒜 i) × (ℬ i)` on the direct sum `A × B`. -/
@[expose] def prodGrading (𝒜 : Γ → Submodule R A) (ℬ : Γ → Submodule R B) (i : Γ) :
    Submodule R (A × B) :=
  (𝒜 i).prod (ℬ i)

/-- Definitional unfolding of `prodGrading`. -/
theorem prodGrading_def (𝒜 : Γ → Submodule R A) (ℬ : Γ → Submodule R B) (i : Γ) :
    prodGrading 𝒜 ℬ i = (𝒜 i).prod (ℬ i) := rfl

/-- Membership characterization for `prodGrading`. -/
@[simp, grind =]
theorem mem_prodGrading_iff {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B}
    {i : Γ} {p : A × B} : p ∈ prodGrading 𝒜 ℬ i ↔ p.1 ∈ 𝒜 i ∧ p.2 ∈ ℬ i := Iff.rfl

/-- The product of two even linear maps is an even linear map with respect to `prodGrading`. -/
theorem isEvenLinearMap_prodMap {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B}
    {α : Module.End R A} {β : Module.End R B}
    (hα : IsEvenLinearMap 𝒜 𝒜 α) (hβ : IsEvenLinearMap ℬ ℬ β) :
    IsEvenLinearMap (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) (LinearMap.prodMap α β) :=
  fun _ _ hx ↦ ⟨hα hx.1, hβ hx.2⟩

end ProdGradingBasic

section ProdGradingDecomp

variable {Γ R A B : Type*} [DecidableEq Γ] [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Internal direct-sum decomposition of `A × B` by `prodGrading 𝒜 ℬ`. -/
noncomputable instance instDecompositionProdGrading
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ] :
    DirectSum.Decomposition (prodGrading 𝒜 ℬ) := by
  let inlPiece (i : Γ) : 𝒜 i →ₗ[R] prodGrading 𝒜 ℬ i :=
    { toFun := fun x ↦ ⟨(x.1, 0), ⟨x.2, Submodule.zero_mem _⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  let inrPiece (i : Γ) : ℬ i →ₗ[R] prodGrading 𝒜 ℬ i :=
    { toFun := fun b ↦ ⟨(0, b.1), ⟨Submodule.zero_mem _, b.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (smul_zero _).symm rfl) }
  let decompMap : A × B →ₗ[R] ⨁ i : Γ, prodGrading 𝒜 ℬ i :=
    ((DirectSum.lmap inlPiece).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap).comp
      (LinearMap.fst R A B) +
    ((DirectSum.lmap inrPiece).comp (DirectSum.decomposeLinearEquiv ℬ).toLinearMap).comp
      (LinearMap.snd R A B)
  refine DirectSum.Decomposition.ofLinearMap (prodGrading 𝒜 ℬ) decompMap ?_ ?_
  · refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨x, b⟩
    have hleft :
        DirectSum.coeLinearMap (prodGrading 𝒜 ℬ)
          (DirectSum.lmap inlPiece (DirectSum.decomposeLinearEquiv 𝒜 x)) = (x, (0 : B)) := by
      induction x using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero =>
        simp only [map_zero]
        rfl
      | @homogeneous i m =>
        rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 m.2]
        change DirectSum.coeLinearMap (prodGrading 𝒜 ℬ)
          (DirectSum.lmap inlPiece (DirectSum.lof R Γ (fun j ↦ 𝒜 j) i m)) = (m.1, 0)
        rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
        rfl
      | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add, map_add, map_add, hx₁, hx₂, Prod.mk_add_mk, add_zero]
    have hright :
        DirectSum.coeLinearMap (prodGrading 𝒜 ℬ)
          (DirectSum.lmap inrPiece (DirectSum.decomposeLinearEquiv ℬ b)) = ((0 : A), b) := by
      induction b using DirectSum.Decomposition.inductionOn ℬ with
      | zero =>
        simp only [map_zero]
        rfl
      | @homogeneous i m =>
        rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℬ m.2]
        change DirectSum.coeLinearMap (prodGrading 𝒜 ℬ)
          (DirectSum.lmap inrPiece (DirectSum.lof R Γ (fun j ↦ ℬ j) i m)) = (0, m.1)
        rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
        rfl
      | add b₁ b₂ hb₁ hb₂ =>
        rw [map_add, map_add, map_add, hb₁, hb₂, Prod.mk_add_mk, add_zero]
    change DirectSum.coeLinearMap (prodGrading 𝒜 ℬ)
        (DirectSum.lmap inlPiece (DirectSum.decomposeLinearEquiv 𝒜 x) +
          DirectSum.lmap inrPiece (DirectSum.decomposeLinearEquiv ℬ b)) = (x, b)
    rw [map_add, hleft, hright, Prod.mk_add_mk, add_zero, zero_add]
  · refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun p ↦ ?_
    have hp1 : p.1.1 ∈ 𝒜 i := p.2.1
    have hp2 : p.1.2 ∈ ℬ i := p.2.2
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    change DirectSum.lmap inlPiece (DirectSum.decomposeLinearEquiv 𝒜 p.1.1) +
        DirectSum.lmap inrPiece (DirectSum.decomposeLinearEquiv ℬ p.1.2) =
      DirectSum.lof R Γ (fun j ↦ prodGrading 𝒜 ℬ j) i p
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem 𝒜 hp1, DirectSum.decompose_of_mem ℬ hp2]
    change DirectSum.lmap inlPiece (DirectSum.lof R Γ (fun j ↦ 𝒜 j) i ⟨p.1.1, hp1⟩) +
      DirectSum.lmap inrPiece (DirectSum.lof R Γ (fun j ↦ ℬ j) i ⟨p.1.2, hp2⟩) =
      DirectSum.lof R Γ (fun j ↦ prodGrading 𝒜 ℬ j) i p
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, ← map_add]
    congr 1
    ext <;> simp [inlPiece, inrPiece]

end ProdGradingDecomp

/-! ### 5. Color commutator and graded derivations -/

section Bracket

variable {Γ R A : Type*} [DecidableEq Γ] [CommRing R] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
variable (ε : Γ → Γ → Rˣ)

/-- The color commutator `[x, y] = x · y - ε(x, y) (y · x)` extended bilinearly from homogeneous
elements. -/
noncomputable def colorBracket (mul : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  bilinearHomogeneousExtend 𝒜 𝒜 fun i j ↦
    { toFun := fun x ↦
        { toFun := fun y ↦ mul x.1 y.1 - ε i j • mul y.1 x.1
          map_add' := fun y₁ y₂ ↦ by
            simp only [Submodule.coe_add, map_add, LinearMap.add_apply, smul_add]
            abel
          map_smul' := fun r y ↦ by
            simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply,
              smul_sub, smul_comm r (ε i j)] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change mul (x₁.1 + x₂.1) y.1 - ε i j • mul y.1 (x₁.1 + x₂.1) =
          (mul x₁.1 y.1 - ε i j • mul y.1 x₁.1) + (mul x₂.1 y.1 - ε i j • mul y.1 x₂.1)
        simp only [map_add, LinearMap.add_apply, smul_add]
        abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        change mul (r • x.1) y.1 - ε i j • mul y.1 (r • x.1) =
          r • (mul x.1 y.1 - ε i j • mul y.1 x.1)
        simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_comm r (ε i j)] }

/-- Evaluation of `colorBracket` on homogeneous elements `x ∈ 𝒜 i`, `y ∈ 𝒜 j`. -/
theorem colorBracket_of_mem (mul : A →ₗ[R] A →ₗ[R] A)
    {i j : Γ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    colorBracket 𝒜 ε mul x y = mul x y - ε i j • mul y x :=
  bilinearHomogeneousExtend_of_mem 𝒜 𝒜 _ hx hy

end Bracket

section BracketProps

variable {Γ R A : Type*} [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]
variable [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
variable (ε : Γ → Γ → Rˣ)

/-- If `mul` is an even bilinear map, then `colorBracket 𝒜 ε mul` is also even. -/
theorem isEvenBilinearMap_colorBracket {mul : A →ₗ[R] A →ₗ[R] A}
    (hmul : IsEvenBilinearMap 𝒜 𝒜 𝒜 mul) :
    IsEvenBilinearMap 𝒜 𝒜 𝒜 (colorBracket 𝒜 ε mul) := by
  intro i j x y hx hy
  rw [colorBracket_of_mem 𝒜 ε mul hx hy]
  refine Submodule.sub_mem _ (hmul hx hy) ?_
  rw [Units.smul_def, add_comm i j]
  exact Submodule.smul_mem _ _ (hmul hy hx)

/-- The color commutator is `ε`-skew-symmetric on homogeneous elements. -/
theorem colorBracket_skew [IsSkewInvolutiveBicharacter ε] (mul : A →ₗ[R] A →ₗ[R] A)
    {i j : Γ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    colorBracket 𝒜 ε mul x y = -(ε i j • colorBracket 𝒜 ε mul y x) := by
  rw [colorBracket_of_mem 𝒜 ε mul hx hy, colorBracket_of_mem 𝒜 ε mul hy hx,
    smul_sub, eps_smul_swap_smul, neg_sub]

end BracketProps

section ColorDerivDefs

variable {Γ R A : Type*} [AddCommGroup Γ] [CommRing R] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) (ε : Γ → Γ → Rˣ)

/-- A linear map `D : Module.End R A` is a color derivation of degree `d : Γ` with respect to
`mul` and `ε` if `D (𝒜 i) ⊆ 𝒜 (i + d)` and `D (mul x y) = mul (D x) y + ε(d, i) • mul x (D y)`
for homogeneous `x ∈ 𝒜 i`, `y ∈ 𝒜 j`. -/
@[expose] def IsColorDerivation (mul : A →ₗ[R] A →ₗ[R] A) (d : Γ) (D : Module.End R A) : Prop :=
  (∀ ⦃i : Γ⦄ ⦃x : A⦄, x ∈ 𝒜 i → D x ∈ 𝒜 (i + d)) ∧
    ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      D (mul x y) = mul (D x) y + ε d i • mul x (D y)

/-- Definitional unfolding of `IsColorDerivation`. -/
theorem isColorDerivation_def (mul : A →ₗ[R] A →ₗ[R] A) (d : Γ) (D : Module.End R A) :
    IsColorDerivation 𝒜 ε mul d D =
      ((∀ ⦃i : Γ⦄ ⦃x : A⦄, x ∈ 𝒜 i → D x ∈ 𝒜 (i + d)) ∧
        ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          D (mul x y) = mul (D x) y + ε d i • mul x (D y)) := rfl

end ColorDerivDefs

section EvenDerivDefs

variable {Γ R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A)

/-- An even derivation is an even endomorphism satisfying the untwisted Leibniz rule
`D (mul x y) = mul (D x) y + mul x (D y)` on all homogeneous elements. -/
@[expose] def IsEvenDerivation (mul : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) : Prop :=
  IsEvenLinearMap 𝒜 𝒜 D ∧
    ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → D (mul x y) = mul (D x) y + mul x (D y)

/-- Definitional unfolding of `IsEvenDerivation`. -/
theorem isEvenDerivation_def (mul : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) :
    IsEvenDerivation 𝒜 mul D =
      (IsEvenLinearMap 𝒜 𝒜 D ∧
        ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → D (mul x y) = mul (D x) y + mul x (D y)) :=
  rfl

/-- Color derivations of degree `0` coincide with even derivations. -/
theorem isColorDerivation_zero_iff [AddCommGroup Γ] (ε : Γ → Γ → Rˣ)
    [IsSkewInvolutiveBicharacter ε] (mul : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) :
    IsColorDerivation 𝒜 ε mul 0 D ↔ IsEvenDerivation 𝒜 mul D := by
  simp only [IsColorDerivation, IsEvenDerivation, IsEvenLinearMap, add_zero, eps_zero_left,
    one_smul]

end EvenDerivDefs

section EvenDerivMap

variable {Γ R A : Type*} [DecidableEq Γ] [CommRing R] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- An even derivation satisfies the Leibniz rule on arbitrary (not necessarily homogeneous)
elements. -/
theorem IsEvenDerivation.map_mul {mul : A →ₗ[R] A →ₗ[R] A} {D : Module.End R A}
    (hD : IsEvenDerivation 𝒜 mul D) (x y : A) :
    D (mul x y) = mul (D x) y + mul x (D y) := by
  have h1 : D.comp (mul x) = mul (D x) + (mul x).comp D := by
    refine linearMap_ext_of_mem (ℳ := 𝒜) fun j z hz ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i m => exact hD.2 m.2 hz
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
      abel
  exact LinearMap.congr_fun h1 y

end EvenDerivMap

/-! ### 6. Core color Hom-algebra structures -/

section CoreStructures

variable (R Γ A : Type*) [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) (ε : Γ → Γ → Rˣ)

/-- A color Hom-algebra `(A, ·, ε, α)` is a `Γ`-graded `R`-module equipped with an even bilinear
multiplication `mul` and an even linear twisting map `twist`. -/
@[ext]
structure Algebra where
  /-- The even bilinear multiplication `· : A →ₗ[R] A →ₗ[R] A`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The even linear twisting map `α : A →ₗ[R] A`. -/
  twist : Module.End R A
  /-- Evenness (degree `0`) of the multiplication `mul`. -/
  mul_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 mul
  /-- Evenness (degree `0`) of the twisting map `twist`. -/
  twist_even : IsEvenLinearMap 𝒜 𝒜 twist

/-- A Hom-associative color Hom-algebra satisfies `α(x) · (y · z) = (x · y) · α(z)` on
homogeneous elements. -/
@[ext]
structure HomAssociative extends Algebra R Γ A 𝒜 where
  /-- Hom-associativity `α(x) · (y · z) = (x · y) · α(z)` on homogeneous elements. -/
  hom_assoc : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (twist x) (mul y z) = mul (mul x y) (twist z)

/-- An `ε`-commutative Hom-associative color Hom-algebra additionally satisfies
`x · y = ε(x, y) (y · x)` on homogeneous elements. -/
@[ext]
structure CommHomAssociative extends HomAssociative R Γ A 𝒜 where
  /-- `ε`-commutativity `x · y = ε(x, y) • (y · x)` on homogeneous elements. -/
  mul_comm : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → mul x y = ε i j • mul y x

/-- A Hom-Novikov color Hom-algebra satisfies Hom-left-symmetry and Hom-right-commutativity on
homogeneous elements. -/
@[ext]
structure HomNovikov extends Algebra R Γ A 𝒜 where
  /-- Hom-left-symmetry:
  `(x · y) · α(z) - α(x) · (y · z) = ε(x, y) • ((y · x) · α(z) - α(y) · (x · z))`. -/
  left_symm : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (mul x y) (twist z) - mul (twist x) (mul y z) =
      ε i j • (mul (mul y x) (twist z) - mul (twist y) (mul x z))
  /-- Hom-right-commutativity: `(x · y) · α(z) = ε(y, z) • ((x · z) · α(y))`. -/
  right_comm : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (mul x y) (twist z) = ε j k • mul (mul x z) (twist y)

/-- A Hom-Lie color Hom-algebra `(A, [·, ·], ε, α)` consists of an even bilinear bracket and even
linear twisting map satisfying `ε`-skew-symmetry and the cyclic `ε`-Hom-Jacobi identity. -/
@[ext]
structure HomLie where
  /-- The even bilinear bracket `[·, ·] : A →ₗ[R] A →ₗ[R] A`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- The even linear twisting map `α : A →ₗ[R] A`. -/
  twist : Module.End R A
  /-- Evenness (degree `0`) of the bracket. -/
  bracket_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 bracket
  /-- Evenness (degree `0`) of the twisting map. -/
  twist_even : IsEvenLinearMap 𝒜 𝒜 twist
  /-- `ε`-skew-symmetry `[x, y] = -(ε(x, y) • [y, x])` on homogeneous elements. -/
  bracket_skew : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    bracket x y = -(ε i j • bracket y x)
  /-- Cyclic `ε`-Hom-Jacobi identity
  `ε(z, x) • [α(x), [y, z]] + ε(x, y) • [α(y), [z, x]] + ε(y, z) • [α(z), [x, y]] = 0`. -/
  hom_jacobi : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    ε k i • bracket (twist x) (bracket y z) +
      ε i j • bracket (twist y) (bracket z x) +
      ε j k • bracket (twist z) (bracket x y) = 0

end CoreStructures

section CoreProps

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- The Hom-associator `as_A(x, y, z) = α(x) · (y · z) - (x · y) · α(z)`. -/
@[expose] def homAssociator (C : Algebra R Γ A 𝒜) (x y z : A) : A :=
  C.mul (C.twist x) (C.mul y z) - C.mul (C.mul x y) (C.twist z)

/-- Definitional unfolding of `homAssociator`. -/
theorem homAssociator_def (C : Algebra R Γ A 𝒜) (x y z : A) :
    homAssociator C x y z = C.mul (C.twist x) (C.mul y z) - C.mul (C.mul x y) (C.twist z) := rfl

/-- A color Hom-algebra is multiplicative if `α(x · y) = α(x) · α(y)` for all homogeneous
`x, y`. -/
@[expose] def IsMultiplicative (C : Algebra R Γ A 𝒜) : Prop :=
  ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → C.twist (C.mul x y) = C.mul (C.twist x) (C.twist y)

/-- Multiplicativity of a Hom-Lie color Hom-algebra: `α([x, y]) = [α(x), α(y)]`. -/
@[expose] def HomLie.IsMultiplicative (L : HomLie R Γ A 𝒜 ε) : Prop :=
  ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y)

end CoreProps

/-! ### 7. Canonical constructions and functorial theorems -/

section ConstructionsBasic

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- Hom-associativity holds on homogeneous elements via vanishing of the Hom-associator. -/
theorem HomAssociative.homAssociator_eq_zero (C : HomAssociative R Γ A 𝒜)
    {i j k : Γ} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    homAssociator C.toAlgebra x y z = 0 :=
  sub_eq_zero.mpr (C.hom_assoc hx hy hz)

/-- Every `ε`-commutative Hom-associative color Hom-algebra is a Hom-Novikov color Hom-algebra. -/
def CommHomAssociative.toHomNovikov (C : CommHomAssociative R Γ A 𝒜 ε) :
    HomNovikov R Γ A 𝒜 ε where
  mul := C.mul
  twist := C.twist
  mul_even := C.mul_even
  twist_even := C.twist_even
  left_symm {i j k x y z} hx hy hz := by
    rw [C.hom_assoc hx hy hz, C.hom_assoc hy hx hz, sub_self, sub_self, smul_zero]
  right_comm {i j k x y z} hx hy hz := by
    have h1 := (C.hom_assoc hx hy hz).symm
    have h2 : C.mul y z = ε j k • C.mul z y := C.mul_comm hy hz
    have h3 := C.hom_assoc hx hz hy
    rw [h1, h2, LinearMap.map_smul_of_tower, h3]

/-- Yau twist of a Hom-Novikov color Hom-algebra `(A, ·, ε, α)` along a multiplicative even
endomorphism `β` commuting with `α`: the product `x ·_β y = β(x · y)` with twist `β ∘ α` is a
Hom-Novikov color Hom-algebra. -/
def HomNovikov.yauTwist (N : HomNovikov R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (N.mul x y) = N.mul (β x) (β y))
    (hβ_comm : β.comp N.twist = N.twist.comp β) :
    HomNovikov R Γ A 𝒜 ε where
  mul := LinearMap.llcomp R A A A β ∘ₗ N.mul
  twist := β.comp N.twist
  mul_even := N.mul_even.compLeft hβ_even
  twist_even := hβ_even.comp N.twist_even
  left_symm {i j k x y z} hx hy hz := by
    have hcomm : ∀ w, β (N.twist w) = N.twist (β w) := fun w ↦ LinearMap.congr_fun hβ_comm w
    have hβx : β x ∈ 𝒜 i := hβ_even hx
    have hβy : β y ∈ 𝒜 j := hβ_even hy
    have hβz : β z ∈ 𝒜 k := hβ_even hz
    have hL : ∀ ⦃a b c : Γ⦄ ⦃u v w : A⦄, u ∈ 𝒜 a → v ∈ 𝒜 b → w ∈ 𝒜 c →
        β (N.mul (β (N.mul u v)) (β (N.twist w))) =
          N.mul (N.mul (β (β u)) (β (β v))) (N.twist (β (β w))) := by
      intro a b c u v w hu hv hw
      rw [hβ_mul (hβ_even (N.mul_even hu hv)) (hβ_even (N.twist_even hw)),
        hβ_mul hu hv, hβ_mul (hβ_even hu) (hβ_even hv), hcomm, hcomm]
    have hR : ∀ ⦃a b c : Γ⦄ ⦃u v w : A⦄, u ∈ 𝒜 a → v ∈ 𝒜 b → w ∈ 𝒜 c →
        β (N.mul (β (N.twist u)) (β (N.mul v w))) =
          N.mul (N.twist (β (β u))) (N.mul (β (β v)) (β (β w))) := by
      intro a b c u v w hu hv hw
      rw [hβ_mul (hβ_even (N.twist_even hu)) (hβ_even (N.mul_even hv hw)),
        hβ_mul hv hw, hβ_mul (hβ_even hv) (hβ_even hw), hcomm, hcomm]
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [hL hx hy hz, hR hx hy hz, hL hy hx hz, hR hy hx hz]
    exact N.left_symm (hβ_even hβx) (hβ_even hβy) (hβ_even hβz)
  right_comm {i j k x y z} hx hy hz := by
    have hcomm : ∀ w, β (N.twist w) = N.twist (β w) := fun w ↦ LinearMap.congr_fun hβ_comm w
    have hβx : β x ∈ 𝒜 i := hβ_even hx
    have hβy : β y ∈ 𝒜 j := hβ_even hy
    have hβz : β z ∈ 𝒜 k := hβ_even hz
    have hL : ∀ ⦃a b c : Γ⦄ ⦃u v w : A⦄, u ∈ 𝒜 a → v ∈ 𝒜 b → w ∈ 𝒜 c →
        β (N.mul (β (N.mul u v)) (β (N.twist w))) =
          N.mul (N.mul (β (β u)) (β (β v))) (N.twist (β (β w))) := by
      intro a b c u v w hu hv hw
      rw [hβ_mul (hβ_even (N.mul_even hu hv)) (hβ_even (N.twist_even hw)),
        hβ_mul hu hv, hβ_mul (hβ_even hu) (hβ_even hv), hcomm, hcomm]
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [hL hx hy hz, hL hx hz hy]
    exact N.right_comm (hβ_even hβx) (hβ_even hβy) (hβ_even hβz)

/-- Yau twist of a Novikov color algebra (`twist = id`) along an even endomorphism `α` preserving
multiplication. -/
def HomNovikov.yauTwistOfId (N : HomNovikov R Γ A 𝒜 ε)
    (hId : N.twist = LinearMap.id) (α : Module.End R A) (hα_even : IsEvenLinearMap 𝒜 𝒜 α)
    (hα_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (N.mul x y) = N.mul (α x) (α y)) :
    HomNovikov R Γ A 𝒜 ε :=
  N.yauTwist α hα_even hα_mul (by rw [hId, LinearMap.comp_id, LinearMap.id_comp])

/-- Yau twist of a Hom-Lie color Hom-algebra `(A, [·, ·], ε, α)` along a multiplicative even
endomorphism `β` commuting with `α`. -/
def HomLie.yauTwist (L : HomLie R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_br : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      β (L.bracket x y) = L.bracket (β x) (β y))
    (hβ_comm : β.comp L.twist = L.twist.comp β) :
    HomLie R Γ A 𝒜 ε where
  bracket := LinearMap.llcomp R A A A β ∘ₗ L.bracket
  twist := β.comp L.twist
  bracket_even := L.bracket_even.compLeft hβ_even
  twist_even := hβ_even.comp L.twist_even
  bracket_skew {i j x y} hx hy := by
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [L.bracket_skew hx hy, map_neg, LinearMap.map_smul_of_tower]
  hom_jacobi {i j k x y z} hx hy hz := by
    have hcomm : ∀ w, β (L.twist w) = L.twist (β w) := fun w ↦ LinearMap.congr_fun hβ_comm w
    have hβx : β x ∈ 𝒜 i := hβ_even hx
    have hβy : β y ∈ 𝒜 j := hβ_even hy
    have hβz : β z ∈ 𝒜 k := hβ_even hz
    have hT : ∀ ⦃a b c : Γ⦄ ⦃u v w : A⦄, u ∈ 𝒜 a → v ∈ 𝒜 b → w ∈ 𝒜 c →
        β (L.bracket (β (L.twist u)) (β (L.bracket v w))) =
          L.bracket (L.twist (β (β u))) (L.bracket (β (β v)) (β (β w))) := by
      intro a b c u v w hu hv hw
      rw [hβ_br (hβ_even (L.twist_even hu)) (hβ_even (L.bracket_even hv hw)),
        hβ_br hv hw, hβ_br (hβ_even hv) (hβ_even hw), hcomm, hcomm]
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [hT hx hy hz, hT hy hz hx, hT hz hx hy]
    exact L.hom_jacobi (hβ_even hβx) (hβ_even hβy) (hβ_even hβz)

/-- Yau twist of a Lie color algebra (`twist = id`) along a Lie color algebra endomorphism `α`. -/
def HomLie.yauTwistOfId (L : HomLie R Γ A 𝒜 ε)
    (hId : L.twist = LinearMap.id) (α : Module.End R A) (hα_even : IsEvenLinearMap 𝒜 𝒜 α)
    (hα_br : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      α (L.bracket x y) = L.bracket (α x) (α y)) :
    HomLie R Γ A 𝒜 ε :=
  L.yauTwist α hα_even hα_br (by rw [hId, LinearMap.comp_id, LinearMap.id_comp])

/-- Differential construction of a Hom-Novikov color Hom-algebra: if `(A, ·, ε, α)` is an
`ε`-commutative Hom-associative color Hom-algebra and `D` is an even derivation commuting with `α`,
then `x ⋄ y = x · D(y)` defines a Hom-Novikov color Hom-algebra `(A, ⋄, ε, α)`. -/
def CommHomAssociative.novikovOfDerivation
    (C : CommHomAssociative R Γ A 𝒜 ε) (D : Module.End R A)
    (hD : IsEvenDerivation 𝒜 C.mul D) (hcomm : C.twist.comp D = D.comp C.twist) :
    HomNovikov R Γ A 𝒜 ε where
  mul :=
    { toFun := fun x ↦ (C.mul x).comp D
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  twist := C.twist
  mul_even _ _ _ _ hx hy := C.mul_even hx (hD.1 hy)
  twist_even := C.twist_even
  left_symm {i j k x y z} hx hy hz := by
    have hDcomm : ∀ w, C.twist (D w) = D (C.twist w) := fun w ↦ LinearMap.congr_fun hcomm w
    have hDx : D x ∈ 𝒜 i := hD.1 hx
    have hDy : D y ∈ 𝒜 j := hD.1 hy
    have hDz : D z ∈ 𝒜 k := hD.1 hz
    have hDDz : D (D z) ∈ 𝒜 k := hD.1 hDz
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [hD.2 hy hDz, hD.2 hx hDz, map_add, map_add, ← hDcomm z,
      C.hom_assoc hx hDy hDz, C.hom_assoc hy hDx hDz,
      C.hom_assoc hx hy hDDz, C.hom_assoc hy hx hDDz]
    have hxy : C.mul x y = ε i j • C.mul y x := C.mul_comm hx hy
    rw [hxy, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    simp only [sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg]
  right_comm {i j k x y z} hx hy hz := by
    have hDcomm : ∀ w, C.twist (D w) = D (C.twist w) := fun w ↦ LinearMap.congr_fun hcomm w
    have hDy : D y ∈ 𝒜 j := hD.1 hy
    have hDz : D z ∈ 𝒜 k := hD.1 hz
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [← hDcomm z, ← hDcomm y, ← C.hom_assoc hx hDy hDz, ← C.hom_assoc hx hDz hDy,
      C.mul_comm hDy hDz, LinearMap.map_smul_of_tower]

/-- Multiplication in `C.toHomNovikov` coincides with `C.mul`. -/
@[simp]
theorem CommHomAssociative.toHomNovikov_mul (C : CommHomAssociative R Γ A 𝒜 ε) (x y : A) :
    C.toHomNovikov.mul x y = C.mul x y := by rfl

/-- Twist in `C.toHomNovikov` coincides with `C.twist`. -/
@[simp]
theorem CommHomAssociative.toHomNovikov_twist (C : CommHomAssociative R Γ A 𝒜 ε) :
    C.toHomNovikov.twist = C.twist := by rfl

/-- Evaluation of the Yau-twisted Hom-Novikov multiplication. -/
@[simp]
theorem HomNovikov.yauTwist_mul_apply (N : HomNovikov R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (N.mul x y) = N.mul (β x) (β y))
    (hβ_comm : β.comp N.twist = N.twist.comp β) (x y : A) :
    (N.yauTwist β hβ_even hβ_mul hβ_comm).mul x y = β (N.mul x y) := by rfl

/-- Twisting map of a Yau-twisted Hom-Novikov color algebra. -/
@[simp]
theorem HomNovikov.yauTwist_twist (N : HomNovikov R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (N.mul x y) = N.mul (β x) (β y))
    (hβ_comm : β.comp N.twist = N.twist.comp β) :
    (N.yauTwist β hβ_even hβ_mul hβ_comm).twist = β.comp N.twist := by rfl

/-- Evaluation of the Yau-twisted Hom-Lie bracket. -/
@[simp]
theorem HomLie.yauTwist_bracket_apply (L : HomLie R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_br : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      β (L.bracket x y) = L.bracket (β x) (β y))
    (hβ_comm : β.comp L.twist = L.twist.comp β) (x y : A) :
    (L.yauTwist β hβ_even hβ_br hβ_comm).bracket x y = β (L.bracket x y) := by rfl

/-- Twisting map of a Yau-twisted Hom-Lie color algebra. -/
@[simp]
theorem HomLie.yauTwist_twist (L : HomLie R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_br : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      β (L.bracket x y) = L.bracket (β x) (β y))
    (hβ_comm : β.comp L.twist = L.twist.comp β) :
    (L.yauTwist β hβ_even hβ_br hβ_comm).twist = β.comp L.twist := by rfl

/-- Evaluation of multiplication in `C.novikovOfDerivation`. -/
@[simp]
theorem CommHomAssociative.novikovOfDerivation_mul_apply
    (C : CommHomAssociative R Γ A 𝒜 ε) (D : Module.End R A)
    (hD : IsEvenDerivation 𝒜 C.mul D) (hcomm : C.twist.comp D = D.comp C.twist) (x y : A) :
    (C.novikovOfDerivation D hD hcomm).mul x y = C.mul x (D y) := by rfl

/-- Twisting map of `C.novikovOfDerivation`. -/
@[simp]
theorem CommHomAssociative.novikovOfDerivation_twist
    (C : CommHomAssociative R Γ A 𝒜 ε) (D : Module.End R A)
    (hD : IsEvenDerivation 𝒜 C.mul D) (hcomm : C.twist.comp D = D.comp C.twist) :
    (C.novikovOfDerivation D hD hcomm).twist = C.twist := by rfl

end ConstructionsBasic

section ConstructionsDecomp

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
variable [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} [DirectSum.Decomposition 𝒜]
variable {ε : Γ → Γ → Rˣ} [IsSkewInvolutiveBicharacter ε]

/-- Every Hom-Novikov color Hom-algebra is Hom-Lie admissible: the color commutator
`[x, y] = x · y - ε(x, y) (y · x)` defines a Hom-Lie color Hom-algebra. -/
noncomputable def HomNovikov.toHomLie
    (N : HomNovikov R Γ A 𝒜 ε) : HomLie R Γ A 𝒜 ε where
  bracket := colorBracket 𝒜 ε N.mul
  twist := N.twist
  bracket_even := isEvenBilinearMap_colorBracket 𝒜 ε N.mul_even
  twist_even := N.twist_even
  bracket_skew {i j x y} hx hy := colorBracket_skew 𝒜 ε N.mul hx hy
  hom_jacobi {i j k x y z} hx hy hz := by
    have htx : N.twist x ∈ 𝒜 i := N.twist_even hx
    have hty : N.twist y ∈ 𝒜 j := N.twist_even hy
    have htz : N.twist z ∈ 𝒜 k := N.twist_even hz
    have hyz : colorBracket 𝒜 ε N.mul y z ∈ 𝒜 (j + k) :=
      isEvenBilinearMap_colorBracket 𝒜 ε N.mul_even hy hz
    have hzx : colorBracket 𝒜 ε N.mul z x ∈ 𝒜 (k + i) :=
      isEvenBilinearMap_colorBracket 𝒜 ε N.mul_even hz hx
    have hxy : colorBracket 𝒜 ε N.mul x y ∈ 𝒜 (i + j) :=
      isEvenBilinearMap_colorBracket 𝒜 ε N.mul_even hx hy
    rw [colorBracket_of_mem 𝒜 ε N.mul htx hyz, colorBracket_of_mem 𝒜 ε N.mul hty hzx,
      colorBracket_of_mem 𝒜 ε N.mul htz hxy,
      colorBracket_of_mem 𝒜 ε N.mul hy hz, colorBracket_of_mem 𝒜 ε N.mul hz hx,
      colorBracket_of_mem 𝒜 ε N.mul hx hy]
    simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      smul_sub, smul_smul, eps_add_right]
    have hL1 : N.mul (N.mul y z) (N.twist x) - N.mul (N.twist y) (N.mul z x) =
        ε j k • (N.mul (N.mul z y) (N.twist x) - N.mul (N.twist z) (N.mul y x)) :=
      N.left_symm hy hz hx
    have hL2 : N.mul (N.mul z x) (N.twist y) - N.mul (N.twist z) (N.mul x y) =
        ε k i • (N.mul (N.mul x z) (N.twist y) - N.mul (N.twist x) (N.mul z y)) :=
      N.left_symm hz hx hy
    have hL3 : N.mul (N.mul x y) (N.twist z) - N.mul (N.twist x) (N.mul y z) =
        ε i j • (N.mul (N.mul y x) (N.twist z) - N.mul (N.twist y) (N.mul x z)) :=
      N.left_symm hx hy hz
    have c1 : ε k i * (ε i j * ε i k) = ε i j := by
      rw [← mul_assoc, mul_right_comm, eps_mul_swap, one_mul]
    have c2 : ε k i * (ε i j * ε i k * ε j k) = ε i j * ε j k := by
      rw [← mul_assoc, c1]
    have c3 : ε i j * (ε j k * ε j i) = ε j k := by
      rw [← mul_assoc, mul_right_comm, eps_mul_swap, one_mul]
    have c4 : ε i j * (ε j k * ε j i * ε k i) = ε j k * ε k i := by
      rw [← mul_assoc, c3]
    have c5 : ε j k * (ε k i * ε k j) = ε k i := by
      rw [← mul_assoc, mul_right_comm, eps_mul_swap, one_mul]
    have c6 : ε j k * (ε k i * ε k j * ε i j) = ε k i * ε i j := by
      rw [← mul_assoc, c5]
    rw [c1, c2, c3, c4, c5, c6]
    have e1 : ε i j • (N.mul (N.mul y z) (N.twist x) - N.mul (N.twist y) (N.mul z x)) -
        (ε i j * ε j k) • (N.mul (N.mul z y) (N.twist x) - N.mul (N.twist z) (N.mul y x)) = 0 := by
      rw [hL1, smul_smul, sub_self]
    have e2 : ε j k • (N.mul (N.mul z x) (N.twist y) - N.mul (N.twist z) (N.mul x y)) -
        (ε j k * ε k i) • (N.mul (N.mul x z) (N.twist y) - N.mul (N.twist x) (N.mul z y)) = 0 := by
      rw [hL2, smul_smul, sub_self]
    have e3 : ε k i • (N.mul (N.mul x y) (N.twist z) - N.mul (N.twist x) (N.mul y z)) -
        (ε k i * ε i j) • (N.mul (N.mul y x) (N.twist z) - N.mul (N.twist y) (N.mul x z)) = 0 := by
      rw [hL3, smul_smul, sub_self]
    have hsum : (ε i j • (N.mul (N.mul y z) (N.twist x) - N.mul (N.twist y) (N.mul z x)) -
        (ε i j * ε j k) • (N.mul (N.mul z y) (N.twist x) - N.mul (N.twist z) (N.mul y x))) +
        (ε j k • (N.mul (N.mul z x) (N.twist y) - N.mul (N.twist z) (N.mul x y)) -
        (ε j k * ε k i) • (N.mul (N.mul x z) (N.twist y) - N.mul (N.twist x) (N.mul z y))) +
        (ε k i • (N.mul (N.mul x y) (N.twist z) - N.mul (N.twist x) (N.mul y z)) -
        (ε k i * ε i j) • (N.mul (N.mul y x) (N.twist z) - N.mul (N.twist y) (N.mul x z))) = 0 := by
      rw [e1, e2, e3, add_zero, add_zero]
    simp only [smul_sub] at hsum
    have hneg : -((ε i j • N.mul (N.mul y z) (N.twist x) - ε i j • N.mul (N.twist y) (N.mul z x) -
        ((ε i j * ε j k) • N.mul (N.mul z y) (N.twist x) -
          (ε i j * ε j k) • N.mul (N.twist z) (N.mul y x))) +
        (ε j k • N.mul (N.mul z x) (N.twist y) - ε j k • N.mul (N.twist z) (N.mul x y) -
        ((ε j k * ε k i) • N.mul (N.mul x z) (N.twist y) -
          (ε j k * ε k i) • N.mul (N.twist x) (N.mul z y))) +
        (ε k i • N.mul (N.mul x y) (N.twist z) - ε k i • N.mul (N.twist x) (N.mul y z) -
        ((ε k i * ε i j) • N.mul (N.mul y x) (N.twist z) -
          (ε k i * ε i j) • N.mul (N.twist y) (N.mul x z)))) = 0 := by
      rw [hsum, neg_zero]
    rw [← hneg]
    have m1 : ε k i * ε j k = ε j k * ε k i := mul_comm _ _
    have m2 : ε i j * ε k i = ε k i * ε i j := mul_comm _ _
    have m3 : ε j k * ε i j = ε i j * ε j k := mul_comm _ _
    rw [m1, m2, m3]
    abel

/-- The bracket of `N.toHomLie` is `colorBracket 𝒜 ε N.mul`. -/
@[simp]
theorem HomNovikov.toHomLie_bracket (N : HomNovikov R Γ A 𝒜 ε) :
    N.toHomLie.bracket = colorBracket 𝒜 ε N.mul := by rfl

/-- The twist of `N.toHomLie` is `N.twist`. -/
@[simp]
theorem HomNovikov.toHomLie_twist (N : HomNovikov R Γ A 𝒜 ε) :
    N.toHomLie.twist = N.twist := by rfl

/-- Evaluation of the bracket of `N.toHomLie` on homogeneous elements. -/
theorem HomNovikov.toHomLie_bracket_of_mem
    (N : HomNovikov R Γ A 𝒜 ε) {i j : Γ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    N.toHomLie.bracket x y = N.mul x y - ε i j • N.mul y x :=
  colorBracket_of_mem 𝒜 ε N.mul hx hy

end ConstructionsDecomp

end PaperLib.ColorHom
