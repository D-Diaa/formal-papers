module

public import PaperLib.Algebra.NonAssociative.ColorHomAlgebra.Poisson

/-!
# Hom-Novikov-Poisson Color Hom-Algebras

This module develops Hom-Novikov-Poisson color Hom-algebras over a commutative ring $R$, graded by
an abelian group $\Gamma$ with respect to a commutation factor
$\varepsilon : \Gamma \times \Gamma \to R^{\times}$:

1. **Core structure and projections**:
   - `PaperLib.ColorHom.HomNovikovPoisson`: an $\varepsilon$-commutative Hom-associative color
     algebra $(A, \cdot, \varepsilon, \alpha)$ and a Hom-Novikov color algebra
     $(A, \diamond, \varepsilon, \alpha)$ sharing the even twisting map $\alpha$ and satisfying the
     two Hom-Novikov-Poisson compatibility laws.
   - `PaperLib.ColorHom.HomNovikovPoisson.toCommHomAssociative`, `toHomNovikov`,
     `IsMultiplicative`, `isMultiplicative_def`, and `@[simp]` projection lemmas.
2. **Morphisms**:
   - `PaperLib.ColorHom.HomNovikovPoisson.Hom`: even $R$-linear homomorphisms intertwining both
     multiplications and the twisting map, equipped with `FunLike`, `LinearMapClass`, `Hom.id`,
     `Hom.comp`, and `@[simp]` evaluation and preservation lemmas.
3. **Admissibility and Hom-Poisson link**:
   - `PaperLib.ColorHom.HomNovikovPoisson.IsAdmissible`, `isAdmissible_def`, `toHomPoisson`, and
     `@[simp]` projection lemmas: admissible Hom-Novikov-Poisson color Hom-algebras induce
     Hom-Poisson color Hom-algebras via the color commutator.
4. **Differential and Yau-twist constructions**:
   - `PaperLib.ColorHom.HomNovikovPoisson.ofDerivation`: differential Hom-Novikov-Poisson color
     Hom-algebra $x \diamond y = x \cdot D(y)$ from an even derivation $D$ commuting with
     $\alpha$.
   - `PaperLib.ColorHom.HomNovikovPoisson.yauTwist`, `yauTwistOfId`: Yau twists along
     multiplicative even endomorphisms commuting with $\alpha$ (including the untwisted base case).

## Main declarations

- `PaperLib.ColorHom.HomNovikovPoisson`,
  `PaperLib.ColorHom.HomNovikovPoisson.toCommHomAssociative`,
  `PaperLib.ColorHom.HomNovikovPoisson.toHomNovikov`,
  `PaperLib.ColorHom.HomNovikovPoisson.IsMultiplicative`,
  `PaperLib.ColorHom.HomNovikovPoisson.isMultiplicative_def`.
- `PaperLib.ColorHom.HomNovikovPoisson.Hom`, `PaperLib.ColorHom.HomNovikovPoisson.Hom.id`,
  `PaperLib.ColorHom.HomNovikovPoisson.Hom.comp`.
- `PaperLib.ColorHom.HomNovikovPoisson.IsAdmissible`,
  `PaperLib.ColorHom.HomNovikovPoisson.isAdmissible_def`,
  `PaperLib.ColorHom.HomNovikovPoisson.toHomPoisson`.
- `PaperLib.ColorHom.HomNovikovPoisson.ofDerivation`,
  `PaperLib.ColorHom.HomNovikovPoisson.yauTwist`,
  `PaperLib.ColorHom.HomNovikovPoisson.yauTwistOfId`.
-/

public section

namespace PaperLib.ColorHom

/-! ### 1. Hom-Novikov-Poisson color Hom-algebras and projections -/

section CoreDefs

variable (R Γ A : Type*) [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) (ε : Γ → Γ → Rˣ)

/-- A Hom-Novikov-Poisson color Hom-algebra `(A, ·, ⋄, ε, α)` combines an `ε`-commutative
Hom-associative color algebra `(A, ·, ε, α)` and a Hom-Novikov color algebra `(A, ⋄, ε, α)`
sharing the same twisting map `α` and satisfying the two compatibility laws. -/
@[ext]
structure HomNovikovPoisson where
  /-- The `ε`-commutative Hom-associative multiplication `·`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The Hom-Novikov multiplication `⋄`. -/
  nov : A →ₗ[R] A →ₗ[R] A
  /-- The shared even linear twisting map `α`. -/
  twist : Module.End R A
  /-- Evenness of `mul`. -/
  mul_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 mul
  /-- Evenness of `nov`. -/
  nov_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 nov
  /-- Evenness of `twist`. -/
  twist_even : IsEvenLinearMap 𝒜 𝒜 twist
  /-- Hom-associativity of `mul`. -/
  hom_assoc : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (twist x) (mul y z) = mul (mul x y) (twist z)
  /-- `ε`-commutativity of `mul`. -/
  mul_comm : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → mul x y = ε i j • mul y x
  /-- Hom-left-symmetry of `nov`. -/
  nov_left_symm : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    nov (nov x y) (twist z) - nov (twist x) (nov y z) =
      ε i j • (nov (nov y x) (twist z) - nov (twist y) (nov x z))
  /-- Hom-right-commutativity of `nov`. -/
  nov_right_comm : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    nov (nov x y) (twist z) = ε j k • nov (nov x z) (twist y)
  /-- Compatibility 1: `(x · y) ⋄ α(z) = ε(y, z) (x ⋄ z) · α(y)`. -/
  compat1 : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    nov (mul x y) (twist z) = ε j k • mul (nov x z) (twist y)
  /-- Compatibility 2:
  `(x ⋄ y) · α(z) - α(x) ⋄ (y · z) = ε(x, y) ((y ⋄ x) · α(z) - α(y) ⋄ (x · z))`. -/
  compat2 : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (nov x y) (twist z) - nov (twist x) (mul y z) =
      ε i j • (mul (nov y x) (twist z) - nov (twist y) (mul x z))

end CoreDefs

section Projections

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- View a Hom-Novikov-Poisson color algebra as an `ε`-commutative Hom-associative
algebra. -/
def HomNovikovPoisson.toCommHomAssociative
    (P : HomNovikovPoisson R Γ A 𝒜 ε) : CommHomAssociative R Γ A 𝒜 ε where
  mul := P.mul
  twist := P.twist
  mul_even := P.mul_even
  twist_even := P.twist_even
  hom_assoc := P.hom_assoc
  mul_comm := P.mul_comm

/-- Multiplication in `P.toCommHomAssociative` coincides with `P.mul`. -/
@[simp]
theorem HomNovikovPoisson.toCommHomAssociative_mul
    (P : HomNovikovPoisson R Γ A 𝒜 ε) :
    P.toCommHomAssociative.mul = P.mul := by rfl

/-- Twisting map of `P.toCommHomAssociative` coincides with `P.twist`. -/
@[simp]
theorem HomNovikovPoisson.toCommHomAssociative_twist
    (P : HomNovikovPoisson R Γ A 𝒜 ε) :
    P.toCommHomAssociative.twist = P.twist := by rfl

/-- View a Hom-Novikov-Poisson color algebra as a Hom-Novikov color algebra. -/
def HomNovikovPoisson.toHomNovikov
    (P : HomNovikovPoisson R Γ A 𝒜 ε) : HomNovikov R Γ A 𝒜 ε where
  mul := P.nov
  twist := P.twist
  mul_even := P.nov_even
  twist_even := P.twist_even
  left_symm := P.nov_left_symm
  right_comm := P.nov_right_comm

/-- Multiplication in `P.toHomNovikov` coincides with `P.nov`. -/
@[simp]
theorem HomNovikovPoisson.toHomNovikov_mul
    (P : HomNovikovPoisson R Γ A 𝒜 ε) :
    P.toHomNovikov.mul = P.nov := by rfl

/-- Twisting map of `P.toHomNovikov` coincides with `P.twist`. -/
@[simp]
theorem HomNovikovPoisson.toHomNovikov_twist
    (P : HomNovikovPoisson R Γ A 𝒜 ε) :
    P.toHomNovikov.twist = P.twist := by rfl

/-- Multiplicativity of a Hom-Novikov-Poisson color Hom-algebra. -/
@[expose] def HomNovikovPoisson.IsMultiplicative (P : HomNovikovPoisson R Γ A 𝒜 ε) : Prop :=
  (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      P.twist (P.mul x y) = P.mul (P.twist x) (P.twist y)) ∧
    (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      P.twist (P.nov x y) = P.nov (P.twist x) (P.twist y))

/-- Definitional unfolding of `HomNovikovPoisson.IsMultiplicative`. -/
theorem HomNovikovPoisson.isMultiplicative_def (P : HomNovikovPoisson R Γ A 𝒜 ε) :
    P.IsMultiplicative =
      ((∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          P.twist (P.mul x y) = P.mul (P.twist x) (P.twist y)) ∧
        (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          P.twist (P.nov x y) = P.nov (P.twist x) (P.twist y))) := rfl

end Projections

/-! ### 2. Morphisms of Hom-Novikov-Poisson color Hom-algebras -/

namespace HomNovikovPoisson

section HomDef

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {ε : Γ → Γ → Rˣ}

/-- A morphism `PA → PB` of Hom-Novikov-Poisson color Hom-algebras is an even `R`-linear map
intertwining both multiplications `mul` and `nov` and the twisting map `twist`. -/
@[ext]
structure Hom (PA : HomNovikovPoisson R Γ A 𝒜 ε) (PB : HomNovikovPoisson R Γ B ℬ ε) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : A →ₗ[R] B
  /-- Evenness (degree `0`) of `toLinearMap`. -/
  even' : IsEvenLinearMap 𝒜 ℬ toLinearMap
  /-- Preservation of the `ε`-commutative Hom-associative multiplication `mul`. -/
  map_mul' : ∀ x y : A, toLinearMap (PA.mul x y) = PB.mul (toLinearMap x) (toLinearMap y)
  /-- Preservation of the Hom-Novikov multiplication `nov`. -/
  map_nov' : ∀ x y : A, toLinearMap (PA.nov x y) = PB.nov (toLinearMap x) (toLinearMap y)
  /-- Intertwining of the twisting maps `PA.twist` and `PB.twist`. -/
  map_twist' : ∀ x : A, toLinearMap (PA.twist x) = PB.twist (toLinearMap x)

end HomDef

namespace Hom

section Basic

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {ε : Γ → Γ → Rˣ}
variable {PA : HomNovikovPoisson R Γ A 𝒜 ε} {PB : HomNovikovPoisson R Γ B ℬ ε}

/-- Coercion of a `HomNovikovPoisson.Hom` to a function `A → B`. -/
instance instFunLike : FunLike (Hom PA PB) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- `R`-linearity class instance for `HomNovikovPoisson.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom PA PB) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Evaluating `f.toLinearMap` coincides with applying `f`. -/
@[simp]
theorem toLinearMap_apply (f : Hom PA PB) (x : A) : f.toLinearMap x = f x := by rfl

/-- A morphism preserves the `ε`-commutative Hom-associative multiplication `mul`. -/
@[simp]
theorem map_mul (f : Hom PA PB) (x y : A) : f (PA.mul x y) = PB.mul (f x) (f y) :=
  f.map_mul' x y

/-- A morphism preserves the Hom-Novikov multiplication `nov`. -/
@[simp]
theorem map_nov (f : Hom PA PB) (x y : A) : f (PA.nov x y) = PB.nov (f x) (f y) :=
  f.map_nov' x y

/-- A morphism intertwines the twisting maps. -/
@[simp]
theorem map_twist (f : Hom PA PB) (x : A) : f (PA.twist x) = PB.twist (f x) :=
  f.map_twist' x

/-- A morphism preserves homogeneous degree submodules. -/
@[simp]
theorem map_even (f : Hom PA PB) {i : Γ} {x : A} (hx : x ∈ 𝒜 i) : f x ∈ ℬ i :=
  f.even' hx

end Basic

section Id

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- The identity morphism on a Hom-Novikov-Poisson color Hom-algebra. -/
def id (PA : HomNovikovPoisson R Γ A 𝒜 ε) : Hom PA PA where
  toLinearMap := LinearMap.id
  even' := isEvenLinearMap_id 𝒜
  map_mul' _ _ := rfl
  map_nov' _ _ := rfl
  map_twist' _ := rfl

/-- Coercing `Hom.id PA` to a function yields `_root_.id`. -/
@[simp]
theorem coe_id (PA : HomNovikovPoisson R Γ A 𝒜 ε) : ⇑(id PA) = _root_.id := by rfl

/-- Evaluating `Hom.id PA` at `x` returns `x`. -/
@[simp]
theorem id_apply (PA : HomNovikovPoisson R Γ A 𝒜 ε) (x : A) : id PA x = x := by rfl

/-- The underlying linear map of `Hom.id PA` is `LinearMap.id`. -/
@[simp]
theorem toLinearMap_id (PA : HomNovikovPoisson R Γ A 𝒜 ε) :
    (id PA).toLinearMap = LinearMap.id := by rfl

end Id

section Comp

variable {R Γ A B C : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup C] [Module R C]
variable {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {𝒞 : Γ → Submodule R C}
variable {ε : Γ → Γ → Rˣ}
variable {PA : HomNovikovPoisson R Γ A 𝒜 ε} {PB : HomNovikovPoisson R Γ B ℬ ε}
variable {PC : HomNovikovPoisson R Γ C 𝒞 ε}

/-- Composition of Hom-Novikov-Poisson color Hom-algebra morphisms. -/
def comp (g : Hom PB PC) (f : Hom PA PB) : Hom PA PC where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  even' := g.even'.comp f.even'
  map_mul' x y := by simp only [LinearMap.comp_apply, f.map_mul', g.map_mul']
  map_nov' x y := by simp only [LinearMap.comp_apply, f.map_nov', g.map_nov']
  map_twist' x := by simp only [LinearMap.comp_apply, f.map_twist', g.map_twist']

/-- Coercing `g.comp f` to a function yields `g ∘ f`. -/
@[simp]
theorem coe_comp (g : Hom PB PC) (f : Hom PA PB) : ⇑(g.comp f) = g ∘ f := by rfl

/-- Evaluating `g.comp f` at `x` yields `g (f x)`. -/
@[simp]
theorem comp_apply (g : Hom PB PC) (f : Hom PA PB) (x : A) : g.comp f x = g (f x) := by rfl

/-- The underlying linear map of `g.comp f` is `g.toLinearMap.comp f.toLinearMap`. -/
@[simp]
theorem toLinearMap_comp (g : Hom PB PC) (f : Hom PA PB) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

/-- Right identity law for composition of morphisms. -/
@[simp]
theorem comp_id (f : Hom PA PB) : f.comp (id PA) = f := by rfl

/-- Left identity law for composition of morphisms. -/
@[simp]
theorem id_comp (f : Hom PA PB) : (id PB).comp f = f := by rfl

/-- Associativity of morphism composition. -/
theorem comp_assoc {D : Type*} [AddCommGroup D] [Module R D] {𝒟 : Γ → Submodule R D}
    {PD : HomNovikovPoisson R Γ D 𝒟 ε}
    (h : Hom PC PD) (g : Hom PB PC) (f : Hom PA PB) :
    (h.comp g).comp f = h.comp (g.comp f) := by rfl

end Comp

end Hom

end HomNovikovPoisson

/-! ### 3. Admissibility and Hom-Poisson link -/

section Admissibility

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- A Hom-Novikov-Poisson color Hom-algebra `(A, ·, ⋄, ε, α)` is **admissible** if its color
commutator `[x, y] = x ⋄ y - ε(x, y) (y ⋄ x)` turns `(A, ·, [·, ·], ε, α)` into a Hom-Poisson
color Hom-algebra. -/
@[expose] def HomNovikovPoisson.IsAdmissible [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    (P : HomNovikovPoisson R Γ A 𝒜 ε) : Prop :=
  ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    colorBracket 𝒜 ε P.nov (P.twist x) (P.mul y z) =
      ε i j • P.mul (P.twist y) (colorBracket 𝒜 ε P.nov x z) +
        ε (i + j) k • P.mul (P.twist z) (colorBracket 𝒜 ε P.nov x y)

/-- Definitional unfolding of `HomNovikovPoisson.IsAdmissible`. -/
theorem HomNovikovPoisson.isAdmissible_def [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    (P : HomNovikovPoisson R Γ A 𝒜 ε) :
    P.IsAdmissible =
      (∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        colorBracket 𝒜 ε P.nov (P.twist x) (P.mul y z) =
          ε i j • P.mul (P.twist y) (colorBracket 𝒜 ε P.nov x z) +
            ε (i + j) k • P.mul (P.twist z) (colorBracket 𝒜 ε P.nov x y)) := rfl

/-- Package an admissible Hom-Novikov-Poisson color Hom-algebra as a `HomPoisson` color
Hom-algebra via its color commutator `[x, y] = x ⋄ y - ε(x, y) (y ⋄ x)`. -/
noncomputable def HomNovikovPoisson.toHomPoisson [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [IsSkewInvolutiveBicharacter ε] (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hadm : P.IsAdmissible) : HomPoisson R Γ A 𝒜 ε where
  mul := P.mul
  bracket := colorBracket 𝒜 ε P.nov
  twist := P.twist
  mul_even := P.mul_even
  bracket_even := isEvenBilinearMap_colorBracket 𝒜 ε P.nov_even
  twist_even := P.twist_even
  hom_assoc := P.hom_assoc
  mul_comm := P.mul_comm
  bracket_skew {_ _ _ _} hx hy := colorBracket_skew 𝒜 ε P.nov hx hy
  hom_jacobi {_ _ _ _ _ _} hx hy hz := by
    have h := P.toHomNovikov.toHomLie.hom_jacobi hx hy hz
    simpa only [HomNovikov.toHomLie_bracket, HomNovikov.toHomLie_twist,
      HomNovikovPoisson.toHomNovikov_mul, HomNovikovPoisson.toHomNovikov_twist] using h
  leibniz {_ _ _ _ _ _} hx hy hz := hadm hx hy hz

/-- Multiplication in `P.toHomPoisson hadm` coincides with `P.mul`. -/
@[simp]
theorem HomNovikovPoisson.toHomPoisson_mul [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [IsSkewInvolutiveBicharacter ε] (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hadm : P.IsAdmissible) : (P.toHomPoisson hadm).mul = P.mul := by rfl

/-- Bracket in `P.toHomPoisson hadm` coincides with `colorBracket 𝒜 ε P.nov`. -/
@[simp]
theorem HomNovikovPoisson.toHomPoisson_bracket [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [IsSkewInvolutiveBicharacter ε] (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hadm : P.IsAdmissible) :
    (P.toHomPoisson hadm).bracket = colorBracket 𝒜 ε P.nov := by rfl

/-- Twisting map of `P.toHomPoisson hadm` coincides with `P.twist`. -/
@[simp]
theorem HomNovikovPoisson.toHomPoisson_twist [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [IsSkewInvolutiveBicharacter ε] (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hadm : P.IsAdmissible) : (P.toHomPoisson hadm).twist = P.twist := by rfl

end Admissibility

/-! ### 4. Differential and Yau-twist constructions -/

section Constructions

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- Differential construction of a Hom-Novikov-Poisson color Hom-algebra:
if `(A, ·, ε, α)` is an `ε`-commutative Hom-associative color Hom-algebra and `D` is an even
derivation commuting with `α`, then `x ⋄ y = x · D(y)` makes `(A, ·, ⋄, ε, α)` a
Hom-Novikov-Poisson color Hom-algebra. -/
def HomNovikovPoisson.ofDerivation
    (C : CommHomAssociative R Γ A 𝒜 ε) (D : Module.End R A)
    (hD : IsEvenDerivation 𝒜 C.mul D) (hcomm : C.twist.comp D = D.comp C.twist) :
    HomNovikovPoisson R Γ A 𝒜 ε where
  mul := C.mul
  nov := (C.novikovOfDerivation D hD hcomm).mul
  twist := C.twist
  mul_even := C.mul_even
  nov_even := (C.novikovOfDerivation D hD hcomm).mul_even
  twist_even := C.twist_even
  hom_assoc := C.hom_assoc
  mul_comm := C.mul_comm
  nov_left_symm {_ _ _ _ _ _} hx hy hz := by
    have h := (C.novikovOfDerivation D hD hcomm).left_symm hx hy hz
    simpa only [CommHomAssociative.novikovOfDerivation_twist] using h
  nov_right_comm {_ _ _ _ _ _} hx hy hz := by
    have h := (C.novikovOfDerivation D hD hcomm).right_comm hx hy hz
    simpa only [CommHomAssociative.novikovOfDerivation_twist] using h
  compat1 {i j k x y z} hx hy hz := by
    have hDcomm : ∀ w, C.twist (D w) = D (C.twist w) := fun w ↦ LinearMap.congr_fun hcomm w
    have hDz : D z ∈ 𝒜 k := hD.1 hz
    simp only [CommHomAssociative.novikovOfDerivation_mul_apply]
    rw [← hDcomm z, ← C.hom_assoc hx hy hDz, C.mul_comm hy hDz,
      LinearMap.map_smul_of_tower, C.hom_assoc hx hDz hy]
  compat2 {i j k x y z} hx hy hz := by
    have hDx : D x ∈ 𝒜 i := hD.1 hx
    have hDy : D y ∈ 𝒜 j := hD.1 hy
    have hDz : D z ∈ 𝒜 k := hD.1 hz
    simp only [CommHomAssociative.novikovOfDerivation_mul_apply]
    rw [hD.2 hy hz, hD.2 hx hz, map_add, map_add, C.hom_assoc hx hDy hz,
      C.hom_assoc hy hDx hz, C.hom_assoc hx hy hDz, C.hom_assoc hy hx hDz,
      C.mul_comm hx hy, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    simp only [sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg]

/-- Evaluation of the associative product in `HomNovikovPoisson.ofDerivation`. -/
@[simp]
theorem HomNovikovPoisson.ofDerivation_mul_apply
    (C : CommHomAssociative R Γ A 𝒜 ε) (D : Module.End R A)
    (hD : IsEvenDerivation 𝒜 C.mul D) (hcomm : C.twist.comp D = D.comp C.twist) (x y : A) :
    (HomNovikovPoisson.ofDerivation C D hD hcomm).mul x y = C.mul x y := by rfl

/-- Evaluation of the Hom-Novikov product in `HomNovikovPoisson.ofDerivation`. -/
@[simp]
theorem HomNovikovPoisson.ofDerivation_nov_apply
    (C : CommHomAssociative R Γ A 𝒜 ε) (D : Module.End R A)
    (hD : IsEvenDerivation 𝒜 C.mul D) (hcomm : C.twist.comp D = D.comp C.twist) (x y : A) :
    (HomNovikovPoisson.ofDerivation C D hD hcomm).nov x y = C.mul x (D y) :=
  CommHomAssociative.novikovOfDerivation_mul_apply C D hD hcomm x y

/-- Twisting map of `HomNovikovPoisson.ofDerivation`. -/
@[simp]
theorem HomNovikovPoisson.ofDerivation_twist
    (C : CommHomAssociative R Γ A 𝒜 ε) (D : Module.End R A)
    (hD : IsEvenDerivation 𝒜 C.mul D) (hcomm : C.twist.comp D = D.comp C.twist) :
    (HomNovikovPoisson.ofDerivation C D hD hcomm).twist = C.twist := by rfl

/-- Yau twist of a Hom-Novikov-Poisson color Hom-algebra `(A, ·, ⋄, ε, α)` along a
multiplicative even endomorphism `β` commuting with `α`: `(A, β ∘ ·, β ∘ ⋄, ε, β ∘ α)`. -/
def HomNovikovPoisson.yauTwist (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.mul x y) = P.mul (β x) (β y))
    (hβ_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.nov x y) = P.nov (β x) (β y))
    (hβ_comm : β.comp P.twist = P.twist.comp β) :
    HomNovikovPoisson R Γ A 𝒜 ε where
  mul := LinearMap.llcomp R A A A β ∘ₗ P.mul
  nov := LinearMap.llcomp R A A A β ∘ₗ P.nov
  twist := β.comp P.twist
  mul_even := P.mul_even.compLeft hβ_even
  nov_even := P.nov_even.compLeft hβ_even
  twist_even := hβ_even.comp P.twist_even
  hom_assoc {i j k x y z} hx hy hz := by
    have hcomm : ∀ w, β (P.twist w) = P.twist (β w) := fun w ↦ LinearMap.congr_fun hβ_comm w
    have hβx : β x ∈ 𝒜 i := hβ_even hx
    have hβy : β y ∈ 𝒜 j := hβ_even hy
    have hβz : β z ∈ 𝒜 k := hβ_even hz
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [hβ_mul (hβ_even (P.twist_even hx)) (hβ_even (P.mul_even hy hz)),
      hβ_mul hy hz, hβ_mul hβy hβz, hcomm x, hcomm (β x),
      hβ_mul (hβ_even (P.mul_even hx hy)) (hβ_even (P.twist_even hz)),
      hβ_mul hx hy, hβ_mul hβx hβy, hcomm z, hcomm (β z)]
    exact P.hom_assoc (hβ_even hβx) (hβ_even hβy) (hβ_even hβz)
  mul_comm {i j x y} hx hy := by
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [P.mul_comm hx hy, LinearMap.map_smul_of_tower]
  nov_left_symm {_ _ _ _ _ _} hx hy hz := by
    have h := (P.toHomNovikov.yauTwist β hβ_even hβ_nov hβ_comm).left_symm hx hy hz
    have hm := HomNovikov.yauTwist_mul_apply P.toHomNovikov β hβ_even hβ_nov hβ_comm
    have ht := HomNovikov.yauTwist_twist P.toHomNovikov β hβ_even hβ_nov hβ_comm
    simpa only [hm, ht, HomNovikovPoisson.toHomNovikov_mul, HomNovikovPoisson.toHomNovikov_twist,
      LinearMap.comp_apply, LinearMap.llcomp_apply] using h
  nov_right_comm {_ _ _ _ _ _} hx hy hz := by
    have h := (P.toHomNovikov.yauTwist β hβ_even hβ_nov hβ_comm).right_comm hx hy hz
    have hm := HomNovikov.yauTwist_mul_apply P.toHomNovikov β hβ_even hβ_nov hβ_comm
    have ht := HomNovikov.yauTwist_twist P.toHomNovikov β hβ_even hβ_nov hβ_comm
    simpa only [hm, ht, HomNovikovPoisson.toHomNovikov_mul, HomNovikovPoisson.toHomNovikov_twist,
      LinearMap.comp_apply, LinearMap.llcomp_apply] using h
  compat1 {i j k x y z} hx hy hz := by
    have hcomm : ∀ w, β (P.twist w) = P.twist (β w) := fun w ↦ LinearMap.congr_fun hβ_comm w
    have hβx : β x ∈ 𝒜 i := hβ_even hx
    have hβy : β y ∈ 𝒜 j := hβ_even hy
    have hβz : β z ∈ 𝒜 k := hβ_even hz
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [hβ_nov (hβ_even (P.mul_even hx hy)) (hβ_even (P.twist_even hz)),
      hβ_mul hx hy, hβ_mul hβx hβy, hcomm z, hcomm (β z),
      hβ_mul (hβ_even (P.nov_even hx hz)) (hβ_even (P.twist_even hy)),
      hβ_nov hx hz, hβ_nov hβx hβz, hcomm y, hcomm (β y)]
    exact P.compat1 (hβ_even hβx) (hβ_even hβy) (hβ_even hβz)
  compat2 {i j k x y z} hx hy hz := by
    have hcomm : ∀ w, β (P.twist w) = P.twist (β w) := fun w ↦ LinearMap.congr_fun hβ_comm w
    have hβx : β x ∈ 𝒜 i := hβ_even hx
    have hβy : β y ∈ 𝒜 j := hβ_even hy
    have hβz : β z ∈ 𝒜 k := hβ_even hz
    have hT1 : ∀ ⦃a b c : Γ⦄ ⦃u v w : A⦄, u ∈ 𝒜 a → v ∈ 𝒜 b → w ∈ 𝒜 c →
        β (P.mul (β (P.nov u v)) (β (P.twist w))) =
          P.mul (P.nov (β (β u)) (β (β v))) (P.twist (β (β w))) := by
      intro a b c u v w hu hv hw
      rw [hβ_mul (hβ_even (P.nov_even hu hv)) (hβ_even (P.twist_even hw)),
        hβ_nov hu hv, hβ_nov (hβ_even hu) (hβ_even hv), hcomm w, hcomm (β w)]
    have hT2 : ∀ ⦃a b c : Γ⦄ ⦃u v w : A⦄, u ∈ 𝒜 a → v ∈ 𝒜 b → w ∈ 𝒜 c →
        β (P.nov (β (P.twist u)) (β (P.mul v w))) =
          P.nov (P.twist (β (β u))) (P.mul (β (β v)) (β (β w))) := by
      intro a b c u v w hu hv hw
      rw [hβ_nov (hβ_even (P.twist_even hu)) (hβ_even (P.mul_even hv hw)),
        hβ_mul hv hw, hβ_mul (hβ_even hv) (hβ_even hw), hcomm u, hcomm (β u)]
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
    rw [hT1 hx hy hz, hT2 hx hy hz, hT1 hy hx hz, hT2 hy hx hz]
    exact P.compat2 (hβ_even hβx) (hβ_even hβy) (hβ_even hβz)

/-- Evaluation of the associative product in `HomNovikovPoisson.yauTwist`. -/
@[simp]
theorem HomNovikovPoisson.yauTwist_mul_apply (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.mul x y) = P.mul (β x) (β y))
    (hβ_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.nov x y) = P.nov (β x) (β y))
    (hβ_comm : β.comp P.twist = P.twist.comp β) (x y : A) :
    (P.yauTwist β hβ_even hβ_mul hβ_nov hβ_comm).mul x y = β (P.mul x y) := by rfl

/-- Evaluation of the Hom-Novikov product in `HomNovikovPoisson.yauTwist`. -/
@[simp]
theorem HomNovikovPoisson.yauTwist_nov_apply (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.mul x y) = P.mul (β x) (β y))
    (hβ_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.nov x y) = P.nov (β x) (β y))
    (hβ_comm : β.comp P.twist = P.twist.comp β) (x y : A) :
    (P.yauTwist β hβ_even hβ_mul hβ_nov hβ_comm).nov x y = β (P.nov x y) := by rfl

/-- Twisting map of `HomNovikovPoisson.yauTwist`. -/
@[simp]
theorem HomNovikovPoisson.yauTwist_twist (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (β : Module.End R A) (hβ_even : IsEvenLinearMap 𝒜 𝒜 β)
    (hβ_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.mul x y) = P.mul (β x) (β y))
    (hβ_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → β (P.nov x y) = P.nov (β x) (β y))
    (hβ_comm : β.comp P.twist = P.twist.comp β) :
    (P.yauTwist β hβ_even hβ_mul hβ_nov hβ_comm).twist = β.comp P.twist := by rfl

/-- Yau twist of an untwisted Novikov-Poisson color algebra (`twist = id`) along an even
endomorphism `α` preserving both products. -/
def HomNovikovPoisson.yauTwistOfId (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hId : P.twist = LinearMap.id) (α : Module.End R A) (hα_even : IsEvenLinearMap 𝒜 𝒜 α)
    (hα_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.mul x y) = P.mul (α x) (α y))
    (hα_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.nov x y) = P.nov (α x) (α y)) :
    HomNovikovPoisson R Γ A 𝒜 ε :=
  P.yauTwist α hα_even hα_mul hα_nov (by rw [hId, LinearMap.comp_id, LinearMap.id_comp])

/-- Evaluation of the associative product in `HomNovikovPoisson.yauTwistOfId`. -/
@[simp]
theorem HomNovikovPoisson.yauTwistOfId_mul_apply (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hId : P.twist = LinearMap.id) (α : Module.End R A) (hα_even : IsEvenLinearMap 𝒜 𝒜 α)
    (hα_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.mul x y) = P.mul (α x) (α y))
    (hα_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.nov x y) = P.nov (α x) (α y))
    (x y : A) :
    (P.yauTwistOfId hId α hα_even hα_mul hα_nov).mul x y = α (P.mul x y) := by rfl

/-- Evaluation of the Hom-Novikov product in `HomNovikovPoisson.yauTwistOfId`. -/
@[simp]
theorem HomNovikovPoisson.yauTwistOfId_nov_apply (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hId : P.twist = LinearMap.id) (α : Module.End R A) (hα_even : IsEvenLinearMap 𝒜 𝒜 α)
    (hα_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.mul x y) = P.mul (α x) (α y))
    (hα_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.nov x y) = P.nov (α x) (α y))
    (x y : A) :
    (P.yauTwistOfId hId α hα_even hα_mul hα_nov).nov x y = α (P.nov x y) := by rfl

/-- Twisting map of `HomNovikovPoisson.yauTwistOfId`. -/
@[simp]
theorem HomNovikovPoisson.yauTwistOfId_twist (P : HomNovikovPoisson R Γ A 𝒜 ε)
    (hId : P.twist = LinearMap.id) (α : Module.End R A) (hα_even : IsEvenLinearMap 𝒜 𝒜 α)
    (hα_mul : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.mul x y) = P.mul (α x) (α y))
    (hα_nov : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → α (P.nov x y) = P.nov (α x) (α y)) :
    (P.yauTwistOfId hId α hα_even hα_mul hα_nov).twist = α := by
  rw [yauTwistOfId, yauTwist_twist, hId, LinearMap.comp_id]

end Constructions

end PaperLib.ColorHom
