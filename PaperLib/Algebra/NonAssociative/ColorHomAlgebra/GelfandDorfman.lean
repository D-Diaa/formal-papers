module

public import PaperLib.Algebra.NonAssociative.ColorHomAlgebra.Basic

/-!
# Hom-Gelfand-Dorfman Color Hom-Algebras

This module develops Hom-Gelfand-Dorfman color Hom-algebras and their morphisms over a commutative
ring $R$, graded by an abelian group $\Gamma$ with respect to a commutation factor
$\varepsilon : \Gamma \times \Gamma \to R^{\times}$:

1. **Core structure**:
   - `PaperLib.ColorHom.HomGelfandDorfman`: a Hom-Novikov color Hom-algebra `(A, ·, ε, α)`
     coupled with a Hom-Lie color Hom-algebra `(A, [·, ·], ε, α)` sharing the even twisting map
     `α` and satisfying the Hom-Gelfand-Dorfman compatibility identity on homogeneous elements:
     $\alpha(y) \cdot [x, z] = \varepsilon(y, x)[\alpha(x), y \cdot z]
     - \varepsilon(x + y, z)[\alpha(z), y \cdot x] + [y, x] \cdot \alpha(z)
     - \varepsilon(x, z)[y, z] \cdot \alpha(x)$.
2. **Projections and multiplicativity**:
   - `PaperLib.ColorHom.HomGelfandDorfman.toHomNovikov`, `toHomNovikov_mul`,
     `toHomNovikov_twist`.
   - `PaperLib.ColorHom.HomGelfandDorfman.toHomLie`, `toHomLie_bracket`, `toHomLie_twist`.
   - `PaperLib.ColorHom.HomGelfandDorfman.IsMultiplicative`,
     `PaperLib.ColorHom.HomGelfandDorfman.isMultiplicative_def`.
3. **Morphisms**:
   - `PaperLib.ColorHom.HomGelfandDorfman.Hom`: even `R`-linear maps preserving multiplication,
     bracket, and twist, equipped with `FunLike`, `LinearMapClass`, `Hom.id`, `Hom.comp`, and
     `@[simp]` evaluation and preservation API.

## Main declarations

- `PaperLib.ColorHom.HomGelfandDorfman`.
- `PaperLib.ColorHom.HomGelfandDorfman.toHomNovikov`,
  `PaperLib.ColorHom.HomGelfandDorfman.toHomNovikov_mul`,
  `PaperLib.ColorHom.HomGelfandDorfman.toHomNovikov_twist`.
- `PaperLib.ColorHom.HomGelfandDorfman.toHomLie`,
  `PaperLib.ColorHom.HomGelfandDorfman.toHomLie_bracket`,
  `PaperLib.ColorHom.HomGelfandDorfman.toHomLie_twist`.
- `PaperLib.ColorHom.HomGelfandDorfman.IsMultiplicative`,
  `PaperLib.ColorHom.HomGelfandDorfman.isMultiplicative_def`.
- `PaperLib.ColorHom.HomGelfandDorfman.Hom`, `PaperLib.ColorHom.HomGelfandDorfman.Hom.id`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.comp`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.coe_id`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.coe_comp`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.id_apply`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.comp_apply`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.toLinearMap_apply`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.toLinearMap_id`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.toLinearMap_comp`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.map_mul`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.map_bracket`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.map_twist`,
  `PaperLib.ColorHom.HomGelfandDorfman.Hom.map_even`.
-/

public section

namespace PaperLib.ColorHom

/-! ### 1. Hom-Gelfand-Dorfman color Hom-algebras -/

section CoreDefs

variable (R Γ A : Type*) [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) (ε : Γ → Γ → Rˣ)

/-- A Hom-Gelfand-Dorfman color Hom-algebra `(A, ·, [·, ·], ε, α)` combines a Hom-Novikov color
Hom-algebra `(A, ·, ε, α)` and a Hom-Lie color Hom-algebra `(A, [·, ·], ε, α)` sharing the
even linear twisting map `α` and satisfying the Hom-Gelfand-Dorfman compatibility identity on
homogeneous elements. -/
@[ext]
structure HomGelfandDorfman where
  /-- The Hom-Novikov multiplication `·`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The Hom-Lie bracket `[·, ·]`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- The shared even linear twisting map `α`. -/
  twist : Module.End R A
  /-- Evenness (degree `0`) of `mul`. -/
  mul_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 mul
  /-- Evenness (degree `0`) of `bracket`. -/
  bracket_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 bracket
  /-- Evenness (degree `0`) of `twist`. -/
  twist_even : IsEvenLinearMap 𝒜 𝒜 twist
  /-- Hom-left-symmetry of `mul`. -/
  nov_left_symm : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (mul x y) (twist z) - mul (twist x) (mul y z) =
      ε i j • (mul (mul y x) (twist z) - mul (twist y) (mul x z))
  /-- Hom-right-commutativity of `mul`. -/
  nov_right_comm : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (mul x y) (twist z) = ε j k • mul (mul x z) (twist y)
  /-- `ε`-skew-symmetry of `bracket`. -/
  bracket_skew : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    bracket x y = -(ε i j • bracket y x)
  /-- Cyclic `ε`-Hom-Jacobi identity for `bracket`. -/
  hom_jacobi : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    ε k i • bracket (twist x) (bracket y z) +
      ε i j • bracket (twist y) (bracket z x) +
      ε j k • bracket (twist z) (bracket x y) = 0
  /-- Hom-Gelfand-Dorfman compatibility identity:
  `α(y) · [x, z] = ε(j, i) [α(x), y · z] - ε(i + j, k) [α(z), y · x] + [y, x] · α(z) -
  ε(i, k) [y, z] · α(x)`. -/
  gd_compat : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (twist y) (bracket x z) =
      ε j i • bracket (twist x) (mul y z) - ε (i + j) k • bracket (twist z) (mul y x) +
        mul (bracket y x) (twist z) - ε i k • mul (bracket y z) (twist x)

end CoreDefs

/-! ### 2. Projections and multiplicativity predicates -/

section Projections

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- View a Hom-Gelfand-Dorfman color Hom-algebra as a Hom-Novikov color Hom-algebra. -/
def HomGelfandDorfman.toHomNovikov
    (G : HomGelfandDorfman R Γ A 𝒜 ε) : HomNovikov R Γ A 𝒜 ε where
  mul := G.mul
  twist := G.twist
  mul_even := G.mul_even
  twist_even := G.twist_even
  left_symm := G.nov_left_symm
  right_comm := G.nov_right_comm

/-- Multiplication in `G.toHomNovikov` coincides with `G.mul`. -/
@[simp]
theorem HomGelfandDorfman.toHomNovikov_mul (G : HomGelfandDorfman R Γ A 𝒜 ε) :
    G.toHomNovikov.mul = G.mul := by rfl

/-- Twisting map of `G.toHomNovikov` coincides with `G.twist`. -/
@[simp]
theorem HomGelfandDorfman.toHomNovikov_twist (G : HomGelfandDorfman R Γ A 𝒜 ε) :
    G.toHomNovikov.twist = G.twist := by rfl

/-- View a Hom-Gelfand-Dorfman color Hom-algebra as a Hom-Lie color Hom-algebra. -/
def HomGelfandDorfman.toHomLie
    (G : HomGelfandDorfman R Γ A 𝒜 ε) : HomLie R Γ A 𝒜 ε where
  bracket := G.bracket
  twist := G.twist
  bracket_even := G.bracket_even
  twist_even := G.twist_even
  bracket_skew := G.bracket_skew
  hom_jacobi := G.hom_jacobi

/-- Bracket in `G.toHomLie` coincides with `G.bracket`. -/
@[simp]
theorem HomGelfandDorfman.toHomLie_bracket (G : HomGelfandDorfman R Γ A 𝒜 ε) :
    G.toHomLie.bracket = G.bracket := by rfl

/-- Twisting map of `G.toHomLie` coincides with `G.twist`. -/
@[simp]
theorem HomGelfandDorfman.toHomLie_twist (G : HomGelfandDorfman R Γ A 𝒜 ε) :
    G.toHomLie.twist = G.twist := by rfl

/-- Multiplicativity of a Hom-Gelfand-Dorfman color Hom-algebra: the twisting map `α` is
multiplicative with respect to both `·` and `[·, ·]` on homogeneous elements. -/
@[expose] def HomGelfandDorfman.IsMultiplicative (G : HomGelfandDorfman R Γ A 𝒜 ε) : Prop :=
  (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      G.twist (G.mul x y) = G.mul (G.twist x) (G.twist y)) ∧
    (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      G.twist (G.bracket x y) = G.bracket (G.twist x) (G.twist y))

/-- Definitional unfolding of `HomGelfandDorfman.IsMultiplicative`. -/
theorem HomGelfandDorfman.isMultiplicative_def (G : HomGelfandDorfman R Γ A 𝒜 ε) :
    G.IsMultiplicative =
      ((∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          G.twist (G.mul x y) = G.mul (G.twist x) (G.twist y)) ∧
        (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          G.twist (G.bracket x y) = G.bracket (G.twist x) (G.twist y))) := rfl

end Projections

/-! ### 3. Morphisms of Hom-Gelfand-Dorfman color Hom-algebras -/

namespace HomGelfandDorfman

section Morphisms

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {ε : Γ → Γ → Rˣ}

/-- A morphism of Hom-Gelfand-Dorfman color Hom-algebras from `GA` to `GB` is an even
`R`-linear map preserving the multiplication, bracket, and twisting map. -/
@[ext]
structure Hom
    (GA : HomGelfandDorfman R Γ A 𝒜 ε) (GB : HomGelfandDorfman R Γ B ℬ ε) where
  /-- The underlying `R`-linear map `A →ₗ[R] B`. -/
  toLinearMap : A →ₗ[R] B
  /-- Evenness (degree `0`) of `toLinearMap`. -/
  even' : IsEvenLinearMap 𝒜 ℬ toLinearMap
  /-- Preservation of the Hom-Novikov multiplication. -/
  map_mul' : ∀ x y : A, toLinearMap (GA.mul x y) = GB.mul (toLinearMap x) (toLinearMap y)
  /-- Preservation of the Hom-Lie bracket. -/
  map_bracket' : ∀ x y : A,
    toLinearMap (GA.bracket x y) = GB.bracket (toLinearMap x) (toLinearMap y)
  /-- Compatibility with the twisting maps. -/
  map_twist' : ∀ x : A, toLinearMap (GA.twist x) = GB.twist (toLinearMap x)

namespace Hom

/-- Coercion of a `HomGelfandDorfman.Hom` to an underlying function `A → B`. -/
instance instFunLike {GA : HomGelfandDorfman R Γ A 𝒜 ε}
    {GB : HomGelfandDorfman R Γ B ℬ ε} : FunLike (Hom GA GB) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `R`-linearity class instance for `HomGelfandDorfman.Hom`. -/
instance instLinearMapClass {GA : HomGelfandDorfman R Γ A 𝒜 ε}
    {GB : HomGelfandDorfman R Γ B ℬ ε} : LinearMapClass (Hom GA GB) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Pointwise extensionality for `HomGelfandDorfman.Hom`. -/
theorem ext_apply {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    {f g : Hom GA GB} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Injectivity of `Hom.toLinearMap`. -/
theorem toLinearMap_injective {GA : HomGelfandDorfman R Γ A 𝒜 ε}
    {GB : HomGelfandDorfman R Γ B ℬ ε} :
    Function.Injective (toLinearMap : Hom GA GB → A →ₗ[R] B) :=
  fun _ _ h ↦ Hom.ext h

/-- The identity morphism on a Hom-Gelfand-Dorfman color Hom-algebra `GA`. -/
def id (GA : HomGelfandDorfman R Γ A 𝒜 ε) : Hom GA GA where
  toLinearMap := LinearMap.id
  even' := isEvenLinearMap_id 𝒜
  map_mul' _ _ := rfl
  map_bracket' _ _ := rfl
  map_twist' _ := rfl

/-- Composition of morphisms of Hom-Gelfand-Dorfman color Hom-algebras. -/
def comp {C : Type*} [AddCommGroup C] [Module R C] {𝒞 : Γ → Submodule R C}
    {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    {GC : HomGelfandDorfman R Γ C 𝒞 ε}
    (g : Hom GB GC) (f : Hom GA GB) : Hom GA GC where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  even' := g.even'.comp f.even'
  map_mul' x y := by simp only [LinearMap.comp_apply, f.map_mul', g.map_mul']
  map_bracket' x y := by simp only [LinearMap.comp_apply, f.map_bracket', g.map_bracket']
  map_twist' x := by simp only [LinearMap.comp_apply, f.map_twist', g.map_twist']

/-- Function coercion of `Hom.id GA` is `_root_.id`. -/
@[simp]
theorem coe_id (GA : HomGelfandDorfman R Γ A 𝒜 ε) : ⇑(Hom.id GA) = _root_.id := by rfl

/-- Function coercion of `g.comp f` is function composition `g ∘ f`. -/
@[simp]
theorem coe_comp {C : Type*} [AddCommGroup C] [Module R C] {𝒞 : Γ → Submodule R C}
    {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    {GC : HomGelfandDorfman R Γ C 𝒞 ε}
    (g : Hom GB GC) (f : Hom GA GB) : ⇑(g.comp f) = g ∘ f := by rfl

/-- Evaluating `Hom.id GA` at `x` returns `x`. -/
@[simp]
theorem id_apply (GA : HomGelfandDorfman R Γ A 𝒜 ε) (x : A) : Hom.id GA x = x := by rfl

/-- Evaluating `g.comp f` at `x` yields `g (f x)`. -/
@[simp]
theorem comp_apply {C : Type*} [AddCommGroup C] [Module R C] {𝒞 : Γ → Submodule R C}
    {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    {GC : HomGelfandDorfman R Γ C 𝒞 ε}
    (g : Hom GB GC) (f : Hom GA GB) (x : A) : g.comp f x = g (f x) := by rfl

/-- Applying `f.toLinearMap` agrees with applying `f`. -/
@[simp]
theorem toLinearMap_apply {GA : HomGelfandDorfman R Γ A 𝒜 ε}
    {GB : HomGelfandDorfman R Γ B ℬ ε} (f : Hom GA GB) (x : A) :
    f.toLinearMap x = f x := by rfl

/-- The underlying linear map of `Hom.id GA` is `LinearMap.id`. -/
@[simp]
theorem toLinearMap_id (GA : HomGelfandDorfman R Γ A 𝒜 ε) :
    (Hom.id GA).toLinearMap = LinearMap.id := by rfl

/-- The underlying linear map of `g.comp f` is `g.toLinearMap.comp f.toLinearMap`. -/
@[simp]
theorem toLinearMap_comp {C : Type*} [AddCommGroup C] [Module R C] {𝒞 : Γ → Submodule R C}
    {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    {GC : HomGelfandDorfman R Γ C 𝒞 ε}
    (g : Hom GB GC) (f : Hom GA GB) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

/-- A morphism preserves the Hom-Novikov multiplication. -/
@[simp]
theorem map_mul {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    (f : Hom GA GB) (x y : A) : f (GA.mul x y) = GB.mul (f x) (f y) := by
  exact f.map_mul' x y

/-- A morphism preserves the Hom-Lie bracket. -/
@[simp]
theorem map_bracket {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    (f : Hom GA GB) (x y : A) : f (GA.bracket x y) = GB.bracket (f x) (f y) := by
  exact f.map_bracket' x y

/-- A morphism commutes with the twisting map. -/
@[simp]
theorem map_twist {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    (f : Hom GA GB) (x : A) : f (GA.twist x) = GB.twist (f x) := by
  exact f.map_twist' x

/-- A morphism preserves homogeneous degree. -/
@[simp]
theorem map_even {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    (f : Hom GA GB) {i : Γ} {x : A} (hx : x ∈ 𝒜 i) : f x ∈ ℬ i := by
  exact f.even' hx

/-- Right identity law for composition of morphisms. -/
@[simp]
theorem comp_id {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    (f : Hom GA GB) : f.comp (Hom.id GA) = f := by rfl

/-- Left identity law for composition of morphisms. -/
@[simp]
theorem id_comp {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    (f : Hom GA GB) : (Hom.id GB).comp f = f := by rfl

/-- Associativity of composition of morphisms. -/
theorem comp_assoc {C D : Type*} [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    {𝒞 : Γ → Submodule R C} {𝒟 : Γ → Submodule R D}
    {GA : HomGelfandDorfman R Γ A 𝒜 ε} {GB : HomGelfandDorfman R Γ B ℬ ε}
    {GC : HomGelfandDorfman R Γ C 𝒞 ε} {GD : HomGelfandDorfman R Γ D 𝒟 ε}
    (h : Hom GC GD) (g : Hom GB GC) (f : Hom GA GB) :
    (h.comp g).comp f = h.comp (g.comp f) := by rfl

end Hom

end Morphisms

end HomGelfandDorfman

end PaperLib.ColorHom
