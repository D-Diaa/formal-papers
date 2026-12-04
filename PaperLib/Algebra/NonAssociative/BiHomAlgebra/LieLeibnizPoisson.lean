module

public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Dialgebra
import Mathlib.Tactic.Ring

/-!
# BiHom-Lie, BiHom-Leibniz, and BiHom-Poisson Dialgebras

BiHom-Lie algebras, Nijenhuis operators, right BiHom-Leibniz algebras, BiHom-Poisson dialgebras,
regular commutator functors, Yau twisting, and concrete witnesses over a commutative ring `R`.

## Main declarations

- `PaperLib.BiHomLieAlgebra`, `PaperLib.BiHomLieAlgebra.IsRegular`,
  `PaperLib.BiHomLieAlgebraHom`, `PaperLib.BiHomLieAlgebraEquiv`,
  `PaperLib.BiHomLieAlgebra.commutatorOfBiHomAlgebra`,
  `PaperLib.BiHomAlgebraHom.toBiHomLieAlgebraHom`,
  `PaperLib.BiHomLieAlgebra.NijenhuisOperator`,
  `PaperLib.BiHomLieAlgebra.NijenhuisOperator.deform`.
- `PaperLib.RightBiHomLeibnizAlgebra`, `PaperLib.RightBiHomLeibnizAlgebra.IsMultiplicative`,
  `PaperLib.RightBiHomLeibnizAlgebra.IsRegular`, `PaperLib.RightBiHomLeibnizHom`,
  `PaperLib.RightBiHomLeibnizEquiv`, `PaperLib.BiHomLieAlgebra.toRightBiHomLeibnizAlgebra`.
- `PaperLib.BiHomPoissonDialgebra`, `PaperLib.BiHomPoissonDialgebra.IsMultiplicative`,
  `PaperLib.BiHomPoissonDialgebra.IsRegular`, `PaperLib.BiHomPoissonDialgebraHom`,
  `PaperLib.BiHomPoissonDialgebraEquiv`, `PaperLib.BiHomDialgebra.toRightBiHomLeibnizAlgebra`,
  `PaperLib.BiHomDialgebra.toBiHomPoissonDialgebra`, `PaperLib.BiHomPoissonDialgebra.yauTwist`.
- `PaperLib.BiHomLieAlgebra.Examples`, `PaperLib.BiHomPoissonDialgebra.Examples`: nontrivial
  regular witnesses.
-/

public section

namespace PaperLib

universe u v w

/-! ### 1. BiHom-Lie Algebras, Regularity, Morphisms, and Equivalences -/

section BiHomLieAlgebra

/-- A *BiHom-Lie algebra* over a commutative ring `R` is a multiplicative BiHom-module
`(L, α, β)` with an `R`-bilinear bracket `bracket` satisfying BiHom-skew-symmetry and the
BiHom-Jacobi identity. -/
@[ext]
structure BiHomLieAlgebra (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
    extends BiHomModule R L where
  /-- The `R`-bilinear Lie bracket `L × L → L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- Multiplicativity of `leftTwist`: `α([x, y]) = [α(x), α(y)]`. -/
  map_bracket_left' : ∀ x y : L, leftTwist (bracket x y) = bracket (leftTwist x) (leftTwist y)
  /-- Multiplicativity of `rightTwist`: `β([x, y]) = [β(x), β(y)]`. -/
  map_bracket_right' : ∀ x y : L, rightTwist (bracket x y) = bracket (rightTwist x) (rightTwist y)
  /-- BiHom-skew-symmetry: `[β(x), α(y)] = -[β(y), α(x)]`. -/
  skew' : ∀ x y : L, bracket (rightTwist x) (leftTwist y) = -bracket (rightTwist y) (leftTwist x)
  /-- BiHom-Jacobi identity in cyclic form with `rightTwistPow 2`. -/
  jacobi' : ∀ x y z : L,
    bracket (BiHomModule.rightTwistPow { leftTwist, rightTwist, comm_twist' } 2 x)
        (bracket (rightTwist y) (leftTwist z)) +
      bracket (BiHomModule.rightTwistPow { leftTwist, rightTwist, comm_twist' } 2 y)
        (bracket (rightTwist z) (leftTwist x)) +
      bracket (BiHomModule.rightTwistPow { leftTwist, rightTwist, comm_twist' } 2 z)
        (bracket (rightTwist x) (leftTwist y)) = 0

namespace BiHomLieAlgebra
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
@[simp, grind =] theorem map_bracket_left (L : BiHomLieAlgebra R A) (x y : A) :
    L.leftTwist (L.bracket x y) = L.bracket (L.leftTwist x) (L.leftTwist y) :=
  L.map_bracket_left' x y
@[simp, grind =] theorem map_bracket_right (L : BiHomLieAlgebra R A) (x y : A) :
    L.rightTwist (L.bracket x y) = L.bracket (L.rightTwist x) (L.rightTwist y) :=
  L.map_bracket_right' x y
/-- BiHom-skew-symmetry: `[β(x), α(y)] = -[β(y), α(x)]`. -/
theorem skew (L : BiHomLieAlgebra R A) (x y : A) :
    L.bracket (L.rightTwist x) (L.leftTwist y) = -L.bracket (L.rightTwist y) (L.leftTwist x) :=
  L.skew' x y
/-- BiHom-Jacobi identity on a BiHom-Lie algebra. -/
theorem jacobi (L : BiHomLieAlgebra R A) (x y z : A) :
    L.bracket (L.rightTwistPow 2 x) (L.bracket (L.rightTwist y) (L.leftTwist z)) +
      L.bracket (L.rightTwistPow 2 y) (L.bracket (L.rightTwist z) (L.leftTwist x)) +
      L.bracket (L.rightTwistPow 2 z) (L.bracket (L.rightTwist x) (L.leftTwist y)) = 0 :=
  L.jacobi' x y z
/-- Inhabited instance on `BiHomLieAlgebra R A` given by identity twists and zero bracket. -/
instance instInhabited : Inhabited (BiHomLieAlgebra R A) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id, comm_twist' := fun _ ↦ rfl
     bracket := 0, map_bracket_left' := fun _ _ ↦ by simp, map_bracket_right' := fun _ _ ↦ by simp
     skew' := fun _ _ ↦ by simp, jacobi' := fun _ _ _ ↦ by simp }⟩
/-- A BiHom-Lie algebra `L` is *regular* if both twisting maps `α` and `β` are bijective. -/
class IsRegular (L : BiHomLieAlgebra R A) : Prop extends L.toBiHomModule.IsRegular
@[grind =] theorem isRegular_iff (L : BiHomLieAlgebra R A) :
    L.IsRegular ↔ L.toBiHomModule.IsRegular := ⟨fun h ↦ h.toIsRegular, fun h ↦ { h with }⟩
/-- The left inverse `α⁻¹` of a regular BiHom-Lie algebra preserves the bracket. -/
theorem IsRegular.leftInv_bracket {L : BiHomLieAlgebra R A} [h : L.IsRegular] (x y : A) :
    L.leftInv (L.bracket x y) = L.bracket (L.leftInv x) (L.leftInv y) :=
  h.bijective_leftTwist.injective (by simp [L.leftTwist_leftInv])
/-- The right inverse `β⁻¹` of a regular BiHom-Lie algebra preserves the bracket. -/
theorem IsRegular.rightInv_bracket {L : BiHomLieAlgebra R A} [h : L.IsRegular] (x y : A) :
    L.rightInv (L.bracket x y) = L.bracket (L.rightInv x) (L.rightInv y) :=
  h.bijective_rightTwist.injective (by simp [L.rightTwist_rightInv])
end BiHomLieAlgebra

/-- A morphism of BiHom-Lie algebras `f : L₁ → L₂` preserving the Lie bracket. -/
@[ext]
structure BiHomLieAlgebraHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (L₁ : BiHomLieAlgebra R A) (L₂ : BiHomLieAlgebra R B) extends
    BiHomModuleHom L₁.toBiHomModule L₂.toBiHomModule where
  /-- Preservation of the BiHom-Lie bracket: `f([x, y]) = [f(x), f(y)]`. -/
  map_bracket' :
    ∀ x y : A, toLinearMap (L₁.bracket x y) = L₂.bracket (toLinearMap x) (toLinearMap y)

namespace BiHomLieAlgebraHom
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B] {C : Type*} [AddCommGroup C] [Module R C]
  {L₁ : BiHomLieAlgebra R A} {L₂ : BiHomLieAlgebra R B} {L₃ : BiHomLieAlgebra R C}
/-- Coercion of a BiHom-Lie algebra morphism to a function `A → B`. -/
instance : FunLike (BiHomLieAlgebraHom L₁ L₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)
@[simp] theorem map_add (f : BiHomLieAlgebraHom L₁ L₂) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y
@[simp] theorem map_smul (f : BiHomLieAlgebraHom L₁ L₂) (r : R) (x : A) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x
@[simp, grind =] theorem map_leftTwist (f : BiHomLieAlgebraHom L₁ L₂) (x : A) :
    f (L₁.leftTwist x) = L₂.leftTwist (f x) := f.map_leftTwist' x
@[simp, grind =] theorem map_rightTwist (f : BiHomLieAlgebraHom L₁ L₂) (x : A) :
    f (L₁.rightTwist x) = L₂.rightTwist (f x) := f.map_rightTwist' x
@[simp, grind =] theorem map_bracket (f : BiHomLieAlgebraHom L₁ L₂) (x y : A) :
    f (L₁.bracket x y) = L₂.bracket (f x) (f y) := f.map_bracket' x y
/-- Identity morphism on a BiHom-Lie algebra. -/
@[expose] def id (L : BiHomLieAlgebra R A) : BiHomLieAlgebraHom L L :=
  ⟨BiHomModuleHom.id L.toBiHomModule, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (L : BiHomLieAlgebra R A) (x : A) : id L x = x := rfl
/-- Composition of BiHom-Lie algebra morphisms. -/
@[expose] def comp (g : BiHomLieAlgebraHom L₂ L₃) (f : BiHomLieAlgebraHom L₁ L₂) :
    BiHomLieAlgebraHom L₁ L₃ :=
  ⟨g.toBiHomModuleHom.comp f.toBiHomModuleHom, fun x y ↦ by
    change g (f (L₁.bracket x y)) = L₃.bracket (g (f x)) (g (f y)); simp⟩
@[simp, grind =] theorem comp_apply (g : BiHomLieAlgebraHom L₂ L₃)
    (f : BiHomLieAlgebraHom L₁ L₂) (x : A) : (g.comp f) x = g (f x) := rfl
end BiHomLieAlgebraHom

/-- An equivalence (isomorphism) of BiHom-Lie algebras. -/
@[ext]
structure BiHomLieAlgebraEquiv {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (L₁ : BiHomLieAlgebra R A) (L₂ : BiHomLieAlgebra R B) extends
    BiHomModuleEquiv L₁.toBiHomModule L₂.toBiHomModule where
  /-- Preservation of the BiHom-Lie bracket: `e([x, y]) = [e(x), e(y)]`. -/
  map_bracket' :
    ∀ x y : A, toLinearEquiv (L₁.bracket x y) = L₂.bracket (toLinearEquiv x) (toLinearEquiv y)

namespace BiHomLieAlgebraEquiv
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B] {C : Type*} [AddCommGroup C] [Module R C]
  {L₁ : BiHomLieAlgebra R A} {L₂ : BiHomLieAlgebra R B} {L₃ : BiHomLieAlgebra R C}
/-- Coercion of a BiHom-Lie algebra equivalence to a function `A → B`. -/
instance : FunLike (BiHomLieAlgebraEquiv L₁ L₂) A B where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)
/-- Reflexive equivalence on a BiHom-Lie algebra. -/
@[expose] def refl (L : BiHomLieAlgebra R A) : BiHomLieAlgebraEquiv L L :=
  ⟨⟨LinearEquiv.refl R A, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_apply (L : BiHomLieAlgebra R A) (x : A) : refl L x = x := rfl
/-- Inverse of a BiHom-Lie algebra equivalence. -/
@[expose] def symm (e : BiHomLieAlgebraEquiv L₁ L₂) : BiHomLieAlgebraEquiv L₂ L₁ :=
  ⟨e.toBiHomModuleEquiv.symm, fun x y ↦ e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (L₂.bracket x y)) =
      e.toLinearEquiv (L₁.bracket (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_bracket'])⟩
@[simp, grind =] theorem symm_apply_apply (e : BiHomLieAlgebraEquiv L₁ L₂) (x : A) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : BiHomLieAlgebraEquiv L₁ L₂) (y : B) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y
@[simp, grind =] theorem map_leftTwist (e : BiHomLieAlgebraEquiv L₁ L₂) (x : A) :
    e (L₁.leftTwist x) = L₂.leftTwist (e x) := e.map_leftTwist' x
@[simp, grind =] theorem map_rightTwist (e : BiHomLieAlgebraEquiv L₁ L₂) (x : A) :
    e (L₁.rightTwist x) = L₂.rightTwist (e x) := e.map_rightTwist' x
@[simp, grind =] theorem map_bracket (e : BiHomLieAlgebraEquiv L₁ L₂) (x y : A) :
    e (L₁.bracket x y) = L₂.bracket (e x) (e y) := e.map_bracket' x y
/-- Underlying BiHom-Lie algebra morphism of a BiHom-Lie algebra equivalence. -/
@[expose] def toBiHomLieAlgebraHom (e : BiHomLieAlgebraEquiv L₁ L₂) : BiHomLieAlgebraHom L₁ L₂ :=
  ⟨e.toBiHomModuleEquiv.toBiHomModuleHom, e.map_bracket'⟩
@[simp, grind =] theorem toBiHomLieAlgebraHom_apply (e : BiHomLieAlgebraEquiv L₁ L₂) (x : A) :
    e.toBiHomLieAlgebraHom x = e x := rfl
/-- Composition of BiHom-Lie algebra equivalences. -/
@[expose] def trans (e₁ : BiHomLieAlgebraEquiv L₁ L₂) (e₂ : BiHomLieAlgebraEquiv L₂ L₃) :
    BiHomLieAlgebraEquiv L₁ L₃ :=
  ⟨⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,
    fun x ↦ by change e₂ (e₁ (L₁.leftTwist x)) = L₃.leftTwist (e₂ (e₁ x)); simp,
    fun x ↦ by change e₂ (e₁ (L₁.rightTwist x)) = L₃.rightTwist (e₂ (e₁ x)); simp⟩,
   fun x y ↦ by change e₂ (e₁ (L₁.bracket x y)) = L₃.bracket (e₂ (e₁ x)) (e₂ (e₁ y)); simp⟩
@[simp, grind =] theorem trans_apply (e₁ : BiHomLieAlgebraEquiv L₁ L₂)
    (e₂ : BiHomLieAlgebraEquiv L₂ L₃) (x : A) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
/-- A bijective BiHom-Lie algebra morphism induces a BiHom-Lie algebra equivalence. -/
@[expose] noncomputable def ofBijective (f : BiHomLieAlgebraHom L₁ L₂) (hf : Function.Bijective f) :
    BiHomLieAlgebraEquiv L₁ L₂ :=
  ⟨⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_leftTwist', f.map_rightTwist'⟩, f.map_bracket'⟩
@[simp, grind =] theorem ofBijective_apply (f : BiHomLieAlgebraHom L₁ L₂)
    (hf : Function.Bijective f) (x : A) : ofBijective f hf x = f x := rfl
end BiHomLieAlgebraEquiv
end BiHomLieAlgebra

/-! ### 2. Twisted Commutator BiHom-Lie Algebras and Nijenhuis Operators -/

section Commutator
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]

/-- The twisted commutator bracket `[x, y] = x * y - (α⁻¹(β(y))) * (α(β⁻¹(x)))` on a regular
BiHom-associative algebra `H` as an `R`-bilinear map. -/
@[expose] noncomputable def BiHomAlgebra.commutatorBracket (H : BiHomAlgebra R A) [H.IsRegular] :
    A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ H.mul x y - H.mul (H.leftInv (H.rightTwist y)) (H.leftTwist (H.rightInv x))
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_sub]

@[simp, grind =] theorem BiHomAlgebra.commutatorBracket_apply (H : BiHomAlgebra R A)
    [H.IsRegular] (x y : A) : H.commutatorBracket x y =
    H.mul x y - H.mul (H.leftInv (H.rightTwist y)) (H.leftTwist (H.rightInv x)) := rfl

private theorem comm_skew_ex (H : BiHomAlgebra R A) [H.IsRegular] (y z : A) :
    H.commutatorBracket (H.rightTwist y) (H.leftTwist z) =
      H.mul (H.rightTwist y) (H.leftTwist z) - H.mul (H.rightTwist z) (H.leftTwist y) := by
  simp only [BiHomAlgebra.commutatorBracket_apply, ← H.comm_twist, H.leftInv_leftTwist,
    H.rightInv_rightTwist]

private noncomputable def assocTerm (H : BiHomAlgebra R A) [H.IsRegular] (x y z : A) : A :=
  H.mul (H.mul (H.leftInv (H.rightTwist (H.rightTwist x))) (H.rightTwist y))
    (H.leftTwist (H.rightTwist z))

private theorem comm_jac_term (H : BiHomAlgebra R A) [H.IsBiHomAssociative] [h : H.IsRegular]
    (x y z : A) :
    H.commutatorBracket (H.rightTwistPow 2 x)
        (H.commutatorBracket (H.rightTwist y) (H.leftTwist z)) =
      assocTerm H x y z - assocTerm H x z y - assocTerm H y z x + assocTerm H z y x := by
  rw [comm_skew_ex H y z]
  simp only [BiHomAlgebra.commutatorBracket_apply, BiHomModule.rightTwistPow_succ_apply,
    BiHomModule.rightTwistPow_zero, LinearMap.id_apply, map_sub, assocTerm]
  have hl (u v : A) : H.leftInv (H.mul u v) = H.mul (H.leftInv u) (H.leftInv v) :=
    h.bijective_leftTwist.injective (by simp)
  have h2 (u v : A) : H.leftInv (H.rightTwist (H.mul (H.rightTwist u) (H.leftTwist v))) =
      H.mul (H.leftInv (H.rightTwist (H.rightTwist u))) (H.rightTwist v) := by
    rw [BiHomAlgebra.IsMultiplicative.rightTwist_mul, hl, ← H.comm_twist, H.leftInv_leftTwist]
  have ha (u v : A) : H.mul (H.rightTwist (H.rightTwist x)) (H.mul (H.rightTwist u) (H.leftTwist v))
      = H.mul (H.mul (H.leftInv (H.rightTwist (H.rightTwist x))) (H.rightTwist u))
          (H.leftTwist (H.rightTwist v)) := by
    conv_lhs => rw [← H.leftTwist_leftInv (H.rightTwist (H.rightTwist x)),
      ← BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist, ← H.comm_twist]
  rw [H.rightInv_rightTwist, h2 y z, h2 z y, ha y z, ha z y]; abel

/-- The twisted commutator BiHom-Lie algebra `L(H)` attached to a regular BiHom-associative
algebra `H`, with bracket `[x, y] = x * y - (α⁻¹(β(y))) * (α(β⁻¹(x)))`. -/
@[expose] noncomputable def BiHomLieAlgebra.commutatorOfBiHomAlgebra (H : BiHomAlgebra R A)
    [H.IsBiHomAssociative] [H.IsRegular] : BiHomLieAlgebra R A where
  toBiHomModule := H.toBiHomModule; bracket := H.commutatorBracket
  map_bracket_left' x y := by
    simp only [BiHomAlgebra.commutatorBracket_apply, map_sub,
      BiHomAlgebra.IsMultiplicative.leftTwist_mul]
    rw [H.leftTwist_leftInv, ← H.comm_twist y, H.leftInv_leftTwist, H.comm_rightInv_leftTwist]
  map_bracket_right' x y := by
    simp only [BiHomAlgebra.commutatorBracket_apply, map_sub,
      BiHomAlgebra.IsMultiplicative.rightTwist_mul]
    rw [← H.comm_leftInv_rightTwist, ← H.comm_twist, H.rightTwist_rightInv, H.rightInv_rightTwist]
  skew' x y := by rw [comm_skew_ex, comm_skew_ex, neg_sub]
  jacobi' x y z := by rw [comm_jac_term, comm_jac_term, comm_jac_term]; abel

namespace BiHomLieAlgebra
@[simp, grind =] theorem commutatorOfBiHomAlgebra_leftTwist (H : BiHomAlgebra R A)
    [H.IsBiHomAssociative] [H.IsRegular] (x : A) :
    (commutatorOfBiHomAlgebra H).leftTwist x = H.leftTwist x := rfl
@[simp, grind =] theorem commutatorOfBiHomAlgebra_rightTwist (H : BiHomAlgebra R A)
    [H.IsBiHomAssociative] [H.IsRegular] (x : A) :
    (commutatorOfBiHomAlgebra H).rightTwist x = H.rightTwist x := rfl
@[simp, grind =] theorem commutatorOfBiHomAlgebra_bracket (H : BiHomAlgebra R A)
    [H.IsBiHomAssociative] [H.IsRegular] (x y : A) : (commutatorOfBiHomAlgebra H).bracket x y =
    H.mul x y - H.mul (H.leftInv (H.rightTwist y)) (H.leftTwist (H.rightInv x)) := rfl
/-- The commutator BiHom-Lie algebra of a regular BiHom-associative algebra is regular. -/
instance instIsRegularCommutatorOfBiHomAlgebra (H : BiHomAlgebra R A) [H.IsBiHomAssociative]
    [hr : H.IsRegular] : (commutatorOfBiHomAlgebra H).IsRegular := { hr.toIsRegular with }
end BiHomLieAlgebra

private theorem hom_map_comm_inv {V : BiHomModule R A} {W : BiHomModule R B}
    [V.IsRegular] [hw : W.IsRegular] (f : BiHomModuleHom V W) (x : A) :
    f (V.leftInv x) = W.leftInv (f x) ∧ f (V.rightInv x) = W.rightInv (f x) :=
  ⟨hw.bijective_leftTwist.injective (by rw [← f.map_leftTwist, V.leftTwist_leftInv,
      W.leftTwist_leftInv]),
   hw.bijective_rightTwist.injective (by rw [← f.map_rightTwist, V.rightTwist_rightInv,
      W.rightTwist_rightInv])⟩

/-- A morphism of regular BiHom-associative algebras induces a morphism between their commutator
BiHom-Lie algebras. -/
@[expose] def BiHomAlgebraHom.toBiHomLieAlgebraHom {H₁ : BiHomAlgebra R A} {H₂ : BiHomAlgebra R B}
    [H₁.IsBiHomAssociative] [H₁.IsRegular] [H₂.IsBiHomAssociative] [H₂.IsRegular]
    (f : BiHomAlgebraHom H₁ H₂) :
    BiHomLieAlgebraHom (BiHomLieAlgebra.commutatorOfBiHomAlgebra H₁)
      (BiHomLieAlgebra.commutatorOfBiHomAlgebra H₂) :=
  ⟨f.toBiHomModuleHom, fun x y ↦ by
    have hsub (u v : A) : f (u - v) = f u - f v := f.toLinearMap.map_sub u v
    have hl : f (H₁.leftInv (H₁.rightTwist y)) = H₂.leftInv (f (H₁.rightTwist y)) :=
      (hom_map_comm_inv f.toBiHomModuleHom (H₁.rightTwist y)).1
    have hr : f (H₁.rightInv x) = H₂.rightInv (f x) :=
      (hom_map_comm_inv f.toBiHomModuleHom x).2
    change f (H₁.commutatorBracket x y) = H₂.commutatorBracket (f x) (f y)
    simp only [BiHomAlgebra.commutatorBracket_apply, hsub, f.map_mul, hl, hr, f.map_rightTwist,
      f.map_leftTwist]⟩

@[simp, grind =] theorem BiHomAlgebraHom.toBiHomLieAlgebraHom_apply {H₁ : BiHomAlgebra R A}
    {H₂ : BiHomAlgebra R B} [H₁.IsBiHomAssociative] [H₁.IsRegular] [H₂.IsBiHomAssociative]
    [H₂.IsRegular] (f : BiHomAlgebraHom H₁ H₂) (x : A) : f.toBiHomLieAlgebraHom x = f x := rfl
end Commutator

namespace BiHomLieAlgebra
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- A *Nijenhuis operator* on a BiHom-Lie algebra `L` is an `R`-linear map `N : A →ₗ[R] A`
commuting with `leftTwist` and `rightTwist` and satisfying
`[N x, N y] = N([N x, y] + [x, N y] - N([x, y]))`. -/
@[ext]
structure NijenhuisOperator (L : BiHomLieAlgebra R A) where
  /-- The underlying `R`-linear map `A →ₗ[R] A`. -/
  toLinearMap : A →ₗ[R] A
  /-- Commutation with `leftTwist`: `N(α(x)) = α(N(x))`. -/
  comm_leftTwist' : ∀ x : A, toLinearMap (L.leftTwist x) = L.leftTwist (toLinearMap x)
  /-- Commutation with `rightTwist`: `N(β(x)) = β(N(x))`. -/
  comm_rightTwist' : ∀ x : A, toLinearMap (L.rightTwist x) = L.rightTwist (toLinearMap x)
  /-- Nijenhuis identity: `[N x, N y] = N([N x, y] + [x, N y] - N([x, y]))`. -/
  nijenhuis' : ∀ x y : A, L.bracket (toLinearMap x) (toLinearMap y) = toLinearMap
    (L.bracket (toLinearMap x) y + L.bracket x (toLinearMap y) - toLinearMap (L.bracket x y))

namespace NijenhuisOperator
variable {L : BiHomLieAlgebra R A}
/-- Coercion of a Nijenhuis operator to a function `A → A`. -/
instance : FunLike (NijenhuisOperator L) A A where
  coe N := N.toLinearMap
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr; exact LinearMap.ext (congrFun h)
@[simp] theorem map_add (N : NijenhuisOperator L) (x y : A) : N (x + y) = N x + N y :=
  N.toLinearMap.map_add x y
@[simp] theorem map_sub (N : NijenhuisOperator L) (x y : A) : N (x - y) = N x - N y :=
  N.toLinearMap.map_sub x y
@[simp] theorem map_zero (N : NijenhuisOperator L) : N 0 = 0 := N.toLinearMap.map_zero
@[simp] theorem map_neg (N : NijenhuisOperator L) (x : A) : N (-x) = -N x :=
  N.toLinearMap.map_neg x
@[simp] theorem map_smul (N : NijenhuisOperator L) (r : R) (x : A) : N (r • x) = r • N x :=
  N.toLinearMap.map_smul r x
@[simp, grind =] theorem comm_leftTwist (N : NijenhuisOperator L) (x : A) :
    N (L.leftTwist x) = L.leftTwist (N x) := N.comm_leftTwist' x
@[simp, grind =] theorem comm_rightTwist (N : NijenhuisOperator L) (x : A) :
    N (L.rightTwist x) = L.rightTwist (N x) := N.comm_rightTwist' x
/-- The Nijenhuis identity on `N`. -/
theorem nijenhuis (N : NijenhuisOperator L) (x y : A) :
    L.bracket (N x) (N y) = N (L.bracket (N x) y + L.bracket x (N y) - N (L.bracket x y)) :=
  N.nijenhuis' x y
/-- The deformed bracket `[x, y]_N = [N x, y] + [x, N y] - N([x, y])` associated to `N`. -/
@[expose] def deformBracket (N : NijenhuisOperator L) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ L.bracket (N x) y + L.bracket x (N y) - N (L.bracket x y)
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub]
@[simp, grind =] theorem deformBracket_apply (N : NijenhuisOperator L) (x y : A) :
    N.deformBracket x y = L.bracket (N x) y + L.bracket x (N y) - N (L.bracket x y) := rfl

private def brTerm (L : BiHomLieAlgebra R A) (x y z : A) : A :=
  L.bracket (L.rightTwistPow 2 x) (L.bracket (L.rightTwist y) (L.leftTwist z))

private theorem deform_jac_term (N : NijenhuisOperator L) (x y z : A) :
    N.deformBracket (L.rightTwistPow 2 x) (N.deformBracket (L.rightTwist y) (L.leftTwist z)) =
      brTerm L (N x) (N y) z + brTerm L (N x) y (N z) + brTerm L x (N y) (N z) -
        N (brTerm L (N x) y z + brTerm L x (N y) z + brTerm L x y (N z)) +
        N (N (brTerm L x y z)) := by
  have hN : N (N.deformBracket (L.rightTwist y) (L.leftTwist z)) =
      L.bracket (N (L.rightTwist y)) (N (L.leftTwist z)) := (N.nijenhuis _ _).symm
  have hN2 := N.nijenhuis (L.rightTwistPow 2 x) (L.bracket (L.rightTwist y) (L.leftTwist z))
  have hrtp : N (L.rightTwistPow 2 x) = L.rightTwistPow 2 (N x) := by
    simp only [BiHomModule.rightTwistPow_succ_apply, BiHomModule.rightTwistPow_zero,
      LinearMap.id_apply, comm_rightTwist]
  rw [deformBracket_apply, hN]; dsimp only [deformBracket_apply]
  simp only [_root_.map_add, _root_.map_sub, map_add, map_sub]
  rw [hN2, map_sub, map_add, hrtp, comm_rightTwist, comm_leftTwist]; simp only [brTerm]; abel

/-- The deformed BiHom-Lie algebra `L_N` associated to a Nijenhuis operator `N` on `L`. -/
@[expose] def deform (N : NijenhuisOperator L) : BiHomLieAlgebra R A where
  toBiHomModule := L.toBiHomModule; bracket := N.deformBracket
  map_bracket_left' x y := by
    simp only [deformBracket_apply, _root_.map_sub, _root_.map_add, L.map_bracket_left,
      ← N.comm_leftTwist]
  map_bracket_right' x y := by
    simp only [deformBracket_apply, _root_.map_sub, _root_.map_add, L.map_bracket_right,
      ← N.comm_rightTwist]
  skew' x y := by
    simp only [deformBracket_apply]
    rw [N.comm_rightTwist x, N.comm_leftTwist y, N.comm_rightTwist y, N.comm_leftTwist x,
      L.skew (N x) y, L.skew x (N y), L.skew x y, map_neg]; abel
  jacobi' x y z := by
    let J (u v w : A) : A := brTerm L u v w + brTerm L v w u + brTerm L w u v
    have hj (u v w : A) : J u v w = 0 := L.jacobi u v w
    change N.deformBracket (L.rightTwistPow 2 x)
        (N.deformBracket (L.rightTwist y) (L.leftTwist z)) +
      N.deformBracket (L.rightTwistPow 2 y) (N.deformBracket (L.rightTwist z) (L.leftTwist x)) +
      N.deformBracket (L.rightTwistPow 2 z) (N.deformBracket (L.rightTwist x) (L.leftTwist y)) = 0
    rw [deform_jac_term, deform_jac_term, deform_jac_term]
    suffices h : J (N x) (N y) z + J (N x) y (N z) + J x (N y) (N z) -
        N (J (N x) y z + J x (N y) z + J x y (N z)) + N (N (J x y z)) = 0 by
      rw [← h]; simp only [J, map_add]; abel
    rw [hj, hj, hj, hj, hj, hj, hj]; simp only [map_zero, add_zero, sub_self]

@[simp, grind =] theorem deform_leftTwist (N : NijenhuisOperator L) (x : A) :
    N.deform.leftTwist x = L.leftTwist x := rfl
@[simp, grind =] theorem deform_rightTwist (N : NijenhuisOperator L) (x : A) :
    N.deform.rightTwist x = L.rightTwist x := rfl
@[simp, grind =] theorem deform_bracket (N : NijenhuisOperator L) (x y : A) :
    N.deform.bracket x y = L.bracket (N x) y + L.bracket x (N y) - N (L.bracket x y) := rfl
/-- A Nijenhuis operator `N` on a regular BiHom-Lie algebra `L` gives a regular `N.deform`. -/
instance instIsRegularDeform (N : NijenhuisOperator L) [hr : L.IsRegular] :
    N.deform.IsRegular := { hr.toIsRegular with }
/-- A Nijenhuis operator `N : L → L` is a morphism of BiHom-Lie algebras `N.deform → L`. -/
@[expose] def toBiHomLieAlgebraHom (N : NijenhuisOperator L) : BiHomLieAlgebraHom N.deform L :=
  ⟨⟨N.toLinearMap, N.comm_leftTwist', N.comm_rightTwist'⟩, fun x y ↦ (N.nijenhuis x y).symm⟩
@[simp, grind =] theorem toBiHomLieAlgebraHom_apply (N : NijenhuisOperator L) (x : A) :
    N.toBiHomLieAlgebraHom x = N x := rfl
end NijenhuisOperator
end BiHomLieAlgebra

/-! ### 3. Right BiHom-Leibniz Algebras and Morphisms -/

section RightBiHomLeibnizAlgebra

/-- A *right BiHom-Leibniz algebra* over a commutative ring `R` is a BiHom-module `(L, α, β)`
with an `R`-bilinear bracket satisfying
`[[x, y], α(β(z))] = [[x, β(z)], α(y)] + [α(x), [y, α(z)]]`. -/
@[ext]
structure RightBiHomLeibnizAlgebra (R : Type u) (L : Type v)
    [CommRing R] [AddCommGroup L] [Module R L] extends BiHomModule R L where
  /-- The `R`-bilinear Leibniz bracket `L × L → L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- Right BiHom-Leibniz identity. -/
  right_leibniz' : ∀ x y z : L, bracket (bracket x y) (leftTwist (rightTwist z)) =
    bracket (bracket x (rightTwist z)) (leftTwist y) +
      bracket (leftTwist x) (bracket y (leftTwist z))

namespace RightBiHomLeibnizAlgebra
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
/-- Right BiHom-Leibniz identity:
`[[x, y], α(β(z))] = [[x, β(z)], α(y)] + [α(x), [y, α(z)]]`. -/
theorem right_leibniz (L : RightBiHomLeibnizAlgebra R A) (x y z : A) :
    L.bracket (L.bracket x y) (L.leftTwist (L.rightTwist z)) =
      L.bracket (L.bracket x (L.rightTwist z)) (L.leftTwist y) +
        L.bracket (L.leftTwist x) (L.bracket y (L.leftTwist z)) := L.right_leibniz' x y z
/-- Inhabited instance on `RightBiHomLeibnizAlgebra R A`. -/
instance instInhabited : Inhabited (RightBiHomLeibnizAlgebra R A) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id, comm_twist' := fun _ ↦ rfl
     bracket := 0, right_leibniz' := fun _ _ _ ↦ by simp }⟩
/-- A right BiHom-Leibniz algebra `L` is *multiplicative* if both twists preserve the bracket. -/
class IsMultiplicative (L : RightBiHomLeibnizAlgebra R A) : Prop where
  /-- Multiplicativity of `leftTwist`: `α([x, y]) = [α(x), α(y)]`. -/
  map_bracket_left : ∀ x y : A,
    L.leftTwist (L.bracket x y) = L.bracket (L.leftTwist x) (L.leftTwist y)
  /-- Multiplicativity of `rightTwist`: `β([x, y]) = [β(x), β(y)]`. -/
  map_bracket_right : ∀ x y : A,
    L.rightTwist (L.bracket x y) = L.bracket (L.rightTwist x) (L.rightTwist y)
@[grind =] theorem isMultiplicative_iff (L : RightBiHomLeibnizAlgebra R A) :
    L.IsMultiplicative ↔
      (∀ x y : A, L.leftTwist (L.bracket x y) = L.bracket (L.leftTwist x) (L.leftTwist y)) ∧
      (∀ x y : A, L.rightTwist (L.bracket x y) = L.bracket (L.rightTwist x) (L.rightTwist y)) :=
  ⟨fun h ↦ ⟨h.map_bracket_left, h.map_bracket_right⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩
@[simp, grind =] theorem IsMultiplicative.leftTwist_bracket
    {L : RightBiHomLeibnizAlgebra R A} [L.IsMultiplicative] (x y : A) :
    L.leftTwist (L.bracket x y) = L.bracket (L.leftTwist x) (L.leftTwist y) :=
  IsMultiplicative.map_bracket_left x y
@[simp, grind =] theorem IsMultiplicative.rightTwist_bracket
    {L : RightBiHomLeibnizAlgebra R A} [L.IsMultiplicative] (x y : A) :
    L.rightTwist (L.bracket x y) = L.bracket (L.rightTwist x) (L.rightTwist y) :=
  IsMultiplicative.map_bracket_right x y
/-- A right BiHom-Leibniz algebra `L` is *regular* if multiplicative with bijective twists. -/
class IsRegular (L : RightBiHomLeibnizAlgebra R A) : Prop extends
    L.IsMultiplicative, L.toBiHomModule.IsRegular
theorem isRegular_iff (L : RightBiHomLeibnizAlgebra R A) :
    L.IsRegular ↔ L.IsMultiplicative ∧ L.toBiHomModule.IsRegular :=
  ⟨fun h ↦ ⟨h.toIsMultiplicative, h.toIsRegular⟩, fun ⟨hm, hr⟩ ↦ { hm, hr with }⟩
/-- The left inverse `α⁻¹` of a regular right BiHom-Leibniz algebra preserves the bracket. -/
theorem IsRegular.leftInv_bracket {L : RightBiHomLeibnizAlgebra R A} [h : L.IsRegular]
    (x y : A) : L.leftInv (L.bracket x y) = L.bracket (L.leftInv x) (L.leftInv y) :=
  h.bijective_leftTwist.injective (by simp)
/-- The right inverse `β⁻¹` of a regular right BiHom-Leibniz algebra preserves the bracket. -/
theorem IsRegular.rightInv_bracket {L : RightBiHomLeibnizAlgebra R A} [h : L.IsRegular]
    (x y : A) : L.rightInv (L.bracket x y) = L.bracket (L.rightInv x) (L.rightInv y) :=
  h.bijective_rightTwist.injective (by simp)
end RightBiHomLeibnizAlgebra

/-- A morphism of right BiHom-Leibniz algebras `f : L₁ → L₂` preserving the Leibniz bracket. -/
@[ext]
structure RightBiHomLeibnizHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (L₁ : RightBiHomLeibnizAlgebra R A) (L₂ : RightBiHomLeibnizAlgebra R B) extends
    BiHomModuleHom L₁.toBiHomModule L₂.toBiHomModule where
  /-- Preservation of the Leibniz bracket: `f([x, y]) = [f(x), f(y)]`. -/
  map_bracket' :
    ∀ x y : A, toLinearMap (L₁.bracket x y) = L₂.bracket (toLinearMap x) (toLinearMap y)

namespace RightBiHomLeibnizHom
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B] {C : Type*} [AddCommGroup C] [Module R C]
  {L₁ : RightBiHomLeibnizAlgebra R A} {L₂ : RightBiHomLeibnizAlgebra R B}
  {L₃ : RightBiHomLeibnizAlgebra R C}
/-- Coercion of a right BiHom-Leibniz algebra morphism to a function `A → B`. -/
instance : FunLike (RightBiHomLeibnizHom L₁ L₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)
@[simp] theorem map_add (f : RightBiHomLeibnizHom L₁ L₂) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y
@[simp] theorem map_smul (f : RightBiHomLeibnizHom L₁ L₂) (r : R) (x : A) :
    f (r • x) = r • f x := f.toLinearMap.map_smul r x
@[simp, grind =] theorem map_leftTwist (f : RightBiHomLeibnizHom L₁ L₂) (x : A) :
    f (L₁.leftTwist x) = L₂.leftTwist (f x) := f.map_leftTwist' x
@[simp, grind =] theorem map_rightTwist (f : RightBiHomLeibnizHom L₁ L₂) (x : A) :
    f (L₁.rightTwist x) = L₂.rightTwist (f x) := f.map_rightTwist' x
@[simp, grind =] theorem map_bracket (f : RightBiHomLeibnizHom L₁ L₂) (x y : A) :
    f (L₁.bracket x y) = L₂.bracket (f x) (f y) := f.map_bracket' x y
/-- Identity morphism on a right BiHom-Leibniz algebra. -/
@[expose] def id (L : RightBiHomLeibnizAlgebra R A) : RightBiHomLeibnizHom L L :=
  ⟨BiHomModuleHom.id L.toBiHomModule, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (L : RightBiHomLeibnizAlgebra R A) (x : A) : id L x = x := rfl
/-- Composition of right BiHom-Leibniz algebra morphisms. -/
@[expose] def comp (g : RightBiHomLeibnizHom L₂ L₃) (f : RightBiHomLeibnizHom L₁ L₂) :
    RightBiHomLeibnizHom L₁ L₃ :=
  ⟨g.toBiHomModuleHom.comp f.toBiHomModuleHom, fun x y ↦ by
    change g (f (L₁.bracket x y)) = L₃.bracket (g (f x)) (g (f y)); simp⟩
@[simp, grind =] theorem comp_apply (g : RightBiHomLeibnizHom L₂ L₃)
    (f : RightBiHomLeibnizHom L₁ L₂) (x : A) : (g.comp f) x = g (f x) := rfl
end RightBiHomLeibnizHom

/-- An equivalence (isomorphism) of right BiHom-Leibniz algebras. -/
@[ext]
structure RightBiHomLeibnizEquiv {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (L₁ : RightBiHomLeibnizAlgebra R A) (L₂ : RightBiHomLeibnizAlgebra R B) extends
    BiHomModuleEquiv L₁.toBiHomModule L₂.toBiHomModule where
  /-- Preservation of the Leibniz bracket: `e([x, y]) = [e(x), e(y)]`. -/
  map_bracket' :
    ∀ x y : A, toLinearEquiv (L₁.bracket x y) = L₂.bracket (toLinearEquiv x) (toLinearEquiv y)

namespace RightBiHomLeibnizEquiv
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B] {C : Type*} [AddCommGroup C] [Module R C]
  {L₁ : RightBiHomLeibnizAlgebra R A} {L₂ : RightBiHomLeibnizAlgebra R B}
  {L₃ : RightBiHomLeibnizAlgebra R C}
/-- Coercion of a right BiHom-Leibniz algebra equivalence to a function `A → B`. -/
instance : FunLike (RightBiHomLeibnizEquiv L₁ L₂) A B where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)
/-- Reflexive equivalence on a right BiHom-Leibniz algebra. -/
@[expose] def refl (L : RightBiHomLeibnizAlgebra R A) : RightBiHomLeibnizEquiv L L :=
  ⟨⟨LinearEquiv.refl R A, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_apply (L : RightBiHomLeibnizAlgebra R A) (x : A) :
    refl L x = x := rfl
/-- Inverse of a right BiHom-Leibniz algebra equivalence. -/
@[expose] def symm (e : RightBiHomLeibnizEquiv L₁ L₂) : RightBiHomLeibnizEquiv L₂ L₁ :=
  ⟨e.toBiHomModuleEquiv.symm, fun x y ↦ e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (L₂.bracket x y)) =
      e.toLinearEquiv (L₁.bracket (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_bracket'])⟩
@[simp, grind =] theorem symm_apply_apply (e : RightBiHomLeibnizEquiv L₁ L₂) (x : A) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : RightBiHomLeibnizEquiv L₁ L₂) (y : B) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y
@[simp, grind =] theorem map_leftTwist (e : RightBiHomLeibnizEquiv L₁ L₂) (x : A) :
    e (L₁.leftTwist x) = L₂.leftTwist (e x) := e.map_leftTwist' x
@[simp, grind =] theorem map_rightTwist (e : RightBiHomLeibnizEquiv L₁ L₂) (x : A) :
    e (L₁.rightTwist x) = L₂.rightTwist (e x) := e.map_rightTwist' x
@[simp, grind =] theorem map_bracket (e : RightBiHomLeibnizEquiv L₁ L₂) (x y : A) :
    e (L₁.bracket x y) = L₂.bracket (e x) (e y) := e.map_bracket' x y
/-- Underlying morphism of a right BiHom-Leibniz algebra equivalence. -/
@[expose] def toRightBiHomLeibnizHom (e : RightBiHomLeibnizEquiv L₁ L₂) :
    RightBiHomLeibnizHom L₁ L₂ :=
  ⟨e.toBiHomModuleEquiv.toBiHomModuleHom, e.map_bracket'⟩
@[simp, grind =] theorem toRightBiHomLeibnizHom_apply (e : RightBiHomLeibnizEquiv L₁ L₂) (x : A) :
    e.toRightBiHomLeibnizHom x = e x := rfl
/-- Composition of right BiHom-Leibniz algebra equivalences. -/
@[expose] def trans (e₁ : RightBiHomLeibnizEquiv L₁ L₂) (e₂ : RightBiHomLeibnizEquiv L₂ L₃) :
    RightBiHomLeibnizEquiv L₁ L₃ :=
  ⟨⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,
    fun x ↦ by change e₂ (e₁ (L₁.leftTwist x)) = L₃.leftTwist (e₂ (e₁ x)); simp,
    fun x ↦ by change e₂ (e₁ (L₁.rightTwist x)) = L₃.rightTwist (e₂ (e₁ x)); simp⟩,
   fun x y ↦ by change e₂ (e₁ (L₁.bracket x y)) = L₃.bracket (e₂ (e₁ x)) (e₂ (e₁ y)); simp⟩
@[simp, grind =] theorem trans_apply (e₁ : RightBiHomLeibnizEquiv L₁ L₂)
    (e₂ : RightBiHomLeibnizEquiv L₂ L₃) (x : A) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
/-- A bijective right BiHom-Leibniz morphism induces an equivalence. -/
@[expose] noncomputable def ofBijective (f : RightBiHomLeibnizHom L₁ L₂)
    (hf : Function.Bijective f) : RightBiHomLeibnizEquiv L₁ L₂ :=
  ⟨⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_leftTwist', f.map_rightTwist'⟩, f.map_bracket'⟩
@[simp, grind =] theorem ofBijective_apply (f : RightBiHomLeibnizHom L₁ L₂)
    (hf : Function.Bijective f) (x : A) : ofBijective f hf x = f x := rfl
end RightBiHomLeibnizEquiv
end RightBiHomLeibnizAlgebra

namespace BiHomLieAlgebra
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
/-- Every regular BiHom-Lie algebra `L` is a right BiHom-Leibniz algebra with the same
bracket and twisting maps. -/
@[expose] def toRightBiHomLeibnizAlgebra (L : BiHomLieAlgebra R A) [L.IsRegular] :
    RightBiHomLeibnizAlgebra R A where
  toBiHomModule := L.toBiHomModule; bracket := L.bracket
  right_leibniz' x y z := by
    have hJ := L.jacobi (L.leftTwist (L.rightInv (L.rightInv x))) (L.rightInv y) z
    simp only [BiHomModule.rightTwistPow_succ_apply, BiHomModule.rightTwistPow_zero,
      LinearMap.id_apply] at hJ
    rw [← L.comm_twist, ← L.comm_twist, L.rightTwist_rightInv, L.rightTwist_rightInv,
      L.rightTwist_rightInv] at hJ
    have ht2 : L.bracket (L.rightTwist y)
        (L.bracket (L.rightTwist z) (L.leftTwist (L.leftTwist (L.rightInv (L.rightInv x))))) =
        L.bracket (L.bracket x (L.rightTwist z)) (L.leftTwist y) := by
      rw [L.skew z _, ← L.comm_twist, L.rightTwist_rightInv, ← L.map_bracket_left, map_neg,
        L.skew y _, neg_neg, L.map_bracket_right, L.rightTwist_rightInv]
    have ht3 : L.bracket (L.rightTwist (L.rightTwist z))
        (L.bracket (L.leftTwist (L.rightInv x)) (L.leftTwist (L.rightInv y))) =
        -L.bracket (L.bracket x y) (L.leftTwist (L.rightTwist z)) := by
      rw [← L.map_bracket_left, L.skew (L.rightTwist z) _, L.map_bracket_right,
        L.rightTwist_rightInv, L.rightTwist_rightInv, L.comm_twist]
    rw [ht2, ht3] at hJ; rw [eq_comm, ← sub_eq_zero, ← hJ]; abel
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_leftTwist (L : BiHomLieAlgebra R A)
    [L.IsRegular] (x : A) : L.toRightBiHomLeibnizAlgebra.leftTwist x = L.leftTwist x := rfl
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_rightTwist (L : BiHomLieAlgebra R A)
    [L.IsRegular] (x : A) : L.toRightBiHomLeibnizAlgebra.rightTwist x = L.rightTwist x := rfl
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_bracket (L : BiHomLieAlgebra R A)
    [L.IsRegular] (x y : A) : L.toRightBiHomLeibnizAlgebra.bracket x y = L.bracket x y := rfl
/-- `L.toRightBiHomLeibnizAlgebra` is multiplicative. -/
instance instIsMultiplicativeToRightBiHomLeibnizAlgebra (L : BiHomLieAlgebra R A)
    [L.IsRegular] : L.toRightBiHomLeibnizAlgebra.IsMultiplicative :=
  ⟨L.map_bracket_left, L.map_bracket_right⟩
/-- `L.toRightBiHomLeibnizAlgebra` is regular whenever `L` is regular. -/
instance instIsRegularToRightBiHomLeibnizAlgebra (L : BiHomLieAlgebra R A) [hr : L.IsRegular] :
    L.toRightBiHomLeibnizAlgebra.IsRegular :=
  { instIsMultiplicativeToRightBiHomLeibnizAlgebra L, hr.toIsRegular with }
end BiHomLieAlgebra

/-! ### 4. BiHom-Poisson Dialgebras, Morphisms, and Equivalences -/

section BiHomPoissonDialgebra

/-- A *BiHom-Poisson dialgebra* over a commutative ring `R` is a BiHom-associative dialgebra
`(P, ⊣, ⊢, α, β)` with a right BiHom-Leibniz bracket `bracket` satisfying the BiHom-Leibniz
compatibility identities; multiplicativity is recorded separately via `IsMultiplicative`. -/
@[ext]
structure BiHomPoissonDialgebra (R : Type u) (P : Type v)
    [CommRing R] [AddCommGroup P] [Module R P] extends BiHomDialgebra R P where
  /-- The `R`-bilinear Leibniz-Poisson bracket `P × P → P`. -/
  bracket : P →ₗ[R] P →ₗ[R] P
  /-- Right BiHom-Leibniz identity for `bracket`. -/
  right_leibniz' : ∀ x y z : P, bracket (bracket x y) (leftTwist (rightTwist z)) =
    bracket (bracket x (rightTwist z)) (leftTwist y) +
      bracket (leftTwist x) (bracket y (leftTwist z))
  /-- Right BiHom-Leibniz compatibility with `dashv`. -/
  leibniz_dashv' : ∀ x y z : P, bracket (dashv x y) (leftTwist (rightTwist z)) =
    dashv (bracket x (rightTwist z)) (leftTwist y) + dashv (leftTwist x) (bracket y (leftTwist z))
  /-- Right BiHom-Leibniz compatibility with `vdash`. -/
  leibniz_vdash' : ∀ x y z : P, bracket (vdash x y) (leftTwist (rightTwist z)) =
    vdash (bracket x (rightTwist z)) (leftTwist y) + vdash (leftTwist x) (bracket y (leftTwist z))
  /-- Equality of `[α(β(x)), y ⊣ z]` and `[α(β(x)), y ⊢ z]`. -/
  dashv_vdash_leibniz' : ∀ x y z : P,
    bracket (leftTwist (rightTwist x)) (dashv y z) = bracket (leftTwist (rightTwist x)) (vdash y z)
  /-- Left BiHom-Leibniz compatibility with `dashv` (and `vdash`). -/
  leibniz_dashv_right' : ∀ x y z : P,
    bracket (leftTwist (rightTwist x)) (dashv y z) =
      dashv (bracket (rightTwist x) y) (rightTwist z) +
        vdash (rightTwist y) (bracket (leftTwist x) z)

namespace BiHomPoissonDialgebra
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
/-- Right BiHom-Leibniz identity for `bracket` in a BiHom-Poisson dialgebra. -/
theorem right_leibniz (P : BiHomPoissonDialgebra R A) (x y z : A) :
    P.bracket (P.bracket x y) (P.leftTwist (P.rightTwist z)) =
      P.bracket (P.bracket x (P.rightTwist z)) (P.leftTwist y) +
        P.bracket (P.leftTwist x) (P.bracket y (P.leftTwist z)) := P.right_leibniz' x y z
/-- Right BiHom-Leibniz compatibility with `dashv` in a BiHom-Poisson dialgebra. -/
theorem leibniz_dashv (P : BiHomPoissonDialgebra R A) (x y z : A) :
    P.bracket (P.dashv x y) (P.leftTwist (P.rightTwist z)) =
      P.dashv (P.bracket x (P.rightTwist z)) (P.leftTwist y) +
        P.dashv (P.leftTwist x) (P.bracket y (P.leftTwist z)) := P.leibniz_dashv' x y z
/-- Right BiHom-Leibniz compatibility with `vdash` in a BiHom-Poisson dialgebra. -/
theorem leibniz_vdash (P : BiHomPoissonDialgebra R A) (x y z : A) :
    P.bracket (P.vdash x y) (P.leftTwist (P.rightTwist z)) =
      P.vdash (P.bracket x (P.rightTwist z)) (P.leftTwist y) +
        P.vdash (P.leftTwist x) (P.bracket y (P.leftTwist z)) := P.leibniz_vdash' x y z
/-- Equality of `[α(β(x)), y ⊣ z]` and `[α(β(x)), y ⊢ z]` in a BiHom-Poisson dialgebra. -/
theorem dashv_vdash_leibniz (P : BiHomPoissonDialgebra R A) (x y z : A) :
    P.bracket (P.leftTwist (P.rightTwist x)) (P.dashv y z) =
      P.bracket (P.leftTwist (P.rightTwist x)) (P.vdash y z) := P.dashv_vdash_leibniz' x y z
/-- Left BiHom-Leibniz compatibility with `dashv` in a BiHom-Poisson dialgebra. -/
theorem leibniz_dashv_right (P : BiHomPoissonDialgebra R A) (x y z : A) :
    P.bracket (P.leftTwist (P.rightTwist x)) (P.dashv y z) =
      P.dashv (P.bracket (P.rightTwist x) y) (P.rightTwist z) +
        P.vdash (P.rightTwist y) (P.bracket (P.leftTwist x) z) := P.leibniz_dashv_right' x y z
/-- Left BiHom-Leibniz compatibility with `vdash` in a BiHom-Poisson dialgebra. -/
theorem leibniz_vdash_right (P : BiHomPoissonDialgebra R A) (x y z : A) :
    P.bracket (P.leftTwist (P.rightTwist x)) (P.vdash y z) =
      P.dashv (P.bracket (P.rightTwist x) y) (P.rightTwist z) +
        P.vdash (P.rightTwist y) (P.bracket (P.leftTwist x) z) := by
  rw [← P.dashv_vdash_leibniz, P.leibniz_dashv_right]
/-- Inhabited instance on `BiHomPoissonDialgebra R A`. -/
instance instInhabited : Inhabited (BiHomPoissonDialgebra R A) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id, comm_twist' := fun _ ↦ rfl
     dashv := 0, vdash := 0, bracket := 0
     dashv_dashv' := fun _ _ _ ↦ by simp, dashv_vdash' := fun _ _ _ ↦ by simp
     vdash_dashv' := fun _ _ _ ↦ by simp, dashv_vdash_eq' := fun _ _ _ ↦ by simp
     vdash_vdash' := fun _ _ _ ↦ by simp, right_leibniz' := fun _ _ _ ↦ by simp
     leibniz_dashv' := fun _ _ _ ↦ by simp, leibniz_vdash' := fun _ _ _ ↦ by simp
     dashv_vdash_leibniz' := fun _ _ _ ↦ by simp, leibniz_dashv_right' := fun _ _ _ ↦ by simp }⟩
/-- Underlying right BiHom-Leibniz algebra `(P, [·, ·], α, β)` of a BiHom-Poisson dialgebra. -/
@[expose] def toRightBiHomLeibnizAlgebra (P : BiHomPoissonDialgebra R A) :
    RightBiHomLeibnizAlgebra R A :=
  ⟨P.toBiHomModule, P.bracket, P.right_leibniz'⟩
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_leftTwist (P : BiHomPoissonDialgebra R A)
    (x : A) : P.toRightBiHomLeibnizAlgebra.leftTwist x = P.leftTwist x := rfl
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_rightTwist (P : BiHomPoissonDialgebra R A)
    (x : A) : P.toRightBiHomLeibnizAlgebra.rightTwist x = P.rightTwist x := rfl
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_bracket (P : BiHomPoissonDialgebra R A)
    (x y : A) : P.toRightBiHomLeibnizAlgebra.bracket x y = P.bracket x y := rfl
/-- A BiHom-Poisson dialgebra `P` is *multiplicative* if both twists preserve `dashv`, `vdash`,
and `bracket`. -/
class IsMultiplicative (P : BiHomPoissonDialgebra R A) : Prop where
  /-- Multiplicativity of the underlying BiHom-associative dialgebra. -/
  toDialgebraMultiplicative : P.toBiHomDialgebra.IsMultiplicative
  /-- Multiplicativity of the underlying right BiHom-Leibniz algebra. -/
  toLeibnizMultiplicative : P.toRightBiHomLeibnizAlgebra.IsMultiplicative
@[grind =] theorem isMultiplicative_iff (P : BiHomPoissonDialgebra R A) :
    P.IsMultiplicative ↔
      P.toBiHomDialgebra.IsMultiplicative ∧ P.toRightBiHomLeibnizAlgebra.IsMultiplicative :=
  ⟨fun h ↦ ⟨h.toDialgebraMultiplicative, h.toLeibnizMultiplicative⟩, fun ⟨hd, hl⟩ ↦ ⟨hd, hl⟩⟩
/-- The underlying BiHom-associative dialgebra of a multiplicative BiHom-Poisson dialgebra is
multiplicative. -/
instance instIsMultiplicativeToBiHomDialgebra (P : BiHomPoissonDialgebra R A)
    [hm : P.IsMultiplicative] : P.toBiHomDialgebra.IsMultiplicative :=
  hm.toDialgebraMultiplicative
/-- The underlying right BiHom-Leibniz algebra of a multiplicative BiHom-Poisson dialgebra is
multiplicative. -/
instance instIsMultiplicativeToRightBiHomLeibnizAlgebra (P : BiHomPoissonDialgebra R A)
    [hm : P.IsMultiplicative] : P.toRightBiHomLeibnizAlgebra.IsMultiplicative :=
  hm.toLeibnizMultiplicative
/-- Multiplicativity of `leftTwist` on `dashv` in a multiplicative BiHom-Poisson dialgebra. -/
theorem IsMultiplicative.leftTwist_dashv {P : BiHomPoissonDialgebra R A}
    [hm : P.IsMultiplicative] (x y : A) :
    P.leftTwist (P.dashv x y) = P.dashv (P.leftTwist x) (P.leftTwist y) :=
  hm.toDialgebraMultiplicative.map_dashv_left x y
/-- Multiplicativity of `rightTwist` on `dashv` in a multiplicative BiHom-Poisson dialgebra. -/
theorem IsMultiplicative.rightTwist_dashv {P : BiHomPoissonDialgebra R A}
    [hm : P.IsMultiplicative] (x y : A) :
    P.rightTwist (P.dashv x y) = P.dashv (P.rightTwist x) (P.rightTwist y) :=
  hm.toDialgebraMultiplicative.map_dashv_right x y
/-- Multiplicativity of `leftTwist` on `vdash` in a multiplicative BiHom-Poisson dialgebra. -/
theorem IsMultiplicative.leftTwist_vdash {P : BiHomPoissonDialgebra R A}
    [hm : P.IsMultiplicative] (x y : A) :
    P.leftTwist (P.vdash x y) = P.vdash (P.leftTwist x) (P.leftTwist y) :=
  hm.toDialgebraMultiplicative.map_vdash_left x y
/-- Multiplicativity of `rightTwist` on `vdash` in a multiplicative BiHom-Poisson dialgebra. -/
theorem IsMultiplicative.rightTwist_vdash {P : BiHomPoissonDialgebra R A}
    [hm : P.IsMultiplicative] (x y : A) :
    P.rightTwist (P.vdash x y) = P.vdash (P.rightTwist x) (P.rightTwist y) :=
  hm.toDialgebraMultiplicative.map_vdash_right x y
@[simp, grind =] theorem IsMultiplicative.leftTwist_bracket {P : BiHomPoissonDialgebra R A}
    [hm : P.IsMultiplicative] (x y : A) :
    P.leftTwist (P.bracket x y) = P.bracket (P.leftTwist x) (P.leftTwist y) :=
  hm.toLeibnizMultiplicative.map_bracket_left x y
@[simp, grind =] theorem IsMultiplicative.rightTwist_bracket {P : BiHomPoissonDialgebra R A}
    [hm : P.IsMultiplicative] (x y : A) :
    P.rightTwist (P.bracket x y) = P.bracket (P.rightTwist x) (P.rightTwist y) :=
  hm.toLeibnizMultiplicative.map_bracket_right x y
/-- A BiHom-Poisson dialgebra `P` is *regular* if it is multiplicative and both twisting maps
are bijective. -/
class IsRegular (P : BiHomPoissonDialgebra R A) : Prop extends
    P.IsMultiplicative, P.toBiHomModule.IsRegular
@[grind =] theorem isRegular_iff (P : BiHomPoissonDialgebra R A) :
    P.IsRegular ↔ P.IsMultiplicative ∧ P.toBiHomModule.IsRegular :=
  ⟨fun h ↦ ⟨h.toIsMultiplicative, h.toIsRegular⟩, fun ⟨hm, hr⟩ ↦ { hm, hr with }⟩
/-- The underlying BiHom-dialgebra of a regular BiHom-Poisson dialgebra is regular. -/
instance instIsRegularToBiHomDialgebra (P : BiHomPoissonDialgebra R A) [hr : P.IsRegular] :
    P.toBiHomDialgebra.IsRegular :=
  { P.instIsMultiplicativeToBiHomDialgebra, hr.toIsRegular with }
/-- The underlying right BiHom-Leibniz algebra of a regular BiHom-Poisson dialgebra is
regular. -/
instance instIsRegularToRightBiHomLeibnizAlgebra (P : BiHomPoissonDialgebra R A)
    [hr : P.IsRegular] : P.toRightBiHomLeibnizAlgebra.IsRegular :=
  { P.instIsMultiplicativeToRightBiHomLeibnizAlgebra, hr.toIsRegular with }
end BiHomPoissonDialgebra

/-- A morphism of BiHom-Poisson dialgebras `f : P₁ → P₂` also preserving the bracket. -/
@[ext]
structure BiHomPoissonDialgebraHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (P₁ : BiHomPoissonDialgebra R A) (P₂ : BiHomPoissonDialgebra R B) extends
    BiHomDialgebraHom P₁.toBiHomDialgebra P₂.toBiHomDialgebra where
  /-- Preservation of the bracket: `f([x, y]) = [f(x), f(y)]`. -/
  map_bracket' :
    ∀ x y : A, toLinearMap (P₁.bracket x y) = P₂.bracket (toLinearMap x) (toLinearMap y)

namespace BiHomPoissonDialgebraHom
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B] {C : Type*} [AddCommGroup C] [Module R C]
  {P₁ : BiHomPoissonDialgebra R A} {P₂ : BiHomPoissonDialgebra R B}
  {P₃ : BiHomPoissonDialgebra R C}
/-- Coercion of a BiHom-Poisson dialgebra morphism to a function `A → B`. -/
instance : FunLike (BiHomPoissonDialgebraHom P₁ P₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomDialgebraHom.ext (LinearMap.ext fun x ↦ congrFun h x)
@[simp] theorem map_add (f : BiHomPoissonDialgebraHom P₁ P₂) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y
@[simp] theorem map_smul (f : BiHomPoissonDialgebraHom P₁ P₂) (r : R) (x : A) :
    f (r • x) = r • f x := f.toLinearMap.map_smul r x
@[simp, grind =] theorem map_leftTwist (f : BiHomPoissonDialgebraHom P₁ P₂) (x : A) :
    f (P₁.leftTwist x) = P₂.leftTwist (f x) := f.map_leftTwist' x
@[simp, grind =] theorem map_rightTwist (f : BiHomPoissonDialgebraHom P₁ P₂) (x : A) :
    f (P₁.rightTwist x) = P₂.rightTwist (f x) := f.map_rightTwist' x
@[simp, grind =] theorem map_dashv (f : BiHomPoissonDialgebraHom P₁ P₂) (x y : A) :
    f (P₁.dashv x y) = P₂.dashv (f x) (f y) := f.map_dashv' x y
@[simp, grind =] theorem map_vdash (f : BiHomPoissonDialgebraHom P₁ P₂) (x y : A) :
    f (P₁.vdash x y) = P₂.vdash (f x) (f y) := f.map_vdash' x y
@[simp, grind =] theorem map_bracket (f : BiHomPoissonDialgebraHom P₁ P₂) (x y : A) :
    f (P₁.bracket x y) = P₂.bracket (f x) (f y) := f.map_bracket' x y
/-- Identity morphism on a BiHom-Poisson dialgebra. -/
@[expose] def id (P : BiHomPoissonDialgebra R A) : BiHomPoissonDialgebraHom P P :=
  ⟨BiHomDialgebraHom.id P.toBiHomDialgebra, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (P : BiHomPoissonDialgebra R A) (x : A) : id P x = x := rfl
/-- Composition of BiHom-Poisson dialgebra morphisms. -/
@[expose] def comp (g : BiHomPoissonDialgebraHom P₂ P₃) (f : BiHomPoissonDialgebraHom P₁ P₂) :
    BiHomPoissonDialgebraHom P₁ P₃ :=
  ⟨g.toBiHomDialgebraHom.comp f.toBiHomDialgebraHom, fun x y ↦ by
    change g (f (P₁.bracket x y)) = P₃.bracket (g (f x)) (g (f y)); simp⟩
@[simp, grind =] theorem comp_apply (g : BiHomPoissonDialgebraHom P₂ P₃)
    (f : BiHomPoissonDialgebraHom P₁ P₂) (x : A) : (g.comp f) x = g (f x) := rfl
/-- Underlying right BiHom-Leibniz algebra morphism of a BiHom-Poisson dialgebra morphism. -/
@[expose] def toRightBiHomLeibnizHom (f : BiHomPoissonDialgebraHom P₁ P₂) :
    RightBiHomLeibnizHom P₁.toRightBiHomLeibnizAlgebra P₂.toRightBiHomLeibnizAlgebra :=
  ⟨f.toBiHomModuleHom, f.map_bracket'⟩
@[simp, grind =] theorem toRightBiHomLeibnizHom_apply (f : BiHomPoissonDialgebraHom P₁ P₂)
    (x : A) : f.toRightBiHomLeibnizHom x = f x := rfl
end BiHomPoissonDialgebraHom

/-- An equivalence (isomorphism) of BiHom-Poisson dialgebras. -/
@[ext]
structure BiHomPoissonDialgebraEquiv {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (P₁ : BiHomPoissonDialgebra R A) (P₂ : BiHomPoissonDialgebra R B) extends
    BiHomDialgebraEquiv P₁.toBiHomDialgebra P₂.toBiHomDialgebra where
  /-- Preservation of `bracket`: `e([x, y]) = [e(x), e(y)]`. -/
  map_bracket' :
    ∀ x y : A, toLinearEquiv (P₁.bracket x y) = P₂.bracket (toLinearEquiv x) (toLinearEquiv y)

namespace BiHomPoissonDialgebraEquiv
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B] {C : Type*} [AddCommGroup C] [Module R C]
  {P₁ : BiHomPoissonDialgebra R A} {P₂ : BiHomPoissonDialgebra R B}
  {P₃ : BiHomPoissonDialgebra R C}
/-- Coercion of a BiHom-Poisson dialgebra equivalence to a function `A → B`. -/
instance : FunLike (BiHomPoissonDialgebraEquiv P₁ P₂) A B where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomDialgebraEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)
/-- Reflexive equivalence on a BiHom-Poisson dialgebra. -/
@[expose] def refl (P : BiHomPoissonDialgebra R A) : BiHomPoissonDialgebraEquiv P P :=
  ⟨BiHomDialgebraEquiv.refl P.toBiHomDialgebra, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_apply (P : BiHomPoissonDialgebra R A) (x : A) : refl P x = x := rfl
/-- Inverse of a BiHom-Poisson dialgebra equivalence. -/
@[expose] def symm (e : BiHomPoissonDialgebraEquiv P₁ P₂) : BiHomPoissonDialgebraEquiv P₂ P₁ :=
  ⟨e.toBiHomDialgebraEquiv.symm, fun x y ↦ e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (P₂.bracket x y)) =
      e.toLinearEquiv (P₁.bracket (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_bracket'])⟩
@[simp, grind =] theorem symm_apply_apply (e : BiHomPoissonDialgebraEquiv P₁ P₂) (x : A) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : BiHomPoissonDialgebraEquiv P₁ P₂) (y : B) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y
@[simp, grind =] theorem map_leftTwist (e : BiHomPoissonDialgebraEquiv P₁ P₂) (x : A) :
    e (P₁.leftTwist x) = P₂.leftTwist (e x) := e.map_leftTwist' x
@[simp, grind =] theorem map_rightTwist (e : BiHomPoissonDialgebraEquiv P₁ P₂) (x : A) :
    e (P₁.rightTwist x) = P₂.rightTwist (e x) := e.map_rightTwist' x
@[simp, grind =] theorem map_dashv (e : BiHomPoissonDialgebraEquiv P₁ P₂) (x y : A) :
    e (P₁.dashv x y) = P₂.dashv (e x) (e y) := e.map_dashv' x y
@[simp, grind =] theorem map_vdash (e : BiHomPoissonDialgebraEquiv P₁ P₂) (x y : A) :
    e (P₁.vdash x y) = P₂.vdash (e x) (e y) := e.map_vdash' x y
@[simp, grind =] theorem map_bracket (e : BiHomPoissonDialgebraEquiv P₁ P₂) (x y : A) :
    e (P₁.bracket x y) = P₂.bracket (e x) (e y) := e.map_bracket' x y
/-- Underlying BiHom-Poisson dialgebra morphism of an equivalence. -/
@[expose] def toBiHomPoissonDialgebraHom (e : BiHomPoissonDialgebraEquiv P₁ P₂) :
    BiHomPoissonDialgebraHom P₁ P₂ :=
  ⟨e.toBiHomDialgebraEquiv.toBiHomDialgebraHom, e.map_bracket'⟩
@[simp, grind =] theorem toBiHomPoissonDialgebraHom_apply (e : BiHomPoissonDialgebraEquiv P₁ P₂)
    (x : A) : e.toBiHomPoissonDialgebraHom x = e x := rfl
/-- Composition of BiHom-Poisson dialgebra equivalences. -/
@[expose] def trans (e₁ : BiHomPoissonDialgebraEquiv P₁ P₂)
    (e₂ : BiHomPoissonDialgebraEquiv P₂ P₃) : BiHomPoissonDialgebraEquiv P₁ P₃ :=
  ⟨e₁.toBiHomDialgebraEquiv.trans e₂.toBiHomDialgebraEquiv, fun x y ↦ by
    change e₂ (e₁ (P₁.bracket x y)) = P₃.bracket (e₂ (e₁ x)) (e₂ (e₁ y)); simp⟩
@[simp, grind =] theorem trans_apply (e₁ : BiHomPoissonDialgebraEquiv P₁ P₂)
    (e₂ : BiHomPoissonDialgebraEquiv P₂ P₃) (x : A) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
/-- A bijective BiHom-Poisson dialgebra morphism induces an equivalence. -/
@[expose] noncomputable def ofBijective (f : BiHomPoissonDialgebraHom P₁ P₂)
    (hf : Function.Bijective f) : BiHomPoissonDialgebraEquiv P₁ P₂ :=
  ⟨BiHomDialgebraEquiv.ofBijective f.toBiHomDialgebraHom hf, f.map_bracket'⟩
@[simp, grind =] theorem ofBijective_apply (f : BiHomPoissonDialgebraHom P₁ P₂)
    (hf : Function.Bijective f) (x : A) : ofBijective f hf x = f x := rfl
end BiHomPoissonDialgebraEquiv
end BiHomPoissonDialgebra

/-! ### 5. Regular BiHom-Dialgebra Functors and BiHom-Poisson Yau Twisting -/

section DialgebraFunctors
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]

/-- The twisted commutator bracket `[x, y] = x ⊣ y - (α⁻¹(β(y))) ⊢ (α(β⁻¹(x)))` on a regular
BiHom-associative dialgebra `D` as an `R`-bilinear map. -/
@[expose] noncomputable def BiHomDialgebra.commutatorBracket (D : BiHomDialgebra R A)
    [D.IsRegular] : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦
        D.dashv x y - D.vdash (D.leftInv (D.rightTwist y)) (D.leftTwist (D.rightInv x))
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_sub]

@[simp, grind =] theorem BiHomDialgebra.commutatorBracket_apply (D : BiHomDialgebra R A)
    [D.IsRegular] (x y : A) : D.commutatorBracket x y =
    D.dashv x y - D.vdash (D.leftInv (D.rightTwist y)) (D.leftTwist (D.rightInv x)) := rfl

private theorem di_comm_map_left (D : BiHomDialgebra R A) [D.IsRegular] (x y : A) :
    D.leftTwist (D.commutatorBracket x y) =
      D.commutatorBracket (D.leftTwist x) (D.leftTwist y) := by
  simp only [BiHomDialgebra.commutatorBracket_apply, map_sub,
    BiHomDialgebra.IsMultiplicative.leftTwist_dashv,
    BiHomDialgebra.IsMultiplicative.leftTwist_vdash]
  rw [D.leftTwist_leftInv, ← D.comm_twist y, D.leftInv_leftTwist, D.comm_rightInv_leftTwist]

private theorem di_comm_map_right (D : BiHomDialgebra R A) [D.IsRegular] (x y : A) :
    D.rightTwist (D.commutatorBracket x y) =
      D.commutatorBracket (D.rightTwist x) (D.rightTwist y) := by
  simp only [BiHomDialgebra.commutatorBracket_apply, map_sub,
    BiHomDialgebra.IsMultiplicative.rightTwist_dashv,
    BiHomDialgebra.IsMultiplicative.rightTwist_vdash]
  rw [← D.comm_leftInv_rightTwist, ← D.comm_twist, D.rightTwist_rightInv, D.rightInv_rightTwist]

private theorem di_comm_leibniz_op (D : BiHomDialgebra R A) [D.IsRegular]
    (op : A →ₗ[R] A →ₗ[R] A)
    (hrinv : ∀ u v : A, D.rightInv (op u v) = op (D.rightInv u) (D.rightInv v))
    (hltw : ∀ u v : A, D.leftTwist (op u v) = op (D.leftTwist u) (D.leftTwist v))
    (h1 : ∀ u v w : A, D.dashv (op u v) (D.rightTwist w) = op (D.leftTwist u) (D.dashv v w))
    (h2 : ∀ u v w : A, op (D.vdash u v) (D.rightTwist w) = D.vdash (D.leftTwist u) (op v w))
    (h3 : ∀ u v w : A, op (D.dashv u v) (D.rightTwist w) = op (D.leftTwist u) (D.vdash v w))
    (x y z : A) :
    D.commutatorBracket (op x y) (D.leftTwist (D.rightTwist z)) =
      op (D.commutatorBracket x (D.rightTwist z)) (D.leftTwist y) +
        op (D.leftTwist x) (D.commutatorBracket y (D.leftTwist z)) := by
  simp only [BiHomDialgebra.commutatorBracket_apply, map_sub, LinearMap.sub_apply]
  have e1 : D.dashv (op x y) (D.leftTwist (D.rightTwist z)) =
      op (D.leftTwist x) (D.dashv y (D.leftTwist z)) := by rw [D.comm_twist, h1]
  have e2 : op (D.vdash (D.leftInv (D.rightTwist (D.rightTwist z)))
        (D.leftTwist (D.rightInv x))) (D.leftTwist y) =
      D.vdash (D.leftInv (D.rightTwist (D.leftTwist (D.rightTwist z))))
        (D.leftTwist (D.rightInv (op x y))) := by
    rw [← D.comm_twist, D.leftInv_leftTwist, hrinv, hltw, ← D.rightTwist_rightInv (D.leftTwist y),
      D.comm_rightInv_leftTwist, h2, D.leftTwist_leftInv]
  have e3 : op (D.dashv x (D.rightTwist z)) (D.leftTwist y) = op (D.leftTwist x)
      (D.vdash (D.leftInv (D.rightTwist (D.leftTwist z))) (D.leftTwist (D.rightInv y))) := by
    rw [← D.comm_twist, D.leftInv_leftTwist, ← D.rightTwist_rightInv (D.leftTwist y),
      D.comm_rightInv_leftTwist, h3]
  rw [e1, ← e2, e3]; abel

private theorem di_comm_leibniz_dashv (D : BiHomDialgebra R A) [D.IsRegular] (x y z : A) :
    D.commutatorBracket (D.dashv x y) (D.leftTwist (D.rightTwist z)) =
      D.dashv (D.commutatorBracket x (D.rightTwist z)) (D.leftTwist y) +
        D.dashv (D.leftTwist x) (D.commutatorBracket y (D.leftTwist z)) :=
  di_comm_leibniz_op D D.dashv (fun _ _ ↦ BiHomDialgebra.IsRegular.rightInv_dashv _ _)
    (fun _ _ ↦ BiHomDialgebra.IsMultiplicative.leftTwist_dashv _ _)
    (fun _ _ _ ↦ (D.dashv_dashv _ _ _).symm) D.vdash_dashv
    (fun _ _ _ ↦ (D.dashv_vdash _ _ _).symm) x y z

private theorem di_comm_leibniz_vdash (D : BiHomDialgebra R A) [D.IsRegular] (x y z : A) :
    D.commutatorBracket (D.vdash x y) (D.leftTwist (D.rightTwist z)) =
      D.vdash (D.commutatorBracket x (D.rightTwist z)) (D.leftTwist y) +
        D.vdash (D.leftTwist x) (D.commutatorBracket y (D.leftTwist z)) :=
  di_comm_leibniz_op D D.vdash (fun _ _ ↦ BiHomDialgebra.IsRegular.rightInv_vdash _ _)
    (fun _ _ ↦ BiHomDialgebra.IsMultiplicative.leftTwist_vdash _ _) D.vdash_dashv
    (fun _ _ _ ↦ (D.vdash_vdash _ _ _).symm) (fun _ _ _ ↦ (D.dashv_vdash_eq _ _ _).symm) x y z

private theorem di_comm_dashv_vdash_leibniz (D : BiHomDialgebra R A) [D.IsRegular] (x y z : A) :
    D.commutatorBracket (D.leftTwist (D.rightTwist x)) (D.dashv y z) =
      D.commutatorBracket (D.leftTwist (D.rightTwist x)) (D.vdash y z) := by
  simp only [BiHomDialgebra.commutatorBracket_apply,
    BiHomDialgebra.IsMultiplicative.rightTwist_dashv,
    BiHomDialgebra.IsMultiplicative.rightTwist_vdash, BiHomDialgebra.IsRegular.leftInv_dashv,
    BiHomDialgebra.IsRegular.leftInv_vdash]
  rw [D.dashv_dashv, D.dashv_vdash]; congr 1
  rw [D.comm_twist, D.rightInv_rightTwist, ← D.rightTwist_rightInv (D.leftTwist (D.leftTwist x)),
    ← D.dashv_vdash_eq, D.vdash_vdash]

private theorem di_comm_leibniz_dashv_right (D : BiHomDialgebra R A) [D.IsRegular] (x y z : A) :
    D.commutatorBracket (D.leftTwist (D.rightTwist x)) (D.dashv y z) =
      D.dashv (D.commutatorBracket (D.rightTwist x) y) (D.rightTwist z) +
        D.vdash (D.rightTwist y) (D.commutatorBracket (D.leftTwist x) z) := by
  simp only [BiHomDialgebra.commutatorBracket_apply, map_sub, LinearMap.sub_apply,
    BiHomDialgebra.IsMultiplicative.rightTwist_dashv, BiHomDialgebra.IsRegular.leftInv_dashv]
  have h2 : D.vdash (D.dashv (D.leftInv (D.rightTwist y)) (D.leftInv (D.rightTwist z)))
        (D.leftTwist (D.rightInv (D.leftTwist (D.rightTwist x)))) = D.vdash (D.rightTwist y)
      (D.vdash (D.leftInv (D.rightTwist z)) (D.leftTwist (D.rightInv (D.leftTwist x)))) := by
    rw [D.comm_twist, D.rightInv_rightTwist, ← D.rightTwist_rightInv (D.leftTwist (D.leftTwist x)),
      ← D.dashv_vdash_eq, D.leftTwist_leftInv, D.comm_rightInv_leftTwist]
  have h3 : D.dashv (D.vdash (D.leftInv (D.rightTwist y))
        (D.leftTwist (D.rightInv (D.rightTwist x)))) (D.rightTwist z) =
      D.vdash (D.rightTwist y) (D.dashv (D.leftTwist x) z) := by
    rw [D.rightInv_rightTwist, D.vdash_dashv, D.leftTwist_leftInv]
  rw [D.dashv_dashv, h2, h3]; abel

private theorem di_comm_right_leibniz (D : BiHomDialgebra R A) [hr : D.IsRegular] (x y z : A) :
    D.commutatorBracket (D.commutatorBracket x y) (D.leftTwist (D.rightTwist z)) =
      D.commutatorBracket (D.commutatorBracket x (D.rightTwist z)) (D.leftTwist y) +
        D.commutatorBracket (D.leftTwist x) (D.commutatorBracket y (D.leftTwist z)) := by
  let u := D.leftInv (D.rightTwist y); let v := D.leftTwist (D.rightInv x)
  have hlhs : D.commutatorBracket (D.commutatorBracket x y) (D.leftTwist (D.rightTwist z)) =
      D.dashv (D.commutatorBracket x (D.rightTwist z)) (D.leftTwist y) +
        D.dashv (D.leftTwist x) (D.commutatorBracket y (D.leftTwist z)) -
      (D.vdash (D.commutatorBracket u (D.rightTwist z)) (D.leftTwist v) +
        D.vdash (D.leftTwist u) (D.commutatorBracket v (D.leftTwist z))) := by
    change D.commutatorBracket (D.dashv x y - D.vdash u v) (D.leftTwist (D.rightTwist z)) = _
    rw [map_sub, LinearMap.sub_apply, di_comm_leibniz_dashv, di_comm_leibniz_vdash]
  have hcv : D.leftTwist (D.rightInv (D.commutatorBracket x (D.rightTwist z))) =
      D.commutatorBracket v (D.leftTwist z) := by
    rw [hr.bijective_rightTwist.injective (by
        rw [D.rightTwist_rightInv, di_comm_map_right, D.rightTwist_rightInv] :
      D.rightTwist (D.rightInv (D.commutatorBracket x (D.rightTwist z))) =
        D.rightTwist (D.commutatorBracket (D.rightInv x) z)), di_comm_map_left]
  have hcu : D.leftInv (D.rightTwist (D.commutatorBracket y (D.leftTwist z))) =
      D.commutatorBracket u (D.rightTwist z) := by
    rw [di_comm_map_right]; exact hr.bijective_leftTwist.injective
      (by rw [D.leftTwist_leftInv, di_comm_map_left, D.leftTwist_leftInv, ← D.comm_twist])
  rw [hlhs]; conv_rhs => arg 1; rw [BiHomDialgebra.commutatorBracket_apply]
  conv_rhs => arg 2; rw [BiHomDialgebra.commutatorBracket_apply]
  rw [hcu, hcv, D.leftTwist_leftInv, ← D.comm_twist y, D.leftInv_leftTwist,
    D.comm_rightInv_leftTwist]; abel

namespace BiHomDialgebra
/-- The regular right BiHom-Leibniz algebra `Lb(D)` associated to a regular BiHom-associative
dialgebra `D` with bracket `[x, y] = x ⊣ y - (α⁻¹(β(y))) ⊢ (α(β⁻¹(x)))`. -/
@[expose] noncomputable def toRightBiHomLeibnizAlgebra (D : BiHomDialgebra R A) [D.IsRegular] :
    RightBiHomLeibnizAlgebra R A :=
  ⟨D.toBiHomModule, D.commutatorBracket, fun x y z ↦ by exact di_comm_right_leibniz D x y z⟩
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_leftTwist (D : BiHomDialgebra R A)
    [D.IsRegular] (x : A) : D.toRightBiHomLeibnizAlgebra.leftTwist x = D.leftTwist x := rfl
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_rightTwist (D : BiHomDialgebra R A)
    [D.IsRegular] (x : A) : D.toRightBiHomLeibnizAlgebra.rightTwist x = D.rightTwist x := rfl
@[simp, grind =] theorem toRightBiHomLeibnizAlgebra_bracket (D : BiHomDialgebra R A)
    [D.IsRegular] (x y : A) :
    D.toRightBiHomLeibnizAlgebra.bracket x y = D.commutatorBracket x y := rfl
/-- `D.toRightBiHomLeibnizAlgebra` is multiplicative. -/
instance instIsMultiplicativeToRightBiHomLeibnizAlgebra (D : BiHomDialgebra R A)
    [D.IsRegular] : D.toRightBiHomLeibnizAlgebra.IsMultiplicative :=
  ⟨fun x y ↦ by exact di_comm_map_left D x y, fun x y ↦ by exact di_comm_map_right D x y⟩
/-- `D.toRightBiHomLeibnizAlgebra` is regular. -/
instance instIsRegularToRightBiHomLeibnizAlgebra (D : BiHomDialgebra R A) [hr : D.IsRegular] :
    D.toRightBiHomLeibnizAlgebra.IsRegular :=
  { D.instIsMultiplicativeToRightBiHomLeibnizAlgebra, hr.toIsRegular with }

/-- The BiHom-Poisson dialgebra `P(D)` attached to a regular BiHom-associative dialgebra `D`
via the bracket `[x, y] = x ⊣ y - (α⁻¹(β(y))) ⊢ (α(β⁻¹(x)))`. -/
@[expose] noncomputable def toBiHomPoissonDialgebra (D : BiHomDialgebra R A) [D.IsRegular] :
    BiHomPoissonDialgebra R A :=
  ⟨D, D.commutatorBracket,
    fun x y z ↦ by exact di_comm_right_leibniz D x y z,
    fun x y z ↦ by exact di_comm_leibniz_dashv D x y z,
    fun x y z ↦ by exact di_comm_leibniz_vdash D x y z,
    fun x y z ↦ by exact di_comm_dashv_vdash_leibniz D x y z,
    fun x y z ↦ by exact di_comm_leibniz_dashv_right D x y z⟩
@[simp, grind =] theorem toBiHomPoissonDialgebra_leftTwist (D : BiHomDialgebra R A)
    [D.IsRegular] (x : A) : D.toBiHomPoissonDialgebra.leftTwist x = D.leftTwist x := rfl
@[simp, grind =] theorem toBiHomPoissonDialgebra_rightTwist (D : BiHomDialgebra R A)
    [D.IsRegular] (x : A) : D.toBiHomPoissonDialgebra.rightTwist x = D.rightTwist x := rfl
@[simp, grind =] theorem toBiHomPoissonDialgebra_dashv (D : BiHomDialgebra R A)
    [D.IsRegular] (x y : A) : D.toBiHomPoissonDialgebra.dashv x y = D.dashv x y := rfl
@[simp, grind =] theorem toBiHomPoissonDialgebra_vdash (D : BiHomDialgebra R A)
    [D.IsRegular] (x y : A) : D.toBiHomPoissonDialgebra.vdash x y = D.vdash x y := rfl
@[simp, grind =] theorem toBiHomPoissonDialgebra_bracket (D : BiHomDialgebra R A)
    [D.IsRegular] (x y : A) :
    D.toBiHomPoissonDialgebra.bracket x y = D.commutatorBracket x y := rfl
/-- `D.toBiHomPoissonDialgebra` is multiplicative whenever `D` is regular. -/
instance instIsMultiplicativeToBiHomPoissonDialgebra (D : BiHomDialgebra R A) [hr : D.IsRegular] :
    D.toBiHomPoissonDialgebra.IsMultiplicative where
  toDialgebraMultiplicative := hr.toIsMultiplicative
  toLeibnizMultiplicative :=
    ⟨fun x y ↦ by exact di_comm_map_left D x y, fun x y ↦ by exact di_comm_map_right D x y⟩
/-- `D.toBiHomPoissonDialgebra` is regular whenever `D` is regular. -/
instance instIsRegularToBiHomPoissonDialgebra (D : BiHomDialgebra R A) [hr : D.IsRegular] :
    D.toBiHomPoissonDialgebra.IsRegular :=
  { D.instIsMultiplicativeToBiHomPoissonDialgebra, hr.toIsRegular with }
end BiHomDialgebra

private theorem di_hom_map_commutatorBracket {D₁ : BiHomDialgebra R A} {D₂ : BiHomDialgebra R B}
    [D₁.IsRegular] [D₂.IsRegular] (f : BiHomDialgebraHom D₁ D₂) (x y : A) :
    f (D₁.commutatorBracket x y) = D₂.commutatorBracket (f x) (f y) := by
  have hsub (u v : A) : f (u - v) = f u - f v := f.toLinearMap.map_sub u v
  have hl : f (D₁.leftInv (D₁.rightTwist y)) = D₂.leftInv (f (D₁.rightTwist y)) :=
    (hom_map_comm_inv f.toBiHomModuleHom (D₁.rightTwist y)).1
  have hr : f (D₁.rightInv x) = D₂.rightInv (f x) :=
    (hom_map_comm_inv f.toBiHomModuleHom x).2
  simp only [BiHomDialgebra.commutatorBracket_apply, hsub, f.map_dashv, f.map_vdash, hl, hr,
    f.map_rightTwist, f.map_leftTwist]

namespace BiHomDialgebraHom
/-- A morphism of regular BiHom-associative dialgebras induces a morphism `Lb(D₁) → Lb(D₂)`. -/
@[expose] def toRightBiHomLeibnizHom {D₁ : BiHomDialgebra R A} {D₂ : BiHomDialgebra R B}
    [D₁.IsRegular] [D₂.IsRegular] (f : BiHomDialgebraHom D₁ D₂) :
    RightBiHomLeibnizHom D₁.toRightBiHomLeibnizAlgebra D₂.toRightBiHomLeibnizAlgebra :=
  ⟨f.toBiHomModuleHom, fun x y ↦ by exact di_hom_map_commutatorBracket f x y⟩
@[simp, grind =] theorem toRightBiHomLeibnizHom_apply {D₁ : BiHomDialgebra R A}
    {D₂ : BiHomDialgebra R B} [D₁.IsRegular] [D₂.IsRegular] (f : BiHomDialgebraHom D₁ D₂)
    (x : A) : f.toRightBiHomLeibnizHom x = f x := rfl
/-- A morphism of regular BiHom-associative dialgebras induces a morphism `P(D₁) → P(D₂)`. -/
@[expose] def toBiHomPoissonDialgebraHom {D₁ : BiHomDialgebra R A} {D₂ : BiHomDialgebra R B}
    [D₁.IsRegular] [D₂.IsRegular] (f : BiHomDialgebraHom D₁ D₂) :
    BiHomPoissonDialgebraHom D₁.toBiHomPoissonDialgebra D₂.toBiHomPoissonDialgebra :=
  ⟨f, fun x y ↦ by exact di_hom_map_commutatorBracket f x y⟩
@[simp, grind =] theorem toBiHomPoissonDialgebraHom_apply {D₁ : BiHomDialgebra R A}
    {D₂ : BiHomDialgebra R B} [D₁.IsRegular] [D₂.IsRegular] (f : BiHomDialgebraHom D₁ D₂)
    (x : A) : f.toBiHomPoissonDialgebraHom x = f x := rfl
end BiHomDialgebraHom
end DialgebraFunctors

namespace BiHomPoissonDialgebra
section YauTwist
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable (P : BiHomPoissonDialgebra R A) (α' β' : BiHomPoissonDialgebraHom P P)

private theorem yau_leibniz_op (hcomm : ∀ x : A, α' (β' x) = β' (α' x))
    (op : A →ₗ[R] A →ₗ[R] A) (hα : ∀ u v : A, α' (op u v) = op (α' u) (α' v))
    (hop : ∀ u v w : A, P.bracket (op u v) (P.leftTwist (P.rightTwist w)) =
      op (P.bracket u (P.rightTwist w)) (P.leftTwist v) +
        op (P.leftTwist u) (P.bracket v (P.leftTwist w))) (x y z : A) :
    P.bracket (α' (op (α' x) (β' y))) (β' (P.leftTwist (α' (P.rightTwist (β' z))))) =
      op (α' (P.bracket (α' x) (β' (P.rightTwist (β' z))))) (β' (P.leftTwist (α' y))) +
        op (α' (P.leftTwist (α' x))) (β' (P.bracket (α' y) (β' (P.leftTwist (α' z))))) := by
  rw [hα, β'.map_leftTwist, ← hcomm, β'.map_rightTwist, α'.map_rightTwist,
    hop (α' (α' x)) (α' (β' y)) (α' (β' (β' z)))]
  congr 1
  · rw [α'.map_bracket, α'.map_rightTwist, β'.map_leftTwist, hcomm y]
  · rw [α'.map_leftTwist, β'.map_bracket, ← hcomm y, β'.map_leftTwist, β'.map_leftTwist,
      ← hcomm z, ← hcomm (β' z)]

/-- **Yau twisting** of a BiHom-Poisson dialgebra `P = (A, ⊣, ⊢, [·, ·], α, β)` along two
commuting BiHom-Poisson dialgebra endomorphisms `α', β'`. -/
@[expose] def yauTwist (hcomm : ∀ x : A, α' (β' x) = β' (α' x)) : BiHomPoissonDialgebra R A :=
  { toBiHomDialgebra :=
      P.toBiHomDialgebra.yauTwist α'.toBiHomDialgebraHom β'.toBiHomDialgebraHom hcomm
    bracket :=
      { toFun := fun x ↦ (P.bracket (α' x)).comp β'.toLinearMap
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
    right_leibniz' := fun x y z ↦ by
      exact yau_leibniz_op P α' β' hcomm P.bracket α'.map_bracket P.right_leibniz x y z
    leibniz_dashv' := fun x y z ↦ by
      exact yau_leibniz_op P α' β' hcomm P.dashv α'.map_dashv P.leibniz_dashv x y z
    leibniz_vdash' := fun x y z ↦ by
      exact yau_leibniz_op P α' β' hcomm P.vdash α'.map_vdash P.leibniz_vdash x y z
    dashv_vdash_leibniz' := fun x y z ↦ by
      change P.bracket (α' (P.leftTwist (α' (P.rightTwist (β' x)))))
          (β' (P.dashv (α' y) (β' z))) =
        P.bracket (α' (P.leftTwist (α' (P.rightTwist (β' x))))) (β' (P.vdash (α' y) (β' z)))
      rw [α'.map_leftTwist, α'.map_rightTwist, α'.map_rightTwist, β'.map_dashv, β'.map_vdash,
        P.dashv_vdash_leibniz]
    leibniz_dashv_right' := fun x y z ↦ by
      change P.bracket (α' (P.leftTwist (α' (P.rightTwist (β' x)))))
          (β' (P.dashv (α' y) (β' z))) =
        P.dashv (α' (P.bracket (α' (P.rightTwist (β' x))) (β' y))) (β' (P.rightTwist (β' z))) +
          P.vdash (α' (P.rightTwist (β' y))) (β' (P.bracket (α' (P.leftTwist (α' x))) (β' z)))
      rw [α'.map_leftTwist, α'.map_rightTwist, α'.map_rightTwist, β'.map_dashv, ← hcomm y,
        P.leibniz_dashv_right, α'.map_bracket, α'.map_rightTwist, β'.map_rightTwist, β'.map_bracket,
        α'.map_rightTwist, α'.map_leftTwist, β'.map_leftTwist, ← hcomm (α' x), ← hcomm x] }
variable (hcomm : ∀ x : A, α' (β' x) = β' (α' x))
@[simp, grind =] theorem yauTwist_leftTwist_apply (x : A) :
    (P.yauTwist α' β' hcomm).leftTwist x = P.leftTwist (α' x) := rfl
@[simp, grind =] theorem yauTwist_rightTwist_apply (x : A) :
    (P.yauTwist α' β' hcomm).rightTwist x = P.rightTwist (β' x) := rfl
@[simp, grind =] theorem yauTwist_dashv_apply (x y : A) :
    (P.yauTwist α' β' hcomm).dashv x y = P.dashv (α' x) (β' y) := rfl
@[simp, grind =] theorem yauTwist_vdash_apply (x y : A) :
    (P.yauTwist α' β' hcomm).vdash x y = P.vdash (α' x) (β' y) := rfl
@[simp, grind =] theorem yauTwist_bracket_apply (x y : A) :
    (P.yauTwist α' β' hcomm).bracket x y = P.bracket (α' x) (β' y) := rfl
/-- Yau twisting preserves multiplicativity of a BiHom-Poisson dialgebra. -/
instance isMultiplicative_yauTwist [P.IsMultiplicative] :
    (P.yauTwist α' β' hcomm).IsMultiplicative where
  toDialgebraMultiplicative :=
    BiHomDialgebra.isMultiplicative_yauTwist P.toBiHomDialgebra α'.toBiHomDialgebraHom
      β'.toBiHomDialgebraHom hcomm
  toLeibnizMultiplicative :=
    { map_bracket_left := fun x y ↦ by
        change P.leftTwist (α' (P.bracket (α' x) (β' y))) =
          P.bracket (α' (P.leftTwist (α' x))) (β' (P.leftTwist (α' y)))
        rw [α'.map_bracket, IsMultiplicative.leftTwist_bracket, α'.map_leftTwist, hcomm y,
          ← β'.map_leftTwist]
      map_bracket_right := fun x y ↦ by
        change P.rightTwist (β' (P.bracket (α' x) (β' y))) =
          P.bracket (α' (P.rightTwist (β' x))) (β' (P.rightTwist (β' y)))
        rw [β'.map_bracket, IsMultiplicative.rightTwist_bracket, β'.map_rightTwist, ← hcomm x,
          ← α'.map_rightTwist] }
/-- Yau twisting preserves regularity whenever `α'` and `β'` are bijective. -/
theorem yauTwist_isRegular [hr : P.IsRegular] (hα' : Function.Bijective α')
    (hβ' : Function.Bijective β') : (P.yauTwist α' β' hcomm).IsRegular where
  toIsMultiplicative := isMultiplicative_yauTwist P α' β' hcomm
  bijective_leftTwist := hr.bijective_leftTwist.comp hα'
  bijective_rightTwist := hr.bijective_rightTwist.comp hβ'
end YauTwist
end BiHomPoissonDialgebra

/-! ### 6. Concrete Nontrivial Witnesses -/

namespace BiHomLieAlgebra.Examples
/-- Twisted commutator BiHom-Lie algebra of `BiHomAlgebra.Examples.swapIdTwist` on `ℤ × ℤ`. -/
@[expose] noncomputable def swapIdCommutator : BiHomLieAlgebra ℤ (ℤ × ℤ) :=
  BiHomLieAlgebra.commutatorOfBiHomAlgebra BiHomAlgebra.Examples.swapIdTwist
/-- `swapIdCommutator` is regular. -/
instance instIsRegularSwapIdCommutator : swapIdCommutator.IsRegular :=
  BiHomLieAlgebra.instIsRegularCommutatorOfBiHomAlgebra _
/-- The two twists of `swapIdCommutator` are distinct (`α ≠ β`). -/
theorem swapIdCommutator_leftTwist_ne_rightTwist :
    swapIdCommutator.leftTwist ≠ swapIdCommutator.rightTwist :=
  BiHomAlgebra.Examples.swapIdTwist_leftTwist_ne_rightTwist
/-- Componentwise multiplication on `ℤ × ℤ` is commutative, so `swapIdCommutator.bracket = 0`. -/
theorem swapIdCommutator_bracket_eq_zero : swapIdCommutator.bracket = 0 :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    let A := BiHomAlgebra.Examples.swapIdTwist
    have hlt (u : ℤ × ℤ) : A.leftTwist u = (u.2, u.1) := rfl
    have hrt (u : ℤ × ℤ) : A.rightTwist u = u := rfl
    have hli : A.leftInv (A.rightTwist y) = (y.2, y.1) :=
      BiHomAlgebra.Examples.instIsRegularSwapIdTwist.bijective_leftTwist.injective
        (by rw [A.leftTwist_leftInv, hlt, hrt])
    have h0 : A.rightInv x = x := by rw [← hrt (A.rightInv x), A.rightTwist_rightInv]
    change A.mul x y - A.mul (A.leftInv (A.rightTwist y)) (A.leftTwist (A.rightInv x)) = 0
    rw [hli, h0, hlt]; change (x.2 * y.1, x.1 * y.2) - (y.1 * x.2, y.2 * x.1) = 0
    ext <;> dsimp <;> ring
/-- Right BiHom-Leibniz algebra attached to `swapIdCommutator`. -/
@[expose] noncomputable def swapIdCommutatorLeibniz : RightBiHomLeibnizAlgebra ℤ (ℤ × ℤ) :=
  swapIdCommutator.toRightBiHomLeibnizAlgebra
/-- Regular noncommutative BiHom-associative algebra on upper-triangular `2 × 2` matrices
`(a, b, c) ∈ ℤ × ℤ × ℤ` twisted by `(a, b, c) ↦ (a, -b, c)` and `id`. -/
@[expose] def upperTriTwist : BiHomAlgebra ℤ (ℤ × ℤ × ℤ) where
  leftTwist :=
    { toFun := fun x ↦ (x.1, -x.2.1, x.2.2)
      map_add' := fun _ _ ↦ by ext <;> dsimp; ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp; ring }
  rightTwist := LinearMap.id; comm_twist' _ := rfl
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x.1 * y.1, x.1 * y.2.1 - x.2.1 * y.2.2, x.2.2 * y.2.2)
          map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
          map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> dsimp <;> ring }
/-- `upperTriTwist` is BiHom-associative. -/
instance instIsBiHomAssociativeUpperTriTwist : upperTriTwist.IsBiHomAssociative where
  biHomAssociator_eq_zero _ _ _ := by
    simp only [BiHomAlgebra.biHomAssociator_def, upperTriTwist]; ext <;> dsimp <;> ring
/-- `upperTriTwist` is regular. -/
instance instIsRegularUpperTriTwist : upperTriTwist.IsRegular where
  map_mul_left _ _ := by ext <;> dsimp [upperTriTwist]; ring
  map_mul_right _ _ := rfl
  bijective_leftTwist :=
    ⟨fun _ _ h ↦ by
      simp only [upperTriTwist, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2),
     fun y ↦ ⟨(y.1, -y.2.1, y.2.2), Prod.ext rfl (Prod.ext (neg_neg _) rfl)⟩⟩
  bijective_rightTwist := Function.bijective_id
/-- Nonzero regular commutator BiHom-Lie algebra of `upperTriTwist`. -/
@[expose] noncomputable def upperTriCommutator : BiHomLieAlgebra ℤ (ℤ × ℤ × ℤ) :=
  BiHomLieAlgebra.commutatorOfBiHomAlgebra upperTriTwist
/-- `upperTriCommutator` is regular. -/
instance instIsRegularUpperTriCommutator : upperTriCommutator.IsRegular :=
  BiHomLieAlgebra.instIsRegularCommutatorOfBiHomAlgebra _
/-- `upperTriCommutator` has distinct twists (`α ≠ β`). -/
theorem upperTriCommutator_leftTwist_ne_rightTwist :
    upperTriCommutator.leftTwist ≠ upperTriCommutator.rightTwist := fun h ↦ by
  have h1 := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) (DFunLike.congr_fun h (0, 1, 0))
  simp [upperTriCommutator, upperTriTwist] at h1
/-- `upperTriCommutator` has nonzero bracket. -/
theorem upperTriCommutator_bracket_ne_zero : upperTriCommutator.bracket ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1)
    (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0, 0)) (0, 1, 0))
  have hli : upperTriTwist.leftInv (upperTriTwist.rightTwist (0, 1, 0)) = (0, -1, 0) :=
    instIsRegularUpperTriTwist.bijective_leftTwist.injective
      (by rw [upperTriTwist.leftTwist_leftInv]; rfl)
  have h0 : upperTriTwist.rightInv (1, 0, 0) = (1, 0, 0) := by
    simpa [upperTriTwist] using upperTriTwist.rightTwist_rightInv (1, 0, 0)
  dsimp [upperTriCommutator] at h1; rw [hli, h0] at h1; simp [upperTriTwist] at h1
/-- Regular right BiHom-Leibniz algebra attached to `upperTriCommutator`. -/
@[expose] noncomputable def upperTriCommutatorLeibniz : RightBiHomLeibnizAlgebra ℤ (ℤ × ℤ × ℤ) :=
  upperTriCommutator.toRightBiHomLeibnizAlgebra
end BiHomLieAlgebra.Examples

namespace BiHomPoissonDialgebra.Examples
private def matE (i₀ j₀ : Fin 2) (v : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then v else 0
/-- Nontrivial regular BiHom-Poisson dialgebra `P(M₂(signIdTwist))` built from
`BiHomDialgebra.Examples.signIdTwist` on `ℤ × ℤ`. -/
@[expose] noncomputable def signIdPoisson :
    BiHomPoissonDialgebra ℤ (Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) :=
  (BiHomDialgebra.Examples.signIdTwist.matrix 2).toBiHomPoissonDialgebra
/-- `signIdPoisson` is regular. -/
instance instIsRegularSignIdPoisson : signIdPoisson.IsRegular :=
  BiHomDialgebra.instIsRegularToBiHomPoissonDialgebra _
/-- The two twists of `signIdPoisson` are distinct (`α ≠ β`). -/
theorem signIdPoisson_leftTwist_ne_rightTwist :
    signIdPoisson.leftTwist ≠ signIdPoisson.rightTwist := fun h ↦ by
  have h1 := congrArg Prod.snd
    (congrFun (congrFun (DFunLike.congr_fun h (Matrix.of fun _ _ ↦ (0, 1))) 0) 0)
  change (-1 : ℤ) = 1 at h1; omega
/-- The two dialgebra products of `signIdPoisson` are distinct (`dashv ≠ vdash`). -/
theorem signIdPoisson_dashv_ne_vdash : signIdPoisson.dashv ≠ signIdPoisson.vdash := fun h ↦ by
  have h1 := congrArg Prod.snd (congrFun (congrFun
    (DFunLike.congr_fun (DFunLike.congr_fun h (matE 0 0 (1, 0))) (matE 0 0 (0, 1))) 0) 0)
  have hu : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  have hdv (x y : ℤ × ℤ) :
      BiHomDialgebra.Examples.signIdTwist.dashv x y = (x.1 * y.1, -x.2 * y.1) := rfl
  have hvv (x y : ℤ × ℤ) :
      BiHomDialgebra.Examples.signIdTwist.vdash x y = (x.1 * y.1, x.1 * y.2) := rfl
  simp [signIdPoisson, BiHomDialgebra.matrix_dashv_apply, BiHomDialgebra.matrix_vdash_apply, hu,
    Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), hdv, hvv, matE] at h1
/-- `signIdPoisson` has nonzero bracket. -/
theorem signIdPoisson_bracket_ne_zero : signIdPoisson.bracket ≠ 0 := fun h ↦ by
  let D := BiHomDialgebra.Examples.signIdTwist.matrix 2
  have hlt (x : ℤ × ℤ) : BiHomDialgebra.Examples.signIdTwist.leftTwist x = (x.1, -x.2) := rfl
  have hrt (x : ℤ × ℤ) : BiHomDialgebra.Examples.signIdTwist.rightTwist x = x := rfl
  have hdv (x y : ℤ × ℤ) :
      BiHomDialgebra.Examples.signIdTwist.dashv x y = (x.1 * y.1, -x.2 * y.1) := rfl
  have hvv (x y : ℤ × ℤ) :
      BiHomDialgebra.Examples.signIdTwist.vdash x y = (x.1 * y.1, x.1 * y.2) := rfl
  have hu : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  have hns : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 := congrArg Prod.fst (congrFun (congrFun
    (DFunLike.congr_fun (DFunLike.congr_fun h (matE 0 0 (1, 0))) (matE 0 1 (1, 0))) 0) 1)
  simp only [LinearMap.zero_apply, Matrix.zero_apply, signIdPoisson,
    BiHomDialgebra.toBiHomPoissonDialgebra_bracket, BiHomDialgebra.commutatorBracket_apply,
    Matrix.sub_apply, Prod.fst_sub, Prod.fst_zero] at h1
  have hreg := BiHomDialgebra.instIsRegularMatrix BiHomDialgebra.Examples.signIdTwist 2
  have hli : D.leftInv (D.rightTwist (matE 0 1 (1, 0))) = matE 0 1 (1, 0) :=
    hreg.bijective_leftTwist.injective (by rw [D.leftTwist_leftInv]; ext i j <;>
      by_cases hij : i = 0 ∧ j = 1 <;> simp [D, hij, hlt, hrt, matE])
  have h0 : D.rightInv (matE 0 0 (1, 0)) = matE 0 0 (1, 0) :=
    hreg.bijective_rightTwist.injective (by rw [D.rightTwist_rightInv]; ext i j <;>
      by_cases hij : i = 0 ∧ j = 0 <;> simp [hij, hrt, matE])
  have hri : D.leftTwist (D.rightInv (matE 0 0 (1, 0))) = matE 0 0 (1, 0) := by
    rw [h0]; ext i j <;> by_cases hij : i = 0 ∧ j = 0 <;> simp [D, hij, hlt, matE]
  rw [hli, hri] at h1
  simp [BiHomDialgebra.matrix_dashv_apply, BiHomDialgebra.matrix_vdash_apply, hu,
    Finset.sum_insert hns, hdv, hvv, matE] at h1
end BiHomPoissonDialgebra.Examples

end PaperLib
