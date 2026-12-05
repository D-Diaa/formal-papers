module

public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic
public import PaperLib.RingTheory.RotaBaxter.Dendriform

/-!
# BiHom-Dendriform Algebras, Total BiHom-Associative Algebras, and Yau Twisting

Foundational theory of BiHom-dendriform algebras over a commutative ring `R`, extending
`PaperLib.BiHomModule` with two `R`-bilinear operations `prec` (`≺`) and `succ` (`≻`) satisfying
the three twisted Loday dendriform identities.

## Main declarations

- `PaperLib.BiHomDendriformAlgebra`, `PaperLib.BiHomDendriformAlgebra.IsMultiplicative`,
  `PaperLib.BiHomDendriformAlgebra.IsBiHomDendriform`,
  `PaperLib.BiHomDendriformAlgebra.IsRegular`: BiHom-dendriform structures, multiplicativity,
  BiHom-dendriform axioms, and regularity.
- `PaperLib.BiHomDendriformAlgebra.op`: opposite BiHom-dendriform algebra exchanging `prec` and
  `succ` with flipped arguments and swapped twisting maps.
- `PaperLib.BiHomDendriformAlgebra.totalMul`, `PaperLib.BiHomDendriformAlgebra.toBiHomAlgebra`:
  total multiplication `x ≺ y + x ≻ y`, inducing a multiplicative BiHom-associative algebra.
- `PaperLib.BiHomDendriformHom`, `PaperLib.BiHomDendriformEquiv`: morphisms and equivalences of
  BiHom-dendriform algebras.
- `PaperLib.BiHomDendriformAlgebra.ofDendriformAlgebra`,
  `PaperLib.BiHomDendriformAlgebra.yauTwist`: embedding of ordinary dendriform algebras and Yau
  twisting along commuting endomorphisms.
- `PaperLib.BiHomDendriformAlgebra.Examples`: concrete nontrivial positive and negative witnesses
  on `ℤ × ℤ`.
-/

public section

namespace PaperLib

universe u v w

/-! ### 1. BiHom-Dendriform Algebras, Multiplicativity, Axioms, and Regularity -/

section BiHomDendriformAlgebra

/-- A *BiHom-dendriform algebra* carrier over a commutative ring `R` is a `BiHomModule`
`(D, α, β)` equipped with two `R`-bilinear operations `prec` (`≺`) and `succ` (`≻`);
multiplicativity and the three BiHom-dendriform axioms are recorded separately via
`IsMultiplicative` and `IsBiHomDendriform`. -/
@[ext]
structure BiHomDendriformAlgebra (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D]
    [Module R D] extends BiHomModule R D where
  /-- The left dendriform operation `prec` (`x ≺ y`). -/
  prec : D →ₗ[R] D →ₗ[R] D
  /-- The right dendriform operation `succ` (`x ≻ y`). -/
  succ : D →ₗ[R] D →ₗ[R] D

namespace BiHomDendriformAlgebra
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- Inhabited instance on `BiHomDendriformAlgebra R D` given by identity twists and zero
operations. -/
instance instInhabited : Inhabited (BiHomDendriformAlgebra R D) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id
     comm_twist' := fun _ ↦ rfl, prec := 0, succ := 0 }⟩

/-- A BiHom-dendriform algebra `H` is *multiplicative* if both twisting maps preserve both `prec`
and `succ`. -/
class IsMultiplicative (H : BiHomDendriformAlgebra R D) : Prop where
  /-- Multiplicativity of `α` on `prec`: `α(x ≺ y) = α(x) ≺ α(y)`. -/
  map_prec_left : ∀ x y : D, H.leftTwist (H.prec x y) = H.prec (H.leftTwist x) (H.leftTwist y)
  /-- Multiplicativity of `β` on `prec`: `β(x ≺ y) = β(x) ≺ β(y)`. -/
  map_prec_right :
    ∀ x y : D, H.rightTwist (H.prec x y) = H.prec (H.rightTwist x) (H.rightTwist y)
  /-- Multiplicativity of `α` on `succ`: `α(x ≻ y) = α(x) ≻ α(y)`. -/
  map_succ_left : ∀ x y : D, H.leftTwist (H.succ x y) = H.succ (H.leftTwist x) (H.leftTwist y)
  /-- Multiplicativity of `β` on `succ`: `β(x ≻ y) = β(x) ≻ β(y)`. -/
  map_succ_right :
    ∀ x y : D, H.rightTwist (H.succ x y) = H.succ (H.rightTwist x) (H.rightTwist y)

/-- Characterization of `BiHomDendriformAlgebra.IsMultiplicative`. -/
@[grind =] theorem isMultiplicative_iff (H : BiHomDendriformAlgebra R D) :
    H.IsMultiplicative ↔
      (∀ x y : D, H.leftTwist (H.prec x y) = H.prec (H.leftTwist x) (H.leftTwist y)) ∧
      (∀ x y : D, H.rightTwist (H.prec x y) = H.prec (H.rightTwist x) (H.rightTwist y)) ∧
      (∀ x y : D, H.leftTwist (H.succ x y) = H.succ (H.leftTwist x) (H.leftTwist y)) ∧
      (∀ x y : D, H.rightTwist (H.succ x y) = H.succ (H.rightTwist x) (H.rightTwist y)) :=
  ⟨fun h ↦ ⟨h.map_prec_left, h.map_prec_right, h.map_succ_left, h.map_succ_right⟩,
   fun ⟨hpl, hpr, hsl, hsr⟩ ↦ ⟨hpl, hpr, hsl, hsr⟩⟩

/-- Multiplicativity of `leftTwist` on `prec` in a multiplicative BiHom-dendriform algebra. -/
@[simp, grind =] theorem IsMultiplicative.leftTwist_prec {H : BiHomDendriformAlgebra R D}
    [H.IsMultiplicative] (x y : D) :
    H.leftTwist (H.prec x y) = H.prec (H.leftTwist x) (H.leftTwist y) :=
  IsMultiplicative.map_prec_left x y

/-- Multiplicativity of `rightTwist` on `prec` in a multiplicative BiHom-dendriform algebra. -/
@[simp, grind =] theorem IsMultiplicative.rightTwist_prec {H : BiHomDendriformAlgebra R D}
    [H.IsMultiplicative] (x y : D) :
    H.rightTwist (H.prec x y) = H.prec (H.rightTwist x) (H.rightTwist y) :=
  IsMultiplicative.map_prec_right x y

/-- Multiplicativity of `leftTwist` on `succ` in a multiplicative BiHom-dendriform algebra. -/
@[simp, grind =] theorem IsMultiplicative.leftTwist_succ {H : BiHomDendriformAlgebra R D}
    [H.IsMultiplicative] (x y : D) :
    H.leftTwist (H.succ x y) = H.succ (H.leftTwist x) (H.leftTwist y) :=
  IsMultiplicative.map_succ_left x y

/-- Multiplicativity of `rightTwist` on `succ` in a multiplicative BiHom-dendriform algebra. -/
@[simp, grind =] theorem IsMultiplicative.rightTwist_succ {H : BiHomDendriformAlgebra R D}
    [H.IsMultiplicative] (x y : D) :
    H.rightTwist (H.succ x y) = H.succ (H.rightTwist x) (H.rightTwist y) :=
  IsMultiplicative.map_succ_right x y

/-- A BiHom-dendriform algebra carrier `H` satisfies the *BiHom-dendriform axioms* if `prec`
and `succ` obey the three twisted Loday dendriform identities. -/
class IsBiHomDendriform (H : BiHomDendriformAlgebra R D) : Prop where
  /-- First BiHom-dendriform axiom: `(x ≺ y) ≺ β(z) = α(x) ≺ (y ≺ z) + α(x) ≺ (y ≻ z)`. -/
  prec_prec (x y z : D) : H.prec (H.prec x y) (H.rightTwist z) =
    H.prec (H.leftTwist x) (H.prec y z) + H.prec (H.leftTwist x) (H.succ y z)
  /-- Second BiHom-dendriform axiom: `(x ≻ y) ≺ β(z) = α(x) ≻ (y ≺ z)`. -/
  prec_succ (x y z : D) :
    H.prec (H.succ x y) (H.rightTwist z) = H.succ (H.leftTwist x) (H.prec y z)
  /-- Third BiHom-dendriform axiom: `α(x) ≻ (y ≻ z) = (x ≺ y) ≻ β(z) + (x ≻ y) ≻ β(z)`. -/
  succ_succ (x y z : D) : H.succ (H.leftTwist x) (H.succ y z) =
    H.succ (H.prec x y) (H.rightTwist z) + H.succ (H.succ x y) (H.rightTwist z)

/-- Characterization of `BiHomDendriformAlgebra.IsBiHomDendriform`. -/
@[grind =] theorem isBiHomDendriform_iff (H : BiHomDendriformAlgebra R D) :
    H.IsBiHomDendriform ↔
      (∀ x y z : D, H.prec (H.prec x y) (H.rightTwist z) =
        H.prec (H.leftTwist x) (H.prec y z) + H.prec (H.leftTwist x) (H.succ y z)) ∧
      (∀ x y z : D,
        H.prec (H.succ x y) (H.rightTwist z) = H.succ (H.leftTwist x) (H.prec y z)) ∧
      (∀ x y z : D, H.succ (H.leftTwist x) (H.succ y z) =
        H.succ (H.prec x y) (H.rightTwist z) + H.succ (H.succ x y) (H.rightTwist z)) :=
  ⟨fun h ↦ ⟨h.prec_prec, h.prec_succ, h.succ_succ⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A BiHom-dendriform algebra `H` is *regular* if it is multiplicative and both twisting maps
are bijective. -/
class IsRegular (H : BiHomDendriformAlgebra R D) : Prop extends
    H.IsMultiplicative, H.toBiHomModule.IsRegular

/-- Characterization of `BiHomDendriformAlgebra.IsRegular`. -/
@[grind =] theorem isRegular_iff (H : BiHomDendriformAlgebra R D) :
    H.IsRegular ↔ H.IsMultiplicative ∧ H.toBiHomModule.IsRegular :=
  ⟨fun h ↦ ⟨h.toIsMultiplicative, h.toIsRegular⟩, fun ⟨hm, hr⟩ ↦ { hm, hr with }⟩

private theorem inv_op (tw inv : D →ₗ[R] D) (op : D →ₗ[R] D →ₗ[R] D)
    (hinj : Function.Injective tw) (htw : ∀ x : D, tw (inv x) = x)
    (hmul : ∀ x y : D, tw (op x y) = op (tw x) (tw y)) (x y : D) :
    inv (op x y) = op (inv x) (inv y) := hinj (by rw [htw, hmul, htw, htw])

/-- The left inverse `α⁻¹` of a regular BiHom-dendriform algebra preserves `prec`. -/
theorem IsRegular.leftInv_prec {H : BiHomDendriformAlgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.leftInv (H.prec x y) =
      H.prec (H.toBiHomModule.leftInv x) (H.toBiHomModule.leftInv y) :=
  inv_op H.leftTwist _ _ h.bijective_leftTwist.injective
    H.toBiHomModule.leftTwist_leftInv IsMultiplicative.leftTwist_prec x y

/-- The right inverse `β⁻¹` of a regular BiHom-dendriform algebra preserves `prec`. -/
theorem IsRegular.rightInv_prec {H : BiHomDendriformAlgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.rightInv (H.prec x y) =
      H.prec (H.toBiHomModule.rightInv x) (H.toBiHomModule.rightInv y) :=
  inv_op H.rightTwist _ _ h.bijective_rightTwist.injective
    H.toBiHomModule.rightTwist_rightInv IsMultiplicative.rightTwist_prec x y

/-- The left inverse `α⁻¹` of a regular BiHom-dendriform algebra preserves `succ`. -/
theorem IsRegular.leftInv_succ {H : BiHomDendriformAlgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.leftInv (H.succ x y) =
      H.succ (H.toBiHomModule.leftInv x) (H.toBiHomModule.leftInv y) :=
  inv_op H.leftTwist _ _ h.bijective_leftTwist.injective
    H.toBiHomModule.leftTwist_leftInv IsMultiplicative.leftTwist_succ x y

/-- The right inverse `β⁻¹` of a regular BiHom-dendriform algebra preserves `succ`. -/
theorem IsRegular.rightInv_succ {H : BiHomDendriformAlgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.rightInv (H.succ x y) =
      H.succ (H.toBiHomModule.rightInv x) (H.toBiHomModule.rightInv y) :=
  inv_op H.rightTwist _ _ h.bijective_rightTwist.injective
    H.toBiHomModule.rightTwist_rightInv IsMultiplicative.rightTwist_succ x y

end BiHomDendriformAlgebra
end BiHomDendriformAlgebra

/-! ### 2. Opposite BiHom-Dendriform Algebra and Total BiHom-Associative Algebra -/

namespace BiHomDendriformAlgebra
section OpAndTotal
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- The *opposite BiHom-dendriform algebra* `H.op` on `D`, exchanging `prec` and `succ` with
flipped arguments (`x ≺ᵒᵖ y = y ≻ x`, `x ≻ᵒᵖ y = y ≺ x`) and swapping `leftTwist` and
`rightTwist`. -/
def op (H : BiHomDendriformAlgebra R D) : BiHomDendriformAlgebra R D where
  leftTwist := H.rightTwist; rightTwist := H.leftTwist
  comm_twist' x := (H.comm_twist x).symm; prec := H.succ.flip; succ := H.prec.flip

/-- Definitional unfolding of `BiHomDendriformAlgebra.op`. -/
theorem op_def (H : BiHomDendriformAlgebra R D) : H.op =
    { leftTwist := H.rightTwist, rightTwist := H.leftTwist
      comm_twist' := fun x ↦ (H.comm_twist x).symm, prec := H.succ.flip, succ := H.prec.flip } :=
  (rfl)

/-- Evaluation of `leftTwist` on `H.op`. -/
@[simp, grind =] theorem op_leftTwist_apply (H : BiHomDendriformAlgebra R D) (x : D) :
    H.op.leftTwist x = H.rightTwist x := (rfl)

/-- Evaluation of `rightTwist` on `H.op`. -/
@[simp, grind =] theorem op_rightTwist_apply (H : BiHomDendriformAlgebra R D) (x : D) :
    H.op.rightTwist x = H.leftTwist x := (rfl)

/-- Evaluation of `prec` on `H.op`. -/
@[simp, grind =] theorem op_prec_apply (H : BiHomDendriformAlgebra R D) (x y : D) :
    H.op.prec x y = H.succ y x := (rfl)

/-- Evaluation of `succ` on `H.op`. -/
@[simp, grind =] theorem op_succ_apply (H : BiHomDendriformAlgebra R D) (x y : D) :
    H.op.succ x y = H.prec y x := (rfl)

/-- Taking the opposite BiHom-dendriform algebra twice recovers `H`. -/
@[simp, grind =] theorem op_op (H : BiHomDendriformAlgebra R D) : H.op.op = H := by
  ext x y <;> rfl

/-- The opposite of a multiplicative BiHom-dendriform algebra is multiplicative. -/
instance instIsMultiplicativeOp (H : BiHomDendriformAlgebra R D) [H.IsMultiplicative] :
    H.op.IsMultiplicative where
  map_prec_left x y := IsMultiplicative.rightTwist_succ y x
  map_prec_right x y := IsMultiplicative.leftTwist_succ y x
  map_succ_left x y := IsMultiplicative.rightTwist_prec y x
  map_succ_right x y := IsMultiplicative.leftTwist_prec y x

/-- The opposite of a regular BiHom-dendriform algebra is regular. -/
instance instIsRegularOp (H : BiHomDendriformAlgebra R D) [hr : H.IsRegular] :
    H.op.IsRegular where
  toIsMultiplicative := instIsMultiplicativeOp H
  bijective_leftTwist := hr.bijective_rightTwist; bijective_rightTwist := hr.bijective_leftTwist

/-- The opposite of a BiHom-dendriform algebra satisfying `IsBiHomDendriform` again satisfies
`IsBiHomDendriform`. -/
instance instIsBiHomDendriformOp (H : BiHomDendriformAlgebra R D) [H.IsBiHomDendriform] :
    H.op.IsBiHomDendriform where
  prec_prec x y z := by
    simp only [op_prec_apply, op_rightTwist_apply, op_leftTwist_apply, op_succ_apply]
    rw [IsBiHomDendriform.succ_succ z y x, add_comm]
  prec_succ x y z := by
    simp only [op_prec_apply, op_succ_apply, op_rightTwist_apply, op_leftTwist_apply]
    exact (IsBiHomDendriform.prec_succ z y x).symm
  succ_succ x y z := by
    simp only [op_succ_apply, op_leftTwist_apply, op_prec_apply, op_rightTwist_apply]
    rw [IsBiHomDendriform.prec_prec z y x, add_comm]

/-- The total multiplication `x ≺ y + x ≻ y` of a BiHom-dendriform algebra `H`. -/
def totalMul (H : BiHomDendriformAlgebra R D) : D →ₗ[R] D →ₗ[R] D := H.prec + H.succ

/-- Definitional unfolding of `BiHomDendriformAlgebra.totalMul`. -/
theorem totalMul_def (H : BiHomDendriformAlgebra R D) : H.totalMul = H.prec + H.succ := (rfl)

/-- Evaluation of `H.totalMul`. -/
@[simp, grind =] theorem totalMul_apply (H : BiHomDendriformAlgebra R D) (x y : D) :
    H.totalMul x y = H.prec x y + H.succ x y := (rfl)

/-- The total multiplication of `H.op` reverses the arguments of `H.totalMul`. -/
@[grind =] theorem op_totalMul_apply (H : BiHomDendriformAlgebra R D) (x y : D) :
    H.op.totalMul x y = H.totalMul y x := by
  simp only [totalMul_apply, op_prec_apply, op_succ_apply, add_comm]

/-- Total BiHom-associativity: `(x * y) * β(z) = α(x) * (y * z)` for `totalMul`. -/
theorem totalMul_biHomAssociative (H : BiHomDendriformAlgebra R D) [H.IsBiHomDendriform]
    (x y z : D) : H.totalMul (H.totalMul x y) (H.rightTwist z) =
      H.totalMul (H.leftTwist x) (H.totalMul y z) := by
  simp only [totalMul_apply, map_add, LinearMap.add_apply]
  rw [IsBiHomDendriform.prec_prec x y z, IsBiHomDendriform.prec_succ x y z,
    IsBiHomDendriform.succ_succ x y z]
  abel

/-- The `BiHomAlgebra` induced by a BiHom-dendriform algebra `H` with multiplication `H.totalMul`
and the same twisting maps. -/
def toBiHomAlgebra (H : BiHomDendriformAlgebra R D) : BiHomAlgebra R D where
  toBiHomModule := H.toBiHomModule; mul := H.totalMul

/-- Definitional unfolding of `BiHomDendriformAlgebra.toBiHomAlgebra`. -/
theorem toBiHomAlgebra_def (H : BiHomDendriformAlgebra R D) :
    H.toBiHomAlgebra = { toBiHomModule := H.toBiHomModule, mul := H.totalMul } := (rfl)

/-- Evaluation of `leftTwist` on `H.toBiHomAlgebra`. -/
@[simp, grind =] theorem toBiHomAlgebra_leftTwist_apply (H : BiHomDendriformAlgebra R D) (x : D) :
    H.toBiHomAlgebra.leftTwist x = H.leftTwist x := (rfl)

/-- Evaluation of `rightTwist` on `H.toBiHomAlgebra`. -/
@[simp, grind =] theorem toBiHomAlgebra_rightTwist_apply (H : BiHomDendriformAlgebra R D)
    (x : D) : H.toBiHomAlgebra.rightTwist x = H.rightTwist x := (rfl)

/-- Evaluation of `mul` on `H.toBiHomAlgebra`. -/
@[simp, grind =] theorem toBiHomAlgebra_mul_apply (H : BiHomDendriformAlgebra R D) (x y : D) :
    H.toBiHomAlgebra.mul x y = H.totalMul x y := (rfl)

/-- `H.toBiHomAlgebra` is multiplicative whenever `H` is multiplicative. -/
instance instIsMultiplicativeToBiHomAlgebra (H : BiHomDendriformAlgebra R D)
    [H.IsMultiplicative] : H.toBiHomAlgebra.IsMultiplicative where
  map_mul_left x y := by
    simp only [toBiHomAlgebra_leftTwist_apply, toBiHomAlgebra_mul_apply, totalMul_apply, map_add,
      IsMultiplicative.leftTwist_prec, IsMultiplicative.leftTwist_succ]
  map_mul_right x y := by
    simp only [toBiHomAlgebra_rightTwist_apply, toBiHomAlgebra_mul_apply, totalMul_apply, map_add,
      IsMultiplicative.rightTwist_prec, IsMultiplicative.rightTwist_succ]

/-- `H.toBiHomAlgebra` is regular whenever `H` is regular. -/
instance instIsRegularToBiHomAlgebra (H : BiHomDendriformAlgebra R D) [hr : H.IsRegular] :
    H.toBiHomAlgebra.IsRegular where
  toIsMultiplicative := instIsMultiplicativeToBiHomAlgebra H
  bijective_leftTwist := hr.bijective_leftTwist; bijective_rightTwist := hr.bijective_rightTwist

/-- `H.toBiHomAlgebra` is BiHom-associative whenever `H` satisfies `IsBiHomDendriform`. -/
instance instIsBiHomAssociativeToBiHomAlgebra (H : BiHomDendriformAlgebra R D)
    [H.IsBiHomDendriform] : H.toBiHomAlgebra.IsBiHomAssociative where
  biHomAssociator_eq_zero x y z := by
    rw [BiHomAlgebra.biHomAssociator_def, toBiHomAlgebra_mul_apply, toBiHomAlgebra_mul_apply,
      toBiHomAlgebra_leftTwist_apply, toBiHomAlgebra_rightTwist_apply, toBiHomAlgebra_mul_apply,
      toBiHomAlgebra_mul_apply, sub_eq_zero]
    exact H.totalMul_biHomAssociative x y z

end OpAndTotal
end BiHomDendriformAlgebra

/-! ### 3. Morphisms and Equivalences of BiHom-Dendriform Algebras -/

/-- A morphism of BiHom-dendriform algebras `f : H₁ → H₂` is a BiHom-module morphism preserving
both `prec` and `succ`. -/
structure BiHomDendriformHom {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (H₁ : BiHomDendriformAlgebra R D) (H₂ : BiHomDendriformAlgebra R D') extends
    BiHomModuleHom H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of `prec`: `f (x ≺ y) = f x ≺ f y`. -/
  map_prec' : ∀ x y : D, toLinearMap (H₁.prec x y) = H₂.prec (toLinearMap x) (toLinearMap y)
  /-- Preservation of `succ`: `f (x ≻ y) = f x ≻ f y`. -/
  map_succ' : ∀ x y : D, toLinearMap (H₁.succ x y) = H₂.succ (toLinearMap x) (toLinearMap y)

namespace BiHomDendriformHom
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D'] {D'' : Type*} [AddCommGroup D''] [Module R D'']
  {H₁ : BiHomDendriformAlgebra R D} {H₂ : BiHomDendriformAlgebra R D'}
  {H₃ : BiHomDendriformAlgebra R D''}

/-- Coercion of a BiHom-dendriform morphism to a function `D → D'`. -/
instance instFunLike : FunLike (BiHomDendriformHom H₁ H₂) D D' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- `R`-linear map class instance on `BiHomDendriformHom H₁ H₂`. -/
instance instLinearMapClass : LinearMapClass (BiHomDendriformHom H₁ H₂) R D D' where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two BiHom-dendriform morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : BiHomDendriformHom H₁ H₂} (h : ∀ x : D, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of the underlying `R`-linear map of a BiHom-dendriform morphism. -/
theorem toLinearMap_apply (f : BiHomDendriformHom H₁ H₂) (x : D) : f.toLinearMap x = f x := (rfl)

/-- Evaluation of a BiHom-dendriform morphism constructed via `mk`. -/
@[simp, grind =] theorem mk_apply (f : BiHomModuleHom H₁.toBiHomModule H₂.toBiHomModule)
    (hp : ∀ x y : D, f (H₁.prec x y) = H₂.prec (f x) (f y))
    (hs : ∀ x y : D, f (H₁.succ x y) = H₂.succ (f x) (f y)) (x : D) :
    (BiHomDendriformHom.mk f hp hs) x = f x := (rfl)

section Lemmas
variable (f : BiHomDendriformHom H₁ H₂)
/-- A BiHom-dendriform morphism commutes with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : D) : f (H₁.leftTwist x) = H₂.leftTwist (f x) :=
  f.map_leftTwist' x

/-- A BiHom-dendriform morphism commutes with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : D) : f (H₁.rightTwist x) = H₂.rightTwist (f x) :=
  f.map_rightTwist' x

/-- A BiHom-dendriform morphism preserves `prec`. -/
@[simp, grind =] theorem map_prec (x y : D) : f (H₁.prec x y) = H₂.prec (f x) (f y) :=
  f.map_prec' x y

/-- A BiHom-dendriform morphism preserves `succ`. -/
@[simp, grind =] theorem map_succ (x y : D) : f (H₁.succ x y) = H₂.succ (f x) (f y) :=
  f.map_succ' x y

/-- A BiHom-dendriform morphism preserves the total multiplication `totalMul`. -/
@[grind =] theorem map_totalMul (x y : D) : f (H₁.totalMul x y) = H₂.totalMul (f x) (f y) := by
  simp only [BiHomDendriformAlgebra.totalMul_apply, map_add, map_prec, map_succ]
end Lemmas

/-- Identity morphism on a BiHom-dendriform algebra. -/
def id (H : BiHomDendriformAlgebra R D) : BiHomDendriformHom H H where
  toBiHomModuleHom := BiHomModuleHom.id H.toBiHomModule
  map_prec' _ _ := rfl; map_succ' _ _ := rfl

/-- Definitional unfolding of `BiHomDendriformHom.id`. -/
theorem id_def (H : BiHomDendriformAlgebra R D) :
    id H = ⟨BiHomModuleHom.id H.toBiHomModule, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := (rfl)

/-- Evaluation of `BiHomDendriformHom.id`. -/
@[simp, grind =] theorem id_apply (H : BiHomDendriformAlgebra R D) (x : D) :
    BiHomDendriformHom.id H x = x := (rfl)

/-- Composition of BiHom-dendriform morphisms. -/
def comp (g : BiHomDendriformHom H₂ H₃) (f : BiHomDendriformHom H₁ H₂) :
    BiHomDendriformHom H₁ H₃ where
  toBiHomModuleHom := g.toBiHomModuleHom.comp f.toBiHomModuleHom
  map_prec' x y := by change g (f (H₁.prec x y)) = H₃.prec (g (f x)) (g (f y)); simp
  map_succ' x y := by change g (f (H₁.succ x y)) = H₃.succ (g (f x)) (g (f y)); simp

/-- Definitional unfolding of the linear map underlying `g.comp f`. -/
theorem comp_toLinearMap (g : BiHomDendriformHom H₂ H₃) (f : BiHomDendriformHom H₁ H₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

/-- Evaluation of a composition of BiHom-dendriform morphisms. -/
@[simp, grind =] theorem comp_apply (g : BiHomDendriformHom H₂ H₃) (f : BiHomDendriformHom H₁ H₂)
    (x : D) : (g.comp f) x = g (f x) := (rfl)

/-- Associativity of composition of BiHom-dendriform morphisms. -/
theorem comp_assoc {D''' : Type*} [AddCommGroup D'''] [Module R D''']
    {H₄ : BiHomDendriformAlgebra R D'''} (h : BiHomDendriformHom H₃ H₄)
    (g : BiHomDendriformHom H₂ H₃) (f : BiHomDendriformHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- Left identity law for composition of BiHom-dendriform morphisms. -/
@[simp, grind =] theorem id_comp (f : BiHomDendriformHom H₁ H₂) : (id H₂).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity law for composition of BiHom-dendriform morphisms. -/
@[simp, grind =] theorem comp_id (f : BiHomDendriformHom H₁ H₂) : f.comp (id H₁) = f :=
  ext fun _ ↦ rfl

/-- The induced `BiHomAlgebraHom` between total BiHom-algebras. -/
def toBiHomAlgebraHom (f : BiHomDendriformHom H₁ H₂) :
    BiHomAlgebraHom H₁.toBiHomAlgebra H₂.toBiHomAlgebra where
  toBiHomModuleHom := f.toBiHomModuleHom
  map_mul' x y := by
    change f (H₁.toBiHomAlgebra.mul x y) = H₂.toBiHomAlgebra.mul (f x) (f y)
    rw [BiHomDendriformAlgebra.toBiHomAlgebra_mul_apply,
      BiHomDendriformAlgebra.toBiHomAlgebra_mul_apply, f.map_totalMul]

/-- Definitional unfolding of the linear map underlying `f.toBiHomAlgebraHom`. -/
theorem toBiHomAlgebraHom_toLinearMap (f : BiHomDendriformHom H₁ H₂) :
    f.toBiHomAlgebraHom.toLinearMap = f.toLinearMap := (rfl)

/-- Evaluation of `f.toBiHomAlgebraHom`. -/
@[simp, grind =] theorem toBiHomAlgebraHom_apply (f : BiHomDendriformHom H₁ H₂) (x : D) :
    f.toBiHomAlgebraHom x = f x := (rfl)

end BiHomDendriformHom

/-- An equivalence (isomorphism) of BiHom-dendriform algebras. -/
structure BiHomDendriformEquiv {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (H₁ : BiHomDendriformAlgebra R D) (H₂ : BiHomDendriformAlgebra R D') extends
    BiHomModuleEquiv H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of `prec`: `e (x ≺ y) = e x ≺ e y`. -/
  map_prec' :
    ∀ x y : D, toLinearEquiv (H₁.prec x y) = H₂.prec (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `succ`: `e (x ≻ y) = e x ≻ e y`. -/
  map_succ' :
    ∀ x y : D, toLinearEquiv (H₁.succ x y) = H₂.succ (toLinearEquiv x) (toLinearEquiv y)

namespace BiHomDendriformEquiv
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D'] {D'' : Type*} [AddCommGroup D''] [Module R D'']
  {H₁ : BiHomDendriformAlgebra R D} {H₂ : BiHomDendriformAlgebra R D'}
  {H₃ : BiHomDendriformAlgebra R D''}

/-- Coercion of a BiHom-dendriform equivalence to a function `D → D'`. -/
instance instFunLike : FunLike (BiHomDendriformEquiv H₁ H₂) D D' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- `R`-linear map class instance on `BiHomDendriformEquiv H₁ H₂`. -/
instance instLinearMapClass : LinearMapClass (BiHomDendriformEquiv H₁ H₂) R D D' where
  map_add e := e.toLinearEquiv.map_add; map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Two BiHom-dendriform equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : BiHomDendriformEquiv H₁ H₂} (h : ∀ x : D, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluation of the underlying `R`-linear equivalence of a BiHom-dendriform equivalence. -/
theorem toLinearEquiv_apply (e : BiHomDendriformEquiv H₁ H₂) (x : D) :
    e.toLinearEquiv x = e x := (rfl)

/-- Evaluation of a BiHom-dendriform equivalence constructed via `mk`. -/
@[simp, grind =] theorem mk_apply (e : BiHomModuleEquiv H₁.toBiHomModule H₂.toBiHomModule)
    (hp : ∀ x y : D, e (H₁.prec x y) = H₂.prec (e x) (e y))
    (hs : ∀ x y : D, e (H₁.succ x y) = H₂.succ (e x) (e y)) (x : D) :
    (BiHomDendriformEquiv.mk e hp hs) x = e x := (rfl)

/-- Reflexive equivalence on a BiHom-dendriform algebra. -/
def refl (H : BiHomDendriformAlgebra R D) : BiHomDendriformEquiv H H where
  toLinearEquiv := LinearEquiv.refl R D
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_prec' _ _ := rfl; map_succ' _ _ := rfl

/-- Definitional unfolding of `BiHomDendriformEquiv.refl`. -/
theorem refl_def (H : BiHomDendriformAlgebra R D) : refl H =
    { toLinearEquiv := LinearEquiv.refl R D, map_leftTwist' := fun _ ↦ rfl
      map_rightTwist' := fun _ ↦ rfl, map_prec' := fun _ _ ↦ rfl
      map_succ' := fun _ _ ↦ rfl } := (rfl)

/-- Evaluation of the reflexive BiHom-dendriform equivalence. -/
@[simp, grind =] theorem refl_apply (H : BiHomDendriformAlgebra R D) (x : D) :
    refl H x = x := (rfl)

/-- Inverse of a BiHom-dendriform equivalence. -/
def symm (e : BiHomDendriformEquiv H₁ H₂) : BiHomDendriformEquiv H₂ H₁ where
  toBiHomModuleEquiv := e.toBiHomModuleEquiv.symm
  map_prec' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.prec x y)) =
      e.toLinearEquiv (H₁.prec (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_prec'])
  map_succ' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.succ x y)) =
      e.toLinearEquiv (H₁.succ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_succ'])

/-- Definitional unfolding of the linear equivalence underlying `e.symm`. -/
theorem symm_toLinearEquiv (e : BiHomDendriformEquiv H₁ H₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := (rfl)

/-- Inverse of the reflexive BiHom-dendriform equivalence is itself. -/
@[simp, grind =] theorem symm_refl (H : BiHomDendriformAlgebra R D) : (refl H).symm = refl H :=
  ext fun _ ↦ rfl

section Lemmas
variable (e : BiHomDendriformEquiv H₁ H₂)
/-- Evaluation of `e.symm (e x)`. -/
@[simp, grind =] theorem symm_apply_apply (x : D) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Evaluation of `e (e.symm y)`. -/
@[simp, grind =] theorem apply_symm_apply (y : D') : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Double inverse of a BiHom-dendriform equivalence is the original equivalence. -/
@[simp, grind =] theorem symm_symm : e.symm.symm = e := ext fun _ ↦ rfl

/-- Commutation with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : D) : e (H₁.leftTwist x) = H₂.leftTwist (e x) :=
  e.map_leftTwist' x

/-- Commutation with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : D) : e (H₁.rightTwist x) = H₂.rightTwist (e x) :=
  e.map_rightTwist' x

/-- Preservation of `prec`. -/
@[simp, grind =] theorem map_prec (x y : D) : e (H₁.prec x y) = H₂.prec (e x) (e y) :=
  e.map_prec' x y

/-- Preservation of `succ`. -/
@[simp, grind =] theorem map_succ (x y : D) : e (H₁.succ x y) = H₂.succ (e x) (e y) :=
  e.map_succ' x y

/-- Underlying BiHom-dendriform morphism of a BiHom-dendriform equivalence. -/
def toBiHomDendriformHom : BiHomDendriformHom H₁ H₂ where
  toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom
  map_prec' := e.map_prec'; map_succ' := e.map_succ'

/-- Definitional unfolding of `BiHomDendriformEquiv.toBiHomDendriformHom`. -/
theorem toBiHomDendriformHom_def : e.toBiHomDendriformHom =
    { toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom
      map_prec' := e.map_prec', map_succ' := e.map_succ' } := (rfl)

/-- Evaluation of `e.toBiHomDendriformHom`. -/
@[simp, grind =] theorem toBiHomDendriformHom_apply (x : D) :
    e.toBiHomDendriformHom x = e x := (rfl)
end Lemmas

/-- Composition of BiHom-dendriform equivalences. -/
def trans (e₁ : BiHomDendriformEquiv H₁ H₂) (e₂ : BiHomDendriformEquiv H₂ H₃) :
    BiHomDendriformEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_leftTwist' x := by change e₂ (e₁ (H₁.leftTwist x)) = H₃.leftTwist (e₂ (e₁ x)); simp
  map_rightTwist' x := by change e₂ (e₁ (H₁.rightTwist x)) = H₃.rightTwist (e₂ (e₁ x)); simp
  map_prec' x y := by change e₂ (e₁ (H₁.prec x y)) = H₃.prec (e₂ (e₁ x)) (e₂ (e₁ y)); simp
  map_succ' x y := by change e₂ (e₁ (H₁.succ x y)) = H₃.succ (e₂ (e₁ x)) (e₂ (e₁ y)); simp

/-- Definitional unfolding of the linear equivalence underlying `e₁.trans e₂`. -/
theorem trans_toLinearEquiv (e₁ : BiHomDendriformEquiv H₁ H₂) (e₂ : BiHomDendriformEquiv H₂ H₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := (rfl)

/-- Evaluation of a composition of BiHom-dendriform equivalences. -/
@[simp, grind =] theorem trans_apply (e₁ : BiHomDendriformEquiv H₁ H₂)
    (e₂ : BiHomDendriformEquiv H₂ H₃) (x : D) : (e₁.trans e₂) x = e₂ (e₁ x) := (rfl)

/-- Associativity of composition of BiHom-dendriform equivalences. -/
theorem trans_assoc {D''' : Type*} [AddCommGroup D'''] [Module R D''']
    {H₄ : BiHomDendriformAlgebra R D'''} (e₁ : BiHomDendriformEquiv H₁ H₂)
    (e₂ : BiHomDendriformEquiv H₂ H₃) (e₃ : BiHomDendriformEquiv H₃ H₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := ext fun _ ↦ rfl

/-- Left identity law for composition of BiHom-dendriform equivalences. -/
@[simp, grind =] theorem refl_trans (e : BiHomDendriformEquiv H₁ H₂) : (refl H₁).trans e = e :=
  ext fun _ ↦ rfl

/-- Right identity law for composition of BiHom-dendriform equivalences. -/
@[simp, grind =] theorem trans_refl (e : BiHomDendriformEquiv H₁ H₂) : e.trans (refl H₂) = e :=
  ext fun _ ↦ rfl

/-- A bijective BiHom-dendriform morphism induces a BiHom-dendriform equivalence. -/
noncomputable def ofBijective (f : BiHomDendriformHom H₁ H₂) (hf : Function.Bijective f) :
    BiHomDendriformEquiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_leftTwist' := f.map_leftTwist'; map_rightTwist' := f.map_rightTwist'
  map_prec' := f.map_prec'; map_succ' := f.map_succ'

/-- Definitional unfolding of the linear equivalence underlying `ofBijective f hf`. -/
theorem ofBijective_toLinearEquiv (f : BiHomDendriformHom H₁ H₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toLinearEquiv = LinearEquiv.ofBijective f.toLinearMap hf := (rfl)

/-- Evaluation of `BiHomDendriformEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : BiHomDendriformHom H₁ H₂)
    (hf : Function.Bijective f) (x : D) : ofBijective f hf x = f x := (rfl)

end BiHomDendriformEquiv

/-! ### 4. Ordinary Dendriform Algebras and Yau Twisting -/

namespace BiHomDendriformAlgebra
section Ordinary
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Embedding of an ordinary `DendriformAlgebra` `(A, ≺, ≻)` into `BiHomDendriformAlgebra R A`
with identity twisting maps `leftTwist = id` and `rightTwist = id`. -/
def ofDendriformAlgebra (D : DendriformAlgebra R A) : BiHomDendriformAlgebra R A where
  leftTwist := LinearMap.id; rightTwist := LinearMap.id; comm_twist' _ := rfl
  prec := D.prec; succ := D.succ

/-- Definitional unfolding of `BiHomDendriformAlgebra.ofDendriformAlgebra`. -/
theorem ofDendriformAlgebra_def (D : DendriformAlgebra R A) : ofDendriformAlgebra D =
    { leftTwist := LinearMap.id, rightTwist := LinearMap.id
      comm_twist' := fun _ ↦ rfl, prec := D.prec, succ := D.succ } := (rfl)

/-- Evaluation of `leftTwist` on `ofDendriformAlgebra D`. -/
@[simp, grind =] theorem ofDendriformAlgebra_leftTwist_apply (D : DendriformAlgebra R A)
    (x : A) : (ofDendriformAlgebra D).leftTwist x = x := (rfl)

/-- Evaluation of `rightTwist` on `ofDendriformAlgebra D`. -/
@[simp, grind =] theorem ofDendriformAlgebra_rightTwist_apply (D : DendriformAlgebra R A)
    (x : A) : (ofDendriformAlgebra D).rightTwist x = x := (rfl)

/-- Evaluation of `prec` on `ofDendriformAlgebra D`. -/
@[simp, grind =] theorem ofDendriformAlgebra_prec_apply (D : DendriformAlgebra R A)
    (x y : A) : (ofDendriformAlgebra D).prec x y = D.prec x y := (rfl)

/-- Evaluation of `succ` on `ofDendriformAlgebra D`. -/
@[simp, grind =] theorem ofDendriformAlgebra_succ_apply (D : DendriformAlgebra R A)
    (x y : A) : (ofDendriformAlgebra D).succ x y = D.succ x y := (rfl)

/-- Evaluation of `totalMul` on `ofDendriformAlgebra D`. -/
@[grind =] theorem ofDendriformAlgebra_totalMul_apply (D : DendriformAlgebra R A)
    (x y : A) : (ofDendriformAlgebra D).totalMul x y = D.totalMul x y := (rfl)

/-- `ofDendriformAlgebra D` is multiplicative. -/
instance instIsMultiplicativeOfDendriformAlgebra (D : DendriformAlgebra R A) :
    (ofDendriformAlgebra D).IsMultiplicative where
  map_prec_left _ _ := rfl; map_prec_right _ _ := rfl
  map_succ_left _ _ := rfl; map_succ_right _ _ := rfl

/-- `ofDendriformAlgebra D` is regular. -/
instance instIsRegularOfDendriformAlgebra (D : DendriformAlgebra R A) :
    (ofDendriformAlgebra D).IsRegular where
  toIsMultiplicative := instIsMultiplicativeOfDendriformAlgebra D
  bijective_leftTwist := Function.bijective_id; bijective_rightTwist := Function.bijective_id

/-- `ofDendriformAlgebra D` satisfies the BiHom-dendriform axioms. -/
instance instIsBiHomDendriformOfDendriformAlgebra (D : DendriformAlgebra R A) :
    (ofDendriformAlgebra D).IsBiHomDendriform where
  prec_prec x y z := by
    simp only [ofDendriformAlgebra_prec_apply, ofDendriformAlgebra_rightTwist_apply,
      ofDendriformAlgebra_leftTwist_apply, ofDendriformAlgebra_succ_apply]
    rw [D.prec_prec x y z, map_add]
  prec_succ x y z := by
    simp only [ofDendriformAlgebra_prec_apply, ofDendriformAlgebra_succ_apply,
      ofDendriformAlgebra_rightTwist_apply, ofDendriformAlgebra_leftTwist_apply]
    exact D.prec_succ x y z
  succ_succ x y z := by
    simp only [ofDendriformAlgebra_succ_apply, ofDendriformAlgebra_leftTwist_apply,
      ofDendriformAlgebra_prec_apply, ofDendriformAlgebra_rightTwist_apply]
    rw [D.succ_succ x y z, map_add, LinearMap.add_apply]

end Ordinary

section YauTwist
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
variable (H : BiHomDendriformAlgebra R D) (α' β' : BiHomDendriformHom H H)

/-- **Yau twisting** of a BiHom-dendriform algebra `H = (D, ≺, ≻, α, β)` along two commuting
BiHom-dendriform endomorphisms `α', β' : BiHomDendriformHom H H`: replaces `prec` by
`(x, y) ↦ α' x ≺ β' y`, `succ` by `(x, y) ↦ α' x ≻ β' y`, `leftTwist` by `α ∘ α'`, and
`rightTwist` by `β ∘ β'`. -/
def yauTwist (hcomm : ∀ x : D, α' (β' x) = β' (α' x)) : BiHomDendriformAlgebra R D :=
  let mkOp (op : D →ₗ[R] D →ₗ[R] D) : D →ₗ[R] D →ₗ[R] D :=
    { toFun := fun x ↦ (op (α' x)).comp β'.toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  { leftTwist := H.leftTwist.comp α'.toLinearMap
    rightTwist := H.rightTwist.comp β'.toLinearMap
    comm_twist' := fun x ↦ by
      change H.leftTwist (α' (H.rightTwist (β' x))) = H.rightTwist (β' (H.leftTwist (α' x)))
      rw [α'.map_rightTwist, H.comm_twist, hcomm, ← β'.map_leftTwist]
    prec := mkOp H.prec, succ := mkOp H.succ }

variable (hcomm : ∀ x : D, α' (β' x) = β' (α' x))
/-- Definitional unfolding of `leftTwist` on `H.yauTwist α' β' hcomm`. -/
theorem yauTwist_leftTwist :
    (H.yauTwist α' β' hcomm).leftTwist = H.leftTwist.comp α'.toLinearMap := (rfl)

/-- Definitional unfolding of `rightTwist` on `H.yauTwist α' β' hcomm`. -/
theorem yauTwist_rightTwist :
    (H.yauTwist α' β' hcomm).rightTwist = H.rightTwist.comp β'.toLinearMap := (rfl)

/-- Evaluation of `leftTwist` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_leftTwist_apply (x : D) :
    (H.yauTwist α' β' hcomm).leftTwist x = H.leftTwist (α' x) := (rfl)

/-- Evaluation of `rightTwist` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_rightTwist_apply (x : D) :
    (H.yauTwist α' β' hcomm).rightTwist x = H.rightTwist (β' x) := (rfl)

/-- Evaluation of `prec` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_prec_apply (x y : D) :
    (H.yauTwist α' β' hcomm).prec x y = H.prec (α' x) (β' y) := (rfl)

/-- Evaluation of `succ` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_succ_apply (x y : D) :
    (H.yauTwist α' β' hcomm).succ x y = H.succ (α' x) (β' y) := (rfl)

/-- Evaluation of `totalMul` on `H.yauTwist α' β' hcomm`. -/
@[grind =] theorem yauTwist_totalMul_apply (x y : D) :
    (H.yauTwist α' β' hcomm).totalMul x y = H.totalMul (α' x) (β' y) := (rfl)

/-- Yau twisting preserves multiplicativity. -/
instance isMultiplicative_yauTwist [H.IsMultiplicative] :
    (H.yauTwist α' β' hcomm).IsMultiplicative where
  map_prec_left x y := by
    simp only [yauTwist_leftTwist_apply, yauTwist_prec_apply, α'.map_prec,
      IsMultiplicative.leftTwist_prec, α'.map_leftTwist]; rw [hcomm y, ← β'.map_leftTwist]
  map_prec_right x y := by
    simp only [yauTwist_rightTwist_apply, yauTwist_prec_apply, β'.map_prec,
      IsMultiplicative.rightTwist_prec, β'.map_rightTwist]; rw [← hcomm x, ← α'.map_rightTwist]
  map_succ_left x y := by
    simp only [yauTwist_leftTwist_apply, yauTwist_succ_apply, α'.map_succ,
      IsMultiplicative.leftTwist_succ, α'.map_leftTwist]; rw [hcomm y, ← β'.map_leftTwist]
  map_succ_right x y := by
    simp only [yauTwist_rightTwist_apply, yauTwist_succ_apply, β'.map_succ,
      IsMultiplicative.rightTwist_succ, β'.map_rightTwist]; rw [← hcomm x, ← α'.map_rightTwist]

/-- Yau twisting preserves the BiHom-dendriform axioms. -/
instance isBiHomDendriform_yauTwist [H.IsBiHomDendriform] :
    (H.yauTwist α' β' hcomm).IsBiHomDendriform where
  prec_prec x y z := by
    simp only [yauTwist_prec_apply, yauTwist_rightTwist_apply, yauTwist_leftTwist_apply,
      yauTwist_succ_apply, α'.map_prec, β'.map_rightTwist, α'.map_leftTwist, β'.map_prec,
      β'.map_succ, hcomm]
    exact IsBiHomDendriform.prec_prec (H := H) (α' (α' x)) (β' (α' y)) (β' (β' z))
  prec_succ x y z := by
    simp only [yauTwist_prec_apply, yauTwist_succ_apply, yauTwist_rightTwist_apply,
      yauTwist_leftTwist_apply, α'.map_succ, β'.map_rightTwist, α'.map_leftTwist, β'.map_prec,
      hcomm]
    exact IsBiHomDendriform.prec_succ (H := H) (α' (α' x)) (β' (α' y)) (β' (β' z))
  succ_succ x y z := by
    simp only [yauTwist_succ_apply, yauTwist_leftTwist_apply, yauTwist_prec_apply,
      yauTwist_rightTwist_apply, α'.map_leftTwist, β'.map_succ, α'.map_prec, α'.map_succ,
      β'.map_rightTwist, hcomm]
    exact IsBiHomDendriform.succ_succ (H := H) (α' (α' x)) (β' (α' y)) (β' (β' z))

/-- Yau twisting preserves regularity whenever both twisting endomorphisms `α', β'` are
bijective. -/
theorem yauTwist_isRegular [hr : H.IsRegular] (hα' : Function.Bijective α')
    (hβ' : Function.Bijective β') : (H.yauTwist α' β' hcomm).IsRegular where
  toIsMultiplicative := isMultiplicative_yauTwist H α' β' hcomm
  bijective_leftTwist := hr.bijective_leftTwist.comp hα'
  bijective_rightTwist := hr.bijective_rightTwist.comp hβ'

end YauTwist

/-! ### 5. Concrete Nontrivial Witnesses on `ℤ × ℤ` -/

namespace Examples

/-- Ordinary dendriform algebra on `ℤ × ℤ` (from the projection Rota–Baxter splitting on the
dual numbers `ℤ[ε]/(ε²)`) with `(x₁, x₂) ≺₀ (y₁, y₂) = (0, x₂ y₁)` and
`(x₁, x₂) ≻₀ (y₁, y₂) = (x₁ y₁, x₁ y₂)`. -/
def dualNumDendriform : DendriformAlgebra ℤ (ℤ × ℤ) where
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (0, x.2 * y.1)
          map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc] }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x.1 * y.1, x.1 * y.2)
          map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc] }
  prec_prec' _ _ _ := by ext <;> simp [mul_assoc]
  prec_succ' _ _ _ := by ext <;> simp [mul_assoc]
  succ_succ' _ _ _ := by ext <;> simp [mul_assoc]

/-- Evaluation of `prec` on `dualNumDendriform`. -/
@[simp, grind =] theorem dualNumDendriform_prec_apply (x y : ℤ × ℤ) :
    dualNumDendriform.prec x y = (0, x.2 * y.1) := (rfl)

/-- Evaluation of `succ` on `dualNumDendriform`. -/
@[simp, grind =] theorem dualNumDendriform_succ_apply (x y : ℤ × ℤ) :
    dualNumDendriform.succ x y = (x.1 * y.1, x.1 * y.2) := (rfl)

/-- Embedding of `dualNumDendriform` into `BiHomDendriformAlgebra ℤ (ℤ × ℤ)`. -/
def dualNumProd : BiHomDendriformAlgebra ℤ (ℤ × ℤ) := ofDendriformAlgebra dualNumDendriform

/-- Definitional unfolding of `dualNumProd`. -/
theorem dualNumProd_def : dualNumProd = ofDendriformAlgebra dualNumDendriform := (rfl)

/-- Evaluation of `leftTwist` on `dualNumProd`. -/
@[simp, grind =] theorem dualNumProd_leftTwist_apply (x : ℤ × ℤ) :
    dualNumProd.leftTwist x = x := (rfl)

/-- Evaluation of `rightTwist` on `dualNumProd`. -/
@[simp, grind =] theorem dualNumProd_rightTwist_apply (x : ℤ × ℤ) :
    dualNumProd.rightTwist x = x := (rfl)

/-- Evaluation of `prec` on `dualNumProd`. -/
@[simp, grind =] theorem dualNumProd_prec_apply (x y : ℤ × ℤ) :
    dualNumProd.prec x y = (0, x.2 * y.1) := (rfl)

/-- Evaluation of `succ` on `dualNumProd`. -/
@[simp, grind =] theorem dualNumProd_succ_apply (x y : ℤ × ℤ) :
    dualNumProd.succ x y = (x.1 * y.1, x.1 * y.2) := (rfl)

/-- `dualNumProd` is regular. -/
instance instIsRegularDualNumProd : dualNumProd.IsRegular :=
  instIsRegularOfDendriformAlgebra dualNumDendriform

/-- `dualNumProd` satisfies `IsBiHomDendriform`. -/
instance instIsBiHomDendriformDualNumProd : dualNumProd.IsBiHomDendriform :=
  instIsBiHomDendriformOfDendriformAlgebra dualNumDendriform

/-- The involutive automorphism `(x₁, x₂) ↦ (x₁, -x₂)` as a BiHom-dendriform endomorphism of
`dualNumProd`. -/
def signNegHom : BiHomDendriformHom dualNumProd dualNumProd where
  toLinearMap :=
    { toFun := fun x ↦ (x.1, -x.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp }
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl
  map_prec' _ _ := by ext <;> simp [dualNumProd_prec_apply]
  map_succ' _ _ := by ext <;> simp [dualNumProd_succ_apply]

/-- Evaluation of `signNegHom`. -/
@[simp, grind =] theorem signNegHom_apply (x : ℤ × ℤ) : signNegHom x = (x.1, -x.2) := (rfl)

/-- Nontrivial regular BiHom-dendriform algebra on `ℤ × ℤ` obtained by Yau twisting
`dualNumProd` along `α(x₁, x₂) = (x₁, -x₂)` and `β = id`. -/
def signIdTwist : BiHomDendriformAlgebra ℤ (ℤ × ℤ) :=
  dualNumProd.yauTwist signNegHom (BiHomDendriformHom.id dualNumProd) (fun _ ↦ by simp)

/-- Definitional unfolding of `signIdTwist`. -/
theorem signIdTwist_def : signIdTwist =
    dualNumProd.yauTwist signNegHom (BiHomDendriformHom.id dualNumProd) (fun _ ↦ by simp) := (rfl)

/-- Evaluation of `leftTwist` on `signIdTwist`. -/
@[simp, grind =] theorem signIdTwist_leftTwist_apply (x : ℤ × ℤ) :
    signIdTwist.leftTwist x = (x.1, -x.2) := (rfl)

/-- Evaluation of `rightTwist` on `signIdTwist`. -/
@[simp, grind =] theorem signIdTwist_rightTwist_apply (x : ℤ × ℤ) :
    signIdTwist.rightTwist x = x := (rfl)

/-- Evaluation of `prec` on `signIdTwist`. -/
@[simp, grind =] theorem signIdTwist_prec_apply (x y : ℤ × ℤ) :
    signIdTwist.prec x y = (0, -(x.2 * y.1)) := by
  rw [signIdTwist_def, yauTwist_prec_apply, signNegHom_apply, BiHomDendriformHom.id_apply,
    dualNumProd_prec_apply, neg_mul]

/-- Evaluation of `succ` on `signIdTwist`. -/
@[simp, grind =] theorem signIdTwist_succ_apply (x y : ℤ × ℤ) :
    signIdTwist.succ x y = (x.1 * y.1, x.1 * y.2) := (rfl)

/-- `signIdTwist` is regular (multiplicative with bijective twists). -/
instance instIsRegularSignIdTwist : signIdTwist.IsRegular :=
  yauTwist_isRegular dualNumProd signNegHom (BiHomDendriformHom.id dualNumProd) (fun _ ↦ by simp)
    ⟨fun _ _ h ↦ by
      simp only [signNegHom_apply, Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.1 h.2,
     fun y ↦ ⟨(y.1, -y.2), by ext <;> simp⟩⟩
    Function.bijective_id

/-- `signIdTwist` satisfies `IsBiHomDendriform`. -/
instance instIsBiHomDendriformSignIdTwist : signIdTwist.IsBiHomDendriform :=
  isBiHomDendriform_yauTwist dualNumProd signNegHom (BiHomDendriformHom.id dualNumProd)
    (fun _ ↦ by simp)

/-- The two twists of `signIdTwist` are distinct (`α ≠ β`). -/
theorem signIdTwist_leftTwist_ne_rightTwist : signIdTwist.leftTwist ≠ signIdTwist.rightTwist := by
  intro h
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  simp only [signIdTwist_leftTwist_apply, signIdTwist_rightTwist_apply] at h1
  omega

/-- The two dendriform operations of `signIdTwist` are distinct (`prec ≠ succ`). -/
theorem signIdTwist_prec_ne_succ : signIdTwist.prec ≠ signIdTwist.succ := by
  intro h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (1, 0))
  simp only [signIdTwist_prec_apply, signIdTwist_succ_apply, mul_one] at h1
  omega

/-- `signIdTwist` is genuinely twisted (`(prec, succ)` is not an ordinary dendriform pair). -/
theorem signIdTwist_not_ordinary : ¬ IsDendriformPair signIdTwist.prec signIdTwist.succ := by
  intro h
  have h1 := congrArg Prod.snd (h.1 (0, 1) (1, 0) (1, 0))
  simp only [signIdTwist_prec_apply, signIdTwist_succ_apply, Prod.fst_add, mul_one, mul_zero,
    neg_zero, neg_neg, zero_add] at h1
  omega

/-- Negative witness on `ℤ × ℤ`: equipping `dualNumProd`'s operations with `α(x₁, x₂) = (x₁, -x₂)`
and `β = id` without twisting the products gives a regular carrier failing `IsBiHomDendriform`. -/
def dualNumUntwisted : BiHomDendriformAlgebra ℤ (ℤ × ℤ) where
  leftTwist := signNegHom.toLinearMap; rightTwist := LinearMap.id; comm_twist' _ := rfl
  prec := dualNumProd.prec; succ := dualNumProd.succ

/-- Definitional unfolding of `dualNumUntwisted`. -/
theorem dualNumUntwisted_def : dualNumUntwisted =
    { leftTwist := signNegHom.toLinearMap, rightTwist := LinearMap.id
      comm_twist' := fun _ ↦ rfl, prec := dualNumProd.prec, succ := dualNumProd.succ } := (rfl)

/-- Evaluation of `leftTwist` on `dualNumUntwisted`. -/
@[simp, grind =] theorem dualNumUntwisted_leftTwist_apply (x : ℤ × ℤ) :
    dualNumUntwisted.leftTwist x = (x.1, -x.2) := (rfl)

/-- Evaluation of `rightTwist` on `dualNumUntwisted`. -/
@[simp, grind =] theorem dualNumUntwisted_rightTwist_apply (x : ℤ × ℤ) :
    dualNumUntwisted.rightTwist x = x := (rfl)

/-- Evaluation of `prec` on `dualNumUntwisted`. -/
@[simp, grind =] theorem dualNumUntwisted_prec_apply (x y : ℤ × ℤ) :
    dualNumUntwisted.prec x y = (0, x.2 * y.1) := (rfl)

/-- Evaluation of `succ` on `dualNumUntwisted`. -/
@[simp, grind =] theorem dualNumUntwisted_succ_apply (x y : ℤ × ℤ) :
    dualNumUntwisted.succ x y = (x.1 * y.1, x.1 * y.2) := (rfl)

/-- `dualNumUntwisted` is regular (multiplicative with bijective twists). -/
instance instIsRegularDualNumUntwisted : dualNumUntwisted.IsRegular where
  map_prec_left _ _ := by ext <;> simp
  map_prec_right _ _ := rfl
  map_succ_left _ _ := by ext <;> simp
  map_succ_right _ _ := rfl
  bijective_leftTwist := instIsRegularSignIdTwist.bijective_leftTwist
  bijective_rightTwist := Function.bijective_id

/-- `dualNumUntwisted` fails `IsBiHomDendriform` on `((0, 1), (1, 0), (1, 0))`. -/
theorem dualNumUntwisted_not_isBiHomDendriform : ¬ dualNumUntwisted.IsBiHomDendriform := by
  intro h
  have h1 := congrArg Prod.snd (h.prec_prec (0, 1) (1, 0) (1, 0))
  simp only [dualNumUntwisted_prec_apply, dualNumUntwisted_rightTwist_apply,
    dualNumUntwisted_leftTwist_apply, dualNumUntwisted_succ_apply, Prod.snd_add, mul_one,
    mul_zero] at h1
  omega

end Examples
end BiHomDendriformAlgebra

end PaperLib
