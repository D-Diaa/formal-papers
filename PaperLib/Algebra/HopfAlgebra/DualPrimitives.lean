module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# Primitive Functionals in the Convolution Dual of a Bialgebra

For an arbitrary (not necessarily commutative) `R`-bialgebra `A` over a commutative ring `R`, a
*dual primitive* (or counit-valued derivation) is an `R`-linear functional `f : A →ₗ[R] R`
satisfying the Leibniz rule at the counit:
`f (a * b) = ε(a) * f(b) + f(a) * ε(b)`.
Equivalently, `f` is a primitive element in the convolution dual `WithConv (Module.Dual R A)`.

These functionals form an `R`-Lie algebra `DualPrimitive R A` under the convolution commutator
`⁅f, g⁆ = f ⋆ g - g ⋆ f`, functorially contravariant along bialgebra morphisms. Every
`f : DualPrimitive R A` acts on `A` as a left `R`-linear bimodule derivation via right contraction
of comultiplication `a ↦ a_{(1)} f(a_{(2)})`, and acts on any right `A`-comodule `V` via a left Lie
algebra representation `DualPrimitive R A →ₗ⁅R⁆ Module.End R V`. When `H` is a commutative
`R`-bialgebra, `DualPrimitive R H` is canonically Lie-isomorphic to the tangent Lie algebra
`Derivation R H (Bialgebra.CounitAlgebra R H R)`, intertwining `comoduleAction` with
`TauCeti.Comodule.differential`.

## Main declarations

- `Bialgebra.DualPrimitive`: the Lie algebra of primitive functionals in the convolution
  dual of an arbitrary `R`-bialgebra `A`, with `toConv`, `AddCommGroup`, `Module R`, `Bracket`,
  `LieRing`, and `LieAlgebra R` instances.
- `Bialgebra.DualPrimitive.comap`: contravariant Lie algebra homomorphism along a bialgebra
  morphism `π : A →ₐc[R] B`.
- `Bialgebra.DualPrimitive.convolutionAction_mul` and
  `Bialgebra.DualPrimitive.toBimoduleDerivation`: left derivation action of
  `DualPrimitive R A` on `A` as a `TauCeti.BimoduleDerivation R A A`, together with its formula
  `Bialgebra.DualPrimitive.toBimoduleDerivation_coefficientMatrix` on comodule matrix
  coefficients.
- `TauCeti.BimoduleDerivation.apply_inv_matrix_entry`: derivation formula for the entries of a
  two-sided inverse matrix over an arbitrary ring `A`.
- `Bialgebra.DualPrimitive.comoduleAction`: left Lie algebra representation on any right
  `A`-comodule `V`, with corestriction compatibility `comoduleAction_corestrict` and matrix form
  `toMatrix_comoduleAction`.
- `Bialgebra.DualPrimitive.equivCounitDerivation` and
  `Bialgebra.DualPrimitive.comoduleAction_eq_differential`: canonical Lie algebra
  equivalence with `Derivation R H (TauCeti.Bialgebra.CounitAlgebra R H R)` for commutative
  bialgebras `H`.
- `Bialgebra.DualPrimitive.instNontrivialMonoidAlgebraRatMultiplicativeInt`: concrete
  nontriviality witness on `MonoidAlgebra ℚ (Multiplicative ℤ)`.
-/

public section

open scoped TensorProduct
open WithConv

/-! ### Derivation of an inverse matrix -/

namespace TauCeti.BimoduleDerivation

section InverseMatrix

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
variable [Fintype ι] [DecidableEq ι]

/-- **Derivation of a two-sided inverse matrix.** For any bimodule derivation `D : A → A` and
square matrices `v, w : Matrix ι ι A` satisfying `v * w = 1` and `w * v = 1`, each entry of `w`
satisfies `D (w r k) = -∑ i, ∑ j, w r i * D (v i j) * w j k`. -/
theorem apply_inv_matrix_entry (D : BimoduleDerivation R A A)
    {v w : Matrix ι ι A} (hvw : v * w = 1) (hwv : w * v = 1) (r k : ι) :
    D (w r k) = -∑ i, ∑ j, w r i * D (v i j) * w j k := by
  have hleib (a b : A) : D (a * b) = a * D b + D a * b := by
    simp [smul_eq_mul, MulOpposite.smul_eq_mul_unop]
  have hzero (j : ι) : ∑ p, (v j p * D (w p k) + D (v j p) * w p k) = 0 := by
    have hentry : (v * w) j k = (1 : Matrix ι ι A) j k := congrArg (fun M ↦ M j k) hvw
    rw [Matrix.mul_apply] at hentry
    have hD1 : D ((1 : Matrix ι ι A) j k) = 0 := by
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Matrix.one_apply_ne hjk]
    have hDsum := congrArg D hentry
    rw [hD1, map_sum] at hDsum
    simpa only [hleib] using hDsum
  have hprod : ∑ j, w r j * ∑ p, (v j p * D (w p k) + D (v j p) * w p k) = 0 := by
    simp [hzero]
  have hexpand :
      (∑ j, w r j * ∑ p, (v j p * D (w p k) + D (v j p) * w p k)) =
        D (w r k) + ∑ i, ∑ j, w r i * D (v i j) * w j k := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← mul_assoc]
    congr 1
    · rw [Finset.sum_comm]
      calc
        ∑ p, ∑ j, w r j * v j p * D (w p k)
            = ∑ p, (∑ j, w r j * v j p) * D (w p k) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_mul]
        _ = ∑ p, (1 : Matrix ι ι A) r p * D (w p k) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have h := congrArg (fun M ↦ M r p) hwv
              rw [Matrix.mul_apply] at h
              rw [h]
        _ = D (w r k) := by
              simp [Matrix.one_apply]
  rw [hexpand] at hprod
  exact eq_neg_of_add_eq_zero_left hprod

end InverseMatrix

end TauCeti.BimoduleDerivation

namespace Bialgebra

open TauCeti

/-! ### Dual primitive functionals and their Lie algebra structure -/

section Definition

variable (R A : Type*) [CommRing R] [Ring A] [_root_.Bialgebra R A]

/-- A primitive functional in the convolution dual of an `R`-bialgebra `A`: an `R`-linear
functional `f : A →ₗ[R] R` satisfying the Leibniz rule at the counit
`f (a * b) = ε(a) * f(b) + f(a) * ε(b)`. -/
structure DualPrimitive extends A →ₗ[R] R where
  /-- A dual primitive satisfies the Leibniz rule at the counit. -/
  protected map_mul' : ∀ a b : A,
    toLinearMap (a * b) =
      Coalgebra.counit (R := R) a * toLinearMap b +
        toLinearMap a * Coalgebra.counit (R := R) b

end Definition

namespace DualPrimitive

section Basic

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Bialgebra R A]

instance : FunLike (DualPrimitive R A) A R where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact LinearMap.ext fun a ↦ congrFun h a

instance : LinearMapClass (DualPrimitive R A) R A R where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Coercion of a dual primitive to its underlying `R`-linear map preserves evaluation. -/
@[simp, grind =]
theorem coe_toLinearMap (f : DualPrimitive R A) : ⇑f.toLinearMap = f := rfl

/-- Two dual primitives are equal when they agree on every element of `A`. -/
@[ext]
theorem ext {f g : DualPrimitive R A} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- The underlying linear map projection is injective. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : DualPrimitive R A → A →ₗ[R] R) := by
  intro f g h
  exact ext fun a ↦ DFunLike.congr_fun h a

/-- The Leibniz rule at the counit for a dual primitive functional. -/
@[simp, grind =]
theorem map_mul (f : DualPrimitive R A) (a b : A) :
    f (a * b) = Coalgebra.counit (R := R) a * f b + f a * Coalgebra.counit (R := R) b :=
  f.map_mul' a b

/-- Every dual primitive vanishes at `1`. -/
@[simp, grind =]
theorem map_one (f : DualPrimitive R A) : f 1 = 0 := by
  have h := f.map_mul 1 1
  simp only [mul_one, _root_.Bialgebra.counit_one, one_mul] at h
  exact (add_left_cancel (a := f 1) (by simpa [add_zero] using h.symm)).symm

/-- Every dual primitive vanishes on the image of `algebraMap R A`. -/
@[simp, grind =]
theorem map_algebraMap (f : DualPrimitive R A) (r : R) : f (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_zero]

/-- View a dual primitive functional as an element of the convolution dual
`WithConv (Module.Dual R A)`. -/
def toConv (f : DualPrimitive R A) : WithConv (Module.Dual R A) :=
  WithConv.toConv f.toLinearMap

/-- Definitional characterization of `DualPrimitive.toConv`. -/
theorem toConv_def (f : DualPrimitive R A) :
    f.toConv = WithConv.toConv f.toLinearMap := by
  change WithConv.toConv f.toLinearMap = _
  rfl

/-- Evaluating `f.toConv` recovers `f`. -/
@[simp, grind =]
theorem ofConv_toConv (f : DualPrimitive R A) : f.toConv.ofConv = f.toLinearMap := by
  rw [toConv_def, WithConv.ofConv_toConv]

/-- Evaluating `f.toConv` at an element recovers `f a`. -/
theorem toConv_apply (f : DualPrimitive R A) (a : A) : f.toConv a = f a := by
  rw [toConv_def]
  rfl

/-- `DualPrimitive.toConv` is injective. -/
theorem toConv_injective : Function.Injective (toConv : DualPrimitive R A → _) := by
  intro f g h
  exact toLinearMap_injective (WithConv.toConv_injective h)

/-- Composing a dual primitive with multiplication decomposes into exterior convolution products
against the convolution unit `1`. -/
theorem toConv_comp_mul' (f : DualPrimitive R A) :
    WithConv.toConv (f.toLinearMap ∘ₗ LinearMap.mul' R A) =
      WithConv.mulTensor 1 f.toConv + WithConv.mulTensor f.toConv 1 := by
  refine WithConv.ofConv_injective (TensorProduct.ext' fun a b ↦ ?_)
  simp only [WithConv.ofConv_add, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mul'_apply, WithConv.mulTensor_apply_tmul, LinearMap.convOne_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ofConv_toConv, coe_toLinearMap, map_mul]

/-- The zero dual primitive functional. -/
instance : Zero (DualPrimitive R A) where
  zero :=
    { toLinearMap := 0
      map_mul' := fun _ _ ↦ by simp }

instance : Inhabited (DualPrimitive R A) := ⟨0⟩

/-- Addition of dual primitive functionals. -/
instance : Add (DualPrimitive R A) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_mul' := fun a b ↦ by
        simp only [LinearMap.add_apply, coe_toLinearMap, map_mul]
        ring }

/-- Negation of a dual primitive functional. -/
instance : Neg (DualPrimitive R A) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_mul' := fun a b ↦ by
        simp only [LinearMap.neg_apply, coe_toLinearMap, map_mul]
        ring }

/-- Subtraction of dual primitive functionals. -/
instance : Sub (DualPrimitive R A) where
  sub f g :=
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_mul' := fun a b ↦ by
        simp only [LinearMap.sub_apply, coe_toLinearMap, map_mul]
        ring }

/-- Scalar multiplication of dual primitive functionals by `R`. -/
instance : SMul R (DualPrimitive R A) where
  smul r f :=
    { toLinearMap := r • f.toLinearMap
      map_mul' := fun a b ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, coe_toLinearMap, map_mul]
        ring }

/-- The zero dual primitive evaluates to `0`. -/
@[simp, grind =]
theorem coe_zero : ⇑(0 : DualPrimitive R A) = 0 := rfl

/-- Pointwise evaluation of `0 : DualPrimitive R A`. -/
@[simp, grind =]
theorem zero_apply (a : A) : (0 : DualPrimitive R A) a = 0 := rfl

/-- Underlying linear map of `0 : DualPrimitive R A`. -/
@[simp, grind =]
theorem toLinearMap_zero : (0 : DualPrimitive R A).toLinearMap = 0 := rfl

/-- `toConv` sends `0` to `0`. -/
@[simp, grind =]
theorem toConv_zero : (0 : DualPrimitive R A).toConv = 0 := by
  rw [toConv_def, toLinearMap_zero, WithConv.toConv_zero]

/-- Addition of dual primitives is pointwise. -/
@[simp, grind =]
theorem coe_add (f g : DualPrimitive R A) : ⇑(f + g) = ⇑f + ⇑g := rfl

/-- Pointwise evaluation of `f + g`. -/
@[simp, grind =]
theorem add_apply (f g : DualPrimitive R A) (a : A) : (f + g) a = f a + g a := rfl

/-- Underlying linear map of `f + g`. -/
@[simp, grind =]
theorem toLinearMap_add (f g : DualPrimitive R A) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

/-- `toConv` preserves addition. -/
@[simp, grind =]
theorem toConv_add (f g : DualPrimitive R A) : (f + g).toConv = f.toConv + g.toConv := by
  rw [toConv_def, toConv_def, toConv_def, toLinearMap_add, WithConv.toConv_add]

/-- Negation of dual primitives is pointwise. -/
@[simp, grind =]
theorem coe_neg (f : DualPrimitive R A) : ⇑(-f) = -⇑f := rfl

/-- Pointwise evaluation of `-f`. -/
@[simp, grind =]
theorem neg_apply (f : DualPrimitive R A) (a : A) : (-f) a = -f a := rfl

/-- Underlying linear map of `-f`. -/
@[simp, grind =]
theorem toLinearMap_neg (f : DualPrimitive R A) : (-f).toLinearMap = -f.toLinearMap := rfl

/-- `toConv` preserves negation. -/
@[simp, grind =]
theorem toConv_neg (f : DualPrimitive R A) : (-f).toConv = -f.toConv := by
  rw [toConv_def, toConv_def, toLinearMap_neg, WithConv.toConv_neg]

/-- Subtraction of dual primitives is pointwise. -/
@[simp, grind =]
theorem coe_sub (f g : DualPrimitive R A) : ⇑(f - g) = ⇑f - ⇑g := rfl

/-- Pointwise evaluation of `f - g`. -/
@[simp, grind =]
theorem sub_apply (f g : DualPrimitive R A) (a : A) : (f - g) a = f a - g a := rfl

/-- Underlying linear map of `f - g`. -/
@[simp, grind =]
theorem toLinearMap_sub (f g : DualPrimitive R A) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

/-- `toConv` preserves subtraction. -/
@[simp, grind =]
theorem toConv_sub (f g : DualPrimitive R A) : (f - g).toConv = f.toConv - g.toConv := by
  rw [toConv_def, toConv_def, toConv_def, toLinearMap_sub, WithConv.toConv_sub]

/-- Scalar multiplication on dual primitives is pointwise. -/
@[simp, grind =]
theorem coe_smul (r : R) (f : DualPrimitive R A) : ⇑(r • f) = r • ⇑f := rfl

/-- Pointwise evaluation of `r • f`. -/
@[simp, grind =]
theorem smul_apply (r : R) (f : DualPrimitive R A) (a : A) : (r • f) a = r * f a := rfl

/-- Underlying linear map of `r • f`. -/
@[simp, grind =]
theorem toLinearMap_smul (r : R) (f : DualPrimitive R A) :
    (r • f).toLinearMap = r • f.toLinearMap := rfl

/-- `toConv` preserves scalar multiplication. -/
@[simp, grind =]
theorem toConv_smul (r : R) (f : DualPrimitive R A) : (r • f).toConv = r • f.toConv := by
  rw [toConv_def, toConv_def, toLinearMap_smul, WithConv.toConv_smul]

/-- `DualPrimitive R A` is an additive commutative group under pointwise operations. -/
instance : AddCommGroup (DualPrimitive R A) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- `DualPrimitive R A` is an `R`-module under pointwise scalar multiplication. -/
instance : Module R (DualPrimitive R A) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

/-- Expanding a convolution product of two dual primitives on a product in `A` isolates the
symmetric cross term `f(a) g(b) + g(a) f(b)`. -/
private lemma convMul_comp_mul' (f g : DualPrimitive R A) :
    WithConv.toConv ((f.toConv * g.toConv).ofConv ∘ₗ LinearMap.mul' R A) =
      WithConv.mulTensor 1 (f.toConv * g.toConv) +
        WithConv.mulTensor (f.toConv * g.toConv) 1 +
        (WithConv.mulTensor f.toConv g.toConv + WithConv.mulTensor g.toConv f.toConv) := by
  have h := LinearMap.convMul_comp_coalgHom_distrib f.toConv g.toConv
    (_root_.Bialgebra.mulCoalgHom R A)
  rw [show (_root_.Bialgebra.mulCoalgHom R A).toLinearMap = LinearMap.mul' R A from rfl] at h
  rw [h, WithConv.toConv_ofConv, ofConv_toConv, ofConv_toConv, toConv_comp_mul', toConv_comp_mul',
    add_mul, mul_add, mul_add, WithConv.mulTensor_convMul, WithConv.mulTensor_convMul,
    WithConv.mulTensor_convMul, WithConv.mulTensor_convMul]
  simp only [one_mul, mul_one]
  abel

private lemma convMul_apply_mul (f g : DualPrimitive R A) (a b : A) :
    (f.toConv * g.toConv) (a * b) =
      Coalgebra.counit (R := R) a * (f.toConv * g.toConv) b +
        (f.toConv * g.toConv) a * Coalgebra.counit (R := R) b +
        (f a * g b + g a * f b) := by
  have h := congrArg (fun F ↦ F.ofConv (a ⊗ₜ[R] b)) (convMul_comp_mul' f g)
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply, WithConv.ofConv_add,
    LinearMap.add_apply, WithConv.mulTensor_apply_tmul, LinearMap.convOne_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ofConv_toConv, coe_toLinearMap] using h

/-- The Lie bracket on `DualPrimitive R A` is the commutator of the convolution product. -/
noncomputable instance : Bracket (DualPrimitive R A) (DualPrimitive R A) where
  bracket f g :=
    { toLinearMap := (f.toConv * g.toConv - g.toConv * f.toConv).ofConv
      map_mul' := fun a b ↦ by
        simp only [WithConv.ofConv_sub, LinearMap.sub_apply]
        change (f.toConv * g.toConv) (a * b) - (g.toConv * f.toConv) (a * b) = _
        rw [convMul_apply_mul f g a b, convMul_apply_mul g f a b]
        ring }

/-- The convolution image of a bracket is the convolution commutator. -/
@[simp, grind =]
theorem toConv_bracket (f g : DualPrimitive R A) :
    ⁅f, g⁆.toConv = f.toConv * g.toConv - g.toConv * f.toConv := by
  rw [toConv_def]
  change WithConv.toConv (f.toConv * g.toConv - g.toConv * f.toConv).ofConv = _
  exact WithConv.toConv_ofConv _

/-- Underlying linear map of a bracket in `DualPrimitive R A`. -/
@[simp, grind =]
theorem toLinearMap_bracket (f g : DualPrimitive R A) :
    ⁅f, g⁆.toLinearMap = (f.toConv * g.toConv - g.toConv * f.toConv).ofConv := by
  rw [← ofConv_toConv, toConv_bracket]

/-- Pointwise evaluation of the Lie bracket in `DualPrimitive R A`. -/
@[simp, grind =]
theorem bracket_apply (f g : DualPrimitive R A) (a : A) :
    ⁅f, g⁆ a = (f.toConv * g.toConv) a - (g.toConv * f.toConv) a := by
  rw [← coe_toLinearMap, toLinearMap_bracket, WithConv.ofConv_sub, LinearMap.sub_apply]

/-- `DualPrimitive R A` is a Lie ring under the convolution commutator. -/
noncomputable instance : LieRing (DualPrimitive R A) where
  add_lie f g h := toConv_injective <| by
    let _ : LieRing (WithConv (Module.Dual R A)) := LieRing.ofAssociativeRing
    simpa only [toConv_bracket, toConv_add, LieRing.of_associative_ring_bracket] using
      add_lie f.toConv g.toConv h.toConv
  lie_add f g h := toConv_injective <| by
    let _ : LieRing (WithConv (Module.Dual R A)) := LieRing.ofAssociativeRing
    simpa only [toConv_bracket, toConv_add, LieRing.of_associative_ring_bracket] using
      lie_add f.toConv g.toConv h.toConv
  lie_self f := toConv_injective <| by
    simp only [toConv_bracket, toConv_zero, sub_self]
  leibniz_lie f g h := toConv_injective <| by
    let _ : LieRing (WithConv (Module.Dual R A)) := LieRing.ofAssociativeRing
    simpa only [toConv_bracket, toConv_add, LieRing.of_associative_ring_bracket] using
      leibniz_lie f.toConv g.toConv h.toConv

/-- `DualPrimitive R A` is an `R`-Lie algebra under the convolution commutator. -/
noncomputable instance : LieAlgebra R (DualPrimitive R A) where
  lie_smul r f g := toConv_injective <| by
    simp only [toConv_bracket, toConv_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- For a cocommutative bialgebra, the Lie algebra `DualPrimitive R A` is abelian. -/
instance [Coalgebra.IsCocomm R A] : IsLieAbelian (DualPrimitive R A) where
  trivial f g := toConv_injective <| by
    rw [toConv_bracket, toConv_zero, mul_comm, sub_self]

end Basic

/-! ### Functorial pullback along bialgebra morphisms -/

section Functoriality

variable {R A B C : Type*} [CommRing R] [Ring A] [_root_.Bialgebra R A]
variable [Ring B] [_root_.Bialgebra R B] [Ring C] [_root_.Bialgebra R C]

/-- Pullback of a dual primitive along a bialgebra morphism `π : A →ₐc[R] B`, as a morphism of
`R`-Lie algebras `DualPrimitive R B →ₗ⁅R⁆ DualPrimitive R A`. -/
noncomputable def comap (π : A →ₐc[R] B) :
    DualPrimitive R B →ₗ⁅R⁆ DualPrimitive R A where
  toFun f :=
    { toLinearMap := f.toLinearMap ∘ₗ (π : A →ₗ[R] B)
      map_mul' := fun a b ↦ by
        have hε (x : A) : Coalgebra.counit (R := R) (π x) = Coalgebra.counit (R := R) x :=
          DFunLike.congr_fun (BialgHom.counitAlgHom_comp π) x
        change f (π (a * b)) =
          Coalgebra.counit (R := R) a * f (π b) + f (π a) * Coalgebra.counit (R := R) b
        rw [_root_.map_mul, f.map_mul, hε, hε] }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  map_lie' {f g} := toConv_injective <| by
    change π.toCoalgHom.convPrecomp (f.toConv * g.toConv - g.toConv * f.toConv) =
      π.toCoalgHom.convPrecomp f.toConv * π.toCoalgHom.convPrecomp g.toConv -
        π.toCoalgHom.convPrecomp g.toConv * π.toCoalgHom.convPrecomp f.toConv
    rw [map_sub, _root_.map_mul, _root_.map_mul]

/-- Evaluating `comap π f` at `a` applies `f` to `π a`. -/
@[simp, grind =]
theorem comap_apply (π : A →ₐc[R] B) (f : DualPrimitive R B) (a : A) :
    comap π f a = f (π a) := by
  change (f.toLinearMap ∘ₗ (π : A →ₗ[R] B)) a = f (π a)
  rfl

/-- Underlying convolution functional of `comap π f`. -/
@[simp, grind =]
theorem toConv_comap (π : A →ₐc[R] B) (f : DualPrimitive R B) :
    (comap π f).toConv = π.toCoalgHom.convPrecomp f.toConv := by
  apply WithConv.ofConv_injective
  ext a
  simp [comap_apply, BialgHom.toCoalgHom_apply]

/-- Pulling back along the identity bialgebra morphism is the identity Lie algebra morphism. -/
@[simp]
theorem comap_id : comap (BialgHom.id R A) = LieHom.id (R := R) (L₁ := DualPrimitive R A) := by
  ext f a
  simp

/-- Pullback along a composition of bialgebra morphisms is contravariant. -/
@[simp]
theorem comap_comp (ψ : B →ₐc[R] C) (π : A →ₐc[R] B) :
    comap (ψ.comp π) = (comap π).comp (comap ψ) := by
  ext f a
  simp

end Functoriality

/-! ### Left derivation action of `DualPrimitive R A` on `A` -/

section DerivationAction

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Bialgebra R A]

/-- **Leibniz rule for the convolution action on `A`.** For any dual primitive `f`, the left action
`a ↦ a_{(1)} f(a_{(2)})` is an `R`-linear derivation of `A` (without assuming `A` is commutative).
-/
theorem convolutionAction_mul (f : DualPrimitive R A) (a b : A) :
    Comodule.convolutionAction (R := R) (C := A) (M := A) f.toConv (a * b) =
      a * Comodule.convolutionAction (R := R) (C := A) (M := A) f.toConv b +
        Comodule.convolutionAction (R := R) (C := A) (M := A) f.toConv a * b := by
  rw [Comodule.convolutionAction_apply, Comodule.convolutionAction_apply,
    Comodule.convolutionAction_apply, Comodule.instSelf_coact, _root_.Bialgebra.comul_mul,
    ofConv_toConv]
  have hsplit : ∀ x y : A,
      f.toLinearMap (x * y) =
        Coalgebra.counit (R := R) x * f.toLinearMap y +
          f.toLinearMap x * Coalgebra.counit (R := R) y := f.map_mul
  rw [LinearMap.tensorComponent_mul hsplit]
  simp only [← Comodule.instSelf_coact, ← Comodule.coactComponent_apply,
    Comodule.coactComponent_counit, LinearMap.id_apply]

/-- The left action of a dual primitive `f` on `A`, bundled as a `TauCeti.BimoduleDerivation R A A`.
-/
noncomputable def toBimoduleDerivation (f : DualPrimitive R A) :
    BimoduleDerivation R A A where
  toLinearMap := Comodule.convolutionAction (R := R) (C := A) (M := A) f.toConv
  map_one_eq_zero' := by
    simp [Comodule.convolutionAction_apply, _root_.Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
  leibniz' a b := by
    simpa [smul_eq_mul, MulOpposite.smul_eq_mul_unop] using convolutionAction_mul f a b

/-- Definitional characterization of `toBimoduleDerivation`. -/
theorem toBimoduleDerivation_eq_convolutionAction (f : DualPrimitive R A) :
    f.toBimoduleDerivation.toLinearMap =
      Comodule.convolutionAction (R := R) (C := A) (M := A) f.toConv := by
  change Comodule.convolutionAction (R := R) (C := A) (M := A) f.toConv = _
  rfl

/-- Evaluation of `f.toBimoduleDerivation` agrees with `Comodule.convolutionAction f.toConv`. -/
@[simp, grind =]
theorem toBimoduleDerivation_apply (f : DualPrimitive R A) (a : A) :
    f.toBimoduleDerivation a =
      Comodule.convolutionAction (R := R) (C := A) (M := A) f.toConv a := by
  rw [← BimoduleDerivation.coe_toLinearMap, toBimoduleDerivation_eq_convolutionAction]

/-- **Action of a dual primitive derivation on matrix coefficients.** For a finite basis `b` of a
right `A`-comodule `V` with coefficient matrix `v`, `f.toBimoduleDerivation (v i j)` equals
`∑ k, f (v k j) • v i k`. -/
theorem toBimoduleDerivation_coefficientMatrix {V ι : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R A V] [Fintype ι] (f : DualPrimitive R A) (b : Module.Basis ι R V) (i j : ι) :
    f.toBimoduleDerivation (Comodule.coefficientMatrix (C := A) b i j) =
      ∑ k, f (Comodule.coefficientMatrix (C := A) b k j) •
        Comodule.coefficientMatrix (C := A) b i k := by
  rw [toBimoduleDerivation_apply, Comodule.convolutionAction_apply, Comodule.instSelf_coact,
    Comodule.comul_coefficientMatrix_eq_sum, map_sum]
  simp only [LinearMap.tensorComponent_tmul, ofConv_toConv, coe_toLinearMap]

/-- Algebra-multiplication form of `toBimoduleDerivation_coefficientMatrix`:
`f.toBimoduleDerivation (v i j) = ∑ k, v i k * algebraMap R A (f (v k j))`. -/
theorem toBimoduleDerivation_coefficientMatrix_eq_sum_mul {V ι : Type*} [AddCommMonoid V]
    [Module R V] [Comodule R A V] [Fintype ι] (f : DualPrimitive R A) (b : Module.Basis ι R V)
    (i j : ι) :
    f.toBimoduleDerivation (Comodule.coefficientMatrix (C := A) b i j) =
      ∑ k, Comodule.coefficientMatrix (C := A) b i k *
        algebraMap R A (f (Comodule.coefficientMatrix (C := A) b k j)) := by
  rw [toBimoduleDerivation_coefficientMatrix]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, Algebra.commutes]

end DerivationAction

/-! ### Left Lie algebra representation on right comodules -/

section ComoduleAction

variable (R A V : Type*) [CommRing R] [Ring A] [_root_.Bialgebra R A]
variable [AddCommGroup V] [Module R V] [Comodule R A V]

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The left Lie algebra representation of `DualPrimitive R A` on any right `A`-comodule `V`,
sending `f` to contraction of the coaction `Comodule.convolutionAction f.toConv`. -/
noncomputable def comoduleAction : DualPrimitive R A →ₗ⁅R⁆ Module.End R V where
  toFun f := Comodule.convolutionAction (R := R) (C := A) (M := V) f.toConv
  map_add' f g := by simp [toConv_add]
  map_smul' r f := by simp [toConv_smul]
  map_lie' {f g} := by
    rw [toConv_bracket, map_sub, _root_.map_mul, _root_.map_mul,
      LieRing.of_associative_ring_bracket]

end

variable {R A V}

/-- Evaluating `comoduleAction R A V f` on a vector `v` contracts the coaction against `f`. -/
@[simp, grind =]
theorem comoduleAction_apply (f : DualPrimitive R A) (v : V) :
    comoduleAction R A V f v =
      Comodule.convolutionAction (R := R) (C := A) (M := V) f.toConv v := by
  change Comodule.convolutionAction (R := R) (C := A) (M := V) f.toConv v = _
  rfl

/-- Corestricting a right `A`-comodule along a bialgebra morphism `π : A →ₐc[R] B` intertwines
`comoduleAction` with `DualPrimitive.comap π`. -/
theorem comoduleAction_corestrict {B : Type*} [Ring B] [_root_.Bialgebra R B]
    (π : A →ₐc[R] B) (f : DualPrimitive R B) :
    let : Comodule R B V := Comodule.Corestrict π.toCoalgHom
    comoduleAction R B V f = comoduleAction R A V (comap π f) := by
  let : Comodule R B V := Comodule.Corestrict π.toCoalgHom
  ext v
  simp only [comoduleAction_apply, Comodule.convolutionAction_apply,
    Comodule.corestrict_coact_apply, LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

/-- In a finite basis `b` of a right `A`-comodule `V`, the matrix of `comoduleAction R A V f` is
obtained by applying `f` entrywise to the coefficient matrix `Comodule.coefficientMatrix b`. -/
theorem toMatrix_comoduleAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) (f : DualPrimitive R A) (i j : ι) :
    LinearMap.toMatrix b b (comoduleAction R A V f) i j =
      f (Comodule.coefficientMatrix (C := A) b i j) := by
  rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply, comoduleAction_apply,
    Comodule.convolutionAction_apply, ← Comodule.coactComponent_apply, ofConv_toConv]
  have h := LinearMap.apply_matrixCoefficient (R := R) (C := A) (M := V)
    f.toLinearMap (b.coord i) (b j)
  rw [← Comodule.coefficientMatrix_apply] at h
  exact h.symm

end ComoduleAction

/-! ### Canonical Lie equivalence for commutative bialgebras -/

section Commutative

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

/-- Forward map from `DualPrimitive R H` to counit-valued derivations
`Derivation R H (Bialgebra.CounitAlgebra R H R)`. -/
private noncomputable def toCounitDerivation (f : DualPrimitive R H) :
    Derivation R H (Bialgebra.CounitAlgebra R H R) :=
  Derivation.mk'
    ((Bialgebra.CounitAlgebra.algEquivSelf R H R).symm.toLinearMap ∘ₗ f.toLinearMap)
    fun a b ↦ by
      apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
        coe_toLinearMap, AlgEquiv.apply_symm_apply, map_add,
        Bialgebra.CounitAlgebra.algEquivSelf_smul, Algebra.algebraMap_self, RingHom.id_apply,
        f.map_mul]
      ring

private lemma algEquivSelf_toCounitDerivation_apply (f : DualPrimitive R H) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H R (toCounitDerivation f a) = f a := by
  change Bialgebra.CounitAlgebra.algEquivSelf R H R
    ((Bialgebra.CounitAlgebra.algEquivSelf R H R).symm (f a)) = f a
  exact (Bialgebra.CounitAlgebra.algEquivSelf R H R).apply_symm_apply (f a)

/-- Inverse map from `Derivation R H (Bialgebra.CounitAlgebra R H R)` to `DualPrimitive R H`. -/
private noncomputable def ofCounitDerivation
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) : DualPrimitive R H where
  toLinearMap := (Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap
  map_mul' a b := by
    have h := Bialgebra.CounitAlgebra.algEquivSelf_comp_apply_mul d a b
    rw [h, add_comm]

/-- For a commutative bialgebra `H`, `DualPrimitive R H` is canonically isomorphic as an `R`-Lie
algebra to the tangent Lie algebra `Derivation R H (Bialgebra.CounitAlgebra R H R)`. -/
noncomputable def equivCounitDerivation :
    DualPrimitive R H ≃ₗ⁅R⁆ Derivation R H (Bialgebra.CounitAlgebra R H R) where
  toFun := toCounitDerivation
  invFun := ofCounitDerivation
  left_inv f := ext fun a ↦ algEquivSelf_toCounitDerivation_apply f a
  right_inv d := Derivation.ext fun a ↦ by
    change (Bialgebra.CounitAlgebra.algEquivSelf R H R).symm
      (Bialgebra.CounitAlgebra.algEquivSelf R H R (d a)) = d a
    exact (Bialgebra.CounitAlgebra.algEquivSelf R H R).symm_apply_apply (d a)
  map_add' f g := Derivation.ext fun a ↦ by
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
    rw [algEquivSelf_toCounitDerivation_apply, add_apply, _root_.add_apply, map_add,
      algEquivSelf_toCounitDerivation_apply, algEquivSelf_toCounitDerivation_apply]
  map_smul' r f := Derivation.ext fun a ↦ by
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
    rw [algEquivSelf_toCounitDerivation_apply, RingHom.id_apply,
      algEquivSelf_derivation_smul_apply, algEquivSelf_toCounitDerivation_apply, smul_apply]
  map_lie' {f g} := Derivation.ext fun a ↦ by
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
    let e := (Bialgebra.CounitAlgebra.algEquivSelf R H R).toAlgHom
    have hcomp (u : DualPrimitive R H) :
        e.toLinearMap ∘ₗ (toCounitDerivation u).toLinearMap = u.toLinearMap := by
      ext x
      exact algEquivSelf_toCounitDerivation_apply u x
    have h1 := DFunLike.congr_fun
      (LinearMap.algHom_comp_convMul_distrib e
        (WithConv.toConv (toCounitDerivation f).toLinearMap)
        (WithConv.toConv (toCounitDerivation g).toLinearMap)) a
    have h2 := DFunLike.congr_fun
      (LinearMap.algHom_comp_convMul_distrib e
        (WithConv.toConv (toCounitDerivation g).toLinearMap)
        (WithConv.toConv (toCounitDerivation f).toLinearMap)) a
    simp only [hcomp] at h1 h2
    rw [algEquivSelf_toCounitDerivation_apply, bracket_apply]
    have hbr := congrArg (Bialgebra.CounitAlgebra.algEquivSelf R H R)
      (DFunLike.congr_fun
        (Derivation.coe_bracket (toCounitDerivation f) (toCounitDerivation g)) a)
    simp only [Derivation.coeFn_coe, LinearMap.sub_apply, map_sub] at hbr
    rw [hbr]
    change (f.toConv * g.toConv).ofConv a - (g.toConv * f.toConv).ofConv a =
      (e.toLinearMap ∘ₗ (WithConv.toConv (toCounitDerivation f).toLinearMap *
        WithConv.toConv (toCounitDerivation g).toLinearMap).ofConv) a -
      (e.toLinearMap ∘ₗ (WithConv.toConv (toCounitDerivation g).toLinearMap *
        WithConv.toConv (toCounitDerivation f).toLinearMap).ofConv) a
    rw [h1, h2]
    rfl

/-- Evaluating `equivCounitDerivation f` after identifying the counit algebra with `R` recovers
`f`. -/
theorem algEquivSelf_equivCounitDerivation_apply (f : DualPrimitive R H) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H R (equivCounitDerivation f a) = f a :=
  algEquivSelf_toCounitDerivation_apply f a

/-- Evaluating `equivCounitDerivation.symm d` applies `algEquivSelf` to `d a`. -/
@[simp, grind =]
theorem equivCounitDerivation_symm_apply
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (a : H) :
    (equivCounitDerivation (R := R) (H := H)).symm d a =
      Bialgebra.CounitAlgebra.algEquivSelf R H R (d a) := by
  change (ofCounitDerivation d) a = _
  rfl

/-- Over a commutative bialgebra `H`, `comoduleAction` agrees with `TauCeti.Comodule.differential`
across `equivCounitDerivation`. -/
theorem comoduleAction_eq_differential {V : Type*} [AddCommGroup V] [Module R V] [Comodule R H V]
    (f : DualPrimitive R H) :
    comoduleAction R H V f =
      Comodule.differential (R := R) (H := H) (M := V) (equivCounitDerivation f) := by
  ext v
  have hlin :
      ((Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ
          (equivCounitDerivation f).toLinearMap) = f.toLinearMap := by
    ext a
    exact algEquivSelf_equivCounitDerivation_apply f a
  simp only [comoduleAction_apply, Comodule.convolutionAction_apply, Comodule.differential_apply,
    ofConv_toConv, hlin]

end Commutative

/-! ### Concrete nontriviality witness -/

section NontrivialWitness

/-- The degree-weighted functional on `MonoidAlgebra ℚ (Multiplicative ℤ)` sending the basis
element `single (Multiplicative.ofAdd n) q` to `q * (n : ℚ)` is a nonzero dual primitive. -/
noncomputable def monoidAlgebraIntDegreePrimitive :
    DualPrimitive ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) where
  toLinearMap :=
    (Finsupp.linearCombination ℚ fun g : Multiplicative ℤ ↦ ((Multiplicative.toAdd g : ℤ) : ℚ)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv (R := ℚ) (S := ℚ) (M := Multiplicative ℤ)).toLinearMap
  map_mul' a b := by
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      induction b using MonoidAlgebra.induction_on with
      | of h =>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
          MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
          Finsupp.linearCombination_single, smul_eq_mul, one_mul, toAdd_mul, Int.cast_add,
          MonoidAlgebra.counit_single, _root_.Bialgebra.counit_one]
        ring
      | add x y hx hy =>
        simp only [mul_add, map_add, hx, hy]
        ring
      | smul r x hx =>
        simp only [mul_smul_comm, map_smul, smul_eq_mul, hx]
        ring
    | add x y hx hy =>
      simp only [add_mul, map_add, hx, hy]
      ring
    | smul r x hx =>
      simp only [smul_mul_assoc, map_smul, smul_eq_mul, hx]
      ring

/-- Evaluating `monoidAlgebraIntDegreePrimitive` on a single monomial. -/
@[simp, grind =]
theorem monoidAlgebraIntDegreePrimitive_single (g : Multiplicative ℤ) (q : ℚ) :
    monoidAlgebraIntDegreePrimitive (MonoidAlgebra.single g q) =
      q * ((Multiplicative.toAdd g : ℤ) : ℚ) := by
  change (Finsupp.linearCombination ℚ fun g : Multiplicative ℤ ↦ ((Multiplicative.toAdd g : ℤ) : ℚ))
      (MonoidAlgebra.coeffLinearEquiv (R := ℚ) (MonoidAlgebra.single g q)) = _
  simp only [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul]

/-- `DualPrimitive ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))` is nontrivial. -/
instance instNontrivialMonoidAlgebraRatMultiplicativeInt :
    Nontrivial (DualPrimitive ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))) := by
  refine ⟨⟨monoidAlgebraIntDegreePrimitive, 0, ?_⟩⟩
  intro h
  have h1 := DFunLike.congr_fun h (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)
  simp only [monoidAlgebraIntDegreePrimitive_single, toAdd_ofAdd, Int.cast_one, mul_one,
    zero_apply] at h1
  exact one_ne_zero h1

end NontrivialWitness

end DualPrimitive

end Bialgebra
