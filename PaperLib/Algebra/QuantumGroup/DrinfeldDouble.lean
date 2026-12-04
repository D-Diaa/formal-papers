module

public import PaperLib.Algebra.HopfAlgebra.HopfPairing

import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# The Drinfeld Quantum Double `HopfAlgebra.DrinfeldDouble`

Given a skew-Hopf pairing `P : HopfAlgebra.HopfPairing R H K` over a commutative semiring `R`,
where `H` is an `R`-Hopf algebra with bijective antipode `hSH` and `K` is an `R`-bialgebra, we
construct Drinfeld's quantum double `HopfAlgebra.DrinfeldDouble P hSH` and its associative unital
multiplication.

Multiplication twists the tensor factors `H ⊗[R] K` by the pairing via
`(1 ⊗ b)(a ⊗ 1) = ∑ P(S_H⁻¹ a₍₁₎, b₍₁₎) P(a₍₃₎, b₍₃₎) • (a₍₂₎ ⊗ b₍₂₎)` (`swapMul`). The
coalgebra, bialgebra, Hopf algebra, and canonical embedding structures live in
`PaperLib.Algebra.QuantumGroup.DrinfeldDoubleHopf`.

## Main declarations

- `HopfAlgebra.DrinfeldDouble`, `HopfAlgebra.DrinfeldDouble.equiv`, `toTensorLinearEquiv`, `tmul`:
  carrier type and `R`-linear isomorphism with `H ⊗[R] K`.
- `swapMul`, `mulLeftH`, `mulRightK`, `mulTensor`, `swapMul_repr`, `mulTensor_assoc`,
  `instSemiring`, `instAlgebra`, `instRing`: twisted multiplication and associative unital
  algebra/ring instances.
-/

public section

open Coalgebra Bialgebra TensorProduct WithConv

namespace HopfAlgebra

/-- Drinfeld's quantum double `D(H, K; P)` of two `R`-bialgebras `H` and `K` paired by a
skew-Hopf pairing `P`, with `H` a Hopf algebra possessing a bijective antipode `hSH`. As an
`R`-coalgebra, `DrinfeldDouble P hSH` is isomorphic to `H ⊗[R] K`, while multiplication twists the
factors via `(1 ⊗ b)(a ⊗ 1) = ∑ P(S_H⁻¹ a₍₁₎, b₍₁₎) P(a₍₃₎, b₍₃₎) • (a₍₂₎ ⊗ b₍₂₎)`. -/
@[ext]
structure DrinfeldDouble {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [Semiring K] [Bialgebra R K] (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) where
  /-- Wraps a tensor in `H ⊗[R] K` into `DrinfeldDouble P hSH`. -/
  ofTensor ::
  /-- Underlying tensor in `H ⊗[R] K`. -/
  toTensor : H ⊗[R] K

namespace DrinfeldDouble

section BasicWrapper

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [Bialgebra R K] {P : HopfPairing R H K} {hSH : Function.Bijective (antipode R : H →ₗ[R] H)}

/-- Canonical bijection `DrinfeldDouble P hSH ≃ H ⊗[R] K`. -/
def equiv (P : HopfPairing R H K) (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    DrinfeldDouble P hSH ≃ H ⊗[R] K :=
  ⟨toTensor, ofTensor, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `DrinfeldDouble.equiv`. -/
@[simp, grind =]
theorem equiv_apply (x : DrinfeldDouble P hSH) : equiv P hSH x = x.toTensor := by rfl

/-- Inverse evaluation of `DrinfeldDouble.equiv`. -/
@[simp, grind =]
theorem equiv_symm_apply (t : H ⊗[R] K) : (equiv P hSH).symm t = ofTensor t := by rfl

/-- Unwrapping `ofTensor` recovers the underlying tensor. -/
@[simp]
theorem toTensor_ofTensor (t : H ⊗[R] K) :
    (ofTensor t : DrinfeldDouble P hSH).toTensor = t := by rfl

/-- Wrapping `toTensor` recovers the original double element. -/
@[simp, grind =]
theorem ofTensor_toTensor (x : DrinfeldDouble P hSH) : ofTensor x.toTensor = x := by cases x; rfl

private lemma toTensor_injective : Function.Injective (@toTensor R H K _ _ _ _ _ P hSH) :=
  (equiv P hSH).injective

/-- Two elements of `DrinfeldDouble P hSH` are equal iff their underlying tensors are equal. -/
@[simp, grind =]
theorem toTensor_inj {x y : DrinfeldDouble P hSH} : x.toTensor = y.toTensor ↔ x = y :=
  toTensor_injective.eq_iff

/-- Pure tensor `a ⋈ b = (a ⊗ 1)(1 ⊗ b)` in `DrinfeldDouble P hSH`. -/
def tmul (a : H) (b : K) : DrinfeldDouble P hSH := ⟨a ⊗ₜ[R] b⟩

/-- Definitional unfolding of `DrinfeldDouble.tmul`. -/
theorem tmul_def (a : H) (b : K) : (tmul a b : DrinfeldDouble P hSH) = ⟨a ⊗ₜ[R] b⟩ := by rfl

/-- Underlying tensor of `tmul a b` is `a ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem toTensor_tmul (a : H) (b : K) :
    (tmul a b : DrinfeldDouble P hSH).toTensor = a ⊗ₜ[R] b := by rfl

/-- `DrinfeldDouble P hSH` is inhabited by `0`. -/
instance instInhabited : Inhabited (DrinfeldDouble P hSH) := ⟨⟨0⟩⟩

/-- `DrinfeldDouble P hSH` inherits nontriviality from `H ⊗[R] K`. -/
instance instNontrivial [Nontrivial (H ⊗[R] K)] : Nontrivial (DrinfeldDouble P hSH) :=
  (equiv P hSH).nontrivial

/-- `AddCommMonoid` structure on `DrinfeldDouble P hSH`. -/
instance instAddCommMonoid : AddCommMonoid (DrinfeldDouble P hSH) where
  zero := ⟨0⟩; add x y := ⟨x.toTensor + y.toTensor⟩; nsmul n x := ⟨n • x.toTensor⟩
  add_assoc x y z := DrinfeldDouble.ext (add_assoc x.toTensor y.toTensor z.toTensor)
  zero_add x := DrinfeldDouble.ext (zero_add x.toTensor)
  add_zero x := DrinfeldDouble.ext (add_zero x.toTensor)
  nsmul_zero x := DrinfeldDouble.ext (zero_nsmul x.toTensor)
  nsmul_succ n x := DrinfeldDouble.ext (succ_nsmul x.toTensor n)
  add_comm x y := DrinfeldDouble.ext (add_comm x.toTensor y.toTensor)

/-- Underlying tensor of `0 : DrinfeldDouble P hSH` is `0`. -/
@[simp, grind =]
theorem toTensor_zero : (0 : DrinfeldDouble P hSH).toTensor = 0 := by rfl

/-- Underlying tensor of `x + y` in `DrinfeldDouble P hSH`. -/
@[simp, grind =]
theorem toTensor_add (x y : DrinfeldDouble P hSH) :
    (x + y).toTensor = x.toTensor + y.toTensor := by rfl

/-- Underlying tensor of a finite sum in `DrinfeldDouble P hSH`. -/
@[simp, grind =]
theorem toTensor_sum {ι : Type*} (s : Finset ι) (f : ι → DrinfeldDouble P hSH) :
    (∑ i ∈ s, f i).toTensor = ∑ i ∈ s, (f i).toTensor :=
  map_sum ({ toFun := toTensor, map_zero' := (by rfl), map_add' := fun _ _ ↦ (by rfl) } :
    DrinfeldDouble P hSH →+ H ⊗[R] K) f s

/-- `R`-module structure on `DrinfeldDouble P hSH`. -/
instance instModule : Module R (DrinfeldDouble P hSH) where
  smul r x := ⟨r • x.toTensor⟩; one_smul x := DrinfeldDouble.ext (one_smul R x.toTensor)
  mul_smul r s x := DrinfeldDouble.ext (mul_smul r s x.toTensor)
  smul_zero r := DrinfeldDouble.ext (smul_zero r)
  smul_add r x y := DrinfeldDouble.ext (smul_add r x.toTensor y.toTensor)
  add_smul r s x := DrinfeldDouble.ext (add_smul r s x.toTensor)
  zero_smul x := DrinfeldDouble.ext (zero_smul R x.toTensor)

/-- Underlying tensor of `r • x` in `DrinfeldDouble P hSH`. -/
@[simp, grind =]
theorem toTensor_smul (r : R) (x : DrinfeldDouble P hSH) :
    (r • x).toTensor = r • x.toTensor := by rfl

/-- Canonical `R`-linear isomorphism `DrinfeldDouble P hSH ≃ₗ[R] H ⊗[R] K`. -/
def toTensorLinearEquiv (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    DrinfeldDouble P hSH ≃ₗ[R] H ⊗[R] K where
  toFun := toTensor; invFun := ofTensor; left_inv x := by cases x; rfl
  right_inv _ := (by rfl); map_add' _ _ := (by rfl); map_smul' _ _ := by rfl

/-- Forward evaluation of `DrinfeldDouble.toTensorLinearEquiv`. -/
@[simp, grind =]
theorem toTensorLinearEquiv_apply (x : DrinfeldDouble P hSH) :
    toTensorLinearEquiv P hSH x = x.toTensor := by rfl

/-- Inverse evaluation of `DrinfeldDouble.toTensorLinearEquiv`. -/
@[simp, grind =]
theorem toTensorLinearEquiv_symm_apply (t : H ⊗[R] K) :
    (toTensorLinearEquiv P hSH).symm t = ofTensor t := by rfl

/-- Left additivity of `DrinfeldDouble.tmul`. -/
@[simp, grind =]
theorem tmul_add_left (a₁ a₂ : H) (b : K) :
    (tmul (a₁ + a₂) b : DrinfeldDouble P hSH) = tmul a₁ b + tmul a₂ b :=
  DrinfeldDouble.ext (_root_.TensorProduct.add_tmul a₁ a₂ b)

/-- Right additivity of `DrinfeldDouble.tmul`. -/
@[simp, grind =]
theorem tmul_add_right (a : H) (b₁ b₂ : K) :
    (tmul a (b₁ + b₂) : DrinfeldDouble P hSH) = tmul a b₁ + tmul a b₂ :=
  DrinfeldDouble.ext (_root_.TensorProduct.tmul_add a b₁ b₂)

/-- Left zero absorption of `DrinfeldDouble.tmul`. -/
@[simp, grind =]
theorem tmul_zero_left (b : K) : (tmul 0 b : DrinfeldDouble P hSH) = 0 :=
  DrinfeldDouble.ext (by simp)

/-- Right zero absorption of `DrinfeldDouble.tmul`. -/
@[simp, grind =]
theorem tmul_zero_right (a : H) : (tmul a 0 : DrinfeldDouble P hSH) = 0 :=
  DrinfeldDouble.ext (by simp)

/-- Left scalar compatibility of `DrinfeldDouble.tmul`. -/
@[simp, grind =]
theorem smul_tmul (r : R) (a : H) (b : K) :
    (tmul (r • a) b : DrinfeldDouble P hSH) = r • tmul a b :=
  DrinfeldDouble.ext (_root_.TensorProduct.smul_tmul' r a b)

/-- Right scalar compatibility of `DrinfeldDouble.tmul`. -/
@[simp, grind =]
theorem tmul_smul (r : R) (a : H) (b : K) :
    (tmul a (r • b) : DrinfeldDouble P hSH) = r • tmul a b :=
  DrinfeldDouble.ext (_root_.TensorProduct.tmul_smul r a b)

/-- Finite sums distribute in the left factor of `DrinfeldDouble.tmul`. -/
theorem sum_tmul {ι : Type*} (s : Finset ι) (f : ι → H) (b : K) :
    (tmul (∑ i ∈ s, f i) b : DrinfeldDouble P hSH) = ∑ i ∈ s, tmul (f i) b :=
  DrinfeldDouble.ext (by simpa using _root_.TensorProduct.sum_tmul s f b)

/-- Finite sums distribute in the right factor of `DrinfeldDouble.tmul`. -/
theorem tmul_sum {ι : Type*} (a : H) (s : Finset ι) (f : ι → K) :
    (tmul a (∑ i ∈ s, f i) : DrinfeldDouble P hSH) = ∑ i ∈ s, tmul a (f i) :=
  DrinfeldDouble.ext (by simpa using _root_.TensorProduct.tmul_sum a s f)

/-- Structural induction principle for `DrinfeldDouble P hSH` along pure tensors `tmul a b`. -/
@[elab_as_elim]
theorem induction_on {motive : DrinfeldDouble P hSH → Prop} (x : DrinfeldDouble P hSH)
    (tmul : ∀ (a : H) (b : K), motive (tmul a b))
    (add : ∀ x y : DrinfeldDouble P hSH, motive x → motive y → motive (x + y)) :
    motive x := by
  cases x with | ofTensor t =>
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b => exact tmul a b
  | add u v hu hv => exact add ⟨u⟩ ⟨v⟩ hu hv

end BasicWrapper

section TensorHelpers

private lemma map_eq_lTensor_rTensor {R : Type*} [CommSemiring R] {M₁ M₂ N₁ N₂ : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    (f : M₁ →ₗ[R] N₁) (g : M₂ →ₗ[R] N₂) :
    _root_.TensorProduct.map f g = g.lTensor N₁ ∘ₗ f.rTensor M₂ :=
  _root_.TensorProduct.ext' fun _ _ ↦ rfl

private lemma lid_counit_comul {R : Type*} [CommSemiring R] {A : Type*} [AddCommMonoid A]
    [Module R A] [Coalgebra R A] :
    ((_root_.TensorProduct.lid R A).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R)).rTensor A) ∘ₗ Coalgebra.comul = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp [Coalgebra.rTensor_counit_comul]

private noncomputable def comul₃ (R : Type*) [CommSemiring R] (A : Type*) [AddCommMonoid A]
    [Module R A] [CoalgebraStruct R A] : A →ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  (Coalgebra.comul (R := R)).rTensor A ∘ₗ Coalgebra.comul

private lemma comul₃_algHom_eq {R : Type*} [CommSemiring R] {A : Type*} [Semiring A]
    [Bialgebra R A] (x y : A) :
    comul₃ R A (x * y) = comul₃ R A x * comul₃ R A y := by
  let f := (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A)).comp
    (Bialgebra.comulAlgHom R A)
  have hf : f.toLinearMap = comul₃ R A := LinearMap.ext fun z ↦ by
    change Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A) (comul z) =
      (Coalgebra.comul (R := R)).rTensor A (comul z)
    induction comul (R := R) z using _root_.TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ hu hv => simp only [map_add, hu, hv]
  simp [← hf]

private lemma comul₃_one {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Bialgebra R A] :
    comul₃ R A (1 : A) = 1 := by
  simp [comul₃, Bialgebra.comul_one, Algebra.TensorProduct.one_def]

private lemma induction_threefold {R : Type*} [CommSemiring R] {M₁ M₂ M₃ : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] {motive : (M₁ ⊗[R] M₂) ⊗[R] M₃ → Prop}
    (tmul : ∀ a b c, motive ((a ⊗ₜ[R] b) ⊗ₜ[R] c))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : (M₁ ⊗[R] M₂) ⊗[R] M₃) :
    motive x :=
  x.inductionOn (fun u c ↦ u.inductionOn (fun a b ↦ tmul a b c) fun _ _ hx hy ↦ by
    simpa only [_root_.TensorProduct.add_tmul] using add _ _ hx hy) add

private lemma ext_fourfold {R : Type*} [CommSemiring R] {M₁ M₂ M₃ M₄ N : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄] [Module R M₄]
    [AddCommMonoid N] [Module R N] {f g : (M₁ ⊗[R] M₂) ⊗[R] (M₃ ⊗[R] M₄) →ₗ[R] N}
    (h : ∀ m₁ m₂ m₃ m₄, f ((m₁ ⊗ₜ[R] m₂) ⊗ₜ[R] (m₃ ⊗ₜ[R] m₄)) =
      g ((m₁ ⊗ₜ[R] m₂) ⊗ₜ[R] (m₃ ⊗ₜ[R] m₄))) : f = g :=
  _root_.TensorProduct.ext' fun u v ↦ u.inductionOn (fun m₁ m₂ ↦ v.inductionOn (h m₁ m₂)
    fun _ _ hx hy ↦ by simp [_root_.TensorProduct.tmul_add, hx, hy])
    fun _ _ hx hy ↦ by simp [_root_.TensorProduct.add_tmul, hx, hy]

private lemma ext_one_two {R : Type*} [CommSemiring R] {M₁ M₂ M₃ N : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N] [Module R N]
    {f g : M₁ ⊗[R] (M₂ ⊗[R] M₃) →ₗ[R] N}
    (h : ∀ m₁ m₂ m₃, f (m₁ ⊗ₜ[R] (m₂ ⊗ₜ[R] m₃)) = g (m₁ ⊗ₜ[R] (m₂ ⊗ₜ[R] m₃))) : f = g :=
  _root_.TensorProduct.ext' fun m₁ v ↦ v.inductionOn (h m₁) fun _ _ hx hy ↦ by
    simp [_root_.TensorProduct.tmul_add, hx, hy]

private noncomputable def assoc4MR (R : Type*) [CommSemiring R] (A : Type*) [AddCommMonoid A]
    [Module R A] : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] ((A ⊗[R] A) ⊗[R] A) :=
  (_root_.TensorProduct.assoc R A A (A ⊗[R] A)).trans
    ((_root_.TensorProduct.assoc R A A A).symm.lTensor A)

private lemma comul4M_eq_comul4R {R : Type*} [CommSemiring R] {A : Type*} [AddCommMonoid A]
    [Module R A] [Coalgebra R A] (a : A) :
    assoc4MR R A (_root_.TensorProduct.map (Coalgebra.comul (R := R))
      (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R) a)) =
      (comul₃ R A).lTensor A (Coalgebra.comul (R := R) a) := by
  have h2 := LinearMap.congr_fun (ext_one_two fun _ _ _ ↦ by simp [assoc4MR] :
      (assoc4MR R A).toLinearMap ∘ₗ (Coalgebra.comul (R := R)).lTensor (A ⊗[R] A) ∘ₗ
        (_root_.TensorProduct.assoc R A A A).symm.toLinearMap =
      (((_root_.TensorProduct.assoc R A A A).symm.toLinearMap.comp
        ((Coalgebra.comul (R := R)).lTensor A)).lTensor A)) (comul.lTensor A (comul (R := R) a))
  have h3 : (((_root_.TensorProduct.assoc R A A A).symm.toLinearMap.comp
      ((Coalgebra.comul (R := R)).lTensor A)).lTensor A) ∘ₗ (Coalgebra.comul (R := R)).lTensor A =
      (comul₃ R A).lTensor A :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [Coalgebra.coassoc_symm_apply]; rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
  rw [LinearMap.congr_fun (map_eq_lTensor_rTensor _ _) (comul a), LinearMap.comp_apply,
    ← Coalgebra.coassoc_symm_apply, h2]; exact LinearMap.congr_fun h3 (comul a)

private lemma comul4L_eq_comul4M {R : Type*} [CommSemiring R] {A : Type*} [AddCommMonoid A]
    [Module R A] [Coalgebra R A] (a : A) :
    (_root_.TensorProduct.assoc R (A ⊗[R] A) A A)
      ((comul₃ R A).rTensor A (Coalgebra.comul (R := R) a)) =
      _root_.TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R))
        (Coalgebra.comul (R := R) a) := by
  have h2 := LinearMap.congr_fun (_root_.TensorProduct.ext_threefold fun _ _ _ ↦ by simp :
      (Coalgebra.comul (R := R)).rTensor (A ⊗[R] A) ∘ₗ
        (_root_.TensorProduct.assoc R A A A).toLinearMap =
      (_root_.TensorProduct.assoc R (A ⊗[R] A) A A).toLinearMap ∘ₗ
        ((Coalgebra.comul (R := R)).rTensor A).rTensor A) (comul.rTensor A (comul (R := R) a))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
  rw [LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      _root_.TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) =
        (Coalgebra.comul (R := R)).rTensor (A ⊗[R] A) ∘ₗ (Coalgebra.comul (R := R)).lTensor A)
      (comul a), LinearMap.comp_apply, ← Coalgebra.coassoc_apply, h2]
  congr 1; rw [← LinearMap.rTensor_comp_apply]; rfl

private noncomputable def split13 (R : Type*) [CommSemiring R] (A : Type*) [AddCommMonoid A]
    [Module R A] [CoalgebraStruct R A] :
    ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((((A ⊗[R] A) ⊗[R] A) ⊗[R] A) ⊗[R] A) :=
  (_root_.TensorProduct.assoc R ((A ⊗[R] A) ⊗[R] A) A A).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map ((Coalgebra.comul (R := R)).rTensor A) (Coalgebra.comul (R := R))

private noncomputable def split2 (R : Type*) [CommSemiring R] (A : Type*) [AddCommMonoid A]
    [Module R A] [CoalgebraStruct R A] :
    ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((((A ⊗[R] A) ⊗[R] A) ⊗[R] A) ⊗[R] A) :=
  (((_root_.TensorProduct.assoc R A A A).symm.toLinearMap.rTensor A ∘ₗ
      (_root_.TensorProduct.assoc R A (A ⊗[R] A) A).symm.toLinearMap).rTensor A) ∘ₗ
    ((comul₃ R A).lTensor A).rTensor A

private noncomputable def push5 (R : Type*) [CommSemiring R] (A : Type*) [AddCommMonoid A]
    [Module R A] : A ⊗[R] ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R]
      ((((A ⊗[R] A) ⊗[R] A) ⊗[R] A) ⊗[R] A) :=
  (((_root_.TensorProduct.assoc R A A A).symm.toLinearMap.rTensor A ∘ₗ
      (_root_.TensorProduct.assoc R A (A ⊗[R] A) A).symm.toLinearMap).rTensor A) ∘ₗ
    (_root_.TensorProduct.assoc R A ((A ⊗[R] A) ⊗[R] A) A).symm.toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap.lTensor A

private lemma split13_comul₃ {R : Type*} [CommSemiring R] {A : Type*} [AddCommMonoid A]
    [Module R A] [Coalgebra R A] (a : A) :
    split13 R A (comul₃ R A a) = split2 R A (comul₃ R A a) := by
  have hLa := LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      split13 R A ∘ₗ (Coalgebra.comul (R := R)).rTensor A =
        (_root_.TensorProduct.assoc R ((A ⊗[R] A) ⊗[R] A) A A).symm.toLinearMap ∘ₗ
          (Coalgebra.comul (R := R)).lTensor ((A ⊗[R] A) ⊗[R] A) ∘ₗ (comul₃ R A).rTensor A)
    (Coalgebra.comul a)
  have hM : (_root_.TensorProduct.assoc R ((A ⊗[R] A) ⊗[R] A) A A).symm.toLinearMap ∘ₗ
      (Coalgebra.comul (R := R)).lTensor ((A ⊗[R] A) ⊗[R] A) ∘ₗ
        (_root_.TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap =
      push5 R A ∘ₗ ((Coalgebra.comul (R := R)).lTensor (A ⊗[R] A)).lTensor A ∘ₗ
        (assoc4MR R A).toLinearMap := by
    refine ext_fourfold fun _ _ _ y₂ ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, assoc4MR,
      LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul, _root_.TensorProduct.assoc_tmul]
    induction Coalgebra.comul (R := R) y₂ using _root_.TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]
  have hS2 : split2 R A ∘ₗ (_root_.TensorProduct.assoc R A A A).symm.toLinearMap = push5 R A ∘ₗ
      _root_.TensorProduct.map (LinearMap.id (R := R) (M := A))
        ((_root_.TensorProduct.assoc R (A ⊗[R] A) A A).toLinearMap ∘ₗ
          (comul₃ R A).rTensor A) := by
    refine ext_one_two fun x y z ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, split2, push5,
      _root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      _root_.TensorProduct.map_tmul, LinearMap.id_apply]
    induction (comul₃ R A y) using induction_threefold with
    | add _ _ hs ht =>
      simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, hs, ht]
    | tmul _ _ _ => simp
  have h_mid : _root_.TensorProduct.map (LinearMap.id (R := R) (M := A))
        ((Coalgebra.comul (R := R)).lTensor (A ⊗[R] A))
        ((comul₃ R A).lTensor A (Coalgebra.comul (R := R) a)) =
      _root_.TensorProduct.map (LinearMap.id (R := R) (M := A))
        ((_root_.TensorProduct.assoc R (A ⊗[R] A) A A).toLinearMap ∘ₗ (comul₃ R A).rTensor A)
        ((Coalgebra.comul (R := R)).lTensor A (Coalgebra.comul (R := R) a)) := by
    induction Coalgebra.comul (R := R) a using _root_.TensorProduct.inductionOn with
    | add _ _ hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      congr 1; rw [comul4L_eq_comul4M y]
      exact (LinearMap.congr_fun (map_eq_lTensor_rTensor
        (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R))) (Coalgebra.comul y)).symm
  have h4L : (comul₃ R A).rTensor A (Coalgebra.comul a) =
      (_root_.TensorProduct.assoc R (A ⊗[R] A) A A).symm
        (_root_.TensorProduct.map comul comul (Coalgebra.comul a)) := by
    rw [← comul4L_eq_comul4M a, LinearEquiv.symm_apply_apply]
  have hMa := LinearMap.congr_fun hM (_root_.TensorProduct.map (Coalgebra.comul (R := R))
    (Coalgebra.comul (R := R)) (Coalgebra.comul a))
  have hS2a := LinearMap.congr_fun hS2 (Coalgebra.comul.lTensor A (Coalgebra.comul a))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hLa hMa hS2a
  change split13 R A ((Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul a)) =
    split2 R A ((Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul a))
  rw [hLa, h4L, hMa, comul4M_eq_comul4R a, (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      ((comul (R := R) (A := A)).lTensor (A ⊗[R] A)).lTensor A = _root_.TensorProduct.map
        (LinearMap.id (R := R) (M := A)) ((comul (R := R) (A := A)).lTensor (A ⊗[R] A))),
    h_mid, ← hS2a, Coalgebra.coassoc_symm_apply]

end TensorHelpers

section Multiplication

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [Bialgebra R K]

private lemma counit_inverseAntipode (hSH : Function.Bijective (antipode R : H →ₗ[R] H))
    (a : H) : Coalgebra.counit (R := R) (TauCeti.HopfAlgebra.inverseAntipode hSH a) =
      Coalgebra.counit (R := R) a := by
  conv_rhs => rw [← TauCeti.HopfAlgebra.antipode_inverseAntipode hSH a]
  exact (HopfAlgebra.counit_antipode (R := R) _).symm

private lemma comul_inverseAntipode (hSH : Function.Bijective (antipode R : H →ₗ[R] H))
    (a : H) : Coalgebra.comul (R := R) (TauCeti.HopfAlgebra.inverseAntipode hSH a) =
      _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hSH)
        (TauCeti.HopfAlgebra.inverseAntipode hSH)
        (_root_.TensorProduct.comm R H H (Coalgebra.comul (R := R) a)) := by
  let Sinv := TauCeti.HopfAlgebra.inverseAntipode hSH
  have h1 := TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply (R := R) (Sinv a)
  rw [TauCeti.HopfAlgebra.antipode_inverseAntipode] at h1
  have h2 := congrArg (_root_.TensorProduct.map Sinv Sinv) h1
  rw [← LinearMap.comp_apply (_root_.TensorProduct.map Sinv Sinv)
      (_root_.TensorProduct.map (antipode R) (antipode R)), ← _root_.TensorProduct.map_comp,
    (LinearMap.ext fun x ↦ TauCeti.HopfAlgebra.inverseAntipode_antipode hSH x :
      Sinv ∘ₗ antipode R = LinearMap.id), _root_.TensorProduct.map_id, LinearMap.id_apply] at h2
  have hcomm : (_root_.TensorProduct.comm R H H).toLinearMap ∘ₗ
      _root_.TensorProduct.map Sinv Sinv = _root_.TensorProduct.map Sinv Sinv ∘ₗ
        (_root_.TensorProduct.comm R H H).toLinearMap := _root_.TensorProduct.ext' fun _ _ ↦ rfl
  have h3 := congrArg (_root_.TensorProduct.comm R H H) h2
  rw [_root_.TensorProduct.comm_comm] at h3
  rw [← h3, ← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply, hcomm]; rfl

private noncomputable def contractSwap (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    ((H ⊗[R] H) ⊗[R] H) →ₗ[R] ((K ⊗[R] K) ⊗[R] K) →ₗ[R] H ⊗[R] K :=
  (LinearMap.llcomp R ((K ⊗[R] K) ⊗[R] K) ((R ⊗[R] (H ⊗[R] K)) ⊗[R] R) (H ⊗[R] K)
    ((_root_.TensorProduct.lid R (H ⊗[R] K)).toLinearMap ∘ₗ
      (_root_.TensorProduct.rid R (R ⊗[R] (H ⊗[R] K))).toLinearMap)).comp <|
    (_root_.TensorProduct.homTensorHomMap (RingHom.id R) (K ⊗[R] K) K
        (R ⊗[R] (H ⊗[R] K)) R).comp <| _root_.TensorProduct.map
      ((_root_.TensorProduct.homTensorHomMap (RingHom.id R) K K R (H ⊗[R] K)).comp
        (_root_.TensorProduct.map
          (P.toLinearMap.comp (TauCeti.HopfAlgebra.inverseAntipode hSH))
          (_root_.TensorProduct.mk R H K))) P.toLinearMap

private lemma contractSwap_tmul (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (a₁ a₂ a₃ : H) (b₁ b₂ b₃ : K) :
    contractSwap P hSH ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] a₃) ((b₁ ⊗ₜ[R] b₂) ⊗ₜ[R] b₃) =
      (P (TauCeti.HopfAlgebra.inverseAntipode hSH a₁) b₁ * P a₃ b₃) • (a₂ ⊗ₜ[R] b₂) := by
  simp [contractSwap, mul_comm, mul_smul]

/-- Twisting bilinear map `(b, a) ↦ (1 ⊗ b)(a ⊗ 1)` in `H ⊗[R] K`. -/
noncomputable def swapMul (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) : K →ₗ[R] H →ₗ[R] H ⊗[R] K :=
  (contractSwap P hSH ∘ₗ comul₃ R H).flip ∘ₗ comul₃ R K

private lemma swapMul_apply (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (a : H) :
    swapMul P hSH b a = contractSwap P hSH (comul₃ R H a) (comul₃ R K b) := rfl

/-- Evaluating `swapMul P hSH 1 a` leaves `a ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem swapMul_one_left (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (a : H) :
    swapMul P hSH 1 a = a ⊗ₜ[R] (1 : K) := by
  rw [swapMul_apply, comul₃_one]
  have hEq : (contractSwap P hSH).flip (((1 : K) ⊗ₜ[R] (1 : K)) ⊗ₜ[R] (1 : K)) =
      (_root_.TensorProduct.mk R H K).flip (1 : K) ∘ₗ (_root_.TensorProduct.rid R H).toLinearMap
        ∘ₗ (Coalgebra.counit (R := R)).lTensor H ∘ₗ ((_root_.TensorProduct.lid R H).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R)).rTensor H).rTensor H :=
    _root_.TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp [contractSwap_tmul, P.pair_one_right, counit_inverseAntipode,
        _root_.TensorProduct.smul_tmul', smul_smul, mul_comm]
  change (contractSwap P hSH).flip (((1 : K) ⊗ₜ[R] (1 : K)) ⊗ₜ[R] (1 : K)) (comul₃ R H a) = _
  rw [LinearMap.congr_fun hEq (comul₃ R H a)]
  simp only [comul₃, LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, lid_counit_comul,
    LinearMap.rTensor_id, LinearMap.id_apply]
  rw [Coalgebra.lTensor_counit_comul]; simp

/-- Evaluating `swapMul P hSH b 1` leaves `(1 : H) ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem swapMul_one_right (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) :
    swapMul P hSH b 1 = (1 : H) ⊗ₜ[R] b := by
  rw [swapMul_apply, comul₃_one]
  have hEq : contractSwap P hSH (((1 : H) ⊗ₜ[R] (1 : H)) ⊗ₜ[R] (1 : H)) =
      _root_.TensorProduct.mk R H K (1 : H) ∘ₗ (_root_.TensorProduct.rid R K).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R)).lTensor K ∘ₗ ((_root_.TensorProduct.lid R K).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R)).rTensor K).rTensor K :=
    _root_.TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp [contractSwap_tmul, TauCeti.HopfAlgebra.inverseAntipode_one, P.pair_one_left,
        smul_smul, mul_comm]
  change contractSwap P hSH (((1 : H) ⊗ₜ[R] (1 : H)) ⊗ₜ[R] (1 : H)) (comul₃ R K b) = _
  rw [LinearMap.congr_fun hEq (comul₃ R K b)]
  simp only [comul₃, LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, lid_counit_comul,
    LinearMap.rTensor_id, LinearMap.id_apply]
  rw [Coalgebra.lTensor_counit_comul]; simp

/-- Explicit Sweedler-sum expansion of `swapMul P hSH b a` along twofold comultiplication
representations of `a` and `b`. -/
theorem swapMul_repr {ι₁ κ₁ ι₂ κ₂ : Type*} (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) {a : H} {b : K}
    (ra₁ : Coalgebra.Repr R a ι₁) (ra₂ : ∀ i, Coalgebra.Repr R (ra₁.left i) κ₁)
    (rb₁ : Coalgebra.Repr R b ι₂) (rb₂ : ∀ j, Coalgebra.Repr R (rb₁.left j) κ₂) :
    swapMul P hSH b a =
      ∑ i ∈ ra₁.index, ∑ i' ∈ (ra₂ i).index, ∑ j ∈ rb₁.index, ∑ j' ∈ (rb₂ j).index,
        (P (TauCeti.HopfAlgebra.inverseAntipode hSH ((ra₂ i).left i')) ((rb₂ j).left j') *
          P (ra₁.right i) (rb₁.right j)) •
            ((ra₂ i).right i' ⊗ₜ[R] (rb₂ j).right j') := by
  have ha : comul₃ R H a = ∑ i ∈ ra₁.index, ∑ i' ∈ (ra₂ i).index,
      ((ra₂ i).left i' ⊗ₜ[R] (ra₂ i).right i') ⊗ₜ[R] ra₁.right i := by
    rw [comul₃, LinearMap.comp_apply, ← ra₁.eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.rTensor_tmul, ← (ra₂ i).eq, _root_.TensorProduct.sum_tmul]
  have hb : comul₃ R K b = ∑ j ∈ rb₁.index, ∑ j' ∈ (rb₂ j).index,
      ((rb₂ j).left j' ⊗ₜ[R] (rb₂ j).right j') ⊗ₜ[R] rb₁.right j := by
    rw [comul₃, LinearMap.comp_apply, ← rb₁.eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.rTensor_tmul, ← (rb₂ j).eq, _root_.TensorProduct.sum_tmul]
  rw [swapMul_apply, ha, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [hb, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ contractSwap_tmul P hSH _ _ _ _ _ _

/-- Left multiplication by `a : H` on the first tensor factor of `H ⊗[R] K`. -/
noncomputable def mulLeftH (a : H) : H ⊗[R] K →ₗ[R] H ⊗[R] K := (LinearMap.mulLeft R a).rTensor K

/-- Right multiplication by `b : K` on the second tensor factor of `H ⊗[R] K`. -/
noncomputable def mulRightK (b : K) : H ⊗[R] K →ₗ[R] H ⊗[R] K :=
  (LinearMap.mulRight R b).lTensor H

/-- Unfolding equation for `DrinfeldDouble.mulLeftH`. -/
theorem mulLeftH_def (a : H) :
    mulLeftH (R := R) (K := K) a = (LinearMap.mulLeft R a).rTensor K := by rfl

/-- Unfolding equation for `DrinfeldDouble.mulRightK`. -/
theorem mulRightK_def (b : K) :
    mulRightK (R := R) (H := H) b = (LinearMap.mulRight R b).lTensor H := by rfl

/-- Action of `DrinfeldDouble.mulLeftH a` on a pure tensor `x ⊗ₜ[R] y`. -/
@[simp, grind =]
theorem mulLeftH_tmul (a x : H) (y : K) :
    mulLeftH (R := R) a (x ⊗ₜ[R] y) = (a * x) ⊗ₜ[R] y := by rfl

/-- Action of `DrinfeldDouble.mulRightK b` on a pure tensor `x ⊗ₜ[R] y`. -/
@[simp, grind =]
theorem mulRightK_tmul (b : K) (x : H) (y : K) :
    mulRightK (R := R) b (x ⊗ₜ[R] y) = x ⊗ₜ[R] (y * b) := by rfl

/-- Left multiplication by `1 : H` is the identity on `H ⊗[R] K`. -/
@[simp, grind =]
theorem mulLeftH_one (w : H ⊗[R] K) : mulLeftH (R := R) (1 : H) w = w :=
  w.inductionOn (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Right multiplication by `1 : K` is the identity on `H ⊗[R] K`. -/
@[simp, grind =]
theorem mulRightK_one (w : H ⊗[R] K) : mulRightK (R := R) (1 : K) w = w :=
  w.inductionOn (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

private lemma mulLeftH_add (a₁ a₂ : H) :
    mulLeftH (R := R) (K := K) (a₁ + a₂) = mulLeftH a₁ + mulLeftH a₂ :=
  _root_.TensorProduct.ext' fun _ _ ↦ by
    simp [mulLeftH_def, add_mul, _root_.TensorProduct.add_tmul]

private lemma mulLeftH_smul (r : R) (a : H) :
    mulLeftH (R := R) (K := K) (r • a) = r • mulLeftH a :=
  _root_.TensorProduct.ext' fun _ _ ↦ by simp [mulLeftH_def, _root_.TensorProduct.smul_tmul']

private lemma mulRightK_add (b₁ b₂ : K) :
    mulRightK (R := R) (H := H) (b₁ + b₂) = mulRightK b₁ + mulRightK b₂ :=
  _root_.TensorProduct.ext' fun _ _ ↦ by
    simp [mulRightK_def, mul_add, _root_.TensorProduct.tmul_add]

private lemma mulRightK_smul (r : R) (b : K) :
    mulRightK (R := R) (H := H) (r • b) = r • mulRightK b :=
  _root_.TensorProduct.ext' fun _ _ ↦ by simp [mulRightK_def, _root_.TensorProduct.tmul_smul]

private lemma mulLeftH_mulRightK_comm (a : H) (b : K) (w : H ⊗[R] K) :
    mulLeftH a (mulRightK b w) = mulRightK b (mulLeftH a w) :=
  w.inductionOn (fun _ _ ↦ rfl) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Underlying `R`-bilinear multiplication map on `H ⊗[R] K` for `DrinfeldDouble P hSH`. -/
noncomputable def mulTensor (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    (H ⊗[R] K) →ₗ[R] (H ⊗[R] K) →ₗ[R] H ⊗[R] K :=
  _root_.TensorProduct.lift
    { toFun a₁ :=
        { toFun b₁ := _root_.TensorProduct.lift
            { toFun a₂ :=
                { toFun b₂ := mulLeftH a₁ (mulRightK b₂ (swapMul P hSH b₁ a₂)),
                  map_add' _ _ := by simp [mulRightK_add],
                  map_smul' _ _ := by simp [mulRightK_smul] },
              map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp },
          map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp },
      map_add' _ _ := by ext; simp [mulLeftH_add],
      map_smul' _ _ := by ext; simp [mulLeftH_smul] }

/-- Evaluation of `DrinfeldDouble.mulTensor` on pure tensors. -/
@[simp, grind =]
theorem mulTensor_tmul (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (a₁ a₂ : H) (b₁ b₂ : K) :
    mulTensor P hSH (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      mulLeftH a₁ (mulRightK b₂ (swapMul P hSH b₁ a₂)) := by simp [mulTensor]

private lemma mulTensor_mulLeftH (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (a : H) (w z : H ⊗[R] K) :
    mulTensor P hSH (mulLeftH a w) z = mulLeftH a (mulTensor P hSH w z) :=
  w.inductionOn (fun x _ ↦ z.inductionOn (fun _ _ ↦ by
    have hcomp : mulLeftH (R := R) (K := K) (a * x) = mulLeftH a ∘ₗ mulLeftH x :=
      _root_.TensorProduct.ext' fun _ _ ↦ by simp [mulLeftH]
    rw [mulLeftH_tmul, mulTensor_tmul, mulTensor_tmul, hcomp, LinearMap.comp_apply])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
    fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]

private lemma mulTensor_mulRightK (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (w z : H ⊗[R] K) :
    mulTensor P hSH w (mulRightK b z) = mulRightK b (mulTensor P hSH w z) :=
  w.inductionOn (fun _ _ ↦ z.inductionOn (fun _ y' ↦ by
    have hcomp : mulRightK (R := R) (H := H) (y' * b) = mulRightK b ∘ₗ mulRightK y' :=
      _root_.TensorProduct.ext' fun _ _ ↦ by simp [mulRightK, mul_assoc]
    rw [mulRightK_tmul, mulTensor_tmul, mulTensor_tmul, mulLeftH_mulRightK_comm,
      mulLeftH_mulRightK_comm, hcomp, LinearMap.comp_apply])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
    fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]

private noncomputable def eval5K (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (x₁ x₂ x₃ y₁ y₂ y₃ : H) :
    ((((K ⊗[R] K) ⊗[R] K) ⊗[R] K) ⊗[R] K) →ₗ[R] H ⊗[R] K :=
  let Sinv := TauCeti.HopfAlgebra.inverseAntipode hSH
  let l123 := (_root_.TensorProduct.lid R (H ⊗[R] K)).toLinearMap ∘ₗ
    _root_.TensorProduct.map (LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map
      (P.toLinearMap (Sinv x₁)) (P.toLinearMap (Sinv y₁)))
      (_root_.TensorProduct.mk R H K (x₂ * y₂))
  (_root_.TensorProduct.rid R (H ⊗[R] K)).toLinearMap ∘ₗ _root_.TensorProduct.map
    ((_root_.TensorProduct.rid R (H ⊗[R] K)).toLinearMap ∘ₗ
      _root_.TensorProduct.map l123 (P.toLinearMap y₃)) (P.toLinearMap x₃)

private lemma eval5K_tmul (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (x₁ x₂ x₃ y₁ y₂ y₃ : H)
    (k₁ k₂ k₃ k₄ k₅ : K) :
    eval5K P hSH x₁ x₂ x₃ y₁ y₂ y₃ ((((k₁ ⊗ₜ[R] k₂) ⊗ₜ[R] k₃) ⊗ₜ[R] k₄) ⊗ₜ[R] k₅) =
      (P (TauCeti.HopfAlgebra.inverseAntipode hSH x₁) k₁ *
        P (TauCeti.HopfAlgebra.inverseAntipode hSH y₁) k₂ * P y₃ k₄ * P x₃ k₅) •
          ((x₂ * y₂) ⊗ₜ[R] k₃) := by
  simp only [eval5K, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
    _root_.TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul,
    _root_.TensorProduct.rid_tmul, HopfPairing.coe_toLinearMap, smul_smul]; congr 1; ring

private noncomputable def rightAct (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (s : (H ⊗[R] H) ⊗[R] H) :
    H ⊗[R] K →ₗ[R] H ⊗[R] K :=
  _root_.TensorProduct.lift
    { toFun u :=
        { toFun w := mulLeftH u (contractSwap P hSH s (comul₃ R K w)),
          map_add' _ _ := by simp [map_add], map_smul' _ _ := by simp [map_smul] },
      map_add' _ _ := by ext; simp [mulLeftH_add],
      map_smul' _ _ := by ext; simp [mulLeftH_smul] }

private lemma rightAct_add (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (s₁ s₂ : (H ⊗[R] H) ⊗[R] H)
    (z : H ⊗[R] K) : rightAct P hSH (s₁ + s₂) z = rightAct P hSH s₁ z + rightAct P hSH s₂ z :=
  z.inductionOn (fun _ _ ↦ by simp [rightAct, map_add])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv]; abel

private lemma swapMul_mul_right (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (a₁ a₂ : H) :
    swapMul P hSH b (a₁ * a₂) = mulTensor P hSH (swapMul P hSH b a₁) (a₂ ⊗ₜ[R] 1) := by
  rw [swapMul_apply, comul₃_algHom_eq, swapMul_apply]
  have hrhs (z : H ⊗[R] K) : mulTensor P hSH z (a₂ ⊗ₜ[R] 1) = rightAct P hSH (comul₃ R H a₂) z :=
    z.inductionOn (fun _ _ ↦ by simp [mulTensor_tmul, swapMul_apply, rightAct])
      fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]
  rw [hrhs]
  have hgen (t s : (H ⊗[R] H) ⊗[R] H) : contractSwap P hSH (t * s) (comul₃ R K b) =
      rightAct P hSH s (contractSwap P hSH t (comul₃ R K b)) := by
    induction t using induction_threefold with
    | add _ _ hu hv => simp only [add_mul, map_add, LinearMap.add_apply, hu, hv]
    | tmul x₁ x₂ x₃ =>
      induction s using induction_threefold with
      | add _ _ hu hv => simp only [mul_add, map_add, LinearMap.add_apply, rightAct_add, hu, hv]
      | tmul y₁ y₂ y₃ =>
        have hL : contractSwap P hSH (((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] x₃) * ((y₁ ⊗ₜ[R] y₂) ⊗ₜ[R] y₃)) =
              eval5K P hSH x₁ x₂ x₃ y₁ y₂ y₃ ∘ₗ split13 R K := by
          refine _root_.TensorProduct.ext_threefold fun b₁ _ b₃ ↦ ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            contractSwap_tmul, TauCeti.HopfAlgebra.inverseAntipode_mul, P.pair_mul_left,
            P.pair_mul_left, LinearMap.comp_apply, split13, LinearMap.comp_apply,
            _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
          refine (Coalgebra.comul (R := R) b₁).inductionOn (fun _ _ ↦
            (Coalgebra.comul (R := R) b₃).inductionOn (fun _ _ ↦ by
              simp only [_root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
                LinearEquiv.coe_toLinearMap, _root_.TensorProduct.assoc_symm_tmul, eval5K_tmul]
              congr 1; ring)
              fun _ _ hu hv ↦ by
                simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, add_smul, hu, hv])
            fun _ _ hu hv ↦ by
              simp only [_root_.TensorProduct.add_tmul, map_add, add_mul, add_smul, hu, hv]
        have hR : rightAct P hSH ((y₁ ⊗ₜ[R] y₂) ⊗ₜ[R] y₃) ∘ₗ
              contractSwap P hSH ((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] x₃) =
              eval5K P hSH x₁ x₂ x₃ y₁ y₂ y₃ ∘ₗ split2 R K := by
          refine _root_.TensorProduct.ext_threefold fun _ b₂ _ ↦ ?_
          simp only [LinearMap.comp_apply, contractSwap_tmul, map_smul, rightAct,
            _root_.TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, split2,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
          induction comul₃ R K b₂ using induction_threefold with
          | add _ _ hu hv => simp only [map_add, smul_add, _root_.TensorProduct.tmul_add,
              _root_.TensorProduct.add_tmul, hu, hv]
          | tmul _ _ _ =>
            simp only [contractSwap_tmul, map_smul, mulLeftH_tmul, smul_smul,
              LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
              _root_.TensorProduct.assoc_symm_tmul, eval5K_tmul]; congr 1; ring
        have h := (LinearMap.congr_fun hL (comul₃ R K b)).trans
          ((congrArg (eval5K P hSH x₁ x₂ x₃ y₁ y₂ y₃) (split13_comul₃ b)).trans
            (LinearMap.congr_fun hR (comul₃ R K b)).symm)
        simpa only [LinearMap.comp_apply] using h
  exact hgen (comul₃ R H a₁) (comul₃ R H a₂)

private noncomputable def eval5H (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (y₁ y₂ y₃ z₁ z₂ z₃ : K) :
    ((((H ⊗[R] H) ⊗[R] H) ⊗[R] H) ⊗[R] H) →ₗ[R] H ⊗[R] K :=
  let Sinv := TauCeti.HopfAlgebra.inverseAntipode hSH
  let l123 := (_root_.TensorProduct.lid R (H ⊗[R] K)).toLinearMap ∘ₗ
    _root_.TensorProduct.map (LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map
      ((P.toLinearMap.flip z₁).comp Sinv) ((P.toLinearMap.flip y₁).comp Sinv))
      ((_root_.TensorProduct.mk R H K).flip (y₂ * z₂))
  (_root_.TensorProduct.rid R (H ⊗[R] K)).toLinearMap ∘ₗ _root_.TensorProduct.map
    ((_root_.TensorProduct.rid R (H ⊗[R] K)).toLinearMap ∘ₗ
      _root_.TensorProduct.map l123 (P.toLinearMap.flip y₃)) (P.toLinearMap.flip z₃)

private lemma eval5H_tmul (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (y₁ y₂ y₃ z₁ z₂ z₃ : K)
    (h₁ h₂ h₃ h₄ h₅ : H) :
    eval5H P hSH y₁ y₂ y₃ z₁ z₂ z₃ ((((h₁ ⊗ₜ[R] h₂) ⊗ₜ[R] h₃) ⊗ₜ[R] h₄) ⊗ₜ[R] h₅) =
      (P (TauCeti.HopfAlgebra.inverseAntipode hSH h₂) y₁ *
        P (TauCeti.HopfAlgebra.inverseAntipode hSH h₁) z₁ * P h₄ y₃ * P h₅ z₃) •
          (h₃ ⊗ₜ[R] (y₂ * z₂)) := by
  simp only [eval5H, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.flip_apply, _root_.TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    _root_.TensorProduct.lid_tmul, _root_.TensorProduct.rid_tmul, HopfPairing.coe_toLinearMap,
    smul_smul]; congr 1; ring

private noncomputable def leftAct (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (t : (K ⊗[R] K) ⊗[R] K) :
    H ⊗[R] K →ₗ[R] H ⊗[R] K :=
  _root_.TensorProduct.lift
    { toFun u :=
        { toFun v := mulRightK v (contractSwap P hSH (comul₃ R H u) t),
          map_add' _ _ := by simp [mulRightK_add], map_smul' _ _ := by simp [mulRightK_smul] },
      map_add' _ _ := by ext; simp [map_add], map_smul' _ _ := by ext; simp [map_smul] }

private lemma leftAct_add (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (t₁ t₂ : (K ⊗[R] K) ⊗[R] K)
    (z : H ⊗[R] K) : leftAct P hSH (t₁ + t₂) z = leftAct P hSH t₁ z + leftAct P hSH t₂ z :=
  z.inductionOn (fun _ _ ↦ by simp [leftAct, map_add])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv]; abel

private lemma swapMul_mul_left (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b₁ b₂ : K) (a : H) :
    swapMul P hSH (b₁ * b₂) a = mulTensor P hSH ((1 : H) ⊗ₜ[R] b₁) (swapMul P hSH b₂ a) := by
  rw [swapMul_apply, comul₃_algHom_eq, swapMul_apply]
  have hrhs (z : H ⊗[R] K) :
      mulTensor P hSH ((1 : H) ⊗ₜ[R] b₁) z = leftAct P hSH (comul₃ R K b₁) z :=
    z.inductionOn (fun _ _ ↦ by simp [mulTensor_tmul, swapMul_apply, leftAct])
      fun _ _ hu hv ↦ by simp only [map_add, hu, hv]
  rw [hrhs]
  have hgen (t s : (K ⊗[R] K) ⊗[R] K) : contractSwap P hSH (comul₃ R H a) (t * s) =
      leftAct P hSH t (contractSwap P hSH (comul₃ R H a) s) := by
    induction t using induction_threefold with
    | add _ _ hu hv => simp only [add_mul, map_add, leftAct_add, hu, hv]
    | tmul y₁ y₂ y₃ =>
      induction s using induction_threefold with
      | add _ _ hu hv => simp only [mul_add, map_add, hu, hv]
      | tmul z₁ z₂ z₃ =>
        have hL : (contractSwap P hSH).flip
              (((y₁ ⊗ₜ[R] y₂) ⊗ₜ[R] y₃) * ((z₁ ⊗ₜ[R] z₂) ⊗ₜ[R] z₃)) =
              eval5H P hSH y₁ y₂ y₃ z₁ z₂ z₃ ∘ₗ split13 R H := by
          refine _root_.TensorProduct.ext_threefold fun a₁ _ a₃ ↦ ?_
          rw [LinearMap.flip_apply, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, contractSwap_tmul, P.pair_mul_right,
            comul_inverseAntipode hSH a₁, P.pair_mul_right, LinearMap.comp_apply, split13,
            LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
          refine (Coalgebra.comul (R := R) a₁).inductionOn (fun _ _ ↦
            (Coalgebra.comul (R := R) a₃).inductionOn (fun _ _ ↦ by
              simp only [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul,
                LinearMap.flip_apply, LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap,
                _root_.TensorProduct.assoc_symm_tmul, eval5H_tmul, HopfPairing.coe_toLinearMap]
              congr 1; ring)
              fun _ _ hu hv ↦ by
                simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, add_smul, hu, hv])
            fun _ _ hu hv ↦ by
              simp only [_root_.TensorProduct.add_tmul, map_add, add_mul, add_smul, hu, hv]
        have hR : leftAct P hSH ((y₁ ⊗ₜ[R] y₂) ⊗ₜ[R] y₃) ∘ₗ
              (contractSwap P hSH).flip ((z₁ ⊗ₜ[R] z₂) ⊗ₜ[R] z₃) =
              eval5H P hSH y₁ y₂ y₃ z₁ z₂ z₃ ∘ₗ split2 R H := by
          refine _root_.TensorProduct.ext_threefold fun _ a₂ _ ↦ ?_
          simp only [LinearMap.comp_apply, LinearMap.flip_apply, contractSwap_tmul, map_smul,
            leftAct, _root_.TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, split2,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
          induction comul₃ R H a₂ using induction_threefold with
          | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, smul_add,
              _root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, hu, hv]
          | tmul _ _ _ =>
            simp only [contractSwap_tmul, map_smul, mulRightK_tmul, smul_smul,
              LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
              _root_.TensorProduct.assoc_symm_tmul, eval5H_tmul]; congr 1; ring
        have h := (LinearMap.congr_fun hL (comul₃ R H a)).trans
          ((congrArg (eval5H P hSH y₁ y₂ y₃ z₁ z₂ z₃) (split13_comul₃ a)).trans
            (LinearMap.congr_fun hR (comul₃ R H a)).symm)
        simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using h
  exact hgen (comul₃ R K b₁) (comul₃ R K b₂)

private lemma mulTensor_mulRightK_right_tmul_one (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (a : H) (u : H ⊗[R] K) :
    mulTensor P hSH (mulRightK b u) (a ⊗ₜ[R] 1) = mulTensor P hSH u (swapMul P hSH b a) :=
  u.inductionOn (fun x₁ y₁ ↦ by
    rw [mulRightK_tmul, mulTensor_tmul, mulRightK_one, swapMul_mul_left]
    conv_rhs => rw [← mul_one x₁, ← mulLeftH_tmul x₁ 1 y₁, mulTensor_mulLeftH])
    fun _ _ hs ht ↦ by simp only [map_add, LinearMap.add_apply, hs, ht]

private lemma mulTensor_one_tmul_mulLeftH (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (a : H) (v : H ⊗[R] K) :
    mulTensor P hSH ((1 : H) ⊗ₜ[R] b) (mulLeftH a v) = mulTensor P hSH (swapMul P hSH b a) v :=
  v.inductionOn (fun x₂ y₂ ↦ by
    rw [mulLeftH_tmul, mulTensor_tmul, mulLeftH_one, swapMul_mul_right]
    conv_rhs => rw [← one_mul y₂, ← mulRightK_tmul y₂ x₂ 1, mulTensor_mulRightK])
    fun _ _ hs ht ↦ by simp only [map_add, hs, ht]

/-- Associativity of the twisted multiplication map `DrinfeldDouble.mulTensor` on `H ⊗[R] K`. -/
theorem mulTensor_assoc (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (x y z : H ⊗[R] K) :
    mulTensor P hSH (mulTensor P hSH x y) z = mulTensor P hSH x (mulTensor P hSH y z) :=
  x.inductionOn (fun a₁ b₁ ↦ y.inductionOn (fun a₂ b₂ ↦ z.inductionOn (fun a₃ b₃ ↦ by
    conv_lhs => rw [← mul_one a₁, ← one_mul b₃, ← mulLeftH_tmul a₁ 1 b₁, ← mulRightK_tmul b₃ a₃ 1]
    conv_rhs => rw [← mul_one a₁, ← one_mul b₃, ← mulLeftH_tmul a₁ 1 b₁, ← mulRightK_tmul b₃ a₃ 1]
    simp only [mulTensor_mulLeftH, mulTensor_mulRightK]; congr 2
    rw [mulTensor_tmul, mulLeftH_one, mulTensor_mulRightK_right_tmul_one, mulTensor_tmul,
      mulRightK_one, mulTensor_one_tmul_mulLeftH])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
    fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv])
    fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]

end Multiplication

section AlgebraInstances

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [Bialgebra R K] {P : HopfPairing R H K} {hSH : Function.Bijective (antipode R : H →ₗ[R] H)}

/-- Multiplicative identity `1 = 1 ⊗ₜ[R] 1` in `DrinfeldDouble P hSH`. -/
noncomputable instance instOne : One (DrinfeldDouble P hSH) := ⟨⟨1 ⊗ₜ[R] 1⟩⟩

/-- Twisted multiplication on `DrinfeldDouble P hSH`. -/
noncomputable instance instMul : Mul (DrinfeldDouble P hSH) :=
  ⟨fun x y ↦ ⟨mulTensor P hSH x.toTensor y.toTensor⟩⟩

/-- Natural-number cast into `DrinfeldDouble P hSH`. -/
noncomputable instance instNatCast : NatCast (DrinfeldDouble P hSH) := ⟨fun n ↦ ⟨(n : H) ⊗ₜ[R] 1⟩⟩

/-- Unfolding equation for `1 : DrinfeldDouble P hSH`. -/
theorem one_def : (1 : DrinfeldDouble P hSH) = tmul 1 1 := by rfl

/-- Underlying tensor of `1 : DrinfeldDouble P hSH` is `1 ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem toTensor_one : (1 : DrinfeldDouble P hSH).toTensor = (1 : H) ⊗ₜ[R] (1 : K) := by rfl

/-- Underlying tensor of `x * y` in `DrinfeldDouble P hSH`. -/
@[simp, grind =]
theorem toTensor_mul (x y : DrinfeldDouble P hSH) :
    (x * y).toTensor = mulTensor P hSH x.toTensor y.toTensor := by rfl

/-- Product of pure tensors `(a₁ ⊗ b₁)(a₂ ⊗ b₂)` in `DrinfeldDouble P hSH`. -/
theorem tmul_mul_tmul (a₁ a₂ : H) (b₁ b₂ : K) :
    (tmul a₁ b₁ : DrinfeldDouble P hSH) * tmul a₂ b₂ =
      ⟨mulLeftH a₁ (mulRightK b₂ (swapMul P hSH b₁ a₂))⟩ :=
  DrinfeldDouble.ext (mulTensor_tmul P hSH a₁ a₂ b₁ b₂)

/-- Fundamental cross-commutation product `(1 ⊗ b)(a ⊗ 1) = swapMul P hSH b a`. -/
theorem one_tmul_mul_tmul_one (b : K) (a : H) :
    (tmul 1 b : DrinfeldDouble P hSH) * tmul a 1 = ⟨swapMul P hSH b a⟩ := by
  rw [tmul_mul_tmul, mulRightK_one, mulLeftH_one]

/-- Pure tensor factoring: `(a ⊗ 1)(1 ⊗ b) = a ⊗ b` in `DrinfeldDouble P hSH`. -/
@[grind =]
theorem tmul_one_mul_one_tmul (a : H) (b : K) :
    (tmul a 1 : DrinfeldDouble P hSH) * tmul 1 b = tmul a b := by
  rw [tmul_mul_tmul, swapMul_one_left, mulRightK_tmul, mulLeftH_tmul, one_mul, mul_one]; rfl

/-- Multiplication in the `H`-factor: `(a₁ ⊗ 1)(a₂ ⊗ b) = (a₁ * a₂) ⊗ b`. -/
@[simp, grind =]
theorem tmul_one_mul_tmul (a₁ a₂ : H) (b : K) :
    (tmul a₁ 1 : DrinfeldDouble P hSH) * tmul a₂ b = tmul (a₁ * a₂) b := by
  rw [tmul_mul_tmul, swapMul_one_left, mulRightK_tmul, mulLeftH_tmul, one_mul]; rfl

/-- Multiplication in the `K`-factor: `(a ⊗ b₁)(1 ⊗ b₂) = a ⊗ (b₁ * b₂)`. -/
@[simp, grind =]
theorem tmul_mul_one_tmul (a : H) (b₁ b₂ : K) :
    (tmul a b₁ : DrinfeldDouble P hSH) * tmul 1 b₂ = tmul a (b₁ * b₂) := by
  rw [tmul_mul_tmul, swapMul_one_right, mulRightK_tmul, mulLeftH_tmul, mul_one]; rfl

private lemma mulTensor_one_left (w : H ⊗[R] K) : mulTensor P hSH ((1 : H) ⊗ₜ[R] 1) w = w :=
  w.inductionOn (fun _ _ ↦ by simp [swapMul_one_left])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv]

private lemma mulTensor_one_right (w : H ⊗[R] K) : mulTensor P hSH w ((1 : H) ⊗ₜ[R] 1) = w :=
  w.inductionOn (fun _ _ ↦ by simp [swapMul_one_right])
    fun _ _ hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]

/-- Associative unital `Semiring` structure on `DrinfeldDouble P hSH`. -/
noncomputable instance instSemiring : Semiring (DrinfeldDouble P hSH) where
  __ := instAddCommMonoid; __ := instOne; __ := instMul; __ := instNatCast
  left_distrib x y z := DrinfeldDouble.ext (map_add _ y.toTensor z.toTensor)
  right_distrib x y z :=
    DrinfeldDouble.ext (DFunLike.congr_fun (map_add (mulTensor P hSH) x.toTensor y.toTensor) _)
  zero_mul x := DrinfeldDouble.ext (by change mulTensor P hSH 0 x.toTensor = 0; simp)
  mul_zero x := DrinfeldDouble.ext (by change mulTensor P hSH x.toTensor 0 = 0; simp)
  mul_assoc x y z := DrinfeldDouble.ext (mulTensor_assoc P hSH x.toTensor y.toTensor z.toTensor)
  one_mul x := DrinfeldDouble.ext (by exact mulTensor_one_left x.toTensor)
  mul_one x := DrinfeldDouble.ext (by exact mulTensor_one_right x.toTensor)
  natCast_zero := DrinfeldDouble.ext (by change ((0 : ℕ) : H) ⊗ₜ[R] (1 : K) = 0; simp)
  natCast_succ n := DrinfeldDouble.ext (by
    change ((n + 1 : ℕ) : H) ⊗ₜ[R] (1 : K) = ((n : ℕ) : H) ⊗ₜ[R] (1 : K) + (1 : H) ⊗ₜ[R] (1 : K)
    rw [Nat.cast_succ, _root_.TensorProduct.add_tmul])

/-- Associative unital `R`-algebra structure on `DrinfeldDouble P hSH`. -/
noncomputable instance instAlgebra : Algebra R (DrinfeldDouble P hSH) :=
  Algebra.ofModule
    (fun r x y ↦ DrinfeldDouble.ext
      (DFunLike.congr_fun (map_smul (mulTensor P hSH) r x.toTensor) y.toTensor))
    (fun r x y ↦ DrinfeldDouble.ext (map_smul (mulTensor P hSH x.toTensor) r y.toTensor))

/-- Action of `algebraMap R (DrinfeldDouble P hSH) r` on the `H`-factor. -/
@[simp, grind =]
theorem algebraMap_apply (r : R) :
    algebraMap R (DrinfeldDouble P hSH) r = tmul (algebraMap R H r) 1 := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact DrinfeldDouble.ext (by simp [one_def, _root_.TensorProduct.smul_tmul'])

end AlgebraInstances

section RingInstance

variable {R H K : Type*} [CommRing R] [Ring H] [HopfAlgebra R H] [Ring K] [Bialgebra R K]
  {P : HopfPairing R H K} {hSH : Function.Bijective (antipode R : H →ₗ[R] H)}

/-- Additive commutative group structure on `DrinfeldDouble P hSH` over rings. -/
noncomputable instance instAddCommGroup : AddCommGroup (DrinfeldDouble P hSH) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toTensor⟩; sub x y := ⟨x.toTensor - y.toTensor⟩; zsmul z x := ⟨z • x.toTensor⟩
  neg_add_cancel x := DrinfeldDouble.ext (neg_add_cancel x.toTensor)
  sub_eq_add_neg x y := DrinfeldDouble.ext (sub_eq_add_neg x.toTensor y.toTensor)
  zsmul_zero' x := DrinfeldDouble.ext (zero_zsmul x.toTensor)
  zsmul_succ' n x := DrinfeldDouble.ext (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := DrinfeldDouble.ext (SubNegMonoid.zsmul_neg' n x.toTensor)

/-- Integer cast into `DrinfeldDouble P hSH`. -/
noncomputable instance instIntCast : IntCast (DrinfeldDouble P hSH) := ⟨fun z ↦ ⟨(z : H) ⊗ₜ[R] 1⟩⟩

/-- Associative unital `Ring` structure on `DrinfeldDouble P hSH` over rings. -/
noncomputable instance instRing : Ring (DrinfeldDouble P hSH) where
  __ := instSemiring; __ := instAddCommGroup; __ := instIntCast
  intCast_ofNat n := DrinfeldDouble.ext (by
    change ((n : ℤ) : H) ⊗ₜ[R] (1 : K) = (n : H) ⊗ₜ[R] (1 : K); rw [Int.cast_natCast])
  intCast_negSucc n := DrinfeldDouble.ext (by
    change ((Int.negSucc n : ℤ) : H) ⊗ₜ[R] (1 : K) = -(((n + 1 : ℕ) : H) ⊗ₜ[R] (1 : K))
    rw [Int.cast_negSucc, _root_.TensorProduct.neg_tmul])

end RingInstance

end DrinfeldDouble

end HopfAlgebra
