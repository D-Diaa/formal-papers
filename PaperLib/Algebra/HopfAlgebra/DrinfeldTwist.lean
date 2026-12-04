module

public import PaperLib.Algebra.Bialgebra.SkewPairing
public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.Convolution

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Antipode Bijectivity and Basis-Free Drinfeld Twisting Maps

Over a commutative ring $k$, this module records antipode involutivity and bijectivity for
commutative Hopf algebras, the inverse-antipode pairing compatibility for skew bialgebra
pairings, and the basis-free Drinfeld twisting map
$$\tau^{\bowtie} : H \to_k A \to_k A \otimes_k H, \qquad
h \otimes b \mapsto \sum_{(h),(b)} \tau(h_{(1)}, b_{(1)})\,\tau(h_{(3)}, S_A(b_{(3)}))\,
(b_{(2)} \otimes h_{(2)}),$$
together with its unit, counit, left/right multiplication, and comultiplication compatibility laws.

## Main declarations

- `HopfAlgebra.antipode_antipode_of_isComm`, `HopfAlgebra.antipode_involutive_of_isComm`,
  `HopfAlgebra.antipode_bijective_of_isComm`: antipode involutivity and bijectivity for
  commutative Hopf algebras.
- `Bialgebra.IsSkewPairing.pair_antipode_right_eq_pair_inverseAntipode_left`:
  $\tau(S_H^{-1}(h), a) = \tau(h, S_A(a))$ when $S_H$ is bijective.
- `HopfAlgebra.drinfeldTwistMap`, `HopfAlgebra.drinfeldTwistRightStep`,
  `HopfAlgebra.drinfeldTwistLeftStep`, `HopfAlgebra.drinfeldTwistTensorMap`: basis-free
  Drinfeld twisting map and its step operators.
- `HopfAlgebra.drinfeldTwistMap_one_left`, `HopfAlgebra.drinfeldTwistMap_one_right`,
  `HopfAlgebra.counit_drinfeldTwistMap`, `HopfAlgebra.drinfeldTwistMap_mul_right`,
  `HopfAlgebra.drinfeldTwistMap_mul_left`, `HopfAlgebra.comul_drinfeldTwistMap`: unitality,
  counitality, multiplicativity, and comultiplicativity of `drinfeldTwistMap`.
-/

public section

open scoped Coalgebra TensorProduct
open Coalgebra WithConv

universe u v w

/-! ### 1. Antipode bijectivity for commutative Hopf algebras and skew-pairing inverse laws -/

namespace HopfAlgebra

section CommAntipode

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Over a commutative ring $R$, the antipode of a commutative $R$-Hopf algebra is involutive:
$S(S(h)) = h$ for all $h \in H$. -/
@[grind =] theorem antipode_antipode_of_isComm (h : H) :
    antipode R (antipode R h) = h := by
  have h1 : toConv (antipode R ∘ₗ antipode R) * toConv (antipode R) =
      (1 : WithConv (H →ₗ[R] H)) := by
    ext x
    rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply]
    have hterm : ∀ i ∈ (ℛ R x).index,
        (toConv (antipode R ∘ₗ antipode R)) ((ℛ R x).left i) *
          (toConv (antipode R)) ((ℛ R x).right i) =
        antipode R ((ℛ R x).right i * antipode R ((ℛ R x).left i)) := fun i _ ↦ by
      change antipode R (antipode R _) * antipode R _ = _
      rw [← antipode_mul_antidistrib]
    rw [Finset.sum_congr rfl hterm]
    have hcomm : ∑ i ∈ (ℛ R x).index, (ℛ R x).right i * antipode R ((ℛ R x).left i) =
        algebraMap R H (counit (R := R) x) := by
      have hm := sum_antipode_mul_eq_algebraMap_counit (R := R) (ℛ R x)
      simpa only [mul_comm] using hm
    rw [← map_sum, hcomm, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
  exact LinearMap.congr_fun
    (toConv_injective (left_inv_eq_right_inv h1 LinearMap.antipode_mul_id)) h

/-- In any commutative $R$-Hopf algebra, the antipode is involutive. -/
theorem antipode_involutive_of_isComm : Function.Involutive (antipode R : H → H) :=
  antipode_antipode_of_isComm

/-- In any commutative $R$-Hopf algebra, the antipode is bijective. -/
theorem antipode_bijective_of_isComm : Function.Bijective (antipode R : H →ₗ[R] H) :=
  (antipode_involutive_of_isComm (R := R) (H := H)).bijective

end CommAntipode

end HopfAlgebra

namespace Bialgebra.IsSkewPairing

section SkewAntipode

variable {k : Type u} {H : Type v} {A : Type w} [CommRing k]
  [Ring H] [HopfAlgebra k H] [Ring A] [HopfAlgebra k A]

private noncomputable def tensorCoalgMap (Q : H →ₗ[k] A →ₗ[k] k) :
    WithConv (H ⊗[k] A →ₗ[k] k) :=
  toConv (_root_.TensorProduct.lift <| LinearMap.mk₂ k (fun h a ↦ Q h a)
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by rw [map_add])
    (fun _ _ _ ↦ by rw [map_smul]))

private lemma convMul_tensorCoalgMap {Q₁ Q₂ : H →ₗ[k] A →ₗ[k] k} (h : H) (a : A) :
    (tensorCoalgMap (k := k) (H := H) (A := A) Q₁ *
        tensorCoalgMap (k := k) (H := H) (A := A) Q₂).ofConv (h ⊗ₜ[k] a) =
      ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k a).index,
        Q₁ ((ℛ k h).left i) ((ℛ k a).left j) * Q₂ ((ℛ k h).right i) ((ℛ k a).right j) := by
  let rh := ℛ k h
  let ra := ℛ k a
  let rha : Coalgebra.Repr k (h ⊗ₜ[k] a) ((H × H) × (A × A)) :=
    { index := rh.index ×ˢ ra.index
      left := fun p ↦ rh.left p.1 ⊗ₜ[k] ra.left p.2
      right := fun p ↦ rh.right p.1 ⊗ₜ[k] ra.right p.2
      eq := by
        rw [_root_.TensorProduct.comul_tmul, ← rh.eq, ← ra.eq,
          _root_.TensorProduct.sum_tmul, map_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul] }
  rw [rha.convMul_apply]
  exact Finset.sum_product (s := rh.index) (t := ra.index)
    (f := fun p ↦ (tensorCoalgMap Q₁).ofConv (rh.left p.1 ⊗ₜ[k] ra.left p.2) *
      (tensorCoalgMap Q₂).ofConv (rh.right p.1 ⊗ₜ[k] ra.right p.2))

private lemma tensorCoalgMap_mul_antipode_eq_one
    {τ : H →ₗ[k] A →ₗ[k] k} (hτ : IsSkewPairing τ) :
    tensorCoalgMap (k := k) (H := H) (A := A) τ *
      tensorCoalgMap (k := k) (H := H) (A := A) (τ.compl₂ (HopfAlgebra.antipode k)) = 1 := by
  let P_R : H →ₗ[k] A →ₗ[k] k := τ.compl₂ (HopfAlgebra.antipode k)
  refine WithConv.ext <| LinearMap.ext fun x ↦ ?_
  induction x using _root_.TensorProduct.inductionOn with
  | tmul h a =>
    rw [convMul_tensorCoalgMap]
    have hstep : ∀ j ∈ (ℛ k a).index,
        ∑ i ∈ (ℛ k h).index, τ ((ℛ k h).left i) ((ℛ k a).left j) *
          P_R ((ℛ k h).right i) ((ℛ k a).right j) =
        τ h ((ℛ k a).left j * HopfAlgebra.antipode k ((ℛ k a).right j)) := fun j _ ↦ by
      rw [hτ.pair_mul_right, ← (ℛ k h).eq, map_sum, LinearMap.sum_apply]
      exact (Finset.sum_congr rfl fun _ _ ↦ by simp [P_R, tensorPairing_tmul]).symm
    rw [Finset.sum_comm]
    have hsum : ∑ j ∈ (ℛ k a).index, ∑ i ∈ (ℛ k h).index,
        τ ((ℛ k h).left i) ((ℛ k a).left j) * P_R ((ℛ k h).right i) ((ℛ k a).right j) =
        τ h (∑ j ∈ (ℛ k a).index, (ℛ k a).left j * HopfAlgebra.antipode k ((ℛ k a).right j)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl hstep
    rw [hsum, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ k a),
      Algebra.algebraMap_eq_smul_one, map_smul, hτ.pair_one_right, smul_eq_mul, mul_comm,
      LinearMap.convOne_apply, _root_.TensorProduct.counit_tmul, smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

private lemma antipode_tensorCoalgMap_mul_eq_one
    {τ : H →ₗ[k] A →ₗ[k] k} (hτ : IsSkewPairing τ) :
    tensorCoalgMap (k := k) (H := H) (A := A) (τ.compl₂ (HopfAlgebra.antipode k)) *
      tensorCoalgMap (k := k) (H := H) (A := A) τ = 1 := by
  let P_R : H →ₗ[k] A →ₗ[k] k := τ.compl₂ (HopfAlgebra.antipode k)
  refine WithConv.ext <| LinearMap.ext fun x ↦ ?_
  induction x using _root_.TensorProduct.inductionOn with
  | tmul h a =>
    rw [convMul_tensorCoalgMap]
    have hstep : ∀ j ∈ (ℛ k a).index,
        ∑ i ∈ (ℛ k h).index, P_R ((ℛ k h).left i) ((ℛ k a).left j) *
          τ ((ℛ k h).right i) ((ℛ k a).right j) =
        τ h (HopfAlgebra.antipode k ((ℛ k a).left j) * (ℛ k a).right j) := fun j _ ↦ by
      rw [hτ.pair_mul_right, ← (ℛ k h).eq, map_sum, LinearMap.sum_apply]
      exact (Finset.sum_congr rfl fun _ _ ↦ by simp [P_R, tensorPairing_tmul]).symm
    rw [Finset.sum_comm]
    have hsum : ∑ j ∈ (ℛ k a).index, ∑ i ∈ (ℛ k h).index,
        P_R ((ℛ k h).left i) ((ℛ k a).left j) * τ ((ℛ k h).right i) ((ℛ k a).right j) =
        τ h (∑ j ∈ (ℛ k a).index, HopfAlgebra.antipode k ((ℛ k a).left j) * (ℛ k a).right j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl hstep
    rw [hsum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ k a),
      Algebra.algebraMap_eq_smul_one, map_smul, hτ.pair_one_right, smul_eq_mul, mul_comm,
      LinearMap.convOne_apply, _root_.TensorProduct.counit_tmul, smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

/-- Every skew pairing $\tau : H \to_k A \to_k k$ between Hopf algebras satisfies
$\tau(S_H^{-1}(h), a) = \tau(h, S_A(a))$ whenever $S_H$ is bijective. -/
theorem pair_antipode_right_eq_pair_inverseAntipode_left {τ : H →ₗ[k] A →ₗ[k] k}
    (hτ : IsSkewPairing τ) (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (h : H) (a : A) :
    τ h (HopfAlgebra.antipode k a) = τ (TauCeti.HopfAlgebra.inverseAntipode hS h) a := by
  let P_L : H →ₗ[k] A →ₗ[k] k := τ.comp (TauCeti.HopfAlgebra.inverseAntipode hS)
  have hright := tensorCoalgMap_mul_antipode_eq_one hτ
  have hleft : tensorCoalgMap (k := k) (H := H) (A := A) P_L *
      tensorCoalgMap (k := k) (H := H) (A := A) τ = 1 := by
    refine WithConv.ext <| LinearMap.ext fun x ↦ ?_
    induction x using _root_.TensorProduct.inductionOn with
    | tmul h a =>
      rw [convMul_tensorCoalgMap]
      have hterm : ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k a).index,
          P_L ((ℛ k h).left i) ((ℛ k a).left j) *
            τ ((ℛ k h).right i) ((ℛ k a).right j) =
          τ (∑ i ∈ (ℛ k h).index,
              (ℛ k h).right i * TauCeti.HopfAlgebra.inverseAntipode hS ((ℛ k h).left i)) a := by
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hτ.pair_mul_left, Coalgebra.comulOp_apply, ← (ℛ k a).eq, map_sum, map_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
        simp only [P_L, LinearMap.comp_apply, tensorPairing_tmul, _root_.TensorProduct.comm_tmul,
          mul_comm]
      have hinv := TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply hS h
      rw [← (ℛ k h).eq, map_sum, map_sum, map_sum] at hinv
      have hinv' : ∑ i ∈ (ℛ k h).index,
          (ℛ k h).right i * TauCeti.HopfAlgebra.inverseAntipode hS ((ℛ k h).left i) =
          algebraMap k H (Coalgebra.counit (R := k) h) := hinv
      rw [hterm, hinv', Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
        hτ.pair_one_left, smul_eq_mul, LinearMap.convOne_apply, _root_.TensorProduct.counit_tmul,
        smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  have heq := congrArg (fun f ↦ f.ofConv (h ⊗ₜ[k] a)) (left_inv_eq_right_inv hleft hright)
  exact heq.symm

end SkewAntipode

end Bialgebra.IsSkewPairing

/-! ### 2. Basis-free Drinfeld twisting map and compatibility laws -/

namespace HopfAlgebra

section CoalgebraAux

variable {k : Type*} [CommSemiring k]

private lemma lid_rid_counit_comulTwo {C : Type*} [AddCommMonoid C] [Module k C]
    [Coalgebra k C] (c : C) :
    ((_root_.TensorProduct.lid k C).toLinearMap ∘ₗ
        (_root_.TensorProduct.rid k (k ⊗[k] C)).toLinearMap ∘ₗ
        _root_.TensorProduct.map
          (_root_.TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id)
          (Coalgebra.counit (R := k))) (Coalgebra.comulTwo k C c) = c := by
  rw [Coalgebra.comulTwo_apply]
  have hstep (x y : C) :
      ((_root_.TensorProduct.lid k C).toLinearMap ∘ₗ
          (_root_.TensorProduct.rid k (k ⊗[k] C)).toLinearMap ∘ₗ
          _root_.TensorProduct.map
            (_root_.TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id)
            (Coalgebra.counit (R := k)))
        ((Coalgebra.comul (R := k) (A := C)).rTensor C (x ⊗ₜ[k] y)) =
      Coalgebra.counit (R := k) y • x := by
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
      LinearEquiv.coe_coe, _root_.TensorProduct.rid_tmul, ← LinearMap.rTensor_def]
    rw [map_smul, Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul]
  have hsum :
      ((_root_.TensorProduct.lid k C).toLinearMap ∘ₗ
          (_root_.TensorProduct.rid k (k ⊗[k] C)).toLinearMap ∘ₗ
          _root_.TensorProduct.map
            (_root_.TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id)
            (Coalgebra.counit (R := k)))
        ((Coalgebra.comul (R := k) (A := C)).rTensor C (Coalgebra.comul c)) =
      (_root_.TensorProduct.rid k C).toLinearMap
        ((Coalgebra.counit (R := k)).lTensor C (Coalgebra.comul c)) := by
    induction Coalgebra.comul (R := k) c using _root_.TensorProduct.inductionOn with
    | tmul x y => rw [hstep]; simp [LinearMap.lTensor_tmul]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [hsum, Coalgebra.lTensor_counit_comul]
  simp only [LinearEquiv.coe_coe, _root_.TensorProduct.rid_tmul, one_smul]

variable (k) in
private noncomputable def midCounit (C : Type*) [AddCommMonoid C] [Module k C]
    [Coalgebra k C] : ((C ⊗[k] C) ⊗[k] C) →ₗ[k] C ⊗[k] C :=
  ((_root_.TensorProduct.rid k C).toLinearMap ∘ₗ
    _root_.TensorProduct.map LinearMap.id (Coalgebra.counit (R := k))).rTensor C

@[simp] private lemma midCounit_tmul {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (c₁ c₂ c₃ : C) :
    midCounit k C ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) = (Coalgebra.counit (R := k) c₂ • c₁) ⊗ₜ[k] c₃ := by
  simp [midCounit]

private lemma midCounit_comulTwo {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (c : C) : midCounit k C (Coalgebra.comulTwo k C c) = Coalgebra.comul (R := k) c := by
  have h1 : ((_root_.TensorProduct.rid k C).toLinearMap ∘ₗ
      _root_.TensorProduct.map (LinearMap.id : C →ₗ[k] C) (Coalgebra.counit (R := k))) ∘ₗ
      Coalgebra.comul (R := k) (A := C) = LinearMap.id := by
    rw [LinearMap.comp_assoc, ← LinearMap.lTensor_def, Coalgebra.lTensor_counit_comp_comul]
    ext x; simp
  rw [Coalgebra.comulTwo_apply, midCounit, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h1,
    LinearMap.rTensor_id, LinearMap.id_apply]

variable (k) in
private noncomputable def comulTwoAlgHom (C : Type*) [Semiring C]
    [Bialgebra k C] : C →ₐ[k] (C ⊗[k] C) ⊗[k] C :=
  (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k C) (AlgHom.id k C)).comp
    (Bialgebra.comulAlgHom k C)

private lemma comulTwo_mul {C : Type*} [Semiring C] [Bialgebra k C] (c₁ c₂ : C) :
    Coalgebra.comulTwo k C (c₁ * c₂) =
      Coalgebra.comulTwo k C c₁ * Coalgebra.comulTwo k C c₂ :=
  map_mul (comulTwoAlgHom k C) c₁ c₂

variable (k) in
private noncomputable def comulFiveLeft (C : Type*) [AddCommMonoid C]
    [Module k C] [Coalgebra k C] :
    C →ₗ[k] ((C ⊗[k] C) ⊗[k] C) ⊗[k] (C ⊗[k] C) :=
  _root_.TensorProduct.map ((Coalgebra.comul (R := k) (A := C)).rTensor C)
    (Coalgebra.comul (R := k) (A := C)) ∘ₗ Coalgebra.comulTwo k C

variable (k) in
private noncomputable def comulFiveMid (C : Type*) [AddCommMonoid C]
    [Module k C] [Coalgebra k C] :
    C →ₗ[k] (C ⊗[k] ((C ⊗[k] C) ⊗[k] C)) ⊗[k] C :=
  ((Coalgebra.comulTwo k C).lTensor C).rTensor C ∘ₗ Coalgebra.comulTwo k C

variable (k) in
private noncomputable def reassocFive (C : Type*) [AddCommMonoid C]
    [Module k C] :
    (C ⊗[k] ((C ⊗[k] C) ⊗[k] C)) ⊗[k] C →ₗ[k] ((C ⊗[k] C) ⊗[k] C) ⊗[k] (C ⊗[k] C) :=
  (_root_.TensorProduct.assoc k ((C ⊗[k] C) ⊗[k] C) C C).toLinearMap ∘ₗ
    (((_root_.TensorProduct.assoc k C C C).symm.toLinearMap.rTensor C ∘ₗ
      (_root_.TensorProduct.assoc k C (C ⊗[k] C) C).symm.toLinearMap).rTensor C)

private lemma reassocFive_comp_comulFiveMid {C : Type*} [AddCommMonoid C] [Module k C]
    [Coalgebra k C] :
    reassocFive k C ∘ₗ comulFiveMid k C = comulFiveLeft k C := by
  simp only [reassocFive, comulFiveMid, comulFiveLeft, Coalgebra.comulTwo_def]
  simp only [coassoc_simps]

variable (k) in
private noncomputable def comulFour (C : Type*) [AddCommMonoid C]
    [Module k C] [Coalgebra k C] :
    C →ₗ[k] (C ⊗[k] (C ⊗[k] C)) ⊗[k] C :=
  ((Coalgebra.comul (R := k) (A := C)).lTensor C).rTensor C ∘ₗ Coalgebra.comulTwo k C

variable (k) in
private noncomputable def comulFourSplit (C : Type*) [AddCommMonoid C]
    [Module k C] [Coalgebra k C] :
    C →ₗ[k] (C ⊗[k] C) ⊗[k] (C ⊗[k] C) :=
  _root_.TensorProduct.map (Coalgebra.comul (R := k) (A := C))
    (Coalgebra.comul (R := k) (A := C)) ∘ₗ Coalgebra.comul (R := k) (A := C)

variable (k) in
private noncomputable def reassocFour (C : Type*) [AddCommMonoid C]
    [Module k C] :
    (C ⊗[k] (C ⊗[k] C)) ⊗[k] C →ₗ[k] (C ⊗[k] C) ⊗[k] (C ⊗[k] C) :=
  (_root_.TensorProduct.assoc k (C ⊗[k] C) C C).toLinearMap ∘ₗ
    ((_root_.TensorProduct.assoc k C C C).symm.toLinearMap.rTensor C)

private lemma reassocFour_comp_comulFour {C : Type*} [AddCommMonoid C] [Module k C]
    [Coalgebra k C] :
    reassocFour k C ∘ₗ comulFour k C = comulFourSplit k C := by
  simp only [reassocFour, comulFour, comulFourSplit, Coalgebra.comulTwo_def]
  simp only [coassoc_simps]

variable (k) in
private noncomputable def reassocSix (C : Type*) [AddCommMonoid C]
    [Module k C] :
    ((C ⊗[k] C) ⊗[k] (C ⊗[k] C)) ⊗[k] (C ⊗[k] C) →ₗ[k]
      ((C ⊗[k] C) ⊗[k] C) ⊗[k] ((C ⊗[k] C) ⊗[k] C) :=
  _root_.TensorProduct.map LinearMap.id
      (_root_.TensorProduct.assoc k C C C).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.assoc k ((C ⊗[k] C) ⊗[k] C) C (C ⊗[k] C)).toLinearMap ∘ₗ
    ((_root_.TensorProduct.assoc k (C ⊗[k] C) C C).symm.toLinearMap.rTensor (C ⊗[k] C))

private lemma reassocSix_comp_comulFiveLeft {C : Type*} [AddCommMonoid C] [Module k C]
    [Coalgebra k C] :
    reassocSix k C ∘ₗ
      (_root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := k) (A := C))).rTensor
        (C ⊗[k] C) ∘ₗ
      comulFiveLeft k C =
    _root_.TensorProduct.map (Coalgebra.comulTwo k C) (Coalgebra.comulTwo k C) ∘ₗ
      Coalgebra.comul (R := k) (A := C) := by
  simp only [reassocSix, comulFiveLeft, Coalgebra.comulTwo_def]
  simp only [coassoc_simps]

private lemma rid_counit_comulFiveLeft {C : Type*} [AddCommMonoid C] [Module k C]
    [Coalgebra k C] :
    (((_root_.TensorProduct.rid k (C ⊗[k] C)).toLinearMap ∘ₗ
        _root_.TensorProduct.map (LinearMap.id : C ⊗[k] C →ₗ[k] C ⊗[k] C)
          (Coalgebra.counit (R := k))).rTensor
        (C ⊗[k] C)) ∘ₗ
      comulFiveLeft k C = comulFourSplit k C := by
  have h1 : ((_root_.TensorProduct.rid k (C ⊗[k] C)).toLinearMap ∘ₗ
      _root_.TensorProduct.map (LinearMap.id : C ⊗[k] C →ₗ[k] C ⊗[k] C)
        (Coalgebra.counit (R := k))) ∘ₗ Coalgebra.comulTwo k C =
      Coalgebra.comul (R := k) (A := C) := by
    ext c
    simp only [LinearMap.comp_apply, Coalgebra.comulTwo_apply]
    have hl := Coalgebra.lTensor_counit_comul (R := k) c
    have hstep (x y : C) :
        ((_root_.TensorProduct.rid k (C ⊗[k] C)).toLinearMap ∘ₗ
            _root_.TensorProduct.map (LinearMap.id : C ⊗[k] C →ₗ[k] C ⊗[k] C)
              (Coalgebra.counit (R := k)))
          ((Coalgebra.comul (R := k) (A := C)).rTensor C (x ⊗ₜ[k] y)) =
        Coalgebra.comul (R := k)
          ((_root_.TensorProduct.rid k C).toLinearMap (x ⊗ₜ[k] Coalgebra.counit (R := k) y)) := by
      simp [map_smul]
    have hsum :
        ((_root_.TensorProduct.rid k (C ⊗[k] C)).toLinearMap ∘ₗ
            _root_.TensorProduct.map (LinearMap.id : C ⊗[k] C →ₗ[k] C ⊗[k] C)
              (Coalgebra.counit (R := k)))
          ((Coalgebra.comul (R := k) (A := C)).rTensor C (Coalgebra.comul (R := k) c)) =
        Coalgebra.comul (R := k)
          ((_root_.TensorProduct.rid k C).toLinearMap
            ((Coalgebra.counit (R := k)).lTensor C (Coalgebra.comul (R := k) c))) := by
      induction Coalgebra.comul (R := k) c using _root_.TensorProduct.inductionOn with
      | tmul x y => rw [hstep]; simp [LinearMap.lTensor_tmul]
      | add u v hu hv => simp only [map_add, hu, hv]
    change ((_root_.TensorProduct.rid k (C ⊗[k] C)).toLinearMap ∘ₗ
        _root_.TensorProduct.map (LinearMap.id : C ⊗[k] C →ₗ[k] C ⊗[k] C)
          (Coalgebra.counit (R := k)))
        ((Coalgebra.comul (R := k) (A := C)).rTensor C (Coalgebra.comul (R := k) c)) = _
    rw [hsum, hl]
    simp only [LinearEquiv.coe_coe, _root_.TensorProduct.rid_tmul, one_smul]
  simp only [comulFiveLeft, Coalgebra.comulTwo_def, LinearMap.rTensor_def]
  simp only [Coalgebra.comulTwo_def, LinearMap.rTensor_def] at h1
  rw [← LinearMap.comp_assoc _ (_root_.TensorProduct.map (_root_.TensorProduct.map _ _) _),
    ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
    ← LinearMap.comp_assoc _ (_root_.TensorProduct.map _ LinearMap.id),
    ← _root_.TensorProduct.map_comp, LinearMap.comp_id, LinearMap.comp_assoc, h1]
  rfl

end CoalgebraAux

section DrinfeldTwist

variable {k : Type u} {A : Type v} {H : Type w} [CommRing k]
  [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H]

private noncomputable def tripleTwistContract (τ : H →ₗ[k] A →ₗ[k] k) :
    ((H ⊗[k] H) ⊗[k] H) →ₗ[k] ((A ⊗[k] A) ⊗[k] A) →ₗ[k] A ⊗[k] H :=
  (LinearMap.llcomp k ((A ⊗[k] A) ⊗[k] A) ((k ⊗[k] (A ⊗[k] H)) ⊗[k] k) (A ⊗[k] H)
    ((_root_.TensorProduct.lid k (A ⊗[k] H)).toLinearMap ∘ₗ
      (_root_.TensorProduct.rid k (k ⊗[k] (A ⊗[k] H))).toLinearMap)).comp <|
    (_root_.TensorProduct.homTensorHomMap (RingHom.id k) (A ⊗[k] A) A
        (k ⊗[k] (A ⊗[k] H)) k).comp <|
      _root_.TensorProduct.map
        ((_root_.TensorProduct.homTensorHomMap (RingHom.id k) A A k (A ⊗[k] H)).comp
          (_root_.TensorProduct.map τ
            (LinearMap.llcomp k A (H ⊗[k] A) (A ⊗[k] H)
              (_root_.TensorProduct.comm k H A).toLinearMap ∘ₗ
              (_root_.TensorProduct.mk k H A))))
        (τ.compl₂ (HopfAlgebra.antipode k))

@[simp] private lemma tripleTwistContract_tmul (τ : H →ₗ[k] A →ₗ[k] k)
    (h₁ h₂ h₃ : H) (b₁ b₂ b₃ : A) :
    tripleTwistContract τ ((h₁ ⊗ₜ[k] h₂) ⊗ₜ[k] h₃) ((b₁ ⊗ₜ[k] b₂) ⊗ₜ[k] b₃) =
      (τ h₁ b₁ * τ h₃ (HopfAlgebra.antipode k b₃)) • (b₂ ⊗ₜ[k] h₂) := by
  simp only [tripleTwistContract, LinearMap.comp_apply, LinearMap.llcomp_apply,
    _root_.TensorProduct.map_tmul, _root_.TensorProduct.homTensorHomMap_apply,
    _root_.TensorProduct.mk_apply, mul_comm (τ h₁ b₁)]
  rfl

variable (k) in
/-- Basis-free Drinfeld twisting map $H \to_k A \to_k A \otimes_k H$ given by
$h \otimes b \mapsto \sum_{(h),(b)} \tau(h_{(1)}, b_{(1)})\,\tau(h_{(3)}, S_A(b_{(3)}))\,
(b_{(2)} \otimes h_{(2)})$. -/
noncomputable def drinfeldTwistMap (τ : H →ₗ[k] A →ₗ[k] k) : H →ₗ[k] A →ₗ[k] A ⊗[k] H :=
  ((tripleTwistContract τ).comp (Coalgebra.comulTwo k H)).compl₂ (Coalgebra.comulTwo k A)

private lemma drinfeldTwistMap_def (τ : H →ₗ[k] A →ₗ[k] k) (h : H) (b : A) :
    drinfeldTwistMap k τ h b =
      tripleTwistContract τ (Coalgebra.comulTwo k H h) (Coalgebra.comulTwo k A b) :=
  rfl

/-- Left unitality of `HopfAlgebra.drinfeldTwistMap`: twisting `1 : H` against `b : A` gives
`b ⊗ₜ[k] 1`. -/
@[simp, grind =] theorem drinfeldTwistMap_one_left {τ : H →ₗ[k] A →ₗ[k] k}
    (hτ : Bialgebra.IsSkewPairing τ) (b : A) :
    drinfeldTwistMap k τ 1 b = b ⊗ₜ[k] (1 : H) := by
  have h1 : Coalgebra.comulTwo k H (1 : H) = ((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H) := by
    simp [Coalgebra.comulTwo_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  rw [drinfeldTwistMap_def, h1]
  have hred (z : (A ⊗[k] A) ⊗[k] A) :
      tripleTwistContract τ (((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) z =
        (((_root_.TensorProduct.mk k A H).flip (1 : H)) ∘ₗ
          (_root_.TensorProduct.lid k A).toLinearMap ∘ₗ
          (_root_.TensorProduct.rid k (k ⊗[k] A)).toLinearMap ∘ₗ
          _root_.TensorProduct.map
            (_root_.TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id)
            (Coalgebra.counit (R := k))) z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul u b₃ =>
      induction u using _root_.TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        simp [tripleTwistContract_tmul, hτ.pair_one_left, _root_.TensorProduct.smul_tmul',
          mul_comm]
      | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  rw [hred, LinearMap.comp_apply, lid_rid_counit_comulTwo]
  rfl

/-- Right unitality of `HopfAlgebra.drinfeldTwistMap`: twisting `h : H` against `1 : A` gives
`1 ⊗ₜ[k] h`. -/
@[simp, grind =] theorem drinfeldTwistMap_one_right {τ : H →ₗ[k] A →ₗ[k] k}
    (hτ : Bialgebra.IsSkewPairing τ) (h : H) :
    drinfeldTwistMap k τ h (1 : A) = (1 : A) ⊗ₜ[k] h := by
  have h1 : Coalgebra.comulTwo k A (1 : A) = ((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) := by
    simp [Coalgebra.comulTwo_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  rw [drinfeldTwistMap_def, h1]
  have hred (z : (H ⊗[k] H) ⊗[k] H) :
      tripleTwistContract τ z (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) =
        ((_root_.TensorProduct.mk k A H (1 : A)) ∘ₗ
          (_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
          (_root_.TensorProduct.rid k (k ⊗[k] H)).toLinearMap ∘ₗ
          _root_.TensorProduct.map
            (_root_.TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id)
            (Coalgebra.counit (R := k))) z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul u h₃ =>
      induction u using _root_.TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        simp [tripleTwistContract_tmul, hτ.pair_one_right, _root_.TensorProduct.smul_tmul',
          mul_comm]
      | add _ _ hx hy =>
        simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [hred, LinearMap.comp_apply, lid_rid_counit_comulTwo]
  rfl

/-- Counitality of `HopfAlgebra.drinfeldTwistMap`: applying the tensor counit to
`drinfeldTwistMap k τ h b` yields `counit h * counit b`. -/
@[simp, grind =] theorem counit_drinfeldTwistMap {τ : H →ₗ[k] A →ₗ[k] k}
    (hτ : Bialgebra.IsSkewPairing τ) (h : H) (b : A) :
    Coalgebra.counit (R := k) (drinfeldTwistMap k τ h b) =
      Coalgebra.counit (R := k) h * Coalgebra.counit (R := k) b := by
  have h1 (zh : (H ⊗[k] H) ⊗[k] H) (za : (A ⊗[k] A) ⊗[k] A) :
      Coalgebra.counit (R := k) (tripleTwistContract τ zh za) =
        Bialgebra.tensorPairing τ (τ.compl₂ (HopfAlgebra.antipode k))
          (midCounit k H zh) (midCounit k A za) := by
    induction zh using _root_.TensorProduct.inductionOn with
    | tmul u h₃ =>
      induction u using _root_.TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        induction za using _root_.TensorProduct.inductionOn with
        | tmul v b₃ =>
          induction v using _root_.TensorProduct.inductionOn with
          | tmul b₁ b₂ =>
            simp only [tripleTwistContract_tmul, map_smul, _root_.TensorProduct.counit_tmul,
              smul_eq_mul, midCounit_tmul, Bialgebra.tensorPairing_tmul, LinearMap.compl₂_apply]
            simp only [LinearMap.smul_apply, smul_eq_mul]
            ring
          | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
        | add _ _ hx hy => simp only [map_add, hx, hy]
      | add _ _ hx hy =>
        simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [drinfeldTwistMap_def, h1, midCounit_comulTwo, midCounit_comulTwo]
  have hconv := Bialgebra.IsSkewPairing.tensorCoalgMap_mul_antipode_eq_one hτ
  have hmul : Bialgebra.tensorPairing τ (τ.compl₂ (HopfAlgebra.antipode k))
      (Coalgebra.comul (R := k) h) (Coalgebra.comul (R := k) b) =
      (Bialgebra.IsSkewPairing.tensorCoalgMap (k := k) (H := H) (A := A) τ *
        Bialgebra.IsSkewPairing.tensorCoalgMap (k := k) (H := H) (A := A)
          (τ.compl₂ (HopfAlgebra.antipode k))).ofConv (h ⊗ₜ[k] b) := by
    rw [Bialgebra.IsSkewPairing.convMul_tensorCoalgMap
        (k := k) (H := H) (A := A) (Q₁ := τ) (Q₂ := τ.compl₂ (HopfAlgebra.antipode k)),
      ← (ℛ k h).eq, ← (ℛ k b).eq]
    simp only [map_sum, LinearMap.sum_apply, Bialgebra.tensorPairing_tmul]
    exact Finset.sum_comm
  rw [hmul, hconv, LinearMap.convOne_apply, _root_.TensorProduct.counit_tmul, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

private noncomputable def mulScalar (C : Type*) [AddCommMonoid C] [Module k C]
    (f g : C →ₗ[k] k) : C ⊗[k] C →ₗ[k] k :=
  (LinearMap.mul' k k).comp (_root_.TensorProduct.map f g)

@[simp] private lemma mulScalar_tmul {C : Type*} [AddCommMonoid C] [Module k C]
    (f g : C →ₗ[k] k) (x y : C) :
    mulScalar (k := k) C f g (x ⊗ₜ[k] y) = f x * g y := by
  simp [mulScalar]

private noncomputable def contractFive {C N : Type*} [AddCommMonoid C] [Module k C]
    [AddCommMonoid N] [Module k N]
    (f₁ f₂ f₄ f₅ : C →ₗ[k] k) (out : C →ₗ[k] N) :
    ((C ⊗[k] C) ⊗[k] C) ⊗[k] (C ⊗[k] C) →ₗ[k] N :=
  out.comp <|
    (_root_.TensorProduct.rid k C).toLinearMap ∘ₗ
      _root_.TensorProduct.map
        ((_root_.TensorProduct.lid k C).toLinearMap ∘ₗ
          _root_.TensorProduct.map (mulScalar (k := k) C f₁ f₂) LinearMap.id)
        (mulScalar (k := k) C f₄ f₅)

@[simp] private lemma contractFive_tmul {C N : Type*} [AddCommMonoid C] [Module k C]
    [AddCommMonoid N] [Module k N]
    (f₁ f₂ f₄ f₅ : C →ₗ[k] k) (out : C →ₗ[k] N) (c₁ c₂ c₃ c₄ c₅ : C) :
    contractFive (k := k) f₁ f₂ f₄ f₅ out (((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) ⊗ₜ[k] (c₄ ⊗ₜ[k] c₅)) =
      (f₁ c₁ * f₂ c₂ * (f₄ c₄ * f₅ c₅)) • out c₃ := by
  simp only [contractFive, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, mulScalar_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul,
    _root_.TensorProduct.rid_tmul, smul_smul, map_smul]
  rw [mul_comm (f₄ c₄ * f₅ c₅)]

private noncomputable def rightMulContract (τ : H →ₗ[k] A →ₗ[k] k) :
    (A ⊗[k] H) →ₗ[k] ((A ⊗[k] A) ⊗[k] A) →ₗ[k] A ⊗[k] H :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun a h ↦ ((LinearMap.mul k A a).rTensor H).comp
      ((tripleTwistContract τ) (Coalgebra.comulTwo k H h)))
    (fun a₁ a₂ h ↦ LinearMap.ext fun c ↦ by
      have ha : LinearMap.mul k A (a₁ + a₂) = LinearMap.mul k A a₁ + LinearMap.mul k A a₂ :=
        map_add (LinearMap.mul k A) a₁ a₂
      simp only [LinearMap.comp_apply, LinearMap.add_apply, ha, LinearMap.rTensor_add])
    (fun r a h ↦ LinearMap.ext fun c ↦ by
      have ha : LinearMap.mul k A (r • a) = r • LinearMap.mul k A a :=
        map_smul (LinearMap.mul k A) r a
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, ha, LinearMap.rTensor_smul])
    (fun a h₁ h₂ ↦ LinearMap.ext fun c ↦ by simp [map_add])
    (fun r a h ↦ LinearMap.ext fun c ↦ by simp [map_smul])

@[simp] private lemma rightMulContract_tmul (τ : H →ₗ[k] A →ₗ[k] k) (a : A) (h : H)
    (v : (A ⊗[k] A) ⊗[k] A) :
    rightMulContract τ (a ⊗ₜ[k] h) v =
      (LinearMap.mul k A a).rTensor H (tripleTwistContract τ (Coalgebra.comulTwo k H h) v) :=
  rfl

variable (k) in
/-- Right-step action `(a ⊗ₜ h, c) ↦ (LinearMap.mul k A a).rTensor H (drinfeldTwistMap k τ h c)`
capturing how `drinfeldTwistMap k τ h` distributes over a right product `b₁ * b₂`. -/
noncomputable def drinfeldTwistRightStep (τ : H →ₗ[k] A →ₗ[k] k) :
    (A ⊗[k] H) →ₗ[k] A →ₗ[k] A ⊗[k] H :=
  (rightMulContract τ).compl₂ (Coalgebra.comulTwo k A)

private lemma drinfeldTwistRightStep_tmul_aux (τ : H →ₗ[k] A →ₗ[k] k)
    (a : A) (h : H) (c : A) :
    drinfeldTwistRightStep k τ (a ⊗ₜ[k] h) c =
      (LinearMap.mul k A a).rTensor H (drinfeldTwistMap k τ h c) :=
  rfl

/-- Pure-tensor evaluation of `HopfAlgebra.drinfeldTwistRightStep`. -/
@[simp, grind =] theorem drinfeldTwistRightStep_tmul (τ : H →ₗ[k] A →ₗ[k] k)
    (a : A) (h : H) (c : A) :
    drinfeldTwistRightStep k τ (a ⊗ₜ[k] h) c =
      (LinearMap.mul k A a).rTensor H (drinfeldTwistMap k τ h c) :=
  drinfeldTwistRightStep_tmul_aux τ a h c

private lemma tripleTwistContract_mul_right {τ : H →ₗ[k] A →ₗ[k] k}
    (hτ : Bialgebra.IsSkewPairing τ) (h : H) (u v : (A ⊗[k] A) ⊗[k] A) :
    tripleTwistContract τ (Coalgebra.comulTwo k H h) (u * v) =
      rightMulContract τ (tripleTwistContract τ (Coalgebra.comulTwo k H h) u) v := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul u₁ b₃ =>
    induction u₁ using _root_.TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      induction v using _root_.TensorProduct.inductionOn with
      | tmul v₁ c₃ =>
        induction v₁ using _root_.TensorProduct.inductionOn with
        | tmul c₁ c₂ =>
          let Φ := contractFive (k := k)
            (τ.flip b₁) (τ.flip c₁)
            (τ.flip (HopfAlgebra.antipode k c₃)) (τ.flip (HopfAlgebra.antipode k b₃))
            ((_root_.TensorProduct.mk k A H) (b₂ * c₂))
          have hL (z : (H ⊗[k] H) ⊗[k] H) :
              tripleTwistContract τ z
                  (((b₁ ⊗ₜ[k] b₂) ⊗ₜ[k] b₃) * ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃)) =
                Φ (_root_.TensorProduct.map
                  ((Coalgebra.comul (R := k) (A := H)).rTensor H)
                  (Coalgebra.comul (R := k) (A := H)) z) := by
            induction z using _root_.TensorProduct.inductionOn with
            | tmul w h₃ =>
              induction w using _root_.TensorProduct.inductionOn with
              | tmul h₁ h₂ =>
                simp only [Algebra.TensorProduct.tmul_mul_tmul, tripleTwistContract_tmul,
                  hτ.pair_mul_right, HopfAlgebra.antipode_mul_antidistrib,
                  _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
                induction Coalgebra.comul (R := k) h₁ using _root_.TensorProduct.inductionOn with
                | tmul h₁₁ h₁₂ =>
                  induction Coalgebra.comul (R := k) h₃
                      using _root_.TensorProduct.inductionOn with
                  | tmul h₃₁ h₃₂ =>
                    simp only [Bialgebra.tensorPairing_tmul, Φ, contractFive_tmul,
                      LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
                  | add _ _ hx hy =>
                    simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply,
                      mul_add, add_smul, hx, hy]
                | add _ _ hx hy =>
                  simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply,
                    add_mul, add_smul, hx, hy]
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
            | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
          have hR (z : (H ⊗[k] H) ⊗[k] H) :
              rightMulContract τ
                  (tripleTwistContract τ z ((b₁ ⊗ₜ[k] b₂) ⊗ₜ[k] b₃))
                  ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) =
                Φ (reassocFive k H (((Coalgebra.comulTwo k H).lTensor H).rTensor H z)) := by
            induction z using _root_.TensorProduct.inductionOn with
            | tmul w h₃ =>
              induction w using _root_.TensorProduct.inductionOn with
              | tmul h₁ h₂ =>
                simp only [tripleTwistContract_tmul, map_smul, LinearMap.smul_apply,
                  rightMulContract_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
                induction Coalgebra.comulTwo k H h₂
                    using _root_.TensorProduct.inductionOn with
                | tmul q q₃ =>
                  induction q using _root_.TensorProduct.inductionOn with
                  | tmul q₁ q₂ =>
                    simp only [tripleTwistContract_tmul, map_smul, LinearMap.rTensor_tmul,
                      LinearMap.mul_apply', reassocFive, LinearMap.comp_apply,
                      LinearEquiv.coe_coe, _root_.TensorProduct.assoc_symm_tmul,
                      _root_.TensorProduct.assoc_tmul, Φ, contractFive_tmul, LinearMap.flip_apply,
                      _root_.TensorProduct.mk_apply, smul_smul]
                    congr 1; ring
                  | add _ _ hx hy =>
                    simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul,
                      map_add, LinearMap.add_apply, smul_add, hx, hy]
                | add _ _ hx hy =>
                  simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul,
                    map_add, LinearMap.add_apply, smul_add, hx, hy]
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
            | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
          rw [hL, hR]
          exact congrArg Φ (LinearMap.congr_fun
            (reassocFive_comp_comulFiveMid (k := k) (C := H)) h).symm
        | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, mul_add, map_add, hx, hy]
      | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]
    | add _ _ hx hy =>
      simp only [_root_.TensorProduct.add_tmul, add_mul, map_add, LinearMap.add_apply, hx, hy]
  | add _ _ hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]

/-- Right-multiplicativity law for `HopfAlgebra.drinfeldTwistMap`: twisting `h` across `b₁ * b₂`
factors as `drinfeldTwistRightStep k τ (drinfeldTwistMap k τ h b₁) b₂`. -/
theorem drinfeldTwistMap_mul_right {τ : H →ₗ[k] A →ₗ[k] k} (hτ : Bialgebra.IsSkewPairing τ)
    (h : H) (b₁ b₂ : A) :
    drinfeldTwistMap k τ h (b₁ * b₂) =
      drinfeldTwistRightStep k τ (drinfeldTwistMap k τ h b₁) b₂ := by
  simp only [drinfeldTwistMap, drinfeldTwistRightStep, LinearMap.compl₂_apply,
    LinearMap.comp_apply, comulTwo_mul]
  exact tripleTwistContract_mul_right hτ h (Coalgebra.comulTwo k A b₁) (Coalgebra.comulTwo k A b₂)

private noncomputable def leftMulContract (τ : H →ₗ[k] A →ₗ[k] k) :
    ((H ⊗[k] H) ⊗[k] H) →ₗ[k] (A ⊗[k] H) →ₗ[k] A ⊗[k] H :=
  LinearMap.flip <| _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun a u ↦ (((LinearMap.mul k H).flip u).lTensor A).comp
      ((tripleTwistContract τ).flip (Coalgebra.comulTwo k A a)))
    (fun a₁ a₂ u ↦ LinearMap.ext fun h ↦ by simp [map_add])
    (fun r a u ↦ LinearMap.ext fun h ↦ by simp [map_smul])
    (fun a u₁ u₂ ↦ LinearMap.ext fun h ↦ by
      have hu : (LinearMap.mul k H).flip (u₁ + u₂) =
          (LinearMap.mul k H).flip u₁ + (LinearMap.mul k H).flip u₂ :=
        map_add (LinearMap.mul k H).flip u₁ u₂
      simp only [LinearMap.comp_apply, LinearMap.add_apply, hu, LinearMap.lTensor_add])
    (fun r a u ↦ LinearMap.ext fun h ↦ by
      have hu : (LinearMap.mul k H).flip (r • u) = r • (LinearMap.mul k H).flip u :=
        map_smul (LinearMap.mul k H).flip r u
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hu, LinearMap.lTensor_smul])

@[simp] private lemma leftMulContract_tmul (τ : H →ₗ[k] A →ₗ[k] k)
    (w : (H ⊗[k] H) ⊗[k] H) (a : A) (u : H) :
    leftMulContract τ w (a ⊗ₜ[k] u) =
      ((LinearMap.mul k H).flip u).lTensor A (tripleTwistContract τ w (Coalgebra.comulTwo k A a)) :=
  rfl

variable (k) in
/-- Left-step action
`(h₁, a ⊗ₜ u) ↦ ((LinearMap.mul k H).flip u).lTensor A (drinfeldTwistMap k τ h₁ a)`
capturing how `drinfeldTwistMap k τ` distributes over a left product `h₁ * h₂`. -/
noncomputable def drinfeldTwistLeftStep (τ : H →ₗ[k] A →ₗ[k] k) :
    H →ₗ[k] (A ⊗[k] H) →ₗ[k] A ⊗[k] H :=
  (leftMulContract τ).comp (Coalgebra.comulTwo k H)

private lemma drinfeldTwistLeftStep_tmul_aux (τ : H →ₗ[k] A →ₗ[k] k)
    (h₁ : H) (a : A) (u : H) :
    drinfeldTwistLeftStep k τ h₁ (a ⊗ₜ[k] u) =
      ((LinearMap.mul k H).flip u).lTensor A (drinfeldTwistMap k τ h₁ a) :=
  rfl

/-- Pure-tensor evaluation of `HopfAlgebra.drinfeldTwistLeftStep`. -/
@[simp, grind =] theorem drinfeldTwistLeftStep_tmul (τ : H →ₗ[k] A →ₗ[k] k)
    (h₁ : H) (a : A) (u : H) :
    drinfeldTwistLeftStep k τ h₁ (a ⊗ₜ[k] u) =
      ((LinearMap.mul k H).flip u).lTensor A (drinfeldTwistMap k τ h₁ a) :=
  drinfeldTwistLeftStep_tmul_aux τ h₁ a u

private lemma tripleTwistContract_mul_left {τ : H →ₗ[k] A →ₗ[k] k}
    (hτ : Bialgebra.IsSkewPairing τ) (u v : (H ⊗[k] H) ⊗[k] H) (b : A) :
    tripleTwistContract τ (u * v) (Coalgebra.comulTwo k A b) =
      leftMulContract τ u (tripleTwistContract τ v (Coalgebra.comulTwo k A b)) := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul u₁ h₁₃ =>
    induction u₁ using _root_.TensorProduct.inductionOn with
    | tmul h₁₁ h₁₂ =>
      induction v using _root_.TensorProduct.inductionOn with
      | tmul v₁ h₂₃ =>
        induction v₁ using _root_.TensorProduct.inductionOn with
        | tmul h₂₁ h₂₂ =>
          let Φ := contractFive (k := k)
            (τ h₂₁) (τ h₁₁)
            ((τ h₁₃).comp (HopfAlgebra.antipode k)) ((τ h₂₃).comp (HopfAlgebra.antipode k))
            ((_root_.TensorProduct.mk k A H).flip (h₁₂ * h₂₂))
          have hL (z : (A ⊗[k] A) ⊗[k] A) :
              tripleTwistContract τ
                  (((h₁₁ ⊗ₜ[k] h₁₂) ⊗ₜ[k] h₁₃) * ((h₂₁ ⊗ₜ[k] h₂₂) ⊗ₜ[k] h₂₃)) z =
                Φ (_root_.TensorProduct.map
                  ((Coalgebra.comul (R := k) (A := A)).rTensor A)
                  (Coalgebra.comul (R := k) (A := A)) z) := by
            induction z using _root_.TensorProduct.inductionOn with
            | tmul w b₃ =>
              induction w using _root_.TensorProduct.inductionOn with
              | tmul b₁ b₂ =>
                have hSb₃ : Coalgebra.comulOp (k := k) (HopfAlgebra.antipode k b₃) =
                    _root_.TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
                      (Coalgebra.comul (R := k) b₃) := by
                  rw [Coalgebra.comulOp_apply, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
                  induction Coalgebra.comul (R := k) b₃
                      using _root_.TensorProduct.inductionOn with
                  | tmul x y => simp
                  | add _ _ hx hy => simp [hx, hy]
                simp only [Algebra.TensorProduct.tmul_mul_tmul, tripleTwistContract_tmul,
                  hτ.pair_mul_left, hSb₃, Coalgebra.comulOp_apply,
                  _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
                induction Coalgebra.comul (R := k) b₁ using _root_.TensorProduct.inductionOn with
                | tmul b₁₁ b₁₂ =>
                  induction Coalgebra.comul (R := k) b₃
                      using _root_.TensorProduct.inductionOn with
                  | tmul b₃₁ b₃₂ =>
                    simp only [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul,
                      Bialgebra.tensorPairing_tmul, Φ, contractFive_tmul, LinearMap.comp_apply,
                      LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
                    congr 1; ring
                  | add _ _ hx hy =>
                    simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, add_smul, hx, hy]
                | add _ _ hx hy =>
                  simp only [_root_.TensorProduct.add_tmul, map_add, add_mul, add_smul, hx, hy]
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
            | add _ _ hx hy => simp only [map_add, hx, hy]
          have hR (z : (A ⊗[k] A) ⊗[k] A) :
              leftMulContract τ ((h₁₁ ⊗ₜ[k] h₁₂) ⊗ₜ[k] h₁₃)
                  (tripleTwistContract τ ((h₂₁ ⊗ₜ[k] h₂₂) ⊗ₜ[k] h₂₃) z) =
                Φ (reassocFive k A (((Coalgebra.comulTwo k A).lTensor A).rTensor A z)) := by
            induction z using _root_.TensorProduct.inductionOn with
            | tmul w b₃ =>
              induction w using _root_.TensorProduct.inductionOn with
              | tmul b₁ b₂ =>
                simp only [tripleTwistContract_tmul, map_smul, leftMulContract_tmul,
                  LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
                induction Coalgebra.comulTwo k A b₂
                    using _root_.TensorProduct.inductionOn with
                | tmul q q₃ =>
                  induction q using _root_.TensorProduct.inductionOn with
                  | tmul q₁ q₂ =>
                    simp only [tripleTwistContract_tmul, map_smul, LinearMap.lTensor_tmul,
                      LinearMap.flip_apply, LinearMap.mul_apply', reassocFive, LinearMap.comp_apply,
                      LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
                      _root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.assoc_tmul,
                      Φ, contractFive_tmul, _root_.TensorProduct.mk_apply, smul_smul]
                    congr 1; ring
                  | add _ _ hx hy =>
                    simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul,
                      map_add, smul_add, hx, hy]
                | add _ _ hx hy =>
                  simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul,
                    map_add, smul_add, hx, hy]
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
            | add _ _ hx hy => simp only [map_add, hx, hy]
          rw [hL, hR]
          exact congrArg Φ (LinearMap.congr_fun
            (reassocFive_comp_comulFiveMid (k := k) (C := A)) b).symm
        | add _ _ hx hy =>
          simp only [_root_.TensorProduct.add_tmul, mul_add, map_add, LinearMap.add_apply, hx, hy]
      | add _ _ hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy =>
      simp only [_root_.TensorProduct.add_tmul, add_mul, map_add, LinearMap.add_apply, hx, hy]
  | add _ _ hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]

/-- Left-multiplicativity law for `HopfAlgebra.drinfeldTwistMap`: twisting `h₁ * h₂` across `b`
factors as `drinfeldTwistLeftStep k τ h₁ (drinfeldTwistMap k τ h₂ b)`. -/
theorem drinfeldTwistMap_mul_left {τ : H →ₗ[k] A →ₗ[k] k} (hτ : Bialgebra.IsSkewPairing τ)
    (h₁ h₂ : H) (b : A) :
    drinfeldTwistMap k τ (h₁ * h₂) b =
      drinfeldTwistLeftStep k τ h₁ (drinfeldTwistMap k τ h₂ b) := by
  simp only [drinfeldTwistMap, drinfeldTwistLeftStep, LinearMap.compl₂_apply,
    LinearMap.comp_apply, comulTwo_mul]
  exact tripleTwistContract_mul_left hτ (Coalgebra.comulTwo k H h₁) (Coalgebra.comulTwo k H h₂) b

private noncomputable def doublePairContract (τ : H →ₗ[k] A →ₗ[k] k) :
    (H ⊗[k] H) →ₗ[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] H :=
  (LinearMap.llcomp k (A ⊗[k] A) (k ⊗[k] (A ⊗[k] H)) (A ⊗[k] H)
    (_root_.TensorProduct.lid k (A ⊗[k] H)).toLinearMap).comp <|
    (_root_.TensorProduct.homTensorHomMap (RingHom.id k) A A k (A ⊗[k] H)).comp <|
      _root_.TensorProduct.map τ
        (LinearMap.llcomp k A (H ⊗[k] A) (A ⊗[k] H)
          (_root_.TensorProduct.comm k H A).toLinearMap ∘ₗ (_root_.TensorProduct.mk k H A))

@[simp] private lemma doublePairContract_tmul (τ : H →ₗ[k] A →ₗ[k] k) (h₁ h₂ : H) (b₁ b₂ : A) :
    doublePairContract τ (h₁ ⊗ₜ[k] h₂) (b₁ ⊗ₜ[k] b₂) = τ h₁ b₁ • (b₂ ⊗ₜ[k] h₂) := by
  simp [doublePairContract]

private noncomputable def doublePairAntipodeContract (τ : H →ₗ[k] A →ₗ[k] k) :
    (H ⊗[k] H) →ₗ[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] H :=
  (LinearMap.llcomp k (A ⊗[k] A) ((A ⊗[k] H) ⊗[k] k) (A ⊗[k] H)
    (_root_.TensorProduct.rid k (A ⊗[k] H)).toLinearMap).comp <|
    (_root_.TensorProduct.homTensorHomMap (RingHom.id k) A A (A ⊗[k] H) k).comp <|
      _root_.TensorProduct.map
        (LinearMap.llcomp k A (H ⊗[k] A) (A ⊗[k] H)
          (_root_.TensorProduct.comm k H A).toLinearMap ∘ₗ (_root_.TensorProduct.mk k H A))
        (τ.compl₂ (HopfAlgebra.antipode k))

@[simp] private lemma doublePairAntipodeContract_tmul (τ : H →ₗ[k] A →ₗ[k] k)
    (h₃ h₄ : H) (b₃ b₄ : A) :
    doublePairAntipodeContract τ (h₃ ⊗ₜ[k] h₄) (b₃ ⊗ₜ[k] b₄) =
      τ h₄ (HopfAlgebra.antipode k b₄) • (b₃ ⊗ₜ[k] h₃) := by
  simp [doublePairAntipodeContract]

private noncomputable def splitFourTwistContract (τ : H →ₗ[k] A →ₗ[k] k) :
    ((H ⊗[k] H) ⊗[k] (H ⊗[k] H)) →ₗ[k]
      ((A ⊗[k] A) ⊗[k] (A ⊗[k] A)) →ₗ[k] (A ⊗[k] H) ⊗[k] (A ⊗[k] H) :=
  (_root_.TensorProduct.homTensorHomMap (RingHom.id k)
      (A ⊗[k] A) (A ⊗[k] A) (A ⊗[k] H) (A ⊗[k] H)).comp <|
    _root_.TensorProduct.map (doublePairContract τ) (doublePairAntipodeContract τ)

@[simp] private lemma splitFourTwistContract_tmul (τ : H →ₗ[k] A →ₗ[k] k)
    (h₁ h₂ h₃ h₄ : H) (b₁ b₂ b₃ b₄ : A) :
    splitFourTwistContract τ ((h₁ ⊗ₜ[k] h₂) ⊗ₜ[k] (h₃ ⊗ₜ[k] h₄))
        ((b₁ ⊗ₜ[k] b₂) ⊗ₜ[k] (b₃ ⊗ₜ[k] b₄)) =
      (τ h₁ b₁ * τ h₄ (HopfAlgebra.antipode k b₄)) •
        ((b₂ ⊗ₜ[k] h₂) ⊗ₜ[k] (b₃ ⊗ₜ[k] h₃)) := by
  simp only [splitFourTwistContract, LinearMap.comp_apply,
    _root_.TensorProduct.homTensorHomMap_apply, _root_.TensorProduct.map_tmul,
    doublePairContract_tmul, doublePairAntipodeContract_tmul,
    _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul, smul_smul]
  rw [mul_comm]

variable (k) in
/-- Tensor-squared Drinfeld twisting map `(h₁ ⊗ₜ h₂) ↦ (b₁ ⊗ₜ b₂) ↦ twist h₁ b₁ ⊗ₜ twist h₂ b₂`. -/
noncomputable def drinfeldTwistTensorMap (τ : H →ₗ[k] A →ₗ[k] k) :
    (H ⊗[k] H) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] H) ⊗[k] (A ⊗[k] H) :=
  (_root_.TensorProduct.homTensorHomMap (RingHom.id k) A A (A ⊗[k] H) (A ⊗[k] H)).comp <|
    _root_.TensorProduct.map (drinfeldTwistMap k τ) (drinfeldTwistMap k τ)

private lemma drinfeldTwistTensorMap_tmul_aux (τ : H →ₗ[k] A →ₗ[k] k)
    (h₁ h₂ : H) (b₁ b₂ : A) :
    drinfeldTwistTensorMap k τ (h₁ ⊗ₜ[k] h₂) (b₁ ⊗ₜ[k] b₂) =
      drinfeldTwistMap k τ h₁ b₁ ⊗ₜ[k] drinfeldTwistMap k τ h₂ b₂ :=
  rfl

/-- Pure-tensor evaluation of `HopfAlgebra.drinfeldTwistTensorMap`. -/
@[simp, grind =] theorem drinfeldTwistTensorMap_tmul (τ : H →ₗ[k] A →ₗ[k] k)
    (h₁ h₂ : H) (b₁ b₂ : A) :
    drinfeldTwistTensorMap k τ (h₁ ⊗ₜ[k] h₂) (b₁ ⊗ₜ[k] b₂) =
      drinfeldTwistMap k τ h₁ b₁ ⊗ₜ[k] drinfeldTwistMap k τ h₂ b₂ :=
  drinfeldTwistTensorMap_tmul_aux τ h₁ h₂ b₁ b₂

/-- Comultiplicativity law for `HopfAlgebra.drinfeldTwistMap`: comultiplying
`drinfeldTwistMap k τ h b` equals `drinfeldTwistTensorMap k τ (comul h) (comul b)`. -/
theorem comul_drinfeldTwistMap {τ : H →ₗ[k] A →ₗ[k] k} (hτ : Bialgebra.IsSkewPairing τ)
    (h : H) (b : A) :
    Coalgebra.comul (R := k) (drinfeldTwistMap k τ h b) =
      drinfeldTwistTensorMap k τ (Coalgebra.comul (R := k) h) (Coalgebra.comul (R := k) b) := by
  have hL (zh : (H ⊗[k] H) ⊗[k] H) (za : (A ⊗[k] A) ⊗[k] A) :
      Coalgebra.comul (R := k) (tripleTwistContract τ zh za) =
        splitFourTwistContract τ
          (reassocFour k H (((Coalgebra.comul (R := k) (A := H)).lTensor H).rTensor H zh))
          (reassocFour k A (((Coalgebra.comul (R := k) (A := A)).lTensor A).rTensor A za)) := by
    induction zh using _root_.TensorProduct.inductionOn with
    | tmul uh h₄ =>
      induction uh using _root_.TensorProduct.inductionOn with
      | tmul h₁ h₂₃ =>
        induction za using _root_.TensorProduct.inductionOn with
        | tmul ua b₄ =>
          induction ua using _root_.TensorProduct.inductionOn with
          | tmul b₁ b₂₃ =>
            simp only [tripleTwistContract_tmul, map_smul, _root_.TensorProduct.comul_tmul,
              LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
            induction Coalgebra.comul (R := k) h₂₃ using _root_.TensorProduct.inductionOn with
            | tmul h₂ h₃ =>
              induction Coalgebra.comul (R := k) b₂₃ using _root_.TensorProduct.inductionOn with
              | tmul b₂ b₃ =>
                simp only [_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
                  reassocFour, LinearMap.comp_apply, LinearEquiv.coe_coe,
                  LinearMap.rTensor_tmul, _root_.TensorProduct.assoc_symm_tmul,
                  _root_.TensorProduct.assoc_tmul, splitFourTwistContract_tmul]
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul,
                  map_add, smul_add, hx, hy]
            | add _ _ hx hy =>
              simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul,
                map_add, LinearMap.add_apply, smul_add, hx, hy]
          | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
        | add _ _ hx hy => simp only [map_add, hx, hy]
      | add _ _ hx hy =>
        simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hR (uh : ((H ⊗[k] H) ⊗[k] H) ⊗[k] (H ⊗[k] H))
      (ua : ((A ⊗[k] A) ⊗[k] A) ⊗[k] (A ⊗[k] A)) :
      (_root_.TensorProduct.homTensorHomMap (RingHom.id k)
          ((A ⊗[k] A) ⊗[k] A) ((A ⊗[k] A) ⊗[k] A) (A ⊗[k] H) (A ⊗[k] H)
          (_root_.TensorProduct.map (tripleTwistContract τ) (tripleTwistContract τ)
            (reassocSix k H ((_root_.TensorProduct.map LinearMap.id
              (Coalgebra.comul (R := k) (A := H))).rTensor (H ⊗[k] H) uh))))
          (reassocSix k A ((_root_.TensorProduct.map LinearMap.id
            (Coalgebra.comul (R := k) (A := A))).rTensor (A ⊗[k] A) ua)) =
        splitFourTwistContract τ
          (((_root_.TensorProduct.rid k (H ⊗[k] H)).toLinearMap ∘ₗ
              _root_.TensorProduct.map LinearMap.id (Coalgebra.counit (R := k))).rTensor
              (H ⊗[k] H) uh)
          (((_root_.TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
              _root_.TensorProduct.map LinearMap.id (Coalgebra.counit (R := k))).rTensor
              (A ⊗[k] A) ua) := by
    induction uh using _root_.TensorProduct.inductionOn with
    | tmul uh₁ uh₄₅ =>
      induction uh₁ using _root_.TensorProduct.inductionOn with
      | tmul uh₁₂ m_h =>
        induction uh₁₂ using _root_.TensorProduct.inductionOn with
        | tmul h₁ h₂ =>
          induction uh₄₅ using _root_.TensorProduct.inductionOn with
          | tmul h₄ h₅ =>
            induction ua using _root_.TensorProduct.inductionOn with
            | tmul ua₁ ua₄₅ =>
              induction ua₁ using _root_.TensorProduct.inductionOn with
              | tmul ua₁₂ m_b =>
                induction ua₁₂ using _root_.TensorProduct.inductionOn with
                | tmul b₁ b₂ =>
                  induction ua₄₅ using _root_.TensorProduct.inductionOn with
                  | tmul b₄ b₅ =>
                    have hcancel :
                        (∑ i ∈ (ℛ k m_h).index, ∑ j ∈ (ℛ k m_b).index,
                          τ ((ℛ k m_h).left i) (HopfAlgebra.antipode k ((ℛ k m_b).left j)) *
                            τ ((ℛ k m_h).right i) ((ℛ k m_b).right j)) =
                        Coalgebra.counit (R := k) m_h * Coalgebra.counit (R := k) m_b := by
                      have hconv :=
                        Bialgebra.IsSkewPairing.antipode_tensorCoalgMap_mul_eq_one hτ
                      have heq := congrArg (fun f ↦ f.ofConv (m_h ⊗ₜ[k] m_b)) hconv
                      rw [Bialgebra.IsSkewPairing.convMul_tensorCoalgMap,
                        LinearMap.convOne_apply, _root_.TensorProduct.counit_tmul, smul_eq_mul,
                        Algebra.algebraMap_self, RingHom.id_apply, mul_comm] at heq
                      simpa [LinearMap.compl₂_apply] using heq
                    simp only [LinearMap.rTensor_tmul, _root_.TensorProduct.map_tmul,
                      LinearMap.id_apply, reassocSix, LinearMap.comp_apply, LinearEquiv.coe_coe]
                    rw [← (ℛ k m_h).eq, ← (ℛ k m_b).eq]
                    simp only [_root_.TensorProduct.sum_tmul, _root_.TensorProduct.tmul_sum,
                      _root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.assoc_tmul,
                      _root_.TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
                      map_sum, LinearMap.sum_apply, _root_.TensorProduct.homTensorHomMap_apply,
                      tripleTwistContract_tmul, _root_.TensorProduct.smul_tmul,
                      _root_.TensorProduct.tmul_smul, _root_.TensorProduct.rid_tmul,
                      LinearMap.smul_apply, splitFourTwistContract_tmul, map_smul, smul_smul]
                    rw [Finset.sum_comm]
                    have hsum :
                        (∑ i ∈ (ℛ k m_h).index, ∑ j ∈ (ℛ k m_b).index,
                          (τ h₁ b₁ * τ ((ℛ k m_h).left i)
                              (HopfAlgebra.antipode k ((ℛ k m_b).left j)) *
                            (τ ((ℛ k m_h).right i) ((ℛ k m_b).right j) *
                              τ h₅ (HopfAlgebra.antipode k b₅))) •
                            ((b₂ ⊗ₜ[k] h₂) ⊗ₜ[k] (b₄ ⊗ₜ[k] h₄))) =
                        ((∑ i ∈ (ℛ k m_h).index, ∑ j ∈ (ℛ k m_b).index,
                          τ ((ℛ k m_h).left i) (HopfAlgebra.antipode k ((ℛ k m_b).left j)) *
                            τ ((ℛ k m_h).right i) ((ℛ k m_b).right j)) *
                          (τ h₁ b₁ * τ h₅ (HopfAlgebra.antipode k b₅))) •
                            ((b₂ ⊗ₜ[k] h₂) ⊗ₜ[k] (b₄ ⊗ₜ[k] h₄)) := by
                      rw [Finset.sum_mul]
                      simp_rw [Finset.sum_mul, Finset.sum_smul]
                      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                      congr 1; ring
                    have hLsimp :
                        (∑ i ∈ (ℛ k m_h).index, ∑ j ∈ (ℛ k m_b).index,
                          (τ h₁ b₁ * τ ((ℛ k m_h).left i)
                              (HopfAlgebra.antipode k ((ℛ k m_b).left j)) *
                            (τ ((ℛ k m_h).right i) ((ℛ k m_b).right j) *
                              τ h₅ (HopfAlgebra.antipode k b₅))) •
                            ((b₂ ⊗ₜ[k] h₂) ⊗ₜ[k] (b₄ ⊗ₜ[k] h₄))) =
                        ∑ i ∈ (ℛ k m_h).index, ∑ j ∈ (ℛ k m_b).index,
                          (τ ((ℛ k m_h).right i) ((ℛ k m_b).right j) *
                              τ h₅ (HopfAlgebra.antipode k b₅) *
                            (τ h₁ b₁ * τ ((ℛ k m_h).left i)
                              (HopfAlgebra.antipode k ((ℛ k m_b).left j)))) •
                            ((b₂ ⊗ₜ[k] h₂) ⊗ₜ[k] (b₄ ⊗ₜ[k] h₄)) := by
                      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                      congr 1; ring
                    rw [← hLsimp, hsum, hcancel]
                    congr 1; ring
                  | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
                | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
            | add _ _ hx hy => simp only [map_add, hx, hy]
          | add _ _ hx hy =>
            simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hy]
        | add _ _ hx hy =>
          simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
      | add _ _ hx hy =>
        simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [drinfeldTwistMap_def, hL]
  change splitFourTwistContract τ ((reassocFour k H ∘ₗ comulFour k H) h)
      ((reassocFour k A ∘ₗ comulFour k A) b) = _
  rw [reassocFour_comp_comulFour, reassocFour_comp_comulFour,
    ← rid_counit_comulFiveLeft (k := k) (C := H), ← rid_counit_comulFiveLeft (k := k) (C := A),
    LinearMap.comp_apply, LinearMap.comp_apply, ← hR]
  have hH := LinearMap.congr_fun (reassocSix_comp_comulFiveLeft (k := k) (C := H)) h
  have hA := LinearMap.congr_fun (reassocSix_comp_comulFiveLeft (k := k) (C := A)) b
  simp only [LinearMap.comp_apply] at hH hA
  rw [hH, hA]
  clear hL hR hH hA
  induction Coalgebra.comul (R := k) h using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    induction Coalgebra.comul (R := k) b using _root_.TensorProduct.inductionOn with
    | tmul b₁ b₂ => simp [drinfeldTwistTensorMap_tmul, drinfeldTwistMap]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

end DrinfeldTwist

end HopfAlgebra
