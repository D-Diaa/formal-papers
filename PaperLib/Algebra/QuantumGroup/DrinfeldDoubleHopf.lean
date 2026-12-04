module

public import PaperLib.Algebra.QuantumGroup.DrinfeldDouble
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Coalgebra.Equiv
public import Mathlib.RingTheory.Coalgebra.TensorProduct

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Coalgebra, Bialgebra, and Hopf Algebra Structure on the Drinfeld Double

Given a skew-Hopf pairing `P : HopfAlgebra.HopfPairing R H K` over a commutative semiring `R`,
where `H` is an `R`-Hopf algebra with bijective antipode `hSH` and `K` is an `R`-bialgebra, this
module equips `HopfAlgebra.DrinfeldDouble P hSH` with its tensor-product coalgebra structure
(`toTensorCoalgEquiv`), proves bialgebra compatibility (`instBialgebra`), constructs the antipode
`S(a ⊗ b) = (1 ⊗ S_K b)(S_H a ⊗ 1)` and Hopf algebra structure when `K` is an `R`-Hopf algebra
(`instHopfAlgebra`), and establishes the canonical embeddings `inlBialgHom`, `inrBialgHom` with
universal factorization (`hom_ext`, `bialgHom_ext`).

## Main declarations

- `HopfAlgebra.DrinfeldDouble.instCoalgebraStruct`,
  `HopfAlgebra.DrinfeldDouble.toTensorCoalgEquiv`, `HopfAlgebra.DrinfeldDouble.instCoalgebra`,
  `HopfAlgebra.DrinfeldDouble.comul_tmul`, `HopfAlgebra.DrinfeldDouble.counit_tmul`:
  tensor-product coalgebra structure on `DrinfeldDouble P hSH`.
- `HopfAlgebra.DrinfeldDouble.instBialgebra`: bialgebra structure on `DrinfeldDouble P hSH`.
- `HopfAlgebra.DrinfeldDouble.antipodeMap`, `HopfAlgebra.DrinfeldDouble.instHopfAlgebra`,
  `HopfAlgebra.DrinfeldDouble.antipode_tmul`: antipode and Hopf algebra structure when `K` is a
  Hopf algebra.
- `HopfAlgebra.DrinfeldDouble.inlAlgHom`, `HopfAlgebra.DrinfeldDouble.inlBialgHom`,
  `HopfAlgebra.DrinfeldDouble.inrAlgHom`, `HopfAlgebra.DrinfeldDouble.inrBialgHom`,
  `HopfAlgebra.DrinfeldDouble.hom_ext`, `HopfAlgebra.DrinfeldDouble.bialgHom_ext`,
  `HopfAlgebra.DrinfeldDouble.inl_mul_inr`, `HopfAlgebra.DrinfeldDouble.inr_mul_inl`:
  canonical embeddings and universal factorization.
-/

public section

open Coalgebra Bialgebra TensorProduct WithConv

namespace HopfAlgebra.DrinfeldDouble

section TensorCoalgebras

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

end TensorCoalgebras

section CoalgebraInstances

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [Bialgebra R K] {P : HopfPairing R H K} {hSH : Function.Bijective (antipode R : H →ₗ[R] H)}

/-- Tensor-product `R`-coalgebra structure on `DrinfeldDouble P hSH` transported along
`toTensorLinearEquiv P hSH`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (DrinfeldDouble P hSH) where
  comul := _root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
      (toTensorLinearEquiv P hSH).symm.toLinearMap ∘ₗ
    Coalgebra.comul (R := R) (A := H ⊗[R] K) ∘ₗ (toTensorLinearEquiv P hSH).toLinearMap
  counit := Coalgebra.counit (R := R) (A := H ⊗[R] K) ∘ₗ (toTensorLinearEquiv P hSH).toLinearMap

variable (P hSH) in
/-- Canonical `R`-coalgebra isomorphism `DrinfeldDouble P hSH ≃ₗc[R] H ⊗[R] K`. -/
noncomputable def toTensorCoalgEquiv : DrinfeldDouble P hSH ≃ₗc[R] H ⊗[R] K where
  __ := toTensorLinearEquiv P hSH; counit_comp := by rfl
  map_comp_comul := by
    change _root_.TensorProduct.map (toTensorLinearEquiv P hSH).toLinearMap
        (toTensorLinearEquiv P hSH).toLinearMap ∘ₗ
      (_root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
          (toTensorLinearEquiv P hSH).symm.toLinearMap ∘ₗ
        (Coalgebra.comul ∘ₗ (toTensorLinearEquiv P hSH).toLinearMap)) = _
    rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp,
      (LinearMap.ext fun _ ↦ by simp : (toTensorLinearEquiv P hSH).toLinearMap ∘ₗ
        (toTensorLinearEquiv P hSH).symm.toLinearMap = LinearMap.id),
      _root_.TensorProduct.map_id, LinearMap.id_comp]

/-- Forward evaluation of `DrinfeldDouble.toTensorCoalgEquiv`. -/
@[simp, grind =]
theorem toTensorCoalgEquiv_apply (x : DrinfeldDouble P hSH) :
    toTensorCoalgEquiv P hSH x = x.toTensor :=
  toTensorLinearEquiv_apply x

/-- Inverse evaluation of `DrinfeldDouble.toTensorCoalgEquiv`. -/
@[simp, grind =]
theorem toTensorCoalgEquiv_symm_apply (t : H ⊗[R] K) :
    (toTensorCoalgEquiv P hSH).symm t = ofTensor t :=
  toTensorLinearEquiv_symm_apply t

/-- Coassociative `R`-coalgebra structure on `DrinfeldDouble P hSH`. -/
noncomputable instance instCoalgebra : Coalgebra R (DrinfeldDouble P hSH) :=
  (toTensorCoalgEquiv P hSH).symm.toCoalgebra

/-- Evaluating the counit on `ofTensor t` matches the tensor-product counit on `t`. -/
@[simp, grind =]
theorem counit_ofTensor (t : H ⊗[R] K) :
    Coalgebra.counit (R := R) (ofTensor t : DrinfeldDouble P hSH) =
      Coalgebra.counit (R := R) t := by
  change Coalgebra.counit (R := R) (toTensorLinearEquiv P hSH (ofTensor t)) = _
  rw [toTensorLinearEquiv_apply, toTensor_ofTensor]

/-- Counit of a pure tensor `tmul a b` in `DrinfeldDouble P hSH`. -/
@[simp, grind =]
theorem counit_tmul (a : H) (b : K) :
    Coalgebra.counit (R := R) (tmul a b : DrinfeldDouble P hSH) =
      Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) b := by
  change Coalgebra.counit (R := R) (toTensorLinearEquiv P hSH (tmul a b)) = _
  rw [toTensorLinearEquiv_apply, toTensor_tmul, _root_.TensorProduct.counit_tmul,
    smul_eq_mul, mul_comm]

/-- Comultiplication of a pure tensor `tmul a b` in `DrinfeldDouble P hSH`. -/
@[simp, grind =]
theorem comul_tmul (a : H) (b : K) :
    Coalgebra.comul (R := R) (tmul a b : DrinfeldDouble P hSH) =
      _root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
        (toTensorLinearEquiv P hSH).symm.toLinearMap
        (AlgebraTensorModule.tensorTensorTensorComm R R R R H H K K
          (Coalgebra.comul (R := R) a ⊗ₜ[R] Coalgebra.comul (R := R) b)) := by
  change _root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
    (toTensorLinearEquiv P hSH).symm.toLinearMap
    (Coalgebra.comul (R := R) (toTensorLinearEquiv P hSH (tmul a b))) = _
  rw [toTensorLinearEquiv_apply, toTensor_tmul, _root_.TensorProduct.comul_tmul]

/-- Sweedler-sum expansion of `Coalgebra.comul (tmul a b)` along coproduct representations. -/
theorem comul_tmul_repr {ι κ : Type*} {a : H} {b : K}
    (ra : Coalgebra.Repr R a ι) (rb : Coalgebra.Repr R b κ) :
    Coalgebra.comul (R := R) (tmul a b : DrinfeldDouble P hSH) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index, (tmul (ra.left i) (rb.left j) :
        DrinfeldDouble P hSH) ⊗ₜ[R] tmul (ra.right i) (rb.right j) := by
  rw [comul_tmul, ← ra.eq, ← rb.eq, _root_.TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum]
  simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, toTensorLinearEquiv_symm_apply, ← tmul_def]

private noncomputable def reprTmul {ι κ : Type*} {a : H} {b : K}
    (ra : Coalgebra.Repr R a ι) (rb : Coalgebra.Repr R b κ) :
    Coalgebra.Repr R (tmul a b : DrinfeldDouble P hSH) (ι × κ) :=
  ⟨ra.index ×ˢ rb.index, fun p ↦ tmul (ra.left p.1) (rb.left p.2),
    fun p ↦ tmul (ra.right p.1) (rb.right p.2), by rw [comul_tmul_repr ra rb, Finset.sum_product]⟩

end CoalgebraInstances

section BialgebraInstance

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [Bialgebra R K] {P : HopfPairing R H K} {hSH : Function.Bijective (antipode R : H →ₗ[R] H)}

private noncomputable def pairConvLeft (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) : H ⊗[R] K →ₗ[R] R :=
  _root_.TensorProduct.lift (P.toLinearMap ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hSH)

private noncomputable def pairConvRight (P : HopfPairing R H K) : H ⊗[R] K →ₗ[R] R :=
  _root_.TensorProduct.lift P.toLinearMap

@[simp] private lemma pairConvLeft_tmul (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (a : H) (b : K) :
    pairConvLeft P hSH (a ⊗ₜ[R] b) = P (TauCeti.HopfAlgebra.inverseAntipode hSH a) b := rfl

@[simp] private lemma pairConvRight_tmul (P : HopfPairing R H K) (a : H) (b : K) :
    pairConvRight P (a ⊗ₜ[R] b) = P a b := rfl

private lemma pairConvLeft_mul_pairConvRight (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    toConv (pairConvLeft P hSH) * toConv (pairConvRight P) = 1 := by
  apply WithConv.ext; refine _root_.TensorProduct.ext' fun a b ↦ ?_
  rw [((ℛ R a).tmul (ℛ R b)).convMul_apply, LinearMap.convOne_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, pairConvLeft_tmul, pairConvRight_tmul, ← P.pair_mul_left_sum,
    _root_.TensorProduct.counit_tmul, Algebra.algebraMap_self_apply, smul_eq_mul]
  have hp := congrArg (fun x : H ↦ P x b) (show ∑ i ∈ (ℛ R a).index, (ℛ R a).right i *
      TauCeti.HopfAlgebra.inverseAntipode hSH ((ℛ R a).left i) = algebraMap R H (counit a) by
    rw [← TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply hSH a,
      ← (ℛ R a).eq, map_sum, map_sum, map_sum]; rfl)
  simp only [map_sum, LinearMap.sum_apply, P.pair_algebraMap_left] at hp; rw [hp, mul_comm]

private lemma pairConvRight_mul_pairConvLeft (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    toConv (pairConvRight P) * toConv (pairConvLeft P hSH) = 1 := by
  apply WithConv.ext; refine _root_.TensorProduct.ext' fun a b ↦ ?_
  rw [((ℛ R a).tmul (ℛ R b)).convMul_apply, LinearMap.convOne_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, pairConvLeft_tmul, pairConvRight_tmul, ← P.pair_mul_left_sum,
    _root_.TensorProduct.counit_tmul, Algebra.algebraMap_self_apply, smul_eq_mul]
  have hp := congrArg (fun x : H ↦ P x b) (show ∑ i ∈ (ℛ R a).index,
      TauCeti.HopfAlgebra.inverseAntipode hSH ((ℛ R a).right i) * (ℛ R a).left i =
      algebraMap R H (counit a) by
    rw [← TauCeti.HopfAlgebra.mul_inverseAntipode_rTensor_comm_comul_apply hSH a,
      ← (ℛ R a).eq, map_sum, map_sum, map_sum]; rfl)
  simp only [map_sum, LinearMap.sum_apply, P.pair_algebraMap_left] at hp; rw [hp, mul_comm]

private noncomputable def coalgLeftAct {C : Type*} [AddCommMonoid C] [Module R C]
    [CoalgebraStruct R C] (ψ : C →ₗ[R] R) : C →ₗ[R] C :=
  (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ.rTensor C ∘ₗ Coalgebra.comul

private noncomputable def coalgRightAct {C : Type*} [AddCommMonoid C] [Module R C]
    [CoalgebraStruct R C] (ψ : C →ₗ[R] R) : C →ₗ[R] C :=
  (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ ψ.lTensor C ∘ₗ Coalgebra.comul

private lemma counit_coalgLeftAct {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (ψ : C →ₗ[R] R) (c : C) : Coalgebra.counit (R := R) (coalgLeftAct (R := R) ψ c) = ψ c := by
  have h := LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ by
    simp [smul_eq_mul, mul_comm] : Coalgebra.counit (R := R) ∘ₗ
      (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ.rTensor C =
        ψ ∘ₗ (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ Coalgebra.counit.lTensor C) (comul c)
  simpa [coalgLeftAct, Coalgebra.lTensor_counit_comul] using h

private lemma comul_coalgLeftAct {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (ψ : C →ₗ[R] R) (c : C) : Coalgebra.comul (R := R) (coalgLeftAct (R := R) ψ c) =
      (coalgLeftAct (R := R) ψ).rTensor C (Coalgebra.comul (R := R) c) := by
  have h1 := LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ by simp :
      Coalgebra.comul (R := R) ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ.rTensor C =
        (_root_.TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ ψ.rTensor (C ⊗[R] C) ∘ₗ
          (Coalgebra.comul (R := R)).lTensor C) (Coalgebra.comul (R := R) c)
  have h2 := LinearMap.congr_fun (_root_.TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp [_root_.TensorProduct.smul_tmul'] : (_root_.TensorProduct.lid R (C ⊗[R] C)).toLinearMap
        ∘ₗ ψ.rTensor (C ⊗[R] C) ∘ₗ (_root_.TensorProduct.assoc R C C C).toLinearMap =
        ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ.rTensor C).rTensor C)
    ((Coalgebra.comul (R := R)).rTensor C (Coalgebra.comul c))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
  change Coalgebra.comul (R := R)
    ((_root_.TensorProduct.lid R C) (ψ.rTensor C (Coalgebra.comul (R := R) c))) = _
  rw [h1, ← Coalgebra.coassoc_apply, h2, ← LinearMap.rTensor_comp_apply]; rfl

private lemma comul_coalgRightAct {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (ψ : C →ₗ[R] R) (c : C) : Coalgebra.comul (R := R) (coalgRightAct (R := R) ψ c) =
      (coalgRightAct (R := R) ψ).lTensor C (Coalgebra.comul (R := R) c) := by
  have h1 := LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ by simp :
      Coalgebra.comul (R := R) ∘ₗ (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ ψ.lTensor C =
        (_root_.TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ ψ.lTensor (C ⊗[R] C) ∘ₗ
          (Coalgebra.comul (R := R)).rTensor C) (Coalgebra.comul (R := R) c)
  have h2 := LinearMap.congr_fun (ext_one_two fun _ _ _ ↦ by simp :
      (_root_.TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ ψ.lTensor (C ⊗[R] C) ∘ₗ
          (_root_.TensorProduct.assoc R C C C).symm.toLinearMap =
        ((_root_.TensorProduct.rid R C).toLinearMap ∘ₗ ψ.lTensor C).lTensor C)
    ((Coalgebra.comul (R := R)).lTensor C (Coalgebra.comul c))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
  change Coalgebra.comul (R := R)
    ((_root_.TensorProduct.rid R C) (ψ.lTensor C (Coalgebra.comul (R := R) c))) = _
  rw [h1, ← Coalgebra.coassoc_symm_apply, h2, ← LinearMap.lTensor_comp_apply]; rfl

private lemma coalgLeftAct_coalgRightAct_comm {C : Type*} [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (ψ₁ ψ₂ : C →ₗ[R] R) (c : C) :
    coalgLeftAct (R := R) ψ₁ (coalgRightAct (R := R) ψ₂ c) =
      coalgRightAct (R := R) ψ₂ (coalgLeftAct (R := R) ψ₁ c) := by
  have hM := LinearMap.congr_fun (_root_.TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp [smul_smul, mul_comm] : ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ₁.rTensor C) ∘ₗ
        ((_root_.TensorProduct.rid R C).toLinearMap ∘ₗ ψ₂.lTensor C).lTensor C ∘ₗ
        (_root_.TensorProduct.assoc R C C C).toLinearMap =
      ((_root_.TensorProduct.rid R C).toLinearMap ∘ₗ ψ₂.lTensor C) ∘ₗ
        ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ₁.rTensor C).rTensor C)
    ((Coalgebra.comul (R := R)).rTensor C (Coalgebra.comul c))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hM
  rw [Coalgebra.coassoc_apply (R := R) c] at hM
  change (_root_.TensorProduct.lid R C).toLinearMap (ψ₁.rTensor C (Coalgebra.comul
    (coalgRightAct (R := R) ψ₂ c))) = (_root_.TensorProduct.rid R C).toLinearMap
      (ψ₂.lTensor C (Coalgebra.comul (coalgLeftAct (R := R) ψ₁ c)))
  rw [comul_coalgRightAct, comul_coalgLeftAct]
  simpa [coalgLeftAct, coalgRightAct, LinearMap.rTensor_comp_apply,
    LinearMap.lTensor_comp_apply] using hM

private lemma map_coalgRightAct_coalgLeftAct_comul {C : Type*} [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (ψ₁ ψ₂ : C →ₗ[R] R)
    (hinv : toConv ψ₂ * toConv ψ₁ = (1 : WithConv (C →ₗ[R] R))) (c : C) :
    _root_.TensorProduct.map (coalgRightAct (R := R) ψ₂) (coalgLeftAct (R := R) ψ₁)
        (Coalgebra.comul (R := R) c) = Coalgebra.comul (R := R) c := by
  let μ : C ⊗[R] C →ₗ[R] R := LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map ψ₂ ψ₁
  have hc : μ ∘ₗ Coalgebra.comul (R := R) = Coalgebra.counit := LinearMap.ext fun y ↦ by
    have h := congrFun (congrArg DFunLike.coe (congrArg WithConv.ofConv hinv)) y
    rw [(ℛ R y).convMul_apply, LinearMap.convOne_apply] at h
    rw [LinearMap.comp_apply, ← (ℛ R y).eq, map_sum]; simpa [μ] using h
  have hM : _root_.TensorProduct.map ((_root_.TensorProduct.rid R C).toLinearMap ∘ₗ ψ₂.lTensor C)
      ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ₁.rTensor C) =
      ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ μ.rTensor C).lTensor C ∘ₗ
        (assoc4MR R C).toLinearMap :=
    ext_fourfold fun _ _ _ _ ↦ by
      simp [μ, assoc4MR, _root_.TensorProduct.smul_tmul', smul_smul, mul_comm]
  have hid : ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ μ.rTensor C) ∘ₗ comul₃ R C =
      LinearMap.id := by
    rw [comul₃, ← LinearMap.comp_assoc, LinearMap.comp_assoc _ (μ.rTensor C),
      ← LinearMap.rTensor_comp, hc]; exact lid_counit_comul
  rw [(_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      _root_.TensorProduct.map (coalgRightAct (R := R) ψ₂) (coalgLeftAct (R := R) ψ₁) =
        _root_.TensorProduct.map ((_root_.TensorProduct.rid R C).toLinearMap ∘ₗ ψ₂.lTensor C)
          ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ ψ₁.rTensor C) ∘ₗ
        _root_.TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R))),
    LinearMap.comp_apply, hM, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    comul4M_eq_comul4R c, ← LinearMap.lTensor_comp_apply, hid, LinearMap.lTensor_id,
    LinearMap.id_apply]

private lemma swapMul_eq (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (a : H) :
    swapMul P hSH b a = coalgLeftAct (R := R) (pairConvLeft P hSH)
      (coalgRightAct (R := R) (pairConvRight P) (a ⊗ₜ[R] b)) := by
  let ra₁ := ℛ R a; let rb₁ := ℛ R b
  let ra₂ := fun i ↦ ℛ R (ra₁.left i); let rb₂ := fun j ↦ ℛ R (rb₁.left j)
  rw [swapMul_repr P hSH ra₁ ra₂ rb₁ rb₂]
  have hr : coalgRightAct (R := R) (pairConvRight P) (a ⊗ₜ[R] b) =
      ∑ i ∈ ra₁.index, ∑ j ∈ rb₁.index,
        P (ra₁.right i) (rb₁.right j) • (ra₁.left i ⊗ₜ[R] rb₁.left j) := by
    rw [coalgRightAct, LinearMap.comp_apply, LinearMap.comp_apply, _root_.TensorProduct.comul_tmul,
      ← ra₁.eq, ← rb₁.eq, _root_.TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hl : coalgLeftAct (R := R) (pairConvLeft P hSH) (ra₁.left i ⊗ₜ[R] rb₁.left j) =
      ∑ i' ∈ (ra₂ i).index, ∑ j' ∈ (rb₂ j).index,
        P (TauCeti.HopfAlgebra.inverseAntipode hSH ((ra₂ i).left i')) ((rb₂ j).left j') •
          ((ra₂ i).right i' ⊗ₜ[R] (rb₂ j).right j') := by
    rw [coalgLeftAct, LinearMap.comp_apply, LinearMap.comp_apply, _root_.TensorProduct.comul_tmul,
      ← (ra₂ i).eq, ← (rb₂ j).eq, _root_.TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    simp
  rw [map_smul, hl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ by rw [smul_smul, mul_comm]

private lemma counit_swapMul (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (a : H) :
    Coalgebra.counit (R := R) (swapMul P hSH b a) =
      Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) b := by
  rw [swapMul_eq, counit_coalgLeftAct]
  have h := congrFun (congrArg DFunLike.coe
    (congrArg WithConv.ofConv (pairConvLeft_mul_pairConvRight P hSH))) (a ⊗ₜ[R] b)
  rw [LinearMap.convMul_apply, LinearMap.convOne_apply, Algebra.algebraMap_self_apply,
    _root_.TensorProduct.counit_tmul, smul_eq_mul, mul_comm] at h
  refine Eq.trans ?_ h; rw [coalgRightAct, LinearMap.comp_apply, LinearMap.comp_apply,
    ← (ℛ R (a ⊗ₜ[R] b)).eq]; simp [map_sum, smul_eq_mul, mul_comm]

private lemma counit_mulLeftH (a : H) (w : H ⊗[R] K) :
    Coalgebra.counit (R := R) (mulLeftH a w) = counit a * counit w :=
  w.inductionOn (fun _ _ ↦ by
    simp [mulLeftH_tmul, _root_.TensorProduct.counit_tmul, smul_eq_mul, Bialgebra.counit_mul]
    ring) fun _ _ hu hv ↦ by simp only [map_add, hu, hv, mul_add]

private lemma counit_mulRightK (b : K) (w : H ⊗[R] K) :
    Coalgebra.counit (R := R) (mulRightK b w) = counit w * counit b :=
  w.inductionOn (fun _ _ ↦ by
    simp [mulRightK_tmul, _root_.TensorProduct.counit_tmul, smul_eq_mul, Bialgebra.counit_mul]
    ring) fun _ _ hu hv ↦ by simp only [map_add, hu, hv, add_mul]

private noncomputable def reprOne (A : Type*) [Semiring A] [Bialgebra R A] :
    Coalgebra.Repr R (1 : A) Unit :=
  ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩

private lemma comul_tmul_one (a : H) :
    Coalgebra.comul (R := R) (tmul a 1 : DrinfeldDouble P hSH) = ∑ i ∈ (ℛ R a).index,
      (tmul ((ℛ R a).left i) 1 : DrinfeldDouble P hSH) ⊗ₜ[R] tmul ((ℛ R a).right i) 1 := by
  rw [comul_tmul_repr (ℛ R a) (reprOne K)]; simp [reprOne]

private lemma comul_one_tmul (b : K) :
    Coalgebra.comul (R := R) (tmul 1 b : DrinfeldDouble P hSH) = ∑ j ∈ (ℛ R b).index,
      (tmul 1 ((ℛ R b).left j) : DrinfeldDouble P hSH) ⊗ₜ[R] tmul 1 ((ℛ R b).right j) := by
  rw [comul_tmul_repr (reprOne H) (ℛ R b)]; simp [reprOne]

private lemma comul_tmul_one_mul (a : H) (y : DrinfeldDouble P hSH) :
    Coalgebra.comul (R := R) (tmul a 1 * y) =
      Coalgebra.comul (R := R) (tmul a 1 : DrinfeldDouble P hSH) * Coalgebra.comul (R := R) y :=
  y.induction_on (fun x z ↦ by
    rw [tmul_one_mul_tmul, comul_tmul_repr ((ℛ R a).mul (ℛ R x)) (ℛ R z), comul_tmul_one,
      comul_tmul_repr (ℛ R x) (ℛ R z), Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, tmul_one_mul_tmul,
      Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
      Finset.sum_product]) fun _ _ hu hv ↦ by simp only [mul_add, map_add, hu, hv]

private lemma comul_mul_one_tmul (x : DrinfeldDouble P hSH) (b : K) :
    Coalgebra.comul (R := R) (x * tmul 1 b) =
      Coalgebra.comul (R := R) x * Coalgebra.comul (R := R) (tmul 1 b : DrinfeldDouble P hSH) :=
  x.induction_on (fun a y ↦ by
    rw [tmul_mul_one_tmul, comul_tmul_repr (ℛ R a) ((ℛ R y).mul (ℛ R b)),
      comul_tmul_repr (ℛ R a) (ℛ R y), comul_one_tmul, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      tmul_mul_one_tmul, Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left,
      Coalgebra.Repr.mul_right, Finset.sum_product])
    fun _ _ hu hv ↦ by simp only [add_mul, map_add, hu, hv]

private lemma comul_ofTensor (t : H ⊗[R] K) :
    Coalgebra.comul (R := R) (ofTensor t : DrinfeldDouble P hSH) =
      _root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
        (toTensorLinearEquiv P hSH).symm.toLinearMap (Coalgebra.comul (R := R) t) := by
  change _root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
    (toTensorLinearEquiv P hSH).symm.toLinearMap
    (Coalgebra.comul (R := R) (toTensorLinearEquiv P hSH (ofTensor t))) = _
  rw [toTensorLinearEquiv_apply, toTensor_ofTensor]

private lemma comul_one_tmul_mul_tmul_one (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (b : K) (a : H) :
    Coalgebra.comul (R := R) ((tmul 1 b : DrinfeldDouble P hSH) * tmul a 1) =
      Coalgebra.comul (R := R) (tmul 1 b : DrinfeldDouble P hSH) *
        Coalgebra.comul (R := R) (tmul a 1 : DrinfeldDouble P hSH) := by
  let φ₁ := pairConvLeft P hSH; let φ₂ := pairConvRight P
  let T : H ⊗[R] K →ₗ[R] H ⊗[R] K := coalgLeftAct (R := R) φ₁ ∘ₗ coalgRightAct (R := R) φ₂
  have hLHS : Coalgebra.comul (R := R) ((tmul 1 b : DrinfeldDouble P hSH) * tmul a 1) =
      _root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
        (toTensorLinearEquiv P hSH).symm.toLinearMap (_root_.TensorProduct.map
          (coalgLeftAct (R := R) φ₁) (coalgRightAct (R := R) φ₂)
            (Coalgebra.comul (a ⊗ₜ[R] b))) := by
    rw [one_tmul_mul_tmul_one, swapMul_eq, comul_ofTensor, comul_coalgLeftAct,
      comul_coalgRightAct, ← LinearMap.id_comp (coalgRightAct (R := R) φ₂),
      ← LinearMap.comp_id (coalgLeftAct (R := R) φ₁), _root_.TensorProduct.map_comp]; rfl
  have hRHS : Coalgebra.comul (R := R) (tmul 1 b : DrinfeldDouble P hSH) *
        Coalgebra.comul (R := R) (tmul a 1 : DrinfeldDouble P hSH) =
      _root_.TensorProduct.map (toTensorLinearEquiv P hSH).symm.toLinearMap
        (toTensorLinearEquiv P hSH).symm.toLinearMap
        (_root_.TensorProduct.map T T (Coalgebra.comul (R := R) (a ⊗ₜ[R] b))) := by
    rw [comul_one_tmul, comul_tmul_one, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_tmul_mul_tmul_one,
      swapMul_eq]
    rw [Finset.sum_comm, _root_.TensorProduct.comul_tmul, ← (ℛ R a).eq, ← (ℛ R b).eq,
      _root_.TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, toTensorLinearEquiv_symm_apply, LinearMap.comp_apply, T, φ₁,
      φ₂]
  have hT : _root_.TensorProduct.map T T =
      _root_.TensorProduct.map (coalgLeftAct (R := R) φ₁) (coalgRightAct (R := R) φ₂) ∘ₗ
        _root_.TensorProduct.map (coalgRightAct (R := R) φ₂) (coalgLeftAct (R := R) φ₁) := by
    conv_lhs => rhs; rw [show T = coalgRightAct (R := R) φ₂ ∘ₗ coalgLeftAct (R := R) φ₁ from
      LinearMap.ext (coalgLeftAct_coalgRightAct_comm φ₁ φ₂)]
    rw [_root_.TensorProduct.map_comp]
  rw [hLHS, hRHS, hT, LinearMap.comp_apply,
    map_coalgRightAct_coalgLeftAct_comul φ₁ φ₂ (pairConvRight_mul_pairConvLeft P hSH)]

/-- Bialgebra structure on `DrinfeldDouble P hSH`. -/
noncomputable instance instBialgebra : Bialgebra R (DrinfeldDouble P hSH) :=
  Bialgebra.mk' R (DrinfeldDouble P hSH)
    (by rw [one_def, counit_tmul, Bialgebra.counit_one, Bialgebra.counit_one, one_mul])
    (fun {x y} ↦ x.induction_on (fun a₁ b₁ ↦ y.induction_on (fun a₂ b₂ ↦ by
      rw [tmul_mul_tmul, counit_ofTensor, counit_mulLeftH, counit_mulRightK, counit_swapMul,
        counit_tmul, counit_tmul]; ring)
      fun _ _ hu hv ↦ by simp only [mul_add, map_add, hu, hv])
      fun _ _ hu hv ↦ by simp only [add_mul, map_add, hu, hv])
    (by
      rw [one_def, comul_tmul, Bialgebra.comul_one, Bialgebra.comul_one]
      simp [Algebra.TensorProduct.one_def, ← tmul_def, ← one_def])
    (fun {x y} ↦ x.induction_on (fun a₁ b₁ ↦ y.induction_on (fun a₂ b₂ ↦ by
      rw [← tmul_one_mul_one_tmul a₁ b₁, ← tmul_one_mul_one_tmul a₂ b₂, mul_assoc,
        ← mul_assoc (tmul 1 b₁), comul_tmul_one_mul, comul_mul_one_tmul,
        comul_one_tmul_mul_tmul_one, comul_tmul_one_mul, comul_tmul_one_mul]
      simp only [mul_assoc]) fun _ _ hu hv ↦ by simp only [mul_add, map_add, hu, hv])
      fun _ _ hu hv ↦ by simp only [add_mul, map_add, hu, hv])

end BialgebraInstance

section HopfAlgebraInstance

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [HopfAlgebra R K] {P : HopfPairing R H K} {hSH : Function.Bijective (antipode R : H →ₗ[R] H)}

variable (P hSH) in
/-- Antipode linear map `S(a ⊗ b) = (1 ⊗ S_K b)(S_H a ⊗ 1)` on `DrinfeldDouble P hSH`. -/
noncomputable def antipodeMap : DrinfeldDouble P hSH →ₗ[R] DrinfeldDouble P hSH :=
  (toTensorLinearEquiv P hSH).symm.toLinearMap ∘ₗ _root_.TensorProduct.lift
    { toFun a :=
        { toFun b := swapMul P hSH (antipode R b) (antipode R a),
          map_add' _ _ := by simp [map_add], map_smul' _ _ := by simp [map_smul] },
      map_add' _ _ := by ext; simp [map_add], map_smul' _ _ := by ext; simp [map_smul] } ∘ₗ
    (toTensorLinearEquiv P hSH).toLinearMap

/-- Evaluation of `DrinfeldDouble.antipodeMap` on a pure tensor `tmul a b`. -/
theorem antipodeMap_tmul (a : H) (b : K) :
    antipodeMap P hSH (tmul a b) = ⟨swapMul P hSH (antipode R b) (antipode R a)⟩ := by
  simp [antipodeMap]

private lemma antipodeMap_convMul_id (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    toConv (antipodeMap P hSH) * toConv LinearMap.id = 1 := by
  apply WithConv.ext; refine LinearMap.ext fun x ↦ x.induction_on (fun a b ↦ ?_)
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv]
  rw [(reprTmul (ℛ R a) (ℛ R b)).convMul_apply, LinearMap.convOne_apply]
  simp only [reprTmul, LinearMap.id_apply, Finset.sum_product]
  have hprod (i j) : antipodeMap P hSH (tmul ((ℛ R a).left i) ((ℛ R b).left j)) *
      tmul ((ℛ R a).right i) ((ℛ R b).right j) =
      ((tmul 1 (antipode R ((ℛ R b).left j)) : DrinfeldDouble P hSH) *
        tmul (antipode R ((ℛ R a).left i) * (ℛ R a).right i) 1) * tmul 1 ((ℛ R b).right j) := by
    rw [antipodeMap_tmul, ← one_tmul_mul_tmul_one, ← tmul_one_mul_one_tmul ((ℛ R a).right i),
      mul_assoc, ← mul_assoc (tmul (antipode R ((ℛ R a).left i)) 1), tmul_one_mul_tmul, mul_assoc]
  simp_rw [hprod]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← sum_tmul,
    HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R a), ← algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
    tmul_mul_one_tmul, ← Finset.smul_sum, ← tmul_sum,
    HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R b),
    Algebra.algebraMap_eq_smul_one, tmul_smul, ← one_def, smul_smul, counit_tmul]

private lemma id_convMul_antipodeMap (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) :
    toConv LinearMap.id * toConv (antipodeMap P hSH) = 1 := by
  apply WithConv.ext; refine LinearMap.ext fun x ↦ x.induction_on (fun a b ↦ ?_)
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv]
  rw [(reprTmul (ℛ R a) (ℛ R b)).convMul_apply, LinearMap.convOne_apply]
  simp only [reprTmul, LinearMap.id_apply, Finset.sum_product]
  have hprod (i j) : (tmul ((ℛ R a).left i) ((ℛ R b).left j) : DrinfeldDouble P hSH) *
      antipodeMap P hSH (tmul ((ℛ R a).right i) ((ℛ R b).right j)) =
      ((tmul ((ℛ R a).left i) 1 : DrinfeldDouble P hSH) *
        tmul 1 ((ℛ R b).left j * antipode R ((ℛ R b).right j))) *
        tmul (antipode R ((ℛ R a).right i)) 1 := by
    rw [antipodeMap_tmul, ← one_tmul_mul_tmul_one, ← tmul_one_mul_one_tmul ((ℛ R a).left i),
      mul_assoc, ← mul_assoc (tmul 1 ((ℛ R b).left j)), tmul_mul_one_tmul, mul_assoc]
  simp_rw [hprod, ← Finset.sum_mul, ← Finset.mul_sum, ← tmul_sum,
    HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ R b),
    Algebra.algebraMap_eq_smul_one, tmul_smul, ← one_def, Algebra.mul_smul_comm, mul_one,
    Algebra.smul_mul_assoc, ← Finset.smul_sum, tmul_one_mul_tmul, ← sum_tmul,
    HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ R a), ← algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, smul_smul, counit_tmul, mul_comm]

/-- Hopf algebra structure on `DrinfeldDouble P hSH` when `K` is also an `R`-Hopf algebra. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (DrinfeldDouble P hSH) :=
  HopfAlgebra.ofConvInverse (antipodeMap P hSH)
    (by exact antipodeMap_convMul_id P hSH) (by exact id_convMul_antipodeMap P hSH)

/-- Evaluation of the Drinfeld double antipode on a pure tensor `tmul a b`. -/
@[simp, grind =]
theorem antipode_tmul (a : H) (b : K) :
    antipode R (tmul a b : DrinfeldDouble P hSH) =
      ⟨swapMul P hSH (antipode R b) (antipode R a)⟩ := antipodeMap_tmul a b

end HopfAlgebraInstance

section CanonicalEmbeddings

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [Bialgebra R K] {P : HopfPairing R H K} {hSH : Function.Bijective (antipode R : H →ₗ[R] H)}

variable (P hSH) in
/-- Canonical `R`-algebra embedding `H →ₐ[R] DrinfeldDouble P hSH`, `a ↦ a ⊗ 1`. -/
noncomputable def inlAlgHom : H →ₐ[R] DrinfeldDouble P hSH where
  toFun a := tmul a 1; map_one' := one_def.symm; map_mul' a₁ a₂ := (tmul_one_mul_tmul a₁ a₂ 1).symm
  map_zero' := tmul_zero_left 1; map_add' a₁ a₂ := tmul_add_left a₁ a₂ 1
  commutes' r := (algebraMap_apply r).symm

/-- Evaluation of `DrinfeldDouble.inlAlgHom`. -/
@[simp, grind =]
theorem inlAlgHom_apply (a : H) : inlAlgHom P hSH a = tmul a 1 := by rfl

variable (P hSH) in
/-- Canonical `R`-bialgebra embedding `H →ₐc[R] DrinfeldDouble P hSH`, `a ↦ a ⊗ 1`. -/
noncomputable def inlBialgHom : H →ₐc[R] DrinfeldDouble P hSH :=
  BialgHom.ofAlgHom (inlAlgHom P hSH) (AlgHom.ext fun a ↦ by simp [Bialgebra.counitAlgHom_apply])
    (AlgHom.ext fun a ↦ by simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      inlAlgHom_apply, comul_tmul_one, ← (ℛ R a).eq, map_sum, Algebra.TensorProduct.map_tmul])

/-- Evaluation of `DrinfeldDouble.inlBialgHom`. -/
@[simp, grind =]
theorem inlBialgHom_apply (a : H) : inlBialgHom P hSH a = tmul a 1 := by rfl

/-- Reinterpreting `DrinfeldDouble.inlBialgHom` as an `R`-algebra homomorphism yields
`DrinfeldDouble.inlAlgHom`. -/
@[simp]
theorem inlBialgHom_toAlgHom :
    (inlBialgHom P hSH : H →ₐ[R] DrinfeldDouble P hSH) = inlAlgHom P hSH := by rfl

variable (P hSH) in
/-- Canonical `R`-algebra embedding `K →ₐ[R] DrinfeldDouble P hSH`, `b ↦ 1 ⊗ b`. -/
noncomputable def inrAlgHom : K →ₐ[R] DrinfeldDouble P hSH where
  toFun b := tmul 1 b; map_one' := one_def.symm; map_mul' b₁ b₂ := (tmul_mul_one_tmul 1 b₁ b₂).symm
  map_zero' := tmul_zero_right 1; map_add' b₁ b₂ := tmul_add_right 1 b₁ b₂
  commutes' r := DrinfeldDouble.ext (by
    rw [algebraMap_apply, toTensor_tmul, toTensor_tmul, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← _root_.TensorProduct.smul_tmul])

/-- Evaluation of `DrinfeldDouble.inrAlgHom`. -/
@[simp, grind =]
theorem inrAlgHom_apply (b : K) : inrAlgHom P hSH b = tmul 1 b := by rfl

variable (P hSH) in
/-- Canonical `R`-bialgebra embedding `K →ₐc[R] DrinfeldDouble P hSH`, `b ↦ 1 ⊗ b`. -/
noncomputable def inrBialgHom : K →ₐc[R] DrinfeldDouble P hSH :=
  BialgHom.ofAlgHom (inrAlgHom P hSH) (AlgHom.ext fun b ↦ by simp [Bialgebra.counitAlgHom_apply])
    (AlgHom.ext fun b ↦ by simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      inrAlgHom_apply, comul_one_tmul, ← (ℛ R b).eq, map_sum, Algebra.TensorProduct.map_tmul])

/-- Evaluation of `DrinfeldDouble.inrBialgHom`. -/
@[simp, grind =]
theorem inrBialgHom_apply (b : K) : inrBialgHom P hSH b = tmul 1 b := by rfl

/-- Reinterpreting `DrinfeldDouble.inrBialgHom` as an `R`-algebra homomorphism yields
`DrinfeldDouble.inrAlgHom`. -/
@[simp]
theorem inrBialgHom_toAlgHom :
    (inrBialgHom P hSH : K →ₐ[R] DrinfeldDouble P hSH) = inrAlgHom P hSH := by rfl

/-- Algebra morphisms out of `DrinfeldDouble P hSH` are uniquely determined on `inlAlgHom`
and `inrAlgHom`. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : DrinfeldDouble P hSH →ₐ[R] A}
    (hH : f.comp (inlAlgHom P hSH) = g.comp (inlAlgHom P hSH))
    (hK : f.comp (inrAlgHom P hSH) = g.comp (inrAlgHom P hSH)) : f = g :=
  AlgHom.ext fun x ↦ x.induction_on (fun a b ↦ by
    rw [← tmul_one_mul_one_tmul a b, map_mul, map_mul]
    have ha := AlgHom.congr_fun hH a; have hb := AlgHom.congr_fun hK b
    simp only [AlgHom.comp_apply, inlAlgHom_apply, inrAlgHom_apply] at ha hb; rw [ha, hb])
    fun _ _ hu hv ↦ by simp only [map_add, hu, hv]

/-- Bialgebra morphisms out of `DrinfeldDouble P hSH` are uniquely determined on `inlBialgHom`
and `inrBialgHom`. -/
@[ext]
theorem bialgHom_ext {A : Type*} [Semiring A] [Bialgebra R A]
    {f g : DrinfeldDouble P hSH →ₐc[R] A}
    (hH : f.comp (inlBialgHom P hSH) = g.comp (inlBialgHom P hSH))
    (hK : f.comp (inrBialgHom P hSH) = g.comp (inrBialgHom P hSH)) : f = g :=
  BialgHom.coe_toAlgHom_injective (hom_ext
    (AlgHom.ext fun a ↦ by simpa [inlBialgHom_apply] using BialgHom.congr_fun hH a)
    (AlgHom.ext fun b ↦ by simpa [inrBialgHom_apply] using BialgHom.congr_fun hK b))

/-- Factoring pure tensors through canonical embeddings: `inl a * inr b = tmul a b`. -/
@[grind =]
theorem inl_mul_inr (a : H) (b : K) : inlAlgHom P hSH a * inrAlgHom P hSH b = tmul a b :=
  tmul_one_mul_one_tmul a b

/-- Cross-commutation of the canonical embeddings: `inr b * inl a = swapMul P hSH b a`. -/
theorem inr_mul_inl (b : K) (a : H) :
    inrAlgHom P hSH b * inlAlgHom P hSH a = ⟨swapMul P hSH b a⟩ := one_tmul_mul_tmul_one b a

end CanonicalEmbeddings

end HopfAlgebra.DrinfeldDouble
