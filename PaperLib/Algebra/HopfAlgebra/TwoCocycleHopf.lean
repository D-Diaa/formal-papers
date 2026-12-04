module

public import PaperLib.Algebra.HopfAlgebra.TwoCocycle
public import Mathlib.RingTheory.HopfAlgebra.Convolution

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Doi–Takeuchi Deformed Antipode for Hopf $2$-Cocycle Deformations

Over a commutative semiring $R$, an $R$-Hopf algebra $K$, and a normalized Hopf $2$-cocycle
$\sigma \in Z^2(K, R)$ (`HopfAlgebra.TwoCocycle R K`), this module equips the bialgebra
deformation $K^\sigma$ (`HopfAlgebra.CocycleDeform σ`, constructed in
`PaperLib.Algebra.HopfAlgebra.TwoCocycle`) with the Doi–Takeuchi deformed antipode
$S^\sigma(x) = \sum u_\sigma(x_1)\, S(x_2)\, u_\sigma^{-1}(x_3)$ and the resulting
`HopfAlgebra R (CocycleDeform σ)` instance:

- Left and right Doi–Takeuchi antipode twist functionals `antipodeLeftTwist σ`
  ($u_\sigma(x) = \sum \sigma(x_1, S(x_2))$) and `antipodeRightTwist σ`
  ($u_\sigma^{-1}(x) = \sum \sigma^{-1}(S(x_1), x_2)$), together with their Sweedler evaluations
  and the convolution cancellation identity $u_\sigma * u_\sigma^{-1} = \varepsilon$
  (`antipodeLeftTwist_convMul_rightTwist`).
- The deformed antipode `deformedAntipode σ` on `CocycleDeform σ`, its left and right convolution
  antipode laws `deformedAntipode_convMul_id` and `id_convMul_deformedAntipode`, and the
  `HopfAlgebra R (CocycleDeform σ)` instance `instHopfAlgebra`.

## Main declarations

- `HopfAlgebra.CocycleDeform.antipodeLeftTwist`,
  `HopfAlgebra.CocycleDeform.antipodeRightTwist`,
  `HopfAlgebra.CocycleDeform.antipodeLeftTwist_convMul_rightTwist`.
- `HopfAlgebra.CocycleDeform.deformedAntipodeMap`,
  `HopfAlgebra.CocycleDeform.deformedAntipode`,
  `HopfAlgebra.CocycleDeform.deformedAntipode_convMul_id`,
  `HopfAlgebra.CocycleDeform.id_convMul_deformedAntipode`,
  `HopfAlgebra.CocycleDeform.instHopfAlgebra`.
-/

@[expose] public section

open scoped Coalgebra TensorProduct
open Coalgebra WithConv

namespace HopfAlgebra.CocycleDeform

section Hopf

variable {R K : Type*} [CommSemiring R] [Semiring K] [HopfAlgebra R K]

private lemma sum_right_counit_smul {ι : Type*} {x : K} (rx : Coalgebra.Repr R x ι) :
    ∑ i ∈ rx.index, Coalgebra.counit (R := R) (rx.right i) • rx.left i = x := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid R K) (Coalgebra.sum_tmul_counit_eq (R := R) rx)

private noncomputable def reprToDeform {σ : TwoCocycle R K} {ι : Type*} {x : K}
    (rx : Coalgebra.Repr R x ι) : Coalgebra.Repr R (toDeform (σ := σ) x) ι :=
  ⟨rx.index, fun i ↦ toDeform (rx.left i), fun i ↦ toDeform (rx.right i), by
    symm
    change TensorProduct.map (linearEquiv σ).symm.toLinearMap (linearEquiv σ).symm.toLinearMap
      (Coalgebra.comul x) = _
    rw [← rx.eq, map_sum]; rfl⟩

/-- Left Doi–Takeuchi antipode twist linear functional $u_\sigma(x) = \sum \sigma(x_1, S(x_2))$. -/
noncomputable def antipodeLeftTwist (σ : TwoCocycle R K) : K →ₗ[R] R :=
  σ.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode R) ∘ₗ Coalgebra.comul

/-- Right Doi–Takeuchi antipode twist linear functional
$u_\sigma^{-1}(x) = \sum \sigma^{-1}(S(x_1), x_2)$. -/
noncomputable def antipodeRightTwist (σ : TwoCocycle R K) : K →ₗ[R] R :=
  σ.inv ∘ₗ TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id ∘ₗ Coalgebra.comul

/-- Sweedler evaluation of `antipodeLeftTwist σ`. -/
theorem antipodeLeftTwist_repr {ι : Type*} (σ : TwoCocycle R K) {x : K}
    (rx : Coalgebra.Repr R x ι) :
    antipodeLeftTwist σ x =
      ∑ i ∈ rx.index, σ (rx.left i ⊗ₜ[R] HopfAlgebra.antipode R (rx.right i)) := by
  rw [antipodeLeftTwist, LinearMap.comp_apply, LinearMap.comp_apply, ← rx.eq, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, TwoCocycle.toLinearMap_apply]

/-- Sweedler evaluation of `antipodeRightTwist σ`. -/
theorem antipodeRightTwist_repr {ι : Type*} (σ : TwoCocycle R K) {x : K}
    (rx : Coalgebra.Repr R x ι) :
    antipodeRightTwist σ x =
      ∑ i ∈ rx.index, σ.inv (HopfAlgebra.antipode R (rx.left i) ⊗ₜ[R] rx.right i) := by
  rw [antipodeRightTwist, LinearMap.comp_apply, LinearMap.comp_apply, ← rx.eq, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]

private noncomputable def reprAntipode {ι : Type*} {x : K} (rx : Coalgebra.Repr R x ι) :
    Coalgebra.Repr R (HopfAlgebra.antipode R x) ι :=
  ⟨rx.index, fun i ↦ HopfAlgebra.antipode R (rx.right i),
    fun i ↦ HopfAlgebra.antipode R (rx.left i), by
    rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← rx.eq, map_sum, map_sum]; rfl⟩

/-- Coassociativity helper:
`assoc ((Δ ⊗ Δ)(Δ y)) = (id ⊗ assoc) ((id ⊗ (Δ ⊗ id)) ((id ⊗ Δ)(Δ y)))`. -/
private lemma assoc_map_comul_comul (y : K) :
    (TensorProduct.assoc R K K (K ⊗[R] K))
      (TensorProduct.map Coalgebra.comul Coalgebra.comul (Coalgebra.comul y)) =
    (TensorProduct.assoc R K K K).toLinearMap.lTensor K
      ((Coalgebra.comul.rTensor K).lTensor K (Coalgebra.comul.lTensor K (Coalgebra.comul y))) := by
  have h1 : (TensorProduct.assoc R K K (K ⊗[R] K)).toLinearMap ∘ₗ
      TensorProduct.map Coalgebra.comul Coalgebra.comul =
      (Coalgebra.comul.lTensor K).lTensor K ∘ₗ (TensorProduct.assoc R K K K).toLinearMap ∘ₗ
        Coalgebra.comul.rTensor K :=
    TensorProduct.ext' fun u v ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← (ℛ R u).eq,
        TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  have h2 := LinearMap.congr_fun h1 (Coalgebra.comul y)
  simp only [LinearMap.comp_apply] at h2
  change (TensorProduct.assoc R K K (K ⊗[R] K)).toLinearMap _ = _
  rw [h2, LinearEquiv.coe_coe, Coalgebra.coassoc_apply, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp, ← Coalgebra.coassoc, LinearMap.lTensor_comp, LinearMap.lTensor_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]

/-- Evaluating `twoCocycleLHS σ` on `∑ y₁ ⊗ₜ S y₂ ⊗ₜ c` yields `u_σ(y) * ε(c)`. -/
private lemma twoCocycleLHS_antipode_sum (σ : TwoCocycle R K) (y c : K) :
    ∑ i ∈ (ℛ R y).index,
      twoCocycleLHS σ.toLinearMap
        (((ℛ R y).left i ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R y).right i)) ⊗ₜ[R] c) =
      antipodeLeftTwist σ y * Coalgebra.counit (R := R) c := by
  let Ψ : K ⊗[R] (K ⊗[R] (K ⊗[R] K)) →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ
      TensorProduct.map
        (σ.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode R))
        (σ.toLinearMap ∘ₗ (LinearMap.mul' R K ∘ₗ
          TensorProduct.map LinearMap.id (HopfAlgebra.antipode R)).rTensor K ∘ₗ
          (TensorProduct.mk R (K ⊗[R] K) K).flip c) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.comm R K K).toLinearMap ∘ₗ
      (TensorProduct.assoc R K K (K ⊗[R] K)).symm.toLinearMap
  have hΨ : ∀ a b d e : K, Ψ (a ⊗ₜ[R] (b ⊗ₜ[R] (d ⊗ₜ[R] e))) =
      σ (a ⊗ₜ[R] HopfAlgebra.antipode R e) * σ ((b * HopfAlgebra.antipode R d) ⊗ₜ[R] c) :=
    fun a b d e ↦ by simp [Ψ]
  have hLHS : Ψ ((TensorProduct.assoc R K K (K ⊗[R] K))
        (TensorProduct.map Coalgebra.comul Coalgebra.comul (Coalgebra.comul y))) =
      ∑ i ∈ (ℛ R y).index,
        twoCocycleLHS σ.toLinearMap
          (((ℛ R y).left i ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R y).right i)) ⊗ₜ[R] c) := by
    rw [← (ℛ R y).eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, twoCocycleLHS_tmul σ.toLinearMap
      (ℛ R ((ℛ R y).left i)) (reprAntipode (ℛ R ((ℛ R y).right i))) c,
      ← (ℛ R ((ℛ R y).left i)).eq, ← (ℛ R ((ℛ R y).right i)).eq, TensorProduct.sum_tmul, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.assoc_tmul, hΨ]; rfl
  have hRHS : Ψ ((TensorProduct.assoc R K K K).toLinearMap.lTensor K
        ((Coalgebra.comul.rTensor K).lTensor K (Coalgebra.comul.lTensor K (Coalgebra.comul y)))) =
      antipodeLeftTwist σ y * Coalgebra.counit (R := R) c := by
    rw [← (ℛ R y).eq, map_sum, map_sum, map_sum, map_sum, antipodeLeftTwist_repr σ (ℛ R y),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R y).right i)).eq, TensorProduct.tmul_sum,
      map_sum, map_sum, map_sum]
    have hmid : ∀ j ∈ (ℛ R ((ℛ R y).right i)).index,
        Ψ ((TensorProduct.assoc R K K K).toLinearMap.lTensor K
          ((Coalgebra.comul.rTensor K).lTensor K
            ((ℛ R y).left i ⊗ₜ[R] ((ℛ R ((ℛ R y).right i)).left j ⊗ₜ[R]
              (ℛ R ((ℛ R y).right i)).right j)))) =
        Coalgebra.counit (R := R) ((ℛ R ((ℛ R y).right i)).left j) •
          (σ ((ℛ R y).left i ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R ((ℛ R y).right i)).right j)) *
            Coalgebra.counit (R := R) c) := fun j _ ↦ by
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        ← (ℛ R ((ℛ R ((ℛ R y).right i)).left j)).eq, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, map_sum, map_sum]
      simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, hΨ]
      rw [← Finset.mul_sum, ← map_sum, ← TensorProduct.sum_tmul,
        HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R ((ℛ R ((ℛ R y).right i)).left j)),
        ← TensorProduct.smul_tmul', map_smul, σ.one_left_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hmid]
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R ((ℛ R y).right i)), map_sum,
      TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, TensorProduct.tmul_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [← hLHS, assoc_map_comul_comul, hRHS]

/-- Key Doi–Takeuchi identity: `u_σ * v_σ = ε` in `WithConv (K →ₗ[R] R)`. -/
theorem antipodeLeftTwist_convMul_rightTwist (σ : TwoCocycle R K) :
    toConv (antipodeLeftTwist σ) * toConv (antipodeRightTwist σ) = 1 := by
  have htripleS : ∀ a y c : K,
      ∑ j ∈ (ℛ R y).index, ∑ k ∈ (ℛ R c).index,
        σ.inv (HopfAlgebra.antipode R ((ℛ R y).right j) ⊗ₜ[R] (ℛ R c).left k) *
          twoCocycleLHS σ.toLinearMap
            ((a ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R y).left j)) ⊗ₜ[R] (ℛ R c).right k) =
      σ (a ⊗ₜ[R] (HopfAlgebra.antipode R y * c)) :=
    fun a y c ↦ σ.sum_inv_mul_twoCocycleLHS a (reprAntipode (ℛ R y)) (ℛ R c)
  apply WithConv.ext; refine LinearMap.ext fun x ↦ ?_
  rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  let Φ : (K ⊗[R] K) ⊗[R] K →ₗ[R] R :=
    σ.toLinearMap ∘ₗ TensorProduct.map LinearMap.id
      (LinearMap.mul' R K ∘ₗ (HopfAlgebra.antipode R).rTensor K) ∘ₗ
    (TensorProduct.assoc R K K K).toLinearMap
  have hΦ : ∀ a b c : K, Φ ((a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      σ (a ⊗ₜ[R] (HopfAlgebra.antipode R b * c)) := fun a b c ↦ by simp [Φ]
  have hR : Φ ((TensorProduct.assoc R K K K).symm (Coalgebra.comul.lTensor K (Coalgebra.comul x))) =
      Coalgebra.counit (R := R) x := by
    rw [← (ℛ R x).eq, map_sum, map_sum, map_sum]
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R x).right i)).eq, TensorProduct.tmul_sum, map_sum,
      map_sum]
    simp only [TensorProduct.assoc_symm_tmul, hΦ]
    rw [← map_sum, ← TensorProduct.tmul_sum,
      HopfAlgebra.sum_antipode_mul_eq_smul (ℛ R ((ℛ R x).right i)),
      TensorProduct.tmul_smul, map_smul, σ.one_right_apply, smul_eq_mul, map_smul, smul_eq_mul,
      mul_comm]
  have hL : Φ (Coalgebra.comul.rTensor K (Coalgebra.comul x)) =
      ∑ i ∈ (ℛ R x).index,
        antipodeLeftTwist σ ((ℛ R x).left i) * antipodeRightTwist σ ((ℛ R x).right i) := by
    let Θ : (K ⊗[R] (K ⊗[R] K)) ⊗[R] K →ₗ[R] R :=
      LinearMap.mul' R R ∘ₗ
        TensorProduct.map
          (σ.inv ∘ₗ (HopfAlgebra.antipode R).rTensor K)
          (twoCocycleLHS σ.toLinearMap ∘ₗ ((HopfAlgebra.antipode R).lTensor K).rTensor K) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R K (K ⊗[R] K) K K).toLinearMap ∘ₗ
        TensorProduct.map
          ((TensorProduct.comm R (K ⊗[R] K) K).toLinearMap ∘ₗ
            (TensorProduct.assoc R K K K).symm.toLinearMap)
          LinearMap.id ∘ₗ
        Coalgebra.comul.lTensor (K ⊗[R] (K ⊗[R] K))
    have hΘ : ∀ a b₁ b₂ c : K, Θ ((a ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂)) ⊗ₜ[R] c) =
        ∑ k ∈ (ℛ R c).index,
          σ.inv (HopfAlgebra.antipode R b₂ ⊗ₜ[R] (ℛ R c).left k) *
            twoCocycleLHS σ.toLinearMap
              ((a ⊗ₜ[R] HopfAlgebra.antipode R b₁) ⊗ₜ[R] (ℛ R c).right k) := fun a b₁ b₂ c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, ← (ℛ R c).eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum,
        map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul,
          TensorProduct.tensorTensorTensorComm_tmul]
    have hΘ_L : Θ ((Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).rTensor K (Coalgebra.comul x)) =
        Φ (Coalgebra.comul.rTensor K (Coalgebra.comul x)) := by
      rw [← (ℛ R x).eq, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change Θ (Coalgebra.comul.lTensor K (Coalgebra.comul ((ℛ R x).left i)) ⊗ₜ[R]
          (ℛ R x).right i) = _
      rw [← (ℛ R ((ℛ R x).left i)).eq, map_sum, TensorProduct.sum_tmul, TensorProduct.sum_tmul,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R ((ℛ R x).left i)).right j)).eq,
        TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum, hΦ, ← htripleS]
      simp_rw [hΘ]
    have hΘ_co : (Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).rTensor K (Coalgebra.comul x) =
        ((TensorProduct.assoc R K K K).toLinearMap ∘ₗ Coalgebra.comul.rTensor K ∘ₗ
          Coalgebra.comul).rTensor K (Coalgebra.comul x) := by rw [Coalgebra.coassoc]
    rw [← hΘ_L, hΘ_co]
    let Θ' : ((K ⊗[R] K) ⊗[R] K) ⊗[R] K →ₗ[R] R :=
      Θ ∘ₗ (TensorProduct.assoc R K K K).toLinearMap.rTensor K
    have hΘ' : ∀ y b₂ c : K, Θ' ((Coalgebra.comul y ⊗ₜ[R] b₂) ⊗ₜ[R] c) =
        antipodeLeftTwist σ y * σ.inv (HopfAlgebra.antipode R b₂ ⊗ₜ[R] c) := fun y b₂ c ↦ by
      rw [← (ℛ R y).eq, TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum]
      have hterm : ∀ j ∈ (ℛ R y).index,
          Θ' ((((ℛ R y).left j ⊗ₜ[R] (ℛ R y).right j) ⊗ₜ[R] b₂) ⊗ₜ[R] c) =
            ∑ k ∈ (ℛ R c).index,
              σ.inv (HopfAlgebra.antipode R b₂ ⊗ₜ[R] (ℛ R c).left k) *
                twoCocycleLHS σ.toLinearMap
                  (((ℛ R y).left j ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R y).right j)) ⊗ₜ[R]
                    (ℛ R c).right k) := fun j _ ↦ hΘ ..
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hk : ∀ k ∈ (ℛ R c).index,
          ∑ j ∈ (ℛ R y).index,
            σ.inv (HopfAlgebra.antipode R b₂ ⊗ₜ[R] (ℛ R c).left k) *
              twoCocycleLHS σ.toLinearMap
                (((ℛ R y).left j ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R y).right j)) ⊗ₜ[R]
                  (ℛ R c).right k) =
          antipodeLeftTwist σ y * (Coalgebra.counit (R := R) ((ℛ R c).right k) *
              σ.inv (HopfAlgebra.antipode R b₂ ⊗ₜ[R] (ℛ R c).left k)) := fun k _ ↦ by
        rw [← Finset.mul_sum, twoCocycleLHS_antipode_sum]; ring
      rw [Finset.sum_congr rfl hk, ← Finset.mul_sum]
      congr 1
      conv_rhs => rw [← sum_right_counit_smul (ℛ R c), TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul]
    have hstep : Θ (((TensorProduct.assoc R K K K).toLinearMap ∘ₗ Coalgebra.comul.rTensor K ∘ₗ
          Coalgebra.comul).rTensor K (Coalgebra.comul x)) =
        Θ' ((Coalgebra.comul.rTensor K).rTensor K
          (Coalgebra.comul.rTensor K (Coalgebra.comul x))) := by
      have hlin : ((TensorProduct.assoc R K K K).toLinearMap ∘ₗ
            (Coalgebra.comul.rTensor K ∘ₗ Coalgebra.comul)).rTensor K =
          (TensorProduct.assoc R K K K).toLinearMap.rTensor K ∘ₗ
            (Coalgebra.comul.rTensor K).rTensor K ∘ₗ Coalgebra.comul.rTensor K := by
        rw [LinearMap.rTensor_comp, LinearMap.rTensor_comp]
      exact congrArg Θ (LinearMap.congr_fun hlin (Coalgebra.comul x))
    let Θ'' : K ⊗[R] (K ⊗[R] K) →ₗ[R] R :=
      Θ' ∘ₗ (Coalgebra.comul.rTensor K).rTensor K ∘ₗ
        (TensorProduct.assoc R K K K).symm.toLinearMap
    have hΘ''_eq : Θ' ((Coalgebra.comul.rTensor K).rTensor K
          (Coalgebra.comul.rTensor K (Coalgebra.comul x))) =
        Θ'' (Coalgebra.comul.lTensor K (Coalgebra.comul x)) := by
      rw [← Coalgebra.coassoc_apply]
      change Θ' ((Coalgebra.comul.rTensor K).rTensor K
          (Coalgebra.comul.rTensor K (Coalgebra.comul x))) =
        Θ' ((Coalgebra.comul.rTensor K).rTensor K
          ((TensorProduct.assoc R K K K).symm
            ((TensorProduct.assoc R K K K) (Coalgebra.comul.rTensor K (Coalgebra.comul x)))))
      rw [LinearEquiv.symm_apply_apply]
    rw [hstep, hΘ''_eq, ← (ℛ R x).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R x).right i)).eq, TensorProduct.tmul_sum, map_sum,
      antipodeRightTwist_repr σ (ℛ R ((ℛ R x).right i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ hΘ' ..
  have hco := congrArg Φ (congrArg (TensorProduct.assoc R K K K).symm (Coalgebra.coassoc_apply x))
  simp only [LinearEquiv.symm_apply_apply] at hco
  rw [← hL, hco, hR]

/-- Underlying linear map of the Doi–Takeuchi deformed antipode on `K`:
$S^\sigma = (\eta \circ u_\sigma) * S * (\eta \circ u_\sigma^{-1})$ in `WithConv (K →ₗ[R] K)`. -/
noncomputable def deformedAntipodeMap (σ : TwoCocycle R K) : K →ₗ[R] K :=
  (toConv (Algebra.linearMap R K ∘ₗ antipodeLeftTwist σ) *
    toConv (HopfAlgebra.antipode R) *
    toConv (Algebra.linearMap R K ∘ₗ antipodeRightTwist σ)).ofConv

/-- The Doi–Takeuchi deformed antipode $S^\sigma : K^\sigma \to_R K^\sigma$. -/
noncomputable def deformedAntipode (σ : TwoCocycle R K) :
    CocycleDeform σ →ₗ[R] CocycleDeform σ :=
  (linearEquiv σ).symm.toLinearMap ∘ₗ deformedAntipodeMap σ ∘ₗ (linearEquiv σ).toLinearMap

@[simp, grind =] theorem ofDeform_deformedAntipode (σ : TwoCocycle R K) (x : CocycleDeform σ) :
    (deformedAntipode σ x).ofDeform = deformedAntipodeMap σ x.ofDeform := rfl

private noncomputable def deformLeftTwistConv (σ : TwoCocycle R K) :
    WithConv (CocycleDeform σ →ₗ[R] CocycleDeform σ) :=
  (Algebra.ofId R (CocycleDeform σ)).convPostcomp
    ((coalgEquiv σ).toCoalgHom.convPrecomp (toConv (antipodeLeftTwist σ)))

private noncomputable def deformRightTwistConv (σ : TwoCocycle R K) :
    WithConv (CocycleDeform σ →ₗ[R] CocycleDeform σ) :=
  (Algebra.ofId R (CocycleDeform σ)).convPostcomp
    ((coalgEquiv σ).toCoalgHom.convPrecomp (toConv (antipodeRightTwist σ)))

private noncomputable def baseAntipodeConv (σ : TwoCocycle R K) :
    WithConv (CocycleDeform σ →ₗ[R] CocycleDeform σ) :=
  toConv ((linearEquiv σ).symm.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ (linearEquiv σ).toLinearMap)

private lemma deformLeftTwistConv_mul_right (σ : TwoCocycle R K) :
    deformLeftTwistConv σ * deformRightTwistConv σ = 1 := by
  simp only [deformLeftTwistConv, deformRightTwistConv, ← map_mul,
    antipodeLeftTwist_convMul_rightTwist σ, map_one]

private lemma antipode_deformed_left_id (σ : TwoCocycle R K) :
    toConv (deformedAntipode σ) =
      deformLeftTwistConv σ * baseAntipodeConv σ * deformRightTwistConv σ := by
  apply WithConv.ext; refine LinearMap.ext fun x ↦ ext ?_
  change deformedAntipodeMap σ x.ofDeform =
    ((deformLeftTwistConv σ * baseAntipodeConv σ * deformRightTwistConv σ) x).ofDeform
  rw [deformedAntipodeMap, mul_assoc, mul_assoc, (ℛ R x.ofDeform).convMul_apply,
    (reprToDeform (σ := σ) (ℛ R x.ofDeform)).convMul_apply]
  simp only [ofDeform_sum, reprToDeform]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(ℛ R ((ℛ R x.ofDeform).right i)).convMul_apply,
    (reprToDeform (σ := σ) (ℛ R ((ℛ R x.ofDeform).right i))).convMul_apply]
  simp only [reprToDeform, Finset.mul_sum, ofDeform_mul, ofDeform_sum, LinearMap.comp_apply,
    Algebra.linearMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change algebraMap R K (antipodeLeftTwist σ ((ℛ R x.ofDeform).left i)) *
      (HopfAlgebra.antipode R ((ℛ R ((ℛ R x.ofDeform).right i)).left j) *
        algebraMap R K (antipodeRightTwist σ ((ℛ R ((ℛ R x.ofDeform).right i)).right j))) =
    deformedMulMap σ (algebraMap R K (antipodeLeftTwist σ ((ℛ R x.ofDeform).left i)) ⊗ₜ[R]
      deformedMulMap σ (HopfAlgebra.antipode R ((ℛ R ((ℛ R x.ofDeform).right i)).left j) ⊗ₜ[R]
        algebraMap R K (antipodeRightTwist σ ((ℛ R ((ℛ R x.ofDeform).right i)).right j))))
  rw [Algebra.algebraMap_eq_smul_one (antipodeLeftTwist σ _),
    Algebra.algebraMap_eq_smul_one (antipodeRightTwist σ _),
    TensorProduct.tmul_smul, map_smul, deformedMulMap_tmul_one,
    ← TensorProduct.smul_tmul', map_smul, deformedMulMap_one_tmul,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

private lemma deformedMul_antipode_cancel_left (σ : TwoCocycle R K) (z : K) :
    ∑ i ∈ (ℛ R z).index, ∑ j ∈ (ℛ R ((ℛ R z).right i)).index,
      σ (HopfAlgebra.antipode R ((ℛ R z).left i) ⊗ₜ[R] (ℛ R ((ℛ R z).right i)).right j) *
        antipodeRightTwist σ ((ℛ R ((ℛ R z).right i)).left j) =
      Coalgebra.counit (R := R) z := by
  let Ψ : K ⊗[R] (K ⊗[R] (K ⊗[R] K)) →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map σ.inv σ.toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) ∘ₗ
        (TensorProduct.comm R K K).toLinearMap) LinearMap.id ∘ₗ
      (TensorProduct.assoc R K K (K ⊗[R] K)).symm.toLinearMap
  have hΨ : ∀ a b d e : K, Ψ (a ⊗ₜ[R] (b ⊗ₜ[R] (d ⊗ₜ[R] e))) =
      σ.inv (HopfAlgebra.antipode R b ⊗ₜ[R] d) * σ (HopfAlgebra.antipode R a ⊗ₜ[R] e) :=
    fun a b d e ↦ by simp [Ψ]
  have h1 : Ψ ((TensorProduct.assoc R K K (K ⊗[R] K))
        (TensorProduct.map Coalgebra.comul Coalgebra.comul (Coalgebra.comul z))) =
      Coalgebra.counit (R := R) z := by
    rw [← (ℛ R z).eq, map_sum, map_sum, map_sum]
    have ht : ∀ i ∈ (ℛ R z).index,
        Ψ ((TensorProduct.assoc R K K (K ⊗[R] K))
          (TensorProduct.map Coalgebra.comul Coalgebra.comul
            ((ℛ R z).left i ⊗ₜ[R] (ℛ R z).right i))) =
        Coalgebra.counit (R := R) ((ℛ R z).left i) *
          Coalgebra.counit (R := R) ((ℛ R z).right i) := fun i _ ↦ by
      rw [TensorProduct.map_tmul, ← (ℛ R ((ℛ R z).left i)).eq, ← (ℛ R ((ℛ R z).right i)).eq,
        TensorProduct.sum_tmul, map_sum, map_sum]
      have heq := σ.sum_inv_mul (reprAntipode (ℛ R ((ℛ R z).left i))) (ℛ R ((ℛ R z).right i))
      simp only [reprAntipode, HopfAlgebra.counit_antipode] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.assoc_tmul, hΨ]
    rw [Finset.sum_congr rfl ht]
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R z), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [← h1, assoc_map_comul_comul, ← (ℛ R z).eq, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R z).right i)).eq, TensorProduct.tmul_sum,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    ← (ℛ R ((ℛ R ((ℛ R z).right i)).left j)).eq, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum, map_sum,
    antipodeRightTwist_repr σ (ℛ R ((ℛ R ((ℛ R z).right i)).left j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, hΨ, mul_comm]

private lemma deformedMul_antipode_cancel_right (σ : TwoCocycle R K) (z : K) :
    ∑ i ∈ (ℛ R z).index, ∑ j ∈ (ℛ R ((ℛ R z).right i)).index,
      σ.inv ((ℛ R z).left i ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R ((ℛ R z).right i)).right j)) *
        antipodeLeftTwist σ ((ℛ R ((ℛ R z).right i)).left j) =
      Coalgebra.counit (R := R) z := by
  let Ψ : K ⊗[R] (K ⊗[R] (K ⊗[R] K)) →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map σ.inv σ.toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.map (HopfAlgebra.antipode R)
        (HopfAlgebra.antipode R) ∘ₗ (TensorProduct.comm R K K).toLinearMap) ∘ₗ
      (TensorProduct.assoc R K K (K ⊗[R] K)).symm.toLinearMap
  have hΨ : ∀ a b d e : K, Ψ (a ⊗ₜ[R] (b ⊗ₜ[R] (d ⊗ₜ[R] e))) =
      σ.inv (a ⊗ₜ[R] HopfAlgebra.antipode R e) * σ (b ⊗ₜ[R] HopfAlgebra.antipode R d) :=
    fun a b d e ↦ by simp [Ψ]
  have h1 : Ψ ((TensorProduct.assoc R K K (K ⊗[R] K))
        (TensorProduct.map Coalgebra.comul Coalgebra.comul (Coalgebra.comul z))) =
      Coalgebra.counit (R := R) z := by
    rw [← (ℛ R z).eq, map_sum, map_sum, map_sum]
    have ht : ∀ i ∈ (ℛ R z).index,
        Ψ ((TensorProduct.assoc R K K (K ⊗[R] K))
          (TensorProduct.map Coalgebra.comul Coalgebra.comul
            ((ℛ R z).left i ⊗ₜ[R] (ℛ R z).right i))) =
        Coalgebra.counit (R := R) ((ℛ R z).left i) *
          Coalgebra.counit (R := R) ((ℛ R z).right i) := fun i _ ↦ by
      rw [TensorProduct.map_tmul, ← (ℛ R ((ℛ R z).left i)).eq, ← (ℛ R ((ℛ R z).right i)).eq,
        TensorProduct.sum_tmul, map_sum, map_sum]
      have heq := σ.sum_inv_mul (ℛ R ((ℛ R z).left i)) (reprAntipode (ℛ R ((ℛ R z).right i)))
      simp only [reprAntipode, HopfAlgebra.counit_antipode] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.assoc_tmul, hΨ]
    rw [Finset.sum_congr rfl ht]
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R z), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [← h1, assoc_map_comul_comul, ← (ℛ R z).eq, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R z).right i)).eq, TensorProduct.tmul_sum,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    ← (ℛ R ((ℛ R ((ℛ R z).right i)).left j)).eq, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum, map_sum,
    antipodeLeftTwist_repr σ (ℛ R ((ℛ R ((ℛ R z).right i)).left j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, hΨ]

/-- Reusable 5-factor Sweedler collapse lemma: for any bilinear `B : K ⊗ K → K` and functional
`φ : K ⊗ (K ⊗ K) → R` satisfying `φ (Δ² z) = ε z`, we have
`∑_i ∑_j ∑_p ∑_q φ (x₁₂ ⊗ (x₂₁ ⊗ x₂₂₁)) • B (x₁₁ ⊗ x₂₂₂) = B (Δ x)`. -/
private lemma sum_five_middle_collapse (B : K ⊗[R] K →ₗ[R] K) (φ : K ⊗[R] (K ⊗[R] K) →ₗ[R] R)
    (hφ : φ ∘ₗ Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul = Coalgebra.counit (R := R) (A := K))
    (x : K) :
    ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
      ∑ p ∈ (ℛ R ((ℛ R x).left i)).index, ∑ q ∈ (ℛ R ((ℛ R ((ℛ R x).right i)).right j)).index,
        φ ((ℛ R ((ℛ R x).left i)).right p ⊗ₜ[R] ((ℛ R ((ℛ R x).right i)).left j ⊗ₜ[R]
          (ℛ R ((ℛ R ((ℛ R x).right i)).right j)).left q)) •
          B ((ℛ R ((ℛ R x).left i)).left p ⊗ₜ[R]
            (ℛ R ((ℛ R ((ℛ R x).right i)).right j)).right q) =
    B (Coalgebra.comul x) := by
  let G : K ⊗[R] ((K ⊗[R] (K ⊗[R] K)) ⊗[R] K) →ₗ[R] K :=
    (TensorProduct.rid R K).toLinearMap ∘ₗ TensorProduct.map B φ ∘ₗ
      (TensorProduct.assoc R K K (K ⊗[R] (K ⊗[R] K))).symm.toLinearMap ∘ₗ
      (TensorProduct.comm R (K ⊗[R] (K ⊗[R] K)) K).toLinearMap.lTensor K
  have hG_t : ∀ a e : K, ∀ t : K ⊗[R] (K ⊗[R] K), G (a ⊗ₜ[R] (t ⊗ₜ[R] e)) = φ t • B (a ⊗ₜ[R] e) :=
    fun a e t ↦ by simp [G]
  let F : K ⊗[R] (K ⊗[R] (K ⊗[R] (K ⊗[R] K))) →ₗ[R] K :=
    G ∘ₗ ((TensorProduct.assoc R K (K ⊗[R] K) K).symm.toLinearMap ∘ₗ
      (TensorProduct.assoc R K K K).symm.toLinearMap.lTensor K).lTensor K
  let M : (K ⊗[R] K) ⊗[R] (K ⊗[R] (K ⊗[R] K)) →ₗ[R] K :=
    F ∘ₗ (TensorProduct.assoc R K K (K ⊗[R] (K ⊗[R] K))).toLinearMap
  have hM : ∀ a b c d e : K, M ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] (d ⊗ₜ[R] e))) =
      φ (b ⊗ₜ[R] (c ⊗ₜ[R] d)) • B (a ⊗ₜ[R] e) := fun a b c d e ↦ by
    change G (a ⊗ₜ[R] ((b ⊗ₜ[R] (c ⊗ₜ[R] d)) ⊗ₜ[R] e)) = _; exact hG_t ..
  have hRHS : G (((Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).rTensor K).lTensor K
      (Coalgebra.comul.lTensor K (Coalgebra.comul x))) = B (Coalgebra.comul x) := by
    rw [← (ℛ R x).eq, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R x).right i)).eq, TensorProduct.tmul_sum,
      map_sum, map_sum]
    have hm : ∀ j ∈ (ℛ R ((ℛ R x).right i)).index,
        G (((Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).rTensor K).lTensor K
          ((ℛ R x).left i ⊗ₜ[R] ((ℛ R ((ℛ R x).right i)).left j ⊗ₜ[R]
            (ℛ R ((ℛ R x).right i)).right j))) =
        Coalgebra.counit (R := R) ((ℛ R ((ℛ R x).right i)).left j) •
          B ((ℛ R x).left i ⊗ₜ[R] (ℛ R ((ℛ R x).right i)).right j) := fun j _ ↦ by
      have hε := LinearMap.congr_fun hφ ((ℛ R ((ℛ R x).right i)).left j)
      simp only [LinearMap.comp_apply] at hε
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, hG_t, LinearMap.comp_apply, hε]
    rw [Finset.sum_congr rfl hm]
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R ((ℛ R x).right i)),
      TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.tmul_smul, map_smul]
  have hLHS : M (TensorProduct.map Coalgebra.comul
      (Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul) (Coalgebra.comul x)) =
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
        ∑ p ∈ (ℛ R ((ℛ R x).left i)).index, ∑ q ∈ (ℛ R ((ℛ R ((ℛ R x).right i)).right j)).index,
          φ ((ℛ R ((ℛ R x).left i)).right p ⊗ₜ[R] ((ℛ R ((ℛ R x).right i)).left j ⊗ₜ[R]
            (ℛ R ((ℛ R ((ℛ R x).right i)).right j)).left q)) •
            B ((ℛ R ((ℛ R x).left i)).left p ⊗ₜ[R]
              (ℛ R ((ℛ R ((ℛ R x).right i)).right j)).right q) := by
    rw [← (ℛ R x).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul]
    change M (Coalgebra.comul ((ℛ R x).left i) ⊗ₜ[R]
      Coalgebra.comul.lTensor K (Coalgebra.comul ((ℛ R x).right i))) = _
    rw [← (ℛ R ((ℛ R x).left i)).eq, ← (ℛ R ((ℛ R x).right i)).eq, map_sum,
      TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R ((ℛ R x).right i)).right j)).eq,
      TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ hM ..
  have hL4 : (TensorProduct.assoc R K K (K ⊗[R] (K ⊗[R] K))).toLinearMap ∘ₗ
      TensorProduct.map Coalgebra.comul (Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul) ∘ₗ
      Coalgebra.comul =
      ((Coalgebra.comul.lTensor K).lTensor K).lTensor K ∘ₗ
        (Coalgebra.comul.lTensor K).lTensor K ∘ₗ
        Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul := by
    have hmap : (TensorProduct.assoc R K K (K ⊗[R] (K ⊗[R] K))).toLinearMap ∘ₗ
        TensorProduct.map Coalgebra.comul (Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul) =
        ((Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).lTensor K).lTensor K ∘ₗ
          (TensorProduct.assoc R K K K).toLinearMap ∘ₗ Coalgebra.comul.rTensor K :=
      TensorProduct.ext' fun u v ↦ by
        rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, ← (ℛ R u).eq,
          TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
            LinearMap.comp_apply]
    rw [← LinearMap.comp_assoc, hmap, LinearMap.comp_assoc, LinearMap.comp_assoc,
      LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.comp_assoc]
    have hco := Coalgebra.coassoc (R := R) (A := K)
    rw [← hco]
  have hco1 : (TensorProduct.assoc R K K K).symm.toLinearMap ∘ₗ
      Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul =
      Coalgebra.comul.rTensor K ∘ₗ Coalgebra.comul := by
    rw [← Coalgebra.coassoc]; ext z; simp
  have hcomm : (TensorProduct.assoc R K (K ⊗[R] K) K).symm.toLinearMap ∘ₗ
      (Coalgebra.comul.rTensor K).lTensor K =
      (Coalgebra.comul.lTensor K).rTensor K ∘ₗ (TensorProduct.assoc R K K K).symm.toLinearMap :=
    TensorProduct.ext' fun a bc ↦ by
      induction bc using TensorProduct.inductionOn with
      | tmul b c => simp
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  have hR4 : ((TensorProduct.assoc R K (K ⊗[R] K) K).symm.toLinearMap ∘ₗ
      (TensorProduct.assoc R K K K).symm.toLinearMap.lTensor K) ∘ₗ
      (Coalgebra.comul.lTensor K).lTensor K ∘ₗ Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul =
      (Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).rTensor K ∘ₗ Coalgebra.comul := by
    calc ((TensorProduct.assoc R K (K ⊗[R] K) K).symm.toLinearMap ∘ₗ
            (TensorProduct.assoc R K K K).symm.toLinearMap.lTensor K) ∘ₗ
            (Coalgebra.comul.lTensor K).lTensor K ∘ₗ Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul
        = (TensorProduct.assoc R K (K ⊗[R] K) K).symm.toLinearMap ∘ₗ
            ((TensorProduct.assoc R K K K).symm.toLinearMap ∘ₗ
              Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).lTensor K ∘ₗ Coalgebra.comul := by
          simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc]
      _ = (TensorProduct.assoc R K (K ⊗[R] K) K).symm.toLinearMap ∘ₗ
            (Coalgebra.comul.rTensor K).lTensor K ∘ₗ
            Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul := by
          rw [hco1, LinearMap.lTensor_comp, LinearMap.comp_assoc]
      _ = (Coalgebra.comul.lTensor K).rTensor K ∘ₗ
            ((TensorProduct.assoc R K K K).symm.toLinearMap ∘ₗ
              Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul) := by
          rw [← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc]
      _ = (Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul).rTensor K ∘ₗ Coalgebra.comul := by
          rw [hco1, ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
  rw [← hLHS, ← hRHS]
  have heq1 := LinearMap.congr_fun hL4 x
  simp only [LinearMap.comp_apply] at heq1
  change F ((TensorProduct.assoc R K K (K ⊗[R] (K ⊗[R] K))).toLinearMap _) = _
  rw [heq1]
  have hR4' := congrArg (LinearMap.lTensor K) hR4
  have heq2 := LinearMap.congr_fun hR4' (Coalgebra.comul x)
  simp only [LinearMap.lTensor_comp, LinearMap.comp_apply] at heq2
  change G (((TensorProduct.assoc R K (K ⊗[R] K) K).symm.toLinearMap ∘ₗ
    (TensorProduct.assoc R K K K).symm.toLinearMap.lTensor K).lTensor K _) = _
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
  exact congrArg G heq2

/-- Reusable 4-factor Sweedler collapse for `B (Δ x)` when the two middle factors contract via
antipode to `ε`. -/
private lemma sum_four_middle_collapse (Ω : (K ⊗[R] K) ⊗[R] (K ⊗[R] K) →ₗ[R] K)
    (g : K ⊗[R] K →ₗ[R] R)
    (hmid : ∀ a z e : K,
      ∑ k ∈ (ℛ R z).index, Ω ((a ⊗ₜ[R] (ℛ R z).left k) ⊗ₜ[R] ((ℛ R z).right k ⊗ₜ[R] e)) =
        Coalgebra.counit (R := R) z • algebraMap R K (g (a ⊗ₜ[R] e)))
    (x : K) :
    Ω (TensorProduct.map Coalgebra.comul Coalgebra.comul (Coalgebra.comul x)) =
      algebraMap R K (g (Coalgebra.comul x)) := by
  let Ω' : K ⊗[R] (K ⊗[R] (K ⊗[R] K)) →ₗ[R] K :=
    Ω ∘ₗ (TensorProduct.assoc R K K (K ⊗[R] K)).symm.toLinearMap
  have hΩ_eq : Ω (TensorProduct.map Coalgebra.comul Coalgebra.comul (Coalgebra.comul x)) =
      Ω' ((TensorProduct.assoc R K K K).toLinearMap.lTensor K
        ((Coalgebra.comul.rTensor K).lTensor K
          (Coalgebra.comul.lTensor K (Coalgebra.comul x)))) := by
    change _ = Ω ((TensorProduct.assoc R K K (K ⊗[R] K)).symm _)
    rw [← assoc_map_comul_comul, LinearEquiv.symm_apply_apply]
  rw [hΩ_eq, ← (ℛ R x).eq, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R x).right i)).eq, TensorProduct.tmul_sum,
    map_sum, map_sum, map_sum]
  have hm : ∀ j ∈ (ℛ R ((ℛ R x).right i)).index,
      Ω' ((TensorProduct.assoc R K K K).toLinearMap.lTensor K
        ((Coalgebra.comul.rTensor K).lTensor K
          ((ℛ R x).left i ⊗ₜ[R] ((ℛ R ((ℛ R x).right i)).left j ⊗ₜ[R]
            (ℛ R ((ℛ R x).right i)).right j)))) =
      Coalgebra.counit (R := R) ((ℛ R ((ℛ R x).right i)).left j) •
        algebraMap R K (g ((ℛ R x).left i ⊗ₜ[R] (ℛ R ((ℛ R x).right i)).right j)) := fun j _ ↦ by
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      ← (ℛ R ((ℛ R ((ℛ R x).right i)).left j)).eq, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, map_sum, map_sum, ← hmid]
    refine Finset.sum_congr rfl fun k _ ↦ rfl
  rw [Finset.sum_congr rfl hm]
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R ((ℛ R x).right i)),
    TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul, map_mul, Algebra.smul_def]

/-- Left antipode identity `S^σ ⋆_σ id = η ∘ ε` in `CocycleDeform σ`. -/
theorem deformedAntipode_convMul_id (σ : TwoCocycle R K) :
    toConv (deformedAntipode σ) * toConv LinearMap.id = 1 := by
  have hSVid : baseAntipodeConv σ * deformRightTwistConv σ *
      toConv (LinearMap.id : CocycleDeform σ →ₗ[R] CocycleDeform σ) =
      deformRightTwistConv σ := by
    apply WithConv.ext; refine LinearMap.ext fun x ↦ ext ?_
    rw [mul_assoc, (reprToDeform (σ := σ) (ℛ R x.ofDeform)).convMul_apply]
    simp only [reprToDeform, ofDeform_sum, ofDeform_mul]
    have hV_id : ∀ y : K, ((deformRightTwistConv σ *
        toConv (LinearMap.id : CocycleDeform σ →ₗ[R] CocycleDeform σ))
        (toDeform (σ := σ) y)).ofDeform =
        ∑ j ∈ (ℛ R y).index, antipodeRightTwist σ ((ℛ R y).left j) • (ℛ R y).right j := fun y ↦ by
      rw [(reprToDeform (σ := σ) (ℛ R y)).convMul_apply]
      simp only [reprToDeform, ofDeform_sum, ofDeform_mul, LinearMap.id_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by
        change deformedMulMap σ (algebraMap R K (antipodeRightTwist σ ((ℛ R y).left j)) ⊗ₜ[R]
          (ℛ R y).right j) = _
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
          deformedMulMap_one_tmul]
    simp_rw [show ∀ a : K, (baseAntipodeConv σ (toDeform (σ := σ) a)).ofDeform =
      HopfAlgebra.antipode R a from fun _ ↦ rfl, hV_id, TensorProduct.tmul_sum, map_sum,
      TensorProduct.tmul_smul, map_smul]
    let Ω : (K ⊗[R] K) ⊗[R] (K ⊗[R] K) →ₗ[R] K :=
      (TensorProduct.rid R K).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mul' R K ∘ₗ (HopfAlgebra.antipode R).rTensor K)
          (σ.inv ∘ₗ (HopfAlgebra.antipode R).rTensor K) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.comm R K K).toLinearMap LinearMap.id
    have hΩ : ∀ a b d e : K, Ω ((a ⊗ₜ[R] b) ⊗ₜ[R] (d ⊗ₜ[R] e)) =
        σ.inv (HopfAlgebra.antipode R a ⊗ₜ[R] e) • (HopfAlgebra.antipode R b * d) :=
      fun a b d e ↦ by simp [Ω]
    let B : K ⊗[R] K →ₗ[R] K := Ω ∘ₗ TensorProduct.map Coalgebra.comul Coalgebra.comul
    let φ : K ⊗[R] (K ⊗[R] K) →ₗ[R] R :=
      LinearMap.mul' R R ∘ₗ
        TensorProduct.map (σ.toLinearMap ∘ₗ (HopfAlgebra.antipode R).rTensor K)
          (antipodeRightTwist σ) ∘ₗ
        (TensorProduct.assoc R K K K).symm.toLinearMap ∘ₗ
        (TensorProduct.comm R K K).toLinearMap.lTensor K
    have hφ : φ ∘ₗ Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul =
        Coalgebra.counit (R := R) (A := K) := by
      refine LinearMap.ext fun z ↦ ?_
      rw [← deformedMul_antipode_cancel_left σ z]
      change φ (Coalgebra.comul.lTensor K (Coalgebra.comul z)) = _
      rw [← (ℛ R z).eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R z).right i)).eq, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [φ]
    have hmul_S : ∀ a c : K,
        deformedMulMap σ (HopfAlgebra.antipode R a ⊗ₜ[R] c) =
          ∑ p ∈ (ℛ R a).index, ∑ q ∈ (ℛ R c).index,
            σ (HopfAlgebra.antipode R ((ℛ R a).right p) ⊗ₜ[R] (ℛ R c).left q) •
              B ((ℛ R a).left p ⊗ₜ[R] (ℛ R c).right q) := fun a c ↦ by
      rw [deformedMulMap_tmul_repr σ (reprAntipode (ℛ R a))
        (fun p ↦ reprAntipode (ℛ R ((ℛ R a).left p))) (ℛ R c) (fun q ↦ ℛ R ((ℛ R c).right q))]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change _ = _ • Ω (Coalgebra.comul ((ℛ R a).left p) ⊗ₜ[R] Coalgebra.comul ((ℛ R c).right q))
      rw [← (ℛ R ((ℛ R a).left p)).eq, ← (ℛ R ((ℛ R c).right q)).eq,
        TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q' _ ↦ by
        simp only [reprAntipode, hΩ]; rw [← Algebra.commutes (σ.inv _), ← Algebra.smul_def]
    simp_rw [hmul_S, Finset.smul_sum]
    have hrewrite :
        (∑ i ∈ (ℛ R x.ofDeform).index, ∑ j ∈ (ℛ R ((ℛ R x.ofDeform).right i)).index,
          ∑ p ∈ (ℛ R ((ℛ R x.ofDeform).left i)).index,
          ∑ q ∈ (ℛ R ((ℛ R ((ℛ R x.ofDeform).right i)).right j)).index,
            antipodeRightTwist σ ((ℛ R ((ℛ R x.ofDeform).right i)).left j) •
              σ (HopfAlgebra.antipode R ((ℛ R ((ℛ R x.ofDeform).left i)).right p) ⊗ₜ[R]
                (ℛ R ((ℛ R ((ℛ R x.ofDeform).right i)).right j)).left q) •
              B ((ℛ R ((ℛ R x.ofDeform).left i)).left p ⊗ₜ[R]
                (ℛ R ((ℛ R ((ℛ R x.ofDeform).right i)).right j)).right q)) =
        B (Coalgebra.comul x.ofDeform) := by
      rw [← sum_five_middle_collapse B φ hφ x.ofDeform]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          simp only [φ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
            TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
            LinearMap.rTensor_tmul, LinearMap.mul'_apply, TwoCocycle.toLinearMap_apply, smul_smul,
            mul_comm]
    rw [hrewrite]
    exact sum_four_middle_collapse Ω (σ.inv ∘ₗ (HopfAlgebra.antipode R).rTensor K)
      (fun a z e ↦ by
        simp_rw [hΩ]
        rw [← Finset.smul_sum, HopfAlgebra.sum_antipode_mul_eq_smul (ℛ R z), smul_comm,
          ← Algebra.algebraMap_eq_smul_one]; rfl) x.ofDeform
  rw [antipode_deformed_left_id σ, mul_assoc, mul_assoc,
    ← mul_assoc (baseAntipodeConv σ) (deformRightTwistConv σ), hSVid,
    deformLeftTwistConv_mul_right σ]

/-- Right antipode identity `id ⋆_σ S^σ = η ∘ ε` in `CocycleDeform σ`. -/
theorem id_convMul_deformedAntipode (σ : TwoCocycle R K) :
    toConv LinearMap.id * toConv (deformedAntipode σ) = 1 := by
  have hidUS : toConv (LinearMap.id : CocycleDeform σ →ₗ[R] CocycleDeform σ) *
      deformLeftTwistConv σ * baseAntipodeConv σ = deformLeftTwistConv σ := by
    apply WithConv.ext; refine LinearMap.ext fun x ↦ ext ?_
    rw [mul_assoc, (reprToDeform (σ := σ) (ℛ R x.ofDeform)).convMul_apply]
    simp only [reprToDeform, ofDeform_sum, ofDeform_mul, LinearMap.id_apply]
    have hU_S : ∀ y : K, ((deformLeftTwistConv σ * baseAntipodeConv σ)
        (toDeform (σ := σ) y)).ofDeform =
        ∑ j ∈ (ℛ R y).index, antipodeLeftTwist σ ((ℛ R y).left j) •
          HopfAlgebra.antipode R ((ℛ R y).right j) := fun y ↦ by
      rw [(reprToDeform (σ := σ) (ℛ R y)).convMul_apply]
      simp only [reprToDeform, ofDeform_sum, ofDeform_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by
        change deformedMulMap σ (algebraMap R K (antipodeLeftTwist σ ((ℛ R y).left j)) ⊗ₜ[R]
          HopfAlgebra.antipode R ((ℛ R y).right j)) = _
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
          deformedMulMap_one_tmul]
    simp_rw [hU_S, TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_smul, map_smul]
    let Ω : (K ⊗[R] K) ⊗[R] (K ⊗[R] K) →ₗ[R] K :=
      (TensorProduct.rid R K).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mul' R K ∘ₗ (HopfAlgebra.antipode R).lTensor K)
          (σ.toLinearMap ∘ₗ (HopfAlgebra.antipode R).lTensor K) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.comm R K K).toLinearMap LinearMap.id
    have hΩ : ∀ a b d e : K, Ω ((a ⊗ₜ[R] b) ⊗ₜ[R] (d ⊗ₜ[R] e)) =
        σ (a ⊗ₜ[R] HopfAlgebra.antipode R e) • (b * HopfAlgebra.antipode R d) :=
      fun a b d e ↦ by simp [Ω]
    let B : K ⊗[R] K →ₗ[R] K := Ω ∘ₗ TensorProduct.map Coalgebra.comul Coalgebra.comul
    let φ : K ⊗[R] (K ⊗[R] K) →ₗ[R] R :=
      LinearMap.mul' R R ∘ₗ
        TensorProduct.map (σ.inv ∘ₗ (HopfAlgebra.antipode R).lTensor K)
          (antipodeLeftTwist σ) ∘ₗ
        (TensorProduct.assoc R K K K).symm.toLinearMap ∘ₗ
        (TensorProduct.comm R K K).toLinearMap.lTensor K
    have hφ : φ ∘ₗ Coalgebra.comul.lTensor K ∘ₗ Coalgebra.comul =
        Coalgebra.counit (R := R) (A := K) := by
      refine LinearMap.ext fun z ↦ ?_
      rw [← deformedMul_antipode_cancel_right σ z]
      change φ (Coalgebra.comul.lTensor K (Coalgebra.comul z)) = _
      rw [← (ℛ R z).eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R z).right i)).eq, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [φ]
    have hmul_S : ∀ a c : K,
        deformedMulMap σ (a ⊗ₜ[R] HopfAlgebra.antipode R c) =
          ∑ p ∈ (ℛ R a).index, ∑ q ∈ (ℛ R c).index,
            σ.inv ((ℛ R a).right p ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R c).left q)) •
              B ((ℛ R a).left p ⊗ₜ[R] (ℛ R c).right q) := fun a c ↦ by
      have hconv' : toConv (deformedMulMap σ) =
          (toConv (Algebra.linearMap R K ∘ₗ σ.toLinearMap) * toConv (LinearMap.mul' R K)) *
            toConv (Algebra.linearMap R K ∘ₗ σ.inv) := rfl
      have hev := congrArg (fun f : WithConv (K ⊗[R] K →ₗ[R] K) ↦
        f (a ⊗ₜ[R] HopfAlgebra.antipode R c)) hconv'
      rw [((ℛ R a).tmul (reprAntipode (ℛ R c))).convMul_apply] at hev
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        reprAntipode, Finset.sum_product] at hev
      rw [hev]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [((ℛ R ((ℛ R a).left p)).tmul (reprAntipode (ℛ R ((ℛ R c).right q)))).convMul_apply]
      change _ = _ • Ω (Coalgebra.comul ((ℛ R a).left p) ⊗ₜ[R] Coalgebra.comul ((ℛ R c).right q))
      rw [← (ℛ R ((ℛ R a).left p)).eq, ← (ℛ R ((ℛ R c).right q)).eq,
        TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        reprAntipode, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, TwoCocycle.toLinearMap_apply,
        LinearMap.mul'_apply, hΩ]
      rw [← Algebra.commutes (σ.inv _), ← Algebra.smul_def, ← Algebra.smul_def, smul_comm]
    simp_rw [hmul_S, Finset.smul_sum]
    have hrewrite :
        (∑ i ∈ (ℛ R x.ofDeform).index, ∑ j ∈ (ℛ R ((ℛ R x.ofDeform).right i)).index,
          ∑ p ∈ (ℛ R ((ℛ R x.ofDeform).left i)).index,
          ∑ q ∈ (ℛ R ((ℛ R ((ℛ R x.ofDeform).right i)).right j)).index,
            antipodeLeftTwist σ ((ℛ R ((ℛ R x.ofDeform).right i)).left j) •
              σ.inv ((ℛ R ((ℛ R x.ofDeform).left i)).right p ⊗ₜ[R]
                HopfAlgebra.antipode R ((ℛ R ((ℛ R ((ℛ R x.ofDeform).right i)).right j)).left q)) •
              B ((ℛ R ((ℛ R x.ofDeform).left i)).left p ⊗ₜ[R]
                (ℛ R ((ℛ R ((ℛ R x.ofDeform).right i)).right j)).right q)) =
        B (Coalgebra.comul x.ofDeform) := by
      rw [← sum_five_middle_collapse B φ hφ x.ofDeform]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          simp only [φ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
            TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
            LinearMap.lTensor_tmul, LinearMap.mul'_apply, smul_smul, mul_comm]
    rw [hrewrite]
    exact sum_four_middle_collapse Ω (σ.toLinearMap ∘ₗ (HopfAlgebra.antipode R).lTensor K)
      (fun a z e ↦ by
        simp_rw [hΩ]
        rw [← Finset.smul_sum, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R z), smul_comm,
          ← Algebra.algebraMap_eq_smul_one]; rfl) x.ofDeform
  rw [antipode_deformed_left_id σ, ← mul_assoc, ← mul_assoc, hidUS,
    deformLeftTwistConv_mul_right σ]

/-- Doi–Takeuchi `HopfAlgebra R` structure on `CocycleDeform σ` when `HopfAlgebra R K`. -/
noncomputable instance instHopfAlgebra (σ : TwoCocycle R K) : HopfAlgebra R (CocycleDeform σ) :=
  HopfAlgebra.ofConvInverse (deformedAntipode σ)
    (deformedAntipode_convMul_id σ) (id_convMul_deformedAntipode σ)

@[simp, grind =] theorem antipode_eq (σ : TwoCocycle R K) (x : CocycleDeform σ) :
    HopfAlgebra.antipode R x = deformedAntipode σ x := rfl

end Hopf

end HopfAlgebra.CocycleDeform
