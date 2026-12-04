module

public import PaperLib.Algebra.MonoidalHomHopf.BalancedCovariantBimodule
public import PaperLib.Algebra.MonoidalHomHopf.BalancedTensor
public import PaperLib.Algebra.MonoidalHomHopf.CovariantBimodule
public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule
public import PaperLib.Algebra.MonoidalHomHopf.Hopf
public import PaperLib.Algebra.MonoidalHomHopf.WoronowiczBraiding

/-!
# Inverse Woronowicz Braiding under Bijective Antipode

Explicit inverse `σ_{M,N}⁻¹ : N ⊗_H M →ₗ[R] M ⊗_H N` of the Woronowicz braiding on balanced tensor
products of bicovariant `(H, γ)`-Hom-bimodules over a monoidal Hom-Hopf algebra `(H, γ, S)` when
the antipode `S` is bijective:

1. **Compositional inverse of the antipode**: `inverseAntipode`, Hom-linearity
   (`isHomMap_inverseAntipode`), anti-coalgebra compatibility (`comul_inverseAntipode`), and
   skew-convolution identities.
2. **Inverse Woronowicz braiding**: `woronowiczBraidingCoinvInv`,
   `woronowiczBraidingLeftCoinvariantsInv`, `woronowiczBraidingInv`, and the linear equivalence
   `woronowiczBraidingEquiv : BalancedTensor R H M N ≃ₗ[R] BalancedTensor R H N M`.

## Main declarations

- `MonoidalHom.inverseAntipode`, `MonoidalHom.antipode_inverseAntipode`,
  `MonoidalHom.inverseAntipode_antipode`, `MonoidalHom.isHomMap_inverseAntipode`,
  `MonoidalHom.comul_inverseAntipode`.
- `MonoidalHom.woronowiczBraidingCoinvInv`, `MonoidalHom.woronowiczBraidingLeftCoinvariantsInv`,
  `MonoidalHom.woronowiczBraidingInv`, `MonoidalHom.woronowiczBraidingEquiv`.
-/

public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Inverse Woronowicz braiding under bijective antipode -/

section WoronowiczBraidingInverse

variable (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

/-- The compositional inverse `S⁻¹ : H →ₗ[R] H` of a bijective antipode `S`. -/
noncomputable def inverseAntipode
    (hS : Function.Bijective (antipode (R := R) (H := H))) : H →ₗ[R] H :=
  (LinearEquiv.ofBijective (antipode (R := R) (H := H)) hS).symm.toLinearMap

section InverseAntipodeAPI

variable {R H} (hS : Function.Bijective (antipode (R := R) (H := H)))

@[simp] theorem antipode_inverseAntipode (h : H) :
    antipode (R := R) (inverseAntipode R H hS h) = h :=
  (LinearEquiv.ofBijective (antipode (R := R) (H := H)) hS).apply_symm_apply h

@[simp] theorem inverseAntipode_antipode (h : H) :
    inverseAntipode R H hS (antipode (R := R) h) = h :=
  (LinearEquiv.ofBijective (antipode (R := R) (H := H)) hS).symm_apply_apply h

theorem isHomMap_inverseAntipode : IsHomMap (inverseAntipode R H hS) :=
  (isHomMap_iff _).mpr fun h ↦ by
    apply (LinearEquiv.ofBijective (antipode (R := R) (H := H)) hS).injective
    change antipode (R := R) (inverseAntipode R H hS (twist (R := R) h)) =
      antipode (R := R) (twist (R := R) (inverseAntipode R H hS h))
    rw [antipode_inverseAntipode, antipode_twist_apply, antipode_inverseAntipode]

@[simp] theorem inverseAntipode_twist (h : H) :
    inverseAntipode R H hS (twist (R := R) h) = twist (R := R) (inverseAntipode R H hS h) :=
  (isHomMap_inverseAntipode hS).map_twist h

@[simp] theorem inverseAntipode_twistInv (h : H) :
    inverseAntipode R H hS (twistInv (R := R) h) = twistInv (R := R) (inverseAntipode R H hS h) :=
  (isHomMap_inverseAntipode hS).map_twistInv h

theorem comul_inverseAntipode (h : H) :
    comul (R := R) (inverseAntipode R H hS h) =
      (TensorProduct.map (inverseAntipode R H hS) (inverseAntipode R H hS))
        ((TensorProduct.comm R H H) (comul (R := R) h)) := by
  have h1 := comul_antipode (R := R) (inverseAntipode R H hS h)
  rw [antipode_inverseAntipode] at h1
  have h2 := congrArg
    ((TensorProduct.comm R H H).toLinearMap.comp
      (TensorProduct.map (inverseAntipode R H hS) (inverseAntipode R H hS))) h1
  have hL (z : H ⊗[R] H) :
      (TensorProduct.comm R H H)
          ((TensorProduct.map (inverseAntipode R H hS) (inverseAntipode R H hS))
            ((TensorProduct.map (antipode (R := R)) (antipode (R := R)))
              ((TensorProduct.comm R H H) z))) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hR (z : H ⊗[R] H) :
      (TensorProduct.comm R H H)
          ((TensorProduct.map (inverseAntipode R H hS) (inverseAntipode R H hS)) z) =
        (TensorProduct.map (inverseAntipode R H hS) (inverseAntipode R H hS))
          ((TensorProduct.comm R H H) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => simp only [map_add, hx, hy]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
  rw [hL, hR] at h2
  exact h2.symm

private lemma conv_inverseAntipode_id_rev (h : H) :
    (mul (R := R))
        ((TensorProduct.map (inverseAntipode R H hS) LinearMap.id)
          ((TensorProduct.comm R H H) (comul (R := R) h))) =
      counit (R := R) h • one (R := R) := by
  have hc : counit (R := R) (inverseAntipode R H hS h) = counit (R := R) h := by
    conv_rhs => rw [← antipode_inverseAntipode hS h]
    exact (counit_antipode (R := R) (inverseAntipode R H hS h)).symm
  have hconv := DFunLike.congr_fun
    (convMul_id_antipode (R := R) (H := H)) (inverseAntipode R H hS h)
  simp only [convMul_apply, convOne_apply, hc, comul_inverseAntipode] at hconv
  rw [← hconv]
  induction comul (R := R) h using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma conv_id_inverseAntipode_rev (h : H) :
    (mul (R := R))
        ((TensorProduct.map LinearMap.id (inverseAntipode R H hS))
          ((TensorProduct.comm R H H) (comul (R := R) h))) =
      counit (R := R) h • one (R := R) := by
  have hc : counit (R := R) (inverseAntipode R H hS h) = counit (R := R) h := by
    conv_rhs => rw [← antipode_inverseAntipode hS h]
    exact (counit_antipode (R := R) (inverseAntipode R H hS h)).symm
  have hconv := DFunLike.congr_fun
    (convMul_antipode_id (R := R) (H := H)) (inverseAntipode R H hS h)
  simp only [convMul_apply, convOne_apply, hc, comul_inverseAntipode] at hconv
  rw [← hconv]
  induction comul (R := R) h using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

end InverseAntipodeAPI

variable (M N : Type*) [AddCommGroup M] [Module R M] [BicovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [BicovariantBimodule R H N]
  (hS : Function.Bijective (antipode (R := R) (H := H)))

/-- Inverse Woronowicz braiding on left coinvariants `N^{co} ⊗ M^{co} → M^{co} ⊗ N^{co}`,
sending `v ⊗ u ↦ (twistInv u ◁ S⁻¹(v₁)) ⊗ twist v₀`. -/
noncomputable def woronowiczBraidingCoinvInv :
    leftCoinvariants R H N ⊗[R] leftCoinvariants R H M →ₗ[R]
      leftCoinvariants R H M ⊗[R] leftCoinvariants R H N :=
  (TensorProduct.map
      ((hract (R := R)).comp
        ((TensorProduct.map .id (inverseAntipode R H hS)).comp
          (TensorProduct.comm R H (leftCoinvariants R H M)).toLinearMap))
      (twist (R := R)).toLinearMap).comp
    ((TensorProduct.comm R (leftCoinvariants R H N)
        (H ⊗[R] leftCoinvariants R H M)).toLinearMap.comp
      ((TensorProduct.assoc R (leftCoinvariants R H N) H (leftCoinvariants R H M)).toLinearMap.comp
        (TensorProduct.map (coactRightCoinvariants R H N) (twistInv (R := R)).toLinearMap)))

/-- Induced inverse Woronowicz braiding on `leftCoinvariants R H (BalancedTensor R H N M)`. -/
noncomputable def woronowiczBraidingLeftCoinvariantsInv :
    leftCoinvariants R H (BalancedTensor R H N M) →ₗ[R]
      leftCoinvariants R H (BalancedTensor R H M N) :=
  (leftCoinvariantsBalancedTensorEquiv R H M N).symm.toLinearMap.comp
    ((woronowiczBraidingCoinvInv R H M N hS).comp
      (leftCoinvariantsBalancedTensorEquiv R H N M).toLinearMap)

@[simp] theorem woronowiczBraidingLeftCoinvariantsInv_apply
    (c : leftCoinvariants R H (BalancedTensor R H N M)) :
    woronowiczBraidingLeftCoinvariantsInv R H M N hS c =
      (leftCoinvariantsBalancedTensorEquiv R H M N).symm
        (woronowiczBraidingCoinvInv R H M N hS
          (leftCoinvariantsBalancedTensorEquiv R H N M c)) := by rfl

/-- Inverse Woronowicz braiding `σ_{M,N}⁻¹ : N ⊗_H M →ₗ[R] M ⊗_H N` when the antipode `S` is
bijective. -/
noncomputable def woronowiczBraidingInv :
    BalancedTensor R H N M →ₗ[R] BalancedTensor R H M N :=
  (equivLeftCoinvariants R H (BalancedTensor R H M N)).toLinearMap.comp
    ((TensorProduct.map .id (woronowiczBraidingLeftCoinvariantsInv R H M N hS)).comp
      (equivLeftCoinvariants R H (BalancedTensor R H N M)).symm.toLinearMap)

section InverseBraidingProofs

variable {R H M N hS}

private lemma woronowiczBraidingCoinvInv_tmul
    (v : leftCoinvariants R H N) (u : leftCoinvariants R H M) :
    woronowiczBraidingCoinvInv R H M N hS (v ⊗ₜ[R] u) =
      (TensorProduct.map
          ((hract (R := R)).comp
            ((TensorProduct.mk R (leftCoinvariants R H M) H (twistInv (R := R) u)).comp
              (inverseAntipode R H hS)))
          (twist (R := R)).toLinearMap)
        ((TensorProduct.comm R (leftCoinvariants R H N) H) (coactRightCoinvariants R H N v)) := by
  simp only [woronowiczBraidingCoinvInv, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.map_tmul]
  generalize coactRightCoinvariants R H N v = w
  induction w using TensorProduct.inductionOn with
  | tmul v₀ v₁ => simp
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

private lemma woronowiczBraidingCoinvInv_comp_woronowiczBraidingCoinv :
    (woronowiczBraidingCoinvInv R H M N hS).comp (woronowiczBraidingCoinv R H M N) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro u v
  simp only [LinearMap.comp_apply, LinearMap.id_apply, woronowiczBraidingCoinv_tmul]
  have hco :
      (TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
          ((TensorProduct.map (coactRightCoinvariants R H N)
              (twistInv (R := R) (M := H)).toLinearMap)
            (coactRightCoinvariants R H N v)) =
        (TensorProduct.map (twistInv (R := R) (M := leftCoinvariants R H N)).toLinearMap
            (comul (R := R) (C := H)))
          (coactRightCoinvariants R H N v) :=
    hom_coassoc_right_apply (R := R) (C := H) (M := leftCoinvariants R H N) v
  let G : leftCoinvariants R H N ⊗[R] (H ⊗[R] H) →ₗ[R]
      leftCoinvariants R H M ⊗[R] leftCoinvariants R H N :=
    TensorProduct.lift <| LinearMap.mk₂ R
      (fun (a : leftCoinvariants R H N) (bc : H ⊗[R] H) ↦
        (TensorProduct.map
            ((hract (R := R)).comp
              ((TensorProduct.mk R _ H (twistInv (R := R) u)).comp
                ((mul (R := R)).comp
                  ((TensorProduct.map .id (inverseAntipode R H hS)).comp
                    (TensorProduct.comm R H H).toLinearMap))))
            ((twist (R := R)).toLinearMap.comp (twist (R := R)).toLinearMap))
          (bc ⊗ₜ[R] a))
      (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add, map_add])
      (fun _ _ _ ↦ by simp only [TensorProduct.map_tmul, map_smul, TensorProduct.tmul_smul])
      (fun _ _ _ ↦ by simp only [TensorProduct.add_tmul, map_add])
      (fun _ _ _ ↦ by
        simp only [TensorProduct.map_tmul, map_smul, TensorProduct.smul_tmul'])
  have hLHS :
      woronowiczBraidingCoinvInv R H M N hS
          ((TensorProduct.map (twist (R := R)).toLinearMap
              ((hract (R := R)).comp
                ((TensorProduct.mk R (leftCoinvariants R H M) H (twistInv (R := R) u)).comp
                  LinearMap.id)))
            (coactRightCoinvariants R H N v)) =
        G ((TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
            ((TensorProduct.map (coactRightCoinvariants R H N)
                (twistInv (R := R) (M := H)).toLinearMap)
              (coactRightCoinvariants R H N v))) := by
    generalize coactRightCoinvariants R H N v = w
    induction w using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.comp_apply,
        LinearMap.id_apply, TensorProduct.mk_apply, hract_tmul, woronowiczBraidingCoinvInv_tmul]
      have htw : coactRightCoinvariants R H N (twist (R := R) v₀) =
          (TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap)
            (coactRightCoinvariants R H N v₀) :=
        coactRight_twist_apply (R := R) (C := H) v₀
      rw [htw]
      generalize coactRightCoinvariants R H N v₀ = w₀
      induction w₀ using TensorProduct.inductionOn with
      | tmul v₀₀ v₀₁ =>
        simp only [G, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul, LinearMap.comp_apply, TensorProduct.mk_apply, hract_tmul,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.id_apply]
        rw [← twistInv_hsmulRight, hsmulRight_hsmulRight, twist_twistInv,
          inverseAntipode_twist, twistInv_twist, hmul_def]
      | add _ _ hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]
  rw [hLHS, hco]
  have hRHS :
      G ((TensorProduct.map (twistInv (R := R) (M := leftCoinvariants R H N)).toLinearMap
            (comul (R := R) (C := H)))
          (coactRightCoinvariants R H N v)) =
        u ⊗ₜ[R] v := by
    have hcounit :
        (TensorProduct.rid R (leftCoinvariants R H N))
            ((TensorProduct.map LinearMap.id (counit (R := R) (C := H)))
              (coactRightCoinvariants R H N v)) =
          twistInv (R := R) v :=
      counit_coactRight_apply (R := R) (C := H) (M := leftCoinvariants R H N) v
    conv_rhs => rw [← twist_twistInv (R := R) v, ← hcounit]
    generalize coactRightCoinvariants R H N v = w
    induction w using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [G, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.comp_apply, conv_id_inverseAntipode_rev,
        TensorProduct.mk_apply, hract_tmul, map_smul, hsmulRight_smul, hsmulRight_one,
        twist_twistInv, TensorProduct.rid_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        LinearMap.id_apply]
    | add _ _ hx hy =>
      simp only [map_add, TensorProduct.tmul_add, hx, hy]
  exact hRHS

private lemma woronowiczBraidingCoinv_comp_woronowiczBraidingCoinvInv :
    (woronowiczBraidingCoinv R H M N).comp (woronowiczBraidingCoinvInv R H M N hS) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro v u
  simp only [LinearMap.comp_apply, LinearMap.id_apply, woronowiczBraidingCoinvInv_tmul]
  have hco :
      (TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
          ((TensorProduct.map (coactRightCoinvariants R H N)
              (twistInv (R := R) (M := H)).toLinearMap)
            (coactRightCoinvariants R H N v)) =
        (TensorProduct.map (twistInv (R := R) (M := leftCoinvariants R H N)).toLinearMap
            (comul (R := R) (C := H)))
          (coactRightCoinvariants R H N v) :=
    hom_coassoc_right_apply (R := R) (C := H) (M := leftCoinvariants R H N) v
  let G : leftCoinvariants R H N ⊗[R] (H ⊗[R] H) →ₗ[R]
      leftCoinvariants R H N ⊗[R] leftCoinvariants R H M :=
    TensorProduct.lift <| LinearMap.mk₂ R
      (fun (a : leftCoinvariants R H N) (bc : H ⊗[R] H) ↦
        (TensorProduct.map
            ((twist (R := R)).toLinearMap.comp (twist (R := R)).toLinearMap)
            ((hract (R := R)).comp
              ((TensorProduct.mk R _ H (twistInv (R := R) u)).comp
                ((mul (R := R)).comp
                  ((TensorProduct.map (inverseAntipode R H hS) .id).comp
                    (TensorProduct.comm R H H).toLinearMap)))))
          (a ⊗ₜ[R] bc))
      (fun _ _ _ ↦ by simp only [TensorProduct.add_tmul, map_add])
      (fun _ _ _ ↦ by simp only [TensorProduct.map_tmul, map_smul, TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add, map_add])
      (fun _ _ _ ↦ by simp only [TensorProduct.map_tmul, map_smul, TensorProduct.tmul_smul])
  have hLHS :
      woronowiczBraidingCoinv R H M N
          ((TensorProduct.map
              ((hract (R := R)).comp
                ((TensorProduct.mk R (leftCoinvariants R H M) H (twistInv (R := R) u)).comp
                  (inverseAntipode R H hS)))
              (twist (R := R)).toLinearMap)
            ((TensorProduct.comm R (leftCoinvariants R H N) H)
              (coactRightCoinvariants R H N v))) =
        G ((TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
            ((TensorProduct.map (coactRightCoinvariants R H N)
                (twistInv (R := R) (M := H)).toLinearMap)
              (coactRightCoinvariants R H N v))) := by
    generalize coactRightCoinvariants R H N v = w
    induction w using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
        TensorProduct.mk_apply, hract_tmul, LinearEquiv.coe_coe, woronowiczBraidingCoinv_tmul]
      have htw : coactRightCoinvariants R H N (twist (R := R) v₀) =
          (TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap)
            (coactRightCoinvariants R H N v₀) :=
        coactRight_twist_apply (R := R) (C := H) v₀
      rw [htw]
      generalize coactRightCoinvariants R H N v₀ = w₀
      induction w₀ using TensorProduct.inductionOn with
      | tmul v₀₀ v₀₁ =>
        simp only [G, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
          LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.mk_apply, hract_tmul,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.comm_tmul]
        rw [← twistInv_hsmulRight, hsmulRight_hsmulRight, twist_twistInv, twistInv_twist,
          inverseAntipode_twistInv, hmul_def]
      | add _ _ hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]
  rw [hLHS, hco]
  have hRHS :
      G ((TensorProduct.map (twistInv (R := R) (M := leftCoinvariants R H N)).toLinearMap
            (comul (R := R) (C := H)))
          (coactRightCoinvariants R H N v)) =
        v ⊗ₜ[R] u := by
    have hcounit :
        (TensorProduct.rid R (leftCoinvariants R H N))
            ((TensorProduct.map LinearMap.id (counit (R := R) (C := H)))
              (coactRightCoinvariants R H N v)) =
          twistInv (R := R) v :=
      counit_coactRight_apply (R := R) (C := H) (M := leftCoinvariants R H N) v
    conv_rhs => rw [← twist_twistInv (R := R) v, ← hcounit]
    generalize coactRightCoinvariants R H N v = w
    induction w using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [G, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.comp_apply, conv_inverseAntipode_id_rev,
        TensorProduct.mk_apply, hract_tmul, map_smul, hsmulRight_smul, hsmulRight_one,
        twist_twistInv, TensorProduct.rid_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        LinearMap.id_apply]
    | add _ _ hx hy =>
      simp only [map_add, TensorProduct.add_tmul, hx, hy]
  exact hRHS

end InverseBraidingProofs

/-- When the antipode `S` of `(H, γ, S)` is bijective, the Woronowicz braiding
`σ_{M,N} : M ⊗_H N ≃ₗ[R] N ⊗_H M` is an `(H, H)`-Hom-bilinear and Hom-colinear linear
equivalence. -/
noncomputable def woronowiczBraidingEquiv :
    BalancedTensor R H M N ≃ₗ[R] BalancedTensor R H N M :=
  LinearEquiv.ofLinearMap
    (woronowiczBraiding R H M N)
    (woronowiczBraidingInv R H M N hS)
    (LinearMap.ext fun z ↦ by
      change (woronowiczBraiding R H M N) (woronowiczBraidingInv R H M N hS z) = z
      have hcomp :
          (woronowiczBraidingLeftCoinvariants R H M N).comp
              (woronowiczBraidingLeftCoinvariantsInv R H M N hS) = LinearMap.id := by
        ext c
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          woronowiczBraidingLeftCoinvariants_apply, woronowiczBraidingLeftCoinvariantsInv_apply,
          LinearEquiv.apply_symm_apply]
        have hc := DFunLike.congr_fun
          (woronowiczBraidingCoinv_comp_woronowiczBraidingCoinvInv (R := R) (H := H) (M := M)
            (N := N) (hS := hS))
          ((leftCoinvariantsBalancedTensorEquiv R H N M) c)
        simpa [LinearMap.comp_apply] using
          congrArg (leftCoinvariantsBalancedTensorEquiv R H N M).symm hc
      have h1 :
          (TensorProduct.map (LinearMap.id (R := R) (M := H))
              (woronowiczBraidingLeftCoinvariants R H M N)).comp
            (TensorProduct.map (LinearMap.id (R := R) (M := H))
              (woronowiczBraidingLeftCoinvariantsInv R H M N hS)) = LinearMap.id := by
        rw [← TensorProduct.map_comp, LinearMap.id_comp, hcomp, TensorProduct.map_id]
      have h2 := congrArg (fun f : H ⊗[R] leftCoinvariants R H (BalancedTensor R H N M) →ₗ[R] _ ↦
        (equivLeftCoinvariants R H (BalancedTensor R H N M)).toLinearMap.comp
          (f.comp (equivLeftCoinvariants R H (BalancedTensor R H N M)).symm.toLinearMap)) h1
      have hz := DFunLike.congr_fun h2 z
      rw [woronowiczBraiding_def]
      simpa [woronowiczBraidingInv, LinearMap.comp_apply, LinearEquiv.coe_coe] using hz)
    (LinearMap.ext fun z ↦ by
      change (woronowiczBraidingInv R H M N hS) (woronowiczBraiding R H M N z) = z
      have hcomp :
          (woronowiczBraidingLeftCoinvariantsInv R H M N hS).comp
              (woronowiczBraidingLeftCoinvariants R H M N) = LinearMap.id := by
        ext c
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          woronowiczBraidingLeftCoinvariants_apply, woronowiczBraidingLeftCoinvariantsInv_apply,
          LinearEquiv.apply_symm_apply]
        have hc := DFunLike.congr_fun
          (woronowiczBraidingCoinvInv_comp_woronowiczBraidingCoinv (R := R) (H := H) (M := M)
            (N := N) (hS := hS))
          ((leftCoinvariantsBalancedTensorEquiv R H M N) c)
        simpa [LinearMap.comp_apply] using
          congrArg (leftCoinvariantsBalancedTensorEquiv R H M N).symm hc
      have h1 :
          (TensorProduct.map (LinearMap.id (R := R) (M := H))
              (woronowiczBraidingLeftCoinvariantsInv R H M N hS)).comp
            (TensorProduct.map (LinearMap.id (R := R) (M := H))
              (woronowiczBraidingLeftCoinvariants R H M N)) = LinearMap.id := by
        rw [← TensorProduct.map_comp, LinearMap.id_comp, hcomp, TensorProduct.map_id]
      have h2 := congrArg (fun f : H ⊗[R] leftCoinvariants R H (BalancedTensor R H M N) →ₗ[R] _ ↦
        (equivLeftCoinvariants R H (BalancedTensor R H M N)).toLinearMap.comp
          (f.comp (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm.toLinearMap)) h1
      have hz := DFunLike.congr_fun h2 z
      rw [woronowiczBraiding_def]
      simpa [woronowiczBraidingInv, LinearMap.comp_apply, LinearEquiv.coe_coe] using hz)

@[simp] theorem woronowiczBraidingEquiv_apply (z : BalancedTensor R H M N) :
    woronowiczBraidingEquiv R H M N hS z = woronowiczBraiding R H M N z := by
  rfl

@[simp] theorem woronowiczBraidingEquiv_symm_apply (z : BalancedTensor R H N M) :
    (woronowiczBraidingEquiv R H M N hS).symm z = woronowiczBraidingInv R H M N hS z := by
  rfl

end WoronowiczBraidingInverse

end MonoidalHom
