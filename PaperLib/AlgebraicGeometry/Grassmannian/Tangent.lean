module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import TauCeti.RingTheory.Grassmannian.Chart.Locus

import PaperLib.AlgebraicGeometry.Grassmannian.Duality
import Mathlib.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.Dual.Rank

/-!
# Infinitesimal Deformations, Zariski Tangent Spaces, and Chart Derivations of Grassmannians

First-order infinitesimal deformation theory of Grothendieck's Grassmannian functor
`A ↦ G(k, A ⊗[R] M; A)` along trivial square-zero extensions `TrivSqZeroExt A I` and dual numbers
`DualNumber A`:

1. **Square-zero lifts**: `trivSqZeroExtTensorEquiv` decomposes `TrivSqZeroExt A I ⊗[R] M`, and
   `squareZeroLiftSubmodule` defines the `(TrivSqZeroExt A I)`-submodule lifting `N` along `θ`.
2. **Fiber classification and Zariski tangent spaces**: `squareZeroLift` and `squareZeroFiberEquiv`
   classify the fiber along `TrivSqZeroExt.fstHom`; `dualNumberFiberEquiv`,
   `dualNumberFiberEquiv_naturality`, and `rankAtStalk_tangentHom` specialize to `DualNumber A`.
3. **Chart openness and derivations**: `mem_chart_trivSqZeroExt_iff` proves infinitesimal openness
   of standard charts, and `chartDerivationLinearEquiv` identifies `R`-derivations of
   `ChartAlgebra R x` into `I` `A`-linearly with `Hom_A(N_x, I ⊗[A] ((A ⊗[R] M) ⧸ N_x))`.
4. **Integral witnesses**: `intTangentBasePoint`, `intTangentDeform0`, and `intTangentDeform1`
   exhibit three distinct dual-number deformations over `ℤ`.

## Main declarations

- `PaperLib.Module.Grassmannian.trivSqZeroExtTensorEquiv`,
  `PaperLib.Module.Grassmannian.squareZeroLiftSubmodule`,
  `PaperLib.Module.Grassmannian.squareZeroLift`,
  `PaperLib.Module.Grassmannian.squareZeroFiberEquiv`
- `PaperLib.Module.Grassmannian.dualNumberFiberEquiv`,
  `PaperLib.Module.Grassmannian.dualNumberFiberEquiv_naturality`,
  `PaperLib.Module.Grassmannian.rankAtStalk_tangentHom`
- `PaperLib.Module.Grassmannian.mem_chart_trivSqZeroExt_iff`,
  `PaperLib.Module.Grassmannian.chartDerivationLinearEquiv`
- `PaperLib.Module.Grassmannian.intTangentBasePoint`,
  `PaperLib.Module.Grassmannian.intTangentDeform0`,
  `PaperLib.Module.Grassmannian.intTangentDeform1`,
  `PaperLib.Module.Grassmannian.exists_three_distinct_dualNumber_deformations_int`
-/

public section

universe u v w

open TensorProduct hiding ext map map_comp
open Module Module.Grassmannian

namespace PaperLib.Module.Grassmannian

/-! ### 1. Tensor decomposition and square-zero lift submodules -/

section TensorDecomp

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A I : Type w} [CommRing A] [Algebra R A] [AddCommGroup I] [Module R I]
  [Module A I] [IsScalarTower R A I]

private def tszeProdEquiv : TrivSqZeroExt A I ≃ₗ[A] A × I where
  toFun z := (z.fst, z.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  left_inv := TrivSqZeroExt.inl_fst_add_inr_snd_eq
  right_inv _ := Prod.ext (by simp) (by simp)

private lemma tszeProdEquiv_apply (z : TrivSqZeroExt A I) :
    tszeProdEquiv z = (z.fst, z.snd) := rfl

variable (R M A I) in
/-- Canonical `A`-linear decomposition
`(A ⊕ I) ⊗[R] M ≃ₗ[A] (A ⊗[R] M) × (I ⊗[A] (A ⊗[R] M))` of the base change of `M` to
`TrivSqZeroExt A I`. -/
noncomputable def trivSqZeroExtTensorEquiv :
    TrivSqZeroExt A I ⊗[R] M ≃ₗ[A] (A ⊗[R] M) × (I ⊗[A] (A ⊗[R] M)) :=
  (AlgebraTensorModule.congr tszeProdEquiv (.refl R M)).trans <|
    (TensorProduct.prodLeft R A A I M).trans <|
      LinearEquiv.prodCongr (.refl A (A ⊗[R] M))
        (AlgebraTensorModule.cancelBaseChange R A A I M).symm

/-- `trivSqZeroExtTensorEquiv` maps `TrivSqZeroExt.inl a ⊗ₜ m` to `(a ⊗ₜ m, 0)`. -/
@[simp] theorem trivSqZeroExtTensorEquiv_inl_tmul (a : A) (m : M) :
    trivSqZeroExtTensorEquiv R M A I (TrivSqZeroExt.inl a ⊗ₜ[R] m) = (a ⊗ₜ[R] m, 0) := by
  simp [trivSqZeroExtTensorEquiv, tszeProdEquiv_apply]

/-- `trivSqZeroExtTensorEquiv` maps `TrivSqZeroExt.inr ξ ⊗ₜ m` to `(0, ξ ⊗ₜ (1 ⊗ₜ m))`. -/
@[simp] theorem trivSqZeroExtTensorEquiv_inr_tmul (ξ : I) (m : M) :
    trivSqZeroExtTensorEquiv R M A I (TrivSqZeroExt.inr ξ ⊗ₜ[R] m) =
      (0, ξ ⊗ₜ[A] ((1 : A) ⊗ₜ[R] m)) := by
  simp [trivSqZeroExtTensorEquiv, tszeProdEquiv_apply]

/-- `(trivSqZeroExtTensorEquiv R M A I).symm` maps `(a ⊗ₜ m, 0)` to `TrivSqZeroExt.inl a ⊗ₜ m`. -/
@[simp] theorem trivSqZeroExtTensorEquiv_symm_inl_tmul (a : A) (m : M) :
    (trivSqZeroExtTensorEquiv R M A I).symm (a ⊗ₜ[R] m, 0) = .inl a ⊗ₜ[R] m :=
  (trivSqZeroExtTensorEquiv R M A I).injective (by simp)

/-- `(trivSqZeroExtTensorEquiv R M A I).symm` maps `(0, ξ ⊗ₜ (1 ⊗ₜ m))` to
`TrivSqZeroExt.inr ξ ⊗ₜ m`. -/
@[simp] theorem trivSqZeroExtTensorEquiv_symm_inr_tmul (ξ : I) (m : M) :
    (trivSqZeroExtTensorEquiv R M A I).symm (0, ξ ⊗ₜ[A] ((1 : A) ⊗ₜ[R] m)) = .inr ξ ⊗ₜ[R] m :=
  (trivSqZeroExtTensorEquiv R M A I).injective (by simp)

end TensorDecomp

section SquareZeroLift

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A I : Type w} [CommRing A] [Algebra R A] [AddCommGroup I] [Module R I]
  [Module A I] [IsScalarTower R A I]
  [Module Aᵐᵒᵖ I] [IsCentralScalar A I] [IsScalarTower R Aᵐᵒᵖ I] {k : ℕ}

/-- First component of `trivSqZeroExtTensorEquiv` agrees with base change along `fstHom`. -/
theorem fst_trivSqZeroExtTensorEquiv (z : TrivSqZeroExt A I ⊗[R] M) :
    (trivSqZeroExtTensorEquiv R M A I z).1 =
      (TrivSqZeroExt.fstHom R A I).toLinearMap.rTensor M z := by
  induction z using TensorProduct.inductionOn with
  | tmul x m => rw [← x.inl_fst_add_inr_snd_eq]; simp [TensorProduct.add_tmul]
  | add x y hx hy => rw [map_add, Prod.fst_add, map_add, hx, hy]

private lemma symm_inl_trivSqZeroExtTensorEquiv (p : A ⊗[R] M) :
    (trivSqZeroExtTensorEquiv R M A I).symm (p, 0) =
      (TrivSqZeroExt.inlAlgHom R A I).toLinearMap.rTensor M p :=
  LinearMap.congr_fun (TensorProduct.ext' fun a m ↦ trivSqZeroExtTensorEquiv_symm_inl_tmul a m :
    (trivSqZeroExtTensorEquiv R M A I).symm.toLinearMap.restrictScalars R ∘ₗ LinearMap.inl R _ _ =
      (TrivSqZeroExt.inlAlgHom R A I).toLinearMap.rTensor M) p

private lemma trivSqZeroExtTensorEquiv_inl_smul (a : A) (z : TrivSqZeroExt A I ⊗[R] M) :
    trivSqZeroExtTensorEquiv R M A I ((TrivSqZeroExt.inl a : TrivSqZeroExt A I) • z) =
      a • trivSqZeroExtTensorEquiv R M A I z := by
  rw [← TrivSqZeroExt.algebraMap_eq_inl, algebraMap_smul, map_smul]

private lemma trivSqZeroExtTensorEquiv_inr_smul (ξ : I) (z : TrivSqZeroExt A I ⊗[R] M) :
    trivSqZeroExtTensorEquiv R M A I ((TrivSqZeroExt.inr ξ : TrivSqZeroExt A I) • z) =
      (0, ξ ⊗ₜ[A] (trivSqZeroExtTensorEquiv R M A I z).1) := by
  induction z using TensorProduct.inductionOn with
  | tmul x m =>
    rw [← x.inl_fst_add_inr_snd_eq]; simp only [TensorProduct.add_tmul, smul_add,
      TensorProduct.smul_tmul', smul_eq_mul, TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr,
      zero_tmul, add_zero, map_add, trivSqZeroExtTensorEquiv_inl_tmul,
      trivSqZeroExtTensorEquiv_inr_tmul, Prod.fst_add, op_smul_eq_smul]
    rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp [smul_add, hx, hy, tmul_add]

private lemma symm_inr_tmul_trivSqZeroExtTensorEquiv (ξ : I) (p : A ⊗[R] M) :
    (trivSqZeroExtTensorEquiv R M A I).symm (0, ξ ⊗ₜ[A] p) =
      (TrivSqZeroExt.inr ξ : TrivSqZeroExt A I) • (trivSqZeroExtTensorEquiv R M A I).symm (p, 0) :=
  (trivSqZeroExtTensorEquiv R M A I).injective <| by simp [trivSqZeroExtTensorEquiv_inr_smul]

private lemma trivSqZeroExtTensorEquiv_smul (x : TrivSqZeroExt A I) (z : TrivSqZeroExt A I ⊗[R] M) :
    trivSqZeroExtTensorEquiv R M A I (x • z) = (x.fst • (trivSqZeroExtTensorEquiv R M A I z).1,
      x.fst • (trivSqZeroExtTensorEquiv R M A I z).2 +
        x.snd ⊗ₜ[A] (trivSqZeroExtTensorEquiv R M A I z).1) := by
  conv_lhs => rw [← x.inl_fst_add_inr_snd_eq, add_smul]
  rw [map_add, trivSqZeroExtTensorEquiv_inl_smul, trivSqZeroExtTensorEquiv_inr_smul]; ext <;> simp

private noncomputable def tszeQuotEquiv (Q : Type*) [AddCommGroup Q] [Module A Q] :
    TrivSqZeroExt A I ⊗[A] Q ≃ₗ[A] Q × (I ⊗[A] Q) :=
  (trivSqZeroExtTensorEquiv A Q A I).trans <| LinearEquiv.prodCongr (TensorProduct.lid A Q)
    (AlgebraTensorModule.congr (LinearEquiv.refl A I) (TensorProduct.lid A Q))

private lemma tszeQuotEquiv_smul (Q : Type*) [AddCommGroup Q] [Module A Q]
    (x : TrivSqZeroExt A I) (w : TrivSqZeroExt A I ⊗[A] Q) :
    tszeQuotEquiv (I := I) Q (x • w) =
      (x.fst • (tszeQuotEquiv (I := I) Q w).1,
        x.fst • (tszeQuotEquiv (I := I) Q w).2 + x.snd ⊗ₜ[A] (tszeQuotEquiv (I := I) Q w).1) := by
  dsimp only [tszeQuotEquiv, LinearEquiv.trans_apply]
  rw [trivSqZeroExtTensorEquiv_smul]; ext <;> simp

/-- Square-zero infinitesimal lift submodule `≤ TrivSqZeroExt A I ⊗[R] M` associated to
`N ∈ G(k, A ⊗[R] M; A)` and `θ : N →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N)`, consisting of elements `z`
whose components `(z₀, z₁)` satisfy `z₀ ∈ N` and `(id_I ⊗ π_N)(z₁) = θ(z₀)`. -/
def squareZeroLiftSubmodule (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    Submodule (TrivSqZeroExt A I) (TrivSqZeroExt A I ⊗[R] M) where
  carrier := {z | ∃ h : (trivSqZeroExtTensorEquiv R M A I z).1 ∈ N.toSubmodule,
    N.toSubmodule.mkQ.lTensor I (trivSqZeroExtTensorEquiv R M A I z).2 =
      θ ⟨(trivSqZeroExtTensorEquiv R M A I z).1, h⟩}
  add_mem' {x y} := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦
    ⟨by rw [map_add]; exact N.toSubmodule.add_mem hx1 hy1, by
      rw [show (trivSqZeroExtTensorEquiv R M A I (x + y)).2 =
          (trivSqZeroExtTensorEquiv R M A I x).2 + (trivSqZeroExtTensorEquiv R M A I y).2 by
          rw [map_add]; rfl, map_add, hx2, hy2, ← map_add]
      exact congrArg θ (Subtype.ext (by simp))⟩
  zero_mem' := ⟨by simp, by
    rw [show (⟨(trivSqZeroExtTensorEquiv R M A I 0).1, by simp⟩ : N.toSubmodule) = 0 from
      Subtype.ext (by simp), map_zero]; simp⟩
  smul_mem' c z := fun ⟨hz1, hz2⟩ ↦ by
    have hfst : (trivSqZeroExtTensorEquiv R M A I (c • z)).1 =
        c.fst • (trivSqZeroExtTensorEquiv R M A I z).1 := by rw [trivSqZeroExtTensorEquiv_smul]
    refine ⟨hfst ▸ N.toSubmodule.smul_mem c.fst hz1, ?_⟩
    rw [show (trivSqZeroExtTensorEquiv R M A I (c • z)).2 =
        c.fst • (trivSqZeroExtTensorEquiv R M A I z).2 +
          c.snd ⊗ₜ[A] (trivSqZeroExtTensorEquiv R M A I z).1 by rw [trivSqZeroExtTensorEquiv_smul],
      map_add, map_smul, LinearMap.lTensor_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hz1, tmul_zero, add_zero, hz2, ← map_smul]
    exact congrArg θ (Subtype.ext hfst.symm)

/-- Carrier set characterization of `squareZeroLiftSubmodule`. -/
theorem squareZeroLiftSubmodule_def (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    (squareZeroLiftSubmodule N θ : Set (TrivSqZeroExt A I ⊗[R] M)) =
      {z | ∃ h : (trivSqZeroExtTensorEquiv R M A I z).1 ∈ N.toSubmodule,
        N.toSubmodule.mkQ.lTensor I (trivSqZeroExtTensorEquiv R M A I z).2 =
          θ ⟨(trivSqZeroExtTensorEquiv R M A I z).1, h⟩} := by ext z; rfl

/-- Membership criterion for `squareZeroLiftSubmodule`: `z` belongs to the lifted submodule iff its
first component lies in `N` and its second component projects to `θ` of the first component. -/
@[grind =] theorem mem_squareZeroLiftSubmodule_iff (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule))
    {z : TrivSqZeroExt A I ⊗[R] M} :
    z ∈ squareZeroLiftSubmodule N θ ↔
      ∃ h : (trivSqZeroExtTensorEquiv R M A I z).1 ∈ N.toSubmodule,
        N.toSubmodule.mkQ.lTensor I (trivSqZeroExtTensorEquiv R M A I z).2 =
          θ ⟨(trivSqZeroExtTensorEquiv R M A I z).1, h⟩ := Iff.rfl

/-! ### 2. Classification of square-zero deformations and Zariski tangent spaces -/

private noncomputable def squareZeroLiftSurjection (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    TrivSqZeroExt A I ⊗[R] M →ₗ[TrivSqZeroExt A I]
      TrivSqZeroExt A I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule) where
  toFun z := (tszeQuotEquiv (I := I) _).symm
    (N.toSubmodule.mkQ (trivSqZeroExtTensorEquiv R M A I z).1,
      N.toSubmodule.mkQ.lTensor I (trivSqZeroExtTensorEquiv R M A I z).2 -
        θ (subtypeRetraction N (trivSqZeroExtTensorEquiv R M A I z).1))
  map_add' _ _ := (tszeQuotEquiv (I := I) _).injective <| by
    simp only [map_add, LinearEquiv.apply_symm_apply]; ext <;> simp [sub_add_sub_comm]
  map_smul' _ _ := (tszeQuotEquiv (I := I) _).injective <| by
    rw [RingHom.id_apply, tszeQuotEquiv_smul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, trivSqZeroExtTensorEquiv_smul]
    ext <;> simp [map_add, map_smul, smul_sub, add_sub_right_comm]

private lemma ker_squareZeroLiftSurjection (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    LinearMap.ker (squareZeroLiftSurjection N θ) = squareZeroLiftSubmodule N θ := by
  ext z; rw [LinearMap.mem_ker, ← (tszeQuotEquiv (I := I) _).map_eq_zero_iff,
    mem_squareZeroLiftSubmodule_iff]
  simp only [squareZeroLiftSurjection, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, Prod.mk_eq_zero, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (congrArg θ (subtypeRetraction_subtype_apply N ⟨_, h1⟩))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (congrArg θ (subtypeRetraction_subtype_apply N ⟨_, h1⟩)).symm⟩⟩

private lemma squareZeroLiftSurjection_surjective (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    Function.Surjective (squareZeroLiftSurjection N θ) := fun w ↦ by
  obtain ⟨p, hp⟩ := N.toSubmodule.mkQ_surjective (tszeQuotEquiv (I := I) _ w).1
  obtain ⟨v, hv⟩ := LinearMap.lTensor_surjective I N.toSubmodule.mkQ_surjective
    ((tszeQuotEquiv (I := I) _ w).2 + θ (subtypeRetraction N p))
  refine ⟨(trivSqZeroExtTensorEquiv R M A I).symm (p, v), (tszeQuotEquiv (I := I) _).injective ?_⟩
  simp only [squareZeroLiftSurjection, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, hp, hv, add_sub_cancel_right, Prod.mk.eta]

/-- The square-zero infinitesimal lift of `N ∈ G(k, A ⊗[R] M; A)` associated to an `A`-linear
homomorphism `θ : N →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N)`. -/
noncomputable def squareZeroLift (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) :=
  let eqv := (Submodule.quotEquivOfEq _ _ (ker_squareZeroLiftSurjection N θ).symm).trans
    ((squareZeroLiftSurjection N θ).quotKerEquivOfSurjective
      (squareZeroLiftSurjection_surjective N θ))
  { toSubmodule := squareZeroLiftSubmodule N θ
    finite_quotient := Module.Finite.equiv eqv.symm
    projective_quotient := Module.Projective.of_equiv eqv.symm
    rankAtStalk_eq p := by
      rw [congrFun (Module.rankAtStalk_eq_of_equiv eqv) p, Module.rankAtStalk_baseChange,
        N.rankAtStalk_eq] }

/-- The underlying submodule of `squareZeroLift N θ` is `squareZeroLiftSubmodule N θ`. -/
@[simp, grind =] theorem toSubmodule_squareZeroLift (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    (squareZeroLift N θ).toSubmodule = squareZeroLiftSubmodule N θ := by rfl

private lemma mem_N_of_mem_fiber {N : G(k, A ⊗[R] M; A)}
    {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I)}
    (hN' : map (TrivSqZeroExt.fstHom R A I) N' = N) (p : A ⊗[R] M) :
    p ∈ N.toSubmodule ↔
      ∃ w, (trivSqZeroExtTensorEquiv R M A I).symm (p, w) ∈ N'.toSubmodule := by
  have hsub : N.toSubmodule = (N'.toSubmodule.restrictScalars A).map
      (.fst A _ _ ∘ₗ (trivSqZeroExtTensorEquiv R M A I).toLinearMap) := by
    let : Algebra (TrivSqZeroExt A I) A := (TrivSqZeroExt.fstHom R A I).toRingHom.toAlgebra
    have : IsScalarTower R (TrivSqZeroExt A I) A :=
      IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R (TrivSqZeroExt A I) A)
    rw [← hN', map_toSubmodule, ker_baseChangeMkQ,
      show IsScalarTower.toAlgHom R (TrivSqZeroExt A I) A = TrivSqZeroExt.fstHom R A I from
        AlgHom.ext fun _ ↦ rfl]
    exact le_antisymm (Submodule.span_le.mpr fun _ ⟨z, hz, hq⟩ ↦
        ⟨z, hz, (fst_trivSqZeroExtTensorEquiv z).trans hq⟩)
      fun _ ⟨z, hz, hq⟩ ↦ Submodule.subset_span ⟨z, hz, (fst_trivSqZeroExtTensorEquiv z).symm ▸ hq⟩
  rw [hsub, Submodule.mem_map]
  exact ⟨fun ⟨z, hz, h1⟩ ↦ ⟨(trivSqZeroExtTensorEquiv R M A I z).2, by simpa [← h1] using hz⟩,
    fun ⟨w, hw⟩ ↦ ⟨(trivSqZeroExtTensorEquiv R M A I).symm (p, w), hw, by simp⟩⟩

private lemma inr_tmul_mem_of_mem_ker_lTensor_mkQ {N : G(k, A ⊗[R] M; A)}
    {S : Submodule (TrivSqZeroExt A I) (TrivSqZeroExt A I ⊗[R] M)}
    (hS : ∀ n : N.toSubmodule, ∃ w₀ : I ⊗[A] (A ⊗[R] M),
      (trivSqZeroExtTensorEquiv R M A I).symm (n.1, w₀) ∈ S)
    {w : I ⊗[A] (A ⊗[R] M)} (hw : N.toSubmodule.mkQ.lTensor I w = 0) :
    (trivSqZeroExtTensorEquiv R M A I).symm (0, w) ∈ S := by
  rw [← LinearMap.mem_ker, lTensor_mkQ, LinearMap.mem_range] at hw
  obtain ⟨u, rfl⟩ := hw
  induction u using TensorProduct.inductionOn with
  | tmul ξ n =>
    obtain ⟨w₀, hw₀⟩ := hS n
    have hsmul : (TrivSqZeroExt.inr ξ : TrivSqZeroExt A I) •
        (trivSqZeroExtTensorEquiv R M A I).symm (n.1, w₀) =
        (trivSqZeroExtTensorEquiv R M A I).symm (0, ξ ⊗ₜ[A] n.1) :=
      (trivSqZeroExtTensorEquiv R M A I).injective <| by simp [trivSqZeroExtTensorEquiv_inr_smul]
    exact hsmul ▸ S.smul_mem _ hw₀
  | add x y hx hy =>
    rw [show ((0 : A ⊗[R] M), N.toSubmodule.subtype.lTensor I (x + y)) =
      (0, N.toSubmodule.subtype.lTensor I x) + (0, N.toSubmodule.subtype.lTensor I y) from
      Prod.ext (add_zero 0).symm (map_add _ x y), map_add]
    exact S.add_mem hx hy

/-- Pushing `squareZeroLift N θ` forward along `TrivSqZeroExt.fstHom R A I` recovers `N`. -/
@[simp] theorem map_fstHom_squareZeroLift (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    map (TrivSqZeroExt.fstHom R A I) (squareZeroLift N θ) = N := by
  ext p; rw [mem_N_of_mem_fiber rfl]
  exact ⟨fun ⟨w, hw⟩ ↦ by simpa using ((mem_squareZeroLiftSubmodule_iff N θ).mp hw).1, fun hp ↦
    let ⟨w, hw⟩ := LinearMap.lTensor_surjective I N.toSubmodule.mkQ_surjective (θ ⟨p, hp⟩)
    ⟨w, (mem_squareZeroLiftSubmodule_iff N θ).mpr ⟨by simpa using hp, by simpa [hp] using hw⟩⟩⟩

/-- At `θ = 0`, `squareZeroLift N 0` coincides with the zero-section base change
`map (TrivSqZeroExt.inlAlgHom R A I) N`. -/
@[simp] theorem squareZeroLift_zero (N : G(k, A ⊗[R] M; A)) :
    squareZeroLift N (0 : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) =
      map (TrivSqZeroExt.inlAlgHom R A I) N := by
  have hf : IsScalarTower.toAlgHom R A (TrivSqZeroExt A I) = TrivSqZeroExt.inlAlgHom R A I :=
    AlgHom.ext fun _ ↦ rfl
  ext1; rw [toSubmodule_squareZeroLift, ← hf, map_toAlgHom_toSubmodule, ker_baseChangeMkQ, hf]
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases (mem_squareZeroLiftSubmodule_iff N 0).mp hz with ⟨hz1, hz2⟩
    rw [show z = (trivSqZeroExtTensorEquiv R M A I).symm ((trivSqZeroExtTensorEquiv R M A I z).1, 0)
        + (trivSqZeroExtTensorEquiv R M A I).symm (0, (trivSqZeroExtTensorEquiv R M A I z).2) from
      (trivSqZeroExtTensorEquiv R M A I).injective <| by ext <;> simp]
    refine Submodule.add_mem _ ?_ (inr_tmul_mem_of_mem_ker_lTensor_mkQ (fun n ↦ ⟨0, ?_⟩) hz2)
    · rw [symm_inl_trivSqZeroExtTensorEquiv]; exact Submodule.subset_span ⟨_, hz1, rfl⟩
    · rw [symm_inl_trivSqZeroExtTensorEquiv]; exact Submodule.subset_span ⟨n.1, n.2, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, ← symm_inl_trivSqZeroExtTensorEquiv, mem_squareZeroLiftSubmodule_iff]
    exact ⟨by simpa using hp, by simp⟩

private lemma zero_snd_mem_iff_lTensor_mkQ_eq_zero {N : G(k, A ⊗[R] M; A)}
    {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I)}
    (hN' : map (TrivSqZeroExt.fstHom R A I) N' = N) (w : I ⊗[A] (A ⊗[R] M)) :
    (trivSqZeroExtTensorEquiv R M A I).symm (0, w) ∈ N'.toSubmodule ↔
      N.toSubmodule.mkQ.lTensor I w = 0 := by
  refine ⟨fun hw ↦ ?_,
    inr_tmul_mem_of_mem_ker_lTensor_mkQ fun n ↦ (mem_N_of_mem_fiber hN' n.1).mp n.2⟩
  obtain ⟨s, hs⟩ := exists_rightInverse_mkQ N'
  let f : A ⊗[R] M →ₗ[A] A ⊗[R] M := .fst A _ _ ∘ₗ
    (trivSqZeroExtTensorEquiv R M A I).toLinearMap ∘ₗ s.restrictScalars A ∘ₗ
      N'.toSubmodule.mkQ.restrictScalars A ∘ₗ (trivSqZeroExtTensorEquiv R M A I).symm.toLinearMap ∘ₗ
        .inl A _ _
  have hfp (p : A ⊗[R] M) : p - f p ∈ N.toSubmodule := by
    rw [mem_N_of_mem_fiber hN']
    set z₀ := (trivSqZeroExtTensorEquiv R M A I).symm (p, 0)
    refine ⟨(trivSqZeroExtTensorEquiv R M A I (z₀ - s (N'.toSubmodule.mkQ z₀))).2, ?_⟩
    rw [← show (trivSqZeroExtTensorEquiv R M A I (z₀ - s (N'.toSubmodule.mkQ z₀))).1 = p - f p by
      simp [z₀, f], Prod.mk.eta, LinearEquiv.symm_apply_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mp <| by
      rw [← N'.toSubmodule.mkQ_apply, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply,
        sub_self]
  have hmkQ_f : N.toSubmodule.mkQ.comp f = N.toSubmodule.mkQ := LinearMap.ext fun p ↦ by
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← neg_sub]
    exact N.toSubmodule.neg_mem (hfp p)
  have hlin : (s.restrictScalars A ∘ₗ N'.toSubmodule.mkQ.restrictScalars A) ∘ₗ
      (trivSqZeroExtTensorEquiv R M A I).symm.toLinearMap ∘ₗ .inr A _ _ =
      (trivSqZeroExtTensorEquiv R M A I).symm.toLinearMap ∘ₗ .inr A _ _ ∘ₗ f.lTensor I :=
    TensorProduct.ext' fun ξ p ↦ (trivSqZeroExtTensorEquiv R M A I).injective <| by
      simp [symm_inr_tmul_trivSqZeroExtTensorEquiv, trivSqZeroExtTensorEquiv_inr_smul, f]
  have hfw : f.lTensor I w = 0 := by
    simpa using congrArg (trivSqZeroExtTensorEquiv R M A I)
      (by simpa [(Submodule.Quotient.mk_eq_zero _).mpr hw] using (LinearMap.congr_fun hlin w).symm :
        (trivSqZeroExtTensorEquiv R M A I).symm (0, f.lTensor I w) = 0)
  rw [← hmkQ_f, LinearMap.lTensor_comp, LinearMap.comp_apply, hfw, map_zero]

private noncomputable def fiberSndLift {N : G(k, A ⊗[R] M; A)}
    {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I)}
    (hN' : map (TrivSqZeroExt.fstHom R A I) N' = N) (n : N.toSubmodule) : I ⊗[A] (A ⊗[R] M) :=
  ((mem_N_of_mem_fiber hN' n.1).mp n.2).choose

private lemma fiberSndLift_mem {N : G(k, A ⊗[R] M; A)}
    {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I)}
    (hN' : map (TrivSqZeroExt.fstHom R A I) N' = N) (n : N.toSubmodule) :
    (trivSqZeroExtTensorEquiv R M A I).symm (n.1, fiberSndLift hN' n) ∈ N'.toSubmodule :=
  ((mem_N_of_mem_fiber hN' n.1).mp n.2).choose_spec

private noncomputable def homOfSquareZeroFiber {N : G(k, A ⊗[R] M; A)}
    (N' : {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) //
      map (TrivSqZeroExt.fstHom R A I) N' = N}) :
    N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule) where
  toFun n := N.toSubmodule.mkQ.lTensor I (fiberSndLift N'.2 n)
  map_add' n₁ n₂ := by
    rw [← sub_eq_zero, ← map_add, ← map_sub, ← zero_snd_mem_iff_lTensor_mkQ_eq_zero N'.2,
      show ((0 : A ⊗[R] M), fiberSndLift N'.2 (n₁ + n₂) -
        (fiberSndLift N'.2 n₁ + fiberSndLift N'.2 n₂)) =
        ((n₁ + n₂).1, fiberSndLift N'.2 (n₁ + n₂)) -
          ((n₁.1, fiberSndLift N'.2 n₁) + (n₂.1, fiberSndLift N'.2 n₂)) by ext <;> simp,
      map_sub, map_add]
    exact N'.1.toSubmodule.sub_mem (fiberSndLift_mem N'.2 _)
      (N'.1.toSubmodule.add_mem (fiberSndLift_mem N'.2 _) (fiberSndLift_mem N'.2 _))
  map_smul' a n := by
    have hsmul : (TrivSqZeroExt.inl a : TrivSqZeroExt A I) •
        (trivSqZeroExtTensorEquiv R M A I).symm (n.1, fiberSndLift N'.2 n) =
        (trivSqZeroExtTensorEquiv R M A I).symm (a • n.1, a • fiberSndLift N'.2 n) :=
      (trivSqZeroExtTensorEquiv R M A I).injective <| by simp [trivSqZeroExtTensorEquiv_inl_smul]
    rw [RingHom.id_apply, ← sub_eq_zero, ← map_smul, ← map_sub,
      ← zero_snd_mem_iff_lTensor_mkQ_eq_zero N'.2,
      show ((0 : A ⊗[R] M), fiberSndLift N'.2 (a • n) - a • fiberSndLift N'.2 n) =
        ((a • n).1, fiberSndLift N'.2 (a • n)) - (a • n.1, a • fiberSndLift N'.2 n) by ext <;> simp,
      map_sub, ← hsmul]
    exact N'.1.toSubmodule.sub_mem (fiberSndLift_mem N'.2 _)
      (N'.1.toSubmodule.smul_mem _ (fiberSndLift_mem N'.2 _))

/-- Canonical bijection between `A`-linear homomorphisms
`N →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N)` and points `N'` in
`G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I)` reducing to `N` along
`TrivSqZeroExt.fstHom R A I`. -/
noncomputable def squareZeroFiberEquiv (N : G(k, A ⊗[R] M; A)) :
    (N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) ≃
      {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) //
        map (TrivSqZeroExt.fstHom R A I) N' = N} where
  toFun θ := ⟨squareZeroLift N θ, map_fstHom_squareZeroLift N θ⟩
  invFun := homOfSquareZeroFiber
  left_inv θ := by
    ext n; have hw := fiberSndLift_mem (map_fstHom_squareZeroLift N θ) n
    rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff,
      LinearEquiv.apply_symm_apply] at hw; exact hw.2
  right_inv N' := by
    ext1; ext z; rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff]
    set p := (trivSqZeroExtTensorEquiv R M A I z).1
    set w := (trivSqZeroExtTensorEquiv R M A I z).2
    refine ⟨fun ⟨hp, hw⟩ ↦ ?_, fun hz ↦ ?_⟩
    · set w₀ := fiberSndLift N'.2 ⟨p, hp⟩
      have hz : z = (trivSqZeroExtTensorEquiv R M A I).symm (p, w₀) +
          (trivSqZeroExtTensorEquiv R M A I).symm (0, w - w₀) :=
        (trivSqZeroExtTensorEquiv R M A I).injective <| by ext <;> simp [p, w]
      exact hz ▸ N'.1.toSubmodule.add_mem (fiberSndLift_mem N'.2 ⟨p, hp⟩)
        ((zero_snd_mem_iff_lTensor_mkQ_eq_zero N'.2 _).mpr (by rw [map_sub, sub_eq_zero]; exact hw))
    · have hz' : (trivSqZeroExtTensorEquiv R M A I).symm (p, w) ∈ N'.1.toSubmodule := by
        simpa [p, w] using hz
      have hp : p ∈ N.toSubmodule := (mem_N_of_mem_fiber N'.2 p).mpr ⟨w, hz'⟩
      refine ⟨hp, ?_⟩
      change N.toSubmodule.mkQ.lTensor I w = N.toSubmodule.mkQ.lTensor I (fiberSndLift N'.2 ⟨p, hp⟩)
      rw [← sub_eq_zero, ← map_sub, ← zero_snd_mem_iff_lTensor_mkQ_eq_zero N'.2,
        show ((0 : A ⊗[R] M), w - fiberSndLift N'.2 ⟨p, hp⟩) =
          (p, w) - (p, fiberSndLift N'.2 ⟨p, hp⟩) by ext <;> simp, map_sub]
      exact N'.1.toSubmodule.sub_mem hz' (fiberSndLift_mem N'.2 ⟨p, hp⟩)

/-- Defining formula for `squareZeroFiberEquiv`. -/
theorem squareZeroFiberEquiv_def (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    squareZeroFiberEquiv N θ = ⟨squareZeroLift N θ, map_fstHom_squareZeroLift N θ⟩ := by rfl

/-- The underlying Grassmannian point of `squareZeroFiberEquiv N θ` is `squareZeroLift N θ`. -/
@[simp, grind =] theorem squareZeroFiberEquiv_apply (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    (squareZeroFiberEquiv N θ).1 = squareZeroLift N θ := by rfl

/-- Under `squareZeroFiberEquiv`, `0` corresponds to `map (TrivSqZeroExt.inlAlgHom R A I) N`. -/
theorem squareZeroFiberEquiv_zero (N : G(k, A ⊗[R] M; A)) :
    (squareZeroFiberEquiv (I := I) N 0).1 = map (TrivSqZeroExt.inlAlgHom R A I) N :=
  squareZeroLift_zero N

/-- Applying `squareZeroLift N` to `(squareZeroFiberEquiv N).symm N'` recovers `N'`. -/
@[simp] theorem squareZeroLift_squareZeroFiberEquiv_symm (N : G(k, A ⊗[R] M; A))
    (N' : {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) //
      map (TrivSqZeroExt.fstHom R A I) N' = N}) :
    squareZeroLift N ((squareZeroFiberEquiv N).symm N') = N'.1 :=
  congrArg Subtype.val ((squareZeroFiberEquiv N).apply_symm_apply N')

end SquareZeroLift

section DualNumber

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {k l : ℕ}

/-- Canonical bijection between the Zariski tangent module `N →ₗ[A] (A ⊗[R] M) ⧸ N` and the
dual-number fiber over `N` along `TrivSqZeroExt.fstHom R A A : DualNumber A →ₐ[R] A`. -/
noncomputable def dualNumberFiberEquiv (N : G(k, A ⊗[R] M; A)) :
    (N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) ≃
      {N' : G(k, DualNumber A ⊗[R] M; DualNumber A) //
        map (TrivSqZeroExt.fstHom R A A) N' = N} :=
  ((LinearEquiv.refl A N.toSubmodule).arrowCongr
    (TensorProduct.lid A ((A ⊗[R] M) ⧸ N.toSubmodule)).symm).toEquiv.trans (squareZeroFiberEquiv N)

/-- Defining equivalence composition of `dualNumberFiberEquiv`. -/
theorem dualNumberFiberEquiv_def (N : G(k, A ⊗[R] M; A)) :
    dualNumberFiberEquiv N = ((LinearEquiv.refl A N.toSubmodule).arrowCongr
      (TensorProduct.lid A ((A ⊗[R] M) ⧸ N.toSubmodule)).symm).toEquiv.trans
      (squareZeroFiberEquiv N) := by rfl

/-- Explicit formula for the underlying Grassmannian point of `dualNumberFiberEquiv N θ`. -/
theorem dualNumberFiberEquiv_apply (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    (dualNumberFiberEquiv N θ).1 = squareZeroLift N
      ((TensorProduct.lid A ((A ⊗[R] M) ⧸ N.toSubmodule)).symm.toLinearMap ∘ₗ θ) := by rfl

/-- Explicit formula for `(dualNumberFiberEquiv N).symm N'` via `(squareZeroFiberEquiv N).symm`. -/
theorem dualNumberFiberEquiv_symm_apply (N : G(k, A ⊗[R] M; A))
    (N' : {N' : G(k, DualNumber A ⊗[R] M; DualNumber A) //
      map (TrivSqZeroExt.fstHom R A A) N' = N}) :
    (dualNumberFiberEquiv N).symm N' = (TensorProduct.lid A _).toLinearMap ∘ₗ
      (squareZeroFiberEquiv N).symm N' := by rfl

/-- Under `dualNumberFiberEquiv`, `0` corresponds to `map (TrivSqZeroExt.inlAlgHom R A A) N`. -/
@[simp] theorem dualNumberFiberEquiv_zero (N : G(k, A ⊗[R] M; A)) :
    (dualNumberFiberEquiv N 0).1 = map (TrivSqZeroExt.inlAlgHom R A A) N := by
  rw [dualNumberFiberEquiv_apply, LinearMap.comp_zero, squareZeroLift_zero]

/-- Naturality of `dualNumberFiberEquiv` along `f : A →ₐ[R] B`: pushing forward
`dualNumberFiberEquiv N θ` along `f.dualNumberMap` yields a dual-number point over `map f N` whose
tangent homomorphism maps the image of `n ∈ N` to the base-changed class `1 ⊗ₜ θ n`. -/
theorem dualNumberFiberEquiv_naturality (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A))
    (θ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    ∃ hN' : map (TrivSqZeroExt.fstHom R B B)
        (map f.dualNumberMap (dualNumberFiberEquiv N θ).1) = map f N,
      ∀ n : N.toSubmodule,
        let : Algebra A B := f.toRingHom.toAlgebra
        let : IsScalarTower R A B :=
          IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
        (baseChangeMkQ B N.toSubmodule).quotKerEquivOfSurjective
            (baseChangeMkQ_surjective N.toSubmodule)
          ((Submodule.quotEquivOfEq _ _ (map_toSubmodule f N))
            (((dualNumberFiberEquiv (map f N)).symm
              ⟨map f.dualNumberMap (dualNumberFiberEquiv N θ).1, hN'⟩)
              ⟨f.toLinearMap.rTensor M n.1, rTensor_mem_map f n.2⟩)) =
          (1 : B) ⊗ₜ[A] θ n := by
  have hN' : map (TrivSqZeroExt.fstHom R B B)
      (map f.dualNumberMap (dualNumberFiberEquiv N θ).1) = map f N := by
    rw [← map_comp, show (TrivSqZeroExt.fstHom R B B).comp f.dualNumberMap =
      f.comp (TrivSqZeroExt.fstHom R A A) from AlgHom.ext f.dualNumberMap_fst,
      map_comp, (dualNumberFiberEquiv N θ).2]
  refine ⟨hN', fun n ↦ ?_⟩
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  obtain ⟨p, hp⟩ := N.toSubmodule.mkQ_surjective (θ n)
  have hzA : (trivSqZeroExtTensorEquiv R M A A).symm (n.1, (1 : A) ⊗ₜ[A] p) ∈
      (dualNumberFiberEquiv N θ).1.toSubmodule := by
    rw [dualNumberFiberEquiv_apply, toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff]
    exact ⟨by simp, by simp [hp]⟩
  have hzB := rTensor_mem_map f.dualNumberMap hzA
  have hr1 : f.dualNumberMap.toLinearMap.rTensor M ∘ₗ
      ((trivSqZeroExtTensorEquiv R M A A).symm.toLinearMap.restrictScalars R ∘ₗ .inl R _ _) =
      ((trivSqZeroExtTensorEquiv R M B B).symm.toLinearMap.restrictScalars R ∘ₗ .inl R _ _) ∘ₗ
        f.toLinearMap.rTensor M := TensorProduct.ext' fun a m ↦ by simp
  have hr2 : f.dualNumberMap.toLinearMap.rTensor M ∘ₗ
      ((trivSqZeroExtTensorEquiv R M A A).symm.toLinearMap.restrictScalars R ∘ₗ .inr R _ _ ∘ₗ
        (TensorProduct.lid A (A ⊗[R] M)).symm.toLinearMap.restrictScalars R) =
      ((trivSqZeroExtTensorEquiv R M B B).symm.toLinearMap.restrictScalars R ∘ₗ .inr R _ _ ∘ₗ
        (TensorProduct.lid B (B ⊗[R] M)).symm.toLinearMap.restrictScalars R) ∘ₗ
        f.toLinearMap.rTensor M := TensorProduct.ext' fun a m ↦ by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, LinearMap.inr_apply, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, symm_inr_tmul_trivSqZeroExtTensorEquiv,
      trivSqZeroExtTensorEquiv_symm_inl_tmul, TensorProduct.smul_tmul', smul_eq_mul, map_mul]
    exact congrArg (· ⊗ₜ[R] m) <| by
      change f.dualNumberMap DualNumber.eps * f.dualNumberMap (TrivSqZeroExt.inl a) = _
      rw [f.dualNumberMap_eps, f.dualNumberMap_inl]; rfl
  have hr_pair : f.dualNumberMap.toLinearMap.rTensor M
      ((trivSqZeroExtTensorEquiv R M A A).symm (n.1, (1 : A) ⊗ₜ[A] p)) =
      (trivSqZeroExtTensorEquiv R M B B).symm
        (f.toLinearMap.rTensor M n.1, (1 : B) ⊗ₜ[B] f.toLinearMap.rTensor M p) := by
    rw [show (n.1, (1 : A) ⊗ₜ[A] p) = (n.1, 0) + (0, (1 : A) ⊗ₜ[A] p) by ext <;> simp,
      show (f.toLinearMap.rTensor M n.1, (1 : B) ⊗ₜ[B] f.toLinearMap.rTensor M p) =
        (f.toLinearMap.rTensor M n.1, 0) + (0, (1 : B) ⊗ₜ[B] f.toLinearMap.rTensor M p) by
        ext <;> simp, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun hr1 n.1) (LinearMap.congr_fun hr2 p)
  set ptB : {N' // map (TrivSqZeroExt.fstHom R B B) N' = map f N} :=
    ⟨map f.dualNumberMap (dualNumberFiberEquiv N θ).1, hN'⟩
  have hsubB : (map f.dualNumberMap (dualNumberFiberEquiv N θ).1).toSubmodule =
      (dualNumberFiberEquiv (map f N) ((dualNumberFiberEquiv (map f N)).symm ptB)).1.toSubmodule :=
    congrArg (·.1.toSubmodule) ((dualNumberFiberEquiv (map f N)).apply_symm_apply ptB).symm
  rw [hr_pair, hsubB, dualNumberFiberEquiv_apply, toSubmodule_squareZeroLift,
    mem_squareZeroLiftSubmodule_iff, LinearEquiv.apply_symm_apply] at hzB
  have hlid := congrArg (TensorProduct.lid B ((B ⊗[R] M) ⧸ (map f N).toSubmodule)) hzB.2
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.lTensor_tmul, TensorProduct.lid_tmul, one_smul] at hlid
  rw [← hlid]
  simp only [Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hmkp := baseChangeMkQ_rTensor (B := B) N.toSubmodule p
  rw [hf] at hmkp; rw [hmkp, hp]

/-- When `A ⊗[R] M` is finitely generated and projective over `A`, the Zariski tangent module
`N →ₗ[A] (A ⊗[R] M) ⧸ N` of `N ∈ G(k, A ⊗[R] M; A)` is finitely generated over `A`. -/
scoped instance finite_tangentHom [Module.Finite A (A ⊗[R] M)] [Module.Projective A (A ⊗[R] M)]
    (N : G(k, A ⊗[R] M; A)) : Module.Finite A (N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :=
  Module.Finite.equiv (dualTensorHomEquiv A N.toSubmodule ((A ⊗[R] M) ⧸ N.toSubmodule))

/-- When `A ⊗[R] M` is finitely generated and projective over `A`, the Zariski tangent module
`N →ₗ[A] (A ⊗[R] M) ⧸ N` of `N ∈ G(k, A ⊗[R] M; A)` is projective over `A`. -/
scoped instance projective_tangentHom [Module.Finite A (A ⊗[R] M)] [Module.Projective A (A ⊗[R] M)]
    (N : G(k, A ⊗[R] M; A)) :
    Module.Projective A (N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :=
  Module.Projective.of_equiv (dualTensorHomEquiv A N.toSubmodule ((A ⊗[R] M) ⧸ N.toSubmodule))

/-- When `A ⊗[R] M` is finitely generated and projective over `A` of constant stalk rank `k + l`,
the Zariski tangent module `N →ₗ[A] (A ⊗[R] M) ⧸ N` at any `N ∈ G(k, A ⊗[R] M; A)` has constant
stalk rank `l * k` at every prime ideal `p : PrimeSpectrum A`. -/
theorem rankAtStalk_tangentHom [Module.Finite A (A ⊗[R] M)] [Module.Projective A (A ⊗[R] M)]
    (N : G(k, A ⊗[R] M; A))
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) (A ⊗[R] M) p = k + l)
    (p : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) p = l * k := by
  have hNrank : Module.rankAtStalk (R := A) N.toSubmodule p = l := by
    have h := (rankAtStalk_toSubmodule_add N p).trans (hrank p); omega
  rw [congrFun (Module.rankAtStalk_eq_of_equiv
      (R := A) (M := N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule)
      (N := Module.Dual A N.toSubmodule ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule))
      (dualTensorHomEquiv A N.toSubmodule ((A ⊗[R] M) ⧸ N.toSubmodule)).symm) p,
    Module.rankAtStalk_tensorProduct, Pi.mul_apply,
    congrFun (TauCeti.Module.rankAtStalk_dual A N.toSubmodule) p, hNrank, N.rankAtStalk_eq p]

end DualNumber

/-! ### 3. Infinitesimal openness of charts and chart derivations -/

section ChartDerivations
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

section InfinitesimalOpenness

variable {A I : Type w} [CommRing A] [Algebra R A] [AddCommGroup I] [Module R I]
  [Module A I] [IsScalarTower R A I]
  [Module Aᵐᵒᵖ I] [IsCentralScalar A I] [IsScalarTower R Aᵐᵒᵖ I]

/-- Infinitesimal openness of standard affine charts: `N'` over `TrivSqZeroExt A I` lies in the
chart at `1 ⊗ x` iff its reduction along `TrivSqZeroExt.fstHom R A I` lies in the chart over `A`. -/
theorem mem_chart_trivSqZeroExt_iff (x : Fin k → M)
    (N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I)) :
    N' ∈ chart (TrivSqZeroExt A I) (fun i ↦ (1 : TrivSqZeroExt A I) ⊗ₜ[R] x i) ↔
      map (TrivSqZeroExt.fstHom R A I) N' ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) := by
  rw [map_mem_chart_iff, ← chartLocus_eq_top_iff]
  refine ⟨fun hJ ↦ by rw [hJ, Ideal.map_top], fun hJ ↦ ?_⟩
  rw [Ideal.eq_top_iff_one] at hJ
  obtain ⟨u, huJ, hu1⟩ := (Ideal.mem_map_iff_of_surjective _ TrivSqZeroExt.fst_surjective).mp hJ
  exact Ideal.eq_top_of_isUnit_mem _ huJ (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (by change IsUnit (TrivSqZeroExt.fstHom R A I u); rw [hu1]; exact isUnit_one))

end InfinitesimalOpenness

section DerivationEquiv

variable (x : Fin k → M)
variable (A I : Type w) [CommRing A] [Algebra R A] [Algebra (ChartAlgebra R x) A]
  [IsScalarTower R (ChartAlgebra R x) A]
  [AddCommGroup I] [Module R I] [Module (ChartAlgebra R x) I] [Module A I]
  [Module Aᵐᵒᵖ I] [IsCentralScalar A I]
  [IsScalarTower R A I] [IsScalarTower R Aᵐᵒᵖ I]
  [IsScalarTower (ChartAlgebra R x) A I] [IsScalarTower (ChartAlgebra R x) Aᵐᵒᵖ I]

private noncomputable def chartLiftEquivFiber :
    {ψ : ChartAlgebra R x →ₐ[R] TrivSqZeroExt A I //
      (TrivSqZeroExt.fstHom R A I).comp ψ = IsScalarTower.toAlgHom R (ChartAlgebra R x) A} ≃
      {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) //
        map (TrivSqZeroExt.fstHom R A I) N' =
          (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1} where
  toFun ψ := ⟨(chartHomEquiv R x (TrivSqZeroExt A I) ψ.1).1, by rw [← chartHomEquiv_comp, ψ.2]⟩
  invFun N' := ⟨(chartHomEquiv R x (TrivSqZeroExt A I)).symm
      ⟨N'.1, (mem_chart_trivSqZeroExt_iff x N'.1).mpr
        (by rw [N'.2]; exact (chartHomEquiv R x A _).2)⟩,
    (chartHomEquiv R x A).injective <| Subtype.ext <| by
      rw [chartHomEquiv_comp, Equiv.apply_symm_apply, N'.2]⟩
  left_inv ψ := Subtype.ext ((chartHomEquiv R x (TrivSqZeroExt A I)).symm_apply_apply ψ.1)
  right_inv N' := Subtype.ext <| by
    change ((chartHomEquiv R x (TrivSqZeroExt A I))
      ((chartHomEquiv R x (TrivSqZeroExt A I)).symm _)).1 = N'.1
    rw [Equiv.apply_symm_apply]

private noncomputable def chartDerivationEquiv :
    Derivation R (ChartAlgebra R x) I ≃
      ((chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule →ₗ[A]
        I ⊗[A] ((A ⊗[R] M) ⧸
          (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule)) :=
  (TauCeti.derivationToTrivSqZeroExtEquivLift R (ChartAlgebra R x) A).trans <|
    (chartLiftEquivFiber x A I).trans
      (squareZeroFiberEquiv
        (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1).symm

private noncomputable def piToTensorQuot (Q : Type*) [AddCommGroup Q] [Module A Q]
    (y : Fin k → Q) : (Fin k → I) →ₗ[A] I ⊗[A] Q where
  toFun v := ∑ j : Fin k, v j ⊗ₜ[A] y j
  map_add' _ _ := by simp [add_tmul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_tmul', Finset.smul_sum]

private noncomputable def derivCoordMap (q : A ⊗[R] M) :
    Derivation R (ChartAlgebra R x) I →ₗ[A] Fin k → I where
  toFun D :=
    (D.toLinearMap.compLeft (Fin k) ∘ₗ ChartAlgebra.universalLinearMap R x).liftBaseChange A q
  map_add' D₁ D₂ := LinearMap.congr_fun
    (TensorProduct.ext' fun b m ↦ funext fun _ ↦ by simp [smul_add] :
      (((D₁ + D₂).toLinearMap.compLeft (Fin k) ∘ₗ
        ChartAlgebra.universalLinearMap R x).liftBaseChange A).restrictScalars R =
      (((D₁.toLinearMap.compLeft (Fin k) ∘ₗ ChartAlgebra.universalLinearMap R x).liftBaseChange A +
        (D₂.toLinearMap.compLeft (Fin k) ∘ₗ ChartAlgebra.universalLinearMap R x).liftBaseChange A)
          |>.restrictScalars R)) q
  map_smul' a D := LinearMap.congr_fun
    (TensorProduct.ext' fun b m ↦ funext fun _ ↦ by simp [smul_comm b a] :
      (((a • D).toLinearMap.compLeft (Fin k) ∘ₗ
        ChartAlgebra.universalLinearMap R x).liftBaseChange A).restrictScalars R =
      (a • (D.toLinearMap.compLeft (Fin k) ∘ₗ
        ChartAlgebra.universalLinearMap R x).liftBaseChange A).restrictScalars R) q

omit [IsScalarTower R (ChartAlgebra R x) A] [Module Aᵐᵒᵖ I] [IsCentralScalar A I]
  [IsScalarTower R Aᵐᵒᵖ I] [IsScalarTower (ChartAlgebra R x) Aᵐᵒᵖ I] in
private lemma derivCoordMap_apply (q : A ⊗[R] M) (D : Derivation R (ChartAlgebra R x) I) :
    derivCoordMap x A I q D =
      (D.toLinearMap.compLeft (Fin k) ∘ₗ ChartAlgebra.universalLinearMap R x).liftBaseChange A q :=
  rfl

private lemma chartDerivationEquiv_apply_eq (D : Derivation R (ChartAlgebra R x) I)
    (n : (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule) :
    chartDerivationEquiv x A I D n =
      -piToTensorQuot A I _ (fun j ↦ (chartHomEquiv R x A
        (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x j))
        (derivCoordMap x A I n.1 D) := by
  let η := IsScalarTower.toAlgHom R (ChartAlgebra R x) A
  let ψ := TauCeti.derivationToTrivSqZeroExtEquivLift R (ChartAlgebra R x) A D
  let u := ChartAlgebra.universalLinearMap R x
  let v : Fin k → I := -(derivCoordMap x A I n.1 D)
  let w : I ⊗[A] (A ⊗[R] M) := ∑ j : Fin k, v j ⊗ₜ[A] ((1 : A) ⊗ₜ[R] x j)
  have hw_proj : (chartHomEquiv R x A η).1.toSubmodule.mkQ.lTensor I w =
      -piToTensorQuot A I _ (fun j ↦ (chartHomEquiv R x A η).1.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x j))
        (derivCoordMap x A I n.1 D) := by rw [← map_neg]; simp [piToTensorQuot, w, v, map_sum]
  suffices hmem : (trivSqZeroExtTensorEquiv R M A I).symm (n.1, w) ∈
      (chartHomEquiv R x (TrivSqZeroExt A I) ψ.1).1.toSubmodule by
    have hsub : (squareZeroLift (chartHomEquiv R x A η).1
        (chartDerivationEquiv x A I D)).toSubmodule =
        (chartHomEquiv R x (TrivSqZeroExt A I) ψ.1).1.toSubmodule :=
      congrArg Grassmannian.toSubmodule
        (squareZeroLift_squareZeroFiberEquiv_symm (chartHomEquiv R x A η).1
          (chartLiftEquivFiber x A I ψ))
    rw [← hsub, toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff,
      LinearEquiv.apply_symm_apply] at hmem
    exact hmem.2.symm.trans hw_proj
  rw [toSubmodule_chartHomEquiv_apply, LinearMap.mem_ker,
    show (trivSqZeroExtTensorEquiv R M A I).symm (n.1, w) =
      (TrivSqZeroExt.inlAlgHom R A I).toLinearMap.rTensor M n.1 +
        ∑ j : Fin k, (TrivSqZeroExt.inr (v j) : TrivSqZeroExt A I) ⊗ₜ[R] x j by
      rw [show (n.1, w) = (n.1, 0) + ∑ j : Fin k, (0, v j ⊗ₜ[A] ((1 : A) ⊗ₜ[R] x j)) from
        Prod.ext (by simp [Prod.fst_sum]) (by simp [w, Prod.snd_sum]),
        map_add, symm_inl_trivSqZeroExtTensorEquiv, map_sum]
      simp only [trivSqZeroExtTensorEquiv_symm_inr_tmul], map_add, map_sum]
  let Ψ := (ψ.1.toLinearMap.compLeft (Fin k) ∘ₗ u).liftBaseChange (TrivSqZeroExt A I)
  have hn_ker : ((η.toLinearMap.compLeft (Fin k) ∘ₗ u).liftBaseChange A) n.1 = 0 :=
    LinearMap.mem_ker.mp ((toSubmodule_chartHomEquiv_apply x η) ▸ n.2)
  have hfst : (LinearMap.pi fun j ↦ (TrivSqZeroExt.fstHom R A I).toLinearMap ∘ₗ
        .proj j ∘ₗ Ψ.restrictScalars R) ∘ₗ (TrivSqZeroExt.inlAlgHom R A I).toLinearMap.rTensor M =
      ((η.toLinearMap.compLeft (Fin k) ∘ₗ u).liftBaseChange A).restrictScalars R :=
    TensorProduct.ext' fun a m ↦ funext fun j ↦ by
      dsimp only [Ψ]; simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
        LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        TrivSqZeroExt.inlAlgHom_apply, LinearMap.liftBaseChange_tmul, Pi.smul_apply, smul_eq_mul,
        TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
      exact congrArg (a * ·) (TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst D (u m j))
  have hsnd : (LinearMap.pi fun j ↦ (TrivSqZeroExt.sndHom A I).restrictScalars R ∘ₗ
        .proj j ∘ₗ Ψ.restrictScalars R) ∘ₗ (TrivSqZeroExt.inlAlgHom R A I).toLinearMap.rTensor M =
      ((D.toLinearMap.compLeft (Fin k) ∘ₗ u).liftBaseChange A).restrictScalars R :=
    TensorProduct.ext' fun a m ↦ funext fun j ↦ by
      dsimp only [Ψ]; simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
        LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        TrivSqZeroExt.inlAlgHom_apply, LinearMap.liftBaseChange_tmul, Pi.smul_apply,
        TrivSqZeroExt.sndHom_apply, smul_eq_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, smul_zero, add_zero]
      exact congrArg (a • ·) (TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd D (u m j))
  have hsingle (i : Fin k) : Ψ ((TrivSqZeroExt.inr (v i) : TrivSqZeroExt A I) ⊗ₜ[R] x i) =
      Pi.single i (TrivSqZeroExt.inr (v i)) := funext fun j ↦ by
    dsimp only [Ψ]; rw [LinearMap.liftBaseChange_tmul, Pi.smul_apply, smul_eq_mul]
    have huij := congrFun (ChartAlgebra.universalLinearMap_apply_self R x i) j
    refine TrivSqZeroExt.ext (by
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul, Pi.single_apply]
      split_ifs <;> rfl) ?_
    change (TrivSqZeroExt.inr (v i) * ψ.1 (u (x i) j)).snd =
      ((Pi.single i (TrivSqZeroExt.inr (v i)) : Fin k → TrivSqZeroExt A I) j).snd
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul, TrivSqZeroExt.snd_inr,
      zero_add, huij, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ ↦ hsingle i]; funext j
  have hj1 := congrFun (LinearMap.congr_fun hfst n.1) j
  have hj2 := congrFun (LinearMap.congr_fun hsnd n.1) j
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply,
    TrivSqZeroExt.sndHom_apply, hn_ker, Pi.zero_apply] at hj1 hj2
  dsimp only [Ψ, u] at hj1 hj2
  exact TrivSqZeroExt.ext (by simp [hj1, Pi.single_apply])
    (by simp [hj2, v, derivCoordMap_apply, Pi.single_apply])

/-- Canonical `A`-linear isomorphism between `R`-derivations `Derivation R (ChartAlgebra R x) I`
and `N_x →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N_x)` at the classified chart point `N_x`. -/
noncomputable def chartDerivationLinearEquiv :
    Derivation R (ChartAlgebra R x) I ≃ₗ[A]
      ((chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule →ₗ[A]
        I ⊗[A] ((A ⊗[R] M) ⧸
          (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule)) :=
  LinearEquiv.ofBijective
    { toFun := chartDerivationEquiv x A I
      map_add' _ _ := by
        ext n; simp only [chartDerivationEquiv_apply_eq, LinearMap.add_apply, map_add, neg_add]
      map_smul' _ _ := by
        ext n; simp only [RingHom.id_apply, chartDerivationEquiv_apply_eq, LinearMap.smul_apply,
          map_smul, smul_neg] }
    (chartDerivationEquiv x A I).bijective

/-- Applying `squareZeroLift` to `chartDerivationLinearEquiv x A I D` recovers the chart point
over `TrivSqZeroExt A I` classified by the square-zero lift of `D`. -/
@[simp] theorem squareZeroLift_chartDerivationLinearEquiv_apply
    (D : Derivation R (ChartAlgebra R x) I) :
    squareZeroLift (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1
        (chartDerivationLinearEquiv x A I D) =
      (chartHomEquiv R x (TrivSqZeroExt A I)
        (TauCeti.derivationToTrivSqZeroExtEquivLift R (ChartAlgebra R x) A D).1).1 :=
  squareZeroLift_squareZeroFiberEquiv_symm
    (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1
    (chartLiftEquivFiber x A I
      (TauCeti.derivationToTrivSqZeroExtEquivLift R (ChartAlgebra R x) A D))

/-- Evaluating the inverse `(chartDerivationLinearEquiv x A I).symm θ` on `u : ChartAlgebra R x`
extracts the `I`-component of the lifted chart homomorphism classifying `squareZeroLift _ θ`. -/
@[simp] theorem chartDerivationLinearEquiv_symm_apply
    (θ : (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule →ₗ[A]
      I ⊗[A] ((A ⊗[R] M) ⧸
        (chartHomEquiv R x A (IsScalarTower.toAlgHom R (ChartAlgebra R x) A)).1.toSubmodule))
    (u : ChartAlgebra R x) :
    (chartDerivationLinearEquiv x A I).symm θ u =
      ((chartHomEquiv R x (TrivSqZeroExt A I)).symm
        ⟨squareZeroLift _ θ, (mem_chart_trivSqZeroExt_iff x _).mpr <| by
          rw [map_fstHom_squareZeroLift]; exact (chartHomEquiv R x A _).2⟩ u).snd := by
  have hsymm : (chartDerivationLinearEquiv x A I).symm θ = (chartDerivationEquiv x A I).symm θ :=
    (chartDerivationLinearEquiv x A I).injective <|
      ((chartDerivationLinearEquiv x A I).apply_symm_apply θ).trans
        ((chartDerivationEquiv x A I).apply_symm_apply θ).symm
  rw [hsymm]; simp [chartDerivationEquiv, chartLiftEquivFiber]

end DerivationEquiv
end ChartDerivations

/-! ### 4. Integral dual-number deformation witnesses -/

section IntWitnesses

private def intVecProj (idx : Fin 3) : ℤ ⊗[ℤ] (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
  TensorProduct.lift (LinearMap.lsmul ℤ ℤ ∘ₗ LinearMap.proj idx).flip

private lemma intVecProj_tmul (idx : Fin 3) (a : ℤ) (v : Fin 3 → ℤ) :
    intVecProj idx (a ⊗ₜ[ℤ] v) = v idx * a := rfl

private lemma intVecProj_zero_surjective : Function.Surjective (intVecProj 0) :=
  fun z ↦ ⟨1 ⊗ₜ ![z, 0, 0], by simp [intVecProj_tmul]⟩

/-- The base point `ker(pr₀) ∈ G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)` cut out by the zeroth coordinate. -/
noncomputable def intTangentBasePoint : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ) :=
  ofSurjective (intVecProj 0) intVecProj_zero_surjective fun p ↦ congrFun Module.rankAtStalk_self p

private lemma mem_intTangentBasePoint_iff (z : ℤ ⊗[ℤ] (Fin 3 → ℤ)) :
    z ∈ intTangentBasePoint.toSubmodule ↔ intVecProj 0 z = 0 := by
  change z ∈ (ofSurjective (intVecProj 0) intVecProj_zero_surjective _).toSubmodule ↔ _
  rw [toSubmodule_ofSurjective, LinearMap.mem_ker]

private def intVecE0 : ℤ →ₗ[ℤ] ℤ ⊗[ℤ] (Fin 3 → ℤ) where
  toFun z := z ⊗ₜ[ℤ] ![1, 0, 0]
  map_add' x y := add_tmul x y ![1, 0, 0]
  map_smul' _ _ := by simp [smul_tmul']

private lemma intVecE0_apply (z : ℤ) : intVecE0 z = z ⊗ₜ[ℤ] ![1, 0, 0] := rfl

private noncomputable def intTangentHom (idx : Fin 3) :
    intTangentBasePoint.toSubmodule →ₗ[ℤ]
      (ℤ ⊗[ℤ] (Fin 3 → ℤ)) ⧸ intTangentBasePoint.toSubmodule :=
  intTangentBasePoint.toSubmodule.mkQ ∘ₗ intVecE0 ∘ₗ intVecProj idx ∘ₗ
    intTangentBasePoint.toSubmodule.subtype

/-- First nontrivial dual-number deformation over `intTangentBasePoint` (`(0, b, c) ↦ [b e₀]`). -/
noncomputable def intTangentDeform0 : G(1, DualNumber ℤ ⊗[ℤ] (Fin 3 → ℤ); DualNumber ℤ) :=
  (dualNumberFiberEquiv intTangentBasePoint (intTangentHom 1)).1

/-- Second nontrivial dual-number deformation over `intTangentBasePoint` (`(0, b, c) ↦ [c e₀]`). -/
noncomputable def intTangentDeform1 : G(1, DualNumber ℤ ⊗[ℤ] (Fin 3 → ℤ); DualNumber ℤ) :=
  (dualNumberFiberEquiv intTangentBasePoint (intTangentHom 2)).1

/-- Reducing `intTangentDeform0` modulo the dual-number ideal recovers `intTangentBasePoint`. -/
@[simp] theorem map_fstHom_intTangentDeform0 :
    map (TrivSqZeroExt.fstHom ℤ ℤ ℤ) intTangentDeform0 = intTangentBasePoint :=
  (dualNumberFiberEquiv intTangentBasePoint _).2

/-- Reducing `intTangentDeform1` modulo the dual-number ideal recovers `intTangentBasePoint`. -/
@[simp] theorem map_fstHom_intTangentDeform1 :
    map (TrivSqZeroExt.fstHom ℤ ℤ ℤ) intTangentDeform1 = intTangentBasePoint :=
  (dualNumberFiberEquiv intTangentBasePoint _).2

/-- Over `R = A = ℤ` and `M = Fin 3 → ℤ`, `intTangentDeform0`, `intTangentDeform1`, and the zero
section `(dualNumberFiberEquiv intTangentBasePoint 0).1` all lie in the dual-number fiber over
`intTangentBasePoint` and are pairwise distinct. -/
theorem exists_three_distinct_dualNumber_deformations_int :
    map (TrivSqZeroExt.fstHom ℤ ℤ ℤ) intTangentDeform0 = intTangentBasePoint ∧
      map (TrivSqZeroExt.fstHom ℤ ℤ ℤ) intTangentDeform1 = intTangentBasePoint ∧
      map (TrivSqZeroExt.fstHom ℤ ℤ ℤ) (dualNumberFiberEquiv intTangentBasePoint 0).1 =
        intTangentBasePoint ∧ intTangentDeform0 ≠ intTangentDeform1 ∧
      intTangentDeform0 ≠ (dualNumberFiberEquiv intTangentBasePoint 0).1 ∧
      intTangentDeform1 ≠ (dualNumberFiberEquiv intTangentBasePoint 0).1 := by
  have hmem1 : ((1 : ℤ) ⊗ₜ[ℤ] (![0, 1, 0] : Fin 3 → ℤ)) ∈ intTangentBasePoint.toSubmodule := by
    rw [mem_intTangentBasePoint_iff]; simp [intVecProj_tmul]
  have hmem2 : ((1 : ℤ) ⊗ₜ[ℤ] (![0, 0, 1] : Fin 3 → ℤ)) ∈ intTangentBasePoint.toSubmodule := by
    rw [mem_intTangentBasePoint_iff]; simp [intVecProj_tmul]
  have he0_ne : intTangentBasePoint.toSubmodule.mkQ ((1 : ℤ) ⊗ₜ[ℤ] ![1, 0, 0]) ≠ 0 := fun h ↦ by
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp h; rw [mem_intTangentBasePoint_iff] at hmem
    simp [intVecProj_tmul] at hmem
  have hinj : Function.Injective (fun θ ↦ (dualNumberFiberEquiv intTangentBasePoint θ).1) :=
    Subtype.val_injective.comp (dualNumberFiberEquiv intTangentBasePoint).injective
  refine ⟨map_fstHom_intTangentDeform0, map_fstHom_intTangentDeform1,
    (dualNumberFiberEquiv intTangentBasePoint 0).2,
    fun h ↦ he0_ne (by
      have h1 : intTangentHom 1 ⟨1 ⊗ₜ ![0, 1, 0], hmem1⟩ =
        intTangentHom 2 ⟨1 ⊗ₜ ![0, 1, 0], hmem1⟩ := LinearMap.congr_fun (hinj h) _
      simpa [intTangentHom, intVecProj_tmul, intVecE0_apply, -Submodule.Quotient.mk_eq_zero]
        using h1),
    fun h ↦ he0_ne (by
      have h1 : intTangentHom 1 ⟨1 ⊗ₜ ![0, 1, 0], hmem1⟩ = 0 := LinearMap.congr_fun (hinj h) _
      simpa [intTangentHom, intVecProj_tmul, intVecE0_apply, -Submodule.Quotient.mk_eq_zero]
        using h1),
    fun h ↦ he0_ne (by
      have h1 : intTangentHom 2 ⟨1 ⊗ₜ ![0, 0, 1], hmem2⟩ = 0 := LinearMap.congr_fun (hinj h) _
      simpa [intTangentHom, intVecProj_tmul, intVecE0_apply, -Submodule.Quotient.mk_eq_zero]
        using h1)⟩

end IntWitnesses

end PaperLib.Module.Grassmannian
