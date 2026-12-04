module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.GaloisWeilSelmer.AbsoluteGaloisFrobenius
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic

import Mathlib.FieldTheory.Normal.Closure
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Global Arithmetic Selmer Groups, Linear Continuous Cohomology, and Minkowski Triviality

Global continuous Galois cohomology, Selmer and Tate–Shafarevich groups, `E`-linear continuous
cohomology and Selmer submodules, and Minkowski triviality over `ℚ` under standard Lean axioms:

1. **Unramified local cohomology and Galois pullbacks**: `unramifiedLocalExplicitH1`,
   `GaloisPullback`, `galoisLocalMap`, conjugation compatibility, and embedding independence.
2. **Global Selmer and Tate–Shafarevich groups**: `unramifiedOutsideExplicitH1`,
   `tateShafarevichExplicitH1`, `globalSelmerStructure`, `globalSelmerExplicitH1`, inflation
   `unramifiedOutsideExplicitH1InflEquiv`, and unconditional finiteness for finite discrete modules.
3. **`E`-linear continuous cohomology and Selmer submodules**: `H0Submodule`, `Z1Submodule`,
   `B1Submodule`, `LinearH1`, `linearH1AddEquiv`, `unramifiedLocalLinearH1`,
   `galoisLocalLinearMap`, `unramifiedOutsideLinearH1`, and `globalSelmerLinearH1`.
4. **Minkowski's theorem on `G_ℚ`**: `unramifiedOutsideNormalKernel ℚ ∅ = ⊤`, triviality of
   `GaloisGroupUnramifiedOutside ℚ ∅`, and vanishing of `H¹_∅(ℚ, -)` for `T1` trivial modules.
-/
public section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField ValuativeRel AdicCompletionExtension
namespace NumberTheory.GaloisSelmer
open TauCeti NumberTheory.Galois
/-! ### 1. Unramified local cohomology and Galois pullback modules -/
section LocalUnramified
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (AbsoluteGaloisGroup F) M] [ContinuousSMul (AbsoluteGaloisGroup F) M]
/-- **Unramified local cohomology** `H¹_{ur}(G_F, M) = ker(res_{I_F} : H¹(G_F, M) → H¹(I_F, M))`
over a nonarchimedean local field `F`. -/
def unramifiedLocalExplicitH1 : AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup F) M) :=
  (ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) M (sepClosureInertiaSubgroup F)).ker
/-- Definitional expansion of `unramifiedLocalExplicitH1`. -/
theorem unramifiedLocalExplicitH1_def : unramifiedLocalExplicitH1 F M =
    (ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) M
      (sepClosureInertiaSubgroup F)).ker := by rfl
variable {F M} in
/-- Membership in `unramifiedLocalExplicitH1 F M` is vanishing upon restriction to inertia. -/
@[simp, grind =] theorem mem_unramifiedLocalExplicitH1_iff
    {c : ContCohomology.H1 (AbsoluteGaloisGroup F) M} :
    c ∈ unramifiedLocalExplicitH1 F M ↔
      ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) M
        (sepClosureInertiaSubgroup F) c = 0 := by rfl
end LocalUnramified
/-- Unramified local classes pull back to unramified local classes along extensions of
nonarchimedean local fields. -/
theorem explicitMap1_mem_unramifiedLocalExplicitH1
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] (ρ : SeparableClosure F →ₐ[F] SeparableClosure E)
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup F) M] [ContinuousSMul (AbsoluteGaloisGroup F) M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup E) N] [ContinuousSMul (AbsoluteGaloisGroup E) N]
    (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (g : AbsoluteGaloisGroup E) (m : M), f (absoluteGaloisGroupMap ρ g • m) = g • f m)
    {c : ContCohomology.H1 (AbsoluteGaloisGroup F) M} (hc : c ∈ unramifiedLocalExplicitH1 F M) :
    ContCohomology.explicitMap1 (AbsoluteGaloisGroup F) M (AbsoluteGaloisGroup E) N
      (absoluteGaloisGroupMap ρ) f hf hequiv c ∈ unramifiedLocalExplicitH1 E N := by
  rw [mem_unramifiedLocalExplicitH1_iff, sepClosureInertiaSubgroup_def] at hc ⊢
  exact (absoluteGaloisGroupMap ρ).explicitRes1_explicitMap1_eq_zero_of_map_le f hf hequiv
    ρ.map_absoluteGaloisGroupMap_inertiaSubgroup_le hc
/-- Wrapper equipping an `AbsoluteGaloisGroup K`-module `M` with the pulled-back
`AbsoluteGaloisGroup E`-action `g • ⟨m⟩ := ⟨absoluteGaloisGroupMap τ g • m⟩` along a
separable-closure embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure E`. -/
@[ext] structure GaloisPullback {K E : Type*} [Field K] [Field E] [Algebra K E]
    (_τ : SeparableClosure K →ₐ[K] SeparableClosure E) (M : Type*) where
  /-- Constructor wrapping an element of `M`. -/
  ofBase ::
  /-- Underlying element of `M`. -/
  toBase : M
namespace GaloisPullback
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  (τ : SeparableClosure K →ₐ[K] SeparableClosure E) (M : Type*)
/-- Additive commutative group structure on `GaloisPullback τ M` transported from `M`. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (GaloisPullback τ M) where
  zero := ⟨0⟩; add a b := ⟨a.1 + b.1⟩; neg a := ⟨-a.1⟩; sub a b := ⟨a.1 - b.1⟩
  nsmul n a := ⟨n • a.1⟩; zsmul z a := ⟨z • a.1⟩
  add_assoc _ _ _ := congrArg ofBase (add_assoc ..); zero_add _ := congrArg ofBase (zero_add _)
  add_zero _ := congrArg ofBase (add_zero _); neg_add_cancel _ := congrArg ofBase (neg_add_cancel _)
  add_comm _ _ := congrArg ofBase (add_comm ..); nsmul_zero _ := congrArg ofBase (zero_smul ℕ _)
  sub_eq_add_neg _ _ := congrArg ofBase (sub_eq_add_neg ..)
  nsmul_succ n _ := congrArg ofBase (succ_nsmul _ n)
  zsmul_zero' _ := congrArg ofBase (zero_smul ℤ _)
  zsmul_succ' n _ := congrArg ofBase (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congrArg ofBase (SubNegMonoid.zsmul_neg' n _)
/-- Scalar `R`-module structure on `GaloisPullback τ M` transported from `M`. -/
instance instModule {R : Type*} [Semiring R] [AddCommGroup M] [Module R M] :
    Module R (GaloisPullback τ M) where
  smul r a := ⟨r • a.1⟩; one_smul _ := congrArg ofBase (one_smul R _)
  mul_smul r s _ := congrArg ofBase (mul_smul r s _); smul_zero r := congrArg ofBase (smul_zero r)
  smul_add r _ _ := congrArg ofBase (smul_add r ..); zero_smul _ := congrArg ofBase (zero_smul R _)
  add_smul r s _ := congrArg ofBase (add_smul r s _)
/-- Induced topology on `GaloisPullback τ M` pulled back along `toBase`. -/
instance instTopologicalSpace [TopologicalSpace M] : TopologicalSpace (GaloisPullback τ M) :=
  TopologicalSpace.induced toBase inferInstance
/-- Additive equivalence `M ≃+ GaloisPullback τ M`. -/
@[expose] def baseEquiv [AddCommGroup M] : M ≃+ GaloisPullback τ M :=
  { toFun := ofBase, invFun := toBase, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl }
/-- Evaluation of `baseEquiv`. -/
@[simp] theorem baseEquiv_apply [AddCommGroup M] (m : M) : baseEquiv τ M m = ofBase m := rfl
/-- Evaluation of `(baseEquiv τ M).symm`. -/
@[simp] theorem baseEquiv_symm_apply [AddCommGroup M] (a : GaloisPullback τ M) :
    (baseEquiv τ M).symm a = a.toBase := rfl
/-- Continuity of the wrapper map `ofBase : M → GaloisPullback τ M`. -/
theorem continuous_ofBase [TopologicalSpace M] : Continuous (ofBase (_τ := τ) (M := M)) :=
  continuous_induced_rng.mpr continuous_id
/-- Continuity of `(baseEquiv τ M).toAddMonoidHom`. -/
theorem continuous_baseEquiv [AddCommGroup M] [TopologicalSpace M] :
    Continuous (baseEquiv τ M).toAddMonoidHom := continuous_ofBase τ M
/-- Continuity of the unwrapper map `toBase : GaloisPullback τ M → M`. -/
theorem continuous_toBase [TopologicalSpace M] : Continuous (toBase (_τ := τ) (M := M)) :=
  continuous_induced_dom
/-- Topological additive group structure on `GaloisPullback τ M`. -/
instance instIsTopologicalAddGroup [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] :
    IsTopologicalAddGroup (GaloisPullback τ M) where
  continuous_add := continuous_induced_rng.mpr
    ((continuous_induced_dom.comp continuous_fst).add (continuous_induced_dom.comp continuous_snd))
  continuous_neg := continuous_induced_rng.mpr continuous_induced_dom.neg
/-- Discrete topology on `GaloisPullback τ M` when `M` is discrete. -/
instance instDiscreteTopology [TopologicalSpace M] [DiscreteTopology M] :
    DiscreteTopology (GaloisPullback τ M) :=
  discreteTopology_iff_isOpen_singleton.mpr fun a ↦
    ⟨{a.toBase}, isOpen_discrete _, by ext b; simp [GaloisPullback.ext_iff]⟩
/-- `T1Space` structure on `GaloisPullback τ M` when `M` is `T1`. -/
instance instT1Space [TopologicalSpace M] [T1Space M] : T1Space (GaloisPullback τ M) :=
  t1Space_of_injective_of_continuous (fun _ _ h ↦ GaloisPullback.ext h) (continuous_toBase τ M)
/-- Finiteness of `GaloisPullback τ M` when `M` is finite. -/
instance instFinite [Finite M] : Finite (GaloisPullback τ M) :=
  Finite.of_equiv M ⟨ofBase, toBase, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Continuity of scalar multiplication by fixed `r : R` on `GaloisPullback τ M`. -/
instance instContinuousConstSMul {R : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [ContinuousConstSMul R M] : ContinuousConstSMul R (GaloisPullback τ M) :=
  ⟨fun r ↦ continuous_induced_rng.mpr ((continuous_const_smul r).comp continuous_induced_dom)⟩
/-- Pulled-back `AbsoluteGaloisGroup E`-action on `GaloisPullback τ M`. -/
instance instDistribMulAction [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M] :
    DistribMulAction (AbsoluteGaloisGroup E) (GaloisPullback τ M) where
  smul g a := ⟨absoluteGaloisGroupMap τ g • a.1⟩
  one_smul a := GaloisPullback.ext <| by change absoluteGaloisGroupMap τ 1 • a.1 = a.1; simp
  mul_smul g₁ g₂ a := GaloisPullback.ext <| by
    change absoluteGaloisGroupMap τ (g₁ * g₂) • a.1 =
      absoluteGaloisGroupMap τ g₁ • (absoluteGaloisGroupMap τ g₂ • a.1)
    rw [map_mul, mul_smul]
  smul_zero g := GaloisPullback.ext (smul_zero (absoluteGaloisGroupMap τ g))
  smul_add g a b := GaloisPullback.ext (smul_add (absoluteGaloisGroupMap τ g) a.1 b.1)
/-- Commutativity of the pulled-back Galois action with `R`-scalar multiplication. -/
instance instSMulCommClass {R : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [SMulCommClass (AbsoluteGaloisGroup K) R M] :
    SMulCommClass (AbsoluteGaloisGroup E) R (GaloisPullback τ M) :=
  ⟨fun g r a ↦ GaloisPullback.ext (smul_comm (absoluteGaloisGroupMap τ g) r a.1)⟩
/-- Continuity of the pulled-back `AbsoluteGaloisGroup E`-action on `GaloisPullback τ M`. -/
instance instContinuousSMul [AddCommGroup M] [TopologicalSpace M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M] :
    ContinuousSMul (AbsoluteGaloisGroup E) (GaloisPullback τ M) :=
  ⟨continuous_induced_rng.mpr (((absoluteGaloisGroupMap τ).continuous.comp continuous_fst).smul
    (continuous_induced_dom.comp continuous_snd))⟩
/-- `AbsoluteGaloisGroup E`-equivariance of `(baseEquiv τ M).toAddMonoidHom`. -/
theorem baseEquiv_smul [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    (g : AbsoluteGaloisGroup E) (m : M) :
    (baseEquiv τ M).toAddMonoidHom (absoluteGaloisGroupMap τ g • m) =
      g • (baseEquiv τ M).toAddMonoidHom m := rfl
/-- Action of `AbsoluteGaloisGroup E` on `GaloisPullback τ M` read through `toBase`. -/
@[simp] theorem toBase_smul [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    (g : AbsoluteGaloisGroup E) (a : GaloisPullback τ M) :
    (g • a).toBase = absoluteGaloisGroupMap τ g • a.toBase := rfl
/-- Action of `AbsoluteGaloisGroup E` on `ofBase m`. -/
@[simp] theorem smul_ofBase [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    (g : AbsoluteGaloisGroup E) (m : M) :
    g • ofBase (_τ := τ) m = ofBase (absoluteGaloisGroupMap τ g • m) := rfl
end GaloisPullback

/-! ### 2. Localization, conjugation compatibility, and embedding independence -/
section FieldExtensionLocalization
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
/-- Localization map `H¹(G_K, M) →+ H¹(G_E, GaloisPullback τ M)` along any `K`-embedding
`τ : SeparableClosure K →ₐ[K] SeparableClosure E`. -/
def galoisLocalMap (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure E) :
    ContCohomology.H1 (AbsoluteGaloisGroup K) M →+
      ContCohomology.H1 (AbsoluteGaloisGroup E) (GaloisPullback τ M) :=
  ContCohomology.explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup E)
    (GaloisPullback τ M) (absoluteGaloisGroupMap τ) (GaloisPullback.baseEquiv τ M).toAddMonoidHom
    (GaloisPullback.continuous_baseEquiv τ M) (GaloisPullback.baseEquiv_smul τ M)
/-- Definitional expansion of `galoisLocalMap`. -/
theorem galoisLocalMap_def (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] (τ : SeparableClosure K →ₐ[K] SeparableClosure E) :
    galoisLocalMap M τ = ContCohomology.explicitMap1 (AbsoluteGaloisGroup K) M
      (AbsoluteGaloisGroup E) (GaloisPullback τ M) (absoluteGaloisGroupMap τ)
      (GaloisPullback.baseEquiv τ M).toAddMonoidHom (GaloisPullback.continuous_baseEquiv τ M)
      (GaloisPullback.baseEquiv_smul τ M) := by rfl
section Conjugation
variable {M : Type*} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
/-- Semilinear additive equivalence `GaloisPullback τ M ≃+ GaloisPullback (τ.comp σ) M` sending
`a ↦ ⟨σ⁻¹ • a.1⟩`. -/
def conjGaloisPullbackEquiv (τ : SeparableClosure K →ₐ[K] SeparableClosure E)
    (σ : AbsoluteGaloisGroup K) : GaloisPullback τ M ≃+ GaloisPullback (τ.comp σ) M :=
  { toFun a := ⟨σ⁻¹ • a.1⟩, invFun a := ⟨σ • a.1⟩,
    left_inv a := GaloisPullback.ext (smul_inv_smul σ a.1),
    right_inv a := GaloisPullback.ext (inv_smul_smul σ a.1),
    map_add' a b := GaloisPullback.ext (smul_add σ⁻¹ a.1 b.1) }
/-- `AbsoluteGaloisGroup E`-equivariance of `conjGaloisPullbackEquiv`. -/
theorem conjGaloisPullbackEquiv_smul (τ : SeparableClosure K →ₐ[K] SeparableClosure E)
    (σ : AbsoluteGaloisGroup K) (g : AbsoluteGaloisGroup E) (a : GaloisPullback τ M) :
    conjGaloisPullbackEquiv τ σ (g • a) = g • conjGaloisPullbackEquiv τ σ a :=
  GaloisPullback.ext <| by
    change σ⁻¹ • (absoluteGaloisGroupMap τ g • a.1) =
      absoluteGaloisGroupMap (τ.comp σ) g • (σ⁻¹ • a.1)
    rw [absoluteGaloisGroupMap_comp τ σ g, ← mul_smul, ← mul_smul, mul_inv_cancel_right]
variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
/-- Induced `H¹` equivalence
`H¹(G_E, GaloisPullback τ M) ≃+ H¹(G_E, GaloisPullback (τ.comp σ) M)`. -/
def conjGaloisPullbackH1Equiv (τ : SeparableClosure K →ₐ[K] SeparableClosure E)
    (σ : AbsoluteGaloisGroup K) :
    ContCohomology.H1 (AbsoluteGaloisGroup E) (GaloisPullback τ M) ≃+
      ContCohomology.H1 (AbsoluteGaloisGroup E) (GaloisPullback (τ.comp σ) M) :=
  ContCohomology.explicitMap1Equiv (AbsoluteGaloisGroup E) (GaloisPullback τ M)
    (AbsoluteGaloisGroup E) (GaloisPullback (τ.comp σ) M)
    (ContinuousMulEquiv.refl (AbsoluteGaloisGroup E)) (conjGaloisPullbackEquiv τ σ)
    (continuous_induced_rng.mpr ((continuous_const_smul σ⁻¹).comp continuous_induced_dom))
    (continuous_induced_rng.mpr ((continuous_const_smul σ).comp continuous_induced_dom))
    (show ∀ (h : AbsoluteGaloisGroup E) (m : GaloisPullback τ M),
      conjGaloisPullbackEquiv τ σ ((ContinuousMulEquiv.refl _) h • m) =
        h • conjGaloisPullbackEquiv τ σ m from conjGaloisPullbackEquiv_smul τ σ)
/-- **Conjugation compatibility of `galoisLocalMap`.** -/
theorem conjGaloisPullbackH1Equiv_galoisLocalMap (τ : SeparableClosure K →ₐ[K] SeparableClosure E)
    (σ : AbsoluteGaloisGroup K) (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) :
    conjGaloisPullbackH1Equiv τ σ (galoisLocalMap M τ c) = galoisLocalMap M (τ.comp σ) c := by
  have hconj := ContCohomology.explicitMap1_eq_of_conj (AbsoluteGaloisGroup K) M
    (AbsoluteGaloisGroup E) (GaloisPullback (τ.comp σ) M)
    (absoluteGaloisGroupMap (τ.comp σ)) (absoluteGaloisGroupMap τ)
    (GaloisPullback.baseEquiv (τ.comp σ) M).toAddMonoidHom
    ((conjGaloisPullbackEquiv τ σ).toAddMonoidHom.comp
      (GaloisPullback.baseEquiv τ M).toAddMonoidHom)
    (GaloisPullback.continuous_baseEquiv (τ.comp σ) M)
    (GaloisPullback.baseEquiv_smul (τ.comp σ) M) σ⁻¹
    (fun h ↦ by
      rw [absoluteGaloisGroupMap_comp τ σ h, inv_inv]
      simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]) (fun _ ↦ rfl)
  have hcont : Continuous (conjGaloisPullbackEquiv (M := M) τ σ).toAddMonoidHom :=
    continuous_induced_rng.mpr ((continuous_const_smul σ⁻¹).comp continuous_induced_dom)
  rw [conjGaloisPullbackH1Equiv, ContCohomology.explicitMap1Equiv_apply, galoisLocalMap_def,
    galoisLocalMap_def]
  refine (DFunLike.congr_fun (ContCohomology.explicitMap1_comp (AbsoluteGaloisGroup K) M
    (AbsoluteGaloisGroup E) (GaloisPullback τ M) (absoluteGaloisGroupMap τ)
    (GaloisPullback.baseEquiv τ M).toAddMonoidHom (GaloisPullback.continuous_baseEquiv τ M)
    (GaloisPullback.baseEquiv_smul τ M) (AbsoluteGaloisGroup E) (GaloisPullback (τ.comp σ) M)
    (ContinuousMulEquiv.refl (AbsoluteGaloisGroup E)) (conjGaloisPullbackEquiv τ σ).toAddMonoidHom
    hcont (show ∀ (h : AbsoluteGaloisGroup E) (m : GaloisPullback τ M),
      (conjGaloisPullbackEquiv τ σ).toAddMonoidHom ((ContinuousMulEquiv.refl _) h • m) =
        h • (conjGaloisPullbackEquiv τ σ).toAddMonoidHom m
      from conjGaloisPullbackEquiv_smul τ σ)).symm c).trans ?_
  exact (DFunLike.congr_fun (ContCohomology.explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl) rfl) c).trans (DFunLike.congr_fun hconj c)
/-- **Embedding independence of local vanishing** across any extension `E/K`. -/
theorem galoisLocalMap_eq_zero_iff (τ₁ τ₂ : SeparableClosure K →ₐ[K] SeparableClosure E)
    (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) :
    galoisLocalMap M τ₁ c = 0 ↔ galoisLocalMap M τ₂ c = 0 := by
  obtain ⟨σ, rfl⟩ := τ₁.exists_comp_eq_of_normal τ₂
  rw [← conjGaloisPullbackH1Equiv_galoisLocalMap τ₁ σ c]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ (conjGaloisPullbackH1Equiv (M := M) τ₁ σ).injective
      (h.trans (map_zero (conjGaloisPullbackH1Equiv (M := M) τ₁ σ)).symm)⟩
end Conjugation
end FieldExtensionLocalization
private theorem explicitMap1_eq_zero_iff_explicitRes1_eq_zero_of_surj
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction H N] [ContinuousSMul H N]
    {S : Subgroup G} {φ : H →ₜ* G} (hmem : ∀ h : H, φ h ∈ S)
    (hsurj : ∀ s : S, ∃ h : H, φ h = s.1) {f : M →+ N} (hf : Function.Bijective f)
    (hcont : Continuous f) (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    {c : ContCohomology.H1 G M} :
    ContCohomology.explicitMap1 G M H N φ f hcont hequiv c = 0 ↔
      ContCohomology.explicitRes1 G M S c = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [ContCohomology.explicitRes1_eq_explicitMap1, ContCohomology.explicitMap1_mk,
    ContCohomology.explicitMap1_mk, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
  simp only [ContCohomology.mem_B1_iff, groupCohomology.IsCoboundary₁,
    ContCohomology.cocyclesMap1_apply]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨f m, fun h ↦ ?_⟩⟩
  · obtain ⟨m, rfl⟩ := hf.2 n; refine ⟨m, fun s ↦ hf.1 ?_⟩
    obtain ⟨h, hh⟩ := hsurj s; have h1 := hn h; have h3 := hequiv h m; simp only [hh] at h1 h3
    simp only [Subgroup.smul_def, AddMonoidHom.id_apply, ContinuousMonoidHom.subgroupSubtype_apply]
    rw [map_sub, h3, h1]
  · have h1 := hm ⟨φ h, hmem h⟩; have h3 := hequiv h m
    simp only [Subgroup.smul_def, AddMonoidHom.id_apply,
      ContinuousMonoidHom.subgroupSubtype_apply] at h1
    rw [← h3, ← map_sub]; exact congrArg f h1
private theorem mem_unramifiedLocalExplicitH1_galoisLocalMap_iff_of_embeddings
    {K F : Type*} [Field K] [Field F] [Algebra K F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (τ₁ τ₂ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) :
    galoisLocalMap M τ₁ c ∈ unramifiedLocalExplicitH1 F (GaloisPullback τ₁ M) ↔
      galoisLocalMap M τ₂ c ∈ unramifiedLocalExplicitH1 F (GaloisPullback τ₂ M) := by
  rw [mem_unramifiedLocalExplicitH1_iff, mem_unramifiedLocalExplicitH1_iff]
  obtain ⟨σ, rfl⟩ := τ₁.exists_comp_eq_of_normal τ₂
  rw [← conjGaloisPullbackH1Equiv_galoisLocalMap τ₁ σ c]
  let I := sepClosureInertiaSubgroup F
  let eI := ContCohomology.explicitMap1Equiv I (GaloisPullback τ₁ M) I
    (GaloisPullback (τ₁.comp σ) M) (ContinuousMulEquiv.refl I) (conjGaloisPullbackEquiv τ₁ σ)
    (continuous_induced_rng.mpr ((continuous_const_smul σ⁻¹).comp continuous_induced_dom))
    (continuous_induced_rng.mpr ((continuous_const_smul σ).comp continuous_induced_dom))
    (show ∀ (h : I) (m : GaloisPullback τ₁ M),
      conjGaloisPullbackEquiv τ₁ σ ((ContinuousMulEquiv.refl I) h • m) =
        h • conjGaloisPullbackEquiv τ₁ σ m from fun h m ↦ conjGaloisPullbackEquiv_smul τ₁ σ h.1 m)
  have hcomm : ∀ y, ContCohomology.explicitRes1 (AbsoluteGaloisGroup F)
      (GaloisPullback (τ₁.comp σ) M) I (conjGaloisPullbackH1Equiv τ₁ σ y) =
      eI (ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) (GaloisPullback τ₁ M) I y) := by
    intro y; dsimp only [eI]
    rw [ContCohomology.explicitRes1_eq_explicitMap1, ContCohomology.explicitRes1_eq_explicitMap1,
      conjGaloisPullbackH1Equiv, ContCohomology.explicitMap1Equiv_apply,
      ContCohomology.explicitMap1Equiv_apply]
    apply ContCohomology.explicitMap1_explicitMap1_of_comp_eq
    · exact ContinuousMonoidHom.ext fun _ ↦ rfl
    · exact AddMonoidHom.ext fun _ ↦ rfl
  rw [hcomm]; exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eI.injective (h.trans (map_zero eI).symm)⟩
section LocalInertiaIndependence
variable {K : Type*} [Field K] [NumberField K] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M]
/-- Restricting `galoisLocalMap M τ c` to `sepClosureInertiaSubgroup (v.adicCompletion K)` vanishes
if and only if restricting `c` directly to `localInertiaSubgroup v τ ≤ G_K` vanishes. -/
theorem mem_unramifiedLocalExplicitH1_galoisLocalMap_iff (v : HeightOneSpectrum (𝓞 K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) :
    galoisLocalMap M τ c ∈
        unramifiedLocalExplicitH1 (v.adicCompletion K) (GaloisPullback τ M) ↔
      ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M (localInertiaSubgroup v τ) c = 0 := by
  rw [mem_unramifiedLocalExplicitH1_iff]
  have hsmul : ∀ (h : sepClosureInertiaSubgroup (v.adicCompletion K)) (m : M),
      (GaloisPullback.baseEquiv τ M).toAddMonoidHom
          (((absoluteGaloisGroupMap τ).comp (ContinuousMonoidHom.subgroupSubtype _)) h • m) =
        h • (GaloisPullback.baseEquiv τ M).toAddMonoidHom m :=
    fun h m ↦ GaloisPullback.baseEquiv_smul τ M h.1 m
  have hcomp : ContCohomology.explicitRes1 (AbsoluteGaloisGroup (v.adicCompletion K))
      (GaloisPullback τ M) (sepClosureInertiaSubgroup (v.adicCompletion K))
      (galoisLocalMap M τ c) =
      ContCohomology.explicitMap1 (AbsoluteGaloisGroup K) M
        (sepClosureInertiaSubgroup (v.adicCompletion K)) (GaloisPullback τ M)
        ((absoluteGaloisGroupMap τ).comp (ContinuousMonoidHom.subgroupSubtype _))
        (GaloisPullback.baseEquiv τ M).toAddMonoidHom (GaloisPullback.continuous_baseEquiv τ M)
        hsmul c := by
    rw [ContCohomology.explicitRes1_eq_explicitMap1, galoisLocalMap_def]
    refine (DFunLike.congr_fun (ContCohomology.explicitMap1_comp (AbsoluteGaloisGroup K) M
      (AbsoluteGaloisGroup (v.adicCompletion K)) (GaloisPullback τ M) _ _ _ _
      (sepClosureInertiaSubgroup (v.adicCompletion K)) (GaloisPullback τ M) _ _ _ _).symm c).trans
      (DFunLike.congr_fun (ContCohomology.explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl
        (AddMonoidHom.id_comp _)) c)
  rw [hcomp]
  exact explicitMap1_eq_zero_iff_explicitRes1_eq_zero_of_surj (S := localInertiaSubgroup v τ)
    (fun h ↦ mem_localInertiaSubgroup_iff.mpr ⟨h.1, h.2, rfl⟩)
    (fun s ↦ let ⟨g, hg, hEq⟩ := mem_localInertiaSubgroup_iff.mp s.2; ⟨⟨g, hg⟩, hEq⟩)
    (GaloisPullback.baseEquiv τ M).bijective (GaloisPullback.continuous_baseEquiv τ M) hsmul
/-- **Embedding independence of local inertia vanishing** on `H¹(G_K, M)`. -/
theorem explicitRes1_localInertiaSubgroup_eq_zero_iff (v : HeightOneSpectrum (𝓞 K))
    (τ₁ τ₂ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) :
    ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M (localInertiaSubgroup v τ₁) c = 0 ↔
      ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M (localInertiaSubgroup v τ₂) c = 0 := by
  rw [← mem_unramifiedLocalExplicitH1_galoisLocalMap_iff v τ₁,
    ← mem_unramifiedLocalExplicitH1_galoisLocalMap_iff v τ₂]
  exact mem_unramifiedLocalExplicitH1_galoisLocalMap_iff_of_embeddings τ₁ τ₂ c
end LocalInertiaIndependence

/-! ### 3. Global unramified-outside-`S`, Tate–Shafarevich, and Selmer subgroups -/

section GlobalSubgroupDefs
variable (K : Type*) [Field K] [NumberField K]
/-- Local completion field family indexed by all finite and archimedean places of `K`. -/
@[expose] def placeCompletion : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K → Type _
  | .inl v => v.adicCompletion K | .inr w => w.Completion
/-- Field structure on each local completion `placeCompletion K i`. -/
instance instFieldPlaceCompletion : ∀ i, Field (placeCompletion K i)
  | .inl v => (inferInstance : Field (v.adicCompletion K))
  | .inr w => (inferInstance : Field w.Completion)
/-- `K`-algebra structure on each local completion `placeCompletion K i`. -/
instance instAlgebraPlaceCompletion : ∀ i, Algebra K (placeCompletion K i)
  | .inl v => (inferInstance : Algebra K (v.adicCompletion K))
  | .inr w => (inferInstance : Algebra K w.Completion)
/-- Local absolute Galois group family indexed by all finite and archimedean places of `K`. -/
abbrev placeLocalGroup (i : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K) : Type _ :=
  AbsoluteGaloisGroup (placeCompletion K i)
section UnramifiedAndShaDefs
variable (S : Set (HeightOneSpectrum (𝓞 K))) (M : Type*) [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M]
/-- **Global cohomology unramified outside `S`** (`H¹_S(K, M)`). -/
def unramifiedOutsideExplicitH1 : AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup K) M) :=
  ⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
      (ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M (localInertiaSubgroup v τ)).ker
/-- Definitional expansion of `unramifiedOutsideExplicitH1`. -/
theorem unramifiedOutsideExplicitH1_def : unramifiedOutsideExplicitH1 K S M =
    ⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S)
      (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
        (ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M
          (localInertiaSubgroup v τ)).ker := by rfl
/-- **Global Tate–Shafarevich group** `Sha¹(K, M)`: classes vanishing locally at every place. -/
def tateShafarevichExplicitH1 : AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup K) M) :=
  (⨅ (v : HeightOneSpectrum (𝓞 K))
      (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
        (galoisLocalMap M τ).ker) ⊓
    (⨅ (w : InfinitePlace K) (τ : SeparableClosure K →ₐ[K] SeparableClosure w.Completion),
      (galoisLocalMap M τ).ker)
/-- Definitional expansion of `tateShafarevichExplicitH1`. -/
theorem tateShafarevichExplicitH1_def : tateShafarevichExplicitH1 K M =
    (⨅ (v : HeightOneSpectrum (𝓞 K))
        (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
          (galoisLocalMap M τ).ker) ⊓
      (⨅ (w : InfinitePlace K) (τ : SeparableClosure K →ₐ[K] SeparableClosure w.Completion),
        (galoisLocalMap M τ).ker) := by rfl
end UnramifiedAndShaDefs
end GlobalSubgroupDefs
/-- Combined family of local separable-closure embeddings across finite and archimedean places. -/
@[expose] def placeLocalEmb {K : Type*} [Field K] [NumberField K]
    (τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τi : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
    ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (placeCompletion K i)
  | .inl v => τf v | .inr w => τi w
/-- Local pulled-back coefficient module family indexed by all places of `K`. -/
abbrev placeLocalCoeff {K : Type*} [Field K] [NumberField K]
    (τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τi : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    (M : Type*) (i : HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K) : Type _ :=
  GaloisPullback (placeLocalEmb τf τi i) M
section GlobalSubgroupAPI
variable {K : Type*} [Field K] [NumberField K] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M]
/-- Membership in `unramifiedOutsideExplicitH1 K S M` is inertia vanishing outside `S`. -/
@[simp, grind =] theorem mem_unramifiedOutsideExplicitH1_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M} :
    c ∈ unramifiedOutsideExplicitH1 K S M ↔
      ∀ v ∉ S, ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M
          (localInertiaSubgroup v τ) c = 0 := by
  simp only [unramifiedOutsideExplicitH1, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
/-- Characterization of `unramifiedOutsideExplicitH1 K S M` using one embedding per place. -/
theorem mem_unramifiedOutsideExplicitH1_iff_of_embeddings
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {S : Set (HeightOneSpectrum (𝓞 K))} {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M} :
    c ∈ unramifiedOutsideExplicitH1 K S M ↔
      ∀ v ∉ S, galoisLocalMap M (τ v) c ∈
        unramifiedLocalExplicitH1 (v.adicCompletion K) (GaloisPullback (τ v) M) := by
  rw [mem_unramifiedOutsideExplicitH1_iff]; refine forall₂_congr fun v _ ↦ ?_
  rw [mem_unramifiedLocalExplicitH1_galoisLocalMap_iff]
  exact ⟨fun h ↦ h (τ v), fun h τ' ↦ (explicitRes1_localInertiaSubgroup_eq_zero_iff v _ τ' c).mp h⟩
/-- Monotonicity of `unramifiedOutsideExplicitH1` in the ramification set `S`. -/
theorem unramifiedOutsideExplicitH1_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T) :
    unramifiedOutsideExplicitH1 K S M ≤ unramifiedOutsideExplicitH1 K T M := fun _ hc ↦
  mem_unramifiedOutsideExplicitH1_iff.mpr fun v hv ↦
    mem_unramifiedOutsideExplicitH1_iff.mp hc v (fun hvS ↦ hv (hST hvS))
/-- Membership in `tateShafarevichExplicitH1 K M` is local vanishing at all places. -/
@[simp, grind =] theorem mem_tateShafarevichExplicitH1_iff
    {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M} :
    c ∈ tateShafarevichExplicitH1 K M ↔
      (∀ (v : HeightOneSpectrum (𝓞 K))
        (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
          galoisLocalMap M τ c = 0) ∧
      (∀ (w : InfinitePlace K) (τ : SeparableClosure K →ₐ[K] SeparableClosure w.Completion),
        galoisLocalMap M τ c = 0) := by
  simp only [tateShafarevichExplicitH1, AddSubgroup.mem_inf, AddSubgroup.mem_iInf,
    AddMonoidHom.mem_ker]
/-- Characterization of `tateShafarevichExplicitH1 K M` using one chosen embedding per place. -/
theorem mem_tateShafarevichExplicitH1_iff_of_embeddings
    (τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τi : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M} :
    c ∈ tateShafarevichExplicitH1 K M ↔
      (∀ v, galoisLocalMap M (τf v) c = 0) ∧ (∀ w, galoisLocalMap M (τi w) c = 0) := by
  rw [mem_tateShafarevichExplicitH1_iff]
  exact and_congr
    (forall_congr' fun v ↦ ⟨fun h ↦ h (τf v), fun h τ' ↦ (galoisLocalMap_eq_zero_iff _ τ' c).mp h⟩)
    (forall_congr' fun w ↦ ⟨fun h ↦ h (τi w), fun h τ' ↦ (galoisLocalMap_eq_zero_iff _ τ' c).mp h⟩)
section GlobalSelmerSubgroup
variable (τf : ∀ v : HeightOneSpectrum (𝓞 K),
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
  (τi : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
  (Lf : ∀ v : HeightOneSpectrum (𝓞 K),
    AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup (v.adicCompletion K))
      (GaloisPullback (τf v) M)))
  (Li : ∀ w : InfinitePlace K,
    AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup w.Completion) (GaloisPullback (τi w) M)))
/-- Global `ContCohomology.SelmerStructure` across all finite and archimedean places of `K`. -/
def globalSelmerStructure : ContCohomology.SelmerStructure (AbsoluteGaloisGroup K) M
    (placeLocalGroup K) (placeLocalCoeff τf τi M) where
  groupHom i := absoluteGaloisGroupMap (placeLocalEmb τf τi i)
  coeffHom i := (GaloisPullback.baseEquiv (placeLocalEmb τf τi i) M).toAddMonoidHom
  continuous_coeffHom i := GaloisPullback.continuous_baseEquiv (placeLocalEmb τf τi i) M
  coeffHom_smul i := GaloisPullback.baseEquiv_smul (placeLocalEmb τf τi i) M
  localCondition | .inl v => Lf v | .inr w => Li w
/-- **Global arithmetic Selmer group** `Sel_L(K, M) ≤ H¹(G_K, M)`. -/
def globalSelmerExplicitH1 : AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup K) M) :=
  (globalSelmerStructure τf τi Lf Li).selmerGroup
/-- Definitional expansion of `globalSelmerExplicitH1`. -/
theorem globalSelmerExplicitH1_def :
    globalSelmerExplicitH1 τf τi Lf Li = (globalSelmerStructure τf τi Lf Li).selmerGroup := by rfl
/-- Membership in `globalSelmerExplicitH1` is local membership at every place of `K`. -/
@[simp, grind =] theorem mem_globalSelmerExplicitH1_iff
    {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M} :
    c ∈ globalSelmerExplicitH1 τf τi Lf Li ↔
      (∀ v, galoisLocalMap M (τf v) c ∈ Lf v) ∧ (∀ w, galoisLocalMap M (τi w) c ∈ Li w) := by
  rw [globalSelmerExplicitH1_def, (globalSelmerStructure τf τi Lf Li).mem_selmerGroup_iff,
    Sum.forall]
  refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun w ↦ ?_)
  · rw [(globalSelmerStructure τf τi Lf Li).localization_eq_explicitMap1 (.inl v),
      galoisLocalMap_def]; rfl
  · rw [(globalSelmerStructure τf τi Lf Li).localization_eq_explicitMap1 (.inr w),
      galoisLocalMap_def]; rfl
/-- Every global Tate–Shafarevich class belongs to every global Selmer group. -/
theorem tateShafarevichExplicitH1_le_globalSelmerExplicitH1 :
    tateShafarevichExplicitH1 K M ≤ globalSelmerExplicitH1 τf τi Lf Li := fun _ hc ↦ by
  obtain ⟨hf, hi⟩ := (mem_tateShafarevichExplicitH1_iff_of_embeddings τf τi).mp hc
  exact (mem_globalSelmerExplicitH1_iff τf τi Lf Li).mpr
    ⟨fun v ↦ by rw [hf v]; exact (Lf v).zero_mem, fun w ↦ by rw [hi w]; exact (Li w).zero_mem⟩
/-- If `Lf v ≤ unramifiedLocalExplicitH1` for all `v ∉ S`, then `Sel_L(K, M) ≤ H¹_S(K, M)`. -/
theorem globalSelmerExplicitH1_le_unramifiedOutsideExplicitH1 {S : Set (HeightOneSpectrum (𝓞 K))}
    (hunr : ∀ v ∉ S,
      Lf v ≤ unramifiedLocalExplicitH1 (v.adicCompletion K) (GaloisPullback (τf v) M)) :
    globalSelmerExplicitH1 τf τi Lf Li ≤ unramifiedOutsideExplicitH1 K S M := fun _ hc ↦
  (mem_unramifiedOutsideExplicitH1_iff_of_embeddings τf).mpr fun v hv ↦
    hunr v hv (((mem_globalSelmerExplicitH1_iff τf τi Lf Li).mp hc).1 v)
end GlobalSelmerSubgroup
end GlobalSubgroupAPI

/-! ### 4. Inflation isomorphism and unconditional finiteness -/

section InflationAndFiniteness
variable {K : Type*} [Field K] [NumberField K]
/-- If a `T1` `G_K`-module `M` has trivial inertia action outside `S`, then `N_{K, S}` acts
trivially on `M`. -/
theorem smul_eq_self_of_mem_unramifiedOutsideNormalKernel {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [T1Space M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] {S : Set (HeightOneSpectrum (𝓞 K))}
    (hunr : ∀ v ∉ S, ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ g ∈ localInertiaSubgroup v τ, ∀ m : M, g • m = m)
    {g : AbsoluteGaloisGroup K} (hg : g ∈ unramifiedOutsideNormalKernel K S) (m : M) :
    g • m = m := by
  let H : Subgroup (AbsoluteGaloisGroup K) :=
    ⨅ x : M, MulAction.stabilizer (AbsoluteGaloisGroup K) x
  have : H.Normal := ⟨fun n hn γ ↦ Subgroup.mem_iInf.mpr fun x ↦ by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
      MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hn (γ⁻¹ • x)), smul_inv_smul]⟩
  have hHclosed : IsClosed (H : Set (AbsoluteGaloisGroup K)) :=
    (show (H : Set (AbsoluteGaloisGroup K)) = ⋂ x : M, (fun γ ↦ γ • x) ⁻¹' {x} by ext; simp [H]) ▸
      isClosed_iInter fun _ ↦ isClosed_singleton.preimage (continuous_id.smul continuous_const)
  exact Subgroup.mem_iInf.mp ((unramifiedOutsideNormalKernel_le_iff K S hHclosed).mpr
    (fun v hv τ γ hγ ↦ Subgroup.mem_iInf.mpr fun x ↦ hunr v hv τ γ hγ x) hg) m
/-- **Kernel characterization on unramified coefficients.** -/
theorem ker_explicitRes1_unramifiedOutsideNormalKernel_eq {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hunr : ∀ v ∉ S, ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ g ∈ localInertiaSubgroup v τ, ∀ m : M, g • m = m) :
    (ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M
      (unramifiedOutsideNormalKernel K S)).ker = unramifiedOutsideExplicitH1 K S M := by
  set N := unramifiedOutsideNormalKernel K S
  have hNtriv : ∀ (n : N) (m : M), n • m = m :=
    fun n m ↦ smul_eq_self_of_mem_unramifiedOutsideNormalKernel hunr n.2 m
  ext c; rw [AddMonoidHom.mem_ker, mem_unramifiedOutsideExplicitH1_iff]
  refine ⟨fun hc v hv τ ↦ ?_, fun hc ↦ ?_⟩
  · have h1 := (ContinuousMonoidHom.id (AbsoluteGaloisGroup K))
      |>.explicitRes1_explicitMap1_eq_zero_of_map_le (AddMonoidHom.id M) continuous_id
        (fun _ _ ↦ rfl) (by rintro _ ⟨g, hg, rfl⟩
                            exact localInertiaSubgroup_le_unramifiedOutsideNormalKernel K S hv τ hg)
        hc
    rwa [ContCohomology.explicitMap1_id (AbsoluteGaloisGroup K) M (fun _ _ ↦ rfl),
      AddMonoidHom.id_apply] at h1
  · induction c using QuotientAddGroup.induction_on with | _ z =>
    rw [ContCohomology.explicitRes1_mk, ContCohomology.H1pi_eq_zero_iff,
      ContCohomology.B1_eq_bot_of_smul_eq_self hNtriv, AddSubgroup.mem_bot]
    have hz := ContCohomology.mem_Z1_iff.mp z.2
    let H₀ : Subgroup (AbsoluteGaloisGroup K) :=
      { carrier := {g | g ∈ N ∧ (z : AbsoluteGaloisGroup K → M) g = 0}
        one_mem' := ⟨N.one_mem, ContCohomology.map_one_of_mem_Z1 z.2⟩
        mul_mem' := fun ⟨haN, ha0⟩ ⟨hbN, hb0⟩ ↦ ⟨N.mul_mem haN hbN, by
          rw [hz.2, smul_eq_self_of_mem_unramifiedOutsideNormalKernel hunr haN, hb0, ha0, add_zero]⟩
        inv_mem' := fun {a} ⟨haN, ha0⟩ ↦ ⟨N.inv_mem haN, by
          have hinv := hz.2 a a⁻¹
          rw [mul_inv_cancel, ContCohomology.map_one_of_mem_Z1 z.2, ha0, add_zero,
            smul_eq_self_of_mem_unramifiedOutsideNormalKernel hunr haN] at hinv
          exact hinv.symm⟩ }
    have : H₀.Normal := ⟨fun n ⟨hnN, hn0⟩ γ ↦ ⟨(inferInstance : N.Normal).conj_mem n hnN γ, by
      have h1 := hz.2 (γ * n) γ⁻¹; have h2 := hz.2 γ n; rw [hn0, smul_zero, zero_add] at h2
      have h3 : (γ * n) • z.1 γ⁻¹ = γ • z.1 γ⁻¹ := by
        rw [mul_smul, smul_eq_self_of_mem_unramifiedOutsideNormalKernel hunr hnN]
      rw [h1, h2, h3, ← hz.2 γ γ⁻¹, mul_inv_cancel, ContCohomology.map_one_of_mem_Z1 z.2]⟩⟩
    have hNle : N ≤ H₀ := (unramifiedOutsideNormalKernel_le_iff K S
      ((isClosed_unramifiedOutsideNormalKernel K S).inter (isClosed_singleton.preimage hz.1))).mpr
      fun v hv τ g hg ↦ ⟨localInertiaSubgroup_le_unramifiedOutsideNormalKernel K S hv τ hg, by
        have hres := hc v hv τ
        rw [ContCohomology.explicitRes1_mk, ContCohomology.H1pi_eq_zero_iff,
          ContCohomology.B1_eq_bot_of_smul_eq_self (fun x m ↦ hunr v hv τ x.1 x.2 m),
          AddSubgroup.mem_bot] at hres
        have hval := congrFun hres ⟨g, hg⟩
        rwa [ContCohomology.cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
          AddMonoidHom.id_apply] at hval⟩
    exact funext fun ⟨n, hn⟩ ↦ by
      rw [ContCohomology.cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
        AddMonoidHom.id_apply]; exact (hNle hn).2
/-- **Inflation isomorphism `H¹(G_{K, S}, M^{N_{K, S}}) ≃+ H¹_S(K, M)`** for discrete `M`
unramified outside `S`. -/
def unramifiedOutsideExplicitH1InflEquiv {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] {S : Set (HeightOneSpectrum (𝓞 K))}
    (hunr : ∀ v ∉ S, ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ g ∈ localInertiaSubgroup v τ, ∀ m : M, g • m = m) :
    ContCohomology.H1 (GaloisGroupUnramifiedOutside K S)
      (FixedPoints.addSubgroup (unramifiedOutsideNormalKernel K S) M) ≃+
        unramifiedOutsideExplicitH1 K S M := by
  let inf := ContCohomology.explicitInfl1 (AbsoluteGaloisGroup K) M
    (unramifiedOutsideNormalKernel K S)
  exact (AddEquiv.ofBijective inf.rangeRestrict
    ⟨fun _ _ h ↦ ContCohomology.explicitInfl1_injective (AbsoluteGaloisGroup K) M _
      (congrArg Subtype.val h), inf.rangeRestrict_surjective⟩).trans
    (AddEquiv.addSubgroupCongr ((ContCohomology.explicitInfRes_exact (AbsoluteGaloisGroup K) M _)
      |>.trans (ker_explicitRes1_unramifiedOutsideNormalKernel_eq hunr)))

private def zmodToAddCircle (n : ℕ) [NeZero n] : ZMod n →+ AddCircle (1 : ℚ) :=
  ZMod.lift n ⟨zmultiplesHom (AddCircle (1 : ℚ)) (((n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)), by
    rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), AddCircle.coe_period]⟩
private lemma zmodToAddCircle_injective (n : ℕ) [NeZero n] :
    Function.Injective (zmodToAddCircle n) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  have hval : z = ((z.val : ℤ) : ZMod n) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hval, zmodToAddCircle, ZMod.lift_coe, zmultiplesHom_apply, ← AddCircle.coe_zsmul,
    zsmul_eq_mul, Int.cast_natCast, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz; rw [zsmul_one] at hk
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmul : (z.val : ℚ) = (n : ℚ) * (k : ℚ) :=
    (inv_mul_cancel_right₀ hn0 _).symm.trans (by rw [← hk, mul_comm])
  have hdvd : n ∣ z.val := Int.natCast_dvd_natCast.mp ⟨k, by exact_mod_cast hmul⟩
  rw [← ZMod.natCast_zmod_val z, Nat.eq_zero_of_dvd_of_lt hdvd z.val_lt, Nat.cast_zero]
private lemma eq_zero_of_forall_addMonoidHom_zmod {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} (ha : ∀ ψ : A →+ ZMod (Nat.card A), ψ a = 0) : a = 0 := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_
  have hrange : ∀ x : A, χ x ∈ (zmodToAddCircle (Nat.card A)).range := fun x ↦ by
    have hx : Nat.card A • χ x = 0 := by
      obtain ⟨m, hm⟩ := addOrderOf_dvd_natCard (x := x)
      rw [← map_nsmul, hm, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero, map_zero]
    induction hχ : χ x using QuotientAddGroup.induction_on with | _ q =>
    rw [hχ, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hx
    obtain ⟨k, hk⟩ := hx; rw [zsmul_one] at hk
    have hn0 : (Nat.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hq : q = (k : ℚ) * (Nat.card A : ℚ)⁻¹ := mul_left_cancel₀ hn0 <| by
      rw [← hk, ← mul_assoc, mul_comm (Nat.card A : ℚ), mul_assoc, mul_inv_cancel₀ hn0, mul_one]
    exact ⟨(k : ZMod (Nat.card A)), by
      rw [zmodToAddCircle, ZMod.lift_coe, zmultiplesHom_apply, ← AddCircle.coe_zsmul,
        zsmul_eq_mul, hq]⟩
  let ψ : A →+ ZMod (Nat.card A) :=
    { toFun := fun x ↦ (hrange x).choose
      map_zero' := zmodToAddCircle_injective _ (by rw [(hrange 0).choose_spec, map_zero, map_zero])
      map_add' := fun x y ↦ zmodToAddCircle_injective _ (by
        rw [(hrange (x + y)).choose_spec, map_add, map_add, (hrange x).choose_spec,
          (hrange y).choose_spec]) }
  rw [← (hrange a).choose_spec]; change zmodToAddCircle (Nat.card A) (ψ a) = 0; rw [ha ψ, map_zero]
private theorem finite_unramifiedOutsideExplicitH1_of_trivial {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M] [Finite M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrivM : ∀ (g : AbsoluteGaloisGroup K) (m : M), g • m = m)
    (htrivμ : ∀ (g : AbsoluteGaloisGroup K) (x : KummerCoeff K (Nat.card M)), g • x = x) :
    Finite (unramifiedOutsideExplicitH1 K S M) := by
  classical
  set n := Nat.card M; have hn_pos : 0 < n := Nat.card_pos; have : NeZero n := ⟨hn_pos.ne'⟩
  have hnK : IsUnit (n : K) := (Nat.cast_ne_zero.mpr hn_pos.ne').isUnit
  let τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) := fun _ ↦ IsSepClosed.lift
  have : Finite (unramifiedOutsideKummerCohomology τ S n) :=
    finite_unramifiedOutsideKummerCohomology hS hnK
  have : Finite (KummerCoeff K n) :=
    Nat.finite_of_card_ne_zero ((natCard_kummerCoeff hnK).trans_ne hn_pos.ne')
  have : Finite (M →+ KummerCoeff K n) :=
    Finite.of_injective (fun ψ : M →+ KummerCoeff K n ↦ (ψ : M → _)) DFunLike.coe_injective
  have hψ_smul (ψ : M →+ KummerCoeff K n) : ∀ (g : AbsoluteGaloisGroup K) (m : M),
      ψ ((ContinuousMonoidHom.id (AbsoluteGaloisGroup K)) g • m) = g • ψ m :=
    fun g m ↦ by rw [ContinuousMonoidHom.coe_id, id_eq, htrivM g m, htrivμ g (ψ m)]
  let mapPsi (ψ : M →+ KummerCoeff K n) : ContCohomology.H1 (AbsoluteGaloisGroup K) M →+
      ContCohomology.H1 (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
    ContCohomology.explicitMap1 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K)
      (KummerCoeff K n) (ContinuousMonoidHom.id _) ψ continuous_of_discreteTopology (hψ_smul ψ)
  have hmap_mem (ψ : M →+ KummerCoeff K n) {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M}
      (hc : c ∈ unramifiedOutsideExplicitH1 K S M) :
      mapPsi ψ c ∈ unramifiedOutsideKummerCohomology τ S n := by
    rw [mem_unramifiedOutsideKummerCohomology_iff]; intro v hv
    have hcv := (mem_unramifiedOutsideExplicitH1_iff_of_embeddings τ).mp hc v hv
    rw [mem_unramifiedLocalExplicitH1_iff, sepClosureInertiaSubgroup_def] at hcv
    let qw : GaloisPullback (τ v) M →+ KummerCoeff (v.adicCompletion K) n :=
      (kummerCoeffBaseChange n (τ v)).comp
        (ψ.comp (GaloisPullback.baseEquiv (τ v) M).symm.toAddMonoidHom)
    have hqw_smul : ∀ (g : AbsoluteGaloisGroup (v.adicCompletion K)) (a : GaloisPullback (τ v) M),
        qw ((ContinuousMonoidHom.id _) g • a) = g • qw a := fun g a ↦ by
      change kummerCoeffBaseChange n (τ v) (ψ (absoluteGaloisGroupMap (τ v) g • a.1)) =
        g • kummerCoeffBaseChange n (τ v) (ψ a.1)
      rw [htrivM, ← kummerCoeffBaseChange_smul n (τ v), htrivμ]
    have hcomm : ContCohomology.explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n)
        (AbsoluteGaloisGroup (v.adicCompletion K)) (KummerCoeff (v.adicCompletion K) n)
        (absoluteGaloisGroupMap (τ v)) (kummerCoeffBaseChange n (τ v))
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul n (τ v)) (mapPsi ψ c) =
      ContCohomology.explicitMap1 (AbsoluteGaloisGroup (v.adicCompletion K))
        (GaloisPullback (τ v) M) (AbsoluteGaloisGroup (v.adicCompletion K))
        (KummerCoeff (v.adicCompletion K) n) (ContinuousMonoidHom.id _) qw
        continuous_of_discreteTopology hqw_smul (galoisLocalMap M (τ v) c) := by
      dsimp only [mapPsi, galoisLocalMap]
      apply ContCohomology.explicitMap1_explicitMap1_of_comp_eq
      · exact ContinuousMonoidHom.ext fun _ ↦ rfl
      · exact AddMonoidHom.ext fun _ ↦ rfl
    rw [hcomm]
    exact (ContinuousMonoidHom.id _).explicitRes1_explicitMap1_eq_zero_of_map_le qw
      continuous_of_discreteTopology hqw_smul (by rintro _ ⟨g, hg, rfl⟩; exact hg) hcv
  let evalAll : unramifiedOutsideExplicitH1 K S M →+
      ((M →+ KummerCoeff K n) → unramifiedOutsideKummerCohomology τ S n) :=
    { toFun := fun c ψ ↦ ⟨mapPsi ψ c.1, hmap_mem ψ c.2⟩
      map_zero' := by ext ψ; exact map_zero (mapPsi ψ)
      map_add' := fun c d ↦ by ext ψ; exact map_add (mapPsi ψ) c.1 d.1 }
  refine Finite.of_injective evalAll ?_
  rw [injective_iff_map_eq_zero]; rintro ⟨c, hc⟩ h0; ext1; change c = 0
  induction c using QuotientAddGroup.induction_on with | _ z =>
  rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.B1_eq_bot_of_smul_eq_self htrivM,
    AddSubgroup.mem_bot]
  ext g; refine eq_zero_of_forall_addMonoidHom_zmod fun ψ₀ ↦ ?_
  let eμ := (kummerCoeffAddEquivZMod hnK).symm
  let ψ : M →+ KummerCoeff K n := eμ.toAddMonoidHom.comp ψ₀
  have hψ0 : mapPsi ψ (z : ContCohomology.H1 (AbsoluteGaloisGroup K) M) = 0 :=
    congrArg Subtype.val (congrFun h0 ψ)
  dsimp only [mapPsi] at hψ0
  rw [ContCohomology.explicitMap1_mk, ContCohomology.H1pi_eq_zero_iff,
    ContCohomology.B1_eq_bot_of_smul_eq_self htrivμ, AddSubgroup.mem_bot] at hψ0
  have hψg := congrFun hψ0 g
  rw [ContCohomology.cocyclesMap1_apply, ContinuousMonoidHom.coe_id, id_eq] at hψg
  exact eμ.injective ((hψg : eμ (ψ₀ _) = 0).trans (map_zero eμ).symm)
omit [NumberField K] in
private theorem galoisLocalMap_comp_mem_unramifiedLocalExplicitH1
    {L F : Type*} [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F]
    [IsScalarTower K L F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (τ_KL : SeparableClosure K →ₐ[K] SeparableClosure L)
    (τ_LF : SeparableClosure L →ₐ[L] SeparableClosure F)
    {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M}
    (h : galoisLocalMap M (compSeparableClosure τ_KL τ_LF) c ∈
      unramifiedLocalExplicitH1 F (GaloisPullback (compSeparableClosure τ_KL τ_LF) M)) :
    galoisLocalMap (GaloisPullback τ_KL M) τ_LF (galoisLocalMap M τ_KL c) ∈
      unramifiedLocalExplicitH1 F (GaloisPullback τ_LF (GaloisPullback τ_KL M)) := by
  let τ₂ := compSeparableClosure τ_KL τ_LF
  let tr2 : GaloisPullback τ₂ M →+ GaloisPullback τ_LF (GaloisPullback τ_KL M) :=
    { toFun := fun a ↦ ⟨⟨a.1⟩⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have htr2_cont : Continuous tr2 :=
    continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_induced_dom)
  have htr2_smul : ∀ (g : AbsoluteGaloisGroup F) (a : GaloisPullback τ₂ M),
      tr2 ((ContinuousMonoidHom.id _) g • a) = g • tr2 a := fun g a ↦
    GaloisPullback.ext <| GaloisPullback.ext <| by
      change absoluteGaloisGroupMap τ₂ g • a.1 =
        absoluteGaloisGroupMap τ_KL (absoluteGaloisGroupMap τ_LF g) • a.1
      rw [absoluteGaloisGroupMap_compSeparableClosure]
  have hloc : galoisLocalMap (GaloisPullback τ_KL M) τ_LF (galoisLocalMap M τ_KL c) =
      ContCohomology.explicitMap1 (AbsoluteGaloisGroup F) (GaloisPullback τ₂ M)
        (AbsoluteGaloisGroup F) (GaloisPullback τ_LF (GaloisPullback τ_KL M))
        (ContinuousMonoidHom.id _) tr2 htr2_cont htr2_smul (galoisLocalMap M τ₂ c) := by
    rw [galoisLocalMap_def, galoisLocalMap_def, galoisLocalMap_def]
    apply ContCohomology.explicitMap1_explicitMap1_of_comp_eq
    · exact ContinuousMonoidHom.ext fun g ↦
        (absoluteGaloisGroupMap_compSeparableClosure τ_KL τ_LF g).symm
    · exact AddMonoidHom.ext fun _ ↦ rfl
  rw [mem_unramifiedLocalExplicitH1_iff] at h ⊢; rw [hloc]
  exact (ContinuousMonoidHom.id _).explicitRes1_explicitMap1_eq_zero_of_map_le tr2 htr2_cont
    htr2_smul (by rintro _ ⟨g, hg, rfl⟩; exact hg) h
private theorem galoisLocalMap_mem_unramifiedOutsideExplicitH1 {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (τ_KL : SeparableClosure K →ₐ[K] SeparableClosure L)
    {S : Set (HeightOneSpectrum (𝓞 K))} {c : ContCohomology.H1 (AbsoluteGaloisGroup K) M}
    (hc : c ∈ unramifiedOutsideExplicitH1 K S M) :
    galoisLocalMap M τ_KL c ∈ unramifiedOutsideExplicitH1 L
      (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) (GaloisPullback τ_KL M) := by
  let τL : ∀ w : HeightOneSpectrum (𝓞 L),
      SeparableClosure L →ₐ[L] SeparableClosure (w.adicCompletion L) := fun _ ↦ IsSepClosed.lift
  rw [mem_unramifiedOutsideExplicitH1_iff_of_embeddings τL]; intro w hw
  rw [HeightOneSpectrum.mem_primesAbove_iff] at hw
  let v : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
  have _ : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.liesOver_under (𝓞 K) (𝓞 L) w
  let τKv : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) := IsSepClosed.lift
  let ρvw : SeparableClosure (v.adicCompletion K) →ₐ[v.adicCompletion K]
      SeparableClosure (w.adicCompletion L) := IsSepClosed.lift
  let τ₁ := compSeparableClosure τKv ρvw; let τ₂ := compSeparableClosure τ_KL (τL w)
  have hcv : galoisLocalMap M τKv c ∈
      unramifiedLocalExplicitH1 (v.adicCompletion K) (GaloisPullback τKv M) :=
    (mem_unramifiedLocalExplicitH1_galoisLocalMap_iff v τKv c).mpr
      (mem_unramifiedOutsideExplicitH1_iff.mp hc v hw τKv)
  let tr1 : GaloisPullback τKv M →+ GaloisPullback τ₁ M :=
    { toFun := fun a ↦ ⟨a.1⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have htr1_smul : ∀ (g : AbsoluteGaloisGroup (w.adicCompletion L)) (a : GaloisPullback τKv M),
      tr1 (absoluteGaloisGroupMap ρvw g • a) = g • tr1 a := fun g a ↦ GaloisPullback.ext <| by
    change (absoluteGaloisGroupMap τKv (absoluteGaloisGroupMap ρvw g)) • a.1 =
      absoluteGaloisGroupMap τ₁ g • a.1
    rw [absoluteGaloisGroupMap_compSeparableClosure]
  have h1 := explicitMap1_mem_unramifiedLocalExplicitH1 ρvw tr1
    (continuous_induced_rng.mpr continuous_induced_dom) htr1_smul hcv
  have hcomp1 : ContCohomology.explicitMap1 (AbsoluteGaloisGroup (v.adicCompletion K))
      (GaloisPullback τKv M) (AbsoluteGaloisGroup (w.adicCompletion L)) (GaloisPullback τ₁ M)
      (absoluteGaloisGroupMap ρvw) tr1 (continuous_induced_rng.mpr continuous_induced_dom)
      htr1_smul (galoisLocalMap M τKv c) = galoisLocalMap M τ₁ c := by
    rw [galoisLocalMap_def, galoisLocalMap_def]
    refine (DFunLike.congr_fun (ContCohomology.explicitMap1_comp (AbsoluteGaloisGroup K) M
      (AbsoluteGaloisGroup (v.adicCompletion K)) (GaloisPullback τKv M) _ _ _ _
      (AbsoluteGaloisGroup (w.adicCompletion L)) (GaloisPullback τ₁ M) _ _ _ _).symm c).trans
      (DFunLike.congr_fun (ContCohomology.explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
        (ContinuousMonoidHom.ext fun g ↦
          (absoluteGaloisGroupMap_compSeparableClosure τKv ρvw g).symm) rfl) c)
  rw [hcomp1] at h1
  exact galoisLocalMap_comp_mem_unramifiedLocalExplicitH1 τ_KL (τL w)
    ((mem_unramifiedLocalExplicitH1_galoisLocalMap_iff_of_embeddings τ₁ τ₂ c).mp h1)
private def finiteKernelOpenNormal {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [Finite X]
    [ContinuousSMul G X] : OpenNormalSubgroup G where
  toSubgroup := ⨅ x : X, MulAction.stabilizer G x
  isOpen' := by
    change IsOpen ((⨅ x : X, MulAction.stabilizer G x : Subgroup G) : Set G)
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun x ↦ continuousSMul_iff_stabilizer_isOpen.mp inferInstance x
  isNormal' := ⟨fun g hg γ ↦ Subgroup.mem_iInf.mpr fun x ↦ by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
      MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hg (γ⁻¹ • x)), smul_inv_smul]⟩

omit [NumberField K] in
private lemma kummerCoeff_triv_of_fixingSubgroup (L : IntermediateField K (SeparableClosure K))
    (n : ℕ) (hfix : ∀ (g : AbsoluteGaloisGroup L) (x : KummerCoeff K n),
      absoluteGaloisGroupMap (separableClosureAlgEquiv K L L.val).toAlgHom g • x = x)
    (g : AbsoluteGaloisGroup L) (x : KummerCoeff L n) : g • x = x := by
  let eAlg := separableClosureAlgEquiv K L L.val
  let u₀ : (SeparableClosure K)ˣ := Units.map eAlg.symm.toRingEquiv.toMonoidHom x.toMul.1
  have hu₀ : u₀ ∈ rootsOfUnity n (SeparableClosure K) := by
    rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n _).mp x.toMul.2, map_one]
  let x₀ : KummerCoeff K n := Additive.ofMul ⟨u₀, hu₀⟩
  have hx₀ : kummerCoeffBaseChange n eAlg.toAlgHom x₀ = x :=
    Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
      rw [toMul_kummerCoeffBaseChange]; exact eAlg.apply_symm_apply _
  rw [← hx₀, ← kummerCoeffBaseChange_smul n eAlg.toAlgHom g x₀, hfix g x₀]
omit [NumberField K] in
private theorem finite_ker_galoisLocalMap_of_intermediateField {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M] [Finite M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L] :
    Finite (galoisLocalMap M (separableClosureAlgEquiv K L L.val).toAlgHom).ker := by
  let τ := (separableClosureAlgEquiv K L L.val).toAlgHom
  let S_L := (galoisSubgroup K L L.val).toSubgroup
  have hφ : absoluteGaloisGroupMap τ = (ContinuousMonoidHom.subgroupSubtype S_L).comp
      (galoisSubgroupEquiv K L L.val : AbsoluteGaloisGroup L →ₜ* S_L) :=
    ContinuousMonoidHom.ext fun g ↦ AlgEquiv.ext fun y ↦ by
      have h1 := congrArg (fun φ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K ↦ φ g y)
        (absoluteGaloisGroupMap_separableClosureAlgEquiv K L L.val)
      simpa using h1
  have hker_eq : (galoisLocalMap M τ).ker =
      (ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) M S_L).ker := by
    ext c; change galoisLocalMap M τ c = 0 ↔ ContCohomology.explicitRes1 _ M S_L c = 0
    rw [galoisLocalMap_def]
    exact ContCohomology.explicitMap1_eq_zero_iff_explicitRes1_eq_zero
      (galoisSubgroupEquiv K L L.val) hφ (GaloisPullback.baseEquiv τ M).bijective
      (GaloisPullback.continuous_baseEquiv τ M) (GaloisPullback.baseEquiv_smul τ M)
  exact hker_eq ▸ ContCohomology.finite_ker_explicitRes1 (AbsoluteGaloisGroup K) M S_L
private theorem finite_addSubgroup_of_ker_range {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (H₁ : AddSubgroup A) (H₂ : AddSubgroup B) [Finite f.ker] [Finite H₂]
    (hmap : ∀ x ∈ H₁, f x ∈ H₂) : Finite H₁ := by
  let g := f.comp H₁.subtype
  rw [g.finite_iff_finite_ker_range]
  refine ⟨Finite.of_injective (β := f.ker) (fun c ↦ ⟨c.1.1, c.2⟩) (by
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; cases h; rfl),
    Finite.of_injective (β := H₂) (fun c ↦ ⟨c.1, let ⟨d, hd⟩ := c.2; hd ▸ hmap d.1 d.2⟩) (by
      rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)⟩
private theorem finite_unramifiedOutsideExplicitH1_of_finiteGalois {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M] [Finite M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
    (hM : ∀ (g : AbsoluteGaloisGroup L) (m : M),
      absoluteGaloisGroupMap (separableClosureAlgEquiv K L L.val).toAlgHom g • m = m)
    (hμ : ∀ (g : AbsoluteGaloisGroup L) (x : KummerCoeff K (Nat.card M)),
      absoluteGaloisGroupMap (separableClosureAlgEquiv K L L.val).toAlgHom g • x = x) :
    Finite (unramifiedOutsideExplicitH1 K S M) := by
  let τ_KL : SeparableClosure K →ₐ[K] SeparableClosure L :=
    (separableClosureAlgEquiv K L L.val).toAlgHom
  have : FiniteDimensional ℚ L := Module.Finite.trans K L; have : NumberField L := ⟨⟩
  have htrivML : ∀ (g : AbsoluteGaloisGroup L) (m : GaloisPullback τ_KL M), g • m = m :=
    fun g m ↦ GaloisPullback.ext (hM g m.1)
  have hcardML : Nat.card (GaloisPullback τ_KL M) = Nat.card M :=
    Nat.card_congr ⟨GaloisPullback.toBase, GaloisPullback.ofBase, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have htrivμL : ∀ (g : AbsoluteGaloisGroup L)
      (x : KummerCoeff L (Nat.card (GaloisPullback τ_KL M))), g • x = x :=
    hcardML.symm ▸ kummerCoeff_triv_of_fixingSubgroup L (Nat.card M) hμ
  have : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  have : Finite (unramifiedOutsideExplicitH1 L (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)
      (GaloisPullback τ_KL M)) :=
    finite_unramifiedOutsideExplicitH1_of_trivial
      (HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 L) hS) htrivML htrivμL
  have : Finite (galoisLocalMap M τ_KL).ker := finite_ker_galoisLocalMap_of_intermediateField L
  exact finite_addSubgroup_of_ker_range (galoisLocalMap M τ_KL) (unramifiedOutsideExplicitH1 K S M)
    (unramifiedOutsideExplicitH1 L (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)
      (GaloisPullback τ_KL M)) fun _ hc ↦ galoisLocalMap_mem_unramifiedOutsideExplicitH1 τ_KL hc
/-- **Unconditional finiteness of `H¹_S(K, M)` for finite discrete `G_K`-modules.** -/
theorem finite_unramifiedOutsideExplicitH1 {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DiscreteTopology M] [Finite M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    Finite (unramifiedOutsideExplicitH1 K S M) := by
  classical
  have hn_pos : 0 < Nat.card M := Nat.card_pos
  have hnK : IsUnit (Nat.card M : K) := (Nat.cast_ne_zero.mpr hn_pos.ne').isUnit
  have : Finite (KummerCoeff K (Nat.card M)) :=
    Nat.finite_of_card_ne_zero ((natCard_kummerCoeff hnK).trans_ne hn_pos.ne')
  let U_M := finiteKernelOpenNormal (G := AbsoluteGaloisGroup K) (X := M)
  let U_μ := finiteKernelOpenNormal (G := AbsoluteGaloisGroup K) (X := KummerCoeff K (Nat.card M))
  let U : OpenNormalSubgroup (AbsoluteGaloisGroup K) :=
    { toSubgroup := U_M.toSubgroup ⊓ U_μ.toSubgroup, isOpen' := U_M.isOpen'.inter U_μ.isOpen',
      isNormal' := Subgroup.normal_inf_normal U_M.toSubgroup U_μ.toSubgroup }
  obtain ⟨L, _, _, hLU⟩ := exists_galoisOpenNormalSubgroup_eq U
  have hSfix : L.val.fieldRange.fixingSubgroup = U_M.toSubgroup ⊓ U_μ.toSubgroup :=
    (galoisOpenNormalSubgroup_toSubgroup K L L.val).symm.trans
      (congrArg (fun V : OpenNormalSubgroup (AbsoluteGaloisGroup K) ↦ V.toSubgroup) hLU)
  have hmemFix : ∀ g : AbsoluteGaloisGroup L,
      absoluteGaloisGroupMap (separableClosureAlgEquiv K L L.val).toAlgHom g ∈
        U_M.toSubgroup ⊓ U_μ.toSubgroup := fun g ↦ by
    rw [← hSfix, absoluteGaloisGroupMap_separableClosureAlgEquiv K L L.val]
    exact (absoluteGaloisGroupEquivFixingSubgroup K L L.val g).2
  exact finite_unramifiedOutsideExplicitH1_of_finiteGalois hS L
    (fun g m ↦ MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp (hmemFix g).1 m))
    (fun g x ↦ MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp (hmemFix g).2 x))
/-- **Unconditional finiteness of global Selmer groups `Sel_L(K, M)`** for finite discrete `M`. -/
theorem finite_globalSelmerExplicitH1 {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DiscreteTopology M] [Finite M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τi : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    (Lf : ∀ v : HeightOneSpectrum (𝓞 K),
      AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup (v.adicCompletion K))
        (GaloisPullback (τf v) M)))
    (Li : ∀ w : InfinitePlace K,
      AddSubgroup (ContCohomology.H1 (AbsoluteGaloisGroup w.Completion) (GaloisPullback (τi w) M)))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (hunr : ∀ v ∉ S,
      Lf v ≤ unramifiedLocalExplicitH1 (v.adicCompletion K) (GaloisPullback (τf v) M)) :
    Finite (globalSelmerExplicitH1 τf τi Lf Li) :=
  have := finite_unramifiedOutsideExplicitH1 (K := K) (M := M) hS
  Finite.of_injective _ (AddSubgroup.inclusion_injective
    (globalSelmerExplicitH1_le_unramifiedOutsideExplicitH1 τf τi Lf Li hunr))
end InflationAndFiniteness
/-- **Unconditional finiteness of the global Tate–Shafarevich group `Sha¹(K, M)`.** -/
theorem finite_tateShafarevichExplicitH1 (K : Type*) [Field K] [NumberField K] (M : Type*)
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M] [Finite M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M] :
    Finite (tateShafarevichExplicitH1 K M) :=
  let τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) := fun _ ↦ IsSepClosed.lift
  let τi : ∀ w : InfinitePlace K,
      SeparableClosure K →ₐ[K] SeparableClosure w.Completion := fun _ ↦ IsSepClosed.lift
  have := finite_globalSelmerExplicitH1 (K := K) (M := M) τf τi (fun _ ↦ ⊥) (fun _ ↦ ⊥)
    Set.finite_empty (fun _ _ ↦ bot_le)
  Finite.of_injective _ (AddSubgroup.inclusion_injective
    (tateShafarevichExplicitH1_le_globalSelmerExplicitH1 τf τi (fun _ ↦ ⊥) (fun _ ↦ ⊥)))

/-! ### 5. Linear continuous cohomology and `E`-linear global Selmer submodules -/
section LinearCohomologyBasic
variable (E G V : Type*) [CommRing E] [Monoid G] [AddCommGroup V] [Module E V]
  [DistribMulAction G V] [SMulCommClass G E V]
/-- `E`-submodule of `G`-invariant elements `H⁰(G, V) ≤ V`. -/
def H0Submodule : Submodule E V :=
  { (ContCohomology.H0 G V).toAddSubmonoid with
    smul_mem' := fun c _ hx ↦ MulAction.mem_fixedPoints.mpr fun g ↦ by
      rw [smul_comm, MulAction.mem_fixedPoints.mp hx g] }
/-- `E`-submodule of `1`-coboundaries `B¹(G, V) ≤ (G → V)`. -/
def B1Submodule : Submodule E (G → V) :=
  { (ContCohomology.B1 G V).toAddSubmonoid with
    smul_mem' := fun c _ hf ↦ by
      obtain ⟨v, hv⟩ := (ContCohomology.mem_B1_iff (G := G) (M := V)).mp hf
      exact (ContCohomology.mem_B1_iff (G := G) (M := V)).mpr ⟨c • v, fun g ↦ by
        simp only [Pi.smul_apply, ← hv g, smul_sub, smul_comm g c]⟩ }
section MemBasic
variable {E G V}
/-- Membership in `H0Submodule E G V` is `G`-invariance. -/
@[simp, grind =] theorem mem_H0Submodule_iff {v : V} :
    v ∈ H0Submodule E G V ↔ ∀ g : G, g • v = v := MulAction.mem_fixedPoints
/-- Membership in `B1Submodule E G V` is the `1`-coboundary condition. -/
@[simp, grind =] theorem mem_B1Submodule_iff {f : G → V} :
    f ∈ B1Submodule E G V ↔ groupCohomology.IsCoboundary₁ f := ContCohomology.mem_B1_iff
end MemBasic
variable [TopologicalSpace G] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul E V]
/-- `E`-submodule of continuous `1`-cocycles `Z¹(G, V) ≤ (G → V)`. -/
def Z1Submodule : Submodule E (G → V) :=
  { (ContCohomology.Z1 G V).toAddSubmonoid with
    smul_mem' := fun c _ hf ↦
      let ⟨hcont, hcoc⟩ := ContCohomology.mem_Z1_iff.mp hf
      ContCohomology.mem_Z1_iff.mpr ⟨hcont.const_smul c, fun g h ↦ by
        simp only [Pi.smul_apply, hcoc g h, smul_add, smul_comm g c]⟩ }
/-- **Linear first continuous cohomology `E`-module** `LinearH1 E G V = Z¹(G, V) ⧸ B¹(G, V)`. -/
abbrev LinearH1 : Type _ :=
  Z1Submodule E G V ⧸ (B1Submodule E G V).submoduleOf (Z1Submodule E G V)
variable {E G V} in
/-- Membership in `Z1Submodule E G V` is continuity together with the `1`-cocycle identity. -/
@[simp, grind =] theorem mem_Z1Submodule_iff {f : G → V} :
    f ∈ Z1Submodule E G V ↔ Continuous f ∧ groupCohomology.IsCocycle₁ f := ContCohomology.mem_Z1_iff
section LinearH1Equiv
variable [ContinuousSMul G V]
/-- Canonical additive equivalence identifying `LinearH1 E G V` with `ContCohomology.H1 G V`. -/
def linearH1AddEquiv : LinearH1 E G V ≃+ ContCohomology.H1 G V :=
  QuotientAddGroup.congr ((B1Submodule E G V).submoduleOf (Z1Submodule E G V)).toAddSubgroup
    ((ContCohomology.B1 G V).addSubgroupOf (ContCohomology.Z1 G V))
    { toFun := fun z ↦ ⟨z.1, ContCohomology.mem_Z1_iff.mpr (mem_Z1Submodule_iff.mp z.2)⟩
      invFun := fun z ↦ ⟨z.1, mem_Z1Submodule_iff.mpr (ContCohomology.mem_Z1_iff.mp z.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    (by
      ext ⟨f, hf⟩; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
      exact ⟨fun ⟨⟨g, _⟩, hgm, hfg⟩ ↦ Subtype.mk.inj hfg ▸ hgm,
        fun hfm ↦ ⟨⟨f, mem_Z1Submodule_iff.mpr (ContCohomology.mem_Z1_iff.mp hf)⟩, hfm, rfl⟩⟩)
/-- Evaluation of `linearH1AddEquiv` on a cocycle quotient class. -/
@[simp] theorem linearH1AddEquiv_mk (z : Z1Submodule E G V) :
    linearH1AddEquiv E G V (Submodule.Quotient.mk z) =
      ((⟨z.1, ContCohomology.mem_Z1_iff.mpr (mem_Z1Submodule_iff.mp z.2)⟩ :
        ContCohomology.Z1 G V) : ContCohomology.H1 G V) := by rfl
end LinearH1Equiv
end LinearCohomologyBasic
section LinearLocal
variable (E F : Type*) [CommRing E] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (V : Type*) [AddCommGroup V] [Module E V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul E V] [DistribMulAction (AbsoluteGaloisGroup F) V]
  [SMulCommClass (AbsoluteGaloisGroup F) E V] [ContinuousSMul (AbsoluteGaloisGroup F) V]
/-- `E`-submodule `H¹_{ur}(G_F, V) ≤ LinearH1 E (AbsoluteGaloisGroup F) V` corresponding to
`unramifiedLocalExplicitH1 F V` under `linearH1AddEquiv`. -/
def unramifiedLocalLinearH1 : Submodule E (LinearH1 E (AbsoluteGaloisGroup F) V) :=
  { ((unramifiedLocalExplicitH1 F V).comap
      (linearH1AddEquiv E (AbsoluteGaloisGroup F) V).toAddMonoidHom).toAddSubmonoid with
    smul_mem' := fun c x hx ↦ by
      induction x using Submodule.Quotient.induction_on with | _ z =>
      change linearH1AddEquiv E (AbsoluteGaloisGroup F) V (Submodule.Quotient.mk (c • z)) ∈
        unramifiedLocalExplicitH1 F V
      change linearH1AddEquiv E (AbsoluteGaloisGroup F) V (Submodule.Quotient.mk z) ∈
        unramifiedLocalExplicitH1 F V at hx
      rw [linearH1AddEquiv_mk, mem_unramifiedLocalExplicitH1_iff, ContCohomology.explicitRes1_mk,
        ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff] at hx ⊢
      obtain ⟨m, hm⟩ := hx; refine ⟨c • m, fun g ↦ ?_⟩
      have hg := hm g
      rw [ContCohomology.cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
        AddMonoidHom.id_apply] at hg ⊢
      rw [show g • (c • m) - c • m = c • (g • m - m) by
        change g.1 • (c • m) - c • m = c • (g.1 • m - m); rw [smul_comm, smul_sub], hg]; rfl }
section MemUnramifiedLocal
variable {E F V}
/-- Membership in `unramifiedLocalLinearH1 E F V` is vanishing upon restriction to inertia. -/
@[simp, grind =] theorem mem_unramifiedLocalLinearH1_iff
    {x : LinearH1 E (AbsoluteGaloisGroup F) V} :
    x ∈ unramifiedLocalLinearH1 E F V ↔
      ContCohomology.explicitRes1 (AbsoluteGaloisGroup F) V (sepClosureInertiaSubgroup F)
        (linearH1AddEquiv E (AbsoluteGaloisGroup F) V x) = 0 := by rfl
/-- Characterization of `unramifiedLocalLinearH1` via `unramifiedLocalExplicitH1`. -/
theorem mem_unramifiedLocalLinearH1_iff_explicit {x : LinearH1 E (AbsoluteGaloisGroup F) V} :
    x ∈ unramifiedLocalLinearH1 E F V ↔
      linearH1AddEquiv E (AbsoluteGaloisGroup F) V x ∈ unramifiedLocalExplicitH1 F V := by rfl
end MemUnramifiedLocal
end LinearLocal
section LinearLocalization
variable (E : Type*) [CommRing E] {K E' : Type*} [Field K] [Field E'] [Algebra K E']
  (V : Type*) [AddCommGroup V] [Module E V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul E V] [DistribMulAction (AbsoluteGaloisGroup K) V]
  [SMulCommClass (AbsoluteGaloisGroup K) E V]
/-- `E`-linear localization map
`LinearH1 E G_K V →ₗ[E] LinearH1 E G_{E'} (GaloisPullback τ V)` along `τ`. -/
def galoisLocalLinearMap (τ : SeparableClosure K →ₐ[K] SeparableClosure E') :
    LinearH1 E (AbsoluteGaloisGroup K) V →ₗ[E]
      LinearH1 E (AbsoluteGaloisGroup E') (GaloisPullback τ V) :=
  Submodule.mapQ
    ((B1Submodule E (AbsoluteGaloisGroup K) V).submoduleOf
      (Z1Submodule E (AbsoluteGaloisGroup K) V))
    ((B1Submodule E (AbsoluteGaloisGroup E') (GaloisPullback τ V)).submoduleOf
      (Z1Submodule E (AbsoluteGaloisGroup E') (GaloisPullback τ V)))
    { toFun := fun z ↦
        ⟨fun g ↦ GaloisPullback.ofBase (z.1 (absoluteGaloisGroupMap τ g)),
          mem_Z1Submodule_iff.mpr
            ⟨(GaloisPullback.continuous_ofBase τ V).comp
                ((mem_Z1Submodule_iff.mp z.2).1.comp (absoluteGaloisGroupMap τ).continuous),
              fun g h ↦ GaloisPullback.ext <| by
                change z.1 (absoluteGaloisGroupMap τ (g * h)) = _
                rw [map_mul, (mem_Z1Submodule_iff.mp z.2).2]; rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ hz ↦ let ⟨v, hv⟩ := mem_B1Submodule_iff.mp hz
      mem_B1Submodule_iff.mpr ⟨GaloisPullback.ofBase v, fun g ↦
        GaloisPullback.ext (hv (absoluteGaloisGroupMap τ g))⟩)
variable [ContinuousSMul (AbsoluteGaloisGroup K) V]
/-- `galoisLocalLinearMap` intertwines `linearH1AddEquiv` with `galoisLocalMap`. -/
@[simp] theorem linearH1AddEquiv_galoisLocalLinearMap
    (τ : SeparableClosure K →ₐ[K] SeparableClosure E') (x : LinearH1 E (AbsoluteGaloisGroup K) V) :
    linearH1AddEquiv E (AbsoluteGaloisGroup E') (GaloisPullback τ V)
        (galoisLocalLinearMap E V τ x) =
      galoisLocalMap V τ (linearH1AddEquiv E (AbsoluteGaloisGroup K) V x) := by
  induction x using Submodule.Quotient.induction_on with | _ z =>
  rw [galoisLocalLinearMap, Submodule.mapQ_apply, linearH1AddEquiv_mk, linearH1AddEquiv_mk,
    galoisLocalMap_def, ContCohomology.explicitMap1_mk]
  congr 1; ext g; rw [ContCohomology.cocyclesMap1_apply]; rfl
variable {V} in
/-- Embedding independence of local vanishing for `galoisLocalLinearMap`. -/
theorem galoisLocalLinearMap_eq_zero_iff (τ₁ τ₂ : SeparableClosure K →ₐ[K] SeparableClosure E')
    (x : LinearH1 E (AbsoluteGaloisGroup K) V) :
    galoisLocalLinearMap E V τ₁ x = 0 ↔ galoisLocalLinearMap E V τ₂ x = 0 := by
  rw [← (linearH1AddEquiv E (AbsoluteGaloisGroup E') (GaloisPullback τ₁ V)).map_eq_zero_iff,
    ← (linearH1AddEquiv E (AbsoluteGaloisGroup E') (GaloisPullback τ₂ V)).map_eq_zero_iff,
    linearH1AddEquiv_galoisLocalLinearMap, linearH1AddEquiv_galoisLocalLinearMap]
  exact galoisLocalMap_eq_zero_iff τ₁ τ₂ _
end LinearLocalization
/-- `E`-submodule `H¹_S(K, V) ≤ LinearH1 E (AbsoluteGaloisGroup K) V` of continuous cohomology
classes unramified outside `S`. -/
def unramifiedOutsideLinearH1 (E K : Type*) [CommRing E] [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (V : Type*) [AddCommGroup V] [Module E V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul E V]
    [DistribMulAction (AbsoluteGaloisGroup K) V] [SMulCommClass (AbsoluteGaloisGroup K) E V]
    [ContinuousSMul (AbsoluteGaloisGroup K) V] :
    Submodule E (LinearH1 E (AbsoluteGaloisGroup K) V) :=
  ⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
      (unramifiedLocalLinearH1 E (v.adicCompletion K) (GaloisPullback τ V)).comap
        (galoisLocalLinearMap E V τ)
section LinearGlobalAPI
variable {E K : Type*} [CommRing E] [Field K] [NumberField K] {V : Type*} [AddCommGroup V]
  [Module E V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul E V]
  [DistribMulAction (AbsoluteGaloisGroup K) V] [SMulCommClass (AbsoluteGaloisGroup K) E V]
section LinearUnramifiedAPI
variable [ContinuousSMul (AbsoluteGaloisGroup K) V]
/-- Characterization of `unramifiedOutsideLinearH1` via `unramifiedOutsideExplicitH1`. -/
theorem mem_unramifiedOutsideLinearH1_iff_explicit {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : LinearH1 E (AbsoluteGaloisGroup K) V} :
    x ∈ unramifiedOutsideLinearH1 E K S V ↔
      linearH1AddEquiv E (AbsoluteGaloisGroup K) V x ∈ unramifiedOutsideExplicitH1 K S V := by
  simp only [unramifiedOutsideLinearH1, Submodule.mem_iInf, Submodule.mem_comap,
    mem_unramifiedLocalLinearH1_iff_explicit, linearH1AddEquiv_galoisLocalLinearMap,
    mem_unramifiedLocalExplicitH1_galoisLocalMap_iff, mem_unramifiedOutsideExplicitH1_iff]
/-- Membership in `unramifiedOutsideLinearH1 E K S V` is vanishing on every local inertia subgroup
outside `S`. -/
@[simp, grind =] theorem mem_unramifiedOutsideLinearH1_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : LinearH1 E (AbsoluteGaloisGroup K) V} :
    x ∈ unramifiedOutsideLinearH1 E K S V ↔
      ∀ v ∉ S, ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ContCohomology.explicitRes1 (AbsoluteGaloisGroup K) V (localInertiaSubgroup v τ)
          (linearH1AddEquiv E (AbsoluteGaloisGroup K) V x) = 0 :=
  mem_unramifiedOutsideLinearH1_iff_explicit.trans mem_unramifiedOutsideExplicitH1_iff
/-- Characterization of `unramifiedOutsideLinearH1` at a chosen family of local embeddings. -/
theorem mem_unramifiedOutsideLinearH1_iff_of_embeddings
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {S : Set (HeightOneSpectrum (𝓞 K))} {x : LinearH1 E (AbsoluteGaloisGroup K) V} :
    x ∈ unramifiedOutsideLinearH1 E K S V ↔
      ∀ v ∉ S, galoisLocalLinearMap E V (τ v) x ∈
        unramifiedLocalLinearH1 E (v.adicCompletion K) (GaloisPullback (τ v) V) := by
  rw [mem_unramifiedOutsideLinearH1_iff_explicit,
    mem_unramifiedOutsideExplicitH1_iff_of_embeddings τ]
  refine forall₂_congr fun v _ ↦ ?_
  rw [mem_unramifiedLocalLinearH1_iff_explicit, linearH1AddEquiv_galoisLocalLinearMap]
/-- Monotonicity of `unramifiedOutsideLinearH1` in the ramification set `S`. -/
theorem unramifiedOutsideLinearH1_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T) :
    unramifiedOutsideLinearH1 E K S V ≤ unramifiedOutsideLinearH1 E K T V := fun _ hx ↦
  mem_unramifiedOutsideLinearH1_iff_explicit.mpr
    (unramifiedOutsideExplicitH1_mono hST (mem_unramifiedOutsideLinearH1_iff_explicit.mp hx))
end LinearUnramifiedAPI
section LinearSelmerSubmodule
variable (τf : ∀ v : HeightOneSpectrum (𝓞 K),
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
  (τi : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
  (Lf : ∀ v : HeightOneSpectrum (𝓞 K),
    Submodule E (LinearH1 E (AbsoluteGaloisGroup (v.adicCompletion K)) (GaloisPullback (τf v) V)))
  (Li : ∀ w : InfinitePlace K,
    Submodule E (LinearH1 E (AbsoluteGaloisGroup w.Completion) (GaloisPullback (τi w) V)))
/-- **Global `E`-linear Selmer submodule** `Sel_L(K, V) ≤ LinearH1 E (AbsoluteGaloisGroup K) V`
cut out by `E`-linear local conditions `(Lf, Li)` across all places of `K`. -/
def globalSelmerLinearH1 : Submodule E (LinearH1 E (AbsoluteGaloisGroup K) V) :=
  (⨅ v : HeightOneSpectrum (𝓞 K), (Lf v).comap (galoisLocalLinearMap E V (τf v))) ⊓
    (⨅ w : InfinitePlace K, (Li w).comap (galoisLocalLinearMap E V (τi w)))
/-- Definitional expansion of `globalSelmerLinearH1`. -/
theorem globalSelmerLinearH1_def :
    globalSelmerLinearH1 τf τi Lf Li =
      (⨅ v : HeightOneSpectrum (𝓞 K), (Lf v).comap (galoisLocalLinearMap E V (τf v))) ⊓
        (⨅ w : InfinitePlace K, (Li w).comap (galoisLocalLinearMap E V (τi w))) := by rfl
/-- Membership in `globalSelmerLinearH1` is local membership at every finite and infinite place. -/
@[simp, grind =] theorem mem_globalSelmerLinearH1_iff {x : LinearH1 E (AbsoluteGaloisGroup K) V} :
    x ∈ globalSelmerLinearH1 τf τi Lf Li ↔
      (∀ v, galoisLocalLinearMap E V (τf v) x ∈ Lf v) ∧
      (∀ w, galoisLocalLinearMap E V (τi w) x ∈ Li w) := by
  simp only [globalSelmerLinearH1, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
variable [ContinuousSMul (AbsoluteGaloisGroup K) V] in
/-- If every finite-place local condition outside `S` lies in `unramifiedLocalLinearH1`, then
`globalSelmerLinearH1 τf τi Lf Li ≤ unramifiedOutsideLinearH1 E K S V`. -/
theorem globalSelmerLinearH1_le_unramifiedOutsideLinearH1 {S : Set (HeightOneSpectrum (𝓞 K))}
    (hunr : ∀ v ∉ S,
      Lf v ≤ unramifiedLocalLinearH1 E (v.adicCompletion K) (GaloisPullback (τf v) V)) :
    globalSelmerLinearH1 τf τi Lf Li ≤ unramifiedOutsideLinearH1 E K S V := fun _ hx ↦
  (mem_unramifiedOutsideLinearH1_iff_of_embeddings τf).mpr fun v hv ↦
    hunr v hv (((mem_globalSelmerLinearH1_iff τf τi Lf Li).mp hx).1 v)
end LinearSelmerSubmodule
/-- Monotonicity of `globalSelmerLinearH1` in its local condition families `(Lf, Li)`. -/
theorem globalSelmerLinearH1_mono
    (τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (τi : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    {Lf₁ Lf₂ : ∀ v : HeightOneSpectrum (𝓞 K),
      Submodule E (LinearH1 E (AbsoluteGaloisGroup (v.adicCompletion K)) (GaloisPullback (τf v) V))}
    {Li₁ Li₂ : ∀ w : InfinitePlace K,
      Submodule E (LinearH1 E (AbsoluteGaloisGroup w.Completion) (GaloisPullback (τi w) V))}
    (hLf : ∀ v, Lf₁ v ≤ Lf₂ v) (hLi : ∀ w, Li₁ w ≤ Li₂ w) :
    globalSelmerLinearH1 τf τi Lf₁ Li₁ ≤ globalSelmerLinearH1 τf τi Lf₂ Li₂ := fun _ hx ↦
  (mem_globalSelmerLinearH1_iff τf τi Lf₂ Li₂).mpr
    ⟨fun v ↦ hLf v (((mem_globalSelmerLinearH1_iff τf τi Lf₁ Li₁).mp hx).1 v),
      fun w ↦ hLi w (((mem_globalSelmerLinearH1_iff τf τi Lf₁ Li₁).mp hx).2 w)⟩
end LinearGlobalAPI

/-! ### 6. Minkowski's theorem on `AbsoluteGaloisGroup ℚ` -/
section MinkowskiRational
private lemma exists_sepClosureHom_extending_adicCompletion
    {K : Type*} [Field K] [NumberField K] (L : IntermediateField K (SeparableClosure K))
    [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)) :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ y : L, τ (L.val y) = τ' (algebraMap L (w.adicCompletion L) y) := by
  let j : L →ₐ[K] SeparableClosure (v.adicCompletion K) :=
    { τ'.toRingHom.comp (algebraMap L (w.adicCompletion L)) with
      commutes' := fun c ↦ by
        have hKL : algebraMap L (w.adicCompletion L) (algebraMap K L c) =
            algebraMap (v.adicCompletion K) (w.adicCompletion L)
              (algebraMap K (v.adicCompletion K) c) := by
          rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
          exact (HeightOneSpectrum.adicCompletionExtension_coe K L v w c).symm
        change τ' (algebraMap L (w.adicCompletion L) (algebraMap K L c)) = _
        rw [hKL, τ'.commutes, ← IsScalarTower.algebraMap_apply] }
  obtain ⟨τ, hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := K) L
    (E := SeparableClosure K) (M := SeparableClosure (v.adicCompletion K)) j
  exact ⟨τ, fun y ↦ congrArg (fun f : L →ₐ[K] _ ↦ f y) hτ⟩
private lemma sepClosureInertiaSubgroup_le_fixingSubgroup_of_normalKernel_le
    {K : Type*} [Field K] [NumberField K] (L : IntermediateField K (SeparableClosure K))
    [NumberField L] [IsGalois K L] {S : Set (HeightOneSpectrum (𝓞 K))}
    (hNL : unramifiedOutsideNormalKernel K S ≤ L.fixingSubgroup)
    (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (hv : v ∉ S)
    (τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)) :
    sepClosureInertiaSubgroup (v.adicCompletion K) ≤ τ'.fieldRange.fixingSubgroup := by
  have := HeightOneSpectrum.isGalois_adicCompletion v w
  have : Normal (v.adicCompletion K) τ'.fieldRange := Normal.of_algEquiv τ'.equivFieldRange
  obtain ⟨τ, hτ_val⟩ := exists_sepClosureHom_extending_adicCompletion L w v τ'
  intro g hgI; rw [IntermediateField.mem_fixingSubgroup_iff]; rintro _ ⟨z, rfl⟩
  let ψ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L :=
    τ'.equivFieldRange.trans ((g.restrictNormal τ'.fieldRange).trans τ'.equivFieldRange.symm)
  obtain ⟨σ₀, hσ₀⟩ := HeightOneSpectrum.decompositionHom_surjective v w ψ
  have hτψ : ∀ x : w.adicCompletion L, τ' (ψ x) = g (τ' x) := fun x ↦
    (congrArg Subtype.val (τ'.equivFieldRange.apply_symm_apply _)).trans
      (AlgEquiv.restrictNormal_commutes g τ'.fieldRange (τ'.equivFieldRange x))
  have hσ₀_one : (σ₀ : L ≃ₐ[K] L) = 1 := AlgEquiv.ext fun y ↦ by
    have hfixL : absoluteGaloisGroupMap τ g (L.val y) = L.val y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp
        (hNL (localInertiaSubgroup_le_unramifiedOutsideNormalKernel K S hv τ
          (mem_localInertiaSubgroup_iff.mpr ⟨g, hgI, rfl⟩))) (L.val y) y.2
    have hψy : ψ (algebraMap L (w.adicCompletion L) y) = algebraMap L (w.adicCompletion L) y :=
      τ'.injective ((hτψ _).trans (by
        rw [← hτ_val y, ← absoluteGaloisGroupMap_commutes, hfixL]; exact hτ_val y))
    rw [← hσ₀, HeightOneSpectrum.decompositionHom_algebraMap] at hψy
    rw [AlgEquiv.one_apply]; exact (algebraMap L (w.adicCompletion L)).injective hψy
  have hψ_one : ψ = 1 := by rw [← hσ₀, show σ₀ = 1 from Subtype.ext hσ₀_one, map_one]
  exact (hτψ z).symm.trans (congrArg (fun f : w.adicCompletion L ≃ₐ[v.adicCompletion K] _ ↦
    τ' (f z)) hψ_one)
private lemma ramifiedPrimes_eq_empty_of_unramifiedOutsideNormalKernel_le
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField L] [IsGalois ℚ L]
    (hNL : unramifiedOutsideNormalKernel ℚ ∅ ≤ L.fixingSubgroup) :
    NumberField.ramifiedPrimes L = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨hp_prime, hnot_unr⟩ := NumberField.mem_ramifiedPrimes_iff.mp hp
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hnot_unr
  push Not at hnot_unr; obtain ⟨P, hPprime, hPlies, hPram⟩ := hnot_unr
  have hp_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp_prime.ne_zero
  let _ := hPprime; let _ := hPlies
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne P
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hPprime, hPne⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  have _ : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.liesOver_under (𝓞 ℚ) (𝓞 L) w
  have _ : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hPne
  apply hPram
  rw [← Ideal.card_inertia_eq_ramificationIdx ℤ (L ≃ₐ[ℚ] L) P,
    ← Ideal.ramificationGroup_zero (G := L ≃ₐ[ℚ] L) P,
    HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v w 0,
    Subgroup.card_eq_one, eq_bot_iff]
  intro φ hφ
  have := HeightOneSpectrum.isGalois_adicCompletion v w
  let τ' : w.adicCompletion L →ₐ[v.adicCompletion ℚ] SeparableClosure (v.adicCompletion ℚ) :=
    IsSepClosed.lift
  have hI_le := sepClosureInertiaSubgroup_le_fixingSubgroup_of_normalKernel_le L hNL w v
    (Set.notMem_empty v) τ'
  let E_sep : IntermediateField (v.adicCompletion ℚ) (SeparableClosure (v.adicCompletion ℚ)) :=
    τ'.fieldRange
  have : FiniteDimensional (v.adicCompletion ℚ) E_sep := τ'.toLinearMap.finiteDimensional_range
  let _ := finiteIntermediateFieldValuativeRel (v.adicCompletion ℚ) _ E_sep
  let _ := finiteIntermediateFieldTopology (v.adicCompletion ℚ) _ E_sep
  have := finiteIntermediateField_isNonarchimedeanLocalField (v.adicCompletion ℚ) _ E_sep
  have := finiteIntermediateField_valuativeExtension (v.adicCompletion ℚ) _ E_sep
  have hurE : IsUnramified (v.adicCompletion ℚ) E_sep :=
    (map_inertiaSubgroup_le_fixingSubgroup_iff E_sep).mp
      (sepClosureInertiaSubgroup_def (v.adicCompletion ℚ) ▸ hI_le)
  have hurLw : IsUnramified (v.adicCompletion ℚ) (w.adicCompletion L) := by
    have := (isUnramified_iff_formallyUnramified (v.adicCompletion ℚ) E_sep).mp hurE
    exact (isUnramified_iff_formallyUnramified (v.adicCompletion ℚ) (w.adicCompletion L)).mpr
      (Algebra.FormallyUnramified.of_equiv τ'.equivFieldRange.symm.integerRingEquiv)
  have hcard1 : Nat.card (LocalFieldsRamification.lowerRamificationGroup
      (v.adicCompletion ℚ) (w.adicCompletion L) 0) = 1 :=
    (LocalFieldsRamification.natCard_lowerRamificationGroup_zero _ _).trans
      ((isUnramified_iff_ramificationIndex_eq_one (v.adicCompletion ℚ) _).mp hurLw)
  exact Subgroup.mem_bot.mp (Subgroup.card_eq_one.mp hcard1 ▸ hφ)
/-- **Minkowski's theorem on `AbsoluteGaloisGroup ℚ`.** The closed normal subgroup
`unramifiedOutsideNormalKernel ℚ ∅` generated by all local inertia subgroups of `ℚ` is `⊤`. -/
theorem unramifiedOutsideNormalKernel_rat_empty : unramifiedOutsideNormalKernel ℚ ∅ = ⊤ := by
  set N := unramifiedOutsideNormalKernel ℚ ∅
  have hfix : IntermediateField.fixedField N = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    let F_x := IntermediateField.adjoin ℚ ({x} : Set (SeparableClosure ℚ))
    let L : IntermediateField ℚ (SeparableClosure ℚ) :=
      IntermediateField.normalClosure ℚ F_x (SeparableClosure ℚ)
    have : IsGalois ℚ L := ⟨⟩
    have : FiniteDimensional ℚ F_x :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    let _ : NumberField L := ⟨⟩
    have hNL : N ≤ L.fixingSubgroup := by
      have hfixNorm : ∀ (g : AbsoluteGaloisGroup ℚ), ∀ y ∈ IntermediateField.fixedField N,
          g y ∈ IntermediateField.fixedField N := fun g y hy ⟨n, hn⟩ ↦ by
        change n (g y) = g y
        have hconj : g⁻¹ * n * g ∈ N := by
          simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem n hn g⁻¹
        exact g.symm.injective (by simpa [AlgEquiv.mul_apply] using hy ⟨g⁻¹ * n * g, hconj⟩)
      have hLle : L ≤ IntermediateField.fixedField N :=
        normalClosure_le_iff.mpr fun f _ ⟨y, hy⟩ ↦ by
          obtain ⟨σ, hσ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := ℚ) F_x
            (E := SeparableClosure ℚ) (M := SeparableClosure ℚ) f
          let σE : AbsoluteGaloisGroup ℚ :=
            AlgEquiv.ofBijective σ ⟨σ.injective, (Algebra.IsAlgebraic.algHom_bijective σ).2⟩
          rw [← hy]; change f y ∈ IntermediateField.fixedField N
          rw [← congrArg (fun φ : F_x →ₐ[ℚ] _ ↦ φ y) hσ]
          exact hfixNorm σE _ (IntermediateField.adjoin_le_iff.mpr
            (Set.singleton_subset_iff.mpr hx) y.2)
      exact (InfiniteGalois.fixingSubgroup_fixedField
        ⟨N, isClosed_unramifiedOutsideNormalKernel ℚ ∅⟩).symm.le.trans
        (IntermediateField.fixingSubgroup_antitone hLle)
    have hdeg1 : Module.finrank ℚ L = 1 := by_contra fun hne ↦ Set.not_nonempty_empty
      (ramifiedPrimes_eq_empty_of_unramifiedOutsideNormalKernel_le L hNL ▸
        (NumberField.ramifiedPrimes_nonempty_iff (K := L)).mpr hne)
    have : FiniteDimensional ℚ L.toSubalgebra.toSubmodule := (inferInstance : FiniteDimensional ℚ L)
    have hLbot : L = ⊥ := IntermediateField.toSubalgebra_injective <|
      Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
        (fun _ hy ↦ (bot_le : (⊥ : IntermediateField ℚ (SeparableClosure ℚ)) ≤ L) hy)
        (by change Module.finrank ℚ (⊥ : IntermediateField ℚ _) = Module.finrank ℚ L
            rw [IntermediateField.finrank_bot, hdeg1])).symm
    have hxL : x ∈ L := F_x.val.fieldRange_le_normalClosure
      ⟨⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩, rfl⟩
    rwa [hLbot] at hxL
  have htop := InfiniteGalois.fixingSubgroup_fixedField
    ⟨N, isClosed_unramifiedOutsideNormalKernel ℚ ∅⟩
  change (IntermediateField.fixedField N).fixingSubgroup = N at htop
  rw [← htop, hfix, IntermediateField.fixingSubgroup_bot]
/-- The everywhere-unramified Galois group `GaloisGroupUnramifiedOutside ℚ ∅` of `ℚ` is trivial. -/
instance instSubsingletonGaloisGroupUnramifiedOutsideRatEmpty :
    Subsingleton (GaloisGroupUnramifiedOutside ℚ ∅) := ⟨fun a b ↦ by
  induction a using QuotientGroup.induction_on with | _ _ =>
  induction b using QuotientGroup.induction_on with | _ _ =>
  refine QuotientGroup.eq.mpr ?_; rw [unramifiedOutsideNormalKernel_rat_empty]; trivial⟩
/-- For any `T1` additive group `M` with trivial `G_ℚ`-action, `H¹_∅(ℚ, M) = ⊥`. -/
theorem unramifiedOutsideExplicitH1_rat_empty_eq_bot {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
    [DistribMulAction (AbsoluteGaloisGroup ℚ) M] [ContinuousSMul (AbsoluteGaloisGroup ℚ) M]
    (htriv : ∀ (g : AbsoluteGaloisGroup ℚ) (m : M), g • m = m) :
    unramifiedOutsideExplicitH1 ℚ ∅ M = ⊥ := by
  rw [← ker_explicitRes1_unramifiedOutsideNormalKernel_eq (fun _ _ _ _ _ m ↦ htriv _ m),
    unramifiedOutsideNormalKernel_rat_empty, eq_bot_iff]
  intro c hc; rw [AddMonoidHom.mem_ker] at hc; rw [AddSubgroup.mem_bot]
  induction c using QuotientAddGroup.induction_on with | _ z =>
  rw [ContCohomology.explicitRes1_mk, ContCohomology.H1pi_eq_zero_iff,
    ContCohomology.B1_eq_bot_of_smul_eq_self (fun g m ↦ htriv g.1 m), AddSubgroup.mem_bot] at hc
  rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.B1_eq_bot_of_smul_eq_self htriv,
    AddSubgroup.mem_bot]
  exact funext fun g ↦ by
    have hval := congrFun hc ⟨g, trivial⟩
    rwa [ContCohomology.cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      AddMonoidHom.id_apply] at hval
/-- For any `T1` `E`-module `V` with continuous `E`-linear trivial `G_ℚ`-action,
`unramifiedOutsideLinearH1 E ℚ ∅ V = ⊥`. -/
theorem unramifiedOutsideLinearH1_rat_empty_eq_bot {E V : Type*} [CommRing E] [AddCommGroup V]
    [Module E V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T1Space V]
    [ContinuousConstSMul E V] [DistribMulAction (AbsoluteGaloisGroup ℚ) V]
    [SMulCommClass (AbsoluteGaloisGroup ℚ) E V] [ContinuousSMul (AbsoluteGaloisGroup ℚ) V]
    (htriv : ∀ (g : AbsoluteGaloisGroup ℚ) (v : V), g • v = v) :
    unramifiedOutsideLinearH1 E ℚ ∅ V = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  have hx' := mem_unramifiedOutsideLinearH1_iff_explicit.mp hx
  rw [unramifiedOutsideExplicitH1_rat_empty_eq_bot htriv, AddSubgroup.mem_bot] at hx'
  exact (linearH1AddEquiv E (AbsoluteGaloisGroup ℚ) V).map_eq_zero_iff.mp hx'
end MinkowskiRational
end NumberTheory.GaloisSelmer
