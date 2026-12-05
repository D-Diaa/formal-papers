module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.Quotient
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.KthulhuConjugacy
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge

/-!
# Group Yetter–Drinfeld Modules, Support, Simplicity, and Centralizer Representations

Under standard Lean axioms, foundation for Nichols algebra classification over groups, built on
`TauCeti.Comodule K (MonoidAlgebra K G) V`, `BraidedVectorSpace`, and `conjClass`.

## Main declarations

- `YetterDrinfeldModule`, `ydBraid`, `YetterDrinfeldModule.toBraidedVectorSpace`,
  `YDNicholsAlgebra`, `IsYDSubmodule`, `IsSimpleYDModule`, `ydSupport`, `HasGeneratingYDSupport`,
  `centralizerRep`, `IsIrreducibleCentralizerRep`, `ydComponent_one_eq_bot_of_finite_nichols`,
  `hasGeneratingYDSupport_of_isSimpleGroup_of_finite_nichols`,
  `exists_simple_ydSubmodule_of_finite`, `exists_irreducible_subrep_of_finite`.
-/

@[expose] public section

open scoped Quandles TensorProduct
open Subgroup (centralizer)
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace coact_weightProj)

namespace NicholsAlgebra

/-! ### 1. Group Yetter–Drinfeld Modules and Canonical Braiding -/

section YDAction
variable {K G V : Type*} [CommSemiring K] [Group G] [AddCommMonoid V]
variable [Module (MonoidAlgebra K G) V]

private lemma single_one_mul_smul (a b : G) (v : V) :
    MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
      MonoidAlgebra.single (a * b) (1 : K) • v := by
  rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

/-- The identity group element acts trivially on any `MonoidAlgebra K G`-module. -/
lemma single_one_one_smul (v : V) : MonoidAlgebra.single (1 : G) (1 : K) • v = v := by
  change (1 : MonoidAlgebra K G) • v = v; exact one_smul _ v

variable [Module K V] [IsScalarTower K (MonoidAlgebra K G) V]

/-- `K`-linearity of the group action `MonoidAlgebra.single g 1 • ·`. -/
lemma single_one_smul_smul (g : G) (r : K) (v : V) :
    MonoidAlgebra.single g (1 : K) • (r • v) =
      r • (MonoidAlgebra.single g (1 : K) • v) := by
  rw [show r • v = (r • (1 : MonoidAlgebra K G)) • v by rw [smul_assoc, one_smul],
    ← mul_smul, mul_smul_comm, mul_one, smul_assoc]

variable (K G V) in
/-- Left action of `g : G` on a `MonoidAlgebra K G`-module `V` as a `K`-linear automorphism. -/
noncomputable def ydActEquiv (g : G) : V ≃ₗ[K] V where
  toFun v := MonoidAlgebra.single g (1 : K) • v
  invFun v := MonoidAlgebra.single g⁻¹ (1 : K) • v
  left_inv v := by dsimp; rw [single_one_mul_smul, inv_mul_cancel, single_one_one_smul]
  right_inv v := by dsimp; rw [single_one_mul_smul, mul_inv_cancel, single_one_one_smul]
  map_add' _ _ := smul_add _ _ _; map_smul' r v := single_one_smul_smul g r v

@[simp, grind =] lemma ydActEquiv_apply (g : G) (v : V) :
    ydActEquiv K G V g v = MonoidAlgebra.single g (1 : K) • v := rfl

@[simp, grind =] lemma ydActEquiv_symm_apply (g : G) (v : V) :
    (ydActEquiv K G V g).symm v = MonoidAlgebra.single g⁻¹ (1 : K) • v := rfl

@[simp] lemma ydActEquiv_one : ydActEquiv K G V 1 = LinearEquiv.refl K V := by
  ext v; exact single_one_one_smul v

lemma ydActEquiv_mul (a b : G) :
    ydActEquiv K G V (a * b) = (ydActEquiv K G V b).trans (ydActEquiv K G V a) := by
  ext v; exact (single_one_mul_smul a b v).symm
end YDAction

/-- A group Yetter–Drinfeld module over `K[G]`: a `MonoidAlgebra K G`-module and
`TauCeti.Comodule K (MonoidAlgebra K G)` whose `G`-action shifts `V_h` into `V_{conjAct g h}`. -/
class YetterDrinfeldModule (K G V : Type*) [CommSemiring K] [Group G] [AddCommMonoid V]
    [Module K V] [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] : Prop where
  /-- Yetter–Drinfeld compatibility: `g • V_h ⊆ V_{g h g⁻¹}`. -/
  smul_mem_weightSpace : ∀ (g h : G) {v : V}, v ∈ weightSpace K G V h →
    MonoidAlgebra.single g (1 : K) • v ∈ weightSpace K G V (conjAct g h)

section WeightHelpers
variable {K G V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V]

private lemma weightDecomposition_of_mem_weightSpace {g : G} {v : V}
    (hv : v ∈ weightSpace K G V g) : weightDecomposition K G V v = Finsupp.single g v := by
  classical
  ext h; rw [weightDecomposition_apply, Finsupp.single_apply]; split_ifs with hh
  · subst hh; exact weightProj_of_mem hv
  · exact weightProj_of_mem_of_ne (Ne.symm hh) hv

/-- Extensionality on `V ⊗[K] V` using homogeneous left factors in `weightSpace K G V g`. -/
lemma tensor_ext_weight_left {M : Type*} [AddCommMonoid M] [Module K M]
    {f₁ f₂ : V ⊗[K] V →ₗ[K] M} (h : ∀ (g : G) {v : V} (w : V), v ∈ weightSpace K G V g →
      f₁ (v ⊗ₜ[K] w) = f₂ (v ⊗ₜ[K] w)) : f₁ = f₂ :=
  TensorProduct.ext' fun v w ↦ by
    rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, TensorProduct.sum_tmul,
      map_sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [weightDecomposition_apply]; exact h g w (weightProj_mem_weightSpace g v)

/-- Extensionality on `V ⊗[K] V` using homogeneous right factors in `weightSpace K G V g`. -/
lemma tensor_ext_weight_right {M : Type*} [AddCommMonoid M] [Module K M]
    {f₁ f₂ : V ⊗[K] V →ₗ[K] M} (h : ∀ (g : G) (w : V) {v : V}, v ∈ weightSpace K G V g →
      f₁ (w ⊗ₜ[K] v) = f₂ (w ⊗ₜ[K] v)) : f₁ = f₂ :=
  TensorProduct.ext' fun w v ↦ by
    rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, TensorProduct.tmul_sum,
      map_sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [weightDecomposition_apply]; exact h g w (weightProj_mem_weightSpace g v)

variable (K G V) in
/-- The group support `ydSupport K G V = {g : G | weightSpace K G V g ≠ ⊥}`. -/
def ydSupport : Set G := {g : G | weightSpace K G V g ≠ ⊥}

variable (K G V) in
lemma ydSupport_def : ydSupport K G V = {g : G | weightSpace K G V g ≠ ⊥} := rfl

variable (K G V) in
@[simp, grind =] lemma mem_ydSupport_iff (g : G) :
    g ∈ ydSupport K G V ↔ weightSpace K G V g ≠ ⊥ := Iff.rfl
end WeightHelpers

section YDBraiding
variable {K G V : Type*} [CommSemiring K] [Group G] [AddCommMonoid V] [Module K V]
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V]

variable (K G V) in
/-- Canonical Yetter–Drinfeld braiding equivalence `v ⊗ w ↦ (g • w) ⊗ v` for `v ∈ V_g`. -/
noncomputable def ydBraid : (V ⊗[K] V) ≃ₗ[K] (V ⊗[K] V) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ K
      (fun v w ↦ ((Finsupp.lsum K fun g : G ↦
        TensorProduct.mk K V V (MonoidAlgebra.single g (1 : K) • w)).comp
          (weightDecomposition K G V)) v)
      (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun _ _ _ ↦ by simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum,
        TensorProduct.mk_apply, smul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum,
        TensorProduct.mk_apply, single_one_smul_smul, TensorProduct.smul_tmul', Finset.smul_sum])))
    (TensorProduct.lift (LinearMap.mk₂ K
      (fun w v ↦ ((Finsupp.lsum K fun g : G ↦
        (TensorProduct.mk K V V).flip (MonoidAlgebra.single g⁻¹ (1 : K) • w)).comp
          (weightDecomposition K G V)) v)
      (fun _ _ _ ↦ by simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum,
        LinearMap.flip_apply, TensorProduct.mk_apply, smul_add, TensorProduct.tmul_add,
        Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum,
        LinearMap.flip_apply, TensorProduct.mk_apply, single_one_smul_smul, TensorProduct.tmul_smul,
        Finset.smul_sum])
      (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)))
    (tensor_ext_weight_right (G := G) fun _ _ _ hv ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, weightDecomposition_of_mem_weightSpace hv, Finsupp.lsum_single,
        LinearMap.flip_apply, TensorProduct.mk_apply, single_one_mul_smul, mul_inv_cancel,
        single_one_one_smul])
    (tensor_ext_weight_left (G := G) fun _ _ _ hv ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, weightDecomposition_of_mem_weightSpace hv, Finsupp.lsum_single,
        LinearMap.flip_apply, TensorProduct.mk_apply, single_one_mul_smul, inv_mul_cancel,
        single_one_one_smul])

/-- Formula for `ydBraid` on a pure tensor with homogeneous left factor `v ∈ V_g`. -/
theorem ydBraid_tmul_of_mem_weightSpace {g : G} {v : V} (hv : v ∈ weightSpace K G V g) (w : V) :
    ydBraid K G V (v ⊗ₜ[K] w) = (MonoidAlgebra.single g (1 : K) • w) ⊗ₜ[K] v := by
  change TensorProduct.lift _ (v ⊗ₜ[K] w) = _
  simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    weightDecomposition_of_mem_weightSpace hv, Finsupp.lsum_single, TensorProduct.mk_apply]

variable [YetterDrinfeldModule K G V]

/-- The group action sends `weightSpace K G V h` into `weightSpace K G V (conjAct g h)`. -/
theorem ydAct_mem_weightSpace (g h : G) {v : V} (hv : v ∈ weightSpace K G V h) :
    MonoidAlgebra.single g (1 : K) • v ∈ weightSpace K G V (conjAct g h) :=
  YetterDrinfeldModule.smul_mem_weightSpace g h hv

/-- Intertwining of the group action with `TauCeti.Comodule.weightProj`. -/
theorem ydAct_weightProj (g h : G) (v : V) :
    MonoidAlgebra.single g (1 : K) • weightProj K G V h v =
      weightProj K G V (conjAct g h) (MonoidAlgebra.single g (1 : K) • v) := by
  classical
  have hsum : MonoidAlgebra.single g (1 : K) • v =
      ∑ k ∈ (weightDecomposition K G V v).support,
        MonoidAlgebra.single g (1 : K) • weightProj K G V k v := by
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum]
    change ydActEquiv K G V g _ = _; rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [ydActEquiv_apply, weightDecomposition_apply]
  rw [hsum, map_sum]
  by_cases hh : h ∈ (weightDecomposition K G V v).support
  · rw [Finset.sum_eq_single h (fun k _ hkh ↦ weightProj_of_mem_of_ne
        (fun heq ↦ hkh (conjAct_right_injective g heq.symm))
        (ydAct_mem_weightSpace g k (weightProj_mem_weightSpace k v))) (fun habs ↦ absurd hh habs),
      weightProj_of_mem (ydAct_mem_weightSpace g h (weightProj_mem_weightSpace h v))]
  · rw [show weightProj K G V h v = 0 by simpa using Finsupp.notMem_support_iff.mp hh,
      smul_zero, Finset.sum_eq_zero]
    exact fun k _ ↦ weightProj_of_mem_of_ne (fun heq ↦ hh (by rwa [conjAct_right_injective g heq]))
      (ydAct_mem_weightSpace g k (weightProj_mem_weightSpace k v))

variable (K G V) in
/-- Canonical `BraidedVectorSpace K V` structure attached to a group Yetter–Drinfeld module. -/
@[instance_reducible] noncomputable def YetterDrinfeldModule.toBraidedVectorSpace :
    BraidedVectorSpace K V where
  braid := ydBraid K G V
  braid_eq := TensorProduct.ext' fun v₁ yz ↦ by
    rw [← weightDecomposition_sum (R := K) (G := G) v₁, Finsupp.sum, TensorProduct.sum_tmul,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [weightDecomposition_apply]
    have hv₁ := weightProj_mem_weightSpace (R := K) (G := G) g₁ v₁
    induction yz using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      rw [← weightDecomposition_sum (R := K) (G := G) v₂, Finsupp.sum, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [weightDecomposition_apply]
      have hv₂ := weightProj_mem_weightSpace (R := K) (G := G) g₂ v₂
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ybLeft_tmul, ybRight_tmul,
        ydBraid_tmul_of_mem_weightSpace hv₁, ydBraid_tmul_of_mem_weightSpace hv₂,
        ydBraid_tmul_of_mem_weightSpace (ydAct_mem_weightSpace g₁ g₂ hv₂),
        TensorProduct.assoc_tmul, single_one_mul_smul, conjAct_apply, inv_mul_cancel_right]
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]

/-- Any `K`-linear map between group Yetter–Drinfeld modules preserving the `G`-action and all
weight spaces is braided with respect to `YetterDrinfeldModule.toBraidedVectorSpace`. -/
theorem isBraidedLinearMap_of_ydHom {W : Type*} [AddCommMonoid W] [Module K W]
    [Module (MonoidAlgebra K G) W] [IsScalarTower K (MonoidAlgebra K G) W]
    [TauCeti.Comodule K (MonoidAlgebra K G) W] [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G W
    IsBraidedLinearMap K f := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G W
  rw [isBraidedLinearMap_iff]; refine tensor_ext_weight_left (G := G) fun g _ w hv ↦ ?_
  change ydBraid K G W (f _ ⊗ₜ[K] f w) = TensorProduct.map f f (ydBraid K G V (_ ⊗ₜ[K] w))
  rw [ydBraid_tmul_of_mem_weightSpace (hwt g hv), ydBraid_tmul_of_mem_weightSpace hv,
    TensorProduct.map_tmul, hact]
end YDBraiding

/-- The Woronowicz Nichols algebra of a group Yetter–Drinfeld module `(V, K, G)`. -/
abbrev YDNicholsAlgebra (K G V : Type*) [Field K] [Group G] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V] : Type _ :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V; BraidedNicholsAlgebra K V

/-! ### 2. Yetter–Drinfeld Submodules, Support, Simplicity, and Centralizer Representations -/

section YetterDrinfeldSubAndSupport
variable {K G V : Type*} [CommSemiring K] [Group G] [AddCommMonoid V] [Module K V]

section SubmoduleDefs
variable [Module (MonoidAlgebra K G) V] [TauCeti.Comodule K (MonoidAlgebra K G) V]

variable (K G) in
/-- A `K`-submodule `S ≤ V` stable under the `G`-action and all weight projections. -/
def IsYDSubmodule (S : Submodule K V) : Prop :=
  (∀ (g : G) ⦃v : V⦄, v ∈ S → MonoidAlgebra.single g (1 : K) • v ∈ S) ∧
    (∀ (g : G) ⦃v : V⦄, v ∈ S → weightProj K G V g v ∈ S)

variable (K G) in
lemma isYDSubmodule_def (S : Submodule K V) : IsYDSubmodule K G S =
    ((∀ (g : G) ⦃v : V⦄, v ∈ S → MonoidAlgebra.single g (1 : K) • v ∈ S) ∧
      (∀ (g : G) ⦃v : V⦄, v ∈ S → weightProj K G V g v ∈ S)) := rfl

variable (K G) in
@[simp, grind =] lemma isYDSubmodule_iff (S : Submodule K V) : IsYDSubmodule K G S ↔
    (∀ (g : G) ⦃v : V⦄, v ∈ S → MonoidAlgebra.single g (1 : K) • v ∈ S) ∧
      (∀ (g : G) ⦃v : V⦄, v ∈ S → weightProj K G V g v ∈ S) := Iff.rfl

/-- Every Yetter–Drinfeld submodule defines a `TauCeti.Subcomodule K (MonoidAlgebra K G) V`. -/
def IsYDSubmodule.toSubcomodule {S : Submodule K V} (hS : IsYDSubmodule K G S) :
    TauCeti.Subcomodule K (MonoidAlgebra K G) V where
  carrier := S
  coact_mem' v hv := by
    classical
    refine ⟨∑ g ∈ (weightDecomposition K G V v).support,
      (⟨weightProj K G V g v, hS.2 g hv⟩ : S) ⊗ₜ[K] MonoidAlgebra.single g (1 : K), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [coact_weightProj]

/-- Induced `TauCeti.Comodule K (MonoidAlgebra K G) S` structure via `TauCeti.Subcomodule`. -/
@[instance_reducible] noncomputable def IsYDSubmodule.toComodule {S : Submodule K V}
    (hS : IsYDSubmodule K G S) : TauCeti.Comodule K (MonoidAlgebra K G) S :=
  TauCeti.Subcomodule.instComodule hS.toSubcomodule

/-- Weight spaces of a Yetter–Drinfeld submodule agree with ambient weight spaces. -/
lemma IsYDSubmodule.mem_weightSpace_iff {S : Submodule K V} (hS : IsYDSubmodule K G S)
    {g : G} {s : S} :
    let _ := hS.toComodule
    s ∈ weightSpace K G S g ↔ (s : V) ∈ weightSpace K G V g := by
  let _ := hS.toComodule
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap S.subtype Subtype.val_injective
    (M := MonoidAlgebra K G)
  have hsub : (LinearMap.rTensor (MonoidAlgebra K G) S.subtype) (TauCeti.Comodule.coact s) =
      TauCeti.Comodule.coact (s : V) :=
    TauCeti.Subcomodule.subtype_rTensor_coact hS.toSubcomodule s
  refine ⟨fun hs ↦ ?_, fun hv ↦ ?_⟩
  · rw [mem_weightSpace] at hs ⊢; rw [← hsub, hs]; rfl
  · rw [mem_weightSpace]; apply hinj; rw [hsub, mem_weightSpace.mp hv]; rfl

/-- Weight projections on a Yetter–Drinfeld submodule agree with ambient weight projections. -/
lemma IsYDSubmodule.coe_weightProj {S : Submodule K V} (hS : IsYDSubmodule K G S) (g : G) (s : S) :
    let _ := hS.toComodule
    (weightProj K G S g s : V) = weightProj K G V g s.1 := by
  let _ := hS.toComodule
  have hwt : ∀ (k : G) {v : S}, v ∈ weightSpace K G S k → S.subtype v ∈ weightSpace K G V k :=
    fun _ _ hs ↦ hS.mem_weightSpace_iff.mp hs
  have h := (TauCeti.Comodule.Hom.ofMapWeightSpace S.subtype hwt).map_weightProj g s
  rwa [← TauCeti.Comodule.Hom.coe_toLinearMap,
    TauCeti.Comodule.Hom.ofMapWeightSpace_toLinearMap] at h

variable (K G V) in
/-- A Yetter–Drinfeld module is simple if it is nontrivial with no proper nonzero YD submodules. -/
def IsSimpleYDModule : Prop :=
  Nontrivial V ∧ ∀ S : Submodule K V, IsYDSubmodule K G S → S = ⊥ ∨ S = ⊤

variable (K G V) in
lemma isSimpleYDModule_def : IsSimpleYDModule K G V =
    (Nontrivial V ∧ ∀ S : Submodule K V, IsYDSubmodule K G S → S = ⊥ ∨ S = ⊤) := rfl

variable (K G V) in
@[simp, grind =] lemma isSimpleYDModule_iff : IsSimpleYDModule K G V ↔
    Nontrivial V ∧ ∀ S : Submodule K V, IsYDSubmodule K G S → S = ⊥ ∨ S = ⊤ := Iff.rfl

/-- A Yetter–Drinfeld submodule is closed under scalar multiplication by all of `K[G]`. -/
lemma IsYDSubmodule.smul_mem [IsScalarTower K (MonoidAlgebra K G) V] {S : Submodule K V}
    (hS : IsYDSubmodule K G S) (a : MonoidAlgebra K G) {v : V} (hv : v ∈ S) : a • v ∈ S := by
  rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, Finset.sum_smul]
  refine Submodule.sum_mem S fun g _ ↦ ?_
  rw [show MonoidAlgebra.single g (a.coeff g) = a.coeff g • MonoidAlgebra.single g (1 : K) by
    simp [MonoidAlgebra.smul_single], smul_assoc]
  exact S.smul_mem (a.coeff g) (hS.1 g hv)

/-- Induced `MonoidAlgebra K G`-module structure on a Yetter–Drinfeld submodule `S`. -/
@[instance_reducible] noncomputable def IsYDSubmodule.toModule
    [IsScalarTower K (MonoidAlgebra K G) V] {S : Submodule K V} (hS : IsYDSubmodule K G S) :
    Module (MonoidAlgebra K G) S where
  smul a s := ⟨a • s.1, hS.smul_mem a s.2⟩
  one_smul s := Subtype.ext (one_smul _ s.1); mul_smul a b s := Subtype.ext (mul_smul a b s.1)
  smul_zero a := Subtype.ext (smul_zero a); smul_add a s t := Subtype.ext (smul_add a s.1 t.1)
  add_smul a b s := Subtype.ext (add_smul a b s.1); zero_smul s := Subtype.ext (zero_smul _ s.1)

/-- `IsScalarTower K (MonoidAlgebra K G) S` for a Yetter–Drinfeld submodule `S`. -/
lemma IsYDSubmodule.toIsScalarTower [IsScalarTower K (MonoidAlgebra K G) V] {S : Submodule K V}
    (hS : IsYDSubmodule K G S) : let _ := hS.toModule; IsScalarTower K (MonoidAlgebra K G) S := by
  let _ := hS.toModule; exact ⟨fun r a s ↦ Subtype.ext (smul_assoc r a s.1)⟩

/-- Induced `YetterDrinfeldModule K G S` structure on a Yetter–Drinfeld submodule `S`. -/
lemma IsYDSubmodule.toYetterDrinfeldModule [IsScalarTower K (MonoidAlgebra K G) V]
    [YetterDrinfeldModule K G V] {S : Submodule K V} (hS : IsYDSubmodule K G S) :
    let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
    YetterDrinfeldModule K G S := by
  let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
  exact ⟨fun g h _ hs ↦ hS.mem_weightSpace_iff.mpr
    (ydAct_mem_weightSpace g h (hS.mem_weightSpace_iff.mp hs))⟩

/-- The subtype inclusion of a Yetter–Drinfeld submodule is a braided linear map. -/
theorem IsYDSubmodule.isBraidedLinearMap_subtype [IsScalarTower K (MonoidAlgebra K G) V]
    [YetterDrinfeldModule K G V] {S : Submodule K V} (hS : IsYDSubmodule K G S) :
    let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
    let _ := hS.toYetterDrinfeldModule; let _ := YetterDrinfeldModule.toBraidedVectorSpace K G S
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    IsBraidedLinearMap K S.subtype := by
  let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
  let _ := hS.toYetterDrinfeldModule
  exact isBraidedLinearMap_of_ydHom S.subtype (fun _ _ ↦ rfl)
    (fun _ _ hs ↦ hS.mem_weightSpace_iff.mp hs)
end SubmoduleDefs

section SupportAndCentralizer
variable [TauCeti.Comodule K (MonoidAlgebra K G) V]

variable (K G V) in
/-- A `K[G]`-comodule has generating support if `Subgroup.closure (ydSupport K G V) = ⊤`. -/
def HasGeneratingYDSupport : Prop := Subgroup.closure (ydSupport K G V) = ⊤

variable (K G V) in
lemma hasGeneratingYDSupport_def :
    HasGeneratingYDSupport K G V = (Subgroup.closure (ydSupport K G V) = ⊤) := rfl

variable (K G V) in
@[simp, grind =] lemma hasGeneratingYDSupport_iff :
    HasGeneratingYDSupport K G V ↔ Subgroup.closure (ydSupport K G V) = ⊤ := Iff.rfl

variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [YetterDrinfeldModule K G V]

/-- `ydSupport K G V` is closed under conjugation in any group Yetter–Drinfeld module. -/
theorem conjAct_mem_ydSupport (a : G) {g : G} (hg : g ∈ ydSupport K G V) :
    conjAct a g ∈ ydSupport K G V := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
  intro hbot; have hmem := ydAct_mem_weightSpace a g hv; rw [hbot, Submodule.mem_bot] at hmem
  exact hv0 ((ydActEquiv K G V a).injective (by simpa [ydActEquiv_apply] using hmem))

variable (K G V) in
/-- The subgroup generated by `ydSupport K G V` is normal in `G`. -/
theorem normal_closure_ydSupport : (Subgroup.closure (ydSupport K G V)).Normal :=
  ⟨fun _ hn g ↦ Subgroup.closure_induction
    (fun _ hx ↦ Subgroup.subset_closure (by simpa [conjAct_apply] using conjAct_mem_ydSupport g hx))
    (by simp)
    (fun a b _ _ ha hb ↦ by
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact mul_mem ha hb)
    (fun a _ ha ↦ by
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact inv_mem ha) hn⟩

variable (K G V) in
/-- Restriction of the `G`-action to `weightSpace K G V g` as a representation of `C_G(g)`. -/
noncomputable def centralizerRep (g : G) :
    centralizer ({g} : Set G) →* (weightSpace K G V g ≃ₗ[K] weightSpace K G V g) where
  toFun c :=
    { toFun := fun w ↦ ⟨MonoidAlgebra.single c.1 (1 : K) • w.1, by
        simpa [(conjAct_eq_self_iff_commute c.1 g).mpr
          (Subgroup.mem_centralizer_iff.mp c.2 g rfl).symm] using ydAct_mem_weightSpace c.1 g w.2⟩
      invFun := fun w ↦ ⟨MonoidAlgebra.single c.1⁻¹ (1 : K) • w.1, by
        simpa [(conjAct_eq_self_iff_commute c.1⁻¹ g).mpr
          (Subgroup.mem_centralizer_iff.mp (Subgroup.inv_mem _ c.2) g rfl).symm] using
          ydAct_mem_weightSpace c.1⁻¹ g w.2⟩
      left_inv := fun w ↦ Subtype.ext (by
        dsimp; rw [single_one_mul_smul, inv_mul_cancel, single_one_one_smul])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp; rw [single_one_mul_smul, mul_inv_cancel, single_one_one_smul])
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun r w ↦ Subtype.ext (single_one_smul_smul c.1 r w.1) }
  map_one' := by ext w; exact single_one_one_smul w.1
  map_mul' a b := by ext w; exact (single_one_mul_smul a.1 b.1 w.1).symm

@[simp, grind =] lemma centralizerRep_apply_coe (g : G) (c : centralizer ({g} : Set G))
    (w : weightSpace K G V g) :
    ((centralizerRep K G V g c w : weightSpace K G V g) : V) =
      MonoidAlgebra.single c.1 (1 : K) • (w : V) := rfl
end SupportAndCentralizer

/-- Irreducibility of a centralizer representation `ρ : C_G(g) →* (W ≃ₗ[K] W)`. -/
def IsIrreducibleCentralizerRep {W : Type*} [AddCommMonoid W] [Module K W] {g : G}
    (ρ : centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) : Prop :=
  Nontrivial W ∧ ∀ S : Submodule K W,
    (∀ (c : centralizer ({g} : Set G)) ⦃w : W⦄, w ∈ S → ρ c w ∈ S) → S = ⊥ ∨ S = ⊤

lemma isIrreducibleCentralizerRep_def {W : Type*} [AddCommMonoid W] [Module K W] {g : G}
    (ρ : centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    IsIrreducibleCentralizerRep ρ = (Nontrivial W ∧ ∀ S : Submodule K W,
      (∀ (c : centralizer ({g} : Set G)) ⦃w : W⦄, w ∈ S → ρ c w ∈ S) → S = ⊥ ∨ S = ⊤) := rfl

@[simp, grind =] lemma isIrreducibleCentralizerRep_iff {W : Type*} [AddCommMonoid W] [Module K W]
    {g : G} (ρ : centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    IsIrreducibleCentralizerRep ρ ↔ Nontrivial W ∧ ∀ S : Submodule K W,
      (∀ (c : centralizer ({g} : Set G)) ⦃w : W⦄, w ∈ S → ρ c w ∈ S) → S = ⊥ ∨ S = ⊤ := Iff.rfl

variable (K G) in
/-- The trivial 1-dimensional representation of `C_G(g)` on `K`. -/
def trivialCentralizerRep (g : G) : centralizer ({g} : Set G) →* (K ≃ₗ[K] K) := 1

@[simp, grind =] lemma trivialCentralizerRep_apply (g : G)
    (c : centralizer ({g} : Set G)) (r : K) : trivialCentralizerRep K G g c r = r := rfl
end YetterDrinfeldSubAndSupport

section YetterDrinfeldField
variable {K G : Type*} [Field K] [Group G]

private lemma exists_min_finrank_submodule {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] [Nontrivial W] {P : Submodule K W → Prop} (htop : P ⊤) :
    ∃ S : Submodule K W, S ≠ ⊥ ∧ P S ∧
      ∀ T : Submodule K S, T ≠ ⊥ → P (T.map S.subtype) → T = ⊤ := by
  classical
  have hex : ∃ d, ∃ S : Submodule K W, S ≠ ⊥ ∧ P S ∧ Module.finrank K S = d :=
    ⟨Module.finrank K (⊤ : Submodule K W), ⊤, top_ne_bot, htop, rfl⟩
  obtain ⟨S, hSne, hPS, hSdim⟩ := Nat.find_spec hex
  refine ⟨S, hSne, hPS, fun T hT0 hPT ↦ ?_⟩
  have hTWne : T.map S.subtype ≠ ⊥ := by
    obtain ⟨s, hsT, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT0
    intro hbot; exact hs0 (Subtype.ext (by
      have hm : (s : W) ∈ T.map S.subtype := ⟨s, hsT, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hm))
  have hnotlt : ¬ Module.finrank K (T.map S.subtype) < Nat.find hex := fun hlt ↦
    Nat.find_min hex hlt ⟨T.map S.subtype, hTWne, hPT, rfl⟩
  have heq : Module.finrank K (T.map S.subtype) = Module.finrank K T :=
    LinearEquiv.finrank_eq (T.equivMapOfInjective S.subtype Subtype.val_injective).symm
  have hle : Module.finrank K T ≤ Module.finrank K S := Submodule.finrank_le T
  exact Submodule.eq_top_of_finrank_eq (by omega)

variable (K G) in
/-- The trivial 1-dimensional centralizer representation on a field `K` is irreducible. -/
theorem isIrreducibleCentralizerRep_trivial (g : G) :
    IsIrreducibleCentralizerRep (trivialCentralizerRep K G g) :=
  ⟨inferInstance, fun S _ ↦ (eq_or_ne S ⊥).imp_right fun h0 ↦ eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨c, hcS, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    simpa using S.smul_mem x (show (1 : K) ∈ S by
      simpa [smul_eq_mul, inv_mul_cancel₀ hc0] using S.smul_mem c⁻¹ hcS)⟩

/-- Every finite-dimensional nontrivial centralizer representation over a field contains an
irreducible subrepresentation. -/
theorem exists_irreducible_subrep_of_finite {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] [Nontrivial W] {g : G} (ρ : centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    ∃ (S : Submodule K W) (hS : ∀ (c : centralizer ({g} : Set G)) ⦃w : W⦄, w ∈ S → ρ c w ∈ S),
      IsIrreducibleCentralizerRep
        ({ toFun := fun c ↦
            { toFun := fun s ↦ ⟨ρ c s.1, hS c s.2⟩
              invFun := fun s ↦ ⟨ρ c⁻¹ s.1, hS c⁻¹ s.2⟩
              left_inv := fun s ↦ Subtype.ext (by
                change (ρ c⁻¹ * ρ c) s.1 = s.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
              right_inv := fun s ↦ Subtype.ext (by
                change (ρ c * ρ c⁻¹) s.1 = s.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
              map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
              map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
           map_one' := by ext s; simp
           map_mul' := fun a b ↦ by ext s; simp [mul_apply_eq_comp] } :
          centralizer ({g} : Set G) →* (S ≃ₗ[K] S)) := by
  obtain ⟨S, hSne, hS, hmin⟩ := exists_min_finrank_submodule
    (P := fun S : Submodule K W ↦ ∀ (c : centralizer ({g} : Set G)) ⦃w : W⦄, w ∈ S → ρ c w ∈ S)
    (fun _ _ _ ↦ trivial)
  refine ⟨S, hS, Submodule.nontrivial_iff_ne_bot.mpr hSne, fun T hT ↦
    (eq_or_ne T ⊥).imp_right fun hT0 ↦
      hmin T hT0 fun c _ ⟨s, hsT, hsw⟩ ↦ hsw ▸ ⟨⟨ρ c s.1, hS c s.2⟩, hT c hsT, rfl⟩⟩

variable {V : Type*} [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V] [TauCeti.Comodule K (MonoidAlgebra K G) V]
variable [YetterDrinfeldModule K G V]

/-- Over a characteristic-zero field, finite-dimensional Nichols algebra forces `V_1 = ⊥`. -/
theorem ydComponent_one_eq_bot_of_finite_nichols [CharZero K]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) : weightSpace K G V 1 = ⊥ := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  by_contra hne; obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv0
    (by change ydBraid K G V (v ⊗ₜ[K] v) = v ⊗ₜ[K] v
        rw [ydBraid_tmul_of_mem_weightSpace hv, single_one_one_smul]) hfin

/-- Over a characteristic-zero field, finite Nichols algebra implies `1 ∉ ydSupport`. -/
theorem one_notMem_ydSupport_of_finite_nichols [CharZero K]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) : (1 : G) ∉ ydSupport K G V := fun h ↦
  h (ydComponent_one_eq_bot_of_finite_nichols hfin)

/-- Any nontrivial YD module with finite Nichols algebra in char `0` has support element `≠ 1`. -/
theorem exists_ne_one_mem_ydSupport_of_finite_nichols [CharZero K] [Nontrivial V]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) : ∃ g ∈ ydSupport K G V, g ≠ 1 := by
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hex : ∃ g : G, weightProj K G V g v ≠ 0 := by
    by_contra! hall; apply hv0
    rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum]
    exact Finset.sum_eq_zero fun g _ ↦ by rw [weightDecomposition_apply, hall g]
  obtain ⟨g, hg⟩ := hex
  have hgs : g ∈ ydSupport K G V := fun hbot ↦ hg (by
    have hm := weightProj_mem_weightSpace (R := K) (G := G) g v
    rwa [hbot, Submodule.mem_bot] at hm)
  exact ⟨g, hgs, fun h1 ↦ one_notMem_ydSupport_of_finite_nichols hfin (h1 ▸ hgs)⟩

/-- Over a char-`0` field and a simple group `G`, nontrivial YD modules with finite Nichols algebra
have generating support. -/
theorem hasGeneratingYDSupport_of_isSimpleGroup_of_finite_nichols [CharZero K] [IsSimpleGroup G]
    [Nontrivial V] (hfin : Module.Finite K (YDNicholsAlgebra K G V)) :
    HasGeneratingYDSupport K G V := by
  obtain ⟨g, hg, hg1⟩ := exists_ne_one_mem_ydSupport_of_finite_nichols hfin
  exact (normal_closure_ydSupport K G V).eq_bot_or_eq_top.resolve_left fun hbot ↦
    hg1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure hg))

/-- Every finite-dimensional nontrivial group YD module contains a simple YD submodule whose
inclusion is braided. -/
theorem exists_simple_ydSubmodule_of_finite [Module.Finite K V] [Nontrivial V] :
    ∃ (S : Submodule K V) (hS : IsYDSubmodule K G S),
      let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
      let _ := hS.toYetterDrinfeldModule; let _ := YetterDrinfeldModule.toBraidedVectorSpace K G S
      let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
      IsSimpleYDModule K G S ∧ IsBraidedLinearMap K S.subtype := by
  obtain ⟨S, hSne, hS, hmin⟩ := exists_min_finrank_submodule (P := IsYDSubmodule K G (V := V))
    ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
  let _ := hS.toYetterDrinfeldModule
  exact ⟨S, hS, ⟨Submodule.nontrivial_iff_ne_bot.mpr hSne, fun T hT ↦
    (eq_or_ne T ⊥).imp_right fun hT0 ↦ hmin T hT0
      ⟨fun g _ ⟨s, hsT, hsv⟩ ↦
        hsv ▸ ⟨MonoidAlgebra.single g (1 : K) • s, hT.1 g hsT, rfl⟩,
       fun g _ ⟨s, hsT, hsv⟩ ↦
        hsv ▸ ⟨weightProj K G S g s, hT.2 g hsT, hS.coe_weightProj g s⟩⟩⟩,
    hS.isBraidedLinearMap_subtype⟩
end YetterDrinfeldField


/-- Every nontrivial `K[G]`-comodule has at least one group element in its support. -/
theorem exists_mem_ydSupport_of_nontrivial {K G V : Type*} [CommSemiring K] [AddCommMonoid V]
    [Module K V] [TauCeti.Comodule K (MonoidAlgebra K G) V] [Nontrivial V] :
    ∃ g : G, g ∈ ydSupport K G V := by
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hex : ∃ g : G, weightProj K G V g v ≠ 0 := by
    by_contra! hall; apply hv0
    rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum]
    exact Finset.sum_eq_zero fun g _ ↦ by rw [weightDecomposition_apply, hall g]
  obtain ⟨g, hg⟩ := hex
  exact ⟨g, fun hbot ↦ hg (by
    have hm := weightProj_mem_weightSpace (R := K) (G := G) g v
    rwa [hbot, Submodule.mem_bot] at hm)⟩

end NicholsAlgebra
