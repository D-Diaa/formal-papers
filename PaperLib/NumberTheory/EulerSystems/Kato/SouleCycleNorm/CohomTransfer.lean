/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Lattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Normal

import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Additive Wrapper, Conjugation Quotient Actions, and `G₀` Reduction Helpers

This file provides reusable representation-theoretic and Grothendieck-group transfer helpers for
continuous cohomology of discrete modules over profinite groups:
1. The additive wrapper `CohomAddGroup A`, which strips `TopModuleCat`'s `Module ℤ` instance so
   `AddCommGroup.toIntModule` is the unique `ℤ`-module structure in `latticeDefect` and
   `reductionK0`.
2. The conjugation quotient `DistribMulAction` of `H ≃* G ⧸ V` on
   `continuousCohomology n (ofDiscreteModule ℤ V M)`.
3. Finiteness transport for `M / p M` and `M[p]` across additive equivalences, identification of
   `reductionK0` on `ZMod p`-modules, equivariant group-algebra linear maps `repAsModuleMap`,
   additivity in `ExactK0` for equivariant short exact sequences, and identification of
   `coeffMap (p • id)` with `p • ·`.

## Main definitions

* `CohomAddGroup`, `cohomAddGroupEquiv`: additive wrapper stripping extra `Module ℤ` instances.
* `conjQuotDistribMulAction`: conjugation action of `H ≃* G ⧸ V` on `Hⁿ(V, M)`.
* `repAsModuleMap`: `(ZMod p)[H]`-linear map induced by an `H`-equivariant additive map.

## Main results

* `conjQuotDistribMulAction_mk`: evaluation of `conjQuotDistribMulAction` on cosets.
* `finite_quotSMulTop_of_addEquiv`, `finite_torsionBy_of_addEquiv`: finiteness transport for
  `M / p M` and `M[p]`.
* `reductionK0_eq_of_zmod`, `exactK0_shortExact_of_distribMulActionHom`: `G₀(𝔽_p[H])` reduction
  and short-exact-sequence additivity.
* `coeffMap_nsmul_eq`: `coeffMap` of multiplication by `p` equals `p • ·` on continuous cohomology.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Grundlehren 323, Springer,
  Ch. I and Ch. VIII §7.
* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42, Springer, Ch. 16.
-/

public section

noncomputable section

open CategoryTheory Function Module TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra Pointwise TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

section CohomAddGroupWrapper

private theorem conjNormalMap_eq_id_of_mem' {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : Subgroup G) [V.Normal] [CompactSpace V]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] {v : G} (hv : v ∈ V) (n : ℕ) :
    TauCeti.ContinuousCohomology.conjNormalMap V M v n = 𝟙 _ := by
  let vV : V := ⟨v, hv⟩
  let c : V →ₜ* V := ContinuousMonoidHom.toContinuousMonoidHom
    (ContinuousAut.conjNormal v⁻¹ : ContinuousAut V)
  have hc : ∀ x : V, c x = vV⁻¹ * x * vV := fun x ↦ Subtype.ext (by simp [c, vV])
  have hBm : ∀ m : M, (TauCeti.ContinuousCohomology.conjNormalPair V M v).hom m = vV • m :=
    fun m ↦ TauCeti.ContinuousCohomology.conjNormalPair_hom_apply V M v m
  rw [TauCeti.ContinuousCohomology.conjNormalMap_def]
  exact TauCeti.ContinuousCohomology.map_eq_id_of_inner (X := ofDiscreteModule ℤ V M) vV c hc
    (TauCeti.ContinuousCohomology.conjNormalPair V M v) hBm n

/-- Additive-group wrapper stripping `TopModuleCat`'s `Module ℤ` instance so
`AddCommGroup.toIntModule` is the unique `ℤ`-module structure in `latticeDefect` and
`reductionK0`. -/
structure CohomAddGroup (A : Type) : Type where
  /-- Underlying element of `A`. -/
  val : A

/-- Extensionality for `CohomAddGroup`. -/
@[ext]
theorem CohomAddGroup.ext {A : Type} {x y : CohomAddGroup A} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Additive commutative group structure on `CohomAddGroup A`. -/
instance instAddCommGroupCohomAddGroup {A : Type} [AddCommGroup A] :
    AddCommGroup (CohomAddGroup A) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := CohomAddGroup.ext (add_assoc a.val b.val c.val)
  zero_add a := CohomAddGroup.ext (zero_add a.val)
  add_zero a := CohomAddGroup.ext (add_zero a.val)
  nsmul_zero a := CohomAddGroup.ext (zero_nsmul a.val)
  nsmul_succ n a := CohomAddGroup.ext (succ_nsmul a.val n)
  zsmul_zero' a := CohomAddGroup.ext (zero_zsmul a.val)
  zsmul_succ' n a := CohomAddGroup.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := CohomAddGroup.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := CohomAddGroup.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := CohomAddGroup.ext (neg_add_cancel a.val)
  add_comm a b := CohomAddGroup.ext (add_comm a.val b.val)

/-- Distributive monoid action on `CohomAddGroup A` transported from `A`. -/
@[expose, instance_reducible]
def instDistribMulActionCohomAddGroup {H A : Type} [Monoid H] [AddCommGroup A]
    [DistribMulAction H A] : DistribMulAction H (CohomAddGroup A) where
  smul h x := ⟨h • x.val⟩
  one_smul x := CohomAddGroup.ext (one_smul H x.val)
  mul_smul h₁ h₂ x := CohomAddGroup.ext (mul_smul h₁ h₂ x.val)
  smul_zero h := CohomAddGroup.ext (smul_zero h)
  smul_add h x y := CohomAddGroup.ext (smul_add h x.val y.val)

/-- Underlying coordinate of the transported action on `CohomAddGroup A`. -/
theorem cohomAddGroup_smul_val {H A : Type} [Monoid H] [AddCommGroup A]
    [DistribMulAction H A] (h : H) (x : CohomAddGroup A) :
    let _ : DistribMulAction H (CohomAddGroup A) := instDistribMulActionCohomAddGroup
    (h • x).val = h • x.val := by
  rfl

/-- Canonical additive equivalence `CohomAddGroup A ≃+ A`. -/
@[expose]
def cohomAddGroupEquiv (A : Type) [AddCommGroup A] : CohomAddGroup A ≃+ A where
  toFun := CohomAddGroup.val
  invFun := CohomAddGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Forward evaluation of `cohomAddGroupEquiv`. -/
@[simp]
theorem cohomAddGroupEquiv_apply {A : Type} [AddCommGroup A] (x : CohomAddGroup A) :
    cohomAddGroupEquiv A x = x.val := by
  rfl

/-- Inverse evaluation of `cohomAddGroupEquiv`. -/
@[simp]
theorem cohomAddGroupEquiv_symm_apply {A : Type} [AddCommGroup A] (x : A) :
    (cohomAddGroupEquiv A).symm x = ⟨x⟩ := by
  rfl

/-- Conjugation action of `H ≃* G ⧸ V` on `continuousCohomology n (ofDiscreteModule ℤ V M)`. -/
@[instance_reducible]
def conjQuotDistribMulAction {G H M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V]
    [Group H] (e : (G ⧸ V) ≃* H)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] (n : ℕ) :
    DistribMulAction H (continuousCohomology n (ofDiscreteModule ℤ V M)) := by
  let qAct (q : G ⧸ V) : continuousCohomology n (ofDiscreteModule ℤ V M) →+
      continuousCohomology n (ofDiscreteModule ℤ V M) :=
    Quotient.liftOn' q
      (fun g ↦ (TauCeti.ContinuousCohomology.conjNormalMap V M g n).hom.toAddMonoidHom)
      fun g₁ g₂ h ↦ by
        have hv : g₁⁻¹ * g₂ ∈ V := QuotientGroup.leftRel_apply.mp h
        refine AddMonoidHom.ext fun w ↦ ?_
        have heq : g₁ * (g₁⁻¹ * g₂) = g₂ := mul_inv_cancel_left g₁ g₂
        have h1 := congrArg (fun φ ↦ φ.hom w)
          (TauCeti.ContinuousCohomology.conjNormalMap_comp V M (g₁⁻¹ * g₂) g₁ n)
        rw [heq, conjNormalMap_eq_id_of_mem' V hv n, CategoryTheory.Category.id_comp] at h1
        exact h1
  refine
    { smul := fun h w ↦ qAct (e.symm h) w
      one_smul := fun w ↦ by
        change qAct (e.symm 1) w = w
        rw [_root_.map_one]
        change (TauCeti.ContinuousCohomology.conjNormalMap V M 1 n).hom w = w
        rw [TauCeti.ContinuousCohomology.conjNormalMap_one]
        rfl
      mul_smul := fun h₁ h₂ w ↦ by
        obtain ⟨q₁, rfl⟩ := e.surjective h₁
        obtain ⟨q₂, rfl⟩ := e.surjective h₂
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        change qAct (e.symm (e (QuotientGroup.mk g₁) * e (QuotientGroup.mk g₂))) w =
          qAct (e.symm (e (QuotientGroup.mk g₁))) (qAct (e.symm (e (QuotientGroup.mk g₂))) w)
        rw [_root_.map_mul, e.symm_apply_apply, e.symm_apply_apply, ← QuotientGroup.mk_mul]
        exact (congrArg (fun φ ↦ φ.hom w)
          (TauCeti.ContinuousCohomology.conjNormalMap_comp V M g₂ g₁ n)).symm
      smul_zero := fun h ↦ _root_.map_zero (qAct (e.symm h))
      smul_add := fun h a b ↦ _root_.map_add (qAct (e.symm h)) a b }

/-- Evaluation of `conjQuotDistribMulAction` on a coset image `e (QuotientGroup.mk g)`. -/
theorem conjQuotDistribMulAction_mk {G H M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : Subgroup G) [V.Normal] [CompactSpace V] [Group H]
    (e : (G ⧸ V) ≃* H) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] (n : ℕ) (g : G)
    (w : continuousCohomology n (ofDiscreteModule ℤ V M)) :
    @HSMul.hSMul H _ _
      (@instHSMul _ _ (conjQuotDistribMulAction V e n).toSMul)
      (e (QuotientGroup.mk g)) w =
      (TauCeti.ContinuousCohomology.conjNormalMap V M g n).hom w := by
  change Quotient.liftOn' (e.symm (e (QuotientGroup.mk g)))
      (fun x ↦ (TauCeti.ContinuousCohomology.conjNormalMap V M x n).hom.toAddMonoidHom) _ w =
    (TauCeti.ContinuousCohomology.conjNormalMap V M g n).hom w
  rw [e.symm_apply_apply]
  rfl

/-- Transport of finiteness of `M / p M` along an additive equivalence `A ≃+ B`. -/
theorem finite_quotSMulTop_of_addEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) [Finite (QuotSMulTop (p : ℤ) A)] :
    Finite (QuotSMulTop (p : ℤ) B) := by
  let qMap : QuotSMulTop (p : ℤ) A →ₗ[ℤ] QuotSMulTop (p : ℤ) B :=
    Submodule.liftQ ((p : ℤ) • (⊤ : Submodule ℤ A))
      ((Submodule.mkQ ((p : ℤ) • (⊤ : Submodule ℤ B))).comp e.toAddMonoidHom.toIntLinearMap)
      fun a ha ↦ by
        rcases (Submodule.mem_smul_pointwise_iff_exists a (p : ℤ) ⊤).mp ha with ⟨b, _, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have he : e.toAddMonoidHom.toIntLinearMap ((p : ℤ) • b) =
            (p : ℤ) • e.toAddMonoidHom.toIntLinearMap b :=
          _root_.map_smul e.toAddMonoidHom.toIntLinearMap (p : ℤ) b
        rw [he]
        exact Submodule.smul_mem_pointwise_smul
          (e.toAddMonoidHom.toIntLinearMap b) (p : ℤ) ⊤ trivial
  refine Finite.of_surjective qMap fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨Submodule.Quotient.mk (e.symm x), ?_⟩
  change Submodule.Quotient.mk (e (e.symm x)) = Submodule.Quotient.mk x
  rw [e.apply_symm_apply]

/-- Transport of finiteness of `M[p]` along an additive equivalence `A ≃+ B`. -/
theorem finite_torsionBy_of_addEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) [Finite (Submodule.torsionBy ℤ A (p : ℤ))] :
    Finite (Submodule.torsionBy ℤ B (p : ℤ)) := by
  let f : Submodule.torsionBy ℤ B (p : ℤ) → Submodule.torsionBy ℤ A (p : ℤ) :=
    fun x ↦ ⟨e.symm x.1, by
      change (p : ℤ) • e.symm x.1 = 0
      rw [← _root_.map_zsmul]
      have hx : (p : ℤ) • x.1 = 0 := x.2
      rw [hx, _root_.map_zero]⟩
  exact Finite.of_injective f fun a b h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h))

private def zmodBaseChangeRepEquiv {p : ℕ} [Fact p.Prime] {H W : Type} [Monoid H]
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction H W] :
    (Representation.baseChange (ZMod p) (Representation.ofDistribMulAction ℤ H W)).Equiv
      (Representation.ofDistribMulAction (ZMod p) H W) := by
  have _ : SMulCommClass H (ZMod p) W := inferInstance
  let fwd : (ZMod p ⊗[ℤ] W) →ₗ[ZMod p] W :=
    LinearMap.liftBaseChange (ZMod p) (LinearMap.id : W →ₗ[ℤ] W)
  let bwd : W →ₗ[ZMod p] (ZMod p ⊗[ℤ] W) :=
    { toFun := fun w ↦ (1 : ZMod p) ⊗ₜ[ℤ] w
      map_add' := fun a b ↦ TensorProduct.tmul_add 1 a b
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply]
        have hc : c • w = (c.val : ℤ) • w := by
          rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        rw [hc, TensorProduct.tmul_smul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
          ZMod.natCast_zmod_val] }
  let eLin : (ZMod p ⊗[ℤ] W) ≃ₗ[ZMod p] W := LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun w ↦ by
      change fwd (1 ⊗ₜ[ℤ] w) = w
      simp [fwd])
    (LinearMap.restrictScalars_injective ℤ <| TensorProduct.ext' fun c w ↦ by
      change (1 : ZMod p) ⊗ₜ[ℤ] (c • w) = c ⊗ₜ[ℤ] w
      have hc : c • w = (c.val : ℤ) • w := by
        rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [hc, TensorProduct.tmul_smul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ZMod.natCast_zmod_val, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
  refine Representation.Equiv.mk eLin fun h ↦ LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul c w =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.baseChange_apply,
      LinearMap.baseChange_tmul]
    change fwd (c ⊗ₜ[ℤ] (h • w)) = h • fwd (c ⊗ₜ[ℤ] w)
    simp only [fwd, LinearMap.liftBaseChange_tmul, LinearMap.id_apply]
    exact (smul_comm h c w).symm
  | add x y hx hy =>
    simp only [_root_.map_add] at hx hy ⊢
    rw [hx, hy]

/-- For a finite `ZMod p`-module `W` with `H`-action, `reductionK0` recovers `[W]` in
`G₀(𝔽_p[H])`. -/
theorem reductionK0_eq_of_zmod {p : ℕ} [Fact p.Prime] {H W : Type} [Monoid H]
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction H W] [Finite W] :
    have _ : Module.Finite (ZMod p) W := Module.Finite.of_finite
    have _ : Module.Finite ℤ W := AddMonoid.FG.to_moduleFinite_int
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H W).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    reductionK0 (ZMod p) (Representation.ofDistribMulAction ℤ H W) =
      ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H W).asModule) := by
  have _ : Module.Finite (ZMod p) W := Module.Finite.of_finite
  have _ : Module.Finite ℤ W := AddMonoid.FG.to_moduleFinite_int
  have _ : Module.Finite (ZMod p)[H]
      (Representation.ofDistribMulAction (ZMod p) H W).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  dsimp only
  rw [reductionK0_def]
  exact ExactK0.of_congr
    (Representation.asModuleLinearEquivOfEquiv (zmodBaseChangeRepEquiv (p := p) (H := H)
      (W := W))).toFGModuleCatIso

/-- `(ZMod p)[H]`-linear map induced by an `H`-equivariant additive map between `ZMod p`-modules. -/
def repAsModuleMap {p : ℕ} {H A B : Type} [Monoid H]
    [AddCommGroup A] [Module (ZMod p) A] [DistribMulAction H A]
    [AddCommGroup B] [Module (ZMod p) B] [DistribMulAction H B]
    (f : A →+[H] B) :
    (Representation.ofDistribMulAction (ZMod p) H A).asModule →ₗ[(ZMod p)[H]]
      (Representation.ofDistribMulAction (ZMod p) H B).asModule :=
  let fLin : A →ₗ[ZMod p] B := AddMonoidHom.toZModLinearMap p f.toAddMonoidHom
  Representation.IntertwiningMap.equivLinearMapAsModule _ _
    ⟨fLin, fun h ↦ LinearMap.ext fun a ↦ (_root_.map_smul f h a)⟩

/-- Bijectivity of `repAsModuleMap` follows directly from bijectivity of the underlying map `f`. -/
theorem repAsModuleMap_bijective {p : ℕ} {H A B : Type} [Monoid H]
    [AddCommGroup A] [Module (ZMod p) A] [DistribMulAction H A]
    [AddCommGroup B] [Module (ZMod p) B] [DistribMulAction H B]
    {f : A →+[H] B} (hf : Bijective f) : Bijective (repAsModuleMap (p := p) f) := by
  exact hf

/-- Additivity in `G₀(𝔽_p[H])` for an `H`-equivariant short exact sequence of finite
`ZMod p`-modules. -/
theorem exactK0_shortExact_of_distribMulActionHom {p : ℕ} [Fact p.Prime]
    {H A B C : Type} [Monoid H]
    [AddCommGroup A] [Module (ZMod p) A] [DistribMulAction H A] [Finite A]
    [AddCommGroup B] [Module (ZMod p) B] [DistribMulAction H B] [Finite B]
    [AddCommGroup C] [Module (ZMod p) C] [DistribMulAction H C] [Finite C]
    (f : A →+[H] B) (g : B →+[H] C)
    (hf : Injective f) (hfg : Exact f g) (hg : Surjective g) :
    have _ : Module.Finite (ZMod p) A := Module.Finite.of_finite
    have _ : Module.Finite (ZMod p) B := Module.Finite.of_finite
    have _ : Module.Finite (ZMod p) C := Module.Finite.of_finite
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H A).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H B).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H C).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    (ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H B).asModule) :
      ExactK0 (finiteModulesExactStructure (ZMod p)[H])) =
      ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H A).asModule) +
      ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H C).asModule) := by
  have _ : Module.Finite (ZMod p) A := Module.Finite.of_finite
  have _ : Module.Finite (ZMod p) B := Module.Finite.of_finite
  have _ : Module.Finite (ZMod p) C := Module.Finite.of_finite
  have _ : Module.Finite (ZMod p)[H]
      (Representation.ofDistribMulAction (ZMod p) H A).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  have _ : Module.Finite (ZMod p)[H]
      (Representation.ofDistribMulAction (ZMod p) H B).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  have _ : Module.Finite (ZMod p)[H]
      (Representation.ofDistribMulAction (ZMod p) H C).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  dsimp only
  rw [exactK0_of_eq_range_add_range (ZMod p)[H] (f := repAsModuleMap f) (g := repAsModuleMap g) hfg,
    exactK0_of_range_of_injective (ZMod p)[H] hf,
    exactK0_of_range_of_surjective (ZMod p)[H] hg]

/-- The induced coefficient map on continuous cohomology of multiplication by `p` equals `p • ·`. -/
theorem coeffMap_nsmul_eq {G U : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] (p : ℕ) (proj : U →+ U)
    (hproj_smul : ∀ (g : G) (u : U), proj (g • u) = g • proj u)
    (hproj_eq : ∀ u : U, proj u = p • u) (n : ℕ)
    (w : continuousCohomology n (ofDiscreteModule ℤ G U)) :
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap proj.toIntLinearMap hproj_smul) n).hom w = p • w := by
  let idR := CategoryTheory.CategoryStruct.id (ofDiscreteModule ℤ G U)
  have hf : ofDiscreteModuleMap proj.toIntLinearMap hproj_smul = p • idR := by
    ext u
    exact hproj_eq u
  have hmap : TauCeti.ContinuousCohomology.coeffMap (p • idR) n =
      p • TauCeti.ContinuousCohomology.coeffMap idR n :=
    (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ G n).map_nsmul
  rw [← hf, TauCeti.ContinuousCohomology.coeffMap_id] at hmap
  have hw := congrArg (fun φ ↦ φ.hom w) hmap
  simpa [TopModuleCat.hom_id, TopModuleCat.hom_nsmul] using hw

end CohomAddGroupWrapper

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
