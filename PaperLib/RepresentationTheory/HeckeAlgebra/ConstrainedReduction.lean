/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Constrained Reduction, Hecke-Type Endomorphism Algebras, and Whittaker Adjunction

Given a commutative ring `k`, an associative unital `k`-algebra `A`, a `k`-subalgebra `B ≤ A`, and
a `k`-algebra character `χ : B →ₐ[k] k`, quantum constrained reduction (Hecke-type / Whittaker
reduction) attaches to `(A, B, χ)` the induced left `A`-module `Q_χ = A ⊗_B k_χ`
(`ConstrainedReduction.InducedCharacterModule A χ` `≃ₗ[A]` `A ⧸ I_χ`), the Whittaker semi-invariant
functor `V ↦ V_χ` (`ConstrainedReduction.whittakerSubmodule B χ V`), the Hecke reduction algebra
`Hk(A, B, χ) = (End_A(Q_χ))ᵐᵒᵖ` (`ConstrainedReduction.HeckeReductionAlgebra A χ`, isomorphic to
`NormalizerQuotient A χ`), the bimodule induction `Q_χ ⊗_{Hk} W`
(`ConstrainedReduction.InduceFromHecke A χ W`) with its Hom-tensor adjunction, and finite-rank
divisibility and matrix-algebra decompositions `A ≃ₐ[k] Matrix ι ι (Hk(A, B, χ))`.

## Main declarations

* `ConstrainedReduction.CharacterModule`, `ConstrainedReduction.InducedCharacterModule`,
  `ConstrainedReduction.characterLeftIdeal`, `ConstrainedReduction.inducedQuotientLinearEquiv`.
* `ConstrainedReduction.whittakerSubmodule`, `ConstrainedReduction.whittakerHomBLinearEquiv`,
  `ConstrainedReduction.whittakerHomALinearEquiv`.
* `ConstrainedReduction.HeckeReductionAlgebra`, `ConstrainedReduction.idealNormalizer`,
  `ConstrainedReduction.NormalizerQuotient`, `ConstrainedReduction.heckeNormalizerAlgEquiv`.
* `ConstrainedReduction.InduceFromHecke`, `ConstrainedReduction.induceFromHeckeAdjunction`,
  `ConstrainedReduction.heckeUnit`, `ConstrainedReduction.homInduceFromHeckeLinearEquiv`.
* `ConstrainedReduction.dvd_finrank_of_linearEquiv_cofree`,
  `ConstrainedReduction.algEquivMatrixHeckeOfPiEquiv`,
  `ConstrainedReduction.matrixTwoHeckeAlgEquiv`.
-/

public noncomputable section

open scoped TensorProduct
open MulOpposite

namespace ConstrainedReduction

universe u v w w'

private lemma smul_comm_of_tower {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (a : A) (r : k) (m : M) : a • (r • m) = r • (a • m) := by
  rw [← algebraMap_smul A r m, ← algebraMap_smul A r (a • m), smul_smul, smul_smul,
    Algebra.commutes]

/-- Induced `k`-algebra homomorphism `A →ₐ[k] End_k((M ⊗[k] N) ⧸ P)` whenever `P` is stable under
left `A`-multiplication on the first tensor factor `M`. -/
def quotTensorLeftAlgHom {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    {N : Type*} [AddCommGroup N] [Module k N] (P : Submodule k (M ⊗[k] N))
    (hP : ∀ a : A, P ≤ P.comap (LinearMap.rTensor N (Algebra.lsmul k k M a))) :
    A →ₐ[k] Module.End k ((M ⊗[k] N) ⧸ P) where
  toFun a := Submodule.mapQ P P (LinearMap.rTensor N (Algebra.lsmul k k M a)) (hP a)
  map_one' := Submodule.linearMap_qext P (TensorProduct.ext' fun _ _ ↦ by simp)
  map_mul' _ _ := Submodule.linearMap_qext P (TensorProduct.ext' fun _ _ ↦ by simp)
  map_zero' := Submodule.linearMap_qext P (TensorProduct.ext' fun _ _ ↦ by simp)
  map_add' _ _ := Submodule.linearMap_qext P (TensorProduct.ext' fun _ _ ↦ by simp)
  commutes' r := Submodule.linearMap_qext P (TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.rTensor_tmul, Algebra.lsmul_coe, Algebra.algebraMap_eq_smul_one]
    rw [smul_assoc, one_smul, ← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul]
    rfl)

/-! ### 1. Rank-one character module, character left ideal, and balanced induced module -/

section Induced

/-- The rank-one left `B`-module `k_χ` attached to `χ : B →ₐ[k] k` (`b • x = χ b * x`). -/
structure CharacterModule {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {B : Subalgebra k A} (χ : B →ₐ[k] k) : Type u where
  /-- The underlying scalar in `k`. -/
  val : k

namespace CharacterModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
variable {B : Subalgebra k A} {χ : B →ₐ[k] k}

/-- Extensionality for `CharacterModule χ`. -/
@[ext] theorem ext {x y : CharacterModule χ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Zero element of `CharacterModule χ`. -/
instance instZero : Zero (CharacterModule χ) := ⟨⟨0⟩⟩

/-- Unit scalar element `1` of `CharacterModule χ`. -/
instance instOne : One (CharacterModule χ) := ⟨⟨1⟩⟩

/-- Addition on `CharacterModule χ`. -/
instance instAdd : Add (CharacterModule χ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `CharacterModule χ`. -/
instance instNeg : Neg (CharacterModule χ) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `CharacterModule χ`. -/
instance instSub : Sub (CharacterModule χ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Natural scalar multiplication on `CharacterModule χ`. -/
instance instSMulNat : SMul ℕ (CharacterModule χ) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Integer scalar multiplication on `CharacterModule χ`. -/
instance instSMulInt : SMul ℤ (CharacterModule χ) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Base-ring `k`-action on `CharacterModule χ`. -/
instance instSMulBase : SMul k (CharacterModule χ) := ⟨fun r x ↦ ⟨r * x.val⟩⟩

/-- Character `B`-action `b • x = χ b * x` on `CharacterModule χ`. -/
instance instSMulSubalgebra : SMul B (CharacterModule χ) := ⟨fun b x ↦ ⟨χ b * x.val⟩⟩

@[simp] theorem zero_val : (0 : CharacterModule χ).val = 0 := (rfl)

@[simp] theorem one_val : (1 : CharacterModule χ).val = 1 := (rfl)

@[simp] theorem add_val (x y : CharacterModule χ) : (x + y).val = x.val + y.val := (rfl)

@[simp] theorem neg_val (x : CharacterModule χ) : (-x).val = -x.val := (rfl)

@[simp] theorem sub_val (x y : CharacterModule χ) : (x - y).val = x.val - y.val := (rfl)

@[simp] theorem smul_k_val (r : k) (x : CharacterModule χ) : (r • x).val = r * x.val := (rfl)

@[simp] theorem smul_B_val (b : B) (x : CharacterModule χ) : (b • x).val = χ b * x.val := (rfl)

/-- Additive group structure on `CharacterModule χ`. -/
instance instAddCommGroup : AddCommGroup (CharacterModule χ) where
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val); add_zero x := ext (add_zero x.val)
  nsmul := (· • ·); nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n); zsmul := (· • ·)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val); add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)

/-- Base `k`-module structure on `CharacterModule χ`. -/
instance instModuleBase : Module k (CharacterModule χ) where
  one_smul x := ext (one_mul x.val); mul_smul r s x := ext (mul_assoc r s x.val)
  smul_zero r := ext (mul_zero r); smul_add r x y := ext (mul_add r x.val y.val)
  add_smul r s x := ext (add_mul r s x.val); zero_smul x := ext (zero_mul x.val)

/-- Left `B`-module structure on `CharacterModule χ` via `χ`. -/
instance instModuleSubalgebra : Module B (CharacterModule χ) where
  one_smul x := ext (by simp); mul_smul b₁ b₂ x := ext (by simp [mul_assoc])
  smul_zero b := ext (mul_zero (χ b)); smul_add b x y := ext (mul_add (χ b) x.val y.val)
  add_smul b₁ b₂ x := ext (by simp [add_mul]); zero_smul _ := ext (by simp)

/-- Scalar-tower compatibility between `k` and `B` on `CharacterModule χ`. -/
instance instIsScalarTower : IsScalarTower k B (CharacterModule χ) where
  smul_assoc r b x := ext (by simp [Algebra.smul_def, mul_assoc])

/-- Commutativity of `k`- and `B`-actions on `CharacterModule χ`. -/
instance instSMulCommClassKB : SMulCommClass k B (CharacterModule χ) where
  smul_comm r b x := ext (by simp [mul_left_comm])

/-- Symmetric commutativity of `B`- and `k`-actions on `CharacterModule χ`. -/
instance instSMulCommClassBK : SMulCommClass B k (CharacterModule χ) :=
  SMulCommClass.symm k B (CharacterModule χ)

/-- The canonical `k`-linear equivalence `k_χ ≃ₗ[k] k`. -/
def equivScalar (χ : B →ₐ[k] k) : CharacterModule χ ≃ₗ[k] k where
  toFun := val; invFun c := ⟨c⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem equivScalar_apply (x : CharacterModule χ) : equivScalar χ x = x.val := (rfl)

@[simp] theorem equivScalar_symm_apply (c : k) : (equivScalar χ).symm c = ⟨c⟩ := (rfl)

theorem eq_val_smul_one (x : CharacterModule χ) : x = x.val • (1 : CharacterModule χ) :=
  ext (by simp)

end CharacterModule

variable {k : Type u} [CommRing k]

/-- The `B`-balancing `k`-submodule of `A ⊗[k] k_χ` spanned by `(a * b) ⊗ c - a ⊗ (b • c)`. -/
def balancedSubmodule (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : Submodule k (A ⊗[k] CharacterModule χ) :=
  Submodule.span k
    { z | ∃ (a : A) (b : B) (c : CharacterModule χ), z = (a * (b : A)) ⊗ₜ[k] c - a ⊗ₜ[k] (b • c) }

/-- The induced left `A`-module `Q_χ = A ⊗_B k_χ`, constructed as the quotient of `A ⊗[k] k_χ` by
the `B`-balancing submodule without assuming commutativity of `B`. -/
def InducedCharacterModule (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : Type (max u v) :=
  (A ⊗[k] CharacterModule χ) ⧸ balancedSubmodule A χ

section InducedInstances
variable {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A}

/-- Additive group structure on `InducedCharacterModule A χ`. -/
instance instAddCommGroupInduced (χ : B →ₐ[k] k) : AddCommGroup (InducedCharacterModule A χ) :=
  inferInstanceAs (AddCommGroup ((A ⊗[k] CharacterModule χ) ⧸ balancedSubmodule A χ))

/-- Base `k`-module structure on `InducedCharacterModule A χ`. -/
instance instModuleBaseInduced (χ : B →ₐ[k] k) : Module k (InducedCharacterModule A χ) :=
  inferInstanceAs (Module k ((A ⊗[k] CharacterModule χ) ⧸ balancedSubmodule A χ))

/-- Structural `k`-algebra action `A →ₐ[k] End_k(Q_χ)` on `InducedCharacterModule A χ`. -/
def inducedLeftAlgHom (χ : B →ₐ[k] k) : A →ₐ[k] Module.End k (InducedCharacterModule A χ) :=
  quotTensorLeftAlgHom (balancedSubmodule A χ) fun a₀ ↦ by
    rw [balancedSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, c, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, LinearMap.rTensor_tmul,
      Algebra.lsmul_coe]
    exact Submodule.subset_span ⟨a₀ * a, b, c, by simp [smul_eq_mul, mul_assoc]⟩

/-- Left `A`-module structure on `InducedCharacterModule A χ`. -/
instance instModuleInduced (χ : B →ₐ[k] k) : Module A (InducedCharacterModule A χ) :=
  Module.compHom (InducedCharacterModule A χ) (inducedLeftAlgHom χ).toRingHom

/-- Commutativity of `A`- and `k`-actions on `InducedCharacterModule A χ`. -/
instance instSMulCommClassAKInduced (χ : B →ₐ[k] k) :
    SMulCommClass A k (InducedCharacterModule A χ) where
  smul_comm a₀ r q := (inducedLeftAlgHom χ a₀).map_smul r q

/-- Symmetric commutativity of `k`- and `A`-actions on `InducedCharacterModule A χ`. -/
instance instSMulCommClassKAInduced (χ : B →ₐ[k] k) :
    SMulCommClass k A (InducedCharacterModule A χ) :=
  SMulCommClass.symm A k (InducedCharacterModule A χ)

/-- Scalar-tower compatibility of `k` and `A` on `InducedCharacterModule A χ`. -/
instance instIsScalarTowerInduced (χ : B →ₐ[k] k) :
    IsScalarTower k A (InducedCharacterModule A χ) where
  smul_assoc r a₀ q :=
    congrFun (congrArg DFunLike.coe ((inducedLeftAlgHom χ).toLinearMap.map_smul r a₀)) q
end InducedInstances

/-- The balanced pure tensor `a ⊗_B c` in `InducedCharacterModule A χ`. -/
def tmulB (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) (a : A) (c : CharacterModule χ) : InducedCharacterModule A χ :=
  Submodule.Quotient.mk (a ⊗ₜ[k] c)

/-- The canonical cyclic generator `1 ⊗_B 1` of `InducedCharacterModule A χ`. -/
def inducedGen (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : InducedCharacterModule A χ :=
  tmulB A χ 1 1

section TmulBLemmas
variable {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A}

@[simp] theorem smul_tmulB {χ : B →ₐ[k] k} (a₀ a : A) (c : CharacterModule χ) :
    a₀ • tmulB A χ a c = tmulB A χ (a₀ * a) c := (rfl)

/-- Right `B`-multiplication on the first factor balances with the character action on `k_χ`. -/
theorem tmulB_mul_eq {χ : B →ₐ[k] k} (a : A) (b : B) (c : CharacterModule χ) :
    tmulB A χ (a * (b : A)) c = tmulB A χ a (b • c) :=
  (Submodule.Quotient.eq (balancedSubmodule A χ)).mpr (Submodule.subset_span ⟨a, b, c, rfl⟩)

@[simp] theorem smul_B_inducedGen {χ : B →ₐ[k] k} (b : B) :
    (b : A) • inducedGen A χ = χ b • inducedGen A χ := by
  have hb1 : (b : A) * 1 = 1 * (b : A) := by rw [mul_one, one_mul]
  have hb2 : b • (1 : CharacterModule χ) = χ b • (1 : CharacterModule χ) :=
    CharacterModule.ext (by simp)
  calc
    (b : A) • tmulB A χ 1 1 = tmulB A χ (1 * (b : A)) 1 := by rw [smul_tmulB, hb1]
    _ = tmulB A χ 1 (b • (1 : CharacterModule χ)) := tmulB_mul_eq 1 b 1
    _ = tmulB A χ 1 (χ b • (1 : CharacterModule χ)) := by rw [hb2]
    _ = χ b • inducedGen A χ := by rw [inducedGen, tmulB, TensorProduct.tmul_smul]; rfl

/-- Every pure tensor `a ⊗_B c` lies in the `A`-orbit of `inducedGen A χ`. -/
theorem tmulB_eq_smul_inducedGen {χ : B →ₐ[k] k} (a : A) (c : CharacterModule χ) :
    tmulB A χ a c = (c.val • a) • inducedGen A χ := by
  conv_lhs => rw [CharacterModule.eq_val_smul_one c]
  rw [inducedGen, smul_tmulB, mul_one, tmulB, tmulB, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
end TmulBLemmas

/-- The left ideal `I_χ = A · ker χ` of `A` generated by `{(b : A) - algebraMap k A (χ b)}`. -/
def characterLeftIdeal (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : Submodule A A :=
  Submodule.span A { x : A | ∃ b : B, x = (b : A) - algebraMap k A (χ b) }

/-- Every shifted generator `(b : A) - algebraMap k A (χ b)` lies in `characterLeftIdeal A χ`. -/
theorem sub_algebraMap_mem_characterLeftIdeal {A : Type v} [Ring A] [Algebra k A]
    {B : Subalgebra k A} {χ : B →ₐ[k] k} (b : B) :
    (b : A) - algebraMap k A (χ b) ∈ characterLeftIdeal A χ :=
  Submodule.subset_span ⟨b, rfl⟩

/-- The canonical left `A`-linear equivalence `Q_χ = A ⊗_B k_χ ≃ₗ[A] A ⧸ I_χ`. -/
def inducedQuotientLinearEquiv (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : InducedCharacterModule A χ ≃ₗ[A] A ⧸ characterLeftIdeal A χ := by
  let I := characterLeftIdeal A χ
  let fwdBil : A →ₗ[k] CharacterModule χ →ₗ[k] (A ⧸ I) :=
    { toFun a :=
        { toFun c := Submodule.Quotient.mk (p := I) (c.val • a)
          map_add' c₁ c₂ := by simp [add_smul]
          map_smul' r c := by
            simp only [CharacterModule.smul_k_val, RingHom.id_apply, mul_smul]
            exact Submodule.Quotient.mk_smul I r (c.val • a) }
      map_add' a₁ a₂ := by ext c; simp [smul_add]
      map_smul' r a := by
        ext c
        change Submodule.Quotient.mk (p := I) (c.val • (r • a)) =
          r • Submodule.Quotient.mk (p := I) (c.val • a)
        rw [smul_comm c.val r a, Submodule.Quotient.mk_smul I r (c.val • a)] }
  have hker : balancedSubmodule A χ ≤ LinearMap.ker (TensorProduct.lift fwdBil) := by
    rw [balancedSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, c, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, fwdBil,
      LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
    apply (Submodule.Quotient.eq I).mpr
    have hdiff : c.val • (a * (b : A)) - (χ b * c.val) • a =
        (c.val • a) * ((b : A) - algebraMap k A (χ b)) := by
      rw [mul_sub, smul_mul_assoc, ← Algebra.commutes (χ b) (c.val • a), ← Algebra.smul_def,
        smul_smul]
    rw [CharacterModule.smul_B_val, hdiff]
    exact I.smul_mem (c.val • a) (sub_algebraMap_mem_characterLeftIdeal b)
  let fwdK : InducedCharacterModule A χ →ₗ[k] (A ⧸ I) :=
    Submodule.liftQ (balancedSubmodule A χ) (TensorProduct.lift fwdBil) hker
  have hsmul : ∀ (a₀ : A) (q : InducedCharacterModule A χ), fwdK (a₀ • q) = a₀ • fwdK q := by
    intro a₀
    have hlin : fwdK.comp (inducedLeftAlgHom χ a₀) =
        (Algebra.lsmul k k (A ⧸ I) a₀).comp fwdK :=
      Submodule.linearMap_qext (balancedSubmodule A χ) (TensorProduct.ext' fun a c ↦ by
        change Submodule.Quotient.mk (p := I) (c.val • (a₀ • a)) =
          a₀ • Submodule.Quotient.mk (p := I) (c.val • a)
        rw [← smul_comm_of_tower a₀ c.val a]
        exact Submodule.Quotient.mk_smul I a₀ (c.val • a))
    exact fun q ↦ congrArg (fun L : InducedCharacterModule A χ →ₗ[k] (A ⧸ I) ↦ L q) hlin
  let fwdA : InducedCharacterModule A χ →ₗ[A] (A ⧸ I) :=
    { toFun := fwdK, map_add' := fwdK.map_add, map_smul' := hsmul }
  let bwdA : (A ⧸ I) →ₗ[A] InducedCharacterModule A χ :=
    Submodule.liftQ I
      { toFun a := a • inducedGen A χ
        map_add' a₁ a₂ := add_smul a₁ a₂ (inducedGen A χ)
        map_smul' a₁ a₂ := by simp [mul_smul] }
      (Submodule.span_le.mpr fun _ ⟨b, hb⟩ ↦ by
        subst hb
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
          sub_smul, smul_B_inducedGen, algebraMap_smul, sub_self])
  have hBwdFwd : (bwdA.restrictScalars k).comp fwdK = LinearMap.id :=
    Submodule.linearMap_qext (balancedSubmodule A χ) (TensorProduct.ext' fun a c ↦
      (tmulB_eq_smul_inducedGen a c).symm)
  exact LinearEquiv.ofLinearMap fwdA bwdA
    (Submodule.linearMap_qext I (LinearMap.ext fun a ↦ by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, bwdA,
        Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, inducedGen, smul_tmulB, mul_one]
      change Submodule.Quotient.mk (p := I) ((1 : k) • a) = Submodule.Quotient.mk (p := I) a
      rw [one_smul]))
    (LinearMap.ext fun q ↦ DFunLike.congr_fun hBwdFwd q)

section InducedQuotientLemmas

variable {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A}

@[simp]
theorem inducedQuotientLinearEquiv_tmulB {χ : B →ₐ[k] k} (a : A) (c : CharacterModule χ) :
    inducedQuotientLinearEquiv A χ (tmulB A χ a c) = Submodule.Quotient.mk (c.val • a) := (rfl)

@[simp]
theorem inducedQuotientLinearEquiv_inducedGen {χ : B →ₐ[k] k} :
    inducedQuotientLinearEquiv A χ (inducedGen A χ) = Submodule.Quotient.mk 1 := by
  rw [inducedGen, inducedQuotientLinearEquiv_tmulB]; simp

@[simp]
theorem inducedQuotientLinearEquiv_symm_mk {χ : B →ₐ[k] k} (a : A) :
    (inducedQuotientLinearEquiv A χ).symm (Submodule.Quotient.mk a) = a • inducedGen A χ := (rfl)

private lemma exists_smul_inducedGen (χ : B →ₐ[k] k) (q : InducedCharacterModule A χ) :
    ∃ a : A, q = a • inducedGen A χ := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (inducedQuotientLinearEquiv A χ q)
  exact ⟨a, by simpa using congrArg (inducedQuotientLinearEquiv A χ).symm ha.symm⟩

end InducedQuotientLemmas

end Induced

/-! ### 2. Whittaker submodule and Frobenius reciprocity -/

section Whittaker

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
variable (B : Subalgebra k A) (χ : B →ₐ[k] k)
variable (V : Type w) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- The `k`-submodule `V_χ = {v ∈ V | ∀ b : B, (b : A) • v = χ b • v}` of `χ`-twisted
`B`-semi-invariants (Whittaker vectors) inside a left `A`-module `V`. -/
def whittakerSubmodule : Submodule k V where
  carrier := { v : V | ∀ b : B, (b : A) • v = χ b • v }
  zero_mem' _ := by simp
  add_mem' hv₁ hv₂ b := by simp [smul_add, hv₁ b, hv₂ b]
  smul_mem' r {_} hv b := by
    rw [smul_comm_of_tower (b : A) r _, hv b, smul_comm r (χ b)]

@[simp]
theorem mem_whittakerSubmodule_iff {v : V} :
    v ∈ whittakerSubmodule B χ V ↔ ∀ b : B, (b : A) • v = χ b • v := Iff.rfl

/-- Frobenius reciprocity at the `B`-module level: `Hom_B(k_χ, V) ≃ₗ[k] V_χ`. -/
def whittakerHomBLinearEquiv : (CharacterModule χ →ₗ[B] V) ≃ₗ[k] whittakerSubmodule B χ V :=
  let _ : SMulCommClass B k V := ⟨fun b r v ↦ smul_comm_of_tower (b : A) r v⟩
  { toFun f :=
      ⟨f 1, fun b ↦ by
        have hb : b • (1 : CharacterModule χ) = χ b • (1 : CharacterModule χ) := by ext; simp
        have hlin : ∀ r : k, f (r • (1 : CharacterModule χ)) = r • f 1 := fun r ↦ by
          have hrb :
              r • (1 : CharacterModule χ) = (algebraMap k B r) • (1 : CharacterModule χ) := by
            ext; simp [Algebra.algebraMap_eq_smul_one]
          rw [hrb, f.map_smul]; exact algebraMap_smul A r (f 1)
        calc
          (b : A) • f 1 = b • f 1 := rfl
          _ = f (b • 1) := (f.map_smul b 1).symm
          _ = f (χ b • 1) := by rw [hb]
          _ = χ b • f 1 := hlin (χ b)⟩
    invFun v :=
      { toFun c := c.val • (v : V)
        map_add' c₁ c₂ := add_smul c₁.val c₂.val (v : V)
        map_smul' b c := by
          simp only [CharacterModule.smul_B_val, RingHom.id_apply]
          rw [mul_comm (χ b) c.val, mul_smul, ← v.2 b]
          exact (smul_comm_of_tower (b : A) c.val (v : V)).symm }
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv f := by
      ext c
      have hc : c = (algebraMap k B c.val) • (1 : CharacterModule χ) := by
        ext; simp [Algebra.algebraMap_eq_smul_one]
      conv_rhs => rw [hc, f.map_smul]
      exact (algebraMap_smul A c.val (f 1)).symm
    right_inv v := Subtype.ext (one_smul k (v : V)) }

@[simp]
theorem coe_whittakerHomBLinearEquiv_apply (f : CharacterModule χ →ₗ[B] V) :
    (whittakerHomBLinearEquiv B χ V f : V) = f 1 := (rfl)

@[simp]
theorem whittakerHomBLinearEquiv_symm_apply (v : whittakerSubmodule B χ V)
    (c : CharacterModule χ) :
    (whittakerHomBLinearEquiv B χ V).symm v c = c.val • (v : V) := (rfl)

/-- Frobenius reciprocity for the induced module `Q_χ = A ⊗_B k_χ`:
`Hom_A(Q_χ, V) ≃ₗ[k] V_χ`, sending `f ↦ f (1 ⊗_B 1)`. -/
def whittakerHomALinearEquiv :
    (InducedCharacterModule A χ →ₗ[A] V) ≃ₗ[k] whittakerSubmodule B χ V := by
  let _ : SMulCommClass A k V := ⟨fun a r v ↦ smul_comm_of_tower a r v⟩
  let invMap (v : whittakerSubmodule B χ V) : InducedCharacterModule A χ →ₗ[A] V :=
    (Submodule.liftQ (characterLeftIdeal A χ)
      { toFun a := a • (v : V)
        map_add' a₁ a₂ := add_smul a₁ a₂ (v : V)
        map_smul' _ _ := by simp [mul_smul] }
      (by
        rw [characterLeftIdeal, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, sub_smul,
          v.2 b, algebraMap_smul, sub_self])).comp
      (inducedQuotientLinearEquiv A χ).toLinearMap
  have hinvGen : ∀ v : whittakerSubmodule B χ V, invMap v (inducedGen A χ) = (v : V) := fun v ↦ by
    simp [invMap]
  exact
    { toFun f :=
        ⟨f (inducedGen A χ), fun b ↦ by
          rw [← f.map_smul (b : A), smul_B_inducedGen, ← algebraMap_smul A (χ b), f.map_smul,
            algebraMap_smul A (χ b)]⟩
      invFun := invMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := by
        apply LinearMap.ext; intro q
        obtain ⟨a, rfl⟩ := exists_smul_inducedGen χ q
        rw [map_smul, map_smul, hinvGen]
      right_inv v := Subtype.ext (hinvGen v) }

@[simp] theorem coe_whittakerHomALinearEquiv_apply (f : InducedCharacterModule A χ →ₗ[A] V) :
    (whittakerHomALinearEquiv B χ V f : V) = f (inducedGen A χ) := (rfl)

@[simp] theorem whittakerHomALinearEquiv_symm_inducedGen (v : whittakerSubmodule B χ V) :
    (whittakerHomALinearEquiv B χ V).symm v (inducedGen A χ) = (v : V) :=
  congrArg Subtype.val ((whittakerHomALinearEquiv B χ V).apply_symm_apply v)

@[simp] theorem whittakerHomALinearEquiv_symm_tmulB (v : whittakerSubmodule B χ V) (a : A)
    (c : CharacterModule χ) :
    (whittakerHomALinearEquiv B χ V).symm v (tmulB A χ a c) = (c.val • a) • (v : V) := by
  rw [tmulB_eq_smul_inducedGen a c, map_smul, whittakerHomALinearEquiv_symm_inducedGen]

end Whittaker

/-! ### 3. Hecke-type endomorphism algebra and normalizer quotient isomorphism -/

section HeckeAlgebra
variable {k : Type u} [CommRing k]

/-- The Hecke-type (quantum constrained reduction) `k`-algebra
`Hk(A, B, χ) = (End_A(Q_χ))ᵐᵒᵖ` associated to `(A, B, χ)`. -/
def HeckeReductionAlgebra (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : Type (max u v) :=
  (Module.End A (InducedCharacterModule A χ))ᵐᵒᵖ

section HeckeOps
variable {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A} (χ : B →ₐ[k] k)

/-- Ring structure on `HeckeReductionAlgebra A χ`. -/
instance instRingHecke : Ring (HeckeReductionAlgebra A χ) :=
  inferInstanceAs (Ring (Module.End A (InducedCharacterModule A χ))ᵐᵒᵖ)

/-- `k`-algebra structure on `HeckeReductionAlgebra A χ`. -/
instance instAlgebraHecke : Algebra k (HeckeReductionAlgebra A χ) :=
  inferInstanceAs (Algebra k (Module.End A (InducedCharacterModule A χ))ᵐᵒᵖ)

/-- Convert an `A`-endomorphism of `Q_χ` to an element of `HeckeReductionAlgebra A χ`. -/
def toHecke (f : Module.End A (InducedCharacterModule A χ)) : HeckeReductionAlgebra A χ :=
  MulOpposite.op f

/-- Extract the underlying `A`-endomorphism of `Q_χ` from `HeckeReductionAlgebra A χ`. -/
def ofHecke (h : HeckeReductionAlgebra A χ) : Module.End A (InducedCharacterModule A χ) :=
  MulOpposite.unop h

private lemma ofHecke_injective : Function.Injective (ofHecke χ) := unop_injective

@[simp] theorem ofHecke_toHecke (f : Module.End A (InducedCharacterModule A χ)) :
    ofHecke χ (toHecke χ f) = f := (rfl)

@[simp] theorem toHecke_ofHecke (h : HeckeReductionAlgebra A χ) :
    toHecke χ (ofHecke χ h) = h := (rfl)

@[simp] theorem ofHecke_one : ofHecke χ 1 = LinearMap.id := (rfl)

@[simp] theorem ofHecke_zero : ofHecke χ 0 = 0 := (rfl)

@[simp] theorem ofHecke_add (h₁ h₂ : HeckeReductionAlgebra A χ) :
    ofHecke χ (h₁ + h₂) = ofHecke χ h₁ + ofHecke χ h₂ := (rfl)

@[simp] theorem ofHecke_mul (h₁ h₂ : HeckeReductionAlgebra A χ) :
    ofHecke χ (h₁ * h₂) = (ofHecke χ h₂).comp (ofHecke χ h₁) := (rfl)

@[simp] theorem ofHecke_smul (r : k) (h : HeckeReductionAlgebra A χ) :
    ofHecke χ (r • h) = r • ofHecke χ h := (rfl)
end HeckeOps

/-- The ideal normalizer subalgebra `{v ∈ A | ∀ m ∈ I_χ, m * v ∈ I_χ}` of `I_χ = A · ker χ`. -/
def idealNormalizer (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : Subalgebra k A where
  carrier := { v : A | ∀ m ∈ characterLeftIdeal A χ, m * v ∈ characterLeftIdeal A χ }
  mul_mem' {v₁ v₂} hv₁ hv₂ m hm := by rw [← mul_assoc]; exact hv₂ (m * v₁) (hv₁ m hm)
  one_mem' m hm := by simpa using hm
  add_mem' hv₁ hv₂ m hm := by
    rw [mul_add]; exact (characterLeftIdeal A χ).add_mem (hv₁ m hm) (hv₂ m hm)
  zero_mem' _ _ := by simp
  algebraMap_mem' r m hm := by
    rw [← Algebra.commutes]
    exact (characterLeftIdeal A χ).smul_mem (algebraMap k A r) hm

section NormalizerLemmas

variable {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A} (χ : B →ₐ[k] k)

@[simp]
theorem mem_idealNormalizer_iff {v : A} :
    v ∈ idealNormalizer A χ ↔ ∀ m ∈ characterLeftIdeal A χ, m * v ∈ characterLeftIdeal A χ :=
  Iff.rfl

/-- Because `I_χ` is a left ideal of `A`, membership in the normalizer `m * v ∈ I_χ` is equivalent
to the commutator condition `[m, v] = m * v - v * m ∈ I_χ`. -/
theorem mem_idealNormalizer_iff_commutator {v : A} :
    v ∈ idealNormalizer A χ ↔
      ∀ m ∈ characterLeftIdeal A χ, m * v - v * m ∈ characterLeftIdeal A χ := by
  refine ⟨fun hv m hm ↦ ?_, fun hv m hm ↦ ?_⟩
  · exact (characterLeftIdeal A χ).sub_mem (hv m hm) ((characterLeftIdeal A χ).smul_mem v hm)
  · simpa [sub_add_cancel] using
      (characterLeftIdeal A χ).add_mem (hv m hm) ((characterLeftIdeal A χ).smul_mem v hm)

/-- Membership in `idealNormalizer A χ` is determined on the generating elements
`(b : A) - algebraMap k A (χ b)` for `b : B`. -/
theorem mem_idealNormalizer_iff_generators {v : A} :
    v ∈ idealNormalizer A χ ↔
      ∀ b : B, ((b : A) - algebraMap k A (χ b)) * v ∈ characterLeftIdeal A χ := by
  refine ⟨fun hv b ↦ hv _ (sub_algebraMap_mem_characterLeftIdeal b), fun hb m hm ↦ ?_⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨b, rfl⟩; exact hb b
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact (characterLeftIdeal A χ).add_mem hx hy
  · intro a x _ hx; change (a * x) * v ∈ characterLeftIdeal A χ; rw [mul_assoc]
    exact (characterLeftIdeal A χ).smul_mem a hx

end NormalizerLemmas

/-- The two-sided ideal `I_χ ∩ idealNormalizer A χ` inside the subalgebra `idealNormalizer A χ`. -/
def normalizerIdeal (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : Ideal (idealNormalizer A χ) where
  carrier := { v : idealNormalizer A χ | (v : A) ∈ characterLeftIdeal A χ }
  add_mem' hx hy := (characterLeftIdeal A χ).add_mem hx hy
  zero_mem' := (characterLeftIdeal A χ).zero_mem
  smul_mem' u {_} hx := (characterLeftIdeal A χ).smul_mem (u : A) hx

/-- Two-sidedness of `normalizerIdeal A χ` inside `idealNormalizer A χ`. -/
instance instIsTwoSidedNormalizerIdeal {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : (normalizerIdeal A χ).IsTwoSided where
  mul_mem_of_left {_} y hx := y.2 _ hx

/-- The quotient `k`-algebra `idealNormalizer A χ ⧸ normalizerIdeal A χ`. -/
abbrev NormalizerQuotient (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : Type v :=
  idealNormalizer A χ ⧸ normalizerIdeal A χ

private lemma end_induced_ext {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) {f g : Module.End A (InducedCharacterModule A χ)}
    (h : f (inducedGen A χ) = g (inducedGen A χ)) : f = g := by
  apply LinearMap.ext; intro q
  obtain ⟨a, rfl⟩ := exists_smul_inducedGen χ q
  rw [map_smul, map_smul, h]

/-- Right multiplication on `Q_χ ≃ₗ[A] A ⧸ I_χ` identifies the Hecke-type endomorphism algebra
`Hk(A, B, χ) = (End_A(Q_χ))ᵐᵒᵖ` canonically as a `k`-algebra with the normalizer quotient
`(idealNormalizer A χ) ⧸ (normalizerIdeal A χ)`. -/
def heckeNormalizerAlgEquiv (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) : HeckeReductionAlgebra A χ ≃ₐ[k] NormalizerQuotient A χ := by
  let eQ := inducedQuotientLinearEquiv A χ
  let rightEnd (v : idealNormalizer A χ) : Module.End A (A ⧸ characterLeftIdeal A χ) :=
    Submodule.mapQ (characterLeftIdeal A χ) (characterLeftIdeal A χ)
      { toFun a := a * (v : A)
        map_add' a₁ a₂ := add_mul a₁ a₂ (v : A)
        map_smul' _ _ := by simp [mul_assoc] }
      (fun m hm ↦ v.2 m hm)
  let toHeckeHom : idealNormalizer A χ →ₐ[k] HeckeReductionAlgebra A χ :=
    { toFun v := toHecke χ (eQ.symm.toLinearMap.comp ((rightEnd v).comp eQ.toLinearMap))
      map_one' := by
        apply ofHecke_injective χ; apply end_induced_ext χ
        change eQ.symm (rightEnd 1 (eQ (inducedGen A χ))) = inducedGen A χ
        rw [inducedQuotientLinearEquiv_inducedGen]
        change eQ.symm (Submodule.Quotient.mk (1 * (1 : A))) = inducedGen A χ
        simp [eQ]
      map_mul' v₁ v₂ := by
        apply ofHecke_injective χ; apply end_induced_ext χ
        change eQ.symm (rightEnd (v₁ * v₂) (eQ (inducedGen A χ))) =
          eQ.symm (rightEnd v₂ (eQ (eQ.symm (rightEnd v₁ (eQ (inducedGen A χ))))))
        rw [eQ.apply_symm_apply, inducedQuotientLinearEquiv_inducedGen]
        change eQ.symm (Submodule.Quotient.mk (1 * ((v₁ : A) * (v₂ : A)))) =
          eQ.symm (Submodule.Quotient.mk ((1 * (v₁ : A)) * (v₂ : A)))
        rw [mul_assoc]
      map_zero' := by
        apply ofHecke_injective χ; apply end_induced_ext χ
        change eQ.symm (rightEnd 0 (eQ (inducedGen A χ))) = 0
        rw [inducedQuotientLinearEquiv_inducedGen]
        change eQ.symm (Submodule.Quotient.mk (1 * (0 : A))) = 0; simp
      map_add' v₁ v₂ := by
        apply ofHecke_injective χ; apply end_induced_ext χ
        change eQ.symm (rightEnd (v₁ + v₂) (eQ (inducedGen A χ))) =
          eQ.symm (rightEnd v₁ (eQ (inducedGen A χ))) +
            eQ.symm (rightEnd v₂ (eQ (inducedGen A χ)))
        rw [inducedQuotientLinearEquiv_inducedGen]
        change eQ.symm (Submodule.Quotient.mk (1 * ((v₁ : A) + (v₂ : A)))) =
          eQ.symm (Submodule.Quotient.mk (1 * (v₁ : A))) +
            eQ.symm (Submodule.Quotient.mk (1 * (v₂ : A)))
        rw [mul_add, Submodule.Quotient.mk_add, map_add]
      commutes' r := by
        apply ofHecke_injective χ; apply end_induced_ext χ
        change eQ.symm (rightEnd (algebraMap k _ r) (eQ (inducedGen A χ))) = r • inducedGen A χ
        rw [inducedQuotientLinearEquiv_inducedGen]
        change eQ.symm (Submodule.Quotient.mk (1 * algebraMap k A r)) = r • inducedGen A χ
        rw [one_mul, inducedQuotientLinearEquiv_symm_mk, algebraMap_smul A r (inducedGen A χ)] }
  have hker : ∀ v ∈ normalizerIdeal A χ, toHeckeHom v = 0 := by
    intro v hv; apply ofHecke_injective χ; apply end_induced_ext χ
    change eQ.symm (rightEnd v (eQ (inducedGen A χ))) = 0
    rw [inducedQuotientLinearEquiv_inducedGen]
    change eQ.symm (Submodule.Quotient.mk (1 * (v : A))) = 0
    rw [one_mul, (Submodule.Quotient.mk_eq_zero (characterLeftIdeal A χ)).mpr hv, map_zero]
  let descHom : NormalizerQuotient A χ →ₐ[k] HeckeReductionAlgebra A χ :=
    Ideal.Quotient.liftₐ (normalizerIdeal A χ) toHeckeHom hker
  have hEval : ∀ v : idealNormalizer A χ,
      eQ (ofHecke χ (descHom (Ideal.Quotient.mk (normalizerIdeal A χ) v)) (inducedGen A χ)) =
        Submodule.Quotient.mk (v : A) := fun v ↦ by
    change eQ (eQ.symm (rightEnd v (eQ (inducedGen A χ)))) = Submodule.Quotient.mk (v : A)
    rw [eQ.apply_symm_apply, inducedQuotientLinearEquiv_inducedGen]
    change Submodule.Quotient.mk (1 * (v : A)) = Submodule.Quotient.mk (v : A)
    rw [one_mul]
  have hbij : Function.Bijective descHom := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨v₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨v₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      apply Ideal.Quotient.eq.mpr
      have heval :=
        congrArg (fun z : HeckeReductionAlgebra A χ ↦ eQ (ofHecke χ z (inducedGen A χ))) hx
      rw [hEval v₁, hEval v₂] at heval
      exact (Submodule.Quotient.eq (characterLeftIdeal A χ)).mp heval
    · obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (eQ (ofHecke χ h (inducedGen A χ)))
      have hvNorm : v ∈ idealNormalizer A χ := by
        intro m hm
        have hm0 : Submodule.Quotient.mk (p := characterLeftIdeal A χ) (m * v) = 0 := by
          calc
            Submodule.Quotient.mk (m * v) = m • Submodule.Quotient.mk v := rfl
            _ = m • eQ (ofHecke χ h (inducedGen A χ)) := by rw [hv]
            _ = eQ (ofHecke χ h (m • inducedGen A χ)) := by rw [← map_smul, ← map_smul]
            _ = eQ (ofHecke χ h (eQ.symm (Submodule.Quotient.mk m))) := by simp [eQ]
            _ = 0 := by
              rw [(Submodule.Quotient.mk_eq_zero (characterLeftIdeal A χ)).mpr hm, map_zero,
                map_zero, map_zero]
        exact (Submodule.Quotient.mk_eq_zero (characterLeftIdeal A χ)).mp hm0
      refine ⟨Ideal.Quotient.mk (normalizerIdeal A χ) ⟨v, hvNorm⟩, ?_⟩
      apply ofHecke_injective χ; apply end_induced_ext χ; apply eQ.injective
      rw [hEval ⟨v, hvNorm⟩, hv]
  exact (AlgEquiv.ofBijective descHom hbij).symm

end HeckeAlgebra

/-! ### 4. Whittaker `Hk`-action, induction `Q_χ ⊗_{Hk} W`, and hom-tensor adjunction -/

section Adjunction

variable {k : Type u} [CommRing k]

section ModuleAction

variable {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A} (χ : B →ₐ[k] k)
variable (V : Type w) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- Precomposition by `ofHecke χ h : Q_χ →ₗ[A] Q_χ` equips `V_χ ≃ₗ[k] Hom_A(Q_χ, V)` with a
canonical left `HeckeReductionAlgebra A χ`-module structure. -/
def heckeActionOnWhittaker (h : HeckeReductionAlgebra A χ) :
    whittakerSubmodule B χ V →ₗ[k] whittakerSubmodule B χ V :=
  let _ : SMulCommClass A k V := ⟨fun a r v ↦ smul_comm_of_tower a r v⟩
  { toFun v :=
      whittakerHomALinearEquiv B χ V
        (((whittakerHomALinearEquiv B χ V).symm v).comp (ofHecke χ h))
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }

/-- Left `HeckeReductionAlgebra A χ`-scalar multiplication on `whittakerSubmodule B χ V`. -/
instance instSMulHeckeWhittaker :
    SMul (HeckeReductionAlgebra A χ) (whittakerSubmodule B χ V) :=
  ⟨fun h v ↦ heckeActionOnWhittaker χ V h v⟩

@[simp]
theorem smul_whittaker_val (h : HeckeReductionAlgebra A χ) (v : whittakerSubmodule B χ V) :
    ((h • v : whittakerSubmodule B χ V) : V) =
      (whittakerHomALinearEquiv B χ V).symm v (ofHecke χ h (inducedGen A χ)) := (rfl)

/-- Left `HeckeReductionAlgebra A χ`-module structure on `whittakerSubmodule B χ V`. -/
instance instModuleHeckeWhittaker :
    Module (HeckeReductionAlgebra A χ) (whittakerSubmodule B χ V) where
  one_smul v := Subtype.ext (by simp [smul_whittaker_val])
  mul_smul h₁ h₂ v := by
    let _ : SMulCommClass A k V := ⟨fun a r x ↦ smul_comm_of_tower a r x⟩
    apply Subtype.ext
    simp only [smul_whittaker_val, ofHecke_mul, LinearMap.comp_apply]
    have hmap : (whittakerHomALinearEquiv B χ V).symm (h₂ • v) =
        ((whittakerHomALinearEquiv B χ V).symm v).comp (ofHecke χ h₂) :=
      (whittakerHomALinearEquiv B χ V).symm_apply_apply _
    rw [hmap, LinearMap.comp_apply]
  smul_zero h := map_zero (heckeActionOnWhittaker χ V h)
  smul_add h v₁ v₂ := map_add (heckeActionOnWhittaker χ V h) v₁ v₂
  add_smul h₁ h₂ v := Subtype.ext (by simp [smul_whittaker_val])
  zero_smul v := Subtype.ext (by simp [smul_whittaker_val])

/-- Scalar-tower compatibility of `k` and `HeckeReductionAlgebra A χ` on `V_χ`. -/
instance instIsScalarTowerHeckeWhittaker :
    IsScalarTower k (HeckeReductionAlgebra A χ) (whittakerSubmodule B χ V) where
  smul_assoc r h v := by
    apply Subtype.ext
    simp only [SetLike.val_smul, smul_whittaker_val, ofHecke_smul, LinearMap.smul_apply]
    rw [← algebraMap_smul A r (ofHecke χ h (inducedGen A χ)), map_smul, algebraMap_smul A r]

end ModuleAction

/-- The `HeckeReductionAlgebra A χ`-balancing `k`-submodule of `Q_χ ⊗[k] W` spanned by
`(ofHecke χ h q) ⊗ₜ[k] w - q ⊗ₜ[k] (h • w)`. -/
def heckeBalancedSubmodule (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) (W : Type w) [AddCommGroup W] [Module k W]
    [Module (HeckeReductionAlgebra A χ) W] :
    Submodule k (InducedCharacterModule A χ ⊗[k] W) :=
  Submodule.span k
    { z | ∃ (h : HeckeReductionAlgebra A χ) (q : InducedCharacterModule A χ) (w : W),
        z = (ofHecke χ h q) ⊗ₜ[k] w - q ⊗ₜ[k] (h • w) }

/-- The induced left `A`-module `Q_χ ⊗_{Hk(A,B,χ)} W` associated to a left
`HeckeReductionAlgebra A χ`-module `W`. -/
def InduceFromHecke (A : Type v) [Ring A] [Algebra k A] {B : Subalgebra k A}
    (χ : B →ₐ[k] k) (W : Type w) [AddCommGroup W] [Module k W]
    [Module (HeckeReductionAlgebra A χ) W] : Type (max u v w) :=
  (InducedCharacterModule A χ ⊗[k] W) ⧸ heckeBalancedSubmodule A χ W

variable {A : Type v} [Ring A] [Algebra k A] {B : Subalgebra k A} (χ : B →ₐ[k] k)

section InduceInstances

variable (W : Type w) [AddCommGroup W] [Module k W] [Module (HeckeReductionAlgebra A χ) W]

/-- Additive group structure on `InduceFromHecke A χ W`. -/
instance instAddCommGroupInduceFromHecke : AddCommGroup (InduceFromHecke A χ W) :=
  inferInstanceAs
    (AddCommGroup ((InducedCharacterModule A χ ⊗[k] W) ⧸ heckeBalancedSubmodule A χ W))

/-- Base `k`-module structure on `InduceFromHecke A χ W`. -/
instance instModuleBaseInduceFromHecke : Module k (InduceFromHecke A χ W) :=
  inferInstanceAs
    (Module k ((InducedCharacterModule A χ ⊗[k] W) ⧸ heckeBalancedSubmodule A χ W))

/-- Structural `k`-algebra action `A →ₐ[k] End_k(Q_χ ⊗_{Hk} W)` on `InduceFromHecke A χ W`. -/
def induceFromHeckeLeftAlgHom : A →ₐ[k] Module.End k (InduceFromHecke A χ W) :=
  quotTensorLeftAlgHom (heckeBalancedSubmodule A χ W) fun a ↦ by
    rw [heckeBalancedSubmodule, Submodule.span_le]
    rintro _ ⟨h, q, w, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, LinearMap.rTensor_tmul,
      Algebra.lsmul_coe]
    exact Submodule.subset_span ⟨h, a • q, w, by rw [map_smul]⟩

/-- Left `A`-module structure on `InduceFromHecke A χ W`. -/
instance instModuleInduceFromHecke : Module A (InduceFromHecke A χ W) :=
  Module.compHom (InduceFromHecke A χ W) (induceFromHeckeLeftAlgHom χ W).toRingHom

/-- Commutativity of `A`- and `k`-actions on `InduceFromHecke A χ W`. -/
instance instSMulCommClassAKInduceFromHecke : SMulCommClass A k (InduceFromHecke A χ W) where
  smul_comm a r z := (induceFromHeckeLeftAlgHom χ W a).map_smul r z

/-- Scalar-tower compatibility of `k` and `A` on `InduceFromHecke A χ W`. -/
instance instIsScalarTowerInduceFromHecke : IsScalarTower k A (InduceFromHecke A χ W) where
  smul_assoc r a z :=
    congrFun (congrArg DFunLike.coe ((induceFromHeckeLeftAlgHom χ W).toLinearMap.map_smul r a)) z

/-- The balanced pure tensor `q ⊗_{Hk} w` inside `InduceFromHecke A χ W`. -/
def tmulHecke (q : InducedCharacterModule A χ) (w : W) : InduceFromHecke A χ W :=
  Submodule.Quotient.mk (q ⊗ₜ[k] w)

@[simp] theorem smul_tmulHecke (a : A) (q : InducedCharacterModule A χ) (w : W) :
    a • tmulHecke χ W q w = tmulHecke χ W (a • q) w := (rfl)

private lemma tmulHecke_add_right (q : InducedCharacterModule A χ) (w₁ w₂ : W) :
    tmulHecke χ W q (w₁ + w₂) = tmulHecke χ W q w₁ + tmulHecke χ W q w₂ := by
  unfold tmulHecke; rw [TensorProduct.tmul_add]; rfl

private lemma tmulHecke_add_left (q₁ q₂ : InducedCharacterModule A χ) (w : W) :
    tmulHecke χ W (q₁ + q₂) w = tmulHecke χ W q₁ w + tmulHecke χ W q₂ w := by
  unfold tmulHecke; rw [TensorProduct.add_tmul]; rfl

private lemma tmulHecke_smul_left (r : k) (q : InducedCharacterModule A χ) (w : W) :
    tmulHecke χ W (r • q) w = r • tmulHecke χ W q w := by
  unfold tmulHecke; rw [← TensorProduct.smul_tmul']; rfl

/-- Balancing identity `(h(q)) ⊗_{Hk} w = q ⊗_{Hk} (h • w)` in `InduceFromHecke A χ W`. -/
theorem tmulHecke_ofHecke (h : HeckeReductionAlgebra A χ) (q : InducedCharacterModule A χ)
    (w : W) :
    tmulHecke χ W (ofHecke χ h q) w = tmulHecke χ W q (h • w) :=
  (Submodule.Quotient.eq (heckeBalancedSubmodule A χ W)).mpr
    (Submodule.subset_span ⟨h, q, w, rfl⟩)

/-- The adjunction unit `η_W : W →ₗ[Hk(A,B,χ)] (Q_χ ⊗_{Hk} W)_χ` sending `w ↦ (1 ⊗_B 1) ⊗ w`. -/
def heckeUnit : W →ₗ[HeckeReductionAlgebra A χ]
    whittakerSubmodule B χ (InduceFromHecke A χ W) :=
  let unitVal (w : W) : whittakerSubmodule B χ (InduceFromHecke A χ W) :=
    ⟨tmulHecke χ W (inducedGen A χ) w, fun b ↦ by
      rw [smul_tmulHecke, smul_B_inducedGen, tmulHecke_smul_left]⟩
  { toFun := unitVal
    map_add' w₁ w₂ := Subtype.ext (tmulHecke_add_right χ W (inducedGen A χ) w₁ w₂)
    map_smul' h w := by
      apply Subtype.ext
      simp only [RingHom.id_apply, smul_whittaker_val]
      obtain ⟨a, ha⟩ := exists_smul_inducedGen χ (ofHecke χ h (inducedGen A χ))
      have hmap : (whittakerHomALinearEquiv B χ (InduceFromHecke A χ W)).symm
          (unitVal w) (ofHecke χ h (inducedGen A χ)) =
          tmulHecke χ W (ofHecke χ h (inducedGen A χ)) w := by
        rw [ha, map_smul, whittakerHomALinearEquiv_symm_inducedGen]; rfl
      change tmulHecke χ W (inducedGen A χ) (h • w) = _
      rw [← tmulHecke_ofHecke χ W h (inducedGen A χ) w, hmap] }

@[simp] theorem coe_heckeUnit_apply (w : W) :
    (heckeUnit χ W w : InduceFromHecke A χ W) = tmulHecke χ W (inducedGen A χ) w := (rfl)

end InduceInstances

/-- The Hom-Tensor adjunction equivalence
`Hom_A(Q_χ ⊗_{Hk(A,B,χ)} W, V) ≃ₗ[k] Hom_{Hk(A,B,χ)}(W, V_χ)`. -/
def induceFromHeckeAdjunction
    (W : Type w) [AddCommGroup W] [Module k W] [Module (HeckeReductionAlgebra A χ) W]
    [IsScalarTower k (HeckeReductionAlgebra A χ) W]
    (V : Type w') [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] :
    (InduceFromHecke A χ W →ₗ[A] V) ≃ₗ[k]
      (W →ₗ[HeckeReductionAlgebra A χ] whittakerSubmodule B χ V) := by
  let _ : SMulCommClass A k V := ⟨fun a r v ↦ smul_comm_of_tower a r v⟩
  let P := heckeBalancedSubmodule A χ W
  let toAdj (F : InduceFromHecke A χ W →ₗ[A] V) :
      W →ₗ[HeckeReductionAlgebra A χ] whittakerSubmodule B χ V :=
    { toFun w :=
        ⟨F (tmulHecke χ W (inducedGen A χ) w), fun b ↦ by
          rw [← F.map_smul, smul_tmulHecke, smul_B_inducedGen, tmulHecke_smul_left,
            ← algebraMap_smul A (χ b), F.map_smul, algebraMap_smul A]⟩
      map_add' w₁ w₂ := Subtype.ext (by
        change F (tmulHecke χ W (inducedGen A χ) (w₁ + w₂)) =
          F (tmulHecke χ W (inducedGen A χ) w₁) + F (tmulHecke χ W (inducedGen A χ) w₂)
        rw [tmulHecke_add_right, map_add])
      map_smul' h w := by
        apply Subtype.ext
        simp only [RingHom.id_apply, smul_whittaker_val]
        rw [← tmulHecke_ofHecke χ W h (inducedGen A χ) w]
        obtain ⟨a, ha⟩ := exists_smul_inducedGen χ (ofHecke χ h (inducedGen A χ))
        rw [ha, ← smul_tmulHecke, F.map_smul, map_smul, whittakerHomALinearEquiv_symm_inducedGen] }
  let ofAdj (G : W →ₗ[HeckeReductionAlgebra A χ] whittakerSubmodule B χ V) :
      InduceFromHecke A χ W →ₗ[A] V :=
    let bil : InducedCharacterModule A χ →ₗ[k] W →ₗ[k] V :=
      { toFun q :=
          { toFun w := (whittakerHomALinearEquiv B χ V).symm (G w) q
            map_add' w₁ w₂ := by simp [map_add]
            map_smul' r w := by
              have hGr : G (r • w) = r • G w := by
                rw [← algebraMap_smul (HeckeReductionAlgebra A χ) r w, G.map_smul,
                  algebraMap_smul (HeckeReductionAlgebra A χ) r (G w)]
              simp only [RingHom.id_apply]
              rw [hGr, map_smul, LinearMap.smul_apply] }
        map_add' _ _ := by ext w; simp
        map_smul' r q := by
          ext w
          change (whittakerHomALinearEquiv B χ V).symm (G w) (r • q) =
            r • (whittakerHomALinearEquiv B χ V).symm (G w) q
          rw [← algebraMap_smul A r q, map_smul, algebraMap_smul A r] }
    have hker : P ≤ LinearMap.ker (TensorProduct.lift bil) :=
      Submodule.span_le.mpr fun _ ⟨h, q, w, hzw⟩ ↦ by
        subst hzw
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, bil,
          LinearMap.coe_mk, AddHom.coe_mk, G.map_smul, sub_eq_zero]
        have hact : (whittakerHomALinearEquiv B χ V).symm (h • G w) =
            ((whittakerHomALinearEquiv B χ V).symm (G w)).comp (ofHecke χ h) :=
          (whittakerHomALinearEquiv B χ V).symm_apply_apply _
        rw [hact, LinearMap.comp_apply]
    let descK : InduceFromHecke A χ W →ₗ[k] V := Submodule.liftQ P (TensorProduct.lift bil) hker
    have hsmul : ∀ (a : A) (z : InduceFromHecke A χ W), descK (a • z) = a • descK z := fun a ↦ by
      have hlin : descK.comp (induceFromHeckeLeftAlgHom χ W a) =
          (Algebra.lsmul k k V a).comp descK :=
        Submodule.linearMap_qext P (TensorProduct.ext' fun q w ↦
          map_smul ((whittakerHomALinearEquiv B χ V).symm (G w)) a q)
      exact fun z ↦ congrArg (fun L : InduceFromHecke A χ W →ₗ[k] V ↦ L z) hlin
    { toFun := descK, map_add' := descK.map_add, map_smul' := hsmul }
  exact
    { toFun := toAdj
      invFun := ofAdj
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv F := by
        let Fk : InduceFromHecke A χ W →ₗ[k] V :=
          { toFun := F, map_add' := F.map_add
            map_smul' r z := by
              simp only [RingHom.id_apply]
              rw [← algebraMap_smul A r z, F.map_smul, algebraMap_smul A r] }
        let gk : InduceFromHecke A χ W →ₗ[k] V :=
          { toFun := ofAdj (toAdj F), map_add' := (ofAdj (toAdj F)).map_add
            map_smul' r z := by
              simp only [RingHom.id_apply]
              rw [← algebraMap_smul A r z, (ofAdj (toAdj F)).map_smul, algebraMap_smul A r] }
        have hEqK : gk = Fk :=
          Submodule.linearMap_qext P (TensorProduct.ext' fun q w ↦ by
            obtain ⟨a, rfl⟩ := exists_smul_inducedGen χ q
            change (whittakerHomALinearEquiv B χ V).symm (toAdj F w) (a • inducedGen A χ) =
              F (a • tmulHecke χ W (inducedGen A χ) w)
            rw [map_smul, F.map_smul, whittakerHomALinearEquiv_symm_inducedGen]; rfl)
        exact LinearMap.ext fun z ↦ DFunLike.congr_fun hEqK z
      right_inv G := by
        ext w; exact whittakerHomALinearEquiv_symm_inducedGen B χ V (G w) }

/-- The adjunction counit `ε_V : Q_χ ⊗_{Hk(A,B,χ)} V_χ →ₗ[A] V`. -/
def heckeCounit (V : Type w') [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] :
    InduceFromHecke A χ (whittakerSubmodule B χ V) →ₗ[A] V :=
  (induceFromHeckeAdjunction χ (whittakerSubmodule B χ V) V).symm LinearMap.id

@[simp] theorem heckeCounit_tmulHecke_inducedGen (V : Type w') [AddCommGroup V] [Module k V]
    [Module A V] [IsScalarTower k A V] (v : whittakerSubmodule B χ V) :
    heckeCounit χ V (tmulHecke χ (whittakerSubmodule B χ V) (inducedGen A χ) v) = (v : V) :=
  whittakerHomALinearEquiv_symm_inducedGen B χ V v

/-- Right scalar cancellation equivalence `Q_χ ⊗_{Hk(A,B,χ)} Hk(A,B,χ) ≃ₗ[A] Q_χ`. -/
def induceHeckeSelfLinearEquiv :
    InduceFromHecke A χ (HeckeReductionAlgebra A χ) ≃ₗ[A] InducedCharacterModule A χ := by
  let H := HeckeReductionAlgebra A χ
  let P := heckeBalancedSubmodule A χ H
  let collapseBil : InducedCharacterModule A χ →ₗ[k] H →ₗ[k] InducedCharacterModule A χ :=
    { toFun q := { toFun h := ofHecke χ h q, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      map_add' q₁ q₂ := by ext h; exact map_add (ofHecke χ h) q₁ q₂
      map_smul' r q := by
        ext h; change ofHecke χ h (r • q) = r • ofHecke χ h q
        rw [← algebraMap_smul A r q, map_smul, algebraMap_smul A r] }
  have hker : P ≤ LinearMap.ker (TensorProduct.lift collapseBil) :=
    Submodule.span_le.mpr fun _ ⟨h, q, h', hzw⟩ ↦ by
      subst hzw
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul]
      change ofHecke χ h' (ofHecke χ h q) - ofHecke χ (h * h') q = 0
      rw [ofHecke_mul, LinearMap.comp_apply, sub_self]
  let fwdK : InduceFromHecke A χ H →ₗ[k] InducedCharacterModule A χ :=
    Submodule.liftQ P (TensorProduct.lift collapseBil) hker
  have hsmul : ∀ (a : A) (z : InduceFromHecke A χ H), fwdK (a • z) = a • fwdK z := fun a ↦ by
    have hlin : fwdK.comp (induceFromHeckeLeftAlgHom χ H a) =
        (Algebra.lsmul k k (InducedCharacterModule A χ) a).comp fwdK :=
      Submodule.linearMap_qext P (TensorProduct.ext' fun q h ↦ map_smul (ofHecke χ h) a q)
    exact fun z ↦ congrArg (fun L : InduceFromHecke A χ H →ₗ[k] _ ↦ L z) hlin
  let fwdA : InduceFromHecke A χ H →ₗ[A] InducedCharacterModule A χ :=
    { toFun := fwdK, map_add' := fwdK.map_add, map_smul' := hsmul }
  let bwdA : InducedCharacterModule A χ →ₗ[A] InduceFromHecke A χ H :=
    { toFun q := tmulHecke χ H q 1
      map_add' q₁ q₂ := tmulHecke_add_left χ H q₁ q₂ 1
      map_smul' _ _ := rfl }
  let bwdK : InducedCharacterModule A χ →ₗ[k] InduceFromHecke A χ H :=
    { toFun := bwdA, map_add' := bwdA.map_add
      map_smul' r q := by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul A r q, bwdA.map_smul, algebraMap_smul A r] }
  have hBwdFwd : bwdK.comp fwdK = LinearMap.id :=
    Submodule.linearMap_qext P (TensorProduct.ext' fun q h ↦ by
      change tmulHecke χ H (ofHecke χ h q) 1 = tmulHecke χ H q h
      rw [tmulHecke_ofHecke, smul_eq_mul, mul_one])
  exact LinearEquiv.ofLinearMap fwdA bwdA
    (by ext q; rfl)
    (LinearMap.ext fun z ↦ DFunLike.congr_fun hBwdFwd z)

@[simp]
theorem induceHeckeSelfLinearEquiv_tmulHecke (q : InducedCharacterModule A χ)
    (h : HeckeReductionAlgebra A χ) :
    induceHeckeSelfLinearEquiv χ (tmulHecke χ (HeckeReductionAlgebra A χ) q h) =
      ofHecke χ h q := (rfl)

@[simp]
theorem induceHeckeSelfLinearEquiv_symm_apply (q : InducedCharacterModule A χ) :
    (induceHeckeSelfLinearEquiv χ).symm q = tmulHecke χ (HeckeReductionAlgebra A χ) q 1 := (rfl)

/-- Unconditionally, for `W = Hk(A, B, χ)` as a left module over itself, the unit map
`η_{Hk} : Hk(A, B, χ) →ₗ[Hk] (Q_χ ⊗_{Hk} Hk)_χ` is bijective. -/
theorem heckeUnit_self_bijective :
    Function.Bijective (heckeUnit χ (HeckeReductionAlgebra A χ)) := by
  let eA := induceHeckeSelfLinearEquiv χ
  refine ⟨fun h₁ h₂ hh ↦ ?_, fun u ↦ ?_⟩
  · have hval : eA (heckeUnit χ (HeckeReductionAlgebra A χ) h₁).1 =
        eA (heckeUnit χ (HeckeReductionAlgebra A χ) h₂).1 := by rw [hh]
    change ofHecke χ h₁ (inducedGen A χ) = ofHecke χ h₂ (inducedGen A χ) at hval
    apply ofHecke_injective χ
    exact (whittakerHomALinearEquiv B χ (InducedCharacterModule A χ)).injective (Subtype.ext hval)
  · let uQ : whittakerSubmodule B χ (InducedCharacterModule A χ) :=
      ⟨eA u.1, fun b ↦ by
        rw [← eA.map_smul, u.2 b, ← algebraMap_smul A (χ b), eA.map_smul, algebraMap_smul A]⟩
    let h₀ : HeckeReductionAlgebra A χ :=
      toHecke χ ((whittakerHomALinearEquiv B χ (InducedCharacterModule A χ)).symm uQ)
    refine ⟨h₀, Subtype.ext (eA.injective ?_)⟩
    change ofHecke χ h₀ (inducedGen A χ) = eA u.1
    exact whittakerHomALinearEquiv_symm_inducedGen B χ (InducedCharacterModule A χ) uQ

/-- Full-faithfulness criterion: whenever the unit `η_W : W → (Q_χ ⊗_{Hk} W)_χ` is bijective,
induction `Q_χ ⊗_{Hk} -` induces a `k`-linear isomorphism
`Hom_{Hk}(W', W) ≃ₗ[k] Hom_A(Q_χ ⊗_{Hk} W', Q_χ ⊗_{Hk} W)`. -/
def homInduceFromHeckeLinearEquiv
    (W' : Type w') [AddCommGroup W'] [Module k W'] [Module (HeckeReductionAlgebra A χ) W']
    [IsScalarTower k (HeckeReductionAlgebra A χ) W']
    (W : Type w) [AddCommGroup W] [Module k W] [Module (HeckeReductionAlgebra A χ) W]
    [IsScalarTower k (HeckeReductionAlgebra A χ) W]
    (hW : Function.Bijective (heckeUnit χ W)) :
    (W' →ₗ[HeckeReductionAlgebra A χ] W) ≃ₗ[k]
      (InduceFromHecke A χ W' →ₗ[A] InduceFromHecke A χ W) := by
  let unitEquiv : W ≃ₗ[HeckeReductionAlgebra A χ]
      whittakerSubmodule B χ (InduceFromHecke A χ W) :=
    LinearEquiv.ofBijective (heckeUnit χ W) hW
  let postComp : (W' →ₗ[HeckeReductionAlgebra A χ] W) ≃ₗ[k]
      (W' →ₗ[HeckeReductionAlgebra A χ] whittakerSubmodule B χ (InduceFromHecke A χ W)) :=
    { toFun φ := unitEquiv.toLinearMap.comp φ
      invFun ψ := unitEquiv.symm.toLinearMap.comp ψ
      map_add' _ _ := by ext x; simp
      map_smul' r φ := by
        ext x
        change (unitEquiv (r • φ x) : InduceFromHecke A χ W) = r • (unitEquiv (φ x) : _)
        rw [← algebraMap_smul (HeckeReductionAlgebra A χ) r (φ x), map_smul unitEquiv,
          algebraMap_smul (HeckeReductionAlgebra A χ) r]
        rfl
      left_inv _ := by ext x; simp
      right_inv _ := by ext x; simp }
  exact postComp.trans (induceFromHeckeAdjunction χ W' (InduceFromHecke A χ W)).symm

end Adjunction

/-! ### 5. Dimension divisibility and matrix-algebra decomposition -/

section MatrixAndDivisibility

/-- If a vector space `V` over a field `K` is `K`-linearly isomorphic to `U₀ →ₗ[K] E` for a
finite-dimensional `K`-vector space `U₀`, then `finrank K V = finrank K U₀ * finrank K E`. -/
theorem finrank_eq_mul_of_linearEquiv_cofree {K : Type u} [Field K]
    {U₀ : Type v} [AddCommGroup U₀] [Module K U₀] [Module.Finite K U₀]
    {E : Type w} [AddCommGroup E] [Module K E]
    {V : Type w'} [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] (U₀ →ₗ[K] E)) :
    Module.finrank K V = Module.finrank K U₀ * Module.finrank K E := by
  rw [LinearEquiv.finrank_eq e, Module.finrank_linearMap]

/-- Under a `K`-linear equivalence `V ≃ₗ[K] (U₀ →ₗ[K] E)` over a field `K` with finite-dimensional
`U₀`, `finrank K U₀` divides `finrank K V`. -/
theorem dvd_finrank_of_linearEquiv_cofree {K : Type u} [Field K]
    {U₀ : Type v} [AddCommGroup U₀] [Module K U₀] [Module.Finite K U₀]
    {E : Type w} [AddCommGroup E] [Module K E]
    {V : Type w'} [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] (U₀ →ₗ[K] E)) :
    Module.finrank K U₀ ∣ Module.finrank K V :=
  ⟨Module.finrank K E, finrank_eq_mul_of_linearEquiv_cofree e⟩

/-- When `Q_χ^ι ≃ₗ[A] A` as left `A`-modules for a finite index type `ι` (`b = card ι`), `A` is
canonically isomorphic as a `k`-algebra to the matrix algebra
`Matrix ι ι (HeckeReductionAlgebra A χ)`. -/
def algEquivMatrixHeckeOfPiEquiv {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {B : Subalgebra k A} (χ : B →ₐ[k] k) {ι : Type w} [Fintype ι] [DecidableEq ι]
    (ePi : (ι → InducedCharacterModule A χ) ≃ₗ[A] A) :
    A ≃ₐ[k] Matrix ι ι (HeckeReductionAlgebra A χ) := by
  let singleQ (j : ι) : InducedCharacterModule A χ →ₗ[A] (ι → InducedCharacterModule A χ) :=
    LinearMap.single A (fun _ : ι ↦ InducedCharacterModule A χ) j
  let projQ (i : ι) : (ι → InducedCharacterModule A χ) →ₗ[A] InducedCharacterModule A χ :=
    LinearMap.proj i
  let rightMulEnd (a : A) : Module.End A A :=
    { toFun x := x * a, map_add' x₁ x₂ := add_mul x₁ x₂ a, map_smul' _ _ := by simp [mul_assoc] }
  let conjEnd (a : A) : Module.End A (ι → InducedCharacterModule A χ) :=
    ePi.symm.toLinearMap.comp ((rightMulEnd a).comp ePi.toLinearMap)
  let toMat (a : A) : Matrix ι ι (HeckeReductionAlgebra A χ) :=
    Matrix.of fun i j ↦ toHecke χ ((projQ j).comp ((conjEnd a).comp (singleQ i)))
  let ofMatEnd (M : Matrix ι ι (HeckeReductionAlgebra A χ)) :
      Module.End A (ι → InducedCharacterModule A χ) :=
    { toFun f j := ∑ i : ι, ofHecke χ (M i j) (f i)
      map_add' _ _ := by ext j; simp [Finset.sum_add_distrib]
      map_smul' _ _ := by ext j; simp [Finset.smul_sum] }
  let ofMat (M : Matrix ι ι (HeckeReductionAlgebra A χ)) : A := ePi (ofMatEnd M (ePi.symm 1))
  have hPiDecomp : ∀ f : ι → InducedCharacterModule A χ, f = ∑ i : ι, singleQ i (f i) := fun f ↦ by
    ext j; simp [singleQ, Finset.sum_apply, Pi.single_apply]
  have hunop : ∀ (s : Finset ι) (g : ι → HeckeReductionAlgebra A χ)
      (q : InducedCharacterModule A χ),
      ofHecke χ (∑ m ∈ s, g m) q = ∑ m ∈ s, ofHecke χ (g m) q := fun s g q ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons m s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ofHecke_add, LinearMap.add_apply, ih]
  refine AlgEquiv.ofAlgHom
    { toFun := toMat
      map_one' := by
        ext i j; apply ofHecke_injective χ; apply LinearMap.ext; intro q
        simp only [toMat, Matrix.of_apply, ofHecke_toHecke, Matrix.one_apply]
        split_ifs with hij
        · subst hij; change (ePi.symm (ePi (singleQ i q) * 1)) i = q
          rw [mul_one, ePi.symm_apply_apply]; simp [singleQ]
        · change (ePi.symm (ePi (singleQ i q) * 1)) j = 0
          rw [mul_one, ePi.symm_apply_apply]; simp [singleQ, Pi.single_eq_of_ne (Ne.symm hij)]
      map_mul' a₁ a₂ := by
        ext i j; apply ofHecke_injective χ; apply LinearMap.ext; intro q
        change (conjEnd (a₁ * a₂) (singleQ i q)) j =
          ofHecke χ (∑ m : ι, toMat a₁ i m * toMat a₂ m j) q
        rw [hunop]
        simp only [toMat, Matrix.of_apply, ofHecke_mul, ofHecke_toHecke, LinearMap.comp_apply]
        have hstep1 : conjEnd (a₁ * a₂) (singleQ i q) = conjEnd a₂ (conjEnd a₁ (singleQ i q)) := by
          change ePi.symm (ePi (singleQ i q) * (a₁ * a₂)) =
            ePi.symm (ePi (ePi.symm (ePi (singleQ i q) * a₁)) * a₂)
          rw [ePi.apply_symm_apply, mul_assoc]
        rw [hstep1]
        conv_lhs => rw [hPiDecomp (conjEnd a₁ (singleQ i q)), map_sum, Finset.sum_apply]
        rfl
      map_zero' := by
        ext i j; apply ofHecke_injective χ; apply LinearMap.ext; intro q
        change (ePi.symm (ePi (singleQ i q) * 0)) j = 0; simp
      map_add' a₁ a₂ := by
        ext i j; apply ofHecke_injective χ; apply LinearMap.ext; intro q
        change (ePi.symm (ePi (singleQ i q) * (a₁ + a₂))) j = _
        rw [mul_add, map_add]; rfl
      commutes' r := by
        ext i j; apply ofHecke_injective χ; apply LinearMap.ext; intro q
        have hr : ePi.symm (ePi (singleQ i q) * algebraMap k A r) = r • singleQ i q := by
          rw [← Algebra.commutes, ← Algebra.smul_def, ← algebraMap_smul A r (ePi (singleQ i q)),
            ← ePi.map_smul, ePi.symm_apply_apply, algebraMap_smul]
        change (ePi.symm (ePi (singleQ i q) * algebraMap k A r)) j =
          ofHecke χ ((algebraMap k (Matrix ι ι (HeckeReductionAlgebra A χ)) r) i j) q
        rw [hr, Pi.smul_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
        split_ifs with hij
        · subst hij; simp [singleQ]
        · simp [singleQ, Pi.single_eq_of_ne (Ne.symm hij)] }
    { toFun := ofMat
      map_one' := by
        change ePi (fun j ↦ ∑ i : ι, ofHecke χ ((1 : Matrix ι ι _) i j) ((ePi.symm 1) i)) = 1
        have hfun : (fun j ↦ ∑ i : ι, ofHecke χ ((1 : Matrix ι ι _) i j) ((ePi.symm 1) i)) =
            ePi.symm 1 := by
          ext j; rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; rw [Matrix.one_apply_ne hij, ofHecke_zero, LinearMap.zero_apply]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        rw [hfun, ePi.apply_symm_apply]
      map_mul' M₁ M₂ := by
        have hmulEnd : ∀ f : ι → InducedCharacterModule A χ,
            ofMatEnd (M₁ * M₂) f = ofMatEnd M₂ (ofMatEnd M₁ f) := fun f ↦ by
          ext j; simp only [ofMatEnd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, map_sum,
            hunop, ofHecke_mul, LinearMap.comp_apply]
          exact Finset.sum_comm
        change ePi (ofMatEnd (M₁ * M₂) (ePi.symm 1)) =
          ePi (ofMatEnd M₁ (ePi.symm 1)) * ePi (ofMatEnd M₂ (ePi.symm 1))
        rw [hmulEnd]
        have hsmul1 : ofMatEnd M₁ (ePi.symm 1) =
            ePi (ofMatEnd M₁ (ePi.symm 1)) • ePi.symm 1 := by
          rw [← ePi.symm.map_smul, smul_eq_mul, mul_one, ePi.symm_apply_apply]
        conv_lhs => rw [hsmul1, map_smul, map_smul, smul_eq_mul]
      map_zero' := by
        change ePi (fun _ ↦ ∑ _ : ι, (0 : InducedCharacterModule A χ)) = 0
        simp only [Finset.sum_const_zero]; exact map_zero ePi
      map_add' M₁ M₂ := by
        have hadd : ofMatEnd (M₁ + M₂) (ePi.symm 1) =
            ofMatEnd M₁ (ePi.symm 1) + ofMatEnd M₂ (ePi.symm 1) := by
          ext j; simp [ofMatEnd, Finset.sum_add_distrib]
        change ePi (ofMatEnd (M₁ + M₂) (ePi.symm 1)) = _
        rw [hadd, map_add]
      commutes' r := by
        change ePi (fun j ↦ ∑ i : ι,
            ofHecke χ ((algebraMap k (Matrix ι ι _) r) i j) ((ePi.symm 1) i)) =
          algebraMap k A r
        have hfun : (fun j ↦ ∑ i : ι,
            ofHecke χ ((algebraMap k (Matrix ι ι _) r) i j) ((ePi.symm 1) i)) =
            r • ePi.symm 1 := by
          ext j; rw [Algebra.algebraMap_eq_smul_one, Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, ofHecke_zero,
              LinearMap.zero_apply]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        rw [hfun, ← algebraMap_smul A r (ePi.symm 1), map_smul, ePi.apply_symm_apply,
          smul_eq_mul, mul_one] }
    (by
      ext M i j; apply ofHecke_injective χ; apply LinearMap.ext; intro q
      change (ePi.symm (ePi (singleQ i q) * ePi (ofMatEnd M (ePi.symm 1)))) j =
        ofHecke χ (M i j) q
      have hlin : ePi (singleQ i q) * ePi (ofMatEnd M (ePi.symm 1)) =
          ePi (ofMatEnd M (singleQ i q)) := by
        have hsmulQ : singleQ i q = ePi (singleQ i q) • ePi.symm 1 := by
          rw [← ePi.symm.map_smul, smul_eq_mul, mul_one, ePi.symm_apply_apply]
        conv_rhs => rw [hsmulQ, map_smul, map_smul, smul_eq_mul]
      rw [hlin, ePi.symm_apply_apply]
      change (∑ m : ι, ofHecke χ (M m j) (singleQ i q m)) = ofHecke χ (M i j) q
      rw [Finset.sum_eq_single i]
      · simp [singleQ]
      · intro m _ hmi; simp [singleQ, Pi.single_eq_of_ne hmi]
      · intro hi; exact (hi (Finset.mem_univ i)).elim)
    (by
      ext a
      change ePi (fun j ↦ ∑ i : ι, (conjEnd a (singleQ i ((ePi.symm 1) i))) j) = a
      have hsum : (fun j ↦ ∑ i : ι, (conjEnd a (singleQ i ((ePi.symm 1) i))) j) =
          conjEnd a (ePi.symm 1) := by
        ext j; conv_rhs => rw [hPiDecomp (ePi.symm 1), map_sum, Finset.sum_apply]
      rw [hsum]
      change ePi (ePi.symm (ePi (ePi.symm 1) * a)) = a
      rw [ePi.apply_symm_apply, ePi.apply_symm_apply, one_mul])

end MatrixAndDivisibility

/-! ### 6. Concrete boundary and non-commutative `2 × 2` Borel witnesses -/

section Witnesses

/-- Over a field `K` and a nontrivial `K`-algebra `A`, taking `B = ⊥` (`K · 1_A`) with the
canonical scalar retraction `Algebra.botEquiv K A` yields `Hk(A, ⊥, botEquiv) ≃ₐ[K] A`. -/
def heckeBotAlgEquiv {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A] [Nontrivial A] :
    HeckeReductionAlgebra A (Algebra.botEquiv K A).toAlgHom ≃ₐ[K] A := by
  let χ₀ : (⊥ : Subalgebra K A) →ₐ[K] K := (Algebra.botEquiv K A).toAlgHom
  have hIbot : characterLeftIdeal A χ₀ = ⊥ := by
    rw [characterLeftIdeal, Submodule.span_eq_bot]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
    have hχ : χ₀ ⟨algebraMap K A r, hx⟩ = r :=
      (algebraMap K A).injective
        (congrArg Subtype.val ((Algebra.botEquiv K A).symm_apply_apply ⟨algebraMap K A r, hx⟩))
    rw [hχ, sub_self]
  let eNorm : NormalizerQuotient A χ₀ ≃ₐ[K] A :=
    AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ (normalizerIdeal A χ₀) (idealNormalizer A χ₀).val
        (fun _ hv ↦ (Submodule.mem_bot A).mp (hIbot ▸ hv)))
      { toFun a := Ideal.Quotient.mk (normalizerIdeal A χ₀)
          ⟨a, fun m hm ↦ by
            have hm0 : m = 0 := (Submodule.mem_bot A).mp (hIbot ▸ hm)
            rw [hm0, zero_mul]; exact zero_mem _⟩
        map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl,
        commutes' _ := rfl }
      (by ext a; rfl)
      (by ext x; obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)
  exact (heckeNormalizerAlgEquiv A χ₀).trans eNorm

/-- Over `B = ⊤` (the full algebra `A`) with a global character `χ : A →ₐ[k] k`, the Hecke
reduction algebra collapses to `k`: `Hk(A, ⊤, χ) ≃ₐ[k] k`. -/
def heckeTopAlgEquiv {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    (χ : (⊤ : Subalgebra k A) →ₐ[k] k) :
    HeckeReductionAlgebra A χ ≃ₐ[k] k := by
  let toK : idealNormalizer A χ →ₐ[k] k :=
    χ.comp ((Subalgebra.topEquiv.symm.toAlgHom).comp (idealNormalizer A χ).val)
  have hker : ∀ v ∈ normalizerIdeal A χ, toK v = 0 := fun v hv ↦ by
    have hmem : ∀ m ∈ characterLeftIdeal A χ, χ ⟨m, trivial⟩ = 0 := fun m hm ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨b, rfl⟩
        have hb : (⟨(b : A) - algebraMap k A (χ b), trivial⟩ : (⊤ : Subalgebra k A)) =
            b - algebraMap k (⊤ : Subalgebra k A) (χ b) := rfl
        rw [hb, map_sub, AlgHom.commutes]; simp
      · exact map_zero χ
      · intro x y _ _ hx hy; change χ (⟨x, trivial⟩ + ⟨y, trivial⟩) = 0
        rw [map_add, hx, hy, add_zero]
      · intro a x _ hx; change χ (⟨a, trivial⟩ * ⟨x, trivial⟩) = 0
        rw [map_mul, hx, mul_zero]
    exact hmem (v : A) hv
  let desc : NormalizerQuotient A χ →ₐ[k] k :=
    Ideal.Quotient.liftₐ (normalizerIdeal A χ) toK hker
  have hbij : Function.Bijective desc := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun r ↦ ⟨algebraMap k _ r, desc.commutes r⟩⟩
    obtain ⟨v₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨v₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    apply Ideal.Quotient.eq.mpr
    change (v₁ : A) - (v₂ : A) ∈ characterLeftIdeal A χ
    have hsub : χ ⟨(v₁ : A) - (v₂ : A), trivial⟩ = 0 := by
      have hx' : χ ⟨(v₁ : A), trivial⟩ = χ ⟨(v₂ : A), trivial⟩ := hx
      change χ (⟨(v₁ : A), trivial⟩ - ⟨(v₂ : A), trivial⟩) = 0
      rw [map_sub, hx', sub_self]
    simpa [hsub] using sub_algebraMap_mem_characterLeftIdeal (χ := χ) ⟨(v₁ : A) - (v₂ : A), trivial⟩
  exact (heckeNormalizerAlgEquiv A χ).trans (AlgEquiv.ofBijective desc hbij)

/-- The upper-triangular Borel `k`-subalgebra `{M ∈ Matrix (Fin 2) (Fin 2) k | M 1 0 = 0}`. -/
def matrixTwoBorelSubalgebra (k : Type u) [CommRing k] :
    Subalgebra k (Matrix (Fin 2) (Fin 2) k) where
  carrier := { M | M 1 0 = 0 }
  mul_mem' {M N} hM hN := by
    have hM' : M 1 0 = 0 := hM; have hN' : N 1 0 = 0 := hN
    change (M * N) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM', hN']
  one_mem' := rfl
  add_mem' {M N} hM hN := by
    have hM' : M 1 0 = 0 := hM; have hN' : N 1 0 = 0 := hN
    change M 1 0 + N 1 0 = 0; rw [hM', hN', add_zero]
  zero_mem' := rfl
  algebraMap_mem' r := by
    change (algebraMap k (Matrix (Fin 2) (Fin 2) k) r) 1 0 = 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne (by decide),
      smul_zero]

/-- The Borel character `χ(M) = M 0 0` on `matrixTwoBorelSubalgebra k`. -/
def matrixTwoBorelChar (k : Type u) [CommRing k] :
    matrixTwoBorelSubalgebra k →ₐ[k] k where
  toFun M := M.1 0 0
  map_one' := rfl
  map_mul' M N := by
    have hN : N.1 1 0 = 0 := N.2
    change (M.1 * N.1) 0 0 = M.1 0 0 * N.1 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hN]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    change (algebraMap k (Matrix (Fin 2) (Fin 2) k) r) 0 0 = r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]

private lemma mem_matrixTwoBorelIdeal_iff {k : Type u} [CommRing k]
    (M : Matrix (Fin 2) (Fin 2) k) :
    M ∈ characterLeftIdeal (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k) ↔
      M 0 0 = 0 ∧ M 1 0 = 0 := by
  let E11 : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hE11 : E11 ∈ characterLeftIdeal (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k) := by
    have hχ : matrixTwoBorelChar k ⟨E11, rfl⟩ = 0 := rfl
    simpa [hχ] using
      sub_algebraMap_mem_characterLeftIdeal (χ := matrixTwoBorelChar k) ⟨E11, rfl⟩
  refine ⟨fun hM ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨b, rfl⟩
      have h00 : (algebraMap k (Matrix (Fin 2) (Fin 2) k) (b.1 0 0)) 0 0 = b.1 0 0 := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
      have h10 : (algebraMap k (Matrix (Fin 2) (Fin 2) k) (b.1 0 0)) 1 0 = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne (by decide),
          smul_zero]
      have hb2 : b.1 1 0 = 0 := b.2
      exact ⟨by
          change b.1 0 0 - (algebraMap k (Matrix (Fin 2) (Fin 2) k) (b.1 0 0)) 0 0 = 0
          rw [h00, sub_self],
        by
          change b.1 1 0 - (algebraMap k (Matrix (Fin 2) (Fin 2) k) (b.1 0 0)) 1 0 = 0
          rw [hb2, h10, sub_self]⟩
    · exact ⟨rfl, rfl⟩
    · intro X Y _ _ hX hY
      exact ⟨by change X 0 0 + Y 0 0 = 0; rw [hX.1, hY.1, add_zero],
        by change X 1 0 + Y 1 0 = 0; rw [hX.2, hY.2, add_zero]⟩
    · intro X Y _ hY
      exact ⟨by change (X * Y) 0 0 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, hY.1, hY.2],
        by change (X * Y) 1 0 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, hY.1, hY.2]⟩
  · have hME : M = M * E11 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E11, Matrix.mul_apply, h0, h1]
    rw [hME]
    exact (characterLeftIdeal (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k)).smul_mem M hE11

/-- Over a field `K`, `Q_χ` for `matrixTwoBorelChar K` has `K`-dimension `2`. -/
theorem finrank_induced_matrixTwoBorel (K : Type u) [Field K] :
    Module.finrank K (InducedCharacterModule (Matrix (Fin 2) (Fin 2) K)
      (matrixTwoBorelChar K)) = 2 := by
  let colZero : Matrix (Fin 2) (Fin 2) K →ₗ[K] (Fin 2 → K) :=
    { toFun M i := M i 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let Ik : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
    (characterLeftIdeal (Matrix (Fin 2) (Fin 2) K) (matrixTwoBorelChar K)).restrictScalars K
  have hkerCol : Ik = LinearMap.ker colZero := by
    ext M
    change M ∈ characterLeftIdeal (Matrix (Fin 2) (Fin 2) K) (matrixTwoBorelChar K) ↔
      colZero M = 0
    rw [mem_matrixTwoBorelIdeal_iff]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ ⟨congrFun h 0, congrFun h 1⟩⟩
    ext i; fin_cases i
    · exact h0
    · exact h1
  have hsurjCol : Function.Surjective colZero := fun v ↦
    ⟨Matrix.of (fun i j ↦ if j = 0 then v i else 0), by
      ext i; change (Matrix.of fun i j ↦ if j = 0 then v i else 0) i 0 = v i; simp⟩
  let quotEquivK : (Matrix (Fin 2) (Fin 2) K ⧸ Ik) ≃ₗ[K] (Fin 2 → K) :=
    Submodule.quotEquivOfEq Ik (LinearMap.ker colZero) hkerCol ≪≫ₗ
      colZero.quotKerEquivOfSurjective hsurjCol
  let idQuot :
      (Matrix (Fin 2) (Fin 2) K ⧸
        characterLeftIdeal (Matrix (Fin 2) (Fin 2) K) (matrixTwoBorelChar K)) ≃ₗ[K]
      (Matrix (Fin 2) (Fin 2) K ⧸ Ik) :=
    { toFun x := x, invFun x := x, map_add' _ _ := rfl, map_smul' _ _ := rfl,
      left_inv _ := rfl, right_inv _ := rfl }
  let fullEquivK :
      InducedCharacterModule (Matrix (Fin 2) (Fin 2) K) (matrixTwoBorelChar K) ≃ₗ[K] (Fin 2 → K) :=
    ((inducedQuotientLinearEquiv (Matrix (Fin 2) (Fin 2) K)
      (matrixTwoBorelChar K)).restrictScalars K).trans (idQuot.trans quotEquivK)
  rw [LinearEquiv.finrank_eq fullEquivK, Module.finrank_fin_fun]

/-- Over every commutative ring `k`, the Hecke reduction algebra of `(M₂(k), B, χ)` is canonically
isomorphic as a `k`-algebra to `k`. -/
def matrixTwoHeckeAlgEquiv (k : Type u) [CommRing k] :
    HeckeReductionAlgebra (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k) ≃ₐ[k] k := by
  let E01 : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hE01 : E01 ∈ characterLeftIdeal (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k) :=
    (mem_matrixTwoBorelIdeal_iff E01).mpr ⟨rfl, rfl⟩
  have hNormBorel : ∀ V : idealNormalizer (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k),
      V.1 1 0 = 0 := fun V ↦ by
    have h0 := ((mem_matrixTwoBorelIdeal_iff (E01 * V.1)).mp (V.2 E01 hE01)).1
    simpa [E01, Matrix.mul_apply, Fin.sum_univ_two] using h0
  let evalHom : idealNormalizer (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k) →ₐ[k] k :=
    { toFun V := V.1 0 0, map_one' := rfl, map_zero' := rfl, map_add' _ _ := rfl
      map_mul' V W := by
        change (V.1 * W.1) 0 0 = V.1 0 0 * W.1 0 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, hNormBorel W]
      commutes' r := by
        change (algebraMap k (Matrix (Fin 2) (Fin 2) k) r) 0 0 = r
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] }
  let desc : NormalizerQuotient (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k) →ₐ[k] k :=
    Ideal.Quotient.liftₐ
      (normalizerIdeal (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k)) evalHom
      (fun V hV ↦ ((mem_matrixTwoBorelIdeal_iff V.1).mp hV).1)
  have hbij : Function.Bijective desc := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun r ↦ ⟨algebraMap k _ r, desc.commutes r⟩⟩
    obtain ⟨V₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨V₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    apply Ideal.Quotient.eq.mpr
    change V₁.1 - V₂.1 ∈ characterLeftIdeal (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k)
    rw [mem_matrixTwoBorelIdeal_iff]
    have hx' : V₁.1 0 0 = V₂.1 0 0 := hx
    exact ⟨by change V₁.1 0 0 - V₂.1 0 0 = 0; rw [hx', sub_self],
      by change V₁.1 1 0 - V₂.1 1 0 = 0; rw [hNormBorel V₁, hNormBorel V₂, sub_self]⟩
  exact (heckeNormalizerAlgEquiv (Matrix (Fin 2) (Fin 2) k) (matrixTwoBorelChar k)).trans
    (AlgEquiv.ofBijective desc hbij)

end Witnesses

end ConstrainedReduction
