/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Symbol

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Roots of Unity and Tate's Cup-Product Steinberg Theorem

For an arbitrary field `F` with separable closure `Fˢ` and absolute Galois group
`G_F = Gal(Fˢ/F)` (`TauCeti.AbsoluteGaloisGroup F`), and an exponent `m : ℕ`, two Kummer
cohomology classes in `H¹(G_F, μ_m)` cup canonically not into `H²(G_F, μ_m)` (which requires a
primitive `m`-th root of unity in `F` to untwist), but into the second continuous cohomology of
the diagonal Galois twist

```text
μ_m^{⊗ 2} = μ_m(Fˢ) ⊗_ℤ μ_m(Fˢ),      g • (x ⊗ y) = (g • x) ⊗ (g • y).
```

Following J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976),
257–274, and C. A. Weibel, *The K-Book*, Chapter III, Section 6, this module constructs the
dedicated discrete continuous `G_F`-module `TateCupSteinberg.MuTensorTwo F m` with zero global
instance pollution on `TensorProduct`, defines the continuous cochain cup product
`TateCupSteinberg.cupClasses` and Kummer cup pairings `TateCupSteinberg.kummerCup` and
`TateCupSteinberg.primePowKummerCup`, proves multiplicative bilinearity, `m`-torsion, `m`-th
power vanishing, norm vanishing, and Tate's cup-product Steinberg theorem
`δ(a) ⌣ δ(1 - a) = 0`, deduces the Milnor–Steinberg identities `(a, -a) = 0`,
`(a, a) = (a, -1)`, and `(b, a) = -(a, b)`, establishes the primitive-root contraction
isomorphism `μ_m^{⊗ 2} ≃+ μ_m` and its compatibility with `kummerCupPairing` and
`kummerBrauerClass`, and proves concrete non-vacuity and sharpness over `ℝ` at `p = 2, n = 1`.

## Main declarations

- Twisted Galois module `μ_m^{⊗ 2}`: `TateCupSteinberg.MuTensorTwo`,
  `TateCupSteinberg.muTensorTwoEquivTensor`, `TateCupSteinberg.muTensorTwoPairing`,
  `TateCupSteinberg.muTensorTwoPairing_smul`, `TateCupSteinberg.nsmul_eq_zero`,
  `TateCupSteinberg.muTensorTwoPairing_comm`, `TateCupSteinberg.muTensorTwoLift`,
  `TateCupSteinberg.muTensorTwoLiftEquivariant`.
- Continuous cup product and Kummer pairings: `TateCupSteinberg.cupClasses`,
  `TateCupSteinberg.kummerCup`, `TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne`,
  `TateCupSteinberg.primePowKummerCup`, `TateCupSteinberg.nsmul_H2_eq_zero`,
  `TateCupSteinberg.cupClasses_swap`,
  `TateCupSteinberg.explicitCoeff2_muTensorTwoLiftEquivariant_cupClasses`.
- Bilinearity, torsion, power vanishing, and norm vanishing:
  `TateCupSteinberg.kummerCup_mul_left`, `TateCupSteinberg.kummerCup_mul_right`,
  `TateCupSteinberg.nsmul_kummerCup_eq_zero`,
  `TateCupSteinberg.kummerCup_eq_zero_of_mem_powerSubgroup_left`,
  `TateCupSteinberg.kummerCup_normUnits_eq_zero`, and prime-power specializations.
- Tate's cup-product Steinberg theorem and Milnor–Steinberg consequences:
  `TateCupSteinberg.cupClasses_kummerMap_eq_zero_of_add_eq_one`,
  `TateCupSteinberg.cupClasses_kummerMap_one_sub_eq_zero`,
  `TateCupSteinberg.kummerCup_eq_zero_of_add_eq_one`,
  `TateCupSteinberg.primePowKummerCup_eq_zero_of_add_eq_one`,
  `TateCupSteinberg.kummerCup_neg_self`, `TateCupSteinberg.kummerCup_self_eq_neg_one`,
  `TateCupSteinberg.kummerCup_swap`.
- Primitive-root contraction, Brauer torsion comparison, and real non-vacuity / sharpness:
  `TateCupSteinberg.zetaContraction`, `TateCupSteinberg.zetaContractionEquiv`,
  `TateCupSteinberg.zetaContractionH2`, `TateCupSteinberg.zetaContractionH2Equiv`,
  `TateCupSteinberg.muNRepH2Equiv_zetaContractionH2_kummerCup`,
  `TateCupSteinberg.h2MuToBr_zetaContractionH2_kummerCup`,
  `TateCupSteinberg.primePowKummerCup_real_two_one_eq_zero_iff`,
  `TateCupSteinberg.primePowKummerCup_real_neg_one_neg_one_ne_zero`,
  `TateCupSteinberg.primePowKummerCup_real_two_neg_one_eq_zero`,
  `TateCupSteinberg.exists_real_units_add_ne_one_and_primePowKummerCup_ne_zero`.
-/

public section

noncomputable section

namespace PaperLib.TateGaloisSymbol.TateCupSteinberg

open TauCeti

universe u v

/-! ### 1. The Twisted Galois Module `μ_m^{⊗ 2}` -/

section MuTensorTwo

/-- **The second twisted roots-of-unity Galois module `μ_m^{⊗ 2}`**: the abelian tensor square
`μ_m(Fˢ) ⊗_ℤ μ_m(Fˢ)` of the Kummer coefficient module `TauCeti.KummerCoeff F m`. Defining a
dedicated carrier equips `MuTensorTwo F m` with its discrete topology and diagonal continuous
`AbsoluteGaloisGroup F`-action without polluting global `TensorProduct` instances. -/
@[expose]
def MuTensorTwo (F : Type u) [Field F] (m : ℕ) : Type u :=
  TensorProduct ℤ (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)

/-- The canonical additive commutative group structure on `MuTensorTwo F m`. -/
instance instAddCommGroupMuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    AddCommGroup (MuTensorTwo F m) :=
  inferInstanceAs
    (AddCommGroup (TensorProduct ℤ (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)))

/-- The discrete topology on `MuTensorTwo F m`. -/
instance instTopologicalSpaceMuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    TopologicalSpace (MuTensorTwo F m) :=
  ⊥

/-- `MuTensorTwo F m` carries the discrete topology. -/
instance instDiscreteTopologyMuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    DiscreteTopology (MuTensorTwo F m) :=
  ⟨rfl⟩

/-- The canonical additive equivalence identifying `MuTensorTwo F m` with the underlying tensor
square `TensorProduct ℤ (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)`. -/
@[expose]
def muTensorTwoEquivTensor (F : Type u) [Field F] (m : ℕ) :
    MuTensorTwo F m ≃+ TensorProduct ℤ (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) :=
  AddEquiv.refl _

/-- **The canonical biadditive tensor pairing** `μ_m × μ_m → μ_m^{⊗ 2}`, sending `(x, y)` to
`x ⊗ₜ[ℤ] y`. -/
@[expose]
def muTensorTwoPairing (F : Type u) [Field F] (m : ℕ) :
    TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ MuTensorTwo F m :=
  ((LinearMap.toAddMonoidHom'.comp
      (TensorProduct.mk ℤ (TauCeti.KummerCoeff F m)
        (TauCeti.KummerCoeff F m)).toAddMonoidHom).compr₂
    (muTensorTwoEquivTensor F m).symm.toAddMonoidHom)

/-- Under `muTensorTwoEquivTensor`, `muTensorTwoPairing F m x y` is the pure tensor
`x ⊗ₜ[ℤ] y`. -/
@[simp]
theorem muTensorTwoEquivTensor_muTensorTwoPairing (F : Type u) [Field F] (m : ℕ)
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoEquivTensor F m (muTensorTwoPairing F m x y) = x ⊗ₜ[ℤ] y :=
  rfl

/-- **The diagonal distributive Galois action on `MuTensorTwo F m`**: an automorphism
`g ∈ AbsoluteGaloisGroup F` acts on pure tensors by `g • (x ⊗ y) = (g • x) ⊗ (g • y)`. -/
instance instDistribMulActionMuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    DistribMulAction (AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  let actHom (g : AbsoluteGaloisGroup F) :
      TauCeti.KummerCoeff F m →ₗ[ℤ] TauCeti.KummerCoeff F m :=
    ({ toFun := fun x ↦ g • x
       map_zero' := smul_zero g
       map_add' := smul_add g } :
        TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toIntLinearMap
  let smulFn (g : AbsoluteGaloisGroup F) (z : MuTensorTwo F m) : MuTensorTwo F m :=
    (muTensorTwoEquivTensor F m).symm
      (TensorProduct.map (actHom g) (actHom g) (muTensorTwoEquivTensor F m z))
  { smul := smulFn
    one_smul := fun z ↦ by
      apply (muTensorTwoEquivTensor F m).injective
      change muTensorTwoEquivTensor F m (smulFn 1 z) = muTensorTwoEquivTensor F m z
      dsimp only [smulFn]
      rw [AddEquiv.apply_symm_apply]
      have hid : actHom 1 = LinearMap.id := by
        apply LinearMap.ext
        intro x
        exact one_smul (AbsoluteGaloisGroup F) x
      rw [hid, TensorProduct.map_id, LinearMap.id_apply]
    mul_smul := fun g h z ↦ by
      apply (muTensorTwoEquivTensor F m).injective
      change muTensorTwoEquivTensor F m (smulFn (g * h) z) =
        muTensorTwoEquivTensor F m (smulFn g (smulFn h z))
      dsimp only [smulFn]
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      have hcomp : actHom (g * h) = (actHom g).comp (actHom h) := by
        apply LinearMap.ext
        intro x
        exact mul_smul g h x
      rw [hcomp, TensorProduct.map_comp, LinearMap.comp_apply]
    smul_zero := fun g ↦ by
      apply (muTensorTwoEquivTensor F m).injective
      change muTensorTwoEquivTensor F m (smulFn g 0) = muTensorTwoEquivTensor F m 0
      dsimp only [smulFn]
      rw [AddEquiv.apply_symm_apply, map_zero, map_zero]
    smul_add := fun g z₁ z₂ ↦ by
      apply (muTensorTwoEquivTensor F m).injective
      change muTensorTwoEquivTensor F m (smulFn g (z₁ + z₂)) =
        muTensorTwoEquivTensor F m (smulFn g z₁ + smulFn g z₂)
      dsimp only [smulFn]
      rw [AddEquiv.apply_symm_apply, map_add, map_add, map_add]
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }

/-- **`AbsoluteGaloisGroup F`-equivariance of `muTensorTwoPairing`**: the diagonal Galois action
satisfies `(g • x) ⊗ (g • y) = g • (x ⊗ y)`. -/
theorem muTensorTwoPairing_smul (F : Type u) [Field F] (m : ℕ)
    (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m (g • x) (g • y) = g • muTensorTwoPairing F m x y := by
  apply (muTensorTwoEquivTensor F m).injective
  rw [muTensorTwoEquivTensor_muTensorTwoPairing]
  let act : TauCeti.KummerCoeff F m →ₗ[ℤ] TauCeti.KummerCoeff F m :=
    ({ toFun := fun u ↦ g • u
       map_zero' := smul_zero g
       map_add' := smul_add g } :
        TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toIntLinearMap
  change (g • x) ⊗ₜ[ℤ] (g • y) =
    muTensorTwoEquivTensor F m
      ((muTensorTwoEquivTensor F m).symm
        (TensorProduct.map act act (muTensorTwoEquivTensor F m (muTensorTwoPairing F m x y))))
  rw [AddEquiv.apply_symm_apply, muTensorTwoEquivTensor_muTensorTwoPairing]
  rw [TensorProduct.map_tmul]
  rfl

/-- **Continuity of the diagonal Galois action on `MuTensorTwo F m`**: every element of
`MuTensorTwo F m` is a finite sum of pure tensors whose coordinates have open stabilizers in
`AbsoluteGaloisGroup F`, so every point stabilizer in `MuTensorTwo F m` is open. -/
instance instContinuousSMulMuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    ContinuousSMul (AbsoluteGaloisGroup F) (MuTensorTwo F m) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro z
  obtain ⟨t, rfl⟩ := (muTensorTwoEquivTensor F m).symm.surjective z
  refine TensorProduct.inductionOn t (fun x y ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
  · have hx : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) x :
        Set (AbsoluteGaloisGroup F)) :=
      (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) x
    have hy : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) y :
        Set (AbsoluteGaloisGroup F)) :=
      (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) y
    apply Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) x ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) y)
    · intro g hg
      have hgx : g • x = x := hg.1
      have hgy : g • y = y := hg.2
      change g • muTensorTwoPairing F m x y = muTensorTwoPairing F m x y
      rw [← muTensorTwoPairing_smul, hgx, hgy]
    · rw [Subgroup.coe_inf]
      exact hx.inter hy
  · rw [map_add]
    apply Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) ((muTensorTwoEquivTensor F m).symm t₁) ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) ((muTensorTwoEquivTensor F m).symm t₂))
    · intro g hg
      have hg₁ : g • (muTensorTwoEquivTensor F m).symm t₁ =
          (muTensorTwoEquivTensor F m).symm t₁ := hg.1
      have hg₂ : g • (muTensorTwoEquivTensor F m).symm t₂ =
          (muTensorTwoEquivTensor F m).symm t₂ := hg.2
      change g • ((muTensorTwoEquivTensor F m).symm t₁ +
          (muTensorTwoEquivTensor F m).symm t₂) =
        (muTensorTwoEquivTensor F m).symm t₁ + (muTensorTwoEquivTensor F m).symm t₂
      rw [smul_add, hg₁, hg₂]
    · rw [Subgroup.coe_inf]
      exact ih₁.inter ih₂

/-- **The twisted module `MuTensorTwo F m` is killed by `m`**: for every `z : MuTensorTwo F m`,
`m • z = 0`. -/
@[simp]
theorem nsmul_eq_zero (F : Type u) [Field F] (m : ℕ) (z : MuTensorTwo F m) :
    m • z = 0 := by
  obtain ⟨t, rfl⟩ := (muTensorTwoEquivTensor F m).symm.surjective z
  refine TensorProduct.inductionOn t (fun x y ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
  · change m • muTensorTwoPairing F m x y = 0
    rw [← map_nsmul (muTensorTwoPairing F m x) m y]
    rw [TauCeti.nsmul_additive_rootsOfUnity_eq_zero m y]
    rw [map_zero]
  · rw [map_add, smul_add, ih₁, ih₂, add_zero]

/-- Because `MuTensorTwo F m` is annihilated by `m`, it carries a canonical `ZMod m`-module
structure. -/
instance instModuleZModMuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    Module (ZMod m) (MuTensorTwo F m) :=
  AddCommGroup.zmodModule (nsmul_eq_zero F m)

/-- **Symmetry of `muTensorTwoPairing` for nonzero `m`**: when `m ≠ 0`, `μ_m(Fˢ)` is a cyclic
group, so `x ⊗ y = y ⊗ x` for all `x, y ∈ μ_m(Fˢ)`. -/
theorem muTensorTwoPairing_comm (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m x y = muTensorTwoPairing F m y x := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := rootsOfUnity m (SeparableClosure F))
  let g₀ : TauCeti.KummerCoeff F m := Additive.ofMul γ
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hγ x.toMul)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hγ y.toMul)
  have hx : x = i • g₀ := by
    apply Additive.toMul.injective
    rw [toMul_zsmul]
    exact hi.symm
  have hy : y = j • g₀ := by
    apply Additive.toMul.injective
    rw [toMul_zsmul]
    exact hj.symm
  have hpair : ∀ a b : ℤ,
      muTensorTwoPairing F m (a • g₀) (b • g₀) = (a * b) • muTensorTwoPairing F m g₀ g₀ := by
    intro a b
    rw [map_zsmul (muTensorTwoPairing F m (a • g₀)) b g₀]
    rw [map_zsmul (muTensorTwoPairing F m) a g₀]
    rw [AddMonoidHom.zsmul_apply]
    rw [smul_smul, mul_comm b a]
  rw [hx, hy, hpair i j, hpair j i, mul_comm i j]

/-- For nonzero `m`, flipping the arguments of `muTensorTwoPairing F m` leaves it unchanged. -/
@[simp]
theorem muTensorTwoPairing_flip (F : Type u) [Field F] (m : ℕ) [NeZero m] :
    (muTensorTwoPairing F m).flip = muTensorTwoPairing F m := by
  ext x y
  exact muTensorTwoPairing_comm F m y x

/-- **Universal property of `MuTensorTwo F m`**: every biadditive pairing
`B : μ_m →+ μ_m →+ A` into an additive commutative group `A` lifts to an additive homomorphism
`MuTensorTwo F m →+ A`. -/
@[expose]
def muTensorTwoLift {F : Type u} [Field F] {m : ℕ} {A : Type v} [AddCommGroup A]
    (B : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ A) :
    MuTensorTwo F m →+ A :=
  (TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun x y ↦ B x y)
      (fun x₁ x₂ y ↦ by rw [map_add, AddMonoidHom.add_apply])
      (fun c x y ↦ by rw [map_zsmul, AddMonoidHom.zsmul_apply])
      (fun x y₁ y₂ ↦ map_add (B x) y₁ y₂)
      (fun c x y ↦ map_zsmul (B x) c y))).toAddMonoidHom.comp
    (muTensorTwoEquivTensor F m).toAddMonoidHom

/-- `muTensorTwoLift B` evaluates on `muTensorTwoPairing F m x y` as `B x y`. -/
@[simp]
theorem muTensorTwoLift_pairing {F : Type u} [Field F] {m : ℕ} {A : Type v} [AddCommGroup A]
    (B : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ A)
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoLift B (muTensorTwoPairing F m x y) = B x y := by
  simp [muTensorTwoLift]

/-- **Uniqueness in the universal property of `MuTensorTwo F m`**: two additive homomorphisms out
of `MuTensorTwo F m` that agree on all pure tensors `muTensorTwoPairing F m x y` are equal. -/
theorem muTensorTwoLift_unique {F : Type u} [Field F] {m : ℕ} {A : Type v} [AddCommGroup A]
    {φ ψ : MuTensorTwo F m →+ A}
    (h : ∀ x y : TauCeti.KummerCoeff F m,
      φ (muTensorTwoPairing F m x y) = ψ (muTensorTwoPairing F m x y)) :
    φ = ψ := by
  ext z
  obtain ⟨t, rfl⟩ := (muTensorTwoEquivTensor F m).symm.surjective z
  refine TensorProduct.inductionOn t (fun x y ↦ h x y) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
  rw [map_add, map_add, map_add, ih₁, ih₂]

/-- If `B : μ_m →+ μ_m →+ A` is `AbsoluteGaloisGroup F`-equivariant, then its lift
`muTensorTwoLift B : MuTensorTwo F m →+ A` is `AbsoluteGaloisGroup F`-equivariant. -/
theorem muTensorTwoLift_smul {F : Type u} [Field F] {m : ℕ} {A : Type v} [AddCommGroup A]
    [DistribMulAction (AbsoluteGaloisGroup F) A]
    (B : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ A)
    (hB : ∀ (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      B (g • x) (g • y) = g • B x y)
    (g : AbsoluteGaloisGroup F) (z : MuTensorTwo F m) :
    muTensorTwoLift B (g • z) = g • muTensorTwoLift B z := by
  let smulDom : MuTensorTwo F m →+ MuTensorTwo F m :=
    { toFun := fun w ↦ g • w
      map_zero' := smul_zero g
      map_add' := smul_add g }
  let smulCod : A →+ A :=
    { toFun := fun a ↦ g • a
      map_zero' := smul_zero g
      map_add' := smul_add g }
  have heq : (muTensorTwoLift B).comp smulDom = smulCod.comp (muTensorTwoLift B) := by
    apply muTensorTwoLift_unique
    intro x y
    simp only [smulDom, smulCod, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← muTensorTwoPairing_smul, muTensorTwoLift_pairing, muTensorTwoLift_pairing]
    exact hB g x y
  simpa [smulDom, smulCod] using DFunLike.congr_fun heq z

/-- **Equivariant universal lift** `MuTensorTwo F m →+[AbsoluteGaloisGroup F] A` associated to an
`AbsoluteGaloisGroup F`-equivariant biadditive pairing `B : μ_m →+ μ_m →+ A`. -/
@[expose]
def muTensorTwoLiftEquivariant {F : Type u} [Field F] {m : ℕ} {A : Type v} [AddCommGroup A]
    [DistribMulAction (AbsoluteGaloisGroup F) A]
    (B : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ A)
    (hB : ∀ (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      B (g • x) (g • y) = g • B x y) :
    MuTensorTwo F m →+[AbsoluteGaloisGroup F] A :=
  { muTensorTwoLift B with map_smul' := muTensorTwoLift_smul B hB }

/-- The bundled equivariant lift `muTensorTwoLiftEquivariant B hB` evaluates as
`muTensorTwoLift B`. -/
@[simp]
theorem muTensorTwoLiftEquivariant_apply {F : Type u} [Field F] {m : ℕ} {A : Type v}
    [AddCommGroup A] [DistribMulAction (AbsoluteGaloisGroup F) A]
    (B : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ A)
    (hB : ∀ (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      B (g • x) (g • y) = g • B x y)
    (z : MuTensorTwo F m) :
    muTensorTwoLiftEquivariant B hB z = muTensorTwoLift B z :=
  rfl

end MuTensorTwo

/-! ### 2. Continuous Cup Product of Kummer Classes and Norm Vanishing -/

section CupAndKummer

/-- **The continuous cochain cup product**
`H¹(G_F, μ_m) →+ H¹(G_F, μ_m) →+ H²(G_F, μ_m^{⊗ 2})`, defined via `ContCohomology.explicitCup11`
along the canonical equivariant tensor pairing `muTensorTwoPairing F m`. -/
@[expose]
def cupClasses (F : Type u) [Field F] (m : ℕ) :
    ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) →+
      ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) →+
        ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  ContCohomology.explicitCup11 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
    (TauCeti.KummerCoeff F m) (MuTensorTwo F m) (muTensorTwoPairing F m)
    continuous_of_discreteTopology (muTensorTwoPairing_smul F m)

/-- On continuous `1`-cocycles `c₁, c₂ ∈ Z¹(G_F, μ_m)`, `cupClasses F m` is represented by the
continuous `2`-cocycle `(g, h) ↦ c₁(g) ⊗ (g • c₂(h))`. -/
@[simp]
theorem cupClasses_mk (F : Type u) [Field F] (m : ℕ)
    (c₁ c₂ : ContCohomology.Z1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    cupClasses F m (c₁ : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m))
        (c₂ : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) =
      ((⟨fun q : AbsoluteGaloisGroup F × AbsoluteGaloisGroup F ↦
          muTensorTwoPairing F m ((c₁ : AbsoluteGaloisGroup F → TauCeti.KummerCoeff F m) q.1)
            (q.1 • (c₂ : AbsoluteGaloisGroup F → TauCeti.KummerCoeff F m) q.2),
        ContCohomology.cup11_mem_Z2 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
          (TauCeti.KummerCoeff F m) (MuTensorTwo F m) (muTensorTwoPairing F m)
          continuous_of_discreteTopology (muTensorTwoPairing_smul F m) c₁.2 c₂.2⟩ :
          ContCohomology.Z2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)) :
        ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)) :=
  ContCohomology.explicitCup11_mk (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
    (TauCeti.KummerCoeff F m) (MuTensorTwo F m) (muTensorTwoPairing F m)
    continuous_of_discreteTopology (muTensorTwoPairing_smul F m) c₁ c₂

/-- **The Kummer cup class** `δ(a) ⌣ δ(b) ∈ H²(G_F, μ_m^{⊗ 2})` of two units `a, b ∈ Fˣ` when
`m` is invertible in `F`. -/
@[expose]
def kummerCup (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a b : Fˣ) :
    ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  cupClasses F m (TauCeti.kummerMap F m hm a).toAdd (TauCeti.kummerMap F m hm b).toAdd

/-- Defining equation of `kummerCup` as `cupClasses` applied to the Kummer classes of `a` and
`b`. -/
theorem kummerCup_def (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCup F m hm a b =
      cupClasses F m (TauCeti.kummerMap F m hm a).toAdd (TauCeti.kummerMap F m hm b).toAdd :=
  rfl

/-- **Invertibility of prime powers away from the characteristic**: if `p` is prime and
`ringChar F ≠ p`, then `(p ^ n : F)` is a unit in `F` for every `n : ℕ`. -/
theorem isUnit_prime_pow_of_ringChar_ne (F : Type u) [Field F] {p : ℕ} (n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) :
    IsUnit ((p ^ n : ℕ) : F) := by
  rw [isUnit_iff_ne_zero, Nat.cast_pow]
  apply pow_ne_zero n
  intro hp0
  have hdvd : ringChar F ∣ p := ringChar.dvd hp0
  rcases hp.eq_one_or_self_of_dvd (ringChar F) hdvd with h1 | hp_eq
  · exact CharP.ringChar_ne_one h1
  · exact hchar hp_eq

/-- **Prime-power Kummer cup class** `δ(a) ⌣ δ(b) ∈ H²(G_F, μ_{p^n}^{⊗ 2})` for a prime `p`
different from `ringChar F` and any `n : ℕ`. -/
@[expose]
def primePowKummerCup (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F (p ^ n)) :=
  kummerCup F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b

/-- Defining equation of `primePowKummerCup` as `kummerCup` at level `p ^ n`. -/
theorem primePowKummerCup_def (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    primePowKummerCup F p n hp hchar a b =
      kummerCup F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b :=
  rfl

/-- **Every class in `H²(G_F, μ_m^{⊗ 2})` is `m`-torsion**: `m • w = 0`. -/
theorem nsmul_H2_eq_zero (F : Type u) [Field F] (m : ℕ)
    (w : ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)) :
    m • w = 0 := by
  induction w using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hz : m • z = 0 := by
      ext q
      exact nsmul_eq_zero F m ((z : AbsoluteGaloisGroup F × AbsoluteGaloisGroup F → _) q)
    rw [hz, QuotientAddGroup.mk_zero]

/-- **Graded skew-symmetry of `cupClasses` for `m ≠ 0`**: `y ⌣ x = -(x ⌣ y)` on
`H¹(G_F, μ_m)` via cochain graded commutativity and symmetry of `muTensorTwoPairing`. -/
theorem cupClasses_swap (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (x y : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    cupClasses F m y x = -cupClasses F m x y := by
  have hcomm := ContCohomology.explicitCup11_eq_neg_flip (AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) (MuTensorTwo F m)
    (muTensorTwoPairing F m) continuous_of_discreteTopology (muTensorTwoPairing_smul F m) y x
  rw [cupClasses, hcomm, neg_inj]
  have hflip := muTensorTwoPairing_flip F m
  congr 3

/-- **Universal factorization of `H¹` cup products through `cupClasses`**: for any discrete
continuous `G_F`-module `P` and equivariant biadditive pairing `μ : μ_m →+ μ_m →+ P`, pushing
`cupClasses F m x y` forward along `muTensorTwoLiftEquivariant μ hμ` recovers `x ⌣_μ y`. -/
theorem explicitCoeff2_muTensorTwoLiftEquivariant_cupClasses {F : Type u} [Field F] {m : ℕ}
    {P : Type v} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup F) P] [ContinuousSMul (AbsoluteGaloisGroup F) P]
    (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y)
    (x y : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    ContCohomology.explicitCoeff2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)
        (muTensorTwoLiftEquivariant μ hμ) continuous_of_discreteTopology (cupClasses F m x y) =
      ContCohomology.explicitCup11 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
        (TauCeti.KummerCoeff F m) P μ continuous_of_discreteTopology hμ x y := by
  have hnat := ContCohomology.explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) (MuTensorTwo F m)
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P
    (muTensorTwoPairing F m) continuous_of_discreteTopology (muTensorTwoPairing_smul F m)
    μ continuous_of_discreteTopology hμ
    (DistribMulActionHom.id (AbsoluteGaloisGroup F))
    (DistribMulActionHom.id (AbsoluteGaloisGroup F))
    (muTensorTwoLiftEquivariant μ hμ)
    continuous_id continuous_id continuous_of_discreteTopology
    (fun u v ↦ muTensorTwoLift_pairing μ u v) x y
  have hid : ∀ u : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m),
      ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
        (DistribMulActionHom.id (AbsoluteGaloisGroup F)) continuous_id u = u :=
    fun u ↦ DFunLike.congr_fun
      (ContCohomology.explicitCoeff1_id (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) u
  exact hnat.trans (congrArg₂
    (fun u v ↦ ContCohomology.explicitCup11 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
      (TauCeti.KummerCoeff F m) P μ continuous_of_discreteTopology hμ u v)
    (hid x) (hid y))

/-- **Multiplicativity of `kummerCup` in the first variable**:
`(a₁ * a₂, b) = (a₁, b) + (a₂, b)`. -/
theorem kummerCup_mul_left (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a₁ a₂ b : Fˣ) :
    kummerCup F m hm (a₁ * a₂) b = kummerCup F m hm a₁ b + kummerCup F m hm a₂ b := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_mul, toAdd_mul]
  rw [(cupClasses F m).map_add, AddMonoidHom.add_apply]

/-- **Multiplicativity of `kummerCup` in the second variable**:
`(a, b₁ * b₂) = (a, b₁) + (a, b₂)`. -/
theorem kummerCup_mul_right (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b₁ b₂ : Fˣ) :
    kummerCup F m hm a (b₁ * b₂) = kummerCup F m hm a b₁ + kummerCup F m hm a b₂ := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_mul, toAdd_mul]
  exact (cupClasses F m (TauCeti.kummerMap F m hm a).toAdd).map_add _ _

/-- The Kummer cup class vanishes when the first argument is `1`. -/
@[simp]
theorem kummerCup_one_left (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (b : Fˣ) :
    kummerCup F m hm 1 b = 0 := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_one, toAdd_one]
  rw [(cupClasses F m).map_zero, AddMonoidHom.zero_apply]

/-- The Kummer cup class vanishes when the second argument is `1`. -/
@[simp]
theorem kummerCup_one_right (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a : Fˣ) :
    kummerCup F m hm a 1 = 0 := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_one, toAdd_one]
  exact (cupClasses F m (TauCeti.kummerMap F m hm a).toAdd).map_zero

/-- Inversion in the first unit negates `kummerCup`. -/
@[simp]
theorem kummerCup_inv_left (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCup F m hm a⁻¹ b = -kummerCup F m hm a b := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_inv, toAdd_inv]
  rw [(cupClasses F m).map_neg, AddMonoidHom.neg_apply]

/-- Inversion in the second unit negates `kummerCup`. -/
@[simp]
theorem kummerCup_inv_right (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCup F m hm a b⁻¹ = -kummerCup F m hm a b := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_inv, toAdd_inv]
  exact (cupClasses F m (TauCeti.kummerMap F m hm a).toAdd).map_neg _

/-- Natural-number powers in the first argument pull out as scalar multiples of `kummerCup`. -/
@[simp]
theorem kummerCup_pow_left (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) (k : ℕ) :
    kummerCup F m hm (a ^ k) b = k • kummerCup F m hm a b := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_pow, toAdd_pow]
  rw [(cupClasses F m).map_nsmul, AddMonoidHom.nsmul_apply]

/-- Natural-number powers in the second argument pull out as scalar multiples of `kummerCup`. -/
@[simp]
theorem kummerCup_pow_right (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) (k : ℕ) :
    kummerCup F m hm a (b ^ k) = k • kummerCup F m hm a b := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_pow, toAdd_pow]
  exact (cupClasses F m (TauCeti.kummerMap F m hm a).toAdd).map_nsmul _ _

/-- Integer powers in the first argument pull out as integer multiples of `kummerCup`. -/
@[simp]
theorem kummerCup_zpow_left (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) (k : ℤ) :
    kummerCup F m hm (a ^ k) b = k • kummerCup F m hm a b := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_zpow, toAdd_zpow]
  rw [(cupClasses F m).map_zsmul, AddMonoidHom.zsmul_apply]

/-- Integer powers in the second argument pull out as integer multiples of `kummerCup`. -/
@[simp]
theorem kummerCup_zpow_right (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) (k : ℤ) :
    kummerCup F m hm a (b ^ k) = k • kummerCup F m hm a b := by
  dsimp only [kummerCup]
  rw [(TauCeti.kummerMap F m hm).map_zpow, toAdd_zpow]
  exact (cupClasses F m (TauCeti.kummerMap F m hm a).toAdd).map_zsmul _ _

/-- **The Kummer cup class is `m`-torsion**: `m • kummerCup F m hm a b = 0`. -/
theorem nsmul_kummerCup_eq_zero (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) :
    m • kummerCup F m hm a b = 0 :=
  nsmul_H2_eq_zero F m (kummerCup F m hm a b)

/-- **Vanishing of `kummerCup` on `m`-th powers in the first variable**: if
`a ∈ powerSubgroup Fˣ m`, then `kummerCup F m hm a b = 0`. -/
theorem kummerCup_eq_zero_of_mem_powerSubgroup_left (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {a : Fˣ} (ha : a ∈ powerSubgroup Fˣ m) (b : Fˣ) :
    kummerCup F m hm a b = 0 := by
  have hker : TauCeti.kummerMap F m hm a = 1 := by
    rw [← MonoidHom.mem_ker, TauCeti.ker_kummerMap hm]
    exact ha
  dsimp only [kummerCup]
  rw [hker, toAdd_one, (cupClasses F m).map_zero, AddMonoidHom.zero_apply]

/-- **Vanishing of `kummerCup` on `m`-th powers in the second variable**: if
`b ∈ powerSubgroup Fˣ m`, then `kummerCup F m hm a b = 0`. -/
theorem kummerCup_eq_zero_of_mem_powerSubgroup_right (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a : Fˣ) {b : Fˣ} (hb : b ∈ powerSubgroup Fˣ m) :
    kummerCup F m hm a b = 0 := by
  have hker : TauCeti.kummerMap F m hm b = 1 := by
    rw [← MonoidHom.mem_ker, TauCeti.ker_kummerMap hm]
    exact hb
  dsimp only [kummerCup]
  rw [hker, toAdd_one]
  exact (cupClasses F m (TauCeti.kummerMap F m hm a).toAdd).map_zero

/-- Multiplicativity of `primePowKummerCup` in the first variable. -/
theorem primePowKummerCup_mul_left (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a₁ a₂ b : Fˣ) :
    primePowKummerCup F p n hp hchar (a₁ * a₂) b =
      primePowKummerCup F p n hp hchar a₁ b + primePowKummerCup F p n hp hchar a₂ b :=
  kummerCup_mul_left F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a₁ a₂ b

/-- Multiplicativity of `primePowKummerCup` in the second variable. -/
theorem primePowKummerCup_mul_right (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b₁ b₂ : Fˣ) :
    primePowKummerCup F p n hp hchar a (b₁ * b₂) =
      primePowKummerCup F p n hp hchar a b₁ + primePowKummerCup F p n hp hchar a b₂ :=
  kummerCup_mul_right F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b₁ b₂

/-- `primePowKummerCup` vanishes at `1` on the left. -/
@[simp]
theorem primePowKummerCup_one_left (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (b : Fˣ) :
    primePowKummerCup F p n hp hchar 1 b = 0 :=
  kummerCup_one_left F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) b

/-- `primePowKummerCup` vanishes at `1` on the right. -/
@[simp]
theorem primePowKummerCup_one_right (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowKummerCup F p n hp hchar a 1 = 0 :=
  kummerCup_one_right F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a

/-- Inversion in the first argument negates `primePowKummerCup`. -/
@[simp]
theorem primePowKummerCup_inv_left (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    primePowKummerCup F p n hp hchar a⁻¹ b = -primePowKummerCup F p n hp hchar a b :=
  kummerCup_inv_left F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b

/-- Inversion in the second argument negates `primePowKummerCup`. -/
@[simp]
theorem primePowKummerCup_inv_right (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    primePowKummerCup F p n hp hchar a b⁻¹ = -primePowKummerCup F p n hp hchar a b :=
  kummerCup_inv_right F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b

/-- Integer powers in the first argument pull out of `primePowKummerCup`. -/
@[simp]
theorem primePowKummerCup_zpow_left (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) (k : ℤ) :
    primePowKummerCup F p n hp hchar (a ^ k) b =
      k • primePowKummerCup F p n hp hchar a b :=
  kummerCup_zpow_left F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b k

/-- Integer powers in the second argument pull out of `primePowKummerCup`. -/
@[simp]
theorem primePowKummerCup_zpow_right (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) (k : ℤ) :
    primePowKummerCup F p n hp hchar a (b ^ k) =
      k • primePowKummerCup F p n hp hchar a b :=
  kummerCup_zpow_right F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b k

/-- `primePowKummerCup F p n` is `p ^ n`-torsion. -/
theorem nsmul_primePowKummerCup_eq_zero (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    p ^ n • primePowKummerCup F p n hp hchar a b = 0 :=
  nsmul_kummerCup_eq_zero F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b

/-- Vanishing of `primePowKummerCup` when the first unit is a `p ^ n`-th power. -/
theorem primePowKummerCup_eq_zero_of_mem_powerSubgroup_left (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) {a : Fˣ}
    (ha : a ∈ powerSubgroup Fˣ (p ^ n)) (b : Fˣ) :
    primePowKummerCup F p n hp hchar a b = 0 :=
  kummerCup_eq_zero_of_mem_powerSubgroup_left F (p ^ n)
    (isUnit_prime_pow_of_ringChar_ne F n hp hchar) ha b

/-- Vanishing of `primePowKummerCup` when the second unit is a `p ^ n`-th power. -/
theorem primePowKummerCup_eq_zero_of_mem_powerSubgroup_right (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) {b : Fˣ}
    (hb : b ∈ powerSubgroup Fˣ (p ^ n)) :
    primePowKummerCup F p n hp hchar a b = 0 :=
  kummerCup_eq_zero_of_mem_powerSubgroup_right F (p ^ n)
    (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a hb

/-- **Norm vanishing for `kummerCup` via the projection formula**: if `L/F` is a finite
extension with an `F`-embedding `σ : L →ₐ[F] Fˢ` in which `a = β ^ m`, then
`kummerCup F m hm a (N_{L/F} c) = 0` for every unit `c ∈ Lˣ`. -/
theorem kummerCup_normUnits_eq_zero (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {L : Type v} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ m = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    kummerCup F m hm a (Algebra.normUnits F c) = 0 :=
  TauCeti.explicitCup11_kummerMap_normUnits_eq_zero (muTensorTwoPairing F m)
    (muTensorTwoPairing_smul F m) hm σ hβ c

/-- Prime-power specialization of norm vanishing for `primePowKummerCup`. -/
theorem primePowKummerCup_normUnits_eq_zero (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) {L : Type v} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ (p ^ n) = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    primePowKummerCup F p n hp hchar a (Algebra.normUnits F c) = 0 :=
  kummerCup_normUnits_eq_zero F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) σ hβ c

end CupAndKummer

/-! ### 3. Tate's Cup-Product Steinberg Theorem and Milnor–Steinberg Symbol Identities -/

section Steinberg

/-- **Tate's Cup-Product Steinberg Theorem on `cupClasses`** (Tate 1976): for `m` invertible in
`F` and units `a, b ∈ Fˣ` with `a + b = 1` in `F`, the cup product `δ(a) ⌣ δ(b)` in
`H²(G_F, μ_m^{⊗ 2})` vanishes. -/
theorem cupClasses_kummerMap_eq_zero_of_add_eq_one (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) {a b : Fˣ} (hab : (a : F) + (b : F) = 1) :
    cupClasses F m (TauCeti.kummerMap F m hm a).toAdd
      (TauCeti.kummerMap F m hm b).toAdd = 0 :=
  TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one (muTensorTwoPairing F m)
    (muTensorTwoPairing_smul F m) hm hab

/-- **Direct `1 - a` form of Tate's Cup-Product Steinberg Theorem on `cupClasses`**: for any unit
`a ∈ Fˣ` with `(a : F) ≠ 1`, `δ(a) ⌣ δ(1 - a) = 0` in `H²(G_F, μ_m^{⊗ 2})`. -/
theorem cupClasses_kummerMap_one_sub_eq_zero (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a : Fˣ) (ha : (a : F) ≠ 1) :
    cupClasses F m (TauCeti.kummerMap F m hm a).toAdd
      (TauCeti.kummerMap F m hm (Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr ha.symm))).toAdd =
        0 := by
  apply cupClasses_kummerMap_eq_zero_of_add_eq_one F m hm
  rw [Units.val_mk0, add_sub_cancel]

/-- **Tate's Cup-Product Steinberg Theorem for `kummerCup`** (Tate 1976): if
`(a : F) + (b : F) = 1`, then `kummerCup F m hm a b = 0`. -/
theorem kummerCup_eq_zero_of_add_eq_one (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {a b : Fˣ} (hab : (a : F) + (b : F) = 1) :
    kummerCup F m hm a b = 0 :=
  cupClasses_kummerMap_eq_zero_of_add_eq_one F m hm hab

/-- Direct `1 - a` form of Tate's Steinberg theorem for `kummerCup`. -/
theorem kummerCup_one_sub_eq_zero (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a : Fˣ) (ha : (a : F) ≠ 1) :
    kummerCup F m hm a (Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr ha.symm)) = 0 :=
  cupClasses_kummerMap_one_sub_eq_zero F m hm a ha

/-- **Tate's Cup-Product Steinberg Theorem at prime-power level `p ^ n`**: for `p` prime with
`ringChar F ≠ p` and units `a, b ∈ Fˣ` satisfying `(a : F) + (b : F) = 1`,
`primePowKummerCup F p n hp hchar a b = 0`. -/
theorem primePowKummerCup_eq_zero_of_add_eq_one (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) {a b : Fˣ} (hab : (a : F) + (b : F) = 1) :
    primePowKummerCup F p n hp hchar a b = 0 :=
  kummerCup_eq_zero_of_add_eq_one F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) hab

/-- Direct `1 - a` form of Tate's Steinberg theorem for `primePowKummerCup`. -/
theorem primePowKummerCup_one_sub_eq_zero (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a : Fˣ) (ha : (a : F) ≠ 1) :
    primePowKummerCup F p n hp hchar a
      (Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr ha.symm)) = 0 :=
  kummerCup_one_sub_eq_zero F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a ha

/-- **Opposite-sign vanishing `(a, -a) = 0`**, deduced algebraically from bilinearity and Tate's
Steinberg theorem via `-a = (1 - a) * (1 - a⁻¹)⁻¹` for `a ≠ 1`. -/
theorem kummerCup_neg_self (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a : Fˣ) :
    kummerCup F m hm a (-a) = 0 := by
  by_cases ha1 : a = 1
  · rw [ha1, kummerCup_one_left]
  · have ha_val : (a : F) ≠ 1 := by
      intro h
      exact ha1 (Units.ext h)
    have hainv_val : ((a⁻¹ : Fˣ) : F) ≠ 1 := by
      intro h
      apply ha1
      apply inv_injective
      rw [inv_one]
      exact Units.ext h
    let u : Fˣ := Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr ha_val.symm)
    let v : Fˣ := Units.mk0 (1 - ((a⁻¹ : Fˣ) : F)) (sub_ne_zero.mpr hainv_val.symm)
    have huv : -a = u * v⁻¹ := by
      apply mul_right_cancel (b := v)
      rw [inv_mul_cancel_right]
      apply Units.ext
      rw [Units.val_mul, Units.val_neg]
      change -(a : F) * (1 - ((a⁻¹ : Fˣ) : F)) = 1 - (a : F)
      rw [Units.val_inv_eq_inv_val]
      have ha0 : (a : F) ≠ 0 := a.ne_zero
      rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ ha0, sub_neg_eq_add, neg_add_eq_sub]
    have hu0 : kummerCup F m hm a u = 0 := kummerCup_one_sub_eq_zero F m hm a ha_val
    have hv_inv : kummerCup F m hm a⁻¹ v = 0 := kummerCup_one_sub_eq_zero F m hm a⁻¹ hainv_val
    have hv0 : kummerCup F m hm a v = 0 := by
      rw [kummerCup_inv_left, neg_eq_zero] at hv_inv
      exact hv_inv
    rw [huv, kummerCup_mul_right, kummerCup_inv_right, hu0, hv0, neg_zero, add_zero]

/-- **Diagonal identity `(a, a) = (a, -1)`**, deduced from `a = (-a) * (-1)` and
`kummerCup_neg_self`. -/
theorem kummerCup_self_eq_neg_one (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a : Fˣ) :
    kummerCup F m hm a a = kummerCup F m hm a (-1) := by
  have hfac : -a * -1 = a := by
    apply Units.ext
    simp
  have hmul := kummerCup_mul_right F m hm a (-a) (-1)
  rw [hfac, kummerCup_neg_self, zero_add] at hmul
  exact hmul

/-- **Skew-symmetry `(b, a) = -(a, b)` for `kummerCup`**, deduced algebraically from
`(a * b, -(a * b)) = 0` and bilinearity. -/
theorem kummerCup_swap (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCup F m hm b a = -kummerCup F m hm a b := by
  have hab0 : kummerCup F m hm (a * b) (-(a * b)) = 0 := kummerCup_neg_self F m hm (a * b)
  have h1 : kummerCup F m hm a (-(a * b)) = kummerCup F m hm a b := by
    have hneg1 : -(a * b) = -a * b := by
      apply Units.ext
      simp
    rw [hneg1, kummerCup_mul_right, kummerCup_neg_self, zero_add]
  have h2 : kummerCup F m hm b (-(a * b)) = kummerCup F m hm b a := by
    have hneg2 : -(a * b) = a * -b := by
      apply Units.ext
      simp
    rw [hneg2, kummerCup_mul_right, kummerCup_neg_self, add_zero]
  rw [kummerCup_mul_left, h1, h2, add_comm] at hab0
  exact eq_neg_iff_add_eq_zero.mpr hab0

/-- Prime-power specialization of opposite-sign vanishing: `(a, -a) = 0`. -/
theorem primePowKummerCup_neg_self (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowKummerCup F p n hp hchar a (-a) = 0 :=
  kummerCup_neg_self F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a

/-- Prime-power specialization of the diagonal identity: `(a, a) = (a, -1)`. -/
theorem primePowKummerCup_self_eq_neg_one (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowKummerCup F p n hp hchar a a = primePowKummerCup F p n hp hchar a (-1) :=
  kummerCup_self_eq_neg_one F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a

/-- Prime-power specialization of skew-symmetry: `(b, a) = -(a, b)`. -/
theorem primePowKummerCup_swap (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    primePowKummerCup F p n hp hchar b a = -primePowKummerCup F p n hp hchar a b :=
  kummerCup_swap F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F n hp hchar) a b

end Steinberg

/-! ### 4. Primitive-Root Contraction, Brauer Torsion, and Real Non-Vacuity / Sharpness -/

section PrimitiveRootContraction

/-- **Primitive-root contraction `μ_m^{⊗ 2} →+ μ_m`**: when `F` contains a primitive `m`-th root
of unity `ζ` (`[NeZero m]`), `zetaContraction ζ hζ` lifts the chosen-root Kummer coefficient
pairing `(ζ ^ i, y) ↦ i • y` (`kummerCoeffPairing (kummerCupPairing ζ hζ)`) to `MuTensorTwo F m`. -/
@[expose]
def zetaContraction {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) :
    MuTensorTwo F m →+ TauCeti.KummerCoeff F m :=
  muTensorTwoLift
    (TauCeti.ClassFieldTheory.kummerCoeffPairing
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ))

/-- On pure tensors `muTensorTwoPairing F m x y`, `zetaContraction ζ hζ` evaluates to
`kummerCoeffPairing (kummerCupPairing ζ hζ) x y`. -/
@[simp]
theorem zetaContraction_pairing {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) (x y : TauCeti.KummerCoeff F m) :
    zetaContraction ζ hζ (muTensorTwoPairing F m x y) =
      TauCeti.ClassFieldTheory.kummerCoeffPairing
        (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ) x y :=
  muTensorTwoLift_pairing _ x y

/-- **Formula for `zetaContraction` on powers of `ζ`**: if `x` is the root of unity `ζ ^ i` in
`Fˢ`, then `zetaContraction ζ hζ (x ⊗ y) = i • y`. -/
theorem zetaContraction_of_eq_pow {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) {x : TauCeti.KummerCoeff F m} {i : ℤ}
    (hx : ((x.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) =
      algebraMap F (SeparableClosure F) ζ ^ i)
    (y : TauCeti.KummerCoeff F m) :
    zetaContraction ζ hζ (muTensorTwoPairing F m x y) = i • y := by
  rw [zetaContraction_pairing]
  exact TauCeti.ClassFieldTheory.kummerCoeffPairing_kummerCupPairing_of_eq_pow ζ hζ hx y

/-- `AbsoluteGaloisGroup F`-equivariance of `zetaContraction ζ hζ`. -/
theorem zetaContraction_smul {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) (g : AbsoluteGaloisGroup F) (z : MuTensorTwo F m) :
    zetaContraction ζ hζ (g • z) = g • zetaContraction ζ hζ z :=
  muTensorTwoLift_smul _
    (TauCeti.ClassFieldTheory.kummerCoeffPairing_smul
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ)) g z

/-- Bundled `AbsoluteGaloisGroup F`-equivariant contraction
`MuTensorTwo F m →+[AbsoluteGaloisGroup F] TauCeti.KummerCoeff F m`. -/
@[expose]
def zetaContractionHom {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) :
    MuTensorTwo F m →+[AbsoluteGaloisGroup F] TauCeti.KummerCoeff F m :=
  muTensorTwoLiftEquivariant
    (TauCeti.ClassFieldTheory.kummerCoeffPairing
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ))
    (TauCeti.ClassFieldTheory.kummerCoeffPairing_smul
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ))

/-- **The primitive-root contraction is an additive isomorphism `μ_m^{⊗ 2} ≃+ μ_m`**, with
inverse `y ↦ ζ ⊗ y`. -/
@[expose]
def zetaContractionEquiv {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) :
    MuTensorTwo F m ≃+ TauCeti.KummerCoeff F m :=
  let hζs := (hζ.map_of_injective (algebraMap F (SeparableClosure F)).injective).isUnit_unit
    (NeZero.ne m)
  let e : ZMod m ≃+ TauCeti.KummerCoeff F m := hζs.zmodEquivRootsOfUnity
  let g₀ : TauCeti.KummerCoeff F m := e 1
  let invHom : TauCeti.KummerCoeff F m →+ MuTensorTwo F m := muTensorTwoPairing F m g₀
  have hg₀_pow : ((g₀.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) =
      algebraMap F (SeparableClosure F) ζ ^ (1 : ℤ) := by
    have h1 := hζs.coe_zmodEquivRootsOfUnity_apply_intCast 1
    simp only [Int.cast_one] at h1
    change (((e 1).toMul : (SeparableClosure F)ˣ) : SeparableClosure F) = _
    rw [h1, Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
  have hright : ∀ y : TauCeti.KummerCoeff F m, zetaContraction ζ hζ (invHom y) = y := by
    intro y
    change zetaContraction ζ hζ (muTensorTwoPairing F m g₀ y) = y
    rw [zetaContraction_of_eq_pow ζ hζ hg₀_pow y, one_zsmul]
  have hleft_hom : invHom.comp (zetaContraction ζ hζ) = AddMonoidHom.id (MuTensorTwo F m) := by
    apply muTensorTwoLift_unique
    intro x y
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    let i : ℕ := (e.symm x).val
    have hx : x = i • g₀ := by
      have hi : (i : ZMod m) = e.symm x := ZMod.natCast_zmod_val (e.symm x)
      have he : e (i : ZMod m) = x := by
        rw [hi, AddEquiv.apply_symm_apply]
      rw [← he, ← nsmul_one i, map_nsmul]
    rw [hx, map_nsmul, AddMonoidHom.nsmul_apply, map_nsmul, map_nsmul]
    change i • invHom (zetaContraction ζ hζ (invHom y)) = i • invHom y
    rw [hright y]
  { zetaContraction ζ hζ with
    invFun := invHom
    left_inv := fun z ↦ DFunLike.congr_fun hleft_hom z
    right_inv := hright }

/-- **Induced homomorphism on `H²`**: `H²(G_F, μ_m^{⊗ 2}) →+ H²(G_F, μ_m)` along
`zetaContractionHom ζ hζ`. -/
@[expose]
def zetaContractionH2 {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) :
    ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m) →+
      ContCohomology.H2 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  ContCohomology.explicitCoeff2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)
    (zetaContractionHom ζ hζ) continuous_of_discreteTopology

/-- **Induced additive equivalence on `H²`**: `H²(G_F, μ_m^{⊗ 2}) ≃+ H²(G_F, μ_m)` along
`zetaContractionEquiv ζ hζ`. -/
@[expose]
def zetaContractionH2Equiv {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) :
    ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m) ≃+
      ContCohomology.H2 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  ContCohomology.explicitCoeff2Equiv (AbsoluteGaloisGroup F) (MuTensorTwo F m)
    (zetaContractionEquiv ζ hζ) continuous_of_discreteTopology continuous_of_discreteTopology
    (zetaContraction_smul ζ hζ)

/-- `zetaContractionH2Equiv ζ hζ` acts on cohomology classes as `zetaContractionH2 ζ hζ`. -/
@[simp]
theorem zetaContractionH2Equiv_apply {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m)
    (w : ContCohomology.H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)) :
    zetaContractionH2Equiv ζ hζ w = zetaContractionH2 ζ hζ w :=
  ContCohomology.explicitCoeff2Equiv_apply (AbsoluteGaloisGroup F) (MuTensorTwo F m)
    (zetaContractionEquiv ζ hζ) continuous_of_discreteTopology continuous_of_discreteTopology
    (zetaContraction_smul ζ hζ) w

/-- **Compatibility of `zetaContractionH2` with `explicitCup11` along `kummerCoeffPairing`**. -/
theorem zetaContractionH2_cupClasses {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m)
    (x y : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    zetaContractionH2 ζ hζ (cupClasses F m x y) =
      ContCohomology.explicitCup11 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
        (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)
        (TauCeti.ClassFieldTheory.kummerCoeffPairing
          (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ))
        continuous_of_discreteTopology
        (TauCeti.ClassFieldTheory.kummerCoeffPairing_smul
          (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ)) x y :=
  explicitCoeff2_muTensorTwoLiftEquivariant_cupClasses
    (TauCeti.ClassFieldTheory.kummerCoeffPairing
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ))
    (TauCeti.ClassFieldTheory.kummerCoeffPairing_smul
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ)) x y

/-- **Compatibility of `cupClasses` and `zetaContractionH2` with `kummerCupPairing` on
`muNRep m F`**. -/
theorem muNRepH2Equiv_zetaContractionH2_cupClasses {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m)
    (x y : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    TauCeti.ClassFieldTheory.muNRepH2Equiv m F (zetaContractionH2 ζ hζ (cupClasses F m x y)) =
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ).cup 1 1
        (TauCeti.ClassFieldTheory.muNRepH1Equiv m F x)
        (TauCeti.ClassFieldTheory.muNRepH1Equiv m F y) := by
  rw [zetaContractionH2_cupClasses]
  exact (TauCeti.ClassFieldTheory.cup_muNRepH1Equiv
    (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ) x y).symm

/-- **Compatibility of `kummerCup` with `(kummerCupPairing ζ hζ).cup 1 1` on `kummerClass`**. -/
theorem muNRepH2Equiv_zetaContractionH2_kummerCup {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) (hm : IsUnit (m : F)) (a b : Fˣ) :
    TauCeti.ClassFieldTheory.muNRepH2Equiv m F
        (zetaContractionH2 ζ hζ (kummerCup F m hm a b)) =
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ).cup 1 1
        (TauCeti.ClassFieldTheory.kummerClass F hm a)
        (TauCeti.ClassFieldTheory.kummerClass F hm b) := by
  rw [kummerCup_def, muNRepH2Equiv_zetaContractionH2_cupClasses]
  rw [TauCeti.ClassFieldTheory.kummerClass_eq_muNRepH1Equiv_kummerMap]
  rw [TauCeti.ClassFieldTheory.kummerClass_eq_muNRepH1Equiv_kummerMap]

/-- **Compatibility of `kummerCup` with `kummerBrauerClass` in `Br F`**: contracting
`kummerCup F m hm a b` via `zetaContractionH2 ζ hζ` and mapping into the Brauer group gives
`TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a b`. -/
theorem h2MuToBr_zetaContractionH2_kummerCup {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) (hm : IsUnit (m : F)) (a b : Fˣ) :
    TauCeti.ClassFieldTheory.h2MuToBr m F
        (TauCeti.ClassFieldTheory.muNRepH2Equiv m F
          (zetaContractionH2 ζ hζ (kummerCup F m hm a b))) =
      TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a b := by
  rw [muNRepH2Equiv_zetaContractionH2_kummerCup ζ hζ hm a b]
  rw [TauCeti.ClassFieldTheory.kummerBrauerClass_def]

/-- **Vanishing equivalence between `kummerCup` and `(kummerCupPairing ζ hζ).cup 1 1`**. -/
theorem kummerCup_eq_zero_iff_cup_kummerClass_eq_zero {F : Type u} [Field F] {m : ℕ} [NeZero m]
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCup F m hm a b = 0 ↔
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ).cup 1 1
        (TauCeti.ClassFieldTheory.kummerClass F hm a)
        (TauCeti.ClassFieldTheory.kummerClass F hm b) = 0 := by
  rw [← muNRepH2Equiv_zetaContractionH2_kummerCup ζ hζ hm a b]
  rw [AddEquiv.map_eq_zero_iff]
  rw [← zetaContractionH2Equiv_apply, AddEquiv.map_eq_zero_iff]

/-- **Vanishing equivalence between `kummerCup` and `kummerBrauerClass` in `Br F`**. -/
theorem kummerCup_eq_zero_iff_kummerBrauerClass_eq_zero {F : Type u} [Field F] {m : ℕ}
    [NeZero m] (ζ : F) (hζ : IsPrimitiveRoot ζ m) (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCup F m hm a b = 0 ↔ TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a b = 0 := by
  rw [← h2MuToBr_zetaContractionH2_kummerCup ζ hζ hm a b]
  rw [map_eq_zero_iff _ (TauCeti.ClassFieldTheory.h2MuToBr_injective m F hm)]
  rw [AddEquiv.map_eq_zero_iff]
  rw [← zetaContractionH2Equiv_apply, AddEquiv.map_eq_zero_iff]

end PrimitiveRootContraction

section RealWitnessAndSharpness

/-- The ring characteristic of `ℝ` is `0 ≠ 2`. -/
theorem ringChar_real_ne_two : ringChar ℝ ≠ 2 := by
  rw [ringChar.eq_zero]
  norm_num

/-- **Exact sign criterion for the real `2`-torsion Kummer cup class (`p = 2, n = 1`)**: for
any units `a, b ∈ ℝˣ`, `primePowKummerCup ℝ 2 1 ... a b = 0` in `H²(G_ℝ, μ₂^{⊗ 2})` if and only
if `(0 : ℝ) < a` or `(0 : ℝ) < b`. -/
theorem primePowKummerCup_real_two_one_eq_zero_iff (a b : ℝˣ) :
    primePowKummerCup ℝ 2 1 Nat.prime_two ringChar_real_ne_two a b = 0 ↔
      (0 : ℝ) < (a : ℝ) ∨ (0 : ℝ) < (b : ℝ) := by
  have hζ : IsPrimitiveRoot (-1 : ℝ) 2 := IsPrimitiveRoot.neg_one_of_two_ne_zero two_ne_zero
  have hm : IsUnit ((2 : ℕ) : ℝ) :=
    isUnit_prime_pow_of_ringChar_ne ℝ 1 Nat.prime_two ringChar_real_ne_two
  change kummerCup ℝ 2 hm a b = 0 ↔ (0 : ℝ) < (a : ℝ) ∨ (0 : ℝ) < (b : ℝ)
  rw [kummerCup_eq_zero_iff_cup_kummerClass_eq_zero (-1 : ℝ) hζ hm a b]
  exact TauCeti.ClassFieldTheory.cup_kummerClass_eq_zero_iff_of_ringEquiv_real
    a b (RingEquiv.refl ℝ) hζ hm

/-- **Concrete classical non-vanishing witness (`ℝ`, `p = 2, n = 1`)**:
`δ_{ℝ, 2}(-1) ⌣ δ_{ℝ, 2}(-1) ≠ 0` in `H²(G_ℝ, μ₂^{⊗ 2})`, corresponding to Hamilton's
quaternion division algebra `ℍ` in `Br(ℝ)[2]`. -/
theorem primePowKummerCup_real_neg_one_neg_one_ne_zero :
    primePowKummerCup ℝ 2 1 Nat.prime_two ringChar_real_ne_two (-1 : ℝˣ) (-1 : ℝˣ) ≠ 0 := by
  rw [Ne, primePowKummerCup_real_two_one_eq_zero_iff]
  rw [Units.val_neg, Units.val_one]
  norm_num

/-- **`H²(G_ℝ, μ₂^{⊗ 2})` is genuinely non-trivial**, witnessed by `(-1, -1)_{ℝ, 2} ≠ 0`. -/
theorem nontrivial_H2_muTensorTwo_real_two :
    Nontrivial (ContCohomology.H2 (AbsoluteGaloisGroup ℝ) (MuTensorTwo ℝ 2)) :=
  ⟨primePowKummerCup ℝ 2 1 Nat.prime_two ringChar_real_ne_two (-1 : ℝˣ) (-1 : ℝˣ),
    0, primePowKummerCup_real_neg_one_neg_one_ne_zero⟩

/-- **Concrete positive real witness (`ℝ`, `p = 2, n = 1`)**:
`δ_{ℝ, 2}(2) ⌣ δ_{ℝ, 2}(-1) = 0` in `H²(G_ℝ, μ₂^{⊗ 2})`. -/
theorem primePowKummerCup_real_two_neg_one_eq_zero :
    primePowKummerCup ℝ 2 1 Nat.prime_two ringChar_real_ne_two
      (Units.mk0 (2 : ℝ) two_ne_zero) (-1 : ℝˣ) = 0 := by
  rw [primePowKummerCup_real_two_one_eq_zero_iff]
  left
  rw [Units.val_mk0]
  norm_num

/-- Arithmetic inequality `(-1 : ℝ) + (-1 : ℝ) ≠ 1` underlying the sharpness counterexample. -/
theorem real_neg_one_add_neg_one_ne_one : (-1 : ℝ) + (-1 : ℝ) ≠ 1 := by
  norm_num

/-- **Sharpness counterexample for Tate's Steinberg Theorem**: over `ℝ` at `p = 2, n = 1`, the
units `a = -1` and `b = -1` satisfy `(a : ℝ) + (b : ℝ) ≠ 1` and have nonzero Kummer cup product
`primePowKummerCup ℝ 2 1 ... a b ≠ 0`, proving that the additive Steinberg condition `a + b = 1`
cannot be dropped. -/
theorem exists_real_units_add_ne_one_and_primePowKummerCup_ne_zero :
    ∃ a b : ℝˣ, (a : ℝ) + (b : ℝ) ≠ 1 ∧
      primePowKummerCup ℝ 2 1 Nat.prime_two ringChar_real_ne_two a b ≠ 0 := by
  refine ⟨-1, -1, ?_, primePowKummerCup_real_neg_one_neg_one_ne_zero⟩
  rw [Units.val_neg, Units.val_one]
  exact real_neg_one_add_neg_one_ne_one

end RealWitnessAndSharpness

end PaperLib.TateGaloisSymbol.TateCupSteinberg
