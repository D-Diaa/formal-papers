/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Crystalline Period Pairs and the $D_{\mathrm{cris}} \to D_{\mathrm{dR}}$ Comparison

Under standard Lean axioms, this module develops crystalline-to-de Rham comparison formalism over
Fontaine period fields (`CrystallinePeriodPair`, `crisToDeRhamEquiv`), the Hodge filtration and
induced crystalline `FilteredPhiNModule`, and Fontaine's fundamental-exact-sequence slope bound
(`HasFontainePeriodElement`, `hodgeEndpoint_eq_newtonEndpoint_and_isWeaklyAdmissible_of_rankOne`).

## Main declarations

* `PaperLib.PadicHodge.CrystallinePeriodPair`, `PaperLib.PadicHodge.crisToDeRhamEquiv`,
  `PaperLib.PadicHodge.crystallineFilteredPhiModule`,
  `PaperLib.PadicHodge.isCrystalline_crystallineFilteredPhiModule`.
* `PaperLib.PadicHodge.HasFontainePeriodElement`,
  `PaperLib.PadicHodge.hodgeJump_le_newtonSlope_of_hasFontainePeriodElement`,
  `PaperLib.PadicHodge.hodgeEndpoint_eq_newtonEndpoint_and_isWeaklyAdmissible_of_rankOne`.

## References

* J.-M. Fontaine, *Sur certains types de représentations $p$-adiques du groupe de Galois d'un
  corps local*, Ann. of Math. (2) 115 (1982), 529–577.
* J.-M. Fontaine, *Représentations $p$-adiques semi-stables*, Astérisque 223 (1994), 113–184.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped TensorProduct
open _root_.PadicHodge

namespace PaperLib

namespace PadicHodge

/-! ### 1. Crystalline & de Rham Period Setup and $D_{\mathrm{cris}} \to D_{\mathrm{dR}}$ -/

section CrystallinePeriodSetup

/-- A **crystalline-to-de Rham period pair** over $(F, G)$ with $G$-equivariant Frobenius,
embedding $B_{\mathrm{cris}} \to_F B_{\mathrm{dR}}$, and filtration on $B_{\mathrm{dR}}$. -/
@[ext]
structure CrystallinePeriodPair (F G Bcris BdR : Type*)
    [Field F] [Group G] [Field Bcris] [Field BdR] [Algebra F Bcris] [Algebra F BdR]
    [MulSemiringAction G Bcris] [MulSemiringAction G BdR]
    [SMulCommClass G F Bcris] [SMulCommClass G F BdR] where
  /-- Frobenius automorphism $\varphi \colon B_{\mathrm{cris}} \simeq+* B_{\mathrm{cris}}$. -/
  frob : Bcris ≃+* Bcris
  /-- Frobenius fixes $F$ pointwise inside $B_{\mathrm{cris}}$. -/
  frob_algebraMap : ∀ a : F, frob (algebraMap F Bcris a) = algebraMap F Bcris a
  /-- Frobenius commutes with the $G$-action on $B_{\mathrm{cris}}$. -/
  frob_comm_smul : ∀ (g : G) (b : Bcris), frob (g • b) = g • frob b
  /-- The $F$-algebra embedding $\iota \colon B_{\mathrm{cris}} \to_F B_{\mathrm{dR}}$. -/
  embed : Bcris →ₐ[F] BdR
  /-- $G$-equivariance of $\iota$. -/
  embed_smul : ∀ (g : G) (b : Bcris), embed (g • b) = g • embed b
  /-- Decreasing $F$-filtration $\mathrm{Fil}^\bullet B_{\mathrm{dR}}$. -/
  fil : ℤ → Submodule F BdR
  /-- Exhaustiveness, separatedness, and antitonicity of `fil`. -/
  fil_exhaustiveSeparatedDecreasing : Submodule.IsExhaustiveSeparatedDecreasing fil
  /-- $G$-stability of each filtration step $\mathrm{Fil}^i B_{\mathrm{dR}}$. -/
  fil_smul : ∀ (g : G) (i : ℤ) (x : BdR), x ∈ fil i → g • x ∈ fil i
  /-- Multiplication by $K = B_{\mathrm{dR}}^G$ preserves $\mathrm{Fil}^i B_{\mathrm{dR}}$. -/
  fil_mul_periodFixed : ∀ (i : ℤ) (k : periodFixedField G F BdR) (x : BdR),
    x ∈ fil i → (k : BdR) * x ∈ fil i

namespace CrystallinePeriodPair

variable {F G Bcris BdR : Type*} [Field F] [Group G] [Field Bcris] [Field BdR]
  [Algebra F Bcris] [Algebra F BdR] [MulSemiringAction G Bcris] [MulSemiringAction G BdR]
  [SMulCommClass G F Bcris] [SMulCommClass G F BdR] (P : CrystallinePeriodPair F G Bcris BdR)

/-- `P.embed` is injective. -/
theorem embed_injective : Function.Injective P.embed := RingHom.injective P.embed.toRingHom

/-- `P.frob` is $F$-linear on $B_{\mathrm{cris}}$. -/
theorem frob_smul (a : F) (b : Bcris) : P.frob (a • b) = a • P.frob b := by
  rw [Algebra.smul_def, map_mul, P.frob_algebraMap, ← Algebra.smul_def]

/-- `P.frob` as an $F$-linear equivalence $B_{\mathrm{cris}} \simeq_F B_{\mathrm{cris}}$. -/
def frobFLinearEquiv : Bcris ≃ₗ[F] Bcris :=
  ⟨⟨P.frob.toAddHom, P.frob_smul⟩, P.frob.symm, P.frob.left_inv, P.frob.right_inv⟩

@[simp, grind =] theorem frobFLinearEquiv_apply (b : Bcris) :
    P.frobFLinearEquiv b = P.frob b := by rfl

@[simp, grind =] theorem frobFLinearEquiv_symm_apply (b : Bcris) :
    P.frobFLinearEquiv.symm b = P.frob.symm b := by rfl

/-- The induced Frobenius ring automorphism on $K_0 = B_{\mathrm{cris}}^G$. -/
def fixedFieldFrobenius : periodFixedField G F Bcris ≃+* periodFixedField G F Bcris where
  toFun k := ⟨P.frob k.1, fun g ↦ by rw [← P.frob_comm_smul, k.2 g]⟩
  invFun k := ⟨P.frob.symm k.1, fun g ↦ P.frob.injective <| by
    rw [P.frob_comm_smul, P.frob.apply_symm_apply, k.2 g]⟩
  left_inv k := Subtype.ext (P.frob.symm_apply_apply k.1)
  right_inv k := Subtype.ext (P.frob.apply_symm_apply k.1)
  map_mul' _ _ := Subtype.ext (P.frob.map_mul _ _)
  map_add' _ _ := Subtype.ext (P.frob.map_add _ _)

@[simp, grind =] theorem coe_fixedFieldFrobenius_apply (k : periodFixedField G F Bcris) :
    (P.fixedFieldFrobenius k : Bcris) = P.frob (k : Bcris) := by rfl

@[simp, grind =] theorem coe_fixedFieldFrobenius_symm_apply (k : periodFixedField G F Bcris) :
    (P.fixedFieldFrobenius.symm k : Bcris) = P.frob.symm (k : Bcris) := by rfl

@[simp] theorem fixedFieldFrobenius_algebraMap (a : F) :
    P.fixedFieldFrobenius (algebraMap F (periodFixedField G F Bcris) a) =
      algebraMap F (periodFixedField G F Bcris) a := Subtype.ext (P.frob_algebraMap a)

/-- Canonical $F$-algebra embedding $K_0 = B_{\mathrm{cris}}^G \to_F K = B_{\mathrm{dR}}^G$. -/
def fixedFieldEmbed : periodFixedField G F Bcris →ₐ[F] periodFixedField G F BdR where
  toFun k := ⟨P.embed k.1, fun g ↦ by rw [← P.embed_smul, k.2 g]⟩
  map_one' := Subtype.ext P.embed.map_one; map_mul' x y := Subtype.ext (P.embed.map_mul x.1 y.1)
  map_zero' := Subtype.ext P.embed.map_zero; map_add' x y := Subtype.ext (P.embed.map_add x.1 y.1)
  commutes' a := Subtype.ext (P.embed.commutes a)

@[simp, grind =] theorem coe_fixedFieldEmbed_apply (k : periodFixedField G F Bcris) :
    (P.fixedFieldEmbed k : BdR) = P.embed (k : Bcris) := by rfl

/-- `P.fixedFieldEmbed` is injective. -/
theorem fixedFieldEmbed_injective : Function.Injective P.fixedFieldEmbed :=
  RingHom.injective P.fixedFieldEmbed.toRingHom

/-- The induced $K_0$-algebra structure on $K = B_{\mathrm{dR}}^G$ via `P.fixedFieldEmbed`. -/
@[expose, instance_reducible]
def fixedFieldAlgebra : Algebra (periodFixedField G F Bcris) (periodFixedField G F BdR) :=
  P.fixedFieldEmbed.toRingHom.toAlgebra

/-- Unfolded definition of `CrystallinePeriodPair.fixedFieldAlgebra`. -/
theorem fixedFieldAlgebra_def :
    P.fixedFieldAlgebra = P.fixedFieldEmbed.toRingHom.toAlgebra := by rfl

/-- Evaluation of `algebraMap` for `CrystallinePeriodPair.fixedFieldAlgebra`. -/
theorem algebraMap_fixedFieldAlgebra_apply (k : periodFixedField G F Bcris) :
    @algebraMap (periodFixedField G F Bcris) (periodFixedField G F BdR) _ _
      P.fixedFieldAlgebra k = P.fixedFieldEmbed k := by rfl

/-- Induced $K_0$-module structure on $D_{\mathrm{dR}}(\rho)$ along `P.fixedFieldEmbed`. -/
@[expose, instance_reducible]
noncomputable def fixedFieldDieudonneModule {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) : Module (periodFixedField G F Bcris) (fontaineDieudonne BdR ρ) :=
  Module.compHom (fontaineDieudonne BdR ρ) P.fixedFieldEmbed.toRingHom

/-- Scalar multiplication action for `CrystallinePeriodPair.fixedFieldDieudonneModule`. -/
theorem fixedFieldDieudonneModule_smul {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (k : periodFixedField G F Bcris) (d : fontaineDieudonne BdR ρ) :
    let _ := P.fixedFieldDieudonneModule ρ; k • d = P.fixedFieldEmbed k • d := by rfl

end CrystallinePeriodPair

end CrystallinePeriodSetup

section CrystallineFrobeniusAndComparison

variable {F G Bcris BdR : Type*} [Field F] [Group G] [Field Bcris] [Field BdR]
  [Algebra F Bcris] [Algebra F BdR] [MulSemiringAction G Bcris] [MulSemiringAction G BdR]
  [SMulCommClass G F Bcris] [SMulCommClass G F BdR]

/-- Frobenius $\varphi \otimes \mathrm{id}_V$ on $B_{\mathrm{cris}} \otimes_F V$. -/
noncomputable def fontaineFrobeniusOnTensor (P : CrystallinePeriodPair F G Bcris BdR)
    (V : Type*) [AddCommGroup V] [Module F V] :
    (Bcris ⊗[F] V) ≃ₛₗ[P.frob.toRingHom] (Bcris ⊗[F] V) :=
  let e := TensorProduct.congr P.frobFLinearEquiv (LinearEquiv.refl F V)
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := fun b z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        change e ((b * c) ⊗ₜ[F] v) = P.frob b • e (c ⊗ₜ[F] v)
        simp [e, TensorProduct.congr_tmul, map_mul, TensorProduct.smul_tmul']
      | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

@[simp, grind =] theorem fontaineFrobeniusOnTensor_tmul (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] (b : Bcris) (v : V) :
    fontaineFrobeniusOnTensor P V (b ⊗ₜ[F] v) = P.frob b ⊗ₜ[F] v := by rfl

@[simp, grind =] theorem fontaineFrobeniusOnTensor_symm_tmul
    (P : CrystallinePeriodPair F G Bcris BdR) {V : Type*} [AddCommGroup V] [Module F V]
    (b : Bcris) (v : V) :
    (fontaineFrobeniusOnTensor P V).symm (b ⊗ₜ[F] v) = P.frob.symm b ⊗ₜ[F] v := by rfl

/-- The canonical $F$-linear embedding $\iota \otimes \mathrm{id}_V$. -/
noncomputable def fontaineTensorEmbed (P : CrystallinePeriodPair F G Bcris BdR)
    (V : Type*) [AddCommGroup V] [Module F V] : (Bcris ⊗[F] V) →ₗ[F] (BdR ⊗[F] V) :=
  TensorProduct.map P.embed.toLinearMap LinearMap.id

/-- Unfolded definition of `fontaineTensorEmbed`. -/
theorem fontaineTensorEmbed_def (P : CrystallinePeriodPair F G Bcris BdR)
    (V : Type*) [AddCommGroup V] [Module F V] :
    fontaineTensorEmbed P V = TensorProduct.map P.embed.toLinearMap LinearMap.id := by rfl

@[simp, grind =] theorem fontaineTensorEmbed_tmul (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] (b : Bcris) (v : V) :
    fontaineTensorEmbed P V (b ⊗ₜ[F] v) = P.embed b ⊗ₜ[F] v := by rfl

/-- `fontaineTensorEmbed P V` is injective over $F$. -/
theorem injective_fontaineTensorEmbed (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] : Function.Injective (fontaineTensorEmbed P V) := by
  obtain ⟨r, hr⟩ := P.embed.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr P.embed_injective)
  exact Function.LeftInverse.injective (LinearMap.congr_fun
    (by rw [fontaineTensorEmbed_def, ← TensorProduct.map_comp, hr, LinearMap.comp_id,
      TensorProduct.map_id] :
      TensorProduct.map r (LinearMap.id : V →ₗ[F] V) ∘ₗ fontaineTensorEmbed P V = LinearMap.id))

section WithV

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- `fontaineFrobeniusOnTensor` commutes with `periodDiagLin`. -/
theorem periodDiagLin_fontaineFrobeniusOnTensor (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (g : G) (z : Bcris ⊗[F] V) :
    periodDiagLin Bcris ρ g (fontaineFrobeniusOnTensor P V z) =
      fontaineFrobeniusOnTensor P V (periodDiagLin Bcris ρ g z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rw [fontaineFrobeniusOnTensor_tmul, periodDiagLin_tmul, periodDiagLin_tmul,
      fontaineFrobeniusOnTensor_tmul, P.frob_comm_smul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- `fontaineFrobeniusOnTensor` preserves $D_{\mathrm{cris}}(\rho)$. -/
theorem fontaineFrobeniusOnTensor_mem_fontaineDieudonne (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) {z : Bcris ⊗[F] V} (hz : z ∈ fontaineDieudonne Bcris ρ) :
    fontaineFrobeniusOnTensor P V z ∈ fontaineDieudonne Bcris ρ :=
  (mem_fontaineDieudonne_iff _).mpr fun g ↦ by
    rw [periodDiagLin_fontaineFrobeniusOnTensor, (mem_fontaineDieudonne_iff _).mp hz g]

/-- `(fontaineFrobeniusOnTensor P V).symm` preserves $D_{\mathrm{cris}}(\rho)$. -/
theorem fontaineFrobeniusOnTensor_symm_mem_fontaineDieudonne
    (P : CrystallinePeriodPair F G Bcris BdR) (ρ : Representation F G V)
    {z : Bcris ⊗[F] V} (hz : z ∈ fontaineDieudonne Bcris ρ) :
    (fontaineFrobeniusOnTensor P V).symm z ∈ fontaineDieudonne Bcris ρ :=
  (mem_fontaineDieudonne_iff _).mpr fun g ↦ (fontaineFrobeniusOnTensor P V).injective <| by
    rw [← periodDiagLin_fontaineFrobeniusOnTensor, LinearEquiv.apply_symm_apply,
      (mem_fontaineDieudonne_iff _).mp hz g]

/-- The induced $\sigma$-semilinear Frobenius automorphism on $D_{\mathrm{cris}}(\rho)$. -/
noncomputable def fontaineFrobenius (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) :
    fontaineDieudonne Bcris ρ ≃ₛₗ[P.fixedFieldFrobenius.toRingHom] fontaineDieudonne Bcris ρ where
  toFun d := ⟨_, fontaineFrobeniusOnTensor_mem_fontaineDieudonne P ρ d.2⟩
  invFun d := ⟨_, fontaineFrobeniusOnTensor_symm_mem_fontaineDieudonne P ρ d.2⟩
  left_inv d := Subtype.ext ((fontaineFrobeniusOnTensor P V).left_inv d.1)
  right_inv d := Subtype.ext ((fontaineFrobeniusOnTensor P V).right_inv d.1)
  map_add' x y := Subtype.ext ((fontaineFrobeniusOnTensor P V).map_add x.1 y.1)
  map_smul' k d := Subtype.ext ((fontaineFrobeniusOnTensor P V).map_smulₛₗ k.1 d.1)

@[simp, grind =] theorem coe_fontaineFrobenius_apply (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (d : fontaineDieudonne Bcris ρ) :
    (fontaineFrobenius P ρ d : Bcris ⊗[F] V) = fontaineFrobeniusOnTensor P V d.1 := by rfl

@[simp, grind =] theorem coe_fontaineFrobenius_symm_apply
    (P : CrystallinePeriodPair F G Bcris BdR) (ρ : Representation F G V)
    (d : fontaineDieudonne Bcris ρ) : ((fontaineFrobenius P ρ).symm d : Bcris ⊗[F] V) =
      (fontaineFrobeniusOnTensor P V).symm d.1 := by rfl

/-- `fontaineTensorEmbed P V` commutes with `periodDiagLin`. -/
theorem periodDiagLin_fontaineTensorEmbed (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (g : G) (z : Bcris ⊗[F] V) :
    periodDiagLin BdR ρ g (fontaineTensorEmbed P V z) =
      fontaineTensorEmbed P V (periodDiagLin Bcris ρ g z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [P.embed_smul] | add _ _ hx hy => simp only [map_add, hx, hy]

/-- `fontaineTensorEmbed P V` maps $D_{\mathrm{cris}}(\rho)$ into $D_{\mathrm{dR}}(\rho)$. -/
theorem fontaineTensorEmbed_mem_fontaineDieudonne (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) {z : Bcris ⊗[F] V} (hz : z ∈ fontaineDieudonne Bcris ρ) :
    fontaineTensorEmbed P V z ∈ fontaineDieudonne BdR ρ :=
  (mem_fontaineDieudonne_iff _).mpr fun g ↦ by
    rw [periodDiagLin_fontaineTensorEmbed, (mem_fontaineDieudonne_iff _).mp hz g]

/-- Canonical $K_0$-linear injection $D_{\mathrm{cris}}(\rho) \to_{K_0} D_{\mathrm{dR}}(\rho)$. -/
noncomputable def fontaineDieudonneMap (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) : let _ := P.fixedFieldDieudonneModule ρ
    fontaineDieudonne Bcris ρ →ₗ[periodFixedField G F Bcris] fontaineDieudonne BdR ρ :=
  let _ := P.fixedFieldDieudonneModule ρ
  { toFun d := ⟨_, fontaineTensorEmbed_mem_fontaineDieudonne P ρ d.2⟩
    map_add' x y := Subtype.ext (map_add (fontaineTensorEmbed P V) x.1 y.1)
    map_smul' k d := Subtype.ext <| by
      change fontaineTensorEmbed P V ((k : Bcris) • d.1) =
        (P.fixedFieldEmbed k : BdR) • fontaineTensorEmbed P V d.1
      induction d.1 using TensorProduct.inductionOn with
      | tmul b v => change fontaineTensorEmbed P V (((k : Bcris) * b) ⊗ₜ[F] v) =
          (P.embed k.1) • (P.embed b ⊗ₜ[F] v); simp [map_mul, TensorProduct.smul_tmul']
      | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

@[simp, grind =] theorem coe_fontaineDieudonneMap_apply (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (d : fontaineDieudonne Bcris ρ) :
    (fontaineDieudonneMap P ρ d : BdR ⊗[F] V) = fontaineTensorEmbed P V d.1 := by rfl

/-- `fontaineDieudonneMap P ρ` is injective. -/
theorem injective_fontaineDieudonneMap (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) : Function.Injective (fontaineDieudonneMap P ρ) := fun _ _ hxy ↦
  Subtype.ext (injective_fontaineTensorEmbed P (congrArg Subtype.val hxy))

/-- $K$-linear map $K \otimes_{K_0} D_{\mathrm{cris}}(\rho) \to_K D_{\mathrm{dR}}(\rho)$. -/
@[expose] noncomputable def crisToDeRhamMap (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) : let _ := P.fixedFieldAlgebra
    periodFixedField G F BdR ⊗[periodFixedField G F Bcris] fontaineDieudonne Bcris ρ →ₗ[
      periodFixedField G F BdR] fontaineDieudonne BdR ρ :=
  let _ := P.fixedFieldAlgebra; let _ := P.fixedFieldDieudonneModule ρ
  have _ : IsScalarTower (periodFixedField G F Bcris) (periodFixedField G F BdR)
      (fontaineDieudonne BdR ρ) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun k ↦
      { toFun := fun d ↦ k • fontaineDieudonneMap P ρ d
        map_add' := fun _ _ ↦ by rw [map_add, smul_add]
        map_smul' := fun c d ↦ by
          rw [LinearMap.map_smul]
          change k • (P.fixedFieldEmbed c • fontaineDieudonneMap P ρ d) =
            P.fixedFieldEmbed c • (k • fontaineDieudonneMap P ρ d)
          rw [smul_smul, mul_comm, ← smul_smul] }
      map_add' := fun k₁ k₂ ↦ LinearMap.ext fun _ ↦ add_smul k₁ k₂ _
      map_smul' := fun k₁ k₂ ↦ LinearMap.ext fun _ ↦ mul_smul k₁ k₂ _ }

/-- Pure-tensor evaluation of `crisToDeRhamMap`. -/
theorem crisToDeRhamMap_tmul (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (k : periodFixedField G F BdR)
    (d : fontaineDieudonne Bcris ρ) : let _ := P.fixedFieldAlgebra
    crisToDeRhamMap P ρ (k ⊗ₜ[periodFixedField G F Bcris] d) =
      k • fontaineDieudonneMap P ρ d := by
  let _ := P.fixedFieldAlgebra; let _ := P.fixedFieldDieudonneModule ρ
  have _ : IsScalarTower (periodFixedField G F Bcris) (periodFixedField G F BdR)
      (fontaineDieudonne BdR ρ) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  dsimp only [crisToDeRhamMap]; rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl

private lemma injective_baseChange_field {K L M N : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : M →ₗ[K] N} (hf : Function.Injective f) : Function.Injective (f.baseChange L) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Function.LeftInverse.injective (LinearMap.congr_fun
    (by rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id] :
      r.baseChange L ∘ₗ f.baseChange L = LinearMap.id))

private lemma baseChange_equivFun_symm_single {K R M ι : Type*} [Field K] [Field R] [Algebra K R]
    [AddCommGroup M] [Module K M] [Finite ι] [DecidableEq ι] (b : Module.Basis ι K M) (i : ι) :
    (b.baseChange R).equivFun.symm (Pi.single i (1 : R)) = (1 : R) ⊗ₜ[K] b i := by
  let _ := Fintype.ofFinite ι; exact (b.baseChange R).equivFun.injective <| by
    rw [LinearEquiv.apply_symm_apply]; ext j; by_cases hij : i = j
    · subst hij; simp [Module.Basis.baseChange_repr_tmul]
    · simp [Module.Basis.baseChange_repr_tmul, Finsupp.single_eq_of_ne (Ne.symm hij), hij]

private lemma sum_baseChange_equivFun_tmul {K R M ι : Type*} [Field K] [Field R] [Algebra K R]
    [AddCommGroup M] [Module K M] [Fintype ι] (b : Module.Basis ι K M) (z : R ⊗[K] M) :
    z = ∑ i : ι, ((b.baseChange R).equivFun z i) ⊗ₜ[K] b i := by
  conv_lhs => rw [((b.baseChange R).sum_repr z).symm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Module.Basis.baseChange_apply, TensorProduct.smul_tmul']

/-- Injectivity of $K \otimes_{K_0} D_{\mathrm{cris}}(\rho) \to_K D_{\mathrm{dR}}(\rho)$. -/
theorem injective_crisToDeRhamMap [FiniteDimensional F V]
    (P : CrystallinePeriodPair F G Bcris BdR) (ρ : Representation F G V) :
    Function.Injective (crisToDeRhamMap P ρ) := by
  classical
  have _ := finiteDimensional_fontaineDieudonne Bcris ρ
  let _ := P.fixedFieldAlgebra; let _ : Algebra Bcris BdR := P.embed.toRingHom.toAlgebra
  have _ : IsScalarTower F Bcris BdR :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (P.embed.commutes a).symm
  let K₀ := periodFixedField G F Bcris; let K := periodFixedField G F BdR
  let bD := Module.finBasis K₀ (fontaineDieudonne Bcris ρ)
  let bB := bD.baseChange Bcris; let n := Module.finrank K₀ (fontaineDieudonne Bcris ρ)
  let f := (fontaineComparisonMap Bcris ρ).comp bB.equivFun.symm.toLinearMap
  let cancelE := TensorProduct.AlgebraTensorModule.cancelBaseChange F Bcris BdR BdR V
  let ePi := ((Pi.basisFun Bcris (Fin n)).baseChange BdR).equivFun
  let g := cancelE.toLinearMap.comp ((f.baseChange BdR).comp ePi.symm.toLinearMap)
  have hg_inj : Function.Injective g := cancelE.injective.comp
    ((injective_baseChange_field (f := f) ((injective_fontaineComparisonMap Bcris ρ).comp
      bB.equivFun.symm.injective)).comp ePi.symm.injective)
  have hg_single : ∀ i : Fin n,
      g (Pi.single i (1 : BdR)) = (fontaineDieudonneMap P ρ (bD i) : BdR ⊗[F] V) := fun i ↦ by
    have hfb : f (Pi.single i (1 : Bcris)) = (bD i : Bcris ⊗[F] V) := by
      change fontaineComparisonMap Bcris ρ (bB.equivFun.symm (Pi.single i 1)) = _
      rw [baseChange_equivFun_symm_single bD i, fontaineComparisonMap_tmul, one_smul]
    have hcancel : cancelE ((1 : BdR) ⊗ₜ[Bcris] (bD i : Bcris ⊗[F] V)) =
        fontaineTensorEmbed P V (bD i : Bcris ⊗[F] V) := by
      induction (bD i : Bcris ⊗[F] V) using TensorProduct.inductionOn with
      | tmul b v =>
        change cancelE ((1 : BdR) ⊗ₜ[Bcris] (b ⊗ₜ[F] v)) = P.embed b ⊗ₜ[F] v
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
        rfl
      | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
    change cancelE (f.baseChange BdR (ePi.symm (Pi.single i 1))) = _
    rw [baseChange_equivFun_symm_single (Pi.basisFun Bcris (Fin n)) i,
      LinearMap.baseChange_tmul, Pi.basisFun_apply, hfb, hcancel]; rfl
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu
  rw [Submodule.mem_bot, LinearMap.mem_ker] at *; let c := (bD.baseChange K).equivFun u
  have hu_exp : u = ∑ i : Fin n, c i ⊗ₜ[K₀] bD i := sum_baseChange_equivFun_tmul bD u
  have hc0 : (fun i : Fin n ↦ (c i : BdR)) = 0 := hg_inj <| by
    rw [map_zero, show (fun i : Fin n ↦ (c i : BdR)) = ∑ i : Fin n, (c i : BdR) • Pi.single i 1
      by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp_rw [map_smul, hg_single]; have h1 := congrArg (fontaineDieudonne BdR ρ).subtype hu
    rw [hu_exp, map_sum, map_zero, map_sum] at h1
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [crisToDeRhamMap_tmul]; rfl).trans h1
  rw [hu_exp]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [show c i = 0 from Subtype.ext (congrFun hc0 i), TensorProduct.zero_tmul]

/-- Every $B_{\mathrm{cris}}$-admissible representation is $B_{\mathrm{dR}}$-admissible. -/
theorem isPeriodAdmissible_deRham_of_isPeriodAdmissible (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (hAdm : IsPeriodAdmissible Bcris ρ) : IsPeriodAdmissible BdR ρ :=
  IsPeriodAdmissible.of_tower P.embed P.embed_smul hAdm

/-- **Crystalline-to-de Rham Comparison Isomorphism**: for finite-dim
$B_{\mathrm{cris}}$-admissible $V$, $V$ is $B_{\mathrm{dR}}$-admissible and
`crisToDeRhamMap P ρ` is bijective. -/
theorem bijective_crisToDeRhamMap_of_isPeriodAdmissible [FiniteDimensional F V]
    (P : CrystallinePeriodPair F G Bcris BdR) (ρ : Representation F G V)
    (hAdm : IsPeriodAdmissible Bcris ρ) :
    IsPeriodAdmissible BdR ρ ∧ Function.Bijective (crisToDeRhamMap P ρ) := by
  let _ := P.fixedFieldAlgebra; have _ := finiteDimensional_fontaineDieudonne Bcris ρ
  have _ := finiteDimensional_fontaineDieudonne BdR ρ
  have hDR := isPeriodAdmissible_deRham_of_isPeriodAdmissible P ρ hAdm
  let bK := (Module.finBasis (periodFixedField G F Bcris)
    (fontaineDieudonne Bcris ρ)).baseChange (periodFixedField G F BdR)
  have _ := Module.Finite.of_basis bK
  have hinj := injective_crisToDeRhamMap P ρ; refine ⟨hDR, hinj, ?_⟩
  rw [← LinearMap.range_eq_top]; exact Submodule.eq_top_of_finrank_eq (by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_eq_card_basis bK, Fintype.card_fin,
      hAdm.2, hDR.2])

/-- Comparison equiv $K \otimes_{K_0} D_{\mathrm{cris}}(\rho) \simeq_K D_{\mathrm{dR}}(\rho)$. -/
@[expose] noncomputable def crisToDeRhamEquiv [FiniteDimensional F V]
    (P : CrystallinePeriodPair F G Bcris BdR) (ρ : Representation F G V)
    (hAdm : IsPeriodAdmissible Bcris ρ) : let _ := P.fixedFieldAlgebra
    (periodFixedField G F BdR ⊗[periodFixedField G F Bcris] fontaineDieudonne Bcris ρ) ≃ₗ[
      periodFixedField G F BdR] fontaineDieudonne BdR ρ := let _ := P.fixedFieldAlgebra
  LinearEquiv.ofBijective (crisToDeRhamMap P ρ)
    (bijective_crisToDeRhamMap_of_isPeriodAdmissible P ρ hAdm).2

/-- Coercion of `crisToDeRhamEquiv` to `crisToDeRhamMap`. -/
theorem coe_crisToDeRhamEquiv [FiniteDimensional F V] (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (hAdm : IsPeriodAdmissible Bcris ρ) : let _ := P.fixedFieldAlgebra
    (crisToDeRhamEquiv P ρ hAdm : _ → _) = crisToDeRhamMap P ρ := by rfl

/-- Pure-tensor evaluation of `crisToDeRhamEquiv`. -/
theorem crisToDeRhamEquiv_tmul [FiniteDimensional F V] (P : CrystallinePeriodPair F G Bcris BdR)
    (ρ : Representation F G V) (hAdm : IsPeriodAdmissible Bcris ρ) (k : periodFixedField G F BdR)
    (d : fontaineDieudonne Bcris ρ) : let _ := P.fixedFieldAlgebra
    crisToDeRhamEquiv P ρ hAdm (k ⊗ₜ[periodFixedField G F Bcris] d) =
      k • fontaineDieudonneMap P ρ d := by
  dsimp only [crisToDeRhamEquiv]; exact crisToDeRhamMap_tmul P ρ k d

end WithV

end CrystallineFrobeniusAndComparison

/-! ### 2. Hodge Filtration on $D_{\mathrm{dR}}(\rho)$ and Crystalline `FilteredPhiNModule` -/

section DeRhamFiltrationAndCrystallineModule

variable {F G Bcris BdR : Type*} [Field F] [Group G] [Field Bcris] [Field BdR]
  [Algebra F Bcris] [Algebra F BdR] [MulSemiringAction G Bcris] [MulSemiringAction G BdR]
  [SMulCommClass G F Bcris] [SMulCommClass G F BdR]

/-- The image of $\mathrm{Fil}^i B_{\mathrm{dR}} \otimes_F V$ in $B_{\mathrm{dR}} \otimes_F V$. -/
noncomputable def deRhamTensorFiltration (P : CrystallinePeriodPair F G Bcris BdR)
    (V : Type*) [AddCommGroup V] [Module F V] (i : ℤ) :
    Submodule (periodFixedField G F BdR) (BdR ⊗[F] V) where
  carrier := (LinearMap.range ((P.fil i).subtype.rTensor V) : Set (BdR ⊗[F] V))
  zero_mem' := zero_mem _; add_mem' := add_mem
  smul_mem' k z hz := by
    change k • z ∈ LinearMap.range ((P.fil i).subtype.rTensor V); rcases hz with ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul b v =>
      refine ⟨⟨(k : BdR) * b.1, P.fil_mul_periodFixed i k b.1 b.2⟩ ⊗ₜ[F] v, ?_⟩
      change ((k : BdR) * b.1) ⊗ₜ[F] v = (k : BdR) • (b.1 ⊗ₜ[F] v)
      rw [TensorProduct.smul_tmul', smul_eq_mul]
    | add _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy

/-- Unfolded definition of `deRhamTensorFiltration`. -/
theorem deRhamTensorFiltration_def (P : CrystallinePeriodPair F G Bcris BdR)
    (V : Type*) [AddCommGroup V] [Module F V] (i : ℤ) :
    (deRhamTensorFiltration P V i : Set (BdR ⊗[F] V)) =
      (LinearMap.range ((P.fil i).subtype.rTensor V) : Set (BdR ⊗[F] V)) := by rfl

@[simp, grind =] theorem mem_deRhamTensorFiltration_iff (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] {i : ℤ} {z : BdR ⊗[F] V} :
    z ∈ deRhamTensorFiltration P V i ↔ z ∈ LinearMap.range ((P.fil i).subtype.rTensor V) := by rfl

/-- Coordinate characterization of `deRhamTensorFiltration` in any finite $F$-basis of $V$. -/
theorem mem_deRhamTensorFiltration_iff_basis (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] {ι : Type*} [Finite ι]
    (b : Module.Basis ι F V) {i : ℤ} {z : BdR ⊗[F] V} :
    z ∈ deRhamTensorFiltration P V i ↔ ∀ j : ι, (b.baseChange BdR).equivFun z j ∈ P.fil i := by
  classical
  let _ := Fintype.ofFinite ι; constructor
  · rintro ⟨w, rfl⟩ j; induction w using TensorProduct.inductionOn with
    | tmul x v =>
      change (b.baseChange BdR).equivFun (x.1 ⊗ₜ[F] v) j ∈ P.fil i
      rw [show (b.baseChange BdR).equivFun (x.1 ⊗ₜ[F] v) j = b.repr v j • x.1 by
        simp [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_comm]]
      exact (P.fil i).smul_mem _ x.2
    | add _ _ hx hy => rw [map_add, map_add, Pi.add_apply]; exact add_mem hx hy
  · intro hcoord; rw [sum_baseChange_equivFun_tmul b z]
    exact Submodule.sum_mem _ fun j _ ↦ ⟨⟨(b.baseChange BdR).equivFun z j, hcoord j⟩ ⊗ₜ b j, rfl⟩

/-- `deRhamTensorFiltration P V` is exhaustive, separated, and decreasing for finite-dim $V$. -/
theorem isExhaustiveSeparatedDecreasing_deRhamTensorFiltration
    (P : CrystallinePeriodPair F G Bcris BdR) (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : Submodule.IsExhaustiveSeparatedDecreasing
      (deRhamTensorFiltration P V) := by
  let b := Module.finBasis F V
  refine ⟨fun _ _ hij _ hz ↦ (mem_deRhamTensorFiltration_iff_basis P b).mpr fun s ↦
      P.fil_exhaustiveSeparatedDecreasing.antitone hij
        ((mem_deRhamTensorFiltration_iff_basis P b).mp hz s),
    eq_top_iff.mpr fun z _ ↦ ?_, eq_bot_iff.mpr fun z hz ↦ ?_⟩
  · have hmem : ∀ s, ∃ i : ℤ, (b.baseChange BdR).equivFun z s ∈ P.fil i := fun _ ↦
      (Submodule.mem_iSup_of_directed P.fil fun i j ↦ ⟨min i j,
        P.fil_exhaustiveSeparatedDecreasing.antitone (min_le_left i j),
        P.fil_exhaustiveSeparatedDecreasing.antitone (min_le_right i j)⟩).mp
        (by rw [P.fil_exhaustiveSeparatedDecreasing.iSup_eq_top]; trivial)
    choose idx hidx using hmem; rcases Nat.eq_zero_or_pos (Module.finrank F V) with h0 | hpos
    · exact Submodule.mem_iSup_of_mem 0 <|
        (mem_deRhamTensorFiltration_iff_basis P b).mpr fun s ↦ Fin.elim0 (h0 ▸ s)
    · exact Submodule.mem_iSup_of_mem (Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ idx) <|
        (mem_deRhamTensorFiltration_iff_basis P b).mpr fun s ↦
          P.fil_exhaustiveSeparatedDecreasing.antitone
            (Finset.inf'_le idx (Finset.mem_univ s)) (hidx s)
  · rw [Submodule.mem_bot]; apply (b.baseChange BdR).equivFun.injective; rw [map_zero]; ext s
    have hsep : (b.baseChange BdR).equivFun z s ∈ ⨅ i : ℤ, P.fil i := (Submodule.mem_iInf _).mpr
      fun i ↦ (mem_deRhamTensorFiltration_iff_basis P b).mp ((Submodule.mem_iInf _).mp hz i) s
    rwa [P.fil_exhaustiveSeparatedDecreasing.iInf_eq_bot, Submodule.mem_bot] at hsep

/-- Hodge $K$-filtration on $D_{\mathrm{dR}}(\rho) = (B_{\mathrm{dR}} \otimes_F V)^G$. -/
noncomputable def deRhamFiltration (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] (ρ : Representation F G V) (i : ℤ) :
    Submodule (periodFixedField G F BdR) (fontaineDieudonne BdR ρ) :=
  (deRhamTensorFiltration P V i).comap (fontaineDieudonne BdR ρ).subtype

/-- Unfolded definition of `deRhamFiltration`. -/
theorem deRhamFiltration_def (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] (ρ : Representation F G V) (i : ℤ) :
    deRhamFiltration P ρ i =
      (deRhamTensorFiltration P V i).comap (fontaineDieudonne BdR ρ).subtype := by rfl

@[simp, grind =] theorem mem_deRhamFiltration_iff (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] {ρ : Representation F G V} {i : ℤ}
    {d : fontaineDieudonne BdR ρ} :
    d ∈ deRhamFiltration P ρ i ↔ (d : BdR ⊗[F] V) ∈ deRhamTensorFiltration P V i := by rfl

/-- On finite-dimensional $V$, `deRhamFiltration P ρ` is exhaustive, separated, decreasing. -/
theorem isExhaustiveSeparatedDecreasing_deRhamFiltration (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V) :
    Submodule.IsExhaustiveSeparatedDecreasing (deRhamFiltration P ρ) :=
  (isExhaustiveSeparatedDecreasing_deRhamTensorFiltration P V).pullback_of_injective
    (fontaineDieudonne BdR ρ).injective_subtype

/-- Crystalline $(\varphi, N)$-module $D_{\mathrm{cris}}(\rho)$ for admissible $\rho$. -/
@[expose] noncomputable def crystallineFilteredPhiModule (p : ℕ)
    (P : CrystallinePeriodPair F G Bcris BdR) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (hAdm : IsPeriodAdmissible Bcris ρ) :
    let _ := P.fixedFieldAlgebra; FilteredPhiNModule p (periodFixedField G F Bcris)
      P.fixedFieldFrobenius (periodFixedField G F BdR) (fontaineDieudonne Bcris ρ) :=
  let _ := P.fixedFieldAlgebra
  { frobenius := fontaineFrobenius P ρ, monodromy := 0
    filtration := Submodule.pullbackZFiltration
      (crisToDeRhamEquiv P ρ hAdm).toLinearMap (deRhamFiltration P ρ)
    monodromy_nilpotent := IsNilpotent.zero
    monodromy_frobenius := fun _ ↦ by
      rw [LinearMap.zero_apply, LinearMap.zero_apply, (fontaineFrobenius P ρ).map_zero, smul_zero]
    filtration_exhaustiveSeparatedDecreasing := (isExhaustiveSeparatedDecreasing_deRhamFiltration
      P ρ).pullback_linearEquiv (crisToDeRhamEquiv P ρ hAdm) }

/-- `crystallineFilteredPhiModule` is always crystalline ($N = 0$). -/
theorem isCrystalline_crystallineFilteredPhiModule (p : ℕ)
    (P : CrystallinePeriodPair F G Bcris BdR) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (hAdm : IsPeriodAdmissible Bcris ρ) :
    let _ := P.fixedFieldAlgebra; (crystallineFilteredPhiModule p P ρ hAdm).IsCrystalline := by
  let _ := P.fixedFieldAlgebra; rw [FilteredPhiNModule.isCrystalline_iff]; rfl

/-- Unfolded filtration formula for `crystallineFilteredPhiModule`. -/
theorem crystallineFilteredPhiModule_filtration (p : ℕ)
    (P : CrystallinePeriodPair F G Bcris BdR) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (hAdm : IsPeriodAdmissible Bcris ρ)
    (i : ℤ) : let _ := P.fixedFieldAlgebra
    (crystallineFilteredPhiModule p P ρ hAdm).filtration i =
      (deRhamFiltration P ρ i).comap (crisToDeRhamEquiv P ρ hAdm).toLinearMap := by
  dsimp only [crystallineFilteredPhiModule]; rfl

end DeRhamFiltrationAndCrystallineModule

/-! ### 3. Fontaine's Necessity Check via the Fundamental Exact Sequence -/

section RankOneHelpers

private lemma rankOne_filtration_eq_stepZFiltration {K W : Type*} [DivisionRing K]
    [AddCommGroup W] [Module K W] (hdim : Module.finrank K W = 1)
    {F : ℤ → Submodule K W} (hF : Submodule.IsExhaustiveSeparatedDecreasing F) :
    F = Submodule.stepZFiltration K W (Submodule.hodgeEndpoint F) := by
  have _ : FiniteDimensional K W := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨N, _, htop, hbot⟩ := hF.exists_stabilization
  have hsub : ∀ i : ℤ, F i = ⊥ ∨ F i = ⊤ := fun i ↦
    (Nat.eq_zero_or_pos (Module.finrank K (F i))).imp Submodule.finrank_eq_zero.mp fun hpos ↦
      Submodule.eq_top_of_finrank_eq
        ((le_antisymm (hdim ▸ Submodule.finrank_le (F i)) hpos).trans hdim.symm)
  let S : Finset ℤ := (Finset.Icc (-N) (N + 1)).filter fun i ↦ F i = ⊤
  have hS : S.Nonempty := ⟨-N, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, htop (-N) le_rfl⟩⟩
  let k : ℤ := S.max' hS; have hk := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hk_gt : ∀ i : ℤ, k < i → F i = ⊥ := fun i hki ↦ (le_or_gt i (N + 1)).elim
    (fun hiN ↦ (hsub i).resolve_right fun h ↦ by
      have := Finset.le_max' S i (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk.1).1; omega, hiN⟩, h⟩); omega)
    (fun _ ↦ hbot i (by omega))
  have hFeq : F = Submodule.stepZFiltration K W k := by
    ext i x; rw [Submodule.stepZFiltration_apply]; split_ifs with hik
    · have hle : F k ≤ F i := hF.antitone hik; rw [hk.2, top_le_iff] at hle; rw [hle]
    · rw [hk_gt i (not_le.mp hik)]
  rw [show Submodule.hodgeEndpoint F = k by
    rw [hFeq, Submodule.hodgeEndpoint_stepZFiltration, hdim]; simp]; exact hFeq

private lemma unramified_val_zpow {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ →+* K₀}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsUnramifiedPadicValuation p σ)
    (hpK0 : (p : K₀) ≠ 0) (n : ℤ) : v ((p : K₀) ^ n) = (n : WithTop ℤ) := by
  have hinv : v ((p : K₀)⁻¹) = ((-1 : ℤ) : WithTop ℤ) := by
    have h1 : v (p : K₀) + v ((p : K₀)⁻¹) = 0 := by
      rw [← v.map_mul, mul_inv_cancel₀ hpK0, v.map_one]
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_of_ne_zero (inv_ne_zero hpK0))
    rw [hv.1, ← hm, ← WithTop.coe_zero, ← WithTop.coe_add] at h1
    have hm1 : 1 + m = 0 := WithTop.coe_injective h1; rw [← hm, WithTop.coe_eq_coe]; omega
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one₀ hpK0, v.map_mul, ih, hv.1, ← WithTop.coe_add]
  | pred k ih => rw [zpow_sub_one₀ hpK0, v.map_mul, ih, hinv, ← WithTop.coe_add]; rfl

private lemma basisOfSingleVector {K₀ D : Type*} [Field K₀] [AddCommGroup D] [Module K₀ D]
    (hdimD : Module.finrank K₀ D = 1) {d : D} (hd0 : d ≠ 0) :
    ∃ bD : Module.Basis (Fin 1) K₀ D, bD 0 = d := by
  let s : K₀ →ₗ[K₀] D := LinearMap.toSpanSingleton K₀ D d
  have hs_inj : Function.Injective s := fun a b hab ↦ sub_eq_zero.mp <|
    (smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hab)).resolve_right hd0
  have _ : FiniteDimensional K₀ D := Module.finite_of_finrank_eq_succ hdimD
  have hs_bij : Function.Bijective s := ⟨hs_inj, LinearMap.range_eq_top.mp <|
    Submodule.eq_top_of_finrank_eq
      (by rw [hdimD, LinearMap.finrank_range_of_inj hs_inj, Module.finrank_self])⟩
  exact ⟨(Module.Basis.singleton (Fin 1) K₀).map (LinearEquiv.ofBijective s hs_bij), by
    change LinearEquiv.ofBijective s hs_bij (Module.Basis.singleton (Fin 1) K₀ 0) = d; simp [s]⟩

private lemma rankOne_isWeaklyAdmissible_of_endpoints_eq {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (hdimD : Module.finrank K₀ D = 1)
    (M : FilteredPhiNModule p K₀ σ K D) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) (heq : M.hodgeEndpoint = M.newtonEndpoint v) :
    M.IsWeaklyAdmissible v := by
  refine ⟨heq.symm, fun D' hD' ↦ ?_⟩; by_cases hbot : D' = ⊥
  · subst hbot; have _ : Subsingleton (⊥ : Submodule K₀ D) := inferInstance
    have _ : Subsingleton (K ⊗[K₀] (⊥ : Submodule K₀ D)) := inferInstance
    rw [FilteredPhiNModule.newtonEndpoint_def,
      LinearEquiv.newtonEndpoint_eq_basis hv (Module.Basis.empty (ι := Fin 0) _),
      Module.Basis.newtonEndpoint_def, FilteredPhiNModule.hodgeEndpoint_def,
      Submodule.hodgeEndpoint_def, finsum_eq_zero_of_forall_eq_zero fun i ↦ by
        rw [show Submodule.zGradedDim ((M.subobject ⊥ hD').filtration) i = 0 from
          Module.finrank_zero_of_subsingleton]; simp, Matrix.det_isEmpty]; simp
  · have htop : D' = ⊤ := (Nat.eq_zero_or_pos (Module.finrank K₀ D')).elim
      (fun h0 ↦ absurd (Submodule.finrank_eq_zero.mp h0) hbot) fun hpos ↦
        Submodule.eq_top_of_finrank_eq
          ((le_antisymm (hdimD ▸ Submodule.finrank_le D') hpos).trans hdimD.symm)
    subst htop; let eTop : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D := Submodule.topEquiv
    let bD := Module.finBasis K₀ D
    have hNT : (M.subobject ⊤ hD').newtonEndpoint v = M.newtonEndpoint v := by
      rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
        LinearEquiv.newtonEndpoint_eq_basis hv (bD.map eTop.symm),
        LinearEquiv.newtonEndpoint_eq_basis hv bD, Module.Basis.newtonEndpoint_def,
        Module.Basis.newtonEndpoint_def]; congr 2
    have hHT : (M.subobject ⊤ hD').hodgeEndpoint = M.hodgeEndpoint := by
      rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.subobject_filtration]
      change Submodule.hodgeEndpoint (Submodule.pullbackZFiltration
        (eTop.baseChange K₀ K (⊤ : Submodule K₀ D) D).toLinearMap M.filtration) = M.hodgeEndpoint
      rw [Submodule.hodgeEndpoint_pullback_linearEquiv, FilteredPhiNModule.hodgeEndpoint_def]
    rw [hHT, hNT, heq]

private lemma baseChange_equivFun_map_tmul {F R₁ R₂ V ι : Type*} [Field F] [CommRing R₁]
    [CommRing R₂] [Algebra F R₁] [Algebra F R₂] [AddCommGroup V] [Module F V] [Finite ι]
    (φ : R₁ →+* R₂) (hφ : ∀ a : F, φ (algebraMap F R₁ a) = algebraMap F R₂ a)
    (f : (R₁ ⊗[F] V) →+ (R₂ ⊗[F] V)) (hf : ∀ r v, f (r ⊗ₜ[F] v) = φ r ⊗ₜ[F] v)
    (b : Module.Basis ι F V) (z : R₁ ⊗[F] V) (j : ι) :
    (b.baseChange R₂).equivFun (f z) j = φ ((b.baseChange R₁).equivFun z j) := by
  induction z using TensorProduct.inductionOn with
  | tmul r v =>
    rw [hf]; simp [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, hφ, mul_comm]
  | add _ _ hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, map_add]

end RankOneHelpers

section FontaineNecessity

/-- Explicit Fontaine period-element and fundamental-exact-sequence interface at prime $p$. -/
structure HasFontainePeriodElement (p : ℕ)
    {F G Bcris BdR : Type*} [Field F] [Group G] [Field Bcris] [Field BdR]
    [Algebra F Bcris] [Algebra F BdR] [MulSemiringAction G Bcris] [MulSemiringAction G BdR]
    [SMulCommClass G F Bcris] [SMulCommClass G F BdR]
    (P : CrystallinePeriodPair F G Bcris BdR) where
  /-- Fontaine's $p$-adic period element $t \in B_{\mathrm{cris}}^\times$. -/
  t : Bcrisˣ
  /-- Frobenius scaling law $\varphi(t) = p \cdot t$. -/
  frob_t : P.frob (t : Bcris) = (p : Bcris) * (t : Bcris)
  /-- Multiplicativity $\mathrm{Fil}^i \cdot \mathrm{Fil}^j \subseteq \mathrm{Fil}^{i + j}$. -/
  fil_mul : ∀ {i j : ℤ} {x y : BdR}, x ∈ P.fil i → y ∈ P.fil j → x * y ∈ P.fil (i + j)
  /-- Unit normalization $1 \in \mathrm{Fil}^0 B_{\mathrm{dR}}$. -/
  one_mem_fil_zero : (1 : BdR) ∈ P.fil 0
  /-- Valuation-ring inverse law: $x \notin \mathrm{Fil}^1 \implies x^{-1} \in \mathrm{Fil}^0$. -/
  fil_inv_mem_zero : ∀ x : BdR, x ∉ P.fil 1 → x⁻¹ ∈ P.fil 0
  /-- Shifting law $x \in \mathrm{Fil}^i \iff \iota(t)^r x \in \mathrm{Fil}^{i + r}$. -/
  fil_shift : ∀ (i r : ℤ) (x : BdR), x ∈ P.fil i ↔ (P.embed (t : Bcris)) ^ r * x ∈ P.fil (i + r)
  /-- Kernel law $B_{\mathrm{cris}}^{\varphi = 1} \cap \mathrm{Fil}^1 B_{\mathrm{dR}} = \{0\}$. -/
  be_inter_fil_one_eq_zero : ∀ x : Bcris, P.frob x = x → P.embed x ∈ P.fil 1 → x = 0

variable {p : ℕ} {F G Bcris BdR : Type*} [Field F] [Group G] [Field Bcris] [Field BdR]
  [Algebra F Bcris] [Algebra F BdR] [MulSemiringAction G Bcris] [MulSemiringAction G BdR]
  [SMulCommClass G F Bcris] [SMulCommClass G F BdR]

private lemma p_ne_zero_of_hasFontainePeriodElement {P : CrystallinePeriodPair F G Bcris BdR}
    (H : HasFontainePeriodElement p P) : (p : Bcris) ≠ 0 := fun hp0 ↦
  H.t.ne_zero (P.frob.injective (by rw [H.frob_t, hp0, zero_mul, map_zero]))

private lemma inv_mem_fil_neg_of_notMem_succ {P : CrystallinePeriodPair F G Bcris BdR}
    (H : HasFontainePeriodElement p P) {r : ℤ} {x : BdR} (hx : x ∉ P.fil (r + 1)) :
    x⁻¹ ∈ P.fil (-r) := by
  have hy : P.embed (H.t : Bcris) ^ (-r) * x ∉ P.fil 1 := fun hmem ↦ hx <|
    (H.fil_shift (r + 1) (-r) x).mpr (by rwa [show r + 1 + (-r) = 1 by omega])
  have hinv := H.fil_inv_mem_zero _ hy
  rw [mul_inv, ← zpow_neg, neg_neg] at hinv
  exact (H.fil_shift (-r) r x⁻¹).mpr (by rwa [neg_add_cancel])

private lemma frob_eig_le_of_mem_fil {P : CrystallinePeriodPair F G Bcris BdR}
    (H : HasFontainePeriodElement p P) {c u : Bcris} (hc0 : c ≠ 0) (hu0 : u ≠ 0) {m s : ℤ}
    (hy : ∃ y : Bcrisˣ, P.frob (y : Bcris) = u * (y : Bcris) ∧
      P.embed ((y⁻¹ : Bcrisˣ) : Bcris) ∈ P.fil 0)
    (hfc : P.frob c = (p : Bcris) ^ m * u * c) (hc_fil : P.embed c ∈ P.fil s) : s ≤ m := by
  obtain ⟨y, hy_frob, hy_inv_fil⟩ := hy; have hp0 := p_ne_zero_of_hasFontainePeriodElement H
  by_contra hlt; have hs_ge : 1 ≤ s - m := by omega
  let z : Bcris := c * (H.t : Bcris) ^ (-m) * ((y⁻¹ : Bcrisˣ) : Bcris)
  have hz_frob : P.frob z = z := by
    dsimp only [z]
    rw [map_mul, map_mul, hfc, map_zpow₀, H.frob_t, mul_zpow, Units.val_inv_eq_inv_val,
      map_inv₀, hy_frob, mul_inv, show ((p : Bcris) ^ m * u * c) * ((p : Bcris) ^ (-m) *
        (H.t : Bcris) ^ (-m)) * (u⁻¹ * (y : Bcris)⁻¹) = ((p : Bcris) ^ m * (p : Bcris) ^ (-m)) *
        (u * u⁻¹) * (c * (H.t : Bcris) ^ (-m) * (y : Bcris)⁻¹) by ring,
      ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, mul_inv_cancel₀ hu0, one_mul, one_mul]
  have hz_fil : P.embed z ∈ P.fil 1 := P.fil_exhaustiveSeparatedDecreasing.antitone hs_ge <| by
    simpa [z] using H.fil_mul (by
      rw [map_mul, map_zpow₀, mul_comm, sub_eq_add_neg]
      exact (H.fil_shift s (-m) _).mp hc_fil : P.embed (c * (H.t : Bcris) ^ (-m)) ∈ P.fil (s - m))
      hy_inv_fil
  exact hc0 ((mul_eq_zero.mp ((mul_eq_zero.mp (H.be_inter_fil_one_eq_zero z hz_frob
    hz_fil)).resolve_right y⁻¹.ne_zero)).resolve_right (zpow_ne_zero (-m) H.t.ne_zero))

private lemma coord_frob_of_eigenvector {P : CrystallinePeriodPair F G Bcris BdR}
    {V : Type*} [AddCommGroup V] [Module F V] {ι : Type*} [Finite ι] (b : Module.Basis ι F V)
    {ρ : Representation F G V} {d : fontaineDieudonne Bcris ρ} {n : ℤ}
    {u : (periodFixedField G F Bcris)ˣ} (hfrob : fontaineFrobenius P ρ d =
      (((p : periodFixedField G F Bcris) ^ n * (u : periodFixedField G F Bcris)) • d)) (j : ι) :
    P.frob ((b.baseChange Bcris).equivFun d.1 j) = (p : Bcris) ^ n *
      ((u : periodFixedField G F Bcris) : Bcris) * (b.baseChange Bcris).equivFun d.1 j := by
  let K₀ := periodFixedField G F Bcris; let bB := b.baseChange Bcris
  have h1 := congrArg (fun z : Bcris ⊗[F] V ↦ bB.equivFun z j) (congrArg Subtype.val hfrob)
  have hL : bB.equivFun (fontaineFrobenius P ρ d : Bcris ⊗[F] V) j = P.frob (bB.equivFun d.1 j) :=
    baseChange_equivFun_map_tmul P.frob.toRingHom P.frob_algebraMap
      (fontaineFrobeniusOnTensor P V).toAddMonoidHom (fontaineFrobeniusOnTensor_tmul P) b d.1 j
  have hR : bB.equivFun ((((p : K₀) ^ n * (u : K₀)) • d : fontaineDieudonne Bcris ρ) :
      Bcris ⊗[F] V) j = (p : Bcris) ^ n * ((u : K₀) : Bcris) * bB.equivFun d.1 j := by
    change bB.equivFun ((((p : K₀) ^ n * (u : K₀) : K₀) : Bcris) • d.1) j = _
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
  rwa [hL, hR] at h1

private lemma coord_embed_eq (P : CrystallinePeriodPair F G Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module F V] {ι : Type*} [Finite ι] (b : Module.Basis ι F V)
    (z : Bcris ⊗[F] V) (j : ι) : (b.baseChange BdR).equivFun (fontaineTensorEmbed P V z) j =
      P.embed ((b.baseChange Bcris).equivFun z j) :=
  baseChange_equivFun_map_tmul P.embed.toRingHom P.embed.commutes
    (fontaineTensorEmbed P V).toAddMonoidHom (fontaineTensorEmbed_tmul P) b z j

/-- **Fontaine's Slope Inequality ($t_H \le t_N$) via the Fundamental Exact Sequence**. -/
theorem hodgeJump_le_newtonSlope_of_hasFontainePeriodElement
    {P : CrystallinePeriodPair F G Bcris BdR} (H : HasFontainePeriodElement p P)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ρ : Representation F G V} {d : fontaineDieudonne Bcris ρ} (hd : d ≠ 0) {n r : ℤ}
    {u : (periodFixedField G F Bcris)ˣ}
    (hy : ∃ y : Bcrisˣ,
      P.frob (y : Bcris) = ((u : periodFixedField G F Bcris) : Bcris) * (y : Bcris) ∧
      P.embed (y : Bcris) ∈ P.fil 0 ∧ P.embed ((y⁻¹ : Bcrisˣ) : Bcris) ∈ P.fil 0)
    (hfrob : fontaineFrobenius P ρ d =
      (((p : periodFixedField G F Bcris) ^ n * (u : periodFixedField G F Bcris)) • d))
    (hfil : fontaineTensorEmbed P V d.1 ∈ deRhamTensorFiltration P V r) : r ≤ n := by
  obtain ⟨y, hy_frob, _, hy_inv_fil⟩ := hy; let b := Module.finBasis F V
  obtain ⟨j₀, hc0⟩ :
      ∃ j₀ : Fin (Module.finrank F V), (b.baseChange Bcris).equivFun d.1 j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hd (Subtype.ext ((b.baseChange Bcris).equivFun.injective
      (by rw [ZeroMemClass.coe_zero, map_zero]; ext j; exact hall j)))
  exact frob_eig_le_of_mem_fil H hc0 (Subtype.coe_ne_coe.mpr u.ne_zero) ⟨y, hy_frob, hy_inv_fil⟩
    (coord_frob_of_eigenvector b hfrob j₀) (by
      rw [← coord_embed_eq P b d.1 j₀]
      exact (mem_deRhamTensorFiltration_iff_basis P b).mp hfil j₀)

private lemma rankOne_newtonEndpoint_eq {P : CrystallinePeriodPair F G Bcris BdR}
    (H : HasFontainePeriodElement p P) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (hAdm : IsPeriodAdmissible Bcris ρ)
    (hdimD : Module.finrank (periodFixedField G F Bcris) (fontaineDieudonne Bcris ρ) = 1)
    (v : AddValuation (periodFixedField G F Bcris) (WithTop ℤ))
    (hv : v.IsUnramifiedPadicValuation p P.fixedFieldFrobenius.toRingHom)
    {n : ℤ} {u : (periodFixedField G F Bcris)ˣ} (hu : v (u : periodFixedField G F Bcris) = 0)
    {d : fontaineDieudonne Bcris ρ} (hd0 : d ≠ 0) (hfrob : fontaineFrobenius P ρ d =
      (((p : periodFixedField G F Bcris) ^ n * (u : periodFixedField G F Bcris)) • d)) :
    let _ := P.fixedFieldAlgebra; have _ := finiteDimensional_fontaineDieudonne Bcris ρ
    (crystallineFilteredPhiModule p P ρ hAdm).newtonEndpoint v = n := by
  dsimp only; let _ := P.fixedFieldAlgebra; have _ := finiteDimensional_fontaineDieudonne Bcris ρ
  obtain ⟨bD, hbD0⟩ := basisOfSingleVector hdimD hd0
  have hpK0 : (p : periodFixedField G F Bcris) ≠ 0 := fun h0 ↦
    p_ne_zero_of_hasFontainePeriodElement H (congrArg Subtype.val h0)
  rw [FilteredPhiNModule.newtonEndpoint_def]; change (fontaineFrobenius P ρ).newtonEndpoint v = n
  rw [LinearEquiv.newtonEndpoint_eq_basis hv.isSigmaInvariant bD, Module.Basis.newtonEndpoint_def,
    Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
  change (v (bD.repr (fontaineFrobenius P ρ (bD 0)) 0)).untopD 0 = n
  rw [hbD0, hfrob, ← hbD0, map_smul, bD.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same, v.map_mul, unramified_val_zpow hv hpK0 n, hu, add_zero]; rfl

private lemma rankOne_newtonSlope_le_hodgeJump {P : CrystallinePeriodPair F G Bcris BdR}
    (H : HasFontainePeriodElement p P) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hdimV : Module.finrank F V = 1) {ρ : Representation F G V}
    {d : fontaineDieudonne Bcris ρ} (hd0 : d ≠ 0) {n r : ℤ} {u : (periodFixedField G F Bcris)ˣ}
    (hy : ∃ y : Bcrisˣ, P.frob (y : Bcris) = ((u : periodFixedField G F Bcris) : Bcris) * y ∧
      P.embed (y : Bcris) ∈ P.fil 0 ∧ P.embed ((y⁻¹ : Bcrisˣ) : Bcris) ∈ P.fil 0)
    (hfrob : fontaineFrobenius P ρ d =
      (((p : periodFixedField G F Bcris) ^ n * (u : periodFixedField G F Bcris)) • d))
    (hnotmem : fontaineTensorEmbed P V d.1 ∉ deRhamTensorFiltration P V (r + 1)) : n ≤ r := by
  obtain ⟨y, hy_frob, hy_fil, _⟩ := hy
  let bV := Module.finBasisOfFinrankEq F V hdimV; let c₁ := (bV.baseChange Bcris).equivFun d.1 0
  have hc1_ne : c₁ ≠ 0 := fun hc0 ↦ hd0 <| Subtype.ext <|
    (bV.baseChange Bcris).equivFun.injective <| by
      change (bV.baseChange Bcris).equivFun d.1 = 0; ext j; rw [Subsingleton.elim j 0]; exact hc0
  have hc1_not_fil : P.embed c₁ ∉ P.fil (r + 1) := fun hmem ↦ hnotmem <|
    (mem_deRhamTensorFiltration_iff_basis P bV).mpr fun j ↦ by
      rw [Subsingleton.elim j 0]; rwa [coord_embed_eq P bV d.1 0]
  have hfc1_inv : P.frob c₁⁻¹ =
      (p : Bcris) ^ (-n) * ((u : periodFixedField G F Bcris) : Bcris)⁻¹ * c₁⁻¹ := by
    rw [map_inv₀, coord_frob_of_eigenvector bV hfrob 0, mul_inv, mul_inv, ← zpow_neg]
  have hle := frob_eig_le_of_mem_fil H (inv_ne_zero hc1_ne)
    (inv_ne_zero (Subtype.coe_ne_coe.mpr u.ne_zero))
    ⟨y⁻¹, by rw [Units.val_inv_eq_inv_val, map_inv₀, hy_frob, mul_inv], by simpa using hy_fil⟩
    hfc1_inv (by rw [map_inv₀]; exact inv_mem_fil_neg_of_notMem_succ H hc1_not_fil)
  omega

/-- **Rank-One Fundamental Exact Sequence Equality & Weak Admissibility**: when $\dim_F V = 1$
and Frobenius scales an eigenvector by $p^n u$ with a $\varphi$-unit trivialization,
$t_H(M) = t_N(M) = n$ and `crystallineFilteredPhiModule p P ρ hAdm` is weakly admissible. -/
theorem hodgeEndpoint_eq_newtonEndpoint_and_isWeaklyAdmissible_of_rankOne
    {P : CrystallinePeriodPair F G Bcris BdR} (H : HasFontainePeriodElement p P)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hdimV : Module.finrank F V = 1) (ρ : Representation F G V)
    (hAdm : IsPeriodAdmissible Bcris ρ)
    (v : AddValuation (periodFixedField G F Bcris) (WithTop ℤ))
    (hv : v.IsUnramifiedPadicValuation p P.fixedFieldFrobenius.toRingHom)
    {n : ℤ} {u : (periodFixedField G F Bcris)ˣ} (hu : v (u : periodFixedField G F Bcris) = 0)
    (hy : ∃ y : Bcrisˣ,
      P.frob (y : Bcris) = ((u : periodFixedField G F Bcris) : Bcris) * (y : Bcris) ∧
      P.embed (y : Bcris) ∈ P.fil 0 ∧ P.embed ((y⁻¹ : Bcrisˣ) : Bcris) ∈ P.fil 0)
    (heig : ∃ d : fontaineDieudonne Bcris ρ, d ≠ 0 ∧
      fontaineFrobenius P ρ d =
        (((p : periodFixedField G F Bcris) ^ n * (u : periodFixedField G F Bcris)) • d)) :
    let _ := P.fixedFieldAlgebra; have _ := finiteDimensional_fontaineDieudonne Bcris ρ
    let M := crystallineFilteredPhiModule p P ρ hAdm
    M.hodgeEndpoint = n ∧ M.newtonEndpoint v = n ∧ M.IsWeaklyAdmissible v := by
  dsimp only; let _ := P.fixedFieldAlgebra; have _ := finiteDimensional_fontaineDieudonne Bcris ρ
  let K₀ := periodFixedField G F Bcris; let K := periodFixedField G F BdR
  let M := crystallineFilteredPhiModule p P ρ hAdm
  have hdimD : Module.finrank K₀ (fontaineDieudonne Bcris ρ) = 1 := hAdm.2.trans hdimV
  obtain ⟨d, hd0, hfrob⟩ := heig; obtain ⟨bD, _⟩ := basisOfSingleVector hdimD hd0
  have hN := rankOne_newtonEndpoint_eq H ρ hAdm hdimD v hv hu hd0 hfrob
  have hdimK : Module.finrank K (K ⊗[K₀] fontaineDieudonne Bcris ρ) = 1 := by
    rw [Module.finrank_eq_card_basis (bD.baseChange K), Fintype.card_fin]
  have hFil_eq :=
    rankOne_filtration_eq_stepZFiltration hdimK M.filtration_exhaustiveSeparatedDecreasing
  rw [← FilteredPhiNModule.hodgeEndpoint_def M] at hFil_eq; let r := M.hodgeEndpoint
  have ht_mem : ∀ s : ℤ, ((1 : K) ⊗ₜ[K₀] d ∈ M.filtration s) ↔
      fontaineTensorEmbed P V d.1 ∈ deRhamTensorFiltration P V s := fun s ↦ by
    change crisToDeRhamEquiv P ρ hAdm ((1 : K) ⊗ₜ d) ∈ deRhamFiltration P ρ s ↔ _
    rw [crisToDeRhamEquiv_tmul, one_smul, mem_deRhamFiltration_iff,
      coe_fontaineDieudonneMap_apply]
  have hmem_dr : fontaineTensorEmbed P V d.1 ∈ deRhamTensorFiltration P V r :=
    (ht_mem r).mp (by rw [hFil_eq, Submodule.stepZFiltration_of_le le_rfl]; trivial)
  have hnotmem_dr : fontaineTensorEmbed P V d.1 ∉ deRhamTensorFiltration P V (r + 1) :=
    (ht_mem (r + 1)).not.mp fun hmem ↦ by
      rw [hFil_eq, Submodule.stepZFiltration_of_gt (by omega), Submodule.mem_bot] at hmem
      have h0' := congrArg (crisToDeRhamEquiv P ρ hAdm) hmem
      rw [map_zero, crisToDeRhamEquiv_tmul, one_smul] at h0'
      exact hd0 ((injective_fontaineDieudonneMap P ρ) (h0'.trans (map_zero _).symm))
  have hr_le := hodgeJump_le_newtonSlope_of_hasFontainePeriodElement H hd0 hy hfrob hmem_dr
  have hn_le := rankOne_newtonSlope_le_hodgeJump H hdimV hd0 hy hfrob hnotmem_dr
  have hH_eq_N : M.hodgeEndpoint = M.newtonEndpoint v := by change r = _; rw [hN]; omega
  exact ⟨by rw [hH_eq_N, hN], hN,
    rankOne_isWeaklyAdmissible_of_endpoints_eq hdimD M hv.isSigmaInvariant hH_eq_N⟩

end FontaineNecessity

end PadicHodge

end PaperLib
