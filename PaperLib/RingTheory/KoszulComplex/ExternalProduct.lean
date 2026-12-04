module

public import PaperLib.Algebra.KoszulTateResolutions.KoszulAlgebra
public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Base-Change Strict Graded-Commutativity and External Products on Koszul Homology

This module complements `PaperLib.Algebra.KoszulTateResolutions.KoszulAlgebra` and
`PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex` by establishing base-change
permanence for strictly graded-commutative algebras and constructing the multiplicative external
product on coefficient Koszul homology over a commutative ring `R` (Weibel, *An Introduction to
Homological Algebra*, Exercise 4.5.2; Matsumura, *Commutative Ring Theory*, §16; Bruns–Herzog,
*Cohen–Macaulay Rings*, §1.6):

1. **Base-change permanence**: `IsGradedCommutative`, `IsStrictlyGradedCommutative`, and
   `IsNonpositivelyGraded` are preserved under base change `𝒜 ↦ (fun p ↦ (𝒜 p).baseChange S)` to
   any commutative `R`-algebra `S` in all characteristics (including characteristic `2`).
2. **External product on coefficient Koszul homology**: for `φ : Module.Dual R M` and `R`-modules
   `N₁, N₂`, `koszulModuleWedge` induces `koszulHomologyExtProd φ N₁ N₂ p q : H_p(φ; N₁) ⊗[R]
   H_q(φ; N₂) →ₗ[R] H_{p+q}(φ; N₁ ⊗[R] N₂)`, natural in `(N₁, N₂)`, graded-commutative with sign
   `(-1) ^ (p * q)`, and associative.

The downstream module `PaperLib.RingTheory.KoszulComplex.DifferentialGraded` builds on these
results to compare base-changed Koszul DG cohomology with coefficient Koszul homology and to
identify the modulo-`I` Koszul cohomology algebra with an exterior algebra.

## Main declarations

- `TauCeti.IsGradedCommutative.baseChange`, `TauCeti.IsStrictlyGradedCommutative.baseChange`,
  `TauCeti.IsNonpositivelyGraded.baseChange`,
  `TauCeti.IsDGAlgebra.isStrictlyGradedCommutative_cohomologyGrading_baseChange`.
- `TauCeti.koszulChainEmbed`, `TauCeti.koszulChainEmbed_injective`,
  `TauCeti.koszulModuleWedge`, `TauCeti.koszulCyclesWedge`, `TauCeti.koszulHomologyExtProd`,
  `TauCeti.koszulHomologyExtProd_homologyπ`, `TauCeti.koszulHomologyExtProd_naturality`,
  `TauCeti.koszulHomologyExtProd_comm`, `TauCeti.koszulHomologyExtProd_assoc`.
-/

public section

noncomputable section

universe u v w w₁ w₂ w₃

open CategoryTheory Limits
open scoped DirectSum TensorProduct

namespace TauCeti

open PaperLib
open PaperLib.KoszulTate

section BaseChangeGradedCommutative

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (S : Type*) [CommRing S] [Algebra R S] {𝒜 : ℤ → Submodule R A}

/-- Graded-commutativity is preserved under base change `𝒜 ↦ (fun p ↦ (𝒜 p).baseChange S)` to
any commutative `R`-algebra `S`. -/
theorem IsGradedCommutative.baseChange (h : IsGradedCommutative 𝒜) :
    IsGradedCommutative (fun p ↦ (𝒜 p).baseChange S) := by
  refine ⟨fun p q x y hx hy ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.toBaseChange_surjective' S (𝒜 p) hx
  obtain ⟨v, rfl⟩ := Submodule.toBaseChange_surjective' S (𝒜 q) hy; clear hx hy
  induction u using TensorProduct.inductionOn with
  | tmul s a =>
    obtain ⟨a, ha⟩ := a
    induction v using TensorProduct.inductionOn with
    | tmul t b =>
      obtain ⟨b, hb⟩ := b
      simp only [Submodule.coe_toBaseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        h.mul_comm_koszul ha hb, mul_comm s t, Units.smul_def, TensorProduct.tmul_smul]
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, Submodule.coe_add, mul_add, add_mul, smul_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, Submodule.coe_add, add_mul, mul_add, smul_add, ih₁, ih₂]

/-- Strict graded-commutativity is preserved under base change to any commutative `R`-algebra `S`
in all characteristics (including characteristic `2`). -/
theorem IsStrictlyGradedCommutative.baseChange (h : IsStrictlyGradedCommutative 𝒜) :
    IsStrictlyGradedCommutative (fun p ↦ (𝒜 p).baseChange S) := by
  have hgc := h.toIsGradedCommutative.baseChange S
  refine ⟨hgc, fun p x hp hx ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.toBaseChange_surjective' S (𝒜 p) hx; clear hx
  induction u using TensorProduct.inductionOn with
  | tmul s a =>
    obtain ⟨a, ha⟩ := a
    simp only [Submodule.coe_toBaseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      h.mul_self_eq_zero_of_odd hp ha, TensorProduct.tmul_zero]
  | add u₁ u₂ ih₁ ih₂ =>
    have hcomm := hgc.mul_comm_koszul ((𝒜 p).toBaseChange S u₁).2 ((𝒜 p).toBaseChange S u₂).2
    rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul] at hcomm
    simp only [map_add, Submodule.coe_add, add_mul, mul_add, ih₁, ih₂, zero_add, add_zero, hcomm,
      add_neg_cancel]

/-- Nonpositive grading is preserved under base change to any commutative `R`-algebra `S`. -/
theorem IsNonpositivelyGraded.baseChange (h : IsNonpositivelyGraded 𝒜) :
    IsNonpositivelyGraded (fun p ↦ (𝒜 p).baseChange S) := by
  intro p hp; dsimp only; rw [h.eq_bot_of_pos hp, eq_bot_iff]; intro x hx
  obtain ⟨u, rfl⟩ := Submodule.toBaseChange_surjective' S (⊥ : Submodule R A) hx; clear hx
  induction u using TensorProduct.inductionOn with
  | tmul s a => simp [(Submodule.mem_bot R).mp a.2]
  | add _ _ ih₁ ih₂ => simp only [map_add, Submodule.coe_add]; exact add_mem ih₁ ih₂

/-- The cohomology `S`-algebra of the base change of a strictly graded-commutative differential
graded `R`-algebra is strictly graded-commutative. -/
theorem IsDGAlgebra.isStrictlyGradedCommutative_cohomologyGrading_baseChange [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d) (hs : IsStrictlyGradedCommutative 𝒜) :
    IsStrictlyGradedCommutative (h.baseChange S).cohomologyGrading :=
  (h.baseChange S).isStrictlyGradedCommutative_cohomologyGrading (hs.baseChange S)

end BaseChangeGradedCommutative

section ExternalProduct

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

variable (R M) in
/-- Canonical embedding of the `n`-th coefficient Koszul chain module `⋀[R]^n M ⊗[R] N` into
`ExteriorAlgebra R M ⊗[R] N`. -/
def koszulChainEmbed (N : Type w) [AddCommGroup N] [Module R N] (n : ℕ) :
    (⋀[R]^n M ⊗[R] N) →ₗ[R] (_root_.ExteriorAlgebra R M ⊗[R] N) :=
  LinearMap.rTensor N (⋀[R]^n M).subtype

/-- Evaluation of `koszulChainEmbed` on pure tensors. -/
@[simp, grind =]
theorem koszulChainEmbed_tmul {N : Type w} [AddCommGroup N] [Module R N]
    (n : ℕ) (ω : ⋀[R]^n M) (y : N) :
    koszulChainEmbed R M N n (ω ⊗ₜ[R] y) = (ω : _root_.ExteriorAlgebra R M) ⊗ₜ[R] y := by rfl

/-- `koszulChainEmbed` is injective in every degree `n`. -/
theorem koszulChainEmbed_injective {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ) :
    Function.Injective (koszulChainEmbed R M N n) := by
  have hcomp : koszulChainEmbed R M N n =
      LinearMap.rTensor N (koszulGrading R M (-(n : ℤ))).subtype ∘ₗ
        ((koszulGradingNegNatEquiv R M n).symm.rTensor N).toLinearMap := by
    apply TensorProduct.ext'
    intro ω y
    simp [koszulChainEmbed]
  rw [hcomp]
  exact (DirectSum.subtype_rTensor_injective (koszulGrading R M) N (-(n : ℤ))).comp
    ((koszulGradingNegNatEquiv R M n).symm.rTensor N).injective

/-- `koszulChainEmbed` intertwines `koszulModuleDifferential` with
`LinearMap.rTensor N (koszulDGDifferential φ)`. -/
theorem koszulChainEmbed_koszulModuleDifferential (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ) (z : ⋀[R]^(n + 1) M ⊗[R] N) :
    koszulChainEmbed R M N n (koszulModuleDifferential φ N n z) =
      LinearMap.rTensor N (koszulDGDifferential φ) (koszulChainEmbed R M N (n + 1) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul ω y =>
    simp only [koszulModuleDifferential_tmul, koszulChainEmbed_tmul, LinearMap.rTensor_tmul,
      coe_koszulDifferential_apply, koszulDGDifferential_def]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem koszulDGDifferential_rTensor_koszulChainEmbed_zero (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (z : ⋀[R]^0 M ⊗[R] N) :
    LinearMap.rTensor N (koszulDGDifferential φ) (koszulChainEmbed R M N 0 z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul ω y =>
    simp only [koszulChainEmbed_tmul, LinearMap.rTensor_tmul]
    rw [koszulDGDifferential_def,
      ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero φ ω.2,
      TensorProduct.zero_tmul]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]

variable (R M) in
/-- Ambient multiplication `(ExteriorAlgebra R M ⊗[R] N₁) ⊗ (ExteriorAlgebra R M ⊗[R] N₂) →`
`ExteriorAlgebra R M ⊗[R] (N₁ ⊗[R] N₂)`. -/
private def extAlgTensorMul (N₁ : Type w₁) [AddCommGroup N₁] [Module R N₁]
    (N₂ : Type w₂) [AddCommGroup N₂] [Module R N₂] :
    (_root_.ExteriorAlgebra R M ⊗[R] N₁) ⊗[R] (_root_.ExteriorAlgebra R M ⊗[R] N₂) →ₗ[R]
      (_root_.ExteriorAlgebra R M ⊗[R] (N₁ ⊗[R] N₂)) :=
  TensorProduct.map (LinearMap.mul' R (_root_.ExteriorAlgebra R M)) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (_root_.ExteriorAlgebra R M) N₁
      (_root_.ExteriorAlgebra R M) N₂).toLinearMap

private theorem extAlgTensorMul_tmul {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂]
    (a b : _root_.ExteriorAlgebra R M) (n₁ : N₁) (n₂ : N₂) :
    extAlgTensorMul R M N₁ N₂ ((a ⊗ₜ[R] n₁) ⊗ₜ[R] (b ⊗ₜ[R] n₂)) =
      (a * b) ⊗ₜ[R] (n₁ ⊗ₜ[R] n₂) := rfl

variable (R M) in
/-- Chain-level exterior wedge-tensor pairing
`(⋀[R]^p M ⊗[R] N₁) ⊗[R] (⋀[R]^q M ⊗[R] N₂) →ₗ[R] (⋀[R]^(p + q) M ⊗[R] (N₁ ⊗[R] N₂))`. -/
def koszulModuleWedge (N₁ : Type w₁) [AddCommGroup N₁] [Module R N₁]
    (N₂ : Type w₂) [AddCommGroup N₂] [Module R N₂] (p q : ℕ) :
    (⋀[R]^p M ⊗[R] N₁) ⊗[R] (⋀[R]^q M ⊗[R] N₂) →ₗ[R] (⋀[R]^(p + q) M ⊗[R] (N₁ ⊗[R] N₂)) :=
  TensorProduct.map (TensorProduct.lift (exteriorPower.wedge R M p q)) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (⋀[R]^p M) N₁ (⋀[R]^q M) N₂).toLinearMap

/-- Definitional expansion of `koszulModuleWedge`. -/
theorem koszulModuleWedge_def (N₁ : Type w₁) [AddCommGroup N₁] [Module R N₁]
    (N₂ : Type w₂) [AddCommGroup N₂] [Module R N₂] (p q : ℕ) :
    koszulModuleWedge R M N₁ N₂ p q =
      TensorProduct.map (TensorProduct.lift (exteriorPower.wedge R M p q)) LinearMap.id ∘ₗ
        (TensorProduct.tensorTensorTensorComm R (⋀[R]^p M) N₁ (⋀[R]^q M) N₂).toLinearMap := by
  rw [koszulModuleWedge]

/-- Evaluation of `koszulModuleWedge` on pure tensors. -/
@[simp, grind =]
theorem koszulModuleWedge_tmul {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (ω₁ : ⋀[R]^p M) (n₁ : N₁) (ω₂ : ⋀[R]^q M) (n₂ : N₂) :
    koszulModuleWedge R M N₁ N₂ p q ((ω₁ ⊗ₜ[R] n₁) ⊗ₜ[R] (ω₂ ⊗ₜ[R] n₂)) =
      exteriorPower.wedge R M p q ω₁ ω₂ ⊗ₜ[R] (n₁ ⊗ₜ[R] n₂) := by
  rw [koszulModuleWedge_def]
  rfl

private theorem koszulChainEmbed_koszulModuleWedge {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (u : ⋀[R]^p M ⊗[R] N₁) (v : ⋀[R]^q M ⊗[R] N₂) :
    koszulChainEmbed R M (N₁ ⊗[R] N₂) (p + q) (koszulModuleWedge R M N₁ N₂ p q (u ⊗ₜ[R] v)) =
      extAlgTensorMul R M N₁ N₂
        (koszulChainEmbed R M N₁ p u ⊗ₜ[R] koszulChainEmbed R M N₂ q v) := by
  induction u using TensorProduct.inductionOn with
  | tmul ω₁ n₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul ω₂ n₂ =>
      simp only [koszulModuleWedge_tmul, koszulChainEmbed_tmul, extAlgTensorMul_tmul,
        exteriorPower.coe_wedge]
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, ih₁, ih₂]

private theorem koszulDGDifferential_extAlgTensorMul_embed (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (u : ⋀[R]^p M ⊗[R] N₁) (v : ⋀[R]^q M ⊗[R] N₂) :
    LinearMap.rTensor (N₁ ⊗[R] N₂) (koszulDGDifferential φ)
        (extAlgTensorMul R M N₁ N₂
          (koszulChainEmbed R M N₁ p u ⊗ₜ[R] koszulChainEmbed R M N₂ q v)) =
      extAlgTensorMul R M N₁ N₂
        (LinearMap.rTensor N₁ (koszulDGDifferential φ) (koszulChainEmbed R M N₁ p u) ⊗ₜ[R]
          koszulChainEmbed R M N₂ q v) +
        (-1 : R) ^ p • extAlgTensorMul R M N₁ N₂
          (koszulChainEmbed R M N₁ p u ⊗ₜ[R]
            LinearMap.rTensor N₂ (koszulDGDifferential φ) (koszulChainEmbed R M N₂ q v)) := by
  induction u using TensorProduct.inductionOn with
  | tmul ω₁ n₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul ω₂ n₂ =>
      have hω₁ : (ω₁ : _root_.ExteriorAlgebra R M) ∈ koszulGrading R M (-(p : ℤ)) := by
        rw [koszulGrading_neg_natCast]; exact ω₁.2
      simp only [koszulChainEmbed_tmul, extAlgTensorMul_tmul, LinearMap.rTensor_tmul,
        koszulDGDifferential_leibniz φ hω₁, Int.negOnePow_neg, Units.smul_def,
        ← Int.cast_smul_eq_zsmul R, Int.cast_negOnePow_natCast R p,
        TensorProduct.add_tmul, TensorProduct.smul_tmul']
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂, smul_add]; abel
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, TensorProduct.add_tmul, ih₁, ih₂, smul_add]; abel

private theorem homologyπ_surjective (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ) :
    Function.Surjective ((koszulModuleComplex φ N).homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective ((koszulModuleComplex φ N).homologyπ n)).mp inferInstance

private def koszulXIso (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N] (n : ℕ) :
    (koszulModuleComplex φ N).X n ≅ ModuleCat.of R (⋀[R]^n M ⊗[R] N) :=
  eqToIso (koszulModuleComplex_X φ N n)

private def koszulICycles (φ : Module.Dual R M) {N : Type w} [AddCommGroup N] [Module R N]
    (n : ℕ) : (koszulModuleComplex φ N).cycles n →ₗ[R] (⋀[R]^n M ⊗[R] N) :=
  ((koszulModuleComplex φ N).iCycles n ≫ (koszulXIso φ N n).hom).hom

private theorem cycles_ext_of_koszulICycles (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ)
    {z₁ z₂ : (koszulModuleComplex φ N).cycles n}
    (h : koszulICycles φ n z₁ = koszulICycles φ n z₂) : z₁ = z₂ := by
  have hi : Function.Injective ((koszulModuleComplex φ N).iCycles n).hom :=
    (ModuleCat.mono_iff_injective ((koszulModuleComplex φ N).iCycles n)).mp inferInstance
  have hx : Function.Injective (koszulXIso φ N n).hom.hom :=
    (ModuleCat.mono_iff_injective (koszulXIso φ N n).hom).mp inferInstance
  exact hi (hx h)

private theorem koszulXIso_d_apply (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (k : ℕ) (z : (koszulModuleComplex φ N).X (k + 1)) :
    (koszulXIso φ N k).hom.hom (((koszulModuleComplex φ N).d (k + 1) k).hom z) =
      koszulModuleDifferential φ N k ((koszulXIso φ N (k + 1)).hom.hom z) :=
  congrArg (fun g ↦ (g ≫ (koszulXIso φ N k).hom).hom z) (koszulModuleComplex_d φ N k)

private theorem koszul_d_next_eq_zero_iff (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ) (z : (koszulModuleComplex φ N).X n) :
    ((koszulModuleComplex φ N).d n ((ComplexShape.down ℕ).next n)).hom z = 0 ↔
      LinearMap.rTensor N (koszulDGDifferential φ)
        (koszulChainEmbed R M N n ((koszulXIso φ N n).hom.hom z)) = 0 := by
  cases n with
  | zero =>
    rw [(koszulModuleComplex φ N).shape 0 _ (by simp [ComplexShape.down]), ModuleCat.hom_zero,
      LinearMap.zero_apply]
    simp [koszulDGDifferential_rTensor_koszulChainEmbed_zero]
  | succ k =>
    have hnext : (ComplexShape.down ℕ).next (k + 1) = k :=
      (ComplexShape.down ℕ).next_eq' (by simp [ComplexShape.down])
    have hd : ∀ (j : ℕ), j = k → (((koszulModuleComplex φ N).d (k + 1) j).hom z = 0 ↔
        koszulModuleDifferential φ N k ((koszulXIso φ N (k + 1)).hom.hom z) = 0) := by
      intro j hj; subst j
      have hx : Function.Injective (koszulXIso φ N k).hom.hom :=
        (ModuleCat.mono_iff_injective (koszulXIso φ N k).hom).mp inferInstance
      rw [← hx.eq_iff, map_zero, koszulXIso_d_apply]
    rw [hd _ hnext, ← (koszulChainEmbed_injective k).eq_iff, map_zero,
      koszulChainEmbed_koszulModuleDifferential]

private theorem koszulICycles_koszulDGDifferential_eq_zero (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ)
    (z : (koszulModuleComplex φ N).cycles n) :
    LinearMap.rTensor N (koszulDGDifferential φ)
        (koszulChainEmbed R M N n (koszulICycles φ n z)) = 0 := by
  refine (koszul_d_next_eq_zero_iff φ n (((koszulModuleComplex φ N).iCycles n).hom z)).mp ?_
  have h := congrArg (fun g ↦ g.hom z)
    ((koszulModuleComplex φ N).iCycles_d n ((ComplexShape.down ℕ).next n))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using h

/-- The cycle inclusion of `koszulModuleComplex φ N` is annihilated by
`LinearMap.rTensor N (koszulDGDifferential φ)` after embedding into `ExteriorAlgebra R M ⊗[R] N`. -/
theorem koszulDGDifferential_rTensor_koszulChainEmbed_iCycles (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ)
    (z : (koszulModuleComplex φ N).cycles n) :
    LinearMap.rTensor N (koszulDGDifferential φ)
        (koszulChainEmbed R M N n (((koszulModuleComplex φ N).iCycles n).hom z)) = 0 :=
  koszulICycles_koszulDGDifferential_eq_zero φ n z

private theorem koszulLiftCycles_zero (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N]
    {Q : Type (max u v w)} [AddCommGroup Q] [Module R Q] (n : ℕ)
    (f : Q →ₗ[R] (⋀[R]^n M ⊗[R] N))
    (hf : ∀ q, LinearMap.rTensor N (koszulDGDifferential φ) (koszulChainEmbed R M N n (f q)) = 0) :
    (ModuleCat.ofHom f ≫ (koszulXIso φ N n).inv) ≫
      (koszulModuleComplex φ N).d n ((ComplexShape.down ℕ).next n) = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply, koszul_d_next_eq_zero_iff]
    exact hf q

/-- Lifting a linear map into `⋀[R]^n M ⊗[R] N` whose image is killed by `koszulDGDifferential φ`
to `(koszulModuleComplex φ N).cycles n`. -/
def koszulLiftCycles (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N]
    {Q : Type (max u v w)} [AddCommGroup Q] [Module R Q] (n : ℕ)
    (f : Q →ₗ[R] (⋀[R]^n M ⊗[R] N))
    (hf : ∀ q, LinearMap.rTensor N (koszulDGDifferential φ) (koszulChainEmbed R M N n (f q)) = 0) :
    Q →ₗ[R] (koszulModuleComplex φ N).cycles n :=
  ((koszulModuleComplex φ N).liftCycles (ModuleCat.ofHom f ≫ (koszulXIso φ N n).inv)
    ((ComplexShape.down ℕ).next n) rfl (koszulLiftCycles_zero φ n f hf)).hom

private theorem koszulICycles_koszulLiftCycles (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N]
    {Q : Type (max u v w)} [AddCommGroup Q] [Module R Q] (n : ℕ)
    (f : Q →ₗ[R] (⋀[R]^n M ⊗[R] N))
    (hf : ∀ q, LinearMap.rTensor N (koszulDGDifferential φ) (koszulChainEmbed R M N n (f q)) = 0)
    (q : Q) :
    koszulICycles φ n (koszulLiftCycles φ n f hf q) = f q := by
  have h := congrArg (fun g ↦ (g ≫ (koszulXIso φ N n).hom).hom q)
    ((koszulModuleComplex φ N).liftCycles_i (ModuleCat.ofHom f ≫ (koszulXIso φ N n).inv)
      ((ComplexShape.down ℕ).next n) rfl (koszulLiftCycles_zero φ n f hf))
  simpa only [koszulICycles, koszulLiftCycles, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] using h

/-- Under `iCycles`, `koszulLiftCycles` recovers the lifted map `f`. -/
@[simp, grind =]
theorem iCycles_koszulLiftCycles (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N]
    {Q : Type (max u v w)} [AddCommGroup Q] [Module R Q] (n : ℕ)
    (f : Q →ₗ[R] (⋀[R]^n M ⊗[R] N))
    (hf : ∀ q, LinearMap.rTensor N (koszulDGDifferential φ) (koszulChainEmbed R M N n (f q)) = 0)
    (q : Q) :
    ((koszulModuleComplex φ N).iCycles n).hom (koszulLiftCycles φ n f hf q) = f q :=
  koszulICycles_koszulLiftCycles φ n f hf q

/-- A cycle in `koszulModuleComplex φ N` whose image under `iCycles` lies in the image of
`koszulModuleDifferential φ N n` vanishes in homology. -/
theorem homologyπ_eq_zero_of_iCycles_eq_koszulModuleDifferential (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ)
    {z : (koszulModuleComplex φ N).cycles n} {w : ⋀[R]^(n + 1) M ⊗[R] N}
    (hw : koszulModuleDifferential φ N n w = ((koszulModuleComplex φ N).iCycles n).hom z) :
    ((koszulModuleComplex φ N).homologyπ n).hom z = 0 := by
  let wX : (koszulModuleComplex φ N).X (n + 1) := (koszulXIso φ N (n + 1)).inv.hom w
  have hz : z = ((koszulModuleComplex φ N).toCycles (n + 1) n).hom wX := by
    apply cycles_ext_of_koszulICycles φ n
    have hti := congrArg (fun g ↦ (g ≫ (koszulXIso φ N n).hom).hom wX)
      ((koszulModuleComplex φ N).toCycles_i (n + 1) n)
    simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply] at hti
    rw [koszulXIso_d_apply] at hti
    have hwX : (koszulXIso φ N (n + 1)).hom.hom wX = w := rfl
    exact hw.symm.trans (hwX ▸ hti).symm
  rw [hz]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using congrArg (fun g ↦ g.hom wX)
    ((koszulModuleComplex φ N).toCycles_comp_homologyπ (n + 1) n)

private def koszulToCyc (φ : Module.Dual R M) {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ) :
    LinearMap.ker ((koszulModuleComplex φ N).sc n).g.hom →ₗ[R]
      (koszulModuleComplex φ N).cycles n :=
  ((eqToIso ((koszulModuleComplex φ N).sc n).moduleCatLeftHomologyData_K.symm).hom ≫
    ((koszulModuleComplex φ N).sc n).moduleCatCyclesIso.inv).hom

private def koszulFromH (φ : Module.Dual R M) {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ) :
    (koszulModuleComplex φ N).homology n →ₗ[R]
      (LinearMap.ker ((koszulModuleComplex φ N).sc n).g.hom ⧸
        LinearMap.range ((koszulModuleComplex φ N).sc n).moduleCatToCycles) :=
  (((koszulModuleComplex φ N).sc n).moduleCatHomologyIso.hom ≫
    (eqToIso ((koszulModuleComplex φ N).sc n).moduleCatLeftHomologyData_H).hom).hom

/-- Universal descent from `(koszulModuleComplex φ N).cycles n` to
`(koszulModuleComplex φ N).homology n`, valid for any target `R`-module `Q` in any universe. -/
def koszulDescHomology (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N]
    {Q : Type w₃} [AddCommGroup Q] [Module R Q] (n : ℕ)
    (f : (koszulModuleComplex φ N).cycles n →ₗ[R] Q)
    (hf : ∀ (z : (koszulModuleComplex φ N).cycles n) (w : ⋀[R]^(n + 1) M ⊗[R] N),
      koszulModuleDifferential φ N n w = ((koszulModuleComplex φ N).iCycles n).hom z → f z = 0) :
    (koszulModuleComplex φ N).homology n →ₗ[R] Q :=
  Submodule.liftQ (LinearMap.range ((koszulModuleComplex φ N).sc n).moduleCatToCycles)
      (f ∘ₗ koszulToCyc φ n) (fun c ⟨w, hw⟩ ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        let S := (koszulModuleComplex φ N).sc n
        have hi : koszulICycles φ n (koszulToCyc φ n c) = (koszulXIso φ N n).hom.hom c.1 := by
          let kIso := eqToIso S.moduleCatLeftHomologyData_K.symm
          change (koszulXIso φ N n).hom.hom
              (S.iCycles.hom (S.moduleCatCyclesIso.inv.hom (kIso.hom.hom c))) = _
          rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply S (kIso.hom.hom c)]; rfl
        have hgen : ∀ (i : ℕ), i = n + 1 → ∀ (w₀ : (koszulModuleComplex φ N).X i),
            ((koszulModuleComplex φ N).d i n).hom w₀ = c.1 →
            ∃ w' : ⋀[R]^(n + 1) M ⊗[R] N,
              koszulModuleDifferential φ N n w' = (koszulXIso φ N n).hom.hom c.1 := by
          rintro _ rfl w₀ hw₀
          exact ⟨(koszulXIso φ N (n + 1)).hom.hom w₀, by rw [← koszulXIso_d_apply φ n w₀, hw₀]⟩
        obtain ⟨w', hw'⟩ := hgen _ ((ComplexShape.down ℕ).prev_eq' (by simp [ComplexShape.down])) w
          (congrArg Subtype.val hw)
        exact hf (koszulToCyc φ n c) w' (hw'.trans hi.symm)) ∘ₗ
    koszulFromH φ n

/-- Evaluation of `koszulDescHomology` on homology classes `homologyπ n`. -/
@[simp, grind =]
theorem koszulDescHomology_homologyπ (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N]
    {Q : Type w₃} [AddCommGroup Q] [Module R Q] (n : ℕ)
    (f : (koszulModuleComplex φ N).cycles n →ₗ[R] Q)
    (hf : ∀ (z : (koszulModuleComplex φ N).cycles n) (w : ⋀[R]^(n + 1) M ⊗[R] N),
      koszulModuleDifferential φ N n w = ((koszulModuleComplex φ N).iCycles n).hom z → f z = 0)
    (z : (koszulModuleComplex φ N).cycles n) :
    koszulDescHomology φ n f hf (((koszulModuleComplex φ N).homologyπ n).hom z) = f z := by
  let S := (koszulModuleComplex φ N).sc n
  dsimp only [koszulDescHomology]; rw [LinearMap.comp_apply]
  let c : LinearMap.ker S.g.hom :=
    (S.moduleCatCyclesIso.hom ≫ (eqToIso S.moduleCatLeftHomologyData_K.symm).inv).hom z
  have hπ : koszulFromH φ n (((koszulModuleComplex φ N).homologyπ n).hom z) =
      Submodule.Quotient.mk c := ShortComplex.π_moduleCatCyclesIso_hom_apply S z
  rw [hπ, Submodule.liftQ_apply, LinearMap.comp_apply]
  have hinv : koszulToCyc φ n c = z := by
    let zS : S.cycles := z
    have hcomp : (S.moduleCatCyclesIso.hom ≫ (eqToIso S.moduleCatLeftHomologyData_K.symm).inv) ≫
        ((eqToIso S.moduleCatLeftHomologyData_K.symm).hom ≫ S.moduleCatCyclesIso.inv) =
        𝟙 S.cycles := by rw [Category.assoc, Iso.inv_hom_id_assoc, S.moduleCatCyclesIso.hom_inv_id]
    have h := congrArg (fun g ↦ g.hom zS) hcomp
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
    exact h
  rw [hinv]

/-- Cycle-level external wedge-tensor pairing
`Z_p(φ; N₁) ⊗[R] Z_q(φ; N₂) →ₗ[R] Z_{p+q}(φ; N₁ ⊗[R] N₂)`. -/
def koszulCyclesWedge (φ : Module.Dual R M)
    (N₁ : Type w₁) [AddCommGroup N₁] [Module R N₁]
    (N₂ : Type w₂) [AddCommGroup N₂] [Module R N₂] (p q : ℕ) :
    (koszulModuleComplex φ N₁).cycles p ⊗[R] (koszulModuleComplex φ N₂).cycles q →ₗ[R]
      (koszulModuleComplex φ (N₁ ⊗[R] N₂)).cycles (p + q) :=
  koszulLiftCycles φ (p + q)
    (koszulModuleWedge R M N₁ N₂ p q ∘ₗ
      TensorProduct.map (koszulICycles φ p) (koszulICycles φ q))
    fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul z₁ z₂ =>
        rw [LinearMap.comp_apply, TensorProduct.map_tmul, koszulChainEmbed_koszulModuleWedge,
          koszulDGDifferential_extAlgTensorMul_embed,
          koszulICycles_koszulDGDifferential_eq_zero φ p z₁,
          koszulICycles_koszulDGDifferential_eq_zero φ q z₂,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
      | add a b iha ihb => simp only [map_add, iha, ihb, add_zero]

private theorem koszulICycles_koszulCyclesWedge (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (z₁ : (koszulModuleComplex φ N₁).cycles p) (z₂ : (koszulModuleComplex φ N₂).cycles q) :
    koszulICycles φ (p + q) (koszulCyclesWedge φ N₁ N₂ p q (z₁ ⊗ₜ[R] z₂)) =
      koszulModuleWedge R M N₁ N₂ p q (koszulICycles φ p z₁ ⊗ₜ[R] koszulICycles φ q z₂) :=
  koszulICycles_koszulLiftCycles φ (p + q) _ _ (z₁ ⊗ₜ[R] z₂)

/-- Under `iCycles`, `koszulCyclesWedge` acts by `koszulModuleWedge`. -/
@[simp, grind =]
theorem iCycles_koszulCyclesWedge (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (z₁ : (koszulModuleComplex φ N₁).cycles p) (z₂ : (koszulModuleComplex φ N₂).cycles q) :
    ((koszulModuleComplex φ (N₁ ⊗[R] N₂)).iCycles (p + q)).hom
        (koszulCyclesWedge φ N₁ N₂ p q (z₁ ⊗ₜ[R] z₂)) =
      koszulModuleWedge R M N₁ N₂ p q
        (((koszulModuleComplex φ N₁).iCycles p).hom z₁ ⊗ₜ[R]
          ((koszulModuleComplex φ N₂).iCycles q).hom z₂) :=
  koszulICycles_koszulCyclesWedge φ z₁ z₂

private theorem homologyπ_koszulCyclesWedge_eq_zero_of_left_boundary (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (z₁ : (koszulModuleComplex φ N₁).cycles p) (z₂ : (koszulModuleComplex φ N₂).cycles q)
    {u' : ⋀[R]^(p + 1) M ⊗[R] N₁}
    (hu' : koszulModuleDifferential φ N₁ p u' = koszulICycles φ p z₁) :
    ((koszulModuleComplex φ (N₁ ⊗[R] N₂)).homologyπ (p + q)).hom
        (koszulCyclesWedge φ N₁ N₂ p q (z₁ ⊗ₜ[R] z₂)) = 0 := by
  let eCast : ⋀[R]^((p + 1) + q) M ⊗[R] (N₁ ⊗[R] N₂) ≃ₗ[R]
      ⋀[R]^(p + q + 1) M ⊗[R] (N₁ ⊗[R] N₂) :=
    (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[R]^k M) (by omega))).rTensor (N₁ ⊗[R] N₂)
  refine homologyπ_eq_zero_of_iCycles_eq_koszulModuleDifferential φ (p + q)
    (w := eCast (koszulModuleWedge R M N₁ N₂ (p + 1) q (u' ⊗ₜ[R] koszulICycles φ q z₂))) ?_
  apply koszulChainEmbed_injective (p + q)
  have hcast : ∀ z : ⋀[R]^((p + 1) + q) M ⊗[R] (N₁ ⊗[R] N₂),
      koszulChainEmbed R M (N₁ ⊗[R] N₂) (p + q + 1) (eCast z) =
        koszulChainEmbed R M (N₁ ⊗[R] N₂) ((p + 1) + q) z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul ω y => rfl
    | add a b iha ihb => simp only [map_add, iha, ihb]
  change koszulChainEmbed R M (N₁ ⊗[R] N₂) (p + q)
      (koszulModuleDifferential φ (N₁ ⊗[R] N₂) (p + q) _) =
    koszulChainEmbed R M (N₁ ⊗[R] N₂) (p + q)
      (koszulICycles φ (p + q) (koszulCyclesWedge φ N₁ N₂ p q (z₁ ⊗ₜ[R] z₂)))
  rw [koszulICycles_koszulCyclesWedge, koszulChainEmbed_koszulModuleDifferential, hcast,
    koszulChainEmbed_koszulModuleWedge, koszulDGDifferential_extAlgTensorMul_embed,
    koszulICycles_koszulDGDifferential_eq_zero φ q z₂, TensorProduct.tmul_zero, map_zero,
    smul_zero, add_zero, ← koszulChainEmbed_koszulModuleDifferential, hu',
    koszulChainEmbed_koszulModuleWedge]

private theorem homologyπ_koszulCyclesWedge_eq_zero_of_right_boundary (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (z₁ : (koszulModuleComplex φ N₁).cycles p) (z₂ : (koszulModuleComplex φ N₂).cycles q)
    {v' : ⋀[R]^(q + 1) M ⊗[R] N₂}
    (hv' : koszulModuleDifferential φ N₂ q v' = koszulICycles φ q z₂) :
    ((koszulModuleComplex φ (N₁ ⊗[R] N₂)).homologyπ (p + q)).hom
        (koszulCyclesWedge φ N₁ N₂ p q (z₁ ⊗ₜ[R] z₂)) = 0 := by
  refine homologyπ_eq_zero_of_iCycles_eq_koszulModuleDifferential φ (p + q)
    (w := (-1 : R) ^ p • koszulModuleWedge R M N₁ N₂ p (q + 1) (koszulICycles φ p z₁ ⊗ₜ[R] v')) ?_
  apply koszulChainEmbed_injective (p + q)
  change koszulChainEmbed R M (N₁ ⊗[R] N₂) (p + q)
      (koszulModuleDifferential φ (N₁ ⊗[R] N₂) (p + q) _) =
    koszulChainEmbed R M (N₁ ⊗[R] N₂) (p + q)
      (koszulICycles φ (p + q) (koszulCyclesWedge φ N₁ N₂ p q (z₁ ⊗ₜ[R] z₂)))
  rw [koszulICycles_koszulCyclesWedge, map_smul, map_smul,
    koszulChainEmbed_koszulModuleDifferential]
  have hwedge : koszulChainEmbed R M (N₁ ⊗[R] N₂) (p + q + 1)
        (koszulModuleWedge R M N₁ N₂ p (q + 1) (koszulICycles φ p z₁ ⊗ₜ[R] v')) =
      extAlgTensorMul R M N₁ N₂
        (koszulChainEmbed R M N₁ p (koszulICycles φ p z₁) ⊗ₜ[R]
          koszulChainEmbed R M N₂ (q + 1) v') :=
    koszulChainEmbed_koszulModuleWedge (koszulICycles φ p z₁) v'
  rw [hwedge, koszulDGDifferential_extAlgTensorMul_embed,
    koszulICycles_koszulDGDifferential_eq_zero φ p z₁, TensorProduct.zero_tmul, map_zero,
    zero_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    ← koszulChainEmbed_koszulModuleDifferential, hv', koszulChainEmbed_koszulModuleWedge]

private def koszulCyclesToHomologyExtProd (φ : Module.Dual R M)
    (N₁ : Type w₁) [AddCommGroup N₁] [Module R N₁]
    (N₂ : Type w₂) [AddCommGroup N₂] [Module R N₂] (p q : ℕ) :
    (koszulModuleComplex φ N₁).cycles p →ₗ[R]
      (koszulModuleComplex φ N₂).homology q →ₗ[R]
        (koszulModuleComplex φ (N₁ ⊗[R] N₂)).homology (p + q) where
  toFun z₁ :=
    koszulDescHomology φ q
      (((koszulModuleComplex φ (N₁ ⊗[R] N₂)).homologyπ (p + q)).hom ∘ₗ
        TensorProduct.curry (koszulCyclesWedge φ N₁ N₂ p q) z₁)
      fun z₂ _ hv' ↦ by
        rw [LinearMap.comp_apply, TensorProduct.curry_apply]
        exact homologyπ_koszulCyclesWedge_eq_zero_of_right_boundary φ z₁ z₂ hv'
  map_add' z₁ z₁' := LinearMap.ext fun y ↦ by
    obtain ⟨z₂, rfl⟩ := homologyπ_surjective φ q y
    rw [LinearMap.add_apply, koszulDescHomology_homologyπ, koszulDescHomology_homologyπ,
      koszulDescHomology_homologyπ]
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply, TensorProduct.curry_apply]
  map_smul' r z₁ := LinearMap.ext fun y ↦ by
    obtain ⟨z₂, rfl⟩ := homologyπ_surjective φ q y
    rw [LinearMap.smul_apply, RingHom.id_apply, koszulDescHomology_homologyπ,
      koszulDescHomology_homologyπ]
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, TensorProduct.curry_apply]

/-- **External product on Koszul homology with module coefficients**: an `R`-linear pairing
`H_p(φ; N₁) ⊗[R] H_q(φ; N₂) →ₗ[R] H_{p+q}(φ; N₁ ⊗[R] N₂)` induced by the exterior wedge product
and tensor product of coefficients. -/
def koszulHomologyExtProd (φ : Module.Dual R M)
    (N₁ : Type w₁) [AddCommGroup N₁] [Module R N₁]
    (N₂ : Type w₂) [AddCommGroup N₂] [Module R N₂] (p q : ℕ) :
    (koszulModuleComplex φ N₁).homology p ⊗[R] (koszulModuleComplex φ N₂).homology q →ₗ[R]
      (koszulModuleComplex φ (N₁ ⊗[R] N₂)).homology (p + q) :=
  TensorProduct.lift <|
    koszulDescHomology φ p (koszulCyclesToHomologyExtProd φ N₁ N₂ p q) fun z₁ _ hu' ↦
      LinearMap.ext fun y ↦ by
        obtain ⟨z₂, rfl⟩ := homologyπ_surjective φ q y
        dsimp only [koszulCyclesToHomologyExtProd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply]
        rw [koszulDescHomology_homologyπ]
        exact homologyπ_koszulCyclesWedge_eq_zero_of_left_boundary φ z₁ z₂ hu'

/-- On homology classes of cycles, `koszulHomologyExtProd` acts via `koszulCyclesWedge`. -/
@[simp, grind =]
theorem koszulHomologyExtProd_homologyπ (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] {p q : ℕ}
    (z₁ : (koszulModuleComplex φ N₁).cycles p) (z₂ : (koszulModuleComplex φ N₂).cycles q) :
    koszulHomologyExtProd φ N₁ N₂ p q
        (((koszulModuleComplex φ N₁).homologyπ p).hom z₁ ⊗ₜ[R]
          ((koszulModuleComplex φ N₂).homologyπ q).hom z₂) =
      ((koszulModuleComplex φ (N₁ ⊗[R] N₂)).homologyπ (p + q)).hom
        (koszulCyclesWedge φ N₁ N₂ p q (z₁ ⊗ₜ[R] z₂)) := by
  rw [koszulHomologyExtProd, TensorProduct.lift.tmul, koszulDescHomology_homologyπ]
  dsimp only [koszulCyclesToHomologyExtProd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [koszulDescHomology_homologyπ]
  rfl

private theorem homologyMap_homologyπ_mapRight (φ : Module.Dual R M)
    {N N' : Type w} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (n : ℕ) (z : (koszulModuleComplex φ N).cycles n) :
    (HomologicalComplex.homologyMap (koszulModuleComplex.mapRight φ f) n).hom
        (((koszulModuleComplex φ N).homologyπ n).hom z) =
      ((koszulModuleComplex φ N').homologyπ n).hom
        ((HomologicalComplex.cyclesMap (koszulModuleComplex.mapRight φ f) n).hom z) := by
  have h := congrArg (fun g ↦ g.hom z)
    (HomologicalComplex.homologyπ_naturality (koszulModuleComplex.mapRight φ f) n)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h

private theorem koszulICycles_cyclesMap_mapRight (φ : Module.Dual R M)
    {N N' : Type w} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (n : ℕ) (z : (koszulModuleComplex φ N).cycles n) :
    koszulICycles φ n
        ((HomologicalComplex.cyclesMap (koszulModuleComplex.mapRight φ f) n).hom z) =
      LinearMap.lTensor (⋀[R]^n M) f (koszulICycles φ n z) := by
  have h := congrArg (fun g ↦ (g ≫ (koszulXIso φ N' n).hom).hom z)
    (HomologicalComplex.cyclesMap_i (koszulModuleComplex.mapRight φ f) n)
  rw [Category.assoc, Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply] at h
  refine h.trans ?_
  have hf : ((koszulModuleComplex.mapRight φ f).f n ≫ (koszulXIso φ N' n).hom).hom
      (((koszulModuleComplex φ N).iCycles n).hom z) =
      LinearMap.lTensor (⋀[R]^n M) f (koszulICycles φ n z) := by
    rw [koszulModuleComplex.mapRight_f]
    rfl
  exact hf

/-- **Naturality of `koszulHomologyExtProd`** in both coefficient modules `N₁` and `N₂`. -/
theorem koszulHomologyExtProd_naturality (φ : Module.Dual R M)
    {N₁ N₁' : Type w₁} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₁'] [Module R N₁']
    {N₂ N₂' : Type w₂} [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₂'] [Module R N₂']
    (f₁ : N₁ →ₗ[R] N₁') (f₂ : N₂ →ₗ[R] N₂') (p q : ℕ) :
    (HomologicalComplex.homologyMap
        (koszulModuleComplex.mapRight φ (TensorProduct.map f₁ f₂)) (p + q)).hom ∘ₗ
        koszulHomologyExtProd φ N₁ N₂ p q =
      koszulHomologyExtProd φ N₁' N₂' p q ∘ₗ
        TensorProduct.map
          (HomologicalComplex.homologyMap (koszulModuleComplex.mapRight φ f₁) p).hom
          (HomologicalComplex.homologyMap (koszulModuleComplex.mapRight φ f₂) q).hom := by
  apply TensorProduct.ext'
  intro x y
  obtain ⟨z₁, rfl⟩ := homologyπ_surjective φ p x
  obtain ⟨z₂, rfl⟩ := homologyπ_surjective φ q y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, koszulHomologyExtProd_homologyπ,
    homologyMap_homologyπ_mapRight]
  congr 1
  apply cycles_ext_of_koszulICycles φ (p + q)
  rw [koszulICycles_cyclesMap_mapRight, koszulICycles_koszulCyclesWedge,
    koszulICycles_koszulCyclesWedge, koszulICycles_cyclesMap_mapRight,
    koszulICycles_cyclesMap_mapRight]
  generalize koszulICycles φ p z₁ = u₁; generalize koszulICycles φ q z₂ = u₂
  induction u₁ using TensorProduct.inductionOn with
  | tmul ω₁ n₁ =>
    induction u₂ using TensorProduct.inductionOn with
    | tmul ω₂ n₂ =>
      simp only [koszulModuleWedge_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    | add a b iha ihb => simp only [TensorProduct.tmul_add, map_add, iha, ihb]
  | add a b iha ihb => simp only [TensorProduct.add_tmul, map_add, iha, ihb]

private theorem eqToHom_homologyπ (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] {a b : ℕ} (hab : b = a)
    (c : (koszulModuleComplex φ N).cycles b) :
    (eqToHom (congrArg (fun k ↦ (koszulModuleComplex φ N).homology k) hab)).hom
        (((koszulModuleComplex φ N).homologyπ b).hom c) =
      ((koszulModuleComplex φ N).homologyπ a).hom
        ((eqToHom (congrArg (fun k ↦ (koszulModuleComplex φ N).cycles k) hab)).hom c) := by
  subst hab; simp

private theorem koszulChainEmbed_koszulICycles_eqToHom (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] {a b : ℕ} (hab : b = a)
    (c : (koszulModuleComplex φ N).cycles b) :
    koszulChainEmbed R M N a
        (koszulICycles φ a
          ((eqToHom (congrArg (fun k ↦ (koszulModuleComplex φ N).cycles k) hab)).hom c)) =
      koszulChainEmbed R M N b (koszulICycles φ b c) := by
  subst hab; simp

/-- **Graded-commutativity of `koszulHomologyExtProd`**: swapping the two factors introduces the
Koszul sign `(-1) ^ (p * q)`. -/
theorem koszulHomologyExtProd_comm (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂] (p q : ℕ)
    (x : (koszulModuleComplex φ N₁).homology p) (y : (koszulModuleComplex φ N₂).homology q) :
    (HomologicalComplex.homologyMap
        (koszulModuleComplex.mapRight φ (TensorProduct.comm R N₁ N₂).toLinearMap) (p + q)).hom
        (koszulHomologyExtProd φ N₁ N₂ p q (x ⊗ₜ[R] y)) =
      (-1 : R) ^ (p * q) •
        (eqToHom (congrArg (fun k ↦ (koszulModuleComplex φ (N₂ ⊗[R] N₁)).homology k)
          (add_comm q p))).hom
          (koszulHomologyExtProd φ N₂ N₁ q p (y ⊗ₜ[R] x)) := by
  obtain ⟨z₁, rfl⟩ := homologyπ_surjective φ p x
  obtain ⟨z₂, rfl⟩ := homologyπ_surjective φ q y
  rw [koszulHomologyExtProd_homologyπ, koszulHomologyExtProd_homologyπ,
    homologyMap_homologyπ_mapRight, eqToHom_homologyπ φ (add_comm q p), ← map_smul]
  congr 1
  apply cycles_ext_of_koszulICycles φ (p + q)
  apply koszulChainEmbed_injective (p + q)
  rw [map_smul, map_smul, koszulChainEmbed_koszulICycles_eqToHom φ (add_comm q p),
    koszulICycles_cyclesMap_mapRight, koszulICycles_koszulCyclesWedge,
    koszulICycles_koszulCyclesWedge]
  generalize koszulICycles φ p z₁ = u₁; generalize koszulICycles φ q z₂ = u₂
  induction u₁ using TensorProduct.inductionOn with
  | tmul ω₁ n₁ =>
    induction u₂ using TensorProduct.inductionOn with
    | tmul ω₂ n₂ =>
      simp only [koszulModuleWedge_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, koszulChainEmbed_tmul, exteriorPower.coe_wedge]
      have hω₁ : (ω₁ : _root_.ExteriorAlgebra R M) ∈ koszulGrading R M (-(p : ℤ)) :=
        (koszulGrading_neg_natCast (R := R) (M := M) p).symm ▸ ω₁.2
      have hω₂ : (ω₂ : _root_.ExteriorAlgebra R M) ∈ koszulGrading R M (-(q : ℤ)) :=
        (koszulGrading_neg_natCast (R := R) (M := M) q).symm ▸ ω₂.2
      have hcomm := (isStrictlyGradedCommutative_koszulGrading R M).mul_comm_of_mem hω₁ hω₂
      rw [neg_mul_neg, ← Nat.cast_mul, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
        Int.cast_negOnePow_natCast R (p * q)] at hcomm
      rw [hcomm, TensorProduct.smul_tmul']
    | add a b iha ihb =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, smul_add, iha, ihb]
  | add a b iha ihb =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, smul_add, iha, ihb]

/-- **Associativity of `koszulHomologyExtProd`** under `TensorProduct.assoc`. -/
theorem koszulHomologyExtProd_assoc (φ : Module.Dual R M)
    {N₁ : Type w₁} [AddCommGroup N₁] [Module R N₁]
    {N₂ : Type w₂} [AddCommGroup N₂] [Module R N₂]
    {N₃ : Type w₃} [AddCommGroup N₃] [Module R N₃] (p q r : ℕ)
    (x : (koszulModuleComplex φ N₁).homology p)
    (y : (koszulModuleComplex φ N₂).homology q)
    (z : (koszulModuleComplex φ N₃).homology r) :
    (HomologicalComplex.homologyMap
        (koszulModuleComplex.mapRight φ (TensorProduct.assoc R N₁ N₂ N₃).toLinearMap)
        (p + q + r)).hom
        (koszulHomologyExtProd φ (N₁ ⊗[R] N₂) N₃ (p + q) r
          (koszulHomologyExtProd φ N₁ N₂ p q (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      (eqToHom (congrArg (fun k ↦ (koszulModuleComplex φ (N₁ ⊗[R] (N₂ ⊗[R] N₃))).homology k)
          (add_assoc p q r).symm)).hom
        (koszulHomologyExtProd φ N₁ (N₂ ⊗[R] N₃) p (q + r)
          (x ⊗ₜ[R] koszulHomologyExtProd φ N₂ N₃ q r (y ⊗ₜ[R] z))) := by
  obtain ⟨z₁, rfl⟩ := homologyπ_surjective φ p x
  obtain ⟨z₂, rfl⟩ := homologyπ_surjective φ q y
  obtain ⟨z₃, rfl⟩ := homologyπ_surjective φ r z
  simp only [koszulHomologyExtProd_homologyπ, homologyMap_homologyπ_mapRight]
  rw [eqToHom_homologyπ φ (add_assoc p q r).symm]
  congr 1
  apply cycles_ext_of_koszulICycles φ (p + q + r)
  apply koszulChainEmbed_injective (p + q + r)
  rw [koszulICycles_cyclesMap_mapRight, koszulICycles_koszulCyclesWedge,
    koszulICycles_koszulCyclesWedge,
    koszulChainEmbed_koszulICycles_eqToHom φ (add_assoc p q r).symm,
    koszulICycles_koszulCyclesWedge, koszulICycles_koszulCyclesWedge]
  generalize koszulICycles φ p z₁ = u₁; generalize koszulICycles φ q z₂ = u₂
  generalize koszulICycles φ r z₃ = u₃
  induction u₁ using TensorProduct.inductionOn with
  | tmul ω₁ n₁ =>
    induction u₂ using TensorProduct.inductionOn with
    | tmul ω₂ n₂ =>
      induction u₃ using TensorProduct.inductionOn with
      | tmul ω₃ n₃ =>
        simp only [koszulModuleWedge_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.assoc_tmul, koszulChainEmbed_tmul, exteriorPower.coe_wedge, mul_assoc]
      | add a b iha ihb => simp only [TensorProduct.tmul_add, map_add, iha, ihb]
    | add a b iha ihb =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, iha, ihb]
  | add a b iha ihb => simp only [TensorProduct.add_tmul, map_add, iha, ihb]

end ExternalProduct

end TauCeti

end
