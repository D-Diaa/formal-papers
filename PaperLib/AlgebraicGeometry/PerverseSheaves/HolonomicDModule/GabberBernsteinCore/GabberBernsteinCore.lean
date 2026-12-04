module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.HolonomicBiduality
public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.KashiwaraMalgrange
public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.PoissonInvolutivity

import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Gabber–Bernstein Core Synthesis: Involutivity, Holonomic Duality, and $V$-Filtrations

This module synthesizes the paper-independent pillars developed in `GabberBernsteinCore/` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Functoriality and nontriviality of `holonomicDual`**:
  `PaperLib.WeylAlgebra.holonomicDualEquivOfEquiv` (with `@[simp]` evaluation and functoriality
  lemmas) and `PaperLib.WeylAlgebra.holonomicDual_nontrivial_of_nontrivial`.
- **Roos–Bernstein holonomicity and dual preservation**:
  `PaperLib.WeylAlgebra.weylGrade_eq_card_iff_isHolonomic`,
  `PaperLib.WeylAlgebra.supportDim_holonomicDual_eq`,
  `PaperLib.WeylAlgebra.weylGrade_holonomicDual_eq`, and
  `PaperLib.WeylAlgebra.isHolonomic_iff_holonomicDual_and_bidual`.
- **Unified Gabber–Bernstein duality synthesis**:
  `PaperLib.WeylAlgebra.gabber_bernstein_duality_summary` uniting exact global dimension
  `glDim(W_σ(K)) = |σ|`, Gabber's Poisson coisotropicity of order and Bernstein characteristic
  ideals, the Roos–Bernstein grade inequality and dimension identity, and Bernstein's purity,
  holonomicity of `𝔻(M)`, and reflexive biduality.
- **Kashiwara–Malgrange and coisotropic synthesis on the Malgrange graph**:
  `PaperLib.WeylAlgebra.isCoisotropicIdeal_characteristicIdeal_malgrangeCyclic`.
-/

public section

open WeylAlgebra CategoryTheory Algebra.Filtration
open scoped DirectSum Polynomial

namespace PaperLib.WeylAlgebra

/-! ### 1. Functoriality and Nontriviality of Holonomic Duality -/

section Functoriality

universe u

variable {K σ M N P : Type u} [Field K] [Fintype σ]
  [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
  [AddCommGroup M] [Module (WeylAlgebra K σ) M]
  [AddCommGroup N] [Module (WeylAlgebra K σ) N]
  [AddCommGroup P] [Module (WeylAlgebra K σ) P]

/-- Contravariant `WeylAlgebra K σ`-linear isomorphism `𝔻(N) ≃ₗ 𝔻(M)` induced by an isomorphism
`M ≃ₗ[WeylAlgebra K σ] N`. -/
@[expose] noncomputable def holonomicDualEquivOfEquiv (e : M ≃ₗ[WeylAlgebra K σ] N) :
    holonomicDual K σ N ≃ₗ[WeylAlgebra K σ] holonomicDual K σ M where
  toFun := WeylExt.precompLinearMap e.toLinearMap (Fintype.card σ)
  invFun := WeylExt.precompLinearMap e.symm.toLinearMap (Fintype.card σ)
  left_inv α := WeylExt.ext <| by
    change (Abelian.Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp
      ((Abelian.Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp α.val (zero_add _))
      (zero_add _) = α.val
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add _)]
    simp only [Abelian.Ext.mk₀_comp_mk₀]
    have hid : (ModuleCat.ofHom e.symm.toLinearMap ≫ ModuleCat.ofHom e.toLinearMap) = 𝟙 _ :=
      ModuleCat.hom_ext <| LinearMap.ext fun x ↦ e.apply_symm_apply x
    rw [hid, Abelian.Ext.mk₀_id_comp]
  right_inv α := WeylExt.ext <| by
    change (Abelian.Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp
      ((Abelian.Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp α.val (zero_add _))
      (zero_add _) = α.val
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add _)]
    simp only [Abelian.Ext.mk₀_comp_mk₀]
    have hid : (ModuleCat.ofHom e.toLinearMap ≫ ModuleCat.ofHom e.symm.toLinearMap) = 𝟙 _ :=
      ModuleCat.hom_ext <| LinearMap.ext fun x ↦ e.symm_apply_apply x
    rw [hid, Abelian.Ext.mk₀_id_comp]
  map_add' x y := map_add _ x y
  map_smul' w x := map_smul _ w x

@[simp] theorem holonomicDualEquivOfEquiv_apply (e : M ≃ₗ[WeylAlgebra K σ] N)
    (α : holonomicDual K σ N) :
    holonomicDualEquivOfEquiv e α =
      WeylExt.precompLinearMap e.toLinearMap (Fintype.card σ) α := rfl

@[simp] theorem holonomicDualEquivOfEquiv_symm_apply (e : M ≃ₗ[WeylAlgebra K σ] N)
    (α : holonomicDual K σ M) :
    (holonomicDualEquivOfEquiv e).symm α =
      WeylExt.precompLinearMap e.symm.toLinearMap (Fintype.card σ) α := rfl

@[simp] theorem holonomicDualEquivOfEquiv_refl :
    holonomicDualEquivOfEquiv (LinearEquiv.refl (WeylAlgebra K σ) M) =
      LinearEquiv.refl (WeylAlgebra K σ) (holonomicDual K σ M) := by
  ext α
  change (Abelian.Ext.mk₀ (𝟙 _)).comp α.val (zero_add _) = α.val
  rw [Abelian.Ext.mk₀_id_comp]

theorem holonomicDualEquivOfEquiv_trans (e₁ : M ≃ₗ[WeylAlgebra K σ] N)
    (e₂ : N ≃ₗ[WeylAlgebra K σ] P) :
    holonomicDualEquivOfEquiv (e₁.trans e₂) =
      (holonomicDualEquivOfEquiv e₂).trans (holonomicDualEquivOfEquiv e₁) := by
  ext α
  change (Abelian.Ext.mk₀ (ModuleCat.ofHom (e₂.toLinearMap.comp e₁.toLinearMap))).comp
      α.val (zero_add _) =
    (Abelian.Ext.mk₀ (ModuleCat.ofHom e₁.toLinearMap)).comp
      ((Abelian.Ext.mk₀ (ModuleCat.ofHom e₂.toLinearMap)).comp α.val (zero_add _))
      (zero_add _)
  rw [← Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add _), Abelian.Ext.mk₀_comp_mk₀]
  rfl

/-- Every nontrivial holonomic left `WeylAlgebra K σ`-module has a nontrivial holonomic dual. -/
theorem holonomicDual_nontrivial_of_nontrivial [CharZero K]
    [Module K M] [IsScalarTower K (WeylAlgebra K σ) M]
    (hM : IsHolonomic K σ M) [Nontrivial M] :
    Nontrivial (holonomicDual K σ M) := by
  refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_
  obtain ⟨e⟩ := bidual_linearEquiv_of_isHolonomic hM
  have hzero : Limits.IsZero (ModuleCat.of (WeylAlgebra K σ) (holonomicDual K σ M)) :=
    ModuleCat.isZero_of_subsingleton _
  have hsub2 : Subsingleton (holonomicDual K σ (holonomicDual K σ M)) :=
    WeylExt.valEquiv.subsingleton_congr.mpr (TauCeti.subsingleton_ext_of_isZero_left hzero _ _)
  exact not_subsingleton M (e.toEquiv.subsingleton_congr.mpr hsub2)

end Functoriality

/-! ### 2. Exact Grade Characterization and Duality Preservation -/

section GradeAndDualCharacterization

universe u

/-- For any nontrivial finitely generated left `WeylAlgebra K σ`-module `M`, `M` is holonomic
if and only if its homological grade equals `Fintype.card σ`. -/
theorem weylGrade_eq_card_iff_isHolonomic {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Module.Finite (WeylAlgebra K σ) M] [Nontrivial M] :
    weylGrade K σ M = Fintype.card σ ↔ IsHolonomic K σ M := by
  obtain ⟨Γ, _, hΓ⟩ :=
    (exists_isGoodModuleFiltration_iff_moduleFinite (bernsteinFiltration K σ) (M := M)).mpr
      inferInstance
  obtain ⟨d, _, hdim, hsum⟩ := grade_add_supportDim_eq Γ hΓ
  constructor
  · intro hgrade
    have hd_eq : d = Fintype.card σ := by omega
    have hdim_le : Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule Γ) ≤ ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
      rw [hdim, hd_eq]
    exact isHolonomic_of_supportDim_le Γ hΓ hdim_le
  · intro hM
    have hle := supportDim_le_card_of_isHolonomic hM Γ hΓ
    have hge := card_le_supportDim_of_isGoodModuleFiltration Γ hΓ
    rw [hdim] at hle hge
    have hd_le : d ≤ Fintype.card σ := by exact_mod_cast hle
    have hd_ge : Fintype.card σ ≤ d := by exact_mod_cast hge
    omega

/-- For any nontrivial holonomic module `M` and any good Bernstein filtration `Γ'` on
`holonomicDual K σ M`, the graded support dimension of `𝔻(M)` equals `Fintype.card σ`. -/
theorem supportDim_holonomicDual_eq {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) [Nontrivial M]
    (Γ' : ℕ → Submodule K (holonomicDual K σ M))
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ'
      (modulePrev Γ')]
    (hΓ' : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ') :
    Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule Γ') = ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  have hdual : IsHolonomic K σ (holonomicDual K σ M) := isHolonomic_holonomicDual_proved hM
  have _ : Nontrivial (holonomicDual K σ M) := holonomicDual_nontrivial_of_nontrivial hM
  exact le_antisymm (supportDim_le_card_of_isHolonomic hdual Γ' hΓ')
    (card_le_supportDim_of_isGoodModuleFiltration Γ' hΓ')

/-- The homological grade of the dual of any nontrivial holonomic module equals
`Fintype.card σ`. -/
theorem weylGrade_holonomicDual_eq {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) [Nontrivial M] :
    weylGrade K σ (holonomicDual K σ M) = Fintype.card σ := by
  have hdual : IsHolonomic K σ (holonomicDual K σ M) := isHolonomic_holonomicDual_proved hM
  have _ : Module.Finite (WeylAlgebra K σ) (holonomicDual K σ M) := hdual.moduleFinite
  have _ : Nontrivial (holonomicDual K σ M) := holonomicDual_nontrivial_of_nontrivial hM
  exact (weylGrade_eq_card_iff_isHolonomic).mpr hdual

/-- Self-dual characterization of holonomicity: `M` is holonomic if and only if `𝔻(M)` is
holonomic and `M` is linearly isomorphic to `𝔻(𝔻(M))`. -/
theorem isHolonomic_iff_holonomicDual_and_bidual {K σ M : Type u} [Field K] [CharZero K]
    [Fintype σ] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] :
    IsHolonomic K σ M ↔
      IsHolonomic K σ (holonomicDual K σ M) ∧
        Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M)) := by
  constructor
  · intro hM
    exact ⟨isHolonomic_holonomicDual_proved hM, bidual_linearEquiv_of_isHolonomic hM⟩
  · rintro ⟨hD, ⟨e⟩⟩
    exact (isHolonomic_holonomicDual_proved hD).of_surjective e.symm.surjective

end GradeAndDualCharacterization

/-! ### 3. Unified Gabber–Bernstein Involutivity, Global Dimension, and Duality Synthesis -/

section CoreSynthesis

universe u

/-- **Unified Gabber–Bernstein core synthesis** (proved purely under standard Lean axioms):
for any nontrivial finitely generated left `WeylAlgebra K σ`-module `M` over a field `K` of
characteristic zero with `σ` finite:
1. Both global dimensions `glDim(W_σ(K))` and `glDim(W_σ(K)ᵐᵒᵖ)` equal `|σ|`.
2. Both the order-filtration and Bernstein-filtration characteristic ideals of `M` are
   Poisson-coisotropic (`LinearMap.IsCoisotropicIdeal`).
3. `weylGrade K σ M ≤ |σ|`, and every good Bernstein filtration `Γ` satisfies the
   Roos–Bernstein identity `weylGrade + supportDim = 2 * |σ|` and Bernstein bound
   `|σ| ≤ supportDim`.
4. Whenever `M` is holonomic, `weylGrade = |σ|`, `WeylExt^j(M, W_σ(K))` vanishes for
   `j ≠ |σ|`, `𝔻(M)` is nontrivial and holonomic, and `M ≃ₗ 𝔻(𝔻(M))`. -/
theorem gabber_bernstein_duality_summary {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Module.Finite (WeylAlgebra K σ) M] [Nontrivial M] :
    (TauCeti.globalDimension.{u} (WeylAlgebra K σ) = ((Fintype.card σ : ℕ) : WithBot ℕ∞) ∧
      TauCeti.globalDimension.{u} (WeylAlgebra K σ)ᵐᵒᵖ =
        ((Fintype.card σ : ℕ) : WithBot ℕ∞)) ∧
      (LinearMap.IsCoisotropicIdeal (R := K)
          (Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_orderFiltration K σ))
          (Algebra.Filtration.characteristicIdeal (orderFiltration K σ) M) ∧
        LinearMap.IsCoisotropicIdeal (R := K)
          (Algebra.Filtration.semiclassicalBracket
            (hasCommutatorDegree_bernsteinFiltration (k := K) (σ := σ)))
          (Algebra.Filtration.characteristicIdeal (bernsteinFiltration K σ) M)) ∧
      (weylGrade K σ M ≤ Fintype.card σ ∧
        ∀ (Γ : ℕ → Submodule K M)
          [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
            (modulePrev Γ)],
          IsGoodModuleFiltration (bernsteinFiltration K σ) Γ →
            (weylGrade K σ M : WithBot ℕ∞) +
                Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
                  (AssociatedGradedModule Γ) = ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞) ∧
              ((Fintype.card σ : ℕ) : WithBot ℕ∞) ≤
                Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
                  (AssociatedGradedModule Γ)) ∧
      (IsHolonomic K σ M →
        weylGrade K σ M = Fintype.card σ ∧
          (∀ j : ℕ, j ≠ Fintype.card σ → Subsingleton (WeylExt K σ M j)) ∧
          IsHolonomic K σ (holonomicDual K σ M) ∧
          Nontrivial (holonomicDual K σ M) ∧
          Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M))) := by
  refine ⟨⟨globalDimension_eq_card K σ, globalDimension_mulOpposite_eq_card K σ⟩,
    ⟨isCoisotropicIdeal_characteristicIdeal_order_proved,
      isCoisotropicIdeal_characteristicIdeal_bernstein_proved⟩,
    ⟨roos_bernstein_grade_inequality M, fun Γ _ hΓ ↦
      ⟨weylGrade_add_supportDim_eq Γ hΓ, card_le_supportDim_of_isGoodModuleFiltration Γ hΓ⟩⟩,
    fun hM ↦ ?_⟩
  refine ⟨weylGrade_eq_card_iff_isHolonomic.mpr hM, ?_, ?_, ?_, ?_⟩
  · intro _ hj
    exact subsingleton_weylExt_of_isHolonomic_of_ne_proved hM hj
  · exact isHolonomic_holonomicDual_proved hM
  · exact holonomicDual_nontrivial_of_nontrivial hM
  · exact bidual_linearEquiv_of_isHolonomic hM

end CoreSynthesis

/-! ### 4. Kashiwara–Malgrange and Coisotropic Synthesis on the Malgrange Graph -/

section KashiwaraMalgrangeSynthesis

/-- **Malgrange graph coisotropicity and `b`-function comparison**: for any polynomial
`f : MvPolynomial σ K` over a characteristic-zero field `K` with finite `σ`, the cyclic
Malgrange graph module `MalgrangeCyclicModule K σ f` is finitely generated over
`WeylAlgebra K (σ ⊕ Unit)`, both its order-filtration and Bernstein-filtration characteristic
ideals are Poisson-coisotropic, its cyclic `V`-filtration is a good Kashiwara–Malgrange
filtration, and its indicial `b`-function divides `(-1)^{\deg b_f} b_f(-s - 1)`. -/
theorem isCoisotropicIdeal_characteristicIdeal_malgrangeCyclic (K σ : Type*) [Field K]
    [CharZero K] [Finite σ] (f : MvPolynomial σ K) :
    let _ : Module.Finite (WeylAlgebra K (σ ⊕ Unit)) (MalgrangeCyclicModule K σ f) :=
      Module.Finite.of_fg_top ⟨{malgrangeCyclicGen K σ f},
        by simpa using span_malgrangeCyclicGen_eq_top K σ f⟩
    Module.Finite (WeylAlgebra K (σ ⊕ Unit)) (MalgrangeCyclicModule K σ f) ∧
      LinearMap.IsCoisotropicIdeal (R := K)
        (Algebra.Filtration.semiclassicalBracket
          (hasCommutatorDegree_orderFiltration K (σ ⊕ Unit)))
        (Algebra.Filtration.characteristicIdeal (orderFiltration K (σ ⊕ Unit))
          (MalgrangeCyclicModule K σ f)) ∧
      LinearMap.IsCoisotropicIdeal (R := K)
        (Algebra.Filtration.semiclassicalBracket
          (hasCommutatorDegree_bernsteinFiltration (k := K) (σ := σ ⊕ Unit)))
        (Algebra.Filtration.characteristicIdeal (bernsteinFiltration K (σ ⊕ Unit))
          (MalgrangeCyclicModule K σ f)) ∧
      IsGoodVFiltration K σ (cyclicVFiltration K σ (malgrangeCyclicGen K σ f)) ∧
      IsKashiwaraMalgrangeFiltration K σ (cyclicVFiltration K σ (malgrangeCyclicGen K σ f)) ∧
      vBFunction K σ (cyclicVFiltration K σ (malgrangeCyclicGen K σ f))
          (isKashiwaraMalgrangeFiltration_cyclicMalgrange K σ f) ∣
        Polynomial.C ((-1 : K) ^ (bernsteinSatoPolynomial K σ f).natDegree) *
          (bernsteinSatoPolynomial K σ f).comp (-Polynomial.X - 1) := by
  intro hfin
  exact ⟨hfin, isCoisotropicIdeal_characteristicIdeal_order_proved,
    isCoisotropicIdeal_characteristicIdeal_bernstein_proved,
    isGoodVFiltration_cyclicVFiltration (span_malgrangeCyclicGen_eq_top K σ f),
    isKashiwaraMalgrangeFiltration_cyclicMalgrange K σ f,
    vBFunction_cyclicMalgrange_dvd K σ f⟩

end KashiwaraMalgrangeSynthesis

/-! ### 5. Non-Degenerate End-to-End Witnesses -/

section Witnesses

example :
    let _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_moduleCat_weyl ℚ (Fin 2)
    Nontrivial (MvPolynomial (Fin 2) ℚ) ∧
      TauCeti.globalDimension.{0} (WeylAlgebra ℚ (Fin 2)) = (2 : WithBot ℕ∞) ∧
      LinearMap.IsCoisotropicIdeal (R := ℚ)
        (Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_orderFiltration ℚ (Fin 2)))
        (Algebra.Filtration.characteristicIdeal (orderFiltration ℚ (Fin 2))
          (MvPolynomial (Fin 2) ℚ)) ∧
      weylGrade ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ) = 2 ∧
      IsHolonomic ℚ (Fin 2) (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ)) ∧
      Nontrivial (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ)) ∧
      Nonempty (MvPolynomial (Fin 2) ℚ ≃ₗ[WeylAlgebra ℚ (Fin 2)]
        holonomicDual ℚ (Fin 2) (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ))) := by
  let _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_moduleCat_weyl ℚ (Fin 2)
  have hsum := gabber_bernstein_duality_summary (K := ℚ) (σ := Fin 2)
    (M := MvPolynomial (Fin 2) ℚ)
  have hhol : IsHolonomic ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ) := isHolonomic_mvPolynomial ℚ (Fin 2)
  obtain ⟨hg1, _⟩ := hsum.1
  obtain ⟨hco1, _⟩ := hsum.2.1
  obtain ⟨hgr, _, hdualHol, hdualNt, hbidual⟩ := hsum.2.2.2 hhol
  exact ⟨inferInstance, hg1, hco1, hgr, hdualHol, hdualNt, hbidual⟩

example :
    let f : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    let M := MalgrangeCyclicModule ℚ (Fin 1) f
    let _ : Module.Finite (WeylAlgebra ℚ (Fin 1 ⊕ Unit)) M :=
      Module.Finite.of_fg_top ⟨{malgrangeCyclicGen ℚ (Fin 1) f},
        by simpa using span_malgrangeCyclicGen_eq_top ℚ (Fin 1) f⟩
    Nontrivial M ∧
      LinearMap.IsCoisotropicIdeal (R := ℚ)
        (Algebra.Filtration.semiclassicalBracket
          (hasCommutatorDegree_orderFiltration ℚ (Fin 1 ⊕ Unit)))
        (Algebra.Filtration.characteristicIdeal (orderFiltration ℚ (Fin 1 ⊕ Unit)) M) ∧
      vBFunction ℚ (Fin 1) (cyclicVFiltration ℚ (Fin 1) (malgrangeCyclicGen ℚ (Fin 1) f))
        (isKashiwaraMalgrangeFiltration_cyclicMalgrange ℚ (Fin 1) f) = Polynomial.X ∧
      (∃! V : ℤ → Submodule ℚ M, IsGoodVFiltration ℚ (Fin 1) V ∧
        ∃ hKM : IsKashiwaraMalgrangeFiltration ℚ (Fin 1) V,
          ∃ R : Multiset ℚ, (∀ q ∈ R, q ∈ Set.Ico (0 : ℚ) 1) ∧
            vBFunction ℚ (Fin 1) V hKM =
              (R.map fun q : ℚ ↦ Polynomial.X - Polynomial.C q).prod) := by
  intro f M _
  obtain ⟨_, hcoOrd, _, hgood, hKM, _⟩ :=
    isCoisotropicIdeal_characteristicIdeal_malgrangeCyclic ℚ (Fin 1) f
  have hvB : vBFunction ℚ (Fin 1)
      (cyclicVFiltration ℚ (Fin 1) (malgrangeCyclicGen ℚ (Fin 1) f)) hKM = Polynomial.X :=
    vBFunction_cyclicMalgrange_X_zero ℚ
  have hnt : Nontrivial M := by
    refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_
    have h1mem : (1 : ℚ[X]) ∈ vIndicialIdeal ℚ (Fin 1)
        (cyclicVFiltration ℚ (Fin 1) (malgrangeCyclicGen ℚ (Fin 1) f)) hKM.1 :=
      (mem_vIndicialIdeal_iff (R := ℚ) (α := Fin 1) (M := M)).mpr fun k m _ ↦ by
        rw [@Subsingleton.elim _ hsub (Polynomial.aeval _ (1 : ℚ[X]) • m) 0]
        exact zero_mem _
    have hdvd : Polynomial.X ∣ (1 : ℚ[X]) := by
      rw [← hvB]
      exact (vBFunction_dvd_iff hKM (1 : ℚ[X])).mpr h1mem
    exact absurd (Polynomial.natDegree_le_of_dvd hdvd one_ne_zero) (by simp)
  have hex : ∃ V : ℤ → Submodule ℚ M, IsGoodVFiltration ℚ (Fin 1) V ∧
      ∃ hKM' : IsKashiwaraMalgrangeFiltration ℚ (Fin 1) V,
        ∃ R : Multiset ℚ, (∀ q ∈ R, q ∈ Set.Ico (0 : ℚ) 1) ∧
          vBFunction ℚ (Fin 1) V hKM' =
            (R.map fun q : ℚ ↦ Polynomial.X - Polynomial.C q).prod :=
    ⟨cyclicVFiltration ℚ (Fin 1) (malgrangeCyclicGen ℚ (Fin 1) f), hgood, hKM, {0},
      fun q hq ↦ by simp only [Multiset.mem_singleton] at hq; subst hq; norm_num,
      by simp [hvB]⟩
  exact ⟨hnt, hcoOrd, hvB, existsUnique_kashiwaraMalgrange_of_good hex⟩

end Witnesses

end PaperLib.WeylAlgebra
