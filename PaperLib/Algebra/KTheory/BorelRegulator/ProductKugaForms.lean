/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
public import PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace

import all PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# General-Degree `K_∞`-Equivariant Product Form Spaces and Operators

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`ProductGardingMollifier` and `KugaFormSpace`, the Hilbert spaces `ProdFormSpace F₀ N W q` of
alternating `K_∞`-equivariant `q`-forms (`prodFormSub`), the exterior derivative `extProd`,
codifferential `codiffProd`, Casimir Laplacian `lapProd`, product mollifier `mollProdForm`,
infinitesimal `K_∞`-equivariance (`prodForm_skew`), and subspace preservation.
-/

public noncomputable section

open Filter Function MeasureTheory Metric NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms

/-! ### 3. General-Degree Equivariant `q`-Forms and Differential Operators -/

/-- Block-diagonal orthogonal `Ad(K_∞)` matrix on `ProdSymIdx F₀ N`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def conjMatProd {F₀ : Type} [Field F₀] {N : ℕ}
    (k : ArchProd F₀ N) (hk : IsUnitaryArch k) :
    ProdSymIdx F₀ N → ProdSymIdx F₀ N → ℝ := by
  classical
  exact fun α β ↦ match α, β with
    | Sum.inl (w₁, a), Sum.inl (w₂, b) =>
        if w₁ = w₂ then conjMat (k.1 w₁) (hk.1 w₁) a b else 0
    | Sum.inr (w₁, a), Sum.inr (w₂, b) =>
        if w₁ = w₂ then conjMat (k.2 w₁) (hk.2 w₁) a b else 0
    | _, _ => 0

/-- Block-diagonal Cartan structure constant `C^β_{α₁, α₂}` on `ProdSymIdx F₀ N`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def structConstProd {F₀ : Type} [Field F₀] {N : ℕ} :
    ProdSkewIdx F₀ N → ProdSymIdx F₀ N → ProdSymIdx F₀ N → ℝ := by
  classical
  exact fun β α₁ α₂ ↦ match β, α₁, α₂ with
    | Sum.inl (w, r), Sum.inl (w₁, a₁), Sum.inl (w₂, a₂) =>
        if w = w₁ ∧ w = w₂ then structConst ℝ N r a₁ a₂ else 0
    | Sum.inr (w, r), Sum.inr (w₁, a₁), Sum.inr (w₂, a₂) =>
        if w = w₁ ∧ w = w₂ then structConst ℂ N r a₁ a₂ else 0
    | _, _, _ => 0

section BlockDiagSimp
variable {F₀ : Type} [Field F₀] {N : ℕ}
/-- Real-real diagonal evaluation of `conjMatProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem conjMatProd_inl_inl (k : ArchProd F₀ N) (hk : IsUnitaryArch k)
    (w₁ w₂ : RealPlace F₀) (a b : Fin (Module.finrank ℝ (SymLie ℝ N))) :
    conjMatProd k hk (Sum.inl (w₁, a)) (Sum.inl (w₂, b)) =
      @ite _ (w₁ = w₂) (Classical.propDecidable _) (conjMat (k.1 w₁) (hk.1 w₁) a b) 0 := rfl

/-- Real-complex off-diagonal vanishing of `conjMatProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem conjMatProd_inl_inr (k : ArchProd F₀ N) (hk : IsUnitaryArch k)
    (p : RealPlace F₀ × Fin (Module.finrank ℝ (SymLie ℝ N)))
    (q : ComplexPlace F₀ × Fin (Module.finrank ℝ (SymLie ℂ N))) :
    conjMatProd k hk (Sum.inl p) (Sum.inr q) = 0 := rfl

/-- Complex-real off-diagonal vanishing of `conjMatProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem conjMatProd_inr_inl (k : ArchProd F₀ N) (hk : IsUnitaryArch k)
    (p : ComplexPlace F₀ × Fin (Module.finrank ℝ (SymLie ℂ N)))
    (q : RealPlace F₀ × Fin (Module.finrank ℝ (SymLie ℝ N))) :
    conjMatProd k hk (Sum.inr p) (Sum.inl q) = 0 := rfl

/-- Complex-complex diagonal evaluation of `conjMatProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem conjMatProd_inr_inr (k : ArchProd F₀ N) (hk : IsUnitaryArch k)
    (w₁ w₂ : ComplexPlace F₀) (a b : Fin (Module.finrank ℝ (SymLie ℂ N))) :
    conjMatProd k hk (Sum.inr (w₁, a)) (Sum.inr (w₂, b)) =
      @ite _ (w₁ = w₂) (Classical.propDecidable _) (conjMat (k.2 w₁) (hk.2 w₁) a b) 0 := rfl

/-- Real-place block evaluation of `structConstProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem structConstProd_inl_inl_inl (w w₁ w₂ : RealPlace F₀)
    (r : Fin (Module.finrank ℝ (SkewLie ℝ N))) (a₁ a₂ : Fin (Module.finrank ℝ (SymLie ℝ N))) :
    structConstProd (Sum.inl (w, r)) (Sum.inl (w₁, a₁)) (Sum.inl (w₂, a₂)) =
      @ite _ (w = w₁ ∧ w = w₂) (Classical.propDecidable _) (structConst ℝ N r a₁ a₂) 0 := by
  unfold structConstProd; dsimp only; split_ifs <;> rfl

/-- Off-block vanishing of `structConstProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem structConstProd_inl_inr_any
    (p : RealPlace F₀ × Fin (Module.finrank ℝ (SkewLie ℝ N)))
    (q : ComplexPlace F₀ × Fin (Module.finrank ℝ (SymLie ℂ N))) (α : ProdSymIdx F₀ N) :
    structConstProd (Sum.inl p) (Sum.inr q) α = 0 := by cases α <;> rfl

/-- Off-block vanishing of `structConstProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem structConstProd_inl_any_inr
    (p : RealPlace F₀ × Fin (Module.finrank ℝ (SkewLie ℝ N)))
    (α : ProdSymIdx F₀ N) (q : ComplexPlace F₀ × Fin (Module.finrank ℝ (SymLie ℂ N))) :
    structConstProd (Sum.inl p) α (Sum.inr q) = 0 := by cases α <;> rfl

/-- Off-block vanishing of `structConstProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem structConstProd_inr_inl_any
    (p : ComplexPlace F₀ × Fin (Module.finrank ℝ (SkewLie ℂ N)))
    (q : RealPlace F₀ × Fin (Module.finrank ℝ (SymLie ℝ N))) (α : ProdSymIdx F₀ N) :
    structConstProd (Sum.inr p) (Sum.inl q) α = 0 := by cases α <;> rfl

/-- Off-block vanishing of `structConstProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem structConstProd_inr_any_inl
    (p : ComplexPlace F₀ × Fin (Module.finrank ℝ (SkewLie ℂ N)))
    (α : ProdSymIdx F₀ N) (q : RealPlace F₀ × Fin (Module.finrank ℝ (SymLie ℝ N))) :
    structConstProd (Sum.inr p) α (Sum.inl q) = 0 := by cases α <;> rfl

/-- Complex-place block evaluation of `structConstProd` (`\label{def:br-pkf-forms}`). -/
@[simp] theorem structConstProd_inr_inr_inr (w w₁ w₂ : ComplexPlace F₀)
    (r : Fin (Module.finrank ℝ (SkewLie ℂ N))) (a₁ a₂ : Fin (Module.finrank ℝ (SymLie ℂ N))) :
    structConstProd (Sum.inr (w, r)) (Sum.inr (w₁, a₁)) (Sum.inr (w₂, a₂)) =
      @ite _ (w = w₁ ∧ w = w₂) (Classical.propDecidable _) (structConst ℂ N r a₁ a₂) 0 := by
  unfold structConstProd; dsimp only; split_ifs <;> rfl
end BlockDiagSimp

private theorem archProd_ext {F₀ : Type} [Field F₀] {N : ℕ}
    {g₁ g₂ : ArchProd F₀ N} (h1 : ∀ w, g₁.1 w = g₂.1 w) (h2 : ∀ w, g₁.2 w = g₂.2 w) :
    g₁ = g₂ :=
  Prod.ext (funext h1) (funext h2)

private def mkArch {F₀ : Type} [Field F₀] {N : ℕ}
    (xR : RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ)
    (xC : ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) : ArchProd F₀ N :=
  (xR, xC)

private theorem realFactorHom_fst {F₀ : Type} [Field F₀] {N : ℕ}
    (w v : RealPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℝ) :
    (realFactorHom F₀ N w g).1 v =
      @ite _ (v = w) (Classical.propDecidable _) g 1 := by
  classical
  change (if v = w then g else 1) = _
  congr 1

private theorem realFactorHom_snd {F₀ : Type} [Field F₀] {N : ℕ}
    (w : RealPlace F₀) (v : ComplexPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℝ) :
    (realFactorHom F₀ N w g).2 v = 1 := rfl

private theorem cpxFactorHom_fst {F₀ : Type} [Field F₀] {N : ℕ}
    (w : ComplexPlace F₀) (v : RealPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℂ) :
    (cpxFactorHom F₀ N w g).1 v = 1 := rfl

private theorem cpxFactorHom_snd {F₀ : Type} [Field F₀] {N : ℕ}
    (w v : ComplexPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℂ) :
    (cpxFactorHom F₀ N w g).2 v =
      @ite _ (v = w) (Classical.propDecidable _) g 1 := by
  classical
  change (if v = w then g else 1) = _
  congr 1

private theorem conjMatProd_orth {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [DecidableEq (ProdSymIdx F₀ N)]
    (k : ArchProd F₀ N) (hk : IsUnitaryArch k) (β γ : ProdSymIdx F₀ N) :
    ∑ α : ProdSymIdx F₀ N, conjMatProd k hk α β * conjMatProd k hk α γ =
      if β = γ then 1 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rcases β with ⟨w₁, b⟩ | ⟨w₁, b⟩ <;> rcases γ with ⟨w₂, c⟩ | ⟨w₂, c⟩
  · have hC0 : ∑ w : ComplexPlace F₀, ∑ a,
        conjMatProd k hk (Sum.inr (w, a)) (Sum.inl (w₁, b)) *
          conjMatProd k hk (Sum.inr (w, a)) (Sum.inl (w₂, c)) = 0 := by
      simp [conjMatProd]
    rw [hC0, add_zero]
    by_cases hw : w₁ = w₂
    · subst hw
      rw [Finset.sum_eq_single w₁]
      · simp only [conjMatProd, ↓reduceIte, conj_mat_orth]
        by_cases hbc : b = c
        · subst hbc; simp
        · have hne : (Sum.inl (w₁, b) : ProdSymIdx F₀ N) ≠ Sum.inl (w₁, c) :=
            fun h ↦ hbc (by cases h; rfl)
          simp [hbc, hne]
      · intro w _ hne; simp [conjMatProd, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hne : (Sum.inl (w₁, b) : ProdSymIdx F₀ N) ≠ Sum.inl (w₂, c) :=
        fun h ↦ hw (by cases h; rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases h1 : w = w₁
      · subst h1; simp [conjMatProd, hw]
      · simp [conjMatProd, h1]
  · simp [conjMatProd]
  · simp [conjMatProd]
  · have hR0 : ∑ w : RealPlace F₀, ∑ a,
        conjMatProd k hk (Sum.inl (w, a)) (Sum.inr (w₁, b)) *
          conjMatProd k hk (Sum.inl (w, a)) (Sum.inr (w₂, c)) = 0 := by
      simp [conjMatProd]
    rw [hR0, zero_add]
    by_cases hw : w₁ = w₂
    · subst hw
      rw [Finset.sum_eq_single w₁]
      · simp only [conjMatProd, ↓reduceIte, conj_mat_orth]
        by_cases hbc : b = c
        · subst hbc; simp
        · have hne : (Sum.inr (w₁, b) : ProdSymIdx F₀ N) ≠ Sum.inr (w₁, c) :=
            fun h ↦ hbc (by cases h; rfl)
          simp [hbc, hne]
      · intro w _ hne; simp [conjMatProd, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hne : (Sum.inr (w₁, b) : ProdSymIdx F₀ N) ≠ Sum.inr (w₂, c) :=
        fun h ↦ hw (by cases h; rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases h1 : w = w₁
      · subst h1; simp [conjMatProd, hw]
      · simp [conjMatProd, h1]

/-- Hilbert space of `W`-valued `q`-forms on the product Cartan tangent space
(`\label{def:br-pkf-forms}`). -/
abbrev ProdFormSpace (F₀ : Type) [Field F₀] (N : ℕ) (W : Type) (q : ℕ) : Type :=
  PiLp 2 fun _ : Fin q → ProdSymIdx F₀ N ↦ W

/-- Submodule of alternating `K_∞`-equivariant `q`-forms inside `ProdFormSpace F₀ N W q`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def prodFormSub {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ) :
    Submodule ℝ (ProdFormSpace F₀ N W q) where
  carrier := { ω |
    (∀ (σ : Equiv.Perm (Fin q)) (I : Fin q → ProdSymIdx F₀ N),
      ω (I ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • ω I) ∧
    (∀ (k : ArchProd F₀ N) (hk : IsUnitaryArch k) (I : Fin q → ProdSymIdx F₀ N),
      ρ k (ω I) = ∑ J : Fin q → ProdSymIdx F₀ N,
        (∏ r : Fin q, conjMatProd k hk (I r) (J r)) • ω J) }
  zero_mem' := ⟨fun _ _ ↦ by change (0 : W) = _ • 0; simp,
    fun _ _ _ ↦ by change ρ _ 0 = ∑ _, _ • (0 : W); simp⟩
  add_mem' := fun {ω₁ ω₂} h₁ h₂ ↦ ⟨fun σ I ↦ by
      change ω₁ (I ∘ σ) + ω₂ (I ∘ σ) = _ • (ω₁ I + ω₂ I)
      rw [h₁.1 σ I, h₂.1 σ I, smul_add],
    fun k hk I ↦ by
      change ρ k (ω₁ I + ω₂ I) = ∑ J, _ • (ω₁ J + ω₂ J)
      rw [map_add, h₁.2 k hk I, h₂.2 k hk I, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun J _ ↦ (smul_add _ _ _).symm⟩
  smul_mem' := fun c {ω} h ↦ ⟨fun σ I ↦ by
      change c • ω (I ∘ σ) = _ • (c • ω I)
      rw [h.1 σ I, smul_comm],
    fun k hk I ↦ by
      change ρ k (c • ω I) = ∑ J, _ • (c • ω J)
      rw [map_smul, h.2 k hk I, Finset.smul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ smul_comm c _ _⟩

/-- `prodFormSub ρ q` is closed in `ProdFormSpace F₀ N W q` (`\label{def:br-pkf-forms}`). -/
theorem closed_prodFormSub {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ) :
    IsClosed (prodFormSub ρ q : Set (ProdFormSpace F₀ N W q)) := by
  have heq : (prodFormSub ρ q : Set (ProdFormSpace F₀ N W q)) =
      (⋂ (σ : Equiv.Perm (Fin q)) (I : Fin q → ProdSymIdx F₀ N),
        { ω : ProdFormSpace F₀ N W q | ω (I ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • ω I }) ∩
      (⋂ (k : ArchProd F₀ N) (hk : IsUnitaryArch k) (I : Fin q → ProdSymIdx F₀ N),
        { ω : ProdFormSpace F₀ N W q |
          ρ k (ω I) = ∑ J : Fin q → ProdSymIdx F₀ N,
            (∏ r : Fin q, conjMatProd k hk (I r) (J r)) • ω J }) := by
    ext ω; simp [prodFormSub]
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun σ ↦ isClosed_iInter fun I ↦
      isClosed_eq (PiLp.continuous_apply 2 _ (I ∘ σ))
        (continuous_const.smul (PiLp.continuous_apply 2 _ I)))
    (isClosed_iInter fun k ↦ isClosed_iInter fun hk ↦ isClosed_iInter fun I ↦
      isClosed_eq ((ρ k).continuous.comp (PiLp.continuous_apply 2 _ I))
        (continuous_finsetSum _ fun J _ ↦ continuous_const.smul (PiLp.continuous_apply 2 _ J)))

/-- Componentwise `IsDiffProd` predicate on `ProdFormSpace F₀ N W q`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def IsDiffProdForm {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ)
    (ω : ProdFormSpace F₀ N W q) : Prop :=
  ∀ I : Fin q → ProdSymIdx F₀ N, IsDiffProd ρ (ω I)

/-- Componentwise `gardingProdSub` predicate on `ProdFormSpace F₀ N W q`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def IsGardingProdForm {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ)
    (ω : ProdFormSpace F₀ N W q) : Prop :=
  ∀ I : Fin q → ProdSymIdx F₀ N, ω I ∈ gardingProdSub μR μC ρ

/-- Exterior differential `d_q : ProdFormSpace q → ProdFormSpace (q + 1)`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def extProd {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ)
    (η : ProdFormSpace F₀ N W q) : ProdFormSpace F₀ N W (q + 1) :=
  WithLp.toLp 2 fun I : Fin (q + 1) → ProdSymIdx F₀ N ↦
    ∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (I r) (η (I ∘ r.succAbove))

/-- Coordinate formula for `extProd` (`\label{def:br-pkf-forms}`). -/
theorem extProd_apply {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ)
    (η : ProdFormSpace F₀ N W q) (I : Fin (q + 1) → ProdSymIdx F₀ N) :
    extProd ρ q η I =
      ∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (I r) (η (I ∘ r.succAbove)) := rfl

/-- Codifferential `d_q^* : ProdFormSpace (q + 1) → ProdFormSpace q`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def codiffProd {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ)
    (ω : ProdFormSpace F₀ N W (q + 1)) : ProdFormSpace F₀ N W q :=
  WithLp.toLp 2 fun J : Fin q → ProdSymIdx F₀ N ↦
    -∑ α : ProdSymIdx F₀ N, lieDerivSym ρ α (ω (Fin.cons α J))

/-- Coordinate formula for `codiffProd` (`\label{def:br-pkf-forms}`). -/
theorem codiffProd_apply {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ)
    (ω : ProdFormSpace F₀ N W (q + 1)) (J : Fin q → ProdSymIdx F₀ N) :
    codiffProd ρ q ω J = -∑ α : ProdSymIdx F₀ N, lieDerivSym ρ α (ω (Fin.cons α J)) := rfl

/-- Componentwise Casimir Laplacian on `ProdFormSpace F₀ N W q`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def lapProd {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ)
    (ω : ProdFormSpace F₀ N W q) : ProdFormSpace F₀ N W q :=
  WithLp.toLp 2 fun I : Fin q → ProdSymIdx F₀ N ↦ casimirProd ρ (ω I)

/-- Componentwise smooth product mollifier on `ProdFormSpace F₀ N W q`
(`\label{def:br-pkf-forms}`). -/
@[expose]
def mollProdForm {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (q : ℕ) (r : ℝ)
    (ω : ProdFormSpace F₀ N W q) : ProdFormSpace F₀ N W q :=
  WithLp.toLp 2 fun I : Fin q → ProdSymIdx F₀ N ↦ mollProd μR μC ρ r (ω I)

/-! #### Cycle Permutation Helpers on `Fin (q + 1)` -/

private def cycleToZero {q : ℕ} : (r : Fin (q + 1)) → Equiv.Perm (Fin (q + 1)) :=
  fun r ↦
    Fin.induction 1
      (fun j ih ↦ Equiv.swap j.castSucc j.succ * ih) r

private theorem cycleToZero_zero {q : ℕ} (r : Fin (q + 1)) : cycleToZero r 0 = r := by
  induction r using Fin.induction with
  | zero => rfl
  | succ j ih =>
      change (Equiv.swap j.castSucc j.succ) (cycleToZero j.castSucc 0) = j.succ
      rw [ih, Equiv.swap_apply_left]

private theorem cycleToZero_succ {q : ℕ} (r : Fin (q + 1)) (i : Fin q) :
    cycleToZero r i.succ = r.succAbove i := by
  induction r using Fin.induction with
  | zero =>
      change i.succ = (0 : Fin (q + 1)).succAbove i
      rw [Fin.succAbove_zero]
  | succ j ih =>
      change (Equiv.swap j.castSucc j.succ) (cycleToZero j.castSucc i.succ) = j.succ.succAbove i
      rw [ih]
      by_cases h : i.castSucc < j.castSucc
      · have h1 : j.castSucc.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ h
        have h2 : j.succ.succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (h.trans Fin.castSucc_lt_succ)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne (ne_of_lt h)
          (ne_of_lt (h.trans Fin.castSucc_lt_succ))]
      · push Not at h
        have h1 : j.castSucc.succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ h
        rw [h1]
        by_cases heq : i = j
        · subst heq
          rw [Equiv.swap_apply_right, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
        · have hlt : j.castSucc < i.castSucc :=
            lt_of_le_of_ne h (fun he ↦ heq (Fin.castSucc_injective _ he.symm))
          have hle : j.succ ≤ i.castSucc := by
            rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]
            have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc] at this; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle, Equiv.swap_apply_of_ne_of_ne]
          · intro hc; have := congrArg Fin.val hc
            simp only [Fin.val_succ, Fin.val_castSucc] at this
            have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc] at this; omega
          · intro hc; exact heq (Fin.succ_injective _ hc)

private theorem sign_cycleToZero {q : ℕ} (r : Fin (q + 1)) :
    ((Equiv.Perm.sign (cycleToZero r) : ℤ) : ℝ) = (-1 : ℝ) ^ (r : ℕ) := by
  induction r using Fin.induction with
  | zero => simp [cycleToZero]
  | succ j ih =>
      change ((Equiv.Perm.sign (Equiv.swap j.castSucc j.succ * cycleToZero j.castSucc) : ℤ) : ℝ) =
        (-1 : ℝ) ^ (j.succ : ℕ)
      have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
      rw [map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Int.cast_mul, ih]
      simp [pow_succ]

private theorem comp_cycleToZero_eq_cons {α : Type*} {q : ℕ}
    (I : Fin (q + 1) → α) (r : Fin (q + 1)) :
    I ∘ cycleToZero r = Fin.cons (I r) (I ∘ r.succAbove) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [cycleToZero_zero]
  · intro i; simp [cycleToZero_succ]

/-- Alternating sign identity for prepending the `r`-th slot (`\label{prop:br-pkf-forms}`). -/
theorem prodForm_cons_succAbove {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    {ω : ProdFormSpace F₀ N W (q + 1)} (hω : ω ∈ prodFormSub ρ (q + 1))
    (I : Fin (q + 1) → ProdSymIdx F₀ N) (r : Fin (q + 1)) :
    ω (Fin.cons (I r) (I ∘ r.succAbove)) = ((-1 : ℝ) ^ (r : ℕ)) • ω I := by
  rw [← comp_cycleToZero_eq_cons, hω.1 (cycleToZero r) I, sign_cycleToZero]

/-- Alternating sign identity for `Function.update` (`\label{prop:br-pkf-forms}`). -/
theorem prodForm_cons_update {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    {ω : ProdFormSpace F₀ N W (q + 1)} (hω : ω ∈ prodFormSub ρ (q + 1))
    (I : Fin (q + 1) → ProdSymIdx F₀ N) (r : Fin (q + 1)) (α : ProdSymIdx F₀ N) :
    ω (Fin.cons α (I ∘ r.succAbove)) = ((-1 : ℝ) ^ (r : ℕ)) • ω (Function.update I r α) := by
  classical
  have h1 : (Function.update I r α) r = α := Function.update_self r α I
  have h2 : (Function.update I r α) ∘ r.succAbove = I ∘ r.succAbove := by
    funext i; exact Function.update_of_ne (Fin.succAbove_ne r i) α I
  conv_lhs => rw [← h1, ← h2]
  exact prodForm_cons_succAbove hω (Function.update I r α) r

/-- Alternating sign identity for `Fin.insertNth` (`\label{prop:br-pkf-forms}`). -/
theorem prodForm_insertNth {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    {ω : ProdFormSpace F₀ N W (q + 1)} (hω : ω ∈ prodFormSub ρ (q + 1))
    (r : Fin (q + 1)) (α : ProdSymIdx F₀ N) (J : Fin q → ProdSymIdx F₀ N) :
    ω (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) α J) =
      ((-1 : ℝ) ^ (r : ℕ)) • ω (Fin.cons α J) := by
  have h1 := prodForm_cons_succAbove hω (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) α J) r
  have h2 : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) α J r = α :=
    Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N) r α J
  have h3 : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) α J ∘ r.succAbove = J :=
    funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N) r α J i
  rw [h2, h3] at h1
  rw [h1, smul_smul, ← mul_pow]
  simp

/-- Equivalence splitting a `(q + 1)`-tuple at slot `r` (`\label{def:br-pkf-forms}`). -/
@[expose]
def insertNthEquiv {α : Type*} {q : ℕ} (r : Fin (q + 1)) :
    (α × (Fin q → α)) ≃ (Fin (q + 1) → α) where
  toFun p := r.insertNth (α := fun _ ↦ α) p.1 p.2
  invFun I := (I r, I ∘ r.succAbove)
  left_inv p := Prod.ext (Fin.insertNth_apply_same (α := fun _ ↦ α) r p.1 p.2)
    (funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ α) r p.1 p.2 i)
  right_inv I := funext fun k ↦ by
    refine Fin.succAboveCases r ?_ ?_ k
    · exact Fin.insertNth_apply_same (α := fun _ ↦ α) r (I r) (I ∘ r.succAbove)
    · intro i; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) r (I r) (I ∘ r.succAbove) i

/-- Forward evaluation of `insertNthEquiv` (`\label{def:br-pkf-forms}`). -/
@[simp]
theorem insertNthEquiv_apply {α : Type*} {q : ℕ} (r : Fin (q + 1)) (p : α × (Fin q → α)) :
    insertNthEquiv r p = r.insertNth (α := fun _ ↦ α) p.1 p.2 := rfl

/-- Inverse evaluation of `insertNthEquiv` (`\label{def:br-pkf-forms}`). -/
@[simp]
theorem insertNthEquiv_symm_apply {α : Type*} {q : ℕ} (r : Fin (q + 1)) (I : Fin (q + 1) → α) :
    (insertNthEquiv r).symm I = (I r, I ∘ r.succAbove) := rfl

/-! #### Infinitesimal `K_∞`-Equivariance and Subspace Preservation -/

/-- Infinitesimal `K_∞`-equivariance for `C¹` product `q`-forms (`\label{prop:br-pkf-forms}`). -/
theorem prodForm_skew {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    {ω : ProdFormSpace F₀ N W q} (hω : ω ∈ prodFormSub ρ q) (hd : IsDiffProdForm ρ q ω)
    (β : ProdSkewIdx F₀ N) (I : Fin q → ProdSymIdx F₀ N) :
    lieDerivSkew ρ β (ω I) =
      ∑ r : Fin q, ∑ γ : ProdSymIdx F₀ N,
        structConstProd β (I r) γ • ω (Function.update I r γ) := by
  classical
  have hprod_deriv : ∀ (s : Finset (Fin q)) {f : Fin q → ℝ → ℝ} {f' : Fin q → ℝ},
      (∀ r ∈ s, HasDerivAt (f r) (f' r) 0) →
      HasDerivAt (fun t : ℝ ↦ ∏ r ∈ s, f r t)
        (∑ r ∈ s, f' r * ∏ u ∈ s.erase r, f u 0) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro f f' _; simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | insert a s ha ih =>
        intro f f' hf
        have hfa := hf a (Finset.mem_insert_self a s)
        have hfs := ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
        have hmul := hfa.mul hfs
        have hfun : (fun t : ℝ ↦ ∏ r ∈ insert a s, f r t) =
            fun t ↦ f a t * ∏ r ∈ s, f r t := funext fun t ↦ Finset.prod_insert ha
        rw [hfun]
        refine hmul.congr_deriv ?_
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have har : a ≠ r := fun h ↦ ha (h ▸ hr)
        rw [Finset.erase_insert_of_ne har, Finset.prod_insert (by simp [ha])]; ring
  rcases β with ⟨w, a⟩ | ⟨w, a⟩
  · let kcurve : ℝ → ArchProd F₀ N := fun t ↦
      realFactorHom F₀ N w (slExp (t • (skewBasis ℝ N a).val)
        (by rw [Matrix.trace_smul, (skewBasis ℝ N a).tr, smul_zero]))
    have hk_unit : ∀ t, IsUnitaryArch (kcurve t) := fun t ↦
      ⟨fun v ↦ by
          rw [realFactorHom_fst]
          by_cases h : v = w
          · subst h; simp only [↓reduceIte]; exact unitary_slExp_smul a t
          · simp [h],
       fun v ↦ by rw [realFactorHom_snd]; simp⟩
    have hconj0 : ∀ α γ, conjMatProd (kcurve 0) (hk_unit 0) α γ = if α = γ then 1 else 0 :=
      fun α γ ↦ by
        rcases α with ⟨w₁, p⟩ | ⟨w₁, p⟩ <;> rcases γ with ⟨w₂, s⟩ | ⟨w₂, s⟩
        · by_cases hw : w₁ = w₂
          · subst hw
            simp only [conjMatProd, ↓reduceIte]
            by_cases h1 : w₁ = w
            · subst h1
              have hval : (kcurve 0).1 w₁ = slExp ((0 : ℝ) • (skewBasis ℝ N a).val)
                  (by rw [Matrix.trace_smul, (skewBasis ℝ N a).tr, smul_zero]) := by
                dsimp only [kcurve]; rw [realFactorHom_fst]; simp
              have hcm : conjMat ((kcurve 0).1 w₁) ((hk_unit 0).1 w₁) p s =
                  conjMat (slExp ((0 : ℝ) • (skewBasis ℝ N a).val)
                    (by rw [Matrix.trace_smul, (skewBasis ℝ N a).tr, smul_zero]))
                    (unitary_slExp_smul a 0) p s := by
                simp only [conj_mat_def, SymLie.inner_def, conjSym_val, hval]
              rw [hcm, conjMat_zero]
              by_cases hps : p = s <;> simp [hps]
            · have hval : (kcurve 0).1 w₁ = 1 := by
                dsimp only [kcurve]; rw [realFactorHom_fst]; simp [h1]
              have hcm : conjMat ((kcurve 0).1 w₁) ((hk_unit 0).1 w₁) p s =
                  inner ℝ (symBasis ℝ N p) (symBasis ℝ N s) := by
                simp [conj_mat_def, SymLie.inner_def, conjSym_val, hval]
              rw [hcm, orthonormal_iff_ite.mp (symBasis ℝ N).orthonormal]
              by_cases hps : p = s <;> simp [hps]
          · simp [conjMatProd, hw]
        · simp [conjMatProd]
        · simp [conjMatProd]
        · by_cases hw : w₁ = w₂
          · subst hw
            simp only [conjMatProd, ↓reduceIte]
            have hval : (kcurve 0).2 w₁ = 1 := realFactorHom_snd w w₁ _
            have hcm : conjMat ((kcurve 0).2 w₁) ((hk_unit 0).2 w₁) p s =
                inner ℝ (symBasis ℂ N p) (symBasis ℂ N s) := by
              simp [conj_mat_def, SymLie.inner_def, conjSym_val, hval]
            rw [hcm, orthonormal_iff_ite.mp (symBasis ℂ N).orthonormal]
            by_cases hps : p = s <;> simp [hps]
          · simp [conjMatProd, hw]
    have hconj_deriv : ∀ α γ, HasDerivAt (fun t ↦ conjMatProd (kcurve t) (hk_unit t) α γ)
        (structConstProd (Sum.inl (w, a)) α γ) 0 := fun α γ ↦ by
      rcases α with ⟨w₁, p⟩ | ⟨w₁, p⟩ <;> rcases γ with ⟨w₂, s⟩ | ⟨w₂, s⟩
      · by_cases hw : w₁ = w₂
        · subst hw
          by_cases h1 : w₁ = w
          · subst h1
            have heq : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inl (w₁, p))
                (Sum.inl (w₁, s))) = fun t ↦
                conjMat (slExp (t • (skewBasis ℝ N a).val)
                  (by rw [Matrix.trace_smul, (skewBasis ℝ N a).tr, smul_zero]))
                  (unitary_slExp_smul a t) p s := funext fun t ↦ by
              have hval : (kcurve t).1 w₁ = slExp (t • (skewBasis ℝ N a).val)
                  (by rw [Matrix.trace_smul, (skewBasis ℝ N a).tr, smul_zero]) := by
                dsimp only [kcurve]; rw [realFactorHom_fst]; simp
              simp only [conjMatProd, ↓reduceIte, conj_mat_def, SymLie.inner_def, conjSym_val, hval]
            rw [heq]
            simpa [structConstProd] using hasDerivAt_conjMat (𝕜 := ℝ) (N := N) a p s
          · have hconst : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inl (w₁, p))
                (Sum.inl (w₁, s))) = fun _ ↦ inner ℝ (symBasis ℝ N p) (symBasis ℝ N s) :=
              funext fun t ↦ by
                have hval : (kcurve t).1 w₁ = 1 := by
                  dsimp only [kcurve]; rw [realFactorHom_fst]; simp [h1]
                simp [conjMatProd, conj_mat_def, SymLie.inner_def, conjSym_val, hval]
            rw [hconst]
            have hne : w ≠ w₁ := Ne.symm h1
            simpa [structConstProd, hne] using hasDerivAt_const (0 : ℝ) _
        · have h0 : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inl (w₁, p))
              (Sum.inl (w₂, s))) = fun _ ↦ 0 := funext fun _ ↦ by simp [conjMatProd, hw]
          rw [h0]
          have hnot : ¬ (w = w₁ ∧ w = w₂) := fun ⟨h1, h2⟩ ↦ hw (h1.symm.trans h2)
          simpa [structConstProd, hnot] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have h0 : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inl (w₁, p))
            (Sum.inr (w₂, s))) = fun _ ↦ 0 := rfl
        rw [h0]; simpa [structConstProd] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have h0 : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inr (w₁, p))
            (Sum.inl (w₂, s))) = fun _ ↦ 0 := rfl
        rw [h0]; simpa [structConstProd] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have hconst : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inr (w₁, p))
            (Sum.inr (w₂, s))) = fun _ ↦ conjMatProd (kcurve 0) (hk_unit 0)
            (Sum.inr (w₁, p)) (Sum.inr (w₂, s)) := funext fun t ↦ by
          by_cases hw : w₁ = w₂
          · subst hw
            have hv : (kcurve t).2 w₁ = 1 := realFactorHom_snd w w₁ _
            have hv0 : (kcurve 0).2 w₁ = 1 := realFactorHom_snd w w₁ _
            simp only [conjMatProd, ↓reduceIte, conj_mat_def, SymLie.inner_def, conjSym_val, hv,
              hv0]
          · simp [conjMatProd, hw]
        rw [hconst]; simpa [structConstProd] using hasDerivAt_const (0 : ℝ) _
    have hfun : (fun t : ℝ ↦ ρ (kcurve t) (ω I)) =
        fun t ↦ ∑ J : Fin q → ProdSymIdx F₀ N,
          (∏ r : Fin q, conjMatProd (kcurve t) (hk_unit t) (I r) (J r)) • ω J :=
      funext fun t ↦ hω.2 (kcurve t) (hk_unit t) I
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ ∑ J : Fin q → ProdSymIdx F₀ N,
          (∏ r : Fin q, conjMatProd (kcurve t) (hk_unit t) (I r) (J r)) • ω J)
        (∑ J : Fin q → ProdSymIdx F₀ N,
          (∑ r : Fin q, structConstProd (Sum.inl (w, a)) (I r) (J r) *
            ∏ s ∈ Finset.univ.erase r, if I s = J s then (1 : ℝ) else 0) • ω J) 0 := by
      refine HasDerivAt.fun_sum fun J _ ↦ ?_
      have hp := hprod_deriv Finset.univ
        (f := fun r t ↦ conjMatProd (kcurve t) (hk_unit t) (I r) (J r))
        (f' := fun r ↦ structConstProd (Sum.inl (w, a)) (I r) (J r))
        (fun r _ ↦ hconj_deriv (I r) (J r))
      simp_rw [hconj0] at hp
      exact hp.smul_const (ω J)
    rw [← hfun] at hd_rhs
    have huniq := (isDiffVec_hasDeriv ((hd I).1 w)
      (skewBasis ℝ N a).val (skewBasis ℝ N a).tr).unique hd_rhs
    rw [show lieDerivSkew ρ (Sum.inl (w, a)) (ω I) =
        lieDeriv (ρReal ρ w) (skewBasis ℝ N a).val (skewBasis ℝ N a).tr (ω I) from rfl, huniq]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let S_r : Finset (Fin q → ProdSymIdx F₀ N) :=
      Finset.univ.image (fun γ : ProdSymIdx F₀ N ↦ Function.update I r γ)
    have hzero_out : ∀ J ∈ Finset.univ, J ∉ S_r →
        (structConstProd (Sum.inl (w, a)) (I r) (J r) *
          ∏ s ∈ Finset.univ.erase r, if I s = J s then (1 : ℝ) else 0) • ω J = 0 := by
      intro J _ hnot
      have hex : ∃ s ∈ Finset.univ.erase r, I s ≠ J s := by
        by_contra hall
        push Not at hall
        refine hnot (Finset.mem_image.mpr ⟨J r, Finset.mem_univ _, funext fun s ↦ ?_⟩)
        by_cases hs : s = r
        · subst hs; simp
        · rw [Function.update_of_ne hs]
          exact hall s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
      obtain ⟨s, hs, hne⟩ := hex
      have hp0 : (∏ u ∈ Finset.univ.erase r, if I u = J u then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hs (by simp [hne])
      rw [hp0, mul_zero, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ S_r) hzero_out, Finset.sum_image]
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hpr1 : (∏ s ∈ Finset.univ.erase r,
          if I s = Function.update I r γ s then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun s hs ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]; simp
      rw [Function.update_self, hpr1, mul_one]
    · intro γ₁ _ γ₂ _ h
      have := congrFun h r
      simpa using this
  · let kcurve : ℝ → ArchProd F₀ N := fun t ↦
      cpxFactorHom F₀ N w (slExp (t • (skewBasis ℂ N a).val)
        (by rw [Matrix.trace_smul, (skewBasis ℂ N a).tr, smul_zero]))
    have hk_unit : ∀ t, IsUnitaryArch (kcurve t) := fun t ↦
      ⟨fun v ↦ by rw [cpxFactorHom_fst]; simp,
       fun v ↦ by
          rw [cpxFactorHom_snd]
          by_cases h : v = w
          · subst h; simp only [↓reduceIte]; exact unitary_slExp_smul a t
          · simp [h]⟩
    have hconj0 : ∀ α γ, conjMatProd (kcurve 0) (hk_unit 0) α γ = if α = γ then 1 else 0 :=
      fun α γ ↦ by
        rcases α with ⟨w₁, p⟩ | ⟨w₁, p⟩ <;> rcases γ with ⟨w₂, s⟩ | ⟨w₂, s⟩
        · by_cases hw : w₁ = w₂
          · subst hw
            simp only [conjMatProd, ↓reduceIte]
            have hval : (kcurve 0).1 w₁ = 1 := cpxFactorHom_fst w w₁ _
            have hcm : conjMat ((kcurve 0).1 w₁) ((hk_unit 0).1 w₁) p s =
                inner ℝ (symBasis ℝ N p) (symBasis ℝ N s) := by
              simp [conj_mat_def, SymLie.inner_def, conjSym_val, hval]
            rw [hcm, orthonormal_iff_ite.mp (symBasis ℝ N).orthonormal]
            by_cases hps : p = s <;> simp [hps]
          · simp [conjMatProd, hw]
        · simp [conjMatProd]
        · simp [conjMatProd]
        · by_cases hw : w₁ = w₂
          · subst hw
            simp only [conjMatProd, ↓reduceIte]
            by_cases h1 : w₁ = w
            · subst h1
              have hval : (kcurve 0).2 w₁ = slExp ((0 : ℝ) • (skewBasis ℂ N a).val)
                  (by rw [Matrix.trace_smul, (skewBasis ℂ N a).tr, smul_zero]) := by
                dsimp only [kcurve]; rw [cpxFactorHom_snd]; simp
              have hcm : conjMat ((kcurve 0).2 w₁) ((hk_unit 0).2 w₁) p s =
                  conjMat (slExp ((0 : ℝ) • (skewBasis ℂ N a).val)
                    (by rw [Matrix.trace_smul, (skewBasis ℂ N a).tr, smul_zero]))
                    (unitary_slExp_smul a 0) p s := by
                simp only [conj_mat_def, SymLie.inner_def, conjSym_val, hval]
              rw [hcm, conjMat_zero]
              by_cases hps : p = s <;> simp [hps]
            · have hval : (kcurve 0).2 w₁ = 1 := by
                dsimp only [kcurve]; rw [cpxFactorHom_snd]; simp [h1]
              have hcm : conjMat ((kcurve 0).2 w₁) ((hk_unit 0).2 w₁) p s =
                  inner ℝ (symBasis ℂ N p) (symBasis ℂ N s) := by
                simp [conj_mat_def, SymLie.inner_def, conjSym_val, hval]
              rw [hcm, orthonormal_iff_ite.mp (symBasis ℂ N).orthonormal]
              by_cases hps : p = s <;> simp [hps]
          · simp [conjMatProd, hw]
    have hconj_deriv : ∀ α γ, HasDerivAt (fun t ↦ conjMatProd (kcurve t) (hk_unit t) α γ)
        (structConstProd (Sum.inr (w, a)) α γ) 0 := fun α γ ↦ by
      rcases α with ⟨w₁, p⟩ | ⟨w₁, p⟩ <;> rcases γ with ⟨w₂, s⟩ | ⟨w₂, s⟩
      · have hconst : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inl (w₁, p))
            (Sum.inl (w₂, s))) = fun _ ↦ conjMatProd (kcurve 0) (hk_unit 0)
            (Sum.inl (w₁, p)) (Sum.inl (w₂, s)) := funext fun t ↦ by
          by_cases hw : w₁ = w₂
          · subst hw
            have hv : (kcurve t).1 w₁ = 1 := cpxFactorHom_fst w w₁ _
            have hv0 : (kcurve 0).1 w₁ = 1 := cpxFactorHom_fst w w₁ _
            simp only [conjMatProd, ↓reduceIte, conj_mat_def, SymLie.inner_def, conjSym_val, hv,
              hv0]
          · simp [conjMatProd, hw]
        rw [hconst]; simpa [structConstProd] using hasDerivAt_const (0 : ℝ) _
      · have h0 : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inl (w₁, p))
            (Sum.inr (w₂, s))) = fun _ ↦ 0 := rfl
        rw [h0]; simpa [structConstProd] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have h0 : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inr (w₁, p))
            (Sum.inl (w₂, s))) = fun _ ↦ 0 := rfl
        rw [h0]; simpa [structConstProd] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · by_cases hw : w₁ = w₂
        · subst hw
          by_cases h1 : w₁ = w
          · subst h1
            have heq : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inr (w₁, p))
                (Sum.inr (w₁, s))) = fun t ↦
                conjMat (slExp (t • (skewBasis ℂ N a).val)
                  (by rw [Matrix.trace_smul, (skewBasis ℂ N a).tr, smul_zero]))
                  (unitary_slExp_smul a t) p s := funext fun t ↦ by
              have hval : (kcurve t).2 w₁ = slExp (t • (skewBasis ℂ N a).val)
                  (by rw [Matrix.trace_smul, (skewBasis ℂ N a).tr, smul_zero]) := by
                dsimp only [kcurve]; rw [cpxFactorHom_snd]; simp
              simp only [conjMatProd, ↓reduceIte, conj_mat_def, SymLie.inner_def, conjSym_val, hval]
            rw [heq]
            simpa [structConstProd] using hasDerivAt_conjMat (𝕜 := ℂ) (N := N) a p s
          · have hconst : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inr (w₁, p))
                (Sum.inr (w₁, s))) = fun _ ↦ inner ℝ (symBasis ℂ N p) (symBasis ℂ N s) :=
              funext fun t ↦ by
                have hval : (kcurve t).2 w₁ = 1 := by
                  dsimp only [kcurve]; rw [cpxFactorHom_snd]; simp [h1]
                simp [conjMatProd, conj_mat_def, SymLie.inner_def, conjSym_val, hval]
            rw [hconst]
            have hne : w ≠ w₁ := Ne.symm h1
            simpa [structConstProd, hne] using hasDerivAt_const (0 : ℝ) _
        · have h0 : (fun t ↦ conjMatProd (kcurve t) (hk_unit t) (Sum.inr (w₁, p))
              (Sum.inr (w₂, s))) = fun _ ↦ 0 := funext fun _ ↦ by simp [conjMatProd, hw]
          rw [h0]
          have hnot : ¬ (w = w₁ ∧ w = w₂) := fun ⟨h1, h2⟩ ↦ hw (h1.symm.trans h2)
          simpa [structConstProd, hnot] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hfun : (fun t : ℝ ↦ ρ (kcurve t) (ω I)) =
        fun t ↦ ∑ J : Fin q → ProdSymIdx F₀ N,
          (∏ r : Fin q, conjMatProd (kcurve t) (hk_unit t) (I r) (J r)) • ω J :=
      funext fun t ↦ hω.2 (kcurve t) (hk_unit t) I
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ ∑ J : Fin q → ProdSymIdx F₀ N,
          (∏ r : Fin q, conjMatProd (kcurve t) (hk_unit t) (I r) (J r)) • ω J)
        (∑ J : Fin q → ProdSymIdx F₀ N,
          (∑ r : Fin q, structConstProd (Sum.inr (w, a)) (I r) (J r) *
            ∏ s ∈ Finset.univ.erase r, if I s = J s then (1 : ℝ) else 0) • ω J) 0 := by
      refine HasDerivAt.fun_sum fun J _ ↦ ?_
      have hp := hprod_deriv Finset.univ
        (f := fun r t ↦ conjMatProd (kcurve t) (hk_unit t) (I r) (J r))
        (f' := fun r ↦ structConstProd (Sum.inr (w, a)) (I r) (J r))
        (fun r _ ↦ hconj_deriv (I r) (J r))
      simp_rw [hconj0] at hp
      exact hp.smul_const (ω J)
    rw [← hfun] at hd_rhs
    have huniq := (isDiffVec_hasDeriv ((hd I).2 w)
      (skewBasis ℂ N a).val (skewBasis ℂ N a).tr).unique hd_rhs
    rw [show lieDerivSkew ρ (Sum.inr (w, a)) (ω I) =
        lieDeriv (ρCpx ρ w) (skewBasis ℂ N a).val (skewBasis ℂ N a).tr (ω I) from rfl, huniq]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let S_r : Finset (Fin q → ProdSymIdx F₀ N) :=
      Finset.univ.image (fun γ : ProdSymIdx F₀ N ↦ Function.update I r γ)
    have hzero_out : ∀ J ∈ Finset.univ, J ∉ S_r →
        (structConstProd (Sum.inr (w, a)) (I r) (J r) *
          ∏ s ∈ Finset.univ.erase r, if I s = J s then (1 : ℝ) else 0) • ω J = 0 := by
      intro J _ hnot
      have hex : ∃ s ∈ Finset.univ.erase r, I s ≠ J s := by
        by_contra hall
        push Not at hall
        refine hnot (Finset.mem_image.mpr ⟨J r, Finset.mem_univ _, funext fun s ↦ ?_⟩)
        by_cases hs : s = r
        · subst hs; simp
        · rw [Function.update_of_ne hs]
          exact hall s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
      obtain ⟨s, hs, hne⟩ := hex
      have hp0 : (∏ u ∈ Finset.univ.erase r, if I u = J u then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hs (by simp [hne])
      rw [hp0, mul_zero, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ S_r) hzero_out, Finset.sum_image]
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hpr1 : (∏ s ∈ Finset.univ.erase r,
          if I s = Function.update I r γ s then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun s hs ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]; simp
      rw [Function.update_self, hpr1, mul_one]
    · intro γ₁ _ γ₂ _ h
      have := congrFun h r
      simpa using this

private theorem lieDerivSym_comm_unit {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (k : ArchProd F₀ N) (hk : IsUnitaryArch k) (α : ProdSymIdx F₀ N)
    {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    ρ k (lieDerivSym ρ α v) =
      ∑ γ : ProdSymIdx F₀ N, conjMatProd k hk α γ • lieDerivSym ρ γ (ρ k v) := by
  classical
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · let k' : ArchProd F₀ N := mkArch (fun u ↦ if u = w then 1 else k.1 u) k.2
    have hk_eq : k = k' * realFactorHom F₀ N w (k.1 w) :=
      archProd_ext
        (fun u ↦ by
          change k.1 u = (if u = w then 1 else k.1 u) * (realFactorHom F₀ N w (k.1 w)).1 u
          rw [realFactorHom_fst]; by_cases h : u = w <;> simp [h])
        (fun u ↦ by
          change k.2 u = k.2 u * (realFactorHom F₀ N w (k.1 w)).2 u
          rw [realFactorHom_snd, mul_one])
    have hk_act : ∀ x : W, ρ k x = ρ k' (ρReal ρ w (k.1 w) x) := fun x ↦ by
      conv_lhs => rw [hk_eq]
      rw [rep_mul_apply]; rfl
    have hk'_comm : ∀ g u, ρ k' (ρReal ρ w g u) = ρReal ρ w g (ρ k' u) := fun g u ↦ by
      change ρ k' (ρ (realFactorHom F₀ N w g) u) = ρ (realFactorHom F₀ N w g) (ρ k' u)
      rw [← rep_mul_apply, ← rep_mul_apply]
      congr 2
      exact archProd_ext
        (fun x ↦ by
          change (if x = w then 1 else k.1 x) * (realFactorHom F₀ N w g).1 x =
            (realFactorHom F₀ N w g).1 x * (if x = w then 1 else k.1 x)
          rw [realFactorHom_fst]; by_cases hx : x = w <;> simp [hx])
        (fun x ↦ by
          change k.2 x * (realFactorHom F₀ N w g).2 x = (realFactorHom F₀ N w g).2 x * k.2 x
          rw [realFactorHom_snd, mul_one, one_mul])
    have hv_w := gardingProd_subset_real μR μC hunit hsc w hv
    have h1 := lie_conj_sym μR (ρ := ρReal ρ w) (hunit.restrict _)
      (hsc.restrict (realFactorHom F₀ N w)) (k.1 w) (hk.1 w) a hv_w
    have hkw_g := garding_rep μR (ρ := ρReal ρ w) (hsc.restrict (realFactorHom F₀ N w)) (k.1 w) hv_w
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hC0 : ∑ w' : ComplexPlace F₀, ∑ b,
        conjMatProd k hk (Sum.inl (w, a)) (Sum.inr (w', b)) •
          lieDerivSym ρ (Sum.inr (w', b)) (ρ k v) = 0 := by simp [conjMatProd]
    rw [hC0, add_zero, Finset.sum_eq_single w]
    · simp only [conjMatProd, ↓reduceIte]
      rw [hk_act]
      change ρ k' (ρReal ρ w (k.1 w)
        (lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr v)) = _
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]
      congr 1
      have hcomm := (isDiffVec_clm_comm (ρ k') hk'_comm
        (garding_isDiffVec μR (ρ := ρReal ρ w) (hunit.restrict _)
          (hsc.restrict (realFactorHom F₀ N w)) hkw_g)).2
        (symBasis ℝ N b).val (symBasis ℝ N b).tr
      rw [← hcomm, ← hk_act]; rfl
    · intro w' _ hne; simp [conjMatProd, hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · let k' : ArchProd F₀ N := mkArch k.1 (fun u ↦ if u = w then 1 else k.2 u)
    have hk_eq : k = k' * cpxFactorHom F₀ N w (k.2 w) :=
      archProd_ext
        (fun u ↦ by
          change k.1 u = k.1 u * (cpxFactorHom F₀ N w (k.2 w)).1 u
          rw [cpxFactorHom_fst, mul_one])
        (fun u ↦ by
          change k.2 u = (if u = w then 1 else k.2 u) * (cpxFactorHom F₀ N w (k.2 w)).2 u
          rw [cpxFactorHom_snd]; by_cases h : u = w <;> simp [h])
    have hk_act : ∀ x : W, ρ k x = ρ k' (ρCpx ρ w (k.2 w) x) := fun x ↦ by
      conv_lhs => rw [hk_eq]
      rw [rep_mul_apply]; rfl
    have hk'_comm : ∀ g u, ρ k' (ρCpx ρ w g u) = ρCpx ρ w g (ρ k' u) := fun g u ↦ by
      change ρ k' (ρ (cpxFactorHom F₀ N w g) u) = ρ (cpxFactorHom F₀ N w g) (ρ k' u)
      rw [← rep_mul_apply, ← rep_mul_apply]
      congr 2
      exact archProd_ext
        (fun x ↦ by
          change k.1 x * (cpxFactorHom F₀ N w g).1 x = (cpxFactorHom F₀ N w g).1 x * k.1 x
          rw [cpxFactorHom_fst, mul_one, one_mul])
        (fun x ↦ by
          change (if x = w then 1 else k.2 x) * (cpxFactorHom F₀ N w g).2 x =
            (cpxFactorHom F₀ N w g).2 x * (if x = w then 1 else k.2 x)
          rw [cpxFactorHom_snd]; by_cases hx : x = w <;> simp [hx])
    have hv_w := gardingProd_subset_cpx μR μC hunit hsc w hv
    have h1 := lie_conj_sym μC (ρ := ρCpx ρ w) (hunit.restrict _)
      (hsc.restrict (cpxFactorHom F₀ N w)) (k.2 w) (hk.2 w) a hv_w
    have hkw_g := garding_rep μC (ρ := ρCpx ρ w) (hsc.restrict (cpxFactorHom F₀ N w)) (k.2 w) hv_w
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hR0 : ∑ w' : RealPlace F₀, ∑ b,
        conjMatProd k hk (Sum.inr (w, a)) (Sum.inl (w', b)) •
          lieDerivSym ρ (Sum.inl (w', b)) (ρ k v) = 0 := by simp [conjMatProd]
    rw [hR0, zero_add, Finset.sum_eq_single w]
    · simp only [conjMatProd, ↓reduceIte]
      rw [hk_act]
      change ρ k' (ρCpx ρ w (k.2 w)
        (lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr v)) = _
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]
      congr 1
      have hcomm := (isDiffVec_clm_comm (ρ k') hk'_comm
        (garding_isDiffVec μC (ρ := ρCpx ρ w) (hunit.restrict _)
          (hsc.restrict (cpxFactorHom F₀ N w)) hkw_g)).2
        (symBasis ℂ N b).val (symBasis ℂ N b).tr
      rw [← hcomm, ← hk_act]; rfl
    · intro w' _ hne; simp [conjMatProd, hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Finite-sum linearity of `lieDerivSym` on `gardingProdSub` (`\label{prop:br-pkf-forms}`). -/
theorem lieDerivSym_lin_sum {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (α : ProdSymIdx F₀ N) {ι : Type*} (s : Finset ι) (F : ι → W)
    (hF : ∀ i ∈ s, F i ∈ gardingProdSub μR μC ρ) :
    lieDerivSym ρ α (∑ i ∈ s, F i) = ∑ i ∈ s, lieDerivSym ρ α (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rcases α with ⟨w, a⟩ | ⟨w, a⟩
      · exact (hasLieDeriv_zero (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr).eq_lieDeriv
      · exact (hasLieDeriv_zero (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr).eq_lieDeriv
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have h1 := gardingProd_isDiffProd μR μC hunit hsc (hF i (Finset.mem_insert_self i s))
      have h2 := gardingProd_isDiffProd μR μC hunit hsc
        (Submodule.sum_mem _ fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
      rcases α with ⟨w, a⟩ | ⟨w, a⟩
      · have hih := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
        simp only [lieDerivSym_inl] at hih ⊢
        rw [(hasLieDeriv_add (isDiffVec_hasDeriv (h1.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)
          (isDiffVec_hasDeriv (h2.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv, hih]
      · have hih := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
        simp only [lieDerivSym_inr] at hih ⊢
        rw [(hasLieDeriv_add (isDiffVec_hasDeriv (h1.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)
          (isDiffVec_hasDeriv (h2.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv, hih]

/-- Scalar linearity of `lieDerivSym` on `gardingProdSub` (`\label{prop:br-pkf-forms}`). -/
theorem lieDerivSym_lin_smul {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (α : ProdSymIdx F₀ N) (c : ℝ) {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    lieDerivSym ρ α (c • v) = c • lieDerivSym ρ α v := by
  have hd := gardingProd_isDiffProd μR μC hunit hsc hv
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · exact (hasLieDeriv_smul c
      (isDiffVec_hasDeriv (hd.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv
  · exact (hasLieDeriv_smul c
      (isDiffVec_hasDeriv (hd.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv

/-- `mollProdForm` preserves `prodFormSub` (`3 ≤ N`) (`\label{prop:br-pkf-forms}`). -/
theorem mollProdForm_mem {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    {ω : ProdFormSpace F₀ N W q} (hω : ω ∈ prodFormSub ρ q) :
    mollProdForm μR μC ρ q r ω ∈ prodFormSub ρ q := by
  have hlin := mollList_linear_norm μR μC hunit hsc hr (allPlacesList F₀)
  refine ⟨fun σ I ↦ ?_, fun k hk I ↦ ?_⟩
  · change mollProd μR μC ρ r (ω (I ∘ σ)) = _ • mollProd μR μC ρ r (ω I)
    rw [hω.1 σ I]; exact hlin.2.1 _ _
  · change ρ k (mollProd μR μC ρ r (ω I)) = ∑ J, _ • mollProd μR μC ρ r (ω J)
    rw [mollProd_eq_convList, mollList_comm_arch_unit hN μR μC hsc hr k hk _ (ω I), hω.2 k hk I]
    let T := mollListCLM μR μC hunit hsc hr (allPlacesList F₀)
    change T (∑ J, _) = ∑ J, _ • T (ω J)
    rw [map_sum]
    exact Finset.sum_congr rfl fun J _ ↦ map_smul T _ _

/-- `lapProd` preserves `prodFormSub` on Gårding forms (`\label{prop:br-pkf-forms}`). -/
theorem lapProd_mem {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : ProdFormSpace F₀ N W q} (hω : ω ∈ prodFormSub ρ q)
    (hg : IsGardingProdForm μR μC ρ q ω) :
    lapProd ρ q ω ∈ prodFormSub ρ q := by
  have hcas_smul : ∀ (c : ℝ) {v : W}, v ∈ gardingProdSub μR μC ρ →
      casimirProd ρ (c • v) = c • casimirProd ρ v := fun c _ hv ↦ by
    rw [casimirProd_eq_sum, casimirProd_eq_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ casimir_smul μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w)) c (gardingProd_subset_real μR μC hunit hsc w hv)
    · refine Finset.sum_congr rfl fun w _ ↦ casimir_smul μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w)) c (gardingProd_subset_cpx μR μC hunit hsc w hv)
  have hcas_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → W),
      (∀ i ∈ s, F i ∈ gardingProdSub μR μC ρ) →
      casimirProd ρ (∑ i ∈ s, F i) = ∑ i ∈ s, casimirProd ρ (F i) := fun s F hF ↦ by
    simp_rw [casimirProd_eq_sum]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ casimir_sum μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w)) s F
        (fun i hi ↦ gardingProd_subset_real μR μC hunit hsc w (hF i hi))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ casimir_sum μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w)) s F
        (fun i hi ↦ gardingProd_subset_cpx μR μC hunit hsc w (hF i hi))
  refine ⟨fun σ I ↦ ?_, fun k hk I ↦ ?_⟩
  · change casimirProd ρ (ω (I ∘ σ)) = _ • casimirProd ρ (ω I)
    rw [hω.1 σ I, hcas_smul _ (hg I)]
  · change ρ k (casimirProd ρ (ω I)) = ∑ J, _ • casimirProd ρ (ω J)
    rw [← casimirProd_comm_rep μR μC hunit hsc k (hg I), hω.2 k hk I,
      hcas_sum Finset.univ _ fun J _ ↦ Submodule.smul_mem _ _ (hg J)]
    exact Finset.sum_congr rfl fun J _ ↦ hcas_smul _ (hg J)

private def extendZero {q : ℕ} (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv k := Fin.cases rfl (fun i ↦ by simp) k
  right_inv k := Fin.cases rfl (fun i ↦ by simp) k

private theorem extendZero_mul {q : ℕ} (σ τ : Equiv.Perm (Fin q)) :
    extendZero (σ * τ) = extendZero σ * extendZero τ :=
  Equiv.ext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k

private theorem extendZero_swap {q : ℕ} (x y : Fin q) :
    extendZero (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
  refine Equiv.ext fun k ↦ Fin.cases ?_ (fun i ↦ ?_) k
  · change (0 : Fin (q + 1)) = Equiv.swap x.succ y.succ 0
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
  · change (Equiv.swap x y i).succ = Equiv.swap x.succ y.succ i.succ
    by_cases hx : i = x
    · subst hx; simp
    · by_cases hy : i = y
      · subst hy; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (Fin.succ_injective _ h))
            (fun h ↦ hy (Fin.succ_injective _ h))]

private theorem sign_extendZero {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (extendZero σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
      have h1 : extendZero (1 : Equiv.Perm (Fin q)) = 1 :=
        Equiv.ext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
      rw [h1, map_one, map_one]
  | swap_mul σ x y hxy ih =>
      rw [extendZero_mul, extendZero_swap, map_mul, map_mul,
        Equiv.Perm.sign_swap (fun h ↦ hxy (Fin.succ_injective _ h)),
        Equiv.Perm.sign_swap hxy, ih]

/-- `codiffProd` maps Gårding `(q + 1)`-forms into `prodFormSub ρ q`
(`\label{prop:br-pkf-forms}`). -/
theorem codiffProd_mem {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : ProdFormSpace F₀ N W (q + 1)} (hω : ω ∈ prodFormSub ρ (q + 1))
    (hg : IsGardingProdForm μR μC ρ (q + 1) ω) :
    codiffProd ρ q ω ∈ prodFormSub ρ q := by
  classical
  refine ⟨fun σ J ↦ ?_, fun k hk J ↦ ?_⟩
  · change -∑ α, lieDerivSym ρ α (ω (Fin.cons α (J ∘ σ))) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • (-∑ α, lieDerivSym ρ α (ω (Fin.cons α J)))
    rw [smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcomp : Fin.cons α (J ∘ σ) = Fin.cons α J ∘ extendZero σ := by
      funext k; refine Fin.cases rfl (fun i ↦ rfl) k
    rw [hcomp, hω.1 (extendZero σ) (Fin.cons α J), sign_extendZero,
      lieDerivSym_lin_smul μR μC hunit hsc α _ (hg (Fin.cons α J))]
  · change ρ k (-∑ α, lieDerivSym ρ α (ω (Fin.cons α J))) =
      ∑ K, (∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
        (-∑ γ, lieDerivSym ρ γ (ω (Fin.cons γ K)))
    rw [map_neg, map_sum]
    have hterm : ∀ α, ρ k (lieDerivSym ρ α (ω (Fin.cons α J))) =
        ∑ γ, ∑ β, ∑ K : Fin q → ProdSymIdx F₀ N,
          (conjMatProd k hk α γ * conjMatProd k hk α β *
            ∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
            lieDerivSym ρ γ (ω (Fin.cons β K)) := fun α ↦ by
      rw [lieDerivSym_comm_unit μR μC hunit hsc k hk α (hg (Fin.cons α J)),
        hω.2 k hk (Fin.cons α J)]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [lieDerivSym_lin_sum μR μC hunit hsc γ _ _ fun L _ ↦ Submodule.smul_mem _ _ (hg L),
        Finset.smul_sum]
      have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) (0 : Fin (q + 1)))
        (fun p : ProdSymIdx F₀ N × (Fin q → ProdSymIdx F₀ N) ↦
          conjMatProd k hk α γ • lieDerivSym ρ γ
            ((∏ r : Fin (q + 1),
                conjMatProd k hk (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) α J r)
                  (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r)) •
              ω (Fin.cons p.1 p.2)))
        (fun L : Fin (q + 1) → ProdSymIdx F₀ N ↦
          conjMatProd k hk α γ • lieDerivSym ρ γ
            ((∏ r : Fin (q + 1),
                conjMatProd k hk (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) α J r) (L r)) • ω L))
        (fun p ↦ by
          have heq : (0 : Fin (q + 1)).insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 =
              Fin.cons p.1 p.2 := funext fun r ↦ by
            refine Fin.cases ?_ (fun i ↦ ?_) r
            · exact Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N) 0 p.1 p.2
            · simp
          change conjMatProd k hk α γ • lieDerivSym ρ γ
              ((∏ r : Fin (q + 1),
                  conjMatProd k hk (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) α J r)
                    (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r)) • ω (Fin.cons p.1 p.2)) =
            conjMatProd k hk α γ • lieDerivSym ρ γ
              ((∏ r : Fin (q + 1),
                  conjMatProd k hk (Fin.cons (α := fun _ ↦ ProdSymIdx F₀ N) α J r)
                    ((0 : Fin (q + 1)).insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r)) •
                ω ((0 : Fin (q + 1)).insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2))
          rw [heq])
      rw [← hbi, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
      rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [lieDerivSym_lin_smul μR μC hunit hsc γ _ (hg (Fin.cons β K)), smul_smul, mul_assoc]
    simp_rw [hterm]
    have hswap : ∑ α, ∑ γ, ∑ β, ∑ K : Fin q → ProdSymIdx F₀ N,
        (conjMatProd k hk α γ * conjMatProd k hk α β *
          ∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
          lieDerivSym ρ γ (ω (Fin.cons β K)) =
        ∑ K : Fin q → ProdSymIdx F₀ N, (∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
          ∑ γ, lieDerivSym ρ γ (ω (Fin.cons γ K)) := by
      rw [Finset.sum_comm]
      have h1 : ∀ γ, ∑ α, ∑ β, ∑ K : Fin q → ProdSymIdx F₀ N,
          (conjMatProd k hk α γ * conjMatProd k hk α β *
            ∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
            lieDerivSym ρ γ (ω (Fin.cons β K)) =
          ∑ K : Fin q → ProdSymIdx F₀ N, (∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
            lieDerivSym ρ γ (ω (Fin.cons γ K)) := fun γ ↦ by
        rw [Finset.sum_comm]
        have h2 : ∀ β, ∑ α, ∑ K : Fin q → ProdSymIdx F₀ N,
            (conjMatProd k hk α γ * conjMatProd k hk α β *
              ∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
              lieDerivSym ρ γ (ω (Fin.cons β K)) =
            ∑ K : Fin q → ProdSymIdx F₀ N,
              ((if γ = β then (1 : ℝ) else 0) * ∏ r : Fin q, conjMatProd k hk (J r) (K r)) •
                lieDerivSym ρ γ (ω (Fin.cons β K)) := fun β ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [← Finset.sum_smul, ← Finset.sum_mul, conjMatProd_orth k hk γ β]
        simp_rw [h2]
        rw [Finset.sum_eq_single γ]
        · simp
        · intro β _ hne; exact Finset.sum_eq_zero fun K _ ↦ by simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ ↦ (Finset.smul_sum).symm
    rw [hswap, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun K _ ↦ (smul_neg _ _).symm

/-- `extProd` maps Gårding `q`-forms into `prodFormSub ρ (q + 1)` (`\label{prop:br-pkf-forms}`). -/
theorem extProd_mem {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : ProdFormSpace F₀ N W q} (hη : η ∈ prodFormSub ρ q)
    (hg : IsGardingProdForm μR μC ρ q η) :
    extProd ρ q η ∈ prodFormSub ρ (q + 1) := by
  classical
  refine ⟨fun σ I ↦ ?_, fun k hk I ↦ ?_⟩
  · change ∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) •
        lieDerivSym ρ (I (σ r)) (η (I ∘ σ ∘ r.succAbove)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ∑ s : Fin (q + 1), ((-1 : ℝ) ^ (s : ℕ)) • lieDerivSym ρ (I s) (η (I ∘ s.succAbove))
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv σ _ _ fun r ↦ ?_
    let τ : Equiv.Perm (Fin (q + 1)) := (cycleToZero (σ r))⁻¹ * σ * cycleToZero r
    have hτ0 : τ 0 = 0 := by
      change (cycleToZero (σ r)).symm (σ (cycleToZero r 0)) = 0
      rw [cycleToZero_zero]
      conv_lhs => arg 2; rw [← cycleToZero_zero (σ r)]
      exact Equiv.symm_apply_apply (cycleToZero (σ r)) 0
    have hτ_symm0 : τ.symm 0 = 0 := by
      conv_lhs => rw [← hτ0]
      exact Equiv.symm_apply_apply τ 0
    let τ_sub : Equiv.Perm (Fin q) :=
      { toFun := fun i ↦ (τ i.succ).pred
          (fun h0 ↦ Fin.succ_ne_zero i (τ.injective (h0.trans hτ0.symm)))
        invFun := fun i ↦ (τ.symm i.succ).pred
          (fun h0 ↦ Fin.succ_ne_zero i (τ.symm.injective (h0.trans hτ_symm0.symm)))
        left_inv := fun i ↦ by simp [Fin.pred_succ]
        right_inv := fun i ↦ by simp [Fin.pred_succ] }
    have hτ_succ : ∀ i : Fin q, τ i.succ = (τ_sub i).succ := fun i ↦ by simp [τ_sub]
    have hτ_eq : τ = extendZero τ_sub :=
      Equiv.ext fun x ↦ Fin.cases hτ0 (fun i ↦ hτ_succ i) x
    have hsign_τ : ((Equiv.Perm.sign τ_sub : ℤ) : ℝ) =
        ((-1 : ℝ) ^ (σ r : ℕ)) * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((-1 : ℝ) ^ (r : ℕ)) := by
      have hs : ((Equiv.Perm.sign τ_sub : ℤ) : ℝ) = ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
        rw [hτ_eq, sign_extendZero]
      rw [hs]
      simp only [τ, map_mul, map_inv, Units.val_mul, Int.cast_mul, sign_cycleToZero]
      have hinv_s : (((Equiv.Perm.sign (cycleToZero (σ r)))⁻¹ : ℤˣ) : ℝ) =
          ((-1 : ℝ) ^ (σ r : ℕ)) := by
        rw [Int.units_inv_eq_self, sign_cycleToZero]
      rw [hinv_s]
    have hcomp : I ∘ σ ∘ r.succAbove = (I ∘ (σ r).succAbove) ∘ τ_sub := by
      funext i
      have h1 : σ (r.succAbove i) = (σ r).succAbove (τ_sub i) := by
        rw [← cycleToZero_succ r i, ← cycleToZero_succ (σ r) (τ_sub i), ← hτ_succ i]
        simp [τ]
      simp [Function.comp_apply, h1]
    rw [hcomp, hη.1 τ_sub (I ∘ (σ r).succAbove),
      lieDerivSym_lin_smul μR μC hunit hsc (I (σ r)) _ (hg (I ∘ (σ r).succAbove)),
      hsign_τ, smul_smul, smul_smul]
    congr 1
    have hsq : ((-1 : ℝ) ^ (r : ℕ)) * ((-1 : ℝ) ^ (r : ℕ)) = 1 := by rw [← mul_pow]; simp
    calc ((-1 : ℝ) ^ (r : ℕ)) *
          (((-1 : ℝ) ^ (σ r : ℕ)) * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((-1 : ℝ) ^ (r : ℕ)))
        = (((-1 : ℝ) ^ (r : ℕ)) * ((-1 : ℝ) ^ (r : ℕ))) *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((-1 : ℝ) ^ (σ r : ℕ))) := by ring
      _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((-1 : ℝ) ^ (σ r : ℕ)) := by rw [hsq, one_mul]
  · change ρ k (∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) •
        lieDerivSym ρ (I r) (η (I ∘ r.succAbove))) =
      ∑ J : Fin (q + 1) → ProdSymIdx F₀ N,
        (∏ s : Fin (q + 1), conjMatProd k hk (I s) (J s)) •
          ∑ r : Fin (q + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (J r) (η (J ∘ r.succAbove))
    rw [map_sum]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, lieDerivSym_comm_unit μR μC hunit hsc k hk (I r) (hg (I ∘ r.succAbove)),
      hη.2 k hk (I ∘ r.succAbove)]
    have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) r)
      (fun p : ProdSymIdx F₀ N × (Fin q → ProdSymIdx F₀ N) ↦
        (∏ s : Fin (q + 1),
            conjMatProd k hk (I s) (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 s)) •
          ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ p.1 (η p.2))
      (fun J : Fin (q + 1) → ProdSymIdx F₀ N ↦
        (∏ s : Fin (q + 1), conjMatProd k hk (I s) (J s)) •
          ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (J r) (η (J ∘ r.succAbove)))
      (fun p ↦ by
        have hsame : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r = p.1 :=
          Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2
        have hcomp : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 ∘ r.succAbove = p.2 :=
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2 i
        change (∏ s : Fin (q + 1),
              conjMatProd k hk (I s) (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 s)) •
            ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ p.1 (η p.2) =
          (∏ s : Fin (q + 1),
              conjMatProd k hk (I s) (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 s)) •
            ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ
              (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r)
              (η (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 ∘ r.succAbove))
        rw [hsame, hcomp])
    rw [← hbi, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [lieDerivSym_lin_sum μR μC hunit hsc γ _ _ fun K _ ↦ Submodule.smul_mem _ _ (hg K),
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [lieDerivSym_lin_smul μR μC hunit hsc γ _ (hg K), smul_smul, smul_smul, smul_smul]
    congr 1
    have hprod : ∏ s : Fin (q + 1),
          conjMatProd k hk (I s) (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) γ K s) =
        conjMatProd k hk (I r) γ * ∏ i : Fin q, conjMatProd k hk (I (r.succAbove i)) (K i) := by
      rw [Fin.prod_univ_succAbove _ r,
        Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N)]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N)]
    rw [hprod]; simp only [Function.comp_apply]; ring


/-- Ground witness over `ℚ` at rank `12` exercising `prodFormSub`
(`\label{prop:br-pkf-ground}`). -/
theorem ground_product_kuga_forms (ρ : ContRepresentation ℝ (ArchProd ℚ 12) ℝ) :
    (0 : ProdFormSpace ℚ 12 ℝ 3) ∈ prodFormSub ρ 3 :=
  Submodule.zero_mem _

end PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms

end
