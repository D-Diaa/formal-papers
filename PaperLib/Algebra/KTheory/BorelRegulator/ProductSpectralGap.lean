/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
public import PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Product Lie Indices and Infinitesimal Kazhdan Spectral Gap on `ArchProd F₀ N`

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`ArchimedeanProductSiegel`, `LieSpectralGap`, and `InvariantComplement`, the archimedean product
Cartan indices, factor embeddings, infinitesimal Lie derivatives, product Casimir operator, and
the uniform product infinitesimal Kazhdan spectral gap (`prod_lie_gap_bound`) for `3 ≤ N`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap

/-! ### 1. Product Lie Indices, Factor Restrictions, and Product Kazhdan Spectral Gap -/

/-- Tagged infinite place `RealPlace F₀ ⊕ ComplexPlace F₀` (`\label{def:br-psg-indices}`). -/
abbrev ProdPlace (F₀ : Type) [Field F₀] : Type :=
  RealPlace F₀ ⊕ ComplexPlace F₀

/-- Orthonormal Cartan `𝔭`-basis index across all archimedean places of `F₀`
(`\label{def:br-psg-indices}`). -/
abbrev ProdSymIdx (F₀ : Type) [Field F₀] (N : ℕ) : Type :=
  (RealPlace F₀ × Fin (Module.finrank ℝ (SymLie ℝ N))) ⊕
    (ComplexPlace F₀ × Fin (Module.finrank ℝ (SymLie ℂ N)))

/-- Orthonormal Cartan `𝔨`-basis index across all archimedean places of `F₀`
(`\label{def:br-psg-indices}`). -/
abbrev ProdSkewIdx (F₀ : Type) [Field F₀] (N : ℕ) : Type :=
  (RealPlace F₀ × Fin (Module.finrank ℝ (SkewLie ℝ N))) ⊕
    (ComplexPlace F₀ × Fin (Module.finrank ℝ (SkewLie ℂ N)))

/-- Continuous embedding of the real place factor `SL(N, ℝ)` into `ArchProd F₀ N`
(`\label{def:br-psg-indices}`). -/
@[expose]
def realFactorHom (F₀ : Type) [Field F₀] (N : ℕ) (w : RealPlace F₀) :
    Matrix.SpecialLinearGroup (Fin N) ℝ →ₜ* ArchProd F₀ N := by
  classical
  refine
    { toFun := fun g ↦ (fun v ↦ if v = w then g else 1, fun _ ↦ 1)
      map_one' := by
        apply Prod.ext
        · funext v; simp only [ite_self]; rfl
        · funext v; rfl
      map_mul' := fun g₁ g₂ ↦ by
        apply Prod.ext
        · funext v
          change (if v = w then g₁ * g₂ else 1) =
            (if v = w then g₁ else 1) * (if v = w then g₂ else 1)
          by_cases h : v = w <;> simp [h]
        · funext v; change (1 : Matrix.SpecialLinearGroup (Fin N) ℂ) = 1 * 1; simp
      continuous_toFun := by
        refine Continuous.prodMk ?_ continuous_const
        refine continuous_pi fun v ↦ ?_
        by_cases h : v = w
        · simp only [h, ↓reduceIte]; exact continuous_id
        · simp only [h, ↓reduceIte]; exact continuous_const }

/-- Continuous embedding of the complex place factor `SL(N, ℂ)` into `ArchProd F₀ N`
(`\label{def:br-psg-indices}`). -/
@[expose]
def cpxFactorHom (F₀ : Type) [Field F₀] (N : ℕ) (w : ComplexPlace F₀) :
    Matrix.SpecialLinearGroup (Fin N) ℂ →ₜ* ArchProd F₀ N := by
  classical
  refine
    { toFun := fun g ↦ (fun _ ↦ 1, fun v ↦ if v = w then g else 1)
      map_one' := by
        apply Prod.ext
        · funext v; rfl
        · funext v; simp only [ite_self]; rfl
      map_mul' := fun g₁ g₂ ↦ by
        apply Prod.ext
        · funext v; change (1 : Matrix.SpecialLinearGroup (Fin N) ℝ) = 1 * 1; simp
        · funext v
          change (if v = w then g₁ * g₂ else 1) =
            (if v = w then g₁ else 1) * (if v = w then g₂ else 1)
          by_cases h : v = w <;> simp [h]
      continuous_toFun := by
        refine Continuous.prodMk continuous_const ?_
        refine continuous_pi fun v ↦ ?_
        by_cases h : v = w
        · simp only [h, ↓reduceIte]; exact continuous_id
        · simp only [h, ↓reduceIte]; exact continuous_const }

/-- Distinct real-place factor embeddings commute (`\label{prop:br-psg-factors}`). -/
theorem realFactorHom_comm_ne {F₀ : Type} [Field F₀] {N : ℕ}
    {w₁ w₂ : RealPlace F₀} (hne : w₁ ≠ w₂)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin N) ℝ) :
    realFactorHom F₀ N w₁ g₁ * realFactorHom F₀ N w₂ g₂ =
      realFactorHom F₀ N w₂ g₂ * realFactorHom F₀ N w₁ g₁ := by
  classical
  apply Prod.ext
  · funext v
    change (if v = w₁ then g₁ else 1) * (if v = w₂ then g₂ else 1) =
      (if v = w₂ then g₂ else 1) * (if v = w₁ then g₁ else 1)
    by_cases h1 : v = w₁
    · subst h1; simp [hne]
    · simp [h1]
  · funext v; change (1 : Matrix.SpecialLinearGroup (Fin N) ℂ) * 1 = 1 * 1; rfl

/-- Distinct complex-place factor embeddings commute (`\label{prop:br-psg-factors}`). -/
theorem cpxFactorHom_comm_ne {F₀ : Type} [Field F₀] {N : ℕ}
    {w₁ w₂ : ComplexPlace F₀} (hne : w₁ ≠ w₂)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin N) ℂ) :
    cpxFactorHom F₀ N w₁ g₁ * cpxFactorHom F₀ N w₂ g₂ =
      cpxFactorHom F₀ N w₂ g₂ * cpxFactorHom F₀ N w₁ g₁ := by
  classical
  apply Prod.ext
  · funext v; change (1 : Matrix.SpecialLinearGroup (Fin N) ℝ) * 1 = 1 * 1; rfl
  · funext v
    change (if v = w₁ then g₁ else 1) * (if v = w₂ then g₂ else 1) =
      (if v = w₂ then g₂ else 1) * (if v = w₁ then g₁ else 1)
    by_cases h1 : v = w₁
    · subst h1; simp [hne]
    · simp [h1]

/-- Real- and complex-place factor embeddings commute (`\label{prop:br-psg-factors}`). -/
theorem realFactorHom_comm_cpx {F₀ : Type} [Field F₀] {N : ℕ}
    (w₁ : RealPlace F₀) (w₂ : ComplexPlace F₀)
    (g₁ : Matrix.SpecialLinearGroup (Fin N) ℝ) (g₂ : Matrix.SpecialLinearGroup (Fin N) ℂ) :
    realFactorHom F₀ N w₁ g₁ * cpxFactorHom F₀ N w₂ g₂ =
      cpxFactorHom F₀ N w₂ g₂ * realFactorHom F₀ N w₁ g₁ := by
  classical
  apply Prod.ext
  · funext v
    change (if v = w₁ then g₁ else 1) * 1 = 1 * (if v = w₁ then g₁ else 1)
    simp
  · funext v
    change 1 * (if v = w₂ then g₂ else 1) = (if v = w₂ then g₂ else 1) * 1
    simp

/-- Restriction of a continuous representation of `ArchProd F₀ N` to a real place `w`
(`\label{def:br-psg-indices}`). -/
@[expose]
def ρReal {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (w : RealPlace F₀) :
    ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℝ) W :=
  ρ.restrict (realFactorHom F₀ N w).toMonoidHom

/-- Restriction of a continuous representation of `ArchProd F₀ N` to a complex place `w`
(`\label{def:br-psg-indices}`). -/
@[expose]
def ρCpx {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (w : ComplexPlace F₀) :
    ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℂ) W :=
  ρ.restrict (cpxFactorHom F₀ N w).toMonoidHom

/-- Infinitesimal Lie derivative along a Cartan `𝔭`-basis vector `α : ProdSymIdx F₀ N`
(`\label{def:br-psg-indices}`). -/
@[expose]
def lieDerivSym {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) : ProdSymIdx F₀ N → W → W
  | Sum.inl (w, a), v => lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr v
  | Sum.inr (w, a), v => lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr v

/-- Evaluation of `lieDerivSym` at a real-place Cartan basis index
(`\label{def:br-psg-indices}`). -/
@[simp]
theorem lieDerivSym_inl {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (w : RealPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℝ N))) (v : W) :
    lieDerivSym ρ (Sum.inl (w, a)) v =
      lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr v := rfl

/-- Evaluation of `lieDerivSym` at a complex-place Cartan basis index
(`\label{def:br-psg-indices}`). -/
@[simp]
theorem lieDerivSym_inr {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (w : ComplexPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℂ N))) (v : W) :
    lieDerivSym ρ (Sum.inr (w, a)) v =
      lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr v := rfl

/-- Infinitesimal Lie derivative along a Cartan `𝔨`-basis vector `β : ProdSkewIdx F₀ N`
(`\label{def:br-psg-indices}`). -/
@[expose]
def lieDerivSkew {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) : ProdSkewIdx F₀ N → W → W
  | Sum.inl (w, r), v => lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr v
  | Sum.inr (w, r), v => lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr v

/-- Evaluation of `lieDerivSkew` at a real-place skew basis index
(`\label{def:br-psg-indices}`). -/
@[simp]
theorem lieDerivSkew_inl {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (w : RealPlace F₀)
    (r : Fin (Module.finrank ℝ (SkewLie ℝ N))) (v : W) :
    lieDerivSkew ρ (Sum.inl (w, r)) v =
      lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr v := rfl

/-- Evaluation of `lieDerivSkew` at a complex-place skew basis index
(`\label{def:br-psg-indices}`). -/
@[simp]
theorem lieDerivSkew_inr {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (w : ComplexPlace F₀)
    (r : Fin (Module.finrank ℝ (SkewLie ℂ N))) (v : W) :
    lieDerivSkew ρ (Sum.inr (w, r)) v =
      lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr v := rfl

/-- Simultaneous factorwise `C¹` differentiability predicate on `ArchProd F₀ N`
(`\label{def:br-psg-indices}`). -/
@[expose]
def IsDiffProd {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (v : W) : Prop :=
  (∀ w : RealPlace F₀, IsDiffVec (ρReal ρ w) v) ∧
    (∀ w : ComplexPlace F₀, IsDiffVec (ρCpx ρ w) v)

/-- Product Casimir operator summed across all infinite places of `F₀`
(`\label{def:br-psg-indices}`). -/
@[expose]
def casimirProd {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (v : W) : W :=
  (∑ w : RealPlace F₀, casimirOp (ρReal ρ w) v) +
    (∑ w : ComplexPlace F₀, casimirOp (ρCpx ρ w) v)

/-- Placewise sum expansion of `casimirProd` (`\label{def:br-psg-indices}`). -/
theorem casimirProd_eq_sum {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (v : W) :
    casimirProd ρ v =
      (∑ w : RealPlace F₀, casimirOp (ρReal ρ w) v) +
        (∑ w : ComplexPlace F₀, casimirOp (ρCpx ρ w) v) := rfl

/-- Unitary compactness predicate on `ArchProd F₀ N` (`\label{def:br-psg-indices}`). -/
@[expose]
def IsUnitaryArch {F₀ : Type} [Field F₀] {N : ℕ}
    (k : ArchProd F₀ N) : Prop :=
  (∀ w : RealPlace F₀, (k.1 w).1ᴴ * (k.1 w).1 = 1) ∧
    (∀ w : ComplexPlace F₀, (k.2 w).1ᴴ * (k.2 w).1 = 1)

private def mkArch {F₀ : Type} [Field F₀] {N : ℕ}
    (fR : RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ)
    (fC : ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) : ArchProd F₀ N :=
  (fR, fC)

private theorem arch_invariants_of_factors {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W} {v : W}
    (hR : ∀ (w : RealPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℝ), ρReal ρ w g v = v)
    (hC : ∀ (w : ComplexPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℂ), ρCpx ρ w g v = v) :
    v ∈ ρ.invariants := by
  classical
  intro g
  have hfacR : ∀ (s : Finset (RealPlace F₀)),
      ρ (mkArch (fun u ↦ if u ∈ s then g.1 u else 1) (fun _ ↦ 1)) v = v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h1 : mkArch
            (fun u : RealPlace F₀ ↦ if u ∈ (∅ : Finset (RealPlace F₀)) then g.1 u else 1)
            (fun _ : ComplexPlace F₀ ↦ 1) = (1 : ArchProd F₀ N) := by
          apply Prod.ext
          · funext u; simp only [Finset.notMem_empty, ↓reduceIte]; rfl
          · funext u; rfl
        rw [h1, rep_one_apply]
    | insert w s hw ih =>
        have hmul : mkArch (fun u ↦ if u ∈ insert w s then g.1 u else 1) (fun _ ↦ 1) =
            mkArch (fun u ↦ if u ∈ s then g.1 u else 1) (fun _ ↦ 1) *
              realFactorHom F₀ N w (g.1 w) := by
          apply Prod.ext
          · funext u
            change (if u ∈ insert w s then g.1 u else 1) =
              (if u ∈ s then g.1 u else 1) * (if u = w then g.1 w else 1)
            by_cases hu : u = w
            · subst hu; simp [hw]
            · simp [hu]
          · funext u; change (1 : Matrix.SpecialLinearGroup (Fin N) ℂ) = 1 * 1; simp
        rw [hmul, rep_mul_apply, show ρ (realFactorHom F₀ N w (g.1 w)) v = v from hR w (g.1 w), ih]
  have hfacC : ∀ (s : Finset (ComplexPlace F₀)),
      ρ (mkArch (fun _ ↦ 1) (fun u ↦ if u ∈ s then g.2 u else 1)) v = v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h1 : mkArch (fun _ : RealPlace F₀ ↦ 1)
            (fun u : ComplexPlace F₀ ↦ if u ∈ (∅ : Finset (ComplexPlace F₀)) then g.2 u else 1) =
            (1 : ArchProd F₀ N) := by
          apply Prod.ext
          · funext u; rfl
          · funext u; simp only [Finset.notMem_empty, ↓reduceIte]; rfl
        rw [h1, rep_one_apply]
    | insert w s hw ih =>
        have hmul : mkArch (fun _ ↦ 1) (fun u ↦ if u ∈ insert w s then g.2 u else 1) =
            mkArch (fun _ ↦ 1) (fun u ↦ if u ∈ s then g.2 u else 1) *
              cpxFactorHom F₀ N w (g.2 w) := by
          apply Prod.ext
          · funext u; change (1 : Matrix.SpecialLinearGroup (Fin N) ℝ) = 1 * 1; simp
          · funext u
            change (if u ∈ insert w s then g.2 u else 1) =
              (if u ∈ s then g.2 u else 1) * (if u = w then g.2 w else 1)
            by_cases hu : u = w
            · subst hu; simp [hw]
            · simp [hu]
        rw [hmul, rep_mul_apply, show ρ (cpxFactorHom F₀ N w (g.2 w)) v = v from hC w (g.2 w), ih]
  have hg : g = mkArch (fun u ↦ if u ∈ (Finset.univ : Finset (RealPlace F₀)) then g.1 u else 1)
      (fun _ ↦ 1) *
      mkArch (fun _ ↦ 1)
        (fun u ↦ if u ∈ (Finset.univ : Finset (ComplexPlace F₀)) then g.2 u else 1) := by
    apply Prod.ext
    · funext u; change g.1 u = (if u ∈ (Finset.univ : Finset (RealPlace F₀)) then g.1 u else 1) * 1
      simp
    · funext u
      change g.2 u = 1 * (if u ∈ (Finset.univ : Finset (ComplexPlace F₀)) then g.2 u else 1)
      simp
  rw [hg, rep_mul_apply, hfacC Finset.univ, hfacR Finset.univ]

private def placeEnergy {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (v : W) : ProdPlace F₀ → ℝ
  | Sum.inl w =>
      (∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
          ‖lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr v‖ ^ 2) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie ℝ N)),
          ‖lieDeriv (ρReal ρ w) (skewBasis ℝ N r).val (skewBasis ℝ N r).tr v‖ ^ 2)
  | Sum.inr w =>
      (∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
          ‖lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr v‖ ^ 2) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie ℂ N)),
          ‖lieDeriv (ρCpx ρ w) (skewBasis ℂ N r).val (skewBasis ℂ N r).tr v‖ ^ 2)

private theorem placeEnergy_nonneg {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (v : W) (p : ProdPlace F₀) :
    0 ≤ placeEnergy ρ v p := by
  cases p with
  | inl w => unfold placeEnergy; positivity
  | inr w => unfold placeEnergy; positivity

private def placeFixed {F₀ : Type} [Field F₀] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (v : W) : ProdPlace F₀ → Prop
  | Sum.inl w => v ∈ (ρReal ρ w).invariants
  | Sum.inr w => v ∈ (ρCpx ρ w).invariants

/-- Continuous intertwining linear maps preserve `IsDiffVec` and commute with `lieDeriv`
(`\label{prop:br-psg-factors}`). -/
theorem isDiffVec_clm_comm {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    {ρ₁ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W₁}
    {ρ₂ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W₂}
    (T : W₁ →L[ℝ] W₂) (hT : ∀ g v, T (ρ₁ g v) = ρ₂ g (T v))
    {v : W₁} (hv : IsDiffVec ρ₁ v) :
    IsDiffVec ρ₂ (T v) ∧
      ∀ (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0),
        lieDeriv ρ₂ Y hY (T v) = T (lieDeriv ρ₁ Y hY v) := by
  obtain ⟨L, hL⟩ := hv
  have hderiv : ∀ (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0),
      HasLieDeriv ρ₂ Y hY (T v) (T (L Y)) := fun Y hY ↦ by
    have hcomp := T.hasFDerivAt.comp_hasDerivAt 0 (hL Y hY)
    refine hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact (hT _ v).symm
  refine ⟨⟨T.toLinearMap.comp L, hderiv⟩, fun Y hY ↦ ?_⟩
  rw [(hderiv Y hY).eq_lieDeriv, (hL Y hY).eq_lieDeriv]

private theorem prod_gap_ind {F₀ : Type} [Field F₀] {N : ℕ} (hN : 3 ≤ N) :
    ∀ (S : Finset (ProdPlace F₀))
      {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
      {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
      (_hunit : ρ.IsUnitary) (_hsc : ρ.IsJointlyContinuous)
      (_hfix : ∀ u : W, (∀ p ∈ S, placeFixed ρ u p) → u = 0)
      {v : W} (_hv : IsDiffProd ρ v),
      ‖v‖ ^ 2 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) * ∑ p ∈ S, placeEnergy ρ v p := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro W _ _ _ ρ _ _ hfix v _
      have hv0 : v = 0 := hfix v fun _ h ↦ False.elim (Finset.notMem_empty _ h)
      simp [hv0]
  | insert p₀ S hp₀ ih =>
      intro W _ _ _ ρ hunit hsc hfix v hv
      let C₀ : ℝ := 3600 * (2 * (3 * Real.log 4) ^ 2 + 1)
      have hC₀_nn : 0 ≤ C₀ := by positivity
      let K : Submodule ℝ W :=
        match p₀ with
        | Sum.inl w₀ => (ρReal ρ w₀).invariants
        | Sum.inr w₀ => (ρCpx ρ w₀).invariants
      have hK_closed : IsClosed (K : Set W) := by
        cases p₀ with
        | inl w₀ =>
            have heq : ((ρReal ρ w₀).invariants : Set W) =
                ⋂ g : Matrix.SpecialLinearGroup (Fin N) ℝ, { u : W | ρReal ρ w₀ g u = u } := by
              ext u; simp [ContRepresentation.mem_invariants]
            rw [show (K : Set W) = ((ρReal ρ w₀).invariants : Set W) from rfl, heq]
            exact isClosed_iInter fun g ↦ isClosed_eq (ρReal ρ w₀ g).continuous continuous_id
        | inr w₀ =>
            have heq : ((ρCpx ρ w₀).invariants : Set W) =
                ⋂ g : Matrix.SpecialLinearGroup (Fin N) ℂ, { u : W | ρCpx ρ w₀ g u = u } := by
              ext u; simp [ContRepresentation.mem_invariants]
            rw [show (K : Set W) = ((ρCpx ρ w₀).invariants : Set W) from rfl, heq]
            exact isClosed_iInter fun g ↦ isClosed_eq (ρCpx ρ w₀ g).continuous continuous_id
      let _ : CompleteSpace K := hK_closed.completeSpace_coe
      let _ : CompleteSpace Kᗮ := (K.isClosed_orthogonal).completeSpace_coe
      let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
      let _ : Kᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Kᗮ
      have hK_inv : ∀ (g : ArchProd F₀ N), ∀ u ∈ K, ρ g u ∈ K := by
        intro g u hu
        cases p₀ with
        | inl w₀ =>
            intro h
            have h1 : realFactorHom F₀ N w₀ h * g =
                g * realFactorHom F₀ N w₀ ((g.1 w₀)⁻¹ * h * g.1 w₀) := by
              apply Prod.ext
              · funext x
                change (if x = w₀ then h else 1) * g.1 x =
                  g.1 x * (if x = w₀ then (g.1 w₀)⁻¹ * h * g.1 w₀ else 1)
                by_cases hx : x = w₀
                · subst hx; simp [mul_assoc]
                · simp [hx]
              · funext x; change 1 * g.2 x = g.2 x * 1; simp
            change ρ (realFactorHom F₀ N w₀ h) (ρ g u) = ρ g u
            rw [← rep_mul_apply, h1, rep_mul_apply]
            have hfix_u := hu ((g.1 w₀)⁻¹ * h * g.1 w₀)
            exact congrArg (ρ g) hfix_u
        | inr w₀ =>
            intro h
            have h1 : cpxFactorHom F₀ N w₀ h * g =
                g * cpxFactorHom F₀ N w₀ ((g.2 w₀)⁻¹ * h * g.2 w₀) := by
              apply Prod.ext
              · funext x; change 1 * g.1 x = g.1 x * 1; simp
              · funext x
                change (if x = w₀ then h else 1) * g.2 x =
                  g.2 x * (if x = w₀ then (g.2 w₀)⁻¹ * h * g.2 w₀ else 1)
                by_cases hx : x = w₀
                · subst hx; simp [mul_assoc]
                · simp [hx]
            change ρ (cpxFactorHom F₀ N w₀ h) (ρ g u) = ρ g u
            rw [← rep_mul_apply, h1, rep_mul_apply]
            have hfix_u := hu ((g.2 w₀)⁻¹ * h * g.2 w₀)
            exact congrArg (ρ g) hfix_u
      have hKorth_inv : ∀ (g : ArchProd F₀ N), ∀ u ∈ Kᗮ, ρ g u ∈ Kᗮ := fun g _ hu ↦
        hunit.apply_mem_orthogonal hK_inv g hu
      let ρK : ContRepresentation ℝ (ArchProd F₀ N) K := ρ.subrepresentation K hK_inv
      let ρO : ContRepresentation ℝ (ArchProd F₀ N) Kᗮ := ρ.subrepresentation Kᗮ hKorth_inv
      have hρK_unit : ρK.IsUnitary := hunit.subrepresentation hK_inv
      have hρO_unit : ρO.IsUnitary := hunit.subrepresentation hKorth_inv
      have hρK_sc : ρK.IsJointlyContinuous := hsc.subrepresentation K hK_inv
      have hρO_sc : ρO.IsJointlyContinuous := hsc.subrepresentation Kᗮ hKorth_inv
      let PK : W →L[ℝ] K := K.orthogonalProjectionOnto
      let PO : W →L[ℝ] Kᗮ := Kᗮ.orthogonalProjectionOnto
      have hPK_comm : ∀ g u, PK (ρ g u) = ρK g (PK u) := fun g u ↦ Subtype.ext <| by
        rw [ContRepresentation.coe_subrepresentation_apply]
        simpa only [PK, Submodule.starProjection_apply] using
          hunit.starProjection_apply_comm hK_inv g u
      have hPO_comm : ∀ g u, PO (ρ g u) = ρO g (PO u) := fun g u ↦ Subtype.ext <| by
        rw [ContRepresentation.coe_subrepresentation_apply]
        simpa only [PO, Submodule.starProjection_apply] using
          hunit.starProjection_apply_comm hKorth_inv g u
      have hpyth : ∀ u : W, ‖u‖ ^ 2 = ‖PK u‖ ^ 2 + ‖PO u‖ ^ 2 := fun u ↦ by
        have hsum : (PK u : W) + (PO u : W) = u := by
          simpa only [PK, PO, Submodule.starProjection_apply] using
            Submodule.starProjection_add_starProjection_orthogonal (K := K) u
        have horth : inner ℝ (PK u : W) (PO u : W) = 0 :=
          Submodule.inner_right_of_mem_orthogonal (PK u).2 (PO u).2
        calc ‖u‖ ^ 2 = ‖(PK u : W) + (PO u : W)‖ ^ 2 := by rw [hsum]
          _ = ‖(PK u : W)‖ ^ 2 + 2 * inner ℝ (PK u : W) (PO u : W) + ‖(PO u : W)‖ ^ 2 :=
              norm_add_sq_real _ _
          _ = ‖PK u‖ ^ 2 + ‖PO u‖ ^ 2 := by rw [horth]; simp
      have hdiffK : IsDiffProd ρK (PK v) :=
        ⟨fun w ↦ (isDiffVec_clm_comm (ρ₁ := ρReal ρ w) (ρ₂ := ρReal ρK w) PK
            (fun g u ↦ hPK_comm (realFactorHom F₀ N w g) u) (hv.1 w)).1,
         fun w ↦ (isDiffVec_clm_comm (ρ₁ := ρCpx ρ w) (ρ₂ := ρCpx ρK w) PK
            (fun g u ↦ hPK_comm (cpxFactorHom F₀ N w g) u) (hv.2 w)).1⟩
      have hdiffO : IsDiffProd ρO (PO v) :=
        ⟨fun w ↦ (isDiffVec_clm_comm (ρ₁ := ρReal ρ w) (ρ₂ := ρReal ρO w) PO
            (fun g u ↦ hPO_comm (realFactorHom F₀ N w g) u) (hv.1 w)).1,
         fun w ↦ (isDiffVec_clm_comm (ρ₁ := ρCpx ρ w) (ρ₂ := ρCpx ρO w) PO
            (fun g u ↦ hPO_comm (cpxFactorHom F₀ N w g) u) (hv.2 w)).1⟩
      have henergy_split : ∀ p : ProdPlace F₀,
          placeEnergy ρ v p = placeEnergy ρK (PK v) p + placeEnergy ρO (PO v) p := fun p ↦ by
        cases p with
        | inl w =>
            have hK_der := (isDiffVec_clm_comm (ρ₁ := ρReal ρ w) (ρ₂ := ρReal ρK w) PK
              (fun g u ↦ hPK_comm (realFactorHom F₀ N w g) u) (hv.1 w)).2
            have hO_der := (isDiffVec_clm_comm (ρ₁ := ρReal ρ w) (ρ₂ := ρReal ρO w) PO
              (fun g u ↦ hPO_comm (realFactorHom F₀ N w g) u) (hv.1 w)).2
            dsimp only [placeEnergy]
            rw [← add_assoc, add_right_comm (∑ a, _) (∑ r, _), add_assoc,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hK_der, hO_der, hpyth]
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hK_der, hO_der, hpyth]
        | inr w =>
            have hK_der := (isDiffVec_clm_comm (ρ₁ := ρCpx ρ w) (ρ₂ := ρCpx ρK w) PK
              (fun g u ↦ hPK_comm (cpxFactorHom F₀ N w g) u) (hv.2 w)).2
            have hO_der := (isDiffVec_clm_comm (ρ₁ := ρCpx ρ w) (ρ₂ := ρCpx ρO w) PO
              (fun g u ↦ hPO_comm (cpxFactorHom F₀ N w g) u) (hv.2 w)).2
            dsimp only [placeEnergy]
            rw [← add_assoc, add_right_comm (∑ a, _) (∑ r, _), add_assoc,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hK_der, hO_der, hpyth]
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hK_der, hO_der, hpyth]
      have hK_bound : ‖PK v‖ ^ 2 ≤ C₀ * ∑ p ∈ insert p₀ S, placeEnergy ρK (PK v) p := by
        have hfixK : ∀ u : K, (∀ p ∈ S, placeFixed ρK u p) → u = 0 := fun u hu ↦ Subtype.ext <| by
          refine hfix u.1 fun p hp ↦ ?_
          rcases Finset.mem_insert.mp hp with rfl | hpS
          · cases p with
            | inl w₀ => exact u.2
            | inr w₀ => exact u.2
          · have hup := hu p hpS
            cases p with
            | inl w =>
                intro g
                simpa only [ρReal, ρK, ContRepresentation.restrict_apply_apply,
                  ContRepresentation.coe_subrepresentation_apply] using congrArg Subtype.val (hup g)
            | inr w =>
                intro g
                simpa only [ρCpx, ρK, ContRepresentation.restrict_apply_apply,
                  ContRepresentation.coe_subrepresentation_apply] using congrArg Subtype.val (hup g)
        have hih := ih hρK_unit hρK_sc hfixK hdiffK
        refine hih.trans (mul_le_mul_of_nonneg_left ?_ hC₀_nn)
        rw [Finset.sum_insert hp₀]
        linarith [placeEnergy_nonneg ρK (PK v) p₀]
      have hO_bound : ‖PO v‖ ^ 2 ≤ C₀ * ∑ p ∈ insert p₀ S, placeEnergy ρO (PO v) p := by
        have hp₀_bd : ‖PO v‖ ^ 2 ≤ C₀ * placeEnergy ρO (PO v) p₀ := by
          cases p₀ with
          | inl w₀ =>
              have hinvO : (ρReal ρO w₀).invariants = ⊥ := by
                rw [eq_bot_iff]
                intro u hu
                have huK : (u : W) ∈ K := fun g ↦ by
                  simpa only [ρReal, ρO, ContRepresentation.restrict_apply_apply,
                    ContRepresentation.coe_subrepresentation_apply] using
                    congrArg Subtype.val (hu g)
                have h0 : inner ℝ (u : W) (u : W) = 0 :=
                  Submodule.inner_right_of_mem_orthogonal huK u.2
                exact Subtype.ext (inner_self_eq_zero.mp h0)
              exact lie_gap_bound hN (hρO_unit.restrict _) (hρO_sc.restrict (realFactorHom F₀ N w₀))
                hinvO (hdiffO.1 w₀)
          | inr w₀ =>
              have hinvO : (ρCpx ρO w₀).invariants = ⊥ := by
                rw [eq_bot_iff]
                intro u hu
                have huK : (u : W) ∈ K := fun g ↦ by
                  simpa only [ρCpx, ρO, ContRepresentation.restrict_apply_apply,
                    ContRepresentation.coe_subrepresentation_apply] using
                    congrArg Subtype.val (hu g)
                have h0 : inner ℝ (u : W) (u : W) = 0 :=
                  Submodule.inner_right_of_mem_orthogonal huK u.2
                exact Subtype.ext (inner_self_eq_zero.mp h0)
              exact lie_gap_bound hN (hρO_unit.restrict _) (hρO_sc.restrict (cpxFactorHom F₀ N w₀))
                hinvO (hdiffO.2 w₀)
        refine hp₀_bd.trans (mul_le_mul_of_nonneg_left ?_ hC₀_nn)
        rw [Finset.sum_insert hp₀]
        have hnn : 0 ≤ ∑ p ∈ S, placeEnergy ρO (PO v) p :=
          Finset.sum_nonneg fun p _ ↦ placeEnergy_nonneg ρO (PO v) p
        linarith
      rw [hpyth v]
      have hsum_eq : ∑ p ∈ insert p₀ S, placeEnergy ρ v p =
          (∑ p ∈ insert p₀ S, placeEnergy ρK (PK v) p) +
            (∑ p ∈ insert p₀ S, placeEnergy ρO (PO v) p) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ henergy_split p
      rw [hsum_eq]
      linarith

/-- **Product Infinitesimal Kazhdan Spectral Gap on `ArchProd F₀ N` (`3 ≤ N`)**: every
simultaneously `C¹` vector `v` in an invariant-free unitary jointly continuous representation
satisfies `‖v‖² ≤ C₀ · (∑_α ‖X_α v‖² + ∑_β ‖A_β v‖²)` with `C₀` independent of `[F₀ : ℚ]`
(`\label{thm:br-psg-gap}`). -/
theorem prod_lie_gap_bound {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {v : W} (hv : IsDiffProd ρ v) :
    ‖v‖ ^ 2 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) *
      ((∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α v‖ ^ 2) +
       (∑ β : ProdSkewIdx F₀ N, ‖lieDerivSkew ρ β v‖ ^ 2)) := by
  have hfix : ∀ u : W, (∀ p ∈ (Finset.univ : Finset (ProdPlace F₀)), placeFixed ρ u p) → u = 0 :=
    fun u hu ↦ by
      have hmem : u ∈ ρ.invariants := arch_invariants_of_factors
        (fun w ↦ hu (Sum.inl w) (Finset.mem_univ _))
        (fun w ↦ hu (Sum.inr w) (Finset.mem_univ _))
      rwa [hinv, Submodule.mem_bot] at hmem
  have hgap := prod_gap_ind hN Finset.univ hunit hsc hfix hv
  have hsum : ∑ p : ProdPlace F₀, placeEnergy ρ v p =
      (∑ α : ProdSymIdx F₀ N, ‖lieDerivSym ρ α v‖ ^ 2) +
        (∑ β : ProdSkewIdx F₀ N, ‖lieDerivSkew ρ β v‖ ^ 2) := by
    simp only [Fintype.sum_sum_type, placeEnergy, Finset.sum_add_distrib, Fintype.sum_prod_type,
      lieDerivSym, lieDerivSkew]
    ring
  rwa [hsum] at hgap


/-- Ground witness over `ℚ` at rank `12` exercising `IsDiffProd` (`\label{prop:br-psg-ground}`). -/
theorem ground_product_spectral_gap (ρ : ContRepresentation ℝ (ArchProd ℚ 12) ℝ) :
    IsDiffProd ρ (0 : ℝ) :=
  ⟨fun w ↦ isDiffVec_zero (ρReal ρ w), fun w ↦ isDiffVec_zero (ρCpx ρ w)⟩

end PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap

end
