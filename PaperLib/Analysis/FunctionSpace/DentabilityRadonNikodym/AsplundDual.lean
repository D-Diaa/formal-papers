/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DentabilityRadonNikodym.SliceDentability

import Mathlib.Topology.Baire.LocallyCompactRegular
import PaperLib.Analysis.LocallyConvex.MilmanConverse
import PaperLib.Analysis.Normed.WeaklyCompactGenerated.Asplund
import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.WeakDual.Basic

/-!
# Separability of Strong Duals and Countable Weak-$*$ Slice Derivations

This module develops Namioka–Phelps–Stegall weak-$*$ dentability and characterizes norm
separability of the strong dual `StrongDual ℝ E` in terms of countable weak-$*$ slice index
derivations, together with separating witnesses in `ℝ` and `ℓ¹(ℕ, ℝ)`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
(`\label{sec:fda_asplund_dual}`).

## Main definitions

* `PaperLib.Analysis.FunctionSpace.weakStarSliceDeriv`: one step of the weak-$*$ slice
  derivation of scale `ε` on `K : Set (StrongDual ℝ E)`.
* `PaperLib.Analysis.FunctionSpace.weakStarSliceDerivIter`: transfinite ordinal iteration of
  `weakStarSliceDeriv`.

## Main results

* `PaperLib.Analysis.FunctionSpace.isWeakStarDentableSubset_of_separableSpace_strongDual`:
  Namioka–Phelps–Stegall theorem—if `StrongDual ℝ E` is norm-separable, then every norm-bounded
  subset of `StrongDual ℝ E` is weak-$*$ dentable.
* `PaperLib.Analysis.FunctionSpace.separableSpace_strongDual_countableWeakStarSliceDeriv` and
  `PaperLib.Analysis.FunctionSpace.separableSpace_strongDual_iff_countableWeakStarSliceDeriv`:
  characterization of norm separability of `StrongDual ℝ E` (for separable `E`) by exhaustion of
  the dual unit ball before `ω₁`.
* `PaperLib.Analysis.FunctionSpace.separableSpace_strongDual_real_and_finite_weakStarSliceDeriv`,
  `PaperLib.Analysis.FunctionSpace.not_separableSpace_strongDual_lp_one`,
  `PaperLib.Analysis.FunctionSpace.not_countableWeakStarSliceDeriv_lp_one`, and
  `PaperLib.Analysis.FunctionSpace.not_isWeakStarDentableSubset_closedBall_strongDual_lp_one`:
  positive and negative separating witnesses in `ℝ` and `ℓ¹(ℕ, ℝ)`.

## References

* C. Stegall, *The Radon-Nikodym property in conjugate Banach spaces*, Trans. Amer. Math. Soc.
  **206** (1975), 213–223, doi:10.1090/s0002-9947-1975-0374381-1.
* C. Stegall, *The duality between Asplund spaces and spaces with the Radon-Nikodym property*,
  Israel J. Math. **29** (1978), 408–412, doi:10.1007/bf02761178.
* J. Diestel and J. J. Uhl Jr., *Vector Measures*, Mathematical Surveys and Monographs **15**,
  Amer. Math. Soc., 1977, doi:10.1090/surv/015.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*,
  CMS Books in Mathematics, Springer, New York, 2010, doi:10.1007/978-1-4419-7515-7.
-/

public section

namespace PaperLib.Analysis.FunctionSpace

open Analysis.SchauderPietschType Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise Cardinal Ordinal

universe u v

/-! ### Section 4: Separability of X* & Countable w*-Slice Index Derivations -/

section WeakStarSliceDerivation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the weak-$*$ slice derivation of scale `ε` on `K : Set (StrongDual ℝ E)`. -/
@[expose] def weakStarSliceDeriv (ε : ℝ) (K : Set (StrongDual ℝ E)) : Set (StrongDual ℝ E) :=
  { f ∈ K | ∀ (x : E) (α : ℝ), 0 < α →
    Bornology.IsBounded (WeakStarHalfSpaceSlice K x α) →
    Metric.diam (WeakStarHalfSpaceSlice K x α) < ε → f ∉ WeakStarHalfSpaceSlice K x α }

/-- Definitional unfolding of `weakStarSliceDeriv`. -/
theorem weakStarSliceDeriv_def (ε : ℝ) (K : Set (StrongDual ℝ E)) :
    weakStarSliceDeriv ε K =
      { f ∈ K | ∀ (x : E) (α : ℝ), 0 < α →
        Bornology.IsBounded (WeakStarHalfSpaceSlice K x α) →
        Metric.diam (WeakStarHalfSpaceSlice K x α) < ε →
        f ∉ WeakStarHalfSpaceSlice K x α } := rfl

/-- Membership characterization of `weakStarSliceDeriv`. -/
@[grind =] theorem mem_weakStarSliceDeriv_iff {ε : ℝ} {K : Set (StrongDual ℝ E)}
    {f : StrongDual ℝ E} :
    f ∈ weakStarSliceDeriv ε K ↔
      f ∈ K ∧ ∀ (x : E) (α : ℝ), 0 < α →
        Bornology.IsBounded (WeakStarHalfSpaceSlice K x α) →
        Metric.diam (WeakStarHalfSpaceSlice K x α) < ε →
        f ∉ WeakStarHalfSpaceSlice K x α := Iff.rfl

/-- Every weak-$*$ slice derivative is a subset of `K`. -/
theorem weakStarSliceDeriv_subset {ε : ℝ} {K : Set (StrongDual ℝ E)} :
    weakStarSliceDeriv ε K ⊆ K := fun _ hf ↦ hf.1

/-- The weak-$*$ slice derivative of the empty set is empty. -/
@[simp] theorem weakStarSliceDeriv_empty (ε : ℝ) :
    weakStarSliceDeriv ε (∅ : Set (StrongDual ℝ E)) = ∅ :=
  subset_empty_iff.mp weakStarSliceDeriv_subset

private theorem isClosed_weakDual_preimage_weakStarSliceDeriv {ε : ℝ}
    {K : Set (StrongDual ℝ E)} (hK : IsClosed (WeakDual.toStrongDual ⁻¹' K)) :
    IsClosed (WeakDual.toStrongDual ⁻¹' weakStarSliceDeriv ε K) := by
  have heq : WeakDual.toStrongDual ⁻¹' weakStarSliceDeriv ε K =
      (WeakDual.toStrongDual ⁻¹' K) ∩
        ⋂ (x : E) (α : ℝ) (_ : 0 < α)
          (_ : Bornology.IsBounded (WeakStarHalfSpaceSlice K x α) ∧
            Metric.diam (WeakStarHalfSpaceSlice K x α) < ε)
          (_ : BddAbove ((fun g : StrongDual ℝ E ↦ g x) '' K)),
          { φ : WeakDual ℝ E | φ x ≤ sSup ((fun g : StrongDual ℝ E ↦ g x) '' K) - α } := by
    ext φ; simp only [mem_preimage, mem_weakStarSliceDeriv_iff, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hφK ↦ ⟨fun h x α hα hbd hbdd ↦ ?_, fun h x α hα hbd hdiam hmem ↦ ?_⟩
    · by_contra hgt; exact h x α hα hbd.1 hbd.2 ⟨hφK, hbdd, not_le.mp hgt⟩
    · exact (not_le.mpr hmem.2.2) (h x α hα ⟨hbd, hdiam⟩ hmem.2.1)
  rw [heq]
  exact hK.inter (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (WeakDual.eval_continuous (𝕜 := ℝ) x) continuous_const)

/-- Transfinite iteration of `weakStarSliceDeriv` along `Ordinal`. -/
noncomputable def weakStarSliceDerivIter (ε : ℝ) (K : Set (StrongDual ℝ E)) (α : Ordinal.{v}) :
    Set (StrongDual ℝ E) :=
  Ordinal.limitRecOn α K (fun _ prev ↦ weakStarSliceDeriv ε prev)
    (fun o _ f ↦ ⋂ β : Set.Iio o, f β.1 β.2)

/-- The `0`-th weak-$*$ slice derivative equals `K`. -/
@[simp] theorem weakStarSliceDerivIter_zero (ε : ℝ) (K : Set (StrongDual ℝ E)) :
    weakStarSliceDerivIter ε K (0 : Ordinal.{v}) = K := by
  rw [weakStarSliceDerivIter, Ordinal.limitRecOn_zero]

/-- Successor step of `weakStarSliceDerivIter`. -/
@[simp] theorem weakStarSliceDerivIter_add_one (ε : ℝ) (K : Set (StrongDual ℝ E))
    (α : Ordinal.{v}) :
    weakStarSliceDerivIter ε K (α + 1) = weakStarSliceDeriv ε (weakStarSliceDerivIter ε K α) := by
  rw [weakStarSliceDerivIter, Ordinal.limitRecOn_add_one]; rfl

/-- Limit step of `weakStarSliceDerivIter`. -/
theorem weakStarSliceDerivIter_limit (ε : ℝ) (K : Set (StrongDual ℝ E)) {α : Ordinal.{v}}
    (hα : Order.IsSuccLimit α) :
    weakStarSliceDerivIter ε K α = ⋂ β : Set.Iio α, weakStarSliceDerivIter ε K β.1 := by
  rw [weakStarSliceDerivIter, Ordinal.limitRecOn_limit _ _ _ _ hα]; rfl

/-- `weakStarSliceDerivIter` is antitone in the ordinal index. -/
theorem weakStarSliceDerivIter_antitone (ε : ℝ) (K : Set (StrongDual ℝ E)) :
    Antitone (weakStarSliceDerivIter ε K : Ordinal.{v} → Set (StrongDual ℝ E)) := by
  intro β α hβα
  induction α using Ordinal.limitRecOn generalizing β with
  | zero => rw [le_antisymm hβα bot_le]
  | add_one o ih =>
      rcases eq_or_lt_of_le hβα with rfl | hlt
      · exact Subset.rfl
      · exact weakStarSliceDerivIter_add_one ε K o ▸
          weakStarSliceDeriv_subset.trans (ih (Order.lt_add_one_iff.mp hlt))
  | limit o ho ih =>
      rcases eq_or_lt_of_le hβα with rfl | hlt
      · exact Subset.rfl
      · exact (weakStarSliceDerivIter_limit ε K ho).symm ▸
          iInter_subset (fun γ : Set.Iio o ↦ weakStarSliceDerivIter ε K γ.1) ⟨β, hlt⟩

/-- Every iterate `weakStarSliceDerivIter ε K α` is a subset of `K`. -/
theorem weakStarSliceDerivIter_subset (ε : ℝ) (K : Set (StrongDual ℝ E)) (α : Ordinal.{v}) :
    weakStarSliceDerivIter ε K α ⊆ K := by
  have h0 : (0 : Ordinal.{v}) ≤ α := bot_le
  have hsub := weakStarSliceDerivIter_antitone ε K h0
  rwa [weakStarSliceDerivIter_zero] at hsub

private theorem isClosed_weakDual_preimage_weakStarSliceDerivIter (ε : ℝ)
    {K : Set (StrongDual ℝ E)} (hK : IsClosed (WeakDual.toStrongDual ⁻¹' K)) (α : Ordinal.{v}) :
    IsClosed (WeakDual.toStrongDual ⁻¹' weakStarSliceDerivIter ε K α) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa only [weakStarSliceDerivIter_zero] using hK
  | add_one o ih =>
      rw [weakStarSliceDerivIter_add_one]; exact isClosed_weakDual_preimage_weakStarSliceDeriv ih
  | limit o ho ih =>
      rw [weakStarSliceDerivIter_limit ε K ho, preimage_iInter]
      exact isClosed_iInter fun β ↦ ih β.1 β.2

private theorem exists_convex_smul_comb {X : Type*} [AddCommGroup X] [Module ℝ X] {K : Set X}
    (hK : Convex ℝ K) (hKne : K.Nonempty) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    {a₁ a₂ : X} (ha₁ : a₁ ∈ K) (ha₂ : a₂ ∈ K) : ∃ a ∈ K, (u₁ + u₂) • a = u₁ • a₁ + u₂ • a₂ := by
  rcases eq_or_lt_of_le (add_nonneg hu₁ hu₂) with hzero | hpos
  · exact ⟨hKne.some, hKne.some_mem, by
      simp [show u₁ = 0 by linarith, show u₂ = 0 by linarith]⟩
  · refine ⟨(u₁ / (u₁ + u₂)) • a₁ + (u₂ / (u₁ + u₂)) • a₂, hK ha₁ ha₂
      (div_nonneg hu₁ hpos.le) (div_nonneg hu₂ hpos.le) (by rw [← add_div, div_self hpos.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

private theorem convex_pair_hull_of_compact_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [T2Space X] [ContinuousAdd X] [ContinuousSMul ℝ X] {K₁ K₂ : Set X}
    (hK₁_ne : K₁.Nonempty) (hK₁_comp : IsCompact K₁) (hK₁_conv : Convex ℝ K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂_comp : IsCompact K₂) (hK₂_conv : Convex ℝ K₂) :
    IsClosed ((fun p : ℝ × X × X ↦ p.1 • p.2.1 + (1 - p.1) • p.2.2) ''
        (Icc (0 : ℝ) 1 ×ˢ (K₁ ×ˢ K₂))) ∧
      Convex ℝ ((fun p : ℝ × X × X ↦ p.1 • p.2.1 + (1 - p.1) • p.2.2) ''
        (Icc (0 : ℝ) 1 ×ˢ (K₁ ×ˢ K₂))) ∧
      K₁ ⊆ (fun p : ℝ × X × X ↦ p.1 • p.2.1 + (1 - p.1) • p.2.2) ''
        (Icc (0 : ℝ) 1 ×ˢ (K₁ ×ˢ K₂)) ∧
      K₂ ⊆ (fun p : ℝ × X × X ↦ p.1 • p.2.1 + (1 - p.1) • p.2.2) ''
        (Icc (0 : ℝ) 1 ×ˢ (K₁ ×ˢ K₂)) := by
  let Φ : ℝ × X × X → X := fun p ↦ p.1 • p.2.1 + (1 - p.1) • p.2.2
  have hΦ_cont : Continuous Φ :=
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).add
      ((continuous_const.sub continuous_fst).smul (continuous_snd.comp continuous_snd))
  refine ⟨((isCompact_Icc.prod (hK₁_comp.prod hK₂_comp)).image hΦ_cont).isClosed, ?_,
    fun a ha ↦ ⟨⟨1, a, hK₂_ne.some⟩, ⟨⟨zero_le_one, le_rfl⟩, ha, hK₂_ne.some_mem⟩,
      by dsimp [Φ]; simp⟩,
    fun b hb ↦ ⟨⟨0, hK₁_ne.some, b⟩, ⟨⟨le_rfl, zero_le_one⟩, hK₁_ne.some_mem, hb⟩,
      by dsimp [Φ]; simp⟩⟩
  rintro _ ⟨⟨t₁, a₁, b₁⟩, ⟨ht₁, ha₁, hb₁⟩, rfl⟩ _ ⟨⟨t₂, a₂, b₂⟩, ⟨ht₂, ha₂, hb₂⟩, rfl⟩ α β hα hβ hαβ
  let t : ℝ := α * t₁ + β * t₂
  have ht0 : 0 ≤ t := add_nonneg (mul_nonneg hα ht₁.1) (mul_nonneg hβ ht₂.1)
  have ht1 : t ≤ 1 := by
    have : α * t₁ + β * t₂ ≤ α * 1 + β * 1 := by gcongr; exacts [ht₁.2, ht₂.2]
    linarith
  have h1t : 1 - t = α * (1 - t₁) + β * (1 - t₂) := by dsimp [t]; linear_combination -hαβ
  obtain ⟨a, ha, ha_eq⟩ := exists_convex_smul_comb hK₁_conv hK₁_ne (mul_nonneg hα ht₁.1)
    (mul_nonneg hβ ht₂.1) ha₁ ha₂
  obtain ⟨b, hb, hb_eq⟩ := exists_convex_smul_comb hK₂_conv hK₂_ne
    (mul_nonneg hα (sub_nonneg.mpr ht₁.2)) (mul_nonneg hβ (sub_nonneg.mpr ht₂.2)) hb₁ hb₂
  refine ⟨⟨t, a, b⟩, ⟨⟨ht0, ht1⟩, ha, hb⟩, ?_⟩
  dsimp [Φ]; rw [← h1t] at hb_eq; rw [ha_eq, hb_eq]; simp only [smul_add, smul_smul]; abel

private theorem baire_exists_open_inter_nonempty_subset {X : Type*} [TopologicalSpace X]
    [T2Space X] {Z : Set X} (hZc : IsCompact Z) (hZne : Z.Nonempty) (B : ℕ → Set X)
    (hBc : ∀ n, IsClosed (B n)) (hcov : Z ⊆ ⋃ n, B n) :
    ∃ (n₀ : ℕ) (U₀ : Set X), IsOpen U₀ ∧ (U₀ ∩ Z).Nonempty ∧ U₀ ∩ Z ⊆ B n₀ := by
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZc
  have : BaireSpace Z := BaireSpace.of_t2Space_locallyCompactSpace
  have : Nonempty Z := hZne.to_subtype
  have hcov' : (⋃ n : ℕ, ((↑) : Z → X) ⁻¹' B n) = Set.univ := by
    ext ⟨z, hz⟩; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hcov hz)
  obtain ⟨n₀, ⟨⟨φ, hφZ⟩, hφint⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ (hBc n).preimage continuous_subtype_val) hcov'
  obtain ⟨U₀, hU₀_open, hU₀_sub⟩ :=
    isOpen_induced_iff.mp (isOpen_interior (s := ((↑) : Z → X) ⁻¹' B n₀))
  have hφU : φ ∈ U₀ := by
    have : (⟨φ, hφZ⟩ : Z) ∈ ((↑) : Z → X) ⁻¹' U₀ := by rwa [hU₀_sub]
    exact this
  exact ⟨n₀, U₀, hU₀_open, ⟨φ, hφU, hφZ⟩, fun ψ ⟨hψU, hψZ⟩ ↦
    (hU₀_sub ▸ interior_subset) (by exact hψU : (⟨ψ, hψZ⟩ : Z) ∈ _)⟩

private theorem exists_weakStar_open_ball_inter_extremePoints
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] {K : Set (WeakDual ℝ E)}
    (hK_compact : IsCompact K) (hKne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : StrongDual ℝ E) (U₀ : Set (WeakDual ℝ E)), IsOpen U₀ ∧
      (K.extremePoints ℝ ∩ U₀).Nonempty ∧
      U₀ ∩ closure (K.extremePoints ℝ) ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall d (ε / 4) := by
  have hZc := hK_compact.of_isClosed_subset isClosed_closure
    (closure_minimal (extremePoints_subset (𝕜 := ℝ)) hK_compact.isClosed)
  have : Nonempty (StrongDual ℝ E) := ⟨0⟩
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  obtain ⟨n₀, U₀, hU₀_open, ⟨φ_int, hφU, hφZ⟩, hsub⟩ := baire_exists_open_inter_nonempty_subset hZc
    ((hK_compact.extremePoints_nonempty hKne).mono subset_closure)
    (fun n ↦ WeakDual.toStrongDual ⁻¹' Metric.closedBall (D n) (ε / 4))
    (fun n ↦ WeakDual.isClosed_closedBall (D n) (ε / 4))
    (fun φ _ ↦ by
      obtain ⟨n, hn⟩ :=
        Metric.denseRange_iff.mp hD (WeakDual.toStrongDual φ) (ε / 4) (by positivity)
      exact mem_iUnion.mpr ⟨n, mem_preimage.mpr (Metric.mem_closedBall.mpr hn.le)⟩)
  obtain ⟨ψ_ek, hψ_ek_mem, hψ_ek_U₀⟩ := (closure_inter_open_nonempty_iff hU₀_open).mp
    ⟨φ_int, hφZ, hφU⟩
  exact ⟨D n₀, U₀, hU₀_open, ⟨ψ_ek, hψ_ek_mem, hψ_ek_U₀⟩, hsub⟩

private theorem exists_weakStar_slice_diam_lt_of_sep {A : Set (StrongDual ℝ E)}
    (hAne : A.Nonempty) (hA : Bornology.IsBounded A) {R ε u : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {d : StrongDual ℝ E} {K K₁ K₂ : Set (WeakDual ℝ E)}
    (hK_ball : K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R)
    (hA_K : StrongDual.toWeakDual '' A ⊆ K) (hK₁_K : K₁ ⊆ K) (hK₂_K : K₂ ⊆ K)
    (hK₂_B₀ : K₂ ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall d (ε / 4))
    (hK_C : K ⊆ (fun p : ℝ × WeakDual ℝ E × WeakDual ℝ E ↦
        p.1 • p.2.1 + (1 - p.1) • p.2.2) '' (Icc (0 : ℝ) 1 ×ˢ (K₁ ×ˢ K₂)))
    {x : E} {φ₀ : WeakDual ℝ E} (hφ₀_K : φ₀ ∈ K) (huφ₀ : u < φ₀ x)
    (hlK₁ : ∀ ψ ∈ K₁, ψ x < u)
    (hK_le_M : ∀ φ ∈ K, φ x ≤ sSup ((fun g : StrongDual ℝ E ↦ g x) '' A)) :
    ∃ α > 0, (WeakStarHalfSpaceSlice A x α).Nonempty ∧
      Bornology.IsBounded (WeakStarHalfSpaceSlice A x α) ∧
      Metric.diam (WeakStarHalfSpaceSlice A x α) < ε := by
  let M : ℝ := sSup ((fun g : StrongDual ℝ E ↦ g x) '' A)
  have hM_sub_u : 0 < M - u := sub_pos.mpr (huφ₀.trans_le (hK_le_M φ₀ hφ₀_K))
  let α : ℝ := (M - u) * (ε / (16 * (R + 1)))
  have hα : 0 < α := mul_pos hM_sub_u (by positivity)
  have hball_slice : ∀ g ∈ WeakStarHalfSpaceSlice A x α, ‖g - d‖ ≤ 3 * ε / 8 := fun g hg ↦ by
    obtain ⟨⟨t, ψ₁, ψ₂⟩, ⟨ht, hψ₁, hψ₂⟩, hcomb⟩ := hK_C (hA_K ⟨g, hg.1, rfl⟩)
    have hg_decomp : g = t • WeakDual.toStrongDual ψ₁ + (1 - t) • WeakDual.toStrongDual ψ₂ := by
      change WeakDual.toStrongDual (StrongDual.toWeakDual g) = _
      rw [← hcomb, map_add, map_smul, map_smul]
    have hgx_gt : M - α < g x := by simpa only [M] using hg.2.2
    have hgx_eq : g x = t * ψ₁ x + (1 - t) * ψ₂ x := by
      simpa using (congrArg (fun φ : WeakDual ℝ E ↦ φ x) hcomb).symm
    have h1 : t * ψ₁ x ≤ t * u := mul_le_mul_of_nonneg_left (hlK₁ ψ₁ hψ₁).le ht.1
    have h2 : (1 - t) * ψ₂ x ≤ (1 - t) * M :=
      mul_le_mul_of_nonneg_left (hK_le_M ψ₂ (hK₂_K hψ₂)) (sub_nonneg.mpr ht.2)
    have ht_bound : t * (M - u) < α := by linarith
    have ht_lt : t < ε / (16 * (R + 1)) :=
      (mul_lt_mul_iff_left₀ hM_sub_u).mp (by simpa only [α, mul_comm] using ht_bound)
    have hnorm₁ := mem_closedBall_zero_iff.mp (hK_ball (hK₁_K hψ₁))
    have hnorm₂ := mem_closedBall_zero_iff.mp (hK_ball (hK₂_K hψ₂))
    have hdiff12 : ‖WeakDual.toStrongDual ψ₁ - WeakDual.toStrongDual ψ₂‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith)
    have hterm1 : t * ‖WeakDual.toStrongDual ψ₁ - WeakDual.toStrongDual ψ₂‖ ≤ ε / 8 :=
      (mul_le_mul ht_lt.le hdiff12 (norm_nonneg _) (by positivity)).trans (by
        calc (ε / (16 * (R + 1))) * (2 * R) = (ε / 8) * (R / (R + 1)) := by field_simp; ring
          _ ≤ (ε / 8) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = ε / 8 := mul_one _)
    have hg_sub : g - d = t • (WeakDual.toStrongDual ψ₁ - WeakDual.toStrongDual ψ₂) +
        (WeakDual.toStrongDual ψ₂ - d) := by rw [hg_decomp]; module
    calc ‖g - d‖ ≤ ‖t • (WeakDual.toStrongDual ψ₁ - WeakDual.toStrongDual ψ₂)‖ +
            ‖WeakDual.toStrongDual ψ₂ - d‖ := hg_sub ▸ norm_add_le _ _
      _ = t * ‖WeakDual.toStrongDual ψ₁ - WeakDual.toStrongDual ψ₂‖ +
            ‖WeakDual.toStrongDual ψ₂ - d‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ ε / 8 + ε / 4 := add_le_add hterm1 (mem_closedBall_iff_norm.mp (hK₂_B₀ hψ₂))
      _ = 3 * ε / 8 := by ring
  have hdiam_le : Metric.diam (WeakStarHalfSpaceSlice A x α) ≤ 3 * ε / 4 :=
    Metric.diam_le_of_forall_dist_le (by positivity) fun g₁ hg₁ g₂ hg₂ ↦
      (dist_triangle g₁ d g₂).trans (by
        rw [dist_eq_norm, dist_comm d g₂, dist_eq_norm]
        linarith [hball_slice g₁ hg₁, hball_slice g₂ hg₂])
  exact ⟨α, hα, weakStarHalfSpaceSlice_nonempty_of_isBounded hAne hA x hα,
    hA.subset weakStarHalfSpaceSlice_subset, hdiam_le.trans_lt (by linarith)⟩

/-- **Namioka–Phelps / Stegall theorem**: if `StrongDual ℝ E` is norm-separable, then every
bounded subset `A ⊆ StrongDual ℝ E` is weak-$*$ dentable. -/
theorem isWeakStarDentableSubset_of_separableSpace_strongDual
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] {A : Set (StrongDual ℝ E)}
    (hA : Bornology.IsBounded A) : IsWeakStarDentableSubset A := by
  intro ε hε hAne
  -- Step 1: Embed A into its weak-* compact convex hull K and isolate a small ball on ext(K).
  obtain ⟨r, hr⟩ := hA.subset_closedBall (0 : StrongDual ℝ E)
  let R : ℝ := max r 0; have hR_nn : 0 ≤ R := le_max_right r 0
  have hAR : A ⊆ Metric.closedBall (0 : StrongDual ℝ E) R := fun g hg ↦
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hr hg)).trans (le_max_left r 0))
  let K : Set (WeakDual ℝ E) := closure (convexHull ℝ (StrongDual.toWeakDual '' A))
  have hK_ball : K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R :=
    (WeakDual.isClosed_closedBall 0 R).closure_subset_iff.mpr (convexHull_min
      (by rintro _ ⟨g, hgA, rfl⟩; exact hAR hgA)
      ((convex_closedBall (0 : StrongDual ℝ E) R).linear_preimage
        WeakDual.toStrongDual.toLinearMap))
  have hK_compact := (WeakDual.isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure hK_ball
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hA_K : StrongDual.toWeakDual '' A ⊆ K := (subset_convexHull ℝ _).trans subset_closure
  have hEK_gen := closure_convexHull_extremePoints hK_compact hK_conv
  obtain ⟨d, U₀, hU₀_open, ⟨ψ_ek, hψ_ek_mem, hψ_ek_U₀⟩, hU₀Z_sub_B₀⟩ :=
    exists_weakStar_open_ball_inter_extremePoints hK_compact
      ((hAne.image StrongDual.toWeakDual).mono hA_K) hε
  let E_K := K.extremePoints ℝ
  let K₁ : Set (WeakDual ℝ E) := closure (convexHull ℝ (E_K \ U₀))
  let K₂ : Set (WeakDual ℝ E) := closure (convexHull ℝ (E_K ∩ U₀))
  have hB₀_closed := WeakDual.isClosed_closedBall d (ε / 4)
  have hB₀_conv : Convex ℝ (WeakDual.toStrongDual ⁻¹' Metric.closedBall d (ε / 4)) :=
    (convex_closedBall d (ε / 4)).linear_preimage WeakDual.toStrongDual.toLinearMap
  have hEKU₀_sub_B₀ : E_K ∩ U₀ ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall d (ε / 4) :=
    fun ψ ⟨hψEK, hψU₀⟩ ↦ hU₀Z_sub_B₀ ⟨hψU₀, subset_closure hψEK⟩
  have hK₂_sub_B₀ : K₂ ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall d (ε / 4) :=
    hB₀_closed.closure_subset_iff.mpr (convexHull_min hEKU₀_sub_B₀ hB₀_conv)
  -- Step 2: Handle the degenerate case K₁ = ∅ and otherwise separate an extreme point from K₁.
  by_cases hK₁_empty : K₁ = ∅
  · have hEK_sub_B₀ : E_K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall d (ε / 4) :=
      fun ψ hψEK ↦ by
        by_cases hψU₀ : ψ ∈ U₀
        · exact hEKU₀_sub_B₀ ⟨hψEK, hψU₀⟩
        · have hmem : ψ ∈ K₁ := subset_closure (subset_convexHull ℝ _ ⟨hψEK, hψU₀⟩)
          rw [hK₁_empty] at hmem; exact False.elim hmem
    have hA_sub : A ⊆ Metric.closedBall d (ε / 4) := fun g hgA ↦
      (hEK_gen ▸ hB₀_closed.closure_subset_iff.mpr (convexHull_min hEK_sub_B₀ hB₀_conv))
        (hA_K ⟨g, hgA, rfl⟩)
    have hdiam_le : Metric.diam (WeakStarHalfSpaceSlice A 0 1) ≤ ε / 2 :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun g₁ hg₁ g₂ hg₂ ↦
        (dist_triangle g₁ d g₂).trans (by
          linarith [Metric.mem_closedBall.mp (hA_sub hg₁.1),
            Metric.mem_closedBall'.mp (hA_sub hg₂.1)])
    exact ⟨0, 1, zero_lt_one, weakStarHalfSpaceSlice_nonempty_of_isBounded hAne hA 0 zero_lt_one,
      hA.subset weakStarHalfSpaceSlice_subset, hdiam_le.trans_lt (by linarith)⟩
  · have hK₁_ne : K₁.Nonempty := Set.nonempty_iff_ne_empty.mpr hK₁_empty
    have hK₁_K : K₁ ⊆ K := isClosed_closure.closure_subset_iff.mpr
      (convexHull_min (Set.sdiff_subset.trans extremePoints_subset) hK_conv)
    have hK₁_conv : Convex ℝ K₁ := (convex_convexHull ℝ _).closure
    have hK₂_K : K₂ ⊆ K := isClosed_closure.closure_subset_iff.mpr
      (convexHull_min (inter_subset_left.trans extremePoints_subset) hK_conv)
    have hK₁_ne_K : K₁ ≠ K := fun hK₁_eq ↦ by
      let Z : Set (WeakDual ℝ E) := closure E_K
      have hZ_sub_K : Z ⊆ K := closure_minimal extremePoints_subset isClosed_closure
      have hZU₀_comp := (hK_compact.of_isClosed_subset isClosed_closure hZ_sub_K).of_isClosed_subset
        (isClosed_closure.sdiff hU₀_open) Set.sdiff_subset
      have hZU₀_gen : closure (convexHull ℝ (Z \ U₀)) = K := subset_antisymm
        (isClosed_closure.closure_subset_iff.mpr (convexHull_min
          (Set.sdiff_subset.trans hZ_sub_K) hK_conv))
        (hK₁_eq ▸ closure_mono (convexHull_mono (Set.sdiff_subset_sdiff_left subset_closure)))
      have hmil := hZU₀_comp.extremePoints_closure_convexHull_subset (hZU₀_gen ▸ hK_compact)
      rw [hZU₀_gen] at hmil; exact (hmil hψ_ek_mem).2 hψ_ek_U₀
    obtain ⟨φ₀, hφ₀_EK, hφ₀_not_K₁⟩ : ∃ φ₀ ∈ E_K, φ₀ ∉ K₁ := by
      by_contra hall; push Not at hall
      have hK_sub_K₁ : K ⊆ K₁ := by
        change closure (convexHull ℝ E_K) = K at hEK_gen
        exact hEK_gen ▸ isClosed_closure.closure_subset_iff.mpr (convexHull_min hall hK₁_conv)
      exact hK₁_ne_K (subset_antisymm hK₁_K hK_sub_K₁)
    obtain ⟨l, u, hlK₁, huφ₀⟩ :=
      geometric_hahn_banach_closed_point hK₁_conv isClosed_closure hφ₀_not_K₁
    obtain ⟨x, hx_eq⟩ := WeakDual.exists_forall_apply_eq_apply l
    have hbdd_A := bddAbove_eval_of_isBounded hA x
    let M : ℝ := sSup ((fun g : StrongDual ℝ E ↦ g x) '' A)
    let f_x : WeakDual ℝ E →ₗ[ℝ] ℝ := ⟨⟨fun ψ ↦ ψ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hconv_le : convexHull ℝ (StrongDual.toWeakDual '' A) ⊆ { φ : WeakDual ℝ E | φ x ≤ M } :=
      convexHull_min (by rintro _ ⟨g, hgA, rfl⟩; exact le_csSup hbdd_A ⟨g, hgA, rfl⟩)
        ((convex_Iic M).linear_preimage f_x)
    have hK_le_M : ∀ φ ∈ K, φ x ≤ M := fun φ hφK ↦
      closure_minimal hconv_le (isClosed_le (WeakDual.eval_continuous (𝕜 := ℝ) x) continuous_const)
        hφK
    -- Step 3: Decompose K via K₁ and K₂ to obtain a weak-* slice of diameter < ε.
    have hK₂_ne : K₂.Nonempty :=
      ⟨ψ_ek, subset_closure (subset_convexHull ℝ _ ⟨hψ_ek_mem, hψ_ek_U₀⟩)⟩
    obtain ⟨hC_closed, hC_conv, hK₁C, hK₂C⟩ := convex_pair_hull_of_compact_convex hK₁_ne
      (hK_compact.of_isClosed_subset isClosed_closure hK₁_K) hK₁_conv hK₂_ne
      (hK_compact.of_isClosed_subset isClosed_closure hK₂_K) (convex_convexHull ℝ _).closure
    have hK_C := hEK_gen ▸ hC_closed.closure_subset_iff.mpr (convexHull_min (fun ψ hψEK ↦ by
      by_cases hψU₀ : ψ ∈ U₀
      · exact hK₂C (subset_closure (subset_convexHull ℝ _ ⟨hψEK, hψU₀⟩))
      · exact hK₁C (subset_closure (subset_convexHull ℝ _ ⟨hψEK, hψU₀⟩))) hC_conv)
    obtain ⟨α, hα, hne, hbdd, hdiam⟩ := exists_weakStar_slice_diam_lt_of_sep hAne hA hR_nn hε
      hK_ball hA_K hK₁_K hK₂_K hK₂_sub_B₀ hK_C (extremePoints_subset hφ₀_EK)
      (by simpa only [hx_eq] using huφ₀) (fun ψ hψ ↦ by simpa only [hx_eq] using hlK₁ ψ hψ)
      hK_le_M
    exact ⟨x, α, hα, hne, hbdd, hdiam⟩

private theorem countable_Iio_iff_lt_omega_one {α : Ordinal.{v}} :
    Countable (Set.Iio α) ↔ α < (Ordinal.omega 1 : Ordinal.{v}) := by
  rw [Ordinal.ToType.mk.toEquiv.countable_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType,
    ← Cardinal.aleph_zero, Ordinal.card_le_aleph_iff, zero_add]

private theorem secondCountable_closedBall_weakDual [TopologicalSpace.SeparableSpace E] (M : ℝ) :
    SecondCountableTopology (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) M :
      Set (WeakDual ℝ E)) := by
  have := WeakDual.metrizable_of_isCompact ℝ E
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) M)
    (WeakDual.isCompact_closedBall 0 M)
  infer_instance

/-- If `StrongDual ℝ E` is separable, then for every `M : ℝ` and `ε > 0`, `weakStarSliceDerivIter`
of `Metric.closedBall (0 : StrongDual ℝ E) M` vanishes before `ω₁`. -/
theorem separableSpace_strongDual_countableWeakStarSliceDeriv
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] {M ε : ℝ} (hε : 0 < ε) :
    ∃ α < (Ordinal.omega 1 : Ordinal.{v}),
      weakStarSliceDerivIter ε (Metric.closedBall (0 : StrongDual ℝ E) M) α = ∅ := by
  have : TopologicalSpace.SeparableSpace E :=
    VariationalAnalysis.separableSpace_of_separableSpace_strongDual
  let K₀ : Set (StrongDual ℝ E) := Metric.closedBall (0 : StrongDual ℝ E) M
  let L₀ : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' K₀
  have : SecondCountableTopology L₀ := secondCountable_closedBall_weakDual M
  let B : Set (Set L₀) := TopologicalSpace.countableBasis L₀
  by_contra hnone; push Not at hnone
  let F : Ordinal.{v} → Set L₀ := fun α ↦
    ((↑) : L₀ → WeakDual ℝ E) ⁻¹' (WeakDual.toStrongDual ⁻¹' weakStarSliceDerivIter ε K₀ α)
  have hF_closed : ∀ α : Ordinal.{v}, IsClosed (F α) := fun α ↦
    (isClosed_weakDual_preimage_weakStarSliceDerivIter ε
      (WeakDual.isClosed_closedBall 0 M) α).preimage continuous_subtype_val
  have hF_anti : Antitone F := fun _ _ hβα ↦
    preimage_mono (preimage_mono (weakStarSliceDerivIter_antitone ε K₀ hβα))
  have hpick : ∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{v}),
      ∃ U ∈ B, (U ∩ F α.1).Nonempty ∧ U ∩ F (α.1 + 1) = ∅ := fun α ↦ by
    obtain ⟨x, δ, hδ, ⟨f, hf_slice⟩, hslice_bdd, hdiam⟩ :=
      isWeakStarDentableSubset_of_separableSpace_strongDual
        (Metric.isBounded_closedBall.subset (weakStarSliceDerivIter_subset ε K₀ α.1))
        ε hε (hnone α.1 α.2)
    let z : L₀ := ⟨StrongDual.toWeakDual f,
      by simpa [L₀] using weakStarSliceDerivIter_subset ε K₀ α.1 hf_slice.1⟩
    have hz_not : z ∉ F (α.1 + 1) := fun hmem ↦ by
      have hmem' : f ∈ weakStarSliceDerivIter ε K₀ (α.1 + 1) := by simpa [F, z] using hmem
      rw [weakStarSliceDerivIter_add_one] at hmem'
      exact hmem'.2 x δ hδ hslice_bdd hdiam hf_slice
    obtain ⟨U, hUB, hzU, hU_sub⟩ :=
      (TopologicalSpace.isBasis_countableBasis L₀).exists_subset_of_mem_open
      hz_not (hF_closed (α.1 + 1)).isOpen_compl
    exact ⟨U, hUB, ⟨z, hzU, by simpa [F, z] using hf_slice.1⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun u ⟨huU, huF⟩ ↦ hU_sub huU huF⟩
  choose U hUB hU_inter hU_disj using hpick
  have hinj : Function.Injective (fun α : Set.Iio (Ordinal.omega 1 : Ordinal.{v}) ↦
      (⟨U α, hUB α⟩ : B)) := fun α₁ α₂ heq ↦ by_contra fun hne ↦ by
    have hstep : ∀ {β₁ β₂ : Set.Iio (Ordinal.omega 1 : Ordinal.{v})},
        β₁ < β₂ → U β₁ = U β₂ → False := fun {β₁ β₂} hlt hU_eq ↦ by
      obtain ⟨z, hzU, hzF⟩ := hU_inter β₂
      have hm : z ∈ U β₁ ∩ F (β₁.1 + 1) :=
        ⟨hU_eq ▸ hzU, hF_anti (Order.add_one_le_iff.mpr hlt) hzF⟩
      rwa [hU_disj β₁] at hm
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
    · exact hstep hlt (congrArg Subtype.val heq)
    · exact hstep hlt (congrArg Subtype.val heq).symm
  have : Countable B := (TopologicalSpace.countable_countableBasis L₀).to_subtype
  exact lt_irrefl (Ordinal.omega 1 : Ordinal.{v}) (countable_Iio_iff_lt_omega_one.mp hinj.countable)

/-- **Characterization of separable duals via countable $w^*$-slice derivations**: for separable
`E`, `StrongDual ℝ E` is separable iff `weakStarSliceDerivIter` exhausts the dual unit ball before
`ω₁`. -/
theorem separableSpace_strongDual_iff_countableWeakStarSliceDeriv
    [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ E) ↔
      ∀ ε > 0, ∃ α < (Ordinal.omega 1 : Ordinal.{v}),
        weakStarSliceDerivIter ε (Metric.closedBall (0 : StrongDual ℝ E) 1) α = ∅ := by
  refine ⟨fun _ _ hε ↦
    separableSpace_strongDual_countableWeakStarSliceDeriv hε, fun hderiv ↦ ?_⟩
  let K₀ : Set (StrongDual ℝ E) := Metric.closedBall (0 : StrongDual ℝ E) 1
  let L₀ : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' K₀
  have : SecondCountableTopology L₀ := secondCountable_closedBall_weakDual 1
  -- Step 1: Cover each slice-derivation difference by countably many ε-balls via Lindelöfness.
  have hstep_cover : ∀ (ε : ℝ) (β : Ordinal.{v}), ∃ C : Set (StrongDual ℝ E),
      C.Countable ∧ weakStarSliceDerivIter ε K₀ β \ weakStarSliceDerivIter ε K₀ (β + 1) ⊆
        ⋃ c ∈ C, Metric.ball c ε := fun ε β ↦ by
    let K_β := weakStarSliceDerivIter ε K₀ β
    let P := { p : E × ℝ // 0 < p.2 ∧ BddAbove ((fun g : StrongDual ℝ E ↦ g p.1) '' K_β) ∧
      (WeakStarHalfSpaceSlice K_β p.1 p.2).Nonempty ∧
      Bornology.IsBounded (WeakStarHalfSpaceSlice K_β p.1 p.2) ∧
      Metric.diam (WeakStarHalfSpaceSlice K_β p.1 p.2) < ε }
    let V : P → Set L₀ := fun p ↦ ((↑) : L₀ → WeakDual ℝ E) ⁻¹'
      { φ : WeakDual ℝ E | sSup ((fun g : StrongDual ℝ E ↦ g p.1.1) '' K_β) - p.1.2 < φ p.1.1 }
    obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V fun p ↦
      (isOpen_lt continuous_const (WeakDual.eval_continuous (𝕜 := ℝ) p.1.1)).preimage
        continuous_subtype_val
    choose pick hpick using fun p : P ↦ p.2.2.2.1
    refine ⟨pick '' T, hT_cnt.image pick, fun f ⟨hf_β, hf_not_succ⟩ ↦ ?_⟩
    rw [weakStarSliceDerivIter_add_one] at hf_not_succ
    simp only [mem_weakStarSliceDeriv_iff, not_and, not_forall, not_not] at hf_not_succ
    obtain ⟨x, δ, hδ, hbdd_s, hdiam, hf_slice⟩ := hf_not_succ hf_β
    let p : P := ⟨(x, δ), hδ, hf_slice.2.1, ⟨f, hf_slice⟩, hbdd_s, hdiam⟩
    let z : L₀ := ⟨StrongDual.toWeakDual f,
      by simpa [L₀] using weakStarSliceDerivIter_subset ε K₀ β hf_β⟩
    have hz_U : z ∈ ⋃ q ∈ T, V q := hT_eq ▸ mem_iUnion.mpr ⟨p, by simpa [V, z] using hf_slice.2.2⟩
    obtain ⟨q, hqT, hzq⟩ := mem_iUnion₂.mp hz_U
    exact mem_iUnion₂.mpr ⟨pick q, ⟨q, hqT, rfl⟩, Metric.mem_ball.mpr
      ((Metric.dist_le_diam_of_mem q.2.2.2.2.1 ⟨hf_β, q.2.2.1, by simpa [V, z] using hzq⟩
        (hpick q)).trans_lt q.2.2.2.2.2)⟩
  -- Step 2: Decompose K₀ \ weakStarSliceDerivIter ε K₀ γ along ordinal steps < γ.
  have hcov_diff : ∀ (ε : ℝ) (γ : Ordinal.{v}), K₀ \ weakStarSliceDerivIter ε K₀ γ ⊆
      ⋃ β : Set.Iio γ, weakStarSliceDerivIter ε K₀ β.1 \ weakStarSliceDerivIter ε K₀ (β.1 + 1) := by
    intro ε γ; induction γ using Ordinal.limitRecOn with
    | zero => simp
    | add_one o ih =>
        intro f ⟨hfK₀, hf_not⟩; have ho_lt : o < o + 1 := Order.lt_add_one_iff.mpr le_rfl
        by_cases hfo : f ∈ weakStarSliceDerivIter ε K₀ o
        · exact mem_iUnion.mpr ⟨⟨o, ho_lt⟩, hfo, hf_not⟩
        · obtain ⟨β, hβ⟩ := mem_iUnion.mp (ih ⟨hfK₀, hfo⟩)
          exact mem_iUnion.mpr ⟨⟨β.1, show β.1 < o + 1 from lt_trans β.2 ho_lt⟩, hβ⟩
    | limit o ho ih =>
        intro f ⟨hfK₀, hf_not⟩
        rw [weakStarSliceDerivIter_limit ε K₀ ho, mem_iInter, not_forall] at hf_not
        obtain ⟨⟨γ, hγo⟩, hf_not_γ⟩ := hf_not
        obtain ⟨β, hβ⟩ := mem_iUnion.mp (ih γ hγo ⟨hfK₀, hf_not_γ⟩)
        exact mem_iUnion.mpr ⟨⟨β.1, show β.1 < o from lt_trans β.2 hγo⟩, hβ⟩
  -- Step 3: Assemble countable (1/(n+1))-nets for K₀ and scale to StrongDual ℝ E.
  have heps_net : ∀ ε > 0, ∃ C : Set (StrongDual ℝ E),
      C.Countable ∧ K₀ ⊆ ⋃ c ∈ C, Metric.ball c ε := fun ε hε ↦ by
    obtain ⟨α, hα, hα_empty⟩ := hderiv ε hε
    have : Countable (Set.Iio α) := countable_Iio_iff_lt_omega_one.mpr hα
    choose C_β hC_β_cnt hC_β_cov using fun β : Set.Iio α ↦ hstep_cover ε β.1
    refine ⟨⋃ β : Set.Iio α, C_β β, Set.countable_iUnion hC_β_cnt, fun f hfK₀ ↦ ?_⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.mp (hcov_diff ε α (by rwa [hα_empty, Set.sdiff_empty]))
    obtain ⟨c, hc_mem, hc_ball⟩ := mem_iUnion₂.mp (hC_β_cov β hβ)
    exact mem_iUnion₂.mpr ⟨c, mem_iUnion.mpr ⟨β, hc_mem⟩, hc_ball⟩
  choose net hnet_cnt hnet_cov using fun n : ℕ ↦ heps_net (1 / ((n : ℝ) + 1)) (by positivity)
  have hK₀_sep : TopologicalSpace.IsSeparable K₀ :=
    ⟨⋃ n : ℕ, net n, Set.countable_iUnion hnet_cnt, fun f hfK₀ ↦ Metric.mem_closure_iff.mpr
      fun r hr ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
        obtain ⟨c, hc_mem, hc_ball⟩ := mem_iUnion₂.mp (hnet_cov n hfK₀)
        exact ⟨c, mem_iUnion.mpr ⟨n, hc_mem⟩, (Metric.mem_ball.mp hc_ball).trans
          ((div_lt_comm₀ hr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp (by linarith))⟩⟩
  have huniv_eq : (Set.univ : Set (StrongDual ℝ E)) =
      ⋃ n : ℕ, (fun x : StrongDual ℝ E ↦ (n : ℝ) • x) '' K₀ := by
    ext f; simp only [mem_univ, mem_iUnion, mem_image, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖f‖
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, 0, by simp [K₀], by simp [norm_le_zero_iff.mp (by simpa using hn)]⟩
    · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      exact ⟨n, (n : ℝ)⁻¹ • f, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_real.le)]
        exact (inv_mul_le_iff₀ hn_real).mpr (by simpa using hn)),
        by rw [smul_smul, mul_inv_cancel₀ hn_real.ne', one_smul]⟩
  rw [← TopologicalSpace.isSeparable_univ_iff, huniv_eq]
  exact TopologicalSpace.isSeparable_iUnion.mpr fun n ↦
    hK₀_sep.image (continuous_const_smul (n : ℝ))

/-- Positive witness in `ℝ`: `StrongDual ℝ ℝ` is separable and exhausts in finitely many steps. -/
theorem separableSpace_strongDual_real_and_finite_weakStarSliceDeriv :
    TopologicalSpace.SeparableSpace (StrongDual ℝ ℝ) ∧ ∀ ε > 0, ∃ n : ℕ,
      weakStarSliceDerivIter ε (Metric.closedBall (0 : StrongDual ℝ ℝ) 1) (n : Ordinal.{0}) =
        ∅ := by
  have hΦ_surj : Function.Surjective (fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) :=
    fun f ↦ ⟨f 1, by ext; simp [smul_eq_mul, mul_comm]⟩
  have hsep : TopologicalSpace.SeparableSpace (StrongDual ℝ ℝ) :=
    hΦ_surj.denseRange.separableSpace (continuous_id.smul continuous_const)
  refine ⟨hsep, fun ε hε ↦ ?_⟩
  let K₀ : Set (StrongDual ℝ ℝ) := Metric.closedBall (0 : StrongDual ℝ ℝ) 1
  let δ : ℝ := min (ε / 3) 1; have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hstep : ∀ K : Set (StrongDual ℝ ℝ), K ⊆ K₀ → K.Nonempty →
      ∃ y ∈ K, ∀ f ∈ weakStarSliceDeriv ε K, f (1 : ℝ) ≤ y (1 : ℝ) - δ := by
    intro K hKK₀ hKne
    have hbdd_K := bddAbove_eval_of_isBounded (Metric.isBounded_closedBall.subset hKK₀) 1
    let s : ℝ := sSup ((fun g : StrongDual ℝ ℝ ↦ g 1) '' K)
    obtain ⟨_, ⟨y, hyK, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup
      (hKne.image fun g : StrongDual ℝ ℝ ↦ g 1) (sub_lt_self s (half_pos hδ_pos))
    let S := WeakStarHalfSpaceSlice K (1 : ℝ) (2 * δ)
    have hdiam_le : Metric.diam S ≤ 2 * δ := Metric.diam_le_of_forall_dist_le (by positivity)
      fun f hf g hg ↦ by
        have hf_gt : s - 2 * δ < f 1 := by simpa [s] using hf.2.2
        have hg_gt : s - 2 * δ < g 1 := by simpa [s] using hg.2.2
        have hf_le := le_csSup hbdd_K ⟨f, hf.1, rfl⟩
        have hg_le := le_csSup hbdd_K ⟨g, hg.1, rfl⟩
        rw [dist_eq_norm]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t ↦ ?_
        have happly : (f - g) t = t * (f 1 - g 1) := by
          simpa [smul_eq_mul] using (f - g).map_smul t (1 : ℝ)
        rw [happly, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm |t|]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg t)
    have hS_diam : Metric.diam S < ε := hdiam_le.trans_lt (by linarith [min_le_left (ε / 3) 1])
    refine ⟨y, hyK, fun f hf ↦ by_contra fun hlt ↦ hf.2 1 (2 * δ) (by positivity)
      (Metric.isBounded_closedBall.subset (weakStarHalfSpaceSlice_subset.trans hKK₀)) hS_diam
      ⟨hf.1, hbdd_K, by linarith⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ); refine ⟨N, by_contra fun hne_emp ↦ ?_⟩
  have hbound_iter : ∀ k : ℕ, ∀ f ∈ weakStarSliceDerivIter ε K₀ (k : Ordinal.{0}),
      f (1 : ℝ) ≤ 1 - (k : ℝ) * δ := fun k ↦ by
    induction k with
    | zero =>
        intro f hf
        have hf' : ‖f‖ ≤ 1 := by simpa [K₀, mem_closedBall_zero_iff] using hf
        have h1 := (Real.le_norm_self (f 1)).trans (f.le_opNorm 1)
        simp only [Nat.cast_zero, zero_mul, sub_zero, norm_one, mul_one] at h1 ⊢; linarith
    | succ k ih =>
        intro f hf
        have hf_succ : f ∈ weakStarSliceDeriv ε (weakStarSliceDerivIter ε K₀ (k : Ordinal.{0})) :=
          by simpa [Nat.cast_add, Nat.cast_one, weakStarSliceDerivIter_add_one] using hf
        obtain ⟨y, hyK, hy_step⟩ := hstep _ (weakStarSliceDerivIter_subset ε K₀ _)
          ⟨f, weakStarSliceDeriv_subset hf_succ⟩
        have := ih y hyK; have := hy_step f hf_succ; rw [Nat.cast_succ]; linarith
  obtain ⟨f, hfN⟩ := Set.nonempty_iff_ne_empty.mpr hne_emp
  have hf_le := hbound_iter N f hfN
  have hf_norm : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp (weakStarSliceDerivIter_subset ε K₀ _ hfN)
  have hf_ge : -1 ≤ f (1 : ℝ) :=
    (abs_le.mp ((Real.norm_eq_abs _ ▸ f.le_opNorm 1).trans (by simpa using hf_norm))).1
  have hNδ : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN; linarith

/-- Negative witness in `ℓ¹(ℕ, ℝ)`: `StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` is not norm-separable. -/
theorem not_separableSpace_strongDual_lp_one :
    ¬ TopologicalSpace.SeparableSpace (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := fun _ ↦
  PaperLib.NormedSpace.not_isAsplundSpace_l1
    PaperLib.NormedSpace.isAsplundSpace_of_separableSpace_strongDual

/-- Negative witness: `lp (fun _ : ℕ ↦ ℝ) 1` fails countable weak-$*$ slice exhaustion. -/
theorem not_countableWeakStarSliceDeriv_lp_one :
    ¬ ∀ ε > 0, ∃ α < (Ordinal.omega 1 : Ordinal.{0}),
      weakStarSliceDerivIter ε (Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) 1) α =
        ∅ := fun hderiv ↦ by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
  exact not_separableSpace_strongDual_lp_one
    (separableSpace_strongDual_iff_countableWeakStarSliceDeriv.mpr hderiv)

private noncomputable def lpOneModCoord (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
    (N : ℕ) (c : ℝ) : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  f.comp (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1) -
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 N).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 N)) + c • (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 N)

private theorem norm_lpOneModCoord_le {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hf : ‖f‖ ≤ 1) (N : ℕ) {c : ℝ} (hc : |c| ≤ 1) : ‖lpOneModCoord f N c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  simp only [one_mul, lpOneModCoord, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, lp.singleContinuousLinearMap_apply, smul_apply, smul_eq_mul,
    lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply]
  have hcomp : ‖y - lp.single 1 N (y N)‖ = ‖y‖ - |y N| := by
    simpa [Real.norm_eq_abs] using lp.norm_compl_sum_single (p := (1 : ENNReal)) (by norm_num) y {N}
  have hy_nn : 0 ≤ ‖y‖ - |y N| := sub_nonneg.mpr
    (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) y N)
  calc ‖f (y - lp.single 1 N (y N)) + c * y N‖
      ≤ ‖f‖ * ‖y - lp.single 1 N (y N)‖ + |c| * |y N| :=
        (norm_add_le _ _).trans (add_le_add (f.le_opNorm _) (by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
    _ ≤ 1 * (‖y‖ - |y N|) + 1 * |y N| := by rw [hcomp]; gcongr
    _ = ‖y‖ := by ring

/-- Concrete non-$w^*$-dentability witness: the dual unit ball of `ℓ¹(ℕ, ℝ)` is not
weak-$*$ dentable. -/
theorem not_isWeakStarDentableSubset_closedBall_strongDual_lp_one :
    ¬ IsWeakStarDentableSubset (Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) 1) := by
  let B : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
    Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) 1
  intro hdent; have hBne : B.Nonempty := ⟨0, by simp [B]⟩
  obtain ⟨x, α, hα, -, hslice_bdd, hdiam⟩ := hdent 1 zero_lt_one hBne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by simpa [Real.norm_eq_abs] using
    (lp.hasSum_norm (p := (1 : ENNReal)) (f := x) (by norm_num)).summable.tendsto_atTop_zero)
    (α / 8) (by positivity)
  have hxN : |x N| < α / 8 := by simpa [Real.dist_eq] using hN N le_rfl
  obtain ⟨f, hf_slice⟩ := weakStarHalfSpaceSlice_nonempty_of_isBounded hBne
    Metric.isBounded_closedBall x (show 0 < α / 2 by positivity)
  have hf_norm : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf_slice.1
  let eN : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 N 1
  have heN_norm : ‖eN‖ = 1 := by
    dsimp [eN]; rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1), norm_one]
  have hmem_slice : ∀ {c : ℝ}, |c| ≤ 1 → lpOneModCoord f N c ∈ WeakStarHalfSpaceSlice B x α :=
    fun {c} hc ↦ by
      refine ⟨mem_closedBall_zero_iff.mpr (norm_lpOneModCoord_le hf_norm N hc), hf_slice.2.1, ?_⟩
      have hval : lpOneModCoord f N c x = f (x - lp.single 1 N (x N)) + c * x N := by
        simp [lpOneModCoord, lp.evalCLM, smul_eq_mul]
      have hsing : lp.single (1 : ENNReal) N (x N) = x N • eN := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      have hf_sing : |f eN| ≤ 1 := by
        have h1 := (Real.norm_eq_abs _ ▸ f.le_opNorm eN); rw [heN_norm, mul_one] at h1
        exact h1.trans hf_norm
      have hdiff : |lpOneModCoord f N c x - f x| ≤ α / 2 := by
        rw [hval, map_sub, hsing, map_smul, smul_eq_mul,
          show (f x - x N * f eN + c * x N) - f x = (c - f eN) * x N by ring, abs_mul]
        exact (mul_le_mul ((abs_sub _ _).trans (by linarith)) hxN.le (abs_nonneg _)
          zero_le_two).trans (by linarith)
      linarith [hf_slice.2.2, (abs_le.mp hdiff).1]
  have heval : ∀ c : ℝ, lpOneModCoord f N c eN = c := fun c ↦ by
    simp [lpOneModCoord, lp.evalCLM, eN, lp.single_apply]
  have hnorm_apply := (lpOneModCoord f N 1 - lpOneModCoord f N (-1)).le_opNorm eN
  rw [heN_norm, mul_one, sub_apply, heval 1, heval (-1), Real.norm_eq_abs, ← dist_eq_norm]
    at hnorm_apply
  linarith [Metric.dist_le_diam_of_mem hslice_bdd (hmem_slice (c := 1) (by norm_num))
    (hmem_slice (c := -1) (by norm_num)), show |(1 : ℝ) - (-1)| = 2 by norm_num]

end WeakStarSliceDerivation

end PaperLib.Analysis.FunctionSpace
