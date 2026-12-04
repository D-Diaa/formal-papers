/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.SpreadingBasis.AsymptoticModel
public import Mathlib.Analysis.Normed.Module.Bases
public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Asymptotic $\ell_p$ Bases and Spaces

This module formalizes asymptotic $\ell_p$ Schauder bases and the asymptotic $\ell_p$ game of
Maurey–Milman–Tomczak-Jaegermann (`PaperLib.NormedSpace.IsAsymptoticLpBasis`,
`PaperLib.NormedSpace.WinningStrategyS`, `PaperLib.NormedSpace.IsAsymptoticLp`), together with:

1. Hereditary preservation on closed subspaces (`PaperLib.NormedSpace.IsAsymptoticLp.submodule`).
2. Isometric and topological linear isomorphism invariance with distortion `C * ‖e‖ * ‖e.symm‖`
   (`PaperLib.NormedSpace.IsAsymptoticLp.of_linearIsometryEquiv`,
   `PaperLib.NormedSpace.IsAsymptoticLp.of_continuousLinearEquiv`).
3. Game-strategy bridge from asymptotic $\ell_p$ Schauder bases to asymptotic $\ell_p$ spaces
   (`PaperLib.NormedSpace.IsAsymptoticLpBasis.isAsymptoticLp`).
4. Positive witnesses on $\ell^p(\mathbb{N}, \mathbb{R})$ (`PaperLib.lp.isAsymptoticLpBasis`,
   `PaperLib.lp.isAsymptoticLp`) and negative non-tautology witnesses on
   $C_0(\mathbb{N}, \mathbb{R})$ and $\ell^q(\mathbb{N}, \mathbb{R})$ for `q ≠ p`
   (`PaperLib.ZeroAtInftyContinuousMap.not_isAsymptoticLp`, `PaperLib.lp.not_isAsymptoticLp_of_ne`).

## Main declarations

- `PaperLib.NormedSpace.IsAsymptoticLpBasis`, `PaperLib.NormedSpace.WinningStrategyS`,
  `PaperLib.NormedSpace.IsAsymptoticLp`
- `PaperLib.NormedSpace.exists_norm_eq_one_of_finite_quotient`
- `PaperLib.NormedSpace.IsAsymptoticLp.submodule`,
  `PaperLib.NormedSpace.IsAsymptoticLp.of_linearIsometryEquiv`,
  `PaperLib.NormedSpace.IsAsymptoticLp.of_continuousLinearEquiv`
- `PaperLib.NormedSpace.IsAsymptoticLpBasis.isAsymptoticLp`
- `PaperLib.lp.isAsymptoticLpBasis`, `PaperLib.lp.isAsymptoticLp`,
  `PaperLib.ZeroAtInftyContinuousMap.not_isAsymptoticLp`, `PaperLib.lp.not_isAsymptoticLp_of_ne`
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace PaperLib

namespace NormedSpace

/-! ### 6. Asymptotic $\ell_p$ Bases and Spaces (MT Def 3.5 & MMT Def 3.4) -/

section AsymptoticLpDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A Schauder basis `b` of `X` is an *asymptotic `\ell_p` basis* (`1 ≤ p`) with constants
`D₁, D₂ > 0` if for every `n : ℕ` there exists `N : ℕ` such that every `n`-tuple of successive
blocks `x : Fin n → X` supported `≥ N` is `(D₁⁻¹, D₂)`-equivalent to `\ell_p`. -/
@[expose] def IsAsymptoticLpBasis (b : SchauderBasis ℝ X) (p D₁ D₂ : ℝ) : Prop :=
  1 ≤ p ∧ 0 < D₁ ∧ 0 < D₂ ∧
    ∀ n : ℕ, ∃ N : ℕ, ∀ x : Fin n → X, IsSuccessiveBlocks b N x →
      D₁⁻¹ * lpFinNorm p (fun i ↦ ‖x i‖) ≤ ‖∑ i : Fin n, x i‖ ∧
        ‖∑ i : Fin n, x i‖ ≤ D₂ * lpFinNorm p (fun i ↦ ‖x i‖)

/-- Definitional equality for `PaperLib.NormedSpace.IsAsymptoticLpBasis`. -/
theorem isAsymptoticLpBasis_def (b : SchauderBasis ℝ X) (p D₁ D₂ : ℝ) :
    IsAsymptoticLpBasis b p D₁ D₂ = (1 ≤ p ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ n : ℕ, ∃ N : ℕ, ∀ x : Fin n → X, IsSuccessiveBlocks b N x →
        D₁⁻¹ * lpFinNorm p (fun i ↦ ‖x i‖) ≤ ‖∑ i : Fin n, x i‖ ∧
          ‖∑ i : Fin n, x i‖ ≤ D₂ * lpFinNorm p (fun i ↦ ‖x i‖)) := rfl

/-- Characterization of `PaperLib.NormedSpace.IsAsymptoticLpBasis`. -/
@[grind =] theorem isAsymptoticLpBasis_iff {b : SchauderBasis ℝ X} {p D₁ D₂ : ℝ} :
    IsAsymptoticLpBasis b p D₁ D₂ ↔ 1 ≤ p ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ n : ℕ, ∃ N : ℕ, ∀ x : Fin n → X, IsSuccessiveBlocks b N x →
        D₁⁻¹ * lpFinNorm p (fun i ↦ ‖x i‖) ≤ ‖∑ i : Fin n, x i‖ ∧
          ‖∑ i : Fin n, x i‖ ≤ D₂ * lpFinNorm p (fun i ↦ ‖x i‖) := Iff.rfl

/-- Inductive winning-strategy predicate for the subspace player `(S)` in the Maurey–Milman–
Tomczak-Jaegermann asymptotic `\ell_p` game with `k` turns remaining from unit vectors `v`. -/
inductive WinningStrategyS (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p C : ℝ) : ℕ → List Y → Prop
  | zero (v : List Y) : 0 < C → (∀ a : Fin v.length → ℝ,
      C⁻¹ * lpFinNorm p a ≤ ‖∑ i : Fin v.length, a i • v[i]‖ ∧
        ‖∑ i : Fin v.length, a i • v[i]‖ ≤ C * lpFinNorm p a) →
      WinningStrategyS Y p C 0 v
  | succ (k : ℕ) (v : List Y) (S : Submodule ℝ Y) :
      IsClosed (S : Set Y) → Module.Finite ℝ (Y ⧸ S) →
      (∀ y ∈ S, ‖y‖ = 1 → WinningStrategyS Y p C k (v ++ [y])) →
      WinningStrategyS Y p C (k + 1) v

/-- A real normed space `Y` is *asymptotic `\ell_p`* with constant `C` (`1 ≤ p`, `0 < C`) if for
every `ε > 0` and `n : ℕ`, player `(S)` has a `(C + ε)`-winning strategy in the `n`-turn game. -/
@[expose]
def IsAsymptoticLp (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p C : ℝ) : Prop :=
  1 ≤ p ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, WinningStrategyS Y p (C + ε) n []

/-- Definitional equality for `PaperLib.NormedSpace.IsAsymptoticLp`. -/
theorem isAsymptoticLp_def (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p C : ℝ) :
    IsAsymptoticLp Y p C =
      (1 ≤ p ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, WinningStrategyS Y p (C + ε) n []) := rfl

/-- Characterization of `PaperLib.NormedSpace.IsAsymptoticLp`. -/
@[grind =] theorem isAsymptoticLp_iff {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {p C : ℝ} :
    IsAsymptoticLp Y p C ↔
      1 ≤ p ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, WinningStrategyS Y p (C + ε) n [] := Iff.rfl

/-- Non-vacuity: every finite-codimensional submodule of an infinite-dimensional real normed space
contains a unit vector. -/
theorem exists_norm_eq_one_of_finite_quotient {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (hY : ¬ FiniteDimensional ℝ Y) {S : Submodule ℝ Y}
    (hS : Module.Finite ℝ (Y ⧸ S)) : ∃ y ∈ S, ‖y‖ = 1 := by
  have hne : S ≠ ⊥ := by
    rintro rfl
    exact hY (Submodule.quotEquivOfEqBot ⊥ rfl :
      (Y ⧸ (⊥ : Submodule ℝ Y)) ≃ₗ[ℝ] Y).finiteDimensional
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖x‖⁻¹ • x, S.smul_mem _ hxS, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]

end AsymptoticLpDefs

section AsymptoticLpInvariance

private lemma winningStrategyS_submodule {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Submodule ℝ Y} {p C : ℝ} {k : ℕ} {v : List Z}
    (h : WinningStrategyS Y p C k (v.map Z.subtype)) : WinningStrategyS Z p C k v := by
  induction k generalizing v with
  | zero =>
    cases h with | zero _ hC hbound =>
    refine WinningStrategyS.zero v hC fun a ↦ ?_
    have hlen : (v.map Z.subtype).length = v.length := List.length_map _
    let a' : Fin (v.map Z.subtype).length → ℝ := fun i ↦ a ⟨i.1, hlen ▸ i.2⟩
    have hsum : (∑ i : Fin (v.map Z.subtype).length, a' i • (v.map Z.subtype)[i]) =
        (∑ i : Fin v.length, a i • v[i] : Z) := by
      rw [Submodule.coe_sum]
      exact Finset.sum_bij (fun i _ ↦ ⟨i.1, hlen ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h' ↦ Fin.ext (Fin.mk.inj h'))
        (fun j _ ↦ ⟨⟨j.1, hlen.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun i _ ↦ by dsimp only [a']; rw [Fin.getElem_fin, List.getElem_map]; rfl
    have hb := hbound a'
    rwa [hsum, Submodule.norm_coe, lpFinNorm_cast hlen.symm a] at hb
  | succ k ih =>
    cases h with | succ _ _ S hS_closed hS_fin hnext =>
    let f : Z ⧸ S.comap Z.subtype →ₗ[ℝ] Y ⧸ S :=
      (S.comap Z.subtype).liftQ (S.mkQ.comp Z.subtype) fun _ hz ↦
        (Submodule.Quotient.mk_eq_zero S).mpr hz
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero S).mp hq)
    refine WinningStrategyS.succ k v (S.comap Z.subtype)
      (hS_closed.preimage Z.subtypeL.continuous) (Module.Finite.of_injective f hf_inj)
      fun z hz hzn ↦ ih ?_
    rw [List.map_append, List.map_singleton]; exact hnext z hz (by simpa using hzn)

/-- **Hereditary invariance:** every submodule `Z` of an asymptotic `\ell_p` space `Y` is
asymptotic `\ell_p` with the same constant `C`. -/
theorem IsAsymptoticLp.submodule {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p C : ℝ} (hY : IsAsymptoticLp Y p C) (Z : Submodule ℝ Y) : IsAsymptoticLp Z p C :=
  ⟨hY.1, hY.2.1, fun ε hε n ↦ winningStrategyS_submodule (hY.2.2 ε hε n)⟩

private lemma winningStrategyS_of_linearIsometryEquiv {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃ₗᵢ[ℝ] Z) {p C : ℝ} {k : ℕ} {w : List Z}
    (h : WinningStrategyS Y p C k (w.map e.symm)) : WinningStrategyS Z p C k w := by
  induction k generalizing w with
  | zero =>
    cases h with | zero _ hC hbound =>
    refine WinningStrategyS.zero w hC fun a ↦ ?_
    have hlen : (w.map e.symm).length = w.length := List.length_map _
    let a' : Fin (w.map e.symm).length → ℝ := fun i ↦ a ⟨i.1, hlen ▸ i.2⟩
    have hsum : (∑ i : Fin (w.map e.symm).length, a' i • (w.map e.symm)[i]) =
        e.symm (∑ i : Fin w.length, a i • w[i]) := by
      rw [map_sum]
      exact Finset.sum_bij (fun i _ ↦ ⟨i.1, hlen ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h' ↦ Fin.ext (Fin.mk.inj h'))
        (fun j _ ↦ ⟨⟨j.1, hlen.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun i _ ↦ by dsimp only [a']; rw [Fin.getElem_fin, List.getElem_map, map_smul]; rfl
    have hb := hbound a'
    rwa [hsum, e.symm.norm_map, lpFinNorm_cast hlen.symm a] at hb
  | succ k ih =>
    cases h with | succ _ _ S hS_closed hS_fin hnext =>
    have hpre : (S.map e.toLinearMap : Set Z) = e.symm ⁻¹' (S : Set Y) := by
      ext z; simp only [SetLike.mem_coe, Submodule.mem_map, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearEquiv.coe_coe, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ by simpa using hy,
        fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
    have hfin : Module.Finite ℝ (Z ⧸ S.map e.toLinearMap) :=
      (Submodule.Quotient.equiv S (S.map e.toLinearMap) e.toLinearEquiv rfl).finiteDimensional
    refine WinningStrategyS.succ k w (S.map e.toLinearMap)
      (hpre ▸ hS_closed.preimage e.symm.continuous) hfin fun z hz hzn ↦ ih ?_
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    rw [List.map_append, List.map_singleton]
    exact hnext (e.symm (e y)) (by simpa using hy) (by simpa [e.symm.norm_map] using hzn)

/-- **Isometric isomorphism invariance** of `IsAsymptoticLp`. -/
theorem IsAsymptoticLp.of_linearIsometryEquiv {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p C : ℝ} (hY : IsAsymptoticLp Y p C) (e : Y ≃ₗᵢ[ℝ] Z) : IsAsymptoticLp Z p C :=
  ⟨hY.1, hY.2.1, fun ε hε n ↦ winningStrategyS_of_linearIsometryEquiv e (hY.2.2 ε hε n)⟩

private lemma winningStrategyS_of_continuousLinearEquiv {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃L[ℝ] Z) (he_pos : 0 < ‖(e : Y →L[ℝ] Z)‖) (hes_pos : 0 < ‖(e.symm : Z →L[ℝ] Y)‖)
    {p C : ℝ} (hp : 0 < p) {k : ℕ} {w : List Z} (hw : ∀ i : Fin w.length, ‖w[i]‖ = 1)
    (h : WinningStrategyS Y p C k (w.map fun z ↦ ‖e.symm z‖⁻¹ • e.symm z)) :
    WinningStrategyS Z p (C * ‖(e : Y →L[ℝ] Z)‖ * ‖(e.symm : Z →L[ℝ] Y)‖) k w := by
  induction k generalizing w with
  | zero =>
    cases h with | zero _ hC hbound =>
    refine WinningStrategyS.zero w (mul_pos (mul_pos hC he_pos) hes_pos) fun a ↦ ?_
    let f : Z → Y := fun z ↦ ‖e.symm z‖⁻¹ • e.symm z; let v := w.map f
    have hv_len : v.length = w.length := List.length_map _
    let scale (i : Fin w.length) : ℝ := ‖e.symm w[i]‖
    have hsc_pos (i : Fin w.length) : 0 < scale i := norm_pos_iff.mpr fun h0 ↦ by
      have hw0 : w[i] = 0 := e.symm.injective (h0.trans (map_zero e.symm).symm)
      have := hw i; simp [hw0] at this
    have hsc_low (i : Fin w.length) : ‖(e : Y →L[ℝ] Z)‖⁻¹ ≤ scale i := by
      rw [inv_le_iff_one_le_mul₀ he_pos]
      calc (1 : ℝ) = ‖w[i]‖ := (hw i).symm
        _ = ‖e (e.symm w[i])‖ := by rw [e.apply_symm_apply]
        _ ≤ scale i * ‖(e : Y →L[ℝ] Z)‖ := by rw [mul_comm]; exact (e : Y →L[ℝ] Z).le_opNorm _
    have hsc_upp (i : Fin w.length) : scale i ≤ ‖(e.symm : Z →L[ℝ] Y)‖ := by
      have hle := (e.symm : Z →L[ℝ] Y).le_opNorm w[i]
      rw [hw i, mul_one] at hle; exact hle
    let a' : Fin v.length → ℝ := fun i ↦ a ⟨i.1, hv_len ▸ i.2⟩
    let b : Fin v.length → ℝ := fun i ↦ a' i * scale ⟨i.1, hv_len ▸ i.2⟩
    have ha'_norm : lpFinNorm p a' = lpFinNorm p a := lpFinNorm_cast hv_len.symm a
    have hlp_b_le : lpFinNorm p b ≤ ‖(e.symm : Z →L[ℝ] Y)‖ * lpFinNorm p a := by
      rw [← ha'_norm, ← abs_of_pos hes_pos, ← lpFinNorm_smul]
      refine lpFinNorm_mono hp fun i ↦ ?_
      rw [abs_mul, abs_of_pos (hsc_pos _), abs_mul, abs_of_pos hes_pos,
        mul_comm ‖(e.symm : Z →L[ℝ] Y)‖]
      exact mul_le_mul_of_nonneg_left (hsc_upp _) (abs_nonneg _)
    have hlp_a_le : ‖(e : Y →L[ℝ] Z)‖⁻¹ * lpFinNorm p a ≤ lpFinNorm p b := by
      rw [← ha'_norm, ← abs_of_pos (inv_pos.mpr he_pos), ← lpFinNorm_smul]
      refine lpFinNorm_mono hp fun i ↦ ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr he_pos), mul_comm ‖(e : Y →L[ℝ] Z)‖⁻¹, abs_mul,
        abs_of_pos (hsc_pos _)]
      exact mul_le_mul_of_nonneg_left (hsc_low _) (abs_nonneg _)
    have hsum_eq : ∑ i : Fin v.length, b i • v[i] = e.symm (∑ i : Fin w.length, a i • w[i]) := by
      rw [map_sum]
      exact Finset.sum_bij (fun i _ ↦ ⟨i.1, hv_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h' ↦ Fin.ext (Fin.mk.inj h'))
        (fun j _ ↦ ⟨⟨j.1, hv_len.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun i _ ↦ by
          dsimp only [b, a', v, f]
          simp only [Fin.getElem_fin, List.getElem_map]
          have hi : i.1 < w.length := hv_len ▸ i.2
          have hne : ‖e.symm (w[i.1]'hi)‖ ≠ 0 := (hsc_pos ⟨i.1, hi⟩).ne'
          dsimp only [scale]; simp only [Fin.getElem_fin]
          rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hb := hbound b
    constructor
    · have hinv : (C * ‖(e : Y →L[ℝ] Z)‖ * ‖(e.symm : Z →L[ℝ] Y)‖)⁻¹ * lpFinNorm p a =
          ‖(e.symm : Z →L[ℝ] Y)‖⁻¹ * (C⁻¹ * (‖(e : Y →L[ℝ] Z)‖⁻¹ * lpFinNorm p a)) := by
        rw [mul_inv, mul_inv]; ring
      rw [hinv]
      calc ‖(e.symm : Z →L[ℝ] Y)‖⁻¹ * (C⁻¹ * (‖(e : Y →L[ℝ] Z)‖⁻¹ * lpFinNorm p a))
          ≤ ‖(e.symm : Z →L[ℝ] Y)‖⁻¹ * (C⁻¹ * lpFinNorm p b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlp_a_le (inv_pos.mpr hC).le)
              (inv_pos.mpr hes_pos).le
        _ ≤ ‖(e.symm : Z →L[ℝ] Y)‖⁻¹ * ‖e.symm (∑ i : Fin w.length, a i • w[i])‖ := by
            rw [← hsum_eq]; exact mul_le_mul_of_nonneg_left hb.1 (inv_pos.mpr hes_pos).le
        _ ≤ ‖∑ i : Fin w.length, a i • w[i]‖ :=
            (inv_mul_le_iff₀ hes_pos).mpr ((e.symm : Z →L[ℝ] Y).le_opNorm _)
    · calc ‖∑ i : Fin w.length, a i • w[i]‖ = ‖e (∑ i : Fin v.length, b i • v[i])‖ := by
            rw [hsum_eq, e.apply_symm_apply]
        _ ≤ ‖(e : Y →L[ℝ] Z)‖ * (C * (‖(e.symm : Z →L[ℝ] Y)‖ * lpFinNorm p a)) :=
            ((e : Y →L[ℝ] Z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (hb.2.trans (mul_le_mul_of_nonneg_left hlp_b_le hC.le)) he_pos.le)
        _ = (C * ‖(e : Y →L[ℝ] Z)‖ * ‖(e.symm : Z →L[ℝ] Y)‖) * lpFinNorm p a := by ring
  | succ k ih =>
    cases h with | succ _ _ S hS_closed hS_fin hnext =>
    have hpre : (S.map e.toLinearMap : Set Z) = e.symm ⁻¹' (S : Set Y) := by
      ext z; simp only [SetLike.mem_coe, Submodule.mem_map, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.coe_coe, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ by simpa using hy,
        fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
    have hfin : Module.Finite ℝ (Z ⧸ S.map e.toLinearMap) :=
      (Submodule.Quotient.equiv S (S.map e.toLinearMap) e.toLinearEquiv rfl).finiteDimensional
    refine WinningStrategyS.succ k w (S.map e.toLinearMap)
      (hpre ▸ hS_closed.preimage e.symm.continuous) hfin fun z hz hzn ↦ ?_
    have hsz_ne : e.symm z ≠ 0 := fun h0 ↦ by
      have hz0 : z = 0 := e.symm.injective (h0.trans (map_zero e.symm).symm); simp [hz0] at hzn
    have hsz_S : e.symm z ∈ S := by obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz; simpa using hy
    have hy_norm : ‖‖e.symm z‖⁻¹ • e.symm z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsz_ne)]
    have hnext' := hnext (‖e.symm z‖⁻¹ • e.symm z) (S.smul_mem _ hsz_S) hy_norm
    have hmap : w.map (fun z ↦ ‖e.symm z‖⁻¹ • e.symm z) ++ [‖e.symm z‖⁻¹ • e.symm z] =
        (w ++ [z]).map (fun z ↦ ‖e.symm z‖⁻¹ • e.symm z) := by simp
    rw [hmap] at hnext'
    refine ih (fun i ↦ ?_) hnext'
    have hi : i.1 < w.length ∨ i.1 = w.length := by
      have h : i.1 < w.length + 1 := by
        simpa only [List.length_append, List.length_singleton] using i.2
      omega
    rcases hi with hlt | heq
    · rw [Fin.getElem_fin, List.getElem_append_left hlt]; exact hw ⟨i.1, hlt⟩
    · rw [Fin.getElem_fin, List.getElem_append_right (by omega)]; simp [heq, hzn]

/-- **Topological linear isomorphism invariance:** if `e : Y ≃L[ℝ] Z` with `[Nontrivial Y]` and
`IsAsymptoticLp Y p C`, then `IsAsymptoticLp Z p (C * ‖e‖ * ‖e.symm‖)`. -/
theorem IsAsymptoticLp.of_continuousLinearEquiv {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial Y]
    {p C : ℝ} (hY : IsAsymptoticLp Y p C) (e : Y ≃L[ℝ] Z) :
    IsAsymptoticLp Z p (C * ‖(e : Y →L[ℝ] Z)‖ * ‖(e.symm : Z →L[ℝ] Y)‖) := by
  have he_pos : 0 < ‖(e : Y →L[ℝ] Z)‖ := norm_pos_iff.mpr fun h0 ↦ by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    exact hy (e.injective
      ((by simpa using DFunLike.congr_fun h0 y : e y = 0).trans (map_zero e).symm))
  have hes_pos : 0 < ‖(e.symm : Z →L[ℝ] Y)‖ := norm_pos_iff.mpr fun h0 ↦ by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have h1 := DFunLike.congr_fun h0 (e y); simp only [zero_apply] at h1
    exact hy (e.symm_apply_apply y ▸ h1)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hY.1
  refine ⟨hY.1, mul_pos (mul_pos hY.2.1 he_pos) hes_pos, fun ε hε n ↦ ?_⟩
  let δ := ε / (‖(e : Y →L[ℝ] Z)‖ * ‖(e.symm : Z →L[ℝ] Y)‖)
  have hres := winningStrategyS_of_continuousLinearEquiv (w := []) e he_pos hes_pos hp0
    (fun i ↦ absurd i.2 (Nat.not_lt_zero _))
    (hY.2.2 δ (div_pos hε (mul_pos he_pos hes_pos)) n)
  rwa [show (C + δ) * ‖(e : Y →L[ℝ] Z)‖ * ‖(e.symm : Z →L[ℝ] Y)‖ =
    C * ‖(e : Y →L[ℝ] Z)‖ * ‖(e.symm : Z →L[ℝ] Y)‖ + ε from by
    dsimp [δ]; field_simp [he_pos.ne', hes_pos.ne']] at hres

end AsymptoticLpInvariance

section AsymptoticLpBasisToSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma isAsymptoticLpBasis_game_aux {b : SchauderBasis ℝ Y} {p D₁ D₂ C ε δ : ℝ}
    (hp : 1 ≤ p) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hC : C = max D₁ D₂) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ_half : δ ≤ 1 / 2) (n : ℕ) {N : ℕ}
    (hN : ∀ x : Fin n → Y, IsSuccessiveBlocks b N x →
      D₁⁻¹ * lpFinNorm p (fun i ↦ ‖x i‖) ≤ ‖∑ i : Fin n, x i‖ ∧
        ‖∑ i : Fin n, x i‖ ≤ D₂ * lpFinNorm p (fun i ↦ ‖x i‖))
    (hδ_hi : δ * (D₂ + n) ≤ ε) (hδ_lo : δ * (D₁⁻¹ + n) ≤ D₁⁻¹ - (C + ε)⁻¹) :
    ∀ (k m : ℕ), m + k = n → ∀ (M : ℕ), N ≤ M →
      ∀ (v : List Y) (hv_len : v.length = m), (∀ i : Fin m, ‖v[i.1]'(hv_len ▸ i.2)‖ = 1) →
      ∀ (u : Fin m → Y) (pIdx : Fin (m + 1) → ℕ),
        StrictMono pIdx → N ≤ pIdx 0 → pIdx (Fin.last m) ≤ M →
        (∀ i : Fin m, u i ∈ Submodule.span ℝ (b '' Set.Ico (pIdx i.castSucc) (pIdx i.succ))) →
        (∀ i : Fin m, ‖v[i.1]'(hv_len ▸ i.2) - u i‖ < δ) →
        WinningStrategyS Y p (C + ε) k v := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hCe_pos : 0 < C + ε := add_pos (hC ▸ lt_max_of_lt_left hD₁) hε
  intro k
  induction k with
  | zero =>
    intro m hm M _ v hv_len hv_norm u pIdx hp_strict hp0_ge hpM_le hu_mem hvu_close
    subst hm; refine WinningStrategyS.zero v hCe_pos fun a ↦ ?_
    let a' : Fin m → ℝ := fun i ↦ a ⟨i.1, hv_len.symm ▸ i.2⟩
    have hsum_v : ∑ i : Fin v.length, a i • v[i] = ∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2) :=
      Finset.sum_bij (fun i _ ↦ ⟨i.1, hv_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h' ↦ Fin.ext (Fin.mk.inj h'))
        (fun j _ ↦ ⟨⟨j.1, hv_len.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun _ _ ↦ rfl
    rw [hsum_v, ← lpFinNorm_cast hv_len a]
    have hu_bound := hN (fun i ↦ a' i • u i) ⟨pIdx, hp_strict, hp0_ge,
      fun i ↦ Submodule.smul_mem _ _ (hu_mem i)⟩
    have hu_hi (i : Fin m) : ‖u i‖ ≤ 1 + δ := by
      have h1 := norm_sub_norm_le (u i) (v[i.1]'(hv_len ▸ i.2)); rw [hv_norm i, norm_sub_rev] at h1
      linarith [hvu_close i]
    have hu_lo (i : Fin m) : 1 - δ ≤ ‖u i‖ := by
      have h1 := norm_sub_norm_le (v[i.1]'(hv_len ▸ i.2)) (u i); rw [hv_norm i] at h1
      linarith [hvu_close i]
    have hlp_hi : lpFinNorm p (fun i ↦ ‖a' i • u i‖) ≤ (1 + δ) * lpFinNorm p a' := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ 1 + δ), ← lpFinNorm_smul]
      exact lpFinNorm_mono hp0 fun i ↦ by
        rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + δ), mul_comm (1 + δ)]
        exact mul_le_mul_of_nonneg_left (hu_hi i) (abs_nonneg _)
    have hlp_lo : (1 - δ) * lpFinNorm p a' ≤ lpFinNorm p (fun i ↦ ‖a' i • u i‖) := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ 1 - δ), ← lpFinNorm_smul]
      exact lpFinNorm_mono hp0 fun i ↦ by
        rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 - δ), mul_comm (1 - δ)]
        exact mul_le_mul_of_nonneg_left (hu_lo i) (abs_nonneg _)
    have herr : ‖∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2) - ∑ i : Fin m, a' i • u i‖ ≤
        (m : ℝ) * δ * lpFinNorm p a' := by
      calc ‖∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2) - ∑ i : Fin m, a' i • u i‖
          = ‖∑ i : Fin m, a' i • (v[i.1]'(hv_len ▸ i.2) - u i)‖ := by
            congr 1; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
        _ ≤ ∑ _i : Fin m, lpFinNorm p a' * δ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (abs_apply_le_lpFinNorm hp0 a' i) (hvu_close i).le (norm_nonneg _)
                (lpFinNorm_nonneg p a'))
        _ = (m : ℝ) * δ * lpFinNorm p a' := by simp; ring
    have hna_nn := lpFinNorm_nonneg p a'
    have hsub_tri := norm_sub_norm_le (∑ i : Fin m, a' i • u i)
      (∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2))
    rw [norm_sub_rev] at hsub_tri
    have hadd_tri := norm_sub_norm_le (∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2))
      (∑ i : Fin m, a' i • u i)
    have hD₂C : D₂ ≤ C := hC ▸ le_max_right D₁ D₂
    constructor
    · have h1 := (mul_le_mul_of_nonneg_left hlp_lo (inv_pos.mpr hD₁).le).trans hu_bound.1
      have hcoef : (C + ε)⁻¹ ≤ D₁⁻¹ - δ * (D₁⁻¹ + (m : ℝ)) := by
        simpa only [Nat.add_zero] using show (C + ε)⁻¹ ≤ D₁⁻¹ - δ * (D₁⁻¹ + ((m + 0 : ℕ) : ℝ))
          from by linarith
      have htri_lo : ‖∑ i : Fin m, a' i • u i‖ - (m : ℝ) * δ * lpFinNorm p a' ≤
          ‖∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2)‖ := by linarith [hsub_tri, herr]
      calc (C + ε)⁻¹ * lpFinNorm p a'
          ≤ (D₁⁻¹ - δ * (D₁⁻¹ + (m : ℝ))) * lpFinNorm p a' :=
            mul_le_mul_of_nonneg_right hcoef hna_nn
        _ = D₁⁻¹ * ((1 - δ) * lpFinNorm p a') - (m : ℝ) * δ * lpFinNorm p a' := by ring
        _ ≤ ‖∑ i : Fin m, a' i • u i‖ - (m : ℝ) * δ * lpFinNorm p a' := sub_le_sub_right h1 _
        _ ≤ ‖∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2)‖ := htri_lo
    · have h1 := hu_bound.2.trans (mul_le_mul_of_nonneg_left hlp_hi hD₂.le)
      have hcoef : D₂ + δ * (D₂ + (m : ℝ)) ≤ C + ε := by
        have hm0 : (m : ℝ) = ((m + 0 : ℕ) : ℝ) := by simp
        rw [hm0]; linarith
      have htri_hi : ‖∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2)‖ ≤
          ‖∑ i : Fin m, a' i • u i‖ + (m : ℝ) * δ * lpFinNorm p a' := by linarith [hadd_tri, herr]
      calc ‖∑ i : Fin m, a' i • v[i.1]'(hv_len ▸ i.2)‖
          ≤ ‖∑ i : Fin m, a' i • u i‖ + (m : ℝ) * δ * lpFinNorm p a' := htri_hi
        _ ≤ D₂ * ((1 + δ) * lpFinNorm p a') + (m : ℝ) * δ * lpFinNorm p a' := add_le_add_left h1 _
        _ = (D₂ + δ * (D₂ + (m : ℝ))) * lpFinNorm p a' := by ring
        _ ≤ (C + ε) * lpFinNorm p a' := mul_le_mul_of_nonneg_right hcoef hna_nn
  | succ k ih =>
    intro m hm M hNM v hv_len hv_norm u pIdx hp_strict hp0_ge hpM_le hu_mem hvu_close
    let S : Submodule ℝ Y := LinearMap.ker (b.proj M : Y →ₗ[ℝ] Y)
    have hrange : FiniteDimensional ℝ (b.proj M : Y →ₗ[ℝ] Y).range := by
      rw [show (b.proj M : Y →ₗ[ℝ] Y).range = (b.proj M).toLinearMap.range from rfl,
        b.range_proj_eq_span M]
      exact FiniteDimensional.span_of_finite ℝ ((Finset.range M).finite_toSet.image b)
    refine WinningStrategyS.succ k v S (b.proj M).isClosed_ker
      (b.proj M : Y →ₗ[ℝ] Y).quotKerEquivRange.symm.finiteDimensional fun y hy hyn ↦ ?_
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (b.tendsto_proj y) δ hδ
    let M' : ℕ := max (M + 1) M₁
    have hMM' : M < M' := lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
    have hy_close : ‖y - b.proj M' y‖ < δ := by
      simpa only [dist_eq_norm, norm_sub_rev] using hM₁ M' (le_max_right _ _)
    let uNew : Y := b.proj M' y
    have huNew_mem : uNew ∈ Submodule.span ℝ (b '' Set.Ico M M') := by
      have heq : uNew = ∑ i ∈ Finset.Ico M M', b.coord i y • b i := by
        have hker : (b.proj M : Y →ₗ[ℝ] Y) y = 0 := LinearMap.mem_ker.mp hy
        have hpM' : (b.proj M' : Y →ₗ[ℝ] Y) y = ∑ i ∈ Finset.range M', b.coord i y • b i :=
          b.proj_apply M' y
        have hpM0 : (b.proj M : Y →ₗ[ℝ] Y) y = ∑ i ∈ Finset.range M, b.coord i y • b i :=
          b.proj_apply M y
        calc uNew = (b.proj M' : Y →ₗ[ℝ] Y) y - (b.proj M : Y →ₗ[ℝ] Y) y := by
              rw [hker, sub_zero]; rfl
          _ = ∑ i ∈ Finset.range M', b.coord i y • b i -
                ∑ i ∈ Finset.range M, b.coord i y • b i := by rw [hpM', hpM0]
          _ = ∑ i ∈ Finset.Ico M M', b.coord i y • b i := (Finset.sum_Ico_eq_sub _ hMM'.le).symm
      rw [heq]; exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Ico.mp hi, rfl⟩)
    let pIdx' := Fin.snoc (α := fun _ ↦ ℕ) pIdx M'
    have hp'_strict : StrictMono pIdx' := fun i j hij ↦ by
      dsimp only [pIdx']
      rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · exact absurd hij (Fin.le_last j).not_gt
      · have hi' : i.1 < m + 1 := hi
        have hi0 : i = (⟨i.1, hi'⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hj
        · rw [hi0, Fin.snoc_castSucc, Fin.snoc_last]
          exact (hp_strict.monotone (Fin.le_last _)).trans_lt (hpM_le.trans_lt hMM')
        · have hj' : j.1 < m + 1 := hj
          have hj0 : j = (⟨j.1, hj'⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
          rw [hi0, hj0, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hp_strict (Fin.mk_lt_mk.mpr hij)
    have hp'0 : N ≤ pIdx' 0 := by
      change N ≤ Fin.snoc (α := fun _ ↦ ℕ) pIdx M' (0 : Fin (m + 1)).castSucc
      rw [Fin.snoc_castSucc]; exact hp0_ge
    let u' := Fin.snoc (α := fun _ ↦ Y) u uNew
    have hu'_mem (i : Fin (m + 1)) :
        u' i ∈ Submodule.span ℝ (b '' Set.Ico (pIdx' i.castSucc) (pIdx' i.succ)) := by
      dsimp only [u', pIdx']
      rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact Submodule.span_mono (Set.image_mono (Set.Ico_subset_Ico_left hpM_le)) huNew_mem
      · have hi' : i.1 < m := hi
        have hi0 : i = (⟨i.1, hi'⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hi0, Fin.succ_castSucc]; simp only [Fin.snoc_castSucc]; exact hu_mem ⟨i.1, hi'⟩
    have hv_len' : (v ++ [y]).length = m + 1 := by simp [hv_len]
    have hv_len_lt (i : Fin (m + 1)) : i.1 < (v ++ [y]).length := by rw [hv_len']; exact i.2
    have hv_norm'_gen (j : Fin (v ++ [y]).length) : ‖(v ++ [y])[j]‖ = 1 := by
      have hj : j.1 < v.length ∨ j.1 = v.length := by
        have h : j.1 < v.length + 1 := by
          simpa only [List.length_append, List.length_singleton] using j.2
        omega
      rcases hj with hlt | heq
      · rw [Fin.getElem_fin, List.getElem_append_left hlt]; exact hv_norm ⟨j.1, by omega⟩
      · rw [Fin.getElem_fin, List.getElem_append_right (by omega)]; simp [heq, hyn]
    have hvu'_close_gen (j : Fin (v ++ [y]).length) (j' : Fin (m + 1)) (hj : j.1 = j'.1) :
        ‖(v ++ [y])[j] - u' j'‖ < δ := by
      have hlen_j : j.1 < v.length ∨ j.1 = v.length := by
        have _h : j.1 < v.length + 1 := by
          simpa only [List.length_append, List.length_singleton] using j.2
        omega
      rcases hlen_j with hlt | heq
      · have hlt' : j.1 < m := hv_len ▸ hlt
        have hj' : j' = (⟨j.1, hlt'⟩ : Fin m).castSucc := Fin.ext hj.symm
        rw [Fin.getElem_fin, List.getElem_append_left hlt, congrArg u' hj']
        dsimp only [u']; rw [Fin.snoc_castSucc]; exact hvu_close ⟨j.1, hlt'⟩
      · have hj' : j' = Fin.last m := Fin.ext (by simp [← hj, heq, hv_len])
        rw [Fin.getElem_fin, List.getElem_append_right (by omega), congrArg u' hj']
        dsimp only [u']; rw [Fin.snoc_last]
        simp only [heq, Nat.sub_self, List.getElem_singleton]; exact hy_close
    have hv_norm' (i : Fin (m + 1)) : ‖(v ++ [y])[i.1]'(hv_len_lt i)‖ = 1 :=
      hv_norm'_gen ⟨i.1, hv_len_lt i⟩
    have hvu'_close' (i : Fin (m + 1)) : ‖(v ++ [y])[i.1]'(hv_len_lt i) - u' i‖ < δ :=
      hvu'_close_gen ⟨i.1, hv_len_lt i⟩ i rfl
    exact ih (m + 1) (by omega) M' (hNM.trans hMM'.le) (v ++ [y]) hv_len' hv_norm' u' pIdx'
      hp'_strict hp'0 (by simp [pIdx']) hu'_mem hvu'_close'

/-- Every normed space with an asymptotic `\ell_p` Schauder basis (`1 ≤ p`, `D₁, D₂ > 0`) is
asymptotic `\ell_p` with constant `max D₁ D₂`. -/
theorem IsAsymptoticLpBasis.isAsymptoticLp {b : SchauderBasis ℝ Y} {p D₁ D₂ : ℝ}
    (hb : IsAsymptoticLpBasis b p D₁ D₂) : IsAsymptoticLp Y p (max D₁ D₂) := by
  obtain ⟨hp, hD₁, hD₂, hblocks⟩ := hb
  set C := max D₁ D₂
  refine ⟨hp, lt_max_of_lt_left hD₁, fun ε hε n ↦ ?_⟩
  obtain ⟨N, hN⟩ := hblocks n
  have hgap : 0 < D₁⁻¹ - (C + ε)⁻¹ := sub_pos.mpr (inv_strictAnti₀ hD₁
    ((le_max_left D₁ D₂).trans_lt (lt_add_of_pos_right C hε)))
  let δ := min (1 / 2) (min (ε / (D₂ + n + 1)) ((D₁⁻¹ - (C + ε)⁻¹) / (D₁⁻¹ + n + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (lt_min (div_pos hε (by positivity)) (div_pos hgap (by positivity)))
  have hδ_hi : δ * (D₂ + n) ≤ ε :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity)))
  have hδ_lo : δ * (D₁⁻¹ + n) ≤ D₁⁻¹ - (C + ε)⁻¹ :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity)))
  exact isAsymptoticLpBasis_game_aux hp hD₁ hD₂ rfl hε hδ_pos (min_le_left _ _) n hN hδ_hi hδ_lo
    n 0 (Nat.zero_add n) N le_rfl [] rfl (fun i ↦ Fin.elim0 i) Fin.elim0 (fun _ ↦ N)
    (fun a b h ↦ absurd h (by omega)) le_rfl le_rfl (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

end AsymptoticLpBasisToSpace

end NormedSpace

section Witnesses

open _root_.PaperLib.NormedSpace

private lemma lp_norm_sum_eq_lpFinNorm_of_disjoint {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {n : ℕ} {x : Fin n → lp (fun _ : ℕ ↦ ℝ) p}
    (hdisj : ∀ (i : ℕ) (j₁ j₂ : Fin n), j₁ ≠ j₂ → x j₁ i = 0 ∨ x j₂ i = 0) :
    ‖∑ j : Fin n, x j‖ = lpFinNorm p.toReal (fun j ↦ ‖x j‖) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hpt (i : ℕ) : ‖(∑ j : Fin n, x j) i‖ ^ p.toReal = ∑ j : Fin n, ‖x j i‖ ^ p.toReal := by
    have hval : (∑ j : Fin n, x j) i = ∑ j : Fin n, x j i := by
      rw [lp.coeFn_sum]; simp [Finset.sum_apply]
    rw [hval]
    by_cases hex : ∃ j₀ : Fin n, x j₀ i ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hzero (j : Fin n) (hj : j ≠ j₀) : x j i = 0 := (hdisj i j j₀ hj).resolve_right hj₀
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ hzero j hj) (fun h ↦ absurd (Finset.mem_univ _) h)]
      symm; exact Finset.sum_eq_single j₀
        (fun j _ hj ↦ by rw [hzero j hj, norm_zero, Real.zero_rpow hp0.ne'])
        (fun h ↦ absurd (Finset.mem_univ _) h)
    · push Not at hex; simp [hex, Real.zero_rpow hp0.ne']
  have hsum_all : HasSum (fun i : ℕ ↦ ‖(∑ j : Fin n, x j) i‖ ^ p.toReal)
      (∑ j : Fin n, ‖x j‖ ^ p.toReal) := by
    simp_rw [hpt]; exact hasSum_sum fun j _ ↦ lp.hasSum_norm hp0 (x j)
  rw [lpFinNorm_of_pos hp0]
  have hres := congrArg (· ^ (1 / p.toReal))
    (hsum_all.unique (lp.hasSum_norm hp0 (∑ j : Fin n, x j))).symm
  have hfin : (∑ j : Fin n, ‖x j‖ ^ p.toReal) = ∑ j : Fin n, |‖x j‖| ^ p.toReal :=
    Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (norm_nonneg _)]
  rw [← hfin]
  simpa only [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] using hres

private lemma lp_disjoint_of_span_Ico {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) {n : ℕ}
    {pIdx : Fin (n + 1) → ℕ} (hp_strict : StrictMono pIdx) {x : Fin n → lp (fun _ : ℕ ↦ ℝ) q}
    (hx : ∀ k : Fin n, x k ∈ Submodule.span ℝ
      ((lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) hq).toSchauderBasis ''
        Set.Ico (pIdx k.castSucc) (pIdx k.succ))) :
    ∀ (i : ℕ) (j₁ j₂ : Fin n), j₁ ≠ j₂ → x j₁ i = 0 ∨ x j₂ i = 0 := by
  have hsupp (k : Fin n) (i : ℕ) (hi : i ∉ Set.Ico (pIdx k.castSucc) (pIdx k.succ)) :
      x k i = 0 := by
    have hmem' : x k ∈ Submodule.span ℝ (Set.range fun j : Set.Ico (pIdx k.castSucc) (pIdx k.succ) ↦
        lp.single q j.1 (1 : ℝ)) := by convert hx k using 2; ext y; simp
    exact lp.apply_eq_zero_of_mem_span_single
      (fun j : Set.Ico (pIdx k.castSucc) (pIdx k.succ) ↦ j.1) hmem' (by simpa using hi)
  intro i j₁ j₂ hne
  by_cases h1 : i ∈ Set.Ico (pIdx j₁.castSucc) (pIdx j₁.succ)
  · right; refine hsupp j₂ i fun h2 ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := hp_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      exact absurd (h1.2.trans_le hle) h2.1.not_gt
    · have hle := hp_strict.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      exact absurd (h2.2.trans_le hle) h1.1.not_gt
  · left; exact hsupp j₁ i h1

/-- **Benchmark witness:** for `1 ≤ p < ∞`, the canonical basis of `ℓ^p(ℕ, ℝ)` is an
asymptotic `\ell_p` basis with constants `D₁ = 1` and `D₂ = 1`. -/
theorem lp.isAsymptoticLpBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsAsymptoticLpBasis (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) hp).toSchauderBasis
      p.toReal 1 1 := by
  refine ⟨by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p), zero_lt_one, zero_lt_one,
    fun n ↦ ⟨0, fun x hx ↦ ?_⟩⟩
  obtain ⟨pIdx, hp_strict, -, hmem⟩ := hx
  rw [lp_norm_sum_eq_lpFinNorm_of_disjoint hp (lp_disjoint_of_span_Ico hp hp_strict hmem)]
  simp only [inv_one, one_mul]; exact ⟨le_rfl, le_rfl⟩

/-- **Benchmark witness:** for `1 ≤ p < ∞`, `ℓ^p(ℕ, ℝ)` is asymptotic `\ell_p` with constant `1`. -/
theorem lp.isAsymptoticLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsAsymptoticLp (lp (fun _ : ℕ ↦ ℝ) p) p.toReal 1 := by
  simpa using (lp.isAsymptoticLpBasis (p := p) hp).isAsymptoticLp

private lemma exists_mem_span_Ico_of_finite_quotient {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (b : SchauderBasis ℝ Y) (S : Submodule ℝ Y) [Module.Finite ℝ (Y ⧸ S)]
    (N : ℕ) :
    ∃ y ∈ S, ‖y‖ = 1 ∧
      y ∈ Submodule.span ℝ (b '' Set.Ico N (N + Module.finrank ℝ (Y ⧸ S) + 1)) := by
  let d := Module.finrank ℝ (Y ⧸ S)
  let f : Fin (d + 1) → Y := fun j ↦ b (N + j.1)
  have hf_lin : LinearIndependent ℝ f := b.linearIndependent.comp (fun j : Fin (d + 1) ↦ N + j.1)
    fun i₁ i₂ h ↦ Fin.ext (by have h' : N + i₁.1 = N + i₂.1 := h; omega)
  let V := Submodule.span ℝ (Set.range f)
  have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let T : V →ₗ[ℝ] Y ⧸ S := S.mkQ.comp V.subtype
  have hrank : Module.finrank ℝ (LinearMap.range T) +
      Module.finrank ℝ (LinearMap.ker T) = d + 1 := by
    rw [LinearMap.finrank_range_add_finrank_ker T, finrank_span_eq_card hf_lin, Fintype.card_fin]
  have hle : Module.finrank ℝ (LinearMap.range T) ≤ d := Submodule.finrank_le (LinearMap.range T)
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    have : Module.finrank ℝ (LinearMap.ker T) = 0 := by rw [hbot, finrank_bot]
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨‖(v : Y)‖⁻¹ • (v : Y),
    S.smul_mem _ ((Submodule.Quotient.mk_eq_zero S).mp (LinearMap.mem_ker.mp hv_mem)), ?_,
    Submodule.smul_mem _ _ (Submodule.span_mono ?_ v.2)⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦ hv_ne (Subtype.ext h0))]
  · rintro _ ⟨j, rfl⟩; exact ⟨N + j.1, ⟨Nat.le_add_right _ _, by omega⟩, rfl⟩

private lemma not_winningStrategyS_of_blocks {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : SchauderBasis ℝ Y) {p C : ℝ} {n : ℕ}
    (hfail : ∀ v : List Y, v.length = n → (∀ i : Fin v.length, ‖v[i]‖ = 1) →
      (∃ pIdx : Fin (v.length + 1) → ℕ, StrictMono pIdx ∧ ∀ i : Fin v.length,
        v[i] ∈ Submodule.span ℝ (b '' Set.Ico (pIdx i.castSucc) (pIdx i.succ))) →
      ¬ (∀ a : Fin v.length → ℝ, C⁻¹ * lpFinNorm p a ≤ ‖∑ i : Fin v.length, a i • v[i]‖ ∧
        ‖∑ i : Fin v.length, a i • v[i]‖ ≤ C * lpFinNorm p a)) :
    ∀ (k : ℕ) (v : List Y), v.length + k = n → (∀ i : Fin v.length, ‖v[i]‖ = 1) →
      (∃ pIdx : Fin (v.length + 1) → ℕ, StrictMono pIdx ∧ ∀ i : Fin v.length,
        v[i] ∈ Submodule.span ℝ (b '' Set.Ico (pIdx i.castSucc) (pIdx i.succ))) →
      ¬ WinningStrategyS Y p C k v := by
  intro k
  induction k with
  | zero =>
    intro v hv_len hv_norm hv_blocks hwin
    cases hwin with | zero _ _ hbound => exact hfail v (by omega) hv_norm hv_blocks hbound
  | succ k ih =>
    intro v hv_len hv_norm hv_blocks hwin
    cases hwin with | succ _ _ S _ hS_fin hnext =>
    obtain ⟨pIdx, hp_strict, hv_mem⟩ := hv_blocks
    let M := pIdx (Fin.last v.length)
    obtain ⟨y, hyS, hyn, hy_mem⟩ := exists_mem_span_Ico_of_finite_quotient b S M
    let M' := M + Module.finrank ℝ (Y ⧸ S) + 1
    have hMM' : M < M' := by omega
    have hv_norm' : ∀ i : Fin (v ++ [y]).length, ‖(v ++ [y])[i]‖ = 1 := fun i ↦ by
      have hi : i.1 < v.length ∨ i.1 = v.length := by
        have h : i.1 < v.length + 1 := by
          simpa only [List.length_append, List.length_singleton] using i.2
        omega
      rcases hi with hlt | heq
      · rw [Fin.getElem_fin, List.getElem_append_left hlt]; exact hv_norm ⟨i.1, hlt⟩
      · rw [Fin.getElem_fin, List.getElem_append_right (by omega)]; simp [heq, hyn]
    let pIdx' : Fin ((v ++ [y]).length + 1) → ℕ :=
      fun i ↦ if hi : i.1 < v.length + 1 then pIdx ⟨i.1, hi⟩ else M'
    have hp'_strict : StrictMono pIdx' := by
      intro i j hij
      have hi2 : i.1 < v.length + 2 := by
        simpa only [List.length_append, List.length_singleton] using i.2
      have hj2 : j.1 < v.length + 2 := by
        simpa only [List.length_append, List.length_singleton] using j.2
      dsimp only [pIdx']
      rcases lt_or_ge i.1 (v.length + 1) with hi | hi <;>
        rcases lt_or_ge j.1 (v.length + 1) with hj | hj
      · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)]
        exact hp_strict (Fin.mk_lt_mk.mpr hij)
      · rw [dite_eq_left_of_eq_true (eq_true hi),
          dite_eq_right_of_eq_false (eq_false (not_lt.mpr hj))]
        exact (hp_strict.monotone (Fin.le_last ⟨i.1, hi⟩)).trans_lt hMM'
      · omega
      · omega
    have hv_mem' : ∀ i : Fin (v ++ [y]).length, (v ++ [y])[i] ∈
        Submodule.span ℝ (b '' Set.Ico (pIdx' i.castSucc) (pIdx' i.succ)) := fun i ↦ by
      have hi2 : i.1 < v.length + 1 := by
        simpa only [List.length_append, List.length_singleton] using i.2
      have hc : pIdx' i.castSucc = pIdx ⟨i.1, hi2⟩ :=
        dite_eq_left_of_eq_true (eq_true hi2)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi2) with hlt | heq
      · have hs : pIdx' i.succ = pIdx ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩ :=
          dite_eq_left_of_eq_true (eq_true (Nat.succ_lt_succ hlt))
        rw [Fin.getElem_fin, List.getElem_append_left hlt, hc, hs]
        exact hv_mem ⟨i.1, hlt⟩
      · have hs : pIdx' i.succ = M' :=
          dite_eq_right_of_eq_false (eq_false (by simp [heq]))
        have hc' : pIdx' i.castSucc = M := hc.trans (congrArg pIdx (Fin.ext (by simp [heq])))
        rw [Fin.getElem_fin, List.getElem_append_right (by omega), hc', hs]
        simp only [heq, Nat.sub_self, List.getElem_singleton]; exact hy_mem
    exact ih (v ++ [y]) (by simp; omega) hv_norm' ⟨pIdx', hp'_strict, hv_mem'⟩ (hnext y hyS hyn)

/-- **Negative non-tautology witness:** `C₀(ℕ, ℝ)` is not asymptotic `\ell_p` for any `1 ≤ p` and
any `C > 0`. -/
theorem ZeroAtInftyContinuousMap.not_isAsymptoticLp {p C : ℝ} : ¬ IsAsymptoticLp C₀(ℕ, ℝ) p C := by
  rintro ⟨hp, hC, hstrat⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let b := (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).toSchauderBasis
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) ^ p)
  let n' := max n 1
  have hn'_rpow : C + 1 < (n' : ℝ) ^ (1 / p) := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (hn.trans_le (Nat.cast_le.mpr (le_max_left n 1))) (one_div_pos.mpr hp0)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hfail : ∀ v : List C₀(ℕ, ℝ), v.length = n' → (∀ i : Fin v.length, ‖v[i]‖ = 1) →
      (∃ pIdx : Fin (v.length + 1) → ℕ, StrictMono pIdx ∧ ∀ i : Fin v.length,
        v[i] ∈ Submodule.span ℝ (b '' Set.Ico (pIdx i.castSucc) (pIdx i.succ))) →
      ¬ (∀ a : Fin v.length → ℝ, (C + 1)⁻¹ * lpFinNorm p a ≤ ‖∑ i : Fin v.length, a i • v[i]‖ ∧
        ‖∑ i : Fin v.length, a i • v[i]‖ ≤ (C + 1) * lpFinNorm p a) := by
    intro v hv_len hv_norm ⟨pIdx, hp_strict, hv_mem⟩ hbound
    have hlow := (hbound (fun _ ↦ 1)).1
    have hlen_rpow : (v.length : ℝ) ^ (1 / p) = (n' : ℝ) ^ (1 / p) := by rw [hv_len]
    rw [lpFinNorm_const_one hp0, hlen_rpow] at hlow
    have hsupp (i : Fin v.length) (m : ℕ) (hm : m ∉ Set.Ico (pIdx i.castSucc) (pIdx i.succ)) :
        (v[i] : C₀(ℕ, ℝ)) m = 0 := by
      have hsub : Submodule.span ℝ (b '' Set.Ico (pIdx i.castSucc) (pIdx i.succ)) ≤
          LinearMap.ker ((ZeroAtInftyContinuousMap.evalCLM ℝ m :
            C₀(ℕ, ℝ) →L[ℝ] ℝ) : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ) :=
        Submodule.span_le.mpr <| by
          rintro _ ⟨j, hj, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker]
          have hbj : b j = ZeroAtInftyContinuousMap.single j (1 : ℝ) := by simp [b]
          rw [ContinuousLinearMap.coe_coe, ZeroAtInftyContinuousMap.evalCLM_apply,
            hbj, ZeroAtInftyContinuousMap.single_apply]
          exact ite_eq_right_iff.mpr fun hmj ↦ absurd (hmj ▸ hj) hm
      simpa only [ContinuousLinearMap.coe_coe, ZeroAtInftyContinuousMap.evalCLM_apply] using
        LinearMap.mem_ker.mp (hsub (hv_mem i))
    have hsum_le : ‖∑ i : Fin v.length, (1 : ℝ) • v[i]‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun m ↦ ?_
      have hval : (∑ i : Fin v.length, (1 : ℝ) • v[i]) m =
          ∑ i : Fin v.length, (v[i] : C₀(ℕ, ℝ)) m := by
        simpa only [one_smul, ZeroAtInftyContinuousMap.evalCLM_apply] using
          map_sum (ZeroAtInftyContinuousMap.evalCLM ℝ m : C₀(ℕ, ℝ) →L[ℝ] ℝ)
            (fun i : Fin v.length ↦ v[i]) Finset.univ
      rw [hval]
      by_cases hex : ∃ i₀ : Fin v.length, (v[i₀] : C₀(ℕ, ℝ)) m ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hex
        have hzero (i : Fin v.length) (hi : i ≠ i₀) : (v[i] : C₀(ℕ, ℝ)) m = 0 :=
          hsupp i m fun hm_mem ↦ hi₀ <| hsupp i₀ m fun hm₀ ↦ by
            rcases lt_or_gt_of_ne hi with hlt | hgt
            · exact absurd (hm_mem.2.trans_le
                (hp_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt))) hm₀.1.not_gt
            · exact absurd (hm₀.2.trans_le
                (hp_strict.monotone (Fin.succ_le_castSucc_iff.mpr hgt))) hm_mem.1.not_gt
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hzero i hi)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (v[i₀]) m).trans_eq (hv_norm i₀)
      · push Not at hex
        have h0 (i : Fin v.length) : (v[i.1]'(i.2) : C₀(ℕ, ℝ)) m = 0 := hex i
        simp [h0]
    have hlt : 1 < (C + 1)⁻¹ * (n' : ℝ) ^ (1 / p) := by
      rwa [lt_inv_mul_iff₀ (by positivity : 0 < C + 1), mul_one]
    linarith
  exact not_winningStrategyS_of_blocks b (p := p) (C := C + 1) hfail n' [] (by simp)
    (fun i ↦ Fin.elim0 i)
    ⟨fun _ ↦ 0, fun a b h ↦ absurd (Fin.eq_zero a ▸ Fin.eq_zero b ▸ h) (lt_irrefl _),
      fun i ↦ Fin.elim0 i⟩ (hstrat 1 zero_lt_one n')

/-- **Negative witness:** for `1 ≤ q < ∞`, `ℓ^q(ℕ, ℝ)` is not asymptotic `\ell_p` whenever
`q.toReal ≠ p`. -/
theorem lp.not_isAsymptoticLp_of_ne {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {p C : ℝ} (hne : q.toReal ≠ p) : ¬ IsAsymptoticLp (lp (fun _ : ℕ ↦ ℝ) q) p C := by
  rintro ⟨hp, hC, hstrat⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  let b := (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) hq).toSchauderBasis
  have hex_n : ∃ n : ℕ, 0 < n ∧
      (q.toReal < p → (C + 1) * (n : ℝ) ^ (1 / p) < (n : ℝ) ^ (1 / q.toReal)) ∧
      (p < q.toReal → (n : ℝ) ^ (1 / q.toReal) < (C + 1)⁻¹ * (n : ℝ) ^ (1 / p)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp : 0 < 1 / q.toReal - 1 / p := sub_pos.mpr ((one_div_lt_one_div hp0 hq0).mpr hlt)
      obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) ^ (1 / (1 / q.toReal - 1 / p)))
      refine ⟨max n 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun _ ↦ ?_,
        fun h2 ↦ absurd hlt h2.asymm⟩
      have hpow := Real.rpow_lt_rpow (by positivity)
        (hn.trans_le (Nat.cast_le.mpr (le_max_left n 1))) hexp
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one,
        Real.rpow_sub (by positivity : (0 : ℝ) < (max n 1 : ℕ))] at hpow
      exact (lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hpow
    · have hexp : 0 < 1 / p - 1 / q.toReal := sub_pos.mpr ((one_div_lt_one_div hq0 hp0).mpr hgt)
      obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) ^ (1 / (1 / p - 1 / q.toReal)))
      refine ⟨max n 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
        fun h1 ↦ absurd hgt h1.asymm, fun _ ↦ ?_⟩
      have hpow := Real.rpow_lt_rpow (by positivity)
        (hn.trans_le (Nat.cast_le.mpr (le_max_left n 1))) hexp
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one,
        Real.rpow_sub (by positivity : (0 : ℝ) < (max n 1 : ℕ))] at hpow
      exact (lt_inv_mul_iff₀ (by positivity : 0 < C + 1)).mpr
        ((lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hpow)
  obtain ⟨n, _, hn_lt, hn_gt⟩ := hex_n
  have hfail : ∀ v : List (lp (fun _ : ℕ ↦ ℝ) q), v.length = n →
      (∀ i : Fin v.length, ‖v[i]‖ = 1) →
      (∃ pIdx : Fin (v.length + 1) → ℕ, StrictMono pIdx ∧ ∀ i : Fin v.length,
        v[i] ∈ Submodule.span ℝ (b '' Set.Ico (pIdx i.castSucc) (pIdx i.succ))) →
      ¬ (∀ a : Fin v.length → ℝ, (C + 1)⁻¹ * lpFinNorm p a ≤ ‖∑ i : Fin v.length, a i • v[i]‖ ∧
        ‖∑ i : Fin v.length, a i • v[i]‖ ≤ (C + 1) * lpFinNorm p a) := by
    intro v hv_len hv_norm ⟨pIdx, hp_strict, hv_mem⟩ hbound
    have hdisj := lp_disjoint_of_span_Ico hq hp_strict hv_mem
    have hsum_norm : ‖∑ i : Fin v.length, (1 : ℝ) • v[i]‖ = (n : ℝ) ^ (1 / q.toReal) := by
      simp only [one_smul]; rw [lp_norm_sum_eq_lpFinNorm_of_disjoint hq hdisj]
      simp_rw [hv_norm]; rw [lpFinNorm_const_one hq0, hv_len]
    have hb := hbound (fun _ ↦ 1)
    rw [hsum_norm, lpFinNorm_const_one hp0, hv_len] at hb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hn_lt hlt]
    · linarith [hn_gt hgt]
  exact not_winningStrategyS_of_blocks b (p := p) (C := C + 1) hfail n [] (by simp)
    (fun i ↦ Fin.elim0 i)
    ⟨fun _ ↦ 0, fun a b h ↦ absurd (Fin.eq_zero a ▸ Fin.eq_zero b ▸ h) (lt_irrefl _),
      fun i ↦ Fin.elim0 i⟩ (hstrat 1 zero_lt_one n)

end Witnesses

end PaperLib
