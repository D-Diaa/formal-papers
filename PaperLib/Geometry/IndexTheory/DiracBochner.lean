/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.SelfDual
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.Riemannian.Schrodinger
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Chiral Dirac Principal Symbols, Harmonic Index Laws, and Bochner–Lichnerowicz Vanishing

This module formalizes the chiral Dirac symbol algebra, geometric harmonic Euler and middle-degree
signature index laws, and global Bochner–Lichnerowicz–Weitzenböck curvature vanishing theorems:

1. **Chiral Dirac principal symbols and Euclidean hypercube Clifford realization**:
   for a real inner product space `V` and modules `Spos`, `Sneg` over `𝕜` (`[RCLike 𝕜]`),
   `TauCeti.IsChiralDiracSymbolPair` encodes the quadratic Clifford–Laplace symbol identities
   `σAdj v ∘ σ v = ‖v‖² id` and `σ v ∘ σAdj v = ‖v‖² id`. Polarizing yields the symmetric Clifford
   anticommutation laws, and every nonzero covector `v ≠ 0` induces an explicit `𝕜`-linear
   isomorphism `TauCeti.IsChiralDiracSymbolPair.symbolEquiv` with inverse `‖v‖⁻² • σAdj v`. On
   `EuclideanSpace ℝ (Fin n)`, bit flips `TauCeti.flipBit` and Koszul prefix signs
   `TauCeti.koszulPrefixSign` on the even/odd Hamming parity hypercubes
   `TauCeti.HypercubeParityPos n` and `TauCeti.HypercubeParityNeg n` construct a canonical chiral
   Dirac symbol pair (`TauCeti.isChiralDiracSymbolPair_euclideanCliffordSymbol`).
2. **Harmonic Euler characteristic and middle-degree signature index laws**:
   on an oriented smooth Riemannian manifold `(M, g, o)` of dimension `m`, `TauCeti.harmonicBetti`
   and `TauCeti.harmonicEulerChar` define the harmonic Betti numbers and parity-split harmonic
   Euler characteristic, which equals the alternating sum `∑_{k=0}^m (-1)^k b_k`, is invariant
   under orientation reversal, and vanishes in odd dimension `m` (witnessed on `Circle` by
   `TauCeti.harmonicEulerChar_circle_eq_zero`). In middle dimension `m = k + k` (`k` even),
   `TauCeti.harmonicSignatureIndex` negates under orientation reversal and is congruent modulo `2`
   to `dim_ℝ ℋ^k(M)`.
3. **Bochner–Lichnerowicz–Weitzenböck curvature and Schrödinger vanishing**:
   on a compact smooth Riemannian manifold, integrating a nonnegative continuous Weitzenböck
   density `e(x) + κ(x) u(x)²` with nonpositive integral forces `e = 0` and `κ u² = 0` everywhere
   (and `u = 0` when `κ > 0`), yielding Lichnerowicz vanishing under
   `Bundle.ContMDiffRiemannianMetric.HasPositiveScalarCurvature` and scalar
   Schrödinger–Weitzenböck vanishing for `C^2` solutions of `-Δ_g f + V f = 0`, contrasted with
   nonzero constant harmonic modes on `Circle` when `V = 0`.

## Main declarations

- `TauCeti.IsChiralDiracSymbolPair`, `TauCeti.IsChiralDiracSymbolPair.comp_add_comp_left`,
  `TauCeti.IsChiralDiracSymbolPair.comp_add_comp_right`,
  `TauCeti.IsChiralDiracSymbolPair.symbolEquiv`,
  `TauCeti.IsChiralDiracSymbolPair.bijective_iff_ne_zero`,
  `TauCeti.IsChiralDiracSymbolPair.finrank_eq`:
  chiral Dirac principal symbol predicate, polarized Clifford anticommutation laws, elliptic
  invertibility for `v ≠ 0`, and chiral dimension equality.
- `TauCeti.HypercubeParityPos`, `TauCeti.HypercubeParityNeg`, `TauCeti.flipBit`,
  `TauCeti.koszulPrefixSign`, `TauCeti.euclideanCliffordSymbolPos`,
  `TauCeti.euclideanCliffordSymbolNeg`, `TauCeti.isChiralDiracSymbolPair_euclideanCliffordSymbol`,
  `TauCeti.not_isChiralDiracSymbolPair_zero`:
  Euclidean hypercube Clifford symbol realization and nontrivial positive/negative witnesses.
- `TauCeti.harmonicBetti`, `TauCeti.harmonicEulerChar`,
  `TauCeti.harmonicEulerChar_eq_alternating_sum`, `TauCeti.harmonicEulerChar_neg_orientation`,
  `TauCeti.harmonicEulerChar_eq_zero_of_odd`, `TauCeti.harmonicEulerChar_circle_eq_zero`,
  `TauCeti.harmonicSignatureIndex`, `TauCeti.harmonicSignatureIndex_neg_orientation`,
  `TauCeti.two_dvd_finrank_harmonicForms_sub_harmonicSignatureIndex`:
  harmonic Euler characteristic and middle-degree harmonic signature index laws.
- `TauCeti.weitzenbock_eq_zero_of_integral_nonpos`,
  `TauCeti.weitzenbock_eq_zero_of_integral_nonpos_of_pos`,
  `TauCeti.lichnerowicz_eq_zero_of_hasPositiveScalarCurvature_withMetric`,
  `TauCeti.lichnerowicz_eq_zero_of_hasPositiveScalarCurvature`,
  `TauCeti.integral_norm_sq_mgradient_add_mul_sq_eq_zero`,
  `TauCeti.mgradient_and_mul_sq_eq_zero_of_schrodinger`,
  `TauCeti.eq_zero_of_schrodinger_of_pos`,
  `TauCeti.eq_zero_of_schrodinger_of_exists_pos`,
  `TauCeti.circle_const_one_schrodinger_zero`:
  Bochner–Lichnerowicz–Weitzenböck and scalar Schrödinger vanishing theorems, plus the flat
  `Circle` constant zero-mode witness when `V = 0`.
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

/-! ### 1. Chiral Dirac principal symbols and polarized Clifford laws -/

section DiracSymbol

variable {𝕜 V Spos Sneg : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup Spos] [Module 𝕜 Spos] [Module ℝ Spos] [IsScalarTower ℝ 𝕜 Spos]
  [AddCommGroup Sneg] [Module 𝕜 Sneg] [Module ℝ Sneg] [IsScalarTower ℝ 𝕜 Sneg]

/-- A pair of `ℝ`-linear maps `σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)` and
`σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)` is a **chiral Dirac symbol pair** if both compositions satisfy
the quadratic Clifford–Laplace symbol relation `σAdj(v) ∘ σ(v) = ‖v‖² id` and
`σ(v) ∘ σAdj(v) = ‖v‖² id` for every `v ∈ V`. -/
def IsChiralDiracSymbolPair (σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg))
    (σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)) : Prop :=
  (∀ v : V, (σAdj v).comp (σ v) = (‖v‖ ^ 2 : ℝ) • LinearMap.id) ∧
    (∀ v : V, (σ v).comp (σAdj v) = (‖v‖ ^ 2 : ℝ) • LinearMap.id)

/-- Unfolding characterization of a chiral Dirac symbol pair. -/
@[grind =]
theorem isChiralDiracSymbolPair_iff (σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg))
    (σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)) :
    IsChiralDiracSymbolPair σ σAdj ↔
      (∀ v : V, (σAdj v).comp (σ v) = (‖v‖ ^ 2 : ℝ) • LinearMap.id) ∧
        (∀ v : V, (σ v).comp (σAdj v) = (‖v‖ ^ 2 : ℝ) • LinearMap.id) := by
  rfl

/-- Swapping the positive and negative chirality modules preserves `IsChiralDiracSymbolPair`. -/
theorem IsChiralDiracSymbolPair.symm {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj) :
    IsChiralDiracSymbolPair σAdj σ :=
  ⟨h.2, h.1⟩

/-- Left quadratic Clifford–Laplace symbol identity `(σAdj v) ∘ (σ v) = ‖v‖² • id`. -/
theorem IsChiralDiracSymbolPair.comp_self_left {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj) (v : V) :
    (σAdj v).comp (σ v) = (‖v‖ ^ 2 : ℝ) • LinearMap.id :=
  h.1 v

/-- Right quadratic Clifford–Laplace symbol identity `(σ v) ∘ (σAdj v) = ‖v‖² • id`. -/
theorem IsChiralDiracSymbolPair.comp_self_right {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj) (v : V) :
    (σ v).comp (σAdj v) = (‖v‖ ^ 2 : ℝ) • LinearMap.id :=
  h.2 v

/-- Polarizing `(σAdj (u + v)) ∘ (σ (u + v)) = ‖u + v‖² • id` yields the symmetric Clifford
anticommutation law on `Spos`:
`(σAdj u) ∘ (σ v) + (σAdj v) ∘ (σ u) = (2 * ⟪u, v⟫_ℝ) • id`. -/
theorem IsChiralDiracSymbolPair.comp_add_comp_left {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj) (u v : V) :
    (σAdj u).comp (σ v) + (σAdj v).comp (σ u) = (2 * ⟪u, v⟫_ℝ) • LinearMap.id := by
  have hsum := h.1 (u + v)
  rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    h.1 u, h.1 v, norm_add_sq_real] at hsum
  ext ψ
  have hψ := LinearMap.congr_fun hsum ψ
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_smul] at hψ ⊢
  calc
    ((σAdj u).comp (σ v)) ψ + ((σAdj v).comp (σ u)) ψ =
        (‖u‖ ^ 2 • ψ + ((σAdj u).comp (σ v)) ψ +
          (((σAdj v).comp (σ u)) ψ + ‖v‖ ^ 2 • ψ)) -
          (‖u‖ ^ 2 • ψ + ‖v‖ ^ 2 • ψ) := by abel
    _ = (‖u‖ ^ 2 • ψ + (2 * ⟪u, v⟫_ℝ) • ψ + ‖v‖ ^ 2 • ψ) -
          (‖u‖ ^ 2 • ψ + ‖v‖ ^ 2 • ψ) := by rw [hψ]
    _ = (2 * ⟪u, v⟫_ℝ) • ψ := by abel

/-- Polarizing `(σ (u + v)) ∘ (σAdj (u + v)) = ‖u + v‖² • id` yields the symmetric Clifford
anticommutation law on `Sneg`:
`(σ u) ∘ (σAdj v) + (σ v) ∘ (σAdj u) = (2 * ⟪u, v⟫_ℝ) • id`. -/
theorem IsChiralDiracSymbolPair.comp_add_comp_right {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj) (u v : V) :
    (σ u).comp (σAdj v) + (σ v).comp (σAdj u) = (2 * ⟪u, v⟫_ℝ) • LinearMap.id :=
  h.symm.comp_add_comp_left u v

end DiracSymbol

section DiracSymbolNormed

variable {𝕜 V Spos Sneg : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup Spos] [Module 𝕜 Spos] [Module ℝ Spos] [IsScalarTower ℝ 𝕜 Spos]
  [AddCommGroup Sneg] [Module 𝕜 Sneg] [Module ℝ Sneg] [IsScalarTower ℝ 𝕜 Sneg]

/-- On a normed real inner product space `V`, every nonzero covector `v ≠ 0` upgrades the principal
symbol `σ v` of a chiral Dirac symbol pair to a `𝕜`-linear isomorphism `Spos ≃ₗ[𝕜] Sneg` with
explicit inverse `(‖v‖ ^ 2)⁻¹ • σAdj v`. -/
def IsChiralDiracSymbolPair.symbolEquiv {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj)
    {v : V} (hv : v ≠ 0) : Spos ≃ₗ[𝕜] Sneg :=
  have hnorm : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  LinearEquiv.ofLinearMap (σ v) ((‖v‖ ^ 2 : ℝ)⁻¹ • σAdj v)
    (by
      ext φ
      have hcomp := LinearMap.congr_fun (h.2 v) φ
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.map_smul_of_tower] at hcomp ⊢
      rw [hcomp, smul_smul, inv_mul_cancel₀ hnorm, one_smul])
    (by
      ext ψ
      have hcomp := LinearMap.congr_fun (h.1 v) ψ
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp ⊢
      rw [hcomp, smul_smul, inv_mul_cancel₀ hnorm, one_smul])

theorem IsChiralDiracSymbolPair.symbolEquiv_def {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj)
    {v : V} (hv : v ≠ 0) :
    (h.symbolEquiv hv : Spos →ₗ[𝕜] Sneg) = σ v := by
  rfl

@[simp, grind =]
theorem IsChiralDiracSymbolPair.symbolEquiv_apply {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj)
    {v : V} (hv : v ≠ 0) (ψ : Spos) :
    h.symbolEquiv hv ψ = σ v ψ := by
  rfl

@[simp, grind =]
theorem IsChiralDiracSymbolPair.symbolEquiv_symm_apply {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj)
    {v : V} (hv : v ≠ 0) (φ : Sneg) :
    (h.symbolEquiv hv).symm φ = (‖v‖ ^ 2 : ℝ)⁻¹ • σAdj v φ := by
  rfl

/-- **Elliptic symbol invertibility**: when `Spos` or `Sneg` is nontrivial, the principal symbol
`σ v : Spos →ₗ[𝕜] Sneg` of a chiral Dirac symbol pair is bijective if and only if `v ≠ 0`. -/
theorem IsChiralDiracSymbolPair.bijective_iff_ne_zero {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj)
    (hnt : Nontrivial Spos ∨ Nontrivial Sneg) (v : V) :
    Function.Bijective (σ v) ↔ v ≠ 0 := by
  refine ⟨fun hbij hv ↦ ?_, fun hv ↦ (h.symbolEquiv hv).bijective⟩
  subst hv
  rw [map_zero] at hbij
  rcases hnt with ⟨⟨x, y, hxy⟩⟩ | ⟨⟨x, y, hxy⟩⟩
  · exact hxy (hbij.1 (by simp))
  · obtain ⟨ψ, hψ⟩ := hbij.2 x
    obtain ⟨ψ', hψ'⟩ := hbij.2 y
    simp only [LinearMap.zero_apply] at hψ hψ'
    exact hxy (hψ.symm.trans hψ')

/-- Over any nontrivial normed real inner product space `V`, a chiral Dirac symbol pair identifies
the `𝕜`-finranks of `Spos` and `Sneg`. -/
theorem IsChiralDiracSymbolPair.finrank_eq {σ : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg)}
    {σAdj : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)} (h : IsChiralDiracSymbolPair σ σAdj)
    [Nontrivial V] :
    Module.finrank 𝕜 Spos = Module.finrank 𝕜 Sneg := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact (h.symbolEquiv hv).finrank_eq

/-- Negative non-tautology witness: on nontrivial `V` and nontrivial `Spos`, the zero symbol pair
`(0, 0)` is not a chiral Dirac symbol pair. -/
theorem not_isChiralDiracSymbolPair_zero [Nontrivial V] [Nontrivial Spos] :
    ¬ IsChiralDiracSymbolPair (0 : V →ₗ[ℝ] (Spos →ₗ[𝕜] Sneg))
      (0 : V →ₗ[ℝ] (Sneg →ₗ[𝕜] Spos)) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : Spos)
  have hcomp := LinearMap.congr_fun (h.1 v) ψ
  simp only [LinearMap.zero_apply, LinearMap.zero_comp, LinearMap.smul_apply,
    LinearMap.id_apply] at hcomp
  have hnorm : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hψ0 : ψ = 0 := by
    calc
      ψ = (1 : ℝ) • ψ := (one_smul ℝ ψ).symm
      _ = ((‖v‖ ^ 2 : ℝ)⁻¹ * (‖v‖ ^ 2 : ℝ)) • ψ := by rw [inv_mul_cancel₀ hnorm]
      _ = (‖v‖ ^ 2 : ℝ)⁻¹ • (‖v‖ ^ 2 : ℝ) • ψ := mul_smul _ _ _
      _ = 0 := by rw [← hcomp, smul_zero]
  exact hψ hψ0

end DiracSymbolNormed

/-! ### 2. Euclidean hypercube Clifford symbol realization -/

/-- Even-Hamming-weight vertices `ℬ_n^+` of the discrete hypercube `{0, 1}^n`. -/
abbrev HypercubeParityPos (n : ℕ) : Type :=
  {ε : Fin n → Bool // Even (Finset.univ.filter (fun i ↦ ε i = true)).card}

/-- Odd-Hamming-weight vertices `ℬ_n^-` of the discrete hypercube `{0, 1}^n`. -/
abbrev HypercubeParityNeg (n : ℕ) : Type :=
  {ε : Fin n → Bool // ¬ Even (Finset.univ.filter (fun i ↦ ε i = true)).card}

/-- Flipping coordinate `j` of a Boolean hypercube vertex `ε : Fin n → Bool`. -/
def flipBit {n : ℕ} (j : Fin n) (ε : Fin n → Bool) : Fin n → Bool :=
  Function.update ε j (!ε j)

theorem flipBit_def {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    flipBit j ε = Function.update ε j (!ε j) := by
  rfl

@[simp, grind =]
theorem flipBit_same {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    flipBit j ε j = !ε j := by
  rw [flipBit_def, Function.update_self]

@[simp, grind =]
theorem flipBit_of_ne {n : ℕ} {i j : Fin n} (ε : Fin n → Bool) (hij : i ≠ j) :
    flipBit j ε i = ε i := by
  rw [flipBit_def, Function.update_of_ne hij]

@[simp, grind =]
theorem flipBit_flipBit {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    flipBit j (flipBit j ε) = ε := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Flipping distinct coordinates `i ≠ j` commutes on `{0, 1}^n`. -/
theorem flipBit_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ε : Fin n → Bool) :
    flipBit i (flipBit j ε) = flipBit j (flipBit i ε) := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · simp [hki, hkj]

private theorem card_filter_flipBit {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
    (ε : Fin n → Bool) :
    (s.filter (fun r ↦ flipBit i ε r = true)).card + 1 =
        (s.filter (fun r ↦ ε r = true)).card ∨
      (s.filter (fun r ↦ flipBit i ε r = true)).card =
        (s.filter (fun r ↦ ε r = true)).card + 1 := by
  let S := s.filter (fun r ↦ ε r = true)
  let T := s.filter (fun r ↦ flipBit i ε r = true)
  change T.card + 1 = S.card ∨ T.card = S.card + 1
  by_cases hε : ε i = true
  · left
    have hT : T = S.erase i := by
      ext r
      simp only [T, S, Finset.mem_filter, Finset.mem_erase]
      by_cases hri : r = i
      · subst hri; simp [hε]
      · simp [hri]
    rw [hT, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hi, hε⟩)]
  · right
    have hT : T = insert i S := by
      ext r
      simp only [T, S, Finset.mem_filter, Finset.mem_insert]
      by_cases hri : r = i
      · subst hri; simp [hi, Bool.eq_false_iff.2 hε]
      · simp [hri]
    rw [hT, Finset.card_insert_of_notMem (by simp [S, hε])]

/-- Flipping any single bit `j` reverses the Hamming-weight parity of `ε : Fin n → Bool`. -/
theorem even_card_filter_flipBit_iff {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    Even (Finset.univ.filter (fun i ↦ flipBit j ε i = true)).card ↔
      ¬ Even (Finset.univ.filter (fun i ↦ ε i = true)).card := by
  rcases card_filter_flipBit Finset.univ j (Finset.mem_univ j) ε with h | h
  · rw [← h, Nat.even_add_one, not_not]
  · rw [h, Nat.even_add_one]

/-- Bit flip `j` mapping an even-parity vertex in `HypercubeParityPos n` to
`HypercubeParityNeg n`. -/
def flipBitPosToNeg {n : ℕ} (j : Fin n) (ε : HypercubeParityPos n) : HypercubeParityNeg n :=
  ⟨flipBit j ε.1, (even_card_filter_flipBit_iff j ε.1).1.mt (not_not.2 ε.2)⟩

/-- Bit flip `j` mapping an odd-parity vertex in `HypercubeParityNeg n` to
`HypercubeParityPos n`. -/
def flipBitNegToPos {n : ℕ} (j : Fin n) (δ : HypercubeParityNeg n) : HypercubeParityPos n :=
  ⟨flipBit j δ.1, (even_card_filter_flipBit_iff j δ.1).2 δ.2⟩

theorem flipBitPosToNeg_def {n : ℕ} (j : Fin n) (ε : HypercubeParityPos n) :
    flipBitPosToNeg j ε =
      ⟨flipBit j ε.1, (even_card_filter_flipBit_iff j ε.1).1.mt (not_not.2 ε.2)⟩ := by
  rfl

theorem flipBitNegToPos_def {n : ℕ} (j : Fin n) (δ : HypercubeParityNeg n) :
    flipBitNegToPos j δ =
      ⟨flipBit j δ.1, (even_card_filter_flipBit_iff j δ.1).2 δ.2⟩ := by
  rfl

@[simp, grind =]
theorem coe_flipBitPosToNeg {n : ℕ} (j : Fin n) (ε : HypercubeParityPos n) :
    (flipBitPosToNeg j ε : Fin n → Bool) = flipBit j ε.1 := by
  rfl

@[simp, grind =]
theorem coe_flipBitNegToPos {n : ℕ} (j : Fin n) (δ : HypercubeParityNeg n) :
    (flipBitNegToPos j δ : Fin n → Bool) = flipBit j δ.1 := by
  rfl

/-- The Koszul prefix sign `η_j(ε) = (-1)^{|{i < j : ε_i = true}|} ∈ {±1}` on `{0, 1}^n`. -/
def koszulPrefixSign {n : ℕ} (j : Fin n) (ε : Fin n → Bool) : ℤ :=
  (-1) ^ (Finset.univ.filter (fun i : Fin n ↦ i < j ∧ ε i = true)).card

theorem koszulPrefixSign_def {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    koszulPrefixSign j ε =
      (-1) ^ (Finset.univ.filter (fun i : Fin n ↦ i < j ∧ ε i = true)).card := by
  rfl

@[simp, grind =]
theorem koszulPrefixSign_flipBit_of_le {n : ℕ} {j k : Fin n} (hjk : j ≤ k)
    (ε : Fin n → Bool) :
    koszulPrefixSign j (flipBit k ε) = koszulPrefixSign j ε := by
  rw [koszulPrefixSign_def, koszulPrefixSign_def]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hij ↦ ?_
  rw [flipBit_of_ne ε (ne_of_lt (lt_of_lt_of_le hij hjk))]

/-- Flipping coordinate `i < j` negates the `j`-th Koszul prefix sign. -/
theorem koszulPrefixSign_flipBit_of_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    (ε : Fin n → Bool) :
    koszulPrefixSign j (flipBit i ε) = -koszulPrefixSign j ε := by
  rw [koszulPrefixSign_def, koszulPrefixSign_def, ← Finset.filter_filter, ← Finset.filter_filter]
  rcases card_filter_flipBit (Finset.univ.filter (· < j)) i (by simp [hij]) ε with h | h
  · rw [← h, pow_succ]; ring
  · rw [h, pow_succ]; ring

@[simp, grind =]
theorem koszulPrefixSign_mul_self {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    koszulPrefixSign j ε * koszulPrefixSign j ε = 1 := by
  rw [koszulPrefixSign_def, ← mul_pow]
  norm_num

/-- Off-diagonal Koszul anticommutation `η_i(ε) η_j(ε^{⊕ i}) + η_j(ε) η_i(ε^{⊕ j}) = 0` for
`i ≠ j`. -/
theorem koszulPrefixSign_anticomm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ε : Fin n → Bool) :
    koszulPrefixSign i ε * koszulPrefixSign j (flipBit i ε) +
      koszulPrefixSign j ε * koszulPrefixSign i (flipBit j ε) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [koszulPrefixSign_flipBit_of_lt hlt, koszulPrefixSign_flipBit_of_le (le_of_lt hlt)]
    ring
  · rw [koszulPrefixSign_flipBit_of_le (le_of_lt hgt), koszulPrefixSign_flipBit_of_lt hgt]
    ring

private def euclideanCliffordSymbolAux {n : ℕ} (𝕜 : Type*) [RCLike 𝕜]
    {P Q : (Fin n → Bool) → Prop} (step : Fin n → Subtype Q → Subtype P) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ((Subtype P → 𝕜) →ₗ[𝕜] (Subtype Q → 𝕜)) where
  toFun v :=
    { toFun := fun ψ δ ↦
        ∑ j : Fin n, v j • ((koszulPrefixSign j δ.1 : 𝕜) * ψ (step j δ))
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext δ
        simp [mul_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by
        ext δ
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }
  map_add' u v := by
    ext ψ δ
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    ext ψ δ
    simp [mul_smul, Finset.smul_sum]

/-- Positive-to-negative chiral Euclidean hypercube Clifford symbol
`σ_n : ℝ^n →ₗ[ℝ] ((ℬ_n^+ → 𝕜) →ₗ[𝕜] (ℬ_n^- → 𝕜))`. -/
def euclideanCliffordSymbolPos (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      ((HypercubeParityPos n → 𝕜) →ₗ[𝕜] (HypercubeParityNeg n → 𝕜)) :=
  euclideanCliffordSymbolAux 𝕜 flipBitNegToPos

/-- Negative-to-positive chiral Euclidean hypercube Clifford symbol
`σ_n^† : ℝ^n →ₗ[ℝ] ((ℬ_n^- → 𝕜) →ₗ[𝕜] (ℬ_n^+ → 𝕜))`. -/
def euclideanCliffordSymbolNeg (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      ((HypercubeParityNeg n → 𝕜) →ₗ[𝕜] (HypercubeParityPos n → 𝕜)) :=
  euclideanCliffordSymbolAux 𝕜 flipBitPosToNeg

@[simp, grind =]
theorem euclideanCliffordSymbolPos_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (v : EuclideanSpace ℝ (Fin n)) (ψ : HypercubeParityPos n → 𝕜) (δ : HypercubeParityNeg n) :
    euclideanCliffordSymbolPos n 𝕜 v ψ δ =
      ∑ j : Fin n, v j • ((koszulPrefixSign j δ.1 : 𝕜) * ψ (flipBitNegToPos j δ)) := by
  rfl

@[simp, grind =]
theorem euclideanCliffordSymbolNeg_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (v : EuclideanSpace ℝ (Fin n)) (φ : HypercubeParityNeg n → 𝕜) (ε : HypercubeParityPos n) :
    euclideanCliffordSymbolNeg n 𝕜 v φ ε =
      ∑ j : Fin n, v j • ((koszulPrefixSign j ε.1 : 𝕜) * φ (flipBitPosToNeg j ε)) := by
  rfl

private theorem sum_clifford_double {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace ℝ (Fin n)) (ε : Fin n → Bool) (f : (Fin n → Bool) → 𝕜) :
    (∑ i : Fin n, v i • ((koszulPrefixSign i ε : 𝕜) *
        ∑ j : Fin n, v j • ((koszulPrefixSign j (flipBit i ε) : 𝕜) *
          f (flipBit j (flipBit i ε))))) =
      (‖v‖ ^ 2 : ℝ) • f ε := by
  have hexpand :
      (∑ i : Fin n, v i • ((koszulPrefixSign i ε : 𝕜) *
          ∑ j : Fin n, v j • ((koszulPrefixSign j (flipBit i ε) : 𝕜) *
            f (flipBit j (flipBit i ε))))) =
        ∑ i : Fin n, ∑ j : Fin n,
          (v i * v j) •
            (((koszulPrefixSign i ε * koszulPrefixSign j (flipBit i ε) : ℤ) : 𝕜) *
              f (flipBit j (flipBit i ε))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, smul_smul, Int.cast_mul, mul_assoc]
  rw [hexpand, ← Finset.sum_product', Finset.univ_product_univ]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 = p.2)]
  have hoff :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 = p.2),
        (v p.1 * v p.2) •
          (((koszulPrefixSign p.1 ε * koszulPrefixSign p.2 (flipBit p.1 ε) : ℤ) : 𝕜) *
            f (flipBit p.2 (flipBit p.1 ε))) = 0 := by
    refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun p hp _ ↦ fun hswap ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ Prod.swap_swap p)
    · have hij : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (v p.2) (v p.1), flipBit_comm hij.symm ε, ← smul_add, ← add_mul,
        ← Int.cast_add, koszulPrefixSign_anticomm hij ε, Int.cast_zero, zero_mul, smul_zero]
    · exact (Finset.mem_filter.1 hp).2 (congrArg Prod.fst hswap).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm (Finset.mem_filter.1 hp).2⟩
  rw [hoff, add_zero]
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
        (v p.1 * v p.2) •
          (((koszulPrefixSign p.1 ε * koszulPrefixSign p.2 (flipBit p.1 ε) : ℤ) : 𝕜) *
            f (flipBit p.2 (flipBit p.1 ε))) =
      ∑ i : Fin n, (v i ^ 2) • f ε := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h ((Finset.mem_filter.1 hp₁).2.symm.trans
        (h.trans (Finset.mem_filter.1 hp₂).2)))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp ↦ ?_)
    have hp_eq : p.1 = p.2 := (Finset.mem_filter.1 hp).2
    rcases p with ⟨i, j⟩
    dsimp only at hp_eq ⊢
    subst hp_eq
    rw [koszulPrefixSign_flipBit_of_le (le_refl i), koszulPrefixSign_mul_self, Int.cast_one,
      one_mul, flipBit_flipBit, sq]
  rw [hdiag, ← Finset.sum_smul, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private theorem comp_euclideanCliffordSymbolAux {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Q : (Fin n → Bool) → Prop}
    (step₁ : Fin n → Subtype Q → Subtype P) (step₂ : Fin n → Subtype P → Subtype Q)
    (h₁ : ∀ j δ, (step₁ j δ).1 = flipBit j δ.1)
    (h₂ : ∀ j ε, (step₂ j ε).1 = flipBit j ε.1)
    (v : EuclideanSpace ℝ (Fin n)) :
    (euclideanCliffordSymbolAux 𝕜 step₂ v).comp (euclideanCliffordSymbolAux 𝕜 step₁ v) =
      (‖v‖ ^ 2 : ℝ) • LinearMap.id := by
  classical
  refine LinearMap.ext fun ψ ↦ funext fun ε ↦ ?_
  let f : (Fin n → Bool) → 𝕜 := fun τ ↦ if hτ : P τ then ψ ⟨τ, hτ⟩ else 0
  have hf : ∀ τ : Subtype P, f τ.1 = ψ τ := fun τ ↦ dite_eq_left_of_eq_true (eq_true τ.2)
  simp only [LinearMap.comp_apply, euclideanCliffordSymbolAux, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, ← hf, h₁, h₂]
  exact sum_clifford_double v ε.1 f

/-- **Euclidean hypercube Clifford realization**: for every dimension `n : ℕ` and scalar field `𝕜`
(`[RCLike 𝕜]`), `(euclideanCliffordSymbolPos n 𝕜, euclideanCliffordSymbolNeg n 𝕜)` is a chiral
Dirac symbol pair on `EuclideanSpace ℝ (Fin n)`. -/
theorem isChiralDiracSymbolPair_euclideanCliffordSymbol (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    IsChiralDiracSymbolPair (euclideanCliffordSymbolPos n 𝕜)
      (euclideanCliffordSymbolNeg n 𝕜) :=
  ⟨comp_euclideanCliffordSymbolAux flipBitNegToPos flipBitPosToNeg
      coe_flipBitNegToPos coe_flipBitPosToNeg,
   comp_euclideanCliffordSymbolAux flipBitPosToNeg flipBitNegToPos
      coe_flipBitPosToNeg coe_flipBitNegToPos⟩

/-! ### 3. Harmonic Euler characteristic and middle-degree harmonic signature index -/

section HarmonicEulerSignature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- The `k`-th **harmonic Betti number** `dim_ℝ ℋ^k(M)` of an oriented smooth Riemannian manifold
`(M, g, o)` of dimension `m`, extended by `0` for degrees `k > m`. -/
def harmonicBetti (o : Manifold.Orientation I M (Fin m)) (k : ℕ) : ℕ :=
  if hk : k ≤ m then Module.finrank ℝ (harmonicForms o (Nat.add_sub_cancel' hk)) else 0

theorem harmonicBetti_def (o : Manifold.Orientation I M (Fin m)) (k : ℕ) :
    harmonicBetti o k =
      if hk : k ≤ m then Module.finrank ℝ (harmonicForms o (Nat.add_sub_cancel' hk)) else 0 := by
  rfl

@[simp, grind =]
theorem harmonicBetti_of_le (o : Manifold.Orientation I M (Fin m)) {k : ℕ} (hk : k ≤ m) :
    harmonicBetti o k = Module.finrank ℝ (harmonicForms o (Nat.add_sub_cancel' hk)) :=
  dite_eq_left_of_eq_true (eq_true hk)

/-- Whenever `k + l = m`, `harmonicBetti o k` agrees with
`Module.finrank ℝ (harmonicForms o hkl)`. -/
theorem harmonicBetti_of_add_eq (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicBetti o k = Module.finrank ℝ (harmonicForms o hkl) := by
  have hk : k ≤ m := by omega
  rw [harmonicBetti_of_le o hk]
  have hl : m - k = l := by omega
  subst hl
  rfl

@[simp, grind =]
theorem harmonicBetti_of_gt (o : Manifold.Orientation I M (Fin m)) {k : ℕ} (hk : m < k) :
    harmonicBetti o k = 0 :=
  dite_eq_right_of_eq_false (eq_false (Nat.not_le_of_gt hk))

@[simp, grind =]
theorem harmonicBetti_neg_orientation (o : Manifold.Orientation I M (Fin m)) (k : ℕ) :
    harmonicBetti (-o) k = harmonicBetti o k := by
  by_cases hk : k ≤ m
  · rw [harmonicBetti_of_le (-o) hk, harmonicBetti_of_le o hk, harmonicForms_neg_orientation]
  · rw [harmonicBetti_of_gt (-o) (Nat.lt_of_not_ge hk),
      harmonicBetti_of_gt o (Nat.lt_of_not_ge hk)]

/-- The **harmonic Euler characteristic** `χ_ℋ(M)` of an oriented smooth Riemannian manifold of
dimension `m`, defined by splitting degrees `0 ≤ k ≤ m` into even and odd parity. -/
def harmonicEulerChar (o : Manifold.Orientation I M (Fin m)) : ℤ :=
  (∑ k ∈ (Finset.range (m + 1)).filter Even, (harmonicBetti o k : ℤ)) -
    (∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ Even k), (harmonicBetti o k : ℤ))

theorem harmonicEulerChar_def (o : Manifold.Orientation I M (Fin m)) :
    harmonicEulerChar o =
      (∑ k ∈ (Finset.range (m + 1)).filter Even, (harmonicBetti o k : ℤ)) -
        (∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ Even k), (harmonicBetti o k : ℤ)) := by
  rfl

/-- The parity-split harmonic Euler characteristic equals the alternating sum
`∑_{k=0}^m (-1)^k (dim_ℝ ℋ^k(M) : ℤ)`. -/
theorem harmonicEulerChar_eq_alternating_sum (o : Manifold.Orientation I M (Fin m)) :
    harmonicEulerChar o =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (harmonicBetti o k : ℤ) := by
  rw [harmonicEulerChar_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Even]
  have heven :
      ∑ k ∈ (Finset.range (m + 1)).filter Even, (-1 : ℤ) ^ k * (harmonicBetti o k : ℤ) =
        ∑ k ∈ (Finset.range (m + 1)).filter Even, (harmonicBetti o k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Even.neg_one_pow (Finset.mem_filter.1 hk).2, one_mul]
  have hodd :
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ Even k),
          (-1 : ℤ) ^ k * (harmonicBetti o k : ℤ) =
        -∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ Even k), (harmonicBetti o k : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Odd.neg_one_pow (Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hk).2), neg_one_mul]
  rw [heven, hodd, sub_eq_add_neg]

/-- Reversing the manifold orientation leaves `harmonicEulerChar` unchanged. -/
@[simp, grind =]
theorem harmonicEulerChar_neg_orientation (o : Manifold.Orientation I M (Fin m)) :
    harmonicEulerChar (-o) = harmonicEulerChar o := by
  simp [harmonicEulerChar_def]

/-- **Odd-dimensional harmonic Euler characteristic vanishing**: on an odd-dimensional oriented
smooth Riemannian manifold, Hodge star duality `ℋ^k(M) ≃ₗ[ℝ] ℋ^{m - k}(M)` pairs opposite parities
and forces `harmonicEulerChar o = 0`. -/
theorem harmonicEulerChar_eq_zero_of_odd (o : Manifold.Orientation I M (Fin m)) (hm : Odd m) :
    harmonicEulerChar o = 0 := by
  have hbetti_dual : ∀ k ≤ m, harmonicBetti o (m - k) = harmonicBetti o k := by
    intro k hk
    have h1 : k + (m - k) = m := Nat.add_sub_cancel' hk
    have h2 : (m - k) + k = m := Nat.sub_add_cancel hk
    rw [harmonicBetti_of_add_eq o h2, harmonicBetti_of_add_eq o h1]
    exact harmonicForms.finrank_eq_of_add_eq o h2 h1
  have hneg : harmonicEulerChar o = -harmonicEulerChar o := by
    rw [harmonicEulerChar_eq_alternating_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ m - k)
      (fun k hk ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := Finset.mem_range.1 hk₁
        have h2 := Finset.mem_range.1 hk₂
        omega)
      (fun k hk ↦ ⟨m - k, Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega),
        by have := Finset.mem_range.1 hk; omega⟩)
      (fun k hk ↦ ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [hbetti_dual k hkm]
    by_cases hev : Even k
    · have hodd_sub : Odd (m - k) := by
        obtain ⟨a, ha⟩ := hm
        obtain ⟨b, hb⟩ := hev
        exact ⟨a - b, by omega⟩
      rw [Even.neg_one_pow hev, Odd.neg_one_pow hodd_sub]
      ring
    · have hkodd : Odd k := Nat.not_even_iff_odd.1 hev
      have hev_sub : Even (m - k) := by
        obtain ⟨a, ha⟩ := hm
        obtain ⟨b, hb⟩ := hkodd
        exact ⟨a - b, by omega⟩
      rw [Odd.neg_one_pow hkodd, Even.neg_one_pow hev_sub]
      ring
  omega

/-- The middle-degree **harmonic signature index**
`sign_ℋ(M, o) = dim_ℝ ℋ^k_+(M, o) - dim_ℝ ℋ^k_-(M, o) ∈ ℤ` on an oriented smooth Riemannian
manifold of dimension `m` with `hkk : k + k = m`. -/
def harmonicSignatureIndex (o : Manifold.Orientation I M (Fin m)) (hkk : k + k = m) : ℤ :=
  (Module.finrank ℝ (harmonicSelfDualForms (o.reindex (finCongr hkk.symm))) : ℤ) -
    (Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr hkk.symm))) : ℤ)

theorem harmonicSignatureIndex_def (o : Manifold.Orientation I M (Fin m)) (hkk : k + k = m) :
    harmonicSignatureIndex o hkk =
      (Module.finrank ℝ (harmonicSelfDualForms (o.reindex (finCongr hkk.symm))) : ℤ) -
        (Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr hkk.symm))) : ℤ) := by
  rfl

@[simp, grind =]
theorem harmonicSignatureIndex_rfl (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicSignatureIndex o rfl =
      (Module.finrank ℝ (harmonicSelfDualForms o) : ℤ) -
        (Module.finrank ℝ (harmonicAntiSelfDualForms o) : ℤ) := by
  have ho : o.reindex (finCongr rfl) = o := by
    ext x
    simp
  rw [harmonicSignatureIndex_def, ho]

/-- Reversing the manifold orientation negates `harmonicSignatureIndex`. -/
@[simp, grind =]
theorem harmonicSignatureIndex_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkk : k + k = m) :
    harmonicSignatureIndex (-o) hkk = -harmonicSignatureIndex o hkk := by
  subst hkk
  rw [harmonicSignatureIndex_rfl, harmonicSignatureIndex_rfl,
    harmonicSelfDualForms_neg_orientation, harmonicAntiSelfDualForms_neg_orientation]
  ring

/-- **Middle-Betti mod-2 congruence**: in dimension `m = k + k` with `k` even, when
`harmonicForms o hkk` is finite-dimensional, `(dim_ℝ ℋ^k(M) : ℤ) - harmonicSignatureIndex o hkk`
is even (`= 2 * dim_ℝ ℋ^k_-(M, o)`). -/
theorem two_dvd_finrank_harmonicForms_sub_harmonicSignatureIndex
    (o : Manifold.Orientation I M (Fin m)) (hkk : k + k = m) (hk : Even k)
    [FiniteDimensional ℝ (harmonicForms o hkk)] :
    2 ∣ ((Module.finrank ℝ (harmonicForms o hkk) : ℤ) - harmonicSignatureIndex o hkk) := by
  subst hkk
  rw [harmonicSignatureIndex_rfl, finrank_harmonicForms_eq_add_selfDual o hk]
  refine ⟨Module.finrank ℝ (harmonicAntiSelfDualForms o), ?_⟩
  push_cast
  ring

end HarmonicEulerSignature

/-! ### 4. Bochner–Lichnerowicz–Weitzenböck and scalar Schrödinger vanishing -/

section AbstractWeitzenbock

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Abstract Weitzenböck integral vanishing**: on a compact `C¹` Riemannian manifold, if
continuous functions `e, κ, u : M → ℝ` satisfy `e ≥ 0`, `κ ≥ 0`, and
`∫ x, (e x + κ x * u x ^ 2) ∂riemannianVolume I M ≤ 0`, then `e x = 0` and `κ x * u x ^ 2 = 0` at
every point `x ∈ M`. -/
theorem weitzenbock_eq_zero_of_integral_nonpos {e κ u : M → ℝ}
    (he_cont : Continuous e) (hκ_cont : Continuous κ) (hu_cont : Continuous u)
    (he_nonneg : ∀ x, 0 ≤ e x) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hint : ∫ x, (e x + κ x * u x ^ 2) ∂riemannianVolume I M ≤ 0) :
    (∀ x, e x = 0) ∧ (∀ x, κ x * u x ^ 2 = 0) := by
  let h : M → ℝ := fun x ↦ e x + κ x * u x ^ 2
  have hh_cont : Continuous h := he_cont.add (hκ_cont.mul (hu_cont.pow 2))
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦
    add_nonneg (he_nonneg x) (mul_nonneg (hκ_nonneg x) (sq_nonneg (u x)))
  have hh_int : Integrable h (riemannianVolume I M) :=
    hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have hzero_int : ∫ x, h x ∂riemannianVolume I M = 0 :=
    le_antisymm hint (integral_nonneg hh_nonneg)
  have hae : h =ᶠ[ae (riemannianVolume I M)] 0 :=
    (integral_eq_zero_iff_of_nonneg hh_nonneg hh_int).1 hzero_int
  have hh_zero : ∀ x, h x = 0 :=
    congrFun ((hh_cont.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).1 hae)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · linarith [hh_zero x, mul_nonneg (hκ_nonneg x) (sq_nonneg (u x)), he_nonneg x]
  · linarith [hh_zero x, mul_nonneg (hκ_nonneg x) (sq_nonneg (u x)), he_nonneg x]

/-- Strict-positivity Weitzenböck corollary: if `e ≥ 0` and `κ > 0` everywhere on a compact `C¹`
Riemannian manifold and `∫ x, (e x + κ x * u x ^ 2) ∂riemannianVolume I M ≤ 0`, then both `e` and
`u` vanish identically on `M`. -/
theorem weitzenbock_eq_zero_of_integral_nonpos_of_pos {e κ u : M → ℝ}
    (he_cont : Continuous e) (hκ_cont : Continuous κ) (hu_cont : Continuous u)
    (he_nonneg : ∀ x, 0 ≤ e x) (hκ_pos : ∀ x, 0 < κ x)
    (hint : ∫ x, (e x + κ x * u x ^ 2) ∂riemannianVolume I M ≤ 0) :
    (∀ x, e x = 0) ∧ (∀ x, u x = 0) := by
  have hvan := weitzenbock_eq_zero_of_integral_nonpos he_cont hκ_cont hu_cont he_nonneg
    (fun x ↦ (hκ_pos x).le) hint
  refine ⟨hvan.1, fun x ↦ ?_⟩
  have hsq : u x ^ 2 = 0 := (mul_eq_zero.1 (hvan.2 x)).resolve_left (hκ_pos x).ne'
  exact pow_eq_zero_iff two_ne_zero |>.1 hsq

end AbstractWeitzenbock

section LichnerowiczVanishing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I ∞ M]

/-- **Lichnerowicz positive-scalar-curvature vanishing (bundled metric form)**: if a smooth
Riemannian metric `g` on a compact Hausdorff smooth manifold `M` has positive scalar curvature
(`g.HasPositiveScalarCurvature`) and continuous functions `e, u : M → ℝ` with `e ≥ 0` satisfy the
integrated Lichnerowicz inequality against `riemannianVolume I (WithMetric g)`, then `e = 0` and
`u = 0` identically on `M`. -/
theorem lichnerowicz_eq_zero_of_hasPositiveScalarCurvature_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hpsc : g.HasPositiveScalarCurvature)
    {e u : M → ℝ} (he_cont : Continuous e) (hu_cont : Continuous u)
    (he_nonneg : ∀ x, 0 ≤ e x)
    (hint : ∫ x : WithMetric g,
      (e x.ofWithMetric + (1 / 4 : ℝ) * g.scalarCurvature x.ofWithMetric * u x.ofWithMetric ^ 2)
        ∂riemannianVolume I (WithMetric g) ≤ 0) :
    (∀ x, e x = 0) ∧ (∀ x, u x = 0) := by
  have hpsc' := g.hasPositiveScalarCurvature_iff.1 hpsc
  have hcont_of : Continuous (WithMetric.ofWithMetric : WithMetric g → M) :=
    WithMetric.continuous_ofWithMetric
  have hvan := weitzenbock_eq_zero_of_integral_nonpos_of_pos (I := I) (M := WithMetric g)
    (he_cont.comp hcont_of)
    ((continuous_const.mul g.continuous_scalarCurvature).comp hcont_of)
    (hu_cont.comp hcont_of)
    (fun x ↦ he_nonneg x.ofWithMetric)
    (fun x ↦ mul_pos (by norm_num) (hpsc' x.ofWithMetric))
    hint
  exact ⟨fun x ↦ hvan.1 (WithMetric.toWithMetric g x),
    fun x ↦ hvan.2 (WithMetric.toWithMetric g x)⟩

/-- **Lichnerowicz positive-scalar-curvature vanishing (ambient Riemannian bundle form)**: on a
compact Hausdorff smooth Riemannian manifold whose packaged metric
`ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle` satisfies `HasPositiveScalarCurvature`,
any continuous profiles `e, u : M → ℝ` with `e ≥ 0` and nonpositive Lichnerowicz integral against
`riemannianVolume I M` vanish identically. -/
theorem lichnerowicz_eq_zero_of_hasPositiveScalarCurvature
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hpsc : (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
      (F := E) (V := fun x : M ↦ TangentSpace I x)).HasPositiveScalarCurvature)
    {e u : M → ℝ} (he_cont : Continuous e) (hu_cont : Continuous u)
    (he_nonneg : ∀ x, 0 ≤ e x)
    (hint : ∫ x, (e x + (1 / 4 : ℝ) *
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
        (F := E) (V := fun x : M ↦ TangentSpace I x)).scalarCurvature x * u x ^ 2)
        ∂riemannianVolume I M ≤ 0) :
    (∀ x, e x = 0) ∧ (∀ x, u x = 0) := by
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hpsc' := g.hasPositiveScalarCurvature_iff.1 hpsc
  exact weitzenbock_eq_zero_of_integral_nonpos_of_pos he_cont
    (continuous_const.mul g.continuous_scalarCurvature)
    hu_cont he_nonneg (fun x ↦ mul_pos (by norm_num) (hpsc' x)) hint

end LichnerowiczVanishing

section ScalarSchrodingerVanishing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Integrated Schrödinger–Weitzenböck energy identity**: on a compact Hausdorff boundaryless
smooth Riemannian manifold, any `C^2` solution `f : M → ℝ` of `-Δ_g f + V f = 0` for a continuous
potential `V : M → ℝ` has zero total Dirichlet-plus-potential energy
`∫ x, (‖∇ f(x)‖ ^ 2 + V x * f x ^ 2) ∂riemannianVolume I M = 0`. -/
theorem integral_norm_sq_mgradient_add_mul_sq_eq_zero {f V : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hV_cont : Continuous V)
    (heq : ∀ x, -Manifold.laplaceBeltrami I f x + V x * f x = 0) :
    ∫ x, (‖Manifold.mgradient I f x‖ ^ 2 + V x * f x ^ 2) ∂riemannianVolume I M = 0 := by
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le one_le_two
  have hgreen := Manifold.integral_mul_laplaceBeltrami hf1
    (HasCompactSupport.of_compactSpace f) hf
  simp only [real_inner_self_eq_norm_sq] at hgreen
  have hfun : (fun x ↦ f x * Manifold.laplaceBeltrami I f x) = fun x ↦ V x * f x ^ 2 := by
    funext x
    have hlap : Manifold.laplaceBeltrami I f x = V x * f x := by linarith [heq x]
    rw [hlap]
    ring
  rw [hfun] at hgreen
  have hint_grad : Integrable (fun x ↦ ‖Manifold.mgradient I f x‖ ^ 2)
      (riemannianVolume I M) :=
    (Manifold.continuous_norm_sq_mgradient hf1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_pot : Integrable (fun x ↦ V x * f x ^ 2) (riemannianVolume I M) :=
    (hV_cont.mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint_grad hint_pot, hgreen, add_neg_cancel]

/-- **Pointwise Schrödinger–Weitzenböck gradient and potential vanishing**: on a compact Hausdorff
boundaryless smooth Riemannian manifold, if `f : M → ℝ` is `C^2`, `V : M → ℝ` is continuous with
`V ≥ 0`, and `-Δ_g f + V f = 0`, then `∇ f(x) = 0` and `V(x) f(x)^2 = 0` for all `x ∈ M`. -/
theorem mgradient_and_mul_sq_eq_zero_of_schrodinger {f V : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (heq : ∀ x, -Manifold.laplaceBeltrami I f x + V x * f x = 0) :
    (∀ x, Manifold.mgradient I f x = 0) ∧ (∀ x, V x * f x ^ 2 = 0) := by
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le one_le_two
  have hint0 := integral_norm_sq_mgradient_add_mul_sq_eq_zero hf hV_cont heq
  have hvan := weitzenbock_eq_zero_of_integral_nonpos
    (Manifold.continuous_norm_sq_mgradient hf1) hV_cont hf.continuous
    (fun x ↦ sq_nonneg ‖Manifold.mgradient I f x‖) hV_nonneg hint0.le
  refine ⟨fun x ↦ ?_, hvan.2⟩
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hvan.1 x))

/-- On a compact Hausdorff boundaryless smooth Riemannian manifold, if `V : M → ℝ` is continuous
and strictly positive everywhere, every `C^2` solution of `-Δ_g f + V f = 0` vanishes
identically. -/
theorem eq_zero_of_schrodinger_of_pos {f V : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hV_cont : Continuous V) (hV_pos : ∀ x, 0 < V x)
    (heq : ∀ x, -Manifold.laplaceBeltrami I f x + V x * f x = 0) (x : M) :
    f x = 0 := by
  have hvan := mgradient_and_mul_sq_eq_zero_of_schrodinger hf hV_cont
    (fun y ↦ (hV_pos y).le) heq
  have hsq : f x ^ 2 = 0 := (mul_eq_zero.1 (hvan.2 x)).resolve_left (hV_pos x).ne'
  exact pow_eq_zero_iff two_ne_zero |>.1 hsq

/-- On a preconnected compact Hausdorff boundaryless smooth Riemannian manifold, if `V : M → ℝ` is
continuous, nonnegative everywhere, and strictly positive at a single point `x₀ ∈ M`, then every
`C^2` solution of `-Δ_g f + V f = 0` vanishes identically on `M`. -/
theorem eq_zero_of_schrodinger_of_exists_pos [PreconnectedSpace M] {f V : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_pos : ∃ x₀, 0 < V x₀)
    (heq : ∀ x, -Manifold.laplaceBeltrami I f x + V x * f x = 0) (x : M) :
    f x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hV_pos
  have hV_ne : V ≠ 0 := fun h ↦ hx₀.ne' (congrFun h x₀)
  exact congrFun (Manifold.eq_zero_of_laplaceBeltrami_eq_mul hV_cont hV_nonneg hV_ne hf
    fun y ↦ by linarith [heq y]) x

end ScalarSchrodingerVanishing

section CircleWitnesses

attribute [local instance] finrank_real_complex_fact'

/-- Round Riemannian bundle structure on `Circle` inherited from `ℂ`. -/
local instance instRiemannianBundleCircleDirac :
    RiemannianBundle (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instRiemannianBundleSphere (E := ℂ) (n := 1)

/-- Smoothness of the round Riemannian bundle structure on `Circle` inherited from `ℂ`. -/
local instance instIsContMDiffRiemannianBundleCircleDirac :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)

/-- Non-vacuity witness for odd-dimensional harmonic Euler characteristic vanishing: on the
oriented unit circle `Circle` (`dim = 1`), `harmonicEulerChar circleOrientation = 0`. -/
theorem harmonicEulerChar_circle_eq_zero :
    harmonicEulerChar circleOrientation = 0 :=
  harmonicEulerChar_eq_zero_of_odd circleOrientation odd_one

/-- Sharpness witness for positive-potential vanishing: on the unit circle `Circle` with zero
potential `V = 0`, the constant function `1` is smooth, satisfies `-Δ_g 1 + 0 · 1 = 0`, and is
nonzero. -/
theorem circle_const_one_schrodinger_zero :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun _ : Circle ↦ (1 : ℝ)) ∧
      (∀ z : Circle,
        -Manifold.laplaceBeltrami (𝓡 1) (fun _ : Circle ↦ (1 : ℝ)) z +
          (0 : Circle → ℝ) z * (1 : ℝ) = 0) ∧
      (fun _ : Circle ↦ (1 : ℝ)) ≠ 0 :=
  ⟨contMDiff_const, fun z ↦ by simp [Manifold.laplaceBeltrami_const],
    fun h ↦ one_ne_zero (congrFun h 1)⟩

end CircleWitnesses

end TauCeti
