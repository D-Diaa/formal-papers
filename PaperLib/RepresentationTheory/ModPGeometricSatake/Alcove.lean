/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.BorelWeilBott
public import PaperLib.RepresentationTheory.GeometricSatake.Pariversity
public import TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber

/-!
# `p`-Restricted Weights, Steinberg Weights, and the Bottom `p`-Alcove

This module develops the weight-lattice and affine-alcove combinatorics underlying modular
representation theory and the mod-`p` geometric Satake equivalence for an integral root pairing
`P : RootPairing ι ℤ M N` equipped with a simple-root base `b : P.Base`:

1. **`p`-restricted weights and base-`p` digit decomposition**:
   `PaperLib.RepresentationTheory.ModPGeometricSatake.IsPRestrictedWeight`
   cuts out weights `lam ∈ M` with `0 ≤ ⟨lam, α_i^∨⟩ < p` on all simple coroots `i ∈ b.support`.
   Whenever `lam = lam₀ + p • lam₁` with `lam₀` `p`-restricted (`0 < p`), the simple-coroot
   pairings of `lam₀` and `lam₁` are uniquely determined by Euclidean remainder and quotient modulo
   `p`. Given a family of dual fundamental weights
   `PaperLib.RepresentationTheory.ModPGeometricSatake.IsDualFundamentalWeights b ω` and simple
   coroots separating points of `M`, `pRestrictedPart`, `pQuotientPart`, `pBaseRem`, and
   `pBaseDigit` realize the canonical single-step and `r`-step base-`p` Steinberg digit expansions.
2. **Steinberg weights**: `IsSteinbergWeight` and the root-system-independent
   `steinbergWeight` (`(p ^ r - 1) • ρ₀`), together with evaluation at `r = 0, 1`, telescopic
   recursion `(p ^ (r + 1) - 1) • ρ₀ = (p - 1) • ρ₀ + p • (p ^ r - 1) • ρ₀`, geometric digit
   expansion, dominance, and `p ^ r`-restrictedness.
3. **Shifted coroot evaluation, `p`-dilated affine dot reflections, and the bottom `p`-alcove**:
   `dotCorootEval` (`⟨lam, α_j^∨⟩ + ht_{b^∨}(α_j^∨)`), its doubled intertwining with
   `TauCeti.twoWeylVector` and specialization to `b.highestRoot` via `b.dualCoxeterNumber`,
   `affineDotReflection` and `affineDotReflectionPerm`, comparison with
   `RootPairing.integralDotAction` at `m = 0`, involutivity, wall fixed-point characterization,
   and the open and closed bottom `p`-alcoves `bottomPAlcove` and `closedBottomPAlcove`.
   For the zero weight `0 : M`, `0 ∈ bottomPAlcove b p` holds if and only if
   `b.flip.height b.flip.highestRoot + 1 ≤ p`
   (`zero_mem_bottomPAlcove_iff_highestCoroot_le`),
   where `b.flip.height b.flip.highestRoot + 1` is the maximal coroot height plus one—equal to the
   **Coxeter number** `h` when `P` is irreducible. By contrast, `b.dualCoxeterNumber` equals
   `b.flip.height b.highestRoot + 1` (the **dual Coxeter number** `h^∨`), so `0 ∈ bottomPAlcove b p`
   always implies `b.dualCoxeterNumber ≤ p`, with equivalence when `b.highestRoot` also maximizes
   coroot height (for instance in simply laced types, whereas for non-simply-laced irreducible types
   such as `B₂`/`C₂` one has `h^∨ = 3 < 4 = h` and `0 ∉ bottomPAlcove b 3`). We also prove wall
   avoidance, Steinberg wall exclusion, and explicit rank-`1` `SL₂` specializations via
   `pglTwoRootPairing.flip` and `pglTwoBase.flip`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.RepresentationTheory.ModPGeometricSatake.IsPRestrictedWeight`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.IsDualFundamentalWeights`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.pRestrictedPart`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.pQuotientPart`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.pBaseRem`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.pBaseDigit`:
  `p`-restricted weights, dual fundamental weight families, and single-step / iterated base-`p`
  digit decompositions.
* `PaperLib.RepresentationTheory.ModPGeometricSatake.IsSteinbergWeight`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.steinbergWeight`: Steinberg weights `σ_r`
  satisfying `⟨σ_r, α_i^∨⟩ = p ^ r - 1` and explicit `(p ^ r - 1) • ρ₀` realization.
* `PaperLib.RepresentationTheory.ModPGeometricSatake.dotCorootEval`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.affineDotReflection`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.affineDotReflectionPerm`: integral
  `ρ`-shifted coroot evaluation and `p`-dilated affine dot reflections.
* `PaperLib.RepresentationTheory.ModPGeometricSatake.bottomPAlcove`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.closedBottomPAlcove`,
  `PaperLib.RepresentationTheory.ModPGeometricSatake.zero_mem_bottomPAlcove_iff_highestCoroot_le`:
  open and closed bottom `p`-alcoves, wall avoidance, sharp zero-weight Coxeter criterion,
  necessary dual-Coxeter bound, Steinberg wall exclusion, and `SL₂` specialization.
-/

public section

namespace PaperLib.RepresentationTheory.ModPGeometricSatake

open RootPairing.Base

/-! ### `p`-restricted weights and base-`p` digit decomposition -/

section PRestrictedWeights

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {P : RootPairing ι ℤ M N}

/-- A weight `lam ∈ M` is **`p`-restricted** with respect to a base `b : P.Base` if
`0 ≤ ⟨lam, α_i^∨⟩ < p` for every simple coroot `i ∈ b.support`. -/
def IsPRestrictedWeight (b : P.Base) (p : ℕ) (lam : M) : Prop :=
  ∀ i ∈ b.support, 0 ≤ P.coroot' i lam ∧ P.coroot' i lam < (p : ℤ)

theorem isPRestrictedWeight_def (b : P.Base) (p : ℕ) (lam : M) :
    IsPRestrictedWeight b p lam =
      ∀ i ∈ b.support, 0 ≤ P.coroot' i lam ∧ P.coroot' i lam < (p : ℤ) := by
  rfl

@[grind =]
theorem isPRestrictedWeight_iff (b : P.Base) (p : ℕ) (lam : M) :
    IsPRestrictedWeight b p lam ↔
      ∀ i ∈ b.support, 0 ≤ P.coroot' i lam ∧ P.coroot' i lam < (p : ℤ) := by
  rfl

/-- Every `p`-restricted weight belongs to the closed dominant chamber `P.dominantChamber b`. -/
theorem IsPRestrictedWeight.mem_dominantChamber {b : P.Base} {p : ℕ} {lam : M}
    (h : IsPRestrictedWeight b p lam) :
    lam ∈ P.dominantChamber b := by
  exact (P.mem_dominantChamber b lam).mpr fun i hi ↦ (h i hi).1

/-- Monotonicity of `IsPRestrictedWeight` in the bound `p ≤ q`. -/
theorem IsPRestrictedWeight.mono {b : P.Base} {p q : ℕ} (hpq : p ≤ q) {lam : M}
    (h : IsPRestrictedWeight b p lam) :
    IsPRestrictedWeight b q lam := by
  exact fun i hi ↦ ⟨(h i hi).1, (h i hi).2.trans_le (Int.ofNat_le.mpr hpq)⟩

/-- At `p = 0`, no weight is `0`-restricted whenever `b.support` is nonempty. -/
theorem not_isPRestrictedWeight_zero {b : P.Base} (hne : b.support.Nonempty) (lam : M) :
    ¬ IsPRestrictedWeight b 0 lam := by
  intro h
  obtain ⟨i, hi⟩ := hne
  obtain ⟨h0, hlt⟩ := h i hi
  omega

/-- The zero weight `0 : M` is `p`-restricted if and only if `b.support.Nonempty → 0 < p`. -/
@[grind =]
theorem isPRestrictedWeight_zero_weight_iff (b : P.Base) (p : ℕ) :
    IsPRestrictedWeight b p (0 : M) ↔ (b.support.Nonempty → 0 < p) := by
  rw [isPRestrictedWeight_iff]
  constructor
  · rintro h ⟨i, hi⟩
    have hlt := (h i hi).2
    rw [map_zero] at hlt
    omega
  · intro hp i hi
    have hpos : 0 < p := hp ⟨i, hi⟩
    rw [map_zero]
    exact ⟨le_rfl, Nat.cast_pos.mpr hpos⟩

/-- For `0 < p`, the zero weight `0 : M` is `p`-restricted. -/
theorem isPRestrictedWeight_zero_weight (b : P.Base) {p : ℕ} (hp : 0 < p) :
    IsPRestrictedWeight b p (0 : M) :=
  (isPRestrictedWeight_zero_weight_iff b p).mpr fun _ ↦ hp

/-- If `lam = lam₀ + (p : ℤ) • lam₁` with `lam₀` `p`-restricted, then for every `i ∈ b.support`
the simple-coroot pairing `⟨lam₀, α_i^∨⟩` equals the Euclidean remainder `⟨lam, α_i^∨⟩ % p`. -/
theorem coroot'_eq_emod_of_isPRestrictedWeight_add_zsmul {b : P.Base} {p : ℕ}
    {lam lam₀ lam₁ : M} (hlam : lam = lam₀ + (p : ℤ) • lam₁)
    (h₀ : IsPRestrictedWeight b p lam₀) {i : ι} (hi : i ∈ b.support) :
    P.coroot' i lam₀ = P.coroot' i lam % (p : ℤ) := by
  obtain ⟨hge, hlt⟩ := h₀ i hi
  have heq : P.coroot' i lam = P.coroot' i lam₀ + (p : ℤ) * P.coroot' i lam₁ := by
    rw [hlam, map_add, map_zsmul, smul_eq_mul]
  rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hge hlt]

/-- If `lam = lam₀ + (p : ℤ) • lam₁` with `lam₀` `p`-restricted and `0 < p`, then for every
`i ∈ b.support` the simple-coroot pairing `⟨lam₁, α_i^∨⟩` equals `⟨lam, α_i^∨⟩ / p`. -/
theorem coroot'_eq_ediv_of_isPRestrictedWeight_add_zsmul {b : P.Base} {p : ℕ} (hp : 0 < p)
    {lam lam₀ lam₁ : M} (hlam : lam = lam₀ + (p : ℤ) • lam₁)
    (h₀ : IsPRestrictedWeight b p lam₀) {i : ι} (hi : i ∈ b.support) :
    P.coroot' i lam₁ = P.coroot' i lam / (p : ℤ) := by
  obtain ⟨hge, hlt⟩ := h₀ i hi
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have heq : P.coroot' i lam = P.coroot' i lam₀ + P.coroot' i lam₁ * (p : ℤ) := by
    rw [hlam, map_add, map_zsmul, smul_eq_mul, mul_comm]
  rw [heq, Int.add_mul_ediv_right _ _ hpz, Int.ediv_eq_zero_of_lt hge hlt, zero_add]

/-- If `lam = lam₀ + (p : ℤ) • lam₁` with `lam ∈ P.dominantChamber b`, `lam₀` `p`-restricted, and
`0 < p`, then the quotient weight `lam₁` also lies in `P.dominantChamber b`. -/
theorem mem_dominantChamber_of_isPRestrictedWeight_add_zsmul {b : P.Base} {p : ℕ} (hp : 0 < p)
    {lam lam₀ lam₁ : M} (hdom : lam ∈ P.dominantChamber b)
    (hlam : lam = lam₀ + (p : ℤ) • lam₁) (h₀ : IsPRestrictedWeight b p lam₀) :
    lam₁ ∈ P.dominantChamber b := by
  rw [P.mem_dominantChamber]
  intro i hi
  rw [coroot'_eq_ediv_of_isPRestrictedWeight_add_zsmul hp hlam h₀ hi]
  exact Int.ediv_nonneg ((P.mem_dominantChamber b lam).mp hdom i hi) (Nat.cast_nonneg p)

end PRestrictedWeights

section FundamentalWeightDigits

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {P : RootPairing ι ℤ M N}

/-- A family `ω : ι → M` is a **family of dual fundamental weights** relative to `b : P.Base` if
`⟨ω_i, α_i^∨⟩ = 1` for every `i ∈ b.support` and `⟨ω_j, α_i^∨⟩ = 0` for all distinct
`i, j ∈ b.support`. -/
def IsDualFundamentalWeights (b : P.Base) (ω : ι → M) : Prop :=
  (∀ i ∈ b.support, P.coroot' i (ω i) = 1) ∧
    ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.coroot' i (ω j) = 0

theorem isDualFundamentalWeights_def (b : P.Base) (ω : ι → M) :
    IsDualFundamentalWeights b ω =
      ((∀ i ∈ b.support, P.coroot' i (ω i) = 1) ∧
        ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.coroot' i (ω j) = 0) := by
  rfl

@[grind =]
theorem isDualFundamentalWeights_iff (b : P.Base) (ω : ι → M) :
    IsDualFundamentalWeights b ω ↔
      (∀ i ∈ b.support, P.coroot' i (ω i) = 1) ∧
        ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.coroot' i (ω j) = 0 := by
  rfl

/-- The **`p`-restricted remainder part** `∑ i ∈ b.support, (⟨lam, α_i^∨⟩ % p) • ω_i` of a weight
`lam ∈ M` with respect to a family of fundamental weights `ω : ι → M`. -/
def pRestrictedPart (b : P.Base) (ω : ι → M) (p : ℕ) (lam : M) : M :=
  ∑ i ∈ b.support, (P.coroot' i lam % (p : ℤ)) • ω i

theorem pRestrictedPart_def (b : P.Base) (ω : ι → M) (p : ℕ) (lam : M) :
    pRestrictedPart b ω p lam = ∑ i ∈ b.support, (P.coroot' i lam % (p : ℤ)) • ω i := by
  rfl

@[simp, grind =]
theorem pRestrictedPart_zero (b : P.Base) (ω : ι → M) (p : ℕ) :
    pRestrictedPart b ω p (0 : M) = 0 := by
  simp [pRestrictedPart_def]

/-- The **`p`-quotient part** `∑ i ∈ b.support, (⟨lam, α_i^∨⟩ / p) • ω_i` of a weight `lam ∈ M`
with respect to a family of fundamental weights `ω : ι → M`. -/
def pQuotientPart (b : P.Base) (ω : ι → M) (p : ℕ) (lam : M) : M :=
  ∑ i ∈ b.support, (P.coroot' i lam / (p : ℤ)) • ω i

theorem pQuotientPart_def (b : P.Base) (ω : ι → M) (p : ℕ) (lam : M) :
    pQuotientPart b ω p lam = ∑ i ∈ b.support, (P.coroot' i lam / (p : ℤ)) • ω i := by
  rfl

@[simp, grind =]
theorem pQuotientPart_zero (b : P.Base) (ω : ι → M) (p : ℕ) :
    pQuotientPart b ω p (0 : M) = 0 := by
  simp [pQuotientPart_def]

section DualFundamentalWeights

/-- Pairing `pRestrictedPart b ω p lam` with a simple coroot `i ∈ b.support` when `ω` is dual to
the simple coroots. -/
theorem coroot'_pRestrictedPart {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (p : ℕ) (lam : M) {i : ι} (hi : i ∈ b.support) :
    P.coroot' i (pRestrictedPart b ω p lam) = P.coroot' i lam % (p : ℤ) := by
  rw [pRestrictedPart_def, map_sum, Finset.sum_eq_single i]
  · rw [map_zsmul, hω.1 i hi, smul_eq_mul, mul_one]
  · intro j hj hji
    rw [map_zsmul, hω.2 i hi j hj hji.symm, smul_eq_mul, mul_zero]
  · intro hni
    exact absurd hi hni

/-- Pairing `pQuotientPart b ω p lam` with a simple coroot `i ∈ b.support` when `ω` is dual to
the simple coroots. -/
theorem coroot'_pQuotientPart {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (p : ℕ) (lam : M) {i : ι} (hi : i ∈ b.support) :
    P.coroot' i (pQuotientPart b ω p lam) = P.coroot' i lam / (p : ℤ) := by
  rw [pQuotientPart_def, map_sum, Finset.sum_eq_single i]
  · rw [map_zsmul, hω.1 i hi, smul_eq_mul, mul_one]
  · intro j hj hji
    rw [map_zsmul, hω.2 i hi j hj hji.symm, smul_eq_mul, mul_zero]
  · intro hni
    exact absurd hi hni

/-- For `0 < p` and fundamental weights `ω` dual to the simple coroots,
`pRestrictedPart b ω p lam` is a `p`-restricted weight. -/
theorem isPRestrictedWeight_pRestrictedPart {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    {p : ℕ} (hp : 0 < p) (lam : M) :
    IsPRestrictedWeight b p (pRestrictedPart b ω p lam) := by
  rw [isPRestrictedWeight_iff]
  intro i hi
  rw [coroot'_pRestrictedPart hω p lam hi]
  have hpz : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  exact ⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩

/-- For fundamental weights `ω` dual to the simple coroots, if `lam ∈ P.dominantChamber b`, then
`pQuotientPart b ω p lam ∈ P.dominantChamber b`. -/
theorem pQuotientPart_mem_dominantChamber {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (p : ℕ) {lam : M} (hdom : lam ∈ P.dominantChamber b) :
    pQuotientPart b ω p lam ∈ P.dominantChamber b := by
  rw [P.mem_dominantChamber]
  intro i hi
  rw [coroot'_pQuotientPart hω p lam hi]
  exact Int.ediv_nonneg ((P.mem_dominantChamber b lam).mp hdom i hi) (Nat.cast_nonneg p)

/-- **Single-step base-`p` weight decomposition**: when fundamental weights `ω` are dual to the
simple coroots and the simple coroots separate points of `M`, every weight `lam ∈ M` decomposes as
`lam = pRestrictedPart b ω p lam + (p : ℤ) • pQuotientPart b ω p lam`. -/
theorem eq_pRestrictedPart_add_zsmul_pQuotientPart {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (hsep : ∀ x : M, (∀ i ∈ b.support, P.coroot' i x = 0) → x = 0)
    (p : ℕ) (lam : M) :
    lam = pRestrictedPart b ω p lam + (p : ℤ) • pQuotientPart b ω p lam := by
  apply sub_eq_zero.mp
  refine hsep _ fun i hi ↦ ?_
  rw [map_sub, map_add, map_zsmul, smul_eq_mul, coroot'_pRestrictedPart hω p lam hi,
    coroot'_pQuotientPart hω p lam hi, add_comm, Int.mul_ediv_add_emod, sub_self]

/-- **Uniqueness of the single-step base-`p` weight decomposition**: for `0 < p`, when fundamental
weights `ω` are dual to the simple coroots and the simple coroots separate points of `M`, a pair
`(lam₀, lam₁)` satisfies `lam = lam₀ + (p : ℤ) • lam₁` with `lam₀` `p`-restricted if and only if
`lam₀ = pRestrictedPart b ω p lam` and `lam₁ = pQuotientPart b ω p lam`. -/
theorem eq_pRestrictedPart_and_eq_pQuotientPart_iff {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (hsep : ∀ x : M, (∀ i ∈ b.support, P.coroot' i x = 0) → x = 0)
    {p : ℕ} (hp : 0 < p) {lam lam₀ lam₁ : M} :
    lam = lam₀ + (p : ℤ) • lam₁ ∧ IsPRestrictedWeight b p lam₀ ↔
      lam₀ = pRestrictedPart b ω p lam ∧ lam₁ = pQuotientPart b ω p lam := by
  constructor
  · rintro ⟨hlam, h₀⟩
    refine ⟨sub_eq_zero.mp (hsep _ fun i hi ↦ ?_), sub_eq_zero.mp (hsep _ fun i hi ↦ ?_)⟩
    · rw [map_sub, coroot'_eq_emod_of_isPRestrictedWeight_add_zsmul hlam h₀ hi,
        coroot'_pRestrictedPart hω p lam hi, sub_self]
    · rw [map_sub, coroot'_eq_ediv_of_isPRestrictedWeight_add_zsmul hp hlam h₀ hi,
        coroot'_pQuotientPart hω p lam hi, sub_self]
  · rintro ⟨rfl, rfl⟩
    exact ⟨eq_pRestrictedPart_add_zsmul_pQuotientPart hω hsep p lam,
      isPRestrictedWeight_pRestrictedPart hω hp lam⟩

end DualFundamentalWeights

/-- Iterated `r`-step quotient remainder `pBaseRem b ω p r lam` obtained by applying
`pQuotientPart b ω p` `r` times to `lam`. -/
def pBaseRem (b : P.Base) (ω : ι → M) (p : ℕ) : ℕ → M → M
  | 0, lam => lam
  | r + 1, lam => pQuotientPart b ω p (pBaseRem b ω p r lam)

theorem pBaseRem_def (b : P.Base) (ω : ι → M) (p r : ℕ) (lam : M) :
    pBaseRem b ω p r lam = (pQuotientPart b ω p)^[r] lam := by
  induction r generalizing lam with
  | zero => rfl
  | succ r ih =>
    rw [pBaseRem, Function.iterate_succ_apply', ih]

@[simp, grind =]
theorem pBaseRem_zero (b : P.Base) (ω : ι → M) (p : ℕ) (lam : M) :
    pBaseRem b ω p 0 lam = lam := by
  rfl

@[simp, grind =]
theorem pBaseRem_succ (b : P.Base) (ω : ι → M) (p r : ℕ) (lam : M) :
    pBaseRem b ω p (r + 1) lam = pQuotientPart b ω p (pBaseRem b ω p r lam) := by
  rfl

@[simp, grind =]
theorem pBaseRem_zero_weight (b : P.Base) (ω : ι → M) (p r : ℕ) :
    pBaseRem b ω p r (0 : M) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [ih]

/-- The `k`-th `p`-restricted base-`p` digit `pBaseDigit b ω p k lam` of a weight `lam ∈ M`. -/
def pBaseDigit (b : P.Base) (ω : ι → M) (p k : ℕ) (lam : M) : M :=
  pRestrictedPart b ω p (pBaseRem b ω p k lam)

theorem pBaseDigit_def (b : P.Base) (ω : ι → M) (p k : ℕ) (lam : M) :
    pBaseDigit b ω p k lam = pRestrictedPart b ω p (pBaseRem b ω p k lam) := by
  rfl

@[simp, grind =]
theorem pBaseDigit_zero (b : P.Base) (ω : ι → M) (p : ℕ) (lam : M) :
    pBaseDigit b ω p 0 lam = pRestrictedPart b ω p lam := by
  rfl

@[simp, grind =]
theorem pBaseDigit_zero_weight (b : P.Base) (ω : ι → M) (p k : ℕ) :
    pBaseDigit b ω p k (0 : M) = 0 := by
  simp [pBaseDigit_def]

section IteratedFundamentalWeights

/-- For `0 < p`, every base-`p` digit `pBaseDigit b ω p k lam` is `p`-restricted. -/
theorem isPRestrictedWeight_pBaseDigit {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    {p : ℕ} (hp : 0 < p) (k : ℕ) (lam : M) :
    IsPRestrictedWeight b p (pBaseDigit b ω p k lam) :=
  isPRestrictedWeight_pRestrictedPart hω hp (pBaseRem b ω p k lam)

/-- Dominant weights remain dominant under iterated `p`-quotients `pBaseRem b ω p r`. -/
theorem pBaseRem_mem_dominantChamber {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (p r : ℕ) {lam : M} (hdom : lam ∈ P.dominantChamber b) :
    pBaseRem b ω p r lam ∈ P.dominantChamber b := by
  induction r with
  | zero => exact hdom
  | succ r ih => exact pQuotientPart_mem_dominantChamber hω p ih

/-- **Iterated `r`-step base-`p` Steinberg digit expansion**:
`lam = ∑ k ∈ Finset.range r, (p ^ k : ℤ) • pBaseDigit b ω p k lam +
(p ^ r : ℤ) • pBaseRem b ω p r lam`. -/
theorem eq_sum_pBaseDigit_add_pBaseRem {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (hsep : ∀ x : M, (∀ i ∈ b.support, P.coroot' i x = 0) → x = 0)
    (p r : ℕ) (lam : M) :
    lam = ∑ k ∈ Finset.range r, (p ^ k : ℤ) • pBaseDigit b ω p k lam +
      (p ^ r : ℤ) • pBaseRem b ω p r lam := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := eq_pRestrictedPart_add_zsmul_pQuotientPart hω hsep p (pBaseRem b ω p r lam)
    rw [Finset.sum_range_succ, pBaseRem_succ]
    calc
      lam = ∑ k ∈ Finset.range r, (p ^ k : ℤ) • pBaseDigit b ω p k lam +
          (p ^ r : ℤ) • (pBaseDigit b ω p r lam +
            (p : ℤ) • pQuotientPart b ω p (pBaseRem b ω p r lam)) := by
        rw [pBaseDigit_def, ← hstep]
        exact ih
      _ = _ := by
        rw [smul_add, smul_smul, ← pow_succ, add_assoc]

/-- **Uniqueness of the iterated `r`-step base-`p` Steinberg digit expansion**: for `0 < p`, if
`lam = ∑ k ∈ Finset.range r, (p ^ k : ℤ) • d k + (p ^ r : ℤ) • mu` with every `d k`
`p`-restricted (`k < r`), then `d k = pBaseDigit b ω p k lam` for all `k < r` and
`mu = pBaseRem b ω p r lam`. -/
theorem eq_pBaseDigit_and_eq_pBaseRem_of_sum_eq {b : P.Base} {ω : ι → M}
    (hω : IsDualFundamentalWeights b ω)
    (hsep : ∀ x : M, (∀ i ∈ b.support, P.coroot' i x = 0) → x = 0)
    {p : ℕ} (hp : 0 < p) {r : ℕ} {lam mu : M} {d : ℕ → M}
    (hsum : lam = ∑ k ∈ Finset.range r, (p ^ k : ℤ) • d k + (p ^ r : ℤ) • mu)
    (hd : ∀ k < r, IsPRestrictedWeight b p (d k)) :
    (∀ k < r, d k = pBaseDigit b ω p k lam) ∧ mu = pBaseRem b ω p r lam := by
  induction r generalizing lam d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_smul, zero_add,
      pBaseRem_zero] at hsum ⊢
    exact ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), hsum.symm⟩
  | succ r ih =>
    have hsplit : lam = d 0 + (p : ℤ) •
        (∑ k ∈ Finset.range r, (p ^ k : ℤ) • d (k + 1) + (p ^ r : ℤ) • mu) := by
      rw [Finset.sum_range_succ', pow_zero, one_smul] at hsum
      rw [hsum, smul_add, Finset.smul_sum]
      simp only [smul_smul, ← pow_succ']
      abel
    obtain ⟨hd0, hrem1⟩ := (eq_pRestrictedPart_and_eq_pQuotientPart_iff hω hsep hp).mp
      ⟨hsplit, hd 0 (Nat.zero_lt_succ r)⟩
    obtain ⟨hdk, hmu⟩ := ih (lam := pQuotientPart b ω p lam) (d := fun k ↦ d (k + 1))
      hrem1.symm (fun k hk ↦ hd (k + 1) (Nat.succ_lt_succ hk))
    have hrem_shift : ∀ k, pBaseRem b ω p k (pQuotientPart b ω p lam) =
        pBaseRem b ω p (k + 1) lam := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => rw [pBaseRem_succ, ihk, ← pBaseRem_succ]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · cases k with
      | zero => exact hd0
      | succ k =>
        rw [hdk k (Nat.lt_of_succ_lt_succ hk), pBaseDigit_def, hrem_shift k, ← pBaseDigit_def]
    · rw [hmu, hrem_shift r]

end IteratedFundamentalWeights

end FundamentalWeightDigits

/-! ### Steinberg weights -/

section SteinbergWeights

variable {M : Type*} [AddCommGroup M]

/-- The explicit **`r`-th Steinberg weight** `((p ^ r : ℤ) - 1) • ρ₀` attached to an integral
Weyl-vector substitute `ρ₀ ∈ M`. -/
def steinbergWeight (p r : ℕ) (ρ₀ : M) : M :=
  ((p ^ r : ℤ) - 1) • ρ₀

theorem steinbergWeight_def (p r : ℕ) (ρ₀ : M) :
    steinbergWeight p r ρ₀ = ((p ^ r : ℤ) - 1) • ρ₀ := by
  rfl

@[simp, grind =]
theorem steinbergWeight_zero (p : ℕ) (ρ₀ : M) :
    steinbergWeight p 0 ρ₀ = 0 := by
  simp [steinbergWeight_def]

@[simp, grind =]
theorem steinbergWeight_one (p : ℕ) (ρ₀ : M) :
    steinbergWeight p 1 ρ₀ = ((p : ℤ) - 1) • ρ₀ := by
  simp [steinbergWeight_def]

@[simp, grind =]
theorem steinbergWeight_zero_right (p r : ℕ) :
    steinbergWeight p r (0 : M) = 0 := by
  simp [steinbergWeight_def]

/-- Telescopic recursion
`steinbergWeight p (r + 1) ρ₀ = steinbergWeight p 1 ρ₀ + (p : ℤ) • steinbergWeight p r ρ₀`. -/
theorem steinbergWeight_succ (p r : ℕ) (ρ₀ : M) :
    steinbergWeight p (r + 1) ρ₀ =
      steinbergWeight p 1 ρ₀ + (p : ℤ) • steinbergWeight p r ρ₀ := by
  rw [steinbergWeight_def, steinbergWeight_one, steinbergWeight_def, smul_smul, ← add_smul]
  congr 1
  rw [pow_succ']
  ring

/-- Geometric base-`p` digit sum identity
`steinbergWeight p r ρ₀ = ∑ k ∈ Finset.range r, (p ^ k : ℤ) • (((p : ℤ) - 1) • ρ₀)`. -/
theorem steinbergWeight_eq_sum_range (p r : ℕ) (ρ₀ : M) :
    steinbergWeight p r ρ₀ =
      ∑ k ∈ Finset.range r, (p ^ k : ℤ) • (((p : ℤ) - 1) • ρ₀) := by
  simp_rw [smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, geom_sum_mul, steinbergWeight_def]

section RootPairingSteinberg

variable {ι N : Type*} [AddCommGroup N]
variable {P : RootPairing ι ℤ M N}

/-- A weight `σ ∈ M` is an **`r`-th Steinberg weight** at `p` with respect to `b : P.Base` if
`⟨σ, α_i^∨⟩ = p ^ r - 1` for every simple coroot `i ∈ b.support`. -/
def IsSteinbergWeight (b : P.Base) (p r : ℕ) (σ : M) : Prop :=
  ∀ i ∈ b.support, P.coroot' i σ = (p ^ r : ℤ) - 1

theorem isSteinbergWeight_def (b : P.Base) (p r : ℕ) (σ : M) :
    IsSteinbergWeight b p r σ = ∀ i ∈ b.support, P.coroot' i σ = (p ^ r : ℤ) - 1 := by
  rfl

@[grind =]
theorem isSteinbergWeight_iff (b : P.Base) (p r : ℕ) (σ : M) :
    IsSteinbergWeight b p r σ ↔ ∀ i ∈ b.support, P.coroot' i σ = (p ^ r : ℤ) - 1 := by
  rfl

/-- If `ρ₀ ∈ M` pairs to `1` with every simple coroot `i ∈ b.support`, then
`steinbergWeight p r ρ₀` satisfies `IsSteinbergWeight b p r`. -/
theorem isSteinbergWeight_steinbergWeight {b : P.Base} (p r : ℕ) {ρ₀ : M}
    (hρ₀ : ∀ i ∈ b.support, P.coroot' i ρ₀ = 1) :
    IsSteinbergWeight b p r (steinbergWeight p r ρ₀) := by
  rw [isSteinbergWeight_iff]
  intro i hi
  rw [steinbergWeight_def, map_zsmul, hρ₀ i hi, smul_eq_mul, mul_one]

/-- For `1 ≤ p`, every Steinberg weight `σ` satisfying `IsSteinbergWeight b p r σ` belongs to the
closed dominant chamber `P.dominantChamber b`. -/
theorem IsSteinbergWeight.mem_dominantChamber {b : P.Base} {p r : ℕ} {σ : M}
    (hσ : IsSteinbergWeight b p r σ) (hp : 1 ≤ p) :
    σ ∈ P.dominantChamber b := by
  rw [P.mem_dominantChamber]
  intro i hi
  rw [hσ i hi]
  have hp1 : (1 : ℤ) ≤ (p ^ r : ℤ) := by
    exact_mod_cast Nat.one_le_pow r p hp
  omega

/-- For `1 ≤ p`, every `r`-th Steinberg weight `σ` at `p` is `(p ^ r)`-restricted. -/
theorem IsSteinbergWeight.isPRestrictedWeight_pow {b : P.Base} {p r : ℕ} {σ : M}
    (hσ : IsSteinbergWeight b p r σ) (hp : 1 ≤ p) :
    IsPRestrictedWeight b (p ^ r) σ := by
  rw [isPRestrictedWeight_iff]
  intro i hi
  rw [hσ i hi]
  have hp1 : (1 : ℤ) ≤ (p ^ r : ℤ) := by
    exact_mod_cast Nat.one_le_pow r p hp
  have hcast : ((p ^ r : ℕ) : ℤ) = (p : ℤ) ^ r := Nat.cast_pow p r
  omega

end RootPairingSteinberg

end SteinbergWeights

/-! ### Shifted coroot evaluation, affine dot reflections, and the bottom `p`-alcove -/

section AffineAlcove

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {P : RootPairing ι ℤ M N}

/-- The **`ρ`-shifted coroot evaluation** `⟨lam + ρ, α_j^∨⟩ = ⟨lam, α_j^∨⟩ + ht_{b^∨}(α_j^∨)` on
the weight lattice `M` of an integral root pairing `P`, defined over `ℤ` without dividing `2ρ` by
`2` via the coroot height `b.flip.height j`. -/
noncomputable def dotCorootEval (b : P.Base) (j : ι) (lam : M) : ℤ :=
  P.coroot' j lam + b.flip.height j

theorem dotCorootEval_def (b : P.Base) (j : ι) (lam : M) :
    dotCorootEval b j lam = P.coroot' j lam + b.flip.height j := by
  rfl

@[simp, grind =]
theorem dotCorootEval_zero (b : P.Base) (j : ι) :
    dotCorootEval b j (0 : M) = b.flip.height j := by
  simp [dotCorootEval_def]

/-- Translating a weight by `lam` shifts `dotCorootEval b j` by `P.coroot' j lam`. -/
theorem dotCorootEval_add (b : P.Base) (j : ι) (lam mu : M) :
    dotCorootEval b j (lam + mu) = P.coroot' j lam + dotCorootEval b j mu := by
  rw [dotCorootEval_def, dotCorootEval_def, map_add, add_assoc]

/-- Subtracting `mu` from `lam` shifts `dotCorootEval b j` by `-P.coroot' j mu`. -/
theorem dotCorootEval_sub (b : P.Base) (j : ι) (lam mu : M) :
    dotCorootEval b j (lam - mu) = dotCorootEval b j lam - P.coroot' j mu := by
  rw [dotCorootEval_def, dotCorootEval_def, map_sub]
  ring

/-- On any simple coroot `i ∈ b.support`, `dotCorootEval b i lam = ⟨lam, α_i^∨⟩ + 1`. -/
@[simp, grind =]
theorem dotCorootEval_of_mem_support (b : P.Base) {i : ι} (hi : i ∈ b.support) (lam : M) :
    dotCorootEval b i lam = P.coroot' i lam + 1 := by
  have hflip : i ∈ b.flip.support := by rwa [flip_support]
  rw [dotCorootEval_def, b.flip.height_one_of_mem_support hflip]

/-- Doubling `dotCorootEval b j lam` recovers the coroot evaluation against
`(2 : ℤ) • lam + TauCeti.twoWeylVector P b`. -/
theorem two_mul_dotCorootEval [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (j : ι) (lam : M) :
    2 * dotCorootEval b j lam =
      P.coroot' j ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) := by
  rw [dotCorootEval_def, map_add, map_zsmul, smul_eq_mul,
    TauCeti.coroot'_twoWeylVector_eq_two_mul_height_flip P b j, Int.cast_id]
  ring

/-- At the highest root `b.highestRoot`, `dotCorootEval` evaluates to
`⟨lam, θ^∨⟩ + b.dualCoxeterNumber - 1`. -/
theorem dotCorootEval_highestRoot [Finite ι] [Nonempty ι] (b : P.Base) (lam : M) :
    dotCorootEval b b.highestRoot lam =
      P.coroot' b.highestRoot lam + b.dualCoxeterNumber - 1 := by
  rw [dotCorootEval_def, b.dualCoxeterNumber_def]
  ring

/-- The **`p`-dilated affine dot reflection** `s_{j, m p} ⬝ lam` across the affine wall
`⟨lam + ρ, α_j^∨⟩ = m * p`, sending `lam` to `lam - (dotCorootEval b j lam - m * p) • P.root j`. -/
noncomputable def affineDotReflection (b : P.Base) (j : ι) (m p : ℤ) (lam : M) : M :=
  lam - (dotCorootEval b j lam - m * p) • P.root j

theorem affineDotReflection_def (b : P.Base) (j : ι) (m p : ℤ) (lam : M) :
    affineDotReflection b j m p lam = lam - (dotCorootEval b j lam - m * p) • P.root j := by
  rfl

@[simp, grind =]
theorem affineDotReflection_zero_mul (b : P.Base) (j : ι) (p : ℤ) (lam : M) :
    affineDotReflection b j 0 p lam = lam - dotCorootEval b j lam • P.root j := by
  simp [affineDotReflection_def]

/-- At `m = 0` and a simple root `i ∈ b.support`, `affineDotReflection b i 0 p` agrees with the
simple shifted Weyl reflection `P.integralDotAction b (weylGroup.ofIdx P i)`. -/
theorem affineDotReflection_zero_of_mem_support [Finite ι] [P.IsReduced] (b : P.Base)
    {i : ι} (hi : i ∈ b.support) (p : ℤ) (lam : M) :
    affineDotReflection b i 0 p lam =
      P.integralDotAction b (RootPairing.weylGroup.ofIdx P i) lam := by
  rw [affineDotReflection_def, zero_mul, sub_zero, dotCorootEval_of_mem_support b hi,
    P.integralDotAction_ofIdx b hi]

/-- Action of `affineDotReflection b j m p` on `dotCorootEval b j`: it reflects
`dotCorootEval b j` across `m * p`, sending `v ↦ 2 * (m * p) - v`. -/
@[simp, grind =]
theorem dotCorootEval_affineDotReflection (b : P.Base) (j : ι) (m p : ℤ) (lam : M) :
    dotCorootEval b j (affineDotReflection b j m p lam) =
      2 * (m * p) - dotCorootEval b j lam := by
  rw [affineDotReflection_def, dotCorootEval_sub, map_zsmul, P.root_coroot'_eq_pairing,
    P.pairing_same, smul_eq_mul]
  ring

/-- Every `p`-dilated affine dot reflection `affineDotReflection b j m p` is an involution
on `M`. -/
theorem involutive_affineDotReflection (b : P.Base) (j : ι) (m p : ℤ) :
    Function.Involutive (affineDotReflection b j m p) := by
  intro lam
  rw [affineDotReflection_def, dotCorootEval_affineDotReflection, affineDotReflection_def]
  have hscalar : 2 * (m * p) - dotCorootEval b j lam - m * p =
      -(dotCorootEval b j lam - m * p) := by ring
  rw [hscalar, neg_smul, sub_neg_eq_add, sub_add_cancel]

@[simp, grind =]
theorem affineDotReflection_affineDotReflection (b : P.Base) (j : ι) (m p : ℤ) (lam : M) :
    affineDotReflection b j m p (affineDotReflection b j m p lam) = lam :=
  involutive_affineDotReflection b j m p lam

/-- `affineDotReflection b j m p` bundled as a permutation `Equiv.Perm M`. -/
noncomputable def affineDotReflectionPerm (b : P.Base) (j : ι) (m p : ℤ) : _root_.Equiv.Perm M :=
  (involutive_affineDotReflection b j m p).toPerm

theorem affineDotReflectionPerm_def (b : P.Base) (j : ι) (m p : ℤ) :
    affineDotReflectionPerm b j m p = (involutive_affineDotReflection b j m p).toPerm := by
  rfl

@[simp, grind =]
theorem affineDotReflectionPerm_apply (b : P.Base) (j : ι) (m p : ℤ) (lam : M) :
    affineDotReflectionPerm b j m p lam = affineDotReflection b j m p lam := by
  rw [affineDotReflectionPerm_def, Function.Involutive.coe_toPerm]

@[simp, grind =]
theorem affineDotReflectionPerm_symm (b : P.Base) (j : ι) (m p : ℤ) :
    (affineDotReflectionPerm b j m p).symm = affineDotReflectionPerm b j m p := by
  ext lam
  exact (affineDotReflectionPerm b j m p).symm_apply_eq.mpr
    (affineDotReflection_affineDotReflection b j m p lam).symm

/-- **Affine wall fixed-point characterization**: `affineDotReflection b j m p` fixes `lam` if
and only if `lam` lies on the affine wall `dotCorootEval b j lam = m * p`. -/
@[simp]
theorem affineDotReflection_eq_self_iff (b : P.Base) (j : ι) (m p : ℤ) (lam : M) :
    affineDotReflection b j m p lam = lam ↔ dotCorootEval b j lam = m * p := by
  constructor
  · intro h
    have hc := congrArg (dotCorootEval b j) h
    rw [dotCorootEval_affineDotReflection] at hc
    omega
  · intro h
    rw [affineDotReflection_def, h, sub_self, zero_smul, sub_zero]

/-- The **open bottom `p`-alcove** `C_p = {lam ∈ M | ∀ j, b.IsPos j → 0 < ⟨lam + ρ, α_j^∨⟩ < p}`
of an integral root pairing `P` relative to `b : P.Base`. -/
def bottomPAlcove (b : P.Base) (p : ℕ) : Set M :=
  {lam | ∀ j : ι, b.IsPos j → 0 < dotCorootEval b j lam ∧ dotCorootEval b j lam < (p : ℤ)}

theorem bottomPAlcove_def (b : P.Base) (p : ℕ) :
    bottomPAlcove b p =
      {lam | ∀ j : ι, b.IsPos j → 0 < dotCorootEval b j lam ∧ dotCorootEval b j lam < (p : ℤ)} := by
  rfl

@[grind =]
theorem mem_bottomPAlcove (b : P.Base) (p : ℕ) (lam : M) :
    lam ∈ bottomPAlcove b p ↔
      ∀ j : ι, b.IsPos j → 0 < dotCorootEval b j lam ∧ dotCorootEval b j lam < (p : ℤ) := by
  rfl

/-- The **closed bottom `p`-alcove**
`C̄_p = {lam ∈ M | ∀ j, b.IsPos j → 0 ≤ ⟨lam + ρ, α_j^∨⟩ ≤ p}`. -/
def closedBottomPAlcove (b : P.Base) (p : ℕ) : Set M :=
  {lam | ∀ j : ι, b.IsPos j → 0 ≤ dotCorootEval b j lam ∧ dotCorootEval b j lam ≤ (p : ℤ)}

theorem closedBottomPAlcove_def (b : P.Base) (p : ℕ) :
    closedBottomPAlcove b p =
      {lam | ∀ j : ι, b.IsPos j → 0 ≤ dotCorootEval b j lam ∧ dotCorootEval b j lam ≤ (p : ℤ)} := by
  rfl

@[grind =]
theorem mem_closedBottomPAlcove (b : P.Base) (p : ℕ) (lam : M) :
    lam ∈ closedBottomPAlcove b p ↔
      ∀ j : ι, b.IsPos j → 0 ≤ dotCorootEval b j lam ∧ dotCorootEval b j lam ≤ (p : ℤ) := by
  rfl

/-- The open bottom `p`-alcove is contained in the closed bottom `p`-alcove. -/
theorem bottomPAlcove_subset_closedBottomPAlcove (b : P.Base) (p : ℕ) :
    bottomPAlcove b p ⊆ closedBottomPAlcove b p := by
  exact fun _ h j hj ↦ ⟨(h j hj).1.le, (h j hj).2.le⟩

/-- Every weight in the open bottom `p`-alcove is `p`-restricted. -/
theorem isPRestrictedWeight_of_mem_bottomPAlcove {b : P.Base} {p : ℕ} {lam : M}
    (h : lam ∈ bottomPAlcove b p) :
    IsPRestrictedWeight b p lam := by
  rw [isPRestrictedWeight_iff]
  intro i hi
  obtain ⟨hpos, hlt⟩ := h i (b.isPos_of_mem_support hi)
  rw [dotCorootEval_of_mem_support b hi] at hpos hlt
  omega

/-- The open bottom `p`-alcove is contained in the closed dominant chamber `P.dominantChamber b`. -/
theorem bottomPAlcove_subset_dominantChamber (b : P.Base) (p : ℕ) :
    bottomPAlcove b p ⊆ P.dominantChamber b :=
  fun _ h ↦ (isPRestrictedWeight_of_mem_bottomPAlcove h).mem_dominantChamber

/-- **Wall avoidance on the open bottom `p`-alcove**: no weight in `bottomPAlcove b p` is fixed by
any `p`-dilated affine dot reflection `affineDotReflection b j m p` in a positive root `j`. -/
theorem affineDotReflection_ne_self_of_mem_bottomPAlcove {b : P.Base} {p : ℕ} {lam : M}
    (hlam : lam ∈ bottomPAlcove b p) {j : ι} (hj : b.IsPos j) (m : ℤ) :
    affineDotReflection b j m p lam ≠ lam := by
  rw [ne_eq, affineDotReflection_eq_self_iff]
  obtain ⟨h0, hlt⟩ := hlam j hj
  intro heq
  rcases le_or_gt m 0 with hm | hm
  · have hmp : m * (p : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm (Nat.cast_nonneg p)
    omega
  · have hm1 : 1 ≤ m := hm
    have hmp : (p : ℤ) ≤ m * (p : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg p) hm1
    omega

/-- For a finite reduced root pairing, the zero weight `0 : M` lies in `bottomPAlcove b p` if and
only if every positive coroot has height strictly less than `p`. -/
theorem zero_mem_bottomPAlcove_iff [Finite ι] [P.IsReduced] (b : P.Base) (p : ℕ) :
    (0 : M) ∈ bottomPAlcove b p ↔ ∀ j : ι, b.IsPos j → b.flip.height j < (p : ℤ) := by
  have := P.flip_isReduced
  rw [mem_bottomPAlcove]
  refine forall₂_congr fun j hj ↦ ?_
  rw [dotCorootEval_zero]
  have hpos_flip : b.flip.IsPos j := (isPos_flip_iff P b j).mpr hj
  have h1 : 1 ≤ b.flip.height j :=
    TauCeti.one_le_height_of_mem_posRoots P.flip b.flip ((TauCeti.mem_posRoots _ _ _).mpr hpos_flip)
  omega

/-- **Sharp zero-weight bottom `p`-alcove criterion**: for a finite reduced integral root pairing
with nonempty root index set `ι`, the zero weight `0 : M` belongs to `bottomPAlcove b p` if and
only if `b.flip.height b.flip.highestRoot + 1 ≤ p`. When `P` is irreducible,
`b.flip.height b.flip.highestRoot + 1` is the **Coxeter number** `h` (maximal coroot height plus
one), as distinct from the dual Coxeter number
`b.dualCoxeterNumber = b.flip.height b.highestRoot + 1` on non-simply-laced types. -/
theorem zero_mem_bottomPAlcove_iff_highestCoroot_le [Finite ι] [Nonempty ι]
    [P.IsReduced] (b : P.Base) (p : ℕ) :
    (0 : M) ∈ bottomPAlcove b p ↔ b.flip.height b.flip.highestRoot + 1 ≤ (p : ℤ) := by
  have := P.flip_isReduced
  rw [zero_mem_bottomPAlcove_iff]
  constructor
  · intro h
    have hpos : b.IsPos b.flip.highestRoot :=
      (isPos_flip_iff P b b.flip.highestRoot).mp b.flip.isPos_highestRoot
    have hlt := h b.flip.highestRoot hpos
    omega
  · intro hp j _
    have hle : b.flip.height j ≤ b.flip.height b.flip.highestRoot :=
      b.flip.height_le_height_highestRoot j
    omega

/-- Necessary dual-Coxeter bound: if `0 ∈ bottomPAlcove b p` and `ι` is nonempty, then the dual
Coxeter number satisfies `b.dualCoxeterNumber ≤ p`. On non-simply-laced irreducible root systems
(such as `B₂`/`C₂`), `h^∨ < h` and the sharp equivalence requires the Coxeter bound
`b.flip.height b.flip.highestRoot + 1 ≤ p` in
`zero_mem_bottomPAlcove_iff_highestCoroot_le`. -/
theorem dualCoxeterNumber_le_of_zero_mem_bottomPAlcove [Finite ι] [Nonempty ι] (b : P.Base)
    {p : ℕ} (h0 : (0 : M) ∈ bottomPAlcove b p) :
    b.dualCoxeterNumber ≤ (p : ℤ) := by
  have hθ := (h0 b.highestRoot b.isPos_highestRoot).2
  rw [dotCorootEval_highestRoot, map_zero, zero_add] at hθ
  omega

/-- When `b.highestRoot` also has maximal coroot height among positive roots (for instance in
simply laced root systems, where `h = h^∨`), `0 ∈ bottomPAlcove b p` holds if and only if
`b.dualCoxeterNumber ≤ p`. -/
theorem zero_mem_bottomPAlcove_iff_dualCoxeterNumber_le [Finite ι] [Nonempty ι] [P.IsReduced]
    (b : P.Base) (hmax : ∀ j : ι, b.IsPos j → b.flip.height j ≤ b.flip.height b.highestRoot)
    (p : ℕ) :
    (0 : M) ∈ bottomPAlcove b p ↔ b.dualCoxeterNumber ≤ (p : ℤ) := by
  refine ⟨dualCoxeterNumber_le_of_zero_mem_bottomPAlcove b, fun hp ↦ ?_⟩
  rw [zero_mem_bottomPAlcove_iff]
  intro j hj
  have hle := hmax j hj
  rw [b.dualCoxeterNumber_def] at hp
  omega

/-- On any `(p, r)`-Steinberg weight `σ`, `dotCorootEval b i σ = p ^ r` for every simple root
`i ∈ b.support`. -/
theorem dotCorootEval_of_isSteinbergWeight {b : P.Base} {p r : ℕ} {σ : M}
    (hσ : IsSteinbergWeight b p r σ) {i : ι} (hi : i ∈ b.support) :
    dotCorootEval b i σ = (p ^ r : ℤ) := by
  rw [dotCorootEval_of_mem_support b hi, hσ i hi, sub_add_cancel]

/-- Every `(p, r)`-Steinberg weight `σ` is fixed by the upper simple affine wall reflection
`affineDotReflection b i 1 (p ^ r)` for `i ∈ b.support`. -/
theorem affineDotReflection_one_pow_of_isSteinbergWeight {b : P.Base} {p r : ℕ} {σ : M}
    (hσ : IsSteinbergWeight b p r σ) {i : ι} (hi : i ∈ b.support) :
    affineDotReflection b i 1 (p ^ r : ℤ) σ = σ := by
  rw [affineDotReflection_eq_self_iff, one_mul]
  exact dotCorootEval_of_isSteinbergWeight hσ hi

/-- Any `(p, r)`-Steinberg weight `σ` lies outside `bottomPAlcove b (p ^ r)` whenever
`b.support.Nonempty`. -/
theorem notMem_bottomPAlcove_pow_of_isSteinbergWeight {b : P.Base} {p r : ℕ} {σ : M}
    (hσ : IsSteinbergWeight b p r σ) (hne : b.support.Nonempty) :
    σ ∉ bottomPAlcove b (p ^ r) := by
  intro hmem
  obtain ⟨i, hi⟩ := hne
  have hlt := (hmem i (b.isPos_of_mem_support hi)).2
  rw [dotCorootEval_of_isSteinbergWeight hσ hi] at hlt
  have hcast : ((p ^ r : ℕ) : ℤ) = (p : ℤ) ^ r := Nat.cast_pow p r
  omega

/-- **Steinberg wall exclusion**: any first Steinberg weight `σ` satisfying
`IsSteinbergWeight b p 1 σ` lies outside `bottomPAlcove b p` whenever `b.support` is nonempty,
because `⟨σ + ρ, α_i^∨⟩ = p` lies on the upper affine wall for every `i ∈ b.support`. -/
theorem notMem_bottomPAlcove_of_isSteinbergWeight_one {b : P.Base} {p : ℕ} {σ : M}
    (hσ : IsSteinbergWeight b p 1 σ) (hne : b.support.Nonempty) :
    σ ∉ bottomPAlcove b p := by
  intro hmem
  obtain ⟨i, hi⟩ := hne
  have hlt := (hmem i (b.isPos_of_mem_support hi)).2
  have hval := hσ i hi
  rw [pow_one] at hval
  rw [dotCorootEval_of_mem_support b hi, hval] at hlt
  omega

end AffineAlcove

/-! ### Rank-`1` `SL₂` specializations via `pglTwoRootPairing.flip` -/

section SLTwoWitness

/-- Simply connected rank-`1` `SL₂` integral root pairing `pglTwoRootPairing.flip` on `ℤ`, whose
roots are `±2` and coroots are `±1`. -/
abbrev slTwoRootPairing : RootPairing Bool ℤ ℤ ℤ :=
  pglTwoRootPairing.flip

/-- Canonical simple-root base `{true}` of `slTwoRootPairing`, dual to `pglTwoBase`. -/
noncomputable abbrev slTwoBase : slTwoRootPairing.Base :=
  pglTwoBase.flip

/-- Explicit coroot evaluation on `SL₂`: `⟨k, α_i^∨⟩ = ±k`. -/
@[grind =]
theorem slTwoRootPairing_coroot'_apply (i : Bool) (k : ℤ) :
    slTwoRootPairing.coroot' i k = (if i then 1 else -1) * k := by
  change pglTwoRootPairing.toLinearMap (pglTwoRootPairing.root i) k = _
  rw [pglTwoRootPairing_toLinearMap, pglTwoRootPairing_root]
  simp

/-- A root index `j : Bool` of `slTwoRootPairing` is positive for `slTwoBase` iff `j = true`. -/
@[grind =]
theorem slTwoBase_isPos_iff (j : Bool) : slTwoBase.IsPos j ↔ j = true := by
  have := pglTwoRootPairing.flip_isReduced
  constructor
  · intro hj
    cases j
    · exfalso
      have h1 : 1 ≤ slTwoBase.height false :=
        TauCeti.one_le_height_of_mem_posRoots slTwoRootPairing slTwoBase
          ((TauCeti.mem_posRoots _ _ _).mpr hj)
      have ht : slTwoBase.height true = 1 :=
        slTwoBase.height_one_of_mem_support (by simp [slTwoBase])
      let := slTwoRootPairing.indexNeg
      have hneg : (-true : Bool) = false := by
        apply slTwoRootPairing.coroot.injective
        rw [RootPairing.indexNeg_neg, RootPairing.coroot_reflectionPerm,
          slTwoRootPairing.coreflection_apply_self]
        change -pglTwoRootPairing.root true = pglTwoRootPairing.root false
        simp
      have hf : slTwoBase.height false = -1 := by
        have h := slTwoBase.height_reflectionPerm_self true
        rw [hneg, ht] at h
        exact h
      omega
    · rfl
  · rintro rfl
    exact slTwoBase.isPos_of_mem_support (by simp [slTwoBase])

/-- On `SL₂`, `dotCorootEval slTwoBase true k = k + 1`. -/
@[grind =]
theorem slTwoBase_dotCorootEval_true (k : ℤ) :
    dotCorootEval slTwoBase true k = k + 1 := by
  have hsup : true ∈ slTwoBase.support := by simp [slTwoBase]
  rw [dotCorootEval_of_mem_support slTwoBase hsup, slTwoRootPairing_coroot'_apply]
  simp

/-- On `SL₂` (`pglTwoRootPairing.flip` with `pglTwoBase.flip`), the open bottom `p`-alcove equals
`{k : ℤ | 0 ≤ k ∧ k < (p : ℤ) - 1}`. -/
theorem slTwo_bottomPAlcove_eq (p : ℕ) :
    bottomPAlcove slTwoBase p = {k : ℤ | 0 ≤ k ∧ k < (p : ℤ) - 1} := by
  ext k
  rw [mem_bottomPAlcove]
  simp only [slTwoBase_isPos_iff, forall_eq, slTwoBase_dotCorootEval_true, Set.mem_ofPred_eq]
  omega

/-- On `SL₂`, the closed bottom `p`-alcove equals `{k : ℤ | -1 ≤ k ∧ k ≤ (p : ℤ) - 1}`. -/
theorem slTwo_closedBottomPAlcove_eq (p : ℕ) :
    closedBottomPAlcove slTwoBase p = {k : ℤ | -1 ≤ k ∧ k ≤ (p : ℤ) - 1} := by
  ext k
  rw [mem_closedBottomPAlcove]
  simp only [slTwoBase_isPos_iff, forall_eq, slTwoBase_dotCorootEval_true, Set.mem_ofPred_eq]
  omega

/-- On `SL₂`, the zero weight `0 : ℤ` belongs to `bottomPAlcove slTwoBase p` iff `2 ≤ p`. -/
@[grind =]
theorem slTwo_zero_mem_bottomPAlcove_iff (p : ℕ) :
    (0 : ℤ) ∈ bottomPAlcove slTwoBase p ↔ 2 ≤ p := by
  rw [slTwo_bottomPAlcove_eq]
  simp only [Set.mem_ofPred_eq, le_refl, true_and]
  omega

/-- Non-vacuous boundary specialization on `SL₂`: for `1 ≤ p`, the Steinberg weight `(p : ℤ) - 1`
lies in `closedBottomPAlcove slTwoBase p \ bottomPAlcove slTwoBase p`. -/
theorem slTwo_steinberg_mem_closed_diff_bottomPAlcove {p : ℕ} (hp : 1 ≤ p) :
    ((p : ℤ) - 1) ∈ closedBottomPAlcove slTwoBase p \ bottomPAlcove slTwoBase p := by
  rw [Set.mem_sdiff, slTwo_closedBottomPAlcove_eq, slTwo_bottomPAlcove_eq]
  simp only [Set.mem_ofPred_eq, le_refl, and_true, lt_self_iff_false, and_false, not_false_eq_true]
  omega

/- Non-vacuity check: on `SL₂` at any `p ≥ 2`, `fun _ ↦ 1` is a dual fundamental weight family,
there exist both a `p`-restricted weight in the open bottom `p`-alcove (`0 : ℤ`) and a
`p`-restricted weight outside it (`(p : ℤ) - 1`), as well as a non-`p`-restricted weight
(`(p : ℤ)`). -/
example {p : ℕ} (hp : 2 ≤ p) :
    IsDualFundamentalWeights slTwoBase (fun _ ↦ (1 : ℤ)) ∧
      (0 : ℤ) ∈ bottomPAlcove slTwoBase p ∧
      IsPRestrictedWeight slTwoBase p ((p : ℤ) - 1) ∧
      ((p : ℤ) - 1) ∉ bottomPAlcove slTwoBase p ∧
      ¬ IsPRestrictedWeight slTwoBase p (p : ℤ) := by
  refine ⟨?_, (slTwo_zero_mem_bottomPAlcove_iff p).mpr hp, ?_, ?_, ?_⟩
  · refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have hit : i = true := by simpa [slTwoBase] using hi
      subst hit
      rw [slTwoRootPairing_coroot'_apply]
      simp
    · have hit : i = true := by simpa [slTwoBase] using hi
      have hjt : j = true := by simpa [slTwoBase] using hj
      exact absurd (hit.trans hjt.symm) hij
  · rw [isPRestrictedWeight_iff]
    intro i hi
    have hit : i = true := by simpa [slTwoBase] using hi
    subst hit
    rw [slTwoRootPairing_coroot'_apply]
    simp only [↓reduceIte, one_mul]
    omega
  · exact (slTwo_steinberg_mem_closed_diff_bottomPAlcove (by omega)).2
  · rw [isPRestrictedWeight_iff]
    intro hall
    have ht := hall true (by simp [slTwoBase])
    rw [slTwoRootPairing_coroot'_apply] at ht
    simp only [↓reduceIte, one_mul] at ht
    omega

end SLTwoWitness

end PaperLib.RepresentationTheory.ModPGeometricSatake
