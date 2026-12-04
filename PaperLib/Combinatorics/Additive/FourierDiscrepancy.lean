/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Hyperplane Discrepancy, Fourier Uniformity, and Bernoulli Quadratic Anti-Concentration

This module establishes two quantitative Fourier and anti-concentration results in additive
combinatorics unconditionally under standard Lean axioms:

1. **Hyperplane discrepancy and Fourier uniformity in `Fin n → ZMod p`**: for a prime `p`,
   `1 ≤ n`, and a subset `A ⊆ Fin n → ZMod p`, every affine hyperplane
   `W_{r, c} = {x | dotProduct r x = c}` (`r ≠ 0`) has cardinality `p ^ (n - 1)`. Using Mathlib's
   canonical primitive additive character `ZMod.stdAddChar` and the normalized Fourier transform
   `PaperLib.ZMod.normalizedFourier A r = p ^ (-n) * ∑ x ∈ A, ZMod.stdAddChar (-⟨r, x⟩)`:
   - `η`-hyperplane discrepancy (`PaperLib.ZMod.HasHyperplaneDiscrepancy A η`) implies
     `η`-Fourier uniformity (`PaperLib.ZMod.IsFourierUniform A η`),
   - `ε`-Fourier uniformity implies `(p - 1) * ε`-hyperplane discrepancy.
   Universal equidistribution holds for `Finset.univ`, and explicit witnesses in `Fin 2 → ZMod 3`
   separate `Finset.univ` from a single hyperplane.
2. **Bernoulli quadratic-form anti-concentration lower bound**: for every `n : ℕ`, the explicit
   symmetric matrix `PaperLib.Finset.antiConcQuadMatrix n` with all entries in `{-1, 1, 3}` (hence
   all nonzero) satisfies `bernoulliQuadZeroProb (antiConcQuadMatrix n)` equals
   `(n.choose (n / 2) + n.choose (n / 2 + 2)) / 2 ^ n`,
   giving a sequence `err : ℕ → ℝ` tending to `0` such that
   `bernoulliQuadZeroProb (antiConcQuadMatrix n) ≥ (2 - err n) * (n.choose (n / 2) / 2 ^ n)`
   for every `n : ℕ`.

## Main definitions

* `PaperLib.ZMod.hyperplane`: affine hyperplane `{x : Fin n → ZMod p | dotProduct r x = c}`.
* `PaperLib.ZMod.normalizedFourier`: normalized Fourier coefficient of `A ⊆ Fin n → ZMod p` via
  `ZMod.stdAddChar`.
* `PaperLib.ZMod.IsFourierUniform`: `ε`-Fourier uniformity for nonzero frequencies `r ≠ 0`.
* `PaperLib.ZMod.HasHyperplaneDiscrepancy`: `η`-hyperplane discrepancy across all affine
  hyperplanes `W_{r, c}` with `r ≠ 0`.
* `PaperLib.Finset.bernoulliQuadZeroProb`: uniform probability on `{0, 1} ^ n` that a real
  quadratic form vanishes.
* `PaperLib.Finset.antiConcQuadMatrix`: explicit everywhere-nonzero symmetric real matrix attaining
  zero probability `(n.choose (n / 2) + n.choose (n / 2 + 2)) / 2 ^ n`.

## Main results

* `PaperLib.ZMod.card_hyperplane`: every affine hyperplane in `Fin n → ZMod p` (`r ≠ 0`) has
  cardinality `p ^ (n - 1)`.
* `PaperLib.ZMod.HasHyperplaneDiscrepancy.isFourierUniform`,
  `PaperLib.ZMod.IsFourierUniform.hasHyperplaneDiscrepancy`: quantitative equivalence between
  hyperplane discrepancy and Fourier uniformity.
* `PaperLib.ZMod.hasHyperplaneDiscrepancy_univ`, `PaperLib.ZMod.isFourierUniform_univ`,
  `PaperLib.ZMod.exists_isFourierUniform_and_not_fin_two_zmod_three`: universal equidistribution of
  `Finset.univ` and explicit separation on `Fin 2 → ZMod 3`.
* `PaperLib.Finset.bernoulliQuadZeroProb_antiConcQuadMatrix`,
  `PaperLib.Finset.exists_bernoulliQuadZeroProb_ge`: exact zero probability for
  `antiConcQuadMatrix n` and the `(2 - o(1)) * n.choose (n / 2) / 2 ^ n` anti-concentration lower
  bound.

## References

* [T. Tao and V. H. Vu, *Additive Combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Cambridge University Press, Chapters 4 and 7, ISBN 0-521-85386-9, Zbl 1127.11002.

## Tags

additive combinatorics, discrete Fourier analysis, hyperplane discrepancy, anti-concentration,
Littlewood-Offord
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib

namespace ZMod

section HyperplaneAndFourier

private theorem sum_stdAddChar_mul {p : ℕ} [NeZero p] (j : ZMod p) :
    ∑ c : ZMod p, (_root_.ZMod.stdAddChar (N := p) (c * j) : ℂ) =
      if j = 0 then (p : ℂ) else 0 := by
  simpa [_root_.ZMod.card] using AddChar.sum_mulShift j (_root_.ZMod.isPrimitive_stdAddChar p)

private theorem sum_stdAddChar_neg {p : ℕ} [Fact p.Prime] :
    ∑ c : ZMod p, (_root_.ZMod.stdAddChar (N := p) (-c) : ℂ) = 0 := by
  have h := sum_stdAddChar_mul (p := p) (-1 : ZMod p)
  have hne : (-1 : ZMod p) ≠ 0 := by simp
  simpa [hne] using h

/-- The affine hyperplane `{x : Fin n → ZMod p | dotProduct r x = c}` with normal `r` and offset
`c`. -/
@[expose] def hyperplane {p n : ℕ} [NeZero p] (r : Fin n → ZMod p) (c : ZMod p) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter fun x ↦ dotProduct r x = c

/-- Definitional unfolding of `PaperLib.ZMod.hyperplane`. -/
theorem hyperplane_def {p n : ℕ} [NeZero p] (r : Fin n → ZMod p) (c : ZMod p) :
    hyperplane r c = Finset.univ.filter fun x ↦ dotProduct r x = c :=
  rfl

/-- Membership characterization for `PaperLib.ZMod.hyperplane`. -/
@[simp, grind =]
theorem mem_hyperplane_iff {p n : ℕ} [NeZero p] {r : Fin n → ZMod p} {c : ZMod p}
    {x : Fin n → ZMod p} :
    x ∈ hyperplane r c ↔ dotProduct r x = c := by
  simp [hyperplane]

/-- The degenerate hyperplane with normal `0` is `Finset.univ` when `c = 0` and `∅` otherwise. -/
theorem hyperplane_zero {p n : ℕ} [NeZero p] (c : ZMod p) :
    hyperplane (0 : Fin n → ZMod p) c = if c = 0 then Finset.univ else ∅ := by
  ext x
  by_cases hc : c = 0 <;> simp [hc, eq_comm]

/-- Equivalence between an affine hyperplane `W_{r, c}` (`r i₀ ≠ 0`) and functions on the
remaining `n - 1` coordinates. -/
private def hyperplaneEquiv {p n : ℕ} [Fact p.Prime] {r : Fin n → ZMod p} {i₀ : Fin n}
    (hi₀ : r i₀ ≠ 0) (c : ZMod p) :
    hyperplane r c ≃ ({j : Fin n // j ≠ i₀} → ZMod p) where
  toFun x j := x.1 j.1
  invFun y :=
    let v : Fin n → ZMod p := fun j ↦
      if h : j = i₀ then (r i₀)⁻¹ * (c - ∑ k : {k : Fin n // k ≠ i₀}, r k.1 * y k)
      else y ⟨j, h⟩
    ⟨v, by
      rw [mem_hyperplane_iff, dotProduct, ← Finset.add_sum_erase _ _ (mem_univ i₀)]
      have hsum :
          ∑ k ∈ Finset.univ.erase i₀, r k * v k =
            ∑ k : {k : Fin n // k ≠ i₀}, r k.1 * y k := by
        rw [Finset.sum_subtype (Finset.univ.erase i₀)
          (fun _ ↦ mem_erase.trans (and_iff_left (mem_univ _)))]
        refine sum_congr rfl fun k _ ↦ ?_
        simp [v, k.2]
      have hterm : r i₀ * v i₀ = c - ∑ k ∈ Finset.univ.erase i₀, r k * v k := by
        simp only [v, ↓reduceDIte]
        rw [← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, hsum]
      rw [hterm, sub_add_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp only [↓reduceDIte]
      have hdot : dotProduct r x.1 = c := mem_hyperplane_iff.mp x.2
      rw [dotProduct, ← Finset.add_sum_erase _ _ (mem_univ j)] at hdot
      have hsum :
          ∑ k : {k : Fin n // k ≠ j}, r k.1 * x.1 k.1 =
            ∑ k ∈ Finset.univ.erase j, r k * x.1 k :=
        (Finset.sum_subtype (Finset.univ.erase j)
          (fun _ ↦ mem_erase.trans (and_iff_left (mem_univ _)))
          (fun k ↦ r k * x.1 k)).symm
      rw [hsum, (eq_sub_of_add_eq hdot).symm, ← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
    · simp [hj]
  right_inv y := by
    funext ⟨j, hj⟩
    simp [hj]

/-- Every affine hyperplane `W_{r, c}` (`r ≠ 0`) in `Fin n → ZMod p` (`p` prime) has
cardinality `p ^ (n - 1)`. -/
theorem card_hyperplane {p n : ℕ} [Fact p.Prime]
    {r : Fin n → ZMod p} (hr : r ≠ 0) (c : ZMod p) :
    #(hyperplane r c) = p ^ (n - 1) := by
  -- Step 1: Pick a nonzero coordinate of `r`.
  have hex : ∃ i₀ : Fin n, r i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  -- Step 2: Count via the coordinate-projection bijection to `{j : Fin n // j ≠ i₀} → ZMod p`.
  have heq : Fintype.card (hyperplane r c) = Fintype.card ({j : Fin n // j ≠ i₀} → ZMod p) :=
    Fintype.card_congr (hyperplaneEquiv hi₀ c)
  rw [Fintype.card_coe] at heq
  have h1 : Fintype.card {j : Fin n // j = i₀} = 1 := Fintype.card_unique
  rw [heq, Fintype.card_fun, _root_.ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin, h1]

/-- Normalized Fourier coefficient `p ^ (-n) * ∑ x ∈ A, stdAddChar (-(dotProduct r x))` of a subset
`A ⊆ Fin n → ZMod p` at frequency `r`. -/
@[expose] noncomputable def normalizedFourier {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) (r : Fin n → ZMod p) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x ∈ A, _root_.ZMod.stdAddChar (-(dotProduct r x))

/-- Definitional unfolding of `PaperLib.ZMod.normalizedFourier`. -/
theorem normalizedFourier_def {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) (r : Fin n → ZMod p) :
    normalizedFourier A r =
      ((p : ℂ) ^ n)⁻¹ * ∑ x ∈ A, _root_.ZMod.stdAddChar (-(dotProduct r x)) :=
  rfl

/-- Normalized Fourier coefficients of the empty set vanish identically. -/
@[simp]
theorem normalizedFourier_empty {p n : ℕ} [NeZero p] (r : Fin n → ZMod p) :
    normalizedFourier (∅ : Finset (Fin n → ZMod p)) r = 0 := by
  simp [normalizedFourier_def]

/-- The zero-frequency normalized Fourier coefficient equals the density `#A / p ^ n`. -/
@[simp]
theorem normalizedFourier_zero {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) :
    normalizedFourier A (0 : Fin n → ZMod p) = (#A : ℂ) / (p : ℂ) ^ n := by
  simp [normalizedFourier_def, div_eq_mul_inv, mul_comm]

/-- Triangle-inequality bound on the normalized Fourier coefficient of `A`. -/
theorem norm_normalizedFourier_le {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) (r : Fin n → ZMod p) :
    ‖normalizedFourier A r‖ ≤ (#A : ℝ) / (p : ℝ) ^ n := by
  rw [normalizedFourier_def, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ x ∈ A, (_root_.ZMod.stdAddChar (N := p) (-(dotProduct r x)) : ℂ)‖ ≤
      (#A : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp
  rw [div_eq_mul_inv, mul_comm]
  gcongr

/-- A subset `A ⊆ Fin n → ZMod p` is *`ε`-Fourier uniform* if `‖normalizedFourier A r‖ ≤ ε` for
every nonzero frequency `r ≠ 0`. -/
@[expose] def IsFourierUniform {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (ε : ℝ) :
    Prop :=
  ∀ r : Fin n → ZMod p, r ≠ 0 → ‖normalizedFourier A r‖ ≤ ε

/-- Definitional unfolding of `PaperLib.ZMod.IsFourierUniform`. -/
theorem isFourierUniform_def {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (ε : ℝ) :
    IsFourierUniform A ε = (∀ r : Fin n → ZMod p, r ≠ 0 → ‖normalizedFourier A r‖ ≤ ε) :=
  rfl

/-- Logical characterization of `PaperLib.ZMod.IsFourierUniform`. -/
@[grind =]
theorem isFourierUniform_iff {p n : ℕ} [NeZero p] {A : Finset (Fin n → ZMod p)} {ε : ℝ} :
    IsFourierUniform A ε ↔ ∀ r : Fin n → ZMod p, r ≠ 0 → ‖normalizedFourier A r‖ ≤ ε :=
  Iff.rfl

/-- Monotonicity of Fourier uniformity in the tolerance parameter `ε`. -/
theorem IsFourierUniform.mono {p n : ℕ} [NeZero p] {A : Finset (Fin n → ZMod p)} {ε₁ ε₂ : ℝ}
    (h : IsFourierUniform A ε₁) (hle : ε₁ ≤ ε₂) : IsFourierUniform A ε₂ :=
  fun r hr ↦ (h r hr).trans hle

/-- A subset `A ⊆ Fin n → ZMod p` (`p` prime) has *`η`-hyperplane discrepancy* if on every affine
hyperplane `W_{r, c}` (`r ≠ 0`), its relative density deviates from `#A / p ^ n` by at most `η`. -/
@[expose] def HasHyperplaneDiscrepancy {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (η : ℝ) : Prop :=
  ∀ r : Fin n → ZMod p, r ≠ 0 → ∀ c : ZMod p,
    |(#(A ∩ hyperplane r c) : ℝ) / (#(hyperplane r c) : ℝ) - (#A : ℝ) / ((p : ℝ) ^ n)| ≤ η

/-- Definitional unfolding of `PaperLib.ZMod.HasHyperplaneDiscrepancy`. -/
theorem hasHyperplaneDiscrepancy_def {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (η : ℝ) :
    HasHyperplaneDiscrepancy A η =
      (∀ r : Fin n → ZMod p, r ≠ 0 → ∀ c : ZMod p,
        |(#(A ∩ hyperplane r c) : ℝ) / (#(hyperplane r c) : ℝ) - (#A : ℝ) / ((p : ℝ) ^ n)| ≤ η) :=
  rfl

/-- Logical characterization of `PaperLib.ZMod.HasHyperplaneDiscrepancy`. -/
@[grind =]
theorem hasHyperplaneDiscrepancy_iff {p n : ℕ} [Fact p.Prime]
    {A : Finset (Fin n → ZMod p)} {η : ℝ} :
    HasHyperplaneDiscrepancy A η ↔
      ∀ r : Fin n → ZMod p, r ≠ 0 → ∀ c : ZMod p,
        |(#(A ∩ hyperplane r c) : ℝ) / (#(hyperplane r c) : ℝ) - (#A : ℝ) / ((p : ℝ) ^ n)| ≤ η :=
  Iff.rfl

/-- Monotonicity of hyperplane discrepancy in the tolerance parameter `η`. -/
theorem HasHyperplaneDiscrepancy.mono {p n : ℕ} [Fact p.Prime] {A : Finset (Fin n → ZMod p)}
    {η₁ η₂ : ℝ} (h : HasHyperplaneDiscrepancy A η₁) (hle : η₁ ≤ η₂) :
    HasHyperplaneDiscrepancy A η₂ :=
  fun r hr c ↦ (h r hr c).trans hle

private theorem sum_stdAddChar_neg_dotProduct_eq_sum_hyperplane {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) (r : Fin n → ZMod p) :
    ∑ x ∈ A, (_root_.ZMod.stdAddChar (N := p) (-(dotProduct r x)) : ℂ) =
      ∑ c : ZMod p, (#(A ∩ hyperplane r c) : ℂ) * _root_.ZMod.stdAddChar (-c) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ dotProduct r x)
    (t := (Finset.univ : Finset (ZMod p))) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun c _ ↦ ?_
  have hset : A.filter (fun x ↦ dotProduct r x = c) = A ∩ hyperplane r c := by
    ext x
    simp [mem_hyperplane_iff]
  rw [hset]
  calc
    ∑ x ∈ A ∩ hyperplane r c, (_root_.ZMod.stdAddChar (N := p) (-(dotProduct r x)) : ℂ)
      = ∑ _x ∈ A ∩ hyperplane r c, (_root_.ZMod.stdAddChar (N := p) (-c) : ℂ) :=
        sum_congr rfl fun x hx ↦ by rw [mem_hyperplane_iff.mp (mem_inter.mp hx).2]
    _ = (#(A ∩ hyperplane r c) : ℂ) * _root_.ZMod.stdAddChar (-c) := by simp

private theorem normalizedFourier_eq_sum_hyperplane {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (A : Finset (Fin n → ZMod p)) (r : Fin n → ZMod p) :
    normalizedFourier A r =
      ((p : ℂ))⁻¹ * ∑ c : ZMod p,
        (((#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) - (#A : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) *
          _root_.ZMod.stdAddChar (-c) := by
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_pow_eq : (p : ℂ) ^ n = (p : ℂ) * (p : ℂ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [normalizedFourier_def, sum_stdAddChar_neg_dotProduct_eq_sum_hyperplane]
  have hconst :
      ∑ c : ZMod p, ((#A : ℂ) / (p : ℂ) ^ n) * _root_.ZMod.stdAddChar (-c) = 0 := by
    rw [← Finset.mul_sum, sum_stdAddChar_neg, mul_zero]
  have hsub :
      ∑ c : ZMod p,
          (((#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) - (#A : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) *
            _root_.ZMod.stdAddChar (-c) =
        ∑ c : ZMod p, ((#(A ∩ hyperplane r c) : ℂ) / ((p : ℂ) ^ (n - 1))) *
          _root_.ZMod.stdAddChar (-c) := by
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hconst, sub_zero]
  rw [hsub, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [hp_pow_eq]
  field_simp [hp_neC]

/-- **Hyperplane discrepancy implies Fourier uniformity**: if `A ⊆ Fin n → ZMod p` (`p` prime,
`1 ≤ n`) has `η`-hyperplane discrepancy, then `A` is `η`-Fourier uniform. -/
theorem HasHyperplaneDiscrepancy.isFourierUniform {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod p)} {η : ℝ} (hdisc : HasHyperplaneDiscrepancy A η) :
    IsFourierUniform A η := by
  intro r hr
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  -- Step 1: Rewrite `normalizedFourier A r` as an average of hyperplane density deviations.
  rw [normalizedFourier_eq_sum_hyperplane hn A r, norm_mul, norm_inv, Complex.norm_natCast]
  -- Step 2: Apply the triangle inequality over `c : ZMod p`.
  have htri :
      ‖∑ c : ZMod p,
        (((#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) - (#A : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) *
          _root_.ZMod.stdAddChar (-c)‖ ≤ (p : ℝ) * η := by
    calc
      ‖∑ c : ZMod p,
          (((#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) -
              (#A : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) * _root_.ZMod.stdAddChar (-c)‖
        ≤ ∑ c : ZMod p,
            ‖(((#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) -
                (#A : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) * _root_.ZMod.stdAddChar (-c)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _c : ZMod p, η := by
          refine sum_le_sum fun c _ ↦ ?_
          rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hhc := hdisc r hr c
          rw [card_hyperplane hr c] at hhc
          simpa using hhc
      _ = (p : ℝ) * η := by simp [_root_.ZMod.card]
  calc
    ((p : ℝ))⁻¹ * ‖∑ c : ZMod p,
        (((#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) - (#A : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) *
          _root_.ZMod.stdAddChar (-c)‖
      ≤ ((p : ℝ))⁻¹ * ((p : ℝ) * η) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hp_pos.le)
    _ = η := inv_mul_cancel_left₀ hp_pos.ne' η

private theorem card_inter_hyperplane_eq_sum_stdAddChar {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (r : Fin n → ZMod p) (c : ZMod p) :
    (#(A ∩ hyperplane r c) : ℂ) =
      ((p : ℂ))⁻¹ *
        ∑ j : ZMod p, _root_.ZMod.stdAddChar (-(j * c)) *
          ∑ x ∈ A, _root_.ZMod.stdAddChar (j * dotProduct r x) := by
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hinner : ∀ x : Fin n → ZMod p,
      (if dotProduct r x = c then (1 : ℂ) else 0) =
        ((p : ℂ))⁻¹ * ∑ j : ZMod p, _root_.ZMod.stdAddChar (j * (dotProduct r x - c)) := by
    intro x
    rw [sum_stdAddChar_mul (p := p) (dotProduct r x - c)]
    by_cases heq : dotProduct r x = c
    · simp [heq, inv_mul_cancel₀ hp_neC]
    · simp [heq, sub_eq_zero]
  calc
    (#(A ∩ hyperplane r c) : ℂ)
      = ∑ x ∈ A, if dotProduct r x = c then (1 : ℂ) else 0 := by
        rw [← Finset.sum_filter, show A.filter (fun x ↦ dotProduct r x = c) = A ∩ hyperplane r c
          by ext x; simp [mem_hyperplane_iff]]
        simp
    _ = ∑ x ∈ A, ((p : ℂ))⁻¹ *
          ∑ j : ZMod p, _root_.ZMod.stdAddChar (j * (dotProduct r x - c)) :=
        sum_congr rfl fun x _ ↦ hinner x
    _ = ((p : ℂ))⁻¹ *
          ∑ x ∈ A, ∑ j : ZMod p, _root_.ZMod.stdAddChar (j * (dotProduct r x - c)) :=
        (Finset.mul_sum _ _ _).symm
    _ = ((p : ℂ))⁻¹ *
          ∑ j : ZMod p, ∑ x ∈ A, _root_.ZMod.stdAddChar (j * (dotProduct r x - c)) := by
        rw [Finset.sum_comm]
    _ = ((p : ℂ))⁻¹ * ∑ j : ZMod p,
          _root_.ZMod.stdAddChar (-(j * c)) *
            ∑ x ∈ A, _root_.ZMod.stdAddChar (j * dotProduct r x) := by
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring

private theorem hyperplane_density_sub_eq_sum_normalizedFourier {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (A : Finset (Fin n → ZMod p)) (r : Fin n → ZMod p) (c : ZMod p) :
    (((#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) - (#A : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) =
      ∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        _root_.ZMod.stdAddChar (-(j * c)) * normalizedFourier A (-(j • r)) := by
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_pow_eq : (p : ℂ) ^ n = (p : ℂ) * (p : ℂ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  push_cast
  rw [card_inter_hyperplane_eq_sum_stdAddChar]
  have hsplit :=
    (Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
      (f := fun j : ZMod p ↦
        _root_.ZMod.stdAddChar (-(j * c)) *
          ∑ x ∈ A, _root_.ZMod.stdAddChar (j * dotProduct r x))
      (a := (0 : ZMod p)) (mem_univ 0)).symm
  rw [hsplit]
  have hzero_term :
      _root_.ZMod.stdAddChar (-((0 : ZMod p) * c)) *
          ∑ x ∈ A, _root_.ZMod.stdAddChar ((0 : ZMod p) * dotProduct r x) =
        (#A : ℂ) := by
    simp
  have hcancel :
      ((p : ℂ)⁻¹ * (#A : ℂ)) / (p : ℂ) ^ (n - 1) - (#A : ℂ) / (p : ℂ) ^ n = 0 := by
    rw [hp_pow_eq]
    field_simp [hp_neC]
    ring
  have hpull :
      ((p : ℂ)⁻¹ * ∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          _root_.ZMod.stdAddChar (-(j * c)) *
            ∑ x ∈ A, _root_.ZMod.stdAddChar (j * dotProduct r x)) /
          (p : ℂ) ^ (n - 1) =
        ((p : ℂ) ^ n)⁻¹ * ∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          _root_.ZMod.stdAddChar (-(j * c)) *
            ∑ x ∈ A, _root_.ZMod.stdAddChar (j * dotProduct r x) := by
    generalize ∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        _root_.ZMod.stdAddChar (-(j * c)) *
          ∑ x ∈ A, _root_.ZMod.stdAddChar (j * dotProduct r x) = S
    rw [hp_pow_eq]
    field_simp [hp_neC]
  rw [hzero_term, mul_add, add_div, add_sub_assoc, hcancel, add_zero, hpull, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [normalizedFourier_def]
  have hdot_neg : ∀ x : Fin n → ZMod p, -(dotProduct (-(j • r)) x) = j * dotProduct r x := by
    intro x
    simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, mul_assoc]
  simp_rw [hdot_neg]
  ring

/-- **Fourier uniformity implies hyperplane discrepancy**: if `A ⊆ Fin n → ZMod p` (`p` prime,
`1 ≤ n`) is `ε`-Fourier uniform, then `A` has `(p - 1) * ε`-hyperplane discrepancy. -/
theorem IsFourierUniform.hasHyperplaneDiscrepancy {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod p)} {ε : ℝ} (hunif : IsFourierUniform A ε) :
    HasHyperplaneDiscrepancy A (((p : ℝ) - 1) * ε) := by
  intro r hr c
  -- Step 1: Express the hyperplane density deviation as a sum over nonzero Fourier frequencies.
  rw [card_hyperplane hr c, Nat.cast_pow]
  have hnorm :
      |(#(A ∩ hyperplane r c) : ℝ) / ((p : ℝ) ^ (n - 1)) - (#A : ℝ) / ((p : ℝ) ^ n)| =
        ‖∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          _root_.ZMod.stdAddChar (-(j * c)) * normalizedFourier A (-(j • r))‖ := by
    rw [← hyperplane_density_sub_eq_sum_normalizedFourier hn A r c, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm]
  -- Step 2: Apply the triangle inequality across the `p - 1` nonzero frequencies `-(j • r)`.
  calc
    ‖∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        _root_.ZMod.stdAddChar (-(j * c)) * normalizedFourier A (-(j • r))‖
      ≤ ∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ‖_root_.ZMod.stdAddChar (-(j * c)) * normalizedFourier A (-(j • r))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (ZMod p)).erase 0, ε := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj0 : j ≠ 0 := (mem_erase.mp hj).1
        have hfreq : -(j • r) ≠ 0 := by
          intro h0
          apply hr
          have hjr : j • r = 0 := neg_eq_zero.mp h0
          funext i
          exact (mul_eq_zero.mp (congrFun hjr i)).resolve_left hj0
        rw [norm_mul, AddChar.norm_apply, one_mul]
        exact hunif _ hfreq
    _ = ((p : ℝ) - 1) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
          _root_.ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]

/-- The full space `Finset.univ : Finset (Fin n → ZMod p)` (`p` prime) has `0`-hyperplane
discrepancy. -/
theorem hasHyperplaneDiscrepancy_univ {p n : ℕ} [Fact p.Prime] :
    HasHyperplaneDiscrepancy (Finset.univ : Finset (Fin n → ZMod p)) 0 := by
  intro r hr c
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hcard : #(hyperplane r c) = p ^ (n - 1) := card_hyperplane hr c
  have hcard_pos : (0 : ℝ) < (#(hyperplane r c) : ℝ) := by
    rw [hcard]
    exact Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have huniv : (#(Finset.univ : Finset (Fin n → ZMod p)) : ℝ) = (p : ℝ) ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, _root_.ZMod.card, Nat.cast_pow]
  rw [univ_inter, div_self hcard_pos.ne', huniv, div_self (pow_pos hp_pos n).ne', sub_self,
    abs_zero]

/-- The full space `Finset.univ : Finset (Fin n → ZMod p)` (`p` prime) is `0`-Fourier uniform. -/
theorem isFourierUniform_univ {p n : ℕ} [Fact p.Prime] :
    IsFourierUniform (Finset.univ : Finset (Fin n → ZMod p)) 0 := by
  cases n with
  | zero =>
    intro r hr
    exact absurd (Subsingleton.elim r 0) hr
  | succ k =>
    exact (hasHyperplaneDiscrepancy_univ (p := p) (n := k + 1)).isFourierUniform (by omega)

/-- Positive and negative witnesses on `Fin 2 → ZMod 3`: `Finset.univ` has `0`-hyperplane
discrepancy and `0`-Fourier uniformity, whereas the hyperplane `W_{![1, 0], 0}` fails both
`(1 / 2)`-hyperplane discrepancy and `(1 / 4)`-Fourier uniformity. -/
theorem exists_isFourierUniform_and_not_fin_two_zmod_three :
    let U : Finset (Fin 2 → ZMod 3) := Finset.univ
    let H : Finset (Fin 2 → ZMod 3) := hyperplane ![1, 0] 0
    HasHyperplaneDiscrepancy U 0 ∧ IsFourierUniform U 0 ∧
      ¬ HasHyperplaneDiscrepancy H (1 / 2) ∧ ¬ IsFourierUniform H (1 / 4) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  have hU_disc : HasHyperplaneDiscrepancy (Finset.univ : Finset (Fin 2 → ZMod 3)) 0 :=
    hasHyperplaneDiscrepancy_univ
  have hU_unif : IsFourierUniform (Finset.univ : Finset (Fin 2 → ZMod 3)) 0 :=
    isFourierUniform_univ
  have hr_ne : (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  have hH_card : #(hyperplane (![(1 : ZMod 3), 0]) 0) = 3 := by
    simpa using card_hyperplane (p := 3) (n := 2) hr_ne 0
  have hH_not_disc : ¬ HasHyperplaneDiscrepancy (hyperplane (![(1 : ZMod 3), 0]) 0) (1 / 2) := by
    intro hdisc
    have h := hdisc ![(1 : ZMod 3), 0] hr_ne 0
    rw [inter_self, hH_card] at h
    norm_num at h
  have hH_not_unif : ¬ IsFourierUniform (hyperplane (![(1 : ZMod 3), 0]) 0) (1 / 4) := by
    intro hunif
    have h := hunif ![(1 : ZMod 3), 0] hr_ne
    have hval : normalizedFourier (hyperplane (![(1 : ZMod 3), 0]) 0) ![(1 : ZMod 3), 0] =
        (1 / 3 : ℂ) := by
      rw [normalizedFourier_def]
      have hsum : ∑ x ∈ hyperplane (![(1 : ZMod 3), 0]) 0,
          (_root_.ZMod.stdAddChar (N := 3) (-(dotProduct ![(1 : ZMod 3), 0] x)) : ℂ) = (3 : ℂ) := by
        calc
          ∑ x ∈ hyperplane (![(1 : ZMod 3), 0]) 0,
              (_root_.ZMod.stdAddChar (N := 3) (-(dotProduct ![(1 : ZMod 3), 0] x)) : ℂ)
            = ∑ _x ∈ hyperplane (![(1 : ZMod 3), 0]) 0, (1 : ℂ) :=
              sum_congr rfl fun x hx ↦ by
                rw [mem_hyperplane_iff.mp hx, neg_zero, AddChar.map_zero_eq_one]
          _ = (3 : ℂ) := by simp [hH_card]
      rw [hsum]
      norm_num
    rw [hval] at h
    have hnorm : ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) := by norm_num
    rw [hnorm] at h
    norm_num at h
  exact ⟨hU_disc, hU_unif, hH_not_disc, hH_not_unif⟩

end HyperplaneAndFourier

end ZMod

namespace Finset

section BernoulliQuadraticAntiConcentration

/-- The uniform probability on `{0, 1} ^ n` (represented as `Fin n → Bool`) that the quadratic
form `∑ i, ∑ j, c i j * ξ_i * ξ_j` vanishes. -/
@[expose] noncomputable def bernoulliQuadZeroProb {n : ℕ} (c : Fin n → Fin n → ℝ) : ℝ :=
  (#(Finset.univ.filter fun ξ : Fin n → Bool ↦
    ∑ i : Fin n, ∑ j : Fin n,
      c i j * (if ξ i then (1 : ℝ) else 0) * (if ξ j then (1 : ℝ) else 0) = 0) : ℝ) /
    (2 : ℝ) ^ n

/-- Definitional unfolding of `PaperLib.Finset.bernoulliQuadZeroProb`. -/
theorem bernoulliQuadZeroProb_def {n : ℕ} (c : Fin n → Fin n → ℝ) :
    bernoulliQuadZeroProb c =
      (#(Finset.univ.filter fun ξ : Fin n → Bool ↦
        ∑ i : Fin n, ∑ j : Fin n,
          c i j * (if ξ i then (1 : ℝ) else 0) * (if ξ j then (1 : ℝ) else 0) = 0) : ℝ) /
        (2 : ℝ) ^ n :=
  rfl

/-- `PaperLib.Finset.bernoulliQuadZeroProb` is always nonnegative. -/
theorem bernoulliQuadZeroProb_nonneg {n : ℕ} (c : Fin n → Fin n → ℝ) :
    0 ≤ bernoulliQuadZeroProb c := by
  rw [bernoulliQuadZeroProb_def]
  positivity

/-- `PaperLib.Finset.bernoulliQuadZeroProb` is always at most `1`. -/
theorem bernoulliQuadZeroProb_le_one {n : ℕ} (c : Fin n → Fin n → ℝ) :
    bernoulliQuadZeroProb c ≤ 1 := by
  rw [bernoulliQuadZeroProb_def, div_le_one (by positivity)]
  have hle :
      #(Finset.univ.filter fun ξ : Fin n → Bool ↦
          ∑ i : Fin n, ∑ j : Fin n,
            c i j * (if ξ i then (1 : ℝ) else 0) * (if ξ j then (1 : ℝ) else 0) = 0) ≤
        2 ^ n := by
    refine (card_filter_le _ _).trans_eq ?_
    simp [Fintype.card_bool, Fintype.card_fin]
  exact_mod_cast hle

/-- Explicit symmetric real matrix achieving Bernoulli quadratic zero probability
`(n.choose (n / 2) + n.choose (n / 2 + 2)) / 2 ^ n`, with all entries in `{-1, 1, 3}`. -/
@[expose] def antiConcQuadMatrix (n : ℕ) (i j : Fin n) : ℝ :=
  let s : Fin n → ℝ := fun k ↦ if k.val < n / 2 then -1 else 1
  if i = j then 1 - 2 * s i else s i * s j

/-- Definitional unfolding of `PaperLib.Finset.antiConcQuadMatrix`. -/
theorem antiConcQuadMatrix_def (n : ℕ) (i j : Fin n) :
    antiConcQuadMatrix n i j =
      if i = j then 1 - 2 * (if i.val < n / 2 then (-1 : ℝ) else 1)
      else (if i.val < n / 2 then (-1 : ℝ) else 1) * (if j.val < n / 2 then (-1 : ℝ) else 1) :=
  rfl

/-- `PaperLib.Finset.antiConcQuadMatrix n` is symmetric. -/
theorem antiConcQuadMatrix_symm (n : ℕ) (i j : Fin n) :
    antiConcQuadMatrix n i j = antiConcQuadMatrix n j i := by
  rw [antiConcQuadMatrix_def, antiConcQuadMatrix_def]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte, mul_comm]

/-- Diagonal evaluation of `PaperLib.Finset.antiConcQuadMatrix`. -/
@[simp, grind =]
theorem antiConcQuadMatrix_diag (n : ℕ) (i : Fin n) :
    antiConcQuadMatrix n i i = if i.val < n / 2 then 3 else -1 := by
  rw [antiConcQuadMatrix_def]
  simp only [↓reduceIte]
  split_ifs <;> norm_num

/-- Off-diagonal evaluation of `PaperLib.Finset.antiConcQuadMatrix`. -/
theorem antiConcQuadMatrix_of_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    antiConcQuadMatrix n i j =
      (if i.val < n / 2 then (-1 : ℝ) else 1) * (if j.val < n / 2 then (-1 : ℝ) else 1) := by
  rw [antiConcQuadMatrix_def]
  simp only [hij, ↓reduceIte]

/-- Every entry of `PaperLib.Finset.antiConcQuadMatrix n` is nonzero. -/
theorem antiConcQuadMatrix_ne_zero (n : ℕ) (i j : Fin n) :
    antiConcQuadMatrix n i j ≠ 0 := by
  rw [antiConcQuadMatrix_def]
  split_ifs <;> norm_num

/-- Number of Boolean vectors `Fin n → Bool` with Hamming weight `k` equals `n.choose k`. -/
private theorem card_filter_hamming_eq (n k : ℕ) :
    #(Finset.univ.filter fun ξ : Fin n → Bool ↦ #(Finset.univ.filter fun i ↦ ξ i = true) = k) =
      n.choose k := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun ξ ↦ Finset.univ.filter fun i ↦ ξ i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun ξ ↦ by
        funext i
        cases h : ξ i <;> simp [h]
      right_inv := fun s ↦ by
        ext i
        simp }
  have hbij :
      #(Finset.univ.filter fun ξ : Fin n → Bool ↦ #(e ξ) = k) =
        #((Finset.univ : Finset (Fin n)).powersetCard k) := by
    refine Finset.card_bij (fun ξ _ ↦ e ξ) ?_ ?_ ?_
    · intro ξ hξ
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hξ).2⟩
    · intro ξ₁ _ ξ₂ _ h
      exact e.injective h
    · intro s hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [mem_filter, mem_univ, true_and, e.apply_symm_apply]
      exact (mem_powersetCard.mp hs).2
  change #(Finset.univ.filter fun ξ : Fin n → Bool ↦ #(e ξ) = k) = n.choose k
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Factorization of the quadratic form associated to `PaperLib.Finset.antiConcQuadMatrix n` on
Boolean vectors: `Q(ξ) = S(ξ) * (S(ξ) - 2)` where `S(ξ) = ∑ i, s_i * ξ_i`. -/
private theorem quadForm_antiConcQuadMatrix_eq (n : ℕ) (ξ : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n,
        antiConcQuadMatrix n i j * (if ξ i then (1 : ℝ) else 0) * (if ξ j then (1 : ℝ) else 0)) =
      (∑ i : Fin n, (if i.val < n / 2 then (-1 : ℝ) else 1) * (if ξ i then (1 : ℝ) else 0)) *
        ((∑ i : Fin n, (if i.val < n / 2 then (-1 : ℝ) else 1) * (if ξ i then (1 : ℝ) else 0)) -
          2) := by
  let s : Fin n → ℝ := fun k ↦ if k.val < n / 2 then -1 else 1
  let x : Fin n → ℝ := fun i ↦ if ξ i then 1 else 0
  have hx_sq : ∀ i : Fin n, x i * x i = x i := fun i ↦ by cases h : ξ i <;> simp [x, h]
  have hs_sq : ∀ i : Fin n, s i * s i = 1 := fun i ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hsplit : ∀ i j : Fin n,
      antiConcQuadMatrix n i j * x i * x j =
        (s i * x i) * (s j * x j) + if i = j then (-2) * (s i * x i) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [antiConcQuadMatrix_def]
      simp only [↓reduceIte]
      have h1 : s i * s i = 1 := hs_sq i
      have h2 : x i * x i = x i := hx_sq i
      change (1 - 2 * s i) * x i * x i = (s i * x i) * (s i * x i) + (-2) * (s i * x i)
      calc
        (1 - 2 * s i) * x i * x i = (1 - 2 * s i) * (x i * x i) := by ring
        _ = (1 - 2 * s i) * x i := by rw [h2]
        _ = (s i * s i) * (x i * x i) + (-2) * (s i * x i) := by rw [h1, h2]; ring
        _ = (s i * x i) * (s i * x i) + (-2) * (s i * x i) := by ring
    · rw [antiConcQuadMatrix_of_ne n hij]
      simp only [hij, ↓reduceIte, add_zero]
      change (s i * s j) * x i * x j = (s i * x i) * (s j * x j)
      ring
  change (∑ i : Fin n, ∑ j : Fin n, antiConcQuadMatrix n i j * x i * x j) =
    (∑ i : Fin n, s i * x i) * ((∑ i : Fin n, s i * x i) - 2)
  calc
    ∑ i : Fin n, ∑ j : Fin n, antiConcQuadMatrix n i j * x i * x j
      = ∑ i : Fin n, ∑ j : Fin n,
          ((s i * x i) * (s j * x j) + if i = j then (-2) * (s i * x i) else 0) :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n, (s i * x i) * (s j * x j)) +
          ∑ i : Fin n, ∑ j : Fin n, (if i = j then (-2) * (s i * x i) else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin n, s i * x i) * (∑ j : Fin n, s j * x j) +
          (-2) * ∑ i : Fin n, s i * x i := by
        congr 1
        · rw [Finset.sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
        · rw [Finset.mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          simp
    _ = (∑ i : Fin n, s i * x i) * ((∑ i : Fin n, s i * x i) - 2) := by ring

/-- Signed linear sum identity: flipping the first `n / 2` coordinates expresses `∑ i, s_i * ξ_i`
as the shifted Hamming weight `|τ(ξ)| - ⌊n / 2⌋`. -/
private theorem sum_sign_bool_eq_hamming (n : ℕ) (ξ : Fin n → Bool) :
    (∑ i : Fin n, (if i.val < n / 2 then (-1 : ℝ) else 1) * (if ξ i then (1 : ℝ) else 0)) =
      (#(Finset.univ.filter fun i : Fin n ↦
        (if i.val < n / 2 then !(ξ i) else ξ i) = true) : ℝ) - (n / 2 : ℕ) := by
  have hterm : ∀ i : Fin n,
      (if i.val < n / 2 then (-1 : ℝ) else 1) * (if ξ i then (1 : ℝ) else 0) =
        (if (if i.val < n / 2 then !(ξ i) else ξ i) = true then (1 : ℝ) else 0) -
          (if i.val < n / 2 then (1 : ℝ) else 0) := by
    intro i
    by_cases hlt : i.val < n / 2 <;> cases ξ i <;> simp [hlt]
  have hcard_lt : #(Finset.univ.filter fun i : Fin n ↦ i.val < n / 2) = n / 2 := by
    have hle : n / 2 ≤ n := Nat.div_le_self n 2
    have hbij :
        #(Finset.univ.filter fun i : Fin n ↦ i.val < n / 2) = #(Finset.range (n / 2)) := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        have hm_lt : m < n / 2 := mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm_lt hle⟩, mem_filter.mpr ⟨mem_univ _, hm_lt⟩, rfl⟩
    rw [hbij, card_range]
  calc
    ∑ i : Fin n, (if i.val < n / 2 then (-1 : ℝ) else 1) * (if ξ i then (1 : ℝ) else 0)
      = ∑ i : Fin n,
          ((if (if i.val < n / 2 then !(ξ i) else ξ i) = true then (1 : ℝ) else 0) -
            (if i.val < n / 2 then (1 : ℝ) else 0)) :=
        sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin n, if (if i.val < n / 2 then !(ξ i) else ξ i) = true then (1 : ℝ) else 0) -
          ∑ i : Fin n, if i.val < n / 2 then (1 : ℝ) else 0 := Finset.sum_sub_distrib _ _
    _ = (#(Finset.univ.filter fun i : Fin n ↦
          (if i.val < n / 2 then !(ξ i) else ξ i) = true) : ℝ) - (n / 2 : ℕ) := by
        rw [Finset.sum_boole, Finset.sum_boole, hcard_lt]

private def flipPrefixEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun ξ i := if i.val < n / 2 then !(ξ i) else ξ i
  invFun η i := if i.val < n / 2 then !(η i) else η i
  left_inv ξ := by funext i; dsimp only; split_ifs <;> simp
  right_inv η := by funext i; dsimp only; split_ifs <;> simp

private theorem quadForm_antiConcQuadMatrix_eq_zero_iff (n : ℕ) (ξ : Fin n → Bool) :
    (∑ i : Fin n, ∑ j : Fin n,
      antiConcQuadMatrix n i j * (if ξ i then (1 : ℝ) else 0) * (if ξ j then (1 : ℝ) else 0) =
        0) ↔
      #(Finset.univ.filter fun i : Fin n ↦ flipPrefixEquiv n ξ i = true) = n / 2 ∨
        #(Finset.univ.filter fun i : Fin n ↦ flipPrefixEquiv n ξ i = true) = n / 2 + 2 := by
  rw [quadForm_antiConcQuadMatrix_eq n ξ, mul_eq_zero, sub_eq_zero,
    sum_sign_bool_eq_hamming n ξ]
  change ((#(Finset.univ.filter fun i : Fin n ↦ flipPrefixEquiv n ξ i = true) : ℝ) -
        (n / 2 : ℕ) = 0 ∨
      (#(Finset.univ.filter fun i : Fin n ↦ flipPrefixEquiv n ξ i = true) : ℝ) -
        (n / 2 : ℕ) = 2) ↔ _
  constructor
  · rintro (h | h)
    · left
      have :
          (#(Finset.univ.filter fun i : Fin n ↦ flipPrefixEquiv n ξ i = true) : ℝ) =
            (n / 2 : ℕ) := by linarith
      exact_mod_cast this
    · right
      have :
          (#(Finset.univ.filter fun i : Fin n ↦ flipPrefixEquiv n ξ i = true) : ℝ) =
            ((n / 2 + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; push_cast; ring

/-- Exact evaluation of the zero probability for `PaperLib.Finset.antiConcQuadMatrix n`:
`bernoulliQuadZeroProb (antiConcQuadMatrix n)` equals
`(n.choose (n / 2) + n.choose (n / 2 + 2)) / 2 ^ n`. -/
theorem bernoulliQuadZeroProb_antiConcQuadMatrix (n : ℕ) :
    bernoulliQuadZeroProb (antiConcQuadMatrix n) =
      ((n.choose (n / 2) : ℝ) + (n.choose (n / 2 + 2) : ℝ)) / (2 : ℝ) ^ n := by
  rw [bernoulliQuadZeroProb_def]
  congr 1
  let τ := flipPrefixEquiv n
  let S₁ : Finset (Fin n → Bool) :=
    Finset.univ.filter fun η ↦ #(Finset.univ.filter fun i ↦ η i = true) = n / 2
  let S₂ : Finset (Fin n → Bool) :=
    Finset.univ.filter fun η ↦ #(Finset.univ.filter fun i ↦ η i = true) = n / 2 + 2
  -- Step 1: The two target Hamming-weight slices `S₁` and `S₂` are disjoint.
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro η h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  -- Step 2: `flipPrefixEquiv n` identifies zero-form inputs with `S₁ ∪ S₂`.
  have hbij :
      #(Finset.univ.filter fun ξ : Fin n → Bool ↦
          ∑ i : Fin n, ∑ j : Fin n,
            antiConcQuadMatrix n i j * (if ξ i then (1 : ℝ) else 0) *
              (if ξ j then (1 : ℝ) else 0) = 0) =
        #(S₁ ∪ S₂) := by
    refine Finset.card_bij (fun ξ _ ↦ τ ξ) ?_ ?_ ?_
    · intro ξ hξ
      rcases (quadForm_antiConcQuadMatrix_eq_zero_iff n ξ).mp (mem_filter.mp hξ).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · intro ξ₁ _ ξ₂ _ h
      exact τ.injective h
    · intro η hη
      refine ⟨τ.symm η, ?_, τ.apply_symm_apply η⟩
      rw [mem_filter]
      refine ⟨mem_univ _, (quadForm_antiConcQuadMatrix_eq_zero_iff n (τ.symm η)).mpr ?_⟩
      rw [τ.apply_symm_apply]
      rcases mem_union.mp hη with h1 | h2
      · exact Or.inl (mem_filter.mp h1).2
      · exact Or.inr (mem_filter.mp h2).2
  have hcard_eq :
      #(Finset.univ.filter fun ξ : Fin n → Bool ↦
          ∑ i : Fin n, ∑ j : Fin n,
            antiConcQuadMatrix n i j * (if ξ i then (1 : ℝ) else 0) *
              (if ξ j then (1 : ℝ) else 0) = 0) =
        n.choose (n / 2) + n.choose (n / 2 + 2) := by
    rw [hbij, card_union_of_disjoint hdisj, card_filter_hamming_eq, card_filter_hamming_eq]
  rw [hcard_eq, Nat.cast_add]

private theorem centralChoose_ratio_sub_bounds (n : ℕ) (hn : 4 ≤ n) :
    0 ≤ 1 - (n.choose (n / 2 + 2) : ℝ) / (n.choose (n / 2) : ℝ) ∧
      1 - (n.choose (n / 2 + 2) : ℝ) / (n.choose (n / 2) : ℝ) ≤ 8 / ((n : ℝ) + 1) := by
  set m : ℕ := n / 2
  have hm2 : 2 ≤ m := by omega
  have hnm : m ≤ n - m ∧ n - m ≤ m + 1 := by omega
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Step 1: Express `choose n (m + 2) / choose n m` rationally via Pascal's step identity.
  have hstep1 : n.choose (m + 1) * (m + 1) = n.choose m * (n - m) := by
    simpa [mul_comm] using Nat.choose_succ_right_eq n m
  have hstep2 : n.choose (m + 2) * (m + 2) = n.choose (m + 1) * (n - (m + 1)) := by
    simpa [mul_comm] using Nat.choose_succ_right_eq n (m + 1)
  have hprod_nat :
      n.choose (m + 2) * ((m + 1) * (m + 2)) =
        n.choose m * ((n - m) * (n - (m + 1))) := by
    calc
      n.choose (m + 2) * ((m + 1) * (m + 2))
        = (n.choose (m + 2) * (m + 2)) * (m + 1) := by ring
      _ = n.choose (m + 1) * (n - (m + 1)) * (m + 1) := by rw [hstep2]
      _ = (n.choose (m + 1) * (m + 1)) * (n - (m + 1)) := by ring
      _ = n.choose m * (n - m) * (n - (m + 1)) := by rw [hstep1]
      _ = n.choose m * ((n - m) * (n - (m + 1))) := by ring
  have hprodR :
      (n.choose (m + 2) : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
        (n.choose m : ℝ) * (((n - m : ℕ) : ℝ) * ((n - (m + 1) : ℕ) : ℝ)) := by
    exact_mod_cast hprod_nat
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hratio :
      (n.choose (m + 2) : ℝ) / (n.choose m : ℝ) =
        (((n - m : ℕ) : ℝ) * ((n - (m + 1) : ℕ) : ℝ)) /
          (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    rw [div_eq_div_iff hch_pos.ne' (mul_pos hm1_pos hm2_pos).ne']
    linarith [hprodR]
  -- Step 2: Bound the numerator difference between `(m + 1)(m + 2)` and `(n - m)(n - m - 1)`.
  have hnum_le : ((n - m : ℕ) : ℝ) * ((n - (m + 1) : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    have h1 : (n - m : ℕ) ≤ m + 1 := hnm.2
    have h2 : (n - (m + 1) : ℕ) ≤ m + 2 := by omega
    exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
      (Nat.cast_nonneg _) hm1_pos.le
  have hnum_ge : ((m : ℝ) - 1) * (m : ℝ) ≤
      ((n - m : ℕ) : ℝ) * ((n - (m + 1) : ℕ) : ℝ) := by
    have h1 : (m : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast hnm.1
    have h2 : ((m - 1 : ℕ) : ℝ) ≤ ((n - (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show m - 1 ≤ n - (m + 1) by omega)
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hsub] at h2
    rw [mul_comm ((m : ℝ) - 1)]
    exact mul_le_mul h1 h2 (by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm2])
      (Nat.cast_nonneg _)
  have herr_eq :
      1 - (n.choose (m + 2) : ℝ) / (n.choose m : ℝ) =
        (((m : ℝ) + 1) * ((m : ℝ) + 2) -
            ((n - m : ℕ) : ℝ) * ((n - (m + 1) : ℕ) : ℝ)) /
          (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    rw [hratio]
    field_simp [(mul_pos hm1_pos hm2_pos).ne']
  rw [herr_eq]
  refine ⟨div_nonneg (by linarith) (mul_pos hm1_pos hm2_pos).le, ?_⟩
  have hstep_div :
      (((m : ℝ) + 1) * ((m : ℝ) + 2) -
          ((n - m : ℕ) : ℝ) * ((n - (m + 1) : ℕ) : ℝ)) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ 4 / ((m : ℝ) + 2) := by
    rw [div_le_div_iff₀ (mul_pos hm1_pos hm2_pos) hm2_pos]
    nlinarith
  refine hstep_div.trans ?_
  rw [div_le_div_iff₀ hm2_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h2m : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * m + 1 by omega)
  linarith

/-- **Bernoulli quadratic-form anti-concentration lower bound**: there exist a sequence
`err : ℕ → ℝ` tending to `0` and symmetric everywhere-nonzero matrices `c n : Fin n → Fin n → ℝ`
such that for every `n`,
`bernoulliQuadZeroProb (c n) ≥ (2 - err n) * (n.choose (n / 2) / 2 ^ n)`. -/
theorem exists_bernoulliQuadZeroProb_ge :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, ∃ c : Fin n → Fin n → ℝ,
        (∀ i j, c i j = c j i) ∧
        (∀ i j, c i j ≠ 0) ∧
        (2 - err n) * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) ≤ bernoulliQuadZeroProb c := by
  let err : ℕ → ℝ := fun n ↦ 1 - (n.choose (n / 2 + 2) : ℝ) / (n.choose (n / 2) : ℝ)
  refine ⟨err, ?_, fun n ↦
    ⟨antiConcQuadMatrix n, antiConcQuadMatrix_symm n, antiConcQuadMatrix_ne_zero n, ?_⟩⟩
  · -- Step 1: Squeeze `err n` between `0` and `8 / (n + 1)` to conclude `err n → 0`.
    have hupper : Filter.Tendsto (fun n : ℕ ↦ (8 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul (8 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ (centralChoose_ratio_sub_bounds n hn).1⟩)
      (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ (centralChoose_ratio_sub_bounds n hn).2⟩)
  · -- Step 2: Evaluate `bernoulliQuadZeroProb (antiConcQuadMatrix n)` algebraically.
    rw [bernoulliQuadZeroProb_antiConcQuadMatrix]
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [err]
    have hident :
        (2 - (1 - (n.choose (n / 2 + 2) : ℝ) / (n.choose (n / 2) : ℝ))) *
            ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) =
          ((n.choose (n / 2) : ℝ) + (n.choose (n / 2 + 2) : ℝ)) / (2 : ℝ) ^ n := by
      field_simp [hch_pos.ne', h2_pos.ne']
      ring
    exact hident.le

end BernoulliQuadraticAntiConcentration

end Finset

end PaperLib
