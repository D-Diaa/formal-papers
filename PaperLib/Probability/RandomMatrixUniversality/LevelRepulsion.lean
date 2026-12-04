/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Level Repulsion for Deformed GUE and Matrix Ornstein--Uhlenbeck Interpolations

Quantitative near-cubic (`r ^ p` for every `p < 3`) level repulsion and almost-sure spectral
simplicity for deformed GUE matrices `A + τ • gueMat g` (`τ > 0`) and Gaussian-interpolated
Hermitian matrices `√(1 - u) • A + √u • GUE(N)` uniformly over `u ∈ [0, 1]` and Frobenius-bounded
well-separated `A`, under standard Lean axioms:

1. **Codimension-3 parameterization** (`ParamIdx`, `card_paramIdx`, `reconHermMat`,
   `isHermitian_reconHermMat`, `paramMap`, `continuous_paramMap`, `paramMap_lipschitz_cube`,
   `exists_paramMap_eq_of_repeated_eig`): `N² - 3` real coordinates on a maximal-minor pivot.
2. **Deformed GUE level repulsion** (`prob_close_eigAsc_add_smul_gueMat_le_uniform`,
   `prob_close_eigAsc_add_smul_gueMat_le`, `ae_strictMono_eigAsc_add_smul_gueMat`): cube covering
   and Frobenius-tail bounds for `C * r ^ p` (`p < 3`).
3. **Uniform Gaussian-interpolated repulsion**
   (`ae_strictMono_eigAsc_smul_add_smul_gaussianEnsemble`,
   `prob_close_eigAsc_gaussianInterp_le_uniform`): spectral simplicity for `α • A + β • GUE(N)`
   and uniform-in-`u ∈ [0, 1]` level repulsion at rate `C * r ^ p` (`p < 3`).
-/

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set
open TauCeti.Probability (gaussianEnsemble isHermitian_gaussianEnsemble)
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

noncomputable section

namespace PaperLib.Probability

section
open scoped Matrix.Norms.L2Operator

private lemma abs_eigAsc_sub_le_smul_gueMat {N : ℕ} {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (g : Fin N × Fin N → ℝ) (hdiff : M₁ - M₂ = (c : ℂ) • gueMat g) (k : Fin N) :
    |eigAsc M₁ h₁ k - eigAsc M₂ h₂ k| ≤ c * Real.sqrt (beyFrobSq (gueMat g)) := by
  have hle : ‖M₁ - M₂‖ ≤ c * Real.sqrt (beyFrobSq (gueMat g)) := by
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_le_sqrt_frobNormSq (gueMat g)) hc
  exact (abs_eigAsc_sub_le_norm h₁ h₂ k).trans hle

end

/-! ### Section 1: Codimension-3 polynomial parameterization of repeated-eigenvalue matrices -/

section CodimensionThreeParam

/-- Index type for the `N ^ 2 - 3` real parameters reconstructing an `N × N` Hermitian matrix
with a repeated eigenvalue and maximal-minor pivot `(p, q)`. -/
public abbrev ParamIdx (N : ℕ) (p q : Fin N) :=
  Unit ⊕ ({k : Fin N // k ≠ p ∧ k ≠ q} × Fin 4) ⊕
    ({k : Fin N // k ≠ p ∧ k ≠ q} × {k : Fin N // k ≠ p ∧ k ≠ q})

private lemma card_compl_pair {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    Fintype.card {k : Fin N // k ≠ p ∧ k ≠ q} = N - 2 := by
  have h1 : Fintype.card {k : Fin N // k ≠ p ∧ k ≠ q} = ((Finset.univ.erase p).erase q).card := by
    rw [Fintype.card_subtype]; congr 1; ext k; simp [and_comm]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]; omega

/-- Dimension count for the codimension-3 parameterization: `card (ParamIdx N p q) + 3 = N ^ 2`
whenever `p ≠ q`. -/
public theorem card_paramIdx {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    Fintype.card (ParamIdx N p q) + 3 = N ^ 2 := by
  have hN2 : 2 ≤ N := by by_contra hlt; push Not at hlt; exact hpq (Fin.ext (by omega))
  simp only [ParamIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
    card_compl_pair hpq]
  have hsub : (N - 2) + 2 = N := Nat.sub_add_cancel hN2
  zify [hN2]; ring

/-- Auxiliary Hermitian matrix on `S = {k : Fin N // k ≠ p ∧ k ≠ q}` built from real
coordinates. -/
private def subHermMat {N : ℕ} (p q : Fin N)
    (c : {k : Fin N // k ≠ p ∧ k ≠ q} × {k : Fin N // k ≠ p ∧ k ≠ q} → ℝ) :
    Matrix {k : Fin N // k ≠ p ∧ k ≠ q} {k : Fin N // k ≠ p ∧ k ≠ q} ℂ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then (c (i, j) : ℂ)
    else if i.1 < j.1 then
      ((c (i, j) / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((c (j, i) / Real.sqrt 2 : ℝ) : ℂ)
    else
      ((c (j, i) / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((c (i, j) / Real.sqrt 2 : ℝ) : ℂ)

private lemma subHermMat_conj {N : ℕ} (p q : Fin N)
    (c : {k : Fin N // k ≠ p ∧ k ≠ q} × {k : Fin N // k ≠ p ∧ k ≠ q} → ℝ)
    (i j : {k : Fin N // k ≠ p ∧ k ≠ q}) :
    conj (subHermMat p q c j i) = subHermMat p q c i j := by
  simp only [subHermMat, Matrix.of_apply]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · simp only [hij.ne', hij.not_gt, hij.ne, hij, ↓reduceIte, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_neg_eq_add]
  · obtain rfl : i = j := Subtype.ext hij
    simp only [↓reduceIte, Complex.conj_ofReal]
  · simp only [hji.ne, hji, hji.ne', hji.not_gt, ↓reduceIte, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_eq_add_neg]

private lemma norm_subHermMat_le {N : ℕ} (p q : Fin N)
    {c : {k : Fin N // k ≠ p ∧ k ≠ q} × {k : Fin N // k ≠ p ∧ k ≠ q} → ℝ}
    {B : ℝ} (hc : ∀ x, |c x| ≤ B) (i j : {k : Fin N // k ≠ p ∧ k ≠ q}) :
    ‖subHermMat p q c i j‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc (i, j))
  simp only [subHermMat, Matrix.of_apply]
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
  have hdiv : ∀ x, ‖((c x / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ B := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < √2)]
    exact (div_le_self (abs_nonneg _) hsq2).trans (hc x)
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hc (i, j)]
  · exact (norm_add_le _ _).trans
      (by rw [norm_mul, Complex.norm_I, one_mul]; linarith [hdiv (i, j), hdiv (j, i)])
  · exact (norm_sub_le _ _).trans
      (by rw [norm_mul, Complex.norm_I, one_mul]; linarith [hdiv (j, i), hdiv (i, j)])

private lemma norm_subHermMat_sub_le {N : ℕ} (p q : Fin N)
    (c₁ c₂ : {k : Fin N // k ≠ p ∧ k ≠ q} × {k : Fin N // k ≠ p ∧ k ≠ q} → ℝ)
    {δ : ℝ} (hdiff : ∀ x, |c₁ x - c₂ x| ≤ δ) (i j : {k : Fin N // k ≠ p ∧ k ≠ q}) :
    ‖subHermMat p q c₁ i j - subHermMat p q c₂ i j‖ ≤ 2 * δ := by
  have hlin : subHermMat p q c₁ i j - subHermMat p q c₂ i j = subHermMat p q (c₁ - c₂) i j := by
    simp only [subHermMat, Matrix.of_apply, Pi.sub_apply]; split_ifs <;> push_cast <;> ring
  rw [hlin]; exact norm_subHermMat_le p q hdiff i j

/-- Reconstruct an `N × N` Hermitian matrix `λ • 1 + A` from `θ : ParamIdx N p q → ℝ` where `A`
vanishes on the normalized 2-plane basis `(w₀, w₁)` pivoted at `(p, q)`. -/
public def reconHermMat {N : ℕ} {p q : Fin N} (θ : ParamIdx N p q → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let lam : ℝ := θ (Sum.inl ())
  let w₀ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ := fun k ↦
    (θ (Sum.inr (Sum.inl (k, 0))) : ℂ) + Complex.I * (θ (Sum.inr (Sum.inl (k, 1))) : ℂ)
  let w₁ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ := fun k ↦
    (θ (Sum.inr (Sum.inl (k, 2))) : ℂ) + Complex.I * (θ (Sum.inr (Sum.inl (k, 3))) : ℂ)
  let A' := subHermMat p q fun x ↦ θ (Sum.inr (Sum.inr x))
  (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    Matrix.of fun i j ↦
      if hi : i = p then
        if hj : j = p then ∑ a, ∑ b, conj (w₀ a) * A' a b * w₀ b
        else if hj' : j = q then ∑ a, ∑ b, conj (w₀ a) * A' a b * w₁ b
        else -(∑ a, conj (w₀ a) * A' a ⟨j, hj, hj'⟩)
      else if hi' : i = q then
        if hj : j = p then ∑ a, ∑ b, conj (w₁ a) * A' a b * w₀ b
        else if hj' : j = q then ∑ a, ∑ b, conj (w₁ a) * A' a b * w₁ b
        else -(∑ a, conj (w₁ a) * A' a ⟨j, hj, hj'⟩)
      else
        if hj : j = p then -(∑ b, A' ⟨i, hi, hi'⟩ b * w₀ b)
        else if hj' : j = q then -(∑ b, A' ⟨i, hi, hi'⟩ b * w₁ b)
        else A' ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩

/-- Every reconstructed matrix `reconHermMat θ` is Hermitian. -/
public theorem isHermitian_reconHermMat {N : ℕ} {p q : Fin N} (θ : ParamIdx N p q → ℝ) :
    (reconHermMat (p := p) (q := q) θ).IsHermitian := by
  let A' := subHermMat p q fun x ↦ θ (Sum.inr (Sum.inr x))
  refine (Matrix.isHermitian_one.smul (Complex.conj_ofReal (θ (Sum.inl ())))).add ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
  have hsum2 : ∀ u v : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ,
      conj (∑ a, ∑ b, conj (u a) * A' a b * v b) = ∑ a, ∑ b, conj (v a) * A' a b * u b := by
    intro u v; simp only [map_sum, map_mul, Complex.conj_conj, A', subHermMat_conj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  split_ifs
  · exact hsum2 _ _
  · exact hsum2 _ _
  · simp only [map_neg, map_sum, map_mul, Complex.conj_conj, subHermMat_conj]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  · exact hsum2 _ _
  · exact hsum2 _ _
  · simp only [map_neg, map_sum, map_mul, Complex.conj_conj, subHermMat_conj]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  · simp only [map_neg, map_sum, map_mul, subHermMat_conj]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  · simp only [map_neg, map_sum, map_mul, subHermMat_conj]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  · exact subHermMat_conj p q _ _ _

/-- Real GUE coordinate map `Φ_{p, q} : (ParamIdx N p q → ℝ) → (Fin N × Fin N → ℝ)`. -/
public def paramMap {N : ℕ} {p q : Fin N} (θ : ParamIdx N p q → ℝ) : Fin N × Fin N → ℝ :=
  gueCoords (reconHermMat (p := p) (q := q) θ)

/-- Continuity of the codimension-3 coordinate map `paramMap`. -/
@[fun_prop]
public theorem continuous_paramMap {N : ℕ} {p q : Fin N} :
    Continuous (paramMap (N := N) (p := p) (q := q)) := by
  rw [continuous_pi_iff]; intro ⟨i, j⟩
  have hsub : ∀ a b : {k : Fin N // k ≠ p ∧ k ≠ q},
      Continuous fun θ : ParamIdx N p q → ℝ ↦
        subHermMat p q (fun x ↦ θ (Sum.inr (Sum.inr x))) a b := fun a b ↦ by
    simp only [subHermMat, Matrix.of_apply]; split_ifs <;> fun_prop
  have hrec : ∀ u v : Fin N,
      Continuous fun θ : ParamIdx N p q → ℝ ↦ reconHermMat (p := p) (q := q) θ u v := by
    intro u v
    simp only [reconHermMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply]
    refine (by fun_prop : Continuous fun θ : ParamIdx N p q → ℝ ↦
        (θ (Sum.inl ()) : ℂ) * (if u = v then (1 : ℂ) else 0)).add ?_
    have hw0 : ∀ a, Continuous fun θ : ParamIdx N p q → ℝ ↦
        (θ (Sum.inr (Sum.inl (a, 0))) : ℂ) +
          Complex.I * (θ (Sum.inr (Sum.inl (a, 1))) : ℂ) := fun a ↦ by fun_prop
    have hw1 : ∀ a, Continuous fun θ : ParamIdx N p q → ℝ ↦
        (θ (Sum.inr (Sum.inl (a, 2))) : ℂ) +
          Complex.I * (θ (Sum.inr (Sum.inl (a, 3))) : ℂ) := fun a ↦ by fun_prop
    split_ifs <;> fun_prop
  simp only [paramMap, gueCoords_apply]; split_ifs <;> fun_prop

private lemma norm_mul_sub_mul_le {a₁ a₂ b₁ b₂ : ℂ} {M d : ℝ}
    (ha : ‖a₂‖ ≤ M) (hb : ‖b₁‖ ≤ M) (hda : ‖a₁ - a₂‖ ≤ d) (hdb : ‖b₁ - b₂‖ ≤ d) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ 2 * M * d := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have hd : 0 ≤ d := (norm_nonneg _).trans hda
  have hle : ‖(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)‖ ≤ d * M + M * d :=
    (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; gcongr)
  exact (show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring) ▸
    hle.trans_eq (by ring)

private lemma norm_mul3_sub_mul3_le {a₁ a₂ b₁ b₂ c₁ c₂ : ℂ} {M d : ℝ}
    (ha₁ : ‖a₁‖ ≤ M) (hb₁ : ‖b₁‖ ≤ M) (hb₂ : ‖b₂‖ ≤ M) (hc₂ : ‖c₂‖ ≤ M)
    (hda : ‖a₁ - a₂‖ ≤ d) (hdb : ‖b₁ - b₂‖ ≤ d) (hdc : ‖c₁ - c₂‖ ≤ d) :
    ‖a₁ * b₁ * c₁ - a₂ * b₂ * c₂‖ ≤ 3 * M ^ 2 * d := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha₁
  have hd : 0 ≤ d := (norm_nonneg _).trans hda
  have h1 : ‖a₁ * b₁‖ ≤ M ^ 2 := by rw [norm_mul, sq]; exact mul_le_mul ha₁ hb₁ (norm_nonneg _) hM
  have h2 : ‖b₂ * c₂‖ ≤ M ^ 2 := by rw [norm_mul, sq]; exact mul_le_mul hb₂ hc₂ (norm_nonneg _) hM
  have h3 : ‖a₁ * c₂‖ ≤ M ^ 2 := by rw [norm_mul, sq]; exact mul_le_mul ha₁ hc₂ (norm_nonneg _) hM
  have hle : ‖a₁ * b₁ * (c₁ - c₂) + (a₁ * c₂) * (b₁ - b₂) + (a₁ - a₂) * (b₂ * c₂)‖ ≤
      M ^ 2 * d + M ^ 2 * d + d * M ^ 2 := by
    simp only [norm_mul] at h1 h2 h3
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by
      simp only [norm_mul]; gcongr)
  exact (show a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
    a₁ * b₁ * (c₁ - c₂) + (a₁ * c₂) * (b₁ - b₂) + (a₁ - a₂) * (b₂ * c₂) by ring) ▸
    hle.trans_eq (by ring)

/-- Explicit Lipschitz bound for `paramMap` on the cube `[-B, B] ^ (ParamIdx N p q)` (`B ≥ 1`). -/
public theorem paramMap_lipschitz_cube {N : ℕ} {p q : Fin N} {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) {θ₁ θ₂ : ParamIdx N p q → ℝ}
    (h1 : ∀ t, |θ₁ t| ≤ B) (h2 : ∀ t, |θ₂ t| ≤ B) (hd : ∀ t, |θ₁ t - θ₂ t| ≤ δ)
    (idx : Fin N × Fin N) :
    |paramMap (p := p) (q := q) θ₁ idx - paramMap (p := p) (q := q) θ₂ idx| ≤
      (50 * (N : ℝ) ^ 2 * B ^ 2 + 4) * δ := by
  have hcard : (Fintype.card {k : Fin N // k ≠ p ∧ k ≠ q} : ℝ) ≤ N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
  have hw_le : ∀ (θ : ParamIdx N p q → ℝ) (_ : ∀ t, |θ t| ≤ B)
      (k : {k : Fin N // k ≠ p ∧ k ≠ q}) (a b : Fin 4),
      ‖(θ (Sum.inr (Sum.inl (k, a))) : ℂ) + Complex.I * (θ (Sum.inr (Sum.inl (k, b))) : ℂ)‖ ≤
        2 * B := fun θ hθ k a b ↦
    (norm_add_le _ _).trans <| by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hθ (Sum.inr (Sum.inl (k, a))), hθ (Sum.inr (Sum.inl (k, b)))]
  have hw_diff : ∀ (k : {k : Fin N // k ≠ p ∧ k ≠ q}) (a b : Fin 4),
      ‖((θ₁ (Sum.inr (Sum.inl (k, a))) : ℂ) +
          Complex.I * (θ₁ (Sum.inr (Sum.inl (k, b))) : ℂ)) -
        ((θ₂ (Sum.inr (Sum.inl (k, a))) : ℂ) +
          Complex.I * (θ₂ (Sum.inr (Sum.inl (k, b))) : ℂ))‖ ≤ 2 * δ := fun k a b ↦ by
    rw [show ((θ₁ (Sum.inr (Sum.inl (k, a))) : ℂ) +
        Complex.I * (θ₁ (Sum.inr (Sum.inl (k, b))) : ℂ)) -
        ((θ₂ (Sum.inr (Sum.inl (k, a))) : ℂ) +
        Complex.I * (θ₂ (Sum.inr (Sum.inl (k, b))) : ℂ)) =
      ((θ₁ (Sum.inr (Sum.inl (k, a))) - θ₂ (Sum.inr (Sum.inl (k, a))) : ℝ) : ℂ) +
        Complex.I * ((θ₁ (Sum.inr (Sum.inl (k, b))) - θ₂ (Sum.inr (Sum.inl (k, b))) : ℝ) : ℂ)
      by push_cast; ring]
    exact (norm_add_le _ _).trans <| by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hd (Sum.inr (Sum.inl (k, a))), hd (Sum.inr (Sum.inl (k, b)))]
  let A₁' := subHermMat p q fun x ↦ θ₁ (Sum.inr (Sum.inr x))
  let A₂' := subHermMat p q fun x ↦ θ₂ (Sum.inr (Sum.inr x))
  have hA1 : ∀ a b, ‖A₁' a b‖ ≤ 2 * B := fun a b ↦ norm_subHermMat_le p q (fun x ↦ h1 _) a b
  have hA2 : ∀ a b, ‖A₂' a b‖ ≤ 2 * B := fun a b ↦ norm_subHermMat_le p q (fun x ↦ h2 _) a b
  have hAd : ∀ a b, ‖A₁' a b - A₂' a b‖ ≤ 2 * δ :=
    fun a b ↦ norm_subHermMat_sub_le p q _ _ (fun x ↦ hd _) a b
  have hsum2 : ∀ (u₁ u₂ v₁ v₂ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ),
      (∀ k, ‖u₁ k‖ ≤ 2 * B) → (∀ k, ‖u₂ k‖ ≤ 2 * B) →
      (∀ k, ‖v₁ k‖ ≤ 2 * B) → (∀ k, ‖v₂ k‖ ≤ 2 * B) →
      (∀ k, ‖u₁ k - u₂ k‖ ≤ 2 * δ) → (∀ k, ‖v₁ k - v₂ k‖ ≤ 2 * δ) →
      ‖(∑ a, ∑ b, conj (u₁ a) * A₁' a b * v₁ b) - (∑ a, ∑ b, conj (u₂ a) * A₂' a b * v₂ b)‖ ≤
        24 * (N : ℝ) ^ 2 * B ^ 2 * δ := fun u₁ u₂ v₁ v₂ hu₁ _ _ hv₂ hdu hdv ↦ by
    rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖(∑ b, conj (u₁ a) * A₁' a b * v₁ b) - ∑ b, conj (u₂ a) * A₂' a b * v₂ b‖
        ≤ ∑ _a : {k : Fin N // k ≠ p ∧ k ≠ q}, (N : ℝ) * (24 * B ^ 2 * δ) :=
          Finset.sum_le_sum fun a _ ↦ (by
            rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
            calc ∑ b, ‖conj (u₁ a) * A₁' a b * v₁ b - conj (u₂ a) * A₂' a b * v₂ b‖
                ≤ ∑ _b : {k : Fin N // k ≠ p ∧ k ≠ q}, (24 * B ^ 2 * δ) :=
                  Finset.sum_le_sum fun b _ ↦ by
                    have h3 := norm_mul3_sub_mul3_le (M := 2 * B) (d := 2 * δ)
                      (a₁ := conj (u₁ a)) (a₂ := conj (u₂ a)) (b₁ := A₁' a b) (b₂ := A₂' a b)
                      (c₁ := v₁ b) (c₂ := v₂ b) (by simpa using hu₁ a) (hA1 a b) (hA2 a b)
                      (hv₂ b) (by rw [← map_sub, RCLike.norm_conj]; exact hdu a) (hAd a b)
                      (hdv b)
                    linarith
              _ ≤ (N : ℝ) * (24 * B ^ 2 * δ) := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right hcard (by positivity))
      _ ≤ 24 * (N : ℝ) ^ 2 * B ^ 2 * δ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hsum1L : ∀ (u₁ u₂ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ)
      (k : {k : Fin N // k ≠ p ∧ k ≠ q}),
      (∀ a, ‖u₂ a‖ ≤ 2 * B) → (∀ a, ‖u₁ a - u₂ a‖ ≤ 2 * δ) →
      ‖-(∑ a, conj (u₁ a) * A₁' a k) - -(∑ a, conj (u₂ a) * A₂' a k)‖ ≤
        8 * (N : ℝ) * B * δ := fun u₁ u₂ k hu₂ hdu ↦ by
    rw [show -(∑ a, conj (u₁ a) * A₁' a k) - -(∑ a, conj (u₂ a) * A₂' a k) =
      -((∑ a, conj (u₁ a) * A₁' a k) - ∑ a, conj (u₂ a) * A₂' a k) by ring, norm_neg,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖conj (u₁ a) * A₁' a k - conj (u₂ a) * A₂' a k‖
        ≤ ∑ _a : {k : Fin N // k ≠ p ∧ k ≠ q}, (8 * B * δ) := Finset.sum_le_sum fun a _ ↦ by
          have h2 := norm_mul_sub_mul_le (M := 2 * B) (d := 2 * δ) (a₁ := conj (u₁ a))
            (a₂ := conj (u₂ a)) (b₁ := A₁' a k) (b₂ := A₂' a k) (by simpa using hu₂ a)
            (hA1 a k) (by rw [← map_sub, RCLike.norm_conj]; exact hdu a) (hAd a k)
          linarith
      _ ≤ 8 * (N : ℝ) * B * δ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hsum1R : ∀ (v₁ v₂ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ)
      (k : {k : Fin N // k ≠ p ∧ k ≠ q}),
      (∀ b, ‖v₁ b‖ ≤ 2 * B) → (∀ b, ‖v₁ b - v₂ b‖ ≤ 2 * δ) →
      ‖-(∑ b, A₁' k b * v₁ b) - -(∑ b, A₂' k b * v₂ b)‖ ≤
        8 * (N : ℝ) * B * δ := fun v₁ v₂ k hv₁ hdv ↦ by
    rw [show -(∑ b, A₁' k b * v₁ b) - -(∑ b, A₂' k b * v₂ b) =
      -((∑ b, A₁' k b * v₁ b) - ∑ b, A₂' k b * v₂ b) by ring, norm_neg,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖A₁' k b * v₁ b - A₂' k b * v₂ b‖
        ≤ ∑ _b : {k : Fin N // k ≠ p ∧ k ≠ q}, (8 * B * δ) := Finset.sum_le_sum fun b _ ↦ by
          have h2 := norm_mul_sub_mul_le (M := 2 * B) (d := 2 * δ) (a₁ := A₁' k b)
            (a₂ := A₂' k b) (b₁ := v₁ b) (b₂ := v₂ b) (hA2 k b) (hv₁ b) (hAd k b) (hdv b)
          linarith
      _ ≤ 8 * (N : ℝ) * B * δ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hentry : ∀ i j : Fin N,
      ‖reconHermMat (p := p) (q := q) θ₁ i j - reconHermMat (p := p) (q := q) θ₂ i j‖ ≤
        (24 * (N : ℝ) ^ 2 * B ^ 2 + 2) * δ := fun i j ↦ by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Fin.pos i)
    have hNB1 : (1 : ℝ) ≤ (N : ℝ) * B := by nlinarith
    have hNB2 : (N : ℝ) * B ≤ (N : ℝ) ^ 2 * B ^ 2 := by
      rw [show (N : ℝ) ^ 2 * B ^ 2 = ((N : ℝ) * B) ^ 2 by ring]; nlinarith
    have h8_le : 8 * (N : ℝ) * B * δ ≤ 24 * (N : ℝ) ^ 2 * B ^ 2 * δ :=
      mul_le_mul_of_nonneg_right (by linarith : 8 * ((N : ℝ) * B) ≤ 24 * ((N : ℝ) ^ 2 * B ^ 2)) hδ
        |>.trans_eq (by ring) |>.trans_eq' (by ring)
    have hlam : ‖((θ₁ (Sum.inl ()) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j -
        ((θ₂ (Sum.inl ()) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j‖ ≤ δ := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs
      · simp only [mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hd (Sum.inl ())
      · simp [hδ]
    simp only [reconHermMat, Matrix.add_apply, Matrix.of_apply]
    let w₁₀ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ := fun k ↦
      (θ₁ (Sum.inr (Sum.inl (k, 0))) : ℂ) + Complex.I * (θ₁ (Sum.inr (Sum.inl (k, 1))) : ℂ)
    let w₁₁ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ := fun k ↦
      (θ₁ (Sum.inr (Sum.inl (k, 2))) : ℂ) + Complex.I * (θ₁ (Sum.inr (Sum.inl (k, 3))) : ℂ)
    let w₂₀ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ := fun k ↦
      (θ₂ (Sum.inr (Sum.inl (k, 0))) : ℂ) + Complex.I * (θ₂ (Sum.inr (Sum.inl (k, 1))) : ℂ)
    let w₂₁ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ := fun k ↦
      (θ₂ (Sum.inr (Sum.inl (k, 2))) : ℂ) + Complex.I * (θ₂ (Sum.inr (Sum.inl (k, 3))) : ℂ)
    let offDiag (w₀ w₁ : {k : Fin N // k ≠ p ∧ k ≠ q} → ℂ)
        (A' : Matrix {k : Fin N // k ≠ p ∧ k ≠ q} {k : Fin N // k ≠ p ∧ k ≠ q} ℂ) : ℂ :=
      if hi : i = p then
        if hj : j = p then ∑ a, ∑ b, conj (w₀ a) * A' a b * w₀ b
        else if hj' : j = q then ∑ a, ∑ b, conj (w₀ a) * A' a b * w₁ b
        else -(∑ a, conj (w₀ a) * A' a ⟨j, hj, hj'⟩)
      else if hi' : i = q then
        if hj : j = p then ∑ a, ∑ b, conj (w₁ a) * A' a b * w₀ b
        else if hj' : j = q then ∑ a, ∑ b, conj (w₁ a) * A' a b * w₁ b
        else -(∑ a, conj (w₁ a) * A' a ⟨j, hj, hj'⟩)
      else
        if hj : j = p then -(∑ b, A' ⟨i, hi, hi'⟩ b * w₀ b)
        else if hj' : j = q then -(∑ b, A' ⟨i, hi, hi'⟩ b * w₁ b)
        else A' ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
    have hA_diff : ‖offDiag w₁₀ w₁₁ A₁' - offDiag w₂₀ w₂₁ A₂'‖ ≤
        (24 * (N : ℝ) ^ 2 * B ^ 2 + 1) * δ := by
      dsimp only [offDiag]; split_ifs
      · exact (hsum2 w₁₀ w₂₀ w₁₀ w₂₀ (fun k ↦ hw_le θ₁ h1 k 0 1) (fun k ↦ hw_le θ₂ h2 k 0 1)
          (fun k ↦ hw_le θ₁ h1 k 0 1) (fun k ↦ hw_le θ₂ h2 k 0 1)
          (fun k ↦ hw_diff k 0 1) (fun k ↦ hw_diff k 0 1)).trans (by nlinarith)
      · exact (hsum2 w₁₀ w₂₀ w₁₁ w₂₁ (fun k ↦ hw_le θ₁ h1 k 0 1) (fun k ↦ hw_le θ₂ h2 k 0 1)
          (fun k ↦ hw_le θ₁ h1 k 2 3) (fun k ↦ hw_le θ₂ h2 k 2 3)
          (fun k ↦ hw_diff k 0 1) (fun k ↦ hw_diff k 2 3)).trans (by nlinarith)
      · exact (hsum1L w₁₀ w₂₀ _ (fun k ↦ hw_le θ₂ h2 k 0 1) (fun k ↦ hw_diff k 0 1)).trans
          (by linarith)
      · exact (hsum2 w₁₁ w₂₁ w₁₀ w₂₀ (fun k ↦ hw_le θ₁ h1 k 2 3) (fun k ↦ hw_le θ₂ h2 k 2 3)
          (fun k ↦ hw_le θ₁ h1 k 0 1) (fun k ↦ hw_le θ₂ h2 k 0 1)
          (fun k ↦ hw_diff k 2 3) (fun k ↦ hw_diff k 0 1)).trans (by nlinarith)
      · exact (hsum2 w₁₁ w₂₁ w₁₁ w₂₁ (fun k ↦ hw_le θ₁ h1 k 2 3) (fun k ↦ hw_le θ₂ h2 k 2 3)
          (fun k ↦ hw_le θ₁ h1 k 2 3) (fun k ↦ hw_le θ₂ h2 k 2 3)
          (fun k ↦ hw_diff k 2 3) (fun k ↦ hw_diff k 2 3)).trans (by nlinarith)
      · exact (hsum1L w₁₁ w₂₁ _ (fun k ↦ hw_le θ₂ h2 k 2 3) (fun k ↦ hw_diff k 2 3)).trans
          (by linarith)
      · exact (hsum1R w₁₀ w₂₀ _ (fun k ↦ hw_le θ₁ h1 k 0 1) (fun k ↦ hw_diff k 0 1)).trans
          (by linarith)
      · exact (hsum1R w₁₁ w₂₁ _ (fun k ↦ hw_le θ₁ h1 k 2 3) (fun k ↦ hw_diff k 2 3)).trans
          (by linarith)
      · exact (hAd _ _).trans
          (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 24 * (N : ℝ) ^ 2 * B ^ 2 + 1) hδ)
    rw [show (((θ₁ (Sum.inl ()) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j + offDiag w₁₀ w₁₁ A₁') -
        (((θ₂ (Sum.inl ()) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j + offDiag w₂₀ w₂₁ A₂') =
      (((θ₁ (Sum.inl ()) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j -
        ((θ₂ (Sum.inl ()) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j) +
        (offDiag w₁₀ w₁₁ A₁' - offDiag w₂₀ w₂₁ A₂') by ring]
    exact (norm_add_le _ _).trans (by linarith [hlam, hA_diff])
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h50 : 2 * ((24 * (N : ℝ) ^ 2 * B ^ 2 + 2) * δ) ≤ (50 * (N : ℝ) ^ 2 * B ^ 2 + 4) * δ := by
    have hnn : 0 ≤ (N : ℝ) ^ 2 * B ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right
      (by linarith : 2 * (24 * (N : ℝ) ^ 2 * B ^ 2 + 2) ≤ 50 * (N : ℝ) ^ 2 * B ^ 2 + 4) hδ]
  rcases idx with ⟨i, j⟩
  simp only [paramMap, gueCoords_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte, ← mul_sub, ← Complex.sub_re, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact ((mul_le_mul hsq2 (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (hentry i j) (by norm_num))).trans h50
  · simp only [↓reduceIte, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((hentry i i).trans (by
      have : 0 ≤ (24 * (N : ℝ) ^ 2 * B ^ 2 + 2) * δ := by positivity
      linarith))
  · simp only [hji.ne', hji.not_gt, ↓reduceIte, ← mul_sub, ← Complex.sub_im, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact ((mul_le_mul hsq2 (Complex.abs_im_le_norm _) (abs_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (hentry j i) (by norm_num))).trans h50

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_beyFrobSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A‖ ^ 2 = beyFrobSq A := by
  rw [Matrix.frobenius_norm_def, frobNormSq_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- Every Hermitian matrix `H₀` with Frobenius squared norm `‖H₀‖ ^ 2 ≤ 2 * R ^ 2` having two
orthonormal eigenvectors for the same real eigenvalue `λ` (`|λ| ≤ R`) lies in the image of
`paramMap` on the cube `[-B, B] ^ (ParamIdx N p q)` for some distinct pivot pair `(p, q)` with
`B = 4 * √N * R`. -/
public theorem exists_paramMap_eq_of_repeated_eig {N : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℂ}
    (hH₀ : H₀.IsHermitian) {R lam : ℝ} (hR : 1 ≤ R) (hH₀_norm : ‖H₀‖ ^ 2 ≤ 2 * R ^ 2)
    (hlam : |lam| ≤ R) {u₁ u₂ : Fin N → ℂ}
    (hu₁ : ∑ i : Fin N, ‖u₁ i‖ ^ 2 = 1) (hu₂ : ∑ i : Fin N, ‖u₂ i‖ ^ 2 = 1)
    (horth : ∑ i : Fin N, conj (u₁ i) * u₂ i = 0)
    (heig₁ : H₀ *ᵥ u₁ = (lam : ℂ) • u₁) (heig₂ : H₀ *ᵥ u₂ = (lam : ℂ) • u₂) :
    ∃ (p q : Fin N) (_ : p ≠ q) (θ : ParamIdx N p q → ℝ),
      (∀ t, |θ t| ≤ 4 * Real.sqrt N * R) ∧ paramMap (p := p) (q := q) θ = gueCoords H₀ := by
  rw [frobenius_norm_sq_eq_beyFrobSq] at hH₀_norm
  let d : Fin N × Fin N → ℂ := fun pq ↦ u₁ pq.1 * u₂ pq.2 - u₁ pq.2 * u₂ pq.1
  have hsum_d : ∑ pq : Fin N × Fin N, ‖d pq‖ ^ 2 = 2 := by
    have hpt : ∀ i j : Fin N, ‖d (i, j)‖ ^ 2 =
        ‖u₁ i‖ ^ 2 * ‖u₂ j‖ ^ 2 + ‖u₁ j‖ ^ 2 * ‖u₂ i‖ ^ 2 -
          2 * (conj (u₁ i) * u₂ i * (u₁ j * conj (u₂ j))).re := fun i j ↦ by
      have hmul := Complex.normSq_sub (u₁ i * u₂ j) (u₁ j * u₂ i)
      simp only [Complex.normSq_eq_norm_sq, norm_mul, mul_pow] at hmul
      have hre : (u₁ i * u₂ j * conj (u₁ j * u₂ i)).re =
          (conj (u₁ i) * u₂ i * (u₁ j * conj (u₂ j))).re := by
        rw [← Complex.conj_re (conj (u₁ i) * u₂ i * (u₁ j * conj (u₂ j)))]
        simp only [map_mul, Complex.conj_conj]; congr 1; ring
      dsimp only [d]; linarith
    rw [Fintype.sum_prod_type]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hu₁, hu₂, mul_one, one_mul, hu₂]
    have hcross : ∑ i : Fin N, ∑ j : Fin N,
        (conj (u₁ i) * u₂ i * (u₁ j * conj (u₂ j))).re = 0 := by
      have h0 : (∑ i : Fin N, ∑ j : Fin N, conj (u₁ i) * u₂ i * (u₁ j * conj (u₂ j))) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, horth, zero_mul]
      simp_rw [← Complex.re_sum, h0, Complex.zero_re]
    rw [hcross]; ring
  have hne_fin : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_d; norm_num at hsum_d
  obtain ⟨⟨p, q⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun pq ↦ ‖d pq‖) hne_fin
  have hd_pos : 0 < ‖d (p, q)‖ := by
    by_contra hle
    have h0 : ∀ pq : Fin N × Fin N, ‖d pq‖ = 0 := fun pq ↦
      le_antisymm ((hmax pq (Finset.mem_univ pq)).trans (not_lt.mp hle)) (norm_nonneg _)
    have hzero : ∑ pq : Fin N × Fin N, ‖d pq‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun pq _ ↦ by rw [h0 pq, zero_pow two_ne_zero]
    linarith
  have hd_ne : d (p, q) ≠ 0 := norm_pos_iff.mp hd_pos
  have hpq : p ≠ q := fun h ↦ by subst h; simp [d] at hd_ne
  let w₀ : Fin N → ℂ := fun j ↦ d (j, q) / d (p, q)
  let w₁ : Fin N → ℂ := fun j ↦ d (p, j) / d (p, q)
  have hw₀_p : w₀ p = 1 := div_self hd_ne
  have hw₀_q : w₀ q = 0 := by simp [w₀, d]
  have hw₁_p : w₁ p = 0 := by simp [w₁, d]
  have hw₁_q : w₁ q = 1 := div_self hd_ne
  have hw₀_le : ∀ j, ‖w₀ j‖ ≤ 1 := fun j ↦ by
    rw [norm_div, div_le_one hd_pos]; exact hmax (j, q) (Finset.mem_univ _)
  have hw₁_le : ∀ j, ‖w₁ j‖ ≤ 1 := fun j ↦ by
    rw [norm_div, div_le_one hd_pos]; exact hmax (p, j) (Finset.mem_univ _)
  let A : Matrix (Fin N) (Fin N) ℂ := H₀ - (lam : ℂ) • 1
  have hA_herm : A.IsHermitian :=
    hH₀.sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal lam))
  have hAu₁ : A *ᵥ u₁ = 0 := by
    rw [Matrix.sub_mulVec, heig₁, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hAu₂ : A *ᵥ u₂ = 0 := by
    rw [Matrix.sub_mulVec, heig₂, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hAw₀ : A *ᵥ w₀ = 0 := by
    have hcomb : w₀ = (u₂ q / d (p, q)) • u₁ - (u₁ q / d (p, q)) • u₂ := by
      ext j; simp only [w₀, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hAu₁, hAu₂,
      smul_zero, smul_zero, sub_self]
  have hAw₁ : A *ᵥ w₁ = 0 := by
    have hcomb : w₁ = -(u₂ p / d (p, q)) • u₁ + (u₁ p / d (p, q)) • u₂ := by
      ext j; simp only [w₁, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAu₁, hAu₂,
      smul_zero, smul_zero, add_zero]
  let S := {k : Fin N // k ≠ p ∧ k ≠ q}
  have hsum_split : ∀ f : Fin N → ℂ,
      ∑ k : Fin N, f k = f p + f q + ∑ k : S, f k.1 := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
      ← add_assoc]
    congr 1
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        (Finset.mem_erase.mp hk).1⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr
        ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hAp : ∀ i : Fin N, A i p = -(∑ b : S, A i b.1 * w₀ b.1) := fun i ↦ by
    have h0 := congr_fun hAw₀ i
    rw [Matrix.mulVec, dotProduct, hsum_split, hw₀_p, hw₀_q, mul_one, mul_zero, add_zero,
      Pi.zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hAq : ∀ i : Fin N, A i q = -(∑ b : S, A i b.1 * w₁ b.1) := fun i ↦ by
    have h0 := congr_fun hAw₁ i
    rw [Matrix.mulVec, dotProduct, hsum_split, hw₁_p, hw₁_q, mul_zero, mul_one, zero_add,
      Pi.zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hAsym : ∀ i j : Fin N, A i j = conj (A j i) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      (congr_fun (congr_fun hA_herm i) j).symm
  have hp_row : ∀ j : Fin N, A p j = -(∑ a : S, conj (w₀ a.1) * A a.1 j) := fun j ↦ by
    rw [hAsym p j, hAp j, map_neg, map_sum]; congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, ← hAsym a.1 j, mul_comm]
  have hq_row : ∀ j : Fin N, A q j = -(∑ a : S, conj (w₁ a.1) * A a.1 j) := fun j ↦ by
    rw [hAsym q j, hAq j, map_neg, map_sum]; congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, ← hAsym a.1 j, mul_comm]
  let cA : S × S → ℝ := fun x ↦
    if x.1.1 = x.2.1 then (A x.1.1 x.2.1).re
    else if x.1.1 < x.2.1 then Real.sqrt 2 * (A x.1.1 x.2.1).re
    else Real.sqrt 2 * (A x.2.1 x.1.1).im
  have hsubA : ∀ a b : S, subHermMat p q cA a b = A a.1 b.1 := fun a b ↦ by
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [subHermMat, Matrix.of_apply, cA]
    rcases lt_trichotomy a.1 b.1 with hab | hab | hba
    · simp only [hab.ne, hab, hab.ne', hab.not_gt, ↓reduceIte, mul_div_cancel_left₀ _ hsq2]
      rw [mul_comm Complex.I]; exact Complex.re_add_im (A a.1 b.1)
    · simp only [hab, ↓reduceIte]
      have him : (A b.1 b.1).im = 0 := by
        have := congr_arg Complex.im (hAsym b.1 b.1); simp at this; linarith
      exact Complex.ext rfl (by simp [him])
    · simp only [hba.ne', hba.not_gt, hba, hba.ne, ↓reduceIte, mul_div_cancel_left₀ _ hsq2]
      rw [hAsym a.1 b.1]; exact Complex.ext (by simp) (by simp)
  let θ : ParamIdx N p q → ℝ
    | Sum.inl () => lam
    | Sum.inr (Sum.inl (k, idx)) =>
        match idx with
        | 0 => (w₀ k.1).re
        | 1 => (w₀ k.1).im
        | 2 => (w₁ k.1).re
        | 3 => (w₁ k.1).im
    | Sum.inr (Sum.inr x) => cA x
  have hN1 : (1 : ℝ) ≤ Real.sqrt N :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast (Fin.pos p)))
  have hsq2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hA_entry : ∀ i j : Fin N, ‖A i j‖ ≤ 2 * Real.sqrt N * R := fun i j ↦ by
    have hH_ij : ‖H₀ i j‖ ≤ Real.sqrt 2 * R := by
      have hsq : ‖H₀ i j‖ ^ 2 ≤ 2 * R ^ 2 := by
        have h1 : ‖H₀ i j‖ ^ 2 ≤ ∑ b, ‖H₀ i b‖ ^ 2 :=
          Finset.single_le_sum (f := fun b ↦ ‖H₀ i b‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)
        have h2 : ∑ b, ‖H₀ i b‖ ^ 2 ≤ beyFrobSq H₀ :=
          Finset.single_le_sum (f := fun a ↦ ∑ b, ‖H₀ a b‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        linarith
      calc ‖H₀ i j‖ = Real.sqrt (‖H₀ i j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * R := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    have hlam_ij : ‖((lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j‖ ≤ R := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simpa [Complex.norm_real, Real.norm_eq_abs] using hlam
      · simp; linarith
    have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by
      have : 2 ≤ N := by by_contra hlt; push Not at hlt; exact hpq (Fin.ext (by omega))
      exact_mod_cast this
    have hsq2_N : Real.sqrt 2 ≤ Real.sqrt N := Real.sqrt_le_sqrt hN2_r
    calc ‖A i j‖ ≤ ‖H₀ i j‖ + ‖((lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j‖ :=
          norm_sub_le _ _
      _ ≤ Real.sqrt 2 * R + R := add_le_add hH_ij hlam_ij
      _ ≤ 2 * Real.sqrt N * R := by nlinarith
  refine ⟨p, q, hpq, θ, ?_, ?_⟩
  · intro t
    rcases t with ⟨⟩ | ⟨⟨k, idx⟩ | ⟨a, b⟩⟩
    · exact hlam.trans (by nlinarith)
    · fin_cases idx
      · exact ((Complex.abs_re_le_norm (w₀ k.1)).trans (hw₀_le k.1)).trans (by nlinarith)
      · exact ((Complex.abs_im_le_norm (w₀ k.1)).trans (hw₀_le k.1)).trans (by nlinarith)
      · exact ((Complex.abs_re_le_norm (w₁ k.1)).trans (hw₁_le k.1)).trans (by nlinarith)
      · exact ((Complex.abs_im_le_norm (w₁ k.1)).trans (hw₁_le k.1)).trans (by nlinarith)
    · dsimp only [θ, cA]; split_ifs
      · exact ((Complex.abs_re_le_norm _).trans (hA_entry a.1 b.1)).trans (by nlinarith)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact (mul_le_mul hsq2_le ((Complex.abs_re_le_norm _).trans (hA_entry a.1 b.1))
          (abs_nonneg _) (by norm_num)).trans (by linarith)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact (mul_le_mul hsq2_le ((Complex.abs_im_le_norm _).trans (hA_entry b.1 a.1))
          (abs_nonneg _) (by norm_num)).trans (by linarith)
  · simp only [paramMap]; congr 1
    rw [show H₀ = (lam : ℂ) • 1 + A by simp [A]]
    dsimp only [reconHermMat]; congr 1; ext i j; simp only [Matrix.of_apply]
    have hw₀_rec : ∀ k : S,
        (θ (Sum.inr (Sum.inl (k, 0))) : ℂ) + Complex.I * (θ (Sum.inr (Sum.inl (k, 1))) : ℂ) =
          w₀ k.1 := fun k ↦ by
      dsimp only [θ]; rw [mul_comm Complex.I]; exact Complex.re_add_im (w₀ k.1)
    have hw₁_rec : ∀ k : S,
        (θ (Sum.inr (Sum.inl (k, 2))) : ℂ) + Complex.I * (θ (Sum.inr (Sum.inl (k, 3))) : ℂ) =
          w₁ k.1 := fun k ↦ by
      dsimp only [θ]; rw [mul_comm Complex.I]; exact Complex.re_add_im (w₁ k.1)
    have hsubA' : ∀ a b : S,
        subHermMat p q (fun x ↦ θ (Sum.inr (Sum.inr x))) a b = A a.1 b.1 := hsubA
    simp_rw [hw₀_rec, hw₁_rec, hsubA']
    split_ifs with hi hj hj' hi' hj2 hj2' hj3 hj3' <;>
      first
      | (first | rw [hi, hj, hp_row p] | rw [hi, hj', hp_row q] |
          rw [hi', hj2, hq_row p] | rw [hi', hj2', hq_row q]
         first | simp_rw [hAp, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum] |
          simp_rw [hAq, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
         exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
      | (rw [hi]; exact (hp_row j).symm)
      | (rw [hi']; exact (hq_row j).symm)
      | (rw [hj3]; exact (hAp i).symm)
      | (rw [hj3']; exact (hAq i).symm)
      | rfl

end CodimensionThreeParam

/-! ### Section 2: Cube covering and near-cubic level repulsion -/

section DeformedGueLevelRepulsion

private lemma exists_grid_center {B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 1 ≤ M)
    {x : ℝ} (hx : |x| ≤ B) :
    ∃ j : Fin M, |x - (-B + (2 * (j : ℝ) + 1) * (B / M))| ≤ B / M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep : 0 < 2 * B / M := by positivity
  let t : ℝ := (x + B) / (2 * B / M)
  have ht_nn : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp hx).1]) hstep.le
  have h2BM : (M : ℝ) * (2 * B / M) = 2 * B := by field_simp [hM_pos.ne']
  have ht_le : t ≤ M := (div_le_iff₀ hstep).mpr (by linarith [(abs_le.mp hx).2, h2BM])
  have hxb : x + B = t * (2 * B / M) := (div_eq_iff hstep.ne').mp rfl
  by_cases hfl : Nat.floor t < M
  · refine ⟨⟨Nat.floor t, hfl⟩, ?_⟩
    have h1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_nn
    have h2 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hx_eq : x = -B + t * (2 * B / M) := by linarith
    rw [show x - (-B + (2 * (Nat.floor t : ℝ) + 1) * (B / M)) =
      (2 * (t - Nat.floor t) - 1) * (B / M) by rw [hx_eq]; ring,
      abs_mul, abs_of_pos (div_pos hB hM_pos)]
    have habs : |2 * (t - Nat.floor t) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [div_pos hB hM_pos]
  · refine ⟨⟨M - 1, by omega⟩, ?_⟩
    have ht_eq : t = M := le_antisymm ht_le
      ((by exact_mod_cast (not_lt.mp hfl) : (M : ℝ) ≤ Nat.floor t).trans (Nat.floor_le ht_nn))
    have hx_eq : x = B := by rw [ht_eq, h2BM] at hxb; linarith
    rw [hx_eq, show ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 by rw [Nat.cast_sub hM, Nat.cast_one],
      show B - (-B + (2 * ((M : ℝ) - 1) + 1) * (B / M)) = B / M by field_simp [hM_pos.ne']; ring,
      abs_of_pos (div_pos hB hM_pos)]

private lemma pow_one_add_log_mul_rpow_le (k : ℕ) {ε r : ℝ} (hε : 0 < ε)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 + Real.log (1 / r)) ^ k * r ^ ε ≤ ((k : ℝ) / ε + 1) ^ k := by
  by_cases hk : k = 0
  · subst hk; simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, zero_add]
    exact Real.rpow_le_one hr0.le hr1 hε.le
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let y : ℝ := r ^ (-ε / (k : ℝ))
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hr0 _
    have hlog_eq : Real.log (1 / r) = ((k : ℝ) / ε) * Real.log y := by
      rw [one_div, Real.log_inv, Real.log_rpow hr0]; field_simp [hk_pos.ne', hε.ne']
    have hlog_le : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    have h1 : 1 + Real.log (1 / r) ≤ ((k : ℝ) / ε + 1) * y := by
      have hlog_y := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (k : ℝ) / ε)
      have hy_ge : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hk_pos.le)
      linarith
    have hpow : (1 + Real.log (1 / r)) ^ k ≤ ((k : ℝ) / ε + 1) ^ k * y ^ k :=
      (pow_le_pow_left₀ (by linarith [Real.log_nonneg ((one_le_div hr0).mpr hr1)]) h1 k).trans_eq
        (mul_pow _ _ k)
    have hyk : y ^ k * r ^ ε = 1 := by
      dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      rw [show (-ε / (k : ℝ)) * (k : ℝ) + ε = 0 by field_simp [hk_pos.ne']; ring, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr0.le _)).trans_eq
      (by rw [mul_assoc, hyk, mul_one])

private def closeGueEvent {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (τ r : ℝ) : Set (Fin N × Fin N → ℝ) :=
  {g | ∃ a b : Fin N, a < b ∧
    eigAsc (A + (τ : ℂ) • gueMat g)
      (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) b -
    eigAsc (A + (τ : ℂ) • gueMat g)
      (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) a ≤ r}

private def closeGaussianInterpEvent {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (u r : ℝ) : Set (Fin N × Fin N → ℝ) :=
  {g | ∃ a b : Fin N, a < b ∧
    eigAsc (((Real.sqrt (1 - u) : ℝ) : ℂ) • A +
        ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N g)
      ((hA.smul (Complex.conj_ofReal _)).add
        ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _))) b -
    eigAsc (((Real.sqrt (1 - u) : ℝ) : ℂ) • A +
        ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N g)
      ((hA.smul (Complex.conj_ofReal _)).add
        ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _))) a ≤ r}

/-- Bounded Frobenius ball covering bound: for `N ≥ 2`, `τ > 0`, `R ≥ 1`, and `r ∈ (0, 1]`, the
Gaussian probability that `A + τ • gueMat g` has squared Frobenius norm at most `R ^ 2` and two
eigenvalues within `r` is bounded by `C(N) * τ ^ (-(N ^ 2)) * R ^ (3 * (N ^ 2 - 3)) * r ^ 3`. -/
private lemma prob_bounded_close_eigAsc_le {N : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {τ R r : ℝ}
    (hτ : 0 < τ) (hR : 1 ≤ R) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (gaussianMatrixMeasure N).real
      ({g | beyFrobSq (A + (τ : ℂ) • gueMat g) ≤ R ^ 2} ∩ closeGueEvent A hA τ r) ≤
      (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ) ^ (N ^ 2) *
        R ^ (3 * (N ^ 2 - 3)) * r ^ 3 := by
  let B : ℝ := 4 * Real.sqrt N * R
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hsqN_ge : (1 : ℝ) ≤ Real.sqrt N := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hN1)
  have hB1 : 1 ≤ B := by dsimp only [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  let L : ℝ := 50 * (N : ℝ) ^ 2 * B ^ 2 + 4
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let M : ℕ := Nat.ceil (B * L / r) + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hstep : B / M ≤ r / L := by
    rw [div_le_div_iff₀ hM_pos hL_pos]
    have hceil : B * L / r ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    exact ((div_le_iff₀ hr0).mp hceil).trans_eq (mul_comm _ _)
  have hM_le : (M : ℝ) ≤ 12000 * (N : ℝ) ^ 4 * R ^ 3 / r := by
    have hN3R2 : (1 : ℝ) ≤ (N : ℝ) ^ 3 * R ^ 2 :=
      one_mul (1 : ℝ) ▸ mul_le_mul (one_le_pow₀ hN1) (one_le_pow₀ hR) zero_le_one (by positivity)
    have hN4R3 : (1 : ℝ) ≤ (N : ℝ) ^ 4 * R ^ 3 :=
      one_mul (1 : ℝ) ▸ mul_le_mul (one_le_pow₀ hN1) (one_le_pow₀ hR) zero_le_one (by positivity)
    have hBL : B * L ≤ 4000 * (N : ℝ) ^ 4 * R ^ 3 := by
      have hsqN_le : Real.sqrt N ≤ (N : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
      have hB_sq : B ^ 2 = 16 * (N : ℝ) * R ^ 2 := by
        dsimp only [B]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [show B * L = 4 * Real.sqrt N * R * (50 * (N : ℝ) ^ 2 * (16 * (N : ℝ) * R ^ 2) + 4) by
        dsimp only [B, L]; rw [← hB_sq]]
      have hterm1 : 50 * (N : ℝ) ^ 2 * (16 * (N : ℝ) * R ^ 2) + 4 ≤ 804 * (N : ℝ) ^ 3 * R ^ 2 := by
        linarith
      nlinarith [mul_le_mul hsqN_le hterm1 (by positivity) (by positivity)]
    have h1 : (M : ℝ) < B * L / r + 2 := by
      dsimp only [M]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ B * L / r)]
    have h2 : 2 ≤ 8000 * (N : ℝ) ^ 4 * R ^ 3 / r := by rw [le_div_iff₀ hr0]; nlinarith
    have h3 : B * L / r ≤ 4000 * (N : ℝ) ^ 4 * R ^ 3 / r := div_le_div_of_nonneg_right hBL hr0.le
    rw [show 12000 * (N : ℝ) ^ 4 * R ^ 3 / r =
      4000 * (N : ℝ) ^ 4 * R ^ 3 / r + 8000 * (N : ℝ) ^ 4 * R ^ 3 / r by ring]; linarith
  let gA : Fin N × Fin N → ℝ := gueCoords A
  let boxOf {p q : Fin N} (α : ParamIdx N p q → Fin M) : Set (Fin N × Fin N → ℝ) :=
    let θc : ParamIdx N p q → ℝ := fun t ↦ -B + (2 * ((α t : ℕ) : ℝ) + 1) * (B / M)
    let center : Fin N × Fin N → ℝ := fun idx ↦ τ⁻¹ * (paramMap (p := p) (q := q) θc idx - gA idx)
    Set.Icc (fun idx ↦ center idx - 2 * r / τ) (fun idx ↦ center idx + 2 * r / τ)
  let U : Set (Fin N × Fin N → ℝ) :=
    ⋃ (pq : {pq : Fin N × Fin N // pq.1 ≠ pq.2}),
      ⋃ (α : ParamIdx N pq.1.1 pq.1.2 → Fin M), boxOf (p := pq.1.1) (q := pq.1.2) α
  have hsub : ({g | beyFrobSq (A + (τ : ℂ) • gueMat g) ≤ R ^ 2} ∩ closeGueEvent A hA τ r) ⊆ U := by
    rintro g ⟨hF, a, b, hab, hgap⟩
    let H := A + (τ : ℂ) • gueMat g
    have hH_le : beyFrobSq H ≤ R ^ 2 := hF
    have hH : H.IsHermitian := hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))
    obtain ⟨V, hV⟩ := exists_unitary_eq_conj_diagReal_eigAsc hH
    let lam : Fin N → ℝ := eigAsc H hH
    let μ : Fin N → ℝ := fun k ↦ if k = b then lam a else lam k
    let H₀ : Matrix (Fin N) (Fin N) ℂ :=
      (V : Matrix (Fin N) (Fin N) ℂ) * diagReal μ * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ
    have hH₀ : H₀.IsHermitian := bulk_isHerm_conj_unit V (isHermitian_diagReal μ)
    have hfrob_diag : ∀ v : Fin N → ℝ, beyFrobSq (diagReal v) = ∑ k : Fin N, v k ^ 2 := fun v ↦ by
      rw [frobNormSq_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [diagReal_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · intro j _ hji; simp [diagReal_apply, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsum_lam : ∑ k : Fin N, lam k ^ 2 = beyFrobSq H := by
      conv_rhs => rw [hV, frobNormSq_conj_unitary, hfrob_diag]
    have hlam_a : |lam a| ≤ R := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ R), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ a)).trans (by linarith [hH_le, hsum_lam]))
    have hH₀_norm : (open scoped Matrix.Norms.Frobenius in ‖H₀‖ ^ 2) ≤ 2 * R ^ 2 := by
      open scoped Matrix.Norms.Frobenius in
      rw [frobenius_norm_sq_eq_beyFrobSq, frobNormSq_conj_unitary, hfrob_diag]
      have hle : ∑ k : Fin N, μ k ^ 2 ≤ (∑ k : Fin N, lam k ^ 2) + lam a ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ μ k ^ 2) (Finset.mem_univ b),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ lam k ^ 2) (Finset.mem_univ b)]
        have hrest : ∑ k ∈ Finset.univ.erase b, μ k ^ 2 = ∑ k ∈ Finset.univ.erase b, lam k ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by simp [μ, (Finset.mem_erase.mp hk).1]
        rw [hrest]; simp only [μ, ↓reduceIte]; linarith [sq_nonneg (lam b)]
      have hlam_a_sq : lam a ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (lam a)]; exact pow_le_pow_left₀ (abs_nonneg _) hlam_a 2
      linarith [hH_le, hsum_lam]
    have hH_sub_H₀ : beyFrobSq (H - H₀) ≤ r ^ 2 := by
      have hdiff : H - H₀ = (V : Matrix (Fin N) (Fin N) ℂ) *
          diagReal (fun k ↦ lam k - μ k) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
        conv_lhs => rw [hV]
        dsimp only [H₀]; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; simp only [Matrix.sub_apply, diagReal_apply]
        split_ifs with h
        · subst h; push_cast; rfl
        · simp
      rw [hdiff, frobNormSq_conj_unitary, hfrob_diag]
      rw [Finset.sum_eq_single b (fun k _ hkb ↦ by simp [μ, hkb])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp only [μ, ↓reduceIte]
      have hnn : 0 ≤ lam b - lam a := sub_nonneg.mpr (monotone_eigAsc H hH hab.le)
      nlinarith
    let u₁ : Fin N → ℂ := fun i ↦ (V : Matrix (Fin N) (Fin N) ℂ) i a
    let u₂ : Fin N → ℂ := fun i ↦ (V : Matrix (Fin N) (Fin N) ℂ) i b
    have hVu : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (V : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    have hinner : ∀ c d : Fin N,
        ∑ i : Fin N, conj ((V : Matrix (Fin N) (Fin N) ℂ) i c) *
          (V : Matrix (Fin N) (Fin N) ℂ) i d = if c = d then 1 else 0 := fun c d ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def]
        using congr_fun (congr_fun hVu c) d
    have hcol_norm : ∀ c : Fin N, ∑ i : Fin N, ‖(V : Matrix (Fin N) (Fin N) ℂ) i c‖ ^ 2 = 1 := by
      intro c; have h1 := congr_arg Complex.re (hinner c c)
      simp only [↓reduceIte, Complex.one_re, Complex.re_sum] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hV_eig : ∀ c : Fin N,
        H₀ *ᵥ (fun i ↦ (V : Matrix (Fin N) (Fin N) ℂ) i c) =
          (μ c : ℂ) • (fun i ↦ (V : Matrix (Fin N) (Fin N) ℂ) i c) := fun c ↦ by
      ext i; dsimp only [H₀]; rw [Matrix.mulVec, dotProduct, Matrix.mul_assoc]
      have h1 : ∀ j : Fin N,
          ((V : Matrix (Fin N) (Fin N) ℂ) * (diagReal μ * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ)) i j =
            ∑ k : Fin N, (V : Matrix (Fin N) (Fin N) ℂ) i k * (μ k : ℂ) *
              conj ((V : Matrix (Fin N) (Fin N) ℂ) j k) := fun j ↦ by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · simp [diagReal_apply, Matrix.conjTranspose_apply, mul_assoc]
        · intro l _ hlk; simp [diagReal_apply, Ne.symm hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
      have h2 : ∀ k : Fin N,
          ∑ j : Fin N, (V : Matrix (Fin N) (Fin N) ℂ) i k * (μ k : ℂ) *
            conj ((V : Matrix (Fin N) (Fin N) ℂ) j k) * (V : Matrix (Fin N) (Fin N) ℂ) j c =
          (V : Matrix (Fin N) (Fin N) ℂ) i k * (μ k : ℂ) * (if k = c then 1 else 0) := fun k ↦ by
        rw [← hinner k c, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h2]; rw [Finset.sum_eq_single c]
      · simp [Pi.smul_apply, smul_eq_mul, mul_comm]
      · intro k _ hkc; simp [hkc]
      · intro h; exact absurd (Finset.mem_univ c) h
    have heig₁ : H₀ *ᵥ u₁ = (lam a : ℂ) • u₁ := by simpa [μ, hab.ne] using hV_eig a
    have heig₂ : H₀ *ᵥ u₂ = (lam a : ℂ) • u₂ := by simpa [μ] using hV_eig b
    obtain ⟨p, q, hpq, θ, hθ_le, hθ_eq⟩ := exists_paramMap_eq_of_repeated_eig hH₀ hR hH₀_norm
      hlam_a (hcol_norm a) (hcol_norm b) (by simpa [u₁, u₂, hab.ne] using hinner a b) heig₁ heig₂
    choose α hα using fun t : ParamIdx N p q ↦ exists_grid_center hB_pos hM1 (hθ_le t)
    refine Set.mem_iUnion.mpr ⟨⟨(p, q), hpq⟩, Set.mem_iUnion.mpr ⟨α, ?_⟩⟩
    let θc : ParamIdx N p q → ℝ := fun t ↦ -B + (2 * ((α t : ℕ) : ℝ) + 1) * (B / M)
    have hθc_le : ∀ t, |θc t| ≤ B := fun t ↦ by
      have h1 : (0 : ℝ) ≤ (α t : ℕ) := Nat.cast_nonneg _
      have h2 : ((α t : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (α t).isLt
      have hpos : 0 < B / M := div_pos hB_pos hM_pos
      have hM2 : (2 * (M : ℝ)) * (B / M) = 2 * B := by field_simp [hM_pos.ne']
      exact abs_le.mpr ⟨by dsimp only [θc]; nlinarith, by dsimp only [θc]; nlinarith⟩
    have hlip : ∀ idx, |paramMap (p := p) (q := q) θ idx -
        paramMap (p := p) (q := q) θc idx| ≤ r := fun idx ↦
      (paramMap_lipschitz_cube (p := p) (q := q) hB1 (div_pos hB_pos hM_pos).le
        hθ_le hθc_le hα idx).trans (by
          have h1 := mul_le_mul_of_nonneg_left hstep hL_pos.le
          rwa [mul_div_cancel₀ r hL_pos.ne'] at h1)
    have hcoords_H : gueCoords H = gA + τ • g := by
      have hH_eq : H = gueMat (gA + τ • g) := by
        ext i j; conv_lhs => simp only [H]; rw [(gueMat_gueCoords hA).symm]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gueMat_apply,
          Pi.add_apply, Pi.smul_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
        · simp only [↓reduceIte]; push_cast; ring
        · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring
      rw [hH_eq, gueCoords_gueMat]
    have hdiff_H : ∀ idx, |gueCoords H idx - gueCoords H₀ idx| ≤ r := fun idx ↦ by
      have hlin : gueMat (gueCoords H - gueCoords H₀) = H - H₀ := by
        rw [show H - H₀ = gueMat (gueCoords H) - gueMat (gueCoords H₀) from by
          rw [gueMat_gueCoords hH, gueMat_gueCoords hH₀]]
        ext i j; simp only [Matrix.sub_apply, gueMat_apply, Pi.sub_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
        · simp only [↓reduceIte]; push_cast; ring
        · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring
      have hsum : ∑ p : Fin N × Fin N, (gueCoords H p - gueCoords H₀ p) ^ 2 ≤ r ^ 2 := by
        have h1 : beyFrobSq (gueMat (gueCoords H - gueCoords H₀)) ≤ r ^ 2 := by rwa [hlin]
        simpa only [frobNormSq_gueMat, Pi.sub_apply] using h1
      have hsq : (gueCoords H idx - gueCoords H₀ idx) ^ 2 ≤ r ^ 2 :=
        (Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ (gueCoords H p - gueCoords H₀ p) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)).trans hsum
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr0.le]; exact Real.sqrt_le_sqrt hsq
    have hbound : ∀ idx, |gA idx + τ * g idx - paramMap (p := p) (q := q) θc idx| ≤ 2 * r :=
      fun idx ↦ by
        have h1 :=
          abs_sub_le (gueCoords H idx) (gueCoords H₀ idx) (paramMap (p := p) (q := q) θc idx)
        have h2 := hlip idx; rw [hθ_eq] at h2
        have h4 : |gueCoords H idx - paramMap (p := p) (q := q) θc idx| ≤ 2 * r := by
          linarith [hdiff_H idx]
        simpa [hcoords_H] using h4
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
    · have h1 := (abs_le.mp (hbound idx)).1; dsimp only [boxOf]
      rw [show τ⁻¹ * (paramMap (p := p) (q := q) θc idx - gA idx) - 2 * r / τ =
        (paramMap (p := p) (q := q) θc idx - gA idx - 2 * r) / τ by field_simp [hτ.ne'],
        div_le_iff₀ hτ]; linarith
    · have h2 := (abs_le.mp (hbound idx)).2; dsimp only [boxOf]
      rw [show τ⁻¹ * (paramMap (p := p) (q := q) θc idx - gA idx) + 2 * r / τ =
        (paramMap (p := p) (q := q) θc idx - gA idx + 2 * r) / τ by field_simp [hτ.ne'],
        le_div_iff₀ hτ]; linarith
  have hbox_vol : ∀ (pq : {pq : Fin N × Fin N // pq.1 ≠ pq.2})
      (α : ParamIdx N pq.1.1 pq.1.2 → Fin M),
      volume (boxOf (p := pq.1.1) (q := pq.1.2) α) = ENNReal.ofReal ((4 * r / τ) ^ (N ^ 2)) := by
    intro pq α; dsimp only [boxOf]; rw [Real.volume_Icc_pi]
    simp_rw [show ∀ x : ℝ, (x + 2 * r / τ) - (x - 2 * r / τ) = 4 * r / τ from fun _ ↦ by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ 4 * r / τ)]
  have hvol_U : volume U ≤ ENNReal.ofReal
      ((N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ) ^ (N ^ 2) *
        R ^ (3 * (N ^ 2 - 3)) * r ^ 3) := by
    calc volume U
        ≤ ∑ pq : {pq : Fin N × Fin N // pq.1 ≠ pq.2},
            ∑ α : ParamIdx N pq.1.1 pq.1.2 → Fin M,
              volume (boxOf (p := pq.1.1) (q := pq.1.2) α) :=
          (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measure_iUnion_fintype_le _ _)
      _ = ∑ pq : {pq : Fin N × Fin N // pq.1 ≠ pq.2},
            ((Fintype.card (ParamIdx N pq.1.1 pq.1.2 → Fin M) : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal ((4 * r / τ) ^ (N ^ 2)) :=
          Finset.sum_congr rfl fun pq _ ↦ by
            simp_rw [hbox_vol pq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ _pq : {pq : Fin N × Fin N // pq.1 ≠ pq.2},
            ENNReal.ofReal ((M : ℝ) ^ (N ^ 2 - 3) * (4 * r / τ) ^ (N ^ 2)) :=
          Finset.sum_le_sum fun pq _ ↦ by
            have hcard : Fintype.card (ParamIdx N pq.1.1 pq.1.2) = N ^ 2 - 3 := by
              have := card_paramIdx pq.2; omega
            rw [Fintype.card_fun, Fintype.card_fin, hcard, Nat.cast_pow,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg M),
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * ((M : ℝ) ^ (N ^ 2 - 3) * (4 * r / τ) ^ (N ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact_mod_cast (Fintype.card_subtype_le _).trans_eq
            (by rw [Fintype.card_prod, Fintype.card_fin, sq])
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) *
            (4 / τ) ^ (N ^ 2) * R ^ (3 * (N ^ 2 - 3)) * r ^ 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hMpow : (M : ℝ) ^ (N ^ 2 - 3) ≤
              (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * R ^ (3 * (N ^ 2 - 3)) / r ^ (N ^ 2 - 3) :=
            (pow_le_pow_left₀ hM_pos.le hM_le _).trans_eq (by rw [div_pow, mul_pow, pow_mul])
          have hN2_ge3 : 3 ≤ N ^ 2 := by nlinarith
          have hpow_r : r ^ (N ^ 2) / r ^ (N ^ 2 - 3) = r ^ 3 := by
            rw [div_eq_iff (pow_ne_zero _ hr0.ne'), ← pow_add, Nat.add_sub_cancel' hN2_ge3]
          have h4r : (4 * r / τ) ^ (N ^ 2) = (4 / τ) ^ (N ^ 2) * r ^ (N ^ 2) := by
            rw [show 4 * r / τ = (4 / τ) * r by ring, mul_pow]
          calc (N : ℝ) ^ 2 * ((M : ℝ) ^ (N ^ 2 - 3) * (4 * r / τ) ^ (N ^ 2))
              ≤ (N : ℝ) ^ 2 * (((12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) *
                  R ^ (3 * (N ^ 2 - 3)) / r ^ (N ^ 2 - 3)) *
                  ((4 / τ) ^ (N ^ 2) * r ^ (N ^ 2))) := by
                rw [h4r]; gcongr
            _ = (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ) ^ (N ^ 2) *
                  R ^ (3 * (N ^ 2 - 3)) * r ^ 3 := by rw [← hpow_r]; ring
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsub).trans ((gaussianMatrixMeasure_le_volume N U).trans hvol_U))).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

/-- Explicit log-corrected cubic repulsion bound for `A + τ • gueMat g` given any `K₀ ≥ 1` with
`2 * beyFrobSq A + 24 * τ ^ 2 ≤ K₀ ^ 2`. -/
private lemma prob_close_eigAsc_add_smul_gueMat_explicit {N : ℕ} (hN2 : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {τ K₀ p r : ℝ}
    (hτ : 0 < τ) (hK₀1 : 1 ≤ K₀) (hK2 : 2 * beyFrobSq A + 24 * τ ^ 2 ≤ K₀ ^ 2)
    (hp : p ≤ 3) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (gaussianMatrixMeasure N).real (closeGueEvent A hA τ r) ≤
      (Real.sqrt 2) ^ (N ^ 2) * r ^ p +
      (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ) ^ (N ^ 2) *
        K₀ ^ (3 * (N ^ 2 - 3)) * (1 + Real.log (1 / r)) ^ (3 * (N ^ 2 - 3)) * r ^ 3 := by
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr hr1)
  let R_g : ℝ := Real.sqrt (12 * Real.log (1 / r))
  let R : ℝ := K₀ * (1 + Real.log (1 / r))
  have hR1 : 1 ≤ R := by dsimp only [R]; nlinarith
  have hsub : closeGueEvent A hA τ r ⊆
      {g | R_g ^ 2 < beyFrobSq (gueMat g)} ∪
      ({g | beyFrobSq (A + (τ : ℂ) • gueMat g) ≤ R ^ 2} ∩ closeGueEvent A hA τ r) := by
    intro g hg
    by_cases hbig : R_g ^ 2 < beyFrobSq (gueMat g)
    · exact Or.inl hbig
    · refine Or.inr ⟨?_, hg⟩
      have hle : beyFrobSq (gueMat g) ≤ 12 * Real.log (1 / r) := by
        have := not_lt.mp hbig; rwa [Real.sq_sqrt (by positivity)] at this
      have hF := frobNormSq_add_smul_le A (gueMat g) τ
      have hlog_sq : Real.log (1 / r) ≤ (1 + Real.log (1 / r)) ^ 2 := by nlinarith
      have hlog1 : (1 : ℝ) ≤ (1 + Real.log (1 / r)) ^ 2 := by nlinarith
      dsimp only [R]; rw [mul_pow]
      have h1 := le_mul_of_one_le_right
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (beyFrobSq_nonneg A)) hlog1
      have h2 := mul_le_mul_of_nonneg_left hlog_sq (by positivity : 0 ≤ 24 * τ ^ 2)
      have h3 : 2 * τ ^ 2 * beyFrobSq (gueMat g) ≤ 24 * τ ^ 2 * (1 + Real.log (1 / r)) ^ 2 :=
        (mul_le_mul_of_nonneg_left hle (by positivity)).trans (by linarith [h2])
      exact hF.trans ((add_le_add h1 h3).trans
        ((add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hK2 (sq_nonneg _))))
  have htail : (gaussianMatrixMeasure N).real {g | R_g ^ 2 < beyFrobSq (gueMat g)} ≤
      (Real.sqrt 2) ^ (N ^ 2) * r ^ p := by
    have h1 := prob_frobNormSq_gueMat_gt_le (N := N) R_g
    rw [show Real.exp (-(R_g ^ 2) / 4) = r ^ (3 : ℝ) by
      rw [Real.sq_sqrt (by positivity), show -(12 * Real.log (1 / r)) / 4 = 3 * Real.log r by
        rw [one_div, Real.log_inv]; ring, Real.rpow_def_of_pos hr0, mul_comm]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hp) (by positivity))
  have hcov := prob_bounded_close_eigAsc_le hN2 hA hτ hR1 hr0 hr1
  rw [show R ^ (3 * (N ^ 2 - 3)) =
    K₀ ^ (3 * (N ^ 2 - 3)) * (1 + Real.log (1 / r)) ^ (3 * (N ^ 2 - 3)) by
      dsimp only [R]; rw [mul_pow]] at hcov
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith [htail, hcov]))

private lemma eigAsc_eq_of_eq {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X = Y) :
    eigAsc X hX = eigAsc Y hY := by subst h; rfl

private lemma eigAsc_smul_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) (k : Fin N) :
    eigAsc (((c : ℝ) : ℂ) • A) (hA.smul (Complex.conj_ofReal c)) k = c * eigAsc A hA k := by
  simp only [eigAsc_def, hA.eigenvalues₀_smul_of_pos hc]

private lemma rpow_three_mul_log_pow_le {A_c : ℝ} (k : ℕ) {p ε r : ℝ}
    (hAc : 0 ≤ A_c) (hε : 0 < ε) (hp_add : ε + p = 3) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    A_c * (1 + Real.log (1 / r)) ^ k * r ^ 3 ≤ A_c * ((k : ℝ) / ε + 1) ^ k * r ^ p := by
  have hr3 : r ^ (3 : ℕ) = r ^ ε * r ^ p := by
    rw [← Real.rpow_add hr0, hp_add, Real.rpow_ofNat]
  calc A_c * (1 + Real.log (1 / r)) ^ k * r ^ 3
      = A_c * ((1 + Real.log (1 / r)) ^ k * r ^ ε) * r ^ p := by rw [hr3]; ring
    _ ≤ A_c * ((k : ℝ) / ε + 1) ^ k * r ^ p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_one_add_log_mul_rpow_le k hε hr0 hr1) hAc)
          (Real.rpow_nonneg hr0.le p)

open scoped Matrix.Norms.Frobenius in
/-- **Uniform near-cubic level repulsion for deformed GUE `A + τ • gueMat g`**: for any `N`,
Frobenius norm bound `M ≥ 0`, minimum perturbation scale `τ₀ > 0`, and sub-cubic exponent `p < 3`,
there exists `C > 0` such that for every Hermitian matrix `A` with `‖A‖ ≤ M`, every `τ ≥ τ₀`,
and every `r ∈ (0, 1]`, the probability that `A + τ • gueMat g` has two eigenvalues within
distance `r` is at most `C * r ^ p`. -/
public theorem prob_close_eigAsc_add_smul_gueMat_le_uniform {N : ℕ}
    {M τ₀ p : ℝ} (hM : 0 ≤ M) (hτ₀ : 0 < τ₀) (hp : p < 3) :
    ∃ C > (0 : ℝ), ∀ (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian),
      ‖A‖ ≤ M → ∀ τ : ℝ, τ₀ ≤ τ → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (gaussianMatrixMeasure N).real
          {g | ∃ a b : Fin N, a < b ∧
            eigAsc (A + (τ : ℂ) • gueMat g)
              (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) b -
            eigAsc (A + (τ : ℂ) • gueMat g)
              (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) a ≤ r} ≤
          C * r ^ p := by
  change ∃ C > (0 : ℝ), ∀ (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian),
    ‖A‖ ≤ M → ∀ τ : ℝ, τ₀ ≤ τ → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (gaussianMatrixMeasure N).real (closeGueEvent A hA τ r) ≤ C * r ^ p
  by_cases hp0 : p ≤ 0
  · refine ⟨1, one_pos, fun A hA _ τ _ r ⟨hr0, hr1⟩ ↦ ?_⟩
    have h1 : (gaussianMatrixMeasure N).real (closeGueEvent A hA τ r) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    exact h1.trans (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 hp0)
  · push Not at hp0
    by_cases hN2 : 2 ≤ N
    · let ε : ℝ := 3 - p
      have hε : 0 < ε := by dsimp only [ε]; linarith
      let τ₁ : ℝ := max τ₀ 1
      let k : ℕ := 3 * (N ^ 2 - 3)
      let K₀ : ℝ := Real.sqrt 2 * M + 2 * τ₁ * Real.sqrt 12 + 1
      have hK₀1 : 1 ≤ K₀ := by
        have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₀ (le_max_left _ _)
        dsimp only [K₀]; linarith [mul_nonneg (Real.sqrt_nonneg 2) hM,
          mul_nonneg (by positivity : 0 ≤ 2 * τ₁) (Real.sqrt_nonneg 12)]
      let C₁ : ℝ := (Real.sqrt 2) ^ (N ^ 2) +
        (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ₀) ^ (N ^ 2) *
          K₀ ^ k * ((k : ℝ) / ε + 1) ^ k
      have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
      have hbd_Icc : ∀ (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian),
          ‖B‖ ≤ M → ∀ τ : ℝ, τ₀ ≤ τ → τ ≤ τ₁ → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
            (gaussianMatrixMeasure N).real (closeGueEvent B hB τ r) ≤ C₁ * r ^ p := by
        intro B hB hBM τ hτ_lo hτ_hi r ⟨hr0, hr1⟩
        have hτ : 0 < τ := lt_of_lt_of_le hτ₀ hτ_lo
        have hK2 : 2 * beyFrobSq B + 24 * τ ^ 2 ≤ K₀ ^ 2 := by
          have hB_sq : beyFrobSq B ≤ M ^ 2 := by
            rw [← frobenius_norm_sq_eq_beyFrobSq]; exact pow_le_pow_left₀ (norm_nonneg B) hBM 2
          have h2B : 2 * beyFrobSq B ≤ (Real.sqrt 2 * M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
          have h24τ : 24 * τ ^ 2 ≤ (2 * τ₁ * Real.sqrt 12) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
            nlinarith [pow_le_pow_left₀ hτ.le hτ_hi 2]
          have hnn1 : 0 ≤ Real.sqrt 2 * M := by positivity
          have hnn2 : 0 ≤ 2 * τ₁ * Real.sqrt 12 := by positivity
          dsimp only [K₀]; nlinarith
        have hex := prob_close_eigAsc_add_smul_gueMat_explicit hN2 hB hτ hK₀1 hK2 hp.le hr0 hr1
        have htau_pow : (4 / τ) ^ (N ^ 2) ≤ (4 / τ₀) ^ (N ^ 2) :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hτ₀ hτ_lo) _
        have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr hr1)
        have hcov_le : (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ) ^ (N ^ 2) *
            K₀ ^ k * (1 + Real.log (1 / r)) ^ k * r ^ 3 ≤
            (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ₀) ^ (N ^ 2) *
              K₀ ^ k * (1 + Real.log (1 / r)) ^ k * r ^ 3 := by gcongr
        have hpl := rpow_three_mul_log_pow_le k
          (by positivity : 0 ≤ (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) *
            (4 / τ₀) ^ (N ^ 2) * K₀ ^ k)
          hε (by dsimp only [ε]; ring) hr0 hr1
        dsimp only [C₁]; linarith
      refine ⟨C₁, hC₁_pos, fun A hA hAM τ hτ_lo r ⟨hr0, hr1⟩ ↦ ?_⟩
      by_cases hτ_le : τ ≤ τ₁
      · exact hbd_Icc A hA hAM τ hτ_lo hτ_le r ⟨hr0, hr1⟩
      · push Not at hτ_le
        have hτ₁_pos : 0 < τ₁ := lt_of_lt_of_le hτ₀ (le_max_left _ _)
        have hτ_pos : 0 < τ := lt_trans hτ₁_pos hτ_le
        let s : ℝ := τ / τ₁
        have hs1 : 1 < s := (one_lt_div hτ₁_pos).mpr hτ_le
        have hs_pos : 0 < s := lt_trans zero_lt_one hs1
        let B : Matrix (Fin N) (Fin N) ℂ := ((s⁻¹ : ℝ) : ℂ) • A
        have hB : B.IsHermitian := hA.smul (Complex.conj_ofReal _)
        have hBM : ‖B‖ ≤ M := by
          rw [show ‖B‖ = s⁻¹ * ‖A‖ by
            dsimp only [B]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hs_pos)]]
          exact (mul_le_mul ((inv_le_one₀ hs_pos).mpr hs1.le) hAM
            (norm_nonneg A) zero_le_one).trans_eq (one_mul M)
        have hscale : ∀ g, A + (τ : ℂ) • gueMat g =
            ((s : ℝ) : ℂ) • (B + ((τ₁ : ℝ) : ℂ) • gueMat g) := by
          intro g; dsimp only [B]
          rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_smul]
          congr 2; exact_mod_cast (div_mul_cancel₀ τ hτ₁_pos.ne').symm
        have hset_eq : closeGueEvent A hA τ r = closeGueEvent B hB τ₁ (r / s) := by
          ext g; simp only [closeGueEvent, Set.mem_ofPred_eq]
          have hBτ₁ : (B + ((τ₁ : ℝ) : ℂ) • gueMat g).IsHermitian :=
            hB.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ₁))
          have he := eigAsc_eq_of_eq (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ)))
            (hBτ₁.smul (Complex.conj_ofReal s)) (hscale g)
          constructor <;> rintro ⟨a, b, hab, hgap⟩ <;> refine ⟨a, b, hab, ?_⟩
          · rw [he, eigAsc_smul_pos hBτ₁ hs_pos, eigAsc_smul_pos hBτ₁ hs_pos, ← mul_sub,
              mul_comm] at hgap
            exact (le_div_iff₀ hs_pos).mpr hgap
          · rw [he, eigAsc_smul_pos hBτ₁ hs_pos, eigAsc_smul_pos hBτ₁ hs_pos, ← mul_sub,
              mul_comm]
            exact (le_div_iff₀ hs_pos).mp hgap
        rw [hset_eq]
        have hr_div_pos : 0 < r / s := div_pos hr0 hs_pos
        exact (hbd_Icc B hB hBM τ₁ (le_max_left τ₀ 1) le_rfl (r / s)
          ⟨hr_div_pos, (div_le_one hs_pos).mpr (hr1.trans hs1.le)⟩).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr_div_pos.le (div_le_self hr0.le hs1.le) hp0.le) hC₁_pos.le)
    · refine ⟨1, one_pos, fun A hA _ τ _ r ⟨hr0, _⟩ ↦ ?_⟩
      have hempty : closeGueEvent A hA τ r = ∅ := by
        ext g; simp only [closeGueEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_exists]; intro a b ⟨hab, _⟩; exact hab.ne (Fin.ext (by omega))
      rw [hempty, measureReal_empty]; exact mul_nonneg zero_le_one (Real.rpow_nonneg hr0.le _)

/-- **Near-cubic level repulsion for shifted GUE `A + τ • gueMat g`**: for any `N`,
deterministic Hermitian matrix `A`, perturbation scale `τ > 0`, and sub-cubic exponent `p < 3`,
there exists `C > 0` such that for all `r ∈ (0, 1]`, the probability that `A + τ • gueMat g`
has two eigenvalues within distance `r` is at most `C * r ^ p`. -/
public theorem prob_close_eigAsc_add_smul_gueMat_le {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {τ p : ℝ} (hτ : 0 < τ) (hp : p < 3) :
    ∃ C > (0 : ℝ), ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (gaussianMatrixMeasure N).real
        {g | ∃ a b : Fin N, a < b ∧
          eigAsc (A + (τ : ℂ) • gueMat g)
            (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) b -
          eigAsc (A + (τ : ℂ) • gueMat g)
            (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) a ≤ r} ≤
        C * r ^ p := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨C, hC, h⟩ :=
    prob_close_eigAsc_add_smul_gueMat_le_uniform (N := N) (norm_nonneg A) hτ hp
  exact ⟨C, hC, fun r hr ↦ h A hA le_rfl τ le_rfl r hr⟩

/-- **Almost-sure spectral simplicity**: for any deterministic Hermitian `A` and `τ > 0`,
`A + τ • gueMat g` almost surely has strictly increasing eigenvalues. -/
public theorem ae_strictMono_eigAsc_add_smul_gueMat {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ g ∂gaussianMatrixMeasure N,
      StrictMono (eigAsc (A + (τ : ℂ) • gueMat g)
        (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ)))) := by
  obtain ⟨C, _, hC⟩ := prob_close_eigAsc_add_smul_gueMat_le hA hτ (by norm_num : (2 : ℝ) < 3)
  let Bad : Set (Fin N × Fin N → ℝ) := {g | ∃ a b : Fin N, a < b ∧
    eigAsc (A + (τ : ℂ) • gueMat g)
      (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) b =
    eigAsc (A + (τ : ℂ) • gueMat g)
      (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) a}
  have hBad_zero : gaussianMatrixMeasure N Bad = 0 := by
    have hreal : (gaussianMatrixMeasure N).real Bad = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      by_contra hpos; push Not at hpos
      have hlim : Tendsto (fun n : ℕ ↦ C * ((1 / ((n : ℝ) + 1)) ^ (2 : ℝ))) atTop (nhds 0) := by
        have h2 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).continuousAt.tendsto
          |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] using h2.const_mul C
      obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
      let r : ℝ := 1 / ((n : ℝ) + 1)
      have hr0 : 0 < r := by dsimp only [r]; positivity
      have hr1 : r ≤ 1 := by dsimp only [r]; rw [div_le_one (by positivity)]; linarith
      have hsub : Bad ⊆ closeGueEvent A hA τ r := by
        rintro g ⟨a, b, hab, heq⟩; exact ⟨a, b, hab, by rw [heq, sub_self]; exact hr0.le⟩
      linarith [(measureReal_mono hsub).trans (hC r ⟨hr0, hr1⟩)]
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)
  filter_upwards [compl_mem_ae_iff.mpr hBad_zero] with g hg a b hab
  exact lt_of_le_of_ne (monotone_eigAsc (A + (τ : ℂ) • gueMat g)
    (hA.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) hab.le)
    fun heq ↦ hg ⟨a, b, hab, heq.symm⟩

/-- **Almost-sure spectral simplicity for Gaussian-perturbed Hermitian matrices**: for `1 ≤ N`,
any `α : ℝ`, `β > 0`, and Hermitian matrix `A`, `α • A + β • gaussianEnsemble 2 N g` almost
surely has strictly increasing eigenvalues. -/
public theorem ae_strictMono_eigAsc_smul_add_smul_gaussianEnsemble {N : ℕ} (hN : 1 ≤ N)
    {α β : ℝ} (hβ : 0 < β) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∀ᵐ g ∂gaussianMatrixMeasure N,
      StrictMono (eigAsc (((α : ℝ) : ℂ) • A + ((β : ℝ) : ℂ) • gaussianEnsemble 2 N g)
        ((hA.smul (Complex.conj_ofReal α)).add
          ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal β)))) := by
  have hτ : 0 < β / Real.sqrt N := div_pos hβ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  let A_sc : Matrix (Fin N) (Fin N) ℂ := ((α : ℝ) : ℂ) • A
  filter_upwards [ae_strictMono_eigAsc_add_smul_gueMat (hA.smul (Complex.conj_ofReal α)) hτ]
    with g hg
  have heq : ((α : ℝ) : ℂ) • A + ((β : ℝ) : ℂ) • gaussianEnsemble 2 N g =
      A_sc + ((β / Real.sqrt N : ℝ) : ℂ) • gueMat g := by
    rw [gaussianEnsemble_two_eq_smul_gueMat, smul_smul]
    congr 1; simp only [← Complex.ofReal_mul, div_eq_mul_inv]
  rwa [eigAsc_eq_of_eq _ _ heq]

open scoped Matrix.Norms.Frobenius in
/-- **Uniform-in-`u ∈ [0, 1]` near-cubic level repulsion for Gaussian-interpolated Hermitian
matrices**: for any `N`, minimum initial gap `δ₀ > 0`, Frobenius norm bound `M ≥ 0`, and sub-cubic
exponent `p < 3`, there is a constant `C = C(N, δ₀, M, p) > 0` such that for EVERY Hermitian
matrix `A` with `‖A‖ ≤ M` and initial spectral gaps `≥ δ₀`, EVERY `u ∈ [0, 1]`, and EVERY
`r ∈ (0, 1]`,
`P(∃ a < b, eigAsc (√(1 - u) • A + √u • GUE(N)) b - eigAsc ... a ≤ r) ≤ C * r ^ p`. -/
public theorem prob_close_eigAsc_gaussianInterp_le_uniform {N : ℕ}
    {δ₀ M p : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 ≤ M) (hp : p < 3) :
    ∃ C > (0 : ℝ), ∀ (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian),
      ‖A‖ ≤ M →
      (∀ a b : Fin N, a < b → δ₀ ≤ eigAsc A hA b - eigAsc A hA a) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (gaussianMatrixMeasure N).real
          {g | ∃ a b : Fin N, a < b ∧
            eigAsc (((Real.sqrt (1 - u) : ℝ) : ℂ) • A +
                ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N g)
              ((hA.smul (Complex.conj_ofReal _)).add
                ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _))) b -
            eigAsc (((Real.sqrt (1 - u) : ℝ) : ℂ) • A +
                ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N g)
              ((hA.smul (Complex.conj_ofReal _)).add
                ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _))) a ≤ r} ≤
          C * r ^ p := by
  change ∃ C > (0 : ℝ), ∀ (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian),
    ‖A‖ ≤ M → (∀ a b : Fin N, a < b → δ₀ ≤ eigAsc A hA b - eigAsc A hA a) →
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (gaussianMatrixMeasure N).real (closeGaussianInterpEvent A hA u r) ≤ C * r ^ p
  by_cases hp0 : p ≤ 0
  · refine ⟨1, one_pos, fun A hA _ _ u _ r ⟨hr0, hr1⟩ ↦ ?_⟩
    have h1 : (gaussianMatrixMeasure N).real (closeGaussianInterpEvent A hA u r) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    exact h1.trans (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 hp0)
  · push Not at hp0
    by_cases hN2 : 2 ≤ N
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      let ε : ℝ := 3 - p
      have hε : 0 < ε := by dsimp only [ε]; linarith
      let c_u : ℝ := (N : ℝ) * δ₀ ^ 2 / 1000
      have hcu_pos : 0 < c_u := by dsimp only [c_u]; positivity
      let c_inv : ℝ := max 2 (1 / c_u)
      let k : ℕ := 3 * (N ^ 2 - 3)
      let K₀ : ℝ := Real.sqrt 2 * M + 2 * Real.sqrt 12 + 1
      have hK₀1 : 1 ≤ K₀ := by
        dsimp only [K₀]; linarith [mul_nonneg (Real.sqrt_nonneg 2) hM, Real.sqrt_nonneg 12]
      let k_tot : ℕ := N ^ 2 + k
      let C_tau : ℝ := (4 * Real.sqrt ((N : ℝ) * (12 * c_inv))) ^ (N ^ 2)
      let C_big : ℝ := max ((4 / δ₀) ^ p) ((Real.sqrt 2) ^ (N ^ 2) +
        (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * C_tau * K₀ ^ k *
          ((k_tot : ℝ) / ε + 1) ^ k_tot)
      refine ⟨C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _),
        fun A hA hAM hAgap u ⟨hu0, hu1⟩ r ⟨hr0, hr1⟩ ↦ ?_⟩
      by_cases hr_big : δ₀ / 4 < r
      · have h1 : (gaussianMatrixMeasure N).real (closeGaussianInterpEvent A hA u r) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
        have h2 : (1 : ℝ) ≤ (4 / δ₀) ^ p * r ^ p := by
          rw [← Real.mul_rpow (by positivity) hr0.le]
          exact Real.one_le_rpow
            (by rw [div_mul_eq_mul_div, one_le_div hδ₀]; linarith) hp0.le
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hr0.le _)))
      · push Not at hr_big
        have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr hr1)
        let u_star : ℝ := c_u / (1 + Real.log (1 / r))
        have hu_star_pos : 0 < u_star := div_pos hcu_pos (by linarith)
        by_cases hu_small : u ≤ min (1 / 2) u_star
        · have hu_half : u ≤ 1 / 2 := hu_small.trans (min_le_left _ _)
          have hu_ustar : u ≤ u_star := hu_small.trans (min_le_right _ _)
          let R_w : ℝ := Real.sqrt (12 * Real.log (1 / r))
          have hsub : closeGaussianInterpEvent A hA u r ⊆
              {g | R_w ^ 2 < beyFrobSq (gueMat g)} := by
            rintro g ⟨a, b, hab, hgap⟩
            by_contra hle; rw [Set.mem_ofPred_eq] at hle; push Not at hle
            have hF_le : beyFrobSq (gueMat g) ≤ 12 * Real.log (1 / r) := by
              rwa [Real.sq_sqrt (by positivity)] at hle
            let A_sc : Matrix (Fin N) (Fin N) ℂ := ((Real.sqrt (1 - u) : ℝ) : ℂ) • A
            have hA_sc : A_sc.IsHermitian := hA.smul (Complex.conj_ofReal _)
            have hsq_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
            have hgap_sc : δ₀ / 2 ≤ eigAsc A_sc hA_sc b - eigAsc A_sc hA_sc a := by
              rw [eigAsc_smul_pos hA hsq_pos a, eigAsc_smul_pos hA hsq_pos b, ← mul_sub]
              have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - u) :=
                (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] :
                  (1 / 2 : ℝ) = Real.sqrt (1 / 4)).trans_le (Real.sqrt_le_sqrt (by linarith))
              nlinarith [hAgap a b hab]
            let M_ou : Matrix (Fin N) (Fin N) ℂ :=
              ((Real.sqrt (1 - u) : ℝ) : ℂ) • A +
                ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N g
            have hM_ou : M_ou.IsHermitian :=
              (hA.smul (Complex.conj_ofReal _)).add
                ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _))
            have hdiff_mat : M_ou - A_sc =
                ((Real.sqrt u / Real.sqrt N : ℝ) : ℂ) • gueMat g := by
              dsimp only [M_ou, A_sc]
              rw [gaussianEnsemble_two_eq_smul_gueMat, smul_smul]
              simp only [add_sub_cancel_left, ← Complex.ofReal_mul, div_eq_mul_inv]
            have hprod_lt : (Real.sqrt u / Real.sqrt N) * Real.sqrt (beyFrobSq (gueMat g)) <
                δ₀ / 8 := by
              have hsq : ((Real.sqrt u / Real.sqrt N) * Real.sqrt (beyFrobSq (gueMat g))) ^ 2 <
                  (δ₀ / 8) ^ 2 := by
                rw [mul_pow, div_pow, Real.sq_sqrt hu0, Real.sq_sqrt hN_pos.le,
                  Real.sq_sqrt (beyFrobSq_nonneg _)]
                have hu12 : u * (12 * Real.log (1 / r)) ≤ 12 * c_u := by
                  have h1 : Real.log (1 / r) / (1 + Real.log (1 / r)) ≤ 1 := by
                    rw [div_le_one (by linarith)]; linarith
                  calc u * (12 * Real.log (1 / r))
                      ≤ u_star * (12 * Real.log (1 / r)) := by gcongr
                    _ = 12 * c_u * (Real.log (1 / r) / (1 + Real.log (1 / r))) := by
                        dsimp only [u_star]; ring
                    _ ≤ 12 * c_u :=
                        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
                have hle2 : u / (N : ℝ) * beyFrobSq (gueMat g) ≤ 12 * δ₀ ^ 2 / 1000 :=
                  calc u / (N : ℝ) * beyFrobSq (gueMat g)
                      ≤ u / (N : ℝ) * (12 * Real.log (1 / r)) := by gcongr
                    _ = u * (12 * Real.log (1 / r)) / (N : ℝ) := by ring
                    _ ≤ 12 * c_u / (N : ℝ) := div_le_div_of_nonneg_right hu12 hN_pos.le
                    _ = 12 * δ₀ ^ 2 / 1000 := by dsimp only [c_u]; field_simp [hN_pos.ne']
                nlinarith [sq_pos_of_pos hδ₀]
              nlinarith [show 0 ≤ (Real.sqrt u / Real.sqrt N) *
                Real.sqrt (beyFrobSq (gueMat g)) by positivity]
            have hwa := (abs_le.mp (abs_eigAsc_sub_le_smul_gueMat hM_ou hA_sc
              (by positivity) g hdiff_mat a)).2
            have hwb := (abs_le.mp (abs_eigAsc_sub_le_smul_gueMat hM_ou hA_sc
              (by positivity) g hdiff_mat b)).1
            linarith
          have htail := prob_frobNormSq_gueMat_gt_le (N := N) R_w
          rw [show Real.exp (-(R_w ^ 2) / 4) = r ^ (3 : ℝ) by
            rw [Real.sq_sqrt (by positivity), show -(12 * Real.log (1 / r)) / 4 = 3 * Real.log r by
              rw [one_div, Real.log_inv]; ring, Real.rpow_def_of_pos hr0, mul_comm]] at htail
          have htail' := htail.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hp.le) (by positivity))
          exact (measureReal_mono hsub).trans (htail'.trans (mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _))
            (Real.rpow_nonneg hr0.le _)))
        · push Not at hu_small
          have hu_pos : 0 < u := lt_trans (lt_min (by norm_num) hu_star_pos) hu_small
          let τ : ℝ := Real.sqrt u / Real.sqrt N
          have hτ : 0 < τ := div_pos (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_pos.mpr hN_pos)
          have hτ_le1 : τ ≤ 1 := by
            dsimp only [τ]; rw [div_le_one (Real.sqrt_pos.mpr hN_pos)]
            exact Real.sqrt_le_sqrt (hu1.trans (by exact_mod_cast (by omega : 1 ≤ N)))
          let A_sc : Matrix (Fin N) (Fin N) ℂ := ((Real.sqrt (1 - u) : ℝ) : ℂ) • A
          have hA_sc : A_sc.IsHermitian := hA.smul (Complex.conj_ofReal _)
          have hA_sc_M : beyFrobSq A_sc ≤ M ^ 2 := by
            have h1 : beyFrobSq A_sc = (1 - u) * beyFrobSq A := by
              simp only [A_sc, frobNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
                Complex.norm_real, Real.norm_eq_abs, sq_abs,
                Real.sq_sqrt (by linarith : 0 ≤ 1 - u), Finset.mul_sum]
            have hAM_sq : beyFrobSq A ≤ M ^ 2 := by
              rw [← frobenius_norm_sq_eq_beyFrobSq]; exact pow_le_pow_left₀ (norm_nonneg A) hAM 2
            rw [h1]; nlinarith [beyFrobSq_nonneg A]
          have hK2 : 2 * beyFrobSq A_sc + 24 * τ ^ 2 ≤ K₀ ^ 2 := by
            have h2A : 2 * beyFrobSq A_sc ≤ (Real.sqrt 2 * M) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
            have hsq12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
            have hnn1 : 0 ≤ Real.sqrt 2 * M := by positivity
            dsimp only [K₀]; nlinarith [hA_sc_M, h2A, hsq12, hnn1, Real.sqrt_nonneg 12]
          have hset_eq : closeGaussianInterpEvent A hA u r = closeGueEvent A_sc hA_sc τ r := by
            ext g
            have hmat_eq : ((Real.sqrt (1 - u) : ℝ) : ℂ) • A +
                  ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N g =
                A_sc + (τ : ℂ) • gueMat g := by
              rw [gaussianEnsemble_two_eq_smul_gueMat, smul_smul]
              congr 1; simp only [τ, ← Complex.ofReal_mul, div_eq_mul_inv]
            have he := eigAsc_eq_of_eq
              ((hA.smul (Complex.conj_ofReal _)).add
                ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _)))
              (hA_sc.add ((isHermitian_gueMat g).smul (Complex.conj_ofReal τ))) hmat_eq
            simp only [closeGaussianInterpEvent, closeGueEvent, Set.mem_ofPred_eq, he]
          rw [hset_eq]
          have h4tau : (4 / τ) ^ (N ^ 2) ≤ C_tau * (1 + Real.log (1 / r)) ^ (N ^ 2) := by
            have hinv : 4 / τ ≤ 4 * Real.sqrt ((N : ℝ) * (12 * c_inv)) *
                (1 + Real.log (1 / r)) := by
              have h1 : 1 / u ≤ c_inv * (1 + Real.log (1 / r)) := by
                rcases lt_or_ge (1 / 2) u with hu_gt | hu_le
                · have h_inv_2 : 1 / u ≤ 2 := (div_le_iff₀ hu_pos).mpr (by linarith)
                  nlinarith [le_max_left (2 : ℝ) (1 / c_u)]
                · have hu_gt_ustar : u_star < u := by
                    by_contra hle; push Not at hle; exact not_lt_of_ge (le_min hu_le hle) hu_small
                  have h1' : 1 / u ≤ (1 + Real.log (1 / r)) / c_u := by
                    rw [div_le_div_iff₀ hu_pos hcu_pos, one_mul]
                    exact ((div_le_iff₀ (by linarith)).mp hu_gt_ustar.le).trans_eq (mul_comm _ _)
                  exact (h1'.trans_eq (by ring)).trans
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
              have h2 : (N : ℝ) / u ≤ (N : ℝ) * (12 * c_inv) * (1 + Real.log (1 / r)) ^ 2 := by
                have h12 : (1 : ℝ) ≤ 12 * (1 + Real.log (1 / r)) := by linarith
                have h2a : (N : ℝ) / u ≤ (N : ℝ) * (c_inv * (1 + Real.log (1 / r))) := by
                  rw [div_eq_mul_inv, ← one_div]; gcongr
                nlinarith [mul_le_mul_of_nonneg_left h12
                  (by positivity : 0 ≤ (N : ℝ) * (c_inv * (1 + Real.log (1 / r))))]
              have hsq := Real.sqrt_le_sqrt h2
              rw [Real.sqrt_div hN_pos.le, Real.sqrt_mul (by positivity),
                Real.sqrt_sq (by linarith : 0 ≤ 1 + Real.log (1 / r))] at hsq
              have hmul4 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)
              rw [← mul_div_assoc, ← mul_assoc] at hmul4
              dsimp only [τ]; rw [div_div_eq_mul_div]; exact hmul4
            exact (pow_le_pow_left₀ (by positivity) hinv _).trans_eq
              (by dsimp only [C_tau]; rw [mul_pow])
          have hex :=
            prob_close_eigAsc_add_smul_gueMat_explicit hN2 hA_sc hτ hK₀1 hK2 hp.le hr0 hr1
          have hcov_tau : (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ) ^ (N ^ 2) *
              K₀ ^ k * (1 + Real.log (1 / r)) ^ k * r ^ 3 ≤
              (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * C_tau * K₀ ^ k *
                (1 + Real.log (1 / r)) ^ k_tot * r ^ 3 := by
            refine (show (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * (4 / τ) ^ (N ^ 2) *
                K₀ ^ k * (1 + Real.log (1 / r)) ^ k * r ^ 3 ≤
                (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) *
                  (C_tau * (1 + Real.log (1 / r)) ^ (N ^ 2)) *
                  K₀ ^ k * (1 + Real.log (1 / r)) ^ k * r ^ 3 by gcongr).trans_eq ?_
            rw [show (1 + Real.log (1 / r)) ^ k_tot =
              (1 + Real.log (1 / r)) ^ (N ^ 2) * (1 + Real.log (1 / r)) ^ k by
                dsimp only [k_tot]; rw [pow_add]]; ring
          have hpl := rpow_three_mul_log_pow_le k_tot
            (by positivity : 0 ≤ (N : ℝ) ^ 2 * (12000 * (N : ℝ) ^ 4) ^ (N ^ 2 - 3) * C_tau * K₀ ^ k)
            hε (by dsimp only [ε]; ring) hr0 hr1
          exact (hex.trans (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hr0.le _))
    · refine ⟨1, one_pos, fun A hA _ _ u _ r ⟨hr0, _⟩ ↦ ?_⟩
      have hempty : closeGaussianInterpEvent A hA u r = ∅ := by
        ext g; simp only [closeGaussianInterpEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_exists]
        intro a b ⟨hab, _⟩; exact hab.ne (Fin.ext (by omega))
      rw [hempty, measureReal_empty]; exact mul_nonneg zero_le_one (Real.rpow_nonneg hr0.le _)

end DeformedGueLevelRepulsion

end PaperLib.Probability

end
