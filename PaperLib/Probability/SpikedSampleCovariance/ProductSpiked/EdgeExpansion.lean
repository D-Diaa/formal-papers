/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeErrorCollapse
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinStability

/-!
# Quantitative `O(n⁻¹/³ y⁻³⁵)` Bai–Silverstein Edge Expansion

This file combines the finite-sample `O(1)` trace expansion from `EdgeTraceExpansion`, the uniform
polynomial-in-`y⁻¹` error collapse from `EdgeErrorCollapse`, and the exact finite-sample
Silverstein identity and stability bound from `SilversteinStability` to prove the unconditional
quantitative Bai–Silverstein edge expansion
`‖n * (𝔼[companionStieltjes A W z] - m₀(z)) - edgeCorrection n hA κBar m₀(z) z‖`
`≤ C n⁻¹/³ y⁻³⁵` uniformly on an edge window.

## Main definitions

* `ProbabilityTheory.edgeJMix`: mixed Silverstein contraction factor interpolating between `m`
  and `m₀`.

## Main results

* `ProbabilityTheory.edge_silverstein_identity`: exact identity
  `m₀ * (1 + z * m₀ - edgeJ n hA m₀ z) = (-z * m₀) ^ 2 * edgeT1 n hA m₀ z 0`.
* `ProbabilityTheory.edge_expansion_master_identity`: exact 5-term decomposition of
  `n * (𝔼[companionStieltjes] - m₀) - edgeCorrection`.
* `ProbabilityTheory.exists_edge_expansion_bound`: uniform dimension-independent
  `O(n⁻¹/³ y⁻³⁵)` edge expansion bound valid for all `z` in an edge window with `0 < z.im`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology BigOperators
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Exact Silverstein–edge algebraic identities -/

section EdgeAlgebra

/-- Mixed Silverstein contraction factor interpolating between `m` and `m₀`. -/
def edgeJMix {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (m m₀ : ℂ) : ℂ :=
  ((n : ℂ)⁻¹) * ∑ i : Fin p,
    ((hA.isHermitian.eigenvalues i : ℂ) ^ 2 * m * m₀) /
      ((1 + (hA.isHermitian.eigenvalues i : ℂ) * m) *
        (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀))

/-- Definitional formula for `edgeJMix`. -/
theorem edgeJMix_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (m m₀ : ℂ) :
    edgeJMix n hA m m₀ = ((n : ℂ)⁻¹) * ∑ i : Fin p,
      ((hA.isHermitian.eigenvalues i : ℂ) ^ 2 * m * m₀) /
        ((1 + (hA.isHermitian.eigenvalues i : ℂ) * m) *
          (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀)) := rfl

/-- `edgeJMix` vanishes for `n = 0`. -/
@[simp] theorem edgeJMix_zero {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (m m₀ : ℂ) : edgeJMix 0 hA m m₀ = 0 := by
  simp [edgeJMix]

/-- On the diagonal `m = m₀`, `edgeJMix` coincides with `edgeJ`. -/
theorem edgeJMix_self {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {m z : ℂ} (hz : z ≠ 0)
    (hden : ∀ i : Fin p, 1 + (hA.isHermitian.eigenvalues i : ℂ) * m ≠ 0) :
    edgeJMix n hA m m = edgeJ n hA m z := by
  rw [edgeJMix_def, edgeJ_def, mul_left_comm ((-z * m) ^ 2) ((n : ℂ)⁻¹)]
  refine congrArg ((n : ℂ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set t : ℂ := (hA.isHermitian.eigenvalues i : ℂ)
  have h1 : (-z * m) * t - z = -z * (1 + t * m) := by ring
  rw [h1]
  have hne : -z * (1 + t * m) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hz) (hden i)
  field_simp [hne, hden i, hz]

private lemma one_add_eigenvalue_mul_ne_zero {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {w : ℂ} (hw : 0 < w.im) (i : Fin p) :
    1 + (hA.isHermitian.eigenvalues i : ℂ) * w ≠ 0 := by
  set t : ℝ := hA.isHermitian.eigenvalues i
  by_cases ht : t = 0
  · simp [ht]
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
    exact mul_ne_zero ht hw.ne' him

/-- **Exact Silverstein–edge identity**: for `m₀ = generalizedCompanionMPStieltjes (p / n) H_A z`,
`m₀ * (1 + z * m₀ - edgeJ n hA m₀ z) = (-z * m₀) ^ 2 * edgeT1 n hA m₀ z 0` on `ℂ⁺`. -/
theorem edge_silverstein_identity {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    let m₀ := generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z
    m₀ * (1 + z * m₀ - edgeJ n hA m₀ z) = (-z * m₀) ^ 2 * edgeT1 n hA m₀ z 0 := by
  intro m₀
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hH := isCompactNonnegProbMeasure_spectralMeasure hA
  have hc_nn : 0 ≤ (p : ℝ) / (n : ℝ) := by positivity
  have hm₀_im : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc_nn hH hz
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ by simp [h] at hm₀_im
  have hfix := neg_inv_generalizedCompanionMPStieltjes_eq hc_nn hH hz
  rw [Matrix.integral_spectralMeasure, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
    ← mul_assoc] at hfix
  have hpref : ((p : ℂ) / (n : ℂ)) * (p : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    field_simp [hp_ne, hn_ne]
  rw [hpref] at hfix
  have h1zm : 1 + z * m₀ = ((n : ℂ)⁻¹) * ∑ i : Fin p,
      ((hA.isHermitian.eigenvalues i : ℂ) * m₀) /
        (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀) := by
    have hmul := congrArg (fun w : ℂ ↦ m₀ * w) hfix
    rw [mul_neg, mul_inv_cancel₀ hm₀_ne, mul_sub] at hmul
    have hre : 1 + z * m₀ = m₀ * (((n : ℂ)⁻¹) * ∑ i : Fin p,
        (hA.isHermitian.eigenvalues i : ℂ) /
          (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀)) := by
      linear_combination -hmul
    rw [hre, mul_left_comm m₀ ((n : ℂ)⁻¹)]
    refine congrArg ((n : ℂ)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hden := one_add_eigenvalue_mul_ne_zero hA hm₀_im
  rw [← edgeJMix_self n hA hz_ne hden, h1zm, edgeJMix_def, edgeT1_def, ← mul_sub,
    ← Finset.sum_sub_distrib, mul_left_comm m₀ ((n : ℂ)⁻¹),
    mul_left_comm ((-z * m₀) ^ 2) ((n : ℂ)⁻¹)]
  refine congrArg ((n : ℂ)⁻¹ * ·) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set t : ℂ := (hA.isHermitian.eigenvalues i : ℂ)
  have hfac : (-z * m₀) * t - z = -z * (1 + t * m₀) := by ring
  have hne : -z * (1 + t * m₀) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hz_ne) (hden i)
  rw [hfac, zero_add, pow_one]
  field_simp [hne, hden i, hz_ne]
  ring

/-- **Exact fixed-point difference equation** relating `m = -detBeta / z` and `m₀`:
`(m - m₀) * (1 - edgeJMix n hA m m₀) = z * m * m₀ * Δ₁`. -/
theorem detBeta_sub_companionStieltjes_mul_one_sub_edgeJMix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW_meas : AEMeasurable W P)
    {z : ℂ} (hz : 0 < z.im) :
    let m := -detBeta P A W z / z
    let m₀ := generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z
    let Δ₁ := ((n : ℂ)⁻¹) * ∫ ω,
      (ofRealMat A * (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P
    (m - m₀) * (1 - edgeJMix n hA m m₀) = z * m * m₀ * Δ₁ := by
  intro m m₀ Δ₁
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hH := isCompactNonnegProbMeasure_spectralMeasure hA
  have hc_nn : 0 ≤ (p : ℝ) / (n : ℝ) := by positivity
  have hdet := detBeta_and_companionStieltjes_exact hn hA hW_meas hz
  have hm_im : 0 < m.im := hdet.1
  have hm₀_im : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc_nn hH hz
  have hm_ne : m ≠ 0 := fun h ↦ by simp [h] at hm_im
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ by simp [h] at hm₀_im
  have hfix₁ := hdet.2.2.1
  have hfix₀ := neg_inv_generalizedCompanionMPStieltjes_eq hc_nn hH hz
  have hpref : ((p : ℂ) / (n : ℂ)) * (p : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    field_simp [hp_ne, hn_ne]
  rw [Matrix.integral_spectralMeasure, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
    ← mul_assoc, hpref] at hfix₁ hfix₀
  have hsub : m₀⁻¹ - m⁻¹ = ((n : ℂ)⁻¹) * ∑ i : Fin p,
      ((hA.isHermitian.eigenvalues i : ℂ) / (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀) -
        (hA.isHermitian.eigenvalues i : ℂ) / (1 + (hA.isHermitian.eigenvalues i : ℂ) * m)) +
      z * Δ₁ := by
    rw [Finset.sum_sub_distrib, mul_sub]
    linear_combination hfix₁ - hfix₀
  have hmul := congrArg (fun w : ℂ ↦ m * m₀ * w) hsub
  have hlhs : m * m₀ * (m₀⁻¹ - m⁻¹) = m - m₀ := by field_simp [hm_ne, hm₀_ne]
  rw [hlhs, mul_add] at hmul
  have hsum_eq : m * m₀ * (((n : ℂ)⁻¹) * ∑ i : Fin p,
      ((hA.isHermitian.eigenvalues i : ℂ) / (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀) -
        (hA.isHermitian.eigenvalues i : ℂ) / (1 + (hA.isHermitian.eigenvalues i : ℂ) * m))) =
      (m - m₀) * edgeJMix n hA m m₀ := by
    rw [edgeJMix_def, mul_left_comm (m * m₀) ((n : ℂ)⁻¹),
      mul_left_comm (m - m₀) ((n : ℂ)⁻¹)]
    refine congrArg ((n : ℂ)⁻¹ * ·) ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd1 := one_add_eigenvalue_mul_ne_zero hA hm_im i
    have hd0 := one_add_eigenvalue_mul_ne_zero hA hm₀_im i
    rw [div_sub_div _ _ hd0 hd1, mul_div_assoc', mul_div_assoc']
    ring
  rw [hsum_eq] at hmul
  linear_combination hmul

/-- **Master 5-term edge expansion identity**: exact algebraic decomposition of
`n * (𝔼[companionStieltjes] - m₀) - edgeCorrection` plus coefficient perturbation. -/
theorem edge_expansion_master_identity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW_meas : AEMeasurable W P)
    (κBar : Fin p → ℝ) {z : ℂ} (hz : 0 < z.im)
    (h1J0 : 1 - edgeJ n hA (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z ≠ 0)
    (h1Jmix : 1 - edgeJMix n hA (-detBeta P A W z / z)
      (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
        (A.spectralMeasure hA.isHermitian : Measure ℝ) z) ≠ 0) :
    let m := -detBeta P A W z / z
    let m₀ := generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z
    let D := detResolvent P A W z
    let nΔ₀ := ∫ ω, (anisotropicResolvent A (W ω) z - D).trace ∂P
    let nΔ₁ := ∫ ω, (ofRealMat A * (anisotropicResolvent A (W ω) z - D)).trace ∂P
    let α_mix := m + (1 - edgeJMix n hA m m₀)⁻¹ * z * m * m₀
    let α₀ := m₀ + (1 - edgeJ n hA m₀ z)⁻¹ * z * m₀ ^ 2
    (n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) - m₀) -
        edgeCorrection n hA κBar m₀ z =
      (nΔ₀ - edgeE n hA κBar m z 0) +
      (edgeE n hA κBar m z 0 - edgeE n hA κBar m₀ z 0) +
      α_mix * (nΔ₁ - edgeE n hA κBar m z 1) +
      α_mix * (edgeE n hA κBar m z 1 - edgeE n hA κBar m₀ z 1) +
      (α_mix - α₀) * edgeE n hA κBar m₀ z 1 ∧
    α_mix - α₀ =
      (m - m₀) * (1 + z * m₀ * (1 - edgeJMix n hA m m₀)⁻¹) +
      z * m₀ ^ 2 * (edgeJMix n hA m m₀ - edgeJ n hA m₀ z) *
        ((1 - edgeJMix n hA m m₀)⁻¹ * (1 - edgeJ n hA m₀ z)⁻¹) := by
  intro m m₀ D nΔ₀ nΔ₁ α_mix α₀
  change 1 - edgeJ n hA m₀ z ≠ 0 at h1J0
  change 1 - edgeJMix n hA m m₀ ≠ 0 at h1Jmix
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdet := detBeta_and_companionStieltjes_exact hn hA hW_meas hz
  have hcomp : ∫ ω, companionStieltjes A (W ω) z ∂P =
      m + m * (((n : ℂ)⁻¹) * nΔ₁) + ((n : ℂ)⁻¹) * nΔ₀ := hdet.2.2.2
  have hm_sub : m - m₀ =
      (1 - edgeJMix n hA m m₀)⁻¹ * z * m * m₀ * (((n : ℂ)⁻¹) * nΔ₁) := by
    have h := detBeta_sub_companionStieltjes_mul_one_sub_edgeJMix hn hA hW_meas hz
    dsimp only at h
    calc m - m₀
        = (1 - edgeJMix n hA m m₀)⁻¹ * ((m - m₀) * (1 - edgeJMix n hA m m₀)) := by
          field_simp [h1Jmix]
      _ = (1 - edgeJMix n hA m m₀)⁻¹ * (z * m * m₀ * (((n : ℂ)⁻¹) * nΔ₁)) := by
          rw [h]
      _ = (1 - edgeJMix n hA m m₀)⁻¹ * z * m * m₀ * (((n : ℂ)⁻¹) * nΔ₁) := by ring
  have hLHS : (n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) - m₀) =
      nΔ₀ + α_mix * nΔ₁ := by
    rw [hcomp]
    have h1 : m + m * (((n : ℂ)⁻¹) * nΔ₁) + ((n : ℂ)⁻¹) * nΔ₀ - m₀ =
        (m - m₀) + m * (((n : ℂ)⁻¹) * nΔ₁) + ((n : ℂ)⁻¹) * nΔ₀ := by ring
    rw [h1, hm_sub]
    dsimp only [α_mix]
    field_simp [hn_ne]
    ring
  have hα₀ : α₀ = (-z * m₀) ^ 2 * (1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 0 := by
    have hsil := edge_silverstein_identity hn hA hz
    dsimp only at hsil
    dsimp only [α₀]
    calc m₀ + (1 - edgeJ n hA m₀ z)⁻¹ * z * m₀ ^ 2
        = (1 - edgeJ n hA m₀ z)⁻¹ * (m₀ * (1 + z * m₀ - edgeJ n hA m₀ z)) := by
          field_simp [h1J0]; ring
      _ = (1 - edgeJ n hA m₀ z)⁻¹ * ((-z * m₀) ^ 2 * edgeT1 n hA m₀ z 0) := by rw [hsil]
      _ = (-z * m₀) ^ 2 * (1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 0 := by ring
  refine ⟨?_, ?_⟩
  · rw [hLHS, edgeCorrection_def, ← hα₀]; ring
  · dsimp only [α_mix, α₀]
    field_simp [h1J0, h1Jmix]
    ring

end EdgeAlgebra

/-! ### Uniform Lipschitz bounds for `edgeJMix`, `edgeJ`, and `edgeE` -/

section EdgeLipschitz

private lemma norm_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℂ) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤
      ‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ := by
  have h : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [h]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])

private lemma sum_sq_eigenvectorUnitary_eq_one' {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (a : Fin p) :
    ∑ i : Fin p,
      ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i) ^ 2 = 1 := by
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  have hmul : (Uℝ * star Uℝ) a a = (1 : Matrix (Fin p) (Fin p) ℝ) a a :=
    congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M a a)
      (Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary)
  simpa [Uℝ, Matrix.mul_apply, Matrix.star_apply, sq] using hmul

private lemma norm_eig_inv_sub_le {t m m₀ z : ℂ} {Zmax u D : ℝ}
    (_ht0 : 0 ≤ ‖t‖) (htu : ‖t‖ ≤ u) (hz : ‖z‖ ≤ Zmax) (hD : 0 ≤ D)
    (hdm : ‖((-z * m) * t - z)⁻¹‖ ≤ D) (hdm₀ : ‖((-z * m₀) * t - z)⁻¹‖ ≤ D)
    (h1 : (-z * m) * t - z ≠ 0) (h0 : (-z * m₀) * t - z ≠ 0) :
    ‖((-z * m) * t - z)⁻¹ - ((-z * m₀) * t - z)⁻¹‖ ≤
      Zmax * u * D ^ 2 * ‖m - m₀‖ := by
  have hsub : ((-z * m) * t - z)⁻¹ - ((-z * m₀) * t - z)⁻¹ =
      ((-z * m) * t - z)⁻¹ * ((-z * m₀) * t - z)⁻¹ * (z * t * (m - m₀)) := by
    rw [inv_sub_inv h1 h0]
    field_simp [h1, h0]; ring
  rw [hsub, norm_mul, norm_mul, norm_mul, norm_mul]
  have hZ : 0 ≤ Zmax := (norm_nonneg z).trans hz
  have h1' : ‖((-z * m) * t - z)⁻¹‖ * ‖((-z * m₀) * t - z)⁻¹‖ ≤ D ^ 2 := by
    rw [sq]; exact mul_le_mul hdm hdm₀ (norm_nonneg _) hD
  calc _ ≤ D ^ 2 * (Zmax * u * ‖m - m₀‖) := by gcongr
    _ = Zmax * u * D ^ 2 * ‖m - m₀‖ := by ring

private lemma norm_sq_sub_sq_le {a b : ℂ} {M L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hdiff : ‖a - b‖ ≤ L * d) :
    ‖a ^ 2 - b ^ 2‖ ≤ (2 * M * L) * d := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, norm_mul]
  have hsum : ‖a + b‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
  exact (mul_le_mul hdiff hsum (norm_nonneg _) (mul_nonneg hL hd)).trans_eq (by ring)

private lemma norm_cube_sub_cube_le {a b : ℂ} {M L d : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hdiff : ‖a - b‖ ≤ L * d) :
    ‖a ^ 3 - b ^ 3‖ ≤ (3 * M ^ 2 * L) * d := by
  rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, norm_mul]
  have h1 : ‖a ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h2 : ‖a * b‖ ≤ M ^ 2 := by rw [norm_mul, sq]; exact mul_le_mul ha hb (norm_nonneg _) hM
  have h3 : ‖b ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hsum : ‖a ^ 2 + a * b + b ^ 2‖ ≤ 3 * M ^ 2 := by
    have := (norm_add_le (a ^ 2 + a * b) (b ^ 2)).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  exact (mul_le_mul hdiff hsum (norm_nonneg _) (mul_nonneg hL hd)).trans_eq (by ring)

private lemma eig_inv_bound {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {a₀ δ₀ : ℝ} (ha₀ : 0 < a₀) (hδ₀ : 0 < δ₀) {z w : ℂ} (hz_lo : a₀ / 2 ≤ ‖z‖)
    (hdw : ∀ i : Fin p, δ₀ / 2 ≤ ‖1 + (hA.isHermitian.eigenvalues i : ℂ) * w‖) (i : Fin p) :
    ‖((-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ ≤ ((a₀ / 2 * δ₀) / 2)⁻¹ ∧
      ((-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z) ≠ 0 := by
  have hfac : (-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z =
      -z * (1 + (hA.isHermitian.eigenvalues i : ℂ) * w) := by ring
  have hlo : (a₀ / 2 * δ₀) / 2 ≤ ‖(-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z‖ := by
    rw [hfac, norm_mul, norm_neg]
    calc (a₀ / 2 * δ₀) / 2 = (a₀ / 2) * (δ₀ / 2) := by ring
      _ ≤ ‖z‖ * ‖1 + (hA.isHermitian.eigenvalues i : ℂ) * w‖ :=
        mul_le_mul hz_lo (hdw i) (by positivity) (norm_nonneg z)
  have hne : (-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hlo; linarith [show 0 < (a₀ / 2 * δ₀) / 2 by positivity]
  exact ⟨by rw [norm_inv]; exact inv_anti₀ (by positivity) hlo, hne⟩

private lemma eig_pow_le_u1 {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {u : ℝ} (hAu : ‖A‖ ≤ u) {powC : ℕ} (hpow : powC ≤ 1) (i : Fin p) (k : ℕ) :
    ‖(hA.isHermitian.eigenvalues i : ℂ) ^ (powC + k)‖ ≤ (max 1 u) ^ (1 + k) := by
  have h0 : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have hu : hA.isHermitian.eigenvalues i ≤ u :=
    (eigenvalues_le_l2_opNorm_of_posSemidef hA i).trans hAu
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  calc (hA.isHermitian.eigenvalues i) ^ (powC + k)
      ≤ (max 1 u) ^ (powC + k) := pow_le_pow_left₀ h0 (hu.trans (le_max_right 1 u)) _
    _ ≤ (max 1 u) ^ (1 + k) := pow_le_pow_right₀ (le_max_left 1 u) (Nat.add_le_add_right hpow k)

private lemma avg_sum_le_cMax {p n : ℕ} (hn : 0 < n) {cMax M : ℝ}
    (hpn : (p : ℝ) / (n : ℝ) ≤ cMax) (hM : 0 ≤ M) {f : Fin p → ℂ}
    (hf : ∀ i : Fin p, ‖f i‖ ≤ M) :
    ‖(n : ℂ)⁻¹ * ∑ i : Fin p, f i‖ ≤ cMax * M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin p, f i‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin p, ‖f i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin p, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
    _ = ((p : ℝ) / (n : ℝ)) * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ cMax * M := mul_le_mul_of_nonneg_right hpn hM

private lemma edgeDiagA_norm_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {u D : ℝ} (hu : 0 ≤ u) (hAu : ‖A‖ ≤ u) {z w : ℂ}
    (hinv : ∀ i : Fin p, ‖((-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ ≤ D)
    (a : Fin p) : ‖edgeDiagA hA w z a‖ ≤ u * D := by
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  rw [edgeDiagA_def]
  calc ‖∑ i : Fin p, _‖ ≤ ∑ i : Fin p,
          ‖((Uℝ a i : ℝ) : ℂ) ^ 2 * (hA.isHermitian.eigenvalues i : ℂ) *
            ((-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin p, (Uℝ a i) ^ 2 * (u * D) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h0 := hA.eigenvalues_nonneg i
        have hhi := (eigenvalues_le_l2_opNorm_of_posSemidef hA i).trans hAu
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg h0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hhi (hinv i) (norm_nonneg _) hu) (sq_nonneg _)
    _ = u * D := by rw [← Finset.sum_mul, sum_sq_eigenvectorUnitary_eq_one' hA a, one_mul]

private lemma edgeDiagAC_norm_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {u D : ℝ} (hAu : ‖A‖ ≤ u) {z w : ℂ} {powC : ℕ} (hpow : powC ≤ 1)
    (hinv : ∀ i : Fin p, ‖((-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ ≤ D)
    (a : Fin p) : ‖edgeDiagAC hA w z powC a‖ ≤ (max 1 u) ^ 2 * D ^ 2 := by
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  rw [edgeDiagAC_def]
  calc ‖∑ i : Fin p, _‖ ≤ ∑ i : Fin p,
          ‖((Uℝ a i : ℝ) : ℂ) ^ 2 * (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
            ((-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin p, (Uℝ a i) ^ 2 * ((max 1 u) ^ 2 * D ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          mul_assoc]
        have hu1 : 0 ≤ (max 1 u) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa using eig_pow_le_u1 hA hAu hpow i 1)
            (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hinv i) 2)
            (by positivity) hu1)
          (sq_nonneg _)
    _ = (max 1 u) ^ 2 * D ^ 2 := by
        rw [← Finset.sum_mul, sum_sq_eigenvectorUnitary_eq_one' hA a, one_mul]

private lemma edge_blocks_norm_bounds
    {p n : ℕ} (hn : 0 < n) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {u cMax K4 Zmax D M1 c2 : ℝ} (hu : 0 ≤ u) (hcMax : 0 ≤ cMax) (hK4 : 0 ≤ K4)
    (hZmax : 0 ≤ Zmax) (hD : 0 ≤ D) (hM1 : 0 ≤ M1) (hc2 : 0 < c2)
    (hAu : ‖A‖ ≤ u) (hpn : (p : ℝ) / (n : ℝ) ≤ cMax)
    {κBar : Fin p → ℝ} (hκ : ∀ a : Fin p, |κBar a| ≤ K4)
    {z w : ℂ} (hz_hi : ‖z‖ ≤ Zmax) (hw : ‖w‖ ≤ M1) (hJw : c2 ≤ ‖1 - edgeJ n hA w z‖)
    (hinv : ∀ i : Fin p, ‖((-z * w) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ ≤ D) :
    let u1 : ℝ := max 1 u
    let B2 : ℝ := Zmax * M1
    let BT1 : ℝ := cMax * u1 ^ 2 * D ^ 2
    let BT2 : ℝ := c2⁻¹ * (cMax * u1 ^ 3 * D ^ 3)
    let BK : ℝ := cMax * K4 * (u * D) * (u1 ^ 2 * D ^ 2)
    let BK0 : ℝ := cMax * K4 * (u * D) ^ 2
    let B_E : ℝ := B2 ^ 2 * BT2 + B2 ^ 3 * (BT1 * (c2⁻¹ * BT1)) +
      B2 ^ 2 * BK + B2 ^ 3 * (BT1 * BK0)
    (∀ powC ≤ 1, ‖edgeT1 n hA w z powC‖ ≤ BT1 ∧ ‖edgeT2 n hA w z powC‖ ≤ BT2 ∧
      ‖edgeK n hA κBar w z powC‖ ≤ BK ∧ ‖edgeE n hA κBar w z powC‖ ≤ B_E) ∧
    ‖edgeK0 n hA κBar w z‖ ≤ BK0 := by
  intro u1 B2 BT1 BT2 BK BK0 B_E
  have hDA : ∀ a, ‖edgeDiagA hA w z a‖ ≤ u * D := edgeDiagA_norm_le hA hu hAu hinv
  have hK0 : ‖edgeK0 n hA κBar w z‖ ≤ BK0 := by
    rw [edgeK0_def]
    refine (avg_sum_le_cMax (M := K4 * (u * D) ^ 2) hn hpn (by positivity) fun a ↦ ?_).trans_eq
      (by dsimp only [BK0]; ring)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hκ a) (pow_le_pow_left₀ (norm_nonneg _) (hDA a) 2) (by positivity) hK4
  have hT1 : ∀ powC ≤ 1, ‖edgeT1 n hA w z powC‖ ≤ BT1 := fun powC hpow ↦ by
    rw [edgeT1_def]
    refine (avg_sum_le_cMax (M := u1 ^ 2 * D ^ 2) hn hpn (by positivity) fun i ↦ ?_).trans_eq
      (by dsimp only [BT1]; ring)
    rw [norm_mul]
    exact mul_le_mul (by simpa [u1] using eig_pow_le_u1 hA hAu hpow i 1)
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hinv i) 2)
      (by positivity) (by positivity)
  have hT2 : ∀ powC ≤ 1, ‖edgeT2 n hA w z powC‖ ≤ BT2 := fun powC hpow ↦ by
    rw [edgeT2_def, norm_mul, norm_inv]
    refine mul_le_mul (inv_anti₀ hc2 hJw) ?_ (norm_nonneg _) (by positivity)
    refine (avg_sum_le_cMax (M := u1 ^ 3 * D ^ 3) hn hpn (by positivity) fun i ↦ ?_).trans_eq
      (by ring)
    rw [norm_mul]
    exact mul_le_mul (by simpa [u1] using eig_pow_le_u1 hA hAu hpow i 2)
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hinv i) 3)
      (by positivity) (by positivity)
  have hK : ∀ powC ≤ 1, ‖edgeK n hA κBar w z powC‖ ≤ BK := fun powC hpow ↦ by
    have hDAC := edgeDiagAC_norm_le hA hAu hpow hinv
    rw [edgeK_def]
    refine (avg_sum_le_cMax (M := K4 * (u * D) * (u1 ^ 2 * D ^ 2)) hn hpn (by positivity)
      fun a ↦ ?_).trans_eq (by dsimp only [BK]; ring)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul (hκ a) (hDA a) (norm_nonneg _) hK4) (hDAC a)
      (norm_nonneg _) (by positivity)
  have hbw : ‖-z * w‖ ≤ B2 := by
    rw [norm_mul, norm_neg]; exact mul_le_mul hz_hi hw (norm_nonneg _) hZmax
  refine ⟨fun powC hpow ↦ ⟨hT1 powC hpow, hT2 powC hpow, hK powC hpow, ?_⟩, hK0⟩
  rw [edgeE_def]
  have h1 : ‖(-z * w) ^ 2 * edgeT2 n hA w z powC‖ ≤ B2 ^ 2 * BT2 := by
    rw [norm_mul, norm_pow]; have := hT2 powC hpow; gcongr
  have h2 : ‖(-z * w) ^ 3 * edgeT1 n hA w z powC *
      ((1 - edgeJ n hA w z)⁻¹ * edgeT1 n hA w z 1)‖ ≤ B2 ^ 3 * (BT1 * (c2⁻¹ * BT1)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv]
    have := hT1 powC hpow; have := hT1 1 le_rfl; have := inv_anti₀ hc2 hJw
    calc _ ≤ B2 ^ 3 * BT1 * (c2⁻¹ * BT1) := by gcongr
      _ = _ := by ring
  have h3 : ‖(-z * w) ^ 2 * edgeK n hA κBar w z powC‖ ≤ B2 ^ 2 * BK := by
    rw [norm_mul, norm_pow]; have := hK powC hpow; gcongr
  have h4 : ‖(-z * w) ^ 3 * edgeT1 n hA w z powC * edgeK0 n hA κBar w z‖ ≤
      B2 ^ 3 * (BT1 * BK0) := by
    rw [norm_mul, norm_mul, norm_pow]; have := hT1 powC hpow
    calc _ ≤ B2 ^ 3 * BT1 * BK0 := by gcongr
      _ = _ := by ring
  have htri : ∀ a b c d : ℂ, ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦
    (norm_sub_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add (norm_sub_le _ _) le_rfl) le_rfl
  exact (htri _ _ _ _).trans (by dsimp only [B_E]; linarith [h1, h2, h3, h4])

private lemma edge_J_lipschitz
    {p n : ℕ} (hn : 0 < n) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {u cMax δ₀ M₀ : ℝ} (hu : 0 ≤ u) (hcMax : 0 ≤ cMax) (hδ₀ : 0 < δ₀) (hM₀ : 0 < M₀)
    (hAu : ‖A‖ ≤ u) (hpn : (p : ℝ) / (n : ℝ) ≤ cMax) {z m₀ m : ℂ} (hz_ne : z ≠ 0)
    (hm₀ : ‖m₀‖ ≤ M₀) (hm : ‖m‖ ≤ M₀ + 1)
    (hden₀ : ∀ i : Fin p, δ₀ ≤ ‖1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀‖)
    (hdenm : ∀ i : Fin p, δ₀ / 2 ≤ ‖1 + (hA.isHermitian.eigenvalues i : ℂ) * m‖) :
    ‖edgeJMix n hA m m₀ - edgeJ n hA m₀ z‖ ≤
      (8 * cMax * u ^ 2 * (M₀ + 1) / δ₀ ^ 3) * ‖m - m₀‖ ∧
    ‖edgeJ n hA m z - edgeJ n hA m₀ z‖ ≤
      (8 * cMax * u ^ 2 * (M₀ + 1) / δ₀ ^ 3) * ‖m - m₀‖ := by
  have heig : ∀ i : Fin p, 0 ≤ hA.isHermitian.eigenvalues i ∧
      hA.isHermitian.eigenvalues i ≤ u := fun i ↦
    ⟨hA.eigenvalues_nonneg i, (eigenvalues_le_l2_opNorm_of_posSemidef hA i).trans hAu⟩
  have hden₀_ne : ∀ i : Fin p, 1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀ ≠ 0 := fun i h ↦ by
    have := hden₀ i; rw [h, norm_zero] at this; linarith
  have hdenm_ne : ∀ i : Fin p, 1 + (hA.isHermitian.eigenvalues i : ℂ) * m ≠ 0 := fun i h ↦ by
    have := hdenm i; rw [h, norm_zero] at this; linarith
  constructor
  · rw [← edgeJMix_self n hA hz_ne hden₀_ne, edgeJMix_def, edgeJMix_def, ← mul_sub,
      ← Finset.sum_sub_distrib]
    have hbd := avg_sum_le_cMax (M := 2 * u ^ 2 * M₀ / δ₀ ^ 3 * ‖m - m₀‖) hn hpn (by positivity)
      (f := fun i : Fin p ↦
        (hA.isHermitian.eigenvalues i : ℂ) ^ 2 * m * m₀ /
          ((1 + (hA.isHermitian.eigenvalues i : ℂ) * m) *
            (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀)) -
        (hA.isHermitian.eigenvalues i : ℂ) ^ 2 * m₀ * m₀ /
          ((1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀) *
            (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀))) fun i ↦ by
      set t : ℂ := (hA.isHermitian.eigenvalues i : ℂ)
      have hterm : t ^ 2 * m * m₀ / ((1 + t * m) * (1 + t * m₀)) -
          t ^ 2 * m₀ * m₀ / ((1 + t * m₀) * (1 + t * m₀)) =
          t ^ 2 * m₀ * (m - m₀) / ((1 + t * m) * (1 + t * m₀) ^ 2) := by
        have h1 := hdenm_ne i; have h0 := hden₀_ne i
        have h10 : (1 + t * m) * (1 + t * m₀) ≠ 0 := mul_ne_zero h1 h0
        have h00 : (1 + t * m₀) * (1 + t * m₀) ≠ 0 := mul_ne_zero h0 h0
        rw [div_sub_div _ _ h10 h00]
        have hnum : t ^ 2 * m * m₀ * ((1 + t * m₀) * (1 + t * m₀)) -
            (1 + t * m) * (1 + t * m₀) * (t ^ 2 * m₀ * m₀) =
            (t ^ 2 * m₀ * (m - m₀)) * (1 + t * m₀) := by ring
        have hden : (1 + t * m) * (1 + t * m₀) * ((1 + t * m₀) * (1 + t * m₀)) =
            ((1 + t * m) * (1 + t * m₀) ^ 2) * (1 + t * m₀) := by ring
        rw [hnum, hden, mul_div_mul_right _ _ h0]
      rw [hterm, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (heig i).1]
      have hnum : (hA.isHermitian.eigenvalues i) ^ 2 * ‖m₀‖ * ‖m - m₀‖ ≤
          u ^ 2 * M₀ * ‖m - m₀‖ := by
        have h0i := (heig i).1; have hui := (heig i).2; gcongr
      have hden_lo : δ₀ ^ 3 / 2 ≤ ‖1 + t * m‖ * ‖1 + t * m₀‖ ^ 2 := by
        calc δ₀ ^ 3 / 2 = (δ₀ / 2) * δ₀ ^ 2 := by ring
          _ ≤ ‖1 + t * m‖ * ‖1 + t * m₀‖ ^ 2 :=
            mul_le_mul (hdenm i) (pow_le_pow_left₀ hδ₀.le (hden₀ i) 2) (by positivity)
              (norm_nonneg _)
      calc _ ≤ (u ^ 2 * M₀ * ‖m - m₀‖) / (δ₀ ^ 3 / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden_lo
        _ = 2 * u ^ 2 * M₀ / δ₀ ^ 3 * ‖m - m₀‖ := by ring
    refine hbd.trans ?_
    have hcoeff : cMax * (2 * u ^ 2 * M₀ / δ₀ ^ 3) ≤ 8 * cMax * u ^ 2 * (M₀ + 1) / δ₀ ^ 3 := by
      have h1 : 2 * M₀ ≤ 8 * (M₀ + 1) := by linarith
      calc cMax * (2 * u ^ 2 * M₀ / δ₀ ^ 3) = (2 * M₀) * (cMax * u ^ 2 / δ₀ ^ 3) := by ring
        _ ≤ (8 * (M₀ + 1)) * (cMax * u ^ 2 / δ₀ ^ 3) := mul_le_mul_of_nonneg_right h1
          (div_nonneg (mul_nonneg hcMax (pow_nonneg hu 2)) (by positivity))
        _ = 8 * cMax * u ^ 2 * (M₀ + 1) / δ₀ ^ 3 := by ring
    calc cMax * (2 * u ^ 2 * M₀ / δ₀ ^ 3 * ‖m - m₀‖)
        = (cMax * (2 * u ^ 2 * M₀ / δ₀ ^ 3)) * ‖m - m₀‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  · rw [← edgeJMix_self n hA hz_ne hdenm_ne, ← edgeJMix_self n hA hz_ne hden₀_ne,
      edgeJMix_def, edgeJMix_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (avg_sum_le_cMax (M := 8 * u ^ 2 * (M₀ + 1) / δ₀ ^ 3 * ‖m - m₀‖) hn hpn (by positivity)
      fun i ↦ ?_).trans_eq (by ring)
    set t : ℂ := (hA.isHermitian.eigenvalues i : ℂ)
    have hterm : t ^ 2 * m * m / ((1 + t * m) * (1 + t * m)) -
        t ^ 2 * m₀ * m₀ / ((1 + t * m₀) * (1 + t * m₀)) =
        t ^ 2 * ((m - m₀) / ((1 + t * m) * (1 + t * m₀))) *
          (m / (1 + t * m) + m₀ / (1 + t * m₀)) := by
      have h1 := hdenm_ne i; have h0 := hden₀_ne i
      have hdiff : m / (1 + t * m) - m₀ / (1 + t * m₀) =
          (m - m₀) / ((1 + t * m) * (1 + t * m₀)) := by
        rw [div_sub_div _ _ h1 h0]; congr 1; ring
      rw [← hdiff, ← sq (1 + t * m), ← sq (1 + t * m₀)]
      have hsq : ∀ a b : ℂ, t ^ 2 * a * a / b ^ 2 = t ^ 2 * (a / b) ^ 2 := fun a b ↦ by
        rw [div_pow]; ring
      rw [hsq m (1 + t * m), hsq m₀ (1 + t * m₀)]; ring
    rw [hterm, norm_mul, norm_mul, norm_pow, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (heig i).1]
    have hfac1 : ‖m - m₀‖ / (‖1 + t * m‖ * ‖1 + t * m₀‖) ≤ (2 / δ₀ ^ 2) * ‖m - m₀‖ := by
      have hd : δ₀ ^ 2 / 2 ≤ ‖1 + t * m‖ * ‖1 + t * m₀‖ := by
        calc δ₀ ^ 2 / 2 = (δ₀ / 2) * δ₀ := by ring
          _ ≤ ‖1 + t * m‖ * ‖1 + t * m₀‖ :=
            mul_le_mul (hdenm i) (hden₀ i) hδ₀.le (norm_nonneg _)
      calc _ ≤ ‖m - m₀‖ / (δ₀ ^ 2 / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hd
        _ = (2 / δ₀ ^ 2) * ‖m - m₀‖ := by ring
    have hfac2 : ‖m / (1 + t * m) + m₀ / (1 + t * m₀)‖ ≤ 4 * (M₀ + 1) / δ₀ := by
      calc ‖_‖ ≤ ‖m / (1 + t * m)‖ + ‖m₀ / (1 + t * m₀)‖ := norm_add_le _ _
        _ = ‖m‖ / ‖1 + t * m‖ + ‖m₀‖ / ‖1 + t * m₀‖ := by rw [norm_div, norm_div]
        _ ≤ (M₀ + 1) / (δ₀ / 2) + (M₀ + 1) / δ₀ :=
          add_le_add (div_le_div₀ (by positivity) hm (by positivity) (hdenm i))
            (div_le_div₀ (by positivity) (hm₀.trans (by linarith)) hδ₀ (hden₀ i))
        _ ≤ 4 * (M₀ + 1) / δ₀ := by
          rw [show (M₀ + 1) / (δ₀ / 2) + (M₀ + 1) / δ₀ = 3 * (M₀ + 1) / δ₀ by ring]
          exact div_le_div_of_nonneg_right (by linarith) hδ₀.le
    calc _ ≤ u ^ 2 * ((2 / δ₀ ^ 2) * ‖m - m₀‖) * (4 * (M₀ + 1) / δ₀) := by
          have h0i := (heig i).1; have hui := (heig i).2; gcongr
      _ = 8 * u ^ 2 * (M₀ + 1) / δ₀ ^ 3 * ‖m - m₀‖ := by ring

private lemma edge_E_lipschitz_blocks
    {p n : ℕ} (hn : 0 < n) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {u cMax K4 Zmax D c2 L_J : ℝ} (hu : 0 ≤ u) (hK4 : 0 ≤ K4)
    (hZmax : 0 < Zmax) (hD : 0 < D) (hc2 : 0 < c2) (hLJ : 0 ≤ L_J)
    (hAu : ‖A‖ ≤ u) (hpn : (p : ℝ) / (n : ℝ) ≤ cMax)
    {κBar : Fin p → ℝ} (hκ : ∀ a : Fin p, |κBar a| ≤ K4)
    {z m₀ m : ℂ} (hz_hi : ‖z‖ ≤ Zmax)
    (hinv_m : ∀ i : Fin p, ‖((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ ≤ D ∧
      ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z) ≠ 0)
    (hinv_0 : ∀ i : Fin p, ‖((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ ≤ D ∧
      ((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z) ≠ 0)
    (h1Jm_lo : c2 ≤ ‖1 - edgeJ n hA m z‖) (hJ₀_c2 : c2 ≤ ‖1 - edgeJ n hA m₀ z‖)
    (hJ_lip : ‖edgeJ n hA m z - edgeJ n hA m₀ z‖ ≤ L_J * ‖m - m₀‖) :
    let u1 := max 1 u
    let LD1 := Zmax * u * D ^ 2
    let LD2 := 2 * D * LD1
    let LD3 := 3 * D ^ 2 * LD1
    let LT1 := cMax * u1 ^ 2 * LD2
    let BS3 := cMax * u1 ^ 3 * D ^ 3
    let LS3 := cMax * u1 ^ 3 * LD3
    let LT2 := c2⁻¹ ^ 2 * L_J * BS3 + c2⁻¹ * LS3
    let BDA := u * D
    let LDA := u * LD1
    let BDAC := u1 ^ 2 * D ^ 2
    let LDAC := u1 ^ 2 * LD2
    let LK := cMax * K4 * (LDA * BDAC + BDA * LDAC)
    let LK0 := cMax * K4 * (2 * BDA * LDA)
    (∀ k ≤ 1, ‖edgeT1 n hA m z k - edgeT1 n hA m₀ z k‖ ≤ LT1 * ‖m - m₀‖) ∧
    (∀ k ≤ 1, ‖edgeT2 n hA m z k - edgeT2 n hA m₀ z k‖ ≤ LT2 * ‖m - m₀‖) ∧
    (∀ k ≤ 1, ‖edgeK n hA κBar m z k - edgeK n hA κBar m₀ z k‖ ≤ LK * ‖m - m₀‖) ∧
    ‖edgeK0 n hA κBar m z - edgeK0 n hA κBar m₀ z‖ ≤ LK0 * ‖m - m₀‖ ∧
    ‖(1 - edgeJ n hA m z)⁻¹ - (1 - edgeJ n hA m₀ z)⁻¹‖ ≤ (c2⁻¹ ^ 2 * L_J) * ‖m - m₀‖ := by
  intro u1 LD1 LD2 LD3 LT1 BS3 LS3 LT2 BDA LDA BDAC LDAC LK LK0
  have heig : ∀ i : Fin p, 0 ≤ hA.isHermitian.eigenvalues i ∧
      hA.isHermitian.eigenvalues i ≤ u := fun i ↦
    ⟨hA.eigenvalues_nonneg i, (eigenvalues_le_l2_opNorm_of_posSemidef hA i).trans hAu⟩
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  have hd1 : ∀ i : Fin p,
      ‖((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ -
        ((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹‖ ≤ LD1 * ‖m - m₀‖ := fun i ↦ by
    have hti : ‖(hA.isHermitian.eigenvalues i : ℂ)‖ ≤ u := by
      rw [Complex.norm_real, Real.norm_of_nonneg (heig i).1]; exact (heig i).2
    exact norm_eig_inv_sub_le (norm_nonneg _) hti hz_hi hD.le
      (hinv_m i).1 (hinv_0 i).1 (hinv_m i).2 (hinv_0 i).2
  have hd2 : ∀ i : Fin p,
      ‖((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2 -
        ((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2‖ ≤ LD2 * ‖m - m₀‖ := fun i ↦
    norm_sq_sub_sq_le (by positivity) (norm_nonneg _) (hinv_m i).1 (hinv_0 i).1 (hd1 i)
  have hd3 : ∀ i : Fin p,
      ‖((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 3 -
        ((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 3‖ ≤ LD3 * ‖m - m₀‖ := fun i ↦
    norm_cube_sub_cube_le hD.le (by positivity) (norm_nonneg _) (hinv_m i).1 (hinv_0 i).1 (hd1 i)
  have hT1_lip : ∀ k ≤ 1, ‖edgeT1 n hA m z k - edgeT1 n hA m₀ z k‖ ≤ LT1 * ‖m - m₀‖ := fun k hk ↦ by
    rw [edgeT1_def, edgeT1_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (avg_sum_le_cMax (M := u1 ^ 2 * (LD2 * ‖m - m₀‖)) hn hpn (by positivity)
      fun i ↦ ?_).trans_eq (by dsimp only [LT1]; ring)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (by simpa [u1] using eig_pow_le_u1 hA hAu hk i 1) (hd2 i)
      (norm_nonneg _) (by positivity)
  have hJinv_lip : ‖(1 - edgeJ n hA m z)⁻¹ - (1 - edgeJ n hA m₀ z)⁻¹‖ ≤
      (c2⁻¹ ^ 2 * L_J) * ‖m - m₀‖ := by
    have h1m : 1 - edgeJ n hA m z ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1Jm_lo; linarith
    have h10 : 1 - edgeJ n hA m₀ z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hJ₀_c2; linarith
    rw [show (1 - edgeJ n hA m z)⁻¹ - (1 - edgeJ n hA m₀ z)⁻¹ =
        (1 - edgeJ n hA m z)⁻¹ * (1 - edgeJ n hA m₀ z)⁻¹ *
          (edgeJ n hA m z - edgeJ n hA m₀ z) by field_simp [h1m, h10]; ring,
      norm_mul, norm_mul, norm_inv, norm_inv]
    have h_inv_m' : ‖1 - edgeJ n hA m z‖⁻¹ ≤ c2⁻¹ := inv_anti₀ hc2 h1Jm_lo
    have h_inv_0' : ‖1 - edgeJ n hA m₀ z‖⁻¹ ≤ c2⁻¹ := inv_anti₀ hc2 hJ₀_c2
    calc _ ≤ c2⁻¹ * c2⁻¹ * (L_J * ‖m - m₀‖) := by gcongr
      _ = (c2⁻¹ ^ 2 * L_J) * ‖m - m₀‖ := by ring
  have hT2_lip : ∀ k ≤ 1, ‖edgeT2 n hA m z k - edgeT2 n hA m₀ z k‖ ≤ LT2 * ‖m - m₀‖ := fun k hk ↦ by
    rw [edgeT2_def, edgeT2_def]
    set S_m := (n : ℂ)⁻¹ * ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ (k + 2) *
      ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 3
    set S_0 := (n : ℂ)⁻¹ * ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ (k + 2) *
      ((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 3
    have hSm : ‖S_m‖ ≤ BS3 := by
      refine (avg_sum_le_cMax (M := u1 ^ 3 * D ^ 3) hn hpn (by positivity) fun i ↦ ?_).trans_eq
        (by dsimp only [BS3]; ring)
      rw [norm_mul]
      exact mul_le_mul (by simpa [u1] using eig_pow_le_u1 hA hAu hk i 2)
        (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hinv_m i).1 3)
        (by positivity) (by positivity)
    have hSdiff : ‖S_m - S_0‖ ≤ LS3 * ‖m - m₀‖ := by
      dsimp only [S_m, S_0]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine (avg_sum_le_cMax (M := u1 ^ 3 * (LD3 * ‖m - m₀‖)) hn hpn (by positivity)
        fun i ↦ ?_).trans_eq (by dsimp only [LS3]; ring)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (by simpa [u1] using eig_pow_le_u1 hA hAu hk i 2) (hd3 i)
        (norm_nonneg _) (by positivity)
    calc _ ≤ ‖(1 - edgeJ n hA m z)⁻¹ - (1 - edgeJ n hA m₀ z)⁻¹‖ * ‖S_m‖ +
            ‖(1 - edgeJ n hA m₀ z)⁻¹‖ * ‖S_m - S_0‖ := norm_mul_sub_mul_le _ _ _ _
      _ ≤ ((c2⁻¹ ^ 2 * L_J) * ‖m - m₀‖) * BS3 + c2⁻¹ * (LS3 * ‖m - m₀‖) := by
          rw [norm_inv]
          exact add_le_add (mul_le_mul hJinv_lip hSm (norm_nonneg _) (by positivity))
            (mul_le_mul (inv_anti₀ hc2 hJ₀_c2) hSdiff (norm_nonneg _) (by positivity))
      _ = LT2 * ‖m - m₀‖ := by dsimp only [LT2]; ring
  have hDA_lip : ∀ a : Fin p,
      ‖edgeDiagA hA m z a - edgeDiagA hA m₀ z a‖ ≤ LDA * ‖m - m₀‖ := fun a ↦ by
    rw [edgeDiagA_def, edgeDiagA_def, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin p, _‖ ≤ ∑ i : Fin p,
            ‖((Uℝ a i : ℝ) : ℂ) ^ 2 * (hA.isHermitian.eigenvalues i : ℂ) *
              (((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ -
                ((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_); congr 1; ring
      _ ≤ ∑ i : Fin p, (Uℝ a i) ^ 2 * (LDA * ‖m - m₀‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (heig i).1, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul (heig i).2 (hd1 i) (norm_nonneg _) hu).trans_eq
              (by dsimp only [LDA]; ring)) (sq_nonneg _)
      _ = LDA * ‖m - m₀‖ := by
          rw [← Finset.sum_mul, sum_sq_eigenvectorUnitary_eq_one' hA a, one_mul]
  have hK_lip : ∀ k ≤ 1, ‖edgeK n hA κBar m z k - edgeK n hA κBar m₀ z k‖ ≤ LK * ‖m - m₀‖ :=
      fun k hk ↦ by
    have hDAC_bd := edgeDiagAC_norm_le hA hAu hk (fun i ↦ (hinv_m i).1)
    have hDA0_bd := edgeDiagA_norm_le hA hu hAu (fun i ↦ (hinv_0 i).1)
    have hDAC_lip : ∀ a : Fin p,
        ‖edgeDiagAC hA m z k a - edgeDiagAC hA m₀ z k a‖ ≤ LDAC * ‖m - m₀‖ := fun a ↦ by
      rw [edgeDiagAC_def, edgeDiagAC_def, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin p, _‖ ≤ ∑ i : Fin p,
              ‖((Uℝ a i : ℝ) : ℂ) ^ 2 * (hA.isHermitian.eigenvalues i : ℂ) ^ (k + 1) *
                (((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2 -
                  ((-z * m₀) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2)‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_); congr 1; ring
        _ ≤ ∑ i : Fin p, (Uℝ a i) ^ 2 * (LDAC * ‖m - m₀‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul (by simpa [u1] using eig_pow_le_u1 hA hAu hk i 1) (hd2 i)
                (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [LDAC]; ring))
              (sq_nonneg _)
        _ = LDAC * ‖m - m₀‖ := by
            rw [← Finset.sum_mul, sum_sq_eigenvectorUnitary_eq_one' hA a, one_mul]
    rw [edgeK_def, edgeK_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (avg_sum_le_cMax (M := K4 * (LDA * BDAC + BDA * LDAC) * ‖m - m₀‖) hn hpn (by positivity)
      fun a ↦ ?_).trans_eq (by dsimp only [LK]; ring)
    rw [show (κBar a : ℂ) * edgeDiagA hA m z a * edgeDiagAC hA m z k a -
          (κBar a : ℂ) * edgeDiagA hA m₀ z a * edgeDiagAC hA m₀ z k a =
        (κBar a : ℂ) * (edgeDiagA hA m z a * edgeDiagAC hA m z k a -
          edgeDiagA hA m₀ z a * edgeDiagAC hA m₀ z k a) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod : ‖edgeDiagA hA m z a * edgeDiagAC hA m z k a -
        edgeDiagA hA m₀ z a * edgeDiagAC hA m₀ z k a‖ ≤
        (LDA * BDAC + BDA * LDAC) * ‖m - m₀‖ := by
      calc _ ≤ ‖edgeDiagA hA m z a - edgeDiagA hA m₀ z a‖ * ‖edgeDiagAC hA m z k a‖ +
              ‖edgeDiagA hA m₀ z a‖ * ‖edgeDiagAC hA m z k a - edgeDiagAC hA m₀ z k a‖ :=
            norm_mul_sub_mul_le _ _ _ _
        _ ≤ (LDA * ‖m - m₀‖) * BDAC + BDA * (LDAC * ‖m - m₀‖) :=
            add_le_add (mul_le_mul (hDA_lip a) (hDAC_bd a) (norm_nonneg _) (by positivity))
              (mul_le_mul (hDA0_bd a) (hDAC_lip a) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    exact (mul_le_mul (hκ a) hprod (norm_nonneg _) hK4).trans_eq (by ring)
  have hK0_lip : ‖edgeK0 n hA κBar m z - edgeK0 n hA κBar m₀ z‖ ≤ LK0 * ‖m - m₀‖ := by
    have hDAm_bd := edgeDiagA_norm_le hA hu hAu (fun i ↦ (hinv_m i).1)
    have hDA0_bd := edgeDiagA_norm_le hA hu hAu (fun i ↦ (hinv_0 i).1)
    rw [edgeK0_def, edgeK0_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (avg_sum_le_cMax (M := K4 * (2 * BDA * LDA) * ‖m - m₀‖) hn hpn (by positivity)
      fun a ↦ ?_).trans_eq (by dsimp only [LK0]; ring)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show edgeDiagA hA m z a ^ 2 - edgeDiagA hA m₀ z a ^ 2 =
        (edgeDiagA hA m z a - edgeDiagA hA m₀ z a) *
          (edgeDiagA hA m z a + edgeDiagA hA m₀ z a) by ring, norm_mul]
    have hsum : ‖edgeDiagA hA m z a + edgeDiagA hA m₀ z a‖ ≤ 2 * BDA :=
      (norm_add_le _ _).trans (by linarith [hDAm_bd a, hDA0_bd a])
    calc _ ≤ K4 * ((LDA * ‖m - m₀‖) * (2 * BDA)) :=
          mul_le_mul (hκ a) (mul_le_mul (hDA_lip a) hsum (norm_nonneg _) (by positivity))
            (by positivity) hK4
      _ = K4 * (2 * BDA * LDA) * ‖m - m₀‖ := by ring
  exact ⟨hT1_lip, hT2_lip, hK_lip, hK0_lip, hJinv_lip⟩

private lemma edge_E_lipschitz_combine
    {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {κBar : Fin p → ℝ} {z m₀ m : ℂ} {powC : ℕ} (hpow : powC ≤ 1)
    {Zmax B2 c2 BT1 BT2 BK BK0 LT1 LT2 LK LK0 LJinv : ℝ}
    (hZmax : 0 ≤ Zmax) (hB2 : 0 ≤ B2) (hc2 : 0 < c2) (hBT1 : 0 ≤ BT1)
    (hLT1 : 0 ≤ LT1) (hLJinv : 0 ≤ LJinv)
    (hz_hi : ‖z‖ ≤ Zmax) (hbm : ‖-z * m‖ ≤ B2) (hbm₀ : ‖-z * m₀‖ ≤ B2)
    (h1Jm_lo : c2 ≤ ‖1 - edgeJ n hA m z‖) (hJ₀_c2 : c2 ≤ ‖1 - edgeJ n hA m₀ z‖)
    (hT1m : ∀ k ≤ 1, ‖edgeT1 n hA m z k‖ ≤ BT1) (hT10 : ∀ k ≤ 1, ‖edgeT1 n hA m₀ z k‖ ≤ BT1)
    (hT2m : ‖edgeT2 n hA m z powC‖ ≤ BT2) (hKm : ‖edgeK n hA κBar m z powC‖ ≤ BK)
    (hK0m : ‖edgeK0 n hA κBar m z‖ ≤ BK0)
    (hT1_lip : ∀ k ≤ 1, ‖edgeT1 n hA m z k - edgeT1 n hA m₀ z k‖ ≤ LT1 * ‖m - m₀‖)
    (hT2_lip : ‖edgeT2 n hA m z powC - edgeT2 n hA m₀ z powC‖ ≤ LT2 * ‖m - m₀‖)
    (hK_lip : ‖edgeK n hA κBar m z powC - edgeK n hA κBar m₀ z powC‖ ≤ LK * ‖m - m₀‖)
    (hK0_lip : ‖edgeK0 n hA κBar m z - edgeK0 n hA κBar m₀ z‖ ≤ LK0 * ‖m - m₀‖)
    (hJinv_lip : ‖(1 - edgeJ n hA m z)⁻¹ - (1 - edgeJ n hA m₀ z)⁻¹‖ ≤ LJinv * ‖m - m₀‖) :
    let LBsq := 2 * B2 * Zmax
    let LBcu := 3 * B2 ^ 2 * Zmax
    let BJT1 := c2⁻¹ * BT1
    let LJT1 := LJinv * BT1 + c2⁻¹ * LT1
    let BT1JT1 := BT1 * BJT1
    let LT1JT1 := LT1 * BJT1 + BT1 * LJT1
    let BT1K0 := BT1 * BK0
    let LT1K0 := LT1 * BK0 + BT1 * LK0
    ‖edgeE n hA κBar m z powC - edgeE n hA κBar m₀ z powC‖ ≤
      ((LBsq * BT2 + B2 ^ 2 * LT2) + (LBcu * BT1JT1 + B2 ^ 3 * LT1JT1) +
        (LBsq * BK + B2 ^ 2 * LK) + (LBcu * BT1K0 + B2 ^ 3 * LT1K0)) * ‖m - m₀‖ := by
  intro LBsq LBcu BJT1 LJT1 BT1JT1 LT1JT1 BT1K0 LT1K0
  have hb_diff : ‖(-z * m) - (-z * m₀)‖ ≤ Zmax * ‖m - m₀‖ := by
    rw [show (-z * m) - (-z * m₀) = -z * (m - m₀) by ring, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right hz_hi (norm_nonneg _)
  have hbsq_lip : ‖(-z * m) ^ 2 - (-z * m₀) ^ 2‖ ≤ LBsq * ‖m - m₀‖ :=
    norm_sq_sub_sq_le hZmax (norm_nonneg _) hbm hbm₀ hb_diff
  have hbcu_lip : ‖(-z * m) ^ 3 - (-z * m₀) ^ 3‖ ≤ LBcu * ‖m - m₀‖ :=
    norm_cube_sub_cube_le hB2 hZmax (norm_nonneg _) hbm hbm₀ hb_diff
  have hJT1_bd : ‖(1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1‖ ≤ BJT1 := by
    rw [norm_mul, norm_inv]
    exact mul_le_mul (inv_anti₀ hc2 h1Jm_lo) (hT1m 1 le_rfl) (norm_nonneg _) (by positivity)
  have hJT1_lip : ‖(1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1 -
      (1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 1‖ ≤ LJT1 * ‖m - m₀‖ := by
    calc _ ≤ ‖(1 - edgeJ n hA m z)⁻¹ - (1 - edgeJ n hA m₀ z)⁻¹‖ * ‖edgeT1 n hA m z 1‖ +
            ‖(1 - edgeJ n hA m₀ z)⁻¹‖ * ‖edgeT1 n hA m z 1 - edgeT1 n hA m₀ z 1‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ (LJinv * ‖m - m₀‖) * BT1 + c2⁻¹ * (LT1 * ‖m - m₀‖) := by
          rw [norm_inv]
          exact add_le_add (mul_le_mul hJinv_lip (hT1m 1 le_rfl) (norm_nonneg _) (by positivity))
            (mul_le_mul (inv_anti₀ hc2 hJ₀_c2) (hT1_lip 1 le_rfl) (norm_nonneg _) (by positivity))
      _ = LJT1 * ‖m - m₀‖ := by dsimp only [LJT1]; ring
  have hT1JT1_bd : ‖edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1)‖ ≤
      BT1JT1 := by
    rw [norm_mul]; exact mul_le_mul (hT1m powC hpow) hJT1_bd (norm_nonneg _) hBT1
  have hT1JT1_lip : ‖edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1) -
      edgeT1 n hA m₀ z powC * ((1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 1)‖ ≤
      LT1JT1 * ‖m - m₀‖ := by
    calc _ ≤ ‖edgeT1 n hA m z powC - edgeT1 n hA m₀ z powC‖ *
              ‖(1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1‖ +
            ‖edgeT1 n hA m₀ z powC‖ *
              ‖(1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1 -
                (1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 1‖ := norm_mul_sub_mul_le _ _ _ _
      _ ≤ (LT1 * ‖m - m₀‖) * BJT1 + BT1 * (LJT1 * ‖m - m₀‖) :=
          add_le_add (mul_le_mul (hT1_lip powC hpow) hJT1_bd (norm_nonneg _) (by positivity))
            (mul_le_mul (hT10 powC hpow) hJT1_lip (norm_nonneg _) hBT1)
      _ = LT1JT1 * ‖m - m₀‖ := by dsimp only [LT1JT1]; ring
  have hT1K0_bd : ‖edgeT1 n hA m z powC * edgeK0 n hA κBar m z‖ ≤ BT1K0 := by
    rw [norm_mul]; exact mul_le_mul (hT1m powC hpow) hK0m (norm_nonneg _) hBT1
  have hT1K0_lip : ‖edgeT1 n hA m z powC * edgeK0 n hA κBar m z -
      edgeT1 n hA m₀ z powC * edgeK0 n hA κBar m₀ z‖ ≤ LT1K0 * ‖m - m₀‖ := by
    calc _ ≤ ‖edgeT1 n hA m z powC - edgeT1 n hA m₀ z powC‖ * ‖edgeK0 n hA κBar m z‖ +
            ‖edgeT1 n hA m₀ z powC‖ * ‖edgeK0 n hA κBar m z - edgeK0 n hA κBar m₀ z‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ (LT1 * ‖m - m₀‖) * BK0 + BT1 * (LK0 * ‖m - m₀‖) :=
          add_le_add (mul_le_mul (hT1_lip powC hpow) hK0m (norm_nonneg _) (by positivity))
            (mul_le_mul (hT10 powC hpow) hK0_lip (norm_nonneg _) hBT1)
      _ = LT1K0 * ‖m - m₀‖ := by dsimp only [LT1K0]; ring
  have hE_t1 : ‖(-z * m) ^ 2 * edgeT2 n hA m z powC - (-z * m₀) ^ 2 * edgeT2 n hA m₀ z powC‖ ≤
      (LBsq * BT2 + B2 ^ 2 * LT2) * ‖m - m₀‖ := by
    calc _ ≤ ‖(-z * m) ^ 2 - (-z * m₀) ^ 2‖ * ‖edgeT2 n hA m z powC‖ +
            ‖(-z * m₀) ^ 2‖ * ‖edgeT2 n hA m z powC - edgeT2 n hA m₀ z powC‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ (LBsq * ‖m - m₀‖) * BT2 + B2 ^ 2 * (LT2 * ‖m - m₀‖) := by
          rw [norm_pow]
          exact add_le_add (mul_le_mul hbsq_lip hT2m (norm_nonneg _) (by positivity))
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbm₀ 2) hT2_lip
              (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hE_t2 :
      ‖(-z * m) ^ 3 * (edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1)) -
        (-z * m₀) ^ 3 * (edgeT1 n hA m₀ z powC * ((1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 1))‖ ≤
      (LBcu * BT1JT1 + B2 ^ 3 * LT1JT1) * ‖m - m₀‖ := by
    calc _ ≤ ‖(-z * m) ^ 3 - (-z * m₀) ^ 3‖ *
              ‖edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1)‖ +
            ‖(-z * m₀) ^ 3‖ *
              ‖edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1) -
                edgeT1 n hA m₀ z powC * ((1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 1)‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ (LBcu * ‖m - m₀‖) * BT1JT1 + B2 ^ 3 * (LT1JT1 * ‖m - m₀‖) := by
          rw [norm_pow]
          exact add_le_add (mul_le_mul hbcu_lip hT1JT1_bd (norm_nonneg _) (by positivity))
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbm₀ 3) hT1JT1_lip
              (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hE_t3 : ‖(-z * m) ^ 2 * edgeK n hA κBar m z powC -
      (-z * m₀) ^ 2 * edgeK n hA κBar m₀ z powC‖ ≤ (LBsq * BK + B2 ^ 2 * LK) * ‖m - m₀‖ := by
    calc _ ≤ ‖(-z * m) ^ 2 - (-z * m₀) ^ 2‖ * ‖edgeK n hA κBar m z powC‖ +
            ‖(-z * m₀) ^ 2‖ * ‖edgeK n hA κBar m z powC - edgeK n hA κBar m₀ z powC‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ (LBsq * ‖m - m₀‖) * BK + B2 ^ 2 * (LK * ‖m - m₀‖) := by
          rw [norm_pow]
          exact add_le_add (mul_le_mul hbsq_lip hKm (norm_nonneg _) (by positivity))
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbm₀ 2) hK_lip
              (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hE_t4 : ‖(-z * m) ^ 3 * (edgeT1 n hA m z powC * edgeK0 n hA κBar m z) -
      (-z * m₀) ^ 3 * (edgeT1 n hA m₀ z powC * edgeK0 n hA κBar m₀ z)‖ ≤
      (LBcu * BT1K0 + B2 ^ 3 * LT1K0) * ‖m - m₀‖ := by
    calc _ ≤ ‖(-z * m) ^ 3 - (-z * m₀) ^ 3‖ * ‖edgeT1 n hA m z powC * edgeK0 n hA κBar m z‖ +
            ‖(-z * m₀) ^ 3‖ * ‖edgeT1 n hA m z powC * edgeK0 n hA κBar m z -
              edgeT1 n hA m₀ z powC * edgeK0 n hA κBar m₀ z‖ := norm_mul_sub_mul_le _ _ _ _
      _ ≤ (LBcu * ‖m - m₀‖) * BT1K0 + B2 ^ 3 * (LT1K0 * ‖m - m₀‖) := by
          rw [norm_pow]
          exact add_le_add (mul_le_mul hbcu_lip hT1K0_bd (norm_nonneg _) (by positivity))
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbm₀ 3) hT1K0_lip
              (norm_nonneg _) (by positivity))
      _ = _ := by ring
  rw [edgeE_def, edgeE_def]
  set T1a := (-z * m) ^ 2 * edgeT2 n hA m z powC - (-z * m₀) ^ 2 * edgeT2 n hA m₀ z powC
  set T2a := (-z * m) ^ 3 * (edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1)) -
    (-z * m₀) ^ 3 * (edgeT1 n hA m₀ z powC * ((1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 1))
  set T3a := (-z * m) ^ 2 * edgeK n hA κBar m z powC - (-z * m₀) ^ 2 * edgeK n hA κBar m₀ z powC
  set T4a := (-z * m) ^ 3 * (edgeT1 n hA m z powC * edgeK0 n hA κBar m z) -
    (-z * m₀) ^ 3 * (edgeT1 n hA m₀ z powC * edgeK0 n hA κBar m₀ z)
  have hrew : ((-z * m) ^ 2 * edgeT2 n hA m z powC -
      (-z * m) ^ 3 * edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1) +
      (-z * m) ^ 2 * edgeK n hA κBar m z powC -
      (-z * m) ^ 3 * edgeT1 n hA m z powC * edgeK0 n hA κBar m z) -
    ((-z * m₀) ^ 2 * edgeT2 n hA m₀ z powC -
      (-z * m₀) ^ 3 * edgeT1 n hA m₀ z powC * ((1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 1) +
      (-z * m₀) ^ 2 * edgeK n hA κBar m₀ z powC -
      (-z * m₀) ^ 3 * edgeT1 n hA m₀ z powC * edgeK0 n hA κBar m₀ z) =
    T1a - T2a + T3a - T4a := by dsimp only [T1a, T2a, T3a, T4a]; ring
  rw [hrew]
  calc ‖T1a - T2a + T3a - T4a‖
      ≤ ‖T1a - T2a + T3a‖ + ‖T4a‖ := norm_sub_le _ _
    _ ≤ (‖T1a - T2a‖ + ‖T3a‖) + ‖T4a‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖T1a‖ + ‖T2a‖) + ‖T3a‖) + ‖T4a‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ ((LBsq * BT2 + B2 ^ 2 * LT2) * ‖m - m₀‖ + (LBcu * BT1JT1 + B2 ^ 3 * LT1JT1) * ‖m - m₀‖) +
        (LBsq * BK + B2 ^ 2 * LK) * ‖m - m₀‖ + (LBcu * BT1K0 + B2 ^ 3 * LT1K0) * ‖m - m₀‖ :=
        add_le_add (add_le_add (add_le_add hE_t1 hE_t2) hE_t3) hE_t4
    _ = _ := by ring

/-- Uniform dimension-independent Lipschitz and boundedness estimates for `edgeJMix`, `edgeJ`,
`edgeE`, and `edgeCorrection` on a ball `‖m - m₀‖ ≤ ε_small`. -/
theorem edge_lipschitz_bounds {a₀ b₀ η₀ u cMax K4 δ₀ c₁ M₀ : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀) (hη₀ : 0 < η₀) (hu : 0 ≤ u)
    (hcMax : 0 ≤ cMax) (hK4 : 0 ≤ K4) (hδ₀ : 0 < δ₀) (hc₁ : 0 < c₁) (hM₀ : 0 < M₀) :
    ∃ ε_small L_J B_E L_E B_corr : ℝ,
      0 < ε_small ∧ 0 ≤ L_J ∧ 0 ≤ B_E ∧ 0 ≤ L_E ∧ 0 ≤ B_corr ∧
      ∀ {p n : ℕ} [Nonempty (Fin p)], 0 < n →
        ∀ {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef),
        ‖A‖ ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
        ∀ {κBar : Fin p → ℝ}, (∀ a : Fin p, |κBar a| ≤ K4) →
        ∀ {z m₀ m : ℂ}, a₀ / 2 ≤ ‖z‖ → ‖z‖ ≤ b₀ + η₀ + 1 →
        ‖m₀‖ ≤ M₀ →
        (∀ t ∈ Icc (0 : ℝ) u, δ₀ ≤ ‖1 + (t : ℂ) * m₀‖) →
        c₁ ≤ ‖1 - edgeJ n hA m₀ z‖ →
        ‖edgeE n hA κBar m₀ z 1‖ ≤ B_E ∧
        ‖edgeCorrection n hA κBar m₀ z‖ ≤ B_corr ∧
        (‖m - m₀‖ ≤ ε_small →
          ‖m‖ ≤ M₀ + 1 ∧
          c₁ / 2 ≤ ‖1 - edgeJMix n hA m m₀‖ ∧
          c₁ / 2 ≤ ‖1 - edgeJ n hA m z‖ ∧
          ‖edgeJMix n hA m m₀ - edgeJ n hA m₀ z‖ ≤ L_J * ‖m - m₀‖ ∧
          ∀ powC : ℕ, powC ≤ 1 →
            ‖edgeE n hA κBar m z powC - edgeE n hA κBar m₀ z powC‖ ≤
              L_E * ‖m - m₀‖) := by
  let Zmax : ℝ := b₀ + η₀ + 1
  have hZmax : 0 < Zmax := by dsimp only [Zmax]; linarith
  let u1 : ℝ := max 1 u
  let D : ℝ := ((a₀ / 2 * δ₀) / 2)⁻¹
  have hD : 0 < D := by positivity
  let M1 : ℝ := M₀ + 1
  let B2 : ℝ := Zmax * M1
  let c2 : ℝ := c₁ / 2
  have hc2 : 0 < c2 := by positivity
  let L_J : ℝ := 8 * cMax * u ^ 2 * M1 / δ₀ ^ 3
  let ε_small : ℝ := min 1 (min (δ₀ / (2 * (u + 1))) (c₁ / (2 * (L_J + 1))))
  have hL_J_nn : 0 ≤ L_J := by positivity
  have hε_pos : 0 < ε_small := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let BT1 := cMax * u1 ^ 2 * D ^ 2
  let BT2 := c2⁻¹ * (cMax * u1 ^ 3 * D ^ 3)
  let BK := cMax * K4 * (u * D) * (u1 ^ 2 * D ^ 2)
  let BK0 := cMax * K4 * (u * D) ^ 2
  let B_E := B2 ^ 2 * BT2 + B2 ^ 3 * (BT1 * (c2⁻¹ * BT1)) + B2 ^ 2 * BK + B2 ^ 3 * (BT1 * BK0)
  let B_corr := B_E + B2 ^ 2 * c2⁻¹ * BT1 * B_E
  let LD1 := Zmax * u * D ^ 2
  let LD2 := 2 * D * LD1
  let LD3 := 3 * D ^ 2 * LD1
  let LT1 := cMax * u1 ^ 2 * LD2
  let LS3 := cMax * u1 ^ 3 * LD3
  let LT2 := c2⁻¹ ^ 2 * L_J * (cMax * u1 ^ 3 * D ^ 3) + c2⁻¹ * LS3
  let LK := cMax * K4 * ((u * LD1) * (u1 ^ 2 * D ^ 2) + (u * D) * (u1 ^ 2 * LD2))
  let LK0 := cMax * K4 * (2 * (u * D) * (u * LD1))
  let LJinv := c2⁻¹ ^ 2 * L_J
  let L_E := (2 * B2 * Zmax * BT2 + B2 ^ 2 * LT2) +
    (3 * B2 ^ 2 * Zmax * (BT1 * (c2⁻¹ * BT1)) +
      B2 ^ 3 * (LT1 * (c2⁻¹ * BT1) + BT1 * (LJinv * BT1 + c2⁻¹ * LT1))) +
    (2 * B2 * Zmax * BK + B2 ^ 2 * LK) +
    (3 * B2 ^ 2 * Zmax * (BT1 * BK0) + B2 ^ 3 * (LT1 * BK0 + BT1 * LK0))
  refine ⟨ε_small, L_J, B_E, L_E, B_corr, hε_pos, hL_J_nn, by positivity, by positivity,
    by positivity, fun {p n} _ hn {A} hA hAu hpn {κBar} hκ {z m₀ m} hz_lo hz_hi hm₀ hden₀ hJ₀ ↦ ?_⟩
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz_lo; linarith
  have heig : ∀ i : Fin p, 0 ≤ hA.isHermitian.eigenvalues i ∧
      hA.isHermitian.eigenvalues i ≤ u := fun i ↦
    ⟨hA.eigenvalues_nonneg i, (eigenvalues_le_l2_opNorm_of_posSemidef hA i).trans hAu⟩
  have hden₀_i : ∀ i : Fin p, δ₀ ≤ ‖1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀‖ :=
    fun i ↦ hden₀ _ (heig i)
  have hden₀_half : ∀ i : Fin p, δ₀ / 2 ≤ ‖1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀‖ :=
    fun i ↦ (by linarith : δ₀ / 2 ≤ δ₀).trans (hden₀_i i)
  have hm₀_M1 : ‖m₀‖ ≤ M1 := hm₀.trans (by dsimp only [M1]; linarith)
  have hJ₀_c2 : c2 ≤ ‖1 - edgeJ n hA m₀ z‖ := (show c2 ≤ c₁ by dsimp only [c2]; linarith).trans hJ₀
  have hinv_0 := fun i ↦ eig_inv_bound hA ha₀ hδ₀ hz_lo hden₀_half i
  have hbd₀ := edge_blocks_norm_bounds hn hA hu hcMax hK4 hZmax.le hD.le (by positivity) hc2
    hAu hpn hκ hz_hi hm₀_M1 hJ₀_c2 (fun i ↦ (hinv_0 i).1)
  have hE1_bd : ‖edgeE n hA κBar m₀ z 1‖ ≤ B_E := (hbd₀.1 1 le_rfl).2.2.2
  have hcorr_bd : ‖edgeCorrection n hA κBar m₀ z‖ ≤ B_corr := by
    rw [edgeCorrection_def]
    have h0 := (hbd₀.1 0 (by norm_num)).2.2.2
    have hT1_0 := (hbd₀.1 0 (by norm_num)).1
    have hbm₀ : ‖-z * m₀‖ ≤ B2 := by
      rw [norm_mul, norm_neg]; exact mul_le_mul hz_hi hm₀_M1 (norm_nonneg _) hZmax.le
    calc ‖_‖ ≤ ‖edgeE n hA κBar m₀ z 0‖ +
            ‖(-z * m₀) ^ 2 * (1 - edgeJ n hA m₀ z)⁻¹ * edgeT1 n hA m₀ z 0 *
              edgeE n hA κBar m₀ z 1‖ := norm_add_le _ _
      _ ≤ B_E + B2 ^ 2 * c2⁻¹ * BT1 * B_E := by
          refine add_le_add h0 ?_
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv]
          have := pow_le_pow_left₀ (norm_nonneg _) hbm₀ 2
          have := inv_anti₀ hc2 hJ₀_c2
          gcongr
      _ = B_corr := rfl
  refine ⟨hE1_bd, hcorr_bd, fun hdiff ↦ ?_⟩
  have hε1 : ε_small ≤ 1 := min_le_left _ _
  have hε2 : ε_small ≤ δ₀ / (2 * (u + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε_small ≤ c₁ / (2 * (L_J + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hm_M1 : ‖m‖ ≤ M1 := by
    calc ‖m‖ = ‖m₀ + (m - m₀)‖ := by ring_nf
      _ ≤ ‖m₀‖ + ‖m - m₀‖ := norm_add_le _ _
      _ ≤ M₀ + 1 := add_le_add hm₀ (hdiff.trans hε1)
  have hdenm_i : ∀ i : Fin p, δ₀ / 2 ≤ ‖1 + (hA.isHermitian.eigenvalues i : ℂ) * m‖ := fun i ↦ by
    have hsub : ‖(1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀) -
        (1 + (hA.isHermitian.eigenvalues i : ℂ) * m)‖ ≤ δ₀ / 2 := by
      rw [show (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀) -
            (1 + (hA.isHermitian.eigenvalues i : ℂ) * m) =
          -(hA.isHermitian.eigenvalues i : ℂ) * (m - m₀) by ring,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (heig i).1]
      have huε : u * (δ₀ / (2 * (u + 1))) ≤ δ₀ / 2 := by
        rw [show u * (δ₀ / (2 * (u + 1))) = (u / (u + 1)) * (δ₀ / 2) by
          field_simp [(by linarith : u + 1 ≠ 0)]]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      exact (mul_le_mul (heig i).2 (hdiff.trans hε2) (norm_nonneg _) hu).trans huε
    have := norm_sub_norm_le (1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀)
      (1 + (hA.isHermitian.eigenvalues i : ℂ) * m)
    linarith [hden₀_i i]
  obtain ⟨hJmix_lip, hJ_lip⟩ :=
    edge_J_lipschitz hn hA hu hcMax hδ₀ hM₀ hAu hpn hz_ne hm₀ hm_M1 hden₀_i hdenm_i
  have hLJ_eps : L_J * ‖m - m₀‖ ≤ c₁ / 2 := by
    have h1 : L_J * (c₁ / (2 * (L_J + 1))) ≤ c₁ / 2 := by
      rw [show L_J * (c₁ / (2 * (L_J + 1))) = (L_J / (L_J + 1)) * (c₁ / 2) by
        field_simp [(by linarith : L_J + 1 ≠ 0)]]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    exact (mul_le_mul_of_nonneg_left (hdiff.trans hε3) hL_J_nn).trans h1
  have h1Jmix_lo : c2 ≤ ‖1 - edgeJMix n hA m m₀‖ := by
    have hrev := norm_sub_norm_le (1 - edgeJ n hA m₀ z) (1 - edgeJMix n hA m m₀)
    rw [show (1 - edgeJ n hA m₀ z) - (1 - edgeJMix n hA m m₀) =
      edgeJMix n hA m m₀ - edgeJ n hA m₀ z by ring] at hrev
    dsimp only [c2]; linarith [hJ₀, hJmix_lip, hLJ_eps]
  have h1Jm_lo : c2 ≤ ‖1 - edgeJ n hA m z‖ := by
    have hrev := norm_sub_norm_le (1 - edgeJ n hA m₀ z) (1 - edgeJ n hA m z)
    rw [show (1 - edgeJ n hA m₀ z) - (1 - edgeJ n hA m z) =
      edgeJ n hA m z - edgeJ n hA m₀ z by ring] at hrev
    dsimp only [c2]; linarith [hJ₀, hJ_lip, hLJ_eps]
  have hinv_m := fun i ↦ eig_inv_bound hA ha₀ hδ₀ hz_lo hdenm_i i
  have hbdm := edge_blocks_norm_bounds hn hA hu hcMax hK4 hZmax.le hD.le (by positivity) hc2
    hAu hpn hκ hz_hi hm_M1 h1Jm_lo (fun i ↦ (hinv_m i).1)
  obtain ⟨hT1_lip, hT2_lip, hK_lip, hK0_lip, hJinv_lip⟩ :=
    edge_E_lipschitz_blocks hn hA hu hK4 hZmax hD hc2 hL_J_nn hAu hpn hκ hz_hi
      hinv_m hinv_0 h1Jm_lo hJ₀_c2 hJ_lip
  have hbm : ‖-z * m‖ ≤ B2 := by
    rw [norm_mul, norm_neg]; exact mul_le_mul hz_hi hm_M1 (norm_nonneg _) hZmax.le
  have hbm₀ : ‖-z * m₀‖ ≤ B2 := by
    rw [norm_mul, norm_neg]; exact mul_le_mul hz_hi hm₀_M1 (norm_nonneg _) hZmax.le
  refine ⟨hm_M1, h1Jmix_lo, h1Jm_lo, hJmix_lip, fun powC hpow ↦ ?_⟩
  exact edge_E_lipschitz_combine hA hpow hZmax.le (by positivity) hc2 (by positivity)
    (by positivity) (by positivity) hz_hi hbm hbm₀
    h1Jm_lo hJ₀_c2 (fun k hk ↦ (hbdm.1 k hk).1) (fun k hk ↦ (hbd₀.1 k hk).1)
    (hbdm.1 powC hpow).2.1 (hbdm.1 powC hpow).2.2.1 hbdm.2
    hT1_lip (hT2_lip powC hpow) (hK_lip powC hpow) hK0_lip hJinv_lip

end EdgeLipschitz

/-! ### Unconditional quantitative `O(n⁻¹/³ y⁻³⁵)` edge expansion -/

section MainEdgeExpansion

private lemma norm_integral_companionStieltjes_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} (hn : 0 < n) {A : Matrix (Fin p) (Fin p) ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} {z : ℂ} (hz : 0 < z.im) :
    ‖∫ ω, companionStieltjes A (W ω) z ∂P‖ ≤ z.im⁻¹ := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpt : ∀ ω, ‖companionStieltjes A (W ω) z‖ ≤ z.im⁻¹ := fun ω ↦ by
    have hmul := neg_mul_companionStieltjes_eq_avg_beta hn A (W ω) hz.ne'
    have hnorm_lhs : ‖-z * companionStieltjes A (W ω) z‖ ≤ ‖z‖ / z.im := by
      rw [hmul, norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
        Finset.sum_le_sum fun j _ ↦ (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    rw [norm_mul, norm_neg, div_eq_mul_inv] at hnorm_lhs
    exact le_of_mul_le_mul_left hnorm_lhs (norm_pos_iff.mpr hz_ne)
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hpt)

private lemma abs_kappaBar_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : IsBoundedStandardizedArray W P K M₄) (a : Fin p) :
    |(n : ℝ)⁻¹ * ∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)| ≤ M₄ + 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_inv, abs_of_nonneg hn_pos.le]
  have hsum : |∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)| ≤ ∑ _j : Fin n, (M₄ + 3) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      have hnn : 0 ≤ ∫ ω, W ω a j ^ 4 ∂P := integral_nonneg fun ω ↦ by positivity
      have hhi : ∫ ω, W ω a j ^ 4 ∂P ≤ M₄ := hW.1.integral_pow_four_entry_le a j
      rw [abs_le]; constructor <;> linarith
  calc (n : ℝ)⁻¹ * |∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)|
      ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (M₄ + 3) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M₄ + 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma rpow_neg_half_le_neg_third' {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)

private lemma nat_mul_rpow_neg_half_cube {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3 = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3
      = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((-(1 : ℝ) / 2) * (3 : ℝ)) := by
          rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 2) * (3 : ℝ)) := by rw [← Real.rpow_add hn_pos]
    _ = (n : ℝ) ^ (-(1 : ℝ) / 2) := by congr 1; norm_num

private lemma one_le_s_of_norm_le' {Zmax : ℝ} {z : ℂ} (hz : 0 < z.im)
    (hz_bd : ‖z‖ ≤ Zmax) : 1 ≤ Zmax / z.im :=
  (one_le_div hz).mpr (((le_abs_self z.im).trans (Complex.abs_im_le_norm z)).trans hz_bd)

private lemma sum5_mul' (a₁ a₂ a₃ a₄ a₅ x y : ℝ) :
    a₁ * x * y + a₂ * x * y + a₃ * x * y + a₄ * x * y + a₅ * x * y =
      (a₁ + a₂ + a₃ + a₄ + a₅) * x * y := by ring

private lemma norm_add5_le (a b c d e : ℂ) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
  (norm_add_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl

private lemma edge_expansion_close_case
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {K M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {z : ℂ} (hz : 0 < z.im)
    {Zmax M₀ c₁ c₂ L_J B_E L_E C_Δ1 C_tr s : ℝ}
    (hZmax : 0 < Zmax) (hM₀ : 0 < M₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLJ_nn : 0 ≤ L_J) (hBE_nn : 0 ≤ B_E) (hLE_nn : 0 ≤ L_E)
    (hCΔ1_nn : 0 ≤ C_Δ1) (hCtr_nn : 0 ≤ C_tr) (hs : 1 ≤ s) (hz_hi : ‖z‖ ≤ Zmax)
    (κBar : Fin p → ℝ)
    (hm₀ : ‖generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z‖ ≤ M₀)
    (hJ₀ : c₁ ≤ ‖1 - edgeJ n hA (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z‖)
    (hm_bd : ‖-detBeta P A W z / z‖ ≤ M₀ + 1)
    (h1Jmix_lo : c₂ ≤ ‖1 - edgeJMix n hA (-detBeta P A W z / z)
      (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
        (A.spectralMeasure hA.isHermitian : Measure ℝ) z)‖)
    (hJmix_lip : ‖edgeJMix n hA (-detBeta P A W z / z)
        (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
          (A.spectralMeasure hA.isHermitian : Measure ℝ) z) -
      edgeJ n hA (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
        (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z‖ ≤
      L_J * ‖(-detBeta P A W z / z) - generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
        (A.spectralMeasure hA.isHermitian : Measure ℝ) z‖)
    (hE_lip : ∀ powC ≤ 1, ‖edgeE n hA κBar (-detBeta P A W z / z) z powC -
      edgeE n hA κBar (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
        (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z powC‖ ≤
      L_E * ‖(-detBeta P A W z / z) - generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
        (A.spectralMeasure hA.isHermitian : Measure ℝ) z‖)
    (hE1_bd : ‖edgeE n hA κBar (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z 1‖ ≤ B_E)
    (hΔ1_bd : ‖((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
        (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P‖ ≤
      C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9)
    (htr0 : ‖(∫ ω, (anisotropicResolvent A (W ω) z - detResolvent P A W z).trace ∂P) -
        edgeE n hA κBar (-detBeta P A W z / z) z 0‖ ≤ C_tr * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24)
    (htr1 : ‖(∫ ω, (ofRealMat A *
          (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P) -
        edgeE n hA κBar (-detBeta P A W z / z) z 1‖ ≤ C_tr * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 24) :
    let C_m := c₂⁻¹ * Zmax * (M₀ + 1) * M₀ * C_Δ1
    let B_α := (M₀ + 1) + c₂⁻¹ * Zmax * (M₀ + 1) * M₀
    let L_α := (1 + Zmax * M₀ * c₂⁻¹) + Zmax * M₀ ^ 2 * L_J * (c₂⁻¹ * c₁⁻¹)
    ‖(n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) -
        generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
          (A.spectralMeasure hA.isHermitian : Measure ℝ) z) -
        edgeCorrection n hA κBar (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
          (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z‖ ≤
      (C_tr + L_E * C_m + B_α * C_tr + B_α * L_E * C_m + L_α * C_m * B_E) *
        (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 35 := by
  intro C_m B_α L_α
  set m₀ := generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
    (A.spectralMeasure hA.isHermitian : Measure ℝ) z
  set m := -detBeta P A W z / z
  set D := detResolvent P A W z
  set nΔ₀ := ∫ ω, (anisotropicResolvent A (W ω) z - D).trace ∂P
  set nΔ₁ := ∫ ω, (ofRealMat A * (anisotropicResolvent A (W ω) z - D)).trace ∂P
  set Δ₁ := ((n : ℂ)⁻¹) * nΔ₁
  set α_mix := m + (1 - edgeJMix n hA m m₀)⁻¹ * z * m * m₀
  set α₀ := m₀ + (1 - edgeJ n hA m₀ z)⁻¹ * z * m₀ ^ 2
  set r3 : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3)
  set s24 : ℝ := s ^ 24
  have h1J0_ne : 1 - edgeJ n hA m₀ z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hJ₀; linarith
  have h1Jmix_ne : 1 - edgeJMix n hA m m₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1Jmix_lo; linarith
  have hmaster := edge_expansion_master_identity hn hA hW.1.aemeasurable κBar hz h1J0_ne h1Jmix_ne
  dsimp only at hmaster
  have hnr_half : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ r3 := rpow_neg_half_le_neg_third' hn
  have hCm_nn : 0 ≤ C_m := by positivity
  have hBα_nn : 0 ≤ B_α := by positivity
  have hLα_nn : 0 ≤ L_α := by positivity
  have hm_diff_bd : ‖m - m₀‖ ≤ C_m * r3 * s24 := by
    have hrel := detBeta_sub_companionStieltjes_mul_one_sub_edgeJMix hn hA hW.1.aemeasurable hz
    dsimp only at hrel
    have heq : m - m₀ = (1 - edgeJMix n hA m m₀)⁻¹ * (z * m * m₀ * Δ₁) := by
      calc m - m₀ = (1 - edgeJMix n hA m m₀)⁻¹ * ((m - m₀) * (1 - edgeJMix n hA m m₀)) := by
            field_simp [h1Jmix_ne]
        _ = _ := by rw [hrel]
    have hs9 : s ^ 9 ≤ s24 := pow_le_pow_right₀ hs (by norm_num)
    rw [heq, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv]
    have hinv_le : ‖1 - edgeJMix n hA m m₀‖⁻¹ ≤ c₂⁻¹ := inv_anti₀ hc₂ h1Jmix_lo
    calc _ ≤ c₂⁻¹ * (Zmax * (M₀ + 1) * M₀ * (C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9)) := by
          gcongr
      _ = C_m * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by dsimp only [C_m]; ring
      _ ≤ C_m * r3 * s24 := by gcongr
  have hα_bd : ‖α_mix‖ ≤ B_α := by
    dsimp only [α_mix, B_α]
    refine (norm_add_le _ _).trans (add_le_add hm_bd ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_inv]
    have hinv_le : ‖1 - edgeJMix n hA m m₀‖⁻¹ ≤ c₂⁻¹ := inv_anti₀ hc₂ h1Jmix_lo
    gcongr
  have hα_diff : ‖α_mix - α₀‖ ≤ L_α * ‖m - m₀‖ := by
    rw [hmaster.2]
    have hinv_mix : ‖1 - edgeJMix n hA m m₀‖⁻¹ ≤ c₂⁻¹ := inv_anti₀ hc₂ h1Jmix_lo
    have hinv_0 : ‖1 - edgeJ n hA m₀ z‖⁻¹ ≤ c₁⁻¹ := inv_anti₀ hc₁ hJ₀
    have ht1 : ‖(m - m₀) * (1 + z * m₀ * (1 - edgeJMix n hA m m₀)⁻¹)‖ ≤
        (1 + Zmax * M₀ * c₂⁻¹) * ‖m - m₀‖ := by
      rw [norm_mul, mul_comm ‖m - m₀‖]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one, norm_mul, norm_mul, norm_inv]; gcongr
    have ht2 : ‖z * m₀ ^ 2 * (edgeJMix n hA m m₀ - edgeJ n hA m₀ z) *
        ((1 - edgeJMix n hA m m₀)⁻¹ * (1 - edgeJ n hA m₀ z)⁻¹)‖ ≤
        (Zmax * M₀ ^ 2 * L_J * (c₂⁻¹ * c₁⁻¹)) * ‖m - m₀‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, norm_inv]
      calc _ ≤ Zmax * M₀ ^ 2 * (L_J * ‖m - m₀‖) * (c₂⁻¹ * c₁⁻¹) := by gcongr
        _ = (Zmax * M₀ ^ 2 * L_J * (c₂⁻¹ * c₁⁻¹)) * ‖m - m₀‖ := by ring
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (1 + Zmax * M₀ * c₂⁻¹) * ‖m - m₀‖ +
          (Zmax * M₀ ^ 2 * L_J * (c₂⁻¹ * c₁⁻¹)) * ‖m - m₀‖ := add_le_add ht1 ht2
      _ = L_α * ‖m - m₀‖ := by dsimp only [L_α]; ring
  have hT2 : ‖edgeE n hA κBar m z 0 - edgeE n hA κBar m₀ z 0‖ ≤ (L_E * C_m) * r3 * s24 := by
    calc _ ≤ L_E * ‖m - m₀‖ := hE_lip 0 (by norm_num)
      _ ≤ L_E * (C_m * r3 * s24) := by gcongr
      _ = (L_E * C_m) * r3 * s24 := by rw [← mul_assoc, ← mul_assoc]
  have hT3 : ‖α_mix * (nΔ₁ - edgeE n hA κBar m z 1)‖ ≤ (B_α * C_tr) * r3 * s24 := by
    rw [norm_mul]
    calc _ ≤ B_α * (C_tr * r3 * s24) := mul_le_mul hα_bd htr1 (norm_nonneg _) hBα_nn
      _ = (B_α * C_tr) * r3 * s24 := by rw [← mul_assoc, ← mul_assoc]
  have hT4 : ‖α_mix * (edgeE n hA κBar m z 1 - edgeE n hA κBar m₀ z 1)‖ ≤
      (B_α * L_E * C_m) * r3 * s24 := by
    rw [norm_mul]
    calc _ ≤ B_α * (L_E * ‖m - m₀‖) := mul_le_mul hα_bd (hE_lip 1 le_rfl) (norm_nonneg _) hBα_nn
      _ ≤ B_α * (L_E * (C_m * r3 * s24)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_diff_bd hLE_nn) hBα_nn
      _ = (B_α * L_E * C_m) * r3 * s24 := by simp only [mul_assoc]
  have hT5 : ‖(α_mix - α₀) * edgeE n hA κBar m₀ z 1‖ ≤ (L_α * C_m * B_E) * r3 * s24 := by
    rw [norm_mul]
    calc _ ≤ (L_α * ‖m - m₀‖) * B_E :=
          mul_le_mul hα_diff hE1_bd (norm_nonneg _) (mul_nonneg hLα_nn (norm_nonneg _))
      _ ≤ (L_α * (C_m * r3 * s24)) * B_E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_diff_bd hLα_nn) hBE_nn
      _ = (L_α * C_m * B_E) * r3 * s24 := by ring
  have hs24 : s24 ≤ s ^ 35 := pow_le_pow_right₀ hs (by norm_num)
  rw [hmaster.1]
  calc _ ≤ C_tr * r3 * s24 + (L_E * C_m) * r3 * s24 + (B_α * C_tr) * r3 * s24 +
          (B_α * L_E * C_m) * r3 * s24 + (L_α * C_m * B_E) * r3 * s24 :=
        (norm_add5_le _ _ _ _ _).trans
          (add_le_add (add_le_add (add_le_add (add_le_add htr0 hT2) hT3) hT4) hT5)
    _ = (C_tr + L_E * C_m + B_α * C_tr + B_α * L_E * C_m + L_α * C_m * B_E) * r3 * s24 :=
        sum5_mul' _ _ _ _ _ _ _
    _ ≤ (C_tr + L_E * C_m + B_α * C_tr + B_α * L_E * C_m + L_α * C_m * B_E) * r3 * s ^ 35 := by
        have : 0 ≤ C_tr + L_E * C_m + B_α * C_tr + B_α * L_E * C_m + L_α * C_m * B_E := by
          positivity
        gcongr

private lemma edge_expansion_far_case
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {K M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {z : ℂ} (hz : 0 < z.im)
    {Zmax M₀ B_corr ε_small C_Δ1 : ℝ}
    (hZmax : 0 < Zmax) (hM₀ : 0 < M₀) (hBcorr_nn : 0 ≤ B_corr)
    (hε_pos : 0 < ε_small) (hCΔ1_nn : 0 ≤ C_Δ1) (hz_hi : ‖z‖ ≤ Zmax)
    (κBar : Fin p → ℝ)
    (hm₀ : ‖generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z‖ ≤ M₀)
    (hcorr_bd : ‖edgeCorrection n hA κBar (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z‖ ≤ B_corr)
    (hfar : ε_small < ‖(-detBeta P A W z / z) - generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) z‖)
    (hΔ1_bd : ‖((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
        (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P‖ ≤
      C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Zmax / z.im) ^ 9) :
    let Z1 := Zmax⁻¹
    let C_triv := Z1 + M₀ + B_corr
    let C_bad1 := C_triv * (2 * C_Δ1) ^ 3
    let C_bad2 := C_triv * (4 * ε_small⁻¹ * Z1 * C_Δ1) ^ 3
    ‖(n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) -
        generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
          (A.spectralMeasure hA.isHermitian : Measure ℝ) z) -
        edgeCorrection n hA κBar (generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
          (A.spectralMeasure hA.isHermitian : Measure ℝ) z) z‖ ≤
      max C_bad1 C_bad2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Zmax / z.im) ^ 35 := by
  intro Z1 C_triv C_bad1 C_bad2
  set s : ℝ := Zmax / z.im
  set m₀ := generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
    (A.spectralMeasure hA.isHermitian : Measure ℝ) z
  set m := -detBeta P A W z / z
  set Δ₁ := ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
    (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P
  have hs : 1 ≤ s := one_le_s_of_norm_le' hz hz_hi
  have hyinv : z.im⁻¹ = Z1 * s := by dsimp only [Z1, s]; field_simp [hZmax.ne', hz.ne']
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnr_half := rpow_neg_half_le_neg_third' hn
  have hZ1_pos : 0 < Z1 := by positivity
  have hCtriv_nn : 0 ≤ C_triv := by positivity
  have htriv : ‖(n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) - m₀) -
      edgeCorrection n hA κBar m₀ z‖ ≤ C_triv * (n : ℝ) * s := by
    have hcomp := norm_integral_companionStieltjes_le (P := P) hn (A := A) (W := W) hz
    calc _ ≤ ‖(n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) - m₀)‖ +
            ‖edgeCorrection n hA κBar m₀ z‖ := norm_sub_le _ _
      _ ≤ (n : ℝ) * (z.im⁻¹ + M₀) + B_corr := by
            rw [norm_mul, Complex.norm_natCast]
            exact add_le_add (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (add_le_add hcomp hm₀)) (by positivity)) hcorr_bd
      _ ≤ (n : ℝ) * (Z1 * s + M₀ * s) + B_corr * ((n : ℝ) * s) := by
            rw [hyinv]
            have hM0s : M₀ ≤ M₀ * s := by nlinarith
            have hBns : B_corr ≤ B_corr * ((n : ℝ) * s) :=
              le_mul_of_one_le_right hBcorr_nn (one_le_mul_of_one_le_of_one_le hn1 hs)
            gcongr
      _ = C_triv * (n : ℝ) * s := by dsimp only [C_triv]; ring
  have hzΔ1 : ‖z * Δ₁‖ ≤ Zmax * C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by
    rw [norm_mul]
    calc ‖z‖ * ‖Δ₁‖ ≤ Zmax * (C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9) := by gcongr
      _ = Zmax * C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9 := by ring
  have hZ1Z : Z1 * Zmax = 1 := inv_mul_cancel₀ hZmax.ne'
  have hn_cube := nat_mul_rpow_neg_half_cube hn
  by_cases hδ_big : z.im / 2 < ‖z * Δ₁‖
  · have h1_lt : (1 : ℝ) ≤ (2 * C_Δ1) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by
      have h1 : 1 < 2 * z.im⁻¹ * ‖z * Δ₁‖ := by
        have := mul_lt_mul_of_pos_left hδ_big (show 0 < 2 * z.im⁻¹ by positivity)
        rwa [show 2 * z.im⁻¹ * (z.im / 2) = 1 by field_simp [hz.ne']] at this
      refine h1.le.trans ?_
      rw [hyinv]
      calc 2 * (Z1 * s) * ‖z * Δ₁‖
          ≤ 2 * (Z1 * s) * (Zmax * C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9) := by gcongr
        _ = (Z1 * Zmax) * (2 * C_Δ1) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by ring
        _ = (2 * C_Δ1) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 10 := by rw [hZ1Z, one_mul]
    have hcube : (1 : ℝ) ≤ (2 * C_Δ1) ^ 3 * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3 * s ^ 30 := by
      simpa only [one_pow, mul_pow, ← pow_mul] using pow_le_pow_left₀ zero_le_one h1_lt 3
    have hs31 : s ^ 31 ≤ s ^ 35 := pow_le_pow_right₀ hs (by norm_num)
    have hCbad1_le : C_bad1 ≤ max C_bad1 C_bad2 := le_max_left _ _
    calc _ ≤ C_triv * (n : ℝ) * s := htriv
      _ = C_triv * (n : ℝ) * s * 1 := (mul_one _).symm
      _ ≤ C_triv * (n : ℝ) * s *
            ((2 * C_Δ1) ^ 3 * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3 * s ^ 30) := by gcongr
      _ = C_bad1 * ((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3) * s ^ 31 := by
            dsimp only [C_bad1]; ring
      _ = C_bad1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 31 := by rw [hn_cube]
      _ ≤ max C_bad1 C_bad2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 35 := by gcongr
  · push Not at hδ_big
    have hdet := detBeta_and_companionStieltjes_exact hn hA hW.1.aemeasurable hz
    have hstab : ‖m - m₀‖ ≤ (4 / z.im ^ 2) * ‖z * Δ₁‖ :=
      norm_sub_genCompanionMPStieltjes_le (by positivity)
        (isCompactNonnegProbMeasure_spectralMeasure hA) hz hdet.1 hδ_big hdet.2.2.1
    have h1_lt : (1 : ℝ) ≤ (4 * ε_small⁻¹ * Z1 * C_Δ1) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by
      have h1 : 1 ≤ ε_small⁻¹ * ‖m - m₀‖ := by
        rw [← inv_mul_cancel₀ hε_pos.ne']
        exact mul_le_mul_of_nonneg_left hfar.le (inv_nonneg.mpr hε_pos.le)
      refine h1.trans ?_
      calc ε_small⁻¹ * ‖m - m₀‖ ≤ ε_small⁻¹ * ((4 / z.im ^ 2) * ‖z * Δ₁‖) := by gcongr
        _ = ε_small⁻¹ * (4 * (Z1 * s) ^ 2 * ‖z * Δ₁‖) := by
              rw [div_eq_mul_inv 4, ← inv_pow z.im 2, hyinv]
        _ ≤ ε_small⁻¹ * (4 * (Z1 * s) ^ 2 *
              (Zmax * C_Δ1 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 9)) := by gcongr
        _ = (Z1 * Zmax) * (4 * ε_small⁻¹ * Z1 * C_Δ1) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by ring
        _ = (4 * ε_small⁻¹ * Z1 * C_Δ1) * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 11 := by rw [hZ1Z, one_mul]
    have hcube : (1 : ℝ) ≤ (4 * ε_small⁻¹ * Z1 * C_Δ1) ^ 3 *
        ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3 * s ^ 33 := by
      simpa only [one_pow, mul_pow, ← pow_mul] using pow_le_pow_left₀ zero_le_one h1_lt 3
    have hs34 : s ^ 34 ≤ s ^ 35 := pow_le_pow_right₀ hs (by norm_num)
    have hCbad2_le : C_bad2 ≤ max C_bad1 C_bad2 := le_max_right _ _
    calc _ ≤ C_triv * (n : ℝ) * s := htriv
      _ = C_triv * (n : ℝ) * s * 1 := (mul_one _).symm
      _ ≤ C_triv * (n : ℝ) * s * ((4 * ε_small⁻¹ * Z1 * C_Δ1) ^ 3 *
            ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3 * s ^ 33) := by gcongr
      _ = C_bad2 * ((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 3) * s ^ 34 := by
            dsimp only [C_bad2]; ring
      _ = C_bad2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * s ^ 34 := by rw [hn_cube]
      _ ≤ max C_bad1 C_bad2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * s ^ 35 := by gcongr

private lemma mul_rpow_div_pow35 (C Zmax r y : ℝ) :
    C * r * (Zmax / y) ^ 35 = C * Zmax ^ 35 * r * (y⁻¹) ^ 35 := by
  rw [div_eq_mul_inv Zmax, mul_pow]; ring

/-- **Quantitative Bai–Silverstein edge expansion**: uniformly over PSD `A` (`‖A‖ ≤ u`),
dimensions `(p, n)` (`p / n ≤ cMax`), bounded standardized arrays `W` (`K ≤ CK n^{1/3}`), and
`z ∈ ℂ⁺` in an edge window (`a₀/2 ≤ ‖z‖ ≤ b₀ + η₀ + 1`) where `m₀` is uniformly bounded and
away from singularities and the contraction pole,
`‖n * (𝔼[companionStieltjes A W z] - m₀) - edgeCorrection n hA κBar m₀ z‖`
`≤ C n⁻¹/³ (z.im⁻¹)³⁵`. -/
theorem exists_edge_expansion_bound
    {a₀ b₀ η₀ u cMax M₄ CK δ₀ c₁ M₀ : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀) (hη₀ : 0 < η₀) (hu : 0 ≤ u)
    (hcMax : 0 ≤ cMax) (hM4 : 0 ≤ M₄) (hCK : 0 ≤ CK)
    (hδ₀ : 0 < δ₀) (hc₁ : 0 < c₁) (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p n : ℕ} [Nonempty (Fin p)], 0 < n →
        ∀ {K : ℝ}, 0 ≤ K → K ≤ CK * (n : ℝ) ^ ((1 : ℝ) / 3) →
        ∀ {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef),
        ‖A‖ ≤ u → (p : ℝ) / (n : ℝ) ≤ cMax →
        ∀ {W : Ω → Matrix (Fin p) (Fin n) ℝ}, IsBoundedStandardizedArray W P K M₄ →
        ∀ {z : ℂ}, 0 < z.im → a₀ / 2 ≤ ‖z‖ → ‖z‖ ≤ b₀ + η₀ + 1 →
        let H_A : Measure ℝ := (A.spectralMeasure hA.isHermitian : Measure ℝ)
        let m₀ : ℂ := generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ)) H_A z
        let κBar : Fin p → ℝ := fun a ↦
          (n : ℝ)⁻¹ * ∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)
        ‖m₀‖ ≤ M₀ →
        (∀ t ∈ Icc (0 : ℝ) u, δ₀ ≤ ‖1 + (t : ℂ) * m₀‖) →
        c₁ ≤ ‖1 - silversteinJ ((p : ℝ) / (n : ℝ)) H_A m₀‖ →
        ‖(n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) - m₀) -
            edgeCorrection n hA κBar m₀ z‖ ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (z.im⁻¹) ^ 35 := by
  let Zmax : ℝ := b₀ + η₀ + 1
  have hZmax : 0 < Zmax := by dsimp only [Zmax]; linarith
  let c₂ : ℝ := c₁ / 2
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨ε_small, L_J, B_E, L_E, B_corr, hε_pos, hLJ_nn, hBE_nn, hLE_nn, hBcorr_nn, hlip⟩ :=
    edge_lipschitz_bounds ha₀ hab hη₀ hu hcMax (show 0 ≤ M₄ + 3 by linarith) hδ₀ hc₁ hM₀
  obtain ⟨C_Δ1, hCΔ1_nn, hCΔ1⟩ := delta1_collapse hcMax hu hM4 hZmax
  obtain ⟨C_tr, hCtr_nn, hCtr⟩ := edgeTraceErr_collapse hcMax hu hM4 hCK hc₂ hZmax
  obtain ⟨C_good, hCgood_nn, hCgood_eq⟩ : ∃ C_good : ℝ, 0 ≤ C_good ∧
      C_good = (let C_m := c₂⁻¹ * Zmax * (M₀ + 1) * M₀ * C_Δ1
        let B_α := (M₀ + 1) + c₂⁻¹ * Zmax * (M₀ + 1) * M₀
        let L_α := (1 + Zmax * M₀ * c₂⁻¹) + Zmax * M₀ ^ 2 * L_J * (c₂⁻¹ * c₁⁻¹)
        C_tr + L_E * C_m + B_α * C_tr + B_α * L_E * C_m + L_α * C_m * B_E) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_bad, hCbad_eq⟩ : ∃ C_bad : ℝ,
      C_bad = (let Z1 := Zmax⁻¹; let C_triv := Z1 + M₀ + B_corr
        max (C_triv * (2 * C_Δ1) ^ 3) (C_triv * (4 * ε_small⁻¹ * Z1 * C_Δ1) ^ 3)) := ⟨_, rfl⟩
  obtain ⟨C_raw, hCraw_nn, hgood_le, hbad_le⟩ :
      ∃ C_raw : ℝ, 0 ≤ C_raw ∧ C_good ≤ C_raw ∧ C_bad ≤ C_raw :=
    ⟨max C_good C_bad, hCgood_nn.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  refine ⟨C_raw * Zmax ^ 35, by positivity, ?_⟩
  intro Ω _ P _ p n _ hn K hK0 hK A hA hAu hpn W hW z hz hz_lo hz_hi
    H_A m₀ κBar hm₀ hden₀ hJ₀_sil
  have hs : 1 ≤ Zmax / z.im := one_le_s_of_norm_le' hz hz_hi
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hκ : ∀ a : Fin p, |κBar a| ≤ M₄ + 3 := fun a ↦ abs_kappaBar_le hn hW a
  have hden₀_ne : ∀ i : Fin p, 1 + (hA.isHermitian.eigenvalues i : ℂ) * m₀ ≠ 0 := fun i h ↦ by
    have h1 := hden₀ (hA.isHermitian.eigenvalues i)
      ⟨hA.eigenvalues_nonneg i, (eigenvalues_le_l2_opNorm_of_posSemidef hA i).trans hAu⟩
    rw [h, norm_zero] at h1; linarith
  have hJ₀ : c₁ ≤ ‖1 - edgeJ n hA m₀ z‖ := by
    rw [edgeJ_eq_silversteinJ hn hA hz_ne hden₀_ne]; exact hJ₀_sil
  have hΔ1_bd := hCΔ1 hn hA hAu hpn hW hz hz_hi
  obtain ⟨hE1_bd, hcorr_bd, hball⟩ := hlip hn hA hAu hpn hκ hz_lo hz_hi hm₀ hden₀ hJ₀
  have hfac_nn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) * (Zmax / z.im) ^ 35 := by positivity
  have htarget_raw : ‖(n : ℂ) * ((∫ ω, companionStieltjes A (W ω) z ∂P) - m₀) -
        edgeCorrection n hA κBar m₀ z‖ ≤
      C_raw * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (Zmax / z.im) ^ 35) := by
    by_cases hclose : ‖(-detBeta P A W z / z) - m₀‖ ≤ ε_small
    · obtain ⟨hm_bd, h1Jmix_lo, h1Jm_lo, hJmix_lip, hE_lip⟩ := hball hclose
      have h0 := norm_integral_trace_sub_edgeE_le hn hc₂ hA hW 0 hz h1Jm_lo
      simp only [pow_zero, one_mul] at h0
      have htr0 := h0.trans (hCtr hn hK0 hK (norm_nonneg A) hAu hpn (by norm_num) hz hz_hi)
      have h1 := norm_integral_trace_sub_edgeE_le hn hc₂ hA hW 1 hz h1Jm_lo
      simp only [pow_one] at h1
      have htr1 := h1.trans (hCtr hn hK0 hK (norm_nonneg A) hAu hpn le_rfl hz hz_hi)
      have hgood := edge_expansion_close_case hn hA hW hz hZmax hM₀ hc₁ hc₂ hLJ_nn hBE_nn hLE_nn
        hCΔ1_nn hCtr_nn hs hz_hi κBar hm₀ hJ₀ hm_bd h1Jmix_lo hJmix_lip hE_lip hE1_bd hΔ1_bd
        htr0 htr1
      dsimp only at hgood hCgood_eq; rw [← hCgood_eq, mul_assoc] at hgood
      exact hgood.trans (mul_le_mul_of_nonneg_right hgood_le hfac_nn)
    · push Not at hclose
      have hbad := edge_expansion_far_case hn hA hW hz hZmax hM₀ hBcorr_nn hε_pos hCΔ1_nn
        hz_hi κBar hm₀ hcorr_bd hclose hΔ1_bd
      dsimp only at hbad hCbad_eq; rw [← hCbad_eq, mul_assoc] at hbad
      exact hbad.trans (mul_le_mul_of_nonneg_right hbad_le hfac_nn)
  rw [← mul_assoc] at htarget_raw
  exact htarget_raw.trans_eq (mul_rpow_div_pow35 C_raw Zmax _ _)

end MainEdgeExpansion

end ProbabilityTheory

