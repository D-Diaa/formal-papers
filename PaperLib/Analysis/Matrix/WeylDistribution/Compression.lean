/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.WeylDistribution.Interlacing

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Extradimensional and Constant-Scalar Compression for Weyl Distributions

Extradimensional eigenvalue and singular-value distribution invariance under isometric
compressions `P_kᴴ * X_k * P_k` (`P_kᴴ * P_k = 1`) when the ambient-to-compressed dimension
defect is `o(n_k)`, constant-scalar compression invariance under linear dimension ratios
`n'_k ≥ c n_k` (`c > 0`), together with concrete strict-interlacing and half-dimension sharpness
witnesses.

## Main declarations

- **Extradimensional compression**: `PaperLib.Matrix.isWeylEigenvalueDist_iff_compression`,
  `PaperLib.Matrix.isWeylSingularValueDist_iff_compression`,
  `PaperLib.Matrix.isWeylSingularValueDist_iff_compression_of_bdd_ratio`.
- **Constant-scalar compression**:
  `PaperLib.Matrix.isWeylEigenvalueDist_const_scalar_of_compression`,
  `PaperLib.Matrix.isWeylZeroDistributed_compression`,
  `PaperLib.Matrix.isWeylSingularValueDist_const_scalar_of_compression`.
- **Non-vacuity and sharpness witnesses**: `PaperLib.Matrix.interlacingWitnessMatrix`,
  `PaperLib.Matrix.interlacingWitnessIsometry`,
  `PaperLib.Matrix.interlacingWitnessIsometry_apply`,
  `PaperLib.Matrix.isHermitian_interlacingWitnessMatrix`,
  `PaperLib.Matrix.conjTranspose_mul_interlacingWitnessIsometry`,
  `PaperLib.Matrix.eigenvalues₀_interlacingWitness_strict`,
  `PaperLib.Matrix.halfProjectionMatrix`, `PaperLib.Matrix.halfCompressionMatrix`,
  `PaperLib.Matrix.halfProjectionMatrix_apply`, `PaperLib.Matrix.halfCompressionMatrix_apply`,
  `PaperLib.Matrix.conjTranspose_mul_halfProjectionMatrix`,
  `PaperLib.Matrix.halfProjection_mul_halfCompression`,
  `PaperLib.Matrix.isWeylEigenvalueDist_halfCompression_projected`,
  `PaperLib.Matrix.not_isWeylEigenvalueDist_halfCompression`.

## References

- C. Garoni and S. Serra-Capizzano, *Generalized Locally Toeplitz Sequences: Theory and
  Applications*, Springer, 2017, `doi:10.1007/978-3-319-53679-8`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
- R. Bhatia, *Matrix Analysis*, Springer, 1997, `doi:10.1007/978-1-4612-0653-8`.
- R. C. Thompson, *Principal submatrices IX: Interlacing inequalities for singular values of
  submatrices*, Linear Algebra Appl., 1972, `doi:10.1016/0024-3795(72)90013-4`.
- G. Barbarino, C. Garoni, and S. Serra-Capizzano, *Block generalized locally Toeplitz sequences:
  theory and applications in the unidimensional case*, Electron. Trans. Numer. Anal. **53**
  (2020), 28–112, `doi:10.1553/etna_vol53s28`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Topology _root_.Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PaperLib.Matrix

/-! ### Private Helpers -/

section Helpers

private lemma sum_sub_shift_le_of_antitone (τ : ℕ → ℝ) {M : ℝ}
    (hτ0 : ∀ j, 0 ≤ τ j) (hτM : ∀ j, τ j ≤ M) (d r : ℕ) :
    ∑ j ∈ Finset.range (d - r), (τ j - τ (j + r)) ≤ (r : ℝ) * M := by
  by_cases hrd : d ≤ r
  · have : 0 ≤ M := (hτ0 0).trans (hτM 0)
    rw [Nat.sub_eq_zero_of_le hrd, Finset.range_zero, Finset.sum_empty]; positivity
  · push Not at hrd
    have h1 := Finset.sum_range_add_sum_Ico τ (Nat.sub_le d r)
    have h2 := Finset.sum_range_add_sum_Ico τ hrd.le
    have hshift : ∑ j ∈ Finset.range (d - r), τ (j + r) = ∑ j ∈ Finset.Ico r d, τ j :=
      Finset.sum_bij (fun j _ ↦ j + r)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - r, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hb; omega),
          by have := Finset.mem_Ico.mp hb; omega⟩) (fun _ _ ↦ rfl)
    have hhead : ∑ j ∈ Finset.range r, τ j ≤ (r : ℝ) * M :=
      (Finset.sum_le_sum fun j _ ↦ hτM j).trans_eq (by simp [nsmul_eq_mul])
    rw [Finset.sum_sub_distrib, hshift]
    linarith [Finset.sum_nonneg (s := Finset.Ico (d - r) d) fun j _ ↦ hτ0 j]

private def realClamp (R₀ t : ℝ) : ℝ := max (-R₀) (min t R₀)

private lemma realClamp_mono (R₀ : ℝ) : Monotone (realClamp R₀) := fun _ _ h ↦
  max_le_max_left (-R₀) (min_le_min_right R₀ h)

private lemma le_realClamp (R₀ t : ℝ) : -R₀ ≤ realClamp R₀ t := le_max_left _ _

private lemma realClamp_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (t : ℝ) : realClamp R₀ t ≤ R₀ :=
  max_le (by linarith) (min_le_right _ _)

private lemma eq_realClamp_of_support {G : ℂ → ℝ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hGsupp : ∀ z : ℂ, R₀ ≤ ‖z‖ → G z = 0) (t : ℝ) : G (t : ℂ) = G (realClamp R₀ t : ℂ) := by
  dsimp only [realClamp]
  have hn : ∀ u : ℝ, ‖(u : ℂ)‖ = |u| := fun u ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  rcases le_total t R₀ with h1 | h1
  · rw [min_eq_left h1]; rcases le_total (-R₀) t with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, hGsupp _ (by rw [hn]; exact le_abs.mpr (Or.inr (by linarith))),
        hGsupp _ (by rw [hn, abs_neg, abs_of_nonneg hR₀])]
  · rw [min_eq_right h1, max_eq_right (by linarith),
      hGsupp _ (by rw [hn, abs_of_nonneg (hR₀.trans h1)]; exact h1),
      hGsupp _ (by rw [hn, abs_of_nonneg hR₀])]

private lemma exists_eps_lipschitz_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) {η : ℝ} (hη : 0 < η) :
    ∃ (L C R : ℝ), 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ R ∧
      (∀ x y : E, |F x - F y| ≤ η + L * dist x y) ∧ (∀ x : E, |F x| ≤ C) ∧
      (∀ x : E, R ≤ ‖x‖ → F x = 0) := by
  obtain ⟨R₀, hR₀⟩ := hFs.isCompact.isBounded.subset_closedBall (0 : E); set R₁ := max R₀ 0
  obtain ⟨C₀, hC₀⟩ := (hFs.isCompact_range hFc).isBounded.subset_closedBall (0 : ℝ)
  set C := max C₀ 0; have hC0 : 0 ≤ C := le_max_right _ _
  have hFC : ∀ x : E, |F x| ≤ C := fun x ↦ by
    have := hC₀ ⟨x, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨δ, hδ, hF_near⟩ :=
    Metric.uniformContinuous_iff.mp (hFs.uniformContinuous_of_continuous hFc) η hη
  refine ⟨(2 * C + 1) / δ, C, R₁ + 1, by positivity, hC0, by positivity, fun x y ↦ ?_, hFC,
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hb := hR₀ hmem; rw [Metric.mem_closedBall, dist_zero_right] at hb
      linarith [le_max_left R₀ 0]⟩
  by_cases hxy : dist x y < δ
  · exact (by simpa [Real.dist_eq] using hF_near hxy : |F x - F y| < η).le.trans
      (le_add_of_nonneg_right (by positivity))
  · push Not at hxy
    have h1 : 2 * C + 1 ≤ (2 * C + 1) / δ * dist x y :=
      ((div_le_iff₀ hδ).mp le_rfl).trans (mul_le_mul_of_nonneg_left hxy (by positivity))
    calc |F x - F y| ≤ |F x| + |F y| := abs_sub _ _
      _ ≤ C + C := add_le_add (hFC x) (hFC y)
      _ ≤ η + (2 * C + 1) / δ * dist x y := by linarith

private lemma tendsto_nat_atTop_of_ge_mul {d d' : ℕ → ℕ} (hdim : Tendsto d atTop atTop)
    {c : ℝ} (hc0 : 0 < c) (hck : ∀ᶠ k in atTop, c * d k ≤ d' k) : Tendsto d' atTop atTop := by
  rw [tendsto_atTop_atTop] at hdim ⊢; intro b
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hck; obtain ⟨K₂, hK₂⟩ := hdim (Nat.ceil ((b : ℝ) / c))
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hceil : (b : ℝ) / c ≤ d k :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK₂ k (le_of_max_le_right hk))
  exact_mod_cast (by rw [mul_div_cancel₀ _ hc0.ne'] : (b : ℝ) = c * ((b : ℝ) / c)).trans_le
    ((mul_le_mul_of_nonneg_left hceil hc0.le).trans (hK₁ k (le_of_max_le_left hk)))

private lemma eventually_half_le_of_tendsto_div_one {d d' : ℕ → ℕ} (hdim : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k ↦ (d' k : ℝ) / d k) atTop (𝓝 1)) :
    ∀ᶠ k in atTop, (1 / 2 : ℝ) * d k ≤ d' k := by
  filter_upwards [(tendsto_order.mp hratio).1 (1 / 2) (by norm_num),
    hdim.eventually_ge_atTop 1] with k hr hk1
  exact ((lt_div_iff₀ (by exact_mod_cast (by omega : 0 < d k) : (0 : ℝ) < d k)).mp hr).le

private lemma inv_mul_le_inv_mul_add {M N c S₁ S₂ dm : ℝ} (hc0 : 0 < c) (hMpos : 0 < M)
    (hNpos : 0 < N) (hck : c * N ≤ M) (hS₂ : 0 ≤ S₂) (hcard : S₂ ≤ S₁ + dm) :
    M⁻¹ * S₂ ≤ c⁻¹ * (N⁻¹ * S₁ + dm / N) := by
  have hinv_le : M⁻¹ ≤ c⁻¹ * N⁻¹ := by
    rw [← one_div, le_mul_inv_iff₀ hNpos, one_div_mul_eq_div, div_le_iff₀ hMpos]
    calc N = c⁻¹ * (c * N) := by rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
      _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left hck (by positivity)
  exact (mul_le_mul hinv_le hcard hS₂ (by positivity)).trans_eq (by rw [div_eq_inv_mul]; ring)

private lemma tendsto_defect_div_atTop_zero {n n' : ℕ → Type*}
    [∀ k, Fintype (n k)] [∀ k, Fintype (n' k)]
    (hcard : ∀ k, Fintype.card (n' k) ≤ Fintype.card (n k))
    (hdim' : Tendsto (fun k ↦ Fintype.card (n' k)) atTop atTop)
    (hratio : Tendsto (fun k ↦ (Fintype.card (n' k) : ℝ) / Fintype.card (n k)) atTop (𝓝 1)) :
    Tendsto (fun k ↦ ((Fintype.card (n k) - Fintype.card (n' k) : ℕ) : ℝ) /
      Fintype.card (n' k)) atTop (𝓝 0) := by
  refine (by simpa using (hratio.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ))) :
    Tendsto (fun k ↦ ((Fintype.card (n' k) : ℝ) / Fintype.card (n k))⁻¹ - 1)
      atTop (𝓝 0)).congr' ?_
  filter_upwards [hdim'.eventually_ge_atTop 1] with k hk
  have hMpos : (Fintype.card (n' k) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card (n' k) ≠ 0)
  have hNpos : (Fintype.card (n k) : ℝ) ≠ 0 := by
    have := hcard k; exact_mod_cast (by omega : Fintype.card (n k) ≠ 0)
  rw [Nat.cast_sub (hcard k), inv_div]; field_simp [hMpos, hNpos]

private lemma abs_avg_sub_le_of_interlacing_sequences {N M r : ℕ} (hMN : M ≤ N) (hMpos : 0 < M)
    (hr : N - M ≤ r) (α : Fin N → ℝ) (β : Fin M → ℝ) (τ : ℕ → ℝ) {ε₀ B L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hτ_nonneg : ∀ j, 0 ≤ τ j) (hτ_le : ∀ j, τ j ≤ B)
    (hτ_eq : ∀ j : Fin N, τ j = α j) (hτ_zero : ∀ j, N ≤ j → τ j = 0)
    (hβ_nonneg : ∀ j : Fin M, 0 ≤ β j)
    (hα_up : ∀ j : Fin M, β j ≤ α ⟨j.val, j.isLt.trans_le hMN⟩)
    (hα_lo : ∀ j : Fin M, ∀ hjr : j.val + r < N, α ⟨j.val + r, hjr⟩ ≤ β j)
    {g : ℝ → ℝ} (hglip : ∀ x y : ℝ, |g x - g y| ≤ ε₀ + L * |x - y|)
    (hgbdd : ∀ x : ℝ, |g x| ≤ C) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, g (α i) - (M : ℝ)⁻¹ * ∑ j : Fin M, g (β j)| ≤
      ε₀ + (L * B + 2 * C) * ((r : ℝ) / M) := by
  have hMpos' : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsumX : ∑ i : Fin N, g (α i) =
      ∑ j ∈ Finset.range M, g (τ j) + ∑ j ∈ Finset.Ico M N, g (τ j) := by
    rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ hMN]; congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by
        have hjd : j < N := (Finset.mem_range.mp hj).trans_le hMN
        simp only [hjd, ↓reduceDIte, hτ_eq ⟨j, hjd⟩]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        have hjd : j < N := (Finset.mem_Ico.mp hj).2; simp only [hjd, ↓reduceDIte, hτ_eq ⟨j, hjd⟩]
  rw [hsumX, Finset.sum_fin_eq_sum_range (fun j : Fin M ↦ g (β j))]
  set SX₁ := ∑ j ∈ Finset.range M, g (τ j); set SX₂ := ∑ j ∈ Finset.Ico M N, g (τ j)
  set SY := ∑ j ∈ Finset.range M, (if hj : j < M then g (β ⟨j, hj⟩) else 0)
  have hpart1 : |(M : ℝ)⁻¹ * (SX₁ - SY)| ≤ ε₀ + L * B * ((r : ℝ) / M) := by
    rw [abs_mul, abs_inv, Nat.abs_cast]
    have hterm : ∀ j ∈ Finset.range M,
        |g (τ j) - (if hj : j < M then g (β ⟨j, hj⟩) else 0)| ≤ ε₀ + L * (τ j - τ (j + r)) := by
      intro j hj; have hjd : j < M := Finset.mem_range.mp hj
      simp only [hjd, ↓reduceDIte, hτ_eq ⟨j, hjd.trans_le hMN⟩]; have hup := hα_up ⟨j, hjd⟩
      have hlo : τ (j + r) ≤ β ⟨j, hjd⟩ := by
        by_cases hjr : j + r < N
        · rw [hτ_eq ⟨j + r, hjr⟩]; exact hα_lo ⟨j, hjd⟩ hjr
        · rw [hτ_zero (j + r) (by omega)]; exact hβ_nonneg ⟨j, hjd⟩
      have habs : |α ⟨j, hjd.trans_le hMN⟩ - β ⟨j, hjd⟩| ≤
          α ⟨j, hjd.trans_le hMN⟩ - τ (j + r) := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith [hglip (α ⟨j, hjd.trans_le hMN⟩) (β ⟨j, hjd⟩), mul_le_mul_of_nonneg_left habs hL]
    have hdiff_sum : |SX₁ - SY| ≤ (M : ℝ) * ε₀ + L * B * (r : ℝ) := by
      dsimp only [SX₁, SY]; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show Finset.range M = Finset.range ((M + r) - r) by congr 1; omega, ← Finset.mul_sum]
      have := sum_sub_shift_le_of_antitone τ hτ_nonneg hτ_le (M + r) r; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_sum (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹)
    rw [mul_add, ← mul_assoc _ (M : ℝ) ε₀, inv_mul_cancel₀ hMpos'.ne', one_mul,
      show (M : ℝ)⁻¹ * (L * B * (r : ℝ)) = L * B * ((r : ℝ) / M) by rw [div_eq_inv_mul]; ring]
      at hmul
    exact hmul
  have hSX₁_bdd : |SX₁| ≤ (M : ℝ) * C := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ hgbdd _).trans_eq (by simp [nsmul_eq_mul]))
  have hSX₂_bdd : |SX₂| ≤ ((N - M : ℕ) : ℝ) * C := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ hgbdd _).trans_eq (by simp [nsmul_eq_mul]))
  have hpart2 : |((N : ℝ)⁻¹ - (M : ℝ)⁻¹) * SX₁| ≤ C * (((N - M : ℕ) : ℝ) / N) := by
    have hinv : |(N : ℝ)⁻¹ - (M : ℝ)⁻¹| = ((N - M : ℕ) : ℝ) / ((M : ℝ) * N) := by
      have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
      rw [abs_of_nonpos (by have := inv_anti₀ hMpos' hMN'; linarith), Nat.cast_sub hMN]
      field_simp [hMpos'.ne', hNpos'.ne']; ring
    rw [abs_mul, hinv]
    exact (mul_le_mul_of_nonneg_left hSX₁_bdd (by positivity)).trans_eq
      (by field_simp [hMpos'.ne', hNpos'.ne'])
  have hpart3 : |(N : ℝ)⁻¹ * SX₂| ≤ C * (((N - M : ℕ) : ℝ) / N) := by
    rw [abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left hSX₂_bdd (by positivity)).trans_eq
      (by rw [div_eq_inv_mul]; ring)
  have hNM_le_r : ((N - M : ℕ) : ℝ) / N ≤ (r : ℝ) / M :=
    div_le_div₀ (by positivity) (by exact_mod_cast hr) hMpos' (by exact_mod_cast hMN)
  rw [show (N : ℝ)⁻¹ * (SX₁ + SX₂) - (M : ℝ)⁻¹ * SY =
      (M : ℝ)⁻¹ * (SX₁ - SY) + (((N : ℝ)⁻¹ - (M : ℝ)⁻¹) * SX₁ + (N : ℝ)⁻¹ * SX₂) by ring]
  have htri := (abs_add_le ((M : ℝ)⁻¹ * (SX₁ - SY))
    (((N : ℝ)⁻¹ - (M : ℝ)⁻¹) * SX₁ + (N : ℝ)⁻¹ * SX₂)).trans
    (add_le_add_right (abs_add_le (((N : ℝ)⁻¹ - (M : ℝ)⁻¹) * SX₁) ((N : ℝ)⁻¹ * SX₂)) _)
  linarith [mul_le_mul_of_nonneg_left hNM_le_r hC]

private lemma tendsto_abs_avg_sub_const_of_tail_card {E : Type*} [NormedAddCommGroup E]
    {N : ℕ → ℕ} {v : ∀ k, Fin (N k) → E} {a : E} (hdim : Tendsto N atTop atTop)
    (htail : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ ((N k : ℕ) : ℝ)⁻¹ *
      ((Finset.univ.filter fun j : Fin (N k) ↦ ε ≤ dist (v k j) a).card : ℝ)) atTop (𝓝 0))
    {F : E → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    Tendsto (fun k ↦ ((N k : ℕ) : ℝ)⁻¹ * ∑ j : Fin (N k), F (v k j)) atTop (𝓝 (F a)) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨C₀, hC₀⟩ := (hFs.isCompact_range hFc).isBounded.subset_closedBall (0 : ℝ)
  set C := max C₀ 0
  have hFC : ∀ x : E, |F x| ≤ C := fun x ↦ by
    have := hC₀ ⟨x, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨ε, hε, hF_near⟩ :=
    Metric.continuousAt_iff.mp (hFc.continuousAt (x := a)) (η / 2) (half_pos hη)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (htail ε hε)
    ((η / 2) / (2 * C + 1)) (div_pos (half_pos hη) (by positivity))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdim.eventually_ge_atTop 1)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hkM1 := hK₂ k (le_of_max_le_right hk); have ht1 := hK₁ k (le_of_max_le_left hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht1
  set M := N k; have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let S := Finset.univ.filter fun j : Fin M ↦ ε ≤ dist (v k j) a
  have hsum_le : |∑ j : Fin M, (F (v k j) - F a)| ≤
      (S.card : ℝ) * (2 * C + 1) + (M : ℝ) * (η / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M ↦ ε ≤ dist (v k j) a)]
    refine add_le_add ((Finset.sum_le_sum (f := fun j : Fin M ↦ |F (v k j) - F a|)
      (g := fun _ ↦ 2 * C + 1) fun j _ ↦ ((abs_sub _ _).trans
        (add_le_add (hFC _) (hFC _))).trans (by linarith)).trans_eq
          (by simp [S, nsmul_eq_mul]; ring))
      ((Finset.sum_le_sum fun j hj ↦ (hF_near (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj; exact hj)).le).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast
              (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin M))
              (half_pos hη).le))
  have hdiff : ((M : ℕ) : ℝ)⁻¹ * ∑ j : Fin M, F (v k j) - F a =
      (M : ℝ)⁻¹ * ∑ j : Fin M, (F (v k j) - F a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
  rw [Real.dist_eq, hdiff, abs_mul, abs_inv, Nat.abs_cast]
  have h1 := (mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹)).trans_eq
    (by rw [mul_add, ← mul_assoc _ (M : ℝ) (η / 2), inv_mul_cancel₀ hMpos.ne', one_mul,
      ← mul_assoc])
  linarith [(mul_lt_mul_of_pos_right ht1 (by positivity : 0 < 2 * C + 1)).trans_eq
    (div_mul_cancel₀ _ (by positivity))]

private lemma tendsto_tail_card_of_const_avg {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {N : ℕ → ℕ} {v : ∀ k, Fin (N k) → E} (hdim : Tendsto N atTop atTop) {a : E}
    (hlim : ∀ (F : E → ℝ), Continuous F → HasCompactSupport F →
      Tendsto (fun k ↦ ((N k : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N k), F (v k i)) atTop (𝓝 (F a)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ ((N k : ℕ) : ℝ)⁻¹ *
      ((Finset.univ.filter fun i : Fin (N k) ↦ ε ≤ dist (v k i) a).card : ℝ)) atTop (𝓝 0) := by
  let Φ : E → ℝ := fun x ↦ max 0 (1 - dist x a / ε)
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a ε) fun x hx ↦ by
      by_contra hnot; have hgt : ε < dist x a := by simpa [Metric.mem_closedBall] using hnot
      refine hx ?_; dsimp only [Φ]; rw [max_eq_left (by have := (one_lt_div hε).mpr hgt; linarith)]
  have hlimΦ := hlim Φ (by fun_prop) hΦ_supp; rw [show Φ a = 1 by simp [Φ]] at hlimΦ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlimΦ)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hdim.eventually_ge_atTop 1] with k hk1
  set M := N k; have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [show (1 : ℝ) = (M : ℝ)⁻¹ * ∑ _i : Fin M, (1 : ℝ) from by
      simp [nsmul_eq_mul, inv_mul_cancel₀ hMpos.ne'], ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← nsmul_one, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ by
      have : Φ (v k i) ≤ 1 := max_le zero_le_one (by
        have := div_nonneg (dist_nonneg (x := v k i) (y := a)) hε.le; linarith)
      linarith)
  have h0 : Φ (v k i) = 0 := by
    dsimp only [Φ]; rw [max_eq_left]; have := (one_le_div hε).mpr (Finset.mem_filter.mp hi).2
    linarith
  rw [h0, sub_zero]

private lemma card_interlacing_tail_le {N M r : ℕ} (hMN : M ≤ N)
    (α : Fin N → ℝ) (β : Fin M → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hup : ∀ j : Fin M, a + ε ≤ β j → a + ε ≤ α ⟨j.val, j.isLt.trans_le hMN⟩)
    (hlo : ∀ j : Fin M, β j ≤ a - ε → ∀ hjr : j.val + r < N, α ⟨j.val + r, hjr⟩ ≤ a - ε) :
    ((Finset.univ.filter fun j : Fin M ↦ ε ≤ |β j - a|).card : ℝ) ≤
      ((Finset.univ.filter fun i : Fin N ↦ ε ≤ |α i - a|).card : ℝ) + ((r - (N - M) : ℕ) : ℝ) := by
  let SY := Finset.univ.filter fun j : Fin M ↦ ε ≤ |β j - a|
  let SX := Finset.univ.filter fun i : Fin N ↦ ε ≤ |α i - a|
  let SY_hi := SY.filter fun j : Fin M ↦ a + ε ≤ β j
  let SY_lo_in := SY.filter fun j : Fin M ↦ ¬ (a + ε ≤ β j) ∧ (j : ℕ) + r < N
  let SY_lo_ov := SY.filter fun j : Fin M ↦ ¬ (a + ε ≤ β j) ∧ ¬ ((j : ℕ) + r < N)
  let SX_hi := SX.filter fun i : Fin N ↦ a + ε ≤ α i
  let SX_lo := SX.filter fun i : Fin N ↦ ¬ (a + ε ≤ α i)
  have hSY_sub : SY.card ≤ SY_hi.card + (SY_lo_in.card + SY_lo_ov.card) := by
    refine (Finset.card_le_card (t := SY_hi ∪ (SY_lo_in ∪ SY_lo_ov)) fun j hj ↦ ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    simp only [SY_hi, SY_lo_in, SY_lo_ov, Finset.mem_union, Finset.mem_filter, hj, true_and]
    by_cases h1 : a + ε ≤ β j <;> by_cases h2 : (j : ℕ) + r < N <;> simp [h1, h2]
  have hSX_eq : SX_hi.card + SX_lo.card = SX.card :=
    Finset.card_filter_add_card_filter_not (s := SX) (fun i : Fin N ↦ a + ε ≤ α i)
  have hhi_card : SY_hi.card ≤ SX_hi.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun j : SY_hi ↦ ⟨⟨j.1.val, j.1.isLt.trans_le hMN⟩, by
        obtain ⟨_, hhi⟩ := Finset.mem_filter.mp j.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_abs.mpr (Or.inl (by linarith [hup j.1 hhi]))⟩, hup j.1 hhi⟩⟩)
      fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (fun x : SX_hi ↦ x.1.val) h))
  have hlo_card : SY_lo_in.card ≤ SX_lo.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun j : SY_lo_in ↦
        have hj := Finset.mem_filter.mp j.2
        have hβle : β j.1 ≤ a - ε := by
          rcases le_abs.mp (Finset.mem_filter.mp hj.1).2 with hp | hn <;> linarith [hj.2.1]
        ⟨⟨(j.1 : ℕ) + r, hj.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_abs.mpr (Or.inr (by linarith [hlo j.1 hβle hj.2.2]))⟩,
          by linarith [hlo j.1 hβle hj.2.2]⟩⟩)
      fun _ _ h ↦ Subtype.ext (Fin.ext (by
        have := congrArg (fun x : SX_lo ↦ x.1.val) h; dsimp only at this; omega))
  have hov_card : SY_lo_ov.card ≤ r - (N - M) := by
    rw [← Fintype.card_coe, ← Fintype.card_fin (r - (N - M))]
    refine Fintype.card_le_of_injective
      (fun j : SY_lo_ov ↦ ⟨(j.1 : ℕ) + r - N, by
        have := (Finset.mem_filter.mp j.2).2.2; have := j.1.isLt; omega⟩)
      fun j₁ j₂ h ↦ Subtype.ext (Fin.ext (by
        have := (Finset.mem_filter.mp j₁.2).2.2; have := (Finset.mem_filter.mp j₂.2).2.2
        have := congrArg (fun x : Fin (r - (N - M)) ↦ x.val) h; dsimp only at this; omega))
  exact_mod_cast (by omega : SY.card ≤ SX.card + (r - (N - M)))

private lemma tendsto_interlaced_tail_of_ge_mul {N M dm : ℕ → ℕ}
    (sX : ∀ k, Fin (N k) → ℝ) (sY : ∀ k, Fin (M k) → ℝ)
    (hMN : ∀ k, M k ≤ N k) (hdim_M : Tendsto M atTop atTop)
    {c a ε : ℝ} (hc0 : 0 < c) (hε : 0 < ε)
    (hck : ∀ᶠ k in atTop, c * N k ≤ M k)
    (hratio_dm : Tendsto (fun k ↦ (dm k : ℝ) / N k) atTop (𝓝 0))
    (htail_X : Tendsto (fun k ↦ ((N k : ℕ) : ℝ)⁻¹ *
      ((Finset.univ.filter fun i : Fin (N k) ↦ ε ≤ dist (sX k i) a).card : ℝ)) atTop (𝓝 0))
    (hup : ∀ᶠ k in atTop, ∀ j : Fin (M k), sY k j ≤ sX k ⟨j.val, j.isLt.trans_le (hMN k)⟩)
    (hlo : ∀ᶠ k in atTop, ∀ (j : Fin (M k)) (hjr : j.val + ((N k - M k) + dm k) < N k),
      sX k ⟨j.val + ((N k - M k) + dm k), hjr⟩ ≤ sY k j) :
    Tendsto (fun k ↦ ((M k : ℕ) : ℝ)⁻¹ *
      ((Finset.univ.filter fun j : Fin (M k) ↦ ε ≤ dist (sY k j) a).card : ℝ)) atTop (𝓝 0) := by
  simp only [Real.dist_eq] at htail_X ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (htail_X.add hratio_dm).const_mul c⁻¹)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hck, hdim_M.eventually_ge_atTop 1, hup, hlo] with k hck1 hkM1 hupk hlok
  have hcard_le := card_interlacing_tail_le (r := (N k - M k) + dm k) (hMN k) (sX k) (sY k) a hε
    (fun j hj ↦ by linarith [hupk j]) (fun j hj hjr ↦ by linarith [hlok j hjr])
  rw [show (N k - M k) + dm k - (N k - M k) = dm k by omega] at hcard_le; have := hMN k
  exact inv_mul_le_inv_mul_add hc0 (by exact_mod_cast (by omega : 0 < M k))
    (by exact_mod_cast (by omega : 0 < N k)) hck1 (by positivity) hcard_le

private lemma weylEigenvalueSymbolAvg_const_scalar {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hμ0 : 0 < μ Ω) (hμtop : μ Ω < ⊤) {s : ℕ} (hs : 0 < s)
    (a : ℝ) (F : ℂ → ℝ) :
    weylEigenvalueSymbolAvg μ Ω (fun _ ↦ (a : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)) F =
      F (a : ℂ) := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have hreal : 0 < μ.real Ω := ENNReal.toReal_pos hμ0.ne' hμtop.ne
  have hpos_s : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [weylEigenvalueSymbolAvg_def]; simp_rw [smul_one_eq_diagonal, weylEigenvalueAvg_diagonal]
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hpos_s, one_mul, setIntegral_const, smul_eq_mul, inv_mul_cancel₀ hreal.ne']

private lemma weylSingularValueSymbolAvg_const_scalar {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hμ0 : 0 < μ Ω) (hμtop : μ Ω < ⊤) {s : ℕ} (hs : 0 < s)
    {a : ℝ} (ha : 0 ≤ a) (F : ℝ → ℝ) :
    weylSingularValueSymbolAvg μ Ω (fun _ ↦ (a : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)) F =
      F a := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have hreal : 0 < μ.real Ω := ENNReal.toReal_pos hμ0.ne' hμtop.ne
  have hpos_s : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hnorm_a : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [weylSingularValueSymbolAvg_def]
  simp_rw [smul_one_eq_diagonal, weylSingularValueAvg_diagonal, hnorm_a]
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hpos_s, one_mul, setIntegral_const, smul_eq_mul, inv_mul_cancel₀ hreal.ne']

private lemma isWeylSingularValueDist_iff_of_tendsto_sub {α : Type*} [MeasurableSpace α]
    {m n m' n' : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (m' k)] [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s t : ℕ} {X : ∀ k, Matrix (m k) (n k) ℂ} {Y : ∀ k, Matrix (m' k) (n' k) ℂ}
    {μ : Measure α} {Ω : Set α} {f : α → Matrix (Fin s) (Fin t) ℂ}
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop ↔
      Tendsto (fun k ↦ min (Fintype.card (m' k)) (Fintype.card (n' k))) atTop atTop)
    (havg : ∀ {F : ℝ → ℝ}, Continuous F → HasCompactSupport F →
      Tendsto (fun k ↦ weylSingularValueAvg (X k) F - weylSingularValueAvg (Y k) F)
        atTop (𝓝 0)) :
    IsWeylSingularValueDist X μ Ω f ↔ IsWeylSingularValueDist Y μ Ω f := by
  constructor
  · rintro ⟨hμ0, hμtop, hs, ht, hdimX, hf, hlim⟩
    exact ⟨hμ0, hμtop, hs, ht, hdim.mp hdimX, hf, fun F hFc hFs ↦ by
      simpa only [sub_zero, sub_sub_cancel] using (hlim F hFc hFs).sub (havg hFc hFs)⟩
  · rintro ⟨hμ0, hμtop, hs, ht, hdimY, hf, hlim⟩
    exact ⟨hμ0, hμtop, hs, ht, hdim.mpr hdimY, hf, fun F hFc hFs ↦ by
      simpa only [add_zero, add_sub_cancel] using (hlim F hFc hFs).add (havg hFc hFs)⟩

private lemma isWeylEigenvalueDist_iff_of_tendsto_sub {α : Type*} [MeasurableSpace α]
    {n n' : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s : ℕ} {X : ∀ k, Matrix (n k) (n k) ℂ} {Y : ∀ k, Matrix (n' k) (n' k) ℂ}
    {μ : Measure α} {Ω : Set α} {f : α → Matrix (Fin s) (Fin s) ℂ}
    (hdim : Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop ↔
      Tendsto (fun k ↦ Fintype.card (n' k)) atTop atTop)
    (havg : ∀ {F : ℂ → ℝ}, Continuous F → HasCompactSupport F →
      Tendsto (fun k ↦ weylEigenvalueAvg (X k) F - weylEigenvalueAvg (Y k) F) atTop (𝓝 0)) :
    IsWeylEigenvalueDist X μ Ω f ↔ IsWeylEigenvalueDist Y μ Ω f := by
  constructor
  · rintro ⟨hμ0, hμtop, hs, hdimX, hf, hlim⟩
    exact ⟨hμ0, hμtop, hs, hdim.mp hdimX, hf, fun F hFc hFs ↦ by
      simpa only [sub_zero, sub_sub_cancel] using (hlim F hFc hFs).sub (havg hFc hFs)⟩
  · rintro ⟨hμ0, hμtop, hs, hdimY, hf, hlim⟩
    exact ⟨hμ0, hμtop, hs, hdim.mpr hdimY, hf, fun F hFc hFs ↦ by
      simpa only [add_zero, add_sub_cancel] using (hlim F hFc hFs).add (havg hFc hFs)⟩

end Helpers

/-! ### Section 1: Extradimensional Eigenvalue and Singular-Value Compression Theorems -/

section ExtradimensionalCompression

/-- **Extradimensional eigenvalue distribution theorem**: if `X_k` is Hermitian and
`Y_k = P_kᴴ * X_k * P_k` is an isometric compression (`P_kᴴ * P_k = 1`) with
`card (n'_k) / card (n_k) → 1`, then `X_k ∼_λ f` if and only if `Y_k ∼_λ f`. -/
theorem isWeylEigenvalueDist_iff_compression {α : Type*} [MeasurableSpace α]
    {n n' : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s : ℕ} {X : ∀ k, Matrix (n k) (n k) ℂ} {P : ∀ k, Matrix (n k) (n' k) ℂ}
    {Y : ∀ k, Matrix (n' k) (n' k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin s) ℂ}
    (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k)ᴴ * P k = 1)
    (hcard : ∀ k, Fintype.card (n' k) ≤ Fintype.card (n k))
    (hY : ∀ k, Y k = (P k)ᴴ * X k * P k)
    (hdim : Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop)
    (hratio : Tendsto (fun k ↦ (Fintype.card (n' k) : ℝ) / Fintype.card (n k)) atTop (𝓝 1)) :
    IsWeylEigenvalueDist X μ Ω f ↔ IsWeylEigenvalueDist Y μ Ω f := by
  have hY_herm : ∀ k, (Y k).IsHermitian :=
    fun k ↦ hY k ▸ IsHermitian.conjTranspose_mul_self_mul (hX k) (P k)
  have hdim' := tendsto_nat_atTop_of_ge_mul hdim (by norm_num)
    (eventually_half_le_of_tendsto_div_one hdim hratio)
  have hdefect := tendsto_defect_div_atTop_zero hcard hdim' hratio
  refine isWeylEigenvalueDist_iff_of_tendsto_sub ⟨fun _ ↦ hdim', fun _ ↦ hdim⟩
    fun {F} hFc hFs ↦ ?_
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨L, C, R₀, hL, hC, hR₀, hFlip, hFbdd, hFsupp⟩ :=
    exists_eps_lipschitz_of_hasCompactSupport hFc hFs (half_pos hη)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp
    (hdefect.const_mul (L * (2 * R₀) + 2 * C)) (η / 2) (half_pos hη)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdim'.eventually_ge_atTop 1)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hkM := hK₂ k (le_of_max_le_right hk); have hdefk := hK₁ k (le_of_max_le_left hk)
  rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hdefk
  set N := Fintype.card (n k); set M := Fintype.card (n' k)
  let α : Fin N → ℝ := fun i ↦ realClamp R₀ ((hX k).eigenvalues₀ i) + R₀
  let β : Fin M → ℝ := fun j ↦ realClamp R₀ ((hY_herm k).eigenvalues₀ j) + R₀
  let τ : ℕ → ℝ := fun j ↦ if hj : j < N then α ⟨j, hj⟩ else 0
  rw [Real.dist_eq, sub_zero, weylEigenvalueAvg_eq_sum_eigenvalues₀ (hX k) F,
    weylEigenvalueAvg_eq_sum_eigenvalues₀ (hY_herm k) F,
    Finset.sum_congr (g := fun i : Fin N ↦ F ((α i - R₀ : ℝ) : ℂ)) rfl (fun i _ ↦ by
      rw [show α i - R₀ = realClamp R₀ ((hX k).eigenvalues₀ i) by dsimp only [α]; ring,
        ← eq_realClamp_of_support hR₀ hFsupp]),
    Finset.sum_congr (g := fun j : Fin M ↦ F ((β j - R₀ : ℝ) : ℂ)) rfl (fun j _ ↦ by
      rw [show β j - R₀ = realClamp R₀ ((hY_herm k).eigenvalues₀ j) by dsimp only [β]; ring,
        ← eq_realClamp_of_support hR₀ hFsupp])]
  have hbound := abs_avg_sub_le_of_interlacing_sequences (B := 2 * R₀) (hcard k) (by omega)
    le_rfl α β τ hL hC
    (fun j ↦ by dsimp only [α, β, τ]; split_ifs with hj
                · linarith [le_realClamp R₀ ((hX k).eigenvalues₀ ⟨j, hj⟩)]
                · exact le_rfl)
    (fun j ↦ by dsimp only [α, β, τ]; split_ifs with hj
                · linarith [realClamp_le hR₀ ((hX k).eigenvalues₀ ⟨j, hj⟩)]
                · positivity)
    (fun j ↦ dite_eq_left j.isLt) (fun j hj ↦ dite_eq_right (not_lt.mpr hj))
    (fun j ↦ by dsimp only [β]; linarith [le_realClamp R₀ ((hY_herm k).eigenvalues₀ j)])
    (fun j ↦ by
      have h := IsHermitian.eigenvalues₀_compression_le (hX k) (hP k) j
      simp only [← hY k] at h; dsimp only [α, β, Fin.castLE] at h ⊢
      linarith [realClamp_mono R₀ h])
    (fun j hjr ↦ by
      have h := IsHermitian.le_eigenvalues₀_compression (hX k) (hP k) j
      have hidx : (Fin.cast (Nat.add_sub_of_le (card_le_of_conjTranspose_mul_eq_one (hP k)))
          (j.addNat (N - M))) = ⟨j.val + (N - M), hjr⟩ := by ext; simp
      rw [hidx] at h; simp only [← hY k] at h; dsimp only [α, β] at h ⊢
      linarith [realClamp_mono R₀ h])
    (fun x y ↦ by
      have h := hFlip ((x - R₀ : ℝ) : ℂ) ((y - R₀ : ℝ) : ℂ)
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show (x - R₀) - (y - R₀) = x - y by ring] at h; exact h)
    (fun x ↦ hFbdd ((x - R₀ : ℝ) : ℂ))
  linarith

/-- **Extradimensional singular-value distribution theorem**: if `Y_k = P_{1,k}ᴴ * X_k * P_{2,k}`
is a two-sided isometric compression (`P_{1,k}ᴴ * P_{1,k} = 1`, `P_{2,k}ᴴ * P_{2,k} = 1`) with
`card (n_k) ≤ card (m_k)`, `card (n'_k) ≤ card (m'_k)`, `card (n'_k) / card (n_k) → 1`, and
`(card (m_k) - card (m'_k)) / card (n_k) → 0`, then `X_k ∼_σ f` if and only if `Y_k ∼_σ f`. -/
theorem isWeylSingularValueDist_iff_compression {α : Type*} [MeasurableSpace α]
    {m n m' n' : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (m' k)] [∀ k, DecidableEq (m' k)] [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s t : ℕ} {X : ∀ k, Matrix (m k) (n k) ℂ}
    {P₁ : ∀ k, Matrix (m k) (m' k) ℂ} {P₂ : ∀ k, Matrix (n k) (n' k) ℂ}
    {Y : ∀ k, Matrix (m' k) (n' k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin t) ℂ}
    (hmn : ∀ k, Fintype.card (n k) ≤ Fintype.card (m k))
    (hP₁ : ∀ k, (P₁ k)ᴴ * P₁ k = 1) (hP₂ : ∀ k, (P₂ k)ᴴ * P₂ k = 1)
    (hm'n' : ∀ k, Fintype.card (n' k) ≤ Fintype.card (m' k))
    (hY : ∀ k, Y k = (P₁ k)ᴴ * X k * P₂ k)
    (hdim : Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop)
    (hratio_n : Tendsto (fun k ↦ (Fintype.card (n' k) : ℝ) / Fintype.card (n k)) atTop (𝓝 1))
    (hratio_m : Tendsto (fun k ↦
      ((Fintype.card (m k) - Fintype.card (m' k) : ℕ) : ℝ) / Fintype.card (n k)) atTop (𝓝 0)) :
    IsWeylSingularValueDist X μ Ω f ↔ IsWeylSingularValueDist Y μ Ω f := by
  have hcard_n : ∀ k, Fintype.card (n' k) ≤ Fintype.card (n k) := fun k ↦
    card_le_of_conjTranspose_mul_eq_one (hP₂ k)
  have hdim_n' := tendsto_nat_atTop_of_ge_mul hdim (by norm_num)
    (eventually_half_le_of_tendsto_div_one hdim hratio_n)
  have hdimX : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop :=
    hdim.congr' (Eventually.of_forall fun k ↦ (min_eq_right (hmn k)).symm)
  have hdimY : Tendsto (fun k ↦ min (Fintype.card (m' k)) (Fintype.card (n' k))) atTop atTop :=
    hdim_n'.congr' (Eventually.of_forall fun k ↦ (min_eq_right (hm'n' k)).symm)
  have hdef_n := tendsto_defect_div_atTop_zero hcard_n hdim_n' hratio_n
  have hdef_m : Tendsto (fun k ↦ ((Fintype.card (m k) - Fintype.card (m' k) : ℕ) : ℝ) /
      Fintype.card (n' k)) atTop (𝓝 0) :=
    (by simpa using hratio_m.mul (hratio_n.inv₀ one_ne_zero) : Tendsto (fun k ↦
      (((Fintype.card (m k) - Fintype.card (m' k) : ℕ) : ℝ) / Fintype.card (n k)) *
      ((Fintype.card (n' k) : ℝ) / Fintype.card (n k))⁻¹) atTop (𝓝 0)).congr'
      (by filter_upwards [hdim_n'.eventually_ge_atTop 1] with k hk
          have hMpos : (Fintype.card (n' k) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : Fintype.card (n' k) ≠ 0)
          have hNpos : (Fintype.card (n k) : ℝ) ≠ 0 := by
            have := hcard_n k; exact_mod_cast (by omega : Fintype.card (n k) ≠ 0)
          rw [inv_div]; field_simp [hMpos, hNpos])
  have hdefect : Tendsto (fun k ↦ (((Fintype.card (n k) - Fintype.card (n' k)) +
      (Fintype.card (m k) - Fintype.card (m' k)) : ℕ) : ℝ) / Fintype.card (n' k))
      atTop (𝓝 0) := by simpa only [Nat.cast_add, add_div, add_zero] using hdef_n.add hdef_m
  refine isWeylSingularValueDist_iff_of_tendsto_sub ⟨fun _ ↦ hdimY, fun _ ↦ hdimX⟩
    fun {F} hFc hFs ↦ ?_
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨L, C, R₀, hL, hC, hR₀, hFlip, hFbdd, hFsupp⟩ :=
    exists_eps_lipschitz_of_hasCompactSupport hFc hFs (half_pos hη)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp
    (hdefect.const_mul (L * R₀ + 2 * C)) (η / 2) (half_pos hη)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdim_n'.eventually_ge_atTop 1)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hkM := hK₂ k (le_of_max_le_right hk); have hdefk := hK₁ k (le_of_max_le_left hk)
  rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hdefk
  set N := Fintype.card (n k); set M := Fintype.card (n' k)
  let τ : ℕ → ℝ := fun j ↦ min ((toEuclideanLin (X k)).singularValues j) R₀
  let α : Fin N → ℝ := fun i ↦ τ i
  let β : Fin M → ℝ := fun j ↦ min ((toEuclideanLin (Y k)).singularValues j) R₀
  have hFmin : ∀ (x : ℝ), 0 ≤ x → F x = F (min x R₀) := fun x hx ↦ by
    rcases le_total x R₀ with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hFsupp _ (by rw [Real.norm_eq_abs, abs_of_nonneg hx]; exact h),
        hFsupp R₀ (by rw [Real.norm_eq_abs, abs_of_nonneg hR₀])]
  rw [Real.dist_eq, sub_zero, weylSingularValueAvg_def (A := X k),
    weylSingularValueAvg_def (A := Y k), min_eq_right (hmn k), min_eq_right (hm'n' k),
    Finset.sum_congr (g := fun i : Fin N ↦ F (α i)) rfl
      (fun (i : Fin N) _ ↦ hFmin _ ((toEuclideanLin (X k)).singularValues_nonneg i)),
    Finset.sum_congr (g := fun j : Fin M ↦ F (β j)) rfl
      (fun (j : Fin M) _ ↦ hFmin _ ((toEuclideanLin (Y k)).singularValues_nonneg j))]
  have hbound := abs_avg_sub_le_of_interlacing_sequences (B := R₀) (hcard_n k) (by omega)
    (Nat.le_add_right _ _) α β τ hL hC
    (fun j ↦ le_min ((toEuclideanLin (X k)).singularValues_nonneg j) hR₀)
    (fun _ ↦ min_le_right _ _) (fun _ ↦ rfl)
    (fun j hj ↦ by
      dsimp only [τ]
      rw [← LinearMap.singularValues_adjoint, LinearMap.singularValues_of_finrank_le_right _
        (by rw [finrank_euclideanSpace]; exact hj), min_eq_left hR₀])
    (fun j ↦ le_min ((toEuclideanLin (Y k)).singularValues_nonneg j) hR₀)
    (fun j ↦ min_le_min_right R₀
      (hY k ▸ singularValues_toEuclideanLin_compression_le (X k) (hP₁ k) (hP₂ k) j))
    (fun j _ ↦ min_le_min_right R₀ (by
      have hlo := le_singularValues_toEuclideanLin_compression (X k) (hP₁ k) (hP₂ k) j
      rw [add_assoc, ← hY k] at hlo; dsimp only [α, β, τ, Fin.val_mk] at *; exact hlo))
    (fun x y ↦ by simpa [Real.dist_eq] using hFlip x y) hFbdd
  linarith

/-- **Extradimensional singular-value distribution theorem under bounded aspect ratio**:
replaces `((card (m_k) - card (m'_k)) : ℝ) / card (n_k) → 0` with `card (m_k) ≤ C * card (n_k)`
and `card (m'_k) / card (m_k) → 1`. -/
theorem isWeylSingularValueDist_iff_compression_of_bdd_ratio {α : Type*} [MeasurableSpace α]
    {m n m' n' : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (m' k)] [∀ k, DecidableEq (m' k)] [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s t : ℕ} {X : ∀ k, Matrix (m k) (n k) ℂ}
    {P₁ : ∀ k, Matrix (m k) (m' k) ℂ} {P₂ : ∀ k, Matrix (n k) (n' k) ℂ}
    {Y : ∀ k, Matrix (m' k) (n' k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin t) ℂ}
    (hmn : ∀ k, Fintype.card (n k) ≤ Fintype.card (m k))
    (hP₁ : ∀ k, (P₁ k)ᴴ * P₁ k = 1) (hP₂ : ∀ k, (P₂ k)ᴴ * P₂ k = 1)
    (hm'n' : ∀ k, Fintype.card (n' k) ≤ Fintype.card (m' k))
    (hY : ∀ k, Y k = (P₁ k)ᴴ * X k * P₂ k)
    (hdim : Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop)
    (hC : ∃ C : ℝ, ∀ᶠ k in atTop, (Fintype.card (m k) : ℝ) ≤ C * Fintype.card (n k))
    (hratio_m : Tendsto (fun k ↦ (Fintype.card (m' k) : ℝ) / Fintype.card (m k)) atTop (𝓝 1))
    (hratio_n : Tendsto (fun k ↦ (Fintype.card (n' k) : ℝ) / Fintype.card (n k)) atTop (𝓝 1)) :
    IsWeylSingularValueDist X μ Ω f ↔ IsWeylSingularValueDist Y μ Ω f := by
  obtain ⟨C₀, hC₀⟩ := hC; set C := max C₀ 0
  have hcard_m : ∀ k, Fintype.card (m' k) ≤ Fintype.card (m k) := fun k ↦
    card_le_of_conjTranspose_mul_eq_one (hP₁ k)
  have hdiff_m : Tendsto (fun k ↦
      ((Fintype.card (m k) - Fintype.card (m' k) : ℕ) : ℝ) / Fintype.card (n k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio_m).mul_const C)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hC₀, hdim.eventually_ge_atTop 1] with k hkC hk1
    have hNpos : (0 : ℝ) < Fintype.card (n k) := by
      exact_mod_cast (by omega : 0 < Fintype.card (n k))
    have hMpos : (0 : ℝ) < Fintype.card (m k) := by
      have := hmn k; exact_mod_cast (by omega : 0 < Fintype.card (m k))
    have hnonneg : 0 ≤ 1 - (Fintype.card (m' k) : ℝ) / Fintype.card (m k) := by
      linarith [(div_le_one hMpos).mpr (by exact_mod_cast hcard_m k :
        (Fintype.card (m' k) : ℝ) ≤ Fintype.card (m k))]
    have hkC' := hkC.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hNpos.le)
    rw [Nat.cast_sub (hcard_m k), div_le_iff₀ hNpos, show (Fintype.card (m k) : ℝ) -
      Fintype.card (m' k) = (1 - (Fintype.card (m' k) : ℝ) / Fintype.card (m k)) *
      Fintype.card (m k) by field_simp [hMpos.ne']]
    nlinarith
  exact isWeylSingularValueDist_iff_compression hmn hP₁ hP₂ hm'n' hY hdim hratio_n hdiff_m

end ExtradimensionalCompression

/-! ### Section 2: Constant-Scalar Compression Theorems -/

section ConstantScalarCompression

/-- **Constant-scalar eigenvalue compression theorem**: if `X_k ∼_λ a I_s` (`a : ℝ`) with `X_k`
eventually Hermitian and `P_kᴴ * P_k = 1` satisfies `card (n'_k) ≥ c * card (n_k)` for some
`c > 0`, then `P_kᴴ * X_k * P_k ∼_λ a I_s`. -/
theorem isWeylEigenvalueDist_const_scalar_of_compression {α : Type*} [MeasurableSpace α]
    {n n' : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s : ℕ} (a : ℝ) {X : ∀ k, Matrix (n k) (n k) ℂ} {P : ∀ k, Matrix (n k) (n' k) ℂ}
    {μ : Measure α} {Ω : Set α}
    (hXdist : IsWeylEigenvalueDist X μ Ω (fun _ ↦ (a : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)))
    (hXherm : ∀ᶠ k in atTop, (X k).IsHermitian) (hP : ∀ k, (P k)ᴴ * P k = 1)
    (hcard : ∀ k, Fintype.card (n' k) ≤ Fintype.card (n k))
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c * Fintype.card (n k) ≤ Fintype.card (n' k)) :
    IsWeylEigenvalueDist (fun k ↦ (P k)ᴴ * X k * P k) μ Ω
      (fun _ ↦ (a : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)) := by
  obtain ⟨c, hc0, hck⟩ := hc
  obtain ⟨hμ0, hμtop, hs, hdimX, hf, hlimX⟩ := hXdist
  have hsym := weylEigenvalueSymbolAvg_const_scalar hμ0 hμtop hs a
  have hdim' := tendsto_nat_atTop_of_ge_mul hdimX hc0 hck
  let wX : ∀ k, Fin (Fintype.card (n k)) → ℝ := fun k i ↦
    if hXk : (X k).IsHermitian then hXk.eigenvalues₀ i else a
  let wY : ∀ k, Fin (Fintype.card (n' k)) → ℝ := fun k j ↦
    if hYk : ((P k)ᴴ * X k * P k).IsHermitian then hYk.eigenvalues₀ j else a
  have hdist_eq : ∀ u v : ℝ, dist (u : ℂ) (v : ℂ) = dist u v := fun u v ↦ by
    simp only [Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have htail_X : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ ((Fintype.card (n k) : ℕ) : ℝ)⁻¹ *
      ((Finset.univ.filter fun i : Fin (Fintype.card (n k)) ↦ ε ≤ dist (wX k i) a).card : ℝ))
      atTop (𝓝 0) := fun ε hε ↦
    (tendsto_tail_card_of_const_avg (v := fun k i ↦ (wX k i : ℂ)) (a := (a : ℂ))
      hdimX (fun F hFc hFs ↦ (hsym F ▸ hlimX F hFc hFs).congr'
        (hXherm.mono fun k hXk ↦ by simp [weylEigenvalueAvg_eq_sum_eigenvalues₀ hXk, wX, hXk]))
      hε).congr' (Eventually.of_forall fun _ ↦ by simp_rw [hdist_eq])
  have htail_Y : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ ((Fintype.card (n' k) : ℕ) : ℝ)⁻¹ *
      ((Finset.univ.filter fun j : Fin (Fintype.card (n' k)) ↦ ε ≤ dist (wY k j) a).card : ℝ))
      atTop (𝓝 0) := fun ε hε ↦
    tendsto_interlaced_tail_of_ge_mul (dm := fun _ ↦ 0) wX wY hcard hdim' hc0 hε hck
      (by simp : Tendsto (fun k ↦ ((0 : ℕ) : ℝ) / Fintype.card (n k)) atTop (𝓝 0)) (htail_X ε hε)
      (hXherm.mono fun k hXk j ↦ by
        have hYk := IsHermitian.conjTranspose_mul_self_mul hXk (P k)
        simp only [wX, wY, hXk, hYk, ↓reduceDIte]
        exact IsHermitian.eigenvalues₀_compression_le hXk (hP k) j)
      (hXherm.mono fun k hXk j hjr ↦ by
        have hYk := IsHermitian.conjTranspose_mul_self_mul hXk (P k)
        simp only [wX, wY, hXk, hYk, ↓reduceDIte]
        have hlo := IsHermitian.le_eigenvalues₀_compression hXk (hP k) j
        have hidx : (Fin.cast (Nat.add_sub_of_le (card_le_of_conjTranspose_mul_eq_one (hP k)))
            (j.addNat (Fintype.card (n k) - Fintype.card (n' k)))) =
            ⟨j.val + ((Fintype.card (n k) - Fintype.card (n' k)) + 0), hjr⟩ := Fin.ext (by simp)
        rwa [hidx] at hlo)
  refine ⟨hμ0, hμtop, hs, hdim', hf, fun F hFc hFs ↦ ?_⟩
  rw [hsym F]
  exact (tendsto_abs_avg_sub_const_of_tail_card (N := fun k ↦ Fintype.card (n' k))
    (v := fun k j ↦ (wY k j : ℂ)) (a := (a : ℂ)) hdim' (fun ε hε ↦ (htail_Y ε hε).congr'
      (Eventually.of_forall fun _ ↦ by simp_rw [hdist_eq])) hFc hFs).congr'
    (hXherm.mono fun k hXk ↦ by
      have hYk := IsHermitian.conjTranspose_mul_self_mul hXk (P k)
      simp only [weylEigenvalueAvg_eq_sum_eigenvalues₀ hYk, wY, hYk, ↓reduceDIte])

/-- **Zero-distributed compression theorem (`α = 0` case)**: if `X_k ∼_σ 0` and
`P_{1,k}ᴴ * P_{1,k} = 1`, `P_{2,k}ᴴ * P_{2,k} = 1` satisfy `card (n'_k) ≥ c₁ * card (n_k)` and
`card (m'_k) ≥ c₂ * card (m_k)` for constants `c₁, c₂ > 0`, then
`P_{1,k}ᴴ * X_k * P_{2,k} ∼_σ 0`. -/
theorem isWeylZeroDistributed_compression {m n m' n' : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (m' k)] [∀ k, DecidableEq (m' k)] [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {X : ∀ k, Matrix (m k) (n k) ℂ}
    {P₁ : ∀ k, Matrix (m k) (m' k) ℂ} {P₂ : ∀ k, Matrix (n k) (n' k) ℂ}
    (hX : IsWeylZeroDistributed X)
    (hP₁ : ∀ k, (P₁ k)ᴴ * P₁ k = 1) (hP₂ : ∀ k, (P₂ k)ᴴ * P₂ k = 1)
    (hc₁ : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ k in atTop, c₁ * Fintype.card (n k) ≤ Fintype.card (n' k))
    (hc₂ : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ k in atTop, c₂ * Fintype.card (m k) ≤ Fintype.card (m' k)) :
    IsWeylZeroDistributed (fun k ↦ (P₁ k)ᴴ * X k * P₂ k) := by
  obtain ⟨c₁, hc₁_pos, hck₁⟩ := hc₁; obtain ⟨c₂, hc₂_pos, hck₂⟩ := hc₂
  set c := min c₁ c₂; have hc0 : 0 < c := lt_min hc₁_pos hc₂_pos
  have hcd : ∀ᶠ k in atTop, c * (min (Fintype.card (m k)) (Fintype.card (n k)) : ℕ) ≤
      (min (Fintype.card (m' k)) (Fintype.card (n' k)) : ℕ) := by
    filter_upwards [hck₁, hck₂] with k hk₁ hk₂; rw [Nat.cast_min, Nat.cast_min]
    exact le_min
      ((mul_le_mul (min_le_right _ _) (min_le_left _ _) (by positivity) hc₂_pos.le).trans hk₂)
      ((mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) hc₁_pos.le).trans hk₁)
  have hdim' := tendsto_nat_atTop_of_ge_mul hX.1 hc0 hcd
  refine ⟨hdim', fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (hX.2 ε hε).const_mul c⁻¹)
    (Eventually.of_forall fun _ ↦ by positivity) ?_⟩
  filter_upwards [hcd, hdim'.eventually_ge_atTop 1, hX.1.eventually_ge_atTop 1] with k hkcd hd' hd
  set d := min (Fintype.card (m k)) (Fintype.card (n k))
  set d' := min (Fintype.card (m' k)) (Fintype.card (n' k))
  have hd'_le : d' ≤ d := min_le_min (card_le_of_conjTranspose_mul_eq_one (hP₁ k))
    (card_le_of_conjTranspose_mul_eq_one (hP₂ k))
  let SY := Finset.univ.filter fun j : Fin d' ↦
    ε ≤ (toEuclideanLin ((P₁ k)ᴴ * X k * P₂ k)).singularValues j
  let SX := Finset.univ.filter fun j : Fin d ↦ ε ≤ (toEuclideanLin (X k)).singularValues j
  have hcard_le : SY.card ≤ SX.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective
      (fun j : SY ↦ (⟨Fin.castLE hd'_le j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp j.2).2.trans
          (singularValues_toEuclideanLin_compression_le (X k) (hP₁ k) (hP₂ k) j.1)⟩⟩ : SX))
      fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (fun x : SX ↦ x.1.val) h))
  have hres := inv_mul_le_inv_mul_add hc0 (by exact_mod_cast (by omega : 0 < d'))
    (by exact_mod_cast (by omega : 0 < d)) hkcd (by positivity)
    (by rw [add_zero]; exact_mod_cast hcard_le : (SY.card : ℝ) ≤ SX.card + 0)
  rwa [zero_div, add_zero] at hres

/-- **Constant-scalar singular-value compression theorem (`0 < a` case)**: if `X_k ∼_σ a I_s`
(`0 < a`), `card (n_k) ≤ card (m_k)`, `card (n'_k) ≤ card (m'_k)`, `P_{1,k}ᴴ * P_{1,k} = 1`,
`P_{2,k}ᴴ * P_{2,k} = 1`, `card (n'_k) ≥ c * card (n_k)` (`c > 0`), and
`(card (m_k) - card (m'_k)) / card (n_k) → 0`, then `P_{1,k}ᴴ * X_k * P_{2,k} ∼_σ a I_s`. -/
theorem isWeylSingularValueDist_const_scalar_of_compression {α : Type*} [MeasurableSpace α]
    {m n m' n' : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (m' k)] [∀ k, DecidableEq (m' k)] [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s : ℕ} {a : ℝ} (ha : 0 < a)
    {X : ∀ k, Matrix (m k) (n k) ℂ}
    {P₁ : ∀ k, Matrix (m k) (m' k) ℂ} {P₂ : ∀ k, Matrix (n k) (n' k) ℂ}
    {μ : Measure α} {Ω : Set α}
    (hXdist : IsWeylSingularValueDist X μ Ω (fun _ ↦ (a : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)))
    (hmn : ∀ k, Fintype.card (n k) ≤ Fintype.card (m k))
    (hm'n' : ∀ k, Fintype.card (n' k) ≤ Fintype.card (m' k))
    (hP₁ : ∀ k, (P₁ k)ᴴ * P₁ k = 1) (hP₂ : ∀ k, (P₂ k)ᴴ * P₂ k = 1)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c * Fintype.card (n k) ≤ Fintype.card (n' k))
    (hratio_m : Tendsto (fun k ↦
      ((Fintype.card (m k) - Fintype.card (m' k) : ℕ) : ℝ) / Fintype.card (n k)) atTop (𝓝 0)) :
    IsWeylSingularValueDist (fun k ↦ (P₁ k)ᴴ * X k * P₂ k) μ Ω
      (fun _ ↦ (a : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)) := by
  obtain ⟨c, hc0, hck⟩ := hc
  obtain ⟨hμ0, hμtop, hs, ht, hdimX, hf, hlimX⟩ := hXdist
  have hsym := weylSingularValueSymbolAvg_const_scalar hμ0 hμtop hs ha.le
  have hdim_n : Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop :=
    hdimX.congr' (Eventually.of_forall fun k ↦ min_eq_right (hmn k))
  have hdim_n' := tendsto_nat_atTop_of_ge_mul hdim_n hc0 hck
  have hdimY : Tendsto (fun k ↦ min (Fintype.card (m' k)) (Fintype.card (n' k))) atTop atTop :=
    hdim_n'.congr' (Eventually.of_forall fun k ↦ (min_eq_right (hm'n' k)).symm)
  refine ⟨hμ0, hμtop, hs, ht, hdimY, hf, fun F hFc hFs ↦ ?_⟩
  rw [hsym F]
  refine (tendsto_abs_avg_sub_const_of_tail_card (N := fun k ↦ Fintype.card (n' k))
    (v := fun k (j : Fin (Fintype.card (n' k))) ↦
      (toEuclideanLin ((P₁ k)ᴴ * X k * P₂ k)).singularValues j)
    (a := a) hdim_n' (fun ε hε ↦ ?_) hFc hFs).congr'
    (Eventually.of_forall fun k ↦ by
      dsimp only; rw [weylSingularValueAvg_def, min_eq_right (hm'n' k)])
  have htail_X := tendsto_tail_card_of_const_avg hdim_n (fun G hGc hGs ↦
    (hsym G ▸ hlimX G hGc hGs).congr' (Eventually.of_forall fun k ↦ by
      rw [weylSingularValueAvg_def, min_eq_right (hmn k)])) hε
  exact tendsto_interlaced_tail_of_ge_mul
    (fun k (i : Fin (Fintype.card (n k))) ↦ (toEuclideanLin (X k)).singularValues i)
    (fun k (j : Fin (Fintype.card (n' k))) ↦
      (toEuclideanLin ((P₁ k)ᴴ * X k * P₂ k)).singularValues j)
    (fun k ↦ card_le_of_conjTranspose_mul_eq_one (hP₂ k)) hdim_n' hc0 hε hck hratio_m htail_X
    (Eventually.of_forall fun k j ↦
      singularValues_toEuclideanLin_compression_le (X k) (hP₁ k) (hP₂ k) j)
    (Eventually.of_forall fun k j _ ↦ by
      have h := le_singularValues_toEuclideanLin_compression (X k) (hP₁ k) (hP₂ k) j
      rwa [add_assoc] at h)

end ConstantScalarCompression

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- `2 × 2` diagonal Hermitian matrix `diag(2, 0)` used for strict Cauchy interlacing. -/
@[expose] def interlacingWitnessMatrix : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 0]

/-- `2 × 1` isometric column vector `(1/√2, 1/√2)ᵀ` satisfying `Pᴴ * P = 1`. -/
@[expose] def interlacingWitnessIsometry : Matrix (Fin 2) (Fin 1) ℂ :=
  _root_.Matrix.of fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

@[simp]
theorem interlacingWitnessIsometry_apply (i : Fin 2) (j : Fin 1) :
    interlacingWitnessIsometry i j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := rfl

theorem isHermitian_interlacingWitnessMatrix : interlacingWitnessMatrix.IsHermitian := by
  rw [interlacingWitnessMatrix, isHermitian_diagonal_iff]; intro i; fin_cases i <;> simp

theorem conjTranspose_mul_interlacingWitnessIsometry :
    interlacingWitnessIsometryᴴ * interlacingWitnessIsometry = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [interlacingWitnessIsometry, _root_.Matrix.mul_apply, conjTranspose_apply, of_apply,
    Fin.sum_univ_two, _root_.Matrix.one_apply_eq, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one]
  congr 1; field_simp; norm_num

/-- **Strict Cauchy interlacing witness**: for `X = diag(2, 0)` and `P = (1/√2, 1/√2)ᵀ`,
`λ₁(X) = 0 < 1 = λ₀(Pᴴ * X * P) < 2 = λ₀(X)`. -/
theorem eigenvalues₀_interlacingWitness_strict :
    isHermitian_interlacingWitnessMatrix.eigenvalues₀ 1 <
      (IsHermitian.conjTranspose_mul_self_mul isHermitian_interlacingWitnessMatrix
        interlacingWitnessIsometry).eigenvalues₀ 0 ∧
    (IsHermitian.conjTranspose_mul_self_mul isHermitian_interlacingWitnessMatrix
        interlacingWitnessIsometry).eigenvalues₀ 0 <
      isHermitian_interlacingWitnessMatrix.eigenvalues₀ 0 := by
  classical
  have hcomp : interlacingWitnessIsometryᴴ * interlacingWitnessMatrix *
      interlacingWitnessIsometry = diagonal ![1] := by
    ext i j; fin_cases i; fin_cases j
    simp only [interlacingWitnessIsometry, interlacingWitnessMatrix, _root_.Matrix.mul_apply,
      conjTranspose_apply, of_apply, diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      mul_zero, zero_mul, add_zero, Complex.star_def, Complex.conj_ofReal]
    rw [show (2 : ℂ) = Complex.ofReal 2 by norm_num, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1; field_simp; norm_num
  let μ : Fin 2 → ℝ := ![2, 0]
  have hX_eig : isHermitian_interlacingWitnessMatrix.eigenvalues₀ = μ := by
    refine (isSymmetric_toEuclideanLin_iff.mpr
      isHermitian_interlacingWitnessMatrix).eigenvalues_eq_of_eigenbasis
      (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2)
      (EuclideanSpace.basisFun (Fin 2) ℂ) (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> simp_all [μ]
    · ext j; fin_cases i <;> fin_cases j <;>
        simp [interlacingWitnessMatrix, μ, EuclideanSpace.basisFun_apply, toLpLin_apply]
  set hPXP := IsHermitian.conjTranspose_mul_self_mul isHermitian_interlacingWitnessMatrix
    interlacingWitnessIsometry
  have hPXP_eig : hPXP.eigenvalues₀ = fun _ : Fin 1 ↦ 1 := by
    refine (isSymmetric_toEuclideanLin_iff.mpr hPXP).eigenvalues_eq_of_eigenbasis
      (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1)
      (EuclideanSpace.basisFun (Fin 1) ℂ)
      (fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl) (fun i ↦ ?_)
    ext j; fin_cases i; fin_cases j
    simp [hcomp, EuclideanSpace.basisFun_apply, toLpLin_apply]
  have h0 := congrFun hX_eig 0; have h1 := congrFun hX_eig 1; have hp0 := congrFun hPXP_eig 0
  simp [μ] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- Standard coordinate embedding `Fin (k + 1) → Fin (2 * (k + 1))` as an isometric matrix. -/
@[expose] def halfProjectionMatrix (k : ℕ) : Matrix (Fin (2 * (k + 1))) (Fin (k + 1)) ℂ :=
  _root_.Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Diagonal `2(k + 1) × 2(k + 1)` Hermitian matrix with `k + 1` ones followed by `k + 1` zeros. -/
@[expose] def halfCompressionMatrix (k : ℕ) :
    Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ :=
  diagonal fun i ↦ if i.val < k + 1 then (1 : ℂ) else 0

@[simp]
theorem halfProjectionMatrix_apply (k : ℕ) (i : Fin (2 * (k + 1))) (j : Fin (k + 1)) :
    halfProjectionMatrix k i j = if i.val = j.val then 1 else 0 := rfl

@[simp]
theorem halfCompressionMatrix_apply (k : ℕ) (i j : Fin (2 * (k + 1))) :
    halfCompressionMatrix k i j = if i = j then (if i.val < k + 1 then 1 else 0) else 0 := by
  simp [halfCompressionMatrix, diagonal_apply]

theorem conjTranspose_mul_halfProjectionMatrix (k : ℕ) :
    (halfProjectionMatrix k)ᴴ * halfProjectionMatrix k = 1 := by
  classical
  ext i j; simp only [halfProjectionMatrix, _root_.Matrix.mul_apply, conjTranspose_apply, of_apply]
  have hterm : ∀ r : Fin (2 * (k + 1)),
      star (if (r : ℕ) = (i : ℕ) then (1 : ℂ) else 0) *
        (if (r : ℕ) = (j : ℕ) then (1 : ℂ) else 0) =
      if r = ⟨i.val, by omega⟩ ∧ i = j then 1 else 0 := fun r ↦ by
    split_ifs <;> simp_all [Fin.ext_iff]
  simp_rw [hterm]; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem halfProjection_mul_halfCompression (k : ℕ) :
    (halfProjectionMatrix k)ᴴ * halfCompressionMatrix k * halfProjectionMatrix k = 1 := by
  have hmul : halfCompressionMatrix k * halfProjectionMatrix k = halfProjectionMatrix k := by
    ext i j
    simp only [halfCompressionMatrix, halfProjectionMatrix, _root_.Matrix.mul_apply, diagonal_apply,
      of_apply]
    rw [Finset.sum_eq_single i]
    · by_cases h1 : (i : ℕ) < k + 1 <;> by_cases h2 : (i : ℕ) = (j : ℕ) <;>
        simp [h1, h2] <;> omega
    · exact fun x _ hxi ↦ by simp [Ne.symm hxi]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [_root_.Matrix.mul_assoc, hmul, conjTranspose_mul_halfProjectionMatrix]

/-- The half-compressed sequence `(halfProjectionMatrix k)ᴴ * halfCompressionMatrix k * ...` is
the identity matrix `I_{k+1}`, so it has Weyl eigenvalue distribution equal to the scalar
symbol `1` on `([0, 1], volume)`. -/
theorem isWeylEigenvalueDist_halfCompression_projected :
    IsWeylEigenvalueDist
      (fun k ↦ (halfProjectionMatrix k)ᴴ * halfCompressionMatrix k * halfProjectionMatrix k)
      volume (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hμ0 : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1) := by simp
  have hμtop : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  have hsym := weylEigenvalueSymbolAvg_const_scalar hμ0 hμtop zero_lt_one 1
  refine ⟨hμ0, hμtop, zero_lt_one, ?_, aestronglyMeasurable_const, fun F _ _ ↦ ?_⟩
  · simp only [Fintype.card_fin]; exact tendsto_add_atTop_nat 1
  · simp_rw [halfProjection_mul_halfCompression]
    rw [show weylEigenvalueSymbolAvg volume (Set.Icc (0 : ℝ) 1)
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) F = F 1 by simpa using hsym F]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_); dsimp only
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [← one_smul ℂ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ), smul_one_eq_diagonal,
      weylEigenvalueAvg_diagonal]
    simp [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos]

/-- **Sharpness witness for extradimensional compression**: although `halfCompressionMatrix k`
compresses to `I_{k+1} ∼_λ 1` under isometric projections of asymptotic ratio `1/2`, the ambient
sequence `halfCompressionMatrix k` does NOT have Weyl eigenvalue distribution `1`. -/
theorem not_isWeylEigenvalueDist_halfCompression :
    ¬ IsWeylEigenvalueDist halfCompressionMatrix
        volume (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  intro hdist
  let F : ℂ → ℝ := fun z ↦ max 0 (1 - ‖z - 1‖)
  have hFs : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (1 : ℂ) 1) fun z hz ↦ by
      simp only [Function.mem_support, ne_eq, max_eq_left_iff, sub_nonpos, not_le, F] at hz
      exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
  have hlim := hdist.2.2.2.2.2 F (by fun_prop) hFs
  rw [show weylEigenvalueSymbolAvg volume (Set.Icc (0 : ℝ) 1)
    (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) F = 1 by
      simpa [F] using weylEigenvalueSymbolAvg_const_scalar (by simp) (by simp) zero_lt_one 1 F]
    at hlim
  have havg : ∀ k : ℕ, weylEigenvalueAvg (halfCompressionMatrix k) F = 1 / 2 := fun k ↦ by
    rw [halfCompressionMatrix, weylEigenvalueAvg_diagonal, Fintype.card_fin]
    simp_rw [show ∀ i : Fin (2 * (k + 1)),
      F (if (i : ℕ) < k + 1 then (1 : ℂ) else 0) = if (i : ℕ) < k + 1 then 1 else 0 from
      fun i ↦ by split_ifs with hi <;> simp [F], Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin (2 * (k + 1)) ↦ (i : ℕ) < k + 1).card = k + 1 :=
      (Finset.card_bij (fun (i : Fin (2 * (k + 1))) (hi : i ∈ Finset.univ.filter _) ↦
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (k + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)).trans (Fintype.card_fin _)
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hcard, Nat.cast_add, Nat.cast_one]; push_cast; field_simp [hpos]
  have heq1 : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    (hlim.congr' (Eventually.of_forall havg))
  norm_num at heq1

end NonVacuityAndSharpness

end PaperLib.Matrix
