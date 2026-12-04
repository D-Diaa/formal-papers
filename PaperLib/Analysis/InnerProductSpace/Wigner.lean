module

public import PaperLib.Analysis.InnerProductSpace.QuantumAngle

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# Wigner's Projective Symmetry Theorem without Completeness

Following Bargmann's elementary phase-alignment method via three-state invariants, this module
proves Wigner's projective symmetry theorem for arbitrary normed complex inner product spaces `H`
and `K` without assuming metric completeness or finite-dimensionality:

1. **Bargmann three-state invariants**: `InnerProductSpace.bargmannTriple` and its gauge-invariant
   projective descent `Projectivization.bargmannInvariant`, together with modulus, conjugate-swap,
   cyclic, linear-isometry, and conjugate-linear-isometry transformation identities.
2. **Orthogonal phase alignment and conjugate dichotomy**: unique decomposition along orthogonal
   complements of one-dimensional unit spans and the Bargmann additivity / `ℂ`-linear vs.
   conjugate-linear dichotomy on `e₀ᗮ` without completeness.
3. **Wigner's theorem (`TFAE` and general self-map characterization)**: equivalence between
   quantum-angle-preserving bijections, overlap-preserving surjections, and maps induced by
   `H ≃ₗᵢ[ℂ] K` or `H ≃ₗᵢ⋆[ℂ] K` (plus the dimension-free self-map equivalence for `K = H`).
4. **Mutual exclusivity, projective phase uniqueness, and `EuclideanSpace ℂ (Fin 2)` witnesses**:
   non-overlap of the linear and conjugate-linear branches when `2 ≤ Module.rank ℂ H`, uniqueness
   of the unit-modulus scalar phase `ζ` up to `‖ζ‖ = 1` when `[Nontrivial H]`, and explicit
   conjugate-linear, coordinate-swap, and constant-map witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `InnerProductSpace.bargmannTriple`, `InnerProductSpace.bargmannTriple_def`,
  `InnerProductSpace.bargmannTriple_apply`.
- `Projectivization.bargmannInvariant`, `Projectivization.bargmannInvariant_def`,
  `Projectivization.bargmannInvariant_mk_of_norm_eq_one`,
  `Projectivization.norm_bargmannInvariant`, `Projectivization.bargmannInvariant_swap_left`,
  `Projectivization.bargmannInvariant_cycle`,
  `Projectivization.bargmannInvariant_map_linearIsometry`,
  `Projectivization.bargmannInvariant_map_starLinearIsometry`.
- `InnerProductSpace.existsUnique_orthogonal_decomp_of_inner_eq`,
  `InnerProductSpace.re_inner_and_add_realSmul_of_norm_one_add_inner_eq`,
  `InnerProductSpace.exists_linearIsometry_or_starLinearIsometry_of_norm_one_add_inner_eq`.
- `Projectivization.isWignerSymmetry_tfae`,
  `Projectivization.isWignerSymmetry_iff_bijective_quantumAngle`,
  `Projectivization.not_exists_linear_and_starLinear_map_eq`,
  `Projectivization.existsUnique_unitScalar_smul_of_map_eq`,
  `Projectivization.existsUnique_unitScalar_smul_of_starMap_eq`.
- `Projectivization.exists_starLinear_not_linear_euclidean_two`,
  `Projectivization.exists_linear_swap_not_starLinear_euclidean_two`,
  `Projectivization.exists_const_not_preserves_quantumAngle_euclidean_two`.
-/

public section

open scoped LinearAlgebra.Projectivization InnerProductSpace

/-! ### Bargmann three-vector products and phase alignment -/

namespace InnerProductSpace

section BargmannTriple

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Bargmann three-vector product `Δ₃(u, v, w) = ⟪u, v⟫_ℂ * ⟪v, w⟫_ℂ * ⟪w, u⟫_ℂ`. -/
def bargmannTriple (u v w : H) : ℂ :=
  ⟪u, v⟫_ℂ * ⟪v, w⟫_ℂ * ⟪w, u⟫_ℂ

/-- Unfolding equation for `InnerProductSpace.bargmannTriple`. -/
theorem bargmannTriple_def (u v w : H) :
    bargmannTriple u v w = ⟪u, v⟫_ℂ * ⟪v, w⟫_ℂ * ⟪w, u⟫_ℂ := by rfl

/-- Evaluation formula for `InnerProductSpace.bargmannTriple`. -/
@[simp, grind =] theorem bargmannTriple_apply (u v w : H) :
    bargmannTriple u v w = ⟪u, v⟫_ℂ * ⟪v, w⟫_ℂ * ⟪w, u⟫_ℂ := by rfl

/-- Gauge invariance of `bargmannTriple` under independent unit-modulus scalar phases. -/
theorem bargmannTriple_smul_of_norm_eq_one {ζ₁ ζ₂ ζ₃ : ℂ}
    (hζ₁ : ‖ζ₁‖ = 1) (hζ₂ : ‖ζ₂‖ = 1) (hζ₃ : ‖ζ₃‖ = 1) (u v w : H) :
    bargmannTriple (ζ₁ • u) (ζ₂ • v) (ζ₃ • w) = bargmannTriple u v w := by
  have hunit : ∀ ζ : ℂ, ‖ζ‖ = 1 → starRingEnd ℂ ζ * ζ = 1 := fun ζ hζ ↦ by
    simp [RCLike.conj_mul, hζ]
  rw [bargmannTriple_def, bargmannTriple_def, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  calc (starRingEnd ℂ ζ₁ * (ζ₂ * ⟪u, v⟫_ℂ)) * (starRingEnd ℂ ζ₂ * (ζ₃ * ⟪v, w⟫_ℂ)) *
        (starRingEnd ℂ ζ₃ * (ζ₁ * ⟪w, u⟫_ℂ))
      = (starRingEnd ℂ ζ₁ * ζ₁) * (starRingEnd ℂ ζ₂ * ζ₂) * (starRingEnd ℂ ζ₃ * ζ₃) *
          (⟪u, v⟫_ℂ * ⟪v, w⟫_ℂ * ⟪w, u⟫_ℂ) := by ring
    _ = ⟪u, v⟫_ℂ * ⟪v, w⟫_ℂ * ⟪w, u⟫_ℂ := by
        rw [hunit ζ₁ hζ₁, hunit ζ₂ hζ₂, hunit ζ₃ hζ₃, one_mul, one_mul, one_mul]

private lemma norm_sq_add_orthogonal {e : H} (he : ‖e‖ = 1) (w : (ℂ ∙ e)ᗮ) :
    ‖e + (w : H)‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
  have hew : ⟪e, (w : H)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  rw [norm_add_sq (𝕜 := ℂ), he, one_pow, hew, map_zero, mul_zero, add_zero, Submodule.norm_coe]

private lemma one_le_norm_add_orthogonal {e : H} (he : ‖e‖ = 1) (w : (ℂ ∙ e)ᗮ) :
    1 ≤ ‖e + (w : H)‖ := by
  have hsq : 1 ≤ ‖e + (w : H)‖ ^ 2 := by
    rw [norm_sq_add_orthogonal he w]; linarith [sq_nonneg ‖w‖]
  nlinarith [norm_nonneg (e + (w : H))]

/-- Unique orthogonal phase alignment along a unit vector `f₀` of a unit vector `z'` with fixed
real positive overlap `⟪f₀, z'⟫_ℂ = ‖e₀ + w‖⁻¹`. -/
theorem existsUnique_orthogonal_decomp_of_inner_eq {e₀ : H} {f₀ : K}
    (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1) (w : (ℂ ∙ e₀)ᗮ) {z' : K} (hz' : ‖z'‖ = 1)
    (hfz' : ⟪f₀, z'⟫_ℂ = ((‖e₀ + (w : H)‖ : ℝ) : ℂ)⁻¹) :
    ∃! w' : (ℂ ∙ f₀)ᗮ,
      ‖w'‖ = ‖w‖ ∧ z' = ((‖e₀ + (w : H)‖ : ℝ) : ℂ)⁻¹ • (f₀ + (w' : K)) := by
  have hnorm_pos : 0 < ‖e₀ + (w : H)‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_norm_add_orthogonal he₀ w)
  have hnorm_ne : ((‖e₀ + (w : H)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  let r : ℂ := ((‖e₀ + (w : H)‖ : ℝ) : ℂ)
  have hw'_mem : r • z' - f₀ ∈ (ℂ ∙ f₀)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      hfz', inner_self_eq_norm_sq_to_K, hf₀]
    simp [r, hnorm_ne]
  refine ⟨⟨r • z' - f₀, hw'_mem⟩, ⟨?_, ?_⟩, ?_⟩
  · have hsq : 1 + ‖(⟨r • z' - f₀, hw'_mem⟩ : (ℂ ∙ f₀)ᗮ)‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
      calc 1 + ‖(⟨r • z' - f₀, hw'_mem⟩ : (ℂ ∙ f₀)ᗮ)‖ ^ 2
          = ‖f₀ + (r • z' - f₀)‖ ^ 2 := (norm_sq_add_orthogonal hf₀ ⟨r • z' - f₀, hw'_mem⟩).symm
        _ = ‖r • z'‖ ^ 2 := by rw [add_sub_cancel]
        _ = ‖r‖ ^ 2 * ‖z'‖ ^ 2 := by rw [norm_smul, mul_pow]
        _ = ‖e₀ + (w : H)‖ ^ 2 := by
            rw [hz', one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos]
        _ = 1 + ‖w‖ ^ 2 := norm_sq_add_orthogonal he₀ w
    have hnorm_sq : ‖(⟨r • z' - f₀, hw'_mem⟩ : (ℂ ∙ f₀)ᗮ)‖ ^ 2 = ‖w‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (⟨r • z' - f₀, hw'_mem⟩ : (ℂ ∙ f₀)ᗮ), norm_nonneg w]
  · change z' = r⁻¹ • (f₀ + (r • z' - f₀))
    rw [add_sub_cancel, smul_smul, inv_mul_cancel₀ hnorm_ne, one_smul]
  · rintro w'' ⟨-, hw''⟩
    ext
    have hmul := congrArg (r • ·) hw''
    rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul] at hmul
    exact eq_sub_of_add_eq' hmul.symm

end BargmannTriple

section ConjugateDichotomy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma re_im_of_norm_one_add_eq {z w : ℂ}
    (h1 : ‖1 + z‖ = ‖1 + w‖) (h2 : ‖z‖ = ‖w‖) :
    z.re = w.re ∧ (z.im = w.im ∨ z.im = -w.im) := by
  have h1sq : Complex.normSq (1 + z) = Complex.normSq (1 + w) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1]
  have h2sq : Complex.normSq z = Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h2]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im] at h1sq h2sq
  have hre : z.re = w.re := by linarith
  have him_sq : z.im ^ 2 = w.im ^ 2 := by rw [hre] at h2sq; linarith
  exact ⟨hre, sq_eq_sq_iff_eq_or_eq_neg.mp him_sq⟩

/-- Real-part preservation, imaginary-part sign dichotomy, additivity, and `ℝ`-homogeneity for
maps satisfying the Bargmann phase-alignment identities. -/
theorem re_inner_and_add_realSmul_of_norm_one_add_inner_eq (g : E → F)
    (hnorm : ∀ w : E, ‖g w‖ = ‖w‖)
    (hone : ∀ w₁ w₂ : E, ‖1 + ⟪g w₁, g w₂⟫_ℂ‖ = ‖1 + ⟪w₁, w₂⟫_ℂ‖)
    (habs : ∀ w₁ w₂ : E, ‖⟪g w₁, g w₂⟫_ℂ‖ = ‖⟪w₁, w₂⟫_ℂ‖) :
    (∀ w₁ w₂ : E, (⟪g w₁, g w₂⟫_ℂ).re = (⟪w₁, w₂⟫_ℂ).re ∧
        ((⟪g w₁, g w₂⟫_ℂ).im = (⟪w₁, w₂⟫_ℂ).im ∨ (⟪g w₁, g w₂⟫_ℂ).im = -(⟪w₁, w₂⟫_ℂ).im)) ∧
      (∀ w₁ w₂ : E, g (w₁ + w₂) = g w₁ + g w₂) ∧
      (∀ (r : ℝ) (w : E), g ((r : ℂ) • w) = (r : ℂ) • g w) := by
  have hre_im : ∀ w₁ w₂ : E, (⟪g w₁, g w₂⟫_ℂ).re = (⟪w₁, w₂⟫_ℂ).re ∧
      ((⟪g w₁, g w₂⟫_ℂ).im = (⟪w₁, w₂⟫_ℂ).im ∨ (⟪g w₁, g w₂⟫_ℂ).im = -(⟪w₁, w₂⟫_ℂ).im) :=
    fun w₁ w₂ ↦ re_im_of_norm_one_add_eq (hone w₁ w₂) (habs w₁ w₂)
  have hre : ∀ w₁ w₂ : E, (⟪g w₁, g w₂⟫_ℂ).re = (⟪w₁, w₂⟫_ℂ).re :=
    fun w₁ w₂ ↦ (hre_im w₁ w₂).1
  refine ⟨hre_im, fun w₁ w₂ ↦ ?_, fun r w ↦ ?_⟩
  · rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hnorm (w₁ + w₂), hnorm w₁, hnorm w₂,
      inner_add_right, RCLike.re_to_complex, RCLike.re_to_complex, Complex.add_re, hre, hre, hre]
    have hLHS : ‖w₁ + w₂‖ ^ 2 = ‖w₁‖ ^ 2 + 2 * (⟪w₁, w₂⟫_ℂ).re + ‖w₂‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ)]; rfl
    have hinner : (⟪w₁ + w₂, w₁⟫_ℂ).re + (⟪w₁ + w₂, w₂⟫_ℂ).re =
        ‖w₁‖ ^ 2 + 2 * (⟪w₁, w₂⟫_ℂ).re + ‖w₂‖ ^ 2 := by
      rw [inner_add_left, inner_add_left, Complex.add_re, Complex.add_re,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← inner_conj_symm w₁ w₂,
        Complex.conj_re]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      ring
    rw [hLHS, hinner]; ring
  · rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    rw [norm_sub_sq (𝕜 := ℂ), hnorm ((r : ℂ) • w), norm_smul, norm_smul, hnorm w,
      inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, hre,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
      Complex.norm_real, Real.norm_eq_abs]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith [sq_abs r]

private lemma map_I_smul_eq_or_neg_of_norm_one_add {g : E → F}
    (hnorm : ∀ w : E, ‖g w‖ = ‖w‖)
    (hre_im : ∀ w₁ w₂ : E, (⟪g w₁, g w₂⟫_ℂ).re = (⟪w₁, w₂⟫_ℂ).re ∧
      ((⟪g w₁, g w₂⟫_ℂ).im = (⟪w₁, w₂⟫_ℂ).im ∨ (⟪g w₁, g w₂⟫_ℂ).im = -(⟪w₁, w₂⟫_ℂ).im))
    (w : E) :
    g (Complex.I • w) = Complex.I • g w ∨ g (Complex.I • w) = (-Complex.I) • g w := by
  have h1 := hre_im w (Complex.I • w)
  have hself : ⟪w, Complex.I • w⟫_ℂ = Complex.I * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K]
  rw [hself] at h1
  have him_cases : (⟪g w, g (Complex.I • w)⟫_ℂ).im = ‖w‖ ^ 2 ∨
      (⟪g w, g (Complex.I • w)⟫_ℂ).im = -(‖w‖ ^ 2) := by
    simpa [Complex.mul_im, ← Complex.ofReal_pow] using h1.2
  have him_neg : (-Complex.I * ⟪g w, g (Complex.I • w)⟫_ℂ).re =
      (⟪g w, g (Complex.I • w)⟫_ℂ).im := by simp [Complex.mul_re]
  rcases him_cases with him | him
  · left
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    rw [norm_sub_sq (𝕜 := ℂ), hnorm (Complex.I • w), norm_smul, Complex.norm_I, one_mul,
      norm_smul, Complex.norm_I, one_mul, hnorm w, RCLike.re_to_complex,
      ← inner_conj_symm (g (Complex.I • w)), Complex.conj_re, inner_smul_left,
      Complex.conj_I, him_neg, him]
    ring
  · right
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    rw [norm_sub_sq (𝕜 := ℂ), hnorm (Complex.I • w), norm_smul, Complex.norm_I, one_mul,
      norm_smul, norm_neg, Complex.norm_I, one_mul, hnorm w, RCLike.re_to_complex,
      ← inner_conj_symm (g (Complex.I • w)), Complex.conj_re, inner_smul_left,
      map_neg, Complex.conj_I, neg_neg, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, him]
    ring

private lemma global_I_sign_of_additive {g : E → F}
    (hadd : ∀ w₁ w₂ : E, g (w₁ + w₂) = g w₁ + g w₂)
    (hnorm : ∀ w : E, ‖g w‖ = ‖w‖)
    (hpt : ∀ w : E, g (Complex.I • w) = Complex.I • g w ∨ g (Complex.I • w) = (-Complex.I) • g w) :
    (∀ w : E, g (Complex.I • w) = Complex.I • g w) ∨
      (∀ w : E, g (Complex.I • w) = (-Complex.I) • g w) := by
  by_contra hnot
  rw [not_or, not_forall, not_forall] at hnot
  rcases hnot with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  have hgw₁ : g (Complex.I • w₁) = (-Complex.I) • g w₁ := (hpt w₁).resolve_left hw₁
  have hgw₂ : g (Complex.I • w₂) = Complex.I • g w₂ := (hpt w₂).resolve_right hw₂
  have hne : ∀ {w : E} {r : ℂ}, g (Complex.I • w) ≠ r • g w → g w ≠ 0 := by
    intro w r hne h0
    have hw0 : w = 0 := norm_eq_zero.mp (by rw [← hnorm w, h0, norm_zero])
    subst hw0
    exact hne (by rw [smul_zero, h0, smul_zero])
  have hsum : g (Complex.I • (w₁ + w₂)) = (-Complex.I) • g w₁ + Complex.I • g w₂ := by
    rw [smul_add, hadd, hgw₁, hgw₂]
  rcases hpt (w₁ + w₂) with hpos | hneg
  · rw [hadd, smul_add (Complex.I : ℂ) (g w₁) (g w₂)] at hpos
    have heq : (-Complex.I) • g w₁ = Complex.I • g w₁ :=
      add_right_cancel (hsum.symm.trans hpos)
    have hzero : (2 * Complex.I) • g w₁ = 0 := by
      rw [two_mul, add_smul]; nth_rw 1 [← heq]; simp
    exact (hne hw₁) ((smul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  · rw [hadd, smul_add (-Complex.I : ℂ) (g w₁) (g w₂)] at hneg
    have heq : Complex.I • g w₂ = (-Complex.I) • g w₂ :=
      add_left_cancel (hsum.symm.trans hneg)
    have hzero : (2 * Complex.I) • g w₂ = 0 := by
      rw [two_mul, add_smul]; nth_rw 1 [heq]; simp
    exact (hne hw₂) ((smul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero))

/-- Bargmann's dichotomy: any map `g : E → F` satisfying `‖g w‖ = ‖w‖`,
`‖1 + ⟪g w₁, g w₂⟫_ℂ‖ = ‖1 + ⟪w₁, w₂⟫_ℂ‖`, and `‖⟪g w₁, g w₂⟫_ℂ‖ = ‖⟪w₁, w₂⟫_ℂ‖` is either
a `ℂ`-linear isometry or a conjugate-linear isometry. -/
theorem exists_linearIsometry_or_starLinearIsometry_of_norm_one_add_inner_eq (g : E → F)
    (hnorm : ∀ w : E, ‖g w‖ = ‖w‖)
    (hone : ∀ w₁ w₂ : E, ‖1 + ⟪g w₁, g w₂⟫_ℂ‖ = ‖1 + ⟪w₁, w₂⟫_ℂ‖)
    (habs : ∀ w₁ w₂ : E, ‖⟪g w₁, g w₂⟫_ℂ‖ = ‖⟪w₁, w₂⟫_ℂ‖) :
    (∃ L : E →ₗᵢ[ℂ] F, ∀ w : E, L w = g w) ∨
      (∃ L : E →ₗᵢ⋆[ℂ] F, ∀ w : E, L w = g w) := by
  obtain ⟨hre_im, hadd, hrsmul⟩ :=
    re_inner_and_add_realSmul_of_norm_one_add_inner_eq g hnorm hone habs
  have hpt := map_I_smul_eq_or_neg_of_norm_one_add hnorm hre_im
  rcases global_I_sign_of_additive hadd hnorm hpt with hpos | hneg
  · refine Or.inl ⟨{
      toFun := g
      map_add' := hadd
      map_smul' := fun c w ↦ by
        have hc : c • w = (c.re : ℂ) • w + (c.im : ℂ) • (Complex.I • w) := by
          conv_lhs => rw [← Complex.re_add_im c]
          rw [add_smul, mul_smul]
        rw [hc, hadd, hrsmul, hrsmul, hpos w, RingHom.id_apply]
        conv_rhs => rw [← Complex.re_add_im c]
        rw [add_smul, mul_smul]
      norm_map' := hnorm }, fun _ ↦ rfl⟩
  · refine Or.inr ⟨{
      toFun := g
      map_add' := hadd
      map_smul' := fun c w ↦ by
        have hc : c • w = (c.re : ℂ) • w + (c.im : ℂ) • (Complex.I • w) := by
          conv_lhs => rw [← Complex.re_add_im c]
          rw [add_smul, mul_smul]
        rw [hc, hadd, hrsmul, hrsmul, hneg w]
        conv_rhs => rw [← Complex.re_add_im c]
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
          add_smul, mul_smul]
      norm_map' := hnorm }, fun _ ↦ rfl⟩

end ConjugateDichotomy

end InnerProductSpace

/-! ### Projective Bargmann invariants and Wigner's theorem -/

namespace Projectivization

section BargmannInvariant

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The projective Bargmann invariant `ℬ(p, q, r) = Δ₃(p.unitRep, q.unitRep, r.unitRep)`. -/
noncomputable def bargmannInvariant (p q r : ℙ ℂ H) : ℂ :=
  InnerProductSpace.bargmannTriple p.unitRep q.unitRep r.unitRep

/-- Unfolding equation for `Projectivization.bargmannInvariant`. -/
theorem bargmannInvariant_def (p q r : ℙ ℂ H) :
    bargmannInvariant p q r = InnerProductSpace.bargmannTriple p.unitRep q.unitRep r.unitRep := by
  rfl

/-- Formula for `Projectivization.bargmannInvariant` on unit-norm representatives. -/
@[simp, grind =] theorem bargmannInvariant_mk_of_norm_eq_one {u v w : H}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) :
    bargmannInvariant (mk ℂ u hu) (mk ℂ v hv) (mk ℂ w hw) =
      InnerProductSpace.bargmannTriple u v w := by
  obtain ⟨ζ₁, hζ₁, h₁⟩ := exists_unit_norm_smul_eq_unitRep (K := ℂ) hu hu1 rfl
  obtain ⟨ζ₂, hζ₂, h₂⟩ := exists_unit_norm_smul_eq_unitRep (K := ℂ) hv hv1 rfl
  obtain ⟨ζ₃, hζ₃, h₃⟩ := exists_unit_norm_smul_eq_unitRep (K := ℂ) hw hw1 rfl
  rw [bargmannInvariant_def, ← h₁, ← h₂, ← h₃,
    InnerProductSpace.bargmannTriple_smul_of_norm_eq_one hζ₁ hζ₂ hζ₃]

/-- The modulus of `bargmannInvariant p q r` is `overlap p q * overlap q r * overlap r p`. -/
theorem norm_bargmannInvariant (p q r : ℙ ℂ H) :
    ‖bargmannInvariant p q r‖ = overlap p q * overlap q r * overlap r p := by
  rw [bargmannInvariant_def, InnerProductSpace.bargmannTriple_def, norm_mul, norm_mul,
    overlap_def, overlap_def, overlap_def]

/-- Swapping the first two arguments conjugates `Projectivization.bargmannInvariant`. -/
theorem bargmannInvariant_swap_left (p q r : ℙ ℂ H) :
    bargmannInvariant q p r = starRingEnd ℂ (bargmannInvariant p q r) := by
  rw [bargmannInvariant_def, bargmannInvariant_def, InnerProductSpace.bargmannTriple_def,
    InnerProductSpace.bargmannTriple_def, map_mul, map_mul, inner_conj_symm, inner_conj_symm,
    inner_conj_symm]
  ring

/-- `Projectivization.bargmannInvariant` is invariant under cyclic permutations. -/
theorem bargmannInvariant_cycle (p q r : ℙ ℂ H) :
    bargmannInvariant q r p = bargmannInvariant p q r := by
  rw [bargmannInvariant_def, bargmannInvariant_def, InnerProductSpace.bargmannTriple_def,
    InnerProductSpace.bargmannTriple_def]
  ring

/-- Any `ℂ`-linear isometry preserves `Projectivization.bargmannInvariant`. -/
@[simp, grind =] theorem bargmannInvariant_map_linearIsometry (U : H →ₗᵢ[ℂ] K) (p q r : ℙ ℂ H) :
    bargmannInvariant (map U.toLinearMap U.injective p)
      (map U.toLinearMap U.injective q) (map U.toLinearMap U.injective r) =
      bargmannInvariant p q r := by
  conv_lhs => rw [← p.mk_unitRep, ← q.mk_unitRep, ← r.mk_unitRep]
  rw [map_mk, map_mk, map_mk, bargmannInvariant_mk_of_norm_eq_one _ _ _
    (by rw [U.coe_toLinearMap, U.norm_map, norm_unitRep])
    (by rw [U.coe_toLinearMap, U.norm_map, norm_unitRep])
    (by rw [U.coe_toLinearMap, U.norm_map, norm_unitRep]),
    InnerProductSpace.bargmannTriple_def, U.coe_toLinearMap, U.inner_map_map, U.inner_map_map,
    U.inner_map_map, ← InnerProductSpace.bargmannTriple_def, ← bargmannInvariant_def]

/-- Any conjugate-linear isometry conjugates `Projectivization.bargmannInvariant`. -/
@[simp, grind =] theorem bargmannInvariant_map_starLinearIsometry (U : H →ₗᵢ⋆[ℂ] K)
    (p q r : ℙ ℂ H) :
    bargmannInvariant (map U.toLinearMap U.injective p)
      (map U.toLinearMap U.injective q) (map U.toLinearMap U.injective r) =
      starRingEnd ℂ (bargmannInvariant p q r) := by
  conv_lhs => rw [← p.mk_unitRep, ← q.mk_unitRep, ← r.mk_unitRep]
  rw [map_mk, map_mk, map_mk, bargmannInvariant_mk_of_norm_eq_one _ _ _
    (by rw [U.coe_toLinearMap, U.norm_map, norm_unitRep])
    (by rw [U.coe_toLinearMap, U.norm_map, norm_unitRep])
    (by rw [U.coe_toLinearMap, U.norm_map, norm_unitRep]),
    InnerProductSpace.bargmannTriple_def, U.coe_toLinearMap, inner_map_starLinearIsometry,
    inner_map_starLinearIsometry, inner_map_starLinearIsometry, RCLike.star_def,
    ← map_mul, ← map_mul, ← InnerProductSpace.bargmannTriple_def, ← bargmannInvariant_def]

end BargmannInvariant

section WignerTheorem

private noncomputable def extendOrthogonalComplementStar {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {e₀ : H} {f₀ : K} (g : (ℂ ∙ e₀)ᗮ ≃ₗᵢ⋆[ℂ] (ℂ ∙ f₀)ᗮ)
    (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1) : H ≃ₗᵢ⋆[ℂ] K :=
  let φ₁ := LinearIsometryEquiv.toSpanUnitSingleton e₀ he₀
  let φ₂ := LinearIsometryEquiv.toSpanUnitSingleton f₀ hf₀
  let mid : WithLp 2 ((ℂ ∙ e₀) × (ℂ ∙ e₀)ᗮ) ≃ₗᵢ⋆[ℂ] WithLp 2 ((ℂ ∙ f₀) × (ℂ ∙ f₀)ᗮ) :=
    { toFun := fun p ↦ WithLp.toLp 2 (φ₂ (starRingEnd ℂ (φ₁.symm p.fst)), g p.snd)
      invFun := fun q ↦ WithLp.toLp 2 (φ₁ (starRingEnd ℂ (φ₂.symm q.fst)), g.symm q.snd)
      map_add' := fun p q ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [map_add]
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective 2; ext
        · change (φ₂ (starRingEnd ℂ (φ₁.symm (c • p.fst))) : K) =
            ((starRingEnd ℂ c • φ₂ (starRingEnd ℂ (φ₁.symm p.fst)) : (ℂ ∙ f₀)) : K)
          rw [map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, map_smul]
        · simp [map_smulₛₗ]
      left_inv := fun p ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      right_inv := fun q ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      norm_map' := fun p ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp [φ₁.symm.norm_map, φ₂.norm_map, g.norm_map] }
  (ℂ ∙ e₀).orthogonalDecomposition.trans (mid.trans (ℂ ∙ f₀).orthogonalDecomposition.symm)

private lemma extendOrthogonalComplementStar_apply_smul_add {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {e₀ : H} {f₀ : K} (g : (ℂ ∙ e₀)ᗮ ≃ₗᵢ⋆[ℂ] (ℂ ∙ f₀)ᗮ)
    (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1) (r : ℂ) (v : (ℂ ∙ e₀)ᗮ) :
    extendOrthogonalComplementStar g he₀ hf₀ (r • e₀ + (v : H)) =
      (starRingEnd ℂ r) • f₀ + (g v : K) := by
  have h := (ℂ ∙ e₀).orthogonalDecomposition.apply_symm_apply
    (WithLp.toLp 2 (LinearIsometryEquiv.toSpanUnitSingleton e₀ he₀ r, v))
  conv_lhs at h =>
    simp only [Submodule.orthogonalDecomposition_symm_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, LinearIsometryEquiv.toSpanUnitSingleton_apply]
  dsimp only [extendOrthogonalComplementStar]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h]
  change ((LinearIsometryEquiv.toSpanUnitSingleton f₀ hf₀
      ((starRingEnd ℂ) ((LinearIsometryEquiv.toSpanUnitSingleton e₀ he₀).symm
        (LinearIsometryEquiv.toSpanUnitSingleton e₀ he₀ r))) : (ℂ ∙ f₀)) : K) + (g v : K) = _
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.toSpanUnitSingleton_apply]

private lemma add_orthogonal_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ‖e‖ = 1) (w : (ℂ ∙ e)ᗮ) : e + (w : H) ≠ 0 := by
  have hew : ⟪e, (w : H)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hsq : ‖e + (w : H)‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), he, one_pow, hew, map_zero, mul_zero, add_zero, Submodule.norm_coe]
  exact norm_ne_zero_iff.mp (by
    have : 1 ≤ ‖e + (w : H)‖ ^ 2 := by rw [hsq]; linarith [sq_nonneg ‖w‖]
    nlinarith [norm_nonneg (e + (w : H))])

private lemma wigner_phase_aligned_map {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (φ : ℙ ℂ H → ℙ ℂ K) (hsurj : Function.Surjective φ)
    (hoverlap : ∀ p q, overlap (φ p) (φ q) = overlap p q)
    {e₀ : H} (he₀ : ‖e₀‖ = 1) (he₀_ne : e₀ ≠ 0)
    {f₀ : K} (hf₀ : ‖f₀‖ = 1) (hf₀_ne : f₀ ≠ 0) (hφp₀ : mk ℂ f₀ hf₀_ne = φ (mk ℂ e₀ he₀_ne)) :
    ∃ g : (ℂ ∙ e₀)ᗮ → (ℂ ∙ f₀)ᗮ,
      (∀ w, ‖g w‖ = ‖w‖) ∧
      (∀ (w : (ℂ ∙ e₀)ᗮ) (hw : (w : H) ≠ 0) (hgw : (g w : K) ≠ 0),
        mk ℂ (g w : K) hgw = φ (mk ℂ (w : H) hw)) ∧
      (∀ w : (ℂ ∙ e₀)ᗮ,
        mk ℂ (f₀ + (g w : K)) (add_orthogonal_ne_zero hf₀ (g w)) =
          φ (mk ℂ (e₀ + (w : H)) (add_orthogonal_ne_zero he₀ w))) ∧
      (∀ w₁ w₂, ‖⟪g w₁, g w₂⟫_ℂ‖ = ‖⟪w₁, w₂⟫_ℂ‖) ∧
      (∀ w₁ w₂, ‖1 + ⟪g w₁, g w₂⟫_ℂ‖ = ‖1 + ⟪w₁, w₂⟫_ℂ‖) ∧
      Function.Surjective g := by
  let p₀ : ℙ ℂ H := mk ℂ e₀ he₀_ne
  let z₀ : (ℂ ∙ e₀)ᗮ → H := fun w ↦ e₀ + (w : H)
  have hz₀_ne : ∀ w : (ℂ ∙ e₀)ᗮ, z₀ w ≠ 0 := add_orthogonal_ne_zero he₀
  have hz₀_pos : ∀ w : (ℂ ∙ e₀)ᗮ, 0 < ‖z₀ w‖ := fun w ↦ norm_pos_iff.mpr (hz₀_ne w)
  let z : (ℂ ∙ e₀)ᗮ → H := fun w ↦ ((‖z₀ w‖ : ℝ) : ℂ)⁻¹ • z₀ w
  have hz_norm : ∀ w, ‖z w‖ = 1 := fun w ↦ norm_smul_inv_norm (hz₀_ne w)
  have hz_ne : ∀ w, z w ≠ 0 := fun w ↦ norm_ne_zero_iff.mp (hz_norm w ▸ one_ne_zero)
  have hz_inner : ∀ w : (ℂ ∙ e₀)ᗮ, ⟪e₀, z w⟫_ℂ = ((‖z₀ w‖ : ℝ) : ℂ)⁻¹ := fun w ↦ by
    have hew : ⟪e₀, (w : H)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    rw [inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, he₀, hew]
    simp
  have hz'_exists : ∀ w : (ℂ ∙ e₀)ᗮ, ∃ z' : K, ‖z'‖ = 1 ∧
      (∃ hz' : z' ≠ 0, mk ℂ z' hz' = φ (mk ℂ (z w) (hz_ne w))) ∧
      ⟪f₀, z'⟫_ℂ = ((‖z₀ w‖ : ℝ) : ℂ)⁻¹ := by
    intro w
    let u : K := (φ (mk ℂ (z w) (hz_ne w))).unitRep
    have hu_norm : ‖u‖ = 1 := norm_unitRep _
    have hu_ne : u ≠ 0 := unitRep_ne_zero _
    have hmk_u : mk ℂ u hu_ne = φ (mk ℂ (z w) (hz_ne w)) := mk_unitRep _
    have hnorm_inner : ‖⟪f₀, u⟫_ℂ‖ = ‖z₀ w‖⁻¹ := by
      have hov := hoverlap (mk ℂ (z w) (hz_ne w)) p₀
      rw [← hmk_u, ← hφp₀, overlap_mk_of_norm_eq_one hu_ne hf₀_ne hu_norm hf₀,
        overlap_mk_of_norm_eq_one (hz_ne w) he₀_ne (hz_norm w) he₀, norm_inner_symm u f₀,
        norm_inner_symm (z w) e₀, hz_inner w, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hz₀_pos w)] at hov
      exact hov
    have hc_pos : 0 < ‖⟪f₀, u⟫_ℂ‖ := by rw [hnorm_inner]; exact inv_pos.mpr (hz₀_pos w)
    have hc_ne : ⟪f₀, u⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
    let ζ : ℂ := ((‖⟪f₀, u⟫_ℂ‖ : ℝ) : ℂ) / ⟪f₀, u⟫_ℂ
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, div_self hc_pos.ne']
    have hζu_norm : ‖ζ • u‖ = 1 := by rw [norm_smul, hζ_norm, hu_norm, one_mul]
    have hζu_ne : ζ • u ≠ 0 := norm_ne_zero_iff.mp (hζu_norm.symm ▸ one_ne_zero)
    refine ⟨ζ • u, hζu_norm, ⟨hζu_ne, ?_⟩, ?_⟩
    · rw [← hmk_u]; exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨ζ, rfl⟩
    · rw [inner_smul_right, div_mul_cancel₀ _ hc_ne, hnorm_inner, Complex.ofReal_inv]
  let z' : (ℂ ∙ e₀)ᗮ → K := fun w ↦ (hz'_exists w).choose
  have hz'_norm : ∀ w, ‖z' w‖ = 1 := fun w ↦ (hz'_exists w).choose_spec.1
  have hz'_ne : ∀ w, z' w ≠ 0 := fun w ↦ (hz'_exists w).choose_spec.2.1.choose
  have hz'_mk : ∀ w, mk ℂ (z' w) (hz'_ne w) = φ (mk ℂ (z w) (hz_ne w)) :=
    fun w ↦ (hz'_exists w).choose_spec.2.1.choose_spec
  have hg_exists : ∀ w : (ℂ ∙ e₀)ᗮ, ∃ w' : (ℂ ∙ f₀)ᗮ,
      ‖w'‖ = ‖w‖ ∧ z' w = ((‖z₀ w‖ : ℝ) : ℂ)⁻¹ • (f₀ + (w' : K)) := fun w ↦
    (InnerProductSpace.existsUnique_orthogonal_decomp_of_inner_eq he₀ hf₀ w
      (hz'_norm w) (hz'_exists w).choose_spec.2.2).exists
  let g : (ℂ ∙ e₀)ᗮ → (ℂ ∙ f₀)ᗮ := fun w ↦ (hg_exists w).choose
  have hg_norm : ∀ w, ‖g w‖ = ‖w‖ := fun w ↦ (hg_exists w).choose_spec.1
  have hz'_eq : ∀ w, z' w = ((‖z₀ w‖ : ℝ) : ℂ)⁻¹ • (f₀ + (g w : K)) :=
    fun w ↦ (hg_exists w).choose_spec.2
  have hg_mk : ∀ (w : (ℂ ∙ e₀)ᗮ) (hw : (w : H) ≠ 0) (hgw : (g w : K) ≠ 0),
      mk ℂ (g w : K) hgw = φ (mk ℂ (w : H) hw) := by
    intro w hw hgw
    have hq_orth : overlap (φ (mk ℂ (w : H) hw)) (φ p₀) = 0 := by
      rw [hoverlap, overlap_eq_zero_iff, isOrthogonal_mk_iff]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
    let u' : K := (φ (mk ℂ (w : H) hw)).unitRep
    have hu'_norm : ‖u'‖ = 1 := norm_unitRep _
    have hu'_ne : u' ≠ 0 := unitRep_ne_zero _
    have hu'_mk : mk ℂ u' hu'_ne = φ (mk ℂ (w : H) hw) := mk_unitRep _
    have hu'_f₀ : ⟪u', f₀⟫_ℂ = 0 := by
      rw [← isOrthogonal_mk_iff hu'_ne hf₀_ne, ← overlap_eq_zero_iff, hu'_mk, hφp₀]; exact hq_orth
    have hov_wz : overlap (mk ℂ (w : H) hw) (mk ℂ (z w) (hz_ne w)) = ‖w‖ / ‖z₀ w‖ := by
      have hwe₀ : ⟪(w : H), e₀⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
      rw [overlap_mk, hz_norm, mul_one, inner_smul_right, inner_add_right, hwe₀, zero_add,
        inner_self_eq_norm_sq_to_K, Submodule.norm_coe, norm_mul, norm_inv, Complex.norm_real,
        norm_pow, RCLike.norm_ofReal, Real.norm_eq_abs, abs_of_pos (hz₀_pos w),
        abs_of_nonneg (norm_nonneg w)]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mp hw)
      field_simp [hw_pos.ne', (hz₀_pos w).ne']
    have hov_qz' : overlap (mk ℂ u' hu'_ne) (mk ℂ (z' w) (hz'_ne w)) = ‖w‖ / ‖z₀ w‖ := by
      rw [hu'_mk, hz'_mk, hoverlap, hov_wz]
    rw [overlap_mk_of_norm_eq_one hu'_ne (hz'_ne w) hu'_norm (hz'_norm w), hz'_eq w,
      inner_smul_right, inner_add_right, hu'_f₀, zero_add, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hz₀_pos w)] at hov_qz'
    have hcs : ‖⟪u', (g w : K)⟫_ℂ‖ = ‖u'‖ * ‖(g w : K)‖ := by
      rw [hu'_norm, one_mul, Submodule.norm_coe, hg_norm w]
      have hmul := congrArg (‖z₀ w‖ * ·) hov_qz'
      field_simp [(hz₀_pos w).ne'] at hmul ⊢
      linarith
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hu'_ne hgw).mp hcs
    rw [← hu'_mk]
    exact (mk_eq_mk_iff' ℂ (g w : K) u' hgw hu'_ne).mpr ⟨r, hr.symm⟩
  have hg_abs : ∀ w₁ w₂ : (ℂ ∙ e₀)ᗮ, ‖⟪g w₁, g w₂⟫_ℂ‖ = ‖⟪w₁, w₂⟫_ℂ‖ := by
    intro w₁ w₂
    by_cases hw₁ : w₁ = 0
    · have hgw₁ : g w₁ = 0 := norm_eq_zero.mp (by rw [hg_norm, hw₁, norm_zero])
      rw [hgw₁, hw₁, inner_zero_left, inner_zero_left]
    by_cases hw₂ : w₂ = 0
    · have hgw₂ : g w₂ = 0 := norm_eq_zero.mp (by rw [hg_norm, hw₂, norm_zero])
      rw [hgw₂, hw₂, inner_zero_right, inner_zero_right]
    have hw₁_ne : (w₁ : H) ≠ 0 := Submodule.coe_eq_zero.not.mpr hw₁
    have hw₂_ne : (w₂ : H) ≠ 0 := Submodule.coe_eq_zero.not.mpr hw₂
    have hgw₁_ne : (g w₁ : K) ≠ 0 := Submodule.coe_eq_zero.not.mpr
      (fun h ↦ hw₁ (norm_eq_zero.mp (by rw [← hg_norm w₁, h, norm_zero])))
    have hgw₂_ne : (g w₂ : K) ≠ 0 := Submodule.coe_eq_zero.not.mpr
      (fun h ↦ hw₂ (norm_eq_zero.mp (by rw [← hg_norm w₂, h, norm_zero])))
    have hov := hoverlap (mk ℂ (w₁ : H) hw₁_ne) (mk ℂ (w₂ : H) hw₂_ne)
    rw [← hg_mk w₁ hw₁_ne hgw₁_ne, ← hg_mk w₂ hw₂_ne hgw₂_ne, overlap_mk, overlap_mk,
      Submodule.norm_coe, Submodule.norm_coe, Submodule.norm_coe, Submodule.norm_coe,
      hg_norm w₁, hg_norm w₂] at hov
    have hw12_ne : ‖w₁‖ * ‖w₂‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hw₁) (norm_ne_zero_iff.mpr hw₂)
    exact (div_left_inj₀ hw12_ne).mp hov
  have hg_one : ∀ w₁ w₂ : (ℂ ∙ e₀)ᗮ, ‖1 + ⟪g w₁, g w₂⟫_ℂ‖ = ‖1 + ⟪w₁, w₂⟫_ℂ‖ := by
    intro w₁ w₂
    have hinner_add_K : ∀ x y : (ℂ ∙ f₀)ᗮ,
        ⟪f₀ + (x : K), f₀ + (y : K)⟫_ℂ = 1 + ⟪x, y⟫_ℂ := fun x y ↦ by
      have hx : ⟪f₀, (x : K)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.2
      have hy : ⟪f₀, (y : K)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
      have hxu : ⟪(x : K), f₀⟫_ℂ = 0 := inner_eq_zero_symm.mpr hx
      simp [inner_add_left, inner_add_right, inner_self_eq_norm_sq_to_K, hf₀, hy, hxu]
    have hinner_add_H : ∀ x y : (ℂ ∙ e₀)ᗮ,
        ⟪e₀ + (x : H), e₀ + (y : H)⟫_ℂ = 1 + ⟪x, y⟫_ℂ := fun x y ↦ by
      have hx : ⟪e₀, (x : H)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.2
      have hy : ⟪e₀, (y : H)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
      have hxu : ⟪(x : H), e₀⟫_ℂ = 0 := inner_eq_zero_symm.mpr hx
      simp [inner_add_left, inner_add_right, inner_self_eq_norm_sq_to_K, he₀, hy, hxu]
    have hleft : ⟪z' w₁, z' w₂⟫_ℂ =
        (((‖z₀ w₁‖ * ‖z₀ w₂‖)⁻¹ : ℝ) : ℂ) * (1 + ⟪g w₁, g w₂⟫_ℂ) := by
      rw [hz'_eq w₁, hz'_eq w₂, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        hinner_add_K (g w₁) (g w₂)]
      push_cast; ring
    have hright : ⟪z w₁, z w₂⟫_ℂ =
        (((‖z₀ w₁‖ * ‖z₀ w₂‖)⁻¹ : ℝ) : ℂ) * (1 + ⟪w₁, w₂⟫_ℂ) := by
      rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        hinner_add_H w₁ w₂]
      push_cast; ring
    have hov := hoverlap (mk ℂ (z w₁) (hz_ne w₁)) (mk ℂ (z w₂) (hz_ne w₂))
    rw [← hz'_mk w₁, ← hz'_mk w₂, overlap_mk_of_norm_eq_one (hz'_ne w₁) (hz'_ne w₂)
        (hz'_norm w₁) (hz'_norm w₂),
      overlap_mk_of_norm_eq_one (hz_ne w₁) (hz_ne w₂) (hz_norm w₁) (hz_norm w₂),
      hleft, hright, norm_mul, norm_mul] at hov
    have hpos_mul : 0 < ‖(((‖z₀ w₁‖ * ‖z₀ w₂‖)⁻¹ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
        (mul_pos (hz₀_pos w₁) (hz₀_pos w₂)))]
      exact inv_pos.mpr (mul_pos (hz₀_pos w₁) (hz₀_pos w₂))
    exact mul_left_cancel₀ hpos_mul.ne' hov
  have hg_mk_add : ∀ w : (ℂ ∙ e₀)ᗮ,
      mk ℂ (f₀ + (g w : K)) (add_orthogonal_ne_zero hf₀ (g w)) =
        φ (mk ℂ (e₀ + (w : H)) (hz₀_ne w)) := fun w ↦ by
    have hL : mk ℂ (f₀ + (g w : K)) (add_orthogonal_ne_zero hf₀ (g w)) = mk ℂ (z' w) (hz'_ne w) :=
      ((mk_eq_mk_iff' ℂ _ _ (hz'_ne w) _).mpr ⟨((‖z₀ w‖ : ℝ) : ℂ)⁻¹, (hz'_eq w).symm⟩).symm
    have hR : mk ℂ (e₀ + (w : H)) (hz₀_ne w) = mk ℂ (z w) (hz_ne w) :=
      ((mk_eq_mk_iff' ℂ _ _ (hz_ne w) (hz₀_ne w)).mpr ⟨((‖z₀ w‖ : ℝ) : ℂ)⁻¹, rfl⟩).symm
    rw [hL, hR, hz'_mk w]
  have hg_surj : Function.Surjective g := by
    intro v'
    by_cases hv' : v' = 0
    · refine ⟨0, ?_⟩; rw [hv']; exact norm_eq_zero.mp (by rw [hg_norm, norm_zero])
    have hv'_ne : (v' : K) ≠ 0 := Submodule.coe_eq_zero.not.mpr hv'
    obtain ⟨p, hp⟩ := hsurj (mk ℂ (v' : K) hv'_ne)
    have hq_orth : overlap (mk ℂ (v' : K) hv'_ne) (φ p₀) = 0 := by
      rw [← hφp₀, overlap_eq_zero_iff, isOrthogonal_mk_iff]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp v'.2
    have hp_mem : p.unitRep ∈ (ℂ ∙ e₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        ← isOrthogonal_mk_iff he₀_ne (unitRep_ne_zero p), isOrthogonal_comm,
        ← overlap_eq_zero_iff, p.mk_unitRep, ← hoverlap p p₀, hp, hq_orth]
    let u : (ℂ ∙ e₀)ᗮ := ⟨p.unitRep, hp_mem⟩
    have hu_ne : (u : H) ≠ 0 := unitRep_ne_zero p
    have hgu_ne : (g u : K) ≠ 0 := Submodule.coe_eq_zero.not.mpr fun h ↦ hu_ne
      (norm_eq_zero.mp (by rw [Submodule.norm_coe, ← hg_norm u, h, norm_zero]))
    have hmk_gu : mk ℂ (v' : K) hv'_ne = mk ℂ (g u : K) hgu_ne := by
      rw [hg_mk u hu_ne hgu_ne, show mk ℂ (u : H) hu_ne = p from p.mk_unitRep, hp]
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ (v' : K) (g u : K) hv'_ne hgu_ne).mp hmk_gu
    rcases InnerProductSpace.exists_linearIsometry_or_starLinearIsometry_of_norm_one_add_inner_eq
        g hg_norm hg_one hg_abs with ⟨L, hL⟩ | ⟨L, hL⟩
    · exact ⟨c • u, Subtype.ext (by rw [← hL, map_smul, hL]; exact hc)⟩
    · exact ⟨(starRingEnd ℂ c) • u, Subtype.ext (by
        rw [← hL, map_smulₛₗ, Complex.conj_conj, hL]; exact hc)⟩
  exact ⟨g, hg_norm, hg_mk, hg_mk_add, hg_abs, hg_one, hg_surj⟩

private lemma wigner_map_eq_of_formula {H K : Type*} {σ : ℂ →+* ℂ}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (φ : ℙ ℂ H → ℙ ℂ K) {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    (g : (ℂ ∙ e₀)ᗮ → (ℂ ∙ f₀)ᗮ) (hg_norm : ∀ w, ‖g w‖ = ‖w‖)
    (hg_mk : ∀ (w : (ℂ ∙ e₀)ᗮ) (hw : (w : H) ≠ 0) (hgw : (g w : K) ≠ 0),
      mk ℂ (g w : K) hgw = φ (mk ℂ (w : H) hw))
    (hg_mk_add : ∀ w : (ℂ ∙ e₀)ᗮ,
      mk ℂ (f₀ + (g w : K)) (add_orthogonal_ne_zero hf₀ (g w)) =
        φ (mk ℂ (e₀ + (w : H)) (add_orthogonal_ne_zero he₀ w)))
    (U : H →ₛₗ[σ] K) (hU_inj : Function.Injective U)
    (hU_zero : ∀ w : (ℂ ∙ e₀)ᗮ, U (w : H) = (g w : K))
    (hU_one : ∀ w : (ℂ ∙ e₀)ᗮ, U (e₀ + (w : H)) = f₀ + (g w : K)) :
    φ = map U hU_inj := by
  ext p
  induction p using ind with | h x hx =>
  let c : ℂ := ⟪e₀, x⟫_ℂ
  have hw_mem : x - c • e₀ ∈ (ℂ ∙ e₀)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, he₀]
    simp [c]
  let w : (ℂ ∙ e₀)ᗮ := ⟨x - c • e₀, hw_mem⟩
  have hx_eq : x = c • e₀ + (w : H) := by simp [w]
  symm
  by_cases hc : c = 0
  · have hw_eq : (w : H) = x := by simp [w, hc]
    have hw_ne : (w : H) ≠ 0 := hw_eq ▸ hx
    have hgw_ne : (g w : K) ≠ 0 := Submodule.coe_eq_zero.not.mpr fun h0 ↦ hw_ne
      (norm_eq_zero.mp (by rw [Submodule.norm_coe, ← hg_norm w, h0, norm_zero]))
    have hmk_w : mk ℂ (w : H) hw_ne = mk ℂ x hx :=
      (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [hw_eq]⟩
    rw [map_mk, ← hmk_w, ← hg_mk w hw_ne hgw_ne]
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [← hw_eq, hU_zero w]⟩
  · let w' : (ℂ ∙ e₀)ᗮ := c⁻¹ • w
    have hcx : c⁻¹ • x = e₀ + (w' : H) := by
      rw [hx_eq, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]; rfl
    have hmk_x : mk ℂ x hx = mk ℂ (e₀ + (w' : H)) (add_orthogonal_ne_zero he₀ w') :=
      ((mk_eq_mk_iff' ℂ _ _ _ hx).mpr ⟨c⁻¹, hcx⟩).symm
    rw [hmk_x, map_mk, ← hg_mk_add w']
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [hU_one w']⟩

private lemma wigner_extension_of_surjective_overlap {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (φ : ℙ ℂ H → ℙ ℂ K) (hsurj : Function.Surjective φ)
    (hoverlap : ∀ p q, overlap (φ p) (φ q) = overlap p q) :
    (∃ U : H ≃ₗᵢ[ℂ] K, φ = map U.toLinearMap U.injective) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] K, φ = map U.toLinearMap U.injective) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let e₀ : H := ((‖v₀‖ : ℝ) : ℂ)⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hv₀
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀.symm ▸ one_ne_zero)
  let f₀ : K := (φ (mk ℂ e₀ he₀_ne)).unitRep
  have hf₀ : ‖f₀‖ = 1 := norm_unitRep _
  have hf₀_ne : f₀ ≠ 0 := unitRep_ne_zero _
  obtain ⟨g, hg_norm, hg_mk, hg_mk_add, hg_abs, hg_one, hg_surj⟩ :=
    wigner_phase_aligned_map φ hsurj hoverlap he₀ he₀_ne hf₀ hf₀_ne (mk_unitRep _)
  rcases InnerProductSpace.exists_linearIsometry_or_starLinearIsometry_of_norm_one_add_inner_eq
      g hg_norm hg_one hg_abs with ⟨L, hL⟩ | ⟨L, hL⟩
  · let e_perp : (ℂ ∙ e₀)ᗮ ≃ₗᵢ[ℂ] (ℂ ∙ f₀)ᗮ :=
      { LinearEquiv.ofBijective L.toLinearMap ⟨L.injective, fun y ↦ by
          obtain ⟨x, hx⟩ := hg_surj y; exact ⟨x, (hL x).trans hx⟩⟩ with
        norm_map' := L.norm_map }
    let U : H ≃ₗᵢ[ℂ] K := e_perp.extendOrthogonalComplement he₀ hf₀
    refine Or.inl ⟨U, wigner_map_eq_of_formula φ he₀ hf₀ g hg_norm hg_mk hg_mk_add
      U.toLinearMap U.injective (fun w ↦ ?_) (fun w ↦ ?_)⟩
    · change U (w : H) = (g w : K)
      rw [show U = e_perp.extendOrthogonalComplement he₀ hf₀ from rfl,
        LinearIsometryEquiv.extendOrthogonalComplement_apply_coe e_perp]
      exact congrArg Subtype.val (hL w)
    · change U (e₀ + (w : H)) = f₀ + (g w : K)
      rw [show U = e_perp.extendOrthogonalComplement he₀ hf₀ from rfl,
        show e₀ + (w : H) = (1 : ℂ) • e₀ + (w : H) by rw [one_smul],
        LinearIsometryEquiv.extendOrthogonalComplement_apply_smul_add e_perp he₀ hf₀ 1 w, one_smul]
      exact congrArg (fun z : (ℂ ∙ f₀)ᗮ ↦ f₀ + (z : K)) (hL w)
  · let e_perp : (ℂ ∙ e₀)ᗮ ≃ₗᵢ⋆[ℂ] (ℂ ∙ f₀)ᗮ :=
      { LinearEquiv.ofBijective L.toLinearMap ⟨L.injective, fun y ↦ by
          obtain ⟨x, hx⟩ := hg_surj y; exact ⟨x, (hL x).trans hx⟩⟩ with
        norm_map' := L.norm_map }
    let U : H ≃ₗᵢ⋆[ℂ] K := extendOrthogonalComplementStar e_perp he₀ hf₀
    refine Or.inr ⟨U, wigner_map_eq_of_formula φ he₀ hf₀ g hg_norm hg_mk hg_mk_add
      U.toLinearMap U.injective (fun w ↦ ?_) (fun w ↦ ?_)⟩
    · change U (w : H) = (g w : K)
      rw [show U = extendOrthogonalComplementStar e_perp he₀ hf₀ from rfl,
        show (w : H) = (0 : ℂ) • e₀ + (w : H) by rw [zero_smul, zero_add],
        extendOrthogonalComplementStar_apply_smul_add e_perp he₀ hf₀ 0 w, map_zero, zero_smul,
        zero_add]
      exact congrArg Subtype.val (hL w)
    · change U (e₀ + (w : H)) = f₀ + (g w : K)
      rw [show U = extendOrthogonalComplementStar e_perp he₀ hf₀ from rfl,
        show e₀ + (w : H) = (1 : ℂ) • e₀ + (w : H) by rw [one_smul],
        extendOrthogonalComplementStar_apply_smul_add e_perp he₀ hf₀ 1 w, map_one, one_smul]
      exact congrArg (fun z : (ℂ ∙ f₀)ᗮ ↦ f₀ + (z : K)) (hL w)

/-- **Wigner's theorem (`TFAE`) without completeness**: on any nontrivial complex inner product
space `H`, a map `φ : ℙ ℂ H → ℙ ℂ K` is a quantum-angle-preserving bijection iff it is an
overlap-preserving surjection iff it is induced by a `ℂ`-linear or conjugate-linear isometric
equivalence `H ≃ K`. -/
theorem isWignerSymmetry_tfae {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (φ : ℙ ℂ H → ℙ ℂ K) :
    List.TFAE
      [Function.Bijective φ ∧ ∀ p q, quantumAngle (φ p) (φ q) = quantumAngle p q,
       Function.Surjective φ ∧ ∀ p q, overlap (φ p) (φ q) = overlap p q,
       (∃ U : H ≃ₗᵢ[ℂ] K, φ = map U.toLinearMap U.injective) ∨
         (∃ U : H ≃ₗᵢ⋆[ℂ] K, φ = map U.toLinearMap U.injective)] := by
  tfae_have 1 → 2 := fun ⟨hbij, hang⟩ ↦
    ⟨hbij.surjective, fun p q ↦ by rw [← cos_quantumAngle, ← cos_quantumAngle, hang]⟩
  tfae_have 2 → 3 := fun ⟨hsurj, hov⟩ ↦ wigner_extension_of_surjective_overlap φ hsurj hov
  tfae_have 3 → 1 := fun hwig ↦ by
    have hw : IsWignerSymmetry φ := isWignerSymmetry_iff.mpr hwig
    exact ⟨hw.bijective, hw.quantumAngle_eq⟩
  tfae_finish

/-- **Wigner's theorem for self-maps `ℙ ℂ H → ℙ ℂ H` without dimension or completeness
assumptions**: `φ` is a Wigner symmetry if and only if it is bijective and preserves
`quantumAngle`. -/
theorem isWignerSymmetry_iff_bijective_quantumAngle {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ℙ ℂ H → ℙ ℂ H) :
    IsWignerSymmetry φ ↔
      Function.Bijective φ ∧ ∀ p q : ℙ ℂ H, quantumAngle (φ p) (φ q) = quantumAngle p q := by
  by_cases hH : Nontrivial H
  · rw [isWignerSymmetry_iff]
    exact (isWignerSymmetry_tfae φ).out 3 1
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    have hempty : IsEmpty (ℙ ℂ H) := inferInstance
    refine ⟨fun h ↦ ⟨h.bijective, h.quantumAngle_eq⟩, fun _ ↦ ?_⟩
    exact isWignerSymmetry_iff.mpr (Or.inl ⟨LinearIsometryEquiv.refl ℂ H,
      funext fun p ↦ (IsEmpty.false p).elim⟩)

end WignerTheorem

section ExclusivityAndUniqueness

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- When `2 ≤ Module.rank ℂ H`, no projective map `ℙ ℂ H → ℙ ℂ K` is simultaneously induced by
a `ℂ`-linear isometric equivalence and a conjugate-linear isometric equivalence. -/
theorem not_exists_linear_and_starLinear_map_eq
    (hrank : (2 : Cardinal) ≤ Module.rank ℂ H) :
    ¬ ∃ (U₁ : H ≃ₗᵢ[ℂ] K) (U₂ : H ≃ₗᵢ⋆[ℂ] K),
      map U₁.toLinearMap U₁.injective = map U₂.toLinearMap U₂.injective := by
  rintro ⟨U₁, U₂, hmap⟩
  have h1lt : 1 < Module.rank ℂ H := lt_of_lt_of_le (by norm_num) hrank
  have : Nontrivial H := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one h1lt)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : H)
  obtain ⟨v₂, hlin⟩ := exists_linearIndependent_pair_of_one_lt_rank h1lt hv₁
  let W : H ≃ₗᵢ⋆[ℂ] H := U₂.trans U₁.symm
  have hray : ∀ {v : H} (hv : v ≠ 0), ∃ a : ℂ, a ≠ 0 ∧ W v = a • v := by
    intro v hv
    have hWv : W v ≠ 0 := map_zero W ▸ W.injective.ne hv
    have hmv : map U₁.toLinearMap U₁.injective (mk ℂ v hv) =
        map U₂.toLinearMap U₂.injective (mk ℂ v hv) := congrFun hmap (mk ℂ v hv)
    have hmk : mk ℂ (W v) hWv = mk ℂ v hv := by
      have happly := congrArg (map U₁.symm.toLinearMap U₁.symm.injective) hmv.symm
      simpa [W, map_mk, LinearIsometryEquiv.trans_apply] using happly
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ (W v) v hWv hv).mp hmk
    have ha_ne : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact hWv ha.symm
    exact ⟨a, ha_ne, ha.symm⟩
  have hlin_comb : ∀ x y : ℂ, x • v₁ + y • v₂ = 0 → x = 0 ∧ y = 0 := fun x y hxy ↦ by
    have hf := Fintype.linearIndependent_iff.mp hlin ![x, y]
      (by simpa [Fin.sum_univ_two] using hxy)
    exact ⟨hf 0, hf 1⟩
  have hv₂ : v₂ ≠ 0 := hlin.ne_zero 1
  have hv₁₂ : v₁ + v₂ ≠ 0 := fun h0 ↦ by
    have h10 := (hlin_comb 1 1 (by simpa using h0)).1
    exact one_ne_zero h10
  have hv₁I₂ : v₁ + Complex.I • v₂ ≠ 0 := fun h0 ↦ by
    have h10 := (hlin_comb 1 Complex.I (by simpa using h0)).1
    exact one_ne_zero h10
  obtain ⟨a, ha_ne, ha⟩ := hray hv₁
  obtain ⟨b, -, hb⟩ := hray hv₂
  obtain ⟨c, -, hc⟩ := hray hv₁₂
  obtain ⟨d, -, hd⟩ := hray hv₁I₂
  have hba : b = a := by
    have hsum : (a - c) • v₁ + (b - c) • v₂ = 0 := by
      have hadd : W (v₁ + v₂) = a • v₁ + b • v₂ := by rw [W.map_add, ha, hb]
      rw [hc, smul_add] at hadd
      rw [sub_smul, sub_smul]
      calc (a • v₁ - c • v₁) + (b • v₂ - c • v₂)
          = (a • v₁ + b • v₂) - (c • v₁ + c • v₂) := by abel
        _ = 0 := sub_eq_zero.mpr hadd.symm
    obtain ⟨hac, hbc⟩ := hlin_comb (a - c) (b - c) hsum
    exact (sub_eq_zero.mp hbc).trans (sub_eq_zero.mp hac).symm
  have hsumI : (a - d) • v₁ + (-Complex.I * a - d * Complex.I) • v₂ = 0 := by
    have haddI : W (v₁ + Complex.I • v₂) = a • v₁ + (-Complex.I * a) • v₂ := by
      rw [W.map_add, W.map_smulₛₗ, Complex.conj_I, ha, hb, hba, smul_smul]
    rw [hd, smul_add, smul_smul] at haddI
    rw [sub_smul, sub_smul]
    calc (a • v₁ - d • v₁) + ((-Complex.I * a) • v₂ - (d * Complex.I) • v₂)
        = (a • v₁ + (-Complex.I * a) • v₂) - (d • v₁ + (d * Complex.I) • v₂) := by abel
      _ = 0 := sub_eq_zero.mpr haddI.symm
  obtain ⟨had, hI⟩ := hlin_comb (a - d) (-Complex.I * a - d * Complex.I) hsumI
  rw [← sub_eq_zero.mp had] at hI
  have hzero : (2 * Complex.I) * a = 0 := by linear_combination -hI
  exact (mul_eq_zero.mp hzero).elim (fun h2I ↦ mul_ne_zero two_ne_zero Complex.I_ne_zero h2I) ha_ne

private lemma existsUnique_unitScalar_self_of_map_eq [Nontrivial H] (T : H ≃ₗᵢ[ℂ] H)
    (hT : map T.toLinearMap T.injective = id) :
    ∃! ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x : H, T x = ζ • x := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hray : ∀ {v : H} (hv : v ≠ 0), ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ T v = ζ • v := by
    intro v hv
    have hTv : T v ≠ 0 := map_zero T ▸ T.injective.ne hv
    have hmv : mk ℂ (T v) hTv = mk ℂ v hv := congrFun hT (mk ℂ v hv)
    obtain ⟨ζ, hζ⟩ := (mk_eq_mk_iff' ℂ (T v) v hTv hv).mp hmv
    have hζ_norm : ‖ζ‖ = 1 := by
      have hnorm : ‖ζ‖ * ‖v‖ = ‖v‖ := by rw [← norm_smul, hζ, T.norm_map]
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (by rw [hnorm, one_mul])
    exact ⟨ζ, hζ_norm, hζ.symm⟩
  obtain ⟨ζ, hζ_norm, hζv₀⟩ := hray hv₀
  refine ⟨ζ, ⟨hζ_norm, fun v ↦ ?_⟩, fun ζ' ⟨_, hζ'⟩ ↦ ?_⟩
  · by_cases hv : v = 0
    · rw [hv, map_zero, smul_zero]
    by_cases hcol : ∃ a : ℂ, a • v₀ = v
    · obtain ⟨a, rfl⟩ := hcol; rw [T.map_smul, hζv₀, smul_comm]
    have hv_sum : v₀ + v ≠ 0 := fun h0 ↦
      hcol ⟨-1, by rw [neg_one_smul]; exact (eq_neg_of_add_eq_zero_right h0).symm⟩
    obtain ⟨μ, -, hμ⟩ := hray hv
    obtain ⟨ν, -, hν⟩ := hray hv_sum
    have heq : (ν - ζ) • v₀ = (μ - ν) • v := by
      have hadd := T.map_add v₀ v
      rw [hν, hζv₀, hμ, smul_add] at hadd
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using hadd
    have hμν : μ = ν := by
      by_contra hne
      have hsub_ne : μ - ν ≠ 0 := sub_ne_zero.mpr hne
      refine hcol ⟨(μ - ν)⁻¹ * (ν - ζ), ?_⟩
      rw [mul_smul, heq, inv_smul_smul₀ hsub_ne]
    have hνζ : ν = ζ := by
      rw [hμν, sub_self, zero_smul] at heq
      exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hv₀)
    rw [hμ, hμν, hνζ]
  · have heq := (hζ' v₀).symm.trans hζv₀
    rw [← sub_eq_zero, ← sub_smul] at heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hv₀)

private lemma existsUnique_unitScalar_smul_of_semilinear_map_eq [Nontrivial H]
    {σ τ : ℂ →+* ℂ} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    [RingHomCompTriple τ σ (RingHom.id ℂ)]
    {U₁ U₂ : LinearIsometryEquiv σ H K}
    (hmap : map U₁.toLinearMap U₁.injective = map U₂.toLinearMap U₂.injective) :
    ∃! ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x : H, U₂ x = ζ • U₁ x := by
  have : Nontrivial K := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne H
    exact ⟨⟨U₁ a, U₁ b, fun h ↦ hab (U₁.injective h)⟩⟩
  let T : K ≃ₗᵢ[ℂ] K := U₁.symm.trans U₂
  have hT : map T.toLinearMap T.injective = id := by
    ext q
    induction q using ind with | h y hy =>
    have hq := congrFun hmap (mk ℂ (U₁.symm y) (map_zero U₁.symm ▸ U₁.symm.injective.ne hy))
    simpa [T, map_mk, LinearIsometryEquiv.trans_apply] using hq.symm
  obtain ⟨ζ, ⟨hζ_norm, hζT⟩, hζ_uniq⟩ := existsUnique_unitScalar_self_of_map_eq T hT
  refine ⟨ζ, ⟨hζ_norm, fun x ↦ ?_⟩, fun ζ' ⟨hζ'_norm, hζ'⟩ ↦ hζ_uniq ζ' ⟨hζ'_norm, fun y ↦ ?_⟩⟩
  · simpa [T, LinearIsometryEquiv.trans_apply] using hζT (U₁ x)
  · simpa [T, LinearIsometryEquiv.trans_apply] using hζ' (U₁.symm y)

/-- Projective phase uniqueness for `ℂ`-linear isometric equivalences: when `[Nontrivial H]` and
`map U₁ = map U₂`, there is a unique unit-modulus scalar `ζ : ℂ` with `U₂ x = ζ • U₁ x`. -/
theorem existsUnique_unitScalar_smul_of_map_eq [Nontrivial H] {U₁ U₂ : H ≃ₗᵢ[ℂ] K}
    (hmap : map U₁.toLinearMap U₁.injective = map U₂.toLinearMap U₂.injective) :
    ∃! ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x : H, U₂ x = ζ • U₁ x :=
  existsUnique_unitScalar_smul_of_semilinear_map_eq hmap

/-- Projective phase uniqueness for conjugate-linear isometric equivalences: when `[Nontrivial H]`
and `map U₁ = map U₂`, there is a unique unit-modulus scalar `ζ : ℂ` with `U₂ x = ζ • U₁ x`. -/
theorem existsUnique_unitScalar_smul_of_starMap_eq [Nontrivial H] {U₁ U₂ : H ≃ₗᵢ⋆[ℂ] K}
    (hmap : map U₁.toLinearMap U₁.injective = map U₂.toLinearMap U₂.injective) :
    ∃! ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x : H, U₂ x = ζ • U₁ x :=
  existsUnique_unitScalar_smul_of_semilinear_map_eq hmap

end ExclusivityAndUniqueness

/-! ### Concrete witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private noncomputable def conjEuclideanTwo :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ starRingEnd ℂ (x.ofLp i))
  invFun x := WithLp.toLp 2 (fun i ↦ starRingEnd ℂ (x.ofLp i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i ↦ starRingEnd ℂ (x.ofLp i))‖ = ‖x‖
    simp only [PiLp.norm_eq_of_L2, Complex.norm_conj]

private noncomputable def swapEuclideanTwo :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ x.ofLp (Equiv.swap (0 : Fin 2) 1 i))
  invFun x := WithLp.toLp 2 (fun i ↦ x.ofLp (Equiv.swap (0 : Fin 2) 1 i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i ↦ x.ofLp (Equiv.swap (0 : Fin 2) 1 i))‖ = ‖x‖
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    rw [add_comm]
    simp

private lemma two_le_rank_euclideanTwo :
    (2 : Cardinal) ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin 2)` induces a Wigner symmetry
that cannot be induced by any `ℂ`-linear isometric equivalence. -/
theorem exists_starLinear_not_linear_euclidean_two :
    ∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2),
      IsWignerSymmetry (map U.toLinearMap U.injective) ∧
      ¬ ∃ V : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
        map U.toLinearMap U.injective = map V.toLinearMap V.injective :=
  ⟨conjEuclideanTwo, isWignerSymmetry_iff.mpr (Or.inr ⟨conjEuclideanTwo, rfl⟩), fun ⟨V, hV⟩ ↦
    not_exists_linear_and_starLinear_map_eq two_le_rank_euclideanTwo ⟨V, conjEuclideanTwo, hV.symm⟩⟩

/-- Coordinate swap `(z₀, z₁) ↦ (z₁, z₀)` on `EuclideanSpace ℂ (Fin 2)` induces a `ℂ`-linear
Wigner symmetry that cannot be induced by any conjugate-linear isometric equivalence. -/
theorem exists_linear_swap_not_starLinear_euclidean_two :
    ∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
      IsWignerSymmetry (map U.toLinearMap U.injective) ∧
      ¬ ∃ V : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2),
        map U.toLinearMap U.injective = map V.toLinearMap V.injective :=
  ⟨swapEuclideanTwo, isWignerSymmetry_iff.mpr (Or.inl ⟨swapEuclideanTwo, rfl⟩), fun ⟨V, hV⟩ ↦
    not_exists_linear_and_starLinear_map_eq two_le_rank_euclideanTwo ⟨swapEuclideanTwo, V, hV⟩⟩

/-- The constant projective map on `ℙ ℂ (EuclideanSpace ℂ (Fin 2))` fails to preserve quantum
angles and is not a Wigner symmetry. -/
theorem exists_const_not_preserves_quantumAngle_euclidean_two :
    ∃ ψ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) → ℙ ℂ (EuclideanSpace ℂ (Fin 2)),
      ¬ (∀ p q, quantumAngle (ψ p) (ψ q) = quantumAngle p q) ∧ ¬ IsWignerSymmetry ψ := by
  let p₀ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) :=
    mk ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (by simp)
  let p₁ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) :=
    mk ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (by simp)
  refine ⟨fun _ ↦ p₀, fun hang ↦ ?_, fun hwig ↦ ?_⟩
  · have h0 := hang p₀ p₁
    rw [quantumAngle_self, quantumAngle_euclidean_basis_zero_one] at h0
    linarith [Real.pi_pos]
  · have heq : p₀ = p₁ := hwig.bijective.injective rfl
    have horth : IsOrthogonal p₀ p₁ :=
      quantumAngle_eq_pi_div_two_iff.mp quantumAngle_euclidean_basis_zero_one
    rw [heq] at horth
    exact not_isOrthogonal_self p₁ horth

end Witnesses

end Projectivization
