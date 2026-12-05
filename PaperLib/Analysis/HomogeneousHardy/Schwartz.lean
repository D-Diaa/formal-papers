module

public import PaperLib.Analysis.HomogeneousGroup.Calculus
public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Heisenberg Schwartz Space, Tempered Distributions, and Dilated Convolution Kernels

This module identifies $\mathcal{S}(\mathbb{H}^n)$ on `CRHeisenberg n` with the Euclidean
Schwartz space `𝓢(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ)` via `CRHeisenberg.euclidCoords`,
constructs canonical embeddings of $L^1$ and bounded measurable functions into `TemperedDist n`,
develops left/right translations, inversion, and anisotropic Carnot dilations as continuous linear
maps on `SchwartzSpace n` with explicit seminorm bounds, and studies `schwartzConvKernel` and
`distConv`.

## Main declarations

- `CRHeisenberg.SchwartzSpace`, `CRHeisenberg.TemperedDist`, `CRHeisenberg.schwartzEval`:
  Heisenberg Schwartz space, tempered distributions, and evaluation via `euclidCoords`.
- `CRHeisenberg.isSmoothRapidDecay_iff_mem_schwartz`, `CRHeisenberg.integrable_schwartzEval`:
  identification of `HomogeneousGroup.IsSmoothRapidDecay` with `SchwartzSpace n` and Haar
  integrability of Schwartz test functions.
- `CRHeisenberg.toTemperedDistOfIntegrable`, `CRHeisenberg.toTemperedDistOfBounded`:
  canonical embeddings of Haar-integrable and uniformly bounded measurable functions into
  `TemperedDist n`.
- `CRHeisenberg.schwartzLeftTranslate`, `CRHeisenberg.schwartzRightTranslate`,
  `CRHeisenberg.schwartzInv`, `CRHeisenberg.schwartzDilation`:
  group translations, inversion, and positive Carnot dilations on `SchwartzSpace n` with explicit
  seminorm bounds (`CRHeisenberg.seminorm_schwartzDilation_le`,
  `CRHeisenberg.seminorm_schwartzLeftTranslate_le`).
- `CRHeisenberg.schwartzConvKernel`, `CRHeisenberg.continuous_schwartzConvKernel`,
  `CRHeisenberg.schwartzConvKernel_translate_left`, `CRHeisenberg.schwartzConvKernel_dilation`,
  `CRHeisenberg.seminorm_schwartzConvKernel_le`:
  dilated convolution kernel $y \mapsto r^{-Q}\varphi(\delta_{r^{-1}}(y^{-1} x))$, its continuity,
  equivariance laws, and explicit Schwartz seminorm bounds.
- `CRHeisenberg.distConv`, `CRHeisenberg.continuous_distConv`,
  `CRHeisenberg.distConv_toTemperedDistOfIntegrable`:
  distributional convolution $(f * \varphi_r)(x)$, its continuity, and Haar integral formula.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

namespace CRHeisenberg

/-! ### Coordinate, Korányi, and Homogeneous Norm Comparisons -/

section CoordinateNorms
variable {n : ℕ}

private noncomputable def toPiCLE (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ] (Fin (2 * n + 1) → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ)

private lemma hg_coords_eq (p : CRHeisenberg n) : HomogeneousGroup.coords p = coords n p := rfl

private lemma hg_coords_symm_fun :
    ⇑(HomogeneousGroup.coords (G := CRHeisenberg n)).symm = ⇑(coords n).symm := rfl

private lemma toPiCLE_euclidCoords (p : CRHeisenberg n) :
    toPiCLE n (euclidCoords n p) = coords n p := by ext i; exact euclidCoords_apply p i

private lemma toPiCLE_symm_coords (p : CRHeisenberg n) :
    (toPiCLE n).symm (coords n p) = euclidCoords n p := by
  ext i; exact (euclidCoords_apply p i).symm

private lemma euclidCoords_coords_symm (u : Fin (2 * n + 1) → ℝ) :
    euclidCoords n ((coords n).symm u) = (toPiCLE n).symm u := by
  ext i; rw [euclidCoords_apply, (coords n).apply_symm_apply]; rfl

private lemma coords_symm_toPiCLE (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (coords n).symm (toPiCLE n v) = (euclidCoords n).symm v := (euclidCoords_symm_apply v).symm

/-- Exact Pythagorean identity `‖euclidCoords n p‖ ^ 2 = ‖p.horiz‖ ^ 2 + p.vert ^ 2`. -/
theorem norm_euclidCoords_sq (p : CRHeisenberg n) :
    ‖euclidCoords n p‖ ^ 2 = ‖p.horiz‖ ^ 2 + p.vert ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (coordIdxEquiv n).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, euclidCoords_apply, coords_re, coords_im]
  have hu : (default : Unit) = () := rfl
  rw [hu, coords_vert, EuclideanSpace.norm_sq_eq]
  simp_rw [Complex.sq_norm, Complex.normSq_apply, ← sq, Finset.sum_add_distrib]

/-- Korányi norm bound: `koranyiNorm p ≤ 1 + ‖euclidCoords n p‖`. -/
theorem koranyiNorm_le_one_add_norm_euclidCoords (p : CRHeisenberg n) :
    koranyiNorm p ≤ 1 + ‖euclidCoords n p‖ := by
  have hsq := (norm_euclidCoords_sq p).symm
  have hh : ‖p.horiz‖ ≤ ‖euclidCoords n p‖ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg p.vert]) (norm_nonneg _)
  have hv : |p.vert| ≤ ‖euclidCoords n p‖ :=
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg ‖p.horiz‖]) (norm_nonneg _)
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  rw [show koranyiNorm p ^ 4 = (koranyiNorm p ^ 2) ^ 2 by ring,
    koranyiNorm_def, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have h4h := pow_le_pow_left₀ (norm_nonneg _) hh 4
  have h2v : p.vert ^ 2 ≤ ‖euclidCoords n p‖ ^ 2 := by
    rw [← sq_abs p.vert]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  nlinarith [sq_nonneg ‖euclidCoords n p‖, pow_nonneg (norm_nonneg (euclidCoords n p)) 3]

/-- Refined Euclidean coordinate norm bound:
`‖euclidCoords n p‖ ≤ koranyiNorm p * (1 + koranyiNorm p)`. -/
theorem norm_euclidCoords_le_koranyiNorm_mul (p : CRHeisenberg n) :
    ‖euclidCoords n p‖ ≤ koranyiNorm p * (1 + koranyiNorm p) := by
  have hK := koranyiNorm_nonneg p
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_euclidCoords_sq]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_horiz_le_koranyiNorm p) 2
  have hv : p.vert ^ 2 ≤ koranyiNorm p ^ 4 := by
    rw [← sq_abs p.vert, show koranyiNorm p ^ 4 = (koranyiNorm p ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_vert_le_sq_koranyiNorm p) 2
  nlinarith [sq_nonneg (koranyiNorm p), pow_nonneg hK 3]

/-- Euclidean coordinate norm bound: `‖euclidCoords n p‖ ≤ (1 + koranyiNorm p) ^ 2`. -/
theorem norm_euclidCoords_le_sq_one_add_koranyiNorm (p : CRHeisenberg n) :
    ‖euclidCoords n p‖ ≤ (1 + koranyiNorm p) ^ 2 :=
  (norm_euclidCoords_le_koranyiNorm_mul p).trans (by nlinarith [koranyiNorm_nonneg p])

/-- Upper comparison `1 + koranyiNorm p ≤ 2 * (1 + ‖euclidCoords n p‖)`. -/
theorem one_add_koranyiNorm_le_two_mul_one_add_norm_euclidCoords (p : CRHeisenberg n) :
    1 + koranyiNorm p ≤ 2 * (1 + ‖euclidCoords n p‖) := by
  linarith [koranyiNorm_le_one_add_norm_euclidCoords p, norm_nonneg (euclidCoords n p)]

/-- Lower comparison `1 + ‖euclidCoords n p‖ ≤ 2 * (1 + koranyiNorm p) ^ 2`. -/
theorem one_add_norm_euclidCoords_le_two_mul_sq_one_add_koranyiNorm (p : CRHeisenberg n) :
    1 + ‖euclidCoords n p‖ ≤ 2 * (1 + koranyiNorm p) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (1 + koranyiNorm p) ^ 2 := by nlinarith [koranyiNorm_nonneg p]
  linarith [norm_euclidCoords_le_sq_one_add_koranyiNorm p]

private lemma weights_crHeisenberg (i : Fin (2 * n + 1)) :
    HomogeneousGroup.weights (G := CRHeisenberg n) i =
      match (coordIdxEquiv n).symm i with | Sum.inl _ => 1 | Sum.inr () => 2 := by
  let p : CRHeisenberg n := (coords n).symm (Pi.single i 1)
  have hcd := HomogeneousGroup.coords_dilation (G := CRHeisenberg n) 2 p i
  have hpi : HomogeneousGroup.coords p i = 1 := by
    rw [hg_coords_eq, (coords n).apply_symm_apply]; simp
  rw [hpi, mul_one, homogeneousGroup_dilation_eq (by norm_num : (0 : ℝ) ≤ 2) p, hg_coords_eq] at hcd
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · have hv : coords n (dilation 2 p) (coordIdxEquiv n (Sum.inl (Sum.inl j))) =
        (2 : ℝ) ^ (1 : ℝ) := by
      rw [coords_re, dilation_horiz, PiLp.smul_apply, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← coords_re p j,
        (coords n).apply_symm_apply, Pi.single_eq_same, mul_one, Real.rpow_one]
    exact (Real.rpow_right_inj (x := (2 : ℝ)) (by norm_num) (by norm_num)).mp (hcd.symm.trans hv)
  · have hv : coords n (dilation 2 p) (coordIdxEquiv n (Sum.inl (Sum.inr j))) =
        (2 : ℝ) ^ (1 : ℝ) := by
      rw [coords_im, dilation_horiz, PiLp.smul_apply, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← coords_im p j,
        (coords n).apply_symm_apply, Pi.single_eq_same, mul_one, Real.rpow_one]
    exact (Real.rpow_right_inj (x := (2 : ℝ)) (by norm_num) (by norm_num)).mp (hcd.symm.trans hv)
  · have hv : coords n (dilation 2 p) (coordIdxEquiv n (Sum.inr ())) = (2 : ℝ) ^ (2 : ℝ) := by
      rw [coords_vert, dilation_vert, ← coords_vert p, (coords n).apply_symm_apply,
        Pi.single_eq_same, mul_one]; norm_num
    exact (Real.rpow_right_inj (x := (2 : ℝ)) (by norm_num) (by norm_num)).mp (hcd.symm.trans hv)

private lemma rawHomNorm_eq_sum (p : CRHeisenberg n) :
    HomogeneousGroup.rawHomNorm p =
      (∑ j : Fin n, |(p.horiz j).re|) + (∑ j : Fin n, |(p.horiz j).im|) + √|p.vert| := by
  rw [HomogeneousGroup.rawHomNorm_def]; simp_rw [hg_coords_eq, weights_crHeisenberg]
  change ∑ i : Fin (2 * n + 1), _ = _; rw [← (coordIdxEquiv n).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Equiv.symm_apply_apply]
  have hu : (default : Unit) = () := rfl
  simp_rw [coords_re, coords_im, hu, coords_vert, inv_one, Real.rpow_one, ← one_div,
    Real.sqrt_eq_rpow]

/-- Symmetry of inversion gives `HomogeneousGroup.homNorm p = HomogeneousGroup.rawHomNorm p`. -/
theorem homNorm_eq_rawHomNorm (p : CRHeisenberg n) :
    HomogeneousGroup.homNorm p = HomogeneousGroup.rawHomNorm p := by
  rw [HomogeneousGroup.homNorm_def, rawHomNorm_eq_sum, rawHomNorm_eq_sum]
  simp only [inv_horiz, PiLp.neg_apply, Complex.neg_re, Complex.neg_im, abs_neg, inv_vert]; ring

/-- Upper comparison `HomogeneousGroup.homNorm p ≤ (2 * n + 1 : ℝ) * koranyiNorm p`. -/
theorem homNorm_le_koranyiNorm (p : CRHeisenberg n) :
    HomogeneousGroup.homNorm p ≤ (2 * n + 1 : ℝ) * koranyiNorm p := by
  rw [homNorm_eq_rawHomNorm, rawHomNorm_eq_sum]
  have hcomp : ∀ j : Fin n, ‖p.horiz j‖ ≤ koranyiNorm p := fun j ↦ by
    have h1 : ‖p.horiz j‖ ^ 2 ≤ ‖p.horiz‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun j ↦ ‖p.horiz j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact (le_of_sq_le_sq h1 (norm_nonneg _)).trans (norm_horiz_le_koranyiNorm p)
  have hre : ∑ j : Fin n, |(p.horiz j).re| ≤ (n : ℝ) * koranyiNorm p :=
    (Finset.sum_le_sum fun j _ ↦ (Complex.abs_re_le_norm _).trans (hcomp j)).trans_eq (by simp)
  have him : ∑ j : Fin n, |(p.horiz j).im| ≤ (n : ℝ) * koranyiNorm p :=
    (Finset.sum_le_sum fun j _ ↦ (Complex.abs_im_le_norm _).trans (hcomp j)).trans_eq (by simp)
  linarith [Real.sqrt_le_iff.mpr ⟨koranyiNorm_nonneg p, abs_vert_le_sq_koranyiNorm p⟩]

/-- Lower comparison `koranyiNorm p ≤ 2 * HomogeneousGroup.homNorm p`. -/
theorem koranyiNorm_le_two_mul_homNorm (p : CRHeisenberg n) :
    koranyiNorm p ≤ 2 * HomogeneousGroup.homNorm p := by
  rw [homNorm_eq_rawHomNorm, rawHomNorm_eq_sum]
  set H := (∑ j : Fin n, |(p.horiz j).re|) + (∑ j : Fin n, |(p.horiz j).im|)
  have hH_nn : 0 ≤ H := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsum_sq : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) →
      ∑ i : Fin n, (f i) ^ 2 ≤ (∑ i : Fin n, f i) ^ 2 := fun f hf ↦ by
    suffices ∀ s : Finset (Fin n), ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 from this _
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
        nlinarith [hf a, Finset.sum_nonneg (s := s) fun i _ ↦ hf i]
  have hh_le : ‖p.horiz‖ ≤ H := by
    refine le_of_sq_le_sq ?_ hH_nn; rw [EuclideanSpace.norm_sq_eq]
    have h1 := hsum_sq (fun j ↦ |(p.horiz j).re|) (fun _ ↦ abs_nonneg _)
    have h2 := hsum_sq (fun j ↦ |(p.horiz j).im|) (fun _ ↦ abs_nonneg _)
    have hsq_eq : ∑ j : Fin n, ‖p.horiz j‖ ^ 2 =
        (∑ j : Fin n, |(p.horiz j).re| ^ 2) + ∑ j : Fin n, |(p.horiz j).im| ^ 2 := by
      simp_rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, ← sq, Finset.sum_add_distrib]
    rw [hsq_eq]; nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ abs_nonneg
      (p.horiz j).re, Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ abs_nonneg (p.horiz j).im]
  have hS_nn : 0 ≤ H + √|p.vert| := add_nonneg hH_nn (Real.sqrt_nonneg _)
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  rw [show koranyiNorm p ^ 4 = (koranyiNorm p ^ 2) ^ 2 by ring,
    koranyiNorm_def, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hh4 : ‖p.horiz‖ ^ 4 ≤ (H + √|p.vert|) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (hh_le.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) 4
  have hv2 : p.vert ^ 2 ≤ (H + √|p.vert|) ^ 4 := by
    rw [← sq_abs p.vert]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((Real.sq_sqrt (abs_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hH_nn) 2)) 2).trans_eq
      (by ring)
  nlinarith [pow_nonneg hS_nn 4]

end CoordinateNorms

/-! ### Heisenberg Schwartz Space and Tempered Distributions -/

section SchwartzAndTempered

/-- The Schwartz space $\mathcal{S}(\mathbb{H}^n)$ on `CRHeisenberg n`, realized via
`euclidCoords n`. -/
abbrev SchwartzSpace (n : ℕ) := 𝓢(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ)

/-- The space $\mathcal{S}'(\mathbb{H}^n)$ of tempered distributions on `CRHeisenberg n`. -/
abbrev TemperedDist (n : ℕ) := 𝓢'(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ)

variable {n : ℕ}

/-- Evaluation of `φ : SchwartzSpace n` at `p : CRHeisenberg n` via `euclidCoords n`. -/
noncomputable def schwartzEval (φ : SchwartzSpace n) (p : CRHeisenberg n) : ℂ :=
  φ (euclidCoords n p)

/-- Definitional unfolding of `CRHeisenberg.schwartzEval`. -/
theorem schwartzEval_def (φ : SchwartzSpace n) (p : CRHeisenberg n) :
    schwartzEval φ p = φ (euclidCoords n p) := rfl

@[simp, grind =] theorem schwartzEval_zero (p : CRHeisenberg n) :
    schwartzEval (0 : SchwartzSpace n) p = 0 := rfl

@[simp, grind =] theorem schwartzEval_add (φ ψ : SchwartzSpace n) (p : CRHeisenberg n) :
    schwartzEval (φ + ψ) p = schwartzEval φ p + schwartzEval ψ p := rfl

@[simp, grind =] theorem schwartzEval_sub (φ ψ : SchwartzSpace n) (p : CRHeisenberg n) :
    schwartzEval (φ - ψ) p = schwartzEval φ p - schwartzEval ψ p := rfl

@[simp, grind =] theorem schwartzEval_neg (φ : SchwartzSpace n) (p : CRHeisenberg n) :
    schwartzEval (-φ) p = -schwartzEval φ p := rfl

@[simp, grind =] theorem schwartzEval_smul (c : ℂ) (φ : SchwartzSpace n) (p : CRHeisenberg n) :
    schwartzEval (c • φ) p = c * schwartzEval φ p := rfl

@[grind =]
theorem schwartzEval_comp_euclidCoords_symm (φ : SchwartzSpace n)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    schwartzEval φ ((euclidCoords n).symm v) = φ v := by
  rw [schwartzEval_def, (euclidCoords n).apply_symm_apply]

@[simp]
theorem schwartzEval_coords_symm_ofLp (φ : SchwartzSpace n)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    schwartzEval φ ((coords n).symm (WithLp.ofLp v)) = φ v := by
  simpa only [euclidCoords_symm_apply] using schwartzEval_comp_euclidCoords_symm φ v

/-- `schwartzEval` is injective on `SchwartzSpace n`. -/
theorem schwartzEval_injective : Function.Injective (schwartzEval (n := n)) := by
  intro φ ψ h; ext v; have hv := congrFun h ((euclidCoords n).symm v)
  rwa [schwartzEval_comp_euclidCoords_symm, schwartzEval_comp_euclidCoords_symm] at hv

/-- Continuity of `schwartzEval φ` on `CRHeisenberg n`. -/
theorem continuous_schwartzEval (φ : SchwartzSpace n) : Continuous (schwartzEval φ) :=
  φ.continuous.comp (euclidCoords n).continuous

/-- Pointwise bound on `schwartzEval φ` by `SchwartzMap.seminorm ℂ 0 0 φ`. -/
theorem norm_schwartzEval_le_seminorm (φ : SchwartzSpace n) (p : CRHeisenberg n) :
    ‖schwartzEval φ p‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ :=
  φ.norm_le_seminorm ℂ (euclidCoords n p)

/-- Korányi polynomial-decay bound on `schwartzEval φ` via
`SchwartzMap.one_add_norm_smul_sq_rpow_mul_norm_le`. -/
theorem one_add_koranyiNorm_pow_mul_norm_schwartzEval_le (m k : ℕ) (φ : SchwartzSpace n)
    (p : CRHeisenberg n) :
    (1 + koranyiNorm p) ^ m * ‖schwartzEval φ p‖ ≤
      2 ^ (3 * m + k) *
        (Finset.Iic (m + k, 0)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ *
        (1 + ‖euclidCoords n p‖) ^ (-(k : ℝ)) := by
  set v := euclidCoords n p
  have hv_sq : 1 + ‖v‖ ≤ √2 * (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (1 - ‖v‖)]
  have hle : 1 + koranyiNorm p ≤ 4 * (1 + ‖(1 : ℝ) • v‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have h0 := (one_add_koranyiNorm_le_two_mul_one_add_norm_euclidCoords p).trans
      (mul_le_mul_of_nonneg_left hv_sq zero_le_two)
    have hsqrt : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    rw [one_smul]; nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖v‖ ^ 2) (1 / 2 : ℝ)]
  have h1K : (1 + koranyiNorm p) ^ m ≤ 4 ^ m * (1 + ‖(1 : ℝ) • v‖ ^ 2) ^ ((m : ℝ) / 2) := by
    refine (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg p]) hle m).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((1 + ‖(1 : ℝ) • v‖ ^ 2) ^ (1 / 2 : ℝ)) m,
      ← Real.rpow_mul (by positivity)]; ring_nf
  have htau := SchwartzMap.one_add_norm_smul_sq_rpow_mul_norm_le (𝕜 := ℂ) 1 m k φ v
  simp only [Nat.ceil_natCast, abs_one, max_self, one_pow, one_mul] at htau
  calc _ ≤ 4 ^ m * ((1 + ‖(1 : ℝ) • v‖ ^ 2) ^ ((m : ℝ) / 2) * ‖φ v‖) :=
        (mul_le_mul_of_nonneg_right h1K (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    _ ≤ 4 ^ m * (2 ^ (m + k) * (Finset.Iic (m + k, 0)).sup
          (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ * (1 + ‖v‖) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left htau (by positivity)
    _ = _ := by
        rw [show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 * m + (m + k) = 3 * m + k by ring]

/-- Every `schwartzEval φ` satisfies `HomogeneousGroup.IsSmoothRapidDecay` on `CRHeisenberg n`. -/
theorem isSmoothRapidDecay_schwartzEval (φ : SchwartzSpace n) :
    HomogeneousGroup.IsSmoothRapidDecay (schwartzEval φ) := by
  let L : (Fin (2 * n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    (toPiCLE n).symm.toContinuousLinearMap
  have hcomp : schwartzEval φ ∘ (coords n).symm =
      (φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) ∘ L := by
    ext u; rw [Function.comp_apply, schwartzEval_def, euclidCoords_coords_symm]; rfl
  rw [HomogeneousGroup.isSmoothRapidDecay_iff, hg_coords_symm_fun]
  refine ⟨by rw [hcomp]; exact (φ.smooth (⊤ : ℕ∞)).comp L.contDiff, fun k Lexp ↦ ?_⟩
  let m : ℕ := ⌈max 0 Lexp⌉₊
  let S := (Finset.Iic (m, k)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ
  refine ⟨(2 * (2 * n + 2 : ℝ)) ^ m * S * ‖L‖ ^ k, by positivity, fun x ↦ ?_⟩
  rw [hg_coords_eq]
  have hderiv : ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (coords n).symm) (coords n x)‖ ≤
      ‖iteratedFDeriv ℝ k (φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) (euclidCoords n x)‖ *
        ‖L‖ ^ k := by
    rw [hcomp, L.iteratedFDeriv_comp_right (φ.smooth (⊤ : ℕ∞)) (coords n x) (by simp),
      show L (coords n x) = euclidCoords n x from toPiCLE_symm_coords x]
    simpa [Finset.prod_const, Finset.card_univ] using (iteratedFDeriv ℝ k
      (φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ)
      (euclidCoords n x)).norm_compContinuousLinearMap_le (fun _ ↦ L)
  have h1x_le : 1 + HomogeneousGroup.homNorm x ≤ (2 * n + 2 : ℝ) * (1 + ‖euclidCoords n x‖) := by
    have hhn := (homNorm_le_koranyiNorm x).trans
      (mul_le_mul_of_nonneg_left (koranyiNorm_le_one_add_norm_euclidCoords x) (by positivity))
    linarith [norm_nonneg (euclidCoords n x)]
  have h1x_ge1 : 1 ≤ 1 + HomogeneousGroup.homNorm x := by
    linarith [HomogeneousGroup.homNorm_nonneg x]
  have hpow := (pow_le_pow_left₀ (by linarith) h1x_le m).trans_eq (mul_pow _ _ _)
  rw [← Real.rpow_natCast] at hpow
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (m, k)) le_rfl le_rfl φ
    (euclidCoords n x)
  have hmul : (1 + HomogeneousGroup.homNorm x) ^ (m : ℝ) *
      ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (coords n).symm) (coords n x)‖ ≤
      (2 * (2 * n + 2 : ℝ)) ^ m * S * ‖L‖ ^ k := by
    calc _ ≤ ((2 * n + 2 : ℝ) ^ m * (1 + ‖euclidCoords n x‖) ^ m) *
          (‖iteratedFDeriv ℝ k (φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ)
            (euclidCoords n x)‖ * ‖L‖ ^ k) := mul_le_mul hpow hderiv (norm_nonneg _) (by positivity)
      _ = (2 * n + 2 : ℝ) ^ m * ((1 + ‖euclidCoords n x‖) ^ m * ‖iteratedFDeriv ℝ k
            (φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) (euclidCoords n x)‖) * ‖L‖ ^ k := by ring
      _ ≤ (2 * n + 2 : ℝ) ^ m * (2 ^ m * S) * ‖L‖ ^ k := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hexp := Real.rpow_le_rpow_of_exponent_le h1x_ge1
    (neg_le_neg ((le_max_right 0 Lexp).trans (Nat.le_ceil _)))
  calc _ = (1 + HomogeneousGroup.homNorm x) ^ (-(m : ℝ)) *
          ((1 + HomogeneousGroup.homNorm x) ^ (m : ℝ) *
            ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (coords n).symm) (coords n x)‖) := by
        rw [← mul_assoc, ← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := ((mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_right hexp (by positivity))).trans_eq (mul_comm _ _)

/-- Characterization of `HomogeneousGroup.IsSmoothRapidDecay` on `CRHeisenberg n`: a function has
smooth rapid decay if and only if it arises from an element of `SchwartzSpace n`. -/
theorem isSmoothRapidDecay_iff_mem_schwartz {f : CRHeisenberg n → ℂ} :
    HomogeneousGroup.IsSmoothRapidDecay f ↔ ∃ φ : SchwartzSpace n, f = schwartzEval φ := by
  refine ⟨fun hf ↦ ?_, fun ⟨φ, hφ⟩ ↦ hφ ▸ isSmoothRapidDecay_schwartzEval φ⟩
  rw [HomogeneousGroup.isSmoothRapidDecay_iff, hg_coords_symm_fun] at hf
  let L : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] (Fin (2 * n + 1) → ℝ) :=
    (toPiCLE n).toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ := f ∘ (euclidCoords n).symm
  have hg_comp : g = (f ∘ (coords n).symm) ∘ L := by
    ext v; exact congrArg f (coords_symm_toPiCLE v).symm
  refine ⟨⟨g, by rw [hg_comp]; exact hf.1.comp L.contDiff, fun k m ↦ ?_⟩, funext fun p ↦ ?_⟩
  · obtain ⟨C₀, _, hb⟩ := hf.2 m (2 * (k : ℝ))
    refine ⟨4 ^ k * C₀ * ‖L‖ ^ m, fun v ↦ ?_⟩
    let x := (euclidCoords n).symm v
    have hv_eq : euclidCoords n x = v := (euclidCoords n).apply_symm_apply v
    have hLx : L v = coords n x := by dsimp [L]; rw [← hv_eq, toPiCLE_euclidCoords]
    have hderiv : ‖iteratedFDeriv ℝ m g v‖ ≤
        ‖iteratedFDeriv ℝ m (f ∘ (coords n).symm) (coords n x)‖ * ‖L‖ ^ m := by
      rw [hg_comp, L.iteratedFDeriv_comp_right hf.1 v (by simp), hLx]
      simpa [Finset.prod_const, Finset.card_univ] using (iteratedFDeriv ℝ m
        (f ∘ (coords n).symm) (coords n x)).norm_compContinuousLinearMap_le (fun _ ↦ L)
    have hv_le : ‖v‖ ≤ 4 * (1 + HomogeneousGroup.homNorm x) ^ 2 := by
      have h2 : 1 + koranyiNorm x ≤ 2 * (1 + HomogeneousGroup.homNorm x) := by
        linarith [koranyiNorm_le_two_mul_homNorm x, HomogeneousGroup.homNorm_nonneg x]
      exact (hv_eq ▸ norm_euclidCoords_le_sq_one_add_koranyiNorm x).trans
        ((pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg x]) h2 2).trans_eq (by ring))
    have hvk : ‖v‖ ^ k ≤ 4 ^ k * (1 + HomogeneousGroup.homNorm x) ^ (2 * k) :=
      (pow_le_pow_left₀ (norm_nonneg _) hv_le k).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm])
    have h1x_pos : 0 < 1 + HomogeneousGroup.homNorm x := by
      linarith [HomogeneousGroup.homNorm_nonneg x]
    have hcancel : (1 + HomogeneousGroup.homNorm x) ^ (2 * k) *
        (1 + HomogeneousGroup.homNorm x) ^ (-(2 * (k : ℝ))) = 1 := by
      rw [← Real.rpow_natCast (1 + HomogeneousGroup.homNorm x) (2 * k),
        ← Real.rpow_add h1x_pos, Nat.cast_mul, Nat.cast_ofNat, add_neg_cancel, Real.rpow_zero]
    have hb' := hb x; rw [hg_coords_eq] at hb'
    calc _ ≤ (4 ^ k * (1 + HomogeneousGroup.homNorm x) ^ (2 * k)) *
            (C₀ * (1 + HomogeneousGroup.homNorm x) ^ (-(2 * (k : ℝ))) * ‖L‖ ^ m) :=
          mul_le_mul hvk (hderiv.trans (mul_le_mul_of_nonneg_right hb' (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = 4 ^ k * C₀ * ‖L‖ ^ m * ((1 + HomogeneousGroup.homNorm x) ^ (2 * k) *
            (1 + HomogeneousGroup.homNorm x) ^ (-(2 * (k : ℝ)))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  · change f p = g (euclidCoords n p); simp [g]

/-- Measure-preserving transport of `HomogeneousGroup.haarMeasure (CRHeisenberg n)` integrals to
Lebesgue `volume` on `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
theorem integral_haarMeasure_eq_euclidCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : CRHeisenberg n → E) :
    ∫ p : CRHeisenberg n, f p ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), f ((euclidCoords n).symm v) := by
  let e : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
    (euclidCoords n).symm.toMeasurableEquiv
  rw [← map_euclidCoords_symm_volume n]; exact integral_map_equiv e f

/-- Every `schwartzEval φ` is Haar-integrable on `CRHeisenberg n`. -/
theorem integrable_schwartzEval (φ : SchwartzSpace n) :
    Integrable (schwartzEval φ) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  (isSmoothRapidDecay_schwartzEval φ).integrable

/-- Haar integral of `schwartzEval φ` equals the Euclidean Lebesgue integral of `φ`. -/
@[simp]
theorem integral_schwartzEval (φ : SchwartzSpace n) :
    ∫ p : CRHeisenberg n, schwartzEval φ p ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), φ v := by
  rw [integral_haarMeasure_eq_euclidCoords]
  exact integral_congr_ae (.of_forall fun v ↦ schwartzEval_comp_euclidCoords_symm φ v)

private noncomputable def mkTemperedDistOfPairing (g : CRHeisenberg n → ℂ)
    (hint : ∀ φ : SchwartzSpace n, Integrable (fun p ↦ g p * schwartzEval φ p)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (s : Finset (ℕ × ℕ)) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ φ : SchwartzSpace n,
      ‖∫ p : CRHeisenberg n, g p * schwartzEval φ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤
        K * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ) φ) :
    TemperedDist n :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (SchwartzSpace n) ℂ <|
    SchwartzMap.mkCLMtoNormedSpace
      (fun φ : SchwartzSpace n ↦
        ∫ p : CRHeisenberg n, g p * schwartzEval φ p ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (fun φ ψ ↦ by simp_rw [schwartzEval_add, mul_add]; exact integral_add (hint φ) (hint ψ))
      (fun c φ ↦ by
        simp_rw [schwartzEval_smul, show ∀ p, g p * (c * schwartzEval φ p) =
          c • (g p * schwartzEval φ p) from fun p ↦ by simp [smul_eq_mul]; ring]
        exact integral_smul c _)
      ⟨s, K, hK, hbound⟩

/-- Canonical embedding of a Haar-integrable function `g : CRHeisenberg n → ℂ` into
`TemperedDist n` via $\varphi \mapsto \int_{\mathbb{H}^n} g(p)\,\varphi(p)\,d\mu(p)$. -/
@[no_expose]
noncomputable def toTemperedDistOfIntegrable (g : CRHeisenberg n → ℂ)
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n))) : TemperedDist n :=
  mkTemperedDistOfPairing g
    (fun φ ↦ (hg.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 φ)).mono'
      (hg.aestronglyMeasurable.mul (continuous_schwartzEval φ).aestronglyMeasurable)
      (.of_forall fun p ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_schwartzEval_le_seminorm φ p) (norm_nonneg _)))
    {(0, 0)} (∫ p : CRHeisenberg n, ‖g p‖ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
    (integral_nonneg fun _ ↦ norm_nonneg _)
    fun φ ↦ by
      simp only [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply]
      calc _ ≤ ∫ p : CRHeisenberg n, ‖g p * schwartzEval φ p‖
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := norm_integral_le_integral_norm _
        _ ≤ ∫ p : CRHeisenberg n, ‖g p‖ * SchwartzMap.seminorm ℂ 0 0 φ
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hg.norm.mul_const _)
              (.of_forall fun p ↦ by
                dsimp only; rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (norm_schwartzEval_le_seminorm φ p) (norm_nonneg _))
        _ = _ := integral_mul_const _ _

@[simp]
theorem toTemperedDistOfIntegrable_apply (g : CRHeisenberg n → ℂ)
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n))) (φ : SchwartzSpace n) :
    toTemperedDistOfIntegrable g hg φ =
      ∫ p : CRHeisenberg n, g p * schwartzEval φ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  unfold toTemperedDistOfIntegrable mkTemperedDistOfPairing; rfl

private noncomputable def euclidIntegrablePower (n : ℕ) : ℕ :=
  (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1)))).integrablePower

/-- Canonical embedding of a uniformly bounded measurable function `g : CRHeisenberg n → ℂ`
(`‖g p‖ ≤ C`) into `TemperedDist n`. -/
@[no_expose]
noncomputable def toTemperedDistOfBounded (g : CRHeisenberg n → ℂ)
    (hg : AEStronglyMeasurable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) : TemperedDist n :=
  mkTemperedDistOfPairing g
    (fun φ ↦ ((integrable_schwartzEval φ).norm.const_mul C).mono'
      (hg.mul (continuous_schwartzEval φ).aestronglyMeasurable)
      (.of_forall fun p ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _)))
    (Finset.Iic (euclidIntegrablePower n, 0))
    (C * (2 ^ (euclidIntegrablePower n + 1) *
      ∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), (1 + ‖v‖) ^ (-(euclidIntegrablePower n : ℝ))))
    (mul_nonneg ((norm_nonneg (g 1)).trans (hC 1)) (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)))
    fun φ ↦ by
      set l := euclidIntegrablePower n
      set S := (Finset.Iic (l, 0)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ) φ
      have hC_nn : 0 ≤ C := (norm_nonneg (g 1)).trans (hC 1)
      have h0 : SchwartzMap.seminorm ℂ 0 0 φ ≤ S := Seminorm.le_def.1 (Finset.le_sup
        (f := schwartzSeminormFamily ℂ _ ℂ) (b := (0, 0))
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le l, le_rfl⟩))) φ
      have hl : SchwartzMap.seminorm ℂ l 0 φ ≤ S := Seminorm.le_def.1 (Finset.le_sup
        (f := schwartzSeminormFamily ℂ _ ℂ) (b := (l, 0)) (Finset.mem_Iic.mpr le_rfl)) φ
      have hvol := SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℂ volume φ 0 0
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, zero_add] at hvol
      have hint_norm : ∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), ‖φ v‖ ≤
          2 ^ (l + 1) * (∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), (1 + ‖v‖) ^ (-(l : ℝ))) * S :=
        hvol.trans (by
          change 2 ^ l * (∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), (1 + ‖v‖) ^ (-(l : ℝ))) *
              (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ l 0 φ) ≤ _
          calc _ ≤ 2 ^ l * (∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), (1 + ‖v‖) ^ (-(l : ℝ))) *
                  (2 * S) := by gcongr; linarith
            _ = _ := by rw [pow_succ]; ring)
      calc _ ≤ ∫ p : CRHeisenberg n, ‖g p * schwartzEval φ p‖
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := norm_integral_le_integral_norm _
        _ ≤ ∫ p : CRHeisenberg n, C * ‖schwartzEval φ p‖
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_schwartzEval φ).norm.const_mul C) (.of_forall fun p ↦ by
                dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _))
        _ = C * ∫ v : EuclideanSpace ℝ (Fin (2 * n + 1)), ‖φ v‖ := by
            rw [integral_const_mul, integral_haarMeasure_eq_euclidCoords]
            congr 1; exact integral_congr_ae (.of_forall fun v ↦ by
              dsimp only; rw [schwartzEval_comp_euclidCoords_symm])
        _ ≤ _ := by nlinarith

@[simp]
theorem toTemperedDistOfBounded_apply (g : CRHeisenberg n → ℂ)
    (hg : AEStronglyMeasurable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) (φ : SchwartzSpace n) :
    toTemperedDistOfBounded g hg hC φ =
      ∫ p : CRHeisenberg n, g p * schwartzEval φ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  unfold toTemperedDistOfBounded mkTemperedDistOfPairing; rfl

/-- Compatibility of `toTemperedDistOfBounded` and `toTemperedDistOfIntegrable`. -/
theorem toTemperedDistOfBounded_eq_toTemperedDistOfIntegrable (g : CRHeisenberg n → ℂ)
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) :
    toTemperedDistOfBounded g hg.aestronglyMeasurable hC = toTemperedDistOfIntegrable g hg := by
  ext φ; simp

end SchwartzAndTempered

/-! ### Group Translations, Inversion, and Carnot Dilations on `SchwartzSpace n` -/

section GroupActions
variable {n : ℕ}

private noncomputable def leftShearCLM (n : ℕ) (x : CRHeisenberg n) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ 2 * ∑ j : Fin n,
        ((x.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
          (x.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j))))
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
    (2 * koranyiNorm x) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let p : CRHeisenberg n := (euclidCoords n).symm v
      have hp_sum : 2 * ∑ j : Fin n,
          ((x.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
            (x.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j)))) =
          2 * (inner ℂ p.horiz x.horiz).im := by rw [inner_im_eq_sum]; congr 1
      rw [Real.norm_eq_abs, hp_sum, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      have hp_norm : ‖p.horiz‖ ≤ ‖v‖ := le_of_sq_le_sq (by
        have hsq := norm_euclidCoords_sq p
        rw [(euclidCoords n).apply_symm_apply v] at hsq; nlinarith [sq_nonneg p.vert])
        (norm_nonneg _)
      have him : |(inner ℂ p.horiz x.horiz).im| ≤ koranyiNorm x * ‖v‖ :=
        (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
          ((mul_le_mul hp_norm (norm_horiz_le_koranyiNorm x) (norm_nonneg _)
            (norm_nonneg _)).trans_eq (mul_comm _ _)))
      linarith

private lemma leftShearCLM_apply_euclidCoords (x p : CRHeisenberg n) :
    leftShearCLM n x (euclidCoords n p) = 2 * (inner ℂ p.horiz x.horiz).im := by
  change 2 * ∑ j : Fin n,
      ((x.horiz j).im * euclidCoords n p (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
        (x.horiz j).re * euclidCoords n p (coordIdxEquiv n (Sum.inl (Sum.inr j)))) = _
  simp only [euclidCoords_apply, coords_re, coords_im, inner_im_eq_sum]

private noncomputable def leftMulLinear (n : ℕ) (x : CRHeisenberg n) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) +
    (leftShearCLM n x).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))

private lemma coordIdxEquiv_inl_ne_last (idx : Fin n ⊕ Fin n) :
    coordIdxEquiv n (Sum.inl idx) ≠ Fin.last (2 * n) := by
  rw [← coordIdxEquiv_inr n]; exact fun he ↦ by cases (coordIdxEquiv n).injective he

private lemma leftMulLinear_apply_euclidCoords (x p : CRHeisenberg n) :
    leftMulLinear n x (euclidCoords n p) + euclidCoords n x = euclidCoords n (x * p) := by
  ext i
  simp only [leftMulLinear, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, leftShearCLM_apply_euclidCoords, euclidCoords_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coordIdxEquiv_inl_ne_last (Sum.inl j), add_comm]
  · simp [coordIdxEquiv_inl_ne_last (Sum.inr j), add_comm]
  · simp only [coordIdxEquiv_inr n, ite_true, mul_one]
    rw [← coordIdxEquiv_inr n, coords_vert, coords_vert, coords_vert, mul_vert]; ring

private lemma leftMulLinear_apply_euclidCoords_right (x p : CRHeisenberg n) :
    leftMulLinear n x⁻¹ (euclidCoords n p) + euclidCoords n x = euclidCoords n (p * x) := by
  ext i
  simp only [leftMulLinear, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, leftShearCLM_apply_euclidCoords, euclidCoords_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coordIdxEquiv_inl_ne_last (Sum.inl j)]
  · simp [coordIdxEquiv_inl_ne_last (Sum.inr j)]
  · simp only [coordIdxEquiv_inr n, ite_true, mul_one]
    rw [← coordIdxEquiv_inr n, coords_vert, coords_vert, coords_vert, mul_vert, inv_horiz,
      inner_neg_right, Complex.neg_im, ← inner_conj_symm p.horiz x.horiz, Complex.conj_im]; ring

private lemma euclidCoords_one : euclidCoords n (1 : CRHeisenberg n) = 0 := by
  ext i; rw [euclidCoords_apply, PiLp.zero_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · rw [coords_re]; simp
  · rw [coords_im]; simp
  · rw [coords_vert]; simp

private lemma leftMulLinear_inv_cancel (x : CRHeisenberg n)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    leftMulLinear n x⁻¹ (leftMulLinear n x v) = v := by
  let p := (euclidCoords n).symm v
  have h1 := leftMulLinear_apply_euclidCoords x p
  rw [(euclidCoords n).apply_symm_apply v] at h1
  have h0 : leftMulLinear n x⁻¹ (euclidCoords n x) + euclidCoords n x⁻¹ = 0 := by
    rw [leftMulLinear_apply_euclidCoords x⁻¹ x, inv_mul_cancel, euclidCoords_one]
  have h2 := leftMulLinear_apply_euclidCoords x⁻¹ (x * p)
  rw [inv_mul_cancel_left, (euclidCoords n).apply_symm_apply v, ← h1, map_add, add_assoc, h0,
    add_zero] at h2; exact h2

private lemma norm_leftMulLinear_sub_id_le (x : CRHeisenberg n) :
    ‖leftMulLinear n x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * n + 1)))‖ ≤
      2 * koranyiNorm x := by
  have hsub : leftMulLinear n x -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) =
      (leftShearCLM n x).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ)) := by
    simp [leftMulLinear]
  rw [hsub]; refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two
    (koranyiNorm_nonneg x)) fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs]
  have hnorm : ‖leftShearCLM n x‖ ≤ 2 * koranyiNorm x := by
    unfold leftShearCLM
    exact LinearMap.mkContinuous_norm_le (𝕜 := ℝ) (𝕜₂ := ℝ) _
      (mul_nonneg zero_le_two (koranyiNorm_nonneg x)) _
  exact ((leftShearCLM n x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))

private lemma norm_leftMulLinear_le (x : CRHeisenberg n) :
    ‖leftMulLinear n x‖ ≤ 2 * (1 + koranyiNorm x) := by
  have h := (norm_add_le (leftMulLinear n x - ContinuousLinearMap.id ℝ _)
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))))).trans
    (add_le_add (norm_leftMulLinear_sub_id_le x) ContinuousLinearMap.norm_id_le)
  simp only [sub_add_cancel] at h; linarith

private lemma euclidDilation_norm_le (r : ℝ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ‖WithLp.toLp 2 (fun i ↦ if i = Fin.last (2 * n) then r ^ 2 * v i else r * v i)‖ ≤
      max |r| (r ^ 2) * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; dsimp only; split_ifs
  · rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg r) (le_max_right |r| (r ^ 2)) 2) (sq_nonneg _)
  · rw [mul_pow]; nth_rw 1 [← sq_abs r]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg r) (le_max_left |r| (r ^ 2)) 2) (sq_nonneg _)

private noncomputable def euclidDilationCLM (n : ℕ) (r : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
        if i = Fin.last (2 * n) then r ^ 2 * v i else r * v i
      map_add' := fun u v ↦ by ext i; dsimp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c u ↦ by
        ext i; dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    (max |r| (r ^ 2)) (euclidDilation_norm_le r)

private lemma euclidDilationCLM_apply_euclidCoords (r : ℝ) (p : CRHeisenberg n) :
    euclidDilationCLM n r (euclidCoords n p) = euclidCoords n (dilation r p) := by
  ext i
  change (if i = Fin.last (2 * n) then r ^ 2 * euclidCoords n p i else r * euclidCoords n p i) = _
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coordIdxEquiv_inl_ne_last (Sum.inl j), Complex.real_smul]
  · simp [coordIdxEquiv_inl_ne_last (Sum.inr j), Complex.real_smul]
  · simp only [coordIdxEquiv_inr n, ite_true]
    rw [← coordIdxEquiv_inr n, euclidCoords_apply, euclidCoords_apply, coords_vert, coords_vert,
      dilation_vert]

private lemma euclidDilationCLM_inv_cancel {r : ℝ} (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    euclidDilationCLM n r⁻¹ (euclidDilationCLM n r v) = v := by
  ext i; change (if i = Fin.last (2 * n) then
      r⁻¹ ^ 2 * (if i = Fin.last (2 * n) then r ^ 2 * v i else r * v i)
    else r⁻¹ * (if i = Fin.last (2 * n) then r ^ 2 * v i else r * v i)) = v i
  split_ifs <;> field_simp [hr.ne']

private lemma norm_euclidDilationCLM_le {r : ℝ} (hr : 0 < r) :
    ‖euclidDilationCLM n r‖ ≤ max r (r ^ 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    (euclidDilation_norm_le r v).trans_eq (by rw [abs_of_pos hr])

private lemma iteratedFDeriv_affine_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] E) (b : E) {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) (v : E) :
    iteratedFDeriv ℝ m (fun u ↦ f (A u + b)) v =
      (iteratedFDeriv ℝ m f (A v + b)).compContinuousLinearMap (fun _ ↦ A) := by
  have hadd : ContDiff ℝ (⊤ : ℕ∞) (fun w : E ↦ w + b) := contDiff_id.add contDiff_const
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : E ↦ f (w + b)) := hf.comp hadd
  rw [show (fun u ↦ f (A u + b)) = (fun w ↦ f (w + b)) ∘ A from rfl,
    A.iteratedFDeriv_comp_right h1 v (by simp), iteratedFDeriv_comp_add_right]

private lemma affineComp_seminorm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A Ainv : E →L[ℝ] E) (hinv : ∀ v, Ainv (A v) = v) (b : E)
    (φ : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    ‖v‖ ^ k * ‖iteratedFDeriv ℝ m (fun u ↦ φ (A u + b)) v‖ ≤
      ‖A‖ ^ m * ‖Ainv‖ ^ k * (1 + ‖b‖) ^ k * 2 ^ k *
        (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ := by
  set w := A v + b
  have hv_norm : ‖v‖ ≤ ‖Ainv‖ * (1 + ‖b‖) * (1 + ‖w‖) := by
    calc ‖v‖ = ‖Ainv (w - b)‖ := by simp [w, hinv]
      _ ≤ ‖Ainv‖ * (‖w‖ + ‖b‖) := (Ainv.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
      _ ≤ ‖Ainv‖ * ((1 + ‖b‖) * (1 + ‖w‖)) := by gcongr; nlinarith [norm_nonneg w, norm_nonneg b]
      _ = _ := by ring
  have hvk : ‖v‖ ^ k ≤ ‖Ainv‖ ^ k * (1 + ‖b‖) ^ k * (1 + ‖w‖) ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hv_norm k).trans_eq (by rw [mul_pow, mul_pow])
  have hderiv : ‖iteratedFDeriv ℝ m (fun u ↦ φ (A u + b)) v‖ ≤
      ‖A‖ ^ m * ‖iteratedFDeriv ℝ m φ w‖ := by
    rw [iteratedFDeriv_affine_comp A b (φ.smooth (⊤ : ℕ∞)) m v]
    simpa [Finset.prod_const, Finset.card_univ, mul_comm] using
      (iteratedFDeriv ℝ m φ w).norm_compContinuousLinearMap_le (fun _ ↦ A)
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, m)) le_rfl le_rfl φ w
  calc _ ≤ (‖Ainv‖ ^ k * (1 + ‖b‖) ^ k * (1 + ‖w‖) ^ k) * (‖A‖ ^ m * ‖iteratedFDeriv ℝ m φ w‖) :=
        mul_le_mul hvk hderiv (norm_nonneg _) (by positivity)
    _ = ‖A‖ ^ m * ‖Ainv‖ ^ k * (1 + ‖b‖) ^ k * ((1 + ‖w‖) ^ k * ‖iteratedFDeriv ℝ m φ w‖) := by ring
    _ ≤ ‖A‖ ^ m * ‖Ainv‖ ^ k * (1 + ‖b‖) ^ k *
          (2 ^ k * (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ) := by gcongr
    _ = _ := by ring

private noncomputable def affineCompCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A Ainv : E →L[ℝ] E) (hinv : ∀ v, Ainv (A v) = v) (b : E) :
    𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.mkCLM (fun φ v ↦ φ (A v + b)) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun φ ↦ (φ.smooth (⊤ : ℕ∞)).comp (A.contDiff.add contDiff_const))
    fun ⟨k, m⟩ ↦ ⟨Finset.Iic (k, m), ‖A‖ ^ m * ‖Ainv‖ ^ k * (1 + ‖b‖) ^ k * 2 ^ k,
      by positivity, fun φ v ↦ by
        have hsup : (Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) φ =
            (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ := rfl
        rw [hsup]; exact affineComp_seminorm_bound A Ainv hinv b φ k m v⟩

/-- Left translation $p \mapsto \varphi(x \cdot p)$ as a continuous linear map on
`SchwartzSpace n`. -/
@[no_expose]
noncomputable def schwartzLeftTranslate (x : CRHeisenberg n) :
    SchwartzSpace n →L[ℂ] SchwartzSpace n :=
  affineCompCLM (leftMulLinear n x) (leftMulLinear n x⁻¹) (leftMulLinear_inv_cancel x)
    (euclidCoords n x)

@[simp]
theorem schwartzLeftTranslate_apply (x : CRHeisenberg n) (φ : SchwartzSpace n)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    schwartzLeftTranslate x φ v = φ (euclidCoords n (x * (euclidCoords n).symm v)) := by
  unfold schwartzLeftTranslate affineCompCLM
  change φ (leftMulLinear n x v + euclidCoords n x) = _
  have h := leftMulLinear_apply_euclidCoords x ((euclidCoords n).symm v)
  rw [(euclidCoords n).apply_symm_apply v] at h; rw [h]

@[simp, grind =]
theorem schwartzEval_schwartzLeftTranslate (x : CRHeisenberg n) (φ : SchwartzSpace n)
    (p : CRHeisenberg n) :
    schwartzEval (schwartzLeftTranslate x φ) p = schwartzEval φ (x * p) := by
  rw [schwartzEval_def, schwartzLeftTranslate_apply, (euclidCoords n).symm_apply_apply]; rfl

@[simp]
theorem schwartzLeftTranslate_one :
    schwartzLeftTranslate (1 : CRHeisenberg n) = ContinuousLinearMap.id ℂ (SchwartzSpace n) := by
  ext φ v; rw [schwartzLeftTranslate_apply, one_mul, (euclidCoords n).apply_symm_apply]; rfl

@[simp]
theorem schwartzLeftTranslate_mul (x y : CRHeisenberg n) :
    schwartzLeftTranslate (x * y) =
      (schwartzLeftTranslate y).comp (schwartzLeftTranslate x) := by
  ext φ v; simp only [ContinuousLinearMap.comp_apply, schwartzLeftTranslate_apply,
    (euclidCoords n).symm_apply_apply, mul_assoc]

/-- Explicit Schwartz seminorm bound on `schwartzLeftTranslate x φ` in terms of
`1 + koranyiNorm x`. -/
theorem seminorm_schwartzLeftTranslate_le (k m : ℕ) (x : CRHeisenberg n) (φ : SchwartzSpace n) :
    SchwartzMap.seminorm ℂ k m (schwartzLeftTranslate x φ) ≤
      (2 * (1 + koranyiNorm x)) ^ (m + 3 * k) *
        (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ := by
  have hK_nn : 0 ≤ 1 + koranyiNorm x := by linarith [koranyiNorm_nonneg x]
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun v ↦ ?_
  have hfun : (schwartzLeftTranslate x φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) =
      fun u ↦ φ (leftMulLinear n x u + euclidCoords n x) := by
    ext u; rw [schwartzLeftTranslate_apply]
    have h := leftMulLinear_apply_euclidCoords x ((euclidCoords n).symm u)
    rw [(euclidCoords n).apply_symm_apply u] at h; rw [h]
  have hbound := hfun ▸ affineComp_seminorm_bound (leftMulLinear n x) (leftMulLinear n x⁻¹)
    (leftMulLinear_inv_cancel x) (euclidCoords n x) φ k m v
  have hA := pow_le_pow_left₀ (norm_nonneg _) (norm_leftMulLinear_le x) m
  have hAinv : ‖leftMulLinear n x⁻¹‖ ^ k ≤ (2 * (1 + koranyiNorm x)) ^ k := by
    have h := norm_leftMulLinear_le x⁻¹; rw [koranyiNorm_inv] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h k
  have hb : (1 + ‖euclidCoords n x‖) ^ k ≤ 2 ^ k * (1 + koranyiNorm x) ^ (2 * k) :=
    (pow_le_pow_left₀ (by positivity)
      (one_add_norm_euclidCoords_le_two_mul_sq_one_add_koranyiNorm x) k).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm 2 k])
  refine hbound.trans ?_
  calc _ ≤ (2 * (1 + koranyiNorm x)) ^ m * (2 * (1 + koranyiNorm x)) ^ k *
          (2 ^ k * (1 + koranyiNorm x) ^ (2 * k)) * 2 ^ k *
          (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ := by gcongr
    _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, show m + 3 * k = m + k + 2 * k by ring, pow_add, pow_add,
          pow_add, pow_add]; ring

/-- Right translation $p \mapsto \varphi(p \cdot x)$ as a continuous linear map on
`SchwartzSpace n`. -/
@[no_expose]
noncomputable def schwartzRightTranslate (x : CRHeisenberg n) :
    SchwartzSpace n →L[ℂ] SchwartzSpace n :=
  affineCompCLM (leftMulLinear n x⁻¹) (leftMulLinear n x)
    (fun w ↦ by simpa using leftMulLinear_inv_cancel x⁻¹ w) (euclidCoords n x)

@[simp]
theorem schwartzRightTranslate_apply (x : CRHeisenberg n) (φ : SchwartzSpace n)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    schwartzRightTranslate x φ v = φ (euclidCoords n ((euclidCoords n).symm v * x)) := by
  unfold schwartzRightTranslate affineCompCLM
  change φ (leftMulLinear n x⁻¹ v + euclidCoords n x) = _
  have h := leftMulLinear_apply_euclidCoords_right x ((euclidCoords n).symm v)
  rw [(euclidCoords n).apply_symm_apply v] at h; rw [h]

@[simp, grind =]
theorem schwartzEval_schwartzRightTranslate (x : CRHeisenberg n) (φ : SchwartzSpace n)
    (p : CRHeisenberg n) :
    schwartzEval (schwartzRightTranslate x φ) p = schwartzEval φ (p * x) := by
  rw [schwartzEval_def, schwartzRightTranslate_apply, (euclidCoords n).symm_apply_apply]; rfl

@[simp]
theorem schwartzRightTranslate_one :
    schwartzRightTranslate (1 : CRHeisenberg n) = ContinuousLinearMap.id ℂ (SchwartzSpace n) := by
  ext φ v; rw [schwartzRightTranslate_apply, mul_one, (euclidCoords n).apply_symm_apply]; rfl

@[simp]
theorem schwartzRightTranslate_mul (x y : CRHeisenberg n) :
    schwartzRightTranslate (x * y) =
      (schwartzRightTranslate x).comp (schwartzRightTranslate y) := by
  ext φ v; simp only [ContinuousLinearMap.comp_apply, schwartzRightTranslate_apply,
    (euclidCoords n).symm_apply_apply, mul_assoc]

private noncomputable def negEuclidCLE (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) where
  toFun v := -v
  invFun v := -v
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' c v := by simp
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

/-- Group inversion $p \mapsto \varphi(p^{-1})$ as a continuous linear map on `SchwartzSpace n`. -/
@[no_expose]
noncomputable def schwartzInv : SchwartzSpace n →L[ℂ] SchwartzSpace n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negEuclidCLE n)

@[simp]
theorem schwartzInv_apply (φ : SchwartzSpace n) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (schwartzInv φ) v = φ (-v) := by unfold schwartzInv; rfl

private lemma euclidCoords_inv (p : CRHeisenberg n) :
    euclidCoords n p⁻¹ = -euclidCoords n p := by
  ext i; rw [PiLp.neg_apply, euclidCoords_apply, euclidCoords_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · rw [coords_re, coords_re, inv_horiz, PiLp.neg_apply, Complex.neg_re]
  · rw [coords_im, coords_im, inv_horiz, PiLp.neg_apply, Complex.neg_im]
  · rw [coords_vert, coords_vert, inv_vert]

@[simp, grind =]
theorem schwartzEval_schwartzInv (φ : SchwartzSpace n) (p : CRHeisenberg n) :
    schwartzEval (schwartzInv φ) p = schwartzEval φ p⁻¹ := by
  rw [schwartzEval_def, schwartzInv_apply, ← euclidCoords_inv]; rfl

@[simp]
theorem schwartzInv_schwartzInv (φ : SchwartzSpace n) :
    schwartzInv (schwartzInv φ) = φ := by
  ext v; rw [schwartzInv_apply, schwartzInv_apply, neg_neg]

/-- Inversion preserves every Schwartz seminorm identically. -/
@[simp]
theorem seminorm_schwartzInv (k m : ℕ) (φ : SchwartzSpace n) :
    SchwartzMap.seminorm ℂ k m (schwartzInv φ) = SchwartzMap.seminorm ℂ k m φ := by
  let negLIE : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    { toLinearEquiv := (negEuclidCLE n).toLinearEquiv
      norm_map' := norm_neg }
  have hle : ∀ ψ : SchwartzSpace n,
      SchwartzMap.seminorm ℂ k m (schwartzInv ψ) ≤ SchwartzMap.seminorm ℂ k m ψ := fun ψ ↦ by
    refine SchwartzMap.seminorm_le_bound ℂ k m _ (apply_nonneg _ _) fun v ↦ ?_
    have hcomp : (schwartzInv ψ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) =
        (ψ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) ∘ negLIE := by
      ext u; rw [Function.comp_apply, schwartzInv_apply]; rfl
    rw [hcomp, negLIE.norm_iteratedFDeriv_comp_right]
    simpa [negLIE, negEuclidCLE, norm_neg] using SchwartzMap.le_seminorm ℂ k m ψ (-v)
  exact le_antisymm (hle φ) (by simpa using hle (schwartzInv φ))

/-- Positive anisotropic Carnot dilation $p \mapsto \varphi(\delta_r(p))$ as a continuous linear
map on `SchwartzSpace n`. -/
@[no_expose]
noncomputable def schwartzDilation (r : ℝ) (hr : 0 < r) :
    SchwartzSpace n →L[ℂ] SchwartzSpace n :=
  affineCompCLM (euclidDilationCLM n r) (euclidDilationCLM n r⁻¹)
    (euclidDilationCLM_inv_cancel hr) 0

@[simp]
theorem schwartzDilation_apply (r : ℝ) (hr : 0 < r) (φ : SchwartzSpace n)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    schwartzDilation r hr φ v = φ (euclidCoords n (dilation r ((euclidCoords n).symm v))) := by
  unfold schwartzDilation affineCompCLM
  change φ (euclidDilationCLM n r v + 0) = _; rw [add_zero]
  have h := euclidDilationCLM_apply_euclidCoords r ((euclidCoords n).symm v)
  rw [(euclidCoords n).apply_symm_apply v] at h; rw [h]

@[simp, grind =]
theorem schwartzEval_schwartzDilation (r : ℝ) (hr : 0 < r) (φ : SchwartzSpace n)
    (p : CRHeisenberg n) :
    schwartzEval (schwartzDilation r hr φ) p = schwartzEval φ (dilation r p) := by
  rw [schwartzEval_def, schwartzDilation_apply, (euclidCoords n).symm_apply_apply]; rfl

@[simp]
theorem schwartzDilation_one :
    schwartzDilation (1 : ℝ) zero_lt_one = ContinuousLinearMap.id ℂ (SchwartzSpace n) := by
  ext φ v; rw [schwartzDilation_apply, dilation_one, MonoidHom.id_apply,
    (euclidCoords n).apply_symm_apply]; rfl

theorem schwartzDilation_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    schwartzDilation (n := n) (r * s) (mul_pos hr hs) =
      (schwartzDilation s hs).comp (schwartzDilation r hr) := by
  ext φ v; simp only [ContinuousLinearMap.comp_apply, schwartzDilation_apply,
    (euclidCoords n).symm_apply_apply, dilation_dilation]

/-- Explicit Schwartz seminorm bound on `schwartzDilation r hr φ` in terms of `r` and `r⁻¹`. -/
theorem seminorm_schwartzDilation_le (k m : ℕ) {r : ℝ} (hr : 0 < r) (φ : SchwartzSpace n) :
    SchwartzMap.seminorm ℂ k m (schwartzDilation r hr φ) ≤
      (max r (r ^ 2)) ^ m * (max r⁻¹ (r⁻¹ ^ 2)) ^ k * SchwartzMap.seminorm ℂ k m φ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun v ↦ ?_
  have hcomp : (schwartzDilation r hr φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) =
      (φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) ∘ euclidDilationCLM n r := by
    ext u; rw [Function.comp_apply, schwartzDilation_apply]
    have h := euclidDilationCLM_apply_euclidCoords r ((euclidCoords n).symm u)
    rw [(euclidCoords n).apply_symm_apply u] at h; rw [h]
  have hderiv : ‖iteratedFDeriv ℝ m (schwartzDilation r hr φ) v‖ ≤
      ‖euclidDilationCLM n r‖ ^ m * ‖iteratedFDeriv ℝ m φ (euclidDilationCLM n r v)‖ := by
    rw [hcomp, (euclidDilationCLM n r).iteratedFDeriv_comp_right (φ.smooth (⊤ : ℕ∞)) v (by simp)]
    simpa [Finset.prod_const, Finset.card_univ, mul_comm] using
      (iteratedFDeriv ℝ m φ (euclidDilationCLM n r v)).norm_compContinuousLinearMap_le
        (fun _ ↦ euclidDilationCLM n r)
  have hv_le : ‖v‖ ≤ ‖euclidDilationCLM n r⁻¹‖ * ‖euclidDilationCLM n r v‖ := by
    conv_lhs => rw [← euclidDilationCLM_inv_cancel hr v]
    exact (euclidDilationCLM n r⁻¹).le_opNorm _
  have hvk : ‖v‖ ^ k ≤ ‖euclidDilationCLM n r⁻¹‖ ^ k * ‖euclidDilationCLM n r v‖ ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hv_le k).trans_eq (mul_pow _ _ _)
  have hr_le : ‖euclidDilationCLM n r‖ ^ m ≤ (max r (r ^ 2)) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_euclidDilationCLM_le hr) m
  have hr_inv_le : ‖euclidDilationCLM n r⁻¹‖ ^ k ≤ (max r⁻¹ (r⁻¹ ^ 2)) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_euclidDilationCLM_le (inv_pos.mpr hr)) k
  have hsem := SchwartzMap.le_seminorm ℂ k m φ (euclidDilationCLM n r v)
  calc _ ≤ (‖euclidDilationCLM n r⁻¹‖ ^ k * ‖euclidDilationCLM n r v‖ ^ k) *
          (‖euclidDilationCLM n r‖ ^ m * ‖iteratedFDeriv ℝ m φ (euclidDilationCLM n r v)‖) :=
        mul_le_mul hvk hderiv (norm_nonneg _) (by positivity)
    _ = ‖euclidDilationCLM n r‖ ^ m * ‖euclidDilationCLM n r⁻¹‖ ^ k *
          (‖euclidDilationCLM n r v‖ ^ k *
            ‖iteratedFDeriv ℝ m φ (euclidDilationCLM n r v)‖) := by ring
    _ ≤ _ := by gcongr

private lemma max_self_sq_le (r : ℝ) (hr : 0 ≤ r) : max r (r ^ 2) ≤ (max 1 r) ^ 2 :=
  max_le ((le_max_right 1 r).trans (by nlinarith [le_max_left 1 r]))
    (pow_le_pow_left₀ hr (le_max_right 1 r) 2)

/-- Monotone seminorm bound on `schwartzDilation r hr φ` in terms of `max 1 r` and `max 1 r⁻¹`. -/
theorem seminorm_schwartzDilation_le' (k m : ℕ) {r : ℝ} (hr : 0 < r) (φ : SchwartzSpace n) :
    SchwartzMap.seminorm ℂ k m (schwartzDilation r hr φ) ≤
      (max 1 r) ^ (2 * m) * (max 1 r⁻¹) ^ (2 * k) * SchwartzMap.seminorm ℂ k m φ := by
  refine (seminorm_schwartzDilation_le k m hr φ).trans ?_
  have h1 : (max r (r ^ 2)) ^ m ≤ (max 1 r) ^ (2 * m) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (max_self_sq_le r hr.le) m
  have h2 : (max r⁻¹ (r⁻¹ ^ 2)) ^ k ≤ (max 1 r⁻¹) ^ (2 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (max_self_sq_le r⁻¹ (inv_pos.mpr hr).le) k
  gcongr

private lemma norm_compContinuousLinearMap_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) (A B : E →L[ℝ] E) :
    ‖M.compContinuousLinearMap (fun _ ↦ A) - M.compContinuousLinearMap (fun _ ↦ B)‖ ≤
      (m : ℝ) * max ‖A‖ ‖B‖ ^ (m - 1) * ‖A - B‖ * ‖M‖ := by
  let Φ := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m ↦ E) (fun _ : Fin m ↦ E) F
  have hdiff : Φ (fun _ ↦ A) M - Φ (fun _ ↦ B) M =
      M.compContinuousLinearMap (fun _ ↦ A) - M.compContinuousLinearMap (fun _ ↦ B) := rfl
  rw [← hdiff, ← sub_apply]
  refine ((Φ (fun _ ↦ A) - Φ (fun _ ↦ B)).le_opNorm M).trans ?_
  have hΦ_norm : ‖Φ‖ ≤ 1 := ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun f ↦ by
    rw [one_mul]; exact ContinuousMultilinearMap.norm_compContinuousLinearMapL_le F f
  have hΦ_lip := Φ.norm_image_sub_le (fun _ ↦ A) (fun _ ↦ B)
  simp only [Fintype.card_fin] at hΦ_lip
  have hmax : max ‖(fun _ : Fin m ↦ A)‖ ‖(fun _ : Fin m ↦ B)‖ ≤ max ‖A‖ ‖B‖ :=
    max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ le_max_left _ _)
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ le_max_right _ _)
  have hsub : ‖(fun _ : Fin m ↦ A) - (fun _ : Fin m ↦ B)‖ ≤ ‖A - B‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ by simp
  refine mul_le_mul_of_nonneg_right (hΦ_lip.trans ?_) (norm_nonneg M)
  calc _ ≤ 1 * (m : ℝ) * max ‖A‖ ‖B‖ ^ (m - 1) * ‖A - B‖ := by gcongr
    _ = _ := by ring

private lemma schwartzLeftTranslate_sub_seminorm_le (ψ : SchwartzSpace n) (k m : ℕ)
    {γ : CRHeisenberg n} (hγ : koranyiNorm γ ≤ 1 / 4) :
    SchwartzMap.seminorm ℂ k m (schwartzLeftTranslate γ ψ - ψ) ≤
      (2 ^ (m + 2 * k + 3) + (m : ℝ) * 2 ^ (m + 1)) *
        ((Finset.Iic (k + 1, m + 1)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) ψ) *
        koranyiNorm γ := by
  let E := EuclideanSpace ℝ (Fin (2 * n + 1))
  let S := (Finset.Iic (k + 1, m + 1)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) ψ
  have hγ_nn : 0 ≤ koranyiNorm γ := koranyiNorm_nonneg γ
  have hA_sub : ‖leftMulLinear n γ - ContinuousLinearMap.id ℝ E‖ ≤ 2 * koranyiNorm γ :=
    norm_leftMulLinear_sub_id_le γ
  have hA_norm : ‖leftMulLinear n γ‖ ≤ 2 := by
    have h := (norm_add_le (leftMulLinear n γ - ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.id ℝ E)).trans (add_le_add hA_sub ContinuousLinearMap.norm_id_le)
    rw [sub_add_cancel] at h; linarith
  have hb_norm : ‖euclidCoords n γ‖ ≤ 2 * koranyiNorm γ := by
    have h1 := norm_euclidCoords_le_koranyiNorm_mul γ; nlinarith
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun v ↦ ?_
  set w := leftMulLinear n γ v + euclidCoords n γ
  have hwv : ‖w - v‖ ≤ 2 * koranyiNorm γ * (1 + ‖v‖) := by
    have hsub : w - v = (leftMulLinear n γ - ContinuousLinearMap.id ℝ E) v + euclidCoords n γ := by
      dsimp only [w]; rw [sub_apply, ContinuousLinearMap.id_apply]; abel
    rw [hsub]
    calc _ ≤ ‖leftMulLinear n γ - ContinuousLinearMap.id ℝ E‖ * ‖v‖ + ‖euclidCoords n γ‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((leftMulLinear n γ - ContinuousLinearMap.id ℝ E).le_opNorm v) le_rfl)
      _ ≤ 2 * koranyiNorm γ * ‖v‖ + 2 * koranyiNorm γ := by gcongr
      _ = 2 * koranyiNorm γ * (1 + ‖v‖) := by ring
  have hcomp : (schwartzLeftTranslate γ ψ : E → ℂ) =
      fun u ↦ ψ (leftMulLinear n γ u + euclidCoords n γ) := by
    ext u; rw [schwartzLeftTranslate_apply]
    have h := leftMulLinear_apply_euclidCoords γ ((euclidCoords n).symm u)
    rw [(euclidCoords n).apply_symm_apply u] at h; rw [h]
  have hD_diff : iteratedFDeriv ℝ m (⇑(schwartzLeftTranslate γ ψ - ψ)) v =
      ((iteratedFDeriv ℝ m ψ w - iteratedFDeriv ℝ m ψ v).compContinuousLinearMap
        (fun _ ↦ leftMulLinear n γ)) +
      ((iteratedFDeriv ℝ m ψ v).compContinuousLinearMap (fun _ ↦ leftMulLinear n γ) -
        (iteratedFDeriv ℝ m ψ v).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.id ℝ E)) := by
    have hfsub : (⇑(schwartzLeftTranslate γ ψ - ψ) : E → ℂ) =
        ⇑(schwartzLeftTranslate γ ψ) - ⇑ψ := rfl
    rw [hfsub, iteratedFDeriv_sub_apply
        (((schwartzLeftTranslate γ ψ).smooth (⊤ : ℕ∞)).contDiffAt.of_le (mod_cast le_top))
        ((ψ.smooth (⊤ : ℕ∞)).contDiffAt.of_le (mod_cast le_top)),
      hcomp, iteratedFDeriv_affine_comp (leftMulLinear n γ) (euclidCoords n γ)
        (ψ.smooth (⊤ : ℕ∞)) m v]
    have hid : (iteratedFDeriv ℝ m ψ v).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.id ℝ E) = iteratedFDeriv ℝ m ψ v := by ext u; simp
    have hsub_cm : (iteratedFDeriv ℝ m ψ w - iteratedFDeriv ℝ m ψ v).compContinuousLinearMap
        (fun _ ↦ leftMulLinear n γ) =
        (iteratedFDeriv ℝ m ψ w).compContinuousLinearMap (fun _ ↦ leftMulLinear n γ) -
        (iteratedFDeriv ℝ m ψ v).compContinuousLinearMap (fun _ ↦ leftMulLinear n γ) := by
      ext u; simp
    change ((iteratedFDeriv ℝ m ψ w).compContinuousLinearMap (fun _ ↦ leftMulLinear n γ)) -
      iteratedFDeriv ℝ m ψ v = _
    conv_lhs => rw [← hid]
    rw [hsub_cm]; abel
  have hM_bound : ∀ u ∈ segment ℝ v w,
      ‖fderiv ℝ (iteratedFDeriv ℝ m ψ) u‖ ≤ 2 ^ (2 * k + 2) * S / (1 + ‖v‖) ^ (k + 1) :=
    fun u hu ↦ by
      rw [norm_fderiv_iteratedFDeriv]
      have huv_le : ‖w - v‖ ≤ (1 / 2 : ℝ) * (1 + ‖v‖) :=
        hwv.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h1v_le : 1 + ‖v‖ ≤ 2 * (1 + ‖u‖) := by
        have htri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
          calc ‖v‖ = ‖u - (u - v)‖ := by abel_nf
            _ ≤ ‖u‖ + ‖u - v‖ := norm_sub_le _ _
        linarith [norm_sub_le_of_mem_segment hu]
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ ‖iteratedFDeriv ℝ (m + 1) ψ u‖ * (2 * (1 + ‖u‖)) ^ (k + 1) := by gcongr
        _ = 2 ^ (k + 1) * ((1 + ‖u‖) ^ (k + 1) * ‖iteratedFDeriv ℝ (m + 1) ψ u‖) := by
            rw [mul_pow]; ring
        _ ≤ 2 ^ (k + 1) * (2 ^ (k + 1) * S) := mul_le_mul_of_nonneg_left
            (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + 1, m + 1)) le_rfl
              le_rfl ψ u) (by positivity)
        _ = 2 ^ (2 * k + 2) * S := by
            rw [← mul_assoc, ← pow_add, show k + 1 + (k + 1) = 2 * k + 2 by ring]
  have hmvt : ‖iteratedFDeriv ℝ m ψ w - iteratedFDeriv ℝ m ψ v‖ ≤
      (2 ^ (2 * k + 2) * S / (1 + ‖v‖) ^ (k + 1)) * ‖w - v‖ :=
    (convex_segment v w).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ (ψ.smooth (⊤ : ℕ∞)).differentiable_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top m) u)
      hM_bound (left_mem_segment ℝ v w) (right_mem_segment ℝ v w)
  have hpiece1 : ‖v‖ ^ k * ‖((iteratedFDeriv ℝ m ψ w -
      iteratedFDeriv ℝ m ψ v).compContinuousLinearMap (fun _ ↦ leftMulLinear n γ))‖ ≤
      2 ^ (m + 2 * k + 3) * S * koranyiNorm γ := by
    have hnorm1 : ‖((iteratedFDeriv ℝ m ψ w -
        iteratedFDeriv ℝ m ψ v).compContinuousLinearMap (fun _ ↦ leftMulLinear n γ))‖ ≤
        ‖iteratedFDeriv ℝ m ψ w - iteratedFDeriv ℝ m ψ v‖ * ‖leftMulLinear n γ‖ ^ m := by
      have h := (iteratedFDeriv ℝ m ψ w -
        iteratedFDeriv ℝ m ψ v).norm_compContinuousLinearMap_le (fun _ ↦ leftMulLinear n γ)
      simpa [Finset.prod_const, Finset.card_univ] using h
    have hvk : ‖v‖ ^ k ≤ (1 + ‖v‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg v]) k
    have h1v_pos : 0 < 1 + ‖v‖ := by positivity
    calc _ ≤ (1 + ‖v‖) ^ k * (‖iteratedFDeriv ℝ m ψ w - iteratedFDeriv ℝ m ψ v‖ *
            ‖leftMulLinear n γ‖ ^ m) := mul_le_mul hvk hnorm1 (norm_nonneg _) (by positivity)
      _ ≤ (1 + ‖v‖) ^ k * (((2 ^ (2 * k + 2) * S / (1 + ‖v‖) ^ (k + 1)) *
            (2 * koranyiNorm γ * (1 + ‖v‖))) * 2 ^ m) := by
          gcongr; exact hmvt.trans (mul_le_mul_of_nonneg_left hwv (by positivity))
      _ = 2 ^ (m + 2 * k + 3) * S * koranyiNorm γ := by
          have hpow2 : (2 : ℝ) ^ (m + 2 * k + 3) = 2 ^ (2 * k + 2) * 2 * 2 ^ m := by
            rw [show m + 2 * k + 3 = (2 * k + 2) + 1 + m by ring, pow_add, pow_add, pow_one]
          rw [hpow2]; field_simp [h1v_pos.ne']; ring
  have hpiece2 : ‖v‖ ^ k * ‖(iteratedFDeriv ℝ m ψ v).compContinuousLinearMap
      (fun _ ↦ leftMulLinear n γ) - (iteratedFDeriv ℝ m ψ v).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.id ℝ E)‖ ≤ (m : ℝ) * 2 ^ (m + 1) * S * koranyiNorm γ := by
    have hcm := norm_compContinuousLinearMap_sub_le (iteratedFDeriv ℝ m ψ v)
      (leftMulLinear n γ) (ContinuousLinearMap.id ℝ E)
    have hmax : max ‖leftMulLinear n γ‖ ‖ContinuousLinearMap.id ℝ E‖ ≤ 2 :=
      max_le hA_norm (ContinuousLinearMap.norm_id_le.trans (by norm_num))
    have hm1 : max ‖leftMulLinear n γ‖ ‖ContinuousLinearMap.id ℝ E‖ ^ (m - 1) ≤ 2 ^ m :=
      (pow_le_pow_left₀ (by positivity) hmax (m - 1)).trans
        (pow_le_pow_right₀ one_le_two (by omega))
    have hsem_v : ‖v‖ ^ k * ‖iteratedFDeriv ℝ m ψ v‖ ≤ S :=
      (SchwartzMap.le_seminorm ℂ k m ψ v).trans (Seminorm.le_def.1 (Finset.le_sup
        (f := fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2) (b := (k, m))
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.le_succ k, Nat.le_succ m⟩))) ψ)
    calc _ ≤ ‖v‖ ^ k * ((m : ℝ) * max ‖leftMulLinear n γ‖ ‖ContinuousLinearMap.id ℝ E‖ ^ (m - 1) *
            ‖leftMulLinear n γ - ContinuousLinearMap.id ℝ E‖ * ‖iteratedFDeriv ℝ m ψ v‖) :=
          mul_le_mul_of_nonneg_left hcm (by positivity)
      _ ≤ ‖v‖ ^ k * ((m : ℝ) * 2 ^ m * (2 * koranyiNorm γ) * ‖iteratedFDeriv ℝ m ψ v‖) := by gcongr
      _ = (m : ℝ) * 2 ^ (m + 1) * (‖v‖ ^ k * ‖iteratedFDeriv ℝ m ψ v‖) * koranyiNorm γ := by
          rw [pow_succ]; ring
      _ ≤ _ := by gcongr
  rw [hD_diff]
  calc _ ≤ ‖v‖ ^ k * ‖((iteratedFDeriv ℝ m ψ w -
          iteratedFDeriv ℝ m ψ v).compContinuousLinearMap (fun _ ↦ leftMulLinear n γ))‖ +
        ‖v‖ ^ k * ‖(iteratedFDeriv ℝ m ψ v).compContinuousLinearMap
          (fun _ ↦ leftMulLinear n γ) - (iteratedFDeriv ℝ m ψ v).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.id ℝ E)‖ :=
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq (mul_add _ _ _)
    _ ≤ 2 ^ (m + 2 * k + 3) * S * koranyiNorm γ +
          (m : ℝ) * 2 ^ (m + 1) * S * koranyiNorm γ := add_le_add hpiece1 hpiece2
    _ = _ := by ring

private lemma tendsto_schwartzLeftTranslate_one (ψ : SchwartzSpace n) :
    Tendsto (fun γ : CRHeisenberg n ↦ schwartzLeftTranslate γ ψ)
      (𝓝 (1 : CRHeisenberg n)) (𝓝 ψ) := by
  rw [(schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ).tendsto_nhds]
  rintro ⟨k, m⟩ ε hε
  let C₁ : ℝ := (2 ^ (m + 2 * k + 3) + (m : ℝ) * 2 ^ (m + 1)) *
    ((Finset.Iic (k + 1, m + 1)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) ψ)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (by positivity) (apply_nonneg _ _)
  have hC₁_pos : 0 < C₁ + 1 := by linarith
  have h4_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have hε_pos : 0 < ε / (C₁ + 1) := div_pos hε hC₁_pos
  filter_upwards [Metric.ball_mem_nhds (1 : CRHeisenberg n) (lt_min h4_pos hε_pos)] with γ hγ
  rw [Metric.mem_ball, dist_one_right] at hγ
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  refine (schwartzLeftTranslate_sub_seminorm_le ψ k m
    (hγ.le.trans (min_le_left _ _))).trans_lt ?_
  change C₁ * koranyiNorm γ < ε
  calc C₁ * koranyiNorm γ
    _ ≤ (C₁ + 1) * koranyiNorm γ := by nlinarith [koranyiNorm_nonneg γ]
    _ < (C₁ + 1) * (ε / (C₁ + 1)) := by
        gcongr; exact hγ.trans_le (min_le_right (1 / 4) (ε / (C₁ + 1)))
    _ = ε := mul_div_cancel₀ ε hC₁_pos.ne'

/-- Left translation $x \mapsto \mathrm{schwartzLeftTranslate}\,x\,\psi$ is continuous into
`SchwartzSpace n`. -/
theorem continuous_schwartzLeftTranslate (ψ : SchwartzSpace n) :
    Continuous (fun x : CRHeisenberg n ↦ schwartzLeftTranslate x ψ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hfact : (fun x : CRHeisenberg n ↦ schwartzLeftTranslate x ψ) =
      fun x ↦ schwartzLeftTranslate (x₀⁻¹ * x) (schwartzLeftTranslate x₀ ψ) := by
    ext x v; simp only [schwartzLeftTranslate_apply, (euclidCoords n).symm_apply_apply]
    rw [← mul_assoc, mul_inv_cancel_left]
  have htend : Tendsto (fun x : CRHeisenberg n ↦ x₀⁻¹ * x) (𝓝 x₀) (𝓝 (1 : CRHeisenberg n)) := by
    simpa [inv_mul_cancel] using (continuous_const_mul x₀⁻¹).tendsto x₀
  have hcomp : Tendsto (fun x : CRHeisenberg n ↦ schwartzLeftTranslate (x₀⁻¹ * x)
      (schwartzLeftTranslate x₀ ψ)) (𝓝 x₀) (𝓝 (schwartzLeftTranslate x₀ ψ)) :=
    (tendsto_schwartzLeftTranslate_one (schwartzLeftTranslate x₀ ψ)).comp htend
  rw [ContinuousAt, hfact]; exact hcomp

end GroupActions

/-! ### Dilated Convolution Kernel and Distributional Convolution -/

section ConvolutionKernel
variable {n : ℕ}

/-- The dilated convolution test kernel $y \mapsto r^{-Q} \varphi(\delta_{r^{-1}}(y^{-1} x))$ in
`SchwartzSpace n`. -/
noncomputable def schwartzConvKernel (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) : SchwartzSpace n :=
  ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) •
    schwartzLeftTranslate x⁻¹ (schwartzInv (schwartzDilation r⁻¹ (inv_pos.mpr hr) φ))

/-- Definitional unfolding of `CRHeisenberg.schwartzConvKernel`. -/
theorem schwartzConvKernel_def (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    schwartzConvKernel φ hr x = ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) •
      schwartzLeftTranslate x⁻¹ (schwartzInv (schwartzDilation r⁻¹ (inv_pos.mpr hr) φ)) :=
  rfl

@[simp, grind =]
theorem schwartzEval_schwartzConvKernel (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x y : CRHeisenberg n) :
    schwartzEval (schwartzConvKernel φ hr x) y =
      ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * schwartzEval φ (dilation r⁻¹ (y⁻¹ * x)) := by
  rw [schwartzConvKernel_def]; simp [mul_inv_rev]

@[simp]
theorem schwartzConvKernel_apply (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    schwartzConvKernel φ hr x v =
      ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
        φ (euclidCoords n (dilation r⁻¹ (((euclidCoords n).symm v)⁻¹ * x))) := by
  have h := schwartzEval_schwartzConvKernel φ hr x ((euclidCoords n).symm v)
  rwa [schwartzEval_comp_euclidCoords_symm, schwartzEval_def] at h

@[simp] theorem schwartzConvKernel_zero {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    schwartzConvKernel (0 : SchwartzSpace n) hr x = 0 := by simp [schwartzConvKernel_def]

theorem schwartzConvKernel_add (φ ψ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) :
    schwartzConvKernel (φ + ψ) hr x =
      schwartzConvKernel φ hr x + schwartzConvKernel ψ hr x := by
  simp [schwartzConvKernel_def, smul_add]

theorem schwartzConvKernel_smul (c : ℂ) (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) :
    schwartzConvKernel (c • φ) hr x = c • schwartzConvKernel φ hr x := by
  rw [schwartzConvKernel_def, schwartzConvKernel_def, map_smul, map_smul, map_smul, smul_comm]

/-- Continuity of `x ↦ schwartzConvKernel φ hr x` into `SchwartzSpace n`. -/
theorem continuous_schwartzConvKernel (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) :
    Continuous (schwartzConvKernel φ hr) := by
  have hfn : schwartzConvKernel φ hr = fun x ↦ ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) •
      schwartzLeftTranslate x⁻¹ (schwartzInv (schwartzDilation r⁻¹ (inv_pos.mpr hr) φ)) :=
    funext fun x ↦ schwartzConvKernel_def φ hr x
  rw [hfn]
  exact ((continuous_schwartzLeftTranslate _).comp continuous_inv).const_smul
    ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ)

/-- Left-translation equivariance of `schwartzConvKernel`. -/
theorem schwartzConvKernel_translate_left (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (g x : CRHeisenberg n) :
    schwartzConvKernel φ hr (g * x) =
      schwartzLeftTranslate g⁻¹ (schwartzConvKernel φ hr x) := by
  apply schwartzEval_injective; ext y; simp [mul_assoc]

/-- Left-translation invariance of `schwartzConvKernel` paired with `schwartzLeftTranslate g`. -/
theorem schwartzLeftTranslate_schwartzConvKernel (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (g x : CRHeisenberg n) :
    schwartzLeftTranslate g (schwartzConvKernel φ hr (g * x)) = schwartzConvKernel φ hr x := by
  rw [schwartzConvKernel_translate_left, ← ContinuousLinearMap.comp_apply,
    ← schwartzLeftTranslate_mul, inv_mul_cancel, schwartzLeftTranslate_one,
    ContinuousLinearMap.id_apply]

/-- Anisotropic Carnot dilation scaling of `schwartzConvKernel`. -/
theorem schwartzConvKernel_dilation (φ : SchwartzSpace n) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (x : CRHeisenberg n) :
    schwartzConvKernel φ (mul_pos ha hr) (dilation a x) =
      ((a ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) •
        schwartzDilation a⁻¹ (inv_pos.mpr ha) (schwartzConvKernel φ hr x) := by
  apply schwartzEval_injective; ext y
  simp only [schwartzEval_schwartzConvKernel, schwartzEval_smul, schwartzEval_schwartzDilation]
  have hdil : dilation (a * r)⁻¹ (y⁻¹ * dilation a x) =
      dilation r⁻¹ ((dilation a⁻¹ y)⁻¹ * x) := by
    rw [mul_inv_rev, ← dilation_dilation, map_mul, map_inv, dilation_dilation,
      inv_mul_cancel₀ ha.ne', dilation_one, MonoidHom.id_apply]
  have hpow : (a * r) ^ (-(homogDim n : ℝ)) =
      a ^ (-(homogDim n : ℝ)) * r ^ (-(homogDim n : ℝ)) := Real.mul_rpow ha.le hr.le
  rw [hdil, hpow, Complex.ofReal_mul, mul_assoc]

/-- Explicit Schwartz seminorm bound on `schwartzConvKernel φ hr x` in terms of `r`, `r⁻¹`,
`1 + koranyiNorm x`, and a finite supremum of Schwartz seminorms of `φ`. -/
theorem seminorm_schwartzConvKernel_le (k m : ℕ) (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) :
    SchwartzMap.seminorm ℂ k m (schwartzConvKernel φ hr x) ≤
      r ^ (-(homogDim n : ℝ)) * (2 * (1 + koranyiNorm x)) ^ (m + 3 * k) *
        (max 1 r⁻¹) ^ (2 * m) * (max 1 r) ^ (2 * k) *
        (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ := by
  rw [schwartzConvKernel_def, map_smul_eq_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hleft := seminorm_schwartzLeftTranslate_le k m x⁻¹
    (schwartzInv (schwartzDilation r⁻¹ (inv_pos.mpr hr) φ))
  rw [koranyiNorm_inv] at hleft
  have hsup : (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2)
      (schwartzInv (schwartzDilation r⁻¹ (inv_pos.mpr hr) φ)) ≤
      (max 1 r⁻¹) ^ (2 * m) * (max 1 r) ^ (2 * k) *
        (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
    rw [Finset.mem_Iic, Prod.mk_le_mk] at hp; rw [seminorm_schwartzInv]
    have hdil := seminorm_schwartzDilation_le' p.1 p.2 (inv_pos.mpr hr) φ
    rw [inv_inv] at hdil
    have h1 := pow_le_pow_right₀ (le_max_left 1 r⁻¹) (show 2 * p.2 ≤ 2 * m by omega)
    have h2 := pow_le_pow_right₀ (le_max_left 1 r) (show 2 * p.1 ≤ 2 * k by omega)
    have h3 : SchwartzMap.seminorm ℂ p.1 p.2 φ ≤
        (Finset.Iic (k, m)).sup (fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ :=
      Seminorm.le_def.1 (Finset.le_sup (f := fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2)
        (Finset.mem_Iic.mpr hp)) φ
    exact hdil.trans (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (apply_nonneg _ _) (by positivity))
  have hK_nn : 0 ≤ 2 * (1 + koranyiNorm x) := by linarith [koranyiNorm_nonneg x]
  calc _ ≤ r ^ (-(homogDim n : ℝ)) * ((2 * (1 + koranyiNorm x)) ^ (m + 3 * k) *
          (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2)
            (schwartzInv (schwartzDilation r⁻¹ (inv_pos.mpr hr) φ))) := by gcongr
    _ ≤ r ^ (-(homogDim n : ℝ)) * ((2 * (1 + koranyiNorm x)) ^ (m + 3 * k) *
          ((max 1 r⁻¹) ^ (2 * m) * (max 1 r) ^ (2 * k) *
            (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) φ)) := by gcongr
    _ = _ := by ring

/-- The dilated convolution $(f * \varphi_r)(x) = \langle f,\, y \mapsto r^{-Q}
\varphi(\delta_{r^{-1}}(y^{-1} x)) \rangle$ of a tempered distribution `f : TemperedDist n` with
a Schwartz function `φ : SchwartzSpace n`. -/
noncomputable def distConv (f : TemperedDist n) (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) : ℂ :=
  f (schwartzConvKernel φ hr x)

/-- Definitional unfolding of `CRHeisenberg.distConv`. -/
theorem distConv_def (f : TemperedDist n) (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) :
    distConv f φ hr x = f (schwartzConvKernel φ hr x) := rfl

@[simp] theorem distConv_zero (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    distConv (0 : TemperedDist n) φ hr x = 0 := rfl

@[simp] theorem distConv_add (f₁ f₂ : TemperedDist n) (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) :
    distConv (f₁ + f₂) φ hr x = distConv f₁ φ hr x + distConv f₂ φ hr x := rfl

@[simp] theorem distConv_smul (c : ℂ) (f : TemperedDist n) (φ : SchwartzSpace n)
    {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    distConv (c • f) φ hr x = c * distConv f φ hr x := rfl

/-- Additivity of `distConv` in the Schwartz test function argument. -/
theorem distConv_add_right (f : TemperedDist n) (φ ψ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) :
    distConv f (φ + ψ) hr x = distConv f φ hr x + distConv f ψ hr x := by
  simp [distConv_def, schwartzConvKernel_add]

/-- Complex scalar homogeneity of `distConv` in the Schwartz test function argument. -/
theorem distConv_smul_right (f : TemperedDist n) (c : ℂ) (φ : SchwartzSpace n)
    {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    distConv f (c • φ) hr x = c * distConv f φ hr x := by
  simp [distConv_def, schwartzConvKernel_smul]

/-- Continuity of `x ↦ distConv f φ hr x` on `CRHeisenberg n`. -/
theorem continuous_distConv (f : TemperedDist n) (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) :
    Continuous (distConv f φ hr) :=
  f.continuous.comp (continuous_schwartzConvKernel φ hr)

/-- Distributional convolution of `toTemperedDistOfIntegrable g hg` equals the Haar convolution
integral against the dilated kernel. -/
theorem distConv_toTemperedDistOfIntegrable (g : CRHeisenberg n → ℂ)
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    distConv (toTemperedDistOfIntegrable g hg) φ hr x =
      ∫ y : CRHeisenberg n, g y *
        (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * schwartzEval φ (dilation r⁻¹ (y⁻¹ * x)))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  simp [distConv_def]

/-- Distributional convolution of `toTemperedDistOfBounded g hg hC` equals the Haar convolution
integral against the dilated kernel. -/
theorem distConv_toTemperedDistOfBounded (g : CRHeisenberg n → ℂ)
    (hg : AEStronglyMeasurable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r)
    (x : CRHeisenberg n) :
    distConv (toTemperedDistOfBounded g hg hC) φ hr x =
      ∫ y : CRHeisenberg n, g y *
        (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * schwartzEval φ (dilation r⁻¹ (y⁻¹ * x)))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  simp [distConv_def]

end ConvolutionKernel

end CRHeisenberg
