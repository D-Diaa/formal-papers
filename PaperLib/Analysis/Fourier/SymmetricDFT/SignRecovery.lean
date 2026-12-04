module

public import PaperLib.Analysis.Fourier.SymmetricDFT.MirrorSymmetry

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbative Amplitude Sign-Recovery Criterion for Phase-Known Spectral Estimates

When a discrete Fourier coefficient $\hat{f}_k \in \mathbb{C}$ is known to lie on a known
unit-phase ray $e^{i \beta_k} \mathbb{R}$, its sign $\mathrm{sgn}(\hat{f}_k / e^{i \beta_k}) \in
\{-1, +1\}$ cannot be observed directly from the amplitude $|\hat{f}_k|$ alone. Under the
amplitude-comparison discriminant method, adding a coherent
reference mode $\frac{3}{2} \tilde{a}_k e^{i \beta_k} \boldsymbol{e}^k$ in the time domain—where
$(\boldsymbol{e}^k)_p = \frac{1}{\sqrt{N}} e^{2\pi i k p / N}$ so that
$F_N \boldsymbol{e}^k = \boldsymbol{\delta}^k$—shifts the $k$-th spectral entry to
$\hat{g}^k_k = \hat{f}_k + \frac{3}{2} \tilde{a}_k e^{i \beta_k}$ while leaving all other
entries $\hat{g}^k_j$ ($j \ne k$) unchanged.

This module proves:
1. **Orthonormal Fourier reference mode (`PaperLib.SymmetricDFT.fourierBasisMode1D`)**:
   the normalized mode $(e^k)_p = N^{-1/2} \exp(2\pi i k p / N)$ satisfies
   `unitaryDFT1D N *ᵥ fourierBasisMode1D N k = Pi.single k 1`, together with its 2D tensor
   counterpart `fourierBasisMode2D` satisfying
   `unitaryDFT2D nr nc *ᵥ fourierBasisMode2D nr nc k = Pi.single k 1`.
2. **Exact sign-discriminant equivalence (`PaperLib.SymmetricDFT.abs_add_ge_abs_iff_nonneg`,
   `PaperLib.SymmetricDFT.norm_rayShift_ge_iff_nonneg`)**:
   for $c = r e^{i \beta}$ with $r \in \mathbb{R}$ and any reference weight $w \ge |r| / 2$ (in
   particular $w = \frac{3}{2} |r|$ or any perturbation $w > |r|/2$),
   $|c + w e^{i \beta}| \ge |c| \iff r \ge 0$ (strict when $r \ne 0$ and $w > 0$). Moreover,
   when $w = \frac{3}{2} a$ with $a \approx |r|$, exact boundary conditions quantify how much
   amplitude-estimation error $\varepsilon_1 = |a - |r||$ and comparison-measurement error
   $\varepsilon_2 = |\tilde{d} - |c + \frac{3}{2} a e^{i \beta}||$ can be tolerated while still
   deciding $\mathrm{sgn}(r)$ faithfully via $\tilde{d} \ge a$.
3. **Full sign-recovery theorems (`PaperLib.SymmetricDFT.unitaryDFT1D_signRecovery` and
   `PaperLib.SymmetricDFT.unitaryDFT2D_signRecovery`)**:
   both exact ($w = \frac{3}{2} |\hat{f}_k|$) and noise-tolerant versions for 1D and 2D
   mirror-symmetric real signals under `Matrix.unitaryDFT1D` and `Matrix.unitaryDFT2D`.
4. **Sharpness counterexamples**: demonstrating that $w < |r|/2$ (and specifically missing the
   imaginary factor $i$ in the phase shift $e^{\beta_k}$ vs $e^{i\beta_k}$) invalidates the sign
   discriminant.

## Main definitions

- `PaperLib.SymmetricDFT.fourierBasisMode1D`, `PaperLib.SymmetricDFT.fourierBasisMode2D`
- `PaperLib.SymmetricDFT.signPerturbedSignal1D`, `PaperLib.SymmetricDFT.signPerturbedSignal2D`

## Main results

- `PaperLib.SymmetricDFT.unitaryDFT1D_mulVec_fourierBasisMode1D`,
  `PaperLib.SymmetricDFT.unitaryDFT2D_mulVec_fourierBasisMode2D`
- `PaperLib.SymmetricDFT.norm_rayShift_ge_iff_nonneg`,
  `PaperLib.SymmetricDFT.abs_add_three_halves_gap`
- `PaperLib.SymmetricDFT.signRecovery_exact_of_ray`,
  `PaperLib.SymmetricDFT.signRecovery_noisy_of_ray`
- `PaperLib.SymmetricDFT.unitaryDFT1D_signRecovery`,
  `PaperLib.SymmetricDFT.unitaryDFT1D_signRecovery_noisy`
- `PaperLib.SymmetricDFT.unitaryDFT2D_signRecovery`,
  `PaperLib.SymmetricDFT.unitaryDFT2D_signRecovery_noisy`

## References

- R. Balan, P. Casazza, and D. Edidin, *On signal reconstruction without phase*, Appl. Comput.
  Harmon. Anal. **20** (2006), no. 3, 345–356, DOI `10.1016/j.acha.2005.07.001`.
- A. S. Bandeira, J. Cahill, D. G. Mixon, and A. A. Nelson, *Saving phase: Injectivity and
  stability for phase retrieval*, Appl. Comput. Harmon. Anal. **37** (2014), no. 1, 106–125,
  DOI `10.1016/j.acha.2013.10.002`.
- D. W. Kammler, *A First Course in Fourier Analysis*, Cambridge University Press, 2008,
  DOI `10.1017/cbo9780511619700`.
-/

public section

open scoped BigOperators Matrix Real

namespace PaperLib.SymmetricDFT

/-! ### 1. Orthonormal Fourier Reference Modes (1D and 2D) -/

section ReferenceMode

/-- Normalized 1D Fourier reference mode $e^k \in \mathbb{C}^N$ with entries
$(e^k)_p = N^{-1/2} \exp(2\pi i k p / N)$, whose unitary DFT is $\delta^k$. -/
noncomputable def fourierBasisMode1D (N : ℕ) (k : Fin N) : Fin N → ℂ :=
  fun p ↦ (Matrix.unitaryDFT1D N)ᴴ p k

lemma fourierBasisMode1D_def (N : ℕ) (k : Fin N) :
    fourierBasisMode1D N k = fun p ↦ (Matrix.unitaryDFT1D N)ᴴ p k := by
  rfl

@[simp, grind =]
lemma fourierBasisMode1D_apply (N : ℕ) (k p : Fin N) :
    fourierBasisMode1D N k p =
      (Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (p.val : ℂ) / (N : ℂ)) := by
  dsimp only [fourierBasisMode1D]
  rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply,
    star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- Unit Euclidean norm-square of `fourierBasisMode1D N k` for `N ≥ 1`. -/
lemma sum_norm_sq_fourierBasisMode1D (N : ℕ) [NeZero N] (k : Fin N) :
    ∑ p : Fin N, ‖fourierBasisMode1D N k p‖ ^ 2 = 1 := by
  have hrow : ∑ p : Fin N, ‖fourierBasisMode1D N k p‖ ^ 2 =
      ∑ p : Fin N, ‖(Matrix.unitaryDFT1D N)ᴴ p k‖ ^ 2 := rfl
  have h1 := congrFun (congrFun (Matrix.unitaryDFT1D_mul_conjTranspose N) k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hsum : (∑ p : Fin N, ‖(Matrix.unitaryDFT1D N)ᴴ p k‖ ^ 2 : ℝ) =
      (∑ p : Fin N, Matrix.unitaryDFT1D N k p * (Matrix.unitaryDFT1D N)ᴴ p k).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hstar : Matrix.unitaryDFT1D N k p = star ((Matrix.unitaryDFT1D N)ᴴ p k) := by
      rw [Matrix.conjTranspose_apply, star_star]
    rw [hstar, Complex.star_def, mul_comm, Complex.mul_conj']
    have hsq : ((‖(Matrix.unitaryDFT1D N)ᴴ p k‖ ^ 2 : ℝ) : ℂ) =
        ((‖(Matrix.unitaryDFT1D N)ᴴ p k‖ : ℂ) ^ 2) := by push_cast; ring
    rw [← hsq, Complex.ofReal_re]
  rw [hrow, hsum, h1, Complex.one_re]

/-- Exact Kronecker delta identity: `unitaryDFT1D N *ᵥ fourierBasisMode1D N k = Pi.single k 1`. -/
@[simp]
theorem unitaryDFT1D_mulVec_fourierBasisMode1D (N : ℕ) [NeZero N] (k : Fin N) :
    Matrix.unitaryDFT1D N *ᵥ fourierBasisMode1D N k = Pi.single k 1 := by
  ext j
  rw [Matrix.mulVec, dotProduct]
  have h := congrFun (congrFun (Matrix.unitaryDFT1D_mul_conjTranspose N) j) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  change ∑ p : Fin N, Matrix.unitaryDFT1D N j p * (Matrix.unitaryDFT1D N)ᴴ p k = _
  rw [h, Pi.single_apply, eq_comm]

/-- Normalized 2D Fourier reference mode $e^{k_1, k_2} \in \mathbb{C}^{n_r \times n_c}$ with
entries $(n_r n_c)^{-1/2} \exp(2\pi i (k_1 p_1 / n_r + k_2 p_2 / n_c))$. -/
noncomputable def fourierBasisMode2D (nr nc : ℕ) (k : Fin nr × Fin nc) : Fin nr × Fin nc → ℂ :=
  fun p ↦ (Matrix.unitaryDFT2D nr nc)ᴴ p k

lemma fourierBasisMode2D_def (nr nc : ℕ) (k : Fin nr × Fin nc) :
    fourierBasisMode2D nr nc k = fun p ↦ (Matrix.unitaryDFT2D nr nc)ᴴ p k := by
  rfl

lemma fourierBasisMode2D_eq_mul (nr nc : ℕ) (k p : Fin nr × Fin nc) :
    fourierBasisMode2D nr nc k p =
      fourierBasisMode1D nr k.1 p.1 * fourierBasisMode1D nc k.2 p.2 := by
  dsimp only [fourierBasisMode2D, fourierBasisMode1D]
  rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT2D_apply,
    star_mul', Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]

/-- Unit Euclidean norm-square of `fourierBasisMode2D nr nc k` for `nr, nc ≥ 1`. -/
@[simp]
lemma sum_norm_sq_fourierBasisMode2D (nr nc : ℕ) [NeZero nr] [NeZero nc]
    (k : Fin nr × Fin nc) :
    ∑ p : Fin nr × Fin nc, ‖fourierBasisMode2D nr nc k p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ p₁ : Fin nr,
      ∑ p₂ : Fin nc, ‖fourierBasisMode2D nr nc k (p₁, p₂)‖ ^ 2 =
        ‖fourierBasisMode1D nr k.1 p₁‖ ^ 2 *
          ∑ p₂ : Fin nc, ‖fourierBasisMode1D nc k.2 p₂‖ ^ 2 := fun p₁ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [fourierBasisMode2D_eq_mul, norm_mul, mul_pow]
  simp_rw [hterm, sum_norm_sq_fourierBasisMode1D, mul_one, sum_norm_sq_fourierBasisMode1D]

/-- Exact 2D Kronecker delta identity:
`unitaryDFT2D nr nc *ᵥ fourierBasisMode2D nr nc k = Pi.single k 1`. -/
@[simp]
theorem unitaryDFT2D_mulVec_fourierBasisMode2D (nr nc : ℕ) [NeZero nr] [NeZero nc]
    (k : Fin nr × Fin nc) :
    Matrix.unitaryDFT2D nr nc *ᵥ fourierBasisMode2D nr nc k = Pi.single k 1 := by
  ext j
  rw [Matrix.mulVec, dotProduct]
  have h := congrFun (congrFun (Matrix.unitaryDFT2D_mul_conjTranspose nr nc) j) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  change ∑ p : Fin nr × Fin nc, Matrix.unitaryDFT2D nr nc j p *
    (Matrix.unitaryDFT2D nr nc)ᴴ p k = _
  rw [h, Pi.single_apply, eq_comm]

end ReferenceMode

/-! ### 2. Ray-Shift Amplitude Discriminant (Exact and Perturbative) -/

section RayDiscriminant

/-- Norm of a shifted ray vector: if `u : ℂ` has unit modulus `‖u‖ = 1` and `r, w : ℝ`, then
`‖(r : ℂ) * u + (w : ℂ) * u‖ = |r + w|`. -/
private lemma norm_rayShift_eq_abs {u : ℂ} (hu : ‖u‖ = 1) (r w : ℝ) :
    ‖(r : ℂ) * u + (w : ℂ) * u‖ = |r + w| := by
  rw [← add_mul, ← Complex.ofReal_add, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Exact Ray Sign-Discriminant Equivalence**: for `r : ℝ` and reference weight `w > 0`
satisfying `w < 2 * |r|` whenever `r < 0` (e.g. `w = (3 / 2) * |r|` for `r ≠ 0`),
`|r + w| ≥ |r|` holds if and only if `0 ≤ r`. -/
theorem abs_add_ge_abs_iff_nonneg {r w : ℝ} (hw_pos : 0 < w) (hw_lt : r < 0 → w < 2 * |r|) :
    |r + w| ≥ |r| ↔ 0 ≤ r := by
  have hsq : |r + w| ≥ |r| ↔ (r + w) ^ 2 ≥ r ^ 2 := by
    rw [ge_iff_le, ge_iff_le]
    exact sq_le_sq.symm
  rw [hsq]
  have hid : (r + w) ^ 2 - r ^ 2 = w * (2 * r + w) := by ring
  constructor
  · intro h
    have hnonneg : 0 ≤ w * (2 * r + w) := by linarith
    have h2rw : 0 ≤ 2 * r + w := nonneg_of_mul_nonneg_right hnonneg hw_pos
    by_contra hr
    push Not at hr
    have hlt := hw_lt hr
    rw [abs_of_neg hr] at hlt
    linarith
  · intro hr
    have hnonneg : 0 ≤ w * (2 * r + w) := by positivity
    linarith

/-- Complex-ray form of the exact sign-discriminant equivalence:
`‖(r : ℂ) * u + (w : ℂ) * u‖ ≥ ‖(r : ℂ) * u‖ ↔ 0 ≤ r` whenever `‖u‖ = 1`, `0 < w`, and
`r < 0 → w < 2 * |r|`. -/
theorem norm_rayShift_ge_iff_nonneg {u : ℂ} (hu : ‖u‖ = 1) {r w : ℝ}
    (hw_pos : 0 < w) (hw_lt : r < 0 → w < 2 * |r|) :
    ‖(r : ℂ) * u + (w : ℂ) * u‖ ≥ ‖(r : ℂ) * u‖ ↔ 0 ≤ r := by
  rw [norm_rayShift_eq_abs hu, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_add_ge_abs_iff_nonneg hw_pos hw_lt

/-- **Quantitative 3/2-Shift Gap**: when `w = (3 / 2) * a` with `|a - (|r|)| ≤ ε₁` and
`ε₁ < |r| / 3`, the shifted amplitude satisfies:
- if `r > 0`, then `|r| + |r| ≤ |r + (3 / 2) * a|`;
- if `r < 0`, then `|r + (3 / 2) * a| < |r|` and
  `|r| - |r + (3 / 2) * a| ≥ (|r| - 3 * |a - (|r|)|) / 2`. -/
theorem abs_add_three_halves_gap {r a : ℝ} (hr0 : r ≠ 0)
    (ha : |a - (|r|)| < |r| / 3) :
    (0 < r → |r| + |r| ≤ |r + (3 / 2) * a|) ∧
    (r < 0 → |r + (3 / 2) * a| < |r| ∧
      |r| - |r + (3 / 2) * a| ≥ (|r| - 3 * |a - (|r|)|) / 2) := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr0
  have ha_bounds : |r| - |a - (|r|)| ≤ a ∧ a ≤ |r| + |a - (|r|)| := by
    have := abs_le.mp (le_refl |a - (|r|)|)
    constructor <;> linarith
  constructor
  · intro hr
    have habs : |r| = r := abs_of_pos hr
    have hsum_pos : 0 < r + (3 / 2) * a := by linarith
    rw [abs_of_pos hsum_pos]
    linarith
  · intro hr
    have habs : |r| = -r := abs_of_neg hr
    have hlow : -|r| < r + (3 / 2) * a := by linarith
    have hhigh : r + (3 / 2) * a < |r| := by linarith
    have hlt : |r + (3 / 2) * a| < |r| := abs_lt.mpr ⟨hlow, hhigh⟩
    refine ⟨hlt, ?_⟩
    rcases le_or_gt 0 (r + (3 / 2) * a) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith
    · rw [abs_of_neg hneg]
      linarith

/-- **Exact Sign Recovery on a Phase-Known Ray**: if `c = (r : ℂ) * u` (`r : ℝ`, `‖u‖ = 1`),
`w = (3 / 2) * |r|`, and `r ≠ 0`, then:
- `‖c + (w : ℂ) * u‖ ≥ ‖c‖ ↔ 0 ≤ r`,
- `r = (if ‖c + (w : ℂ) * u‖ ≥ ‖c‖ then 1 else -1) * ‖c‖`. -/
theorem signRecovery_exact_of_ray {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr0 : r ≠ 0) :
    let c : ℂ := (r : ℂ) * u
    let w : ℝ := (3 / 2) * ‖c‖
    (‖c + (w : ℂ) * u‖ ≥ ‖c‖ ↔ 0 ≤ r) ∧
      (if ‖c + (w : ℂ) * u‖ ≥ ‖c‖ then ‖c‖ else -‖c‖) = r := by
  intro c w
  have hc_norm : ‖c‖ = |r| := by
    simp only [c, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hw_pos : 0 < w := by
    dsimp [w]; rw [hc_norm]; have : 0 < |r| := abs_pos.mpr hr0; linarith
  have hw_lt : r < 0 → w < 2 * |r| := fun _ ↦ by
    dsimp [w]; rw [hc_norm]; have : 0 < |r| := abs_pos.mpr hr0; linarith
  have hiff : ‖c + (w : ℂ) * u‖ ≥ ‖c‖ ↔ 0 ≤ r := by
    simpa [c] using norm_rayShift_ge_iff_nonneg hu hw_pos hw_lt
  refine ⟨hiff, ?_⟩
  split_ifs with hge
  · have hr_nonneg : 0 ≤ r := hiff.mp hge
    rw [hc_norm, abs_of_nonneg hr_nonneg]
  · have hr_neg : r < 0 := not_le.mp (mt hiff.mpr hge)
    rw [hc_norm, abs_of_neg hr_neg, neg_neg]

/-- **Noise-Tolerant Sign Recovery on a Phase-Known Ray**:
Suppose `c = (r : ℂ) * u` with `r ≠ 0` and `‖u‖ = 1`. Given an amplitude estimate `a : ℝ` with
`|a - ‖c‖| ≤ ε₁` and a shifted-amplitude estimate `d : ℝ` with
`|d - ‖c + ((3 / 2) * a : ℂ) * u‖| ≤ ε₂`, if `5 * ε₁ + 2 * ε₂ < ‖c‖` (for instance `ε₁ < ‖c‖ / 10`
and `ε₂ < ‖c‖ / 4`), then the sign decision `d ≥ a` recovers the exact sign of `r`:
`d ≥ a ↔ 0 < r`. -/
theorem signRecovery_noisy_of_ray {u : ℂ} (hu : ‖u‖ = 1) {r a d ε₁ ε₂ : ℝ} (hr0 : r ≠ 0)
    (ha : |a - (|r|)| ≤ ε₁)
    (hd : |d - ‖(r : ℂ) * u + (((3 / 2) * a : ℝ) : ℂ) * u‖| ≤ ε₂)
    (herr : 5 * ε₁ + 2 * ε₂ < |r|) :
    a ≤ d ↔ 0 < r := by
  have hε1 : 0 ≤ ε₁ := (abs_nonneg _).trans ha
  have hε2 : 0 ≤ ε₂ := (abs_nonneg _).trans hd
  have hnorm_shift : ‖(r : ℂ) * u + (((3 / 2) * a : ℝ) : ℂ) * u‖ = |r + (3 / 2) * a| :=
    norm_rayShift_eq_abs hu r ((3 / 2) * a)
  rw [hnorm_shift] at hd
  have ha_bounds : |r| - ε₁ ≤ a ∧ a ≤ |r| + ε₁ := by
    have := abs_le.mp ha
    constructor <;> linarith
  have hd_bounds : |r + (3 / 2) * a| - ε₂ ≤ d ∧ d ≤ |r + (3 / 2) * a| + ε₂ := by
    have := abs_le.mp hd
    constructor <;> linarith
  have hgap1 : |a - (|r|)| < |r| / 3 := by
    have hrpos : 0 < |r| := abs_pos.mpr hr0
    linarith
  have hgap := abs_add_three_halves_gap hr0 hgap1
  constructor
  · intro had
    by_contra hnot
    have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hnot) hr0
    have hlt := (hgap.2 hr_neg).1
    have hmin := (hgap.2 hr_neg).2
    have habs_le : |a - (|r|)| ≤ ε₁ := ha
    linarith
  · intro hr_pos
    have hge := hgap.1 hr_pos
    linarith

end RayDiscriminant

/-! ### 3. 1D and 2D Perturbed Signals and Unitary DFT Sign Recovery -/

section SignRecoverySignals

/-- The 1D perturbed signal $g^k = f + w \, e^{i \beta_k} \, \boldsymbol{e}^k$ on `Fin N`, where
$\boldsymbol{e}^k$ is `fourierBasisMode1D N k` and $e^{i \beta_k}$ is `mirrorPhaseFactor p N k`. -/
noncomputable def signPerturbedSignal1D (p : MirrorParity) {N : ℕ} (f : Fin N → ℝ)
    (k : Fin N) (w : ℝ) : Fin N → ℂ :=
  fun j ↦ (f j : ℂ) + (w : ℂ) * mirrorPhaseFactor p N k.val * fourierBasisMode1D N k j

lemma signPerturbedSignal1D_def (p : MirrorParity) {N : ℕ} (f : Fin N → ℝ)
    (k : Fin N) (w : ℝ) :
    signPerturbedSignal1D p f k w =
      fun j ↦ (f j : ℂ) + (w : ℂ) * mirrorPhaseFactor p N k.val * fourierBasisMode1D N k j := by
  rfl

@[grind =]
lemma signPerturbedSignal1D_apply (p : MirrorParity) {N : ℕ} (f : Fin N → ℝ)
    (k j : Fin N) (w : ℝ) :
    signPerturbedSignal1D p f k w j =
      (f j : ℂ) + (w : ℂ) * mirrorPhaseFactor p N k.val * fourierBasisMode1D N k j := by
  rfl

/-- Exact 1D spectrum of `signPerturbedSignal1D p f k w`: it agrees with `unitaryDFT1D N *ᵥ f`
everywhere except at frequency `k`, where it adds `w * mirrorPhaseFactor p N k`. -/
theorem unitaryDFT1D_mulVec_signPerturbedSignal1D (p : MirrorParity) {N : ℕ} [NeZero N]
    (f : Fin N → ℝ) (k j : Fin N) (w : ℝ) :
    (Matrix.unitaryDFT1D N *ᵥ signPerturbedSignal1D p f k w) j =
      (Matrix.unitaryDFT1D N *ᵥ (fun m ↦ (f m : ℂ))) j +
        if j = k then (w : ℂ) * mirrorPhaseFactor p N k.val else 0 := by
  have hsplit : signPerturbedSignal1D p f k w =
      (fun m ↦ (f m : ℂ)) + ((w : ℂ) * mirrorPhaseFactor p N k.val) • fourierBasisMode1D N k := by
    ext m
    simp [signPerturbedSignal1D_apply, smul_eq_mul]
  rw [hsplit, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply,
    unitaryDFT1D_mulVec_fourierBasisMode1D, Pi.single_apply, smul_eq_mul]
  split_ifs with hjk
  · subst hjk; simp
  · simp

@[simp]
theorem unitaryDFT1D_mulVec_signPerturbedSignal1D_self (p : MirrorParity) {N : ℕ} [NeZero N]
    (f : Fin N → ℝ) (k : Fin N) (w : ℝ) :
    (Matrix.unitaryDFT1D N *ᵥ signPerturbedSignal1D p f k w) k =
      (Matrix.unitaryDFT1D N *ᵥ (fun m ↦ (f m : ℂ))) k + (w : ℂ) * mirrorPhaseFactor p N k.val := by
  simp [unitaryDFT1D_mulVec_signPerturbedSignal1D]

theorem unitaryDFT1D_mulVec_signPerturbedSignal1D_of_ne (p : MirrorParity) {N : ℕ} [NeZero N]
    (f : Fin N → ℝ) {k j : Fin N} (hjk : j ≠ k) (w : ℝ) :
    (Matrix.unitaryDFT1D N *ᵥ signPerturbedSignal1D p f k w) j =
      (Matrix.unitaryDFT1D N *ᵥ (fun m ↦ (f m : ℂ))) j := by
  simp [unitaryDFT1D_mulVec_signPerturbedSignal1D, hjk]

/-- **1D Exact Sign-Recovery Theorem**: for a mirror-symmetric real signal `f : Fin (2 * M) → ℝ`
(`M ≥ 1`) and any frequency `k : Fin (2 * M)` where `mirrorReducedCoeff1D p f k ≠ 0`, taking the
reference shift `w = (3 / 2) * ‖(unitaryDFT1D (2 * M) *ᵥ f) k‖` determines the sign of
`mirrorReducedCoeff1D p f k` from the amplitudes alone and reconstructs the exact complex DFT
coefficient `(unitaryDFT1D (2 * M) *ᵥ f) k`. -/
theorem unitaryDFT1D_signRecovery {p : MirrorParity} {M : ℕ} [NeZero M]
    {f : Fin (2 * M) → ℝ} (hf : IsMirrorSymmetric1D p f) (k : Fin (2 * M))
    (hk : mirrorReducedCoeff1D p f k ≠ 0) :
    let fhat_k := (Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k
    let a_k := ‖fhat_k‖
    let g_k := signPerturbedSignal1D p f k ((3 / 2) * a_k)
    let d_k := ‖(Matrix.unitaryDFT1D (2 * M) *ᵥ g_k) k‖
    (d_k ≥ a_k ↔ 0 ≤ mirrorReducedCoeff1D p f k) ∧
      fhat_k = (if d_k ≥ a_k then (a_k : ℂ) else -(a_k : ℂ)) *
        mirrorPhaseFactor p (2 * M) k.val := by
  intro fhat_k a_k g_k d_k
  have hf_eq : fhat_k =
      (mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val := by
    dsimp [fhat_k]
    rw [unitaryDFT1D_mirrorSymmetric hf k, mul_comm]
  have hd_eq : d_k =
      ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val +
        (((3 / 2) * a_k : ℝ) : ℂ) * mirrorPhaseFactor p (2 * M) k.val‖ := by
    dsimp [d_k, g_k]
    rw [unitaryDFT1D_mulVec_signPerturbedSignal1D_self]
    have hlhs : (Matrix.unitaryDFT1D (2 * M) *ᵥ (fun m ↦ (f m : ℂ))) k = fhat_k := rfl
    rw [hlhs, hf_eq]
  have hrec := signRecovery_exact_of_ray (norm_mirrorPhaseFactor p (2 * M) k.val) hk
  dsimp only at hrec
  have hrec1 :
      ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val +
        (((3 / 2) * ‖(mirrorReducedCoeff1D p f k : ℂ) *
          mirrorPhaseFactor p (2 * M) k.val‖ : ℝ) : ℂ) *
          mirrorPhaseFactor p (2 * M) k.val‖ ≥
      ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val‖ ↔
        0 ≤ mirrorReducedCoeff1D p f k := hrec.1
  have hrec2 :
      (if ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val +
          (((3 / 2) * ‖(mirrorReducedCoeff1D p f k : ℂ) *
            mirrorPhaseFactor p (2 * M) k.val‖ : ℝ) : ℂ) *
            mirrorPhaseFactor p (2 * M) k.val‖ ≥
        ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val‖
      then ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val‖
      else -‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val‖) =
      mirrorReducedCoeff1D p f k := hrec.2
  have ha_norm : ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val‖ = a_k := by
    rw [← hf_eq]
  have hd_norm :
      ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val +
        (((3 / 2) * ‖(mirrorReducedCoeff1D p f k : ℂ) *
          mirrorPhaseFactor p (2 * M) k.val‖ : ℝ) : ℂ) *
          mirrorPhaseFactor p (2 * M) k.val‖ = d_k := by
    rw [ha_norm, ← hd_eq]
  rw [hd_norm, ha_norm] at hrec1 hrec2
  refine ⟨hrec1, ?_⟩
  rw [hf_eq]
  have hif : (if d_k ≥ a_k then (a_k : ℂ) else -(a_k : ℂ)) =
      ((if d_k ≥ a_k then a_k else -a_k : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hif, hrec2]

/-- **1D Noisy Sign-Recovery Theorem**: under amplitude error `|a - ‖f̂_k‖| ≤ ε₁` and perturbed
amplitude error `|d - ‖(F_{2M} g^k)_k‖| ≤ ε₂` with `5 * ε₁ + 2 * ε₂ < ‖f̂_k‖`, the noisy test
`a ≤ d` recovers `0 < mirrorReducedCoeff1D p f k` exactly. -/
theorem unitaryDFT1D_signRecovery_noisy {p : MirrorParity} {M : ℕ} [NeZero M]
    {f : Fin (2 * M) → ℝ} (hf : IsMirrorSymmetric1D p f) (k : Fin (2 * M))
    (hk : mirrorReducedCoeff1D p f k ≠ 0) {a d ε₁ ε₂ : ℝ}
    (ha : |a - ‖(Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k‖| ≤ ε₁)
    (hd : |d - ‖(Matrix.unitaryDFT1D (2 * M) *ᵥ signPerturbedSignal1D p f k ((3 / 2) * a)) k‖| ≤
      ε₂)
    (herr : 5 * ε₁ + 2 * ε₂ < ‖(Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k‖) :
    a ≤ d ↔ 0 < mirrorReducedCoeff1D p f k := by
  have hnorm : ‖(Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k‖ =
      |mirrorReducedCoeff1D p f k| := norm_unitaryDFT1D_mirrorSymmetric hf k
  rw [hnorm] at ha herr
  have hshift :
      ‖(Matrix.unitaryDFT1D (2 * M) *ᵥ signPerturbedSignal1D p f k ((3 / 2) * a)) k‖ =
        ‖(mirrorReducedCoeff1D p f k : ℂ) * mirrorPhaseFactor p (2 * M) k.val +
          (((3 / 2) * a : ℝ) : ℂ) * mirrorPhaseFactor p (2 * M) k.val‖ := by
    rw [unitaryDFT1D_mulVec_signPerturbedSignal1D_self, unitaryDFT1D_mirrorSymmetric hf k]
    congr 1
    push_cast; ring
  rw [hshift] at hd
  exact signRecovery_noisy_of_ray (norm_mirrorPhaseFactor p (2 * M) k.val) hk ha hd herr

/-- The 2D perturbed signal $g^k = f + w \, e^{i (\beta_1(k_1) + \beta_2(k_2))} \,
\boldsymbol{e}^{k_1, k_2}$ on `Fin N₁ × Fin N₂`. -/
noncomputable def signPerturbedSignal2D (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ}
    (f : Fin N₁ × Fin N₂ → ℝ) (k : Fin N₁ × Fin N₂) (w : ℝ) : Fin N₁ × Fin N₂ → ℂ :=
  fun j ↦ (f j : ℂ) +
    (w : ℂ) * mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k.1.val k.2.val * fourierBasisMode2D N₁ N₂ k j

lemma signPerturbedSignal2D_def (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ}
    (f : Fin N₁ × Fin N₂ → ℝ) (k : Fin N₁ × Fin N₂) (w : ℝ) :
    signPerturbedSignal2D p₁ p₂ f k w =
      fun j ↦ (f j : ℂ) +
        (w : ℂ) * mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k.1.val k.2.val *
          fourierBasisMode2D N₁ N₂ k j := by
  rfl

@[grind =]
lemma signPerturbedSignal2D_apply (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ}
    (f : Fin N₁ × Fin N₂ → ℝ) (k j : Fin N₁ × Fin N₂) (w : ℝ) :
    signPerturbedSignal2D p₁ p₂ f k w j =
      (f j : ℂ) +
        (w : ℂ) * mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k.1.val k.2.val *
          fourierBasisMode2D N₁ N₂ k j := by
  rfl

/-- Exact 2D spectrum of `signPerturbedSignal2D p₁ p₂ f k w`: it shifts only frequency `k` by
`w * mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k.1 k.2`. -/
theorem unitaryDFT2D_mulVec_signPerturbedSignal2D (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] (f : Fin N₁ × Fin N₂ → ℝ) (k j : Fin N₁ × Fin N₂) (w : ℝ) :
    (Matrix.unitaryDFT2D N₁ N₂ *ᵥ signPerturbedSignal2D p₁ p₂ f k w) j =
      (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun m ↦ (f m : ℂ))) j +
        if j = k then (w : ℂ) * mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k.1.val k.2.val else 0 := by
  have hsplit : signPerturbedSignal2D p₁ p₂ f k w =
      (fun m ↦ (f m : ℂ)) +
        ((w : ℂ) * mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k.1.val k.2.val) •
          fourierBasisMode2D N₁ N₂ k := by
    ext m
    simp [signPerturbedSignal2D_apply, smul_eq_mul]
  rw [hsplit, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply,
    unitaryDFT2D_mulVec_fourierBasisMode2D, Pi.single_apply, smul_eq_mul]
  split_ifs with hjk
  · subst hjk; simp
  · simp

@[simp]
theorem unitaryDFT2D_mulVec_signPerturbedSignal2D_self (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] (f : Fin N₁ × Fin N₂ → ℝ) (k : Fin N₁ × Fin N₂) (w : ℝ) :
    (Matrix.unitaryDFT2D N₁ N₂ *ᵥ signPerturbedSignal2D p₁ p₂ f k w) k =
      (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun m ↦ (f m : ℂ))) k +
        (w : ℂ) * mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k.1.val k.2.val := by
  simp [unitaryDFT2D_mulVec_signPerturbedSignal2D]

/-- Norm identity for a 2D mirror-symmetric real signal under `Matrix.unitaryDFT2D`. -/
theorem norm_unitaryDFT2D_mirrorSymmetric {p₁ p₂ : MirrorParity} {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] {f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (k : Fin (2 * M₁) × Fin (2 * M₂)) :
    ‖(Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k‖ =
      |mirrorReducedCoeff2D p₁ p₂ f k| := by
  rw [unitaryDFT2D_mirrorSymmetric hf k, norm_mul, norm_mirrorPhaseFactor2D, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- **2D Exact Sign-Recovery Theorem**: for a 2D mirror-symmetric real signal
`f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ` (`M₁, M₂ ≥ 1`) of parity `(p₁, p₂)`, the 3/2-shift
discriminant recovers both the sign of `mirrorReducedCoeff2D p₁ p₂ f k` and the exact complex
2D unitary DFT coefficient at every non-vanishing mode. -/
theorem unitaryDFT2D_signRecovery {p₁ p₂ : MirrorParity} {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] {f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (k : Fin (2 * M₁) × Fin (2 * M₂))
    (hk : mirrorReducedCoeff2D p₁ p₂ f k ≠ 0) :
    let fhat_k := (Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k
    let a_k := ‖fhat_k‖
    let g_k := signPerturbedSignal2D p₁ p₂ f k ((3 / 2) * a_k)
    let d_k := ‖(Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ g_k) k‖
    (d_k ≥ a_k ↔ 0 ≤ mirrorReducedCoeff2D p₁ p₂ f k) ∧
      fhat_k = (if d_k ≥ a_k then (a_k : ℂ) else -(a_k : ℂ)) *
        mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val := by
  intro fhat_k a_k g_k d_k
  have hf_eq : fhat_k =
      (mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
        mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val := by
    dsimp [fhat_k]
    rw [unitaryDFT2D_mirrorSymmetric hf k, mul_comm]
  have hd_eq : d_k =
      ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val +
        (((3 / 2) * a_k : ℝ) : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ := by
    dsimp [d_k, g_k]
    rw [unitaryDFT2D_mulVec_signPerturbedSignal2D_self]
    have hlhs : (Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun m ↦ (f m : ℂ))) k = fhat_k := rfl
    rw [hlhs, hf_eq]
  have hrec := signRecovery_exact_of_ray
    (norm_mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val) hk
  dsimp only at hrec
  have hrec1 :
      ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val +
        (((3 / 2) * ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ : ℝ) : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ ≥
      ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ ↔
        0 ≤ mirrorReducedCoeff2D p₁ p₂ f k := hrec.1
  have hrec2 :
      (if ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val +
          (((3 / 2) * ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
            mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ : ℝ) : ℂ) *
            mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ ≥
        ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖
      then ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖
      else -‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖) =
      mirrorReducedCoeff2D p₁ p₂ f k := hrec.2
  have ha_norm :
      ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
        mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ = a_k := by
    rw [← hf_eq]
  have hd_norm :
      ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val +
        (((3 / 2) * ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ : ℝ) : ℂ) *
          mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ = d_k := by
    rw [ha_norm, ← hd_eq]
  rw [hd_norm, ha_norm] at hrec1 hrec2
  refine ⟨hrec1, ?_⟩
  rw [hf_eq]
  have hif : (if d_k ≥ a_k then (a_k : ℂ) else -(a_k : ℂ)) =
      ((if d_k ≥ a_k then a_k else -a_k : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hif, hrec2]

/-- **2D Noisy Sign-Recovery Theorem**: under amplitude error `|a - ‖f̂_k‖| ≤ ε₁` and perturbed
amplitude error `|d - ‖(F g^k)_k‖| ≤ ε₂` with `5 * ε₁ + 2 * ε₂ < ‖f̂_k‖`, `a ≤ d` recovers
`0 < mirrorReducedCoeff2D p₁ p₂ f k`. -/
theorem unitaryDFT2D_signRecovery_noisy {p₁ p₂ : MirrorParity} {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] {f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (k : Fin (2 * M₁) × Fin (2 * M₂))
    (hk : mirrorReducedCoeff2D p₁ p₂ f k ≠ 0) {a d ε₁ ε₂ : ℝ}
    (ha : |a - ‖(Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k‖| ≤ ε₁)
    (hd : |d - ‖(Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ
        signPerturbedSignal2D p₁ p₂ f k ((3 / 2) * a)) k‖| ≤ ε₂)
    (herr : 5 * ε₁ + 2 * ε₂ <
      ‖(Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k‖) :
    a ≤ d ↔ 0 < mirrorReducedCoeff2D p₁ p₂ f k := by
  have hnorm : ‖(Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k‖ =
      |mirrorReducedCoeff2D p₁ p₂ f k| := norm_unitaryDFT2D_mirrorSymmetric hf k
  rw [hnorm] at ha herr
  have hshift :
      ‖(Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ
          signPerturbedSignal2D p₁ p₂ f k ((3 / 2) * a)) k‖ =
        ‖(mirrorReducedCoeff2D p₁ p₂ f k : ℂ) *
            mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val +
          (((3 / 2) * a : ℝ) : ℂ) *
            mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val‖ := by
    rw [unitaryDFT2D_mulVec_signPerturbedSignal2D_self, unitaryDFT2D_mirrorSymmetric hf k]
    congr 1
    push_cast; ring
  rw [hshift] at hd
  exact signRecovery_noisy_of_ray
    (norm_mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val) hk ha hd herr

end SignRecoverySignals

/-! ### 4. Positive Witnesses and Sharpness Counterexamples -/

section SignWitnesses

/-- Positive 1D witness on `Fin 4`: applying `unitaryDFT1D_signRecovery` at `k = 1` on
`witnessOdd4` yields exact coefficient recovery (`mirrorReducedCoeff1D .odd witnessOdd4 1 > 0`,
so `d₁ ≥ a₁` and `f̂₁ = a₁ · mirrorPhaseFactor .odd 4 1`). -/
theorem witnessOdd4_signRecovery_at_one :
    let fhat_1 := (Matrix.unitaryDFT1D (2 * 2) *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 1
    let a_1 := ‖fhat_1‖
    let g_1 := signPerturbedSignal1D .odd witnessOdd4 1 ((3 / 2) * a_1)
    let d_1 := ‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ g_1) 1‖
    d_1 ≥ a_1 ∧ fhat_1 = (a_1 : ℂ) * mirrorPhaseFactor .odd 4 1 := by
  have hr_pos : 0 < mirrorReducedCoeff1D (M := 2) .odd witnessOdd4 1 := by
    rw [mirrorReducedCoeff1D_def]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      mirrorTrig_odd]
    have h0 : (witnessOdd4 : Fin (2 * 2) → ℝ) ⟨0, by omega⟩ = 1 := witnessOdd4_zero
    have h1 : (witnessOdd4 : Fin (2 * 2) → ℝ) ⟨1, by omega⟩ = 2 := witnessOdd4_one
    rw [h0, h1]
    have hsin1' : Real.sin (Real.pi * (2 * 0 + 1) * 1 / ((2 * 2 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi * (2 * (0 : ℝ) + 1) * 1 / ((2 * 2 : ℕ) : ℝ) = Real.pi / 4 by norm_num,
        Real.sin_pi_div_four]
    have hsin3' : Real.sin (Real.pi * (2 * 1 + 1) * 1 / ((2 * 2 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi * (2 * (1 : ℝ) + 1) * 1 / ((2 * 2 : ℕ) : ℝ) = Real.pi - Real.pi / 4 by
        norm_num; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [hsin1', hsin3']
    have hsqrt4 : Real.sqrt ((2 * 2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) * 2 by norm_num]
      exact Real.sqrt_mul_self (by norm_num)
    rw [hsqrt4]
    positivity
  have hne : mirrorReducedCoeff1D (M := 2) .odd witnessOdd4 1 ≠ 0 := hr_pos.ne'
  have hsym : IsMirrorSymmetric1D .odd (witnessOdd4 : Fin (2 * 2) → ℝ) :=
    isMirrorSymmetric1D_witnessOdd4
  have hrec := unitaryDFT1D_signRecovery hsym 1 hne
  dsimp only at hrec
  have hd : ‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ
      signPerturbedSignal1D .odd (witnessOdd4 : Fin (2 * 2) → ℝ) 1
        ((3 / 2) * ‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ
          (fun j ↦ ((witnessOdd4 : Fin (2 * 2) → ℝ) j : ℂ))) 1‖)) 1‖ ≥
      ‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ
        (fun j ↦ ((witnessOdd4 : Fin (2 * 2) → ℝ) j : ℂ))) 1‖ :=
    hrec.1.mpr hr_pos.le
  refine ⟨hd, ?_⟩
  have hrec2 : (Matrix.unitaryDFT1D (2 * 2) *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 1 =
      (if ‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ
            signPerturbedSignal1D .odd witnessOdd4 1
              ((3 / 2) * ‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 1‖)) 1‖ ≥
          ‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 1‖
        then (‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 1‖ : ℂ)
        else -(‖(Matrix.unitaryDFT1D (2 * 2) *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 1‖ : ℂ)) *
        mirrorPhaseFactor .odd 4 1 := hrec.2
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hd hnot)] at hrec2
  exact hrec2

/-- Sharpness counterexample: dropping `i` in `e^{\beta_k}` (replacing `e^{i \beta_k}` by real
`e^{\beta_k}`) fails to align the reference shift with `c = \sqrt{2} e^{i \beta}` for
`\beta = -\pi/4`, giving `‖c + (3/2) ‖c‖ e^\beta‖ < ‖c‖ + (3/2) ‖c‖`. -/
theorem realExpShift_not_aligned_counterexample :
    let β : ℝ := Real.pi / 4 - Real.pi / 2
    let c : ℂ := (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * (β : ℂ))
    let w : ℝ := (3 / 2) * ‖c‖
    ‖c + (w : ℂ) * (Real.exp β : ℂ)‖ < ‖c‖ + w := by
  intro β c w
  have hc_norm : ‖c‖ = Real.sqrt 2 := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc_val : c = (1 : ℂ) - Complex.I := by
    dsimp [c, β]
    rw [show Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) by ring,
      show Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
    calc (Real.sqrt 2 : ℂ) *
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I)
        = (((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2) * (1 - Complex.I) := by
            push_cast; ring
      _ = (2 / 2 : ℂ) * (1 - Complex.I) := by rw [hsq]
      _ = 1 - Complex.I := by norm_num
  have hnorm_lt : ‖c + (w : ℂ) * (Real.exp β : ℂ)‖ < ‖c‖ + w * Real.exp β := by
    have hmulR : (w : ℂ) * (Real.exp β : ℂ) = ((w * Real.exp β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
    have hc_re : (c + (w : ℂ) * (Real.exp β : ℂ)).re = 1 + w * Real.exp β := by
      rw [hc_val, hmulR]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero,
        Complex.ofReal_re]
    have hc_im : (c + (w : ℂ) * (Real.exp β : ℂ)).im = -1 := by
      rw [hc_val, hmulR]
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub,
        Complex.ofReal_im, add_zero]
    have hsq : ‖c + (w : ℂ) * (Real.exp β : ℂ)‖ ^ 2 = (1 + w * Real.exp β) ^ 2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hc_re, hc_im]; ring
    have hrhs_sq : (‖c‖ + w * Real.exp β) ^ 2 = 2 + 2 * Real.sqrt 2 * (w * Real.exp β) +
        (w * Real.exp β) ^ 2 := by
      rw [hc_norm]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith [h2, show (Real.sqrt 2 + w * Real.exp β) ^ 2 =
        Real.sqrt 2 ^ 2 + 2 * Real.sqrt 2 * (w * Real.exp β) + (w * Real.exp β) ^ 2 by ring]
    have hwe_pos : 0 < w * Real.exp β := by
      have hwpos : 0 < w := by dsimp [w]; rw [hc_norm]; positivity
      exact mul_pos hwpos (Real.exp_pos β)
    have hsqrt2 : 2 < 2 * Real.sqrt 2 := by
      have h14 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hsq_lt : ‖c + (w : ℂ) * (Real.exp β : ℂ)‖ ^ 2 < (‖c‖ + w * Real.exp β) ^ 2 := by
      rw [hsq, hrhs_sq]
      nlinarith
    have hnonneg : 0 ≤ ‖c‖ + w * Real.exp β := by
      have := hwe_pos.le
      positivity
    nlinarith [norm_nonneg (c + (w : ℂ) * (Real.exp β : ℂ))]
  have hexp_lt : Real.exp β < 1 := by
    dsimp [β]
    exact Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hwpos : 0 < w := by dsimp [w]; rw [hc_norm]; positivity
  nlinarith

end SignWitnesses

end PaperLib.SymmetricDFT
