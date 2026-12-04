module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Data.Fin.VecNotation

/-!
# Archimedean Gamma Factors, Gaussian-Hermite Mellin Integrals, and Local Gamma Ratios

Archimedean local $L$-factors and matrix Mellin zeta integrals on $\mathrm{GL}_n(\mathbb{R})$
following R. Godement and H. Jacquet (*Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics, vol. 260, Springer, 1972, §3.2 and §7–8).

We develop the analytic theory of the real and complex archimedean gamma factors
$\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$ and
$\Gamma_{\mathbb{C}}(s) = 2(2\pi)^{-s}\Gamma(s)$, prove the one-dimensional Gaussian and
Hermite-shifted Mellin identities on $(0, \infty)$, define the degree-$n$ archimedean local
$L$-factor $L_\infty(s, \mu, \delta)$ and the diagonal Iwasawa Gaussian–Hermite matrix zeta
integral $Z_\infty(s, \mu, \delta)$, establish Godement–Jacquet polynomial-Gaussian pole
cancellation and pointwise nonvanishing at arbitrary $s_0 \in \mathbb{C}$, prove local gamma
ratio involutivity and critical-line unitarity, construct concrete automorphic witnesses in
ranks $2$ and $3$ (spherical Maass principal series, weight-$k$ holomorphic discrete series with
Legendre duplication collapse, and a non-self-dual rank-$3$ tempered parameter), and establish
boundary sharpness at $s = 0$ for unshifted spherical parameters.

## Main declarations

- `Automorphic.AdelicMatrixZeta.archGammaR`, `Automorphic.AdelicMatrixZeta.archGammaC`,
  `Automorphic.AdelicMatrixZeta.archGammaR_mul_add_one`,
  `Automorphic.AdelicMatrixZeta.archGammaR_add_two`,
  `Automorphic.AdelicMatrixZeta.tendsto_mul_archGammaR_nhdsWithin_zero`
- `Automorphic.AdelicMatrixZeta.hasMellin_gaussian_half_gammaR`,
  `Automorphic.AdelicMatrixZeta.hasMellin_hermite_gaussian`,
  `Automorphic.AdelicMatrixZeta.hasMellin_odd_gaussian`
- `Automorphic.AdelicMatrixZeta.IsParityVector`,
  `Automorphic.AdelicMatrixZeta.IsTemperedArchParam`,
  `Automorphic.AdelicMatrixZeta.archNormConst`,
  `Automorphic.AdelicMatrixZeta.archLocalL`,
  `Automorphic.AdelicMatrixZeta.gaussianIwasawaZeta`,
  `Automorphic.AdelicMatrixZeta.gaussianIwasawaZeta_eq_mul_archLocalL`
- `Automorphic.AdelicMatrixZeta.binomGaussian`,
  `Automorphic.AdelicMatrixZeta.archShiftPoly`,
  `Automorphic.AdelicMatrixZeta.hermiteShiftedZeta`,
  `Automorphic.AdelicMatrixZeta.archPolyMultiplier`,
  `Automorphic.AdelicMatrixZeta.hermiteShiftedZeta_div_archLocalL`,
  `Automorphic.AdelicMatrixZeta.exists_hermiteShiftedZeta_holomorphic_ne_zero`
- `Automorphic.AdelicMatrixZeta.archRootNumber`,
  `Automorphic.AdelicMatrixZeta.archGammaRatio`,
  `Automorphic.AdelicMatrixZeta.archGammaRatio_mul_dual`,
  `Automorphic.AdelicMatrixZeta.norm_archGammaRatio_criticalLine`
- `Automorphic.AdelicMatrixZeta.maassSpectralParams`,
  `Automorphic.AdelicMatrixZeta.discreteSeriesParams`,
  `Automorphic.AdelicMatrixZeta.archLocalL_discreteSeries_eq_gammaC`,
  `Automorphic.AdelicMatrixZeta.rankThreeTemperedParams`,
  `Automorphic.AdelicMatrixZeta.rankThreeTemperedParams_comp_perm_ne_neg`,
  `Automorphic.AdelicMatrixZeta.tendsto_pow_mul_archLocalL_zero`,
  `Automorphic.AdelicMatrixZeta.tendsto_norm_archLocalL_zero_atTop`
-/

@[expose] public section

namespace Automorphic.AdelicMatrixZeta

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | insert a s ha ih =>
      have h_eq : (fun w : ℂ ↦ ∏ i ∈ insert a s, f i w) =
          fun w : ℂ ↦ f a w * ∏ i ∈ s, f i w := by
        funext w
        exact Finset.prod_insert ha
      rw [h_eq]
      refine (hf a (Finset.mem_insert_self a s)).mul ?_
      exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Real and complex archimedean gamma factors -/
/-- Real archimedean gamma factor $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2} \Gamma(s/2)$, defined as a
transparent bridge to `Complex.Gammaℝ`. -/
noncomputable def archGammaR (s : ℂ) : ℂ := Complex.Gammaℝ s
/-- Definitional bridge identifying `archGammaR` with `Complex.Gammaℝ`. -/
theorem archGammaR_eq_gammaR (s : ℂ) : archGammaR s = Complex.Gammaℝ s := rfl
/-- Explicit expansion $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2} \Gamma(s/2)$ in terms of
`Complex.Gamma`. -/
theorem archGammaR_def (s : ℂ) :
    archGammaR s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := rfl
/-- Complex archimedean gamma factor $\Gamma_{\mathbb{C}}(s) = 2 (2\pi)^{-s} \Gamma(s)$, defined
as a transparent bridge to `Complex.Gammaℂ`. -/
noncomputable def archGammaC (s : ℂ) : ℂ := Complex.Gammaℂ s
/-- Definitional bridge identifying `archGammaC` with `Complex.Gammaℂ`. -/
theorem archGammaC_eq_gammaC (s : ℂ) : archGammaC s = Complex.Gammaℂ s := rfl
/-- Explicit expansion $\Gamma_{\mathbb{C}}(s) = 2 (2\pi)^{-s} \Gamma(s)$ in terms of
`Complex.Gamma`. -/
theorem archGammaC_def (s : ℂ) :
    archGammaC s = 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s := rfl
/-- Unit value $\Gamma_{\mathbb{R}}(1) = 1$. -/
@[scoped simp]
theorem archGammaR_one : archGammaR 1 = 1 := Complex.Gammaℝ_one
/-- Special value $\Gamma_{\mathbb{R}}(2) = \pi^{-1}$. -/
theorem archGammaR_two : archGammaR 2 = (Real.pi : ℂ)⁻¹ := by
  rw [archGammaR_def]
  have hdiv : -(2 : ℂ) / 2 = -1 := by ring
  have hhalf : (2 : ℂ) / 2 = 1 := by ring
  rw [hdiv, hhalf, Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
/-- Special value $\Gamma_{\mathbb{C}}(1) = 1 / \pi$. -/
@[scoped simp]
theorem archGammaC_one : archGammaC 1 = 1 / (Real.pi : ℂ) := Complex.Gammaℂ_one
/-- Complex conjugation commutes with `archGammaR`. -/
theorem archGammaR_conj (s : ℂ) : archGammaR (conj s) = conj (archGammaR s) :=
  Complex.Gammaℝ_conj s
/-- Complex conjugation commutes with `archGammaC`. -/
theorem archGammaC_conj (s : ℂ) : archGammaC (conj s) = conj (archGammaC s) :=
  Complex.Gammaℂ_conj s
/-- Legendre duplication identity $\Gamma_{\mathbb{R}}(s)\,\Gamma_{\mathbb{R}}(s + 1) =
\Gamma_{\mathbb{C}}(s)$ for all $s \in \mathbb{C}$. -/
theorem archGammaR_mul_add_one (s : ℂ) :
    archGammaR s * archGammaR (s + 1) = archGammaC s :=
  Complex.Gammaℝ_mul_Gammaℝ_add_one s
/-- Shifted step-two recurrence $\Gamma_{\mathbb{R}}(s + 2) = (s / 2)\pi^{-1}\Gamma_{\mathbb{R}}(s)$
for $s \neq 0$. -/
theorem archGammaR_add_two {s : ℂ} (hs : s ≠ 0) :
    archGammaR (s + 2) = (s / 2) * (Real.pi : ℂ)⁻¹ * archGammaR s := by
  rw [archGammaR_eq_gammaR, archGammaR_eq_gammaR, Complex.Gammaℝ_add_two hs]
  simp only [div_eq_mul_inv]
  ring
/-- Shifted step-one recurrence $\Gamma_{\mathbb{C}}(s + 1) = (s / (2\pi)) \Gamma_{\mathbb{C}}(s)$
for $s \neq 0$. -/
theorem archGammaC_add_one {s : ℂ} (hs : s ≠ 0) :
    archGammaC (s + 1) = (s / (2 * (Real.pi : ℂ))) * archGammaC s := by
  rw [archGammaC_eq_gammaC, archGammaC_eq_gammaC, Complex.Gammaℂ_add_one hs]
  simp only [div_eq_mul_inv, mul_inv]
  ring
/-- Characterization of the totalized pole locus of `archGammaR` as the nonpositive even integers
$-2m$ ($m \in \mathbb{N}$). -/
theorem archGammaR_eq_zero_iff {s : ℂ} :
    archGammaR s = 0 ↔ ∃ m : ℕ, s = -(2 * (m : ℂ)) :=
  Complex.Gammaℝ_eq_zero_iff
/-- Strict nonvanishing of `archGammaR` away from the nonpositive even integers. -/
theorem archGammaR_ne_zero {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(2 * (m : ℂ))) :
    archGammaR s ≠ 0 := by
  intro hzero
  rw [archGammaR_eq_zero_iff] at hzero
  rcases hzero with ⟨m, hm⟩
  exact hs m hm
/-- Strict nonvanishing of `archGammaR` on the right half-plane $\{s : \mathrm{Re}(s) > 0\}$. -/
theorem archGammaR_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : archGammaR s ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos hs
/-- Characterization of the totalized pole locus where `archGammaC` vanishes as the nonpositive
integers $-m$ ($m \in \mathbb{N}$). -/
theorem archGammaC_eq_zero_iff {s : ℂ} :
    archGammaC s = 0 ↔ ∃ m : ℕ, s = -(m : ℂ) := by
  rw [archGammaC_def]
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  have hbase : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl hbase
  rw [mul_eq_zero, mul_eq_zero]
  simp only [htwo, hcpow, false_or, Complex.Gamma_eq_zero_iff]
/-- Strict nonvanishing of `archGammaC` away from the nonpositive integers. -/
theorem archGammaC_ne_zero {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    archGammaC s ≠ 0 := by
  intro hzero
  rw [archGammaC_eq_zero_iff] at hzero
  rcases hzero with ⟨m, hm⟩
  exact hs m hm
/-- Strict nonvanishing of `archGammaC` on the right half-plane $\{s : \mathrm{Re}(s) > 0\}$. -/
theorem archGammaC_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : archGammaC s ≠ 0 := by
  refine archGammaC_ne_zero ?_
  intro m hm
  rw [hm, Complex.neg_re, Complex.natCast_re] at hs
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith
/-- Complex differentiability of `archGammaR` outside $\{-2m : m \in \mathbb{N}\}$. -/
theorem differentiableAt_archGammaR {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(2 * (m : ℂ))) :
    DifferentiableAt ℂ archGammaR s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const (2 : ℂ)).const_cpow (Or.inl hpi)
  have hhalf_ne : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    apply hs m
    calc
      s = 2 * (s / 2) := by ring
      _ = 2 * (-(m : ℂ)) := by rw [hm]
      _ = -(2 * (m : ℂ)) := by ring
  have hgam : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hhalf_ne).comp s
      (differentiableAt_id.div_const (2 : ℂ))
  exact hexp.mul hgam
/-- Holomorphicity of `archGammaR` on $\{s \in \mathbb{C} \mid \forall m \in \mathbb{N},\,
s \neq -2m\}$. -/
theorem differentiableOn_archGammaR_poleComplement :
    DifferentiableOn ℂ archGammaR {s : ℂ | ∀ m : ℕ, s ≠ -(2 * (m : ℂ))} := by
  intro s hs
  exact (differentiableAt_archGammaR hs).differentiableWithinAt
/-- Complex differentiability of `archGammaR` at every $s$ with $\mathrm{Re}(s) > 0$. -/
theorem differentiableAt_archGammaR_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ archGammaR s := by
  refine differentiableAt_archGammaR ?_
  intro m hm
  rw [hm] at hs
  simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
    Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hs
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith
/-- Complex differentiability of `archGammaC` outside $\{-m : m \in \mathbb{N}\}$. -/
theorem differentiableAt_archGammaC {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    DifferentiableAt ℂ archGammaC s := by
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    (differentiableAt_id.neg.const_cpow (Or.inl h2pi)).const_mul (2 : ℂ)
  exact hexp.mul (Complex.differentiableAt_Gamma s hs)
/-- Complex differentiability of `archGammaC` at every $s$ with $\mathrm{Re}(s) > 0$. -/
theorem differentiableAt_archGammaC_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ archGammaC s := by
  refine differentiableAt_archGammaC ?_
  intro m hm
  rw [hm, Complex.neg_re, Complex.natCast_re] at hs
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith
/-- Reciprocal entireness of `archGammaR` on all of $\mathbb{C}$. -/
theorem differentiable_inv_archGammaR : Differentiable ℂ (fun s : ℂ ↦ (archGammaR s)⁻¹) :=
  Complex.differentiable_Gammaℝ_inv
/-- Reciprocal entireness of `archGammaC` on all of $\mathbb{C}$. -/
theorem differentiable_inv_archGammaC : Differentiable ℂ (fun s : ℂ ↦ (archGammaC s)⁻¹) :=
  Complex.differentiable_Gammaℂ_inv
/-- Simple-pole residue limit $\lim_{s \to 0,\, s \neq 0} s\,\Gamma_{\mathbb{R}}(s) = 2$. -/
theorem tendsto_mul_archGammaR_nhdsWithin_zero :
    Tendsto (fun s : ℂ ↦ s * archGammaR s) (nhdsWithin 0 {0}ᶜ) (nhds 2) :=
  Complex.Gammaℝ_residue_zero
/-- Simple-pole residue limit $\lim_{s \to 0,\, s \neq 0} s\,\Gamma_{\mathbb{C}}(s) = 2$. -/
theorem tendsto_mul_archGammaC_nhdsWithin_zero :
    Tendsto (fun s : ℂ ↦ s * archGammaC s) (nhdsWithin 0 {0}ᶜ) (nhds 2) :=
  Complex.Gammaℂ_residue_zero

/-! ### One-dimensional Gaussian and Hermite-shifted Mellin transforms -/

private theorem hasMellin_exp_neg {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun a : ℝ ↦ (Real.exp (-a) : ℂ)) z (Complex.Gamma z) := by
  have hconv : MellinConvergent (fun a : ℝ ↦ (Real.exp (-a) : ℂ)) z := by
    rw [MellinConvergent]
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr (Complex.GammaIntegral_convergent hz)
    intro a _ha
    simp only [smul_eq_mul, mul_comm]
  refine ⟨hconv, ?_⟩
  rw [mellin, Complex.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro a _ha
  simp only [smul_eq_mul, mul_comm]

private theorem hasMellin_exp_neg_pi_mul {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t : ℝ ↦ (Real.exp (-(Real.pi * t)) : ℂ)) z
      ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z) := by
  obtain ⟨hconv₀, hmel₀⟩ := hasMellin_exp_neg hz
  have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(Real.pi * t)) : ℂ)) z :=
    (MellinConvergent.comp_mul_left
      (f := fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (s := z) Real.pi_pos).mpr hconv₀
  refine ⟨hconv, ?_⟩
  have hmul := mellin_comp_mul_left (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) z Real.pi_pos
  simpa only [hmel₀, smul_eq_mul] using hmul
/-- One-dimensional Gaussian Mellin identity: for $w \in \mathbb{C}$ with $\mathrm{Re}(w) > 0$,
the Mellin transform of $a \mapsto e^{-\pi a^2}$ on $(0, \infty)$ converges and equals
$\frac{1}{2}\,\Gamma_{\mathbb{R}}(w)$. -/
theorem hasMellin_gaussian_half_gammaR {w : ℂ} (hw : 0 < w.re) :
    HasMellin (fun a : ℝ ↦ (Real.exp (-Real.pi * a ^ 2) : ℂ)) w
      ((1 / 2 : ℂ) * Complex.Gammaℝ w) := by
  have hw2 : 0 < (w / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  obtain ⟨hconv_pi, hmel_pi⟩ := hasMellin_exp_neg_pi_mul hw2
  have hfun_eq :
      (fun a : ℝ ↦ (Real.exp (-Real.pi * a ^ 2) : ℂ)) =
        (fun a : ℝ ↦ (Real.exp (-(Real.pi * a ^ (2 : ℝ))) : ℂ)) := by
    funext a
    rw [Real.rpow_two, neg_mul]
  have htwo_ne : (2 : ℝ) ≠ 0 := two_ne_zero
  have hdiv_cast : w / ((2 : ℝ) : ℂ) = w / 2 := by rw [Complex.ofReal_ofNat]
  have hconv_div : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(Real.pi * t)) : ℂ))
      (w / ((2 : ℝ) : ℂ)) := by
    rwa [hdiv_cast]
  have hconv_rpow :
      MellinConvergent (fun a : ℝ ↦ (Real.exp (-(Real.pi * a ^ (2 : ℝ))) : ℂ)) w :=
    (MellinConvergent.comp_rpow
      (f := fun t : ℝ ↦ (Real.exp (-(Real.pi * t)) : ℂ)) (s := w) htwo_ne).mpr hconv_div
  rw [hfun_eq]
  refine ⟨hconv_rpow, ?_⟩
  rw [mellin_comp_rpow (fun t : ℝ ↦ (Real.exp (-(Real.pi * t)) : ℂ)) w (2 : ℝ), hdiv_cast,
    hmel_pi, abs_of_pos two_pos, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    Complex.Gammaℝ_def]
  have hexp_eq : -(w / 2) = -w / 2 := by ring
  rw [hexp_eq]
  ring
/-- Convergence of the one-dimensional Gaussian Mellin integral on $\{w : \mathrm{Re}(w) > 0\}$. -/
theorem mellinConvergent_gaussian_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    MellinConvergent (fun a : ℝ ↦ (Real.exp (-Real.pi * a ^ 2) : ℂ)) w :=
  (hasMellin_gaussian_half_gammaR hw).1
/-- Evaluation of the Gaussian Mellin integral in terms of `archGammaR` on
$\{w : \mathrm{Re}(w) > 0\}$. -/
theorem mellin_gaussian_eq_half_archGammaR {w : ℂ} (hw : 0 < w.re) :
    mellin (fun a : ℝ ↦ (Real.exp (-Real.pi * a ^ 2) : ℂ)) w = (1 / 2 : ℂ) * archGammaR w :=
  (hasMellin_gaussian_half_gammaR hw).2
/-- Hermite-shifted Gaussian Mellin identity: for $d \in \mathbb{N}$ and $w \in \mathbb{C}$ with
$\mathrm{Re}(w + d) > 0$, the Mellin transform of $a \mapsto a^d e^{-\pi a^2}$ converges and
equals $\frac{1}{2}\,\Gamma_{\mathbb{R}}(w + d)$. -/
theorem hasMellin_hermite_gaussian (d : ℕ) {w : ℂ} (hw : 0 < (w + (d : ℂ)).re) :
    HasMellin (fun a : ℝ ↦ (a : ℂ) ^ d * (Real.exp (-Real.pi * a ^ 2) : ℂ)) w
      ((1 / 2 : ℂ) * Complex.Gammaℝ (w + d)) := by
  have hfun :
      (fun a : ℝ ↦ (a : ℂ) ^ d * (Real.exp (-Real.pi * a ^ 2) : ℂ)) =
        (fun a : ℝ ↦ (a : ℂ) ^ (d : ℂ) • (Real.exp (-Real.pi * a ^ 2) : ℂ)) := by
    funext a
    rw [Complex.cpow_natCast, smul_eq_mul]
  obtain ⟨hconv₀, hmel₀⟩ := hasMellin_gaussian_half_gammaR hw
  rw [hfun]
  refine ⟨MellinConvergent.cpow_smul.mpr hconv₀, ?_⟩
  rw [mellin_cpow_smul, hmel₀]
/-- Odd-parity ($d = 1$) Hermite-Gaussian Mellin identity, expressing the transform both as
$\frac{1}{2}\,\Gamma_{\mathbb{R}}(w + 1)$ and in factored $\sqrt{\pi}$ gamma form
$\frac{1}{2\sqrt{\pi}}\,\pi^{-w/2}\,\Gamma\bigl(\frac{w + 1}{2}\bigr)$. -/
theorem hasMellin_odd_gaussian {w : ℂ} (hw : 0 < (w + 1).re) :
    HasMellin (fun a : ℝ ↦ (a : ℂ) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) w
        ((1 / 2 : ℂ) * Complex.Gammaℝ (w + 1)) ∧
      (1 / 2 : ℂ) * Complex.Gammaℝ (w + 1) =
        (1 / (2 * (Real.sqrt Real.pi : ℂ))) * (Real.pi : ℂ) ^ (-w / 2) *
          Complex.Gamma ((w + 1) / 2) := by
  have hm := hasMellin_hermite_gaussian 1 (by simpa only [Nat.cast_one] using hw)
  have hfun :
      (fun a : ℝ ↦ (a : ℂ) ^ 1 * (Real.exp (-Real.pi * a ^ 2) : ℂ)) =
        (fun a : ℝ ↦ (a : ℂ) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) := by
    funext a
    rw [pow_one]
  rw [Nat.cast_one, hfun] at hm
  refine ⟨hm, ?_⟩
  rw [Complex.Gammaℝ_def]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_split : -(w + 1) / 2 = -((1 : ℂ) / 2) + (-w / 2) := by ring
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hpi_half : (Real.pi : ℂ) ^ (-((1 : ℂ) / 2)) = (Real.sqrt Real.pi : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hexp_split, Complex.cpow_add _ _ hpi_ne, hpi_half]
  field_simp [hsqrt_ne]
/-- Convergence of the Hermite-shifted Gaussian Mellin integral on
$\{w : \mathrm{Re}(w + d) > 0\}$. -/
theorem mellinConvergent_hermite_gaussian (d : ℕ) {w : ℂ} (hw : 0 < (w + (d : ℂ)).re) :
    MellinConvergent (fun a : ℝ ↦ (a : ℂ) ^ d * (Real.exp (-Real.pi * a ^ 2) : ℂ)) w :=
  (hasMellin_hermite_gaussian d hw).1
/-- Evaluation of the Hermite-shifted Gaussian Mellin integral in terms of `archGammaR`. -/
theorem mellin_hermite_gaussian_eq (d : ℕ) {w : ℂ} (hw : 0 < (w + (d : ℂ)).re) :
    mellin (fun a : ℝ ↦ (a : ℂ) ^ d * (Real.exp (-Real.pi * a ^ 2) : ℂ)) w =
      (1 / 2 : ℂ) * archGammaR (w + d) :=
  (hasMellin_hermite_gaussian d hw).2

/-! ### Degree-$n$ archimedean local $L$-factors and diagonal Iwasawa matrix zeta integrals -/
/-- Predicate asserting that a shift vector $\delta : \mathrm{Fin}\,n \to \mathbb{N}$ consists of
sign-character parities $\delta_j \in \{0, 1\}$. -/
def IsParityVector {n : ℕ} (δ : Fin n → ℕ) : Prop :=
  ∀ j : Fin n, δ j = 0 ∨ δ j = 1
/-- Definitional unfolding of `IsParityVector`. -/
theorem isParityVector_def {n : ℕ} (δ : Fin n → ℕ) :
    IsParityVector δ = (∀ j : Fin n, δ j = 0 ∨ δ j = 1) := rfl
/-- Predicate asserting that an archimedean spectral tuple $\mu : \mathrm{Fin}\,n \to \mathbb{C}$
is tempered, i.e. $\mathrm{Re}(\mu_j) = 0$ for every $j$. -/
def IsTemperedArchParam {n : ℕ} (μ : Fin n → ℂ) : Prop :=
  ∀ j : Fin n, (μ j).re = 0
/-- Definitional unfolding of `IsTemperedArchParam`. -/
theorem isTemperedArchParam_def {n : ℕ} (μ : Fin n → ℂ) :
    IsTemperedArchParam μ = (∀ j : Fin n, (μ j).re = 0) := rfl
/-- Positive-orthant Iwasawa Mellin normalization constant $c_n = (1 / 2)^n$. -/
noncomputable def archNormConst (n : ℕ) : ℂ := (1 / 2 : ℂ) ^ n
/-- Definitional unfolding of `archNormConst`. -/
theorem archNormConst_def (n : ℕ) : archNormConst n = (1 / 2 : ℂ) ^ n := rfl
/-- Degree-$n$ archimedean local $L$-factor
$L_\infty(s, \mu, \delta) = \prod_{j=0}^{n-1} \Gamma_{\mathbb{R}}(s + \mu_j + \delta_j)$. -/
noncomputable def archLocalL (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin n, Complex.Gammaℝ (s + μ j + δ j)
/-- Definitional unfolding of `archLocalL`. -/
theorem archLocalL_def (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ) (s : ℂ) :
    archLocalL n μ δ s = ∏ j : Fin n, Complex.Gammaℝ (s + μ j + δ j) := rfl
/-- Diagonal Iwasawa Gaussian–Hermite matrix zeta integral
$Z_\infty(s, \mu, \delta)$ formed from the factorwise Mellin transforms at $s + \mu_j$. -/
noncomputable def gaussianIwasawaZeta (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin n, mellin (fun a : ℝ ↦ (a : ℂ) ^ (δ j) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) (s + μ j)
/-- Definitional unfolding of `gaussianIwasawaZeta`. -/
theorem gaussianIwasawaZeta_def (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ) (s : ℂ) :
    gaussianIwasawaZeta n μ δ s =
      ∏ j : Fin n,
        mellin (fun a : ℝ ↦ (a : ℂ) ^ (δ j) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) (s + μ j) := rfl
/-- The zero vector $0 : \mathrm{Fin}\,n \to \mathbb{N}$ is a parity vector in every rank $n$. -/
theorem isParityVector_zero (n : ℕ) : IsParityVector (0 : Fin n → ℕ) :=
  fun _ ↦ Or.inl rfl
/-- The zero spectral tuple $0 : \mathrm{Fin}\,n \to \mathbb{C}$ is tempered in every rank $n$. -/
theorem isTemperedArchParam_zero (n : ℕ) : IsTemperedArchParam (0 : Fin n → ℂ) :=
  fun _ ↦ Complex.zero_re
/-- Nonvanishing of the Iwasawa normalization constant $c_n = (1 / 2)^n \neq 0$. -/
theorem archNormConst_ne_zero (n : ℕ) : archNormConst n ≠ 0 :=
  pow_ne_zero n (one_div_ne_zero two_ne_zero)
/-- Weyl-group invariance of `archLocalL` under simultaneous permutation of $(\mu, \delta)$. -/
theorem archLocalL_comp_perm {n : ℕ} (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (s : ℂ) :
    archLocalL n (μ ∘ σ) (δ ∘ σ) s = archLocalL n μ δ s :=
  Equiv.prod_comp σ (fun j : Fin n ↦ Complex.Gammaℝ (s + μ j + δ j))
/-- Weyl-group invariance of `gaussianIwasawaZeta` under simultaneous permutation of
$(\mu, \delta)$. -/
theorem gaussianIwasawaZeta_comp_perm {n : ℕ} (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (s : ℂ) :
    gaussianIwasawaZeta n (μ ∘ σ) (δ ∘ σ) s = gaussianIwasawaZeta n μ δ s :=
  Equiv.prod_comp σ (fun j : Fin n ↦
    mellin (fun a : ℝ ↦ (a : ℂ) ^ (δ j) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) (s + μ j))
/-- Factorwise Mellin convergence of `gaussianIwasawaZeta` whenever
$\mathrm{Re}(s + \mu_j + \delta_j) > 0$. -/
theorem mellinConvergent_iwasawa_factor {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (j : Fin n) (hj : 0 < (s + μ j + (δ j : ℂ)).re) :
    MellinConvergent
      (fun a : ℝ ↦ (a : ℂ) ^ (δ j) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) (s + μ j) :=
  mellinConvergent_hermite_gaussian (δ j) hj
/-- Exact factorization $Z_\infty(s, \mu, \delta) = c_n\,L_\infty(s, \mu, \delta)$ on the open
half-plane $\{s \in \mathbb{C} \mid \forall j,\, \mathrm{Re}(s + \mu_j + \delta_j) > 0\}$. -/
theorem gaussianIwasawaZeta_eq_mul_archLocalL {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) :
    gaussianIwasawaZeta n μ δ s = archNormConst n * archLocalL n μ δ s := by
  rw [gaussianIwasawaZeta_def, archNormConst_def, archLocalL_def]
  calc
    (∏ j : Fin n,
        mellin (fun a : ℝ ↦ (a : ℂ) ^ (δ j) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) (s + μ j))
      = ∏ j : Fin n, ((1 / 2 : ℂ) * Complex.Gammaℝ (s + μ j + δ j)) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          exact (hasMellin_hermite_gaussian (δ j) (hs j)).2
    _ = (∏ _j : Fin n, (1 / 2 : ℂ)) * ∏ j : Fin n, Complex.Gammaℝ (s + μ j + δ j) :=
          Finset.prod_mul_distrib
    _ = (1 / 2 : ℂ) ^ n * ∏ j : Fin n, Complex.Gammaℝ (s + μ j + δ j) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- Strict nonvanishing of `archLocalL` away from the shifted pole hyperplanes
$s + \mu_j + \delta_j = -2m$ ($m \in \mathbb{N}$). -/
theorem archLocalL_ne_zero_of_ne_poles {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (hs : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    archLocalL n μ δ s ≠ 0 := by
  rw [archLocalL_def]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j _hj
  exact archGammaR_ne_zero (hs j)
/-- Strict nonvanishing of `archLocalL` whenever $\mathrm{Re}(s + \mu_j + \delta_j) > 0$ for
every $j$. -/
theorem archLocalL_ne_zero_of_shifted_re_pos {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) :
    archLocalL n μ δ s ≠ 0 := by
  rw [archLocalL_def]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j _hj
  exact Complex.Gammaℝ_ne_zero_of_re_pos (hs j)
/-- Holomorphicity of `archLocalL` away from the shifted pole hyperplanes
$s + \mu_j + \delta_j = -2m$. -/
theorem differentiableAt_archLocalL_of_ne_poles {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (hs : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    DifferentiableAt ℂ (archLocalL n μ δ) s := by
  refine differentiableAt_finset_prod Finset.univ ?_
  intro j _hj
  have hshift : DifferentiableAt ℂ (fun z : ℂ ↦ z + μ j + (δ j : ℂ)) s :=
    (differentiableAt_id.add_const (μ j)).add_const (δ j : ℂ)
  exact (differentiableAt_archGammaR (hs j)).comp s hshift
/-- Holomorphicity of `archLocalL` whenever $\mathrm{Re}(s + \mu_j + \delta_j) > 0$ for all $j$. -/
theorem differentiableAt_archLocalL_of_shifted_re_pos {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    {s : ℂ} (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) :
    DifferentiableAt ℂ (archLocalL n μ δ) s := by
  refine differentiableAt_archLocalL_of_ne_poles ?_
  intro j m hm
  have hre := hs j
  rw [hm] at hre
  simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
    Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private theorem shifted_re_pos_of_tempered {n : ℕ} {μ : Fin n → ℂ} (hμ : IsTemperedArchParam μ)
    (δ : Fin n → ℕ) {s : ℂ} (hs : 0 < s.re) (j : Fin n) :
    0 < (s + μ j + (δ j : ℂ)).re := by
  simp only [Complex.add_re, hμ j, add_zero, Complex.natCast_re]
  have hδ : (0 : ℝ) ≤ (δ j : ℝ) := Nat.cast_nonneg (δ j)
  linarith
/-- For tempered parameters $\mathrm{Re}(\mu_j) = 0$, `archLocalL n μ δ s` is strictly nonzero
throughout the open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$. -/
theorem archLocalL_tempered_ne_zero_of_re_pos {n : ℕ} {μ : Fin n → ℂ} (hμ : IsTemperedArchParam μ)
    (δ : Fin n → ℕ) {s : ℂ} (hs : 0 < s.re) :
    archLocalL n μ δ s ≠ 0 :=
  archLocalL_ne_zero_of_shifted_re_pos (shifted_re_pos_of_tempered hμ δ hs)
/-- For tempered parameters $\mathrm{Re}(\mu_j) = 0$, `archLocalL n μ δ` is complex-differentiable
at every $s$ with $\mathrm{Re}(s) > 0$. -/
theorem differentiableAt_archLocalL_tempered_of_re_pos {n : ℕ} {μ : Fin n → ℂ}
    (hμ : IsTemperedArchParam μ) (δ : Fin n → ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (archLocalL n μ δ) s :=
  differentiableAt_archLocalL_of_shifted_re_pos (shifted_re_pos_of_tempered hμ δ hs)
/-- Holomorphicity of `archLocalL n μ δ` across $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ for
every tempered parameter $\mu$. -/
theorem differentiableOn_archLocalL_tempered_rightHalfPlane {n : ℕ} {μ : Fin n → ℂ}
    (hμ : IsTemperedArchParam μ) (δ : Fin n → ℕ) :
    DifferentiableOn ℂ (archLocalL n μ δ) {s : ℂ | 0 < s.re} :=
  fun _s hs ↦ (differentiableAt_archLocalL_tempered_of_re_pos hμ δ hs).differentiableWithinAt
/-- Strict nonvanishing of the diagonal Iwasawa Gaussian–Hermite matrix zeta integral on
$\{s \in \mathbb{C} \mid \forall j,\, \mathrm{Re}(s + \mu_j + \delta_j) > 0\}$. -/
theorem gaussianIwasawaZeta_ne_zero_of_shifted_re_pos {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    {s : ℂ} (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) :
    gaussianIwasawaZeta n μ δ s ≠ 0 := by
  rw [gaussianIwasawaZeta_eq_mul_archLocalL hs]
  exact mul_ne_zero (archNormConst_ne_zero n) (archLocalL_ne_zero_of_shifted_re_pos hs)

/-! ### Polynomial-Gaussian pole cancellation and local gamma ratios -/
/-- Binomial polynomial-Gaussian test function
$\phi_{c, d}(a) = (1 - c a^2)\,a^d e^{-\pi a^2}$ on $\mathbb{R}$. -/
noncomputable def binomGaussian (c : ℂ) (d : ℕ) (a : ℝ) : ℂ :=
  (1 - c * (a : ℂ) ^ 2) * (a : ℂ) ^ d * (Real.exp (-Real.pi * a ^ 2) : ℂ)
/-- Definitional unfolding of `binomGaussian`. -/
theorem binomGaussian_def (c : ℂ) (d : ℕ) (a : ℝ) :
    binomGaussian c d a =
      (1 - c * (a : ℂ) ^ 2) * (a : ℂ) ^ d * (Real.exp (-Real.pi * a ^ 2) : ℂ) := rfl
/-- Degree-$m$ archimedean rising-shift polynomial
$P_m(w) = \prod_{k=0}^{m-1} \frac{w + 2k}{2\pi}$ satisfying
$\Gamma_{\mathbb{R}}(w + 2m) = P_m(w)\,\Gamma_{\mathbb{R}}(w)$ away from poles. -/
noncomputable def archShiftPoly (m : ℕ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range m, ((w + 2 * (k : ℂ)) / (2 * (Real.pi : ℂ)))
/-- Definitional unfolding of `archShiftPoly`. -/
theorem archShiftPoly_def (m : ℕ) (w : ℂ) :
    archShiftPoly m w = ∏ k ∈ Finset.range m, ((w + 2 * (k : ℂ)) / (2 * (Real.pi : ℂ))) := rfl
/-- Multi-shifted polynomial-Gaussian diagonal Iwasawa matrix zeta integral
$Z_{\infty, \mathbf{m}}(s, \mu, \delta)$ with even-degree monomial shifts $2 m_j$. -/
noncomputable def hermiteShiftedZeta (n : ℕ) (μ : Fin n → ℂ) (δ m : Fin n → ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin n,
    mellin (fun a : ℝ ↦ (a : ℂ) ^ (δ j + 2 * m j) * (Real.exp (-Real.pi * a ^ 2) : ℂ)) (s + μ j)
/-- Definitional unfolding of `hermiteShiftedZeta`. -/
theorem hermiteShiftedZeta_def (n : ℕ) (μ : Fin n → ℂ) (δ m : Fin n → ℕ) (s : ℂ) :
    hermiteShiftedZeta n μ δ m s =
      ∏ j : Fin n,
        mellin (fun a : ℝ ↦ (a : ℂ) ^ (δ j + 2 * m j) * (Real.exp (-Real.pi * a ^ 2) : ℂ))
          (s + μ j) := rfl
/-- Entire polynomial multiplier $Q_{\mathbf{m}}(s, \mu, \delta)$ measuring the normalized ratio
$Z_{\infty, \mathbf{m}}(s, \mu, \delta) / L_\infty(s, \mu, \delta)$. -/
noncomputable def archPolyMultiplier (n : ℕ) (μ : Fin n → ℂ) (δ m : Fin n → ℕ) (s : ℂ) : ℂ :=
  archNormConst n * ∏ j : Fin n, archShiftPoly (m j) (s + μ j + δ j)
/-- Definitional unfolding of `archPolyMultiplier`. -/
theorem archPolyMultiplier_def (n : ℕ) (μ : Fin n → ℂ) (δ m : Fin n → ℕ) (s : ℂ) :
    archPolyMultiplier n μ δ m s =
      archNormConst n * ∏ j : Fin n, archShiftPoly (m j) (s + μ j + δ j) := rfl
/-- Archimedean root-number phase $\varepsilon_\infty(\delta) = \prod_{j=0}^{n-1} i^{\delta_j}$. -/
noncomputable def archRootNumber (n : ℕ) (δ : Fin n → ℕ) : ℂ :=
  ∏ j : Fin n, Complex.I ^ (δ j)
/-- Definitional unfolding of `archRootNumber`. -/
theorem archRootNumber_def (n : ℕ) (δ : Fin n → ℕ) :
    archRootNumber n δ = ∏ j : Fin n, Complex.I ^ (δ j) := rfl
/-- Degree-$n$ archimedean local functional-equation gamma ratio
$\gamma_\infty(s, \mu, \delta) = \prod_{j=0}^{n-1} i^{\delta_j}
\Gamma_{\mathbb{R}}(1 - s - \mu_j + \delta_j) / \Gamma_{\mathbb{R}}(s + \mu_j + \delta_j)$. -/
noncomputable def archGammaRatio (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin n,
    (Complex.I ^ (δ j)) * Complex.Gammaℝ (1 - s - μ j + δ j) /
      Complex.Gammaℝ (s + μ j + δ j)
/-- Definitional unfolding of `archGammaRatio`. -/
theorem archGammaRatio_def (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ) (s : ℂ) :
    archGammaRatio n μ δ s =
      ∏ j : Fin n,
        (Complex.I ^ (δ j)) * Complex.Gammaℝ (1 - s - μ j + δ j) /
          Complex.Gammaℝ (s + μ j + δ j) := rfl
/-- Origin pole-cancellation identity
$(w / 2)\,\Gamma_{\mathbb{R}}(w) = \pi\,\Gamma_{\mathbb{R}}(w + 2)$ for $w \neq 0$. -/
theorem mul_archGammaR_eq_pi_mul_add_two {w : ℂ} (hw : w ≠ 0) :
    (w / 2) * archGammaR w = (Real.pi : ℂ) * archGammaR (w + 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [archGammaR_add_two hw]
  field_simp [hpi]
/-- Value of the pole-cancelled right-hand side $\pi\,\Gamma_{\mathbb{R}}(0 + 2) = 1$ at $w = 0$. -/
theorem pi_mul_archGammaR_two : (Real.pi : ℂ) * archGammaR (0 + 2) = 1 := by
  rw [zero_add, archGammaR_two]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
/-- Mellin transform of the binomial polynomial-Gaussian $\phi_{c, d}$ on
$\{w : \mathrm{Re}(w + d) > 0\}$. -/
theorem hasMellin_binomGaussian (c : ℂ) (d : ℕ) {w : ℂ} (hw : 0 < (w + (d : ℂ)).re) :
    HasMellin (binomGaussian c d) w
      ((1 / 2 : ℂ) * (1 - c * (w + d) / (2 * (Real.pi : ℂ))) * archGammaR (w + d)) := by
  have hw_re : 0 < w.re + (d : ℝ) := by
    simpa only [Complex.add_re, Complex.natCast_re] using hw
  have hw2 : 0 < (w + ((d + 2 : ℕ) : ℂ)).re := by
    push_cast
    simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
    linarith
  obtain ⟨hc₀, hm₀⟩ := hasMellin_hermite_gaussian d hw
  obtain ⟨hc₂, hm₂⟩ := hasMellin_hermite_gaussian (d + 2) hw2
  obtain ⟨hc_sc, hm_sc⟩ := hasMellin_const_smul hc₂ c
  have hsub := hasMellin_sub hc₀ hc_sc
  have hfun_eq :
      (fun a : ℝ ↦
          (a : ℂ) ^ d * (Real.exp (-Real.pi * a ^ 2) : ℂ) -
            c • ((a : ℂ) ^ (d + 2) * (Real.exp (-Real.pi * a ^ 2) : ℂ))) =
        binomGaussian c d := by
    funext a
    rw [binomGaussian_def, smul_eq_mul, pow_add]
    ring
  have hwd_ne : w + (d : ℂ) ≠ 0 := by
    intro hzero
    rw [hzero, Complex.zero_re] at hw
    exact lt_irrefl 0 hw
  have hshift_cast : w + ((d + 2 : ℕ) : ℂ) = (w + (d : ℂ)) + 2 := by
    push_cast
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hfun_eq] at hsub
  refine ⟨hsub.1, ?_⟩
  rw [hsub.2, hm₀, hm_sc, hm₂, smul_eq_mul, hshift_cast, ← archGammaR_eq_gammaR,
    ← archGammaR_eq_gammaR, archGammaR_add_two hwd_ne]
  field_simp [hpi]
/-- Godement–Jacquet binomial cancellation at $c = 2\pi / w_0$ ($w_0 \neq 0$), multiplying
$\frac{1}{2}\Gamma_{\mathbb{R}}(w + d)$ by the linear factor $1 - (w + d) / w_0$. -/
theorem hasMellin_binomGaussian_cancel {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (d : ℕ) {w : ℂ}
    (hw : 0 < (w + (d : ℂ)).re) :
    HasMellin (binomGaussian (2 * (Real.pi : ℂ) / w₀) d) w
      ((1 / 2 : ℂ) * (1 - (w + d) / w₀) * archGammaR (w + d)) := by
  have hm := hasMellin_binomGaussian (2 * (Real.pi : ℂ) / w₀) d hw
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff :
      2 * (Real.pi : ℂ) / w₀ * (w + d) / (2 * (Real.pi : ℂ)) = (w + d) / w₀ := by
    field_simp [hpi, hw₀]
  rwa [hcoeff] at hm
/-- Iterated step-two recurrence $\Gamma_{\mathbb{R}}(w + 2m) = P_m(w)\,\Gamma_{\mathbb{R}}(w)$
whenever $w + 2k \neq 0$ for all $k < m$. -/
theorem archGammaR_add_two_mul_nat (m : ℕ) {w : ℂ}
    (hw : ∀ k : ℕ, k < m → w + 2 * (k : ℂ) ≠ 0) :
    archGammaR (w + 2 * (m : ℂ)) = archShiftPoly m w * archGammaR w := by
  induction m with
  | zero =>
      simp only [archShiftPoly_def, Finset.range_zero, Finset.prod_empty, Nat.cast_zero, mul_zero,
        add_zero, one_mul]
  | succ m ihm =>
      have hw_prev : ∀ k : ℕ, k < m → w + 2 * (k : ℂ) ≠ 0 :=
        fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
      have hw_top : w + 2 * (m : ℂ) ≠ 0 := hw m (Nat.lt_succ_self m)
      have hstep : w + 2 * ((m + 1 : ℕ) : ℂ) = (w + 2 * (m : ℂ)) + 2 := by
        push_cast
        ring
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [hstep, archGammaR_add_two hw_top, ihm hw_prev]
      conv_rhs => rw [archShiftPoly_def, Finset.prod_range_succ, ← archShiftPoly_def]
      field_simp [hpi]
/-- Entireness of the degree-$m$ archimedean shift polynomial $P_m$ on $\mathbb{C}$. -/
theorem differentiable_archShiftPoly (m : ℕ) : Differentiable ℂ (archShiftPoly m) := by
  intro w
  refine differentiableAt_finset_prod (Finset.range m) ?_
  intro k _hk
  exact (differentiableAt_id.add_const (2 * (k : ℂ))).div_const (2 * (Real.pi : ℂ))
/-- Entireness of the multi-factor polynomial multiplier $Q_{\mathbf{m}}(\cdot, \mu, \delta)$ on
all of $\mathbb{C}$. -/
theorem differentiable_archPolyMultiplier (n : ℕ) (μ : Fin n → ℂ) (δ m : Fin n → ℕ) :
    Differentiable ℂ (archPolyMultiplier n μ δ m) := by
  intro s
  refine DifferentiableAt.const_mul ?_ (archNormConst n)
  refine differentiableAt_finset_prod Finset.univ ?_
  intro j _hj
  refine differentiableAt_finset_prod (Finset.range (m j)) ?_
  intro k _hk
  exact (((differentiableAt_id.add_const (μ j)).add_const (δ j : ℂ)).add_const
    (2 * (k : ℂ))).div_const (2 * (Real.pi : ℂ))
/-- Evaluation of `hermiteShiftedZeta` in terms of shifted `archGammaR` factors on the expanded
half-plane where $\mathrm{Re}(s + \mu_j + \delta_j + 2 m_j) > 0$ for every $j$. -/
theorem hermiteShiftedZeta_eq_shifted_gamma {n : ℕ} {μ : Fin n → ℂ} {δ m : Fin n → ℕ} {s : ℂ}
    (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ) + 2 * (m j : ℂ)).re) :
    hermiteShiftedZeta n μ δ m s =
      archNormConst n * ∏ j : Fin n, archGammaR (s + μ j + δ j + 2 * (m j : ℂ)) := by
  rw [hermiteShiftedZeta_def, archNormConst_def]
  calc
    (∏ j : Fin n,
        mellin (fun a : ℝ ↦ (a : ℂ) ^ (δ j + 2 * m j) * (Real.exp (-Real.pi * a ^ 2) : ℂ))
          (s + μ j))
      = ∏ j : Fin n, ((1 / 2 : ℂ) * archGammaR (s + μ j + δ j + 2 * (m j : ℂ))) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          have hcast :
              s + μ j + ((δ j + 2 * m j : ℕ) : ℂ) = s + μ j + (δ j : ℂ) + 2 * (m j : ℂ) := by
            push_cast
            ring
          have hj_re : 0 < (s + μ j + ((δ j + 2 * m j : ℕ) : ℂ)).re := by
            rw [hcast]
            exact hs j
          rw [mellin_hermite_gaussian_eq (δ j + 2 * m j) hj_re, hcast]
    _ = (∏ _j : Fin n, (1 / 2 : ℂ)) *
          ∏ j : Fin n, archGammaR (s + μ j + δ j + 2 * (m j : ℂ)) :=
          Finset.prod_mul_distrib
    _ = (1 / 2 : ℂ) ^ n * ∏ j : Fin n, archGammaR (s + μ j + δ j + 2 * (m j : ℂ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- Normalized polynomial ratio identity
$Z_{\infty, \mathbf{m}}(s, \mu, \delta) / L_\infty(s, \mu, \delta) = Q_{\mathbf{m}}(s, \mu, \delta)$
on $\{s \in \mathbb{C} \mid \forall j,\, \mathrm{Re}(s + \mu_j + \delta_j) > 0\}$. -/
theorem hermiteShiftedZeta_div_archLocalL {n : ℕ} {μ : Fin n → ℂ} {δ m : Fin n → ℕ} {s : ℂ}
    (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) :
    hermiteShiftedZeta n μ δ m s / archLocalL n μ δ s =
      archPolyMultiplier n μ δ m s := by
  have hs_shift : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ) + 2 * (m j : ℂ)).re := by
    intro j
    have hj : 0 < s.re + (μ j).re + (δ j : ℝ) := by
      simpa only [Complex.add_re, Complex.natCast_re] using hs j
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    have hm_nonneg : (0 : ℝ) ≤ (m j : ℝ) := Nat.cast_nonneg (m j)
    linarith
  have hno_pole : ∀ (j : Fin n) (k : ℕ), k < m j → s + μ j + (δ j : ℂ) + 2 * (k : ℂ) ≠ 0 := by
    intro j k _hk hzero
    have hj : 0 < s.re + (μ j).re + (δ j : ℝ) := by
      simpa only [Complex.add_re, Complex.natCast_re] using hs j
    have hre : (s + μ j + (δ j : ℂ) + 2 * (k : ℂ)).re = 0 := by
      rw [hzero, Complex.zero_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hL_ne : archLocalL n μ δ s ≠ 0 := archLocalL_ne_zero_of_shifted_re_pos hs
  rw [div_eq_iff hL_ne, hermiteShiftedZeta_eq_shifted_gamma hs_shift, archPolyMultiplier_def,
    archLocalL_def, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  rw [archGammaR_add_two_mul_nat (m j) (hno_pole j), archGammaR_eq_gammaR]
/-- Pointwise nonvanishing polynomial-Gaussian existence (Godement–Jacquet §7.2): at every point
$s_0 \in \mathbb{C}$ (including poles of `archLocalL`), there exists an even-degree shift vector
$\mathbf{m} : \mathrm{Fin}\,n \to \mathbb{N}$ whose Mellin factors all converge at $s_0$ and whose
matrix zeta integral `hermiteShiftedZeta n μ δ m` is holomorphic and nonzero at $s_0$. -/
theorem exists_hermiteShiftedZeta_holomorphic_ne_zero (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (s₀ : ℂ) :
    ∃ m : Fin n → ℕ,
      (∀ j : Fin n,
        MellinConvergent
          (fun a : ℝ ↦ (a : ℂ) ^ (δ j + 2 * m j) * (Real.exp (-Real.pi * a ^ 2) : ℂ))
          (s₀ + μ j)) ∧
      DifferentiableAt ℂ (hermiteShiftedZeta n μ δ m) s₀ ∧
      hermiteShiftedZeta n μ δ m s₀ ≠ 0 := by
  let m : Fin n → ℕ := fun j ↦ Nat.floor (-(s₀ + μ j + (δ j : ℂ)).re) + 1
  have hs₀_re : ∀ j : Fin n, 0 < (s₀ + μ j + (δ j : ℂ) + 2 * (m j : ℂ)).re := by
    intro j
    have hfl : -(s₀.re + (μ j).re + (δ j : ℝ)) < ((m j : ℕ) : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_add, Nat.cast_one]
      simpa only [Complex.add_re, Complex.natCast_re] using
        Nat.lt_floor_add_one (-(s₀ + μ j + (δ j : ℂ)).re)
    have hm_pos : (1 : ℝ) ≤ ((m j : ℕ) : ℝ) := by
      dsimp only [m]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  refine ⟨m, ?_, ?_, ?_⟩
  · intro j
    have hcast :
        s₀ + μ j + ((δ j + 2 * m j : ℕ) : ℂ) = s₀ + μ j + (δ j : ℂ) + 2 * (m j : ℂ) := by
      push_cast
      ring
    have hre : 0 < (s₀ + μ j + ((δ j + 2 * m j : ℕ) : ℂ)).re := by
      rw [hcast]
      exact hs₀_re j
    exact mellinConvergent_hermite_gaussian (δ j + 2 * m j) hre
  · let U : Set ℂ := {s : ℂ | ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ) + 2 * (m j : ℂ)).re}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ j : Fin n, {s : ℂ | 0 < (s + μ j + (δ j : ℂ) + 2 * (m j : ℂ)).re} := by
        ext s
        simp only [U, Set.mem_ofPred_eq, mem_iInter]
      rw [hU_eq]
      refine isOpen_iInter_of_finite ?_
      intro j
      refine isOpen_lt continuous_const ?_
      exact Complex.continuous_re.comp
        (((continuous_id.add continuous_const).add continuous_const).add continuous_const)
    have hev : hermiteShiftedZeta n μ δ m =ᶠ[nhds s₀]
        (fun s : ℂ ↦
          archNormConst n *
            ∏ j ∈ (Finset.univ : Finset (Fin n)),
              archGammaR (s + μ j + δ j + 2 * (m j : ℂ))) := by
      filter_upwards [hU_open.mem_nhds hs₀_re] with s hsU
      exact hermiteShiftedZeta_eq_shifted_gamma hsU
    have hdiff_rhs : DifferentiableAt ℂ
        (fun s : ℂ ↦
          archNormConst n *
            ∏ j ∈ (Finset.univ : Finset (Fin n)),
              archGammaR (s + μ j + δ j + 2 * (m j : ℂ))) s₀ := by
      refine DifferentiableAt.const_mul ?_ (archNormConst n)
      refine differentiableAt_finset_prod Finset.univ ?_
      intro j _hj
      have hshift : DifferentiableAt ℂ (fun s : ℂ ↦ s + μ j + (δ j : ℂ) + 2 * (m j : ℂ)) s₀ :=
        ((differentiableAt_id.add_const (μ j)).add_const (δ j : ℂ)).add_const (2 * (m j : ℂ))
      exact (differentiableAt_archGammaR_of_re_pos (hs₀_re j)).comp s₀ hshift
    exact hdiff_rhs.congr_of_eventuallyEq hev
  · rw [hermiteShiftedZeta_eq_shifted_gamma hs₀_re]
    refine mul_ne_zero (archNormConst_ne_zero n) ?_
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j _hj
    exact archGammaR_ne_zero_of_re_pos (hs₀_re j)

/-! ### Local gamma ratio functional equation, involutivity, and critical-line unitarity -/
/-- Exponent-sum formula $\varepsilon_\infty(\delta) = i^{\sum_j \delta_j}$ for `archRootNumber`. -/
theorem archRootNumber_eq_pow_sum (n : ℕ) (δ : Fin n → ℕ) :
    archRootNumber n δ = Complex.I ^ (∑ j : Fin n, δ j) := by
  rw [archRootNumber_def, Finset.prod_pow_eq_pow_sum]
/-- Square identity $\varepsilon_\infty(\delta)^2 = (-1)^{\sum_j \delta_j}$. -/
theorem archRootNumber_sq (n : ℕ) (δ : Fin n → ℕ) :
    (archRootNumber n δ) ^ 2 = (-1 : ℂ) ^ (∑ j : Fin n, δ j) := by
  rw [archRootNumber_eq_pow_sum, ← pow_mul, mul_comm, pow_mul, Complex.I_sq]
/-- Weyl-group permutation invariance of `archGammaRatio`. -/
theorem archGammaRatio_comp_perm {n : ℕ} (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (s : ℂ) :
    archGammaRatio n (μ ∘ σ) (δ ∘ σ) s = archGammaRatio n μ δ s :=
  Equiv.prod_comp σ (fun j : Fin n ↦
    (Complex.I ^ (δ j)) * Complex.Gammaℝ (1 - s - μ j + δ j) /
      Complex.Gammaℝ (s + μ j + δ j))
/-- Local functional-equation proportionality
$\gamma_\infty(s, \mu, \delta)\,L_\infty(s, \mu, \delta) =
\varepsilon_\infty(\delta)\,L_\infty(1 - s, -\mu, \delta)$ whenever every denominator factor is
nonzero. -/
theorem archGammaRatio_mul_archLocalL {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (hs : ∀ j : Fin n, Complex.Gammaℝ (s + μ j + δ j) ≠ 0) :
    archGammaRatio n μ δ s * archLocalL n μ δ s =
      archRootNumber n δ * archLocalL n (-μ) δ (1 - s) := by
  rw [archGammaRatio_def, archLocalL_def, archRootNumber_def, archLocalL_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  have harg : (1 - s) + (-μ) j + (δ j : ℂ) = 1 - s - μ j + (δ j : ℂ) := by
    simp only [Pi.neg_apply]
    ring
  rw [harg, div_mul_cancel₀ _ (hs j)]
/-- Local gamma involutivity: away from zeros and poles of the constituent gamma factors,
$\gamma_\infty(s, \mu, \delta)\,\gamma_\infty(1 - s, -\mu, \delta) = (-1)^{\sum_j \delta_j}$. -/
theorem archGammaRatio_mul_dual {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (h₁ : ∀ j : Fin n, Complex.Gammaℝ (s + μ j + δ j) ≠ 0)
    (h₂ : ∀ j : Fin n, Complex.Gammaℝ (1 - s - μ j + δ j) ≠ 0) :
    archGammaRatio n μ δ s * archGammaRatio n (-μ) δ (1 - s) =
      (-1 : ℂ) ^ (∑ j : Fin n, δ j) := by
  rw [archGammaRatio_def, archGammaRatio_def, ← Finset.prod_mul_distrib]
  calc
    (∏ j : Fin n,
        ((Complex.I ^ (δ j)) * Complex.Gammaℝ (1 - s - μ j + δ j) /
            Complex.Gammaℝ (s + μ j + δ j)) *
          ((Complex.I ^ (δ j)) * Complex.Gammaℝ (1 - (1 - s) - (-μ) j + δ j) /
            Complex.Gammaℝ ((1 - s) + (-μ) j + δ j)))
      = ∏ j : Fin n, (-1 : ℂ) ^ (δ j) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          have hnum : 1 - (1 - s) - (-μ) j + (δ j : ℂ) = s + μ j + (δ j : ℂ) := by
            simp only [Pi.neg_apply]
            ring
          have hden : (1 - s) + (-μ) j + (δ j : ℂ) = 1 - s - μ j + (δ j : ℂ) := by
            simp only [Pi.neg_apply]
            ring
          have hj₁ := h₁ j
          have hj₂ := h₂ j
          have hI : Complex.I ^ (δ j) * Complex.I ^ (δ j) = (-1 : ℂ) ^ (δ j) := by
            rw [← mul_pow, Complex.I_mul_I]
          rw [hnum, hden]
          calc
            ((Complex.I ^ (δ j)) * Complex.Gammaℝ (1 - s - μ j + δ j) /
                Complex.Gammaℝ (s + μ j + δ j)) *
              ((Complex.I ^ (δ j)) * Complex.Gammaℝ (s + μ j + δ j) /
                Complex.Gammaℝ (1 - s - μ j + δ j))
              = (Complex.I ^ (δ j) * Complex.I ^ (δ j)) *
                  (Complex.Gammaℝ (1 - s - μ j + δ j) / Complex.Gammaℝ (1 - s - μ j + δ j)) *
                  (Complex.Gammaℝ (s + μ j + δ j) / Complex.Gammaℝ (s + μ j + δ j)) := by
                  field_simp [hj₁, hj₂]
            _ = (-1 : ℂ) ^ (δ j) := by
                  rw [hI, div_self hj₂, div_self hj₁, mul_one, mul_one]
    _ = (-1 : ℂ) ^ (∑ j : Fin n, δ j) := by
          rw [Finset.prod_pow_eq_pow_sum]
/-- Pole-complement formulation of local gamma involutivity away from $-2\mathbb{N}$. -/
theorem archGammaRatio_mul_dual_of_ne_poles {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} {s : ℂ}
    (h₁ : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ)))
    (h₂ : ∀ (j : Fin n) (m : ℕ), 1 - s - μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    archGammaRatio n μ δ s * archGammaRatio n (-μ) δ (1 - s) =
      (-1 : ℂ) ^ (∑ j : Fin n, δ j) :=
  archGammaRatio_mul_dual (fun j ↦ archGammaR_ne_zero (h₁ j)) (fun j ↦ archGammaR_ne_zero (h₂ j))
/-- Unconditional critical-strip local gamma involutivity for tempered parameters on
$0 < \mathrm{Re}(s) < 1$. -/
theorem archGammaRatio_mul_dual_of_strip {n : ℕ} {μ : Fin n → ℂ} (hμ : IsTemperedArchParam μ)
    (δ : Fin n → ℕ) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archGammaRatio n μ δ s * archGammaRatio n (-μ) δ (1 - s) =
      (-1 : ℂ) ^ (∑ j : Fin n, δ j) := by
  refine archGammaRatio_mul_dual ?_ ?_
  · intro j
    exact Complex.Gammaℝ_ne_zero_of_re_pos (shifted_re_pos_of_tempered hμ δ hs₀ j)
  · intro j
    have hre : 0 < (1 - s - μ j + (δ j : ℂ)).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hμ j, sub_zero,
        Complex.natCast_re]
      have hδ : (0 : ℝ) ≤ (δ j : ℝ) := Nat.cast_nonneg (δ j)
      linarith
    exact Complex.Gammaℝ_ne_zero_of_re_pos hre
/-- Critical-line unitarity $|\gamma_\infty(1/2 + i t, \mu, \delta)| = 1$ for every tempered
parameter $\mu$ and real spectral height $t \in \mathbb{R}$. -/
theorem norm_archGammaRatio_criticalLine {n : ℕ} {μ : Fin n → ℂ} (hμ : IsTemperedArchParam μ)
    (δ : Fin n → ℕ) (t : ℝ) :
    ‖archGammaRatio n μ δ ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ = 1 := by
  rw [archGammaRatio_def, norm_prod]
  refine Finset.prod_eq_one ?_
  intro j _hj
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have hconj_arg : 1 - s - μ j + (δ j : ℂ) = conj (s + μ j + (δ j : ℂ)) := by
    apply Complex.ext
    · simp only [s, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, sub_zero, hμ j, Complex.natCast_re, Complex.conj_re]
      ring
    · simp only [s, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im,
        Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re,
        mul_zero, one_mul, zero_add, Complex.natCast_im, add_zero, Complex.conj_im]
      ring
  have hs_re : 0 < s.re := by
    have hs_val : s.re = 1 / 2 := by
      simp only [s, Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im]
      ring
    linarith
  have hden_ne : ‖Complex.Gammaℝ (s + μ j + δ j)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (Complex.Gammaℝ_ne_zero_of_re_pos (shifted_re_pos_of_tempered hμ δ hs_re j))
  rw [hconj_arg, Complex.Gammaℝ_conj, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow,
    one_mul, Complex.norm_conj, div_self hden_ne]

/-! ### Concrete rank-2 and rank-3 automorphic archimedean witnesses -/
/-- Rank-$2$ spherical Maass principal series spectral parameter
$\mu^{\mathrm{Maass}}(r) = (i r, -i r)$ on $\mathrm{GL}_2(\mathbb{R})$. -/
noncomputable def maassSpectralParams (r : ℝ) : Fin 2 → ℂ :=
  ![Complex.I * (r : ℂ), -(Complex.I * (r : ℂ))]
/-- Definitional unfolding of `maassSpectralParams`. -/
theorem maassSpectralParams_def (r : ℝ) :
    maassSpectralParams r = ![Complex.I * (r : ℂ), -(Complex.I * (r : ℂ))] := rfl
/-- Rank-$2$ spherical parity vector $\delta^{\mathrm{Maass}} = (0, 0)$. -/
def maassParity : Fin 2 → ℕ := ![0, 0]
/-- Definitional unfolding of `maassParity`. -/
theorem maassParity_def : maassParity = ![0, 0] := rfl
/-- Rank-$2$ weight-$k$ holomorphic discrete series spectral parameter
$\mu^{\mathrm{DS}}(k) = ((k - 1)/2, (k - 1)/2)$ on $\mathrm{GL}_2(\mathbb{R})$. -/
noncomputable def discreteSeriesParams (k : ℕ) : Fin 2 → ℂ :=
  ![((k : ℂ) - 1) / 2, ((k : ℂ) - 1) / 2]
/-- Definitional unfolding of `discreteSeriesParams`. -/
theorem discreteSeriesParams_def (k : ℕ) :
    discreteSeriesParams k = ![((k : ℂ) - 1) / 2, ((k : ℂ) - 1) / 2] := rfl
/-- Rank-$2$ discrete series parity vector $\delta^{\mathrm{DS}} = (0, 1)$. -/
def discreteSeriesParity : Fin 2 → ℕ := ![0, 1]
/-- Definitional unfolding of `discreteSeriesParity`. -/
theorem discreteSeriesParity_def : discreteSeriesParity = ![0, 1] := rfl
/-- Rank-$3$ tempered $\mathrm{SL}_3$-type spectral parameter
$\mu^{(3)} = (i, 2i, -3i)$ on $\mathrm{GL}_3(\mathbb{R})$. -/
noncomputable def rankThreeTemperedParams : Fin 3 → ℂ :=
  ![Complex.I, 2 * Complex.I, -(3 * Complex.I)]
/-- Definitional unfolding of `rankThreeTemperedParams`. -/
theorem rankThreeTemperedParams_def :
    rankThreeTemperedParams = ![Complex.I, 2 * Complex.I, -(3 * Complex.I)] := rfl
/-- Rank-$3$ parity vector $\delta^{(3)} = (0, 0, 1)$. -/
def rankThreeParity : Fin 3 → ℕ := ![0, 0, 1]
/-- Definitional unfolding of `rankThreeParity`. -/
theorem rankThreeParity_def : rankThreeParity = ![0, 0, 1] := rfl
/-- Temperedness of `maassSpectralParams r` for every $r \in \mathbb{R}$. -/
theorem isTemperedArchParam_maassSpectralParams (r : ℝ) :
    IsTemperedArchParam (maassSpectralParams r) := by
  intro j
  fin_cases j
  · simp only [maassSpectralParams_def, Fin.zero_eta, Matrix.cons_val_zero, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_self]
  · simp only [maassSpectralParams_def, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, neg_zero]
/-- `maassParity` is a valid parity vector in $\{0, 1\}^2$. -/
theorem isParityVector_maassParity : IsParityVector maassParity := by
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inl rfl
/-- Explicit product expansion
$L_\infty(s, \mu^{\mathrm{Maass}}(r), \delta^{\mathrm{Maass}}) =
\Gamma_{\mathbb{R}}(s + i r)\,\Gamma_{\mathbb{R}}(s - i r)$. -/
theorem archLocalL_maass_eq (r : ℝ) (s : ℂ) :
    archLocalL 2 (maassSpectralParams r) maassParity s =
      Complex.Gammaℝ (s + Complex.I * r) * Complex.Gammaℝ (s - Complex.I * r) := by
  rw [archLocalL_def, Fin.prod_univ_two]
  simp only [maassSpectralParams_def, maassParity_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_zero, add_zero, sub_eq_add_neg]
/-- Right half-plane nonvanishing of the spherical Maass archimedean $L$-factor. -/
theorem archLocalL_maass_ne_zero (r : ℝ) {s : ℂ} (hs : 0 < s.re) :
    archLocalL 2 (maassSpectralParams r) maassParity s ≠ 0 :=
  archLocalL_tempered_ne_zero_of_re_pos (isTemperedArchParam_maassSpectralParams r) maassParity hs
/-- Right half-plane holomorphicity of the spherical Maass archimedean $L$-factor. -/
theorem differentiableAt_archLocalL_maass (r : ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (archLocalL 2 (maassSpectralParams r) maassParity) s :=
  differentiableAt_archLocalL_tempered_of_re_pos
    (isTemperedArchParam_maassSpectralParams r) maassParity hs
/-- Weyl self-duality $-\mu^{\mathrm{Maass}}(r) = \mu^{\mathrm{Maass}}(r) \circ (0\,1)$. -/
theorem neg_maassSpectralParams_eq_comp_swap (r : ℝ) :
    -maassSpectralParams r = maassSpectralParams r ∘ Equiv.swap (0 : Fin 2) 1 := by
  funext j
  fin_cases j
  · simp only [Pi.neg_apply, Function.comp_apply, Equiv.swap_apply_left, maassSpectralParams_def,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp only [Pi.neg_apply, Function.comp_apply, Equiv.swap_apply_right, maassSpectralParams_def,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
/-- Self-duality of `archGammaRatio` for the spherical Maass parameter. -/
theorem archGammaRatio_maass_self_dual (r : ℝ) (s : ℂ) :
    archGammaRatio 2 (-maassSpectralParams r) maassParity s =
      archGammaRatio 2 (maassSpectralParams r) maassParity s := by
  have hpar : maassParity = maassParity ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j
    fin_cases j
    · rfl
    · rfl
  rw [neg_maassSpectralParams_eq_comp_swap r]
  conv_lhs => rw [hpar]
  exact archGammaRatio_comp_perm (maassSpectralParams r) maassParity (Equiv.swap 0 1) s
/-- Un-negated self-dual involutivity
$\gamma_\infty(s, \mu^{\mathrm{Maass}}(r), \delta^{\mathrm{Maass}})\,
\gamma_\infty(1 - s, \mu^{\mathrm{Maass}}(r), \delta^{\mathrm{Maass}}) = 1$ away from poles. -/
theorem archGammaRatio_maass_mul_one_sub (r : ℝ) {s : ℂ}
    (h₁ : ∀ j : Fin 2, Complex.Gammaℝ (s + maassSpectralParams r j + maassParity j) ≠ 0)
    (h₂ : ∀ j : Fin 2, Complex.Gammaℝ (1 - s - maassSpectralParams r j + maassParity j) ≠ 0) :
    archGammaRatio 2 (maassSpectralParams r) maassParity s *
        archGammaRatio 2 (maassSpectralParams r) maassParity (1 - s) = 1 := by
  rw [← archGammaRatio_maass_self_dual r (1 - s), archGammaRatio_mul_dual h₁ h₂, Fin.sum_univ_two]
  simp only [maassParity_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, pow_zero]
/-- Unconditional critical-strip self-dual involutivity for the spherical Maass gamma ratio on
$0 < \mathrm{Re}(s) < 1$. -/
theorem archGammaRatio_maass_mul_one_sub_of_strip (r : ℝ) {s : ℂ} (hs₀ : 0 < s.re)
    (hs₁ : s.re < 1) :
    archGammaRatio 2 (maassSpectralParams r) maassParity s *
        archGammaRatio 2 (maassSpectralParams r) maassParity (1 - s) = 1 := by
  rw [← archGammaRatio_maass_self_dual r (1 - s),
    archGammaRatio_mul_dual_of_strip (isTemperedArchParam_maassSpectralParams r) maassParity
      hs₀ hs₁,
    Fin.sum_univ_two]
  simp only [maassParity_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, pow_zero]
/-- `discreteSeriesParity` is a valid parity vector in $\{0, 1\}^2$. -/
theorem isParityVector_discreteSeriesParity : IsParityVector discreteSeriesParity := by
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl
/-- Legendre duplication collapse for weight-$k$ holomorphic discrete series on
$\mathrm{GL}_2(\mathbb{R})$:
$L_\infty(s, \mu^{\mathrm{DS}}(k), \delta^{\mathrm{DS}}) = \Gamma_{\mathbb{C}}(s + (k - 1)/2)$
identically for all $k \in \mathbb{N}$ and $s \in \mathbb{C}$. -/
theorem archLocalL_discreteSeries_eq_gammaC (k : ℕ) (s : ℂ) :
    archLocalL 2 (discreteSeriesParams k) discreteSeriesParity s =
      Complex.Gammaℂ (s + ((k : ℂ) - 1) / 2) := by
  rw [archLocalL_def, Fin.prod_univ_two]
  simp only [discreteSeriesParams_def, discreteSeriesParity_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, add_zero]
  exact Complex.Gammaℝ_mul_Gammaℝ_add_one (s + ((k : ℂ) - 1) / 2)
/-- Nonvanishing of the weight-$k$ discrete series archimedean $L$-factor on the shifted half-plane
$\{s \in \mathbb{C} : -((k - 1) / 2) < \mathrm{Re}(s)\}$. -/
theorem archLocalL_discreteSeries_ne_zero (k : ℕ) {s : ℂ}
    (hs : -(((k : ℝ) - 1) / 2) < s.re) :
    archLocalL 2 (discreteSeriesParams k) discreteSeriesParity s ≠ 0 := by
  rw [archLocalL_discreteSeries_eq_gammaC, ← archGammaC_eq_gammaC]
  refine archGammaC_ne_zero_of_re_pos ?_
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
    Complex.one_re]
  linarith
/-- Holomorphicity of the weight-$k$ discrete series archimedean $L$-factor on
$\{s \in \mathbb{C} : -((k - 1) / 2) < \mathrm{Re}(s)\}$. -/
theorem differentiableAt_archLocalL_discreteSeries (k : ℕ) {s : ℂ}
    (hs : -(((k : ℝ) - 1) / 2) < s.re) :
    DifferentiableAt ℂ (archLocalL 2 (discreteSeriesParams k) discreteSeriesParity) s := by
  have hfun : archLocalL 2 (discreteSeriesParams k) discreteSeriesParity =
      fun z : ℂ ↦ archGammaC (z + ((k : ℂ) - 1) / 2) := by
    funext z
    exact archLocalL_discreteSeries_eq_gammaC k z
  rw [hfun]
  have hre : 0 < (s + ((k : ℂ) - 1) / 2).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
      Complex.one_re]
    linarith
  exact (differentiableAt_archGammaC_of_re_pos hre).comp s
    (differentiableAt_id.add_const (((k : ℂ) - 1) / 2))
/-- For weight $k \ge 2$, the discrete series archimedean $L$-factor is nonzero across the entire
expanded half-plane $\{s \in \mathbb{C} : -1 / 2 < \mathrm{Re}(s)\}$ (including $s = 0$). -/
theorem archLocalL_discreteSeries_ne_zero_of_ge_two {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : -(1 / 2 : ℝ) < s.re) :
    archLocalL 2 (discreteSeriesParams k) discreteSeriesParity s ≠ 0 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  exact archLocalL_discreteSeries_ne_zero k (by linarith)
/-- For weight $k \ge 2$, the discrete series archimedean $L$-factor is holomorphic across the
entire half-plane $\{s \in \mathbb{C} : -1 / 2 < \mathrm{Re}(s)\}$. -/
theorem differentiableAt_archLocalL_discreteSeries_of_ge_two {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : -(1 / 2 : ℝ) < s.re) :
    DifferentiableAt ℂ (archLocalL 2 (discreteSeriesParams k) discreteSeriesParity) s := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  exact differentiableAt_archLocalL_discreteSeries k (by linarith)
/-- Odd root-number sign $\gamma_\infty(s)\,\gamma_\infty(1 - s, -\mu) = -1$ for weight-$k$
holomorphic discrete series away from poles. -/
theorem archGammaRatio_discreteSeries_mul_dual (k : ℕ) {s : ℂ}
    (h₁ : ∀ j : Fin 2,
      Complex.Gammaℝ (s + discreteSeriesParams k j + discreteSeriesParity j) ≠ 0)
    (h₂ : ∀ j : Fin 2,
      Complex.Gammaℝ (1 - s - discreteSeriesParams k j + discreteSeriesParity j) ≠ 0) :
    archGammaRatio 2 (discreteSeriesParams k) discreteSeriesParity s *
        archGammaRatio 2 (-discreteSeriesParams k) discreteSeriesParity (1 - s) = -1 := by
  rw [archGammaRatio_mul_dual h₁ h₂, Fin.sum_univ_two]
  simp only [discreteSeriesParity_def, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    pow_one]
/-- Temperedness of the rank-$3$ parameter $\mu^{(3)} = (i, 2i, -3i)$. -/
theorem isTemperedArchParam_rankThreeTemperedParams :
    IsTemperedArchParam rankThreeTemperedParams := by
  have h0 : rankThreeTemperedParams 0 = Complex.I := rfl
  have h1 : rankThreeTemperedParams 1 = 2 * Complex.I := rfl
  have h2 : rankThreeTemperedParams 2 = -(3 * Complex.I) := rfl
  intro j
  fin_cases j
  · simp only [Fin.zero_eta, h0, Complex.I_re]
  · simp only [Fin.mk_one, h1, Complex.mul_re, Complex.re_ofNat, Complex.I_re, mul_zero,
      Complex.im_ofNat, Complex.I_im, mul_one, sub_self]
  · simp only [Fin.reduceFinMk, h2, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.I_re, mul_zero, Complex.im_ofNat, Complex.I_im, mul_one, sub_self, neg_zero]
/-- `rankThreeParity` is a valid parity vector in $\{0, 1\}^3$. -/
theorem isParityVector_rankThreeParity : IsParityVector rankThreeParity := by
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
/-- Determinant-trivial trace identity $\sum_{j=0}^2 \mu^{(3)}_j = 0$. -/
theorem sum_rankThreeTemperedParams_eq_zero :
    (∑ j : Fin 3, rankThreeTemperedParams j) = 0 := by
  have h0 : rankThreeTemperedParams 0 = Complex.I := rfl
  have h1 : rankThreeTemperedParams 1 = 2 * Complex.I := rfl
  have h2 : rankThreeTemperedParams 2 = -(3 * Complex.I) := rfl
  rw [Fin.sum_univ_three, h0, h1, h2]
  ring
/-- Genuine non-self-duality modulo the Weyl group $S_3$: for every permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,3)$, $\mu^{(3)} \circ \sigma \neq -\mu^{(3)}$. -/
theorem rankThreeTemperedParams_comp_perm_ne_neg (σ : Equiv.Perm (Fin 3)) :
    rankThreeTemperedParams ∘ σ ≠ -rankThreeTemperedParams := by
  intro h_eq
  have v0 : rankThreeTemperedParams 0 = Complex.I := rfl
  have v1 : rankThreeTemperedParams 1 = 2 * Complex.I := rfl
  have v2 : rankThreeTemperedParams 2 = -(3 * Complex.I) := rfl
  have h2 := congr_arg Complex.im (congr_fun h_eq (2 : Fin 3))
  simp only [Function.comp_apply, Pi.neg_apply, v2, neg_neg, Complex.mul_im, Complex.re_ofNat,
    Complex.I_im, mul_one, Complex.im_ofNat, Complex.I_re, mul_zero, add_zero] at h2
  generalize σ 2 = j at h2
  fin_cases j
  · simp only [Fin.zero_eta, v0, Complex.I_im] at h2
    norm_num at h2
  · simp only [Fin.mk_one, v1, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one,
      Complex.im_ofNat, Complex.I_re, mul_zero, add_zero] at h2
    norm_num at h2
  · simp only [Fin.reduceFinMk, v2, Complex.neg_im, Complex.mul_im, Complex.re_ofNat,
      Complex.I_im, mul_one, Complex.im_ofNat, Complex.I_re, mul_zero, add_zero] at h2
    norm_num at h2
/-- Right half-plane nonvanishing of the rank-$3$ non-self-dual archimedean $L$-factor. -/
theorem archLocalL_rankThree_ne_zero {s : ℂ} (hs : 0 < s.re) :
    archLocalL 3 rankThreeTemperedParams rankThreeParity s ≠ 0 :=
  archLocalL_tempered_ne_zero_of_re_pos
    isTemperedArchParam_rankThreeTemperedParams rankThreeParity hs
/-- Right half-plane holomorphicity of the rank-$3$ non-self-dual archimedean $L$-factor. -/
theorem differentiableAt_archLocalL_rankThree {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (archLocalL 3 rankThreeTemperedParams rankThreeParity) s :=
  differentiableAt_archLocalL_tempered_of_re_pos
    isTemperedArchParam_rankThreeTemperedParams rankThreeParity hs
/-- Critical-strip local gamma involutivity with odd parity sign $-1$ for the rank-$3$
non-self-dual tempered parameter. -/
theorem archGammaRatio_rankThree_mul_dual_of_strip {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archGammaRatio 3 rankThreeTemperedParams rankThreeParity s *
        archGammaRatio 3 (-rankThreeTemperedParams) rankThreeParity (1 - s) = -1 := by
  have hp0 : rankThreeParity 0 = 0 := rfl
  have hp1 : rankThreeParity 1 = 0 := rfl
  have hp2 : rankThreeParity 2 = 1 := rfl
  rw [archGammaRatio_mul_dual_of_strip
      isTemperedArchParam_rankThreeTemperedParams rankThreeParity hs₀ hs₁,
    Fin.sum_univ_three, hp0, hp1, hp2]
  norm_num

/-! ### Boundary sharpness at $s = 0$ for unshifted spherical parameters -/
/-- Unshifted spherical power collapse $L_\infty(s, 0, 0) = \Gamma_{\mathbb{R}}(s)^n$. -/
theorem archLocalL_zero_eq_pow (n : ℕ) (s : ℂ) :
    archLocalL n 0 0 s = (archGammaR s) ^ n := by
  rw [archLocalL_def, archGammaR_eq_gammaR]
  simp only [Pi.zero_apply, Nat.cast_zero, add_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
/-- Exact order-$n$ Laurent principal-part limit
$\lim_{s \to 0,\, s \neq 0} s^n L_\infty(s, 0, 0) = 2^n$ for every $n \in \mathbb{N}$. -/
theorem tendsto_pow_mul_archLocalL_zero (n : ℕ) :
    Tendsto (fun s : ℂ ↦ s ^ n * archLocalL n 0 0 s) (nhdsWithin 0 {0}ᶜ)
      (nhds ((2 : ℂ) ^ n)) := by
  have hfun : (fun s : ℂ ↦ s ^ n * archLocalL n 0 0 s) =
      (fun s : ℂ ↦ (s * archGammaR s) ^ n) := by
    funext s
    rw [archLocalL_zero_eq_pow, mul_pow]
  rw [hfun]
  exact tendsto_mul_archGammaR_nhdsWithin_zero.pow n
/-- Existence of a nonzero order-$n$ Laurent limit at $s = 0$ for `archLocalL n 0 0`. -/
theorem exists_limit_pow_mul_archLocalL_zero_ne_zero (n : ℕ) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun s : ℂ ↦ s ^ n * archLocalL n 0 0 s) (nhdsWithin 0 {0}ᶜ) (nhds L) :=
  ⟨(2 : ℂ) ^ n, pow_ne_zero n two_ne_zero, tendsto_pow_mul_archLocalL_zero n⟩
/-- Norm blow-up $\|L_\infty(s, 0, 0)\| \to +\infty$ as $s \to 0$ ($s \neq 0$) whenever $n \ge 1$,
establishing that $\mathrm{Re}(s) > 0$ cannot be relaxed to $\mathrm{Re}(s) \ge 0$ for unshifted
tempered parameters. -/
theorem tendsto_norm_archLocalL_zero_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun s : ℂ ↦ ‖archLocalL n 0 0 s‖) (nhdsWithin 0 {0}ᶜ) atTop := by
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  have hnorm_num :
      Tendsto (fun s : ℂ ↦ ‖s ^ n * archLocalL n 0 0 s‖) (nhdsWithin 0 {0}ᶜ)
        (nhds ‖(2 : ℂ) ^ n‖) :=
    (tendsto_pow_mul_archLocalL_zero n).norm
  have htwo_pos : 0 < ‖(2 : ℂ) ^ n‖ := by
    rw [norm_pow, Complex.norm_ofNat]
    exact pow_pos two_pos n
  have hpow_zero : Tendsto (fun s : ℂ ↦ ‖s‖ ^ n) (nhds 0) (nhds 0) := by
    have h0 : (0 : ℝ) = ‖(0 : ℂ)‖ ^ n := by
      rw [norm_zero, zero_pow hn_ne]
    rw [h0]
    exact (continuous_norm.pow n).tendsto 0
  have hpow_gt : Tendsto (fun s : ℂ ↦ ‖s‖ ^ n) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hpow_zero.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_pos (norm_pos_iff.mpr hs) n
  have hinv_top : Tendsto (fun s : ℂ ↦ (‖s‖ ^ n)⁻¹) (nhdsWithin 0 {0}ᶜ) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_gt
  have hprod_top :
      Tendsto (fun s : ℂ ↦ ‖s ^ n * archLocalL n 0 0 s‖ * (‖s‖ ^ n)⁻¹)
        (nhdsWithin 0 {0}ᶜ) atTop :=
    Filter.Tendsto.pos_mul_atTop htwo_pos hnorm_num hinv_top
  refine hprod_top.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsn_ne : ‖s‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hs)
  rw [norm_mul, norm_pow, mul_comm (‖s‖ ^ n), mul_assoc, mul_inv_cancel₀ hsn_ne, mul_one]
/-- Failure of continuity of `archLocalL n 0 0` at $s = 0$ for every positive rank $n \ge 1$. -/
theorem not_continuousAt_archLocalL_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContinuousAt (archLocalL n 0 0) 0 := by
  intro hc
  let u : ℕ → ℂ := fun k ↦ (((k : ℝ) + 1)⁻¹ : ℝ)
  have hu_tendsto_nhds : Tendsto u atTop (nhds 0) := by
    have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    rw [← h0]
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hu_tendsto : Tendsto u atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu_tendsto_nhds, Eventually.of_forall ?_⟩
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hk_pos.ne')
  have hlim_fin :
      Tendsto (fun k : ℕ ↦ ‖archLocalL n 0 0 (u k)‖) atTop (nhds ‖archLocalL n 0 0 0‖) :=
    hc.norm.tendsto.comp hu_tendsto_nhds
  have hlim_top : Tendsto (fun k : ℕ ↦ ‖archLocalL n 0 0 (u k)‖) atTop atTop :=
    (tendsto_norm_archLocalL_zero_atTop hn).comp hu_tendsto
  have hev_lt : ∀ᶠ k : ℕ in atTop, ‖archLocalL n 0 0 (u k)‖ < ‖archLocalL n 0 0 0‖ + 1 :=
    hlim_fin.eventually (Iio_mem_nhds (lt_add_one ‖archLocalL n 0 0 0‖))
  have hev_ge : ∀ᶠ k : ℕ in atTop, ‖archLocalL n 0 0 0‖ + 1 ≤ ‖archLocalL n 0 0 (u k)‖ :=
    hlim_top.eventually (eventually_ge_atTop (‖archLocalL n 0 0 0‖ + 1))
  rcases (hev_lt.and hev_ge).exists with ⟨k, hlt, hge⟩
  linarith
/-- Failure of complex differentiability of `archLocalL n 0 0` at $s = 0$ for $n \ge 1$. -/
theorem not_differentiableAt_archLocalL_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ DifferentiableAt ℂ (archLocalL n 0 0) 0 := by
  intro hd
  exact not_continuousAt_archLocalL_zero hn hd.continuousAt

end Automorphic.AdelicMatrixZeta
