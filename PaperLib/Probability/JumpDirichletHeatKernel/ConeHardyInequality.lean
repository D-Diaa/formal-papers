module

public import PaperLib.Probability.JumpDirichletHeatKernel.KilledSemigroupSpectrum

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ambient Gaussian Dirichlet Energy and Uniform-Cone Hardy Inequality

Under standard Lean axioms, this module develops the whole-space ambient Gaussian Dirichlet
energy $\mathcal{E}_{\mathrm{Gauss}}(g) \in [0, \infty]$ on $\mathbb{R}^d$, its
quadratic-form and scale-monotonicity theory on $L^2(\mathbb{R}^d)$, and the uniform-cone Hardy
inequality on bounded open domains $D \subseteq \mathbb{R}^d$ satisfying
`ProbabilityTheory.HasUniformConeCondition`.

## Main definitions

* `PaperLib.Probability.gaussEnergyStep`: single-scale ambient Gaussian Dirichlet energy
  $\mathcal{E}_t(g) \in [0, \infty]$ defined via extended Lebesgue integration for $t > 0$ (and
  $0$ for $t \le 0$).
* `PaperLib.Probability.gaussEnergy`: ambient Gaussian Dirichlet energy
  $\mathcal{E}_{\mathrm{Gauss}}(g) = \sup_{t > 0} \mathcal{E}_t(g)$ in $[0, \infty]$.

## Main results

* `PaperLib.Probability.gaussEnergyStep_zero`, `PaperLib.Probability.gaussEnergy_zero`,
  `PaperLib.Probability.gaussEnergyStep_le_gaussEnergy`,
  `PaperLib.Probability.gaussEnergyStep_coord_eq_top`,
  `PaperLib.Probability.gaussEnergy_coord_eq_top`: basic vanishing, scale domination, and
  divergence of `gaussEnergy` on a coordinate function for $d \ge 1$.
* `PaperLib.Probability.gaussEnergyStep_eq_quad`,
  `PaperLib.Probability.gaussEnergyStep_toReal_eq_quad`,
  `PaperLib.Probability.gaussEnergyStep_double_le`,
  `PaperLib.Probability.gaussEnergyStep_antitone`,
  `PaperLib.Probability.gaussEnergy_eq_iSup_dyadic`: quadratic-form identity, full scale
  antitonicity via semigroup midpoint convexity and dominated convergence, and dyadic supremum
  characterization on $L^2(\mathbb{R}^d)$.
* `PaperLib.Probability.integral_sq_shift_le_gaussEnergy`: universal $L^2$ finite-difference shift
  bound along arbitrary unit directions $\xi$ and step sizes $h > 0$.
* `PaperLib.Probability.discrete_hardy_sq`: elementary 1D discrete Hardy inequality with constant
  $16$.
* `PaperLib.Probability.hardy_inequality_uniformCone`: uniform-cone Hardy inequality
  $\int_D (g(x)/\delta_D(x))^2\,dx \le C_H\,(\mathcal{E}_{\mathrm{Gauss}}(g) + \int_D g(x)^2\,dx)$
  for measurable functions $g$ vanishing outside $D$.

## References

* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press, 1989.
* L. Saloff-Coste, *Aspects of Sobolev-Type Inequalities*, Cambridge University Press, 2002.
* K. L. Chung and Z. Zhao, *From Brownian Motion to Schrödinger's Equation*, Springer, 1995.
* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton University Press, 2005.
* E. B. Davies and B. Simon, "Ultracontractivity and the heat kernel for Schrödinger operators
  and Dirichlet Laplacians", *J. Funct. Anal.* 59 (1984), 335–395.
* R. Bañuelos, "Intrinsic ultracontractivity and eigenfunction estimates for Schrödinger
  operators", *J. Funct. Anal.* 100 (1991), 181–206.
* K. Bogdan, B. Dyda, and P. Kim, "Hardy inequalities and non-explosion results for semigroups",
  *Potential Anal.* 44 (2016), 229–247.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology RealInnerProductSpace

namespace PaperLib.Probability

variable {d : ℕ}

/-! ### Ambient Gaussian Dirichlet Energy -/

/-- Single-scale ambient Gaussian Dirichlet energy
$\frac{1}{2 t} \iint p_{\mathrm{Gauss}}(t, x, y)\,(g(x) - g(y))^2\,dy\,dx$ in $[0, \infty]$
for $t > 0$, totalized to $0$ for $t \le 0$. -/
@[expose] noncomputable def gaussEnergyStep (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  if 0 < t then
    ENNReal.ofReal (1 / (2 * t)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (gaussianWholeSpaceKernel t x y * (g x - g y) ^ 2)
  else 0

/-- Ambient Gaussian Dirichlet energy
$\mathcal{E}_{\mathrm{Gauss}}(g) = \sup_{t > 0} \mathcal{E}_t(g)$ in $[0, \infty]$. -/
@[expose] noncomputable def gaussEnergy (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), gaussEnergyStep t g

/-- Evaluation of `gaussEnergyStep` at positive scales $t > 0$. -/
theorem gaussEnergyStep_of_pos {t : ℝ} (ht : 0 < t) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussEnergyStep t g =
      ENNReal.ofReal (1 / (2 * t)) *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (gaussianWholeSpaceKernel t x y * (g x - g y) ^ 2) := by
  simp only [gaussEnergyStep, ht, ↓reduceIte]

/-- `gaussEnergyStep` vanishes at nonpositive scales $t \le 0$. -/
theorem gaussEnergyStep_of_nonpos {t : ℝ} (ht : t ≤ 0) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussEnergyStep t g = 0 := by
  simp only [gaussEnergyStep, not_lt.mpr ht, ↓reduceIte]

/-- Single-scale ambient Gaussian Dirichlet energy of the zero function vanishes. -/
@[simp] theorem gaussEnergyStep_zero (t : ℝ) :
    gaussEnergyStep t (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  by_cases ht : 0 < t
  · simp [gaussEnergyStep_of_pos ht]
  · exact gaussEnergyStep_of_nonpos (not_lt.mp ht) 0

/-- Ambient Gaussian Dirichlet energy of the zero function vanishes. -/
@[simp] theorem gaussEnergy_zero :
    gaussEnergy (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  simp [gaussEnergy]

/-- Every positive scale `gaussEnergyStep t g` is bounded above by `gaussEnergy g`. -/
theorem gaussEnergyStep_le_gaussEnergy {t : ℝ} (ht : 0 < t)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussEnergyStep t g ≤ gaussEnergy g :=
  le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) ↦ gaussEnergyStep s g) t ht

/-- At every positive scale $t > 0$ and dimension $d \ge 1$, the first coordinate function has
infinite single-scale Gaussian Dirichlet energy. -/
theorem gaussEnergyStep_coord_eq_top (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    gaussEnergyStep t (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) = ⊤ := by
  rw [gaussEnergyStep_of_pos ht]
  let c : ℝ≥0∞ :=
    ∫⁻ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (gaussianWholeSpaceKernel t 0 z * (z ⟨0, hd⟩) ^ 2)
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (gaussianWholeSpaceKernel t x y * (x ⟨0, hd⟩ - y ⟨0, hd⟩) ^ 2)) = c := by
    intro x
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y ↦ ENNReal.ofReal (gaussianWholeSpaceKernel t x y * (x ⟨0, hd⟩ - y ⟨0, hd⟩) ^ 2)) x]
    refine lintegral_congr fun z ↦ ?_
    rw [show gaussianWholeSpaceKernel t x (z + x) = gaussianWholeSpaceKernel t (0 + x) (z + x) by
        rw [zero_add],
      gaussianWholeSpaceKernel_translate,
      show x ⟨0, hd⟩ - (z + x) ⟨0, hd⟩ = -(z ⟨0, hd⟩) by simp [PiLp.add_apply], neg_sq]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((2 : ℝ) • e₀) (1 / 2)
  let m : ℝ := (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-((5 / 2 : ℝ) ^ 2) / (2 * t))
  have hc_pos : 0 < c := by
    have hB_pos : 0 < volume B := Metric.measure_ball_pos volume _ (by norm_num)
    have hm_le : ∀ z ∈ B, ENNReal.ofReal m ≤
        ENNReal.ofReal (gaussianWholeSpaceKernel t 0 z * (z ⟨0, hd⟩) ^ 2) := fun z hz ↦ by
      have hz_dist : ‖z - (2 : ℝ) • e₀‖ < 1 / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have hz0_sq : 1 ≤ (z ⟨0, hd⟩) ^ 2 := by
        have h1 : |z ⟨0, hd⟩ - 2| ≤ ‖z - (2 : ℝ) • e₀‖ := by
          simpa [e₀, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply] using
            PiLp.norm_apply_le (z - (2 : ℝ) • e₀) ⟨0, hd⟩
        have : 1 ≤ z ⟨0, hd⟩ := by linarith [(abs_lt.mp (h1.trans_lt hz_dist)).1]
        nlinarith
      have hnorm_e0 : ‖(2 : ℝ) • e₀‖ = 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single,
          Real.norm_of_nonneg zero_le_one, mul_one]
      have hz_norm : ‖0 - z‖ ≤ 5 / 2 := by
        rw [zero_sub, norm_neg, show z = (z - (2 : ℝ) • e₀) + (2 : ℝ) • e₀ by abel_nf]
        exact (norm_add_le _ _).trans (by linarith)
      have hk_ge : m ≤ gaussianWholeSpaceKernel t 0 z := by
        rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply,
          finrank_euclideanSpace_fin, show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring,
          show 4 * (t / 2) = 2 * t by ring]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hz_norm 2) (by positivity))
      exact ENNReal.ofReal_le_ofReal ((mul_one m).symm.trans_le
        (mul_le_mul hk_ge hz0_sq zero_le_one (gaussianWholeSpaceKernel_nonneg t 0 z)))
    calc 0 < ENNReal.ofReal m * volume B :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by dsimp only [m]; positivity)).ne' hB_pos.ne'
      _ = ∫⁻ _ in B, ENNReal.ofReal m := (setLIntegral_const B (ENNReal.ofReal m)).symm
      _ ≤ c := (setLIntegral_mono_ae' isOpen_ball.measurableSet (ae_of_all _ hm_le)).trans
          (setLIntegral_le_lintegral _ _)
  have huniv_top : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    by_contra hne
    have hfin : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := lt_top_iff_ne_top.mpr hne
    let v1 := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hv1_real : 0 < v1 := ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
    let u := volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
    let R : ℝ := max 1 ((u + 1) / v1)
    have hball_real : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤ u :=
      ENNReal.toReal_mono hfin.ne (measure_mono (subset_univ _))
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 (lt_of_lt_of_le one_pos
      (le_max_left _ _)), finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) _), ← measureReal_def] at hball_real
    have hprod : u + 1 ≤ R ^ d * v1 := by
      calc u + 1 = ((u + 1) / v1) * v1 := by field_simp [hv1_real.ne']
        _ ≤ R * v1 := mul_le_mul_of_nonneg_right (le_max_right _ _) hv1_real.le
        _ ≤ R ^ d * v1 := mul_le_mul_of_nonneg_right (le_self_pow₀ (le_max_left _ _) (by omega))
            hv1_real.le
    linarith
  have houter : (∫⁻ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (gaussianWholeSpaceKernel t x y * (x ⟨0, hd⟩ - y ⟨0, hd⟩) ^ 2)) = ⊤ := by
    simp_rw [hinner]; rw [lintegral_const, huniv_top, ENNReal.mul_top hc_pos.ne']
  rw [houter, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']

/-- For $d \ge 1$, the first coordinate function has infinite ambient Gaussian Dirichlet energy. -/
theorem gaussEnergy_coord_eq_top (hd : 1 ≤ d) :
    gaussEnergy (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) = ⊤ :=
  eq_top_iff.mpr ((gaussEnergyStep_coord_eq_top hd one_pos).symm.le.trans
    (gaussEnergyStep_le_gaussEnergy one_pos _))

/-! ### Quadratic Form, Scale Monotonicity, and Dyadic Characterization on $L^2$ -/

private lemma integrable_prod_gaussian_sq_fst (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 ^ 2) (volume.prod volume) := by
  have hgf := (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  have hg_sq : Integrable (fun x ↦ g x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hmeas : AEStronglyMeasurable
      (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 ^ 2) (volume.prod volume) :=
    (hgf.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      ((hg.aestronglyMeasurable.pow 2).comp_fst)
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun x ↦ (hgf.integrable ht x).mul_const (g x ^ 2), ?_⟩
  refine hg_sq.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hpt : (fun y ↦ ‖gaussianWholeSpaceKernel t x y * g x ^ 2‖) =
      fun y ↦ gaussianWholeSpaceKernel t x y * g x ^ 2 := by
    ext y
    exact Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg t x y) (sq_nonneg _))
  rw [hpt, integral_mul_const, integral_gaussianWholeSpaceKernel_eq_one ht x, one_mul]

private lemma integrable_prod_gaussian_sq_snd (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.2 ^ 2) (volume.prod volume) := by
  have h1 := integrable_prod_gaussian_sq_fst hd ht hg
  have hsw := (Measure.measurePreserving_swap
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := volume)).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding |>.mpr h1
  refine hsw.congr (ae_of_all _ fun xy ↦ ?_)
  change gaussianWholeSpaceKernel t xy.2 xy.1 * g xy.2 ^ 2 = _
  rw [gaussianWholeSpaceKernel_symm t xy.2 xy.1]

private lemma integrable_prod_gaussian_mul (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t xy.1 xy.2 * u xy.1 * v xy.2) (volume.prod volume) := by
  have hgf := (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  have h1 := integrable_prod_gaussian_sq_fst hd ht hu
  have h2 := integrable_prod_gaussian_sq_snd hd ht hv
  have hdom : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * (gaussianWholeSpaceKernel t xy.1 xy.2 * u xy.1 ^ 2 +
        gaussianWholeSpaceKernel t xy.1 xy.2 * v xy.2 ^ 2)) (volume.prod volume) :=
    (h1.add h2).const_mul (1 / 2)
  have hmeas : AEStronglyMeasurable
      (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel t xy.1 xy.2 * u xy.1 * v xy.2) (volume.prod volume) :=
    ((hgf.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.comp_fst).mul hv.aestronglyMeasurable.comp_snd
  refine hdom.mono' hmeas (ae_of_all _ fun xy ↦ ?_)
  have hk : 0 ≤ gaussianWholeSpaceKernel t xy.1 xy.2 := gaussianWholeSpaceKernel_nonneg t _ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk]
  have ham : |u xy.1| * |v xy.2| ≤ (1 / 2 : ℝ) * (u xy.1 ^ 2 + v xy.2 ^ 2) := by
    nlinarith [sq_nonneg (|u xy.1| - |v xy.2|), sq_abs (u xy.1), sq_abs (v xy.2)]
  calc gaussianWholeSpaceKernel t xy.1 xy.2 * |u xy.1| * |v xy.2|
      = gaussianWholeSpaceKernel t xy.1 xy.2 * (|u xy.1| * |v xy.2|) := by ring
    _ ≤ gaussianWholeSpaceKernel t xy.1 xy.2 * ((1 / 2 : ℝ) * (u xy.1 ^ 2 + v xy.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left ham hk
    _ = (1 / 2 : ℝ) * (gaussianWholeSpaceKernel t xy.1 xy.2 * u xy.1 ^ 2 +
          gaussianWholeSpaceKernel t xy.1 xy.2 * v xy.2 ^ 2) := by ring

private lemma integrable_prod_gaussian_diff_sq (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2) (volume.prod volume) := by
  have h1 := integrable_prod_gaussian_sq_fst hd ht hg
  have h2 := integrable_prod_gaussian_sq_snd hd ht hg
  have h12 := integrable_prod_gaussian_mul hd ht hg hg
  have hexpand : (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2) =
      fun xy ↦ (gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 ^ 2 +
        gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.2 ^ 2) -
        2 * (gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 * g xy.2) := by
    ext xy; ring
  rw [hexpand]
  exact (h1.add h2).sub (h12.const_mul 2)

private lemma integral_prod_gaussian_diff_sq_eq (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    (∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2 ∂(volume.prod volume)) =
      2 * ((∫ x, g x ^ 2) - ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y) := by
  have h1 := integrable_prod_gaussian_sq_fst hd ht hg
  have h2 := integrable_prod_gaussian_sq_snd hd ht hg
  have h12 := integrable_prod_gaussian_mul hd ht hg hg
  have hI1 : (∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 ^ 2 ∂(volume.prod volume)) = ∫ x, g x ^ 2 := by
    rw [integral_prod _ h1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [integral_mul_const, integral_gaussianWholeSpaceKernel_eq_one ht x, one_mul]
  have hI2 : (∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.2 ^ 2 ∂(volume.prod volume)) = ∫ y, g y ^ 2 := by
    rw [integral_prod_symm _ h2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hsym : (fun x ↦ gaussianWholeSpaceKernel t x y * g y ^ 2) =
        fun x ↦ gaussianWholeSpaceKernel t y x * g y ^ 2 := by
      ext x; rw [gaussianWholeSpaceKernel_symm t x y]
    rw [hsym, integral_mul_const, integral_gaussianWholeSpaceKernel_eq_one ht y, one_mul]
  have hexpand : (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2) =
      fun xy ↦ (gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 ^ 2 +
        gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.2 ^ 2) -
        2 * (gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 * g xy.2) := by ext xy; ring
  have hsum : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 ^ 2 +
        gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.2 ^ 2) (volume.prod volume) := h1.add h2
  have htwo : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (gaussianWholeSpaceKernel t xy.1 xy.2 * g xy.1 * g xy.2)) (volume.prod volume) :=
    h12.const_mul 2
  rw [hexpand, integral_sub hsum htwo, integral_add h1 h2, integral_const_mul, hI1, hI2,
    integral_prod _ h12]
  ring

/-- Quadratic-form identity for `gaussEnergyStep` in $[0, \infty]$ on $L^2(\mathbb{R}^d)$. -/
theorem gaussEnergyStep_eq_quad (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    gaussEnergyStep t g =
      ENNReal.ofReal ((1 / t) * ((∫ x, g x ^ 2) -
        ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y)) := by
  have hInt_diff := integrable_prod_gaussian_diff_sq hd ht hg
  have hquad := integral_prod_gaussian_diff_sq_eq hd ht hg
  have hae : AEMeasurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2))
      (volume.prod volume) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hInt_diff.aestronglyMeasurable.aemeasurable
  have hlint :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (gaussianWholeSpaceKernel t x y * (g x - g y) ^ 2)) =
        ENNReal.ofReal (∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2 ∂(volume.prod volume)) := by
    rw [← lintegral_prod (fun xy ↦
      ENNReal.ofReal (gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2)) hae]
    exact (ofReal_integral_eq_lintegral_ofReal hInt_diff
      (ae_of_all _ fun _ ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg t _ _) (sq_nonneg _))).symm
  rw [gaussEnergyStep_of_pos ht, hlint, hquad, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Real-valued quadratic-form identity for `gaussEnergyStep` on $L^2(\mathbb{R}^d)$. -/
theorem gaussEnergyStep_toReal_eq_quad (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    (gaussEnergyStep t g).toReal =
      (1 / t) * ((∫ x, g x ^ 2) - ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y) := by
  rw [gaussEnergyStep_eq_quad hd ht hg]
  have hquad := integral_prod_gaussian_diff_sq_eq hd ht hg
  have hdiff_nn : 0 ≤ (∫ x, g x ^ 2) - ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y := by
    have hnn : 0 ≤ ∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        gaussianWholeSpaceKernel t xy.1 xy.2 * (g xy.1 - g xy.2) ^ 2 ∂(volume.prod volume) :=
      integral_nonneg fun _ ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg t _ _) (sq_nonneg _)
    linarith
  exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) hdiff_nn)

private lemma gaussOp_memLp (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    MemLp (fun x ↦ ∫ y, gaussianWholeSpaceKernel r x y * g y) 2 volume := by
  have hgf := (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  have hg_sq : Integrable (fun y ↦ g y ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hsm : AEStronglyMeasurable (fun x ↦ ∫ y, gaussianWholeSpaceKernel r x y * g y) volume :=
    ((hgf.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_snd).integral_prod_right'
  refine (memLp_two_iff_integrable_sq hsm).mpr ?_
  have hC : ∀ x y : EuclideanSpace ℝ (Fin d),
      gaussianWholeSpaceKernel r x y ≤ (2 * Real.pi * r) ^ (-(d : ℝ) / 2) := fun x y ↦ by
    rw [gaussianWholeSpaceKernel_of_pos hr, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * (r / 2) = 2 * Real.pi * r by ring]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hpt : ∀ x, (∫ y, gaussianWholeSpaceKernel r x y * g y) ^ 2 ≤
      ∫ y, gaussianWholeSpaceKernel r x y * g y ^ 2 := fun x ↦ by
    let c := ∫ y, gaussianWholeSpaceKernel r x y * g y
    have hker_int := hgf.integrable hr x
    have hk_m : AEStronglyMeasurable (fun y ↦ gaussianWholeSpaceKernel r x y) volume :=
      (hgf.measurable.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have hker_g2 : Integrable (fun y ↦ gaussianWholeSpaceKernel r x y * g y ^ 2) volume := by
      refine (hg_sq.const_mul ((2 * Real.pi * r) ^ (-(d : ℝ) / 2))).mono'
        (hk_m.mul (hg.aestronglyMeasurable.pow 2)) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg r x y) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hC x y) (sq_nonneg _)
    have hker_g : Integrable (fun y ↦ gaussianWholeSpaceKernel r x y * g y) volume := by
      refine ((hker_int.add hker_g2).const_mul (1 / 2)).mono'
        (hk_m.mul hg.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      have hk := gaussianWholeSpaceKernel_nonneg r x y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
      have ham : |g y| ≤ (1 / 2 : ℝ) * (1 + g y ^ 2) := by
        nlinarith [sq_nonneg (|g y| - 1), sq_abs (g y)]
      exact (mul_le_mul_of_nonneg_left ham hk).trans_eq (by dsimp [Pi.add_apply]; ring)
    have hsub : Integrable (fun y ↦ gaussianWholeSpaceKernel r x y * g y ^ 2 -
        2 * c * (gaussianWholeSpaceKernel r x y * g y)) volume :=
      hker_g2.sub (hker_g.const_mul (2 * c))
    have hnn : 0 ≤ ∫ y, gaussianWholeSpaceKernel r x y * (g y - c) ^ 2 :=
      integral_nonneg fun y ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg r x y) (sq_nonneg _)
    rw [show (fun y ↦ gaussianWholeSpaceKernel r x y * (g y - c) ^ 2) = fun y ↦
        (gaussianWholeSpaceKernel r x y * g y ^ 2 -
          2 * c * (gaussianWholeSpaceKernel r x y * g y)) +
          c ^ 2 * gaussianWholeSpaceKernel r x y by ext y; ring,
      integral_add hsub (hker_int.const_mul (c ^ 2)),
      integral_sub hker_g2 (hker_g.const_mul (2 * c)), integral_const_mul,
      integral_const_mul, integral_gaussianWholeSpaceKernel_eq_one hr x, mul_one] at hnn
    dsimp only [c] at hnn ⊢; linarith
  refine (integrable_prod_gaussian_sq_snd hd hr hg).integral_prod_left.mono' (hsm.pow 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x

private lemma integral_gaussOp_mul (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    (∫ z, (∫ x, gaussianWholeSpaceKernel a z x * g x) *
        (∫ y, gaussianWholeSpaceKernel b z y * g y)) =
      ∫ x, ∫ y, gaussianWholeSpaceKernel (a + b) x y * g x * g y := by
  have hgf := (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  let E := EuclideanSpace ℝ (Fin d)
  let F : E × (E × E) → ℝ := fun zxy ↦
    gaussianWholeSpaceKernel a zxy.2.1 zxy.1 *
      (gaussianWholeSpaceKernel b zxy.1 zxy.2.2 * g zxy.2.1 * g zxy.2.2)
  have hF_m : AEStronglyMeasurable F (volume.prod (volume.prod volume)) :=
    ((hgf.measurable.comp (measurable_const.prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst))).aestronglyMeasurable).mul
      (((hgf.measurable.comp (measurable_const.prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).aestronglyMeasurable.mul
        hg.aestronglyMeasurable.comp_fst.comp_snd).mul
        hg.aestronglyMeasurable.comp_snd.comp_snd)
  have hF_int : Integrable F (volume.prod (volume.prod volume)) := by
    rw [integrable_prod_iff' hF_m]
    refine ⟨ae_of_all _ fun xy ↦ ?_, ?_⟩
    · have hck := hgf.integrableOn_mul ha hb xy.1 xy.2
      rw [IntegrableOn, Measure.restrict_univ] at hck
      exact ((hck.mul_const (g xy.1)).mul_const (g xy.2)).congr (ae_of_all _ fun z ↦ by ring)
    · refine (integrable_prod_gaussian_mul hd (add_pos ha hb) hg hg).abs.congr
        (ae_of_all _ fun xy ↦ ?_)
      dsimp only
      have heq : (fun z ↦ ‖F (z, xy)‖) =
          fun z ↦ (gaussianWholeSpaceKernel a xy.1 z * gaussianWholeSpaceKernel b z xy.2) *
            (|g xy.1| * |g xy.2|) := by
        ext z; dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (gaussianWholeSpaceKernel_nonneg a xy.1 z),
          abs_of_nonneg (gaussianWholeSpaceKernel_nonneg b z xy.2)]; ring
      have hck := hgf.chapmanKolmogorov ha hb xy.1 xy.2
      rw [setIntegral_univ] at hck
      rw [heq, integral_mul_const, ← hck, abs_mul, abs_mul,
        abs_of_nonneg (gaussianWholeSpaceKernel_nonneg (a + b) xy.1 xy.2)]; ring
  have hstep1 :
      (∫ z, (∫ x, gaussianWholeSpaceKernel a z x * g x) *
          (∫ y, gaussianWholeSpaceKernel b z y * g y)) =
        ∫ z, ∫ xy : E × E, F (z, xy) ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [show (fun x ↦ gaussianWholeSpaceKernel a z x * g x) =
        fun x ↦ gaussianWholeSpaceKernel a x z * g x by
        ext x; rw [gaussianWholeSpaceKernel_symm a z x],
      ← integral_prod_mul (f := fun x ↦ gaussianWholeSpaceKernel a x z * g x)
        (g := fun y ↦ gaussianWholeSpaceKernel b z y * g y)]
    exact integral_congr_ae (ae_of_all _ fun xy ↦ by dsimp only [F]; ring)
  rw [hstep1, ← integral_prod F hF_int, integral_prod_symm F hF_int,
    ← integral_prod _ (integrable_prod_gaussian_mul hd (add_pos ha hb) hg hg)]
  refine integral_congr_ae (ae_of_all _ fun xy ↦ ?_)
  dsimp only
  have hck := hgf.chapmanKolmogorov ha hb xy.1 xy.2
  rw [setIntegral_univ] at hck
  rw [show (fun z ↦ F (z, xy)) = fun z ↦ (gaussianWholeSpaceKernel a xy.1 z *
    gaussianWholeSpaceKernel b z xy.2) * (g xy.1 * g xy.2) by ext z; dsimp only [F]; ring,
    integral_mul_const, ← hck]; ring

private lemma two_mul_integral_mul_le_sq_add_sq {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    2 * (∫ x, u x * v x) ≤ (∫ x, u x ^ 2) + ∫ x, v x ^ 2 := by
  have hu2 : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hv2 : Integrable (fun x ↦ v x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have h2uv : Integrable (fun x ↦ 2 * (u x * v x)) volume := (hu.integrable_mul hv).const_mul 2
  have hsub : Integrable (fun x ↦ u x ^ 2 - 2 * (u x * v x)) volume := hu2.sub h2uv
  have hnn : 0 ≤ ∫ x, (u x - v x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun x ↦ (u x - v x) ^ 2) = fun x ↦ (u x ^ 2 - 2 * (u x * v x)) + v x ^ 2 := by
    ext x; ring
  rw [heq, integral_add hsub hv2, integral_sub hu2 h2uv, integral_const_mul] at hnn
  linarith

private lemma dyadic_convex_comb {v : ℝ → ℝ}
    (hmid : ∀ a b, 0 ≤ a → 0 ≤ b → v ((a + b) / 2) ≤ (v a + v b) / 2) :
    ∀ (k m : ℕ), m ≤ 2 ^ k → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      v ((1 - (m : ℝ) / (2 : ℝ) ^ k) * a + ((m : ℝ) / (2 : ℝ) ^ k) * b) ≤
        (1 - (m : ℝ) / (2 : ℝ) ^ k) * v a + ((m : ℝ) / (2 : ℝ) ^ k) * v b := by
  intro k
  induction k with
  | zero =>
      intro m hm a b ha hb
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
  | succ k ih =>
      intro m hm a b ha hb
      by_cases hm_le : m ≤ 2 ^ k
      · let q : ℝ := (m : ℝ) / (2 : ℝ) ^ k
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q ≤ 1 := by dsimp only [q]; rw [div_le_one (by positivity)]; exact_mod_cast hm_le
        have hq_half : (m : ℝ) / (2 : ℝ) ^ (k + 1) = q / 2 := by
          dsimp only [q]; rw [pow_succ]; ring
        let mid : ℝ := (1 - q) * a + q * b
        have hmid_nn : 0 ≤ mid := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hq0 hb)
        rw [show (1 - (m : ℝ) / (2 : ℝ) ^ (k + 1)) * a + ((m : ℝ) / (2 : ℝ) ^ (k + 1)) * b =
            (a + mid) / 2 by rw [hq_half]; dsimp only [mid]; ring,
          show (1 - (m : ℝ) / (2 : ℝ) ^ (k + 1)) * v a + ((m : ℝ) / (2 : ℝ) ^ (k + 1)) * v b =
            (v a + ((1 - q) * v a + q * v b)) / 2 by rw [hq_half]; ring]
        exact (hmid a mid ha hmid_nn).trans
          (div_le_div_of_nonneg_right (add_le_add le_rfl (ih m hm_le a b ha hb)) zero_le_two)
      · let m' : ℕ := m - 2 ^ k
        have hm'_le : m' ≤ 2 ^ k := by omega
        let q : ℝ := (m' : ℝ) / (2 : ℝ) ^ k
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q ≤ 1 := by
          dsimp only [q]; rw [div_le_one (by positivity)]; exact_mod_cast hm'_le
        have hq_half : (m : ℝ) / (2 : ℝ) ^ (k + 1) = (1 + q) / 2 := by
          dsimp only [q]; rw [show (m : ℝ) = (2 : ℝ) ^ k + (m' : ℝ) by
            exact_mod_cast (by omega : m = 2 ^ k + m'), pow_succ]
          have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [hp]
        let mid : ℝ := (1 - q) * a + q * b
        have hmid_nn : 0 ≤ mid := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hq0 hb)
        rw [show (1 - (m : ℝ) / (2 : ℝ) ^ (k + 1)) * a + ((m : ℝ) / (2 : ℝ) ^ (k + 1)) * b =
            (mid + b) / 2 by rw [hq_half]; dsimp only [mid]; ring,
          show (1 - (m : ℝ) / (2 : ℝ) ^ (k + 1)) * v a + ((m : ℝ) / (2 : ℝ) ^ (k + 1)) * v b =
            (((1 - q) * v a + q * v b) + v b) / 2 by rw [hq_half]; ring]
        exact (hmid mid b hmid_nn hb).trans
          (div_le_div_of_nonneg_right (add_le_add (ih m' hm'_le a b ha hb) le_rfl) zero_le_two)

/-- Full scale antitonicity of `gaussEnergyStep` on $L^2(\mathbb{R}^d)$:
for all $0 < s \le t$, $\mathcal{E}_t(g) \le \mathcal{E}_s(g)$. -/
theorem gaussEnergyStep_antitone (hd : 1 ≤ d) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 volume) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    gaussEnergyStep t g ≤ gaussEnergyStep s g := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · exact le_rfl
  have ht : 0 < t := hs.trans hst_lt
  let v : ℝ → ℝ := fun r ↦
    if 0 < r then ∫ x, ∫ y, gaussianWholeSpaceKernel r x y * g x * g y else ∫ x, g x ^ 2
  have hv_zero : v 0 = ∫ x, g x ^ 2 := by simp [v]
  have hv_pos : ∀ r > 0, v r = ∫ x, ∫ y, gaussianWholeSpaceKernel r x y * g x * g y :=
    fun r hr ↦ by simp only [v, hr, ↓reduceIte]
  have hv_mid : ∀ a b, 0 ≤ a → 0 ≤ b → v ((a + b) / 2) ≤ (v a + v b) / 2 := by
    intro a b ha hb
    have hzero_pos : ∀ r > 0, v (r / 2) ≤ (v 0 + v r) / 2 := fun r hr ↦ by
      have hr2 : 0 < r / 2 := half_pos hr
      let P := fun x ↦ ∫ y, gaussianWholeSpaceKernel (r / 2) x y * g y
      have h0P : (∫ x, g x * P x) = v (r / 2) := by
        rw [hv_pos (r / 2) hr2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [P]; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have hPP : (∫ x, P x ^ 2) = v r := by
        rw [hv_pos r hr, show r = r / 2 + r / 2 by ring]
        simpa only [sq] using integral_gaussOp_mul hd hr2 hr2 hg
      linarith [two_mul_integral_mul_le_sq_add_sq hg (gaussOp_memLp hd hr2 hg)]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · rw [zero_add]; exact hzero_pos b hb_pos
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero, add_comm (v a) (v 0)]; exact hzero_pos a ha_pos
      · have ha2 : 0 < a / 2 := half_pos ha_pos; have hb2 : 0 < b / 2 := half_pos hb_pos
        let Pa := fun x ↦ ∫ y, gaussianWholeSpaceKernel (a / 2) x y * g y
        let Pb := fun x ↦ ∫ y, gaussianWholeSpaceKernel (b / 2) x y * g y
        have hPa_sq : (∫ x, Pa x ^ 2) = v a := by
          rw [hv_pos a ha_pos, show a = a / 2 + a / 2 by ring]
          simpa only [sq] using integral_gaussOp_mul hd ha2 ha2 hg
        have hPb_sq : (∫ x, Pb x ^ 2) = v b := by
          rw [hv_pos b hb_pos, show b = b / 2 + b / 2 by ring]
          simpa only [sq] using integral_gaussOp_mul hd hb2 hb2 hg
        have hPab : (∫ x, Pa x * Pb x) = v ((a + b) / 2) := by
          rw [hv_pos ((a + b) / 2) (by positivity), show (a + b) / 2 = a / 2 + b / 2 by ring]
          exact integral_gaussOp_mul hd ha2 hb2 hg
        linarith [two_mul_integral_mul_le_sq_add_sq
          (gaussOp_memLp hd ha2 hg) (gaussOp_memLp hd hb2 hg)]
  have hv_cont : ContinuousAt v s := by
    have hgf :=
      (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
    let F : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun r xy ↦
      gaussianWholeSpaceKernel r xy.1 xy.2 * g xy.1 * g xy.2
    let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun xy ↦
      (4 : ℝ) ^ ((d : ℝ) / 2) * ‖gaussianWholeSpaceKernel (2 * s) xy.1 xy.2 * g xy.1 * g xy.2‖
    have hN_nhds : Ioo (s / 2) (2 * s) ∈ 𝓝 s :=
      isOpen_Ioo.mem_nhds ⟨half_lt_self hs, lt_two_mul_self hs⟩
    have hF_int : ContinuousAt (fun r ↦ ∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F r xy ∂(volume.prod volume)) s := by
      refine continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun r ↦ ((hgf.measurable.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable.comp_fst).mul hg.aestronglyMeasurable.comp_snd
      · filter_upwards [hN_nhds] with r ⟨hr_lo, hr_hi⟩
        refine ae_of_all _ fun xy ↦ ?_
        have hr_pos : 0 < r := (half_pos hs).trans hr_lo
        have hker_le : gaussianWholeSpaceKernel r xy.1 xy.2 ≤
            (4 : ℝ) ^ ((d : ℝ) / 2) * gaussianWholeSpaceKernel (2 * s) xy.1 xy.2 := by
          rw [gaussianWholeSpaceKernel_of_pos hr_pos,
            gaussianWholeSpaceKernel_of_pos (by positivity : 0 < 2 * s),
            TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
          have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have hbase1 : (4 * Real.pi * (r / 2)) ^ (-(d : ℝ) / 2) ≤
              (4 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * ((2 * s) / 2)) ^ (-(d : ℝ) / 2) := by
            have hr_eq : (4 * Real.pi * (s / 2 / 2)) ^ (-(d : ℝ) / 2) =
                (4 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * ((2 * s) / 2)) ^ (-(d : ℝ) / 2) := by
              have h4 : 4 * Real.pi * ((2 * s) / 2) = 4 * (4 * Real.pi * (s / 2 / 2)) := by ring
              conv_rhs => rw [h4, Real.mul_rpow (by norm_num) (by positivity)]
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
                show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
            rw [← hr_eq]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
              (by linarith)
          have hexp : Real.exp (-‖xy.1 - xy.2‖ ^ 2 / (4 * (r / 2))) ≤
              Real.exp (-‖xy.1 - xy.2‖ ^ 2 / (4 * ((2 * s) / 2))) := by
            refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div]
            exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
          calc (4 * Real.pi * (r / 2)) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖xy.1 - xy.2‖ ^ 2 / (4 * (r / 2)))
              ≤ ((4 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * ((2 * s) / 2)) ^ (-(d : ℝ) / 2)) *
                  Real.exp (-‖xy.1 - xy.2‖ ^ 2 / (4 * ((2 * s) / 2))) :=
                mul_le_mul hbase1 hexp (Real.exp_nonneg _) (by positivity)
            _ = (4 : ℝ) ^ ((d : ℝ) / 2) * ((4 * Real.pi * ((2 * s) / 2)) ^ (-(d : ℝ) / 2) *
                  Real.exp (-‖xy.1 - xy.2‖ ^ 2 / (4 * ((2 * s) / 2)))) := by ring
        dsimp only [F, bound]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (gaussianWholeSpaceKernel_nonneg r _ _),
          abs_of_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) _ _)]
        calc gaussianWholeSpaceKernel r xy.1 xy.2 * |g xy.1| * |g xy.2|
            ≤ ((4 : ℝ) ^ ((d : ℝ) / 2) * gaussianWholeSpaceKernel (2 * s) xy.1 xy.2) *
                |g xy.1| * |g xy.2| := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hker_le (abs_nonneg _)) (abs_nonneg _)
          _ = (4 : ℝ) ^ ((d : ℝ) / 2) *
                (gaussianWholeSpaceKernel (2 * s) xy.1 xy.2 * |g xy.1| * |g xy.2|) := by ring
      · exact (integrable_prod_gaussian_mul hd (by positivity : 0 < 2 * s) hg hg).norm.const_mul _
      · refine ae_of_all _ fun xy ↦ ?_
        have heq : (fun r ↦ gaussianWholeSpaceKernel r xy.1 xy.2) =ᶠ[𝓝 s] fun r ↦
            (4 * Real.pi * (r / 2)) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖xy.1 - xy.2‖ ^ 2 / (4 * (r / 2))) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
          rw [gaussianWholeSpaceKernel_of_pos hr, TauCeti.heatKernel_apply,
            finrank_euclideanSpace_fin]
        have hcont_ker : ContinuousAt (fun r ↦ gaussianWholeSpaceKernel r xy.1 xy.2) s :=
          (ContinuousAt.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity)))
            (Real.continuous_exp.continuousAt.comp (ContinuousAt.div continuousAt_const
              (by fun_prop) (by positivity)))).congr heq.symm
        exact (hcont_ker.mul continuousAt_const).mul continuousAt_const
    refine hF_int.congr ?_
    filter_upwards [hN_nhds] with r ⟨hr_lo, _⟩
    have hr_pos : 0 < r := (half_pos hs).trans hr_lo
    rw [hv_pos r hr_pos, ← integral_prod _ (integrable_prod_gaussian_mul hd hr_pos hg hg)]
  let lam : ℝ := s / t
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; positivity
  let m : ℕ → ℕ := fun k ↦ Nat.floor (lam * (2 : ℝ) ^ k)
  let q : ℕ → ℝ := fun k ↦ (m k : ℝ) / (2 : ℝ) ^ k
  have hm_le : ∀ k, m k ≤ 2 ^ k := fun k ↦ Nat.floor_le_of_le (by
    have : lam * (2 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k, (div_le_one ht).mpr hst]
    exact this)
  have hq_bounds : ∀ k, lam - 1 / (2 : ℝ) ^ k ≤ q k ∧ q k ≤ lam := fun k ↦ by
    have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine ⟨sub_le_iff_le_add.mpr ?_, (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hlam0 hp.le))⟩
    calc lam = (lam * (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by field_simp [hp.ne']
      _ ≤ ((m k : ℝ) + 1) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le hp.le
      _ = q k + 1 / (2 : ℝ) ^ k := by dsimp only [q]; ring
  have hq_tend : Tendsto q atTop (𝓝 lam) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (by
      simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) :
        Tendsto (fun k : ℕ ↦ 1 / (2 : ℝ) ^ k) atTop (𝓝 0)))
    tendsto_const_nhds (fun k ↦ (hq_bounds k).1) (fun k ↦ (hq_bounds k).2)
  have hqt_tend : Tendsto (fun k ↦ q k * t) atTop (𝓝 s) := by
    simpa only [show lam * t = s by dsimp only [lam]; field_simp [ht.ne']] using
      hq_tend.mul_const t
  have hconv_k : ∀ k : ℕ, v (q k * t) ≤ (1 - q k) * v 0 + q k * v t := fun k ↦ by
    simpa only [mul_zero, zero_add] using
      dyadic_convex_comb hv_mid k (m k) (hm_le k) 0 t le_rfl ht.le
  have hvs_le : v s ≤ (1 - lam) * v 0 + lam * v t := le_of_tendsto_of_tendsto
    (hv_cont.tendsto.comp hqt_tend)
    (((tendsto_const_nhds.sub hq_tend).mul_const (v 0)).add (hq_tend.mul_const (v t)))
    (Eventually.of_forall hconv_k)
  have hreal_le : (1 / t) * (v 0 - v t) ≤ (1 / s) * (v 0 - v s) := by
    have htv : t * v s ≤ (t - s) * v 0 + s * v t :=
      (mul_le_mul_of_nonneg_left hvs_le ht.le).trans_eq (by
        rw [show t * ((1 - lam) * v 0 + lam * v t) = ((1 - lam) * t) * v 0 + (lam * t) * v t by
            ring,
          show (1 - lam) * t = t - s by dsimp only [lam]; field_simp [ht.ne'],
          show lam * t = s by dsimp only [lam]; field_simp [ht.ne']])
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ ht hs]; linarith
  rw [hv_zero, hv_pos s hs, hv_pos t ht] at hreal_le
  rw [gaussEnergyStep_eq_quad hd ht hg, gaussEnergyStep_eq_quad hd hs hg]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Scale doubling does not increase `gaussEnergyStep` on $L^2(\mathbb{R}^d)$. -/
theorem gaussEnergyStep_double_le (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    gaussEnergyStep (2 * t) g ≤ gaussEnergyStep t g :=
  gaussEnergyStep_antitone hd hg ht (by linarith)

/-- Dyadic characterization of `gaussEnergy` on $L^2(\mathbb{R}^d)$:
$\mathcal{E}_{\mathrm{Gauss}}(g) = \sup_{n \in \mathbb{N}} \mathcal{E}_{2^{-n}}(g)$. -/
theorem gaussEnergy_eq_iSup_dyadic (hd : 1 ≤ d) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 volume) :
    gaussEnergy g = ⨆ n : ℕ, gaussEnergyStep (1 / (2 : ℝ) ^ n) g := by
  refine le_antisymm ?_ (iSup_le fun n ↦ gaussEnergyStep_le_gaussEnergy (by positivity) g)
  refine iSup₂_le fun t ht ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_le : 1 / (2 : ℝ) ^ n ≤ t := by simpa only [one_div, inv_pow] using hn.le
  exact (gaussEnergyStep_antitone hd hg (by positivity) hpow_le).trans
    (le_iSup (fun m : ℕ ↦ gaussEnergyStep (1 / (2 : ℝ) ^ m) g) n)

/-! ### Finite-Difference Shift Bound and 1D Discrete Hardy Inequality -/

/-- Universal $L^2$ finite-difference shift bound along any unit direction $\xi$ and step size
$h > 0$ from the ambient Gaussian Dirichlet energy. -/
theorem integral_sq_shift_le_gaussEnergy (hd : 1 ≤ d) :
    ∃ C_shift > 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      ∀ (ξ : EuclideanSpace ℝ (Fin d)), ‖ξ‖ = 1 → ∀ {h : ℝ}, 0 < h →
        ∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2) ≤
          ENNReal.ofReal (C_shift * h ^ 2) * gaussEnergy g := by
  let cG : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 2)
  have hcG_pos : 0 < cG := by positivity
  let v1 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv1_pos : 0 < v1 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
    measure_ball_lt_top.ne
  let C_shift : ℝ := 8 * (4 : ℝ) ^ d / (cG * v1)
  refine ⟨C_shift, by positivity, ?_⟩
  intro g hg_meas ξ hξ h hh_pos
  have ht_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
  have hgf := (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((h / 2) • ξ) (h / 4)
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hvolB : volume B = ENNReal.ofReal ((h / 4) ^ d * v1) := by
    dsimp only [B, v1]
    rw [Measure.addHaar_ball_of_pos volume ((h / 2) • ξ) (by positivity),
      finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hgauss_lb : ∀ z ∈ B, cG * h ^ (-(d : ℝ)) ≤ gaussianWholeSpaceKernel (h ^ 2) 0 z ∧
      cG * h ^ (-(d : ℝ)) ≤ gaussianWholeSpaceKernel (h ^ 2) (h • ξ) z := by
    intro z hz
    have hdist : ‖z - (h / 2) • ξ‖ < h / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have hhalf : ‖(h / 2) • ξ‖ = h / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hξ, mul_one]
    have hnorm0 : ‖(0 : EuclideanSpace ℝ (Fin d)) - z‖ ≤ h := by
      rw [zero_sub, norm_neg, show z = (z - (h / 2) • ξ) + (h / 2) • ξ by abel_nf]
      exact (norm_add_le _ _).trans (by linarith)
    have hnorm1 : ‖h • ξ - z‖ ≤ h := by
      rw [norm_sub_rev, show z - h • ξ = (z - (h / 2) • ξ) - (h / 2) • ξ by
        rw [sub_sub, ← add_smul]; norm_num]
      exact (norm_sub_le _ _).trans (by linarith)
    have hbound : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u - v‖ ≤ h →
        cG * h ^ (-(d : ℝ)) ≤ gaussianWholeSpaceKernel (h ^ 2) u v := fun u v huv ↦ by
      have hbase : (4 * Real.pi * (h ^ 2 / 2)) ^ (-(d : ℝ) / 2) =
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * h ^ (-(d : ℝ)) := by
        rw [show 4 * Real.pi * (h ^ 2 / 2) = 2 * Real.pi * h ^ 2 by ring,
          Real.mul_rpow (by positivity) (sq_nonneg h), ← Real.rpow_natCast h 2,
          ← Real.rpow_mul hh_pos.le,
          show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring]
      rw [gaussianWholeSpaceKernel_of_pos ht_pos, TauCeti.heatKernel_apply,
        finrank_euclideanSpace_fin, hbase,
        show cG * h ^ (-(d : ℝ)) =
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * h ^ (-(d : ℝ)) * Real.exp (-1 / 2) by
          dsimp only [cG]; ring]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : ‖u - v‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huv 2
      have hdiv : ‖u - v‖ ^ 2 / (2 * h ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      rw [show 4 * (h ^ 2 / 2) = 2 * h ^ 2 by ring, neg_div, neg_div]; linarith
    exact ⟨hbound 0 z hnorm0, hbound (h • ξ) z hnorm1⟩
  have hterm_le : ∀ a : EuclideanSpace ℝ (Fin d),
      (∫⁻ z in B, ∫⁻ x, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + a) (x + z) *
        (g (x + a) - g (x + z)) ^ 2)) ≤
        ENNReal.ofReal (2 * h ^ 2) * gaussEnergyStep (h ^ 2) g := by
    intro a
    have hinner_eq : ∀ z, (∫⁻ x, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + a) (x + z) *
        (g (x + a) - g (x + z)) ^ 2)) =
        ∫⁻ u, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) u (u + (z - a)) *
          (g u - g (u + (z - a))) ^ 2) := fun z ↦ by
      rw [← lintegral_add_right_eq_self (fun u ↦ ENNReal.ofReal
        (gaussianWholeSpaceKernel (h ^ 2) u (u + (z - a)) *
          (g u - g (u + (z - a))) ^ 2)) a]
      exact lintegral_congr fun u ↦ by rw [show u + a + (z - a) = u + z by abel]
    simp_rw [hinner_eq]
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun uz ↦
      ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) uz.1 (uz.1 + (uz.2 - a)) *
        (g uz.1 - g (uz.1 + (uz.2 - a))) ^ 2)
    have hφ_m : Measurable φ :=
      ((hgf.measurable.comp (measurable_const.prodMk
        (measurable_fst.prodMk (measurable_fst.add (measurable_snd.sub measurable_const))))).mul
        (((hg_meas.comp measurable_fst).sub (hg_meas.comp (measurable_fst.add
          (measurable_snd.sub measurable_const)))).pow_const 2)).ennreal_ofReal
    calc (∫⁻ z in B, ∫⁻ u, φ (u, z))
        = ∫⁻ u, ∫⁻ z in B, φ (u, z) :=
          (lintegral_prod_symm φ hφ_m.aemeasurable).symm.trans (lintegral_prod φ hφ_m.aemeasurable)
      _ ≤ ∫⁻ u, ∫⁻ z, φ (u, z) := lintegral_mono fun u ↦ setLIntegral_le_lintegral _ _
      _ = ∫⁻ u, ∫⁻ y, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) u y * (g u - g y) ^ 2) := by
          refine lintegral_congr fun u ↦ ?_
          have hshift : (fun z ↦ φ (u, z)) = fun z ↦ ENNReal.ofReal
              (gaussianWholeSpaceKernel (h ^ 2) u (z + (u - a)) *
                (g u - g (z + (u - a))) ^ 2) := by
            ext z; dsimp only [φ]; rw [show u + (z - a) = z + (u - a) by abel]
          rw [hshift, lintegral_add_right_eq_self (fun y ↦
            ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) u y * (g u - g y) ^ 2)) (u - a)]
      _ = ENNReal.ofReal (2 * h ^ 2) * gaussEnergyStep (h ^ 2) g := by
          rw [gaussEnergyStep_of_pos ht_pos, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show (2 * h ^ 2) * (1 / (2 * h ^ 2)) = 1 by field_simp [hh_pos.ne'],
            ENNReal.ofReal_one, one_mul]
  have hpt_bound : ∀ z ∈ B, ∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2) ≤
      ENNReal.ofReal ((2 / cG) * h ^ (d : ℝ)) *
        ((∫⁻ x, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + h • ξ) (x + z) *
            (g (x + h • ξ) - g (x + z)) ^ 2)) +
          ∫⁻ x, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + 0) (x + z) *
            (g (x + 0) - g (x + z)) ^ 2)) := by
    intro z hz
    obtain ⟨hlb0, hlb1⟩ := hgauss_lb z hz
    have hhm : ∀ a : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦
        ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + a) (x + z) *
          (g (x + a) - g (x + z)) ^ 2)) := fun a ↦
      ((hgf.measurable.comp (measurable_const.prodMk
        ((measurable_id.add measurable_const).prodMk (measurable_id.add measurable_const)))).mul
        (((hg_meas.comp (measurable_id.add measurable_const)).sub
          (hg_meas.comp (measurable_id.add measurable_const))).pow_const 2)).ennreal_ofReal
    rw [← lintegral_add_left (hhm (h • ξ)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have hk_tr : ∀ a : EuclideanSpace ℝ (Fin d),
        gaussianWholeSpaceKernel (h ^ 2) (x + a) (x + z) =
          gaussianWholeSpaceKernel (h ^ 2) a z := fun a ↦ by
      rw [gaussianWholeSpaceKernel_of_pos ht_pos, gaussianWholeSpaceKernel_of_pos ht_pos]
      congr 1; abel
    have hscale : (2 / cG) * h ^ (d : ℝ) * (cG * h ^ (-(d : ℝ))) = 2 := by
      have hinv : h ^ (d : ℝ) * h ^ (-(d : ℝ)) = 1 := by
        rw [← Real.rpow_add hh_pos, add_neg_cancel, Real.rpow_zero]
      calc (2 / cG) * h ^ (d : ℝ) * (cG * h ^ (-(d : ℝ)))
          = (2 / cG * cG) * (h ^ (d : ℝ) * h ^ (-(d : ℝ))) := by ring
        _ = 2 := by rw [div_mul_cancel₀ _ hcG_pos.ne', hinv, mul_one]
    rw [← ENNReal.ofReal_add (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (sq_nonneg _))
        (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : (g (x + h • ξ) - g x) ^ 2 ≤ (2 / cG) * h ^ (d : ℝ) *
        (cG * h ^ (-(d : ℝ)) * (g (x + h • ξ) - g (x + z)) ^ 2 +
          cG * h ^ (-(d : ℝ)) * (g (x + 0) - g (x + z)) ^ 2) := by
      rw [← mul_add, ← mul_assoc, hscale, add_zero]
      nlinarith [sq_nonneg ((g (x + h • ξ) - g (x + z)) - (g (x + z) - g x))]
    refine htri.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · rw [hk_tr (h • ξ)]; exact mul_le_mul_of_nonneg_right hlb1 (sq_nonneg _)
    · rw [hk_tr 0]; exact mul_le_mul_of_nonneg_right hlb0 (sq_nonneg _)
  have hm_outer : ∀ a : EuclideanSpace ℝ (Fin d), Measurable (fun z ↦
      ∫⁻ x, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + a) (x + z) *
        (g (x + a) - g (x + z)) ^ 2)) := fun a ↦
    ((hgf.measurable.comp (measurable_const.prodMk
      ((measurable_snd.add measurable_const).prodMk (measurable_snd.add measurable_fst)))).mul
      (((hg_meas.comp (measurable_snd.add measurable_const)).sub
        (hg_meas.comp (measurable_snd.add measurable_fst))).pow_const 2)).ennreal_ofReal
      |>.lintegral_prod_right'
  have hB_int : (∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2)) * volume B ≤
      ENNReal.ofReal ((2 / cG) * h ^ (d : ℝ) * (4 * h ^ 2)) * gaussEnergyStep (h ^ 2) g := by
    calc (∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2)) * volume B
        = ∫⁻ _ in B, ∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2) :=
          (setLIntegral_const B _).symm
      _ ≤ ∫⁻ z in B, ENNReal.ofReal ((2 / cG) * h ^ (d : ℝ)) *
            ((∫⁻ x, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + h • ξ) (x + z) *
                (g (x + h • ξ) - g (x + z)) ^ 2)) +
              ∫⁻ x, ENNReal.ofReal (gaussianWholeSpaceKernel (h ^ 2) (x + 0) (x + z) *
                (g (x + 0) - g (x + z)) ^ 2)) :=
          setLIntegral_mono_ae' hB_meas (ae_of_all _ hpt_bound)
      _ ≤ ENNReal.ofReal ((2 / cG) * h ^ (d : ℝ)) *
            (ENNReal.ofReal (2 * h ^ 2) * gaussEnergyStep (h ^ 2) g +
              ENNReal.ofReal (2 * h ^ 2) * gaussEnergyStep (h ^ 2) g) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm_outer (h • ξ))]
          exact mul_le_mul' le_rfl (add_le_add (hterm_le (h • ξ)) (hterm_le 0))
      _ = ENNReal.ofReal ((2 / cG) * h ^ (d : ℝ) * (4 * h ^ 2)) * gaussEnergyStep (h ^ 2) g := by
          rw [← two_mul, ← ENNReal.ofReal_ofNat 2, ← mul_assoc (ENNReal.ofReal 2),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 / cG) * h ^ (d : ℝ))]
          congr 2; ring
  have hinv_vol : ENNReal.ofReal (((h / 4) ^ d * v1)⁻¹) * volume B = 1 := by
    rw [hvolB, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  calc ∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2)
      = (ENNReal.ofReal (((h / 4) ^ d * v1)⁻¹) * volume B) *
          ∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2) := by rw [hinv_vol, one_mul]
    _ = ENNReal.ofReal (((h / 4) ^ d * v1)⁻¹) *
          ((∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2)) * volume B) := by ring
    _ ≤ ENNReal.ofReal (((h / 4) ^ d * v1)⁻¹) *
          (ENNReal.ofReal ((2 / cG) * h ^ (d : ℝ) * (4 * h ^ 2)) * gaussEnergyStep (h ^ 2) g) :=
        mul_le_mul' le_rfl hB_int
    _ = ENNReal.ofReal (C_shift * h ^ 2) * gaussEnergyStep (h ^ 2) g := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [Real.rpow_natCast, div_pow h 4 d]
        dsimp only [C_shift]; field_simp [hcG_pos.ne', hv1_pos.ne', hh_pos.ne']; ring
    _ ≤ ENNReal.ofReal (C_shift * h ^ 2) * gaussEnergy g :=
        mul_le_mul' le_rfl (gaussEnergyStep_le_gaussEnergy ht_pos g)

/-- Elementary 1D discrete Hardy inequality with constant $16$: for any sequence with $a_0 = 0$,
$\sum_{k=0}^{M-1} (a_{k+1}/(k+1))^2 \le 16 \sum_{k=0}^{M-1} (a_{k+1} - a_k)^2$. -/
theorem discrete_hardy_sq (a : ℕ → ℝ) (ha0 : a 0 = 0) (M : ℕ) :
    ∑ k ∈ Finset.range M, (a (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
      16 * ∑ k ∈ Finset.range M, (a (k + 1) - a k) ^ 2 := by
  let w : ℕ → ℝ := fun k ↦ 2 / ((k + 1 : ℕ) : ℝ)
  have htelesc : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (w k - w (k + 1)) * a (k + 1) ^ 2) + w m * a m ^ 2 =
        ∑ k ∈ Finset.range m, w k * (a (k + 1) ^ 2 - a k ^ 2) := by
    intro m; induction m with
    | zero => simp [ha0]
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hlhs : ∑ k ∈ Finset.range M, (a (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
      ∑ k ∈ Finset.range M, (w k - w (k + 1)) * a (k + 1) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    have hw_diff : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ w k - w (k + 1) := by
      dsimp only [w]; rw [show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        div_sub_div _ _ hk1.ne' hpos1.ne', div_le_div_iff₀ (sq_pos_of_pos hk1) (mul_pos hk1 hpos1)]
      nlinarith [show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k]
    rw [div_pow, ← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right hw_diff (sq_nonneg _)
  have hrhs : ∑ k ∈ Finset.range M, w k * (a (k + 1) ^ 2 - a k ^ 2) ≤
      ∑ k ∈ Finset.range M,
        ((1 / 2 : ℝ) * (a (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2 + 8 * (a (k + 1) - a k) ^ 2) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hw_nn : 0 ≤ w k := by dsimp only [w]; positivity
    rw [show w k * (a (k + 1) ^ 2 - a k ^ 2) = 4 * (a (k + 1) / ((k + 1 : ℕ) : ℝ)) *
      (a (k + 1) - a k) - w k * (a (k + 1) - a k) ^ 2 by dsimp only [w]; field_simp [hk1.ne']; ring]
    nlinarith [sq_nonneg (a (k + 1) / ((k + 1 : ℕ) : ℝ) - 4 * (a (k + 1) - a k)),
      mul_nonneg hw_nn (sq_nonneg (a (k + 1) - a k))]
  have hwm_nn : 0 ≤ w M * a M ^ 2 := by dsimp only [w]; positivity
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hrhs
  linarith [htelesc M]

private lemma exists_ortho_split (hd : 1 ≤ d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin d) ≃ᵐ ℝ × (Fin (d - 1) → ℝ),
      MeasurePreserving Φ volume (volume.prod volume) ∧
      MeasurePreserving Φ.symm (volume.prod volume) volume ∧
      Continuous Φ ∧ Continuous Φ.symm ∧
      (∀ t s y, Φ.symm (t + s, y) = Φ.symm (t, y) + s • ξ) ∧
      (∀ t₁ t₂ y, dist (Φ.symm (t₁, y)) (Φ.symm (t₂, y)) = |t₁ - t₂|) := by
  let m : ℕ := d - 1
  have hdm : d = m + 1 := by omega
  let eFin : Fin d ≃ Fin (m + 1) := finCongr hdm
  let i₀ : Fin d := eFin.symm 0
  have horth : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict fun _ ↦ ξ) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i = j := by rw [mem_singleton_iff.mp hi, mem_singleton_iff.mp hj]
    have hsub : (⟨i, hi⟩ : ({i₀} : Set (Fin d))) = ⟨j, hj⟩ := Subtype.ext hij
    simp only [hsub, ↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq, hξ, one_pow]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbi₀ : b i₀ = ξ := hb i₀ (mem_singleton i₀)
  let e1 : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    b.repr.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let e2 : (Fin d → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin
  let e3 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (0 : Fin (m + 1))
  let Φ : EuclideanSpace ℝ (Fin d) ≃ᵐ ℝ × (Fin m → ℝ) := (e1.trans e2).trans e3
  have hmpΦ : MeasurePreserving Φ volume (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) (0 : Fin (m + 1))).comp
      ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eFin).comp
        ((PiLp.volume_preserving_ofLp (ι := Fin d)).comp
          (LinearIsometryEquiv.measurePreserving b.repr)))
  have hcontΦ : Continuous Φ :=
    ((continuous_apply (0 : Fin (m + 1))).prodMk
      (continuous_pi fun j ↦ continuous_apply (Fin.succAbove 0 j))).comp
      ((continuous_pi fun i ↦ continuous_apply (eFin.symm i)).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp b.repr.continuous))
  have hc3s : Continuous e3.symm := continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
  have hcontΦ_symm : Continuous Φ.symm :=
    (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).comp
      ((continuous_pi fun i ↦ continuous_apply (eFin i)).comp hc3s)
  have hsymm_add : ∀ t s y, Φ.symm (t + s, y) = Φ.symm (t, y) + s • ξ := by
    intro t s y
    have hcoeff : ∀ i : Fin d, (e2.symm (e3.symm (t + s, y))) i =
        (e2.symm (e3.symm (t, y))) i + (if i = i₀ then s else 0) := by
      intro i
      change Fin.insertNth (α := fun _ ↦ ℝ) 0 (t + s) y (eFin i) =
        Fin.insertNth (α := fun _ ↦ ℝ) 0 t y (eFin i) + (if i = i₀ then s else 0)
      by_cases hi : i = i₀
      · subst hi; rw [eFin.apply_symm_apply 0, Fin.insertNth_apply_same,
          Fin.insertNth_apply_same]; simp
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq
          (fun h0 ↦ hi (eFin.injective (by simpa [i₀] using h0)))
        rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; simp [hi]
    refine b.repr.injective ?_
    ext i
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      show b.repr ξ i = if i = i₀ then 1 else 0 by rw [← hbi₀, b.repr_self, PiLp.single_apply],
      show b.repr (Φ.symm (t + s, y)) i = (e2.symm (e3.symm (t + s, y))) i by
        change b.repr (b.repr.symm (WithLp.toLp 2 (e2.symm (e3.symm (t + s, y))))) i = _
        rw [b.repr.apply_symm_apply],
      show b.repr (Φ.symm (t, y)) i = (e2.symm (e3.symm (t, y))) i by
        change b.repr (b.repr.symm (WithLp.toLp 2 (e2.symm (e3.symm (t, y))))) i = _
        rw [b.repr.apply_symm_apply],
      hcoeff i]
    by_cases h : i = i₀ <;> simp [h]
  have hdist : ∀ t₁ t₂ y, dist (Φ.symm (t₁, y)) (Φ.symm (t₂, y)) = |t₁ - t₂| := fun t₁ t₂ y ↦ by
    rw [dist_eq_norm, show Φ.symm (t₁, y) = Φ.symm (t₂, y) + (t₁ - t₂) • ξ by
        simpa only [add_sub_cancel] using hsymm_add t₂ (t₁ - t₂) y,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hξ, mul_one]
  exact ⟨Φ, hmpΦ, hmpΦ.symm, hcontΦ, hcontΦ_symm, hsymm_add, hdist⟩

/-! ### Hardy Inequality on Bounded Open Uniform Cone Domains -/

private lemma lintegral_Ico_shift' {f : ℝ → ℝ≥0∞} (a h : ℝ) :
    ∫⁻ s in Ico 0 h, f (a + s) = ∫⁻ t in Ico a (a + h), f t := by
  have hmp := measurePreserving_add_left (volume : Measure ℝ) a
  have hpre : (fun s : ℝ ↦ a + s) ⁻¹' Ico a (a + h) = Ico 0 h := by ext s; simp [mem_Ico]
  have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft a) f (Ico a (a + h))
  rwa [hpre] at h1

private lemma biUnion_Ico_range (t₀ h : ℝ) (hh : 0 < h) (M : ℕ) :
    (⋃ k ∈ Finset.range M, Ico (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h)) =
      Ico t₀ (t₀ + (M : ℝ) * h) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, ih]
      exact Ico_union_Ico_eq_Ico (by linarith [mul_nonneg (Nat.cast_nonneg M) hh.le])
        (by push_cast; nlinarith)

private lemma pairwiseDisjoint_Ico_range (t₀ h : ℝ) (hh : 0 < h) (M : ℕ) :
    (Finset.range M : Set ℕ).PairwiseDisjoint
      (fun k ↦ Ico (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h)) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    nlinarith [ht₁.2, ht₂.1]
  · have : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    nlinarith [ht₂.2, ht₁.1]

private lemma lintegral_Ico_sum_shift (φ : ℕ → ℝ → ℝ≥0∞) (hφ : ∀ k, Measurable (φ k))
    (t₀ h : ℝ) (M : ℕ) :
    (∫⁻ s in Ico 0 h, ∑ k ∈ Finset.range M, φ k (t₀ + (k : ℝ) * h + s)) =
      ∑ k ∈ Finset.range M, ∫⁻ t in Ico (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h),
        φ k t := by
  have hm : ∀ k ∈ Finset.range M, Measurable (fun s : ℝ ↦ φ k (t₀ + (k : ℝ) * h + s)) :=
    fun k _ ↦ (hφ k).comp (measurable_const.add measurable_id)
  rw [lintegral_finsetSum _ hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs := lintegral_Ico_shift' (f := φ k) (t₀ + (k : ℝ) * h) h
  rwa [show t₀ + (k : ℝ) * h + h = t₀ + ((k + 1 : ℕ) : ℝ) * h by push_cast; ring] at hs

private lemma local_hardy_uniformCone (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_notD : x₀ ∉ D)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    (hcone : ∀ y ∈ closure D ∩ Metric.ball x₀ ε, puncturedConeSet y ξ ε ⊆ D)
    {C_shift : ℝ} (hCs_pos : 0 < C_shift)
    (hshift : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      ∀ {h : ℝ}, 0 < h → ∫⁻ x, ENNReal.ofReal ((g (x + h • ξ) - g x) ^ 2) ≤
        ENNReal.ofReal (C_shift * h ^ 2) * gaussEnergy g) :
    let K : ℝ := 2 * (1 + Real.cos ε) / (1 - Real.cos ε) + 2
    let r₀ : ℝ := min (ε / 16) (ε / (16 * K))
    0 < r₀ ∧ ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      (∀ x, x ∉ D → g x = 0) →
      ∫⁻ w in D ∩ Metric.ball x₀ r₀, ENNReal.ofReal ((g w / boundaryDist D w) ^ 2) ≤
        ENNReal.ofReal (16 * K ^ 2 * C_shift) * gaussEnergy g := by
  have hcos_lt1 : Real.cos ε < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hε0.le, hεpi.trans (by linarith [Real.pi_pos])⟩ hε0
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hεpi⟩
  let K : ℝ := 2 * (1 + Real.cos ε) / (1 - Real.cos ε) + 2
  have h1mcos_pos : 0 < 1 - Real.cos ε := sub_pos.mpr hcos_lt1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK_gt2 : 2 < K := by
    have : 0 < 2 * (1 + Real.cos ε) / (1 - Real.cos ε) := by positivity
    dsimp only [K]; linarith
  let r₀ : ℝ := min (ε / 16) (ε / (16 * K))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_le1 : r₀ ≤ ε / 16 := min_le_left _ _
  have hr₀_le2 : K * r₀ ≤ ε / 16 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  refine ⟨hr₀_pos, ?_⟩
  intro g hg_meas hg_zero
  obtain ⟨Φ, _, hmpΦ_symm, _, hcontΦ_symm, hsymm_add, hdist⟩ := exists_ortho_split hd hξ
  have hDc_ne : Dᶜ.Nonempty := ⟨x₀, hx₀_notD⟩
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := D ∩ Metric.ball x₀ r₀
  have hB₀_open : IsOpen B₀ := hD_open.inter isOpen_ball
  have hB₀_meas : MeasurableSet B₀ := hB₀_open.measurableSet
  have hbd_meas : Measurable (boundaryDist D) := (continuous_boundaryDist D).measurable
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 1 / (2 : ℝ) ^ n₀ ≤ ε / 16 := by
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 16)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n₀, by simpa only [one_div, inv_pow] using hn₀.le⟩
  have hlevel : ∀ n : ℕ, n₀ ≤ n →
      let h : ℝ := 1 / (2 : ℝ) ^ n
      ∫⁻ w in B₀, ENNReal.ofReal ((g w / (K * boundaryDist D w + h)) ^ 2) ≤
        ENNReal.ofReal (16 * C_shift) * gaussEnergy g := by
    intro n hn h
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have hh_le : h ≤ ε / 16 :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) hn)).trans hn₀
    have hfiber : ∀ y : Fin (d - 1) → ℝ,
        ∫⁻ t in {t : ℝ | Φ.symm (t, y) ∈ B₀}, ENNReal.ofReal ((g (Φ.symm (t, y)) /
            (K * boundaryDist D (Φ.symm (t, y)) + h)) ^ 2) ≤
          ENNReal.ofReal (16 / h ^ 2) *
            ∫⁻ t : ℝ, ENNReal.ofReal ((g (Φ.symm (t, y)) - g (Φ.symm (t - h, y))) ^ 2) := by
      intro y
      by_cases hne : ({t : ℝ | Φ.symm (t, y) ∈ B₀}).Nonempty
      · obtain ⟨t₁, ht₁⟩ := hne
        let A : Set ℝ := {t : ℝ | Φ.symm (t, y) ∈ D ∩ Metric.ball x₀ (ε / 4)}
        have hA_ne : A.Nonempty :=
          ⟨t₁, ht₁.1, Metric.ball_subset_ball (hr₀_le1.trans (by linarith)) ht₁.2⟩
        have hA_bdd : BddBelow A := ⟨t₁ - ε / 2, fun t ht ↦ by
          have hd1 : dist (Φ.symm (t, y)) (Φ.symm (t₁, y)) < ε / 2 := by
            calc dist (Φ.symm (t, y)) (Φ.symm (t₁, y))
                ≤ dist (Φ.symm (t, y)) x₀ + dist x₀ (Φ.symm (t₁, y)) := dist_triangle _ _ _
              _ = dist (Φ.symm (t, y)) x₀ + dist (Φ.symm (t₁, y)) x₀ := by rw [dist_comm x₀]
              _ < ε / 4 + r₀ := add_lt_add ht.2 ht₁.2
              _ < ε / 2 := by linarith
          rw [hdist] at hd1; linarith [(abs_lt.mp hd1).1]⟩
        let tStar : ℝ := sInf A
        have ht_ge : ∀ t, Φ.symm (t, y) ∈ B₀ → tStar ≤ t := fun t ht ↦
          csInf_le hA_bdd ⟨ht.1, Metric.ball_subset_ball (hr₀_le1.trans (by linarith)) ht.2⟩
        have ht_le : ∀ t, Φ.symm (t, y) ∈ B₀ →
            t - tStar ≤ K * boundaryDist D (Φ.symm (t, y)) := by
          intro t ht
          let w := Φ.symm (t, y); let δ := boundaryDist D w
          have hδ_pos : 0 < δ := boundaryDist_pos_of_isOpen hD_open hDc_ne ht.1
          have hδ_lt : δ < r₀ := (boundaryDist_le_dist_of_notMem hx₀_notD).trans_lt ht.2
          by_contra hgt; push Not at hgt
          obtain ⟨s, hsA, hs_lt⟩ := (csInf_lt_iff hA_bdd hA_ne).mp (by linarith : tStar < t - K * δ)
          let z := Φ.symm (s, y)
          have hz_cl : z ∈ closure D ∩ Metric.ball x₀ ε :=
            ⟨subset_closure hsA.1, Metric.ball_subset_ball (by linarith) hsA.2⟩
          have hts_gt : K * δ < t - s := by linarith
          have hts_lt : t - s < ε / 2 := by
            have h1 : dist w z < ε / 2 := by
              calc dist w z ≤ dist w x₀ + dist x₀ z := dist_triangle _ _ _
                _ = dist w x₀ + dist z x₀ := by rw [dist_comm x₀]
                _ < r₀ + ε / 4 := add_lt_add ht.2 hsA.2
                _ < ε / 2 := by linarith
            rw [hdist] at h1; exact (abs_lt.mp h1).2
          obtain ⟨q, hq_notD, hqw_lt⟩ :=
            (Metric.infDist_lt_iff hDc_ne).mp (by change δ < (3 / 2 : ℝ) * δ; linarith)
          have hqw_norm : ‖q - w‖ < (3 / 2 : ℝ) * δ := by
            rwa [dist_eq_norm, norm_sub_rev] at hqw_lt
          have hwz : w - z = (t - s) • ξ := by
            have h1 := hsymm_add s (t - s) y
            rw [add_sub_cancel] at h1
            change w = z + (t - s) • ξ at h1
            rw [h1, add_sub_cancel_left]
          have hqz : q - z = (t - s) • ξ + (q - w) := by rw [← hwz]; abel
          have hts_pos : 0 < t - s := (mul_pos hK_pos hδ_pos).trans hts_gt
          have hnorm_smul : ‖(t - s) • ξ‖ = t - s := by
            rw [norm_smul, Real.norm_of_nonneg hts_pos.le, hξ, mul_one]
          have hqz_le : ‖q - z‖ ≤ (t - s) + ‖q - w‖ := by
            rw [hqz]; exact (norm_add_le _ _).trans_eq (by rw [hnorm_smul])
          have hqz_ge : (t - s) - ‖q - w‖ ≤ ‖q - z‖ := by
            have h1 : t - s = ‖(q - z) - (q - w)‖ := by rw [hqz, add_sub_cancel_right, hnorm_smul]
            linarith [norm_sub_le (q - z) (q - w)]
          have hinner_ge : (t - s) - ‖q - w‖ ≤ ⟪q - z, ξ⟫ := by
            rw [hqz, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq, hξ, one_pow, mul_one]
            have hcs := abs_real_inner_le_norm (q - w) ξ; rw [hξ, mul_one] at hcs
            linarith [(abs_le.mp hcs).1]
          have hcos_le : Real.cos ε * ‖q - z‖ ≤ ⟪q - z, ξ⟫ := by
            have hK_mul : (1 - Real.cos ε) * K =
                2 * (1 + Real.cos ε) + 2 * (1 - Real.cos ε) := by
              dsimp only [K]; field_simp [h1mcos_pos.ne']
            have hstep : (1 + Real.cos ε) * ‖q - w‖ ≤ (1 - Real.cos ε) * (t - s) := by
              nlinarith [mul_lt_mul_of_pos_left hts_gt h1mcos_pos,
                mul_lt_mul_of_pos_left hqw_norm (show 0 < 1 + Real.cos ε by linarith)]
            exact (mul_le_mul_of_nonneg_left hqz_le hcos_nn).trans
              ((by linarith : Real.cos ε * ((t - s) + ‖q - w‖) ≤ (t - s) - ‖q - w‖).trans
                hinner_ge)
          exact hq_notD (hcone z hz_cl ⟨hcos_le, by nlinarith, by linarith⟩)
        have ht₁_diff : t₁ - tStar < ε / 16 := by
          have h1 := ht_le t₁ ht₁
          have h2 := (boundaryDist_le_dist_of_notMem hx₀_notD).trans_lt ht₁.2
          linarith [mul_lt_mul_of_pos_left h2 hK_pos]
        have hzero_left : ∀ s ∈ Ico (tStar - h) tStar, g (Φ.symm (s, y)) = 0 := fun s hs ↦
          hg_zero (Φ.symm (s, y)) fun hsD ↦ by
            have hdist_s : dist (Φ.symm (s, y)) x₀ < ε / 4 := by
              have hts1 : dist (Φ.symm (s, y)) (Φ.symm (t₁, y)) = |s - t₁| := hdist s t₁ y
              have habs : |s - t₁| = t₁ - s := by
                rw [abs_of_neg (by linarith [ht_ge t₁ ht₁, hs.2])]; ring
              calc dist (Φ.symm (s, y)) x₀
                  ≤ dist (Φ.symm (s, y)) (Φ.symm (t₁, y)) + dist (Φ.symm (t₁, y)) x₀ :=
                    dist_triangle _ _ _
                _ < (t₁ - s) + r₀ := by rw [hts1, habs]; exact add_lt_add_of_le_of_lt le_rfl ht₁.2
                _ < ε / 4 := by linarith [hs.1]
            exact not_le_of_gt hs.2 (csInf_le hA_bdd ⟨hsD, hdist_s⟩)
        let M_steps : ℕ := Nat.ceil ((ε / 8) / h)
        have hMh : ε / 8 ≤ (M_steps : ℝ) * h := (div_le_iff₀ hh_pos).mp (Nat.le_ceil _)
        let f : ℝ → ℝ := fun t ↦ g (Φ.symm (t, y))
        have hf_meas : Measurable f :=
          hg_meas.comp (hcontΦ_symm.measurable.comp (measurable_id.prodMk measurable_const))
        have hB₀_sub_Ico : {t : ℝ | Φ.symm (t, y) ∈ B₀} ⊆
            Ico tStar (tStar + (M_steps : ℝ) * h) := fun t ht ↦ by
          have h1 := ht_le t ht
          have h2 := (boundaryDist_le_dist_of_notMem hx₀_notD).trans_lt ht.2
          exact ⟨ht_ge t ht, by linarith [mul_lt_mul_of_pos_left h2 hK_pos]⟩
        have hstep_pt : ∀ s ∈ Ico 0 h,
            ∑ k ∈ Finset.range M_steps,
              ENNReal.ofReal ((f (tStar + (k : ℝ) * h + s) / (((k + 1 : ℕ) : ℝ) * h)) ^ 2) ≤
            ENNReal.ofReal (16 / h ^ 2) *
              ∑ k ∈ Finset.range M_steps, ENNReal.ofReal
                ((f (tStar + (k : ℝ) * h + s) - f (tStar + (k : ℝ) * h + s - h)) ^ 2) := by
          intro s hs
          let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else f (tStar + ((k - 1 : ℕ) : ℝ) * h + s)
          have hdiv := div_le_div_of_nonneg_right (discrete_hardy_sq a rfl M_steps) (sq_nonneg h)
          rw [show (∑ k ∈ Finset.range M_steps, (a (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2) / h ^ 2 =
              ∑ k ∈ Finset.range M_steps,
                (f (tStar + (k : ℝ) * h + s) / (((k + 1 : ℕ) : ℝ) * h)) ^ 2 by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [show a (k + 1) = f (tStar + (k : ℝ) * h + s) by simp [a]]; ring,
            show (16 * ∑ k ∈ Finset.range M_steps, (a (k + 1) - a k) ^ 2) / h ^ 2 =
              (16 / h ^ 2) * ∑ k ∈ Finset.range M_steps,
                (f (tStar + (k : ℝ) * h + s) - f (tStar + (k : ℝ) * h + s - h)) ^ 2 by
              rw [mul_div_right_comm]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
              cases k with
              | zero =>
                  have ha0 : a 0 = 0 := rfl
                  have ha1 : a 1 = f (tStar + (0 : ℕ) * h + s) := by simp [a]
                  have hz : f (tStar + (0 : ℕ) * h + s - h) = 0 :=
                    hzero_left _ ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
                  rw [ha0, ha1, hz]
              | succ k =>
                  have ha1 : a (k + 1) = f (tStar + (k : ℝ) * h + s) := by simp [a]
                  have ha2 : a (k + 1 + 1) = f (tStar + ((k + 1 : ℕ) : ℝ) * h + s) := by simp [a]
                  rw [ha1, ha2, show tStar + ((k + 1 : ℕ) : ℝ) * h + s - h =
                    tStar + (k : ℝ) * h + s by push_cast; ring]] at hdiv
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hdiv
        have hint_s : ∫⁻ s in Ico 0 h, ∑ k ∈ Finset.range M_steps,
              ENNReal.ofReal ((f (tStar + (k : ℝ) * h + s) / (((k + 1 : ℕ) : ℝ) * h)) ^ 2) ≤
            ENNReal.ofReal (16 / h ^ 2) * ∫⁻ s in Ico 0 h, ∑ k ∈ Finset.range M_steps,
              ENNReal.ofReal ((f (tStar + (k : ℝ) * h + s) -
                f (tStar + (k : ℝ) * h + s - h)) ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ hstep_pt)
        have hLHS_ge :
            ∫⁻ t in {t : ℝ | Φ.symm (t, y) ∈ B₀}, ENNReal.ofReal ((g (Φ.symm (t, y)) /
                (K * boundaryDist D (Φ.symm (t, y)) + h)) ^ 2) ≤
            ∫⁻ s in Ico 0 h, ∑ k ∈ Finset.range M_steps, ENNReal.ofReal
              ((f (tStar + (k : ℝ) * h + s) / (((k + 1 : ℕ) : ℝ) * h)) ^ 2) := by
          rw [lintegral_Ico_sum_shift
            (fun k t ↦ ENNReal.ofReal ((f t / (((k + 1 : ℕ) : ℝ) * h)) ^ 2))
            (fun k ↦ ((hf_meas.div_const _).pow_const 2).ennreal_ofReal) tStar h M_steps]
          have hsec_m : MeasurableSet {t : ℝ | Φ.symm (t, y) ∈ B₀} :=
            (hB₀_open.preimage (hcontΦ_symm.comp
              (continuous_id.prodMk continuous_const))).measurableSet
          have hunion : {t : ℝ | Φ.symm (t, y) ∈ B₀} =
              ⋃ k ∈ Finset.range M_steps, ({t : ℝ | Φ.symm (t, y) ∈ B₀} ∩
                Ico (tStar + (k : ℝ) * h) (tStar + ((k + 1 : ℕ) : ℝ) * h)) := by
            rw [← inter_iUnion₂, biUnion_Ico_range tStar h hh_pos M_steps,
              inter_eq_left.mpr hB₀_sub_Ico]
          have hdisj : (Finset.range M_steps : Set ℕ).PairwiseDisjoint
              (fun k ↦ {t : ℝ | Φ.symm (t, y) ∈ B₀} ∩
                Ico (tStar + (k : ℝ) * h) (tStar + ((k + 1 : ℕ) : ℝ) * h)) :=
            fun k₁ hk₁ k₂ hk₂ hne ↦
              (pairwiseDisjoint_Ico_range tStar h hh_pos M_steps hk₁ hk₂ hne).mono
                inter_subset_right inter_subset_right
          rw [hunion, lintegral_biUnion_finset hdisj (fun _ _ ↦ hsec_m.inter measurableSet_Ico)]
          refine Finset.sum_le_sum fun k _ ↦ (setLIntegral_mono_ae'
            (hsec_m.inter measurableSet_Ico) (ae_of_all _ fun t ⟨htB, htI⟩ ↦ ?_)).trans
            (lintegral_mono_set inter_subset_right)
          refine ENNReal.ofReal_le_ofReal (sq_le_sq.mpr ?_)
          have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * h := by positivity
          have hden_le : ((k + 1 : ℕ) : ℝ) * h ≤ K * boundaryDist D (Φ.symm (t, y)) + h := by
            have h1 := ht_le t htB; have h2 : (k : ℝ) * h ≤ t - tStar := by linarith [htI.1]
            push_cast; linarith
          rw [abs_div, abs_div, abs_of_pos (hden_pos.trans_le hden_le), abs_of_pos hden_pos]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
        have hRHS_le :
            ∫⁻ s in Ico 0 h, ∑ k ∈ Finset.range M_steps, ENNReal.ofReal
              ((f (tStar + (k : ℝ) * h + s) - f (tStar + (k : ℝ) * h + s - h)) ^ 2) ≤
            ∫⁻ t : ℝ, ENNReal.ofReal ((f t - f (t - h)) ^ 2) := by
          rw [lintegral_Ico_sum_shift (fun _ t ↦ ENNReal.ofReal ((f t - f (t - h)) ^ 2))
            (fun _ ↦ ((hf_meas.sub (hf_meas.comp
              (measurable_id.sub measurable_const))).pow_const 2).ennreal_ofReal) tStar h M_steps,
            ← lintegral_biUnion_finset (pairwiseDisjoint_Ico_range tStar h hh_pos M_steps)
              (fun _ _ ↦ measurableSet_Ico)]
          exact setLIntegral_le_lintegral _ _
        exact hLHS_ge.trans (hint_s.trans (mul_le_mul' le_rfl hRHS_le))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, lintegral_zero_measure]
        exact bot_le
    let F_lhs : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      B₀.indicator fun w ↦ ENNReal.ofReal ((g w / (K * boundaryDist D w + h)) ^ 2)
    have hF_lhs_m : Measurable F_lhs :=
      (((hg_meas.div ((measurable_const.mul hbd_meas).add measurable_const)).pow_const
        2).ennreal_ofReal).indicator hB₀_meas
    let F_rhs : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun w ↦ ENNReal.ofReal ((g w - g (w + (-h) • ξ)) ^ 2)
    have hF_rhs_m : Measurable F_rhs :=
      ((hg_meas.sub (hg_meas.comp (measurable_id.add measurable_const))).pow_const
        2).ennreal_ofReal
    have hlhs_prod : (∫⁻ w in B₀, ENNReal.ofReal ((g w / (K * boundaryDist D w + h)) ^ 2)) =
        ∫⁻ y : Fin (d - 1) → ℝ, ∫⁻ t in {t : ℝ | Φ.symm (t, y) ∈ B₀}, ENNReal.ofReal
          ((g (Φ.symm (t, y)) / (K * boundaryDist D (Φ.symm (t, y)) + h)) ^ 2) := by
      rw [← lintegral_indicator hB₀_meas,
        ← hmpΦ_symm.lintegral_comp_emb Φ.symm.measurableEmbedding F_lhs,
        lintegral_prod_symm (fun a ↦ F_lhs (Φ.symm a))
          (hF_lhs_m.comp Φ.symm.measurable).aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      have hsec_m : MeasurableSet {t : ℝ | Φ.symm (t, y) ∈ B₀} :=
        (hB₀_open.preimage (hcontΦ_symm.comp
          (continuous_id.prodMk continuous_const))).measurableSet
      rw [← lintegral_indicator hsec_m]
      refine lintegral_congr fun t ↦ ?_; dsimp only [F_lhs, Function.comp]
      by_cases ht : Φ.symm (t, y) ∈ B₀
      · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ {t : ℝ | Φ.symm (t, y) ∈ B₀} from ht)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem (show t ∉ {t : ℝ | Φ.symm (t, y) ∈ B₀} from ht)]
    have hrhs_prod : (∫⁻ y : Fin (d - 1) → ℝ, ∫⁻ t : ℝ,
        ENNReal.ofReal ((g (Φ.symm (t, y)) - g (Φ.symm (t - h, y))) ^ 2)) =
        ∫⁻ w, ENNReal.ofReal ((g (w + h • ξ) - g w) ^ 2) := by
      have hsub : ∀ t y, Φ.symm (t - h, y) = Φ.symm (t, y) + (-h) • ξ := fun t y ↦ by
        rw [sub_eq_add_neg, hsymm_add]
      simp_rw [hsub]
      rw [← lintegral_prod_symm (fun a ↦ F_rhs (Φ.symm a))
          (hF_rhs_m.comp Φ.symm.measurable).aemeasurable,
        hmpΦ_symm.lintegral_comp_emb Φ.symm.measurableEmbedding F_rhs,
        ← lintegral_add_right_eq_self F_rhs (h • ξ)]
      refine lintegral_congr fun w ↦ ?_
      dsimp only [F_rhs]
      rw [show w + h • ξ + (-h) • ξ = w by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]]
    calc ∫⁻ w in B₀, ENNReal.ofReal ((g w / (K * boundaryDist D w + h)) ^ 2)
        = ∫⁻ y : Fin (d - 1) → ℝ, ∫⁻ t in {t : ℝ | Φ.symm (t, y) ∈ B₀}, ENNReal.ofReal
            ((g (Φ.symm (t, y)) / (K * boundaryDist D (Φ.symm (t, y)) + h)) ^ 2) := hlhs_prod
      _ ≤ ∫⁻ y : Fin (d - 1) → ℝ, ENNReal.ofReal (16 / h ^ 2) *
            ∫⁻ t : ℝ, ENNReal.ofReal ((g (Φ.symm (t, y)) - g (Φ.symm (t - h, y))) ^ 2) :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal (16 / h ^ 2) * ∫⁻ w, ENNReal.ofReal ((g (w + h • ξ) - g w) ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrhs_prod]
      _ ≤ ENNReal.ofReal (16 / h ^ 2) * (ENNReal.ofReal (C_shift * h ^ 2) * gaussEnergy g) :=
          mul_le_mul' le_rfl (hshift hg_meas hh_pos)
      _ = ENNReal.ofReal (16 * C_shift) * gaussEnergy g := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hh_pos.ne']
  let fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun k w ↦
    ENNReal.ofReal ((g w / (K * boundaryDist D w + 1 / (2 : ℝ) ^ (n₀ + k))) ^ 2)
  have hfn_m : ∀ k, Measurable (fn k) := fun k ↦
    (((hg_meas.div ((measurable_const.mul hbd_meas).add measurable_const)).pow_const
      2).ennreal_ofReal)
  have hfn_mono : Monotone fn := fun k₁ k₂ hk w ↦ by
    refine ENNReal.ofReal_le_ofReal (sq_le_sq.mpr ?_)
    have hle : 1 / (2 : ℝ) ^ (n₀ + k₂) ≤ 1 / (2 : ℝ) ^ (n₀ + k₁) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hk n₀))
    have hbd_nn : 0 ≤ K * boundaryDist D w := mul_nonneg hK_pos.le (boundaryDist_nonneg D w)
    have h1 : 0 < K * boundaryDist D w + 1 / (2 : ℝ) ^ (n₀ + k₁) := by positivity
    have h2 : 0 < K * boundaryDist D w + 1 / (2 : ℝ) ^ (n₀ + k₂) := by positivity
    rw [abs_div, abs_div, abs_of_pos h1, abs_of_pos h2]
    exact div_le_div_of_nonneg_left (abs_nonneg _) h2 (by linarith)
  have hsup_eq : ∀ w ∈ B₀,
      ENNReal.ofReal ((g w / (K * boundaryDist D w)) ^ 2) = ⨆ k, fn k w := fun w hw ↦ by
    have hKδ_pos : 0 < K * boundaryDist D w :=
      mul_pos hK_pos (boundaryDist_pos_of_isOpen hD_open hDc_ne hw.1)
    have htend_h : Tendsto (fun k : ℕ ↦ (1 / (2 : ℝ) ^ (n₀ + k))) atTop (𝓝 0) := by
      have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul ((1 / 2 : ℝ) ^ n₀))
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by rw [← pow_add, one_div, inv_pow, one_div]
    exact tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.div (by simpa using htend_h.const_add (K * boundaryDist D w))
        hKδ_pos.ne').pow 2)) (tendsto_atTop_iSup (fun k₁ k₂ hk ↦ hfn_mono hk w))
  have hK_bd : ∫⁻ w in B₀, ENNReal.ofReal ((g w / (K * boundaryDist D w)) ^ 2) ≤
      ENNReal.ofReal (16 * C_shift) * gaussEnergy g := by
    rw [setLIntegral_congr_fun hB₀_meas hsup_eq, lintegral_iSup hfn_m hfn_mono]
    exact iSup_le fun k ↦ hlevel (n₀ + k) (Nat.le_add_right n₀ k)
  rw [show ∫⁻ w in B₀, ENNReal.ofReal ((g w / boundaryDist D w) ^ 2) =
      ENNReal.ofReal (K ^ 2) * ∫⁻ w in B₀, ENNReal.ofReal ((g w / (K * boundaryDist D w)) ^ 2) by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hB₀_meas fun w _ ↦ ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg K)]; congr 1; field_simp [hK_pos.ne']]
  calc ENNReal.ofReal (K ^ 2) * ∫⁻ w in B₀, ENNReal.ofReal ((g w / (K * boundaryDist D w)) ^ 2)
      ≤ ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (16 * C_shift) * gaussEnergy g) :=
        mul_le_mul' le_rfl hK_bd
    _ = ENNReal.ofReal (16 * K ^ 2 * C_shift) * gaussEnergy g := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg K)]; congr 2; ring

private lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ b ∈ s, t b, f x ∂μ ≤ ∑ b ∈ s, ∫⁻ x in t b, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- Hardy inequality on bounded open domains satisfying `HasUniformConeCondition D ε`:
$\int_D (g(x)/\delta_D(x))^2\,dx \le C_H\,(\mathcal{E}_{\mathrm{Gauss}}(g) + \int_D g(x)^2\,dx)$
for every measurable function $g$ vanishing outside $D$. -/
theorem hardy_inequality_uniformCone (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {ε : ℝ} (hcone : HasUniformConeCondition D ε) :
    ∃ C_H > 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      (∀ x, x ∉ D → g x = 0) →
      ∫⁻ x in D, ENNReal.ofReal ((g x / boundaryDist D x) ^ 2) ≤
        ENNReal.ofReal C_H * (gaussEnergy g + ∫⁻ x in D, ENNReal.ofReal (g x ^ 2)) := by
  obtain ⟨hε0, hεpi, hcone_pt⟩ := hcone
  obtain ⟨C_shift, hCs_pos, hshift_all⟩ := integral_sq_shift_le_gaussEnergy hd
  have hcos_lt1 : Real.cos ε < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hε0.le, hεpi.trans (by linarith [Real.pi_pos])⟩ hε0
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hεpi⟩
  have h1mcos_pos : 0 < 1 - Real.cos ε := sub_pos.mpr hcos_lt1
  let K : ℝ := 2 * (1 + Real.cos ε) / (1 - Real.cos ε) + 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let r₀ : ℝ := min (ε / 16) (ε / (16 * K))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hfr_comp : IsCompact (frontier D) :=
    (hD_bdd.isCompact_closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hfr_comp.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hr₀_pos⟩)
  let Fs : Finset (EuclideanSpace ℝ (Fin d)) := hF_fin.toFinset
  let U_fr : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x ∈ Fs, Metric.ball x r₀
  let K_int : Set (EuclideanSpace ℝ (Fin d)) := closure D \ U_fr
  have hK_int_comp : IsCompact K_int :=
    hD_bdd.isCompact_closure.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hK_int_sub : K_int ⊆ D := fun w ⟨hwcl, hwU⟩ ↦ by
    by_contra hnotD
    obtain ⟨x, hxF, hwx⟩ := mem_iUnion₂.mp (hF_cov ⟨hwcl, by rwa [hD_open.interior_eq]⟩)
    exact hwU (mem_iUnion₂.mpr ⟨x, hF_fin.mem_toFinset.mpr hxF, hwx⟩)
  have hball_bound : ∀ x ∈ Fs, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      (∀ z, z ∉ D → g z = 0) →
      ∫⁻ w in D ∩ Metric.ball x r₀, ENNReal.ofReal ((g w / boundaryDist D w) ^ 2) ≤
        ENNReal.ofReal (16 * K ^ 2 * C_shift) * gaussEnergy g := by
    intro x hxF g hg_meas hg_zero
    have hx_fr : x ∈ frontier D := hF_sub (hF_fin.mem_toFinset.mp hxF)
    have hx_notD : x ∉ D := by have := hx_fr.2; rwa [hD_open.interior_eq] at this
    obtain ⟨ξ, hξ, hcone_x⟩ := hcone_pt x hx_fr
    exact (local_hardy_uniformCone hd hD_open hε0 hεpi hx_notD hξ hcone_x hCs_pos
      (fun {f} hm {h} hh ↦ hshift_all hm ξ hξ hh)).2 hg_meas hg_zero
  obtain ⟨r₁, hr₁_pos, hr₁_lb⟩ : ∃ r₁ > 0, ∀ w ∈ K_int, r₁ ≤ boundaryDist D w := by
    by_cases hne : K_int.Nonempty
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
        hK_int_comp.exists_isMinOn hne (continuous_boundaryDist D).continuousOn
      have hDc_ne : Dᶜ.Nonempty := by
        obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
        refine ⟨(|R| + 1) • EuclideanSpace.single ⟨0, hd⟩ 1, fun hD ↦ ?_⟩
        have h1 := mem_closedBall_zero_iff.mp (hR hD)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single,
          Real.norm_of_nonneg zero_le_one, mul_one] at h1
        linarith [le_abs_self R]
      exact ⟨boundaryDist D w₀,
        boundaryDist_pos_of_isOpen hD_open hDc_ne (hK_int_sub hw₀_mem), fun w hw ↦ hw₀_min hw⟩
    · exact ⟨1, one_pos, fun w hw ↦ False.elim (hne ⟨w, hw⟩)⟩
  let C_H : ℝ := max ((Fs.card : ℝ) * (16 * K ^ 2 * C_shift) + 1) (1 / r₁ ^ 2)
  refine ⟨C_H, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro g hg_meas hg_zero
  have hD_split : D ⊆ (⋃ x ∈ Fs, D ∩ Metric.ball x r₀) ∪ K_int := fun w hw ↦ by
    by_cases hwU : w ∈ U_fr
    · obtain ⟨x, hxF, hwx⟩ := mem_iUnion₂.mp hwU; exact Or.inl (mem_iUnion₂.mpr ⟨x, hxF, hw, hwx⟩)
    · exact Or.inr ⟨subset_closure hw, hwU⟩
  have hpart1 : ∫⁻ w in ⋃ x ∈ Fs, D ∩ Metric.ball x r₀,
      ENNReal.ofReal ((g w / boundaryDist D w) ^ 2) ≤
      ENNReal.ofReal ((Fs.card : ℝ) * (16 * K ^ 2 * C_shift)) * gaussEnergy g :=
    (lintegral_biUnion_finset_le volume Fs _ _).trans ((Finset.sum_le_sum fun x hxF ↦
      hball_bound x hxF hg_meas hg_zero).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]))
  have hpart2 : ∫⁻ w in K_int, ENNReal.ofReal ((g w / boundaryDist D w) ^ 2) ≤
      ENNReal.ofReal (1 / r₁ ^ 2) * ∫⁻ w in D, ENNReal.ofReal (g w ^ 2) := by
    calc ∫⁻ w in K_int, ENNReal.ofReal ((g w / boundaryDist D w) ^ 2)
        ≤ ∫⁻ w in K_int, ENNReal.ofReal (1 / r₁ ^ 2) * ENNReal.ofReal (g w ^ 2) :=
          setLIntegral_mono_ae' hK_int_comp.measurableSet (ae_of_all _ fun w hw ↦ by
            rw [← ENNReal.ofReal_mul (by positivity), div_pow, one_div, inv_mul_eq_div]
            exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
              (sq_pos_of_pos hr₁_pos) (pow_le_pow_left₀ hr₁_pos.le (hr₁_lb w hw) 2)))
      _ = ENNReal.ofReal (1 / r₁ ^ 2) * ∫⁻ w in K_int, ENNReal.ofReal (g w ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / r₁ ^ 2) * ∫⁻ w in D, ENNReal.ofReal (g w ^ 2) :=
          mul_le_mul' le_rfl (lintegral_mono_set hK_int_sub)
  calc ∫⁻ w in D, ENNReal.ofReal ((g w / boundaryDist D w) ^ 2)
      ≤ (∫⁻ w in ⋃ x ∈ Fs, D ∩ Metric.ball x r₀,
            ENNReal.ofReal ((g w / boundaryDist D w) ^ 2)) +
          ∫⁻ w in K_int, ENNReal.ofReal ((g w / boundaryDist D w) ^ 2) :=
        (lintegral_mono_set hD_split).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal C_H * gaussEnergy g +
          ENNReal.ofReal C_H * ∫⁻ w in D, ENNReal.ofReal (g w ^ 2) :=
        (add_le_add hpart1 hpart2).trans (add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal
            ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))
    _ = ENNReal.ofReal C_H * (gaussEnergy g + ∫⁻ w in D, ENNReal.ofReal (g w ^ 2)) :=
        (mul_add _ _ _).symm

end PaperLib.Probability
