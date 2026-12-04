module

public import PaperLib.Analysis.Sobolev.Anisotropic.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Stampacchia Truncation, Corner Splines, and Lattice Calculus on Anisotropic Sobolev Spaces

This module develops Stampacchia truncation, smooth and piecewise-`C¹` corner-spline compositions,
lattice operations, and a compact-support criterion for zero boundary values on the anisotropic
first-order Sobolev spaces `AnisotropicSobolev.W1pAniso` and `AnisotropicSobolev.W1p0Aniso` for
vector exponents `p : Fin N → ℝ` (`∀ j, 1 ≤ p j`) on arbitrary open subsets
`Omega ⊆ EuclideanSpace ℝ (Fin N)`. All results are proved under standard Lean axioms.

## Main declarations

* `AnisotropicSobolev.anisoTruncFun`, `AnisotropicSobolev.excessFun`,
  `AnisotropicSobolev.quadTrunc`: symmetric scalar truncation `T_k`, remainder
  `G_k(t) = t - T_k(t)`, and `C¹` quadratic cutoff.
* `AnisotropicSobolev.W1pAniso.tendsto_iff`,
  `AnisotropicSobolev.W1pAniso.mem_w1p0AnisoSubmodule_of_isCompact`: componentwise convergence
  characterization and compact-support membership criterion in `W_0^{1, p}(Omega)`.
* `AnisotropicSobolev.W1pAniso.contDiffComp`, `AnisotropicSobolev.W1p0Aniso.contDiffComp`,
  `AnisotropicSobolev.W1pAniso.cornerSplineComp`, `AnisotropicSobolev.W1p0Aniso.cornerSplineComp`:
  smooth and piecewise-`C¹` corner-spline chain rules, norm continuity, and Dirichlet stability.
* `AnisotropicSobolev.W1pAniso.posPartAbove`, `AnisotropicSobolev.W1p0Aniso.posPartAbove`,
  `AnisotropicSobolev.W1p0Aniso.posPart`, `AnisotropicSobolev.W1p0Aniso.negPart`,
  `AnisotropicSobolev.W1p0Aniso.abs`, `AnisotropicSobolev.W1p0Aniso.clamp`,
  `AnisotropicSobolev.W1p0Aniso.trunc`, `AnisotropicSobolev.W1p0Aniso.excess`:
  anisotropic Banach-lattice calculus, Stampacchia truncations, and gradient orthogonality.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient NNReal Pointwise Topology

namespace AnisotropicSobolev

open TauCeti

/-! ### Scalar truncation, excess, and `C¹` quadratic cutoff -/

section ScalarHelpers

/-- Symmetric scalar Stampacchia truncation `T_k(t) = min (max t (-k)) k`. -/
def anisoTruncFun (k t : ℝ) : ℝ := min (max t (-k)) k

/-- Definitional unfolding of `anisoTruncFun`. -/
theorem anisoTruncFun_def (k t : ℝ) : anisoTruncFun k t = min (max t (-k)) k := by rfl

/-- For `0 ≤ k`, the symmetric truncation fixes `0`. -/
@[simp, grind =]
theorem anisoTruncFun_zero {k : ℝ} (hk : 0 ≤ k) : anisoTruncFun k 0 = 0 := by
  rw [anisoTruncFun_def, max_eq_left (neg_nonpos.mpr hk), min_eq_left hk]

/-- Absolute value bound `|anisoTruncFun k t| ≤ k` for `0 ≤ k`. -/
theorem abs_anisoTruncFun_le {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : |anisoTruncFun k t| ≤ k :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

/-- Pointwise contraction `|anisoTruncFun k t| ≤ |t|` for `0 ≤ k`. -/
theorem abs_anisoTruncFun_le_abs {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : |anisoTruncFun k t| ≤ |t| :=
  abs_le.mpr ⟨le_min ((neg_abs_le t).trans (le_max_left _ _))
    ((neg_nonpos.mpr (abs_nonneg t)).trans hk),
    min_le_of_left_le (max_le (le_abs_self t) ((neg_nonpos.mpr hk).trans (abs_nonneg t)))⟩

/-- `anisoTruncFun k t = t` whenever `|t| ≤ k`. -/
theorem anisoTruncFun_eq_self_of_abs_le {k t : ℝ} (ht : |t| ≤ k) : anisoTruncFun k t = t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [anisoTruncFun_def, max_eq_left h1, min_eq_left h2]

/-- On nonnegative inputs with `0 ≤ k`, `anisoTruncFun k t = min t k`. -/
theorem anisoTruncFun_of_nonneg {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) : anisoTruncFun k t =
    min t k := by
  rw [anisoTruncFun_def, max_eq_left (by linarith)]

/-- Oddness `anisoTruncFun k (-t) = -anisoTruncFun k t` for `0 ≤ k`. -/
theorem anisoTruncFun_neg {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : anisoTruncFun k (-t) =
    -anisoTruncFun k t := by
  simp only [anisoTruncFun_def, min_def, max_def]; split_ifs <;> linarith

/-- Monotonicity of `anisoTruncFun k`. -/
theorem monotone_anisoTruncFun (k : ℝ) : Monotone (anisoTruncFun k) :=
  fun _ _ h ↦ min_le_min_right k (max_le_max_right (-k) h)

/-- Continuity of `anisoTruncFun k`. -/
theorem continuous_anisoTruncFun (k : ℝ) : Continuous (anisoTruncFun k) :=
  (continuous_id.max continuous_const).min continuous_const

/-- Scalar Stampacchia excess `G_k(t) = t - T_k(t)`. -/
def excessFun (k t : ℝ) : ℝ := t - anisoTruncFun k t

/-- Definitional unfolding of `excessFun`. -/
theorem excessFun_def (k t : ℝ) : excessFun k t = t - anisoTruncFun k t := by rfl

/-- Decomposition `T_k(t) + G_k(t) = t`. -/
@[simp, grind =]
theorem anisoTruncFun_add_excessFun (k t : ℝ) : anisoTruncFun k t + excessFun k t = t := by
  rw [excessFun_def, add_sub_cancel]

/-- For `0 ≤ k`, the scalar excess vanishes at `0`. -/
@[simp, grind =]
theorem excessFun_zero {k : ℝ} (hk : 0 ≤ k) : excessFun k 0 = 0 := by
  rw [excessFun_def, anisoTruncFun_zero hk, sub_self]

/-- On nonnegative inputs with `0 ≤ k`, `excessFun k t = max (t - k) 0`. -/
theorem excessFun_of_nonneg {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    excessFun k t = max (t - k) 0 := by
  rw [excessFun_def, anisoTruncFun_of_nonneg hk ht]
  simp only [min_def, max_def]; split_ifs <;> linarith

/-- `C¹` globally Lipschitz quadratic cutoff matching `t^2` on `[-R, R]` with derivative
`2 * anisoTruncFun R t` everywhere on `ℝ`. -/
def quadTrunc (R t : ℝ) : ℝ :=
  if t < -R then -2 * R * t - R ^ 2
  else if R < t then 2 * R * t - R ^ 2
  else t ^ 2

/-- Definitional unfolding of `quadTrunc`. -/
theorem quadTrunc_def (R t : ℝ) :
    quadTrunc R t =
      if t < -R then -2 * R * t - R ^ 2 else if R < t then 2 * R * t - R ^ 2 else t ^ 2 := by
  rfl

/-- `quadTrunc R 0 = 0` for `0 ≤ R`. -/
@[simp, grind =]
theorem quadTrunc_zero {R : ℝ} (hR : 0 ≤ R) : quadTrunc R 0 = 0 := by
  rw [quadTrunc_def]; split_ifs <;> nlinarith

/-- `quadTrunc R t = t^2` whenever `|t| ≤ R`. -/
theorem quadTrunc_eq_sq_of_abs_le {R t : ℝ} (ht : |t| ≤ R) : quadTrunc R t = t ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [quadTrunc_def]; split_ifs <;> nlinarith

private lemma quadTrunc_of_lt {R t : ℝ} (ht : t < -R) :
    quadTrunc R t = -2 * R * t - R ^ 2 := by
  rw [quadTrunc_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma quadTrunc_of_gt {R t : ℝ} (hR : 0 ≤ R) (ht : R < t) :
    quadTrunc R t = 2 * R * t - R ^ 2 := by
  rw [quadTrunc_def, ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr (by linarith)),
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma anisoTruncFun_of_lt {R t : ℝ} (hR : 0 ≤ R) (ht : t < -R) :
    anisoTruncFun R t = -R := by
  rw [anisoTruncFun_def, max_eq_right ht.le, min_eq_left (by linarith)]

private lemma anisoTruncFun_of_gt {R t : ℝ} (hR : 0 ≤ R) (ht : R < t) :
    anisoTruncFun R t = R := by
  rw [anisoTruncFun_def, max_eq_left (by linarith), min_eq_right ht.le]

private lemma abs_quadTrunc_sub_linear_le {R : ℝ} (hR : 0 ≤ R) (t t₀ : ℝ) :
    |quadTrunc R t - quadTrunc R t₀ - 2 * anisoTruncFun R t₀ * (t - t₀)| ≤ (t - t₀) ^ 2 := by
  have hb : 0 ≤ quadTrunc R t - quadTrunc R t₀ - 2 * anisoTruncFun R t₀ * (t - t₀) ∧
      quadTrunc R t - quadTrunc R t₀ - 2 * anisoTruncFun R t₀ * (t - t₀) ≤ (t - t₀) ^ 2 := by
    by_cases ht₀1 : t₀ < -R
    · rw [quadTrunc_of_lt ht₀1, anisoTruncFun_of_lt hR ht₀1]
      by_cases ht1 : t < -R
      · rw [quadTrunc_of_lt ht1]; constructor <;> nlinarith [sq_nonneg (t - t₀)]
      · by_cases ht2 : R < t
        · rw [quadTrunc_of_gt hR ht2]; constructor <;> nlinarith [sq_nonneg (t - R)]
        · rw [quadTrunc_eq_sq_of_abs_le (abs_le.mpr ⟨not_lt.mp ht1, not_lt.mp ht2⟩)]
          constructor <;> nlinarith [sq_nonneg (t + R)]
    · by_cases ht₀2 : R < t₀
      · rw [quadTrunc_of_gt hR ht₀2, anisoTruncFun_of_gt hR ht₀2]
        by_cases ht1 : t < -R
        · rw [quadTrunc_of_lt ht1]; constructor <;> nlinarith [sq_nonneg (t + R)]
        · by_cases ht2 : R < t
          · rw [quadTrunc_of_gt hR ht2]; constructor <;> nlinarith [sq_nonneg (t - t₀)]
          · rw [quadTrunc_eq_sq_of_abs_le (abs_le.mpr ⟨not_lt.mp ht1, not_lt.mp ht2⟩)]
            constructor <;> nlinarith [sq_nonneg (t - R)]
      · have hm₀ : -R ≤ t₀ ∧ t₀ ≤ R := ⟨not_lt.mp ht₀1, not_lt.mp ht₀2⟩
        rw [quadTrunc_eq_sq_of_abs_le (abs_le.mpr hm₀),
          anisoTruncFun_eq_self_of_abs_le (abs_le.mpr hm₀)]
        by_cases ht1 : t < -R
        · rw [quadTrunc_of_lt ht1]; constructor <;> nlinarith [sq_nonneg (t + R)]
        · by_cases ht2 : R < t
          · rw [quadTrunc_of_gt hR ht2]; constructor <;> nlinarith [sq_nonneg (t - R)]
          · rw [quadTrunc_eq_sq_of_abs_le (abs_le.mpr ⟨not_lt.mp ht1, not_lt.mp ht2⟩)]
            constructor <;> nlinarith [sq_nonneg (t - t₀)]
  rw [abs_of_nonneg hb.1]; exact hb.2

/-- Everywhere differentiability of `quadTrunc R` with derivative `2 * anisoTruncFun R t`. -/
theorem hasDerivAt_quadTrunc {R : ℝ} (hR : 0 ≤ R) (t₀ : ℝ) :
    HasDerivAt (quadTrunc R) (2 * anisoTruncFun R t₀) t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds t₀ hc] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  simp only [smul_eq_mul, Real.norm_eq_abs, mul_comm (t - t₀)]
  calc |quadTrunc R t - quadTrunc R t₀ - 2 * anisoTruncFun R t₀ * (t - t₀)|
      ≤ (t - t₀) ^ 2 := abs_quadTrunc_sub_linear_le hR t t₀
    _ = |t - t₀| * |t - t₀| := (sq_abs (t - t₀)).symm.trans (sq _)
    _ ≤ c * |t - t₀| := mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

/-- Exact derivative formula `deriv (quadTrunc R) t = 2 * anisoTruncFun R t` for `0 ≤ R`. -/
@[simp, grind =]
theorem deriv_quadTrunc {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    deriv (quadTrunc R) t = 2 * anisoTruncFun R t :=
  (hasDerivAt_quadTrunc hR t).deriv

/-- `quadTrunc R` is `C¹` on `ℝ` for every `0 ≤ R`. -/
theorem contDiff_quadTrunc {R : ℝ} (hR : 0 ≤ R) : ContDiff ℝ 1 (quadTrunc R) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_quadTrunc hR t).differentiableAt, by
    rw [show deriv (quadTrunc R) = fun t ↦ 2 * anisoTruncFun R t from funext (deriv_quadTrunc hR)]
    exact continuous_const.mul (continuous_anisoTruncFun R)⟩

/-- Uniform global derivative bound `‖deriv (quadTrunc R) t‖₊ ≤ (2 * R).toNNReal`. -/
theorem nnnorm_deriv_quadTrunc_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (quadTrunc R) t‖₊ ≤ (2 * R).toNNReal := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_quadTrunc hR, abs_mul,
    abs_of_nonneg zero_le_two, Real.coe_toNNReal _ (by linarith)]
  exact mul_le_mul_of_nonneg_left (abs_anisoTruncFun_le hR t) zero_le_two

end ScalarHelpers

/-! ### Componentwise convergence and compact-support criterion -/

section ConvergenceAndCompactSupport

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}

private lemma partialDerivFun_apply (u : W1p volume Omega 1) (j : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    anisoPartialDerivFun u j x = (W1p.gradient u x) j := by
  rw [anisoPartialDerivFun_def]

private lemma tendsto_finset_sum_zero {ι κ : Type*} (s : Finset ι) {f : ι → κ → ℝ}
    {l : Filter κ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Convergence in `W1pAniso Omega p` is equivalent to convergence in `W^{1, 1}(Omega)` together
with convergence of each directional weak partial derivative in `L^{p j}(Omega)`. -/
theorem W1pAniso.tendsto_iff [Fact (∀ j, 1 ≤ p j)] {ι : Type*} {l : Filter ι}
    {a : ι → W1pAniso Omega p} {u : W1pAniso Omega p} :
    Tendsto a l (𝓝 u) ↔
      Tendsto (fun n ↦ (a n).toW1p1) l (𝓝 u.toW1p1) ∧
      ∀ j : Fin N,
        have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
        Tendsto (fun n ↦ W1pAniso.partialDerivLp Fact.out (a n) j) l
          (𝓝 (W1pAniso.partialDerivLp Fact.out u j)) := by
  constructor
  · intro ha
    refine ⟨by simpa only [Function.comp_def, W1pAniso.toW1p1L_apply] using
        (W1pAniso.toW1p1L Omega p).continuous.tendsto u |>.comp ha, fun j ↦ ?_⟩
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    rw [tendsto_iff_norm_sub_tendsto_zero] at ha ⊢
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [← W1pAniso.partialDerivLp_sub]; exact W1pAniso.norm_partialDerivLp_le (a n - u) j) ha
  · rintro ⟨h1, h2⟩
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    have hsum := tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      exact tendsto_iff_norm_sub_tendsto_zero.mp (h2 j)
    have htot := h1.add hsum
    rw [add_zero] at htot
    refine htot.congr fun n ↦ ?_
    rw [W1pAniso.norm_eq, W1pAniso.toW1p1_sub]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    rw [W1pAniso.partialDerivLp_sub]

private lemma tendsto_Lp_of_dominated {q : ENNReal} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {g f : ℕ → Lp ℝ q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))}
    {g₀ f₀ : Lp ℝ q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))}
    (hf : Tendsto f atTop (𝓝 f₀))
    (hdom : ∀ n, ∀ᵐ x ∂volume.restrict (Omega : Set _), ‖g n x‖ ≤ ‖f n x‖)
    (hae : ∀ᵐ x ∂volume.restrict (Omega : Set _),
      Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) :
    Tendsto g atTop (𝓝 g₀) := by
  have hvitali := (tendstoInMeasure_iff_tendsto_Lp (Fact.out : 1 ≤ q) hq
    (fun n ↦ Lp.memLp (f n)) (Lp.memLp f₀)).mpr ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hf)
  have hui : UnifIntegrable (fun n x ↦ g n x) q (volume.restrict (Omega : Set _)) :=
    hvitali.2.1.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) fun n ↦
      (hdom n).mono fun _ hx ↦ by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  have hut : UnifTight (fun n x ↦ g n x) q (volume.restrict (Omega : Set _)) :=
    hvitali.2.2.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) fun n ↦
      (hdom n).mono fun _ hx ↦ by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr <|
    tendsto_Lp_of_tendsto_ae (Fact.out : 1 ≤ q) hq
      (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) (Lp.memLp g₀) hui hut hae

/-- Minimality of the closure `w1p0AnisoSubmodule Omega p`: any closed set containing every
compactly supported test function contains `w1p0AnisoSubmodule Omega p`. -/
theorem w1p0AnisoSubmodule_subset_of_isClosed [Fact (∀ j, 1 ≤ p j)]
    {s : Set (W1pAniso Omega p)} (hs : IsClosed s)
    (h : ∀ phi : 𝓓(Omega, ℝ), W1pAniso.ofTestFunction (p := p) phi ∈ s) :
    (w1p0AnisoSubmodule Omega p : Set (W1pAniso Omega p)) ⊆ s := by
  intro u hu
  rw [SetLike.mem_coe, mem_w1p0AnisoSubmodule_iff] at hu
  exact closure_minimal (by rintro _ ⟨phi, rfl⟩; exact h phi) hs hu

private lemma continuous_of_toW1pAniso [Fact (∀ j, 1 ≤ p j)]
    {f : W1p0Aniso Omega p → W1p0Aniso Omega p} {g : W1pAniso Omega p → W1pAniso Omega p}
    (hg : Continuous g) (hfg : ∀ u, (f u).toW1pAniso = g u.toW1pAniso) : Continuous f := by
  refine (W1p0Aniso.toW1pAnisoₗᵢ (Omega := Omega) (p := p)).isometry.isEmbedding.continuous_iff.mpr
    ?_
  simpa only [Function.comp_def, W1p0Aniso.toW1pAnisoₗᵢ_apply, hfg] using
    hg.comp (W1p0Aniso.toW1pAnisoₗᵢ (Omega := Omega) (p := p)).continuous

/-- **Compact-support criterion for zero boundary values in `W^{1, p}(Omega)`.**
If `u ∈ W^{1, p}(Omega)` vanishes almost everywhere outside a compact subset `K ⊆ Omega`, then
`u ∈ W_0^{1, p}(Omega)`. -/
theorem W1pAniso.mem_w1p0AnisoSubmodule_of_isCompact [Fact (∀ j, 1 ≤ p j)]
    {u : W1pAniso Omega p} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKO : K ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set _), x ∉ K → W1pAniso.value u x = 0) :
    u ∈ w1p0AnisoSubmodule Omega p := by
  have hmeas : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin N))) := Omega.isOpen.measurableSet
  have hnull : NullMeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin N))) volume :=
    hmeas.nullMeasurableSet
  have hsub : (Omega : Set (EuclideanSpace ℝ (Fin N))) ⊆
      ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) := subset_univ _
  set nu : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)
  have hnu_eq : nu = volume := by simp only [nu, Opens.coe_top, Measure.restrict_univ]
  have _ : nu.IsAddHaarMeasure := by rw [hnu_eq]; infer_instance
  have hu' : ∀ᵐ x ∂volume.restrict (Omega : Set _), x ∉ K → W1p.value u.toW1p1 x = 0 := by
    simpa only [W1pAniso.value_def] using hu
  have hgrad := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed hK.isClosed hu'
  have hweak : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤
      (extendByZeroLpₗᵢ ℝ volume hnull hsub (W1p.value u.toW1p1) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      (fun x ↦ innerSL ℝ
        (extendByZeroLpₗᵢ ℝ volume hnull hsub (W1p.gradient u.toW1p1) x)) := by
    have hU : ∀ᵐ x ∂volume.restrict (Omega : Set _), x ∉ K →
        innerSL ℝ (W1p.gradient u.toW1p1 x) = 0 :=
      hgrad.mono fun x hx hxK ↦ by rw [hx hxK, map_zero]
    refine (((W1p.hasWeakFDerivOn u.toW1p1).indicator_of_isCompact hK hKO hu' hU).congr_ae
      (coeFn_extendByZeroLpₗᵢ ℝ hnull hsub (W1p.value u.toW1p1)).symm).congr_ae_deriv ?_
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hnull hsub (W1p.gradient u.toW1p1)] with x hx
    rw [hx]; by_cases hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N))) <;> simp [hxO]
  set w : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1 :=
    W1p.mk (extendByZeroLpₗᵢ ℝ volume hnull hsub (W1p.value u.toW1p1))
      (extendByZeroLpₗᵢ ℝ volume hnull hsub (W1p.gradient u.toW1p1)) hweak
  have hvalw : ⇑(W1p.value w) =ᵐ[nu]
      (Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
        (W1p.value u.toW1p1 : EuclideanSpace ℝ (Fin N) → ℝ) := by
    dsimp only [w]
    rw [W1p.value_mk]
    exact coeFn_extendByZeroLpₗᵢ ℝ hnull hsub (W1p.value u.toW1p1)
  have hgradw : ⇑(W1p.gradient w) =ᵐ[nu]
      (Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
        (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → _) := by
    dsimp only [w]
    rw [W1p.gradient_mk]
    exact coeFn_extendByZeroLpₗᵢ ℝ hnull hsub (W1p.gradient u.toW1p1)
  have hmono : ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤ ae nu :=
    ae_mono (Measure.restrict_mono hsub le_rfl)
  have hresw : W1p.restrictL (le_top : Omega ≤ ⊤) w = u.toW1p1 :=
    W1p.restrictL_eq_of_value_ae_eq (le_top : Omega ≤ ⊤) (by
      filter_upwards [hvalw.filter_mono hmono, ae_restrict_mem hmeas] with x h2 hx
      rw [h2, indicator_of_mem hx])
  have hw_zero : ∀ᵐ x ∂nu, x ∉ K →
      (w : Sobolev1JetLp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) x = 0 := by
    have hv0 : ∀ᵐ x ∂nu, x ∈ (Omega : Set _) → x ∉ K → W1p.value u.toW1p1 x = 0 := by
      rw [hnu_eq]; exact (ae_restrict_iff' hmeas).mp hu'
    have hg0 : ∀ᵐ x ∂nu, x ∈ (Omega : Set _) → x ∉ K → W1p.gradient u.toW1p1 x = 0 := by
      rw [hnu_eq]; exact (ae_restrict_iff' hmeas).mp hgrad
    filter_upwards [W1p.value_apply_ae w, W1p.gradient_apply_ae w,
      hvalw, hgradw, hv0, hg0] with x hv hg hvw hgw hvu hgu hxK
    apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ ?_
    · change WithLp.fst ((w : Sobolev1JetLp volume ⊤ 1) x) = 0
      rw [← hv, hvw]; by_cases hxO : x ∈ (Omega : Set _)
      · rw [indicator_of_mem hxO]; exact hvu hxO hxK
      · rw [indicator_of_notMem hxO]
    · change WithLp.snd ((w : Sobolev1JetLp volume ⊤ 1) x) = 0
      rw [← hg, hgw]; by_cases hxO : x ∈ (Omega : Set _)
      · rw [indicator_of_mem hxO]; exact hgu hxO hxK
      · rw [indicator_of_notMem hxO]
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open Omega.isOpen hKO
  let r (k : ℕ) : ℝ := min (δ / 2) (1 / ((k : ℝ) + 1))
  have hr_pos (k : ℕ) : 0 < r k := lt_min (half_pos hδ) (by positivity)
  have hr_lt (k : ℕ) : r k < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hphi_tendsto : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hr_pos k).le) (fun k ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let phi (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    ⟨r k / 2, r k, half_pos (hr_pos k), half_lt_self (hr_pos k)⟩
  set J : Sobolev1JetLp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1 := w.1
  let Jt : EuclideanSpace ℝ (Fin N) → Sobolev1Jet (EuclideanSpace ℝ (Fin N)) := K.indicator J
  have hJt_mem : MemLp Jt 1 nu := (Lp.memLp J).indicator hK.measurableSet.nullMeasurableSet
  have hJ_eq : hJt_mem.toLp Jt = J := by
    apply Lp.ext
    filter_upwards [hJt_mem.coeFn_toLp, hw_zero] with x hx hwx
    rw [hx]; by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · simp only [Jt, indicator_of_notMem hxK, hwx hxK]
  let conv (k : ℕ) : EuclideanSpace ℝ (Fin N) → Sobolev1Jet (EuclideanSpace ℝ (Fin N)) :=
    (phi k).normed nu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, nu] Jt
  have hbridge (k : ℕ) :
      ((W1p.normedBumpL ENNReal.one_ne_top (phi k) w :
        W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) :
          Sobolev1JetLp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) =ᵐ[nu] conv k := by
    rw [W1p.coe_normedBumpL]
    change ((normedBumpLp ENNReal.one_ne_top (phi k) nu J :
      Sobolev1JetLp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) : _ → _) =ᵐ[nu] conv k
    rw [← hJ_eq]
    exact normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (phi k) hJt_mem
  have hconv_ts (k : ℕ) : tsupport (conv k) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) := by
    have hS_cpt := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (r k)).add hK
    have hsupp : Function.support (conv k) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin N)) (r k) + K := by
      refine (MeasureTheory.support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := nu)).trans (Set.add_subset_add ?_ (Set.support_indicator_subset))
      rw [(phi k).support_normed_eq]; exact Metric.ball_subset_closedBall
    refine (closure_minimal hsupp hS_cpt.isClosed).trans ?_
    rintro x ⟨z, hz, y, hy, rfl⟩
    refine hδO (Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩)
    rw [mem_closedBall_zero_iff] at hz
    rw [dist_eq_norm, add_sub_cancel_right]; exact hz.trans_lt (hr_lt k)
  let Psi (k : ℕ) : 𝓓(Omega, ℝ) :=
    ⟨fun x ↦ WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin N)) (conv k x),
      (WithLp.fstL 2 ℝ ℝ _).contDiff.comp
        ((phi k).hasCompactSupport_normed.contDiff_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (phi k).contDiff_normed (hJt_mem.locallyIntegrable
            le_rfl)),
      (((phi k).hasCompactSupport_normed).convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (HasCompactSupport.intro hK fun _ hx ↦ indicator_of_notMem hx _)).comp_left (map_zero _),
      (closure_minimal ((Function.support_comp_subset (map_zero _) _).trans subset_closure)
        isClosed_closure).trans (hconv_ts k)⟩
  have hPsi_w1p (k : ℕ) :
      W1p.ofTestFunctionₗ volume Omega 1 (Psi k) =
        W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.normedBumpL ENNReal.one_ne_top (phi k) w) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := (1 : ℝ≥0∞)) (Psi k),
      W1p.value_restrictL_ae (le_top : Omega ≤ ⊤) (W1p.normedBumpL ENNReal.one_ne_top (phi k) w),
      (W1p.value_apply_ae (W1p.normedBumpL ENNReal.one_ne_top (phi k) w)).filter_mono hmono,
      (hbridge k).filter_mono hmono] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]; rfl
  have hlim_aniso : Tendsto (fun k ↦ W1pAniso.ofTestFunction (Omega := Omega) (p := p) (Psi k))
      atTop (𝓝 u) := by
    rw [W1pAniso.tendsto_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · simp_rw [W1pAniso.ofTestFunction_toW1p1, hPsi_w1p]
      rw [← hresw]
      exact ((W1p.restrictL (mu := volume) (p := 1) (le_top : Omega ≤ ⊤)).continuous.tendsto w).comp
        (W1p.tendsto_normedBumpL ENNReal.one_ne_top (phi := phi) hphi_tendsto w)
    · have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      let f_j : EuclideanSpace ℝ (Fin N) → ℝ :=
        (Omega : Set (EuclideanSpace ℝ (Fin N))).indicator (anisoPartialDerivFun u.toW1p1 j)
      have hf_j_eq1 : ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).compLpL 1 nu
          (W1p.gradient w) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[nu] f_j := by
        filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).coeFn_compLpL
          (W1p.gradient w), hgradw] with x h1 h2
        rw [h1, h2]; by_cases hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N)))
        · simp [f_j, partialDerivFun_apply, hxO]
        · simp [f_j, hxO]
      have hf_j1 : MemLp f_j 1 nu := (Lp.memLp _).ae_eq hf_j_eq1
      have hf_jq : MemLp f_j (ENNReal.ofReal (p j)) nu := by
        let hg := extendByZeroLpₗᵢ ℝ volume hnull hsub (W1pAniso.partialDerivLp Fact.out u j)
        have hcoef : ∀ᵐ x ∂nu, x ∈ (Omega : Set _) →
            W1pAniso.partialDerivLp Fact.out u j x = anisoPartialDerivFun u.toW1p1 j x := by
          rw [hnu_eq]; exact (ae_restrict_iff' hmeas).mp
            (W1pAniso.coeFn_partialDerivLp_ae Fact.out u j)
        refine (Lp.memLp hg).ae_eq ?_
        filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hnull hsub
          (W1pAniso.partialDerivLp Fact.out u j), hcoef] with x h1 h2
        rw [h1]; by_cases hxO : x ∈ (Omega : Set _)
        · simp only [f_j, indicator_of_mem hxO, h2 hxO]
        · simp only [f_j, indicator_of_notMem hxO]
      have hconv_j (k : ℕ) :
          (W1pAniso.partialDerivLp Fact.out
            (W1pAniso.ofTestFunction (Omega := Omega) (p := p) (Psi k)) j : _ → ℝ)
            =ᵐ[volume.restrict (Omega : Set _)]
            ((phi k).normed nu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, nu] f_j) := by
        have hproj_eq : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).compLpL 1 nu
            (W1p.gradient w) = hf_j1.toLp f_j := Lp.ext (hf_j_eq1.trans hf_j1.coeFn_toLp.symm)
        have hcomp_bump :=
          (compLpL_normedBumpLp ENNReal.one_ne_top (phi k)
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j) (W1p.gradient w) ▸
            (hproj_eq ▸ normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (phi k) hf_j1))
        filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out
            (W1pAniso.ofTestFunction (Omega := Omega) (p := p) (Psi k)) j,
          W1p.gradient_restrictL_ae (le_top : Omega ≤ ⊤)
            (W1p.normedBumpL ENNReal.one_ne_top (phi k) w),
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).coeFn_compLpL
            (normedBumpLp ENNReal.one_ne_top (phi k) nu (W1p.gradient w))).filter_mono hmono,
          hcomp_bump.filter_mono hmono] with x h1 h2 h3 h4
        rw [h1, partialDerivFun_apply, W1pAniso.ofTestFunction_toW1p1, hPsi_w1p k, h2,
          W1p.gradient_normedBumpL]
        exact h3.symm.trans h4
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top (phi := phi)
          hphi_tendsto hf_jq)
        (.of_forall fun _ ↦ zero_le) (.of_forall fun k ↦ ?_)
      have hdiff_ae :
          (⇑(W1pAniso.partialDerivLp Fact.out
            (W1pAniso.ofTestFunction (Omega := Omega) (p := p) (Psi k)) j) -
            ⇑(W1pAniso.partialDerivLp Fact.out u j))
            =ᵐ[volume.restrict (Omega : Set _)]
            ((phi k).normed nu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, nu] f_j - f_j) := by
        filter_upwards [hconv_j k, W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
          ae_restrict_mem hmeas] with x h1 h2 hxO
        simp only [Pi.sub_apply, h1, h2, f_j, indicator_of_mem hxO]
      exact (eLpNorm_congr_ae hdiff_ae).trans_le
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
  exact (isClosed_w1p0AnisoSubmodule Omega p).mem_of_tendsto hlim_aniso
    (.of_forall fun k ↦ (mem_w1p0AnisoSubmodule_iff _).mpr
      (subset_closure (Set.mem_range_self (Psi k))))

end ConvergenceAndCompactSupport

/-! ### Smooth `C¹` Lipschitz composition on `W1pAniso` and `W1p0Aniso` -/

section SmoothComp

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}

/-- Smooth `C¹` Lipschitz composition `F ∘ u` (`F 0 = 0`) on `W1pAniso Omega p`. -/
def W1pAniso.contDiffComp {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : W1pAniso Omega p) : W1pAniso Omega p where
  toW1p1 := W1p.contDiffComp ENNReal.one_ne_top hF hM hF0 u.toW1p1
  memLp_partialDeriv j := by
    refine ((u.memLp_partialDeriv j).norm.const_mul (M : ℝ)).mono'
      (anisoPartialDerivFun_aestronglyMeasurable _ j) ?_
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.one_ne_top hF hM hF0 u.toW1p1] with x hx
    rw [partialDerivFun_apply, hx, PiLp.smul_apply, smul_eq_mul, norm_mul, partialDerivFun_apply]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [← NNReal.coe_le_coe, coe_nnNorm] using hM (W1p.value u.toW1p1 x))
      (norm_nonneg _)

@[simp]
theorem W1pAniso.toW1p1_contDiffComp {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : W1pAniso Omega p) :
    (W1pAniso.contDiffComp hF hM hF0 u).toW1p1 =
      W1p.contDiffComp ENNReal.one_ne_top hF hM hF0 u.toW1p1 := by rfl

/-- Pointwise a.e. value of `W1pAniso.contDiffComp`. -/
@[simp]
theorem W1pAniso.value_contDiffComp_ae {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : W1pAniso Omega p) :
    (W1pAniso.value (W1pAniso.contDiffComp hF hM hF0 u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ F (W1pAniso.value u x) := by
  simpa only [W1pAniso.value_def, W1pAniso.toW1p1_contDiffComp] using
    W1p.value_contDiffComp_ae ENNReal.one_ne_top hF hM hF0 u.toW1p1

/-- Almost-everywhere chain rule for each directional partial derivative of
`W1pAniso.contDiffComp`. -/
@[simp]
theorem W1pAniso.partialDerivLp_contDiffComp_ae {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (hp : ∀ j, 1 ≤ p j)
    (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp hp (W1pAniso.contDiffComp hF hM hF0 u) j :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ deriv F (W1pAniso.value u x) * W1pAniso.partialDerivLp hp u j x := by
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae hp (W1pAniso.contDiffComp hF hM hF0 u) j,
    W1p.gradient_contDiffComp_ae ENNReal.one_ne_top hF hM hF0 u.toW1p1,
    W1pAniso.coeFn_partialDerivLp_ae hp u j] with x h1 h2 h3
  rw [h1, partialDerivFun_apply, W1pAniso.toW1p1_contDiffComp, h2, PiLp.smul_apply, smul_eq_mul,
    h3, partialDerivFun_apply, W1pAniso.value_def]

/-- Norm continuity of `W1pAniso.contDiffComp` on `W1pAniso Omega p`. -/
theorem W1pAniso.continuous_contDiffComp [Fact (∀ j, 1 ≤ p j)] {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) :
    Continuous (W1pAniso.contDiffComp (Omega := Omega) (p := p) hF hM hF0) := by
  have hcont_d : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  rw [continuous_iff_seqContinuous]
  intro a u ha
  rw [W1pAniso.tendsto_iff] at ha ⊢
  refine ⟨(W1p.continuous_contDiffComp ENNReal.one_ne_top hF hM hF0).tendsto u.toW1p1 |>.comp ha.1,
    fun j ↦ ?_⟩
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hval_lim : Tendsto (fun n ↦ W1pAniso.value (a (ns n))) atTop (𝓝 (W1pAniso.value u)) := by
    simpa only [Function.comp_def, W1p.valueL_apply, ← W1pAniso.value_def] using
      (W1p.valueL.continuous.tendsto u.toW1p1).comp (ha.1.comp hns)
  have hder_lim := (ha.2 j).comp hns
  obtain ⟨ms₁, hms₁, hae_v⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  obtain ⟨ms₂, hms₂, hae_d⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hder_lim.comp hms₁.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms₁ ∘ ms₂, tendsto_Lp_of_dominated ENNReal.ofReal_ne_top
    (f := fun n ↦ (M : ℝ) • W1pAniso.partialDerivLp Fact.out (a (ns (ms₁ (ms₂ n)))) j)
    (((hder_lim.comp hms₁.tendsto_atTop).comp hms₂.tendsto_atTop).const_smul (M : ℝ))
    (fun n ↦ ?_) ?_⟩
  · filter_upwards [W1pAniso.partialDerivLp_contDiffComp_ae hF hM hF0 Fact.out
        (a (ns (ms₁ (ms₂ n)))) j,
      Lp.coeFn_smul (M : ℝ) (W1pAniso.partialDerivLp Fact.out (a (ns (ms₁ (ms₂ n)))) j)]
      with x hx hsm
    dsimp only [Function.comp_apply]
    rw [hx, hsm, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [← NNReal.coe_le_coe, coe_nnNorm] using hM _) (norm_nonneg _)
  · filter_upwards [hae_v, hae_d,
      ae_all_iff.mpr (fun n ↦ W1pAniso.partialDerivLp_contDiffComp_ae hF hM hF0 Fact.out
        (a (ns (ms₁ (ms₂ n)))) j),
      W1pAniso.partialDerivLp_contDiffComp_ae hF hM hF0 Fact.out u j]
      with x hv hd hgn hgu
    rw [hgu]
    have hmul := ((hcont_d.tendsto _).comp (hv.comp hms₂.tendsto_atTop)).mul hd
    exact hmul.congr fun n ↦ (hgn n).symm

/-- Stability of `w1p0AnisoSubmodule Omega p` under `W1pAniso.contDiffComp`. -/
theorem W1pAniso.contDiffComp_mem_w1p0AnisoSubmodule [Fact (∀ j, 1 ≤ p j)] {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    {u : W1pAniso Omega p} (hu : u ∈ w1p0AnisoSubmodule Omega p) :
    W1pAniso.contDiffComp hF hM hF0 u ∈ w1p0AnisoSubmodule Omega p := by
  refine w1p0AnisoSubmodule_subset_of_isClosed
    ((isClosed_w1p0AnisoSubmodule Omega p).preimage (W1pAniso.continuous_contDiffComp hF hM hF0))
    (fun phi ↦ W1pAniso.mem_w1p0AnisoSubmodule_of_isCompact phi.hasCompactSupport
      phi.tsupport_subset ?_) hu
  filter_upwards [W1pAniso.value_contDiffComp_ae hF hM hF0 (W1pAniso.ofTestFunction (p := p) phi),
    testFunctionLp_apply_ae (mu := volume) (1 : ℝ≥0∞) phi] with x hx hphi hxK
  rw [hx, W1pAniso.value_def, W1pAniso.ofTestFunction_toW1p1, W1p.value_ofTestFunctionₗ, hphi,
    image_eq_zero_of_notMem_tsupport hxK, hF0]

/-- Smooth `C¹` Lipschitz composition `F ∘ u` (`F 0 = 0`) on `W1p0Aniso Omega p`. -/
def W1p0Aniso.contDiffComp [Fact (∀ j, 1 ≤ p j)] {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (u : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  ⟨W1pAniso.contDiffComp hF hM hF0 u.toW1pAniso,
    W1pAniso.contDiffComp_mem_w1p0AnisoSubmodule hF hM hF0 u.mem_w1p0AnisoSubmodule⟩

@[simp]
theorem W1p0Aniso.toW1pAniso_contDiffComp [Fact (∀ j, 1 ≤ p j)] {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (u : W1p0Aniso Omega p) :
    (W1p0Aniso.contDiffComp hF hM hF0 u).toW1pAniso =
      W1pAniso.contDiffComp hF hM hF0 u.toW1pAniso := by rfl

@[simp]
theorem W1p0Aniso.value_contDiffComp_ae [Fact (∀ j, 1 ≤ p j)] {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.contDiffComp hF hM hF0 u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ F (W1p0Aniso.value u x) := by
  simpa only [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_contDiffComp] using
    W1pAniso.value_contDiffComp_ae hF hM hF0 u.toW1pAniso

@[simp]
theorem W1p0Aniso.partialDerivLp_contDiffComp_ae [Fact (∀ j, 1 ≤ p j)] {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.contDiffComp hF hM hF0 u) j :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ deriv F (W1p0Aniso.value u x) * W1p0Aniso.partialDerivLp u j x := by
  simpa only [W1p0Aniso.partialDerivLp_def, W1p0Aniso.value_def,
    W1p0Aniso.toW1pAniso_contDiffComp] using
    W1pAniso.partialDerivLp_contDiffComp_ae hF hM hF0 Fact.out u.toW1pAniso j

theorem W1p0Aniso.continuous_contDiffComp [Fact (∀ j, 1 ≤ p j)] {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) :
    Continuous (W1p0Aniso.contDiffComp (Omega := Omega) (p := p) hF hM hF0) :=
  continuous_of_toW1pAniso (W1pAniso.continuous_contDiffComp hF hM hF0) fun _ ↦ rfl

end SmoothComp

/-! ### Shifted positive part, lattice operations, and corner splines -/

section LatticeAndSplines

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}

/-- Shifted positive part `(u - k)⁺` (`0 ≤ k`) on `W1pAniso Omega p`. -/
def W1pAniso.posPartAbove {k : ℝ} (hk : 0 ≤ k) (u : W1pAniso Omega p) : W1pAniso Omega p where
  toW1p1 := W1p.posPartAbove ENNReal.one_ne_top hk u.toW1p1
  memLp_partialDeriv j := by
    refine (u.memLp_partialDeriv j).norm.mono' (anisoPartialDerivFun_aestronglyMeasurable _ j) ?_
    filter_upwards [W1p.gradient_posPartAbove_ae ENNReal.one_ne_top hk u.toW1p1] with x hx
    rw [partialDerivFun_apply, hx, partialDerivFun_apply]
    by_cases hlt : k < W1p.value u.toW1p1 x
    · rw [indicator_of_mem hlt]
    · rw [indicator_of_notMem hlt, PiLp.zero_apply, norm_zero]; exact norm_nonneg _

@[simp]
theorem W1pAniso.toW1p1_posPartAbove {k : ℝ} (hk : 0 ≤ k) (u : W1pAniso Omega p) :
    (W1pAniso.posPartAbove hk u).toW1p1 = W1p.posPartAbove ENNReal.one_ne_top hk u.toW1p1 := by
  rfl

@[simp]
theorem W1pAniso.value_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (u : W1pAniso Omega p) :
    (W1pAniso.value (W1pAniso.posPartAbove hk u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ max (W1pAniso.value u x - k) 0 := by
  simpa only [W1pAniso.value_def, W1pAniso.toW1p1_posPartAbove] using
    W1p.value_posPartAbove_ae ENNReal.one_ne_top hk u.toW1p1

@[simp]
theorem W1pAniso.partialDerivLp_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (hp : ∀ j, 1 ≤ p j)
    (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp hp (W1pAniso.posPartAbove hk u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      {x | k < W1pAniso.value u x}.indicator (W1pAniso.partialDerivLp hp u j) := by
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae hp (W1pAniso.posPartAbove hk u) j,
    W1p.gradient_posPartAbove_ae ENNReal.one_ne_top hk u.toW1p1,
    W1pAniso.coeFn_partialDerivLp_ae hp u j] with x h1 h2 h3
  rw [h1, partialDerivFun_apply, W1pAniso.toW1p1_posPartAbove, h2]
  by_cases hlt : k < W1pAniso.value u x
  · have hlt' : k < W1p.value u.toW1p1 x := by rwa [← W1pAniso.value_def]
    rw [indicator_of_mem hlt', indicator_of_mem hlt, h3, partialDerivFun_apply]
  · have hlt' : ¬ k < W1p.value u.toW1p1 x := by rwa [← W1pAniso.value_def]
    rw [indicator_of_notMem hlt', indicator_of_notMem hlt]; rfl

theorem W1pAniso.continuous_posPartAbove [Fact (∀ j, 1 ≤ p j)] {k : ℝ} (hk : 0 ≤ k) :
    Continuous (W1pAniso.posPartAbove (Omega := Omega) (p := p) hk) := by
  rw [continuous_iff_seqContinuous]
  intro a u ha
  rw [W1pAniso.tendsto_iff] at ha ⊢
  refine ⟨(W1p.continuous_posPartAbove ENNReal.one_ne_top hk).tendsto u.toW1p1 |>.comp ha.1,
    fun j ↦ ?_⟩
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hval_lim : Tendsto (fun n ↦ W1pAniso.value (a (ns n))) atTop (𝓝 (W1pAniso.value u)) := by
    simpa only [Function.comp_def, W1p.valueL_apply, ← W1pAniso.value_def] using
      (W1p.valueL.continuous.tendsto u.toW1p1).comp (ha.1.comp hns)
  have hder_lim := (ha.2 j).comp hns
  obtain ⟨ms₁, hms₁, hae_v⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  obtain ⟨ms₂, hms₂, hae_d⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hder_lim.comp hms₁.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms₁ ∘ ms₂, tendsto_Lp_of_dominated ENNReal.ofReal_ne_top
    (f := fun n ↦ W1pAniso.partialDerivLp Fact.out (a (ns (ms₁ (ms₂ n)))) j)
    ((hder_lim.comp hms₁.tendsto_atTop).comp hms₂.tendsto_atTop) (fun n ↦ ?_) ?_⟩
  · filter_upwards [W1pAniso.partialDerivLp_posPartAbove_ae hk Fact.out
      (a (ns (ms₁ (ms₂ n)))) j] with x hx
    dsimp only [Function.comp_apply]
    rw [hx]; exact norm_indicator_le_norm_self _ _
  · filter_upwards [hae_v, hae_d,
      W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u.toW1p1 k,
      W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
      ae_all_iff.mpr (fun n ↦ W1pAniso.partialDerivLp_posPartAbove_ae hk Fact.out
        (a (ns (ms₁ (ms₂ n)))) j),
      W1pAniso.partialDerivLp_posPartAbove_ae hk Fact.out u j]
      with x hv hd hlev hdu hgn hgu
    rw [hgu]; have hv' := hv.comp hms₂.tendsto_atTop
    dsimp only [Function.comp_apply]
    rcases lt_trichotomy (W1pAniso.value u x) k with hlt | heq | hgt
    · rw [indicator_of_notMem (not_lt.mpr hlt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv'.eventually (eventually_lt_nhds hlt)] with n hn
      rw [hgn n, indicator_of_notMem (not_lt.mpr hn.le)]
    · have hd0 : W1pAniso.partialDerivLp Fact.out u j x = 0 := by
        rw [hdu, partialDerivFun_apply, hlev (by rwa [← W1pAniso.value_def])]; rfl
      rw [indicator_of_notMem (by simp [heq])]
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa [hd0] using hd.norm)
      rw [hgn n]; exact norm_indicator_le_norm_self _ _
    · rw [indicator_of_mem hgt]
      refine hd.congr' ?_
      filter_upwards [hv'.eventually (eventually_gt_nhds hgt)] with n hn
      rw [hgn n, indicator_of_mem hn]; rfl

theorem W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule [Fact (∀ j, 1 ≤ p j)] {k : ℝ} (hk : 0 ≤ k)
    {u : W1pAniso Omega p} (hu : u ∈ w1p0AnisoSubmodule Omega p) :
    W1pAniso.posPartAbove hk u ∈ w1p0AnisoSubmodule Omega p := by
  refine w1p0AnisoSubmodule_subset_of_isClosed
    ((isClosed_w1p0AnisoSubmodule Omega p).preimage (W1pAniso.continuous_posPartAbove hk))
    (fun phi ↦ W1pAniso.mem_w1p0AnisoSubmodule_of_isCompact phi.hasCompactSupport
      phi.tsupport_subset ?_) hu
  filter_upwards [W1pAniso.value_posPartAbove_ae hk (W1pAniso.ofTestFunction (p := p) phi),
    testFunctionLp_apply_ae (mu := volume) (1 : ℝ≥0∞) phi] with x hx hphi hxK
  rw [hx, W1pAniso.value_def, W1pAniso.ofTestFunction_toW1p1, W1p.value_ofTestFunctionₗ, hphi,
    image_eq_zero_of_notMem_tsupport hxK, max_eq_right (sub_nonpos.mpr hk)]

variable [Fact (∀ j, 1 ≤ p j)]

/-- Shifted positive part `(u - k)⁺` on `W1p0Aniso Omega p`. -/
def W1p0Aniso.posPartAbove {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  ⟨W1pAniso.posPartAbove hk u.toW1pAniso,
    W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule hk u.mem_w1p0AnisoSubmodule⟩

@[simp]
theorem W1p0Aniso.toW1pAniso_posPartAbove {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    (W1p0Aniso.posPartAbove hk u).toW1pAniso = W1pAniso.posPartAbove hk u.toW1pAniso := by rfl

@[simp]
theorem W1p0Aniso.value_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.posPartAbove hk u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ max (W1p0Aniso.value u x - k) 0 := by
  simpa only [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_posPartAbove] using
    W1pAniso.value_posPartAbove_ae hk u.toW1pAniso

@[simp]
theorem W1p0Aniso.partialDerivLp_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p)
    (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.posPartAbove hk u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      {x | k < W1p0Aniso.value u x}.indicator (W1p0Aniso.partialDerivLp u j) := by
  simpa only [W1p0Aniso.partialDerivLp_def, W1p0Aniso.value_def,
    W1p0Aniso.toW1pAniso_posPartAbove] using
    W1pAniso.partialDerivLp_posPartAbove_ae hk Fact.out u.toW1pAniso j

theorem W1p0Aniso.continuous_posPartAbove {k : ℝ} (hk : 0 ≤ k) :
    Continuous (W1p0Aniso.posPartAbove (Omega := Omega) (p := p) hk) :=
  continuous_of_toW1pAniso (W1pAniso.continuous_posPartAbove hk) fun _ ↦ rfl

/-- Positive part `u⁺` on `W1p0Aniso Omega p`. -/
def W1p0Aniso.posPart (u : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  W1p0Aniso.posPartAbove le_rfl u

/-- Definitional unfolding of `W1p0Aniso.posPart`. -/
theorem W1p0Aniso.posPart_def (u : W1p0Aniso Omega p) :
    W1p0Aniso.posPart u = W1p0Aniso.posPartAbove le_rfl u := by rfl

@[simp]
theorem W1p0Aniso.value_posPart_ae (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.posPart u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ max (W1p0Aniso.value u x) 0 := by
  filter_upwards [W1p0Aniso.value_posPartAbove_ae le_rfl u] with x hx
  simpa only [W1p0Aniso.posPart_def, sub_zero] using hx

@[simp]
theorem W1p0Aniso.partialDerivLp_posPart_ae (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.posPart u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      {x | 0 < W1p0Aniso.value u x}.indicator (W1p0Aniso.partialDerivLp u j) :=
  W1p0Aniso.partialDerivLp_posPartAbove_ae le_rfl u j

theorem W1p0Aniso.continuous_posPart : Continuous (W1p0Aniso.posPart (Omega := Omega) (p := p)) :=
  W1p0Aniso.continuous_posPartAbove le_rfl

/-- Negative part `u⁻ = (-u)⁺` on `W1p0Aniso Omega p`. -/
def W1p0Aniso.negPart (u : W1p0Aniso Omega p) : W1p0Aniso Omega p := W1p0Aniso.posPart (-u)

/-- Definitional unfolding of `W1p0Aniso.negPart`. -/
theorem W1p0Aniso.negPart_def (u : W1p0Aniso Omega p) :
    W1p0Aniso.negPart u = W1p0Aniso.posPart (-u) := by rfl

@[simp]
theorem W1p0Aniso.value_negPart_ae (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.negPart u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ max (-W1p0Aniso.value u x) 0 := by
  rw [W1p0Aniso.negPart_def]
  filter_upwards [W1p0Aniso.value_posPart_ae (-u), Lp.coeFn_neg (W1p0Aniso.value u)] with x h1 h2
  rw [h1, W1p0Aniso.value_neg, h2, Pi.neg_apply]

@[simp]
theorem W1p0Aniso.partialDerivLp_negPart_ae (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.negPart u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ -({y | W1p0Aniso.value u y < 0}.indicator (W1p0Aniso.partialDerivLp u j) x) := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  rw [W1p0Aniso.negPart_def]
  filter_upwards [W1p0Aniso.partialDerivLp_posPart_ae (-u) j, Lp.coeFn_neg (W1p0Aniso.value u),
    Lp.coeFn_neg (W1p0Aniso.partialDerivLp u j)] with x h1 h2 h3
  rw [h1, W1p0Aniso.value_neg, W1p0Aniso.partialDerivLp_neg]
  by_cases hlt : W1p0Aniso.value u x < 0
  · rw [indicator_of_mem (by change 0 < (-W1p0Aniso.value u) x; rw [h2, Pi.neg_apply]; linarith),
      h3, Pi.neg_apply, indicator_of_mem hlt]
  · rw [indicator_of_notMem (by
        change ¬ 0 < (-W1p0Aniso.value u) x; rw [h2, Pi.neg_apply]; linarith [not_lt.mp hlt]),
      indicator_of_notMem hlt, neg_zero]

theorem W1p0Aniso.continuous_negPart : Continuous (W1p0Aniso.negPart (Omega := Omega) (p := p)) :=
  (W1p0Aniso.continuous_posPart (Omega := Omega) (p := p)).comp continuous_neg

/-- Modulus `|u| = u⁺ + u⁻` on `W1p0Aniso Omega p`. -/
def W1p0Aniso.abs (u : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  W1p0Aniso.posPart u + W1p0Aniso.negPart u

/-- Definitional unfolding of `W1p0Aniso.abs`. -/
theorem W1p0Aniso.abs_def (u : W1p0Aniso Omega p) :
    W1p0Aniso.abs u = W1p0Aniso.posPart u + W1p0Aniso.negPart u := by rfl

@[simp]
theorem W1p0Aniso.value_abs_ae (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.abs u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ |W1p0Aniso.value u x| := by
  rw [W1p0Aniso.abs_def, W1p0Aniso.value_add]
  filter_upwards [Lp.coeFn_add (W1p0Aniso.value (W1p0Aniso.posPart u))
      (W1p0Aniso.value (W1p0Aniso.negPart u)),
    W1p0Aniso.value_posPart_ae u, W1p0Aniso.value_negPart_ae u] with x hadd hp hn
  rw [hadd, Pi.add_apply, hp, hn]
  rcases le_or_gt 0 (W1p0Aniso.value u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_add, abs_of_neg h]

@[simp]
theorem W1p0Aniso.partialDerivLp_abs_ae (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.abs u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ realSign (W1p0Aniso.value u x) * W1p0Aniso.partialDerivLp u j x := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  rw [W1p0Aniso.abs_def, W1p0Aniso.partialDerivLp_add]
  filter_upwards [Lp.coeFn_add (W1p0Aniso.partialDerivLp (W1p0Aniso.posPart u) j)
      (W1p0Aniso.partialDerivLp (W1p0Aniso.negPart u) j),
    W1p0Aniso.partialDerivLp_posPart_ae u j, W1p0Aniso.partialDerivLp_negPart_ae u j]
    with x hadd hpg hng
  rw [hadd, Pi.add_apply, hpg, hng]
  rcases lt_trichotomy (W1p0Aniso.value u x) 0 with hlt | heq | hgt
  · rw [indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem hlt, realSign_of_neg hlt]; ring
  · rw [indicator_of_notMem (by simp [heq]), indicator_of_notMem (by simp [heq]), heq,
      realSign_zero]; ring
  · rw [indicator_of_mem hgt, indicator_of_notMem (not_lt.mpr hgt.le), realSign_of_pos hgt]; ring

theorem W1p0Aniso.continuous_abs : Continuous (W1p0Aniso.abs (Omega := Omega) (p := p)) :=
  (W1p0Aniso.continuous_posPart (Omega := Omega) (p := p)).add
    (W1p0Aniso.continuous_negPart (Omega := Omega) (p := p))

/-- Jordan decomposition `u⁺ - u⁻ = u` in `W1p0Aniso Omega p`. -/
@[simp, grind =]
theorem W1p0Aniso.posPart_sub_negPart (u : W1p0Aniso Omega p) :
    W1p0Aniso.posPart u - W1p0Aniso.negPart u = u := by
  apply W1p0Aniso.ext_value; apply Lp.ext
  rw [W1p0Aniso.value_sub]
  filter_upwards [Lp.coeFn_sub (W1p0Aniso.value (W1p0Aniso.posPart u))
      (W1p0Aniso.value (W1p0Aniso.negPart u)),
    W1p0Aniso.value_posPart_ae u, W1p0Aniso.value_negPart_ae u] with x hsub hp hn
  rw [hsub, Pi.sub_apply, hp, hn]
  rcases le_or_gt 0 (W1p0Aniso.value u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]

/-- Origin-anchored piecewise-`C¹` corner-spline composition on `W1pAniso Omega p`. -/
def W1pAniso.cornerSplineComp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ)
    (u : W1pAniso Omega p) : W1pAniso Omega p :=
  W1pAniso.contDiffComp hG₀ hM hG₀0 u +
    (∑ i : ι₁, c i • W1pAniso.posPartAbove (ha i) u) +
    ∑ j : ι₂, d j • W1pAniso.posPartAbove (hb j) (-u)

theorem W1pAniso.cornerSplineComp_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1pAniso Omega p) :
    W1pAniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u =
      W1pAniso.contDiffComp hG₀ hM hG₀0 u +
        (∑ i : ι₁, c i • W1pAniso.posPartAbove (ha i) u) +
        ∑ j : ι₂, d j • W1pAniso.posPartAbove (hb j) (-u) := by rfl

@[simp]
theorem W1pAniso.toW1p1_cornerSplineComp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1pAniso Omega p) :
    (W1pAniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u).toW1p1 =
      W1p.cornerSplineComp ENNReal.one_ne_top hG₀ hM hG₀0 ha c hb d u.toW1p1 := by
  rw [W1pAniso.cornerSplineComp_def, W1p.cornerSplineComp_def, ← W1pAniso.toW1p1L_apply]
  simp only [map_add, map_sum, map_smul, W1pAniso.toW1p1L_apply, W1pAniso.toW1p1_contDiffComp,
    W1pAniso.toW1p1_posPartAbove, W1pAniso.toW1p1_neg]

@[simp]
theorem W1pAniso.value_cornerSplineComp_ae {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1pAniso Omega p) :
    (W1pAniso.value (W1pAniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ cornerSpline G₀ a c b d (W1pAniso.value u x) := by
  simpa only [W1pAniso.value_def, W1pAniso.toW1p1_cornerSplineComp] using
    W1p.value_cornerSplineComp_ae ENNReal.one_ne_top hG₀ hM hG₀0 ha c hb d u.toW1p1

@[simp]
theorem W1pAniso.partialDerivLp_cornerSplineComp_ae {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp Fact.out (W1pAniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u) j :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ (deriv G₀ (W1pAniso.value u x) +
        (∑ i : ι₁, c i * {y | a i < W1pAniso.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) -
        ∑ l : ι₂, d l * {y | W1pAniso.value u y < -b l}.indicator (fun _ ↦ (1 : ℝ)) x) *
          W1pAniso.partialDerivLp Fact.out u j x := by
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out
      (W1pAniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u) j,
    W1p.gradient_cornerSplineComp_ae ENNReal.one_ne_top hG₀ hM hG₀0 ha c hb d u.toW1p1,
    W1pAniso.coeFn_partialDerivLp_ae Fact.out u j] with x h1 h2 h3
  rw [h1, partialDerivFun_apply, W1pAniso.toW1p1_cornerSplineComp, h2, PiLp.smul_apply,
    smul_eq_mul, h3, partialDerivFun_apply, W1pAniso.value_def]

private lemma continuous_finset_sum_aniso {ι : Type*} (s : Finset ι)
    {f : ι → W1pAniso Omega p → W1pAniso Omega p} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun u ↦ ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem W1pAniso.continuous_cornerSplineComp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) :
    Continuous (W1pAniso.cornerSplineComp (Omega := Omega) (p := p) hG₀ hM hG₀0 ha c hb d) :=
  ((W1pAniso.continuous_contDiffComp hG₀ hM hG₀0).add
    (continuous_finset_sum_aniso Finset.univ fun i _ ↦
      (W1pAniso.continuous_posPartAbove (ha i)).const_smul (c i))).add
    (continuous_finset_sum_aniso Finset.univ fun j _ ↦
      ((W1pAniso.continuous_posPartAbove (hb j)).comp continuous_neg).const_smul (d j))

theorem W1pAniso.cornerSplineComp_mem_w1p0AnisoSubmodule {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ)
    {u : W1pAniso Omega p} (hu : u ∈ w1p0AnisoSubmodule Omega p) :
    W1pAniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u ∈ w1p0AnisoSubmodule Omega p := by
  let S := w1p0AnisoSubmodule Omega p
  exact S.add_mem (S.add_mem (W1pAniso.contDiffComp_mem_w1p0AnisoSubmodule hG₀ hM hG₀0 hu)
    (S.sum_mem fun i _ ↦ S.smul_mem (c i)
      (W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule (ha i) hu)))
    (S.sum_mem fun j _ ↦ S.smul_mem (d j)
      (W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule (hb j) (S.neg_mem hu)))

/-- Origin-anchored piecewise-`C¹` corner-spline composition on `W1p0Aniso Omega p`. -/
def W1p0Aniso.cornerSplineComp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ)
    (u : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  ⟨W1pAniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u.toW1pAniso,
    W1pAniso.cornerSplineComp_mem_w1p0AnisoSubmodule hG₀ hM hG₀0 ha c hb d u.mem_w1p0AnisoSubmodule⟩

@[simp]
theorem W1p0Aniso.value_cornerSplineComp_ae {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ cornerSpline G₀ a c b d (W1p0Aniso.value u x) := by
  rw [W1p0Aniso.value_def, W1p0Aniso.value_def]
  exact W1pAniso.value_cornerSplineComp_ae hG₀ hM hG₀0 ha c hb d u.toW1pAniso

@[simp]
theorem W1p0Aniso.partialDerivLp_cornerSplineComp_ae {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.cornerSplineComp hG₀ hM hG₀0 ha c hb d u) j :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ (deriv G₀ (W1p0Aniso.value u x) +
        (∑ i : ι₁, c i * {y | a i < W1p0Aniso.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) -
        ∑ l : ι₂, d l * {y | W1p0Aniso.value u y < -b l}.indicator (fun _ ↦ (1 : ℝ)) x) *
          W1p0Aniso.partialDerivLp u j x := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.value_def, W1p0Aniso.partialDerivLp_def]
  exact W1pAniso.partialDerivLp_cornerSplineComp_ae hG₀ hM hG₀0 ha c hb d u.toW1pAniso j

theorem W1p0Aniso.continuous_cornerSplineComp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) :
    Continuous (W1p0Aniso.cornerSplineComp (Omega := Omega) (p := p) hG₀ hM hG₀0 ha c hb d) :=
  continuous_of_toW1pAniso (W1pAniso.continuous_cornerSplineComp hG₀ hM hG₀0 ha c hb d) fun _ ↦ rfl

end LatticeAndSplines

/-! ### Two-sided clamping, symmetric Stampacchia truncation, and excess -/

section ClampTruncExcess

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
  [Fact (∀ j, 1 ≤ p j)]

/-- Two-sided Stampacchia clamping `T_{a, b}(u)` (`a ≤ 0 ≤ b`) on `W1pAniso Omega p`. -/
def W1pAniso.clamp {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : W1pAniso Omega p) :
    W1pAniso Omega p :=
  (W1pAniso.posPartAbove le_rfl u - W1pAniso.posPartAbove hb u) -
    (W1pAniso.posPartAbove le_rfl (-u) - W1pAniso.posPartAbove (neg_nonneg.mpr ha) (-u))

theorem W1pAniso.clamp_def {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : W1pAniso Omega p) :
    W1pAniso.clamp ha hb u =
      (W1pAniso.posPartAbove le_rfl u - W1pAniso.posPartAbove hb u) -
        (W1pAniso.posPartAbove le_rfl (-u) - W1pAniso.posPartAbove (neg_nonneg.mpr ha) (-u)) := by
  rfl

@[simp]
theorem W1pAniso.toW1p1_clamp {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : W1pAniso Omega p) :
    (W1pAniso.clamp ha hb u).toW1p1 = W1p.clamp ENNReal.one_ne_top ha hb u.toW1p1 := by
  refine W1p.ext_value (Lp.ext ?_)
  let u1 := W1pAniso.posPartAbove le_rfl u
  let u2 := W1pAniso.posPartAbove hb u
  let v1 := W1pAniso.posPartAbove le_rfl (-u)
  let v2 := W1pAniso.posPartAbove (neg_nonneg.mpr ha) (-u)
  filter_upwards [W1p.value_clamp_ae ENNReal.one_ne_top ha hb u.toW1p1,
    Lp.coeFn_sub (W1pAniso.value (u1 - u2)) (W1pAniso.value (v1 - v2)),
    Lp.coeFn_sub (W1pAniso.value u1) (W1pAniso.value u2),
    Lp.coeFn_sub (W1pAniso.value v1) (W1pAniso.value v2),
    W1pAniso.value_posPartAbove_ae le_rfl u, W1pAniso.value_posPartAbove_ae hb u,
    W1pAniso.value_posPartAbove_ae le_rfl (-u),
    W1pAniso.value_posPartAbove_ae (neg_nonneg.mpr ha) (-u),
    Lp.coeFn_neg (W1pAniso.value u)] with x hcl hs1 hs2 hs3 hp1 hp2 hn1 hn2 hneg
  rw [W1pAniso.clamp_def, W1pAniso.toW1p1_sub, W1pAniso.toW1p1_sub, W1pAniso.toW1p1_sub]
  simp only [← W1pAniso.toW1p1_sub, ← W1pAniso.value_def]
  change (W1pAniso.value ((u1 - u2) - (v1 - v2)) : _ → ℝ) x = _
  rw [W1pAniso.value_sub, hs1, Pi.sub_apply, W1pAniso.value_sub, hs2, Pi.sub_apply,
    W1pAniso.value_sub, hs3, Pi.sub_apply]
  change (W1pAniso.value (W1pAniso.posPartAbove le_rfl u) : _ → ℝ) x -
    (W1pAniso.value (W1pAniso.posPartAbove hb u) : _ → ℝ) x -
    ((W1pAniso.value (W1pAniso.posPartAbove le_rfl (-u)) : _ → ℝ) x -
      (W1pAniso.value (W1pAniso.posPartAbove (neg_nonneg.mpr ha) (-u)) : _ → ℝ) x) = _
  rw [hp1, hp2, hn1, hn2, W1pAniso.value_neg, hneg, Pi.neg_apply, hcl, ← W1pAniso.value_def]
  simp only [max_def, min_def]; split_ifs <;> linarith

@[simp]
theorem W1pAniso.value_clamp_ae {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : W1pAniso Omega p) :
    (W1pAniso.value (W1pAniso.clamp ha hb u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ min (max (W1pAniso.value u x) a) b := by
  simpa only [W1pAniso.value_def, W1pAniso.toW1p1_clamp] using
    W1p.value_clamp_ae ENNReal.one_ne_top ha hb u.toW1p1

@[simp]
theorem W1pAniso.partialDerivLp_clamp_ae {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp Fact.out (W1pAniso.clamp ha hb u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      {x | a < W1pAniso.value u x ∧ W1pAniso.value u x < b}.indicator
        (W1pAniso.partialDerivLp Fact.out u j) := by
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (W1pAniso.clamp ha hb u) j,
    W1p.gradient_clamp_ae ENNReal.one_ne_top ha hb u.toW1p1,
    W1pAniso.coeFn_partialDerivLp_ae Fact.out u j] with x h1 h2 h3
  rw [h1, partialDerivFun_apply, W1pAniso.toW1p1_clamp, h2]
  by_cases hm : a < W1pAniso.value u x ∧ W1pAniso.value u x < b
  · have hm' : a < W1p.value u.toW1p1 x ∧ W1p.value u.toW1p1 x < b := by rwa [← W1pAniso.value_def]
    rw [indicator_of_mem hm', indicator_of_mem hm, h3, partialDerivFun_apply]
  · have hm' : ¬ (a < W1p.value u.toW1p1 x ∧ W1p.value u.toW1p1 x < b) := by
      rwa [← W1pAniso.value_def]
    rw [indicator_of_notMem hm', indicator_of_notMem hm]; rfl

theorem W1pAniso.continuous_clamp {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Continuous (W1pAniso.clamp (Omega := Omega) (p := p) ha hb) :=
  ((W1pAniso.continuous_posPartAbove le_rfl).sub (W1pAniso.continuous_posPartAbove hb)).sub
    (((W1pAniso.continuous_posPartAbove le_rfl).comp continuous_neg).sub
      ((W1pAniso.continuous_posPartAbove (neg_nonneg.mpr ha)).comp continuous_neg))

theorem W1pAniso.clamp_mem_w1p0AnisoSubmodule {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {u : W1pAniso Omega p} (hu : u ∈ w1p0AnisoSubmodule Omega p) :
    W1pAniso.clamp ha hb u ∈ w1p0AnisoSubmodule Omega p := by
  let S := w1p0AnisoSubmodule Omega p
  exact S.sub_mem (S.sub_mem (W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule le_rfl hu)
    (W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule hb hu))
    (S.sub_mem (W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule le_rfl (S.neg_mem hu))
      (W1pAniso.posPartAbove_mem_w1p0AnisoSubmodule (neg_nonneg.mpr ha) (S.neg_mem hu)))

/-- Two-sided Stampacchia clamping `T_{a, b}(u)` on `W1p0Aniso Omega p`. -/
def W1p0Aniso.clamp {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : W1p0Aniso Omega p) :
    W1p0Aniso Omega p :=
  ⟨W1pAniso.clamp ha hb u.toW1pAniso,
    W1pAniso.clamp_mem_w1p0AnisoSubmodule ha hb u.mem_w1p0AnisoSubmodule⟩

@[simp]
theorem W1p0Aniso.value_clamp_ae {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.clamp ha hb u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ min (max (W1p0Aniso.value u x) a) b := by
  rw [W1p0Aniso.value_def, W1p0Aniso.value_def]
  exact W1pAniso.value_clamp_ae ha hb u.toW1pAniso

@[simp]
theorem W1p0Aniso.partialDerivLp_clamp_ae {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.clamp ha hb u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      {x | a < W1p0Aniso.value u x ∧ W1p0Aniso.value u x < b}.indicator
        (W1p0Aniso.partialDerivLp u j) := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.value_def, W1p0Aniso.partialDerivLp_def]
  exact W1pAniso.partialDerivLp_clamp_ae ha hb u.toW1pAniso j

theorem W1p0Aniso.continuous_clamp {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Continuous (W1p0Aniso.clamp (Omega := Omega) (p := p) ha hb) :=
  continuous_of_toW1pAniso (W1pAniso.continuous_clamp ha hb) fun _ ↦ rfl

/-- Symmetric Stampacchia truncation `T_k(u) = clamp (-k) k u` (`0 ≤ k`) on `W1p0Aniso Omega p`. -/
def W1p0Aniso.trunc {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  W1p0Aniso.clamp (neg_nonpos.mpr hk) hk u

theorem W1p0Aniso.trunc_def {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    W1p0Aniso.trunc hk u = W1p0Aniso.clamp (neg_nonpos.mpr hk) hk u := by rfl

@[simp]
theorem W1p0Aniso.value_trunc_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.trunc hk u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ min (max (W1p0Aniso.value u x) (-k)) k :=
  W1p0Aniso.value_clamp_ae (neg_nonpos.mpr hk) hk u

theorem W1p0Aniso.value_trunc_ae_anisoTruncFun {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.trunc hk u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ anisoTruncFun k (W1p0Aniso.value u x) :=
  W1p0Aniso.value_trunc_ae hk u

@[simp]
theorem W1p0Aniso.partialDerivLp_trunc_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p)
    (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.trunc hk u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      {x | -k < W1p0Aniso.value u x ∧ W1p0Aniso.value u x < k}.indicator
        (W1p0Aniso.partialDerivLp u j) :=
  W1p0Aniso.partialDerivLp_clamp_ae (neg_nonpos.mpr hk) hk u j

theorem W1p0Aniso.continuous_trunc {k : ℝ} (hk : 0 ≤ k) :
    Continuous (W1p0Aniso.trunc (Omega := Omega) (p := p) hk) :=
  W1p0Aniso.continuous_clamp (neg_nonpos.mpr hk) hk

/-- Essential uniform bound `|T_k(u)(x)| ≤ k` almost everywhere on `Omega`. -/
theorem W1p0Aniso.abs_value_trunc_le_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value (W1p0Aniso.trunc hk u) x| ≤ k :=
  (W1p0Aniso.value_trunc_ae_anisoTruncFun hk u).mono fun _ hx ↦ hx ▸ abs_anisoTruncFun_le hk _

/-- `W1p0Aniso.trunc hk u` belongs to `L^∞(Omega)`. -/
theorem W1p0Aniso.memLp_top_value_trunc {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    MemLp (W1p0Aniso.value (W1p0Aniso.trunc hk u)) ∞ (volume.restrict (Omega : Set _)) :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _) k
    ((W1p0Aniso.abs_value_trunc_le_ae hk u).mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)

/-- Stampacchia excess `G_k(u) = u - T_k(u)` (`0 ≤ k`) on `W1p0Aniso Omega p`. -/
def W1p0Aniso.excess {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  u - W1p0Aniso.trunc hk u

theorem W1p0Aniso.excess_def {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    W1p0Aniso.excess hk u = u - W1p0Aniso.trunc hk u := by rfl

/-- Decomposition `T_k(u) + G_k(u) = u` in `W1p0Aniso Omega p`. -/
@[simp, grind =]
theorem W1p0Aniso.trunc_add_excess {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    W1p0Aniso.trunc hk u + W1p0Aniso.excess hk u = u := by
  rw [W1p0Aniso.excess_def, add_sub_cancel]

@[simp]
theorem W1p0Aniso.value_excess_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p) :
    (W1p0Aniso.value (W1p0Aniso.excess hk u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ excessFun k (W1p0Aniso.value u x) := by
  rw [W1p0Aniso.excess_def, W1p0Aniso.value_sub]
  filter_upwards [Lp.coeFn_sub (W1p0Aniso.value u) (W1p0Aniso.value (W1p0Aniso.trunc hk u)),
    W1p0Aniso.value_trunc_ae_anisoTruncFun hk u] with x hsub htr
  rw [hsub, Pi.sub_apply, htr, excessFun_def]

@[simp]
theorem W1p0Aniso.partialDerivLp_excess_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0Aniso Omega p)
    (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.excess hk u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      {x | k < |W1p0Aniso.value u x|}.indicator (W1p0Aniso.partialDerivLp u j) := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  rw [W1p0Aniso.excess_def, W1p0Aniso.partialDerivLp_sub]
  filter_upwards [Lp.coeFn_sub (W1p0Aniso.partialDerivLp u j)
      (W1p0Aniso.partialDerivLp (W1p0Aniso.trunc hk u) j),
    W1p0Aniso.partialDerivLp_trunc_ae hk u j, W1p0Aniso.coeFn_partialDerivLp_ae u j,
    W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u.toW1pAniso.toW1p1 k,
    W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u.toW1pAniso.toW1p1 (-k)]
    with x hsub htr hdu hlev_pos hlev_neg
  rw [hsub, Pi.sub_apply, htr]
  rcases lt_trichotomy |W1p0Aniso.value u x| k with hlt | heq | hgt
  · rw [indicator_of_mem (abs_lt.mp hlt), sub_self, indicator_of_notMem (not_lt.mpr hlt.le)]
  · have hd0 : W1p0Aniso.partialDerivLp u j x = 0 := by
      rcases eq_or_eq_neg_of_abs_eq heq with h | h
      · rw [hdu, partialDerivFun_apply, hlev_pos (by rwa [← W1pAniso.value_def,
          ← W1p0Aniso.value_def])]; rfl
      · rw [hdu, partialDerivFun_apply, hlev_neg (by rwa [← W1pAniso.value_def,
          ← W1p0Aniso.value_def])]; rfl
    rw [indicator_of_notMem (fun h ↦ (abs_lt.mpr h).ne heq),
      indicator_of_notMem (by simp [heq]), sub_zero, hd0]
  · rw [indicator_of_notMem (by intro h; linarith [abs_lt.mpr h]), sub_zero, indicator_of_mem hgt]

theorem W1p0Aniso.continuous_excess {k : ℝ} (hk : 0 ≤ k) :
    Continuous (W1p0Aniso.excess (Omega := Omega) (p := p) hk) :=
  continuous_id.sub (W1p0Aniso.continuous_trunc hk)

/-- Orthogonality of the weak partial derivatives of `T_k(u)` and `G_k(u)` a.e. -/
theorem W1p0Aniso.partialDerivLp_trunc_mul_excess_ae {k : ℝ} (hk : 0 ≤ k)
    (u : W1p0Aniso Omega p) (j : Fin N) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _),
      W1p0Aniso.partialDerivLp (W1p0Aniso.trunc hk u) j x *
        W1p0Aniso.partialDerivLp (W1p0Aniso.excess hk u) j x = 0 := by
  filter_upwards [W1p0Aniso.partialDerivLp_trunc_ae hk u j,
    W1p0Aniso.partialDerivLp_excess_ae hk u j] with x h1 h2
  rw [h1, h2]
  by_cases h : -k < W1p0Aniso.value u x ∧ W1p0Aniso.value u x < k
  · rw [indicator_of_notMem (s := {x | k < |W1p0Aniso.value u x|})
      (not_lt.mpr (abs_lt.mpr h).le), mul_zero]
  · rw [indicator_of_notMem h, zero_mul]

/-- Orthogonality of the weak partial derivatives of `T_k(u)` and `T_h(G_k(u))` a.e. -/
theorem W1p0Aniso.partialDerivLp_trunc_mul_trunc_excess_ae {k h : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h)
    (u : W1p0Aniso Omega p) (j : Fin N) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _),
      W1p0Aniso.partialDerivLp (W1p0Aniso.trunc hk u) j x *
        W1p0Aniso.partialDerivLp (W1p0Aniso.trunc hh (W1p0Aniso.excess hk u)) j x = 0 := by
  filter_upwards [W1p0Aniso.partialDerivLp_trunc_mul_excess_ae hk u j,
    W1p0Aniso.partialDerivLp_trunc_ae hh (W1p0Aniso.excess hk u) j] with x horth htr
  rw [htr]
  by_cases hm : -h < W1p0Aniso.value (W1p0Aniso.excess hk u) x ∧
      W1p0Aniso.value (W1p0Aniso.excess hk u) x < h
  · rw [indicator_of_mem hm]; exact horth
  · rw [indicator_of_notMem hm, mul_zero]

end ClampTruncExcess

end AnisotropicSobolev

end
