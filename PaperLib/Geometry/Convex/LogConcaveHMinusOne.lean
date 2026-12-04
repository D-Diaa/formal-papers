module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import PaperLib.Geometry.IsotropicConvex.SteinKernel

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.Geometry.Convex.LogConcaveHMinusOne.SmoothApprox
import PaperLib.Geometry.Convex.LogConcaveHMinusOne.WeightedGenerator
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Log-Concave $H^{-1}$ Variance Inequality (Klartag / Barthe–Klartag)

Unconditional, standard-Lean-axioms proof of the Klartag / Barthe–Klartag log-concave $H^{-1}$
variance inequality on a finite-dimensional real inner product space $E$: for every log-concave
probability measure $\mu$ on $E$, every orthonormal basis $(b_i)$ of $E$, and every $C^1$ function
$f \in L^2(\mu)$ with $\nabla f \in L^2(\mu; E)$,
$$\mathrm{Var}_\mu(f) \le \sum_i \|\langle \nabla f, b_i\rangle\|_{H^{-1}(\mu)}^2.$$

## Proof architecture

The proof combines:
1. The shifted Bochner inequality and $L^2(\nu)$-density of $(-L_V + \alpha)(C_c^\infty(E))$ for
   smooth convex potentials $V \in C^\infty(E)$
   (`PaperLib.Geometry.Convex.LogConcaveHMinusOne.WeightedGenerator`),
2. Compact convex exhaustion with local Poincaré inequalities and Moreau–Yosida smooth
   log-concave approximation (`PaperLib.Geometry.Convex.LogConcaveHMinusOne.SmoothApprox`), and
3. A quantitative variational master estimate pairing a smooth compactly supported cutoff
   $\tilde{f}_R$ of $f - \mathbb{E}_\mu f$ against $g = (-L_V + \alpha)u$ for $u \in C_c^\infty(E)$,
   choosing $(K, C_K)$, $\alpha$, $R$, $(V, \eta)$, and $u$ in sequence to drive every error term
   below $\varepsilon$.

## Main declarations

- `PaperLib.MeasureTheory.logConcave_variance_le_sum_hMinusOneNormSq`

##: proof of the Klartag / Barthe–Klartag
log-concave $H^{-1}$ variance inequality under standard Lean axioms.

## References

- B. Klartag (2009), "A Berry–Esseen type inequality for convex bodies with an unconditional
  basis", *Probab. Theory Related Fields* **145**, no. 1–2, 1–33
  (DOI: `10.1007/s00440-008-0158-6`).
- F. Barthe and B. Klartag (2020), "Spectral gaps, symmetries and log-concave perturbations",
  *Bull. Hellenic Math. Soc.* **64**, 1–31.
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

section LogConcaveHMinusOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. $H^{-1}$ Dual Pairing and Elementary Moment Bounds -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_sq {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ u x ^ 2) :=
  HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) hu (by norm_num)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_norm_sq {u : E → E} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ ‖u x‖ ^ 2) :=
  HasCompactSupport.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) hu (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_inner_left {u v : E → E} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ ⟪u x, v x⟫) :=
  HasCompactSupport.of_support_subset_isCompact hu.isCompact fun x hx ↦
    subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hx (by simp [h0]))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_inner_right {u v : E → E} (hv : HasCompactSupport v) :
    HasCompactSupport (fun x ↦ ⟪u x, v x⟫) :=
  HasCompactSupport.of_support_subset_isCompact hv.isCompact fun x hx ↦
    subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hx (by simp [h0]))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma memLp_integrable_inner {μ : Measure E} {u v : E → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ⟪u x, v x⟫) μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

omit [BorelSpace E] in
private lemma hMinusOne_sq_integral_le {μ : Measure E} {h : E → ℝ}
    (hfin : hMinusOneNormSq μ h ≠ ⊤) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    (∫ x, h x * g x ∂μ) ^ 2 ≤
      (hMinusOneNormSq μ h).toReal * ∫ x, ‖gradient g x‖ ^ 2 ∂μ := by
  set H : ℝ := (hMinusOneNormSq μ h).toReal
  set I : ℝ := ∫ x, h x * g x ∂μ
  set J : ℝ := ∫ x, ‖gradient g x‖ ^ 2 ∂μ
  have hH_eq : ENNReal.ofReal H = hMinusOneNormSq μ h := ENNReal.ofReal_toReal hfin
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have hH_nonneg : 0 ≤ H := ENNReal.toReal_nonneg
  have hscale : ∀ t : ℝ, t ^ 2 * J ≤ 1 → t ^ 2 * I ^ 2 ≤ H := fun t ht ↦ by
    set gt : E → ℝ := fun x ↦ t * g x
    have hgt_smooth : ContDiff ℝ ∞ gt := contDiff_const.mul hg
    have hgt_cs : HasCompactSupport gt := hgc.mul_left
    have hgrad_gt : ∀ x, gradient gt x = t • gradient g x := fun x ↦ by
      have hg_diff : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
      have h1 : HasFDerivAt gt (t • fderiv ℝ g x) x :=
        hg_diff.hasFDerivAt.const_mul t
      rw [gradient, h1.fderiv, map_smul, gradient]
    have hdir_gt : ∫ x, ‖gradient gt x‖ ^ 2 ∂μ = t ^ 2 * J := by
      have heq : (fun x ↦ ‖gradient gt x‖ ^ 2) = fun x ↦ t ^ 2 * ‖gradient g x‖ ^ 2 := by
        ext x; rw [hgrad_gt x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq, integral_const_mul]
    have hpair_gt : ∫ x, h x * gt x ∂μ = t * I := by
      have heq : (fun x ↦ h x * gt x) = fun x ↦ t * (h x * g x) := by ext x; dsimp [gt]; ring
      rw [heq, integral_const_mul]
    have hle : ENNReal.ofReal ((∫ x, h x * gt x ∂μ) ^ 2) ≤ hMinusOneNormSq μ h := by
      rw [hMinusOneNormSq_def]
      exact le_iSup_of_le gt (le_iSup_of_le hgt_smooth (le_iSup_of_le hgt_cs
        (le_iSup_of_le (hdir_gt ▸ ht) le_rfl)))
    rw [← hH_eq, hpair_gt, mul_pow] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hH_nonneg).mp hle
  rcases hJ_nonneg.eq_or_lt with hJ0 | hJpos
  · rw [← hJ0, mul_zero]
    by_contra hpos; push Not at hpos
    set t : ℝ := Real.sqrt ((H + 1) / I ^ 2)
    have ht_sq : t ^ 2 = (H + 1) / I ^ 2 := Real.sq_sqrt (by positivity)
    have hbound := hscale t (by rw [← hJ0, mul_zero]; norm_num)
    rw [ht_sq, div_mul_cancel₀ _ hpos.ne'] at hbound
    linarith
  · set t : ℝ := (Real.sqrt J)⁻¹
    have ht_sq : t ^ 2 = J⁻¹ := by
      dsimp [t]; rw [inv_pow, Real.sq_sqrt hJpos.le]
    have hbound := hscale t (by rw [ht_sq, inv_mul_cancel₀ hJpos.ne'])
    rw [ht_sq] at hbound
    calc I ^ 2 = J * (J⁻¹ * I ^ 2) := by field_simp [hJpos.ne']
      _ ≤ J * H := mul_le_mul_of_nonneg_left hbound hJpos.le
      _ = H * J := mul_comm _ _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma sq_setIntegral_le_setIntegral_sq {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : MeasurableSet A) {f : E → ℝ} (hf2 : MemLp f 2 μ) :
    (∫ x in A, f x ∂μ) ^ 2 ≤ ∫ x in A, f x ^ 2 ∂μ := by
  set c : ℝ := ∫ x in A, f x ∂μ
  set g : E → ℝ := A.indicator f
  have hg2 : MemLp g 2 μ := hf2.indicator hA.nullMeasurableSet
  have hg_int : Integrable g μ := hg2.integrable one_le_two
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ := hg2.integrable_sq
  have hnonneg : 0 ≤ ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂μ :=
    integral_nonneg fun x ↦ by
      have : g x ^ 2 - 2 * c * g x + c ^ 2 = (g x - c) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  have hexpand : ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂μ =
      (∫ x, g x ^ 2 ∂μ) - 2 * c * (∫ x, g x ∂μ) + c ^ 2 := by
    have hsub : Integrable (fun x ↦ g x ^ 2 - 2 * c * g x) μ :=
      hg_sq_int.sub (hg_int.const_mul (2 * c))
    rw [integral_add hsub (integrable_const _),
      integral_sub hg_sq_int (hg_int.const_mul (2 * c) : Integrable (fun x ↦ 2 * c * g x) μ),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hg_eq : ∫ x, g x ∂μ = c := integral_indicator hA
  have hg2_eq : ∫ x, g x ^ 2 ∂μ = ∫ x in A, f x ^ 2 ∂μ := by
    rw [← integral_indicator hA]
    congr 1; ext x
    by_cases hx : x ∈ A <;> simp [g, hx]
  rw [hg_eq, hg2_eq] at hexpand
  nlinarith

/-! ### 2. Smooth Compactly Supported Cutoff Approximation in $H^1(\mu)$ -/

private lemma exists_cutoff_approx {μ : Measure E}
    {ft : E → ℝ} (hft : ContDiff ℝ 1 ft) (hft2 : MemLp ft 2 μ)
    (hgrad2 : MemLp (gradient ft) 2 μ) {δ₁ δ₂ δ₃ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    ∃ fR : E → ℝ, ContDiff ℝ 1 fR ∧ HasCompactSupport fR ∧
      |∫ x, fR x ^ 2 ∂μ - ∫ x, ft x ^ 2 ∂μ| < δ₁ ∧
      (∫ x, (fR x - ft x) ^ 2 ∂μ) < δ₂ ∧
      (∫ x, ‖gradient fR x - gradient ft x‖ ^ 2 ∂μ) < δ₃ := by
  let χ₀ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ₀_smooth : ContDiff ℝ ∞ χ₀ := χ₀.contDiff
  have hχ₀_grad_cont : Continuous (gradient χ₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ₀_smooth.continuous_fderiv (by simp))
  have hχ₀_grad_cs : HasCompactSupport (gradient χ₀) :=
    (χ₀.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
  obtain ⟨M, hM⟩ := hχ₀_grad_cont.bounded_above_of_compact_support hχ₀_grad_cs
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_pos : ∀ n, 0 < R n := fun n ↦ by dsimp [R]; positivity
  have hR_ge1 : ∀ n, 1 ≤ R n := fun n ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let χn : ℕ → E → ℝ := fun n x ↦ χ₀ ((R n)⁻¹ • x)
  let fn : ℕ → E → ℝ := fun n x ↦ χn n x * ft x
  have hχn_smooth : ∀ n, ContDiff ℝ 1 (χn n) := fun n ↦
    (hχ₀_smooth.of_le (by simp)).comp (contDiff_const.smul contDiff_id)
  have hfn_smooth : ∀ n, ContDiff ℝ 1 (fn n) := fun n ↦ (hχn_smooth n).mul hft
  have hfn_cs : ∀ n, HasCompactSupport (fn n) := fun n ↦ by
    have hχn_cs : HasCompactSupport (χn n) :=
      χ₀.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero (R n)⁻¹ (inv_ne_zero (hR_pos n).ne'))
    exact hχn_cs.mul_right
  have hχn_grad : ∀ n x, gradient (χn n) x = (R n)⁻¹ • gradient χ₀ ((R n)⁻¹ • x) := fun n x ↦ by
    have h1 : HasFDerivAt (fun y : E ↦ (R n)⁻¹ • y)
        ((R n)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul (R n)⁻¹
    have h2 : HasFDerivAt χ₀ (fderiv ℝ χ₀ ((R n)⁻¹ • x)) ((R n)⁻¹ • x) :=
      (hχ₀_smooth.differentiable (by simp) _).hasFDerivAt
    have hcomp : HasFDerivAt (χn n)
        ((fderiv ℝ χ₀ ((R n)⁻¹ • x)).comp ((R n)⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      h2.comp x h1
    apply (InnerProductSpace.toDual ℝ E).injective
    ext v
    rw [gradient, hcomp.fderiv, LinearIsometryEquiv.apply_symm_apply, map_smul,
      gradient, LinearIsometryEquiv.apply_symm_apply]
    simp
  have hfn_grad : ∀ n x, gradient (fn n) x =
      χn n x • gradient ft x + ft x • gradient (χn n) x := fun n x ↦ by
    have h1 : HasFDerivAt (χn n) (fderiv ℝ (χn n) x) x :=
      ((hχn_smooth n).differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt ft (fderiv ℝ ft x) x :=
      (hft.differentiable one_ne_zero x).hasFDerivAt
    have hmul : HasFDerivAt (fn n) (χn n x • fderiv ℝ ft x + ft x • fderiv ℝ (χn n) x) x :=
      h1.mul h2
    apply (InnerProductSpace.toDual ℝ E).injective
    ext v
    rw [gradient, hmul.fderiv, LinearIsometryEquiv.apply_symm_apply, map_add, map_smul, map_smul,
      gradient, gradient, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hχn_one : ∀ n x, ‖x‖ ≤ R n → χn n x = 1 := fun n x hx ↦ by
    apply χ₀.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le)]
    calc (R n)⁻¹ * ‖x‖ ≤ (R n)⁻¹ * R n :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (hR_pos n).le)
      _ = 1 := inv_mul_cancel₀ (hR_pos n).ne'
  have hχn_nn : ∀ n x, 0 ≤ χn n x := fun n x ↦ χ₀.nonneg
  have hχn_le1 : ∀ n x, χn n x ≤ 1 := fun n x ↦ χ₀.le_one
  have hft_sq_int : Integrable (fun x ↦ ft x ^ 2) μ := hft2.integrable_sq
  have hgrad_sq_int : Integrable (fun x ↦ ‖gradient ft x‖ ^ 2) μ := hgrad2.norm.integrable_sq
  have hlim1 : Tendsto (fun n ↦ ∫ x, fn n x ^ 2 ∂μ) atTop (nhds (∫ x, ft x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ft x ^ 2)
      (fun n ↦ ((hfn_smooth n).continuous.pow 2).aestronglyMeasurable) hft_sq_int
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : χn n x ^ 2 ≤ 1 := by nlinarith [hχn_nn n x, hχn_le1 n x]
      have : fn n x ^ 2 = χn n x ^ 2 * ft x ^ 2 := by dsimp [fn]; ring
      rw [this]; nlinarith [sq_nonneg (ft x)]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : ‖x‖ ≤ R n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [R]; linarith
      simp [fn, hχn_one n x hle]
  have hlim2 : Tendsto (fun n ↦ ∫ x, (fn n x - ft x) ^ 2 ∂μ) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ft x ^ 2)
      (fun n ↦ (((hfn_smooth n).continuous.sub hft.continuous).pow 2).aestronglyMeasurable)
      hft_sq_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : (χn n x - 1) ^ 2 ≤ 1 := by nlinarith [hχn_nn n x, hχn_le1 n x]
      have : (fn n x - ft x) ^ 2 = (χn n x - 1) ^ 2 * ft x ^ 2 := by dsimp [fn]; ring
      rw [this]; nlinarith [sq_nonneg (ft x)]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : ‖x‖ ≤ R n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [R]; linarith
      simp [fn, hχn_one n x hle]
  have hlim3 :
      Tendsto (fun n ↦ ∫ x, ‖gradient (fn n) x - gradient ft x‖ ^ 2 ∂μ) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ := by simp
    rw [h0]
    set Bnd : E → ℝ := fun x ↦ 2 * ‖gradient ft x‖ ^ 2 + 2 * M ^ 2 * ft x ^ 2
    have hBnd_int : Integrable Bnd μ :=
      (hgrad_sq_int.const_mul 2).add (hft_sq_int.const_mul (2 * M ^ 2))
    have hgrad_ft_cont : Continuous (gradient ft) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hft.continuous_fderiv one_ne_zero)
    refine tendsto_integral_of_dominated_convergence Bnd
      (fun n ↦ (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hfn_smooth n).continuous_fderiv one_ne_zero)).sub hgrad_ft_cont).norm.pow 2
        |>.aestronglyMeasurable)
      hBnd_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), hfn_grad n x]
      have heq : χn n x • gradient ft x + ft x • gradient (χn n) x - gradient ft x =
          (χn n x - 1) • gradient ft x + ft x • gradient (χn n) x := by module
      rw [heq]
      have h1 : ‖(χn n x - 1) • gradient ft x + ft x • gradient (χn n) x‖ ≤
          ‖(χn n x - 1) • gradient ft x‖ + ‖ft x • gradient (χn n) x‖ := norm_add_le _ _
      have h2 : ‖(χn n x - 1) • gradient ft x‖ ≤ ‖gradient ft x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |χn n x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hχn_nn n x],
          by linarith [hχn_le1 n x]⟩
        nlinarith [norm_nonneg (gradient ft x)]
      have h3 : ‖ft x • gradient (χn n) x‖ ≤ M * |ft x| := by
        rw [hχn_grad n x, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le)]
        have hinv : (R n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hR_ge1 n)
        have hM' : ‖gradient χ₀ ((R n)⁻¹ • x)‖ ≤ M := hM _
        have hmul : (R n)⁻¹ * ‖gradient χ₀ ((R n)⁻¹ • x)‖ ≤ 1 * M :=
          mul_le_mul hinv hM' (norm_nonneg _) zero_le_one
        nlinarith [abs_nonneg (ft x)]
      have h4 : ‖(χn n x - 1) • gradient ft x + ft x • gradient (χn n) x‖ ^ 2 ≤
          (‖gradient ft x‖ + M * |ft x|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add h2 h3)) 2
      have h5 : (‖gradient ft x‖ + M * |ft x|) ^ 2 ≤
          2 * ‖gradient ft x‖ ^ 2 + 2 * (M * |ft x|) ^ 2 := by
        nlinarith [sq_nonneg (‖gradient ft x‖ - M * |ft x|)]
      have h6 : (M * |ft x|) ^ 2 = M ^ 2 * ft x ^ 2 := by rw [mul_pow, sq_abs]
      dsimp [Bnd]; linarith
    · obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ + 1)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hlt : ‖x‖ < R n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [R]; linarith
      have hmem : (R n)⁻¹ • x ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le)]
        calc (R n)⁻¹ * ‖x‖ < (R n)⁻¹ * R n :=
              mul_lt_mul_of_pos_left hlt (inv_pos.mpr (hR_pos n))
          _ = 1 := inv_mul_cancel₀ (hR_pos n).ne'
      have hgrad0 : gradient χ₀ ((R n)⁻¹ • x) = 0 := by
        have hev : χ₀ =ᶠ[nhds ((R n)⁻¹ • x)] fun _ : E ↦ (1 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
          exact χ₀.one_of_mem_closedBall (ball_subset_closedBall hy)
        have hfd : fderiv ℝ χ₀ ((R n)⁻¹ • x) = 0 := by
          rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
        simp [gradient, hfd]
      rw [hfn_grad n x, hχn_grad n x, hgrad0, smul_zero, smul_zero, add_zero,
        hχn_one n x hlt.le, one_smul, sub_self, norm_zero, zero_pow two_ne_zero]
  have hev1 : ∀ᶠ n in atTop, |∫ x, fn n x ^ 2 ∂μ - ∫ x, ft x ^ 2 ∂μ| < δ₁ :=
    Filter.eventually_atTop.mpr <| by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim1 δ₁ hδ₁
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  have hev2 : ∀ᶠ n in atTop, (∫ x, (fn n x - ft x) ^ 2 ∂μ) < δ₂ :=
    hlim2.eventually (gt_mem_nhds hδ₂)
  have hev3 : ∀ᶠ n in atTop, (∫ x, ‖gradient (fn n) x - gradient ft x‖ ^ 2 ∂μ) < δ₃ :=
    hlim3.eventually (gt_mem_nhds hδ₃)
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and hev3)).exists
  exact ⟨fn n, hfn_smooth n, hfn_cs n, hn1, hn2, hn3⟩

/-! ### 3. Master Variational Estimate -/

private lemma young_ineq {A : ℝ} (hA : 0 < A) (a b : ℝ) :
    a * b ≤ A * a ^ 2 + (4 * A)⁻¹ * b ^ 2 := by
  have h1 : 0 ≤ (2 * A * a - b) ^ 2 := sq_nonneg _
  have h2 : 4 * A * (A * a ^ 2 + (4 * A)⁻¹ * b ^ 2 - a * b) = (2 * A * a - b) ^ 2 := by
    field_simp [hA.ne']; ring
  nlinarith

private lemma integral_withDensity_ofReal_eq {ρ : E → ℝ} (hρm : Measurable ρ)
    (hρnn : ∀ x, 0 ≤ ρ x) (g : E → ℝ) :
    ∫ x, g x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) = ∫ x, ρ x * g x := by
  rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hρnn x), smul_eq_mul]

private lemma integrable_withDensity_iff_mul {ρ : E → ℝ} (hρm : Measurable ρ)
    (hρnn : ∀ x, 0 ≤ ρ x) {g : E → ℝ} :
    Integrable g (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) ↔
      Integrable (fun x ↦ ρ x * g x) volume := by
  rw [integrable_withDensity_iff_integrable_smul₀' hρm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hρnn x), smul_eq_mul]

private lemma integral_mul_le_of_density_le {ρ p : E → ℝ} (hρm : Measurable ρ)
    (hρnn : ∀ x, 0 ≤ ρ x) (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    {q : ℝ} (hq_le : ∀ x, ρ x ≤ q * p x) {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_cs : HasCompactSupport φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∫ x, φ x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) ≤
      q * ∫ x, φ x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  rw [integral_withDensity_ofReal_eq hρm hρnn,
    integral_withDensity_ofReal_eq hp_cont.measurable (fun x ↦ (hp_pos x).le),
    ← integral_const_mul]
  have hright_int : Integrable (fun x ↦ q * (p x * φ x)) volume :=
    ((hp_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_cs.mul_left).const_mul q
  have hleft_int : Integrable (fun x ↦ ρ x * φ x) volume := by
    refine hright_int.mono' (hρm.mul hφ_cont.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρnn x) (hφ_nn x))]
    have := mul_le_mul_of_nonneg_right (hq_le x) (hφ_nn x)
    linarith
  refine integral_mono hleft_int hright_int fun x ↦ ?_
  have := mul_le_mul_of_nonneg_right (hq_le x) (hφ_nn x)
  linarith

private lemma sq_sub_div_le_mul_abs {p ρ q : ℝ} (hp : 0 < p) (hρ : 0 ≤ ρ)
    (hq : 1 ≤ q) (hρ_le : ρ ≤ q * p) :
    (p - ρ) ^ 2 / p ≤ q * |p - ρ| := by
  have h1 : |p - ρ| ≤ q * p := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : (p - ρ) ^ 2 = |p - ρ| * |p - ρ| := by rw [← sq, sq_abs]
  rw [h2, div_le_iff₀ hp]
  calc |p - ρ| * |p - ρ| ≤ |p - ρ| * (q * p) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = q * |p - ρ| * p := by ring

private lemma master_termA_bound
    {μ : Measure E} [IsProbabilityMeasure μ]
    {ρ : E → ℝ} (hρm : Measurable ρ) (hρnn : ∀ x, 0 ≤ ρ x)
    (hμρ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hp_int : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {η : ℝ} (hη : 0 ≤ η) (hρ_le : ∀ x, ρ x ≤ (1 + η) * Real.exp (-V x))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hgrad2 : MemLp (gradient f) 2 μ)
    (hH_fin : ∀ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫) ≠ ⊤)
    {fR : E → ℝ} (hfR : ContDiff ℝ 1 fR) (hfRc : HasCompactSupport fR)
    {α : ℝ} (hα : 0 < α)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    let p : E → ℝ := fun x ↦ Real.exp (-V x)
    let ν : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let q : ℝ := 1 + η
    let H : ℝ := ∑ i, (hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫)).toReal
    ∫ x, ⟪gradient fR x, gradient u x⟫ ∂ν ≤
      (1 / 2 : ℝ) * q * H +
      (1 / 2 : ℝ) * (∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 ∂ν) +
      (q / α) * (∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ) +
      (1 / α) * (∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
      (1 / 2 : ℝ) * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) := by
  intro p ν q H
  have hq_ge1 : 1 ≤ q := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hp_cont : Continuous p := Real.continuous_exp.comp hV.continuous.neg
  have hp_pos : ∀ x, 0 < p x := fun _ ↦ Real.exp_pos _
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  have hu_grad_smooth : ContDiff ℝ ∞ (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by simp))
  have hu_grad_cs : HasCompactSupport (gradient u) :=
    (huc.fderiv ℝ).comp_left (map_zero _)
  have hgrad_fR_cont : Continuous (gradient fR) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hfR.continuous_fderiv one_ne_zero)
  have hgrad_fR_cs : HasCompactSupport (gradient fR) :=
    (hfRc.fderiv ℝ).comp_left (map_zero _)
  have hgrad_f_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hdiff_lp : MemLp (fun x ↦ gradient fR x - gradient f x) 2 μ := by
    obtain ⟨C0, hC0⟩ := hgrad_fR_cont.bounded_above_of_compact_support hgrad_fR_cs
    exact (MemLp.of_bound hgrad_fR_cont.aestronglyMeasurable C0 (ae_of_all _ hC0)).sub hgrad2
  have hu_lp : MemLp (gradient u) 2 μ := by
    obtain ⟨C0, hC0⟩ := hu_grad_smooth.continuous.bounded_above_of_compact_support hu_grad_cs
    exact MemLp.of_bound hu_grad_smooth.continuous.aestronglyMeasurable C0 (ae_of_all _ hC0)
  have htermA1 : ∫ x, ⟪gradient f x, gradient u x⟫ ∂μ ≤
      (1 / 2 : ℝ) * q * H +
        (1 / 2 : ℝ) * ∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 ∂ν := by
    have hsum_eq : (fun x ↦ ⟪gradient f x, gradient u x⟫) =
        fun x ↦ ∑ i, ⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ := by
      ext x
      simpa [mul_comm] using (b.sum_inner_mul_inner (gradient f x) (gradient u x)).symm
    have hi_int : ∀ i,
        Integrable (fun x ↦ ⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫) μ := fun i ↦ by
      have h1 : MemLp (fun x ↦ ⟪gradient f x, b i⟫) 2 μ := by
        refine hgrad2.norm.mono' ((hgrad_f_cont.inner continuous_const).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, mul_one])
      have h2 : MemLp (fun x ↦ ⟪gradient u x, b i⟫) 2 μ := by
        have hcont : Continuous (fun x ↦ ⟪gradient u x, b i⟫) :=
          hu_grad_smooth.continuous.inner continuous_const
        have hcs : HasCompactSupport (fun x ↦ ⟪gradient u x, b i⟫) :=
          hasCompactSupport_inner_left hu_grad_cs
        obtain ⟨C0, hC0⟩ := hcont.bounded_above_of_compact_support hcs
        exact MemLp.of_bound hcont.aestronglyMeasurable C0 (ae_of_all _ hC0)
      exact h1.integrable_mul h2
    rw [hsum_eq, integral_finsetSum _ fun i _ ↦ hi_int i, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set ui : E → ℝ := fun y ↦ ⟪gradient u y, b i⟫
    have hui_smooth : ContDiff ℝ ∞ ui := hu_grad_smooth.inner ℝ contDiff_const
    have hui_cs : HasCompactSupport ui := hasCompactSupport_inner_left hu_grad_cs
    have hH_i := hMinusOne_sq_integral_le (hH_fin i) hui_smooth hui_cs
    have hgrad_ui_cont : Continuous (gradient ui) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hui_smooth.continuous_fderiv (by simp))
    have hgrad_ui_cs : HasCompactSupport (gradient ui) :=
      (hui_cs.fderiv ℝ).comp_left (map_zero _)
    have hdir_le : ∫ x, ‖gradient ui x‖ ^ 2 ∂μ ≤ q * ∫ x, ‖gradient ui x‖ ^ 2 ∂ν := by
      rw [hμρ]
      exact integral_mul_le_of_density_le hρm hρnn hp_cont hp_pos hρ_le
        (hgrad_ui_cont.norm.pow 2) (hasCompactSupport_norm_sq hgrad_ui_cs)
        (fun _ ↦ sq_nonneg _)
    set Hi : ℝ := (hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫)).toReal
    set Di : ℝ := ∫ x, ‖gradient ui x‖ ^ 2 ∂ν
    have hHi_nn : 0 ≤ Hi := ENNReal.toReal_nonneg
    have hDi_nn : 0 ≤ Di := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_le : (∫ x, ⟪gradient f x, b i⟫ * ui x ∂μ) ^ 2 ≤ (q * Hi) * Di := by
      calc (∫ x, ⟪gradient f x, b i⟫ * ui x ∂μ) ^ 2
          ≤ Hi * ∫ x, ‖gradient ui x‖ ^ 2 ∂μ := hH_i
        _ ≤ Hi * (q * Di) := mul_le_mul_of_nonneg_left hdir_le hHi_nn
        _ = (q * Hi) * Di := by ring
    have hamgm : (q * Hi) * Di ≤ ((1 / 2 : ℝ) * q * Hi + (1 / 2 : ℝ) * Di) ^ 2 := by
      nlinarith [sq_nonneg (q * Hi - Di)]
    have hsum_nn : 0 ≤ (1 / 2 : ℝ) * q * Hi + (1 / 2 : ℝ) * Di := by positivity
    nlinarith [sq_nonneg ((∫ x, ⟪gradient f x, b i⟫ * ui x ∂μ) -
      ((1 / 2 : ℝ) * q * Hi + (1 / 2 : ℝ) * Di)), hsq_le, hamgm]
  have htermA2 : ∫ x, ⟪gradient fR x - gradient f x, gradient u x⟫ ∂μ ≤
      (q / α) * (∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ) +
        (α / 4) * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) := by
    have hleft_int : Integrable (fun x ↦ ⟪gradient fR x - gradient f x, gradient u x⟫) μ :=
      memLp_integrable_inner hdiff_lp hu_lp
    have hr1 : Integrable (fun x ↦ (q / α) * ‖gradient fR x - gradient f x‖ ^ 2) μ :=
      hdiff_lp.norm.integrable_sq.const_mul (q / α)
    have hr2 : Integrable (fun x ↦ (α / (4 * q)) * ‖gradient u x‖ ^ 2) μ :=
      hu_lp.norm.integrable_sq.const_mul (α / (4 * q))
    have hright_int : Integrable (fun x ↦ (q / α) * ‖gradient fR x - gradient f x‖ ^ 2 +
        (α / (4 * q)) * ‖gradient u x‖ ^ 2) μ := hr1.add hr2
    have hpt : ∀ x, ⟪gradient fR x - gradient f x, gradient u x⟫ ≤
        (q / α) * ‖gradient fR x - gradient f x‖ ^ 2 +
          (α / (4 * q)) * ‖gradient u x‖ ^ 2 := fun x ↦ by
      have hcs := real_inner_le_norm (gradient fR x - gradient f x) (gradient u x)
      have hy := young_ineq (div_pos hq_pos hα)
        ‖gradient fR x - gradient f x‖ ‖gradient u x‖
      have hinv : (4 * (q / α))⁻¹ = α / (4 * q) := by field_simp [hα.ne', hq_pos.ne']
      rw [hinv] at hy
      linarith
    have h1 := integral_mono hleft_int hright_int hpt
    rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul] at h1
    have hdir_le : ∫ x, ‖gradient u x‖ ^ 2 ∂μ ≤ q * ∫ x, ‖gradient u x‖ ^ 2 ∂ν := by
      rw [hμρ]
      exact integral_mul_le_of_density_le hρm hρnn hp_cont hp_pos hρ_le
        (hu_grad_smooth.continuous.norm.pow 2) (hasCompactSupport_norm_sq hu_grad_cs)
        (fun _ ↦ sq_nonneg _)
    have hmul : (α / (4 * q)) * (∫ x, ‖gradient u x‖ ^ 2 ∂μ) ≤
        (α / 4) * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) := by
      calc (α / (4 * q)) * (∫ x, ‖gradient u x‖ ^ 2 ∂μ)
          ≤ (α / (4 * q)) * (q * ∫ x, ‖gradient u x‖ ^ 2 ∂ν) :=
            mul_le_mul_of_nonneg_left hdir_le (by positivity)
        _ = (α / 4) * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) := by field_simp [hq_pos.ne']
    linarith
  have htermA3 : ∫ x, ⟪gradient fR x, gradient u x⟫ * (p x - ρ x) ≤
      (1 / α) * (∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
        (α / 4) * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) := by
    have hrat_le : ∀ x, (p x - ρ x) ^ 2 / p x ≤ q * |p x - ρ x| := fun x ↦
      sq_sub_div_le_mul_abs (hp_pos x) (hρnn x) hq_ge1 (hρ_le x)
    have hL1_pr : Integrable (fun x ↦ |p x - ρ x|) volume := by
      have hρ_int : Integrable ρ volume := by
        have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const 1
        rw [hμρ, integrable_withDensity_iff_mul hρm hρnn] at h1
        simpa using h1
      exact (hp_int.sub hρ_int).abs
    have hrat_int :
        Integrable (fun x ↦ ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) volume := by
      have hcont : Continuous (fun x ↦ ‖gradient fR x‖ ^ 2) := hgrad_fR_cont.norm.pow 2
      obtain ⟨C1, hC1⟩ := hcont.bounded_above_of_compact_support
        (hasCompactSupport_norm_sq hgrad_fR_cs)
      refine (hL1_pr.const_mul (C1 * q)).mono'
        ((hcont.measurable.mul
          (((hp_cont.measurable.sub hρm).pow_const 2).div
            hp_cont.measurable)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hp_pos x).le))]
      have h1 : ‖gradient fR x‖ ^ 2 ≤ C1 := by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using hC1 x
      calc ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)
          ≤ C1 * (q * |p x - ρ x|) :=
            mul_le_mul h1 (hrat_le x) (div_nonneg (sq_nonneg _) (hp_pos x).le)
              (le_trans (sq_nonneg _) h1)
        _ = C1 * q * |p x - ρ x| := by ring
    have hu_int_p : Integrable (fun x ↦ ‖gradient u x‖ ^ 2 * p x) volume :=
      ((hu_grad_smooth.continuous.norm.pow 2).mul hp_cont).integrable_of_hasCompactSupport
        (hasCompactSupport_norm_sq hu_grad_cs).mul_right
    have hleft_int : Integrable (fun x ↦ ⟪gradient fR x, gradient u x⟫ * (p x - ρ x)) volume := by
      obtain ⟨C0, hC0⟩ :=
        (hgrad_fR_cont.inner hu_grad_smooth.continuous).bounded_above_of_compact_support
          (hasCompactSupport_inner_left hgrad_fR_cs)
      refine (hL1_pr.const_mul C0).mono'
        (((hgrad_fR_cont.inner hu_grad_smooth.continuous).measurable.mul
          (hp_cont.measurable.sub hρm)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC0 x) (abs_nonneg _)
    have hpt : ∀ x, ⟪gradient fR x, gradient u x⟫ * (p x - ρ x) ≤
        (1 / α) * (‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
          (α / 4) * (‖gradient u x‖ ^ 2 * p x) := fun x ↦ by
      have h1 : ⟪gradient fR x, gradient u x⟫ * (p x - ρ x) ≤
          ‖gradient fR x‖ * ‖gradient u x‖ * |p x - ρ x| := by
        calc ⟪gradient fR x, gradient u x⟫ * (p x - ρ x)
            ≤ |⟪gradient fR x, gradient u x⟫ * (p x - ρ x)| := le_abs_self _
          _ = |⟪gradient fR x, gradient u x⟫| * |p x - ρ x| := abs_mul _ _
          _ ≤ (‖gradient fR x‖ * ‖gradient u x‖) * |p x - ρ x| :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
      have hy := young_ineq (div_pos one_pos hα)
        (‖gradient fR x‖ * |p x - ρ x| / Real.sqrt (p x))
        (‖gradient u x‖ * Real.sqrt (p x))
      have hinv : (4 * (1 / α))⁻¹ = α / 4 := by field_simp [hα.ne']
      have hab : (‖gradient fR x‖ * |p x - ρ x| / Real.sqrt (p x)) *
          (‖gradient u x‖ * Real.sqrt (p x)) =
          ‖gradient fR x‖ * ‖gradient u x‖ * |p x - ρ x| := by
        field_simp [(Real.sqrt_pos.mpr (hp_pos x)).ne']
      have ha2 : (‖gradient fR x‖ * |p x - ρ x| / Real.sqrt (p x)) ^ 2 =
          ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x) := by
        rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (hp_pos x).le]; ring
      have hb2 : (‖gradient u x‖ * Real.sqrt (p x)) ^ 2 = ‖gradient u x‖ ^ 2 * p x := by
        rw [mul_pow, Real.sq_sqrt (hp_pos x).le]
      rw [hinv, hab, ha2, hb2] at hy
      linarith
    have hr1 : Integrable
        (fun x ↦ (1 / α) * (‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x))) volume :=
      hrat_int.const_mul (1 / α)
    have hr2 : Integrable (fun x ↦ (α / 4) * (‖gradient u x‖ ^ 2 * p x)) volume :=
      hu_int_p.const_mul (α / 4)
    have hright_int : Integrable
        (fun x ↦ (1 / α) * (‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
          (α / 4) * (‖gradient u x‖ ^ 2 * p x)) volume := hr1.add hr2
    have h1 := integral_mono hleft_int hright_int hpt
    rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul] at h1
    have hconv : ∫ x, ‖gradient u x‖ ^ 2 * p x = ∫ x, ‖gradient u x‖ ^ 2 ∂ν := by
      rw [integral_withDensity_ofReal_eq hp_cont.measurable hp_nn]
      congr 1; ext x; ring
    rw [hconv] at h1
    exact h1
  have htermA_split : ∫ x, ⟪gradient fR x, gradient u x⟫ ∂ν =
      (∫ x, ⟪gradient f x, gradient u x⟫ ∂μ) +
        (∫ x, ⟪gradient fR x - gradient f x, gradient u x⟫ ∂μ) +
        ∫ x, ⟪gradient fR x, gradient u x⟫ * (p x - ρ x) := by
    have hsum_μ : (∫ x, ⟪gradient f x, gradient u x⟫ ∂μ) +
        (∫ x, ⟪gradient fR x - gradient f x, gradient u x⟫ ∂μ) =
        ∫ x, ⟪gradient fR x, gradient u x⟫ ∂μ := by
      rw [← integral_add (memLp_integrable_inner hgrad2 hu_lp)
        (memLp_integrable_inner hdiff_lp hu_lp)]
      congr 1; ext x; rw [inner_sub_left]; ring
    rw [hsum_μ, integral_withDensity_ofReal_eq hp_cont.measurable hp_nn,
      hμρ, integral_withDensity_ofReal_eq hρm hρnn]
    have hp_ip : Integrable (fun x ↦ p x * ⟪gradient fR x, gradient u x⟫) volume :=
      (hp_cont.mul (hgrad_fR_cont.inner hu_grad_smooth.continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_inner_right hu_grad_cs).mul_left
    have hρ_ip : Integrable (fun x ↦ ρ x * ⟪gradient fR x, gradient u x⟫) volume := by
      have h1 : Integrable (fun x ↦ ⟪gradient fR x, gradient u x⟫) μ :=
        (hgrad_fR_cont.inner hu_grad_smooth.continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_inner_right hu_grad_cs)
      rwa [hμρ, integrable_withDensity_iff_mul hρm hρnn] at h1
    have hsub : ∫ x, ⟪gradient fR x, gradient u x⟫ * (p x - ρ x) =
        (∫ x, p x * ⟪gradient fR x, gradient u x⟫) -
          ∫ x, ρ x * ⟪gradient fR x, gradient u x⟫ := by
      rw [← integral_sub hp_ip hρ_ip]; congr 1; ext x; ring
    linarith
  linarith

private lemma master_termB_bound
    {μ : Measure E} [IsProbabilityMeasure μ]
    {ρ : E → ℝ} (hρm : Measurable ρ) (hρnn : ∀ x, 0 ≤ ρ x)
    (hμρ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hp_int : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {η : ℝ} (hη : 0 ≤ η) (hρ_le : ∀ x, ρ x ≤ (1 + η) * Real.exp (-V x))
    {K : Set E} (hK_meas : MeasurableSet K)
    {CK : ℝ} (hCK : 0 < CK) (hK_half : (1 / 2 : ℝ) ≤ μ.real K)
    (hpoinc : ∀ w : E → ℝ, ContDiff ℝ 1 w → HasCompactSupport w →
      ∫ x in K, (w x - (μ.real K)⁻¹ * ∫ y in K, w y ∂μ) ^ 2 ∂μ ≤
        CK * ∫ x, ‖gradient w x‖ ^ 2 ∂μ)
    {f : E → ℝ} (hf2 : MemLp f 2 μ)
    {fR : E → ℝ} (hfR : ContDiff ℝ 1 fR) (hfRc : HasCompactSupport fR)
    {α : ℝ} (hα : 0 < α)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    let p : E → ℝ := fun x ↦ Real.exp (-V x)
    let ν : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let q : ℝ := 1 + η
    let ft : E → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
    let w : E → ℝ := fun x ↦ α * u x
    ∫ x, fR x * w x ∂ν ≤
      2 * (∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
      2 * q * (∫ x, (fR x - ft x) ^ 2 ∂μ) +
      (α * q * CK / 2) * (∫ x, ft x ^ 2 ∂μ) +
      (1 / 2 : ℝ) * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) +
      6 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) +
      (1 / 2 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by
  intro p ν q ft w
  have hq_ge1 : 1 ≤ q := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hp_cont : Continuous p := Real.continuous_exp.comp hV.continuous.neg
  have hp_pos : ∀ x, 0 < p x := fun _ ↦ Real.exp_pos _
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  have hu_grad_smooth : ContDiff ℝ ∞ (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by simp))
  have hu_grad_cs : HasCompactSupport (gradient u) :=
    (huc.fderiv ℝ).comp_left (map_zero _)
  have hw_smooth : ContDiff ℝ 1 w := contDiff_const.mul (hu.of_le (by simp))
  have hw_cs : HasCompactSupport w := huc.mul_left
  have hw_grad : ∀ x, gradient w x = α • gradient u x := fun x ↦ by
    rw [gradient, ((hu.differentiable (by simp) x).hasFDerivAt.const_mul α).fderiv,
      map_smul, gradient]
  have hft2 : MemLp ft 2 μ := hf2.sub (memLp_const _)
  have hft_int : Integrable ft μ := hft2.integrable one_le_two
  have hft_mean0 : ∫ x, ft x ∂μ = 0 := by
    rw [integral_sub (hf2.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hfR_lp : MemLp fR 2 μ := by
    obtain ⟨C0, hC0⟩ := hfR.continuous.bounded_above_of_compact_support hfRc
    exact MemLp.of_bound hfR.continuous.aestronglyMeasurable C0 (ae_of_all _ hC0)
  have hw_lp : MemLp w 2 μ := by
    obtain ⟨C0, hC0⟩ := hw_smooth.continuous.bounded_above_of_compact_support hw_cs
    exact MemLp.of_bound hw_smooth.continuous.aestronglyMeasurable C0 (ae_of_all _ hC0)
  have htermB1 : ∫ x, fR x * w x * (p x - ρ x) ≤
      2 * (∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
        (1 / 8 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by
    have hrat_le : ∀ x, (p x - ρ x) ^ 2 / p x ≤ q * |p x - ρ x| := fun x ↦
      sq_sub_div_le_mul_abs (hp_pos x) (hρnn x) hq_ge1 (hρ_le x)
    have hL1_pr : Integrable (fun x ↦ |p x - ρ x|) volume := by
      have hρ_int : Integrable ρ volume := by
        have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const 1
        rw [hμρ, integrable_withDensity_iff_mul hρm hρnn] at h1
        simpa using h1
      exact (hp_int.sub hρ_int).abs
    have hrat_int : Integrable (fun x ↦ fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) volume := by
      have hcont : Continuous (fun x ↦ fR x ^ 2) := hfR.continuous.pow 2
      obtain ⟨C0, hC0⟩ := hcont.bounded_above_of_compact_support (hasCompactSupport_sq hfRc)
      refine (hL1_pr.const_mul (C0 * q)).mono'
        ((hcont.measurable.mul
          (((hp_cont.measurable.sub hρm).pow_const 2).div
            hp_cont.measurable)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hp_pos x).le))]
      have h1 : fR x ^ 2 ≤ C0 := by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hC0 x
      calc fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)
          ≤ C0 * (q * |p x - ρ x|) :=
            mul_le_mul h1 (hrat_le x) (div_nonneg (sq_nonneg _) (hp_pos x).le)
              (le_trans (sq_nonneg _) h1)
        _ = C0 * q * |p x - ρ x| := by ring
    have hw_int_p : Integrable (fun x ↦ w x ^ 2 * p x) volume :=
      ((hw_smooth.continuous.pow 2).mul hp_cont).integrable_of_hasCompactSupport
        (hasCompactSupport_sq hw_cs).mul_right
    have hleft_int : Integrable (fun x ↦ fR x * w x * (p x - ρ x)) volume := by
      obtain ⟨C0, hC0⟩ := (hfR.continuous.mul hw_smooth.continuous).bounded_above_of_compact_support
        hfRc.mul_right
      refine (hL1_pr.const_mul C0).mono'
        (((hfR.continuous.mul hw_smooth.continuous).measurable.mul
          (hp_cont.measurable.sub hρm)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC0 x) (abs_nonneg _)
    have hpt : ∀ x, fR x * w x * (p x - ρ x) ≤
        2 * (fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) + (1 / 8 : ℝ) * (w x ^ 2 * p x) := fun x ↦ by
      have hy := young_ineq (by norm_num : (0 : ℝ) < 2)
        (fR x * (p x - ρ x) / Real.sqrt (p x)) (w x * Real.sqrt (p x))
      have hps : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt (hp_pos x).le
      have hps_ne : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos x)).ne'
      have hcross : (fR x * (p x - ρ x) / Real.sqrt (p x)) * (w x * Real.sqrt (p x)) =
          fR x * w x * (p x - ρ x) := by field_simp [hps_ne]
      have ha2 : (fR x * (p x - ρ x) / Real.sqrt (p x)) ^ 2 =
          fR x ^ 2 * ((p x - ρ x) ^ 2 / p x) := by
        rw [div_pow, mul_pow, hps]; ring
      have hb2 : (w x * Real.sqrt (p x)) ^ 2 = w x ^ 2 * p x := by
        rw [mul_pow, hps]
      have hinv : (4 * (2 : ℝ))⁻¹ = 1 / 8 := by norm_num
      rw [hcross, ha2, hb2, hinv] at hy
      exact hy
    have hr1 : Integrable (fun x ↦ 2 * (fR x ^ 2 * ((p x - ρ x) ^ 2 / p x))) volume :=
      hrat_int.const_mul 2
    have hr2 : Integrable (fun x ↦ (1 / 8 : ℝ) * (w x ^ 2 * p x)) volume :=
      hw_int_p.const_mul (1 / 8)
    have hright_int : Integrable
        (fun x ↦ 2 * (fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
          (1 / 8 : ℝ) * (w x ^ 2 * p x)) volume := hr1.add hr2
    have h1 := integral_mono hleft_int hright_int hpt
    rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul] at h1
    have hconv : ∫ x, w x ^ 2 * p x = ∫ x, w x ^ 2 ∂ν := by
      rw [integral_withDensity_ofReal_eq hp_cont.measurable hp_nn]
      congr 1; ext x; ring
    linarith
  have htermB2 : ∫ x, (fR x - ft x) * w x ∂μ ≤
      2 * q * (∫ x, (fR x - ft x) ^ 2 ∂μ) + (1 / 8 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by
    have hdiff_lp : MemLp (fun x ↦ fR x - ft x) 2 μ := hfR_lp.sub hft2
    have hpt : ∀ x, (fR x - ft x) * w x ≤
        2 * q * (fR x - ft x) ^ 2 + (1 / (8 * q)) * w x ^ 2 := fun x ↦ by
      have hy := young_ineq (by positivity : 0 < 2 * q) (fR x - ft x) (w x)
      have hinv : (4 * (2 * q))⁻¹ = 1 / (8 * q) := by field_simp [hq_pos.ne']; ring
      rwa [hinv] at hy
    have hl : Integrable (fun x ↦ (fR x - ft x) * w x) μ := hdiff_lp.integrable_mul hw_lp
    have hr1 : Integrable (fun x ↦ 2 * q * (fR x - ft x) ^ 2) μ :=
      hdiff_lp.integrable_sq.const_mul (2 * q)
    have hr2 : Integrable (fun x ↦ (1 / (8 * q)) * w x ^ 2) μ :=
      hw_lp.integrable_sq.const_mul (1 / (8 * q))
    have hright : Integrable
        (fun x ↦ 2 * q * (fR x - ft x) ^ 2 + (1 / (8 * q)) * w x ^ 2) μ := hr1.add hr2
    have h1 := integral_mono hl hright hpt
    rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul] at h1
    have hw_le : ∫ x, w x ^ 2 ∂μ ≤ q * ∫ x, w x ^ 2 ∂ν := by
      rw [hμρ]
      exact integral_mul_le_of_density_le hρm hρnn hp_cont hp_pos hρ_le
        (hw_smooth.continuous.pow 2) (hasCompactSupport_sq hw_cs) (fun _ ↦ sq_nonneg _)
    have hmul : (1 / (8 * q)) * (∫ x, w x ^ 2 ∂μ) ≤ (1 / 8 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by
      calc (1 / (8 * q)) * (∫ x, w x ^ 2 ∂μ)
          ≤ (1 / (8 * q)) * (q * ∫ x, w x ^ 2 ∂ν) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ = (1 / 8 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by field_simp [hq_pos.ne']
    linarith
  have htermB3 : ∫ x, ft x * w x ∂μ ≤
      (α * q * CK / 2) * (∫ x, ft x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) +
        6 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) +
        (1 / 4 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by
    set wbar : ℝ := (μ.real K)⁻¹ * ∫ y in K, w y ∂μ
    have hK_pos : 0 < μ.real K := by linarith
    have hftw : Integrable (fun x ↦ ft x * w x) μ := hft2.integrable_mul hw_lp
    have hsplit_K : ∫ x, ft x * w x ∂μ =
        (∫ x in K, ft x * (w x - wbar) ∂μ) + wbar * (∫ x in K, ft x ∂μ) +
          ∫ x in Kᶜ, ft x * w x ∂μ := by
      have h1 := (integral_add_compl hK_meas hftw).symm
      rw [h1]
      have h2 : ∫ x in K, ft x * w x ∂μ =
          (∫ x in K, ft x * (w x - wbar) ∂μ) + wbar * (∫ x in K, ft x ∂μ) := by
        have hsub : (fun x ↦ ft x * w x) = fun x ↦ ft x * (w x - wbar) + wbar * ft x := by
          ext x; ring
        have hs1 : IntegrableOn (fun x ↦ ft x * (w x - wbar)) K μ :=
          (hft2.integrable_mul (hw_lp.sub (memLp_const wbar))).integrableOn
        have hs2 : IntegrableOn (fun x ↦ wbar * ft x) K μ :=
          (hft_int.const_mul wbar).integrableOn
        rw [hsub, integral_add hs1 hs2, integral_const_mul]
      linarith
    have h3a : ∫ x in K, ft x * (w x - wbar) ∂μ ≤
        (α * q * CK / 2) * (∫ x, ft x ^ 2 ∂μ) +
          (1 / 2 : ℝ) * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) := by
      set s : ℝ := α * q * CK / 2
      have hs_pos : 0 < s := by positivity
      have hpt : ∀ x, ft x * (w x - wbar) ≤
          s * ft x ^ 2 + (4 * s)⁻¹ * (w x - wbar) ^ 2 := fun x ↦
        young_ineq hs_pos (ft x) (w x - wbar)
      have hl : IntegrableOn (fun x ↦ ft x * (w x - wbar)) K μ :=
        (hft2.integrable_mul (hw_lp.sub (memLp_const wbar))).integrableOn
      have hr1 : IntegrableOn (fun x ↦ s * ft x ^ 2) K μ :=
        (hft2.integrable_sq.const_mul s).integrableOn
      have hr2 : IntegrableOn (fun x ↦ (4 * s)⁻¹ * (w x - wbar) ^ 2) K μ :=
        (((hw_lp.sub (memLp_const wbar)).integrable_sq).const_mul (4 * s)⁻¹).integrableOn
      have hright : IntegrableOn
          (fun x ↦ s * ft x ^ 2 + (4 * s)⁻¹ * (w x - wbar) ^ 2) K μ := hr1.add hr2
      have h1 := setIntegral_mono_on hl hright hK_meas fun x _ ↦ hpt x
      rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul] at h1
      have hft_K_le : ∫ x in K, ft x ^ 2 ∂μ ≤ ∫ x, ft x ^ 2 ∂μ :=
        setIntegral_le_integral hft2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hpoinc_w := hpoinc w hw_smooth hw_cs
      have hgrad_w_eq : ∫ x, ‖gradient w x‖ ^ 2 ∂μ = α ^ 2 * ∫ x, ‖gradient u x‖ ^ 2 ∂μ := by
        have heq : (fun x ↦ ‖gradient w x‖ ^ 2) = fun x ↦ α ^ 2 * ‖gradient u x‖ ^ 2 := by
          ext x; rw [hw_grad x, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
        rw [heq, integral_const_mul]
      have hdir_le : ∫ x, ‖gradient u x‖ ^ 2 ∂μ ≤ q * ∫ x, ‖gradient u x‖ ^ 2 ∂ν := by
        rw [hμρ]
        exact integral_mul_le_of_density_le hρm hρnn hp_cont hp_pos hρ_le
          (hu_grad_smooth.continuous.norm.pow 2) (hasCompactSupport_norm_sq hu_grad_cs)
          (fun _ ↦ sq_nonneg _)
      have h2 : (4 * s)⁻¹ * ∫ x in K, (w x - wbar) ^ 2 ∂μ ≤
          (1 / 2 : ℝ) * α * ∫ x, ‖gradient u x‖ ^ 2 ∂ν := by
        calc (4 * s)⁻¹ * ∫ x in K, (w x - wbar) ^ 2 ∂μ
            ≤ (4 * s)⁻¹ * (CK * (α ^ 2 * (q * ∫ x, ‖gradient u x‖ ^ 2 ∂ν))) := by
              refine mul_le_mul_of_nonneg_left (hpoinc_w.trans ?_) (by positivity)
              rw [hgrad_w_eq]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdir_le (sq_nonneg α)) hCK.le
          _ = (1 / 2 : ℝ) * α * ∫ x, ‖gradient u x‖ ^ 2 ∂ν := by
              dsimp [s]; field_simp [hα.ne', hq_pos.ne', hCK.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hft_K_le hs_pos.le]
    have h3b : ∫ x in Kᶜ, ft x * w x ∂μ ≤
        2 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) + (1 / 8 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by
      have hpt : ∀ x, ft x * w x ≤ 2 * q * ft x ^ 2 + (1 / (8 * q)) * w x ^ 2 := fun x ↦ by
        have hy := young_ineq (by positivity : 0 < 2 * q) (ft x) (w x)
        have hinv : (4 * (2 * q))⁻¹ = 1 / (8 * q) := by field_simp [hq_pos.ne']; ring
        rwa [hinv] at hy
      have hr1 : IntegrableOn (fun x ↦ 2 * q * ft x ^ 2) Kᶜ μ :=
        (hft2.integrable_sq.const_mul (2 * q)).integrableOn
      have hr2 : IntegrableOn (fun x ↦ (1 / (8 * q)) * w x ^ 2) Kᶜ μ :=
        (hw_lp.integrable_sq.const_mul (1 / (8 * q))).integrableOn
      have hright : IntegrableOn
          (fun x ↦ 2 * q * ft x ^ 2 + (1 / (8 * q)) * w x ^ 2) Kᶜ μ := hr1.add hr2
      have h1 := setIntegral_mono_on hftw.integrableOn hright hK_meas.compl fun x _ ↦ hpt x
      rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul] at h1
      have hw_Kc_le : ∫ x in Kᶜ, w x ^ 2 ∂μ ≤ q * ∫ x, w x ^ 2 ∂ν := by
        refine (setIntegral_le_integral hw_lp.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _)).trans ?_
        rw [hμρ]
        exact integral_mul_le_of_density_le hρm hρnn hp_cont hp_pos hρ_le
          (hw_smooth.continuous.pow 2) (hasCompactSupport_sq hw_cs) (fun _ ↦ sq_nonneg _)
      have hmul : (1 / (8 * q)) * ∫ x in Kᶜ, w x ^ 2 ∂μ ≤ (1 / 8 : ℝ) * ∫ x, w x ^ 2 ∂ν := by
        calc (1 / (8 * q)) * ∫ x in Kᶜ, w x ^ 2 ∂μ
            ≤ (1 / (8 * q)) * (q * ∫ x, w x ^ 2 ∂ν) :=
              mul_le_mul_of_nonneg_left hw_Kc_le (by positivity)
          _ = (1 / 8 : ℝ) * ∫ x, w x ^ 2 ∂ν := by field_simp [hq_pos.ne']
      linarith
    have h3c : wbar * (∫ x in K, ft x ∂μ) ≤
        4 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) + (1 / 8 : ℝ) * (∫ x, w x ^ 2 ∂ν) := by
      have hmean_split : ∫ x in K, ft x ∂μ = -(∫ x in Kᶜ, ft x ∂μ) := by
        have h1 := integral_add_compl hK_meas hft_int
        linarith
      have hft_Kc_sq : (∫ x in Kᶜ, ft x ∂μ) ^ 2 ≤ ∫ x in Kᶜ, ft x ^ 2 ∂μ :=
        sq_setIntegral_le_setIntegral_sq hK_meas.compl hft2
      have hwbar_sq : wbar ^ 2 ≤ 2 * q * ∫ x, w x ^ 2 ∂ν := by
        have hnonneg : 0 ≤ ∫ x in K, (w x ^ 2 - 2 * wbar * w x + wbar ^ 2) ∂μ :=
          setIntegral_nonneg hK_meas fun x _ ↦ by
            have : w x ^ 2 - 2 * wbar * w x + wbar ^ 2 = (w x - wbar) ^ 2 := by ring
            rw [this]; exact sq_nonneg _
        have hmul_w : IntegrableOn (fun x ↦ 2 * wbar * w x) K μ :=
          ((hw_lp.integrable one_le_two).const_mul (2 * wbar)).integrableOn
        have hsub_w : IntegrableOn (fun x ↦ w x ^ 2 - 2 * wbar * w x) K μ :=
          hw_lp.integrable_sq.integrableOn.sub hmul_w
        have hexp : ∫ x in K, (w x ^ 2 - 2 * wbar * w x + wbar ^ 2) ∂μ =
            (∫ x in K, w x ^ 2 ∂μ) - 2 * wbar * (∫ x in K, w x ∂μ) + μ.real K * wbar ^ 2 := by
          rw [integral_add hsub_w (integrable_const (wbar ^ 2)).integrableOn,
            integral_sub hw_lp.integrable_sq.integrableOn hmul_w,
            integral_const_mul, setIntegral_const, smul_eq_mul]
        have hmw : μ.real K * wbar = ∫ x in K, w x ∂μ := by
          dsimp [wbar]; field_simp [hK_pos.ne']
        rw [← hmw] at hexp
        have h1 : μ.real K * wbar ^ 2 ≤ ∫ x in K, w x ^ 2 ∂μ := by nlinarith
        have h2 : (1 / 2 : ℝ) * wbar ^ 2 ≤ ∫ x, w x ^ 2 ∂μ :=
          (mul_le_mul_of_nonneg_right hK_half (sq_nonneg wbar)).trans
            (h1.trans (setIntegral_le_integral hw_lp.integrable_sq
              (ae_of_all _ fun _ ↦ sq_nonneg _)))
        have hw_le : ∫ x, w x ^ 2 ∂μ ≤ q * ∫ x, w x ^ 2 ∂ν := by
          rw [hμρ]
          exact integral_mul_le_of_density_le hρm hρnn hp_cont hp_pos hρ_le
            (hw_smooth.continuous.pow 2) (hasCompactSupport_sq hw_cs) (fun _ ↦ sq_nonneg _)
        linarith
      have hamgm : wbar * (-(∫ x in Kᶜ, ft x ∂μ)) ≤
          4 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) + (1 / (16 * q)) * wbar ^ 2 := by
        have hy := young_ineq (by positivity : 0 < 4 * q) (-(∫ x in Kᶜ, ft x ∂μ)) wbar
        have hinv : (4 * (4 * q))⁻¹ = 1 / (16 * q) := by field_simp [hq_pos.ne']; ring
        rw [hinv, neg_sq, mul_comm] at hy
        nlinarith [mul_le_mul_of_nonneg_left hft_Kc_sq (by positivity : 0 ≤ 4 * q)]
      rw [hmean_split]
      have hmul : (1 / (16 * q)) * wbar ^ 2 ≤ (1 / 8 : ℝ) * ∫ x, w x ^ 2 ∂ν := by
        calc (1 / (16 * q)) * wbar ^ 2
            ≤ (1 / (16 * q)) * (2 * q * ∫ x, w x ^ 2 ∂ν) :=
              mul_le_mul_of_nonneg_left hwbar_sq (by positivity)
          _ = (1 / 8 : ℝ) * ∫ x, w x ^ 2 ∂ν := by field_simp [hq_pos.ne']; ring
      linarith
    linarith
  have htermB_split : ∫ x, fR x * w x ∂ν =
      (∫ x, fR x * w x * (p x - ρ x)) +
        (∫ x, (fR x - ft x) * w x ∂μ) +
        ∫ x, ft x * w x ∂μ := by
    have h1 : Integrable (fun x ↦ (fR x - ft x) * w x) μ :=
      (hfR_lp.sub hft2).integrable_mul hw_lp
    have h2 : Integrable (fun x ↦ ft x * w x) μ := hft2.integrable_mul hw_lp
    have hsum_μ : (∫ x, (fR x - ft x) * w x ∂μ) + (∫ x, ft x * w x ∂μ) =
        ∫ x, fR x * w x ∂μ := by
      rw [← integral_add h1 h2]
      congr 1; ext x; ring
    rw [add_assoc, hsum_μ, integral_withDensity_ofReal_eq hp_cont.measurable hp_nn,
      hμρ, integral_withDensity_ofReal_eq hρm hρnn]
    have hp_fw : Integrable (fun x ↦ p x * (fR x * w x)) volume :=
      (hp_cont.mul (hfR.continuous.mul hw_smooth.continuous)).integrable_of_hasCompactSupport
        hfRc.mul_right.mul_left
    have hρ_fw : Integrable (fun x ↦ ρ x * (fR x * w x)) volume := by
      have h1 : Integrable (fun x ↦ fR x * w x) μ :=
        (hfR.continuous.mul hw_smooth.continuous).integrable_of_hasCompactSupport hfRc.mul_right
      rwa [hμρ, integrable_withDensity_iff_mul hρm hρnn] at h1
    have hsub : ∫ x, fR x * w x * (p x - ρ x) =
        (∫ x, p x * (fR x * w x)) - ∫ x, ρ x * (fR x * w x) := by
      rw [← integral_sub hp_fw hρ_fw]; congr 1; ext x; ring
    linarith
  linarith

private lemma master_weighted_estimate
    {μ : Measure E} [IsProbabilityMeasure μ]
    {ρ : E → ℝ} (hρm : Measurable ρ) (hρnn : ∀ x, 0 ≤ ρ x)
    (hμρ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {V : E → ℝ} (hV : ContDiff ℝ ∞ V) (hV_conv : ConvexOn ℝ Set.univ V)
    (hp_int : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {η : ℝ} (hη : 0 ≤ η) (hρ_le : ∀ x, ρ x ≤ (1 + η) * Real.exp (-V x))
    {K : Set E} (hK_meas : MeasurableSet K)
    {CK : ℝ} (hCK : 0 < CK) (hK_half : (1 / 2 : ℝ) ≤ μ.real K)
    (hpoinc : ∀ w : E → ℝ, ContDiff ℝ 1 w → HasCompactSupport w →
      ∫ x in K, (w x - (μ.real K)⁻¹ * ∫ y in K, w y ∂μ) ^ 2 ∂μ ≤
        CK * ∫ x, ‖gradient w x‖ ^ 2 ∂μ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hf2 : MemLp f 2 μ) (hgrad2 : MemLp (gradient f) 2 μ)
    (hH_fin : ∀ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫) ≠ ⊤)
    {fR : E → ℝ} (hfR : ContDiff ℝ 1 fR) (hfRc : HasCompactSupport fR)
    {α : ℝ} (hα : 0 < α)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    let p : E → ℝ := fun x ↦ Real.exp (-V x)
    let ν : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let q : ℝ := 1 + η
    let ft : E → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
    let H : ℝ := ∑ i, (hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫)).toReal
    (∫ x, fR x ^ 2 ∂ν) - (∫ x, (-weightedGen V u x + α * u x - fR x) ^ 2 ∂ν) ≤
      q * H +
      (2 * q / α) * (∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ) +
      (2 / α) * (∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
      4 * (∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
      4 * q * (∫ x, (fR x - ft x) ^ 2 ∂μ) +
      (α * q * CK) * (∫ x, ft x ^ 2 ∂μ) +
      12 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) := by
  intro p ν q ft H
  have hp_cont : Continuous p := Real.continuous_exp.comp hV.continuous.neg
  have hp_pos : ∀ x, 0 < p x := fun _ ↦ Real.exp_pos _
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  set g : E → ℝ := fun x ↦ -weightedGen V u x + α * u x
  set w : E → ℝ := fun x ↦ α * u x
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hV2 : ContDiff ℝ 2 V := hV.of_le (by simp)
  have hu_grad_smooth : ContDiff ℝ ∞ (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by simp))
  have hu_grad_cs : HasCompactSupport (gradient u) :=
    (huc.fderiv ℝ).comp_left (map_zero _)
  have hg_cont : Continuous g := by
    have hV_grad_cont : Continuous (gradient V) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hV2.continuous_fderiv (by norm_num))
    have hlap_cont : Continuous (laplacian u) := hu2.continuous_laplacian
    exact (hlap_cont.sub (hV_grad_cont.inner hu_grad_smooth.continuous)).neg.add
      (continuous_const.mul hu.continuous)
  have hg_cs : HasCompactSupport g := by
    have hL_cs : HasCompactSupport (weightedGen V u) :=
      huc.laplacian.sub (hasCompactSupport_inner_right hu_grad_cs)
    exact hL_cs.neg.add huc.mul_left
  have hw_smooth : ContDiff ℝ 1 w := contDiff_const.mul (hu.of_le (by simp))
  have hint_ν : ∀ {φ : E → ℝ}, Continuous φ → HasCompactSupport φ → Integrable φ ν :=
    fun {φ} hφc hφcs ↦ (integrable_withDensity_iff_mul hp_cont.measurable hp_nn).mpr
      ((hp_cont.mul hφc).integrable_of_hasCompactSupport hφcs.mul_left)
  have hquad_id : (1 / 2 : ℝ) * (∫ x, fR x ^ 2 ∂ν) - (1 / 2 : ℝ) * (∫ x, (g x - fR x) ^ 2 ∂ν) =
      (∫ x, fR x * g x ∂ν) - (1 / 2 : ℝ) * (∫ x, g x ^ 2 ∂ν) := by
    have h1 : Integrable (fun x ↦ fR x ^ 2) ν :=
      hint_ν (hfR.continuous.pow 2) (hasCompactSupport_sq hfRc)
    have h2 : Integrable (fun x ↦ g x ^ 2) ν :=
      hint_ν (hg_cont.pow 2) (hasCompactSupport_sq hg_cs)
    have h3 : Integrable (fun x ↦ fR x * g x) ν :=
      hint_ν (hfR.continuous.mul hg_cont) hfRc.mul_right
    have h3' : Integrable (fun x ↦ 2 * (fR x * g x)) ν := h3.const_mul 2
    have hsub : Integrable (fun x ↦ g x ^ 2 - 2 * (fR x * g x)) ν := h2.sub h3'
    have hexp : (fun x ↦ (g x - fR x) ^ 2) = fun x ↦ g x ^ 2 - 2 * (fR x * g x) + fR x ^ 2 := by
      ext x; ring
    rw [hexp, integral_add hsub h1, integral_sub h2 h3', integral_const_mul]
    ring
  have hboch_raw := bochner_shifted_weightedGen_ge hV hV_conv α b hu huc
  have hboch :
      (∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 ∂ν) +
        2 * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) +
        ∫ x, w x ^ 2 ∂ν ≤
      ∫ x, g x ^ 2 ∂ν := by
    have hconv : ∀ φ : E → ℝ, ∫ x, φ x * Real.exp (-V x) = ∫ x, φ x ∂ν := fun φ ↦ by
      rw [integral_withDensity_ofReal_eq hp_cont.measurable hp_nn]
      congr 1; ext x; dsimp [p]; ring
    have hw_sq : α ^ 2 * ∫ x, u x ^ 2 ∂ν = ∫ x, w x ^ 2 ∂ν := by
      rw [← integral_const_mul]
      congr 1; ext x; dsimp [w]; ring
    simpa only [hconv, hw_sq, g] using hboch_raw
  have hibp : ∫ x, fR x * g x ∂ν =
      (∫ x, ⟪gradient fR x, gradient u x⟫ ∂ν) + ∫ x, fR x * w x ∂ν := by
    have h1 : Integrable (fun x ↦ fR x * (-weightedGen V u x)) ν :=
      hint_ν (hfR.continuous.mul (by
        have : (fun x ↦ -weightedGen V u x) = fun x ↦ g x - α * u x := by ext x; dsimp [g]; ring
        rw [this]; exact hg_cont.sub (continuous_const.mul hu.continuous))) hfRc.mul_right
    have h2 : Integrable (fun x ↦ fR x * w x) ν :=
      hint_ν (hfR.continuous.mul hw_smooth.continuous) hfRc.mul_right
    have hsplit : (fun x ↦ fR x * g x) =
        fun x ↦ fR x * (-weightedGen V u x) + fR x * w x := by ext x; dsimp [g, w]; ring
    rw [hsplit, integral_add h1 h2]
    congr 1
    rw [integral_withDensity_ofReal_eq hp_cont.measurable hp_nn,
      integral_withDensity_ofReal_eq hp_cont.measurable hp_nn]
    have h1' : (fun x ↦ p x * (fR x * -weightedGen V u x)) =
        fun x ↦ fR x * -weightedGen V u x * Real.exp (-V x) := by ext x; dsimp [p]; ring
    have h2' : (fun x ↦ p x * ⟪gradient fR x, gradient u x⟫) =
        fun x ↦ ⟪gradient fR x, gradient u x⟫ * Real.exp (-V x) := by ext x; dsimp [p]; ring
    rw [h1', h2']
    exact integral_mul_neg_weightedGen hV2 hu2 huc hfR
  have hA := master_termA_bound hρm hρnn hμρ hV hp_int hη hρ_le b hf hgrad2 hH_fin
    hfR hfRc hα hu huc
  have hB := master_termB_bound hρm hρnn hμρ hV hp_int hη hρ_le hK_meas hCK hK_half hpoinc
    hf2 hfR hfRc hα hu huc
  have hstep := sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))) hboch
  have hLHS : (∫ x, fR x ^ 2 ∂ν) - (∫ x, (g x - fR x) ^ 2 ∂ν) =
      2 * (∫ x, ⟪gradient fR x, gradient u x⟫ ∂ν) + 2 * (∫ x, fR x * w x ∂ν) -
        (∫ x, g x ^ 2 ∂ν) := by linarith [hquad_id, hibp]
  have hRHS : 2 * ((1 / 2 : ℝ) * q * H +
        (1 / 2 : ℝ) * (∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 ∂ν) +
        (q / α) * (∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ) +
        (1 / α) * (∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
        (1 / 2 : ℝ) * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν)) +
      2 * (2 * (∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
        2 * q * (∫ x, (fR x - ft x) ^ 2 ∂μ) +
        (α * q * CK / 2) * (∫ x, ft x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) +
        6 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ x, w x ^ 2 ∂ν)) -
      ((∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 ∂ν) +
        2 * α * (∫ x, ‖gradient u x‖ ^ 2 ∂ν) +
        ∫ x, w x ^ 2 ∂ν) =
      q * H +
      (2 * q / α) * (∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ) +
      (2 / α) * (∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
      4 * (∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) +
      4 * q * (∫ x, (fR x - ft x) ^ 2 ∂μ) +
      (α * q * CK) * (∫ x, ft x ^ 2 ∂μ) +
      12 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) := by ring
  dsimp only [p, ν, q, ft, H, g, w] at hLHS hRHS hstep ⊢
  rw [hLHS, ← hRHS]
  exact hstep

/-! ### 4. Main Theorem: Log-Concave $H^{-1}$ Variance Inequality -/

/-- **Klartag / Barthe–Klartag log-concave $H^{-1}$ variance inequality** (proved under standard
Lean axioms): for every log-concave probability measure $\mu$ on a finite-dimensional real inner
product space $E$, every orthonormal basis $(b_i)$ of $E$, and every $C^1$ function
$f \in L^2(\mu)$ with $\nabla f \in L^2(\mu; E)$,
$$\mathrm{Var}_\mu(f) \le \sum_i \|\langle \nabla f, b_i\rangle\|_{H^{-1}(\mu)}^2.$$ -/
theorem logConcave_variance_le_sum_hMinusOneNormSq
    (μ : Measure E) (hlc : IsLogConcaveMeasure μ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hf2 : MemLp f 2 μ) (hgrad2 : MemLp (gradient f) 2 μ) :
    ENNReal.ofReal (variance f μ) ≤ ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫) := by
  have hprob : IsProbabilityMeasure μ := hlc.isProbabilityMeasure
  by_cases htop : ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫) = ⊤
  · rw [htop]; exact le_top
  have hH_fin : ∀ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫) ≠ ⊤ := fun i hi ↦
    htop (ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, hi⟩)
  set H : ℝ := ∑ i, (hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫)).toReal
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hsum_eq : ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫) = ENNReal.ofReal H := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (hH_fin i)).symm
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set δ : ℝ := ε / 10
  have hδ : 0 < δ := by positivity
  set ft : E → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
  have hft : ContDiff ℝ 1 ft := hf.sub contDiff_const
  have hft2 : MemLp ft 2 μ := hf2.sub (memLp_const _)
  have hgrad_ft : gradient ft = gradient f := by
    ext x
    have h1 : HasFDerivAt ft (fderiv ℝ f x) x :=
      ((hf.differentiable one_ne_zero x).hasFDerivAt.sub_const _)
    have h2 : fderiv ℝ ft x = fderiv ℝ f x := h1.fderiv
    simp [gradient, h2]
  have hgrad_ft2 : MemLp (gradient ft) 2 μ := hgrad_ft ▸ hgrad2
  have hvar_eq : variance f μ = ∫ x, ft x ^ 2 ∂μ := by
    rw [variance_eq_integral hf2.aestronglyMeasurable.aemeasurable]
  -- 1. Extract density ρ and smooth log-concave approximation family
  obtain ⟨ρ, hρm, hρnn, hμρ, hρint, happrox⟩ := exists_smooth_logConcave_approx hlc
  -- 2. Choose compact convex K with local Poincaré constant CK
  obtain ⟨K, CK, _, hK_meas, hCK, hK_half, htail_lt, hpoinc⟩ :=
    exists_compact_convex_poincare hlc hft2 (ε := δ / 24) (by positivity)
  -- 3. Choose spectral shift α > 0
  set Vft : ℝ := ∫ x, ft x ^ 2 ∂μ
  have hVft_nn : 0 ≤ Vft := integral_nonneg fun _ ↦ sq_nonneg _
  set α : ℝ := δ / (2 * CK * (Vft + 1))
  have hα : 0 < α := by positivity
  have hα_term : 2 * α * CK * Vft ≤ δ := by
    have h1 : Vft ≤ Vft + 1 := by linarith
    calc 2 * α * CK * Vft ≤ 2 * α * CK * (Vft + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ := by dsimp [α]; field_simp [hCK.ne', (by positivity : Vft + 1 ≠ 0)]
  -- 4. Choose smooth compactly supported cutoff fR
  obtain ⟨fR, hfR, hfRc, hfR_var, hfR_L2, hfR_grad⟩ :=
    exists_cutoff_approx hft hft2 hgrad_ft2 hδ (by positivity : 0 < δ / 8)
      (by positivity : 0 < δ * α / 4)
  rw [hgrad_ft] at hfR_grad
  -- 5. Bound fR^2 and ‖∇fR‖^2 uniformly, then choose smooth convex V with small η
  have hgrad_fR_cont : Continuous (gradient fR) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hfR.continuous_fderiv one_ne_zero)
  have hgrad_fR_cs : HasCompactSupport (gradient fR) :=
    (hfRc.fderiv ℝ).comp_left (map_zero _)
  have hfR2_cont : Continuous (fun x ↦ fR x ^ 2) := hfR.continuous.pow 2
  have hgfR2_cont : Continuous (fun x ↦ ‖gradient fR x‖ ^ 2) := hgrad_fR_cont.norm.pow 2
  obtain ⟨M0_raw, hM0_raw⟩ :=
    hfR2_cont.bounded_above_of_compact_support (hasCompactSupport_sq hfRc)
  obtain ⟨M1_raw, hM1_raw⟩ :=
    hgfR2_cont.bounded_above_of_compact_support (hasCompactSupport_norm_sq hgrad_fR_cs)
  set M0 : ℝ := max M0_raw 1
  set M1 : ℝ := max M1_raw 1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfR2_le : ∀ x, fR x ^ 2 ≤ M0 := fun x ↦
    (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hM0_raw x : fR x ^ 2 ≤ M0_raw).trans
      (le_max_left _ _)
  have hgfR2_le : ∀ x, ‖gradient fR x‖ ^ 2 ≤ M1 := fun x ↦
    (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hM1_raw x :
      ‖gradient fR x‖ ^ 2 ≤ M1_raw).trans (le_max_left _ _)
  set η_tol : ℝ := min 1 (min (δ / (H + 1)) (min (δ / (2 * M0))
    (min (δ * α / (8 * M1)) (δ / (16 * M0)))))
  have hη_tol : 0 < η_tol := by positivity
  obtain ⟨V, η, hV, hV_conv, _, hp_int, hη_nn, hη_lt, hρ_le, hL1_le⟩ :=
    happrox η_tol hη_tol
  set p : E → ℝ := fun x ↦ Real.exp (-V x)
  set ν : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  set q : ℝ := 1 + η
  have hη_le1 : η ≤ 1 := hη_lt.le.trans (min_le_left _ _)
  have hq_ge1 : 1 ≤ q := by dsimp [q]; linarith
  have hq_le2 : q ≤ 2 := by dsimp [q]; linarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hp_cont : Continuous p := Real.continuous_exp.comp hV.continuous.neg
  have hp_pos : ∀ x, 0 < p x := fun _ ↦ Real.exp_pos _
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  -- 6. Choose u ∈ C_c^∞(E) approximating fR in L^2(ν) via (-L_V + α) u
  have hfR_lp_ν : MemLp fR 2 ν := by
    rw [memLp_two_iff_integrable_sq hfR.continuous.aestronglyMeasurable]
    exact (integrable_withDensity_iff_mul hp_cont.measurable hp_nn).mpr
      ((hp_cont.mul hfR2_cont).integrable_of_hasCompactSupport
        (hasCompactSupport_sq hfRc).mul_left)
  obtain ⟨u, hu, huc, hu_close⟩ := exists_shifted_weightedGen_l2_close hV hα hfR_lp_ν hδ
  -- 7. Apply master_weighted_estimate
  have hmaster := master_weighted_estimate hρm hρnn hμρ hV hV_conv hp_int hη_nn hρ_le
    hK_meas hCK hK_half hpoinc b hf hf2 hgrad2 hH_fin hfR hfRc hα hu huc
  -- 8. Bound each error term by δ
  have hrat_le : ∀ x, (p x - ρ x) ^ 2 / p x ≤ q * |p x - ρ x| := fun x ↦
    sq_sub_div_le_mul_abs (hp_pos x) (hρnn x) hq_ge1 (hρ_le x)
  have hL1_int : Integrable (fun x ↦ |p x - ρ x|) volume := (hp_int.sub hρint).abs
  -- Error 1: ∫ fR^2 dμ - ∫ fR^2 dν ≤ δ
  have herr_var_ν : (∫ x, fR x ^ 2 ∂μ) - (∫ x, fR x ^ 2 ∂ν) ≤ δ := by
    rw [hμρ, integral_withDensity_ofReal_eq hρm hρnn,
      integral_withDensity_ofReal_eq hp_cont.measurable hp_nn]
    have hρfR : Integrable (fun x ↦ ρ x * fR x ^ 2) volume := by
      have h1 : Integrable (fun x ↦ fR x ^ 2) μ :=
        hfR2_cont.integrable_of_hasCompactSupport (hasCompactSupport_sq hfRc)
      rwa [hμρ, integrable_withDensity_iff_mul hρm hρnn] at h1
    have hpfR : Integrable (fun x ↦ p x * fR x ^ 2) volume :=
      (hp_cont.mul hfR2_cont).integrable_of_hasCompactSupport (hasCompactSupport_sq hfRc).mul_left
    rw [← integral_sub hρfR hpfR]
    have h1 : ∫ x, (ρ x * fR x ^ 2 - p x * fR x ^ 2) ≤ ∫ x, M0 * |p x - ρ x| := by
      refine integral_mono (hρfR.sub hpfR) (hL1_int.const_mul M0) fun x ↦ ?_
      have heq : ρ x * fR x ^ 2 - p x * fR x ^ 2 = fR x ^ 2 * (ρ x - p x) := by ring
      rw [heq]
      calc fR x ^ 2 * (ρ x - p x) ≤ fR x ^ 2 * |ρ x - p x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ = fR x ^ 2 * |p x - ρ x| := by rw [abs_sub_comm]
        _ ≤ M0 * |p x - ρ x| := mul_le_mul_of_nonneg_right (hfR2_le x) (abs_nonneg _)
    rw [integral_const_mul] at h1
    have hη_M0 : η ≤ δ / (2 * M0) :=
      hη_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc ∫ x, (ρ x * fR x ^ 2 - p x * fR x ^ 2)
        ≤ M0 * (2 * η) := h1.trans (mul_le_mul_of_nonneg_left hL1_le hM0_pos.le)
      _ ≤ M0 * (2 * (δ / (2 * M0))) := by gcongr
      _ = δ := by field_simp [hM0_pos.ne']
  -- Error 2: q * H ≤ H + δ
  have herr_qH : q * H ≤ H + δ := by
    have hη_H : η ≤ δ / (H + 1) :=
      hη_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : η * H ≤ δ := by
      calc η * H ≤ (δ / (H + 1)) * H := mul_le_mul_of_nonneg_right hη_H hH_nn
        _ ≤ (δ / (H + 1)) * (H + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = δ := by field_simp [(by positivity : H + 1 ≠ 0)]
    dsimp [q]; linarith
  -- Error 3: (2 * q / α) * ∫ ‖∇fR - ∇f‖^2 dμ ≤ δ
  have herr_grad : (2 * q / α) * (∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ) ≤ δ := by
    have hnn : 0 ≤ ∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc (2 * q / α) * (∫ x, ‖gradient fR x - gradient f x‖ ^ 2 ∂μ)
        ≤ (2 * 2 / α) * (δ * α / 4) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hα.le) hfR_grad.le hnn
            (by positivity)
      _ = δ := by field_simp [hα.ne']; ring
  -- Error 4: (2 / α) * ∫ ‖∇fR‖^2 * ((p - ρ)^2 / p) ≤ δ
  have herr_grad_pr : (2 / α) * (∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) ≤ δ := by
    have h1 : ∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x) ≤
        ∫ x, (M1 * q) * |p x - ρ x| := by
      have hint_l :
          Integrable (fun x ↦ ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)) volume := by
        refine (hL1_int.const_mul (M1 * q)).mono'
          ((hgfR2_cont.measurable.mul
            (((hp_cont.measurable.sub hρm).pow_const 2).div
              hp_cont.measurable)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg
          (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hp_pos x).le))]
        calc ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)
            ≤ M1 * (q * |p x - ρ x|) :=
              mul_le_mul (hgfR2_le x) (hrat_le x) (div_nonneg (sq_nonneg _) (hp_pos x).le)
                hM1_pos.le
          _ = (M1 * q) * |p x - ρ x| := by ring
      refine integral_mono hint_l (hL1_int.const_mul (M1 * q)) fun x ↦ ?_
      calc ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x)
          ≤ M1 * (q * |p x - ρ x|) :=
            mul_le_mul (hgfR2_le x) (hrat_le x) (div_nonneg (sq_nonneg _) (hp_pos x).le)
              hM1_pos.le
        _ = (M1 * q) * |p x - ρ x| := by ring
    rw [integral_const_mul] at h1
    have hη_M1 : η ≤ δ * α / (8 * M1) :=
      hη_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    calc (2 / α) * (∫ x, ‖gradient fR x‖ ^ 2 * ((p x - ρ x) ^ 2 / p x))
        ≤ (2 / α) * ((M1 * 2) * (2 * (δ * α / (8 * M1)))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le2 hM1_pos.le)
            (hL1_le.trans (mul_le_mul_of_nonneg_left hη_M1 (by norm_num)))
            (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ = δ := by field_simp [hα.ne', hM1_pos.ne']; ring
  -- Error 5: 4 * ∫ fR^2 * ((p - ρ)^2 / p) ≤ δ
  have herr_fR_pr : 4 * (∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) ≤ δ := by
    have h1 : ∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x) ≤ ∫ x, (M0 * q) * |p x - ρ x| := by
      have hint_l : Integrable (fun x ↦ fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)) volume := by
        refine (hL1_int.const_mul (M0 * q)).mono'
          ((hfR2_cont.measurable.mul
            (((hp_cont.measurable.sub hρm).pow_const 2).div
              hp_cont.measurable)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg
          (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hp_pos x).le))]
        calc fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)
            ≤ M0 * (q * |p x - ρ x|) :=
              mul_le_mul (hfR2_le x) (hrat_le x) (div_nonneg (sq_nonneg _) (hp_pos x).le)
                hM0_pos.le
          _ = (M0 * q) * |p x - ρ x| := by ring
      refine integral_mono hint_l (hL1_int.const_mul (M0 * q)) fun x ↦ ?_
      calc fR x ^ 2 * ((p x - ρ x) ^ 2 / p x)
          ≤ M0 * (q * |p x - ρ x|) :=
            mul_le_mul (hfR2_le x) (hrat_le x) (div_nonneg (sq_nonneg _) (hp_pos x).le)
              hM0_pos.le
        _ = (M0 * q) * |p x - ρ x| := by ring
    rw [integral_const_mul] at h1
    have hη_M0' : η ≤ δ / (16 * M0) :=
      hη_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    calc 4 * (∫ x, fR x ^ 2 * ((p x - ρ x) ^ 2 / p x))
        ≤ 4 * ((M0 * 2) * (2 * (δ / (16 * M0)))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le2 hM0_pos.le)
            (hL1_le.trans (mul_le_mul_of_nonneg_left hη_M0' (by norm_num)))
            (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ = δ := by field_simp [hM0_pos.ne']; ring
  -- Error 6: 4 * q * ∫ (fR - ft)^2 dμ ≤ δ
  have herr_L2 : 4 * q * (∫ x, (fR x - ft x) ^ 2 ∂μ) ≤ δ := by
    have hnn : 0 ≤ ∫ x, (fR x - ft x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    calc 4 * q * (∫ x, (fR x - ft x) ^ 2 ∂μ)
        ≤ (4 * 2) * (δ / 8) := mul_le_mul (by linarith) hfR_L2.le hnn (by norm_num)
      _ = δ := by ring
  -- Error 7: α * q * CK * ∫ ft^2 dμ ≤ δ
  have herr_α : (α * q * CK) * (∫ x, ft x ^ 2 ∂μ) ≤ δ := by
    calc (α * q * CK) * Vft ≤ (α * 2 * CK) * Vft := by
          refine mul_le_mul_of_nonneg_right ?_ hVft_nn
          nlinarith [mul_pos hα hCK]
      _ = 2 * α * CK * Vft := by ring
      _ ≤ δ := hα_term
  -- Error 8: 12 * q * ∫_{Kᶜ} ft^2 dμ ≤ δ
  have herr_tail : 12 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ) ≤ δ := by
    have hnn : 0 ≤ ∫ x in Kᶜ, ft x ^ 2 ∂μ := setIntegral_nonneg hK_meas.compl fun _ _ ↦ sq_nonneg _
    calc 12 * q * (∫ x in Kᶜ, ft x ^ 2 ∂μ)
        ≤ (12 * 2) * (δ / 24) := mul_le_mul (by linarith) htail_lt.le hnn (by norm_num)
      _ = δ := by ring
  -- Assemble all 9 error terms (total ≤ 9δ < 10δ = ε)
  have hvar_fR : Vft - ∫ x, fR x ^ 2 ∂μ ≤ δ := by
    have h1 := (abs_lt.mp hfR_var).1
    dsimp [Vft]; linarith
  rw [hvar_eq]
  dsimp [Vft] at hvar_fR
  linarith [hmaster, hu_close, hvar_fR, herr_var_ν, herr_qH, herr_grad, herr_grad_pr,
    herr_fR_pr, herr_L2, herr_α, herr_tail, show ε = 10 * δ by dsimp [δ]; ring]

end LogConcaveHMinusOne

end PaperLib.MeasureTheory
