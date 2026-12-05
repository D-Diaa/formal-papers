module

public import PaperLib.Probability.LevyProcess.ProjectiveProcess

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Multivariate $\alpha$-Stable Lévy Processes and Lévy–Khintchine Characterizations

Develops multivariate strictly $\alpha$-stable (`IsAlphaStableLevyProcess`) and symmetric
(`IsSymmetricLevyProcess`) Lévy processes in probability on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), proving homogeneity and real-valuedness of characteristic
exponents, the Gaussian characterization of $2$-stable Lévy processes, and the spherical
spectral-measure Lévy–Khintchine characterization of symmetric $\alpha$-stable Lévy processes for
$\alpha \in (0, 2)$ under standard Lean axioms (Sato, *Lévy Processes and Infinitely Divisible
Distributions*, Cambridge Univ. Press, 1999, §14).

## Main declarations

* `ProbabilityTheory.IsAlphaStableLevyProcess`, `ProbabilityTheory.isAlphaStableLevyProcess_iff`,
  `ProbabilityTheory.IsAlphaStableLevyProcess.levyCharExponent_smul`,
  `ProbabilityTheory.IsLevyProcessInProb.isAlphaStableLevyProcess_iff_levyCharExponent_smul`.
* `ProbabilityTheory.IsSymmetricLevyProcess`, `ProbabilityTheory.isSymmetricLevyProcess_iff`,
  `ProbabilityTheory.IsSymmetricLevyProcess.levyCharExponent_eq_re`,
  `ProbabilityTheory.IsSymmetricLevyProcess.im_levyCharExponent`,
  `ProbabilityTheory.IsLevyProcessInProb.isSymmetricLevyProcess_iff_im_eq_zero`.
* `ProbabilityTheory.BallLevyTriplet.gaussianCov`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_gaussianCov`,
  `ProbabilityTheory.IsLevyProcessInProb.isAlphaStableLevyProcess_two_iff`,
  `ProbabilityTheory.isAlphaStableLevyProcess_gaussianCov`,
  `ProbabilityTheory.isSymmetricLevyProcess_gaussianCov`.
* `ProbabilityTheory.BallLevyTriplet.symmStableSphere`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_symmStableSphere`,
  `ProbabilityTheory.isSymmetricLevyProcess_symmStableSphere`,
  `ProbabilityTheory.isAlphaStableLevyProcess_symmStableSphere`,
  `ProbabilityTheory.IsSymmetricLevyProcess.isAlphaStableLevyProcess_iff`.
* `ProbabilityTheory.isAlphaStableLevyProcess_stdGaussian`,
  `ProbabilityTheory.isSymmetricLevyProcess_stdGaussian`,
  `ProbabilityTheory.not_isAlphaStableLevyProcess_poisson`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev Sph (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private lemma charFun_map_eq_integral_inner {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {Y : Ω → Euc d} (hY : Measurable Y) (z : Euc d) :
    charFun (Measure.map Y P) z = ∫ ω, Complex.exp (Complex.I * (⟪z, Y ω⟫ : ℂ)) ∂P := by
  rw [charFun_apply, integral_map hY.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_comm, mul_comm])

private lemma eq_of_forall_nonneg_cexp_neg_mul_eq {a b : ℂ}
    (h : ∀ ⦃t : ℝ⦄, 0 ≤ t → Complex.exp (-(t : ℂ) * a) = Complex.exp (-(t : ℂ) * b)) :
    a = b := by
  have hd : ∀ c : ℂ, HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * c)) (-c) (Ici 0) 0 :=
    fun c ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * c) (-c) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg.mul_const c
      simpa using h1.cexp.hasDerivWithinAt
  have heq := congrArg (fun L ↦ L (1 : ℝ)) (((uniqueDiffOn_Ici (0 : ℝ)).uniqueDiffWithinAt
    (le_rfl : (0 : ℝ) ∈ Ici 0)).eq ((hd b).congr (fun t ht ↦ h ht) (h le_rfl)) (hd a))
  exact neg_injective (by simpa using heq.symm)

/-! ### Strictly $\alpha$-stable and symmetric Lévy processes -/

section StableAndSymmetric

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A strictly $\alpha$-stable Lévy process in probability on $\mathbb{R}^d$: an index $\alpha > 0$
together with a Lévy process in probability $X$ under $P$ satisfying
$P \circ X_t^{-1} = P \circ (t^{1/\alpha} X_1)^{-1}$ for all $t \ge 0$. -/
def IsAlphaStableLevyProcess (α : ℝ) (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < α ∧ IsLevyProcessInProb P X ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → Measure.map (X t) P = Measure.map (fun ω ↦ (t ^ (1 / α)) • X 1 ω) P

/-- Defining equivalence for `ProbabilityTheory.IsAlphaStableLevyProcess`. -/
theorem isAlphaStableLevyProcess_def (α : ℝ) (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAlphaStableLevyProcess α P X ↔ 0 < α ∧ IsLevyProcessInProb P X ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t →
        Measure.map (X t) P = Measure.map (fun ω ↦ (t ^ (1 / α)) • X 1 ω) P := by rfl

/-- Characterization of `ProbabilityTheory.IsAlphaStableLevyProcess`. -/
theorem isAlphaStableLevyProcess_iff (α : ℝ) (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAlphaStableLevyProcess α P X ↔ 0 < α ∧ IsLevyProcessInProb P X ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t →
        Measure.map (X t) P = Measure.map (fun ω ↦ (t ^ (1 / α)) • X 1 ω) P := by rfl

/-- Positivity of the stability index $\alpha$ of a strictly $\alpha$-stable Lévy process. -/
theorem IsAlphaStableLevyProcess.alpha_pos {α : ℝ} {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (h : IsAlphaStableLevyProcess α P X) : 0 < α := h.1

/-- A strictly $\alpha$-stable Lévy process is a Lévy process in probability. -/
theorem IsAlphaStableLevyProcess.isLevyProcessInProb {α : ℝ} {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (h : IsAlphaStableLevyProcess α P X) :
    IsLevyProcessInProb P X := h.2.1

/-- Self-similarity marginal scaling $X_t \stackrel{d}{=} t^{1/\alpha} X_1$ for $t \ge 0$. -/
theorem IsAlphaStableLevyProcess.map_eval_eq {α : ℝ} {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (h : IsAlphaStableLevyProcess α P X)
    {t : ℝ} (ht : 0 ≤ t) :
    Measure.map (X t) P = Measure.map (fun ω ↦ (t ^ (1 / α)) • X 1 ω) P := h.2.2 ht

/-- Positive homogeneity of degree $\alpha$ of the characteristic exponent of a strictly
$\alpha$-stable Lévy process: $\psi(r x) = r^\alpha \psi(x)$ for all $r \ge 0$ and
$x \in \mathbb{R}^d$. -/
theorem IsAlphaStableLevyProcess.levyCharExponent_smul {α : ℝ} {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsAlphaStableLevyProcess α P X)
    {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    levyCharExponent P X (r • x) = ((r ^ α : ℝ) : ℂ) * levyCharExponent P X x := by
  have hLP := hX.isLevyProcessInProb
  refine eq_of_forall_nonneg_cexp_neg_mul_eq fun s hs ↦ ?_
  have hsr : 0 ≤ s * r ^ α := mul_nonneg hs (Real.rpow_nonneg hr α)
  have hrpow : (s * r ^ α) ^ (1 / α) = s ^ (1 / α) * r := by
    rw [Real.mul_rpow hs (Real.rpow_nonneg hr α), ← Real.rpow_mul hr,
      mul_one_div_cancel hX.alpha_pos.ne', Real.rpow_one]
  have hm1 : ∀ c : ℝ, Measurable (fun ω ↦ c • X 1 ω) := fun c ↦
    (hLP.measurable_eval zero_le_one).const_smul c
  have hlhs : Complex.exp (-(s : ℂ) * levyCharExponent P X (r • x)) =
      ∫ ω, Complex.exp (Complex.I * (⟪x, (s ^ (1 / α) * r) • X 1 ω⟫ : ℂ)) ∂P := by
    rw [← hLP.charFun_eq_exp_neg_mul hs (r • x), ← charFun_map_eq_integral_inner
      (hLP.measurable_eval hs) (r • x), hX.map_eval_eq hs,
      charFun_map_eq_integral_inner (hm1 _) (r • x)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      congr 2; push_cast; ring)
  have hrhs : Complex.exp (-(s : ℂ) * (((r ^ α : ℝ) : ℂ) * levyCharExponent P X x)) =
      ∫ ω, Complex.exp (Complex.I * (⟪x, (s ^ (1 / α) * r) • X 1 ω⟫ : ℂ)) ∂P := by
    rw [show -(s : ℂ) * (((r ^ α : ℝ) : ℂ) * levyCharExponent P X x) =
      -((s * r ^ α : ℝ) : ℂ) * levyCharExponent P X x by push_cast; ring,
      ← hLP.charFun_eq_exp_neg_mul hsr x,
      ← charFun_map_eq_integral_inner (hLP.measurable_eval hsr) x, hX.map_eval_eq hsr,
      hrpow, charFun_map_eq_integral_inner (hm1 _) x]
  exact hlhs.trans hrhs.symm

/-- A Lévy process in probability is strictly $\alpha$-stable ($\alpha > 0$) if and only if its
characteristic exponent is positively homogeneous of degree $\alpha$. -/
theorem IsLevyProcessInProb.isAlphaStableLevyProcess_iff_levyCharExponent_smul
    {α : ℝ} (hα : 0 < α) {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) :
    IsAlphaStableLevyProcess α P X ↔
      ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ x,
        levyCharExponent P X (r • x) = ((r ^ α : ℝ) : ℂ) * levyCharExponent P X x := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine ⟨fun h _ hr x ↦ h.levyCharExponent_smul hr x, fun hsmul ↦ ⟨hα, hX, fun t ht ↦ ?_⟩⟩
  have hmt := hX.measurable_eval ht
  have hms : Measurable (fun ω ↦ (t ^ (1 / α)) • X 1 ω) :=
    (hX.measurable_eval zero_le_one).const_smul (t ^ (1 / α))
  have := (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).mpr hP
  have := (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).mpr hP
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  rw [charFun_map_eq_integral_inner hmt x, hX.charFun_eq_exp_neg_mul ht x,
    charFun_map_eq_integral_inner hms x, show (∫ ω, Complex.exp
      (Complex.I * (⟪x, (t ^ (1 / α)) • X 1 ω⟫ : ℂ)) ∂P) = ∫ ω, Complex.exp
      (Complex.I * (⟪(t ^ (1 / α)) • x, X 1 ω⟫ : ℂ)) ∂P from integral_congr_ae
      (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_smul_right, real_inner_smul_left]),
    hX.charFun_eq_exp_neg_mul zero_le_one, hsmul (Real.rpow_nonneg ht _) x,
    ← Real.rpow_mul ht, one_div_mul_cancel hα.ne', Real.rpow_one]
  congr 1; push_cast; ring

/-- A symmetric Lévy process in probability on $\mathbb{R}^d$: a Lévy process in probability $X$
under $P$ satisfying $-X_t \stackrel{d}{=} X_t$ for all $t \ge 0$. -/
def IsSymmetricLevyProcess (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsLevyProcessInProb P X ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → Measure.map (fun ω ↦ -X t ω) P = Measure.map (X t) P

/-- Defining equivalence for `ProbabilityTheory.IsSymmetricLevyProcess`. -/
theorem isSymmetricLevyProcess_def (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSymmetricLevyProcess P X ↔ IsLevyProcessInProb P X ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → Measure.map (fun ω ↦ -X t ω) P = Measure.map (X t) P := by rfl

/-- Characterization of `ProbabilityTheory.IsSymmetricLevyProcess`. -/
theorem isSymmetricLevyProcess_iff (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSymmetricLevyProcess P X ↔ IsLevyProcessInProb P X ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → Measure.map (fun ω ↦ -X t ω) P = Measure.map (X t) P := by rfl

/-- A symmetric Lévy process is a Lévy process in probability. -/
theorem IsSymmetricLevyProcess.isLevyProcessInProb {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (h : IsSymmetricLevyProcess P X) :
    IsLevyProcessInProb P X := h.1

/-- Marginal reflection symmetry $-X_t \stackrel{d}{=} X_t$ for $t \ge 0$. -/
theorem IsSymmetricLevyProcess.map_neg_eq {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (h : IsSymmetricLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    Measure.map (fun ω ↦ -X t ω) P = Measure.map (X t) P := h.2 ht

/-- Evenness $\psi(-x) = \psi(x)$ of the characteristic exponent of a symmetric Lévy process. -/
theorem IsSymmetricLevyProcess.levyCharExponent_neg_eq_self {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSymmetricLevyProcess P X)
    (x : EuclideanSpace ℝ (Fin d)) :
    levyCharExponent P X (-x) = levyCharExponent P X x := by
  have hLP := hX.isLevyProcessInProb
  refine eq_of_forall_nonneg_cexp_neg_mul_eq fun t ht ↦ ?_
  have hmt := hLP.measurable_eval ht
  have hmt_neg : Measurable (fun ω ↦ -X t ω) := hmt.neg
  rw [← hLP.charFun_eq_exp_neg_mul ht (-x), ← hLP.charFun_eq_exp_neg_mul ht x,
    ← charFun_map_eq_integral_inner hmt x, ← hX.map_neg_eq ht,
    charFun_map_eq_integral_inner hmt_neg x]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [inner_neg_left, inner_neg_right])

/-- The characteristic exponent of a symmetric Lévy process is real-valued:
$\psi(x) = \mathrm{Re}\,\psi(x)$. -/
theorem IsSymmetricLevyProcess.levyCharExponent_eq_re {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSymmetricLevyProcess P X)
    (x : EuclideanSpace ℝ (Fin d)) :
    levyCharExponent P X x = ((levyCharExponent P X x).re : ℂ) := by
  have hconj : conj (levyCharExponent P X x) = levyCharExponent P X x := by
    change star (levyCharExponent P X x) = levyCharExponent P X x
    rw [← hX.isLevyProcessInProb.levyCharExponent_neg x, hX.levyCharExponent_neg_eq_self x]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  exact Complex.ext rfl (by simp; linarith)

/-- Vanishing imaginary part of the characteristic exponent of a symmetric Lévy process. -/
theorem IsSymmetricLevyProcess.im_levyCharExponent {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSymmetricLevyProcess P X)
    (x : EuclideanSpace ℝ (Fin d)) : (levyCharExponent P X x).im = 0 := by
  simpa using congrArg Complex.im (hX.levyCharExponent_eq_re x)

/-- A Lévy process in probability is symmetric if and only if its characteristic exponent has
identically zero imaginary part. -/
theorem IsLevyProcessInProb.isSymmetricLevyProcess_iff_im_eq_zero {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcessInProb P X) :
    IsSymmetricLevyProcess P X ↔ ∀ x, (levyCharExponent P X x).im = 0 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine ⟨fun h x ↦ h.im_levyCharExponent x, fun him ↦ ⟨hX, fun t ht ↦ ?_⟩⟩
  have hmt := hX.measurable_eval ht
  have hmt_neg : Measurable (fun ω ↦ -X t ω) := hmt.neg
  have := (Measure.isProbabilityMeasure_map_iff hmt_neg.aemeasurable).mpr hP
  have := (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).mpr hP
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  have hconj : levyCharExponent P X (-x) = levyCharExponent P X x := by
    rw [hX.levyCharExponent_neg x]; exact Complex.ext rfl (by simp [him x])
  rw [charFun_map_eq_integral_inner hmt_neg x, show (∫ ω, Complex.exp
      (Complex.I * (⟪x, -X t ω⟫ : ℂ)) ∂P) = ∫ ω, Complex.exp
      (Complex.I * (⟪-x, X t ω⟫ : ℂ)) ∂P from integral_congr_ae
      (ae_of_all _ fun ω ↦ by dsimp only; rw [inner_neg_right, inner_neg_left]),
    hX.charFun_eq_exp_neg_mul ht (-x), hconj, charFun_map_eq_integral_inner hmt x,
    hX.charFun_eq_exp_neg_mul ht x]

end StableAndSymmetric

/-! ### Gaussian ($2$-stable) Lévy–Khintchine characterization -/

section GaussianTwoStable

/-- Centered Gaussian unit-ball Lévy triplet `(A, 0, 0)` on $\mathbb{R}^d$ associated with a
positive-semidefinite covariance matrix $A$. -/
def BallLevyTriplet.gaussianCov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) : BallLevyTriplet d := ⟨A, hA, 0, 0, isLevyMeasure_zero⟩

/-- Defining equation for `ProbabilityTheory.BallLevyTriplet.gaussianCov`. -/
theorem BallLevyTriplet.gaussianCov_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) :
    BallLevyTriplet.gaussianCov A hA = ⟨A, hA, 0, 0, isLevyMeasure_zero⟩ := by rfl

/-- Covariance matrix of `BallLevyTriplet.gaussianCov`. -/
@[simp, grind =]
theorem BallLevyTriplet.gaussianCov_cov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) : (BallLevyTriplet.gaussianCov A hA).cov = A := by simp [gaussianCov_def]

/-- Zero drift of `BallLevyTriplet.gaussianCov`. -/
@[simp, grind =]
theorem BallLevyTriplet.gaussianCov_drift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) : (BallLevyTriplet.gaussianCov A hA).drift = 0 := by simp [gaussianCov_def]

/-- Zero Lévy measure of `BallLevyTriplet.gaussianCov`. -/
@[simp, grind =]
theorem BallLevyTriplet.gaussianCov_levyMeasure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) : (BallLevyTriplet.gaussianCov A hA).levyMeasure = 0 := by
  simp [gaussianCov_def]

/-- Characteristic exponent $\psi(z) = \frac{1}{2}\langle z, A z\rangle$ of
`BallLevyTriplet.gaussianCov A hA`. -/
@[simp, grind =]
theorem BallLevyTriplet.charExponent_gaussianCov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (z : EuclideanSpace ℝ (Fin d)) :
    (BallLevyTriplet.gaussianCov A hA).charExponent z =
      (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ A.mulVec z.ofLp) : ℝ) : ℂ) := by
  rw [BallLevyTriplet.charExponent_eq, BallLevyTriplet.gaussianCov_def]; simp

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hc := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2), Real.abs_sin_le_abs (x := θ / 2),
    sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2), abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]

/-- **Gaussian Characterization of $2$-Stable Lévy Processes**: a Lévy process in probability $X$
on $\mathbb{R}^d$ is strictly $2$-stable if and only if it is a centered Gaussian Lévy process with
characteristic function $\mathbb{E}[e^{i\langle x, X_t\rangle}] =
\exp\bigl(-\frac{1}{2} t \langle x, A x\rangle\bigr)$ for some positive-semidefinite matrix $A$. -/
theorem IsLevyProcessInProb.isAlphaStableLevyProcess_two_iff
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcessInProb P X) :
    IsAlphaStableLevyProcess 2 P X ↔
      ∃ A : Matrix (Fin d) (Fin d) ℝ, A.PosSemidef ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
          ∫ ω, Complex.exp (Complex.I * (⟪x, X t ω⟫ : ℂ)) ∂P =
            Complex.exp (-(((1 / 2 : ℝ) * t * (x.ofLp ⬝ᵥ A.mulVec x.ofLp) : ℝ) : ℂ)) := by
  constructor
  · intro hstable
    let τ := BallLevyTriplet.ofLevyProcess hX
    have hsmul : ∀ {r : ℝ}, 0 ≤ r → ∀ x : Euc d,
        τ.charExponent (r • x) = ((r ^ 2 : ℝ) : ℂ) * τ.charExponent x := fun {r} hr x ↦ by
      rw [BallLevyTriplet.charExponent_ofLevyProcess hX, hstable.levyCharExponent_smul hr x,
        Real.rpow_two]
    have hint_zero : ∀ x : Euc d, ∫ s, (1 - Real.cos ⟪x, s⟫) ∂τ.levyMeasure = 0 := fun x ↦ by
      have hconst : ∀ n : ℕ,
          ∫ s, (1 - Real.cos (((n : ℝ) + 1) * ⟪x, s⟫)) / ((n : ℝ) + 1) ^ 2 ∂τ.levyMeasure =
            ∫ s, (1 - Real.cos ⟪x, s⟫) ∂τ.levyMeasure := fun n ↦ by
        let r : ℝ := (n : ℝ) + 1
        have hr : 0 < r := by positivity
        have hre := congrArg Complex.re (hsmul hr.le x)
        rw [τ.re_charExponent_eq (r • x), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, τ.re_charExponent_eq x] at hre
        have hquad : (1 / 2 : ℝ) * ((r • x).ofLp ⬝ᵥ τ.cov.mulVec (r • x).ofLp) =
            r ^ 2 * ((1 / 2 : ℝ) * (x.ofLp ⬝ᵥ τ.cov.mulVec x.ofLp)) := by
          simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq]; ring
        have hdiv : (∫ s, (1 - Real.cos (r * ⟪x, s⟫)) / r ^ 2 ∂τ.levyMeasure) =
            (∫ s, (1 - Real.cos ⟪r • x, s⟫) ∂τ.levyMeasure) / r ^ 2 := by
          rw [← integral_div]
          exact integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only; rw [real_inner_smul_left])
        rw [hdiv, show ∫ s, (1 - Real.cos ⟪r • x, s⟫) ∂τ.levyMeasure =
          r ^ 2 * ∫ s, (1 - Real.cos ⟪x, s⟫) ∂τ.levyMeasure by linarith,
          mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
      have hdom := τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul (2 + ‖x‖ ^ 2)
      have hmeas : ∀ n : ℕ, AEStronglyMeasurable
          (fun s : Euc d ↦ (1 - Real.cos (((n : ℝ) + 1) * ⟪x, s⟫)) / ((n : ℝ) + 1) ^ 2)
          τ.levyMeasure := fun n ↦ (by fun_prop : Continuous _).aestronglyMeasurable
      have hbound : ∀ n : ℕ, ∀ᵐ s ∂τ.levyMeasure,
          ‖(1 - Real.cos (((n : ℝ) + 1) * ⟪x, s⟫)) / ((n : ℝ) + 1) ^ 2‖ ≤
            (2 + ‖x‖ ^ 2) * min (1 : ℝ) (‖s‖ ^ 2) := fun n ↦ ae_of_all _ fun s ↦ by
        let r : ℝ := (n : ℝ) + 1
        rw [Real.norm_eq_abs, abs_of_nonneg
          (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity))]
        by_cases hs : ‖s‖ < 1
        · rw [min_eq_right (by nlinarith [norm_nonneg s])]
          have hcs : ⟪x, s⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖s‖ ^ 2 := by
            rw [← sq_abs ⟪x, s⟫]
            nlinarith [abs_real_inner_le_norm x s, abs_nonneg ⟪x, s⟫, norm_nonneg x, norm_nonneg s]
          have hcos_le : (1 - Real.cos (r * ⟪x, s⟫)) / r ^ 2 ≤ ‖x‖ ^ 2 * ‖s‖ ^ 2 / 2 :=
            (div_le_iff₀ (by positivity)).mpr ((one_sub_cos_le_half_sq _).trans (by nlinarith))
          nlinarith [sq_nonneg ‖s‖]
        · rw [min_eq_left (by nlinarith [not_lt.mp hs]), mul_one]
          have hr2 : 1 ≤ r ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv2 : (1 - Real.cos (r * ⟪x, s⟫)) / r ^ 2 ≤ 2 :=
            (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.neg_one_le_cos (r * ⟪x, s⟫)])
          linarith [sq_nonneg ‖x‖]
      have hpt : ∀ᵐ s ∂τ.levyMeasure,
          Tendsto (fun n : ℕ ↦ (1 - Real.cos (((n : ℝ) + 1) * ⟪x, s⟫)) / ((n : ℝ) + 1) ^ 2)
            atTop (𝓝 0) := ae_of_all _ fun s ↦ by
        refine squeeze_zero (fun _ ↦ div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
          (by positivity)) (fun n ↦ div_le_div_of_nonneg_right
            (by linarith [Real.neg_one_le_cos (((n : ℝ) + 1) * ⟪x, s⟫)] :
              1 - Real.cos (((n : ℝ) + 1) * ⟪x, s⟫) ≤ 2) (by positivity)) ?_
        have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop) |>.congr
            fun n ↦ (sq _).symm
        simpa using tendsto_const_nhds.div_atTop htend
      have hlim := tendsto_integral_of_dominated_convergence _ hmeas hdom hbound hpt
      simp only [integral_zero] at hlim
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hlim
    let τ₀ : BallLevyTriplet d := ⟨0, Matrix.PosSemidef.zero, 0, τ.levyMeasure, τ.isLevyMeasure⟩
    have hlevy0 : τ.levyMeasure = 0 := ((BallLevyTriplet.re_charExponent_eq_zero_iff τ₀).mp
      fun z ↦ by simpa [τ₀, BallLevyTriplet.re_charExponent_eq] using hint_zero z).2
    have hdrift0 : τ.drift = 0 := by
      have him := congrArg Complex.im (hsmul (by norm_num : (0 : ℝ) ≤ 2) τ.drift)
      rw [τ.charExponent_eq ((2 : ℝ) • τ.drift), τ.charExponent_eq τ.drift, hlevy0] at him
      simp only [integral_zero_measure, add_zero, real_inner_smul_right,
        real_inner_self_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_ofNat] at him
      norm_num [Complex.mul_im, ← Complex.ofReal_pow] at him; exact him
    refine ⟨τ.cov, τ.cov_posSemidef, fun t ht x ↦ ?_⟩
    rw [hX.charFun_eq_exp_neg_mul_ofLevyProcess ht x, τ.charExponent_eq x, hlevy0, hdrift0]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, sub_zero, integral_zero_measure,
      add_zero]
    congr 1; push_cast; ring
  · rintro ⟨A, hA, hchar⟩
    have hexp : levyCharExponent P X =
        fun x ↦ (((1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A.mulVec x.ofLp) : ℝ) : ℂ) :=
      hX.levyCharExponent_eq_of_charFun fun t ht x ↦ by rw [hchar ht x]; congr 1; push_cast; ring
    refine (hX.isAlphaStableLevyProcess_iff_levyCharExponent_smul zero_lt_two).mpr fun r hr x ↦ ?_
    rw [hexp, Real.rpow_two]
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast; ring

/-- The coordinate process under `levyTripletProcessMeasure (BallLevyTriplet.gaussianCov A hA)`
is strictly $2$-stable. -/
theorem isAlphaStableLevyProcess_gaussianCov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) :
    IsAlphaStableLevyProcess 2 (levyTripletProcessMeasure (BallLevyTriplet.gaussianCov A hA))
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  have hLP := isLevyProcessInProb_levyTripletProcess (BallLevyTriplet.gaussianCov A hA)
  refine hLP.isAlphaStableLevyProcess_two_iff.mpr ⟨A, hA, fun t ht x ↦ ?_⟩
  rw [hLP.charFun_eq_exp_neg_mul ht x, levyCharExponent_levyTripletProcess,
    BallLevyTriplet.charExponent_gaussianCov]
  congr 1; push_cast; ring

/-- The coordinate process under `levyTripletProcessMeasure (BallLevyTriplet.gaussianCov A hA)`
is symmetric. -/
theorem isSymmetricLevyProcess_gaussianCov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) :
    IsSymmetricLevyProcess (levyTripletProcessMeasure (BallLevyTriplet.gaussianCov A hA))
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  have hLP := isLevyProcessInProb_levyTripletProcess (BallLevyTriplet.gaussianCov A hA)
  refine hLP.isSymmetricLevyProcess_iff_im_eq_zero.mpr fun x ↦ ?_
  rw [levyCharExponent_levyTripletProcess, BallLevyTriplet.charExponent_gaussianCov]
  exact Complex.ofReal_im _

end GaussianTwoStable

/-! ### Symmetric $\alpha$-stable Lévy–Khintchine characterization for $\alpha \in (0, 2)$ -/

section SymmetricAlphaStable

private lemma integrableOn_min_sq_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun u : ℝ ↦ min (u ^ 2) 1 * u ^ (-1 - α)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
      (by linarith : -1 < 1 - α)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    rw [min_eq_left (by nlinarith [hu.1, hu.2]), ← Real.rpow_two, ← Real.rpow_add hu.1,
      show 2 + (-1 - α) = 1 - α by ring]
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1) one_pos).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [min_eq_right (by nlinarith [hu.out]), one_mul]

private def symmStableConst (α : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-1 - α)

private lemma integrableOn_symmStableIntegrand {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-1 - α)) (Ioi 0) := by
  have hmeas : ContinuousOn (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-1 - α)) (Ioi 0) :=
    (by fun_prop : Continuous fun u : ℝ ↦ 1 - Real.cos u).continuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ne_of_gt hu))
  refine ((integrableOn_min_sq_mul_rpow hα0 hα2).const_mul 2).mono'
    (hmeas.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (Real.rpow_nonneg hu.out.le _)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.out.le _)
  by_cases hu1 : u ≤ 1
  · rw [min_eq_left (by nlinarith [hu.out])]; linarith [one_sub_cos_le_half_sq u, sq_nonneg u]
  · rw [min_eq_right (by nlinarith [not_le.mp hu1]), mul_one]; linarith [Real.neg_one_le_cos u]

private lemma symmStableConst_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < symmStableConst α := by
  have hint := integrableOn_symmStableIntegrand hα0 hα2
  let K : Set ℝ := Icc (Real.pi / 2) Real.pi
  have hK_sub : K ⊆ Ioi 0 := fun u hu ↦ lt_of_lt_of_le (by positivity [Real.pi_pos]) hu.1
  have h1 : ∫ u in K, (Real.pi ^ (1 + α))⁻¹ ≤ ∫ u in K, (1 - Real.cos u) * u ^ (-1 - α) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint.mono_set hK_sub) measurableSet_Icc fun u hu ↦ ?_
    have hu0 : 0 < u := hK_sub hu
    have hcos :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (hu.2.trans (by linarith [Real.pi_pos]))
    have hrpow : (Real.pi ^ (1 + α))⁻¹ ≤ u ^ (-1 - α) := by
      rw [show -1 - α = -(1 + α) by ring, Real.rpow_neg hu0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _) (Real.rpow_le_rpow hu0.le hu.2 (by linarith))
    nlinarith [inv_pos.mpr (Real.rpow_pos_of_pos Real.pi_pos (1 + α))]
  have h2 : ∫ u in K, (1 - Real.cos u) * u ^ (-1 - α) ≤ symmStableConst α :=
    setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (Real.rpow_nonneg (le_of_lt hu) _))
      (Eventually.of_forall hK_sub)
  have h0 : 0 < ∫ u in K, (Real.pi ^ (1 + α))⁻¹ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
    exact mul_pos (by linarith [Real.pi_pos]) (inv_pos.mpr (Real.rpow_pos_of_pos Real.pi_pos _))
  exact h0.trans_le (h1.trans h2)

private lemma integral_one_sub_cos_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (w : ℝ) :
    ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * w)) * r ^ (-1 - α) = symmStableConst α * |w| ^ α := by
  have hpos : ∀ {c : ℝ}, 0 < c →
      ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * c)) * r ^ (-1 - α) = symmStableConst α * c ^ α := by
    intro c hc
    let L : ℝ →ₗ[ℝ] ℝ := c • LinearMap.id
    have hdet : LinearMap.det L = c := by simp [L]
    have hmap : Measure.map (fun r : ℝ ↦ r * c) (volume : Measure ℝ) =
        ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
      rw [show (fun r : ℝ ↦ r * c) = L from funext fun r ↦ by simp [L, mul_comm],
        Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℝ) (hdet ▸ hc.ne'), hdet,
        abs_of_pos (inv_pos.mpr hc)]
    let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun u ↦ (1 - Real.cos u) * u ^ (-1 - α)
    have hg_meas : AEStronglyMeasurable g (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)) :=
      ((integrableOn_symmStableIntegrand hα0 hα2).integrable_indicator
        measurableSet_Ioi).smul_measure ENNReal.ofReal_ne_top |>.aestronglyMeasurable
    have hchg : ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * c)) * (r * c) ^ (-1 - α) =
        c⁻¹ * symmStableConst α := by
      have h1 : ∫ u, g u ∂(Measure.map (fun r : ℝ ↦ r * c) (volume : Measure ℝ)) =
          c⁻¹ * symmStableConst α := by
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), smul_eq_mul,
          integral_indicator measurableSet_Ioi, symmStableConst]
      rw [integral_map (by fun_prop) (hmap ▸ hg_meas)] at h1
      rw [← integral_indicator measurableSet_Ioi]
      exact (integral_congr_ae (ae_of_all _ fun r ↦ by
        by_cases hr : 0 < r
        · dsimp only [g]; rw [Set.indicator_of_mem hr, Set.indicator_of_mem (mul_pos hr hc)]
        · dsimp only [g]; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem
            fun h : 0 < r * c ↦ hr (pos_of_mul_pos_left h hc.le)])).trans h1
    have hpull : ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * c)) * (r * c) ^ (-1 - α) =
        c ^ (-1 - α) * ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * c)) * r ^ (-1 - α) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [Real.mul_rpow hr.out.le hc.le]; ring
    rw [hpull] at hchg
    calc ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * c)) * r ^ (-1 - α)
        = c ^ (1 + α) * (c ^ (-1 - α) *
            ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * c)) * r ^ (-1 - α)) := by
          rw [← mul_assoc, ← Real.rpow_add hc, show (1 + α) + (-1 - α) = 0 by ring,
            Real.rpow_zero, one_mul]
      _ = symmStableConst α * c ^ α := by
          rw [hchg, ← mul_assoc, mul_comm _ (symmStableConst α), ← Real.rpow_neg_one c,
            ← Real.rpow_add hc, show (1 + α) + -1 = α by ring]
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · rw [abs_of_neg hw, ← hpos (neg_pos.mpr hw)]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [mul_neg, Real.cos_neg]
  · simp [Real.zero_rpow hα0.ne']
  · rw [abs_of_pos hw, hpos hw]

private def sphereAntipode {d : ℕ} (ξ : Sph d) : Sph d := ⟨-ξ.1, by simp⟩

private lemma measurable_sphereAntipode {d : ℕ} : Measurable (sphereAntipode (d := d)) :=
  ((continuous_neg.comp continuous_subtype_val).subtype_mk _).measurable

private def symmSphereMeasure {d : ℕ} (μ : Measure (Sph d)) : Measure (Sph d) :=
  (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • μ.map sphereAntipode

private lemma isFiniteMeasure_symmSphereMeasure {d : ℕ} (μ : Measure (Sph d))
    [IsFiniteMeasure μ] : IsFiniteMeasure (symmSphereMeasure μ) := ⟨by
  rw [symmSphereMeasure, add_apply, smul_apply, smul_apply,
    Measure.map_apply measurable_sphereAntipode .univ, smul_eq_mul, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (measure_lt_top μ _),
    ENNReal.mul_lt_top (by norm_num) (by simp [measure_lt_top])⟩⟩

private lemma map_sphereAntipode_symmSphereMeasure {d : ℕ} (μ : Measure (Sph d)) :
    (symmSphereMeasure μ).map sphereAntipode = symmSphereMeasure μ := by
  have hinv : (sphereAntipode (d := d)) ∘ sphereAntipode = id :=
    funext fun ξ ↦ Subtype.ext (neg_neg ξ.1)
  rw [symmSphereMeasure, Measure.map_add _ _ measurable_sphereAntipode,
    Measure.map_smul _ measurable_sphereAntipode.aemeasurable,
    Measure.map_smul _ measurable_sphereAntipode.aemeasurable,
    Measure.map_map measurable_sphereAntipode measurable_sphereAntipode, hinv, Measure.map_id,
    add_comm]

private def radialStableMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦
    ENNReal.ofReal ((symmStableConst α)⁻¹ * r ^ (-1 - α))

private def unpolarMap {d : ℕ} (p : ℝ × Sph d) : Euc d := p.1 • p.2.1

private lemma measurable_unpolarMap {d : ℕ} : Measurable (unpolarMap (d := d)) :=
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable

private lemma isLevyMeasure_symmStableSphere {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    IsLevyMeasure (((radialStableMeasure α).prod (symmSphereMeasure μ)).map unpolarMap) := by
  have := isFiniteMeasure_symmSphereMeasure μ
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply measurable_unpolarMap isClosed_singleton.measurableSet,
      show unpolarMap ⁻¹' {(0 : Euc d)} = {(0 : ℝ)} ×ˢ (univ : Set (Sph d)) by
        ext ⟨r, ξ⟩; simp [unpolarMap, show ξ.1 ≠ 0 from
          norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ξ.2]; norm_num)],
      Measure.prod_prod]
    have hr0 : radialStableMeasure α {0} = 0 := by
      rw [radialStableMeasure, withDensity_apply _ isClosed_singleton.measurableSet,
        Measure.restrict_restrict isClosed_singleton.measurableSet,
        show ({(0 : ℝ)} ∩ Ioi 0 : Set ℝ) = ∅ by ext; simp, Measure.restrict_empty,
        lintegral_zero_measure]
    rw [hr0, zero_mul]
  · rw [lintegral_map (by fun_prop) measurable_unpolarMap]
    simp_rw [show ∀ p : ℝ × Sph d, min (‖unpolarMap p‖ ^ 2) 1 = min (p.1 ^ 2) 1 from fun ⟨r, ξ⟩ ↦ by
      rw [unpolarMap, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp ξ.2, mul_one,
        sq_abs]]
    have hm := lintegral_map (μ := (radialStableMeasure α).prod (symmSphereMeasure μ))
      (f := fun r : ℝ ↦ ENNReal.ofReal (min (r ^ 2) 1)) (by fun_prop) measurable_fst
    rw [Measure.map_fst_prod, lintegral_smul_measure, smul_eq_mul] at hm
    rw [← hm]
    refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
    rw [radialStableMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have hc : 0 ≤ (symmStableConst α)⁻¹ := inv_nonneg.mpr (symmStableConst_pos hα0 hα2).le
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)).trans_lt
      ((integrableOn_min_sq_mul_rpow hα0 hα2).const_mul (symmStableConst α)⁻¹).hasFiniteIntegral
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg hr.out.le _)),
      Real.eNorm_eq_ofReal (mul_nonneg hc (mul_nonneg (le_min (sq_nonneg r) zero_le_one)
        (Real.rpow_nonneg hr.out.le _)))]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- Pure-jump symmetric $\alpha$-stable unit-ball Lévy triplet on $\mathbb{R}^d$ ($\alpha \in
(0, 2)$) built from a finite measure $\mu$ on the unit sphere $S^{d-1}$ by antipodal
symmetrization and normalized radial $r^{-1-\alpha}\,dr$ integration. -/
def BallLevyTriplet.symmStableSphere {d : ℕ} (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ] :
    BallLevyTriplet d :=
  ⟨0, Matrix.PosSemidef.zero, 0,
    ((radialStableMeasure α).prod (symmSphereMeasure μ)).map unpolarMap,
    isLevyMeasure_symmStableSphere hα0 hα2 μ⟩

/-- Zero covariance of `BallLevyTriplet.symmStableSphere`. -/
@[simp, grind =]
theorem BallLevyTriplet.symmStableSphere_cov {d : ℕ} (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ] :
    (BallLevyTriplet.symmStableSphere α hα0 hα2 μ).cov = 0 := by rfl

/-- Zero drift of `BallLevyTriplet.symmStableSphere`. -/
@[simp, grind =]
theorem BallLevyTriplet.symmStableSphere_drift {d : ℕ} (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ] :
    (BallLevyTriplet.symmStableSphere α hα0 hα2 μ).drift = 0 := by rfl

/-- Explicit spherical spectral representation
$\psi(x) = \int_{S^{d-1}} |\langle x, \xi\rangle|^\alpha\,d\mu(\xi)$ of
`BallLevyTriplet.symmStableSphere`. -/
@[simp, grind =]
theorem BallLevyTriplet.charExponent_symmStableSphere {d : ℕ} (α : ℝ) (hα0 : 0 < α)
    (hα2 : α < 2) (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsFiniteMeasure μ] (x : EuclideanSpace ℝ (Fin d)) :
    (BallLevyTriplet.symmStableSphere α hα0 hα2 μ).charExponent x =
      ((∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |⟪x, ξ.1⟫| ^ α ∂μ : ℝ) : ℂ) := by
  let τ := BallLevyTriplet.symmStableSphere α hα0 hα2 μ
  have := isFiniteMeasure_symmSphereMeasure μ
  have : SigmaFinite (radialStableMeasure α) :=
    SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  have hmap_neg : τ.levyMeasure.map Neg.neg = τ.levyMeasure := by
    change (((radialStableMeasure α).prod (symmSphereMeasure μ)).map unpolarMap).map Neg.neg =
      ((radialStableMeasure α).prod (symmSphereMeasure μ)).map unpolarMap
    rw [Measure.map_map measurable_neg measurable_unpolarMap,
      show (Neg.neg ∘ unpolarMap (d := d)) = unpolarMap ∘ Prod.map id sphereAntipode from
        funext fun ⟨_, _⟩ ↦ by simp [unpolarMap, sphereAntipode],
      ← Measure.map_map measurable_unpolarMap (measurable_id.prodMap measurable_sphereAntipode),
      ← Measure.map_prod_map _ _ measurable_id measurable_sphereAntipode, Measure.map_id,
      map_sphereAntipode_symmSphereMeasure]
  have hsym_exp : τ.charExponent (-x) = τ.charExponent x := by
    rw [τ.charExponent_def (-x), τ.charExponent_def x]
    simp only [τ, BallLevyTriplet.symmStableSphere_cov, BallLevyTriplet.symmStableSphere_drift,
      neg_zero, ballLevyExponent_def, inner_zero_left, Complex.ofReal_zero, mul_zero,
      Matrix.zero_mulVec, dotProduct_zero, add_zero, zero_add]
    have hker : ∀ s : Euc d, ballLevyIntegrand (-x) s = ballLevyIntegrand x (-s) := fun s ↦ by
      rw [ballLevyIntegrand_def, ballLevyIntegrand_def, inner_neg_left, ← inner_neg_right]
      by_cases hs : s ∈ Metric.ball (0 : Euc d) 1
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (by simpa using hs),
          inner_neg_left, ← inner_neg_right]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (by simpa using hs)]
    simp_rw [hker]
    have hint := (τ.isLevyMeasure.integrable_ballLevyIntegrand x).aestronglyMeasurable
    conv_rhs => rw [← hmap_neg, integral_map measurable_neg.aemeasurable (hmap_neg.symm ▸ hint)]
  have hreal : τ.charExponent x = ((τ.charExponent x).re : ℂ) := by
    have hconj : conj (τ.charExponent x) = τ.charExponent x := by
      change star (τ.charExponent x) = τ.charExponent x
      rw [← τ.charExponent_neg x, hsym_exp]
    have him := congrArg Complex.im hconj; simp only [Complex.conj_im] at him
    exact Complex.ext rfl (by simp; linarith)
  rw [hreal]; congr 1; rw [τ.re_charExponent_eq x]
  simp only [τ, BallLevyTriplet.symmStableSphere_cov, Matrix.zero_mulVec, dotProduct_zero,
    mul_zero, zero_add]
  have hprod_int : Integrable (fun p : ℝ × Sph d ↦ 1 - Real.cos ⟪x, unpolarMap p⟫)
      ((radialStableMeasure α).prod (symmSphereMeasure μ)) :=
    (integrable_map_measure (by fun_prop) measurable_unpolarMap.aemeasurable).mp
      ((isLevyMeasure_symmStableSphere hα0 hα2 μ).integrable_one_sub_cos x)
  change ∫ s, (1 - Real.cos ⟪x, s⟫)
      ∂(((radialStableMeasure α).prod (symmSphereMeasure μ)).map unpolarMap) = _
  rw [integral_map measurable_unpolarMap.aemeasurable (by fun_prop),
    integral_prod_symm _ hprod_int]
  have hinner_eval : ∀ ξ : Sph d,
      ∫ r, (1 - Real.cos ⟪x, unpolarMap (r, ξ)⟫) ∂radialStableMeasure α = |⟪x, ξ.1⟫| ^ α :=
    fun ξ ↦ by
      rw [radialStableMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), show ∫ r in Ioi (0 : ℝ),
          (ENNReal.ofReal ((symmStableConst α)⁻¹ * r ^ (-1 - α))).toReal •
            (1 - Real.cos ⟪x, unpolarMap (r, ξ)⟫) = (symmStableConst α)⁻¹ *
              ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * ⟪x, ξ.1⟫)) * r ^ (-1 - α) by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (symmStableConst_pos hα0 hα2).le)
            (Real.rpow_nonneg hr.out.le _)), unpolarMap, real_inner_smul_right, smul_eq_mul]
          ring,
        integral_one_sub_cos_mul_rpow hα0 hα2 ⟪x, ξ.1⟫, ← mul_assoc,
        inv_mul_cancel₀ (symmStableConst_pos hα0 hα2).ne', one_mul]
  simp_rw [hinner_eval]
  have hcont : Continuous fun ξ : Sph d ↦ |⟪x, ξ.1⟫| ^ α :=
    Continuous.rpow_const (continuous_const.inner continuous_subtype_val).abs fun _ ↦ Or.inr hα0.le
  have hint_μ : Integrable (fun ξ : Sph d ↦ |⟪x, ξ.1⟫| ^ α) μ :=
    Integrable.of_bound hcont.aestronglyMeasurable (‖x‖ ^ α) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        ((abs_real_inner_le_norm x ξ.1).trans_eq (by rw [mem_sphere_zero_iff_norm.mp ξ.2, mul_one]))
        hα0.le)
  have : IsFiniteMeasure (μ.map sphereAntipode) :=
    ⟨by rw [Measure.map_apply measurable_sphereAntipode .univ]; exact measure_lt_top μ _⟩
  have hint_map : Integrable (fun ξ : Sph d ↦ |⟪x, ξ.1⟫| ^ α) (μ.map sphereAntipode) :=
    (integrable_map_measure hcont.aestronglyMeasurable measurable_sphereAntipode.aemeasurable).mpr
      (by simpa [Function.comp_def, sphereAntipode] using hint_μ)
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [symmSphereMeasure, integral_add_measure (hint_μ.smul_measure hhalf)
    (hint_map.smul_measure hhalf), integral_smul_measure, integral_smul_measure,
    integral_map measurable_sphereAntipode.aemeasurable hcont.aestronglyMeasurable,
    show (∫ ξ : Sph d, |⟪x, (sphereAntipode ξ).1⟫| ^ α ∂μ) = ∫ ξ : Sph d, |⟪x, ξ.1⟫| ^ α ∂μ from
      integral_congr_ae (ae_of_all _ fun ξ ↦ by simp [sphereAntipode])]
  norm_num [smul_eq_mul]; ring

/-- The coordinate process under
`levyTripletProcessMeasure (BallLevyTriplet.symmStableSphere α hα0 hα2 μ)` is symmetric. -/
theorem isSymmetricLevyProcess_symmStableSphere {d : ℕ} (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ] :
    IsSymmetricLevyProcess
      (levyTripletProcessMeasure (BallLevyTriplet.symmStableSphere α hα0 hα2 μ))
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  have hLP := isLevyProcessInProb_levyTripletProcess (BallLevyTriplet.symmStableSphere α hα0 hα2 μ)
  refine hLP.isSymmetricLevyProcess_iff_im_eq_zero.mpr fun x ↦ ?_
  rw [levyCharExponent_levyTripletProcess, BallLevyTriplet.charExponent_symmStableSphere]
  exact Complex.ofReal_im _

/-- The coordinate process under
`levyTripletProcessMeasure (BallLevyTriplet.symmStableSphere α hα0 hα2 μ)` is strictly
$\alpha$-stable. -/
theorem isAlphaStableLevyProcess_symmStableSphere {d : ℕ} (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ] :
    IsAlphaStableLevyProcess α
      (levyTripletProcessMeasure (BallLevyTriplet.symmStableSphere α hα0 hα2 μ))
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  have hLP := isLevyProcessInProb_levyTripletProcess (BallLevyTriplet.symmStableSphere α hα0 hα2 μ)
  refine (hLP.isAlphaStableLevyProcess_iff_levyCharExponent_smul hα0).mpr fun r hr x ↦ ?_
  rw [levyCharExponent_levyTripletProcess, BallLevyTriplet.charExponent_symmStableSphere,
    BallLevyTriplet.charExponent_symmStableSphere, ← Complex.ofReal_mul, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    dsimp only; rw [real_inner_smul_left, abs_mul, abs_of_nonneg hr,
      Real.mul_rpow hr (abs_nonneg _)])

private def scaleLevyTriplet {d : ℕ} (c : ℝ≥0) (σ : LevyTriplet d) : LevyTriplet d :=
  ⟨(c : ℝ) • σ.drift, (c : ℝ) • σ.cov, σ.cov_posSemidef.smul c.2,
    (c : ℝ≥0∞) • σ.levyMeasure, σ.isLevyMeasure.smul c⟩

private lemma levyKhintchineSemigroup_scaleLevyTriplet_one {d : ℕ} (c : ℝ≥0) (σ : LevyTriplet d) :
    levyKhintchineSemigroup (scaleLevyTriplet c σ) 1 = levyKhintchineSemigroup σ c := by
  refine levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_
  rw [charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
    levyKhintchineExponent_def, levyKhintchineExponent_def]
  simp only [scaleLevyTriplet, real_inner_smul_left, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, Complex.ofReal_mul]
  congr 1; ring

private def polarVec {d : ℕ} [NeZero d] (y : Euc d) : Euc d :=
  if ‖y‖ = 0 then EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ) else ‖y‖⁻¹ • y

private def polarDir {d : ℕ} [NeZero d] (y : Euc d) : Sph d :=
  ⟨polarVec y, by
    rw [mem_sphere_zero_iff_norm, polarVec]
    split_ifs with hy; · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hy]⟩

private lemma measurable_polarDir {d : ℕ} [NeZero d] : Measurable (polarDir (d := d)) :=
  (Measurable.ite (isClosed_singleton.measurableSet.preimage continuous_norm.measurable)
    measurable_const (continuous_norm.measurable.inv.smul measurable_id)).subtype_mk

private def polarMap {d : ℕ} [NeZero d] (y : Euc d) : ℝ × Sph d := (‖y‖, polarDir y)

private lemma measurable_polarMap {d : ℕ} [NeZero d] : Measurable (polarMap (d := d)) :=
  continuous_norm.measurable.prodMk measurable_polarDir

private lemma polarDecomposition_of_smul_scaling {d : ℕ} [NeZero d] {α : ℝ} (hα0 : 0 < α)
    {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (hscale : ∀ {r : ℝ}, 0 < r → ν.map (fun y ↦ r • y) = ENNReal.ofReal (r ^ α) • ν) :
    ν = (((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun r ↦ ENNReal.ofReal (α * r ^ (-1 - α))).prod
      ((ν.restrict {y : Euc d | 1 ≤ ‖y‖}).map polarDir)).map unpolarMap := by
  let lam0 : Measure (Sph d) := (ν.restrict {y : Euc d | 1 ≤ ‖y‖}).map polarDir
  have := hν.isFiniteMeasure_restrict_norm_ge zero_lt_one
  have : IsFiniteMeasure lam0 :=
    ⟨by rw [Measure.map_apply measurable_polarDir .univ]; exact measure_lt_top _ _⟩
  let ρ₀ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity
    fun r ↦ ENNReal.ofReal (α * r ^ (-1 - α))
  let M₁ : Measure (ℝ × Sph d) := ν.map polarMap
  let M₂ : Measure (ℝ × Sph d) := ρ₀.prod lam0
  have hρ_Ici : ∀ {a : ℝ}, 0 < a → ρ₀ (Ici a) = ENNReal.ofReal (a ^ (-α)) := fun {a} ha ↦ by
    rw [withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr ha),
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1) ha).const_mul α
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono
      fun r hr ↦ mul_nonneg hα0.le (Real.rpow_nonneg (ha.trans hr.out).le _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -1 - α < -1) ha]
    congr 1; rw [show -1 - α + 1 = -α by ring]; field_simp [hα0.ne']
  have hM₁_Ici : ∀ {a : ℝ}, 0 < a → ∀ {B : Set (Sph d)}, MeasurableSet B →
      M₁ (Ici a ×ˢ B) = ENNReal.ofReal (a ^ (-α)) * lam0 B := fun {a} ha {B} hB ↦ by
    have h1 : MeasurableSet {y : Euc d | 1 ≤ ‖y‖ ∧ polarDir y ∈ B} :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter (measurable_polarDir hB)
    have hsc := congrArg (fun m : Measure (Euc d) ↦ m {y : Euc d | 1 ≤ ‖y‖ ∧ polarDir y ∈ B})
      (hscale (inv_pos.mpr ha))
    rw [Measure.map_apply (measurable_const_smul a⁻¹) h1, smul_apply, smul_eq_mul,
      Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] at hsc
    have hpre : (fun z : Euc d ↦ a⁻¹ • z) ⁻¹' {y : Euc d | 1 ≤ ‖y‖ ∧ polarDir y ∈ B} =
        polarMap ⁻¹' (Ici a ×ˢ B) := by
      ext z; simp only [mem_preimage, mem_ofPred_eq, polarMap, mem_prod, mem_Ici, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul, one_le_div ha]
      refine and_congr_right fun hge ↦ ?_
      have hz0 : ‖z‖ ≠ 0 := ne_of_gt (ha.trans_le hge)
      have haz0 : ‖a⁻¹ • z‖ ≠ 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
        exact mul_ne_zero (inv_ne_zero ha.ne') hz0
      rw [show polarDir (a⁻¹ • z) = polarDir z from Subtype.ext (by
        dsimp only [polarDir, polarVec]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h haz0, ite_eq_right_iff.mpr fun h ↦ absurd h hz0,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_inv_rev, inv_inv, smul_smul]
        congr 1; field_simp [ha.ne'])]
    have hlam : ν {y : Euc d | 1 ≤ ‖y‖ ∧ polarDir y ∈ B} = lam0 B := by
      rw [Measure.map_apply measurable_polarDir hB, Measure.restrict_apply (measurable_polarDir hB),
        Set.inter_comm]; rfl
    dsimp only [M₁]
    rw [Measure.map_apply measurable_polarMap (measurableSet_Ici.prod hB), ← hpre, hsc, hlam]
  have hrestrict_eq : ∀ {ε : ℝ}, 0 < ε →
      M₁.restrict (Ici ε ×ˢ univ) = M₂.restrict (Ici ε ×ˢ univ) := fun {ε} hε ↦ by
    have : IsFiniteMeasure (M₁.restrict (Ici ε ×ˢ univ)) := ⟨by
      rw [Measure.restrict_apply_univ, Measure.map_apply measurable_polarMap
        (measurableSet_Ici.prod .univ), show polarMap ⁻¹' (Ici ε ×ˢ (univ : Set (Sph d))) =
          {y : Euc d | ε ≤ ‖y‖} by ext; simp [polarMap]]
      exact hν.measure_norm_ge_lt_top hε⟩
    refine Measure.ext_prod fun {s} {B} hs hB ↦ ?_
    let N₁ := (M₁.restrict (Ici ε ×ˢ univ)).restrict (univ ×ˢ B)
    let N₂ := (M₂.restrict (Ici ε ×ˢ univ)).restrict (univ ×ˢ B)
    have hm : N₁.fst = N₂.fst := Measure.ext_of_Ici N₁.fst N₂.fst fun a ↦ by
      have hrect : ∀ M : Measure (ℝ × Sph d),
          ((M.restrict (Ici ε ×ˢ univ)).restrict (univ ×ˢ B)).fst (Ici a) =
            M (Ici (max a ε) ×ˢ B) := fun M ↦ by
        rw [Measure.fst_apply measurableSet_Ici, Measure.restrict_apply
          (measurable_fst measurableSet_Ici), Measure.restrict_apply
          ((measurable_fst measurableSet_Ici).inter (MeasurableSet.univ.prod hB))]
        congr 1; ext ⟨_, _⟩; simp [max_le_iff]; tauto
      have hmax : 0 < max a ε := lt_of_lt_of_le hε (le_max_right a ε)
      rw [hrect M₁, hrect M₂, hM₁_Ici hmax hB, Measure.prod_prod, hρ_Ici hmax]
    have hrect_s : ∀ M : Measure (ℝ × Sph d),
        ((M.restrict (Ici ε ×ˢ univ)).restrict (univ ×ˢ B)).fst s =
          M.restrict (Ici ε ×ˢ univ) (s ×ˢ B) := fun M ↦ by
      rw [Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.restrict_apply ((measurable_fst hs).inter (MeasurableSet.univ.prod hB)),
        Measure.restrict_apply (hs.prod hB)]
      congr 1; ext ⟨_, _⟩; simp
    simpa only [N₁, N₂, hrect_s] using congrArg (fun m ↦ m s) hm
  have hM_eq : M₁ = M₂ := by
    ext A hA
    let E : ℕ → Set (ℝ × Sph d) := fun n ↦ Ici (1 / ((n : ℝ) + 1)) ×ˢ univ
    have hE_mono : Monotone E := fun m n hmn ⟨_, _⟩ hr ↦
      ⟨(one_div_le_one_div (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hmn 1) |>.trans hr.1, trivial⟩
    have hE_union : (⋃ n, E n) = Ioi (0 : ℝ) ×ˢ univ := by
      ext ⟨r, _⟩; simp only [E, mem_iUnion, mem_prod, mem_Ici, mem_univ, and_true, mem_Ioi]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn, fun hr ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
      exact ⟨n, (one_div_lt hr (by positivity)).mp (hn.trans (by linarith)) |>.le⟩
    have hnull₁ : M₁ (A ∩ (Ioi (0 : ℝ) ×ˢ univ)ᶜ) = 0 := measure_mono_null inter_subset_right <| by
      rw [Measure.map_apply measurable_polarMap (isOpen_Ioi.measurableSet.prod .univ).compl,
        show polarMap ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set (Sph d)))ᶜ = {(0 : Euc d)} by
          ext y; simp only [polarMap, mem_preimage, mem_compl_iff, mem_prod, mem_Ioi, mem_univ,
            and_true, not_lt, mem_singleton_iff]
          exact ⟨fun h ↦ norm_eq_zero.mp (le_antisymm h (norm_nonneg y)), fun h ↦ by simp [h]⟩]
      exact hν.measure_singleton_zero
    have hnull₂ : M₂ (A ∩ (Ioi (0 : ℝ) ×ˢ univ)ᶜ) = 0 := measure_mono_null inter_subset_right <| by
      rw [show (Ioi (0 : ℝ) ×ˢ (univ : Set (Sph d)))ᶜ = (Iic 0) ×ˢ univ by ext ⟨_, _⟩; simp,
        Measure.prod_prod, show ρ₀ (Iic 0) = 0 by
          rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
            show (Iic (0 : ℝ) ∩ Ioi 0) = ∅ by ext; simp, Measure.restrict_empty,
            lintegral_zero_measure], zero_mul]
    have hsplit : ∀ M : Measure (ℝ × Sph d),
        M (A ∩ (Ioi (0 : ℝ) ×ˢ univ)ᶜ) = 0 → M A = ⨆ n, M.restrict (E n) A := fun M hnull ↦ by
      have hmono_A : Monotone fun n ↦ A ∩ E n := fun m n hmn ↦ inter_subset_inter_right A
        (hE_mono hmn)
      rw [← measure_inter_add_sdiff A (isOpen_Ioi.measurableSet.prod .univ),
        show A \ (Ioi (0 : ℝ) ×ˢ univ) = A ∩ (Ioi (0 : ℝ) ×ˢ univ)ᶜ from rfl, hnull, add_zero,
        ← hE_union, inter_iUnion, tendsto_nhds_unique (tendsto_measure_iUnion_atTop hmono_A)
          (tendsto_atTop_iSup fun m n hmn ↦ measure_mono (hmono_A hmn))]
      exact iSup_congr fun n ↦ (Measure.restrict_apply hA).symm
    rw [hsplit M₁ hnull₁, hsplit M₂ hnull₂]
    exact iSup_congr fun n ↦ by rw [hrestrict_eq (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  have hunpolar : M₁.map unpolarMap = ν := by
    rw [Measure.map_map measurable_unpolarMap measurable_polarMap, Measure.map_congr
      (show (unpolarMap ∘ polarMap) =ᵐ[ν] id by
        filter_upwards [ae_iff.mpr (by simpa using hν.measure_singleton_zero :
          ν {y : Euc d | ¬ y ≠ 0} = 0)] with y hy
        simp [Function.comp_apply, unpolarMap, polarMap, polarDir, polarVec,
          norm_ne_zero_iff.mpr hy, smul_smul]), Measure.map_id]
  exact (hM_eq ▸ hunpolar).symm

/-- **Lévy–Khintchine Characterization of Symmetric $\alpha$-Stable Lévy Processes**
($\alpha \in (0, 2)$): a symmetric Lévy process in probability $X$ on $\mathbb{R}^d$ is strictly
$\alpha$-stable if and only if there exists an antipodally symmetric finite spectral measure $\mu$
on the unit sphere $S^{d-1}$ such that
$\mathbb{E}[e^{i\langle x, X_t\rangle}] = \exp\bigl(-t \int_{S^{d-1}} |\langle x, \xi\rangle|^\alpha
\,d\mu(\xi)\bigr)$ for all $t \ge 0$ and $x \in \mathbb{R}^d$. -/
theorem IsSymmetricLevyProcess.isAlphaStableLevyProcess_iff
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSymmetricLevyProcess P X) :
    IsAlphaStableLevyProcess α P X ↔
      ∃ μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        IsFiniteMeasure μ ∧
        (∀ B, MeasurableSet B →
          μ ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            ⟨-ξ.1, by simp⟩) ⁻¹' B) = μ B) ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
          ∫ ω, Complex.exp (Complex.I * (⟪x, X t ω⟫ : ℂ)) ∂P =
            Complex.exp (-((t * ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              |⟪x, ξ.1⟫| ^ α ∂μ : ℝ) : ℂ)) := by
  have hLP := hX.isLevyProcessInProb
  have hP : IsProbabilityMeasure P := hLP.isProbabilityMeasure
  constructor
  · intro hstable
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨0, inferInstance, fun _ _ ↦ rfl, fun t _ x ↦ ?_⟩
      obtain rfl : x = 0 := Subsingleton.elim x 0; simp
    · have : NeZero d := ⟨Nat.ne_of_gt hd⟩
      let τ := BallLevyTriplet.ofLevyProcess hLP
      let σ := τ.toLevyTriplet
      have hlaw : ∀ (s : ℝ≥0), Measure.map (X s) P = levyKhintchineSemigroup σ s := fun s ↦ by
        have hms := hLP.measurable_eval s.coe_nonneg
        have := (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).mpr hP
        refine levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_
        have hcf : charFun (Measure.map (X s) P) u =
            ∫ ω, Complex.exp (Complex.I * (⟪u, X s ω⟫ : ℂ)) ∂P := by
          rw [charFun_apply, integral_map hms.aemeasurable (by fun_prop)]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only; rw [real_inner_comm, mul_comm])
        rw [hcf, hLP.charFun_eq_exp_neg_mul_ofLevyProcess s.coe_nonneg u,
          τ.levyKhintchineExponent_toLevyTriplet u]
        congr 1; ring
      have htrip_eq : ∀ (s : ℝ≥0) (L : Euc d →ₗ[ℝ] Euc d),
          Measure.map (X s) P = Measure.map (fun ω ↦ L (X 1 ω)) P →
            scaleLevyTriplet s σ = σ.mapLinear L := fun s L hmap ↦ by
        have h2 : Measure.map (fun ω ↦ L (X 1 ω)) P = (Measure.map (X 1) P).map L := by
          rw [Measure.map_map L.continuous_of_finiteDimensional.measurable
            (hLP.measurable_eval zero_le_one)]; rfl
        rw [hlaw s, ← levyKhintchineSemigroup_scaleLevyTriplet_one, h2,
          show (1 : ℝ) = ((1 : ℝ≥0) : ℝ) from rfl, hlaw 1,
          levyKhintchineSemigroup_map_linearMap σ L 1] at hmap
        exact (ofInfinitelyDivisible_levyKhintchineSemigroup_one _).symm.trans
          (ofInfinitelyDivisible_eq _ hmap)
      have hscale_trip : ∀ {r : ℝ} (hr : 0 < r),
          scaleLevyTriplet ⟨r ^ α, by positivity⟩ σ = σ.mapLinear (r • LinearMap.id) :=
        fun {r} hr ↦ htrip_eq ⟨r ^ α, by positivity⟩ (r • LinearMap.id) <| by
          have hrpow : (r ^ α) ^ (1 / α) = r := by
            rw [← Real.rpow_mul hr.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
          have hev := hstable.map_eval_eq (by positivity : 0 ≤ r ^ α)
          rwa [hrpow] at hev
      have hcov0 : τ.cov = 0 := by
        have h2 := congrArg LevyTriplet.cov (hscale_trip zero_lt_two)
        rw [LevyTriplet.mapLinear_cov] at h2
        have hmat : (Matrix.of fun i j : Fin d ↦
            ((2 : ℝ) • LinearMap.id : Euc d →ₗ[ℝ] Euc d) (EuclideanSpace.single j (1 : ℝ)) i) =
              (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext i j; simp [EuclideanSpace.single, Matrix.one_apply]
        simp only [scaleLevyTriplet, σ, BallLevyTriplet.toLevyTriplet_cov, hmat,
          Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_smul] at h2
        change ((2 : ℝ) ^ α) • τ.cov = ((2 : ℝ) * 2) • τ.cov at h2
        have hsub : ((2 : ℝ) ^ α - 4) • τ.cov = 0 := by
          rw [sub_smul, h2, show (2 : ℝ) * 2 = 4 by norm_num, sub_self]
        exact (smul_eq_zero.mp hsub).resolve_left <| sub_ne_zero.mpr <| ne_of_lt <|
          (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα2).trans_eq (by norm_num)
      have hscale_ν : ∀ {r : ℝ}, 0 < r →
          τ.levyMeasure.map (fun y ↦ r • y) = ENNReal.ofReal (r ^ α) • τ.levyMeasure :=
        fun {r} hr ↦ by
          have hrα : 0 ≤ r ^ α := by positivity
          let c : ℝ≥0 := ⟨r ^ α, hrα⟩
          have hm := congrArg LevyTriplet.levyMeasure (hscale_trip hr)
          simp only [scaleLevyTriplet, σ, BallLevyTriplet.toLevyTriplet_levyMeasure,
            LevyTriplet.mapLinear_levyMeasure] at hm
          have h0 : (τ.levyMeasure.map (fun y : Euc d ↦ r • y)) {0} = 0 := by
            rw [Measure.map_apply (measurable_const_smul r) isClosed_singleton.measurableSet,
              show (fun y : Euc d ↦ r • y) ⁻¹' {0} = {0} by ext; simp [hr.ne']]
            exact τ.isLevyMeasure.measure_singleton_zero
          have hrest : (τ.levyMeasure.map (fun y : Euc d ↦ r • y)).restrict {0}ᶜ =
              τ.levyMeasure.map (fun y : Euc d ↦ r • y) :=
            Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using h0))
          change (c : ℝ≥0∞) • τ.levyMeasure =
            (τ.levyMeasure.map (fun y : Euc d ↦ r • y)).restrict {0}ᶜ at hm
          rw [show (c : ℝ≥0∞) = ENNReal.ofReal (r ^ α) from
            (ENNReal.ofReal_eq_coe_nnreal hrα).symm, hrest] at hm
          exact hm.symm
      have hsym_ν : τ.levyMeasure.map Neg.neg = τ.levyMeasure := by
        have hm := congrArg LevyTriplet.levyMeasure
          (htrip_eq 1 (-LinearMap.id) (by simpa using (hX.map_neg_eq zero_le_one).symm))
        simp only [scaleLevyTriplet, σ, BallLevyTriplet.toLevyTriplet_levyMeasure,
          LevyTriplet.mapLinear_levyMeasure, ENNReal.coe_one, one_smul] at hm
        have hneg_fn : ((-LinearMap.id : Euc d →ₗ[ℝ] Euc d) : Euc d → Euc d) = Neg.neg := by
          ext; simp
        rw [hneg_fn] at hm
        have h0 : (τ.levyMeasure.map Neg.neg) {0} = 0 := by
          rw [Measure.map_apply measurable_neg isClosed_singleton.measurableSet]
          simpa using τ.isLevyMeasure.measure_singleton_zero
        exact (hm.trans (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using h0)))).symm
      let lam0 : Measure (Sph d) := (τ.levyMeasure.restrict {y : Euc d | 1 ≤ ‖y‖}).map polarDir
      have := τ.isLevyMeasure.isFiniteMeasure_restrict_norm_ge zero_lt_one
      have : IsFiniteMeasure lam0 :=
        ⟨by rw [Measure.map_apply measurable_polarDir .univ]; exact measure_lt_top _ _⟩
      have hlam_sym : ∀ B, MeasurableSet B → lam0 (sphereAntipode ⁻¹' B) = lam0 B := fun B hB ↦ by
        have hS : MeasurableSet {y : Euc d | 1 ≤ ‖y‖} :=
          (isClosed_le continuous_const continuous_norm).measurableSet
        rw [Measure.map_apply measurable_polarDir (measurable_sphereAntipode hB),
          Measure.map_apply measurable_polarDir hB,
          Measure.restrict_apply (measurable_polarDir (measurable_sphereAntipode hB)),
          Measure.restrict_apply (measurable_polarDir hB),
          show (polarDir ⁻¹' (sphereAntipode ⁻¹' B)) ∩ {y : Euc d | 1 ≤ ‖y‖} =
            Neg.neg ⁻¹' ((polarDir ⁻¹' B) ∩ {y : Euc d | 1 ≤ ‖y‖}) by
            ext y; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, norm_neg]
            refine and_congr_left fun hy1 ↦ ?_
            have hy0 : ‖y‖ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hy1)
            rw [show sphereAntipode (polarDir y) = polarDir (-y) from
              Subtype.ext (by simp [sphereAntipode, polarDir, polarVec, hy0])],
          ← Measure.map_apply measurable_neg ((measurable_polarDir hB).inter hS), hsym_ν]
      let c₀ : ℝ := α * symmStableConst α
      have hc₀ : 0 < c₀ := mul_pos hα0 (symmStableConst_pos hα0 hα2)
      let μ : Measure (Sph d) := ENNReal.ofReal c₀ • lam0
      have : IsFiniteMeasure μ := ⟨by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      have hsym_μ : symmSphereMeasure μ = μ := by
        ext B hB
        simp only [symmSphereMeasure, add_apply, smul_apply,
          Measure.map_apply measurable_sphereAntipode hB, μ, hlam_sym B hB, smul_eq_mul, ← add_mul]
        rw [show (1 / 2 : ℝ≥0∞) = 2⁻¹ by norm_num, ENNReal.inv_two_add_inv_two, one_mul]
      have hν_eq : τ.levyMeasure = (BallLevyTriplet.symmStableSphere α hα0 hα2 μ).levyMeasure := by
        rw [polarDecomposition_of_smul_scaling hα0 τ.isLevyMeasure hscale_ν]
        change _ = ((radialStableMeasure α).prod (symmSphereMeasure μ)).map unpolarMap
        rw [hsym_μ]; congr 1; ext A hA
        rw [Measure.prod_apply hA, Measure.prod_apply hA]; dsimp only [μ]
        simp_rw [smul_apply, smul_eq_mul]
        have hmA : Measurable fun r : ℝ ↦ lam0 (Prod.mk r ⁻¹' A) :=
          measurable_measure_prodMk_left hA
        have hm2 : Measurable fun r : ℝ ↦
            ENNReal.ofReal ((symmStableConst α)⁻¹ * r ^ (-1 - α)) := by fun_prop
        rw [lintegral_const_mul _ hmA, radialStableMeasure,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmA,
          lintegral_withDensity_eq_lintegral_mul _ hm2 hmA, ← lintegral_const_mul _ (hm2.mul hmA)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        simp only [Pi.mul_apply, ← mul_assoc]; congr 1
        rw [← ENNReal.ofReal_mul hc₀.le]; congr 1
        dsimp only [c₀]; field_simp [(symmStableConst_pos hα0 hα2).ne']
      refine ⟨μ, inferInstance, fun B hB ↦ ?_, fun t ht x ↦ ?_⟩
      · change μ (sphereAntipode ⁻¹' B) = μ B; simp [μ, smul_apply, hlam_sym B hB]
      · have hexp_eq : levyCharExponent P X x = ((∫ ξ : Sph d, |⟪x, ξ.1⟫| ^ α ∂μ : ℝ) : ℂ) := by
          rw [hX.levyCharExponent_eq_re x, ← BallLevyTriplet.charExponent_ofLevyProcess hLP,
            τ.re_charExponent_eq x, hcov0]
          simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
          have hre := congrArg Complex.re
            (BallLevyTriplet.charExponent_symmStableSphere α hα0 hα2 μ x)
          rw [BallLevyTriplet.re_charExponent_eq] at hre
          simp only [BallLevyTriplet.symmStableSphere_cov, Matrix.zero_mulVec, dotProduct_zero,
            mul_zero, zero_add, Complex.ofReal_re] at hre
          rw [hν_eq, hre]
        rw [hLP.charFun_eq_exp_neg_mul ht x, hexp_eq]; congr 1; push_cast; ring
  · rintro ⟨μ, _, _, hchar⟩
    have hexp : levyCharExponent P X = fun x ↦ ((∫ ξ : Sph d, |⟪x, ξ.1⟫| ^ α ∂μ : ℝ) : ℂ) :=
      hLP.levyCharExponent_eq_of_charFun fun t ht x ↦ by rw [hchar ht x]; congr 1; push_cast; ring
    refine (hLP.isAlphaStableLevyProcess_iff_levyCharExponent_smul hα0).mpr fun r hr x ↦ ?_
    rw [hexp]; dsimp only; rw [← Complex.ofReal_mul, ← integral_const_mul]; congr 1
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [real_inner_smul_left, abs_mul, abs_of_nonneg hr,
        Real.mul_rpow hr (abs_nonneg _)])

end SymmetricAlphaStable

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Standard $d$-dimensional Brownian motion (`BallLevyTriplet.stdGaussian d`) is strictly
$2$-stable. -/
theorem isAlphaStableLevyProcess_stdGaussian (d : ℕ) :
    IsAlphaStableLevyProcess 2 (levyTripletProcessMeasure (BallLevyTriplet.stdGaussian d))
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  have heq : BallLevyTriplet.stdGaussian d =
      BallLevyTriplet.gaussianCov (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one := by
    ext : 1 <;> simp [BallLevyTriplet.stdGaussian_def, BallLevyTriplet.gaussianCov_def]
  exact heq ▸ isAlphaStableLevyProcess_gaussianCov 1 Matrix.PosSemidef.one

/-- Standard $d$-dimensional Brownian motion (`BallLevyTriplet.stdGaussian d`) is symmetric. -/
theorem isSymmetricLevyProcess_stdGaussian (d : ℕ) :
    IsSymmetricLevyProcess (levyTripletProcessMeasure (BallLevyTriplet.stdGaussian d))
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  have heq : BallLevyTriplet.stdGaussian d =
      BallLevyTriplet.gaussianCov (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one := by
    ext : 1 <;> simp [BallLevyTriplet.stdGaussian_def, BallLevyTriplet.gaussianCov_def]
  exact heq ▸ isSymmetricLevyProcess_gaussianCov 1 Matrix.PosSemidef.one

/-- Negative witness: the unit-rate Poisson Lévy process (`BallLevyTriplet.poisson d`, $d \ge 1$)
is not strictly $\alpha$-stable for any $\alpha > 0$. -/
theorem not_isAlphaStableLevyProcess_poisson (d : ℕ) [NeZero d] (α : ℝ) :
    ¬ IsAlphaStableLevyProcess α (levyTripletProcessMeasure (BallLevyTriplet.poisson d))
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  intro h
  let e₀ : Euc d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have hsmul := h.levyCharExponent_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) ((2 * Real.pi) • e₀)
  rw [levyCharExponent_levyTripletProcess, BallLevyTriplet.charExponent_poisson,
    BallLevyTriplet.charExponent_poisson] at hsmul
  have hc1 : (((1 / 2 : ℝ) • (2 * Real.pi) • e₀) ⟨0, NeZero.pos d⟩ : ℂ) = Real.pi := by
    simp [e₀, smul_smul]
  have hc2 : (((2 * Real.pi) • e₀) ⟨0, NeZero.pos d⟩ : ℂ) = 2 * Real.pi := by simp [e₀]
  rw [hc1, hc2, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
    show Complex.I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_two_pi_mul_I] at hsmul
  norm_num at hsmul

end Witnesses

end ProbabilityTheory
