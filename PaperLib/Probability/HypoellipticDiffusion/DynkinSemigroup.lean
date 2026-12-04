/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.GramianMoments
public import PaperLib.Probability.HypoellipticDiffusion.PowerSeriesIto

/-!
# Conditional Mean/Covariance SDEs and Characteristic-Function Dynkin Identities

This module develops the conditional Gaussian mean/covariance Itô equations and characteristic-
function Dynkin identities for general time-inhomogeneous affine-linear diffusions on
`MultiWienerSpace κ`:
$$dY_t = \bigl(D Y_t + b(t)\bigr)\,dt + \sum_{k \in \kappa} N_k Y_t\,dW^{(k)}_t + Q^{1/2}\,dB_t,$$
driven by a fundamental stochastic matrix flow $\Phi_t$ solving
$d\Phi_t = D \Phi_t\,dt + \sum_k N_k \Phi_t\,dW^{(k)}_t$ ($\Phi_0 = I$) and a predictable locally
bounded right-inverse process $\Psi_t$ with $\Phi_s \Psi_s = I$ a.s., together with general
bounded measurable deterministic forcing `b : ℝ≥0 → ι → ℝ`.

## Main declarations

- `PaperLib.ProbabilityTheory.affineForcingIntegral`,
  `PaperLib.ProbabilityTheory.affineCondMean`,
  `PaperLib.ProbabilityTheory.malliavinGramian`,
  `PaperLib.ProbabilityTheory.affineCondCov`: Duhamel forcing integral, conditional Gaussian mean,
  Malliavin controllability Gramian, and conditional covariance matrix.
- `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_affineForcingIntegral`,
  `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_affineCondMean`,
  `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_malliavinGramian`,
  `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_affineCondCov`: exact multi-Brownian Itô
  equations for the conditional mean, Gramian, and covariance processes.
- `PaperLib.ProbabilityTheory.ae_forall_affineCondMean_zero_cont`,
  `PaperLib.ProbabilityTheory.exists_ae_forall_affineCondMean_bound`: almost-sure initial value,
  sample-path continuity, and uniform quadratic growth bounds for the conditional mean.
- `PaperLib.ProbabilityTheory.charFunRe`, `PaperLib.ProbabilityTheory.charFunIm`,
  `PaperLib.ProbabilityTheory.affineCharFunDriftCoeffRe`,
  `PaperLib.ProbabilityTheory.affineCharFunDriftCoeffIm`: real/imaginary Gaussian characteristic
  functions and their Itô drift multipliers.
- `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_affineCharFunRe`,
  `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_affineCharFunIm`,
  `PaperLib.ProbabilityTheory.integral_affineCharFunRe_eq`,
  `PaperLib.ProbabilityTheory.integral_affineCharFunIm_eq`: conditional characteristic-function Itô
  SDEs and integrated Dynkin identities.
- `PaperLib.ProbabilityTheory.affineGenerator`,
  `PaperLib.ProbabilityTheory.affineGenerator_cos_dotProduct`,
  `PaperLib.ProbabilityTheory.affineGenerator_sin_dotProduct`: affine diffusion generator and its
  closed-form action on trigonometric Fourier modes.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Conditional Gaussian Mean and Covariance Itô SDEs -/

section CondMeanCovIto

variable {ι κ : Type*} [Fintype ι]

/-- Duhamel forcing integral $\int_0^t \Psi_s(\omega) b(s)\,ds$ for a matrix process `Ψ` and
deterministic forcing `b : ℝ≥0 → ι → ℝ`. -/
@[expose]
def affineForcingIntegral (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (b : ℝ≥0 → ι → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : ι → ℝ :=
  fun a ↦ ∫ s in Set.Ioc 0 t, ((Ψ s ω).mulVec (b s)) a ∂TauCeti.nnvolume

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.affineForcingIntegral`. -/
@[simp] lemma affineForcingIntegral_apply
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (b : ℝ≥0 → ι → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a : ι) :
    affineForcingIntegral Ψ b t ω a =
      ∫ s in Set.Ioc 0 t, ((Ψ s ω).mulVec (b s)) a ∂TauCeti.nnvolume := rfl

/-- Conditional Gaussian mean
$m_t(\omega, x) = \Phi_t(\omega)\bigl(x + \int_0^t \Psi_s(\omega) b(s)\,ds\bigr)$
for a linear-SDE fundamental flow `Φ`, inverse flow `Ψ`, and forcing `b`. -/
@[expose]
def affineCondMean (Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (b : ℝ≥0 → ι → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (x : ι → ℝ) : ι → ℝ :=
  (Φ t ω).mulVec (x + affineForcingIntegral Ψ b t ω)

/-- Definitional equation for `PaperLib.ProbabilityTheory.affineCondMean`. -/
lemma affineCondMean_def (Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (b : ℝ≥0 → ι → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (x : ι → ℝ) :
    affineCondMean Φ Ψ b t ω x = (Φ t ω).mulVec (x + affineForcingIntegral Ψ b t ω) := rfl

/-- Malliavin / controllability Gramian
$K_t(\omega) = \int_0^t \Psi_s(\omega) Q \Psi_s(\omega)^\top\,ds$. -/
@[expose]
def malliavinGramian (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦
    ∫ s in Set.Ioc 0 t, (Ψ s ω * Q * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.malliavinGramian`. -/
@[simp] lemma malliavinGramian_apply
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    malliavinGramian Ψ Q t ω a b =
      ∫ s in Set.Ioc 0 t, (Ψ s ω * Q * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume := rfl

/-- Symmetry of `PaperLib.ProbabilityTheory.malliavinGramian` when `Q` is symmetric. -/
lemma malliavinGramian_transpose {Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    (malliavinGramian Ψ Q t ω)ᵀ = malliavinGramian Ψ Q t ω := by
  ext a b
  simp only [Matrix.transpose_apply, malliavinGramian_apply]
  congr 1
  ext s
  have hsym : (Ψ s ω * Q * (Ψ s ω)ᵀ)ᵀ = Ψ s ω * Q * (Ψ s ω)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ,
      Matrix.mul_assoc]
  simpa only [Matrix.transpose_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M a b) hsym

/-- Conditional Gaussian covariance matrix
$C_t(\omega) = \Phi_t(\omega) K_t(\omega) \Phi_t(\omega)^\top$. -/
@[expose]
def affineCondCov (Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  Φ t ω * malliavinGramian Ψ Q t ω * (Φ t ω)ᵀ

/-- Definitional equation for `PaperLib.ProbabilityTheory.affineCondCov`. -/
lemma affineCondCov_def (Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    affineCondCov Φ Ψ Q t ω = Φ t ω * malliavinGramian Ψ Q t ω * (Φ t ω)ᵀ := rfl

/-- Symmetry of `PaperLib.ProbabilityTheory.affineCondCov` when `Q` is symmetric. -/
lemma affineCondCov_transpose {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    (affineCondCov Φ Ψ Q t ω)ᵀ = affineCondCov Φ Ψ Q t ω := by
  rw [affineCondCov_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    malliavinGramian_transpose hQ, Matrix.mul_assoc]

private lemma isStronglyPredictable_const_time (ℱ : Filtration ℝ≥0 (inferInstance :
    MeasurableSpace (MultiWienerSpace κ))) {g : ℝ≥0 → ℝ} (hg : Measurable g) :
    IsStronglyPredictable ℱ (fun s _ ↦ g s) := by
  have hm : @Measurable (ℝ≥0 × MultiWienerSpace κ) ℝ≥0 ℱ.predictable _ Prod.fst :=
    Filtration.measurable_fst_predictable ℱ
  exact hg.stronglyMeasurable.comp_measurable hm

/-- Each coordinate of `affineForcingIntegral Ψ b` is a locally bounded multi-Brownian Itô
process with zero initial value, drift `((Ψ s ω).mulVec (b s)) a`, and zero diffusion, for any
strongly predictable locally bounded `Ψ` and any locally bounded measurable forcing `b`. -/
theorem isBoundedMultiItoProcess_affineForcingIntegral [Fintype κ]
    {Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M)
    (a : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ affineForcingIntegral Ψ b t ω a) (fun _ ↦ 0)
      (fun s ω ↦ ((Ψ s ω).mulVec (b s)) a) (fun _ _ _ ↦ 0) := by
  let ℱ := multiWienerFiltration κ
  have hb_pred (c : ι) : IsStronglyPredictable ℱ (fun s _ ↦ b s c) :=
    isStronglyPredictable_const_time ℱ (hb_meas c)
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ ((Ψ s ω).mulVec (b s)) a) := by
    have hrew : Function.uncurry (fun s ω ↦ ((Ψ s ω).mulVec (b s)) a) =
        ∑ c : ι, Function.uncurry (fun s ω ↦ Ψ s ω a c * b s c) := by
      ext ⟨s, ω⟩; simp [Matrix.mulVec, dotProduct]
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
      (hΨ_pred a c).mul (hb_pred c)
  have hbdd (T : ℝ≥0) : ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |((Ψ s ω).mulVec (b s)) a| ≤ M := by
    obtain ⟨Mb, hMb⟩ := hb_bdd T
    choose MΨ hMΨ using fun c : ι ↦ hΨ_bdd a c T
    let Mb' := max 0 Mb
    refine ⟨∑ c : ι, max 0 (MΨ c) * Mb', fun s hs ω ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul ((hMΨ c s hs ω).trans (le_max_right _ _))
      ((hMb s hs c).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  exact isBoundedMultiItoProcess_integral_Ioc hpred hbdd

/-- **Conditional mean SDE**: for a fundamental flow `Φ` solving
$d\Phi_t = D \Phi_t\,dt + \sum_k N_k \Phi_t\,dW^{(k)}_t$ ($\Phi_0 = I$), a strongly predictable
locally bounded right-inverse `Ψ` with $\Phi_s \Psi_s = I$ a.s., and any locally bounded
measurable forcing `b : ℝ≥0 → ι → ℝ`, every coordinate `affineCondMean Φ Ψ b t ω x a` is a
locally bounded multi-Brownian Itô process satisfying
$$dm_t = \bigl(D m_t + b(t)\bigr)\,dt + \sum_{k \in \kappa} N_k m_t\,dW^{(k)}_t, \qquad m_0 = x.$$
-/
theorem isBoundedMultiItoProcess_affineCondMean [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M)
    (x : ι → ℝ) (a : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ affineCondMean Φ Ψ b t ω x a) (fun _ ↦ x a)
      (fun s ω ↦ (D.mulVec (affineCondMean Φ Ψ b s ω x) + b s) a)
      (fun k s ω ↦ ((N k).mulVec (affineCondMean Φ Ψ b s ω x)) a) := by
  let ℱ := multiWienerFiltration κ
  have hF := isBoundedMultiItoProcess_affineForcingIntegral hΨ_pred hΨ_bdd hb_meas hb_bdd
  have hsum := isBoundedMultiItoProcess_finsetSum (Finset.univ : Finset ι) fun c _ ↦
    (hΦ a c).mul ((isBoundedMultiItoProcess_const (κ := κ) (x c)).add (hF c))
  have hX_eq : (fun t ω ↦ ∑ c : ι, Φ t ω a c * (x c + affineForcingIntegral Ψ b t ω c)) =
      fun t ω ↦ affineCondMean Φ Ψ b t ω x a :=
    funext fun t ↦ funext fun ω ↦ by
      simp [affineCondMean_def, Matrix.mulVec, dotProduct]
  have hX0_eq : (fun _ : MultiWienerSpace κ ↦
      ∑ c : ι, (1 : Matrix ι ι ℝ) a c * (x c + 0)) = fun _ ↦ x a := by
    ext ω; simp [Matrix.one_apply]
  rw [hX_eq, hX0_eq] at hsum
  have hpred_m (c : ι) :
      IsStronglyPredictable ℱ (fun s ω ↦ affineCondMean Φ Ψ b s ω x c) := by
    have hrew : Function.uncurry (fun s ω ↦ affineCondMean Φ Ψ b s ω x c) =
        ∑ d : ι, Function.uncurry
          (fun s ω ↦ Φ s ω c d * (x d + affineForcingIntegral Ψ b s ω d)) := by
      ext ⟨s, ω⟩; simp [affineCondMean_def, Matrix.mulVec, dotProduct]
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun d _ ↦
      (hΦ c d).isStronglyPredictable_X.mul
        (stronglyMeasurable_const.add (hF d).isStronglyPredictable_X)
  have hbdd_m (c : ι) (T : ℝ≥0) :
      ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |affineCondMean Φ Ψ b s ω x c| ≤ M := by
    have hb_pair (d : ι) : ∃ M : ℝ, ∀ s ≤ T, ∀ ω,
        |Φ s ω c d * (x d + affineForcingIntegral Ψ b s ω d)| ≤ M := by
      obtain ⟨M1, hM1⟩ := (hΦ c d).local_bound_X T
      obtain ⟨M2, hM2⟩ := (hF d).local_bound_X T
      refine ⟨max 0 M1 * (|x d| + max 0 M2), fun s hs ω ↦ ?_⟩
      rw [abs_mul]
      exact mul_le_mul ((hM1 s hs ω).trans (le_max_right _ _))
        ((abs_add_le _ _).trans (add_le_add le_rfl ((hM2 s hs ω).trans (le_max_right _ _))))
        (abs_nonneg _) (le_max_left _ _)
    choose Mp hMp using hb_pair
    refine ⟨∑ d : ι, Mp d, fun s hs ω ↦ ?_⟩
    simp only [affineCondMean_def, Matrix.mulVec, dotProduct, Pi.add_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ hMp d s hs ω)
  have hb_pred : IsStronglyPredictable ℱ (fun s _ ↦ b s a) :=
    isStronglyPredictable_const_time ℱ (hb_meas a)
  have hpred_matMul (M : Matrix ι ι ℝ) :
      IsStronglyPredictable ℱ
        (fun s ω ↦ M.mulVec (affineCondMean Φ Ψ b s ω x) a) := by
    have hrew : Function.uncurry (fun s ω ↦ M.mulVec (affineCondMean Φ Ψ b s ω x) a) =
        ∑ c : ι, Function.uncurry (fun s ω ↦ M a c * affineCondMean Φ Ψ b s ω x c) := by
      ext ⟨s, ω⟩; simp [Matrix.mulVec, dotProduct]
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦ (hpred_m c).const_mul (M a c)
  have hbdd_matMul (M : Matrix ι ι ℝ) (T : ℝ≥0) :
      ∃ K : ℝ, ∀ s ≤ T, ∀ ω, |M.mulVec (affineCondMean Φ Ψ b s ω x) a| ≤ K := by
    choose Km hKm using fun c ↦ hbdd_m c T
    refine ⟨∑ c : ι, |M a c| * max 0 (Km c), fun s hs ω ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hKm c s hs ω).trans (le_max_right _ _)) (abs_nonneg _)
  have ha'_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ (D.mulVec (affineCondMean Φ Ψ b s ω x) + b s) a) :=
    (hpred_matMul D).add hb_pred
  have ha'_bdd (T : ℝ≥0) : ∃ K : ℝ, ∀ s ≤ T, ∀ ω,
      |(D.mulVec (affineCondMean Φ Ψ b s ω x) + b s) a| ≤ K := by
    obtain ⟨K1, hK1⟩ := hbdd_matMul D T
    obtain ⟨Mb, hMb⟩ := hb_bdd T
    refine ⟨K1 + max 0 Mb, fun s hs ω ↦ ?_⟩
    simp only [Pi.add_apply]
    exact (abs_add_le _ _).trans
      (add_le_add (hK1 s hs ω) ((hMb s hs a).trans (le_max_right _ _)))
  have hb'_bdd (T : ℝ≥0) : ∃ K : ℝ, ∀ k : κ, ∀ s ≤ T, ∀ ω,
      |((N k).mulVec (affineCondMean Φ Ψ b s ω x)) a| ≤ K := by
    choose Kn hKn using fun k : κ ↦ hbdd_matMul (N k) T
    refine ⟨∑ k : κ, max 0 (Kn k), fun k s hs ω ↦ ?_⟩
    exact ((hKn k s hs ω).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (Kn j)) (Finset.mem_univ k))
  refine isBoundedMultiItoProcess_congr_ae_drift_diff hsum ha'_pred ha'_bdd
    (fun k ↦ hpred_matMul (N k)) hb'_bdd ?_ (fun k ↦ .of_forall fun ω s ↦ ?_)
  · filter_upwards [hΦΨ] with ω hinv s
    have h1 : ∑ c : ι, Φ s ω a c * (0 + ((Ψ s ω).mulVec (b s)) c) = b s a := by
      simp_rw [zero_add]
      change ((Φ s ω).mulVec ((Ψ s ω).mulVec (b s))) a = _
      rw [Matrix.mulVec_mulVec, hinv s, Matrix.one_mulVec]
    have h2 : ∑ c : ι, (x c + affineForcingIntegral Ψ b s ω c) * (D * Φ s ω) a c =
        (D.mulVec (affineCondMean Φ Ψ b s ω x)) a := by
      have hcomm : ∑ c : ι, (x c + affineForcingIntegral Ψ b s ω c) * (D * Φ s ω) a c =
          ((D * Φ s ω).mulVec (x + affineForcingIntegral Ψ b s ω)) a := by
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
        exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      rw [hcomm, ← Matrix.mulVec_mulVec, affineCondMean_def]
    simp only [zero_add, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
    rw [show (∑ c : ι, Φ s ω a c * ((Ψ s ω).mulVec (b s)) c) = b s a by
      simpa only [zero_add] using h1, h2, Pi.add_apply, add_comm]
  · simp only [zero_add, mul_zero]
    have hcomm : ∑ c : ι, (x c + affineForcingIntegral Ψ b s ω c) * (N k * Φ s ω) a c =
        ((N k * Φ s ω).mulVec (x + affineForcingIntegral Ψ b s ω)) a := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    rw [hcomm, ← Matrix.mulVec_mulVec, affineCondMean_def]

/-- Each entry of `malliavinGramian Ψ Q` is a locally bounded multi-Brownian Itô process with zero
initial value, drift `(Ψ s ω * Q * (Ψ s ω)ᵀ) a b`, and zero diffusion. -/
theorem isBoundedMultiItoProcess_malliavinGramian [Fintype κ]
    {Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (Q : Matrix ι ι ℝ) (a b : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ malliavinGramian Ψ Q t ω a b) (fun _ ↦ 0)
      (fun s ω ↦ (Ψ s ω * Q * (Ψ s ω)ᵀ) a b) (fun _ _ _ ↦ 0) := by
  let ℱ := multiWienerFiltration κ
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ (Ψ s ω * Q * (Ψ s ω)ᵀ) a b) := by
    have hrew : Function.uncurry (fun s ω ↦ (Ψ s ω * Q * (Ψ s ω)ᵀ) a b) =
        ∑ d : ι, ∑ c : ι, Function.uncurry (fun s ω ↦ Ψ s ω a c * Q c d * Ψ s ω b d) := by
      ext ⟨s, ω⟩
      simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    have hQ (c d : ι) : IsStronglyPredictable ℱ (fun _ _ ↦ Q c d) := stronglyMeasurable_const
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun d _ ↦
      Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
        ((hΨ_pred a c).mul (hQ c d)).mul (hΨ_pred b d)
  have hbdd (T : ℝ≥0) : ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |(Ψ s ω * Q * (Ψ s ω)ᵀ) a b| ≤ M := by
    choose MΨ hMΨ using fun p q : ι ↦ hΨ_bdd p q T
    refine ⟨∑ d : ι, ∑ c : ι, max 0 (MΨ a c) * |Q c d| * max 0 (MΨ b d), fun s hs ω ↦ ?_⟩
    have hexp : (Ψ s ω * Q * (Ψ s ω)ᵀ) a b =
        ∑ d : ι, ∑ c : ι, Ψ s ω a c * Q c d * Ψ s ω b d := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ((hMΨ a c s hs ω).trans (le_max_right _ _)) le_rfl
        (abs_nonneg _) (le_max_left _ _))
      ((hMΨ b d s hs ω).trans (le_max_right _ _)) (abs_nonneg _)
      (mul_nonneg (le_max_left _ _) (abs_nonneg _))
  exact isBoundedMultiItoProcess_integral_Ioc hpred hbdd

private lemma isBoundedMultiItoProcess_flowMulMalliavinGramian [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    (Q : Matrix ι ι ℝ) (a b : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ (Φ t ω * malliavinGramian Ψ Q t ω) a b) (fun _ ↦ 0)
      (fun s ω ↦ (D * (Φ s ω * malliavinGramian Ψ Q s ω) + Q * (Ψ s ω)ᵀ) a b)
      (fun k s ω ↦ (N k * (Φ s ω * malliavinGramian Ψ Q s ω)) a b) := by
  let ℱ := multiWienerFiltration κ
  have hK := isBoundedMultiItoProcess_malliavinGramian hΨ_pred hΨ_bdd Q
  have hsum := isBoundedMultiItoProcess_finsetSum (Finset.univ : Finset ι) fun c _ ↦
    (hΦ a c).mul (hK c b)
  have hX_eq : (fun t ω ↦ ∑ c : ι, Φ t ω a c * malliavinGramian Ψ Q t ω c b) =
      fun t ω ↦ (Φ t ω * malliavinGramian Ψ Q t ω) a b :=
    funext fun t ↦ funext fun ω ↦ by simp [Matrix.mul_apply]
  have hX0_eq : (fun _ : MultiWienerSpace κ ↦ ∑ c : ι, (1 : Matrix ι ι ℝ) a c * 0) =
      fun _ ↦ 0 := by ext ω; simp
  rw [hX_eq, hX0_eq] at hsum
  have hpred_H (p q : ι) : IsStronglyPredictable ℱ
      (fun s ω ↦ (Φ s ω * malliavinGramian Ψ Q s ω) p q) := by
    have hrew : Function.uncurry (fun s ω ↦ (Φ s ω * malliavinGramian Ψ Q s ω) p q) =
        ∑ c : ι, Function.uncurry (fun s ω ↦ Φ s ω p c * malliavinGramian Ψ Q s ω c q) := by
      ext ⟨s, ω⟩; simp [Matrix.mul_apply]
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
      (hΦ p c).isStronglyPredictable_X.mul (hK c q).isStronglyPredictable_X
  have hbdd_H (p q : ι) (T : ℝ≥0) : ∃ M : ℝ, ∀ s ≤ T, ∀ ω,
      |(Φ s ω * malliavinGramian Ψ Q s ω) p q| ≤ M := by
    choose M1 hM1 using fun c ↦ (hΦ p c).local_bound_X T
    choose M2 hM2 using fun c ↦ (hK c q).local_bound_X T
    refine ⟨∑ c : ι, max 0 (M1 c) * max 0 (M2 c), fun s hs ω ↦ ?_⟩
    simp only [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul ((hM1 c s hs ω).trans (le_max_right _ _))
      ((hM2 c s hs ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hpred_MH (M : Matrix ι ι ℝ) : IsStronglyPredictable ℱ
      (fun s ω ↦ (M * (Φ s ω * malliavinGramian Ψ Q s ω)) a b) := by
    have hrew : Function.uncurry (fun s ω ↦ (M * (Φ s ω * malliavinGramian Ψ Q s ω)) a b) =
        ∑ c : ι, Function.uncurry
          (fun s ω ↦ M a c * (Φ s ω * malliavinGramian Ψ Q s ω) c b) := by
      ext ⟨s, ω⟩; simp [Matrix.mul_apply]
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦ (hpred_H c b).const_mul (M a c)
  have hbdd_MH (M : Matrix ι ι ℝ) (T : ℝ≥0) : ∃ K : ℝ, ∀ s ≤ T, ∀ ω,
      |(M * (Φ s ω * malliavinGramian Ψ Q s ω)) a b| ≤ K := by
    choose Km hKm using fun c ↦ hbdd_H c b T
    refine ⟨∑ c : ι, |M a c| * max 0 (Km c), fun s hs ω ↦ ?_⟩
    simp only [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hKm c s hs ω).trans (le_max_right _ _)) (abs_nonneg _)
  have hpred_QΨ : IsStronglyPredictable ℱ
      (fun s ω ↦ (Q * (Ψ s ω)ᵀ) a b) := by
    have hrew : Function.uncurry (fun s ω ↦ (Q * (Ψ s ω)ᵀ) a b) =
        ∑ c : ι, Function.uncurry (fun s ω ↦ Q a c * Ψ s ω b c) := by
      ext ⟨s, ω⟩; simp [Matrix.mul_apply, Matrix.transpose_apply]
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦ (hΨ_pred b c).const_mul (Q a c)
  have hbdd_QΨ (T : ℝ≥0) : ∃ K : ℝ, ∀ s ≤ T, ∀ ω, |(Q * (Ψ s ω)ᵀ) a b| ≤ K := by
    choose Km hKm using fun c ↦ hΨ_bdd b c T
    refine ⟨∑ c : ι, |Q a c| * max 0 (Km c), fun s hs ω ↦ ?_⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hKm c s hs ω).trans (le_max_right _ _)) (abs_nonneg _)
  have ha'_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ (D * (Φ s ω * malliavinGramian Ψ Q s ω) + Q * (Ψ s ω)ᵀ) a b) :=
    (hpred_MH D).add hpred_QΨ
  have ha'_bdd (T : ℝ≥0) : ∃ K : ℝ, ∀ s ≤ T, ∀ ω,
      |(D * (Φ s ω * malliavinGramian Ψ Q s ω) + Q * (Ψ s ω)ᵀ) a b| ≤ K := by
    obtain ⟨K1, hK1⟩ := hbdd_MH D T
    obtain ⟨K2, hK2⟩ := hbdd_QΨ T
    exact ⟨K1 + K2, fun s hs ω ↦ (abs_add_le _ _).trans (add_le_add (hK1 s hs ω) (hK2 s hs ω))⟩
  have hb'_bdd (T : ℝ≥0) : ∃ K : ℝ, ∀ k : κ, ∀ s ≤ T, ∀ ω,
      |(N k * (Φ s ω * malliavinGramian Ψ Q s ω)) a b| ≤ K := by
    choose Kn hKn using fun k : κ ↦ hbdd_MH (N k) T
    refine ⟨∑ k : κ, max 0 (Kn k), fun k s hs ω ↦ ?_⟩
    exact ((hKn k s hs ω).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (Kn j)) (Finset.mem_univ k))
  refine isBoundedMultiItoProcess_congr_ae_drift_diff hsum ha'_pred ha'_bdd
    (fun k ↦ hpred_MH (N k)) hb'_bdd ?_ (fun k ↦ .of_forall fun ω s ↦ ?_)
  · filter_upwards [hΦΨ] with ω hinv s
    have h1 : ∑ c : ι, Φ s ω a c * (Ψ s ω * Q * (Ψ s ω)ᵀ) c b = (Q * (Ψ s ω)ᵀ) a b := by
      have hmat : Φ s ω * (Ψ s ω * Q * (Ψ s ω)ᵀ) = Q * (Ψ s ω)ᵀ := by
        calc Φ s ω * (Ψ s ω * Q * (Ψ s ω)ᵀ)
            = (Φ s ω * Ψ s ω) * (Q * (Ψ s ω)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = Q * (Ψ s ω)ᵀ := by rw [hinv s, Matrix.one_mul]
      simpa only [Matrix.mul_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M a b) hmat
    have h2 : ∑ c : ι, malliavinGramian Ψ Q s ω c b * (D * Φ s ω) a c =
        (D * (Φ s ω * malliavinGramian Ψ Q s ω)) a b := by
      have hcomm : ∑ c : ι, malliavinGramian Ψ Q s ω c b * (D * Φ s ω) a c =
          ((D * Φ s ω) * malliavinGramian Ψ Q s ω) a b := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      rw [hcomm, Matrix.mul_assoc]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
    rw [h1, h2, Matrix.add_apply, add_comm]
  · simp only [mul_zero, zero_add]
    have hcomm : ∑ c : ι, malliavinGramian Ψ Q s ω c b * (N k * Φ s ω) a c =
        ((N k * Φ s ω) * malliavinGramian Ψ Q s ω) a b := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    rw [hcomm, Matrix.mul_assoc]

/-- **Conditional covariance SDE**: each entry `affineCondCov Φ Ψ Q t ω a b` is a locally bounded
multi-Brownian Itô process with zero initial value, drift
$(D C_s + C_s D^\top + Q + \sum_k N_k C_s N_k^\top)_{a,b}$, and diffusion
$(N_k C_s + C_s N_k^\top)_{a,b}$. -/
theorem isBoundedMultiItoProcess_affineCondCov [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    (Q : Matrix ι ι ℝ) (a b : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ affineCondCov Φ Ψ Q t ω a b) (fun _ ↦ 0)
      (fun s ω ↦ (D * affineCondCov Φ Ψ Q s ω + affineCondCov Φ Ψ Q s ω * Dᵀ + Q +
        ∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b)
      (fun k s ω ↦
        (N k * affineCondCov Φ Ψ Q s ω + affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b) := by
  let ℱ := multiWienerFiltration κ
  have hH := isBoundedMultiItoProcess_flowMulMalliavinGramian hΦ hΨ_pred hΨ_bdd hΦΨ Q
  have hsum := isBoundedMultiItoProcess_finsetSum (Finset.univ : Finset ι) fun c _ ↦
    (hH a c).mul (hΦ b c)
  have hX_eq : (fun t ω ↦ ∑ c : ι, (Φ t ω * malliavinGramian Ψ Q t ω) a c * Φ t ω b c) =
      fun t ω ↦ affineCondCov Φ Ψ Q t ω a b :=
    funext fun t ↦ funext fun ω ↦ by
      simp [affineCondCov_def, Matrix.mul_apply, Matrix.transpose_apply]
  have hX0_eq : (fun _ : MultiWienerSpace κ ↦ ∑ c : ι, (0 : ℝ) * (1 : Matrix ι ι ℝ) b c) =
      fun _ ↦ 0 := by ext ω; simp
  rw [hX_eq, hX0_eq] at hsum
  have hpred_C (p q : ι) : IsStronglyPredictable ℱ
      (fun s ω ↦ affineCondCov Φ Ψ Q s ω p q) := by
    have hrew : Function.uncurry (fun s ω ↦ affineCondCov Φ Ψ Q s ω p q) =
        ∑ c : ι, Function.uncurry (fun s ω ↦
          (Φ s ω * malliavinGramian Ψ Q s ω) p c * Φ s ω q c) := by
      ext ⟨s, ω⟩
      simp [affineCondCov_def, Matrix.mul_apply, Matrix.transpose_apply]
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
      (hH p c).isStronglyPredictable_X.mul (hΦ q c).isStronglyPredictable_X
  have hbdd_C (p q : ι) (T : ℝ≥0) :
      ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |affineCondCov Φ Ψ Q s ω p q| ≤ M := by
    choose M1 hM1 using fun c ↦ (hH p c).local_bound_X T
    choose M2 hM2 using fun c ↦ (hΦ q c).local_bound_X T
    refine ⟨∑ c : ι, max 0 (M1 c) * max 0 (M2 c), fun s hs ω ↦ ?_⟩
    simp only [affineCondCov_def, Matrix.mul_apply, Matrix.transpose_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul ((hM1 c s hs ω).trans (le_max_right _ _))
      ((hM2 c s hs ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hpred_LCR (L R : Matrix ι ι ℝ) : IsStronglyPredictable ℱ
      (fun s ω ↦ (L * affineCondCov Φ Ψ Q s ω * R) a b) := by
    have hrew : Function.uncurry (fun s ω ↦ (L * affineCondCov Φ Ψ Q s ω * R) a b) =
        ∑ d : ι, ∑ c : ι, Function.uncurry
          (fun s ω ↦ L a c * affineCondCov Φ Ψ Q s ω c d * R d b) := by
      ext ⟨s, ω⟩
      simp only [Function.uncurry_apply_pair, Finset.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_mul _ _ _
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun d _ ↦
      Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
        ((hpred_C c d).const_mul (L a c)).mul stronglyMeasurable_const
  have hbdd_LCR (L R : Matrix ι ι ℝ) (T : ℝ≥0) : ∃ K : ℝ, ∀ s ≤ T, ∀ ω,
      |(L * affineCondCov Φ Ψ Q s ω * R) a b| ≤ K := by
    choose Kc hKc using fun c d ↦ hbdd_C c d T
    refine ⟨∑ d : ι, ∑ c : ι, |L a c| * max 0 (Kc c d) * |R d b|, fun s hs ω ↦ ?_⟩
    have hexp : (L * affineCondCov Φ Ψ Q s ω * R) a b =
        ∑ d : ι, ∑ c : ι, L a c * affineCondCov Φ Ψ Q s ω c d * R d b := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_mul _ _ _
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hKc c d s hs ω).trans (le_max_right _ _))
        (abs_nonneg _)) le_rfl (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_max_left _ _))
  have ha'_pred : IsStronglyPredictable ℱ (fun s ω ↦
      (D * affineCondCov Φ Ψ Q s ω + affineCondCov Φ Ψ Q s ω * Dᵀ + Q +
        ∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b) := by
    have h1 : IsStronglyPredictable ℱ (fun s ω ↦ (D * affineCondCov Φ Ψ Q s ω) a b) := by
      simpa only [Matrix.mul_one] using hpred_LCR D 1
    have h2 : IsStronglyPredictable ℱ (fun s ω ↦ (affineCondCov Φ Ψ Q s ω * Dᵀ) a b) := by
      simpa only [Matrix.one_mul] using hpred_LCR 1 Dᵀ
    have h3 : IsStronglyPredictable ℱ
        (fun s ω ↦ (∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b) := by
      have hrew : Function.uncurry
            (fun s ω ↦ (∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b) =
          ∑ k : κ, Function.uncurry
            (fun s ω ↦ (N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b) := by
        ext ⟨s, ω⟩; simp [Matrix.sum_apply]
      change StronglyMeasurable[ℱ.predictable] _
      rw [hrew]
      exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦ hpred_LCR (N k) (N k)ᵀ
    have hQ : IsStronglyPredictable ℱ (fun _ _ ↦ Q a b) := stronglyMeasurable_const
    simpa only [Matrix.add_apply] using ((h1.add h2).add hQ).add h3
  have ha'_bdd (T : ℝ≥0) : ∃ K : ℝ, ∀ s ≤ T, ∀ ω,
      |(D * affineCondCov Φ Ψ Q s ω + affineCondCov Φ Ψ Q s ω * Dᵀ + Q +
        ∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b| ≤ K := by
    obtain ⟨K1, hK1⟩ := hbdd_LCR D 1 T
    obtain ⟨K2, hK2⟩ := hbdd_LCR 1 Dᵀ T
    choose Kn hKn using fun k : κ ↦ hbdd_LCR (N k) (N k)ᵀ T
    refine ⟨K1 + K2 + |Q a b| + ∑ k : κ, Kn k, fun s hs ω ↦ ?_⟩
    simp only [Matrix.add_apply, Matrix.sum_apply]
    have h1 : |(D * affineCondCov Φ Ψ Q s ω) a b| ≤ K1 := by
      simpa only [Matrix.mul_one] using hK1 s hs ω
    have h2 : |(affineCondCov Φ Ψ Q s ω * Dᵀ) a b| ≤ K2 := by
      simpa only [Matrix.one_mul] using hK2 s hs ω
    have h3 : |∑ k : κ, (N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b| ≤ ∑ k : κ, Kn k :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hKn k s hs ω)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) le_rfl)) h3)
  have hb'_pred (k : κ) : IsStronglyPredictable ℱ
      (fun s ω ↦ (N k * affineCondCov Φ Ψ Q s ω + affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b) := by
    have h1 : IsStronglyPredictable ℱ (fun s ω ↦ (N k * affineCondCov Φ Ψ Q s ω) a b) := by
      simpa only [Matrix.mul_one] using hpred_LCR (N k) 1
    have h2 : IsStronglyPredictable ℱ (fun s ω ↦ (affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b) := by
      simpa only [Matrix.one_mul] using hpred_LCR 1 (N k)ᵀ
    simpa only [Matrix.add_apply] using h1.add h2
  have hb'_bdd (T : ℝ≥0) : ∃ K : ℝ, ∀ k : κ, ∀ s ≤ T, ∀ ω,
      |(N k * affineCondCov Φ Ψ Q s ω + affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b| ≤ K := by
    choose K1 hK1 using fun k : κ ↦ hbdd_LCR (N k) 1 T
    choose K2 hK2 using fun k : κ ↦ hbdd_LCR 1 (N k)ᵀ T
    refine ⟨∑ k : κ, (max 0 (K1 k) + max 0 (K2 k)), fun k s hs ω ↦ ?_⟩
    simp only [Matrix.add_apply]
    have h1' : |(N k * affineCondCov Φ Ψ Q s ω) a b| ≤ K1 k := by
      simpa only [Matrix.mul_one] using hK1 k s hs ω
    have h2' : |(affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b| ≤ K2 k := by
      simpa only [Matrix.one_mul] using hK2 k s hs ω
    have h1 : |(N k * affineCondCov Φ Ψ Q s ω) a b| ≤ max 0 (K1 k) :=
      h1'.trans (le_max_right _ _)
    have h2 : |(affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b| ≤ max 0 (K2 k) :=
      h2'.trans (le_max_right _ _)
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans
      (Finset.single_le_sum (fun j _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _))
        (Finset.mem_univ k))
  refine isBoundedMultiItoProcess_congr_ae_drift_diff hsum ha'_pred ha'_bdd hb'_pred hb'_bdd
    ?_ (fun k ↦ .of_forall fun ω s ↦ ?_)
  · filter_upwards [hΦΨ] with ω hinv s
    let H := Φ s ω * malliavinGramian Ψ Q s ω
    let Φs := Φ s ω
    let Ψs := Ψ s ω
    have hΨTΦT : Ψsᵀ * Φsᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv s, Matrix.transpose_one]
    have h1 : ∑ c : ι, H a c * (D * Φs) b c = (affineCondCov Φ Ψ Q s ω * Dᵀ) a b := by
      calc ∑ c : ι, H a c * (D * Φs) b c
          = ∑ c : ι, H a c * (Φsᵀ * Dᵀ) c b := Finset.sum_congr rfl fun c _ ↦ by
            rw [← Matrix.transpose_mul, Matrix.transpose_apply]
        _ = (H * (Φsᵀ * Dᵀ)) a b := by rw [Matrix.mul_apply]
        _ = (affineCondCov Φ Ψ Q s ω * Dᵀ) a b := by
            simp only [affineCondCov_def, H, Φs, Matrix.mul_assoc]
    have h2 : ∑ c : ι, Φs b c * (D * H + Q * Ψsᵀ) a c =
        (D * affineCondCov Φ Ψ Q s ω + Q) a b := by
      calc ∑ c : ι, Φs b c * (D * H + Q * Ψsᵀ) a c
          = ((D * H + Q * Ψsᵀ) * Φsᵀ) a b := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.transpose_apply, mul_comm]
        _ = (D * (H * Φsᵀ) + Q * (Ψsᵀ * Φsᵀ)) a b := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (D * affineCondCov Φ Ψ Q s ω + Q) a b := by
            rw [hΨTΦT, Matrix.mul_one]
            simp only [affineCondCov_def, H, Φs, Matrix.mul_assoc]
    have h3 : ∑ c : ι, ∑ k : κ, (N k * H) a c * (N k * Φs) b c =
        (∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b := by
      rw [Finset.sum_comm, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc ∑ c : ι, (N k * H) a c * (N k * Φs) b c
          = ∑ c : ι, (N k * H) a c * (Φsᵀ * (N k)ᵀ) c b :=
            Finset.sum_congr rfl fun c _ ↦ by
              rw [← Matrix.transpose_mul, Matrix.transpose_apply]
        _ = ((N k * H) * (Φsᵀ * (N k)ᵀ)) a b := by rw [Matrix.mul_apply]
        _ = (N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b := by
            simp only [affineCondCov_def, H, Φs, Matrix.mul_assoc]
    change ∑ c : ι, (H a c * (D * Φs) b c + Φs b c * (D * H + Q * Ψsᵀ) a c +
        ∑ k : κ, (N k * H) a c * (N k * Φs) b c) = _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]
    simp only [Matrix.add_apply]; ring
  · let H := Φ s ω * malliavinGramian Ψ Q s ω
    let Φs := Φ s ω
    have h1 : ∑ c : ι, H a c * (N k * Φs) b c = (affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b := by
      calc ∑ c : ι, H a c * (N k * Φs) b c
          = ∑ c : ι, H a c * (Φsᵀ * (N k)ᵀ) c b :=
            Finset.sum_congr rfl fun c _ ↦ by
              rw [← Matrix.transpose_mul, Matrix.transpose_apply]
        _ = (H * (Φsᵀ * (N k)ᵀ)) a b := by rw [Matrix.mul_apply]
        _ = (affineCondCov Φ Ψ Q s ω * (N k)ᵀ) a b := by
            simp only [affineCondCov_def, H, Φs, Matrix.mul_assoc]
    have h2 : ∑ c : ι, Φs b c * (N k * H) a c = (N k * affineCondCov Φ Ψ Q s ω) a b := by
      calc ∑ c : ι, Φs b c * (N k * H) a c
          = ((N k * H) * Φsᵀ) a b := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.transpose_apply, mul_comm]
        _ = (N k * affineCondCov Φ Ψ Q s ω) a b := by
            simp only [affineCondCov_def, H, Φs, Matrix.mul_assoc]
    change ∑ c : ι, (H a c * (N k * Φs) b c + Φs b c * (N k * H) a c) = _
    rw [Finset.sum_add_distrib, h1, h2, Matrix.add_apply, add_comm]

/-- Almost-sure initial value and sample-path continuity of `affineCondMean Φ Ψ b`. -/
theorem ae_forall_affineCondMean_zero_cont [DecidableEq ι] [Fintype κ]
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ0 : ∀ᵐ ω ∂(multiWienerMeasure κ), Φ 0 ω = 1)
    (hΦ_cont : ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t : ℝ≥0 ↦ Φ t ω))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      (∀ x : ι → ℝ, affineCondMean Φ Ψ b 0 ω x = x) ∧
      (∀ x : ι → ℝ, Continuous (fun t : ℝ≥0 ↦ affineCondMean Φ Ψ b t ω x)) := by
  have hF_ito := isBoundedMultiItoProcess_affineForcingIntegral hΨ_pred hΨ_bdd hb_meas hb_bdd
  have hcont_F : ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t : ℝ≥0 ↦ affineForcingIntegral Ψ b t ω) := by
    filter_upwards [ae_all_iff.mpr fun a ↦ (hF_ito a).ae_continuous_X] with ω hω
    exact continuous_pi hω
  filter_upwards [hΦ0, hΦ_cont, hcont_F] with ω hΦ0ω hcΦ hcF
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hF0 : affineForcingIntegral Ψ b 0 ω = 0 := by
      ext a; simp [affineForcingIntegral_apply]
    simp [affineCondMean_def, hΦ0ω, hF0]
  · refine continuous_pi fun a ↦ ?_
    have hent (p q : ι) : Continuous (fun t : ℝ≥0 ↦ Φ t ω p q) :=
      (continuous_apply q).comp ((continuous_apply p).comp hcΦ)
    have hFc (c : ι) : Continuous (fun t : ℝ≥0 ↦ affineForcingIntegral Ψ b t ω c) :=
      (continuous_apply c).comp hcF
    simp only [affineCondMean_def, Matrix.mulVec, dotProduct, Pi.add_apply]
    fun_prop

/-- Deterministic quadratic-growth bound for `affineCondMean Φ Ψ b t ω x` uniform over `t ≤ T`
and a.e. `ω`, given uniform `ℓ²`-operator bounds on `Φ` and `Ψ` and bounded forcing `b`. -/
theorem exists_ae_forall_affineCondMean_bound [Fintype κ]
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ} (T : ℝ≥0)
    {MΦ MΨ : ℝ} (hMΦ : 0 ≤ MΦ) (hMΨ : 0 ≤ MΨ)
    (hΦ_norm : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t ≤ T, ∀ v : ι → ℝ,
      dotProduct ((Φ t ω).mulVec v) ((Φ t ω).mulVec v) ≤ MΦ * dotProduct v v)
    (hΨ_norm : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t ≤ T, ∀ v : ι → ℝ,
      dotProduct ((Ψ t ω).mulVec v) ((Ψ t ω).mulVec v) ≤ MΨ * dotProduct v v)
    {b : ℝ≥0 → ι → ℝ}
    (hb_bdd : ∀ S : ℝ≥0, ∃ M : ℝ, ∀ s ≤ S, ∀ c : ι, |b s c| ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t ≤ T, ∀ x : ι → ℝ,
      dotProduct (affineCondMean Φ Ψ b t ω x) (affineCondMean Φ Ψ b t ω x) ≤
        2 * MΦ * dotProduct x x + K := by
  obtain ⟨Mb, hMb⟩ := hb_bdd T
  let Mb' : ℝ := max 0 Mb
  let C_F : ℝ := Real.sqrt (MΨ * (Fintype.card ι : ℝ)) * Mb'
  let K : ℝ := 2 * MΦ * (Fintype.card ι : ℝ) * ((T : ℝ) * C_F) ^ 2
  have hMb'_nn : 0 ≤ Mb' := le_max_left 0 Mb
  have hCF_nn : 0 ≤ C_F := mul_nonneg (Real.sqrt_nonneg _) hMb'_nn
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [hΦ_norm, hΨ_norm] with ω hΦω hΨω t ht x
  have h1 : dotProduct (affineCondMean Φ Ψ b t ω x) (affineCondMean Φ Ψ b t ω x) ≤
      MΦ * dotProduct (x + affineForcingIntegral Ψ b t ω) (x + affineForcingIntegral Ψ b t ω) := by
    rw [affineCondMean_def]
    exact hΦω t ht (x + affineForcingIntegral Ψ b t ω)
  have h2 : dotProduct (x + affineForcingIntegral Ψ b t ω) (x + affineForcingIntegral Ψ b t ω) ≤
      2 * dotProduct x x +
        2 * dotProduct (affineForcingIntegral Ψ b t ω) (affineForcingIntegral Ψ b t ω) := by
    simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (x i - affineForcingIntegral Ψ b t ω i)]
  have hcoord (a : ι) : |affineForcingIntegral Ψ b t ω a| ≤ (T : ℝ) * C_F := by
    rw [affineForcingIntegral_apply]
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := TauCeti.nnvolume)
      (s := Set.Ioc 0 t) (C := C_F)
      (by simp [TauCeti.nnvolume_Ioc])
      (f := fun s ↦ ((Ψ s ω).mulVec (b s)) a) fun s hs ↦ by
      rw [Real.norm_eq_abs]
      have hsT : s ≤ T := hs.2.trans ht
      have hvec_sq : dotProduct (b s) (b s) ≤ (Fintype.card ι : ℝ) * Mb' ^ 2 := by
        calc dotProduct (b s) (b s)
            = ∑ c : ι, (b s c) ^ 2 := by simp [dotProduct, sq]
          _ ≤ ∑ _c : ι, Mb' ^ 2 := Finset.sum_le_sum fun c _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) ((hMb s hsT c).trans (le_max_right _ _)) 2
          _ = (Fintype.card ι : ℝ) * Mb' ^ 2 := by simp
      have hsq : (((Ψ s ω).mulVec (b s)) a) ^ 2 ≤ C_F ^ 2 := by
        calc (((Ψ s ω).mulVec (b s)) a) ^ 2
            ≤ dotProduct ((Ψ s ω).mulVec (b s)) ((Ψ s ω).mulVec (b s)) :=
              sq_le_dotProduct_self _ a
          _ ≤ MΨ * dotProduct (b s) (b s) := hΨω s hsT (b s)
          _ ≤ MΨ * ((Fintype.card ι : ℝ) * Mb' ^ 2) :=
              mul_le_mul_of_nonneg_left hvec_sq hMΨ
          _ = C_F ^ 2 := by
              dsimp only [C_F]
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hMΨ (Nat.cast_nonneg _))]
              ring
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hCF_nn]
      exact Real.sqrt_le_sqrt hsq
    rw [Real.norm_eq_abs, Measure.real, TauCeti.nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal] at hbd
    exact (hbd.trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hCF_nn)
  have hF_sq : dotProduct (affineForcingIntegral Ψ b t ω) (affineForcingIntegral Ψ b t ω) ≤
      (Fintype.card ι : ℝ) * ((T : ℝ) * C_F) ^ 2 := by
    calc dotProduct (affineForcingIntegral Ψ b t ω) (affineForcingIntegral Ψ b t ω)
        = ∑ a : ι, (affineForcingIntegral Ψ b t ω a) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _a : ι, ((T : ℝ) * C_F) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
      _ = (Fintype.card ι : ℝ) * ((T : ℝ) * C_F) ^ 2 := by simp
  have hMΦ_2 := mul_le_mul_of_nonneg_left h2 hMΦ
  have hF_mul := mul_le_mul_of_nonneg_left hF_sq (by linarith : 0 ≤ 2 * MΦ)
  dsimp only [K]
  linarith

end CondMeanCovIto

/-! ### Section 2: Characteristic-Function Dynkin Identities and Fourier Generator Formulas -/

section CharFunDynkin

variable {ι κ : Type*} [Fintype ι]

/-- Real part of the Gaussian characteristic function `exp(-½ ξᵀ C ξ) * cos(ξ · m)`. -/
@[expose]
def charFunRe (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) * Real.cos (dotProduct ξ m)

/-- Imaginary part of the Gaussian characteristic function `exp(-½ ξᵀ C ξ) * sin(ξ · m)`. -/
@[expose]
def charFunIm (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) * Real.sin (dotProduct ξ m)

@[simp] lemma charFunRe_apply (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) :
    charFunRe ξ m C =
      Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) * Real.cos (dotProduct ξ m) := rfl

@[simp] lemma charFunIm_apply (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) :
    charFunIm ξ m C =
      Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) * Real.sin (dotProduct ξ m) := rfl

/-- Real multiplier appearing in the Itô drift of the conditional Gaussian characteristic function
for a general affine diffusion with coefficients `(D, N, Q)`. -/
@[expose]
def affineCharFunDriftCoeffRe [Fintype κ] (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (Q : Matrix ι ι ℝ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  -dotProduct ξ (D.mulVec (C.mulVec ξ)) -
    (1 / 2 : ℝ) * dotProduct ξ (Q.mulVec ξ) -
    (1 / 2 : ℝ) * ∑ k : κ, dotProduct ((N k)ᵀ.mulVec ξ) (C.mulVec ((N k)ᵀ.mulVec ξ)) +
    (1 / 2 : ℝ) * ∑ k : κ,
      ((-dotProduct ξ ((N k).mulVec (C.mulVec ξ))) ^ 2 -
        (dotProduct ξ ((N k).mulVec m)) ^ 2)

/-- Imaginary multiplier appearing in the Itô drift of the conditional Gaussian characteristic
function for a general affine diffusion with coefficients `(D, N, b)`. -/
@[expose]
def affineCharFunDriftCoeffIm [Fintype κ] (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (b : ι → ℝ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  dotProduct ξ (D.mulVec m + b) +
    ∑ k : κ, (-dotProduct ξ ((N k).mulVec (C.mulVec ξ))) * dotProduct ξ ((N k).mulVec m)

@[simp] lemma affineCharFunDriftCoeffRe_apply [Fintype κ] (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) :
    affineCharFunDriftCoeffRe D N Q ξ m C =
      -dotProduct ξ (D.mulVec (C.mulVec ξ)) -
        (1 / 2 : ℝ) * dotProduct ξ (Q.mulVec ξ) -
        (1 / 2 : ℝ) * ∑ k : κ, dotProduct ((N k)ᵀ.mulVec ξ) (C.mulVec ((N k)ᵀ.mulVec ξ)) +
        (1 / 2 : ℝ) * ∑ k : κ,
          ((-dotProduct ξ ((N k).mulVec (C.mulVec ξ))) ^ 2 -
            (dotProduct ξ ((N k).mulVec m)) ^ 2) := rfl

@[simp] lemma affineCharFunDriftCoeffIm_apply [Fintype κ] (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (b : ι → ℝ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) :
    affineCharFunDriftCoeffIm D N b ξ m C =
      dotProduct ξ (D.mulVec m + b) +
        ∑ k : κ, (-dotProduct ξ ((N k).mulVec (C.mulVec ξ))) *
          dotProduct ξ ((N k).mulVec m) := rfl

private lemma dotProduct_mul_transpose_mulVec {A C : Matrix ι ι ℝ} (hC : Cᵀ = C) (ξ : ι → ℝ) :
    dotProduct ξ ((C * Aᵀ).mulVec ξ) = dotProduct ξ (A.mulVec (C.mulVec ξ)) := by
  have h1 : dotProduct ξ ((C * Aᵀ).mulVec ξ) = dotProduct ((C * Aᵀ)ᵀ.mulVec ξ) ξ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1, Matrix.transpose_mul, Matrix.transpose_transpose, hC, dotProduct_comm,
    Matrix.mulVec_mulVec]

private lemma dotProduct_mul_transpose_mul_self (A C : Matrix ι ι ℝ) (ξ : ι → ℝ) :
    dotProduct ξ ((A * C * Aᵀ).mulVec ξ) = dotProduct (Aᵀ.mulVec ξ) (C.mulVec (Aᵀ.mulVec ξ)) := by
  calc dotProduct ξ ((A * C * Aᵀ).mulVec ξ)
      = dotProduct ξ (A.mulVec (C.mulVec (Aᵀ.mulVec ξ))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (Aᵀ.mulVec ξ) (C.mulVec (Aᵀ.mulVec ξ)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma isBoundedMultiItoProcess_negHalfQuadCov [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (ξ : ι → ℝ) :
    IsBoundedMultiItoProcess
      (fun t ω ↦ -(1 / 2 : ℝ) * dotProduct ξ ((affineCondCov Φ Ψ Q t ω).mulVec ξ))
      (fun _ ↦ 0)
      (fun s ω ↦ -dotProduct ξ (D.mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ)) -
        (1 / 2 : ℝ) * dotProduct ξ (Q.mulVec ξ) -
        (1 / 2 : ℝ) * ∑ k : κ,
          dotProduct ((N k)ᵀ.mulVec ξ) ((affineCondCov Φ Ψ Q s ω).mulVec ((N k)ᵀ.mulVec ξ)))
      (fun k s ω ↦ -dotProduct ξ ((N k).mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ))) := by
  have hC := isBoundedMultiItoProcess_affineCondCov hΦ hΨ_pred hΨ_bdd hΦΨ Q
  have hinner (a : ι) := isBoundedMultiItoProcess_finsetSum (Finset.univ : Finset ι) fun b _ ↦
    (hC a b).const_mul (ξ b)
  have hquad := (isBoundedMultiItoProcess_finsetSum (Finset.univ : Finset ι) fun a _ ↦
    (hinner a).const_mul (ξ a)).const_mul (-(1 / 2 : ℝ))
  have hX_eq : (fun t ω ↦ -(1 / 2 : ℝ) *
      ∑ a : ι, ξ a * ∑ b : ι, ξ b * affineCondCov Φ Ψ Q t ω a b) =
      fun t ω ↦ -(1 / 2 : ℝ) * dotProduct ξ ((affineCondCov Φ Ψ Q t ω).mulVec ξ) := by
    ext t ω; congr 1
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hX0_eq : (fun _ : MultiWienerSpace κ ↦
      -(1 / 2 : ℝ) * ∑ a : ι, ξ a * ∑ b : ι, ξ b * (0 : ℝ)) = fun _ ↦ 0 := by ext; simp
  rw [hX_eq, hX0_eq] at hquad
  refine isBoundedMultiItoProcess_congr_drift_diff hquad (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
  · have hM (M : Matrix ι ι ℝ) :
        ∑ a : ι, ξ a * ∑ b : ι, ξ b * M a b = dotProduct ξ (M.mulVec ξ) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hM, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_add,
      dotProduct_mul_transpose_mulVec (affineCondCov_transpose hQ s ω) ξ,
      Matrix.mulVec_mulVec]
    have hsum : dotProduct ξ
        ((∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ).mulVec ξ) =
        ∑ k : κ,
          dotProduct ((N k)ᵀ.mulVec ξ) ((affineCondCov Φ Ψ Q s ω).mulVec ((N k)ᵀ.mulVec ξ)) := by
      have hvec : (∑ k : κ, N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ).mulVec ξ =
          ∑ k : κ, (N k * affineCondCov Φ Ψ Q s ω * (N k)ᵀ).mulVec ξ := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hvec, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ ↦
        dotProduct_mul_transpose_mul_self (N k) (affineCondCov Φ Ψ Q s ω) ξ
    rw [hsum]; ring
  · have hM (M : Matrix ι ι ℝ) :
        ∑ a : ι, ξ a * ∑ b : ι, ξ b * M a b = dotProduct ξ (M.mulVec ξ) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hM, Matrix.add_mulVec, dotProduct_add,
      dotProduct_mul_transpose_mulVec (affineCondCov_transpose hQ s ω) ξ, Matrix.mulVec_mulVec]
    ring

private lemma isBoundedMultiItoProcess_dotAffineCondMean [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M)
    (ξ x : ι → ℝ) :
    IsBoundedMultiItoProcess
      (fun t ω ↦ dotProduct ξ (affineCondMean Φ Ψ b t ω x)) (fun _ ↦ dotProduct ξ x)
      (fun s ω ↦ dotProduct ξ (D.mulVec (affineCondMean Φ Ψ b s ω x) + b s))
      (fun k s ω ↦ dotProduct ξ ((N k).mulVec (affineCondMean Φ Ψ b s ω x))) := by
  have hm := isBoundedMultiItoProcess_affineCondMean hΦ hΨ_pred hΨ_bdd hΦΨ hb_meas hb_bdd x
  exact isBoundedMultiItoProcess_finsetSum (Finset.univ : Finset ι) fun a _ ↦
    (hm a).const_mul (ξ a)

/-- Itô representation of `charFunRe ξ (affineCondMean Φ Ψ b t ω x) (affineCondCov Φ Ψ Q t ω)`.
-/
theorem isBoundedMultiItoProcess_affineCharFunRe [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M)
    (ξ x : ι → ℝ) :
    IsBoundedMultiItoProcess
      (fun t ω ↦ charFunRe ξ (affineCondMean Φ Ψ b t ω x) (affineCondCov Φ Ψ Q t ω))
      (fun _ ↦ Real.cos (dotProduct ξ x))
      (fun s ω ↦
        charFunRe ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          affineCharFunDriftCoeffRe D N Q ξ
            (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) -
        charFunIm ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          affineCharFunDriftCoeffIm D N (b s) ξ
            (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω))
      (fun k s ω ↦
        charFunRe ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          (-dotProduct ξ ((N k).mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ))) -
        charFunIm ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          dotProduct ξ ((N k).mulVec (affineCondMean Φ Ψ b s ω x))) := by
  have hA := (isBoundedMultiItoProcess_negHalfQuadCov hΦ hΨ_pred hΨ_bdd hΦΨ hQ ξ).comp_exp
  have hΘ := (isBoundedMultiItoProcess_dotAffineCondMean hΦ hΨ_pred hΨ_bdd hΦΨ hb_meas hb_bdd
    ξ x).comp_cos
  have hmul := hA.mul hΘ
  have hX0 : (fun _ : MultiWienerSpace κ ↦ Real.exp 0 * Real.cos (dotProduct ξ x)) =
      fun _ ↦ Real.cos (dotProduct ξ x) := by ext; simp
  rw [hX0] at hmul
  refine isBoundedMultiItoProcess_congr_drift_diff hmul (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
  · set E := Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ((affineCondCov Φ Ψ Q s ω).mulVec ξ))
    set C := Real.cos (dotProduct ξ (affineCondMean Φ Ψ b s ω x))
    set S := Real.sin (dotProduct ξ (affineCondMean Φ Ψ b s ω x))
    set aA := -dotProduct ξ (D.mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ)) -
      (1 / 2 : ℝ) * dotProduct ξ (Q.mulVec ξ) -
      (1 / 2 : ℝ) * ∑ k : κ,
        dotProduct ((N k)ᵀ.mulVec ξ) ((affineCondCov Φ Ψ Q s ω).mulVec ((N k)ᵀ.mulVec ξ))
    set aΘ := dotProduct ξ (D.mulVec (affineCondMean Φ Ψ b s ω x) + b s)
    set bA : κ → ℝ := fun k ↦ -dotProduct ξ ((N k).mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ))
    set bΘ : κ → ℝ := fun k ↦ dotProduct ξ ((N k).mulVec (affineCondMean Φ Ψ b s ω x))
    have hsum_qv : ∑ k : κ, (E * bA k) * (-S * bΘ k) = -(E * S) * ∑ k : κ, bA k * bΘ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_sq : ∑ k : κ, (bA k ^ 2 - bΘ k ^ 2) =
        (∑ k : κ, bA k ^ 2) - ∑ k : κ, bΘ k ^ 2 := Finset.sum_sub_distrib _ _
    simp only [charFunRe_apply, charFunIm_apply,
      affineCharFunDriftCoeffRe_apply, affineCharFunDriftCoeffIm_apply]
    change E * (-S * aΘ + (1 / 2 : ℝ) * -C * ∑ k : κ, bΘ k ^ 2) +
        C * (E * aA + (1 / 2 : ℝ) * E * ∑ k : κ, bA k ^ 2) +
        ∑ k : κ, (E * bA k) * (-S * bΘ k) =
      E * C * (aA + (1 / 2 : ℝ) * ∑ k : κ, (bA k ^ 2 - bΘ k ^ 2)) -
      E * S * (aΘ + ∑ k : κ, bA k * bΘ k)
    rw [hsum_qv, hsum_sq]; ring
  · simp only [charFunRe_apply, charFunIm_apply]; ring

/-- Itô representation of `charFunIm ξ (affineCondMean Φ Ψ b t ω x) (affineCondCov Φ Ψ Q t ω)`.
-/
theorem isBoundedMultiItoProcess_affineCharFunIm [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M)
    (ξ x : ι → ℝ) :
    IsBoundedMultiItoProcess
      (fun t ω ↦ charFunIm ξ (affineCondMean Φ Ψ b t ω x) (affineCondCov Φ Ψ Q t ω))
      (fun _ ↦ Real.sin (dotProduct ξ x))
      (fun s ω ↦
        charFunIm ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          affineCharFunDriftCoeffRe D N Q ξ
            (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) +
        charFunRe ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          affineCharFunDriftCoeffIm D N (b s) ξ
            (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω))
      (fun k s ω ↦
        charFunIm ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          (-dotProduct ξ ((N k).mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ))) +
        charFunRe ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
          dotProduct ξ ((N k).mulVec (affineCondMean Φ Ψ b s ω x))) := by
  have hA := (isBoundedMultiItoProcess_negHalfQuadCov hΦ hΨ_pred hΨ_bdd hΦΨ hQ ξ).comp_exp
  have hΘ := (isBoundedMultiItoProcess_dotAffineCondMean hΦ hΨ_pred hΨ_bdd hΦΨ hb_meas hb_bdd
    ξ x).comp_sin
  have hmul := hA.mul hΘ
  have hX0 : (fun _ : MultiWienerSpace κ ↦ Real.exp 0 * Real.sin (dotProduct ξ x)) =
      fun _ ↦ Real.sin (dotProduct ξ x) := by ext; simp
  rw [hX0] at hmul
  refine isBoundedMultiItoProcess_congr_drift_diff hmul (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
  · set E := Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ((affineCondCov Φ Ψ Q s ω).mulVec ξ))
    set C := Real.cos (dotProduct ξ (affineCondMean Φ Ψ b s ω x))
    set S := Real.sin (dotProduct ξ (affineCondMean Φ Ψ b s ω x))
    set aA := -dotProduct ξ (D.mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ)) -
      (1 / 2 : ℝ) * dotProduct ξ (Q.mulVec ξ) -
      (1 / 2 : ℝ) * ∑ k : κ,
        dotProduct ((N k)ᵀ.mulVec ξ) ((affineCondCov Φ Ψ Q s ω).mulVec ((N k)ᵀ.mulVec ξ))
    set aΘ := dotProduct ξ (D.mulVec (affineCondMean Φ Ψ b s ω x) + b s)
    set bA : κ → ℝ := fun k ↦ -dotProduct ξ ((N k).mulVec ((affineCondCov Φ Ψ Q s ω).mulVec ξ))
    set bΘ : κ → ℝ := fun k ↦ dotProduct ξ ((N k).mulVec (affineCondMean Φ Ψ b s ω x))
    have hsum_qv : ∑ k : κ, (E * bA k) * (C * bΘ k) = (E * C) * ∑ k : κ, bA k * bΘ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_sq : ∑ k : κ, (bA k ^ 2 - bΘ k ^ 2) =
        (∑ k : κ, bA k ^ 2) - ∑ k : κ, bΘ k ^ 2 := Finset.sum_sub_distrib _ _
    simp only [charFunRe_apply, charFunIm_apply,
      affineCharFunDriftCoeffRe_apply, affineCharFunDriftCoeffIm_apply]
    change E * (C * aΘ + (1 / 2 : ℝ) * -S * ∑ k : κ, bΘ k ^ 2) +
        S * (E * aA + (1 / 2 : ℝ) * E * ∑ k : κ, bA k ^ 2) +
        ∑ k : κ, (E * bA k) * (C * bΘ k) =
      E * S * (aA + (1 / 2 : ℝ) * ∑ k : κ, (bA k ^ 2 - bΘ k ^ 2)) +
      E * C * (aΘ + ∑ k : κ, bA k * bΘ k)
    rw [hsum_qv, hsum_sq]; ring
  · simp only [charFunRe_apply, charFunIm_apply]; ring

private lemma isBoundedMultiItoProcess_integral_sub_const_eq [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {c : ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X (fun _ ↦ c) a b) (t : ℝ≥0) :
    (∫ ω, X t ω ∂(multiWienerMeasure κ)) - c =
      ∫ s in Set.Ioc 0 t, (∫ ω, a s ω ∂(multiWienerMeasure κ)) ∂TauCeti.nnvolume := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have h1 := hX.integral_eq t
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  obtain ⟨Ma, hMa⟩ := hX.local_bound_drift t
  have hprod : Integrable (Function.uncurry a) ((TauCeti.Probability.timeMeasure t).prod P) :=
    (integrable_const (max 0 Ma)).mono'
      (hX.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (by
        filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with p hp
        rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
        exact (hMa p.1 hp.2 p.2).trans (le_max_right _ _))
  have hfub := integral_prod_symm (Function.uncurry a) hprod
  have hrew1 : (∫ ω, (∫ s in Set.Ioc 0 t, a s ω ∂TauCeti.nnvolume) ∂P) =
      ∫ ω, (∫ s, Function.uncurry a (s, ω) ∂(TauCeti.Probability.timeMeasure t)) ∂P := by
    simp [TauCeti.Probability.timeMeasure_def, ← TauCeti.nnvolume_def]
  have hrew2 : (∫ s in Set.Ioc 0 t, (∫ ω, a s ω ∂P) ∂TauCeti.nnvolume) =
      ∫ s, (∫ ω, Function.uncurry a (s, ω) ∂P) ∂(TauCeti.Probability.timeMeasure t) := by
    simp [TauCeti.Probability.timeMeasure_def, ← TauCeti.nnvolume_def]
  have hfub' : ∫ ω, (∫ s in Set.Ioc 0 t, a s ω ∂TauCeti.nnvolume) ∂P =
      ∫ s in Set.Ioc 0 t, (∫ ω, a s ω ∂P) ∂TauCeti.nnvolume := by
    rw [hrew1, hrew2, ← hfub, integral_prod _ hprod]
  rw [hfub'] at h1
  linarith

/-- **Integrated cosine characteristic-function Dynkin identity** for general linear-SDE
conditional Gaussian laws. -/
theorem integral_affineCharFunRe_eq [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M)
    (ξ x : ι → ℝ) (t : ℝ≥0) :
    (∫ ω, charFunRe ξ (affineCondMean Φ Ψ b t ω x) (affineCondCov Φ Ψ Q t ω)
        ∂(multiWienerMeasure κ)) - Real.cos (dotProduct ξ x) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω,
          (charFunRe ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
              affineCharFunDriftCoeffRe D N Q ξ
                (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) -
            charFunIm ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
              affineCharFunDriftCoeffIm D N (b s) ξ
                (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω))
          ∂(multiWienerMeasure κ)) ∂TauCeti.nnvolume :=
  isBoundedMultiItoProcess_integral_sub_const_eq
    (isBoundedMultiItoProcess_affineCharFunRe hΦ hΨ_pred hΨ_bdd hΦΨ hQ hb_meas hb_bdd ξ x) t

/-- **Integrated sine characteristic-function Dynkin identity** for general linear-SDE
conditional Gaussian laws. -/
theorem integral_affineCharFunIm_eq [DecidableEq ι] [Fintype κ]
    {D : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {Φ Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hΦ : ∀ a b : ι,
      IsBoundedMultiItoProcess (fun t ω ↦ Φ t ω a b) (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (D * Φ s ω) a b) (fun k s ω ↦ (N k * Φ s ω) a b))
    (hΨ_pred : ∀ a b : ι,
      IsStronglyPredictable (multiWienerFiltration κ) (fun s ω ↦ Ψ s ω a b))
    (hΨ_bdd : ∀ (a b : ι) (T : ℝ≥0), ∃ M : ℝ, ∀ s ≤ T, ∀ ω, |Ψ s ω a b| ≤ M)
    (hΦΨ : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, Φ s ω * Ψ s ω = 1)
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    {b : ℝ≥0 → ι → ℝ}
    (hb_meas : ∀ c : ι, Measurable (fun s : ℝ≥0 ↦ b s c))
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |b s c| ≤ M)
    (ξ x : ι → ℝ) (t : ℝ≥0) :
    (∫ ω, charFunIm ξ (affineCondMean Φ Ψ b t ω x) (affineCondCov Φ Ψ Q t ω)
        ∂(multiWienerMeasure κ)) - Real.sin (dotProduct ξ x) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω,
          (charFunIm ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
              affineCharFunDriftCoeffRe D N Q ξ
                (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) +
            charFunRe ξ (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω) *
              affineCharFunDriftCoeffIm D N (b s) ξ
                (affineCondMean Φ Ψ b s ω x) (affineCondCov Φ Ψ Q s ω))
          ∂(multiWienerMeasure κ)) ∂TauCeti.nnvolume :=
  isBoundedMultiItoProcess_integral_sub_const_eq
    (isBoundedMultiItoProcess_affineCharFunIm hΦ hΨ_pred hΨ_bdd hΦΨ hQ hb_meas hb_bdd ξ x) t

/-- Infinitesimal generator of an affine diffusion with drift `y ↦ D y + b`, multiplicative
diffusion fields `y ↦ N k y` (`k : κ`), and additive covariance `Q`. -/
@[expose]
def affineGenerator [DecidableEq ι] [Fintype κ] (D : Matrix ι ι ℝ) (b : ι → ℝ)
    (N : κ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  fderiv ℝ F y (D.mulVec y + b) +
    (1 / 2 : ℝ) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) y ((N k).mulVec y) ((N k).mulVec y) +
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
      Q i j * fderiv ℝ (fderiv ℝ F) y (Pi.single i 1) (Pi.single j 1)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.affineGenerator`. -/
lemma affineGenerator_apply [DecidableEq ι] [Fintype κ] (D : Matrix ι ι ℝ) (b : ι → ℝ)
    (N : κ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    affineGenerator D b N Q F y =
      fderiv ℝ F y (D.mulVec y + b) +
        (1 / 2 : ℝ) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) y ((N k).mulVec y) ((N k).mulVec y) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          Q i j * fderiv ℝ (fderiv ℝ F) y (Pi.single i 1) (Pi.single j 1) := rfl

private noncomputable def dotProductCLM (ξ : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v ↦ dotProduct ξ v
       map_add' := fun u v ↦ dotProduct_add ξ u v
       map_smul' := fun c v ↦ by rw [dotProduct_smul, RingHom.id_apply] } : (ι → ℝ) →ₗ[ℝ] ℝ)

private lemma dotProductCLM_apply (ξ v : ι → ℝ) : dotProductCLM ξ v = dotProduct ξ v := rfl

private lemma fderiv_cos_dotProduct (ξ y : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ Real.cos (dotProduct ξ z)) y =
      (-Real.sin (dotProduct ξ y)) • dotProductCLM ξ :=
  ((Real.hasDerivAt_cos (dotProduct ξ y)).comp_hasFDerivAt y
    (dotProductCLM ξ).hasFDerivAt).fderiv

private lemma fderiv_sin_dotProduct (ξ y : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ Real.sin (dotProduct ξ z)) y =
      (Real.cos (dotProduct ξ y)) • dotProductCLM ξ :=
  ((Real.hasDerivAt_sin (dotProduct ξ y)).comp_hasFDerivAt y
    (dotProductCLM ξ).hasFDerivAt).fderiv

private lemma fderiv_fderiv_cos_dotProduct (ξ y u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ Real.cos (dotProduct ξ z))) y u v =
      -Real.cos (dotProduct ξ y) * dotProduct ξ u * dotProduct ξ v := by
  let L := dotProductCLM ξ
  have hfun : fderiv ℝ (fun z : ι → ℝ ↦ Real.cos (dotProduct ξ z)) =
      fun z ↦ (-Real.sin (dotProduct ξ z)) • L := funext (fderiv_cos_dotProduct ξ)
  have hd : HasFDerivAt (fun z : ι → ℝ ↦ (-Real.sin (dotProduct ξ z)) • L)
      (((-Real.cos (dotProduct ξ y)) • L).smulRight L) y :=
    ((Real.hasDerivAt_sin (dotProduct ξ y)).neg.comp_hasFDerivAt y L.hasFDerivAt).smul_const L
  rw [hfun, hd.fderiv]
  simp [L, dotProductCLM_apply, mul_assoc]

private lemma fderiv_fderiv_sin_dotProduct (ξ y u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ Real.sin (dotProduct ξ z))) y u v =
      -Real.sin (dotProduct ξ y) * dotProduct ξ u * dotProduct ξ v := by
  let L := dotProductCLM ξ
  have hfun : fderiv ℝ (fun z : ι → ℝ ↦ Real.sin (dotProduct ξ z)) =
      fun z ↦ (Real.cos (dotProduct ξ z)) • L := funext (fderiv_sin_dotProduct ξ)
  have hd : HasFDerivAt (fun z : ι → ℝ ↦ (Real.cos (dotProduct ξ z)) • L)
      (((-Real.sin (dotProduct ξ y)) • L).smulRight L) y :=
    ((Real.hasDerivAt_cos (dotProduct ξ y)).comp_hasFDerivAt y L.hasFDerivAt).smul_const L
  rw [hfun, hd.fderiv]
  simp [L, dotProductCLM_apply, mul_assoc]

/-- Explicit action of `affineGenerator D b N Q` on the cosine Fourier mode `y ↦ cos (ξ · y)`. -/
theorem affineGenerator_cos_dotProduct [DecidableEq ι] [Fintype κ]
    (D : Matrix ι ι ℝ) (b : ι → ℝ) (N : κ → Matrix ι ι ℝ)
    (Q : Matrix ι ι ℝ) (ξ y : ι → ℝ) :
    affineGenerator D b N Q (fun z ↦ Real.cos (dotProduct ξ z)) y =
      -Real.sin (dotProduct ξ y) * dotProduct ξ (D.mulVec y + b) -
        (1 / 2 : ℝ) * Real.cos (dotProduct ξ y) *
          (dotProduct ξ (Q.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((N k).mulVec y)) ^ 2) := by
  have hsingle (i : ι) : dotProduct ξ (Pi.single i (1 : ℝ)) = ξ i := by
    simp [dotProduct, Pi.single_apply]
  have hQ : ∑ i : ι, ∑ j : ι,
      Q i j * (-Real.cos (dotProduct ξ y) * dotProduct ξ (Pi.single i 1) *
        dotProduct ξ (Pi.single j 1)) =
      -Real.cos (dotProduct ξ y) * dotProduct ξ (Q.mulVec ξ) := by
    simp_rw [hsingle]
    have hdot : dotProduct ξ (Q.mulVec ξ) = ∑ i : ι, ∑ j : ι, Q i j * (ξ i * ξ j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [affineGenerator_apply, fderiv_cos_dotProduct]
  simp only [smul_apply, smul_eq_mul, dotProductCLM_apply, fderiv_fderiv_cos_dotProduct]
  rw [hQ]
  have hN : ∑ k : κ, -Real.cos (dotProduct ξ y) * dotProduct ξ ((N k).mulVec y) *
      dotProduct ξ ((N k).mulVec y) =
      -Real.cos (dotProduct ξ y) * ∑ k : κ, (dotProduct ξ ((N k).mulVec y)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hN]
  ring

/-- Explicit action of `affineGenerator D b N Q` on the sine Fourier mode `y ↦ sin (ξ · y)`. -/
theorem affineGenerator_sin_dotProduct [DecidableEq ι] [Fintype κ]
    (D : Matrix ι ι ℝ) (b : ι → ℝ) (N : κ → Matrix ι ι ℝ)
    (Q : Matrix ι ι ℝ) (ξ y : ι → ℝ) :
    affineGenerator D b N Q (fun z ↦ Real.sin (dotProduct ξ z)) y =
      Real.cos (dotProduct ξ y) * dotProduct ξ (D.mulVec y + b) -
        (1 / 2 : ℝ) * Real.sin (dotProduct ξ y) *
          (dotProduct ξ (Q.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((N k).mulVec y)) ^ 2) := by
  have hsingle (i : ι) : dotProduct ξ (Pi.single i (1 : ℝ)) = ξ i := by
    simp [dotProduct, Pi.single_apply]
  have hQ : ∑ i : ι, ∑ j : ι,
      Q i j * (-Real.sin (dotProduct ξ y) * dotProduct ξ (Pi.single i 1) *
        dotProduct ξ (Pi.single j 1)) =
      -Real.sin (dotProduct ξ y) * dotProduct ξ (Q.mulVec ξ) := by
    simp_rw [hsingle]
    have hdot : dotProduct ξ (Q.mulVec ξ) = ∑ i : ι, ∑ j : ι, Q i j * (ξ i * ξ j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [affineGenerator_apply, fderiv_sin_dotProduct]
  simp only [smul_apply, smul_eq_mul, dotProductCLM_apply, fderiv_fderiv_sin_dotProduct]
  rw [hQ]
  have hN : ∑ k : κ, -Real.sin (dotProduct ξ y) * dotProduct ξ ((N k).mulVec y) *
      dotProduct ξ ((N k).mulVec y) =
      -Real.sin (dotProduct ξ y) * ∑ k : κ, (dotProduct ξ ((N k).mulVec y)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hN]
  ring

end CharFunDynkin

end PaperLib.ProbabilityTheory
