module

public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail
public import PaperLib.Statistics.GaussianProcess.Defs

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Gaussian Process Information Gain and Self-Normalized RKHS Concentration

Log-determinant Gaussian information gain, confidence bounds and tubes, spectral contraction
matrices, deterministic RKHS approximation and noise projections, and Chowdhury–Gopalan
self-normalized sub-Gaussian determinant concentration:

1. **Information gain & confidence tubes (`ProbabilityTheory.gpInformationGain`,
   `ProbabilityTheory.gpMaxInformationGain`, `ProbabilityTheory.gpConfidenceTube`,
   `ProbabilityTheory.gpContractionMatrix`)**: log-determinant information gain
   $\gamma_{k, \lambda}(Z) = \frac{1}{2} \log \det(I_\iota + \lambda^{-2} K_{ZZ})$, maximum
   information gain over a domain $S$, confidence bounds $\mu_{Z, \lambda, Y} \mp \beta^{1/2}
   \sigma_{Z, \lambda}$, confidence tubes $\mathcal{G}_S$, and the contraction matrix
   $M_{Z, \lambda} = K_{ZZ} \tilde{K}_{ZZ}^{-1}$.
2. **Deterministic RKHS & contraction error bounds**: nonnegativity and trace upper bound
   $0 \le \gamma_{k, \lambda}(Z) \le \frac{1}{2} \lambda^{-2} \mathrm{tr}(K_{ZZ})$, RKHS bias
   bound $|g(x) - \mu_{Z, \lambda, G}(x)| \le \|g\|_{\mathcal{H}_k} \sigma_{Z, \lambda}(x)$, and
   contraction noise bound $|k_Z(x)^\top \tilde{K}_{ZZ}^{-1} \varepsilon| \le \sigma_{Z, \lambda}(x)
   \sqrt{\lambda^{-2} \varepsilon^\top M_{Z, \lambda} \varepsilon}$.
3. **Self-normalized sub-Gaussian determinant concentration**: exponential moment bound
   $\mathbb{E}[\exp(\frac{1}{2} Q)] \le \exp(\gamma_{k, \lambda}(Z))$, tail probability bound,
   uniform simultaneous high-probability RKHS confidence tubes (including unit-regularized surrogate
   scaling), and sharpness against duplicate $\lambda$-scaling on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.gpInformationGain`, `ProbabilityTheory.gpMaxInformationGain`,
  `ProbabilityTheory.gpLowerBound`, `ProbabilityTheory.gpUpperBound`,
  `ProbabilityTheory.gpConfidenceTube`, `ProbabilityTheory.gpContractionMatrix`.
* `ProbabilityTheory.gpInformationGain_nonneg`, `ProbabilityTheory.gpInformationGain_le_trace`,
  `ProbabilityTheory.gpMaxInformationGain_le`, `ProbabilityTheory.abs_sub_gpRegMean_le`,
  `ProbabilityTheory.abs_dotProduct_inv_regKernelGram_le`.
* `ProbabilityTheory.integral_exp_half_quadForm_gpContractionMatrix_le`,
  `ProbabilityTheory.measureReal_quadForm_gpContractionMatrix_gt_le`,
  `ProbabilityTheory.measureReal_mem_gpConfidenceTube_ge`,
  `ProbabilityTheory.measureReal_mem_gpConfidenceTube_maxInfoGain_ge`,
  `ProbabilityTheory.measureReal_mem_gpConfidenceTube_unit_ge`,
  `ProbabilityTheory.exists_not_measureReal_mem_gpConfidenceTube_dupLambda`.
-/

@[expose] public section

open Matrix MeasureTheory InnerProductSpace
open PaperLib.ProbabilityTheory (HasSubgaussianVectorMGF)
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace ProbabilityTheory

/-! ### Information gain, confidence bounds, and contraction matrix -/

section InfoGainDefs

variable {X ι : Type*}

/-- Gaussian process log-determinant information gain
$\gamma_{k, \lambda}(Z) = \frac{1}{2} \log \det(I_\iota + \lambda^{-2} K_{ZZ})$. -/
noncomputable def gpInformationGain [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (Matrix.det (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z))

/-- Unfolding identity for `ProbabilityTheory.gpInformationGain`. -/
theorem gpInformationGain_def [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) :
    gpInformationGain k Z lam =
      (1 / 2 : ℝ) * Real.log (Matrix.det (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z)) := rfl

/-- Over an empty index type, `ProbabilityTheory.gpInformationGain` vanishes. -/
@[simp, grind =]
theorem gpInformationGain_isEmpty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) :
    gpInformationGain k Z lam = 0 := by
  simp [gpInformationGain_def, Matrix.det_isEmpty]

/-- Maximum Gaussian information gain over $D$-tuples in a domain $S \subseteq X$:
$\gamma_{k, \lambda}(S, D) = \sup \{ \gamma_{k, \lambda}(Z) : Z \in S^D \}$. -/
noncomputable def gpMaxInformationGain (k : X → X → ℝ) (S : Set X) (lam : ℝ) (D : ℕ) : ℝ :=
  sSup ((fun Z : Fin D → X ↦ gpInformationGain k Z lam) '' {Z : Fin D → X | ∀ i, Z i ∈ S})

/-- Unfolding identity for `ProbabilityTheory.gpMaxInformationGain`. -/
theorem gpMaxInformationGain_def (k : X → X → ℝ) (S : Set X) (lam : ℝ) (D : ℕ) :
    gpMaxInformationGain k S lam D =
      sSup ((fun Z : Fin D → X ↦ gpInformationGain k Z lam) ''
        {Z : Fin D → X | ∀ i, Z i ∈ S}) := rfl

/-- Maximum information gain vanishes when $D = 0$. -/
@[simp, grind =]
theorem gpMaxInformationGain_zero (k : X → X → ℝ) (S : Set X) (lam : ℝ) :
    gpMaxInformationGain k S lam 0 = 0 := by
  have himg : ((fun Z : Fin 0 → X ↦ gpInformationGain k Z lam) ''
      {Z : Fin 0 → X | ∀ i, Z i ∈ S}) = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Z, _, rfl⟩
      exact gpInformationGain_isEmpty k Z lam
    · rintro rfl
      refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, gpInformationGain_isEmpty k Fin.elim0 lam⟩
  rw [gpMaxInformationGain_def, himg, csSup_singleton]

variable [Fintype ι] [DecidableEq ι]

/-- Lower confidence bound $\underline{g}_{Z, \lambda, Y, \beta^{1/2}}(x) = \mu_{Z, \lambda, Y}(x)
- \beta^{1/2} \sigma_{Z, \lambda}(x)$. -/
noncomputable def gpLowerBound (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (betaSqrt : ℝ) (x : X) : ℝ :=
  gpRegMean k Z lam Y x - betaSqrt * gpRegStd k Z lam x

/-- Unfolding identity for `ProbabilityTheory.gpLowerBound`. -/
theorem gpLowerBound_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (betaSqrt : ℝ) (x : X) :
    gpLowerBound k Z lam Y betaSqrt x =
      gpRegMean k Z lam Y x - betaSqrt * gpRegStd k Z lam x := rfl

/-- Zero confidence multiplier collapses `gpLowerBound` to `gpRegMean`. -/
@[simp, grind =]
theorem gpLowerBound_zero (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ) (x : X) :
    gpLowerBound k Z lam Y 0 x = gpRegMean k Z lam Y x := by
  simp [gpLowerBound_def]

/-- Upper confidence bound $\overline{g}_{Z, \lambda, Y, \beta^{1/2}}(x) = \mu_{Z, \lambda, Y}(x)
+ \beta^{1/2} \sigma_{Z, \lambda}(x)$. -/
noncomputable def gpUpperBound (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (betaSqrt : ℝ) (x : X) : ℝ :=
  gpRegMean k Z lam Y x + betaSqrt * gpRegStd k Z lam x

/-- Unfolding identity for `ProbabilityTheory.gpUpperBound`. -/
theorem gpUpperBound_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (betaSqrt : ℝ) (x : X) :
    gpUpperBound k Z lam Y betaSqrt x =
      gpRegMean k Z lam Y x + betaSqrt * gpRegStd k Z lam x := rfl

/-- Zero confidence multiplier collapses `gpUpperBound` to `gpRegMean`. -/
@[simp, grind =]
theorem gpUpperBound_zero (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ) (x : X) :
    gpUpperBound k Z lam Y 0 x = gpRegMean k Z lam Y x := by
  simp [gpUpperBound_def]

/-- Confidence tube $\mathcal{G}_S(Z, \lambda, Y, \beta^{1/2})$ consisting of functions sandwiched
between `gpLowerBound` and `gpUpperBound` everywhere on $S$. -/
def gpConfidenceTube (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (betaSqrt : ℝ) (S : Set X) : Set (X → ℝ) :=
  {g : X → ℝ | ∀ x ∈ S, gpLowerBound k Z lam Y betaSqrt x ≤ g x ∧
    g x ≤ gpUpperBound k Z lam Y betaSqrt x}

/-- Unfolding identity for `ProbabilityTheory.gpConfidenceTube`. -/
theorem gpConfidenceTube_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (betaSqrt : ℝ) (S : Set X) :
    gpConfidenceTube k Z lam Y betaSqrt S =
      {g : X → ℝ | ∀ x ∈ S, gpLowerBound k Z lam Y betaSqrt x ≤ g x ∧
        g x ≤ gpUpperBound k Z lam Y betaSqrt x} := rfl

/-- Membership characterization for `ProbabilityTheory.gpConfidenceTube`. -/
@[simp, grind =]
lemma mem_gpConfidenceTube_iff {k : X → X → ℝ} {Z : ι → X} {lam : ℝ} {Y : ι → ℝ}
    {betaSqrt : ℝ} {S : Set X} {g : X → ℝ} :
    g ∈ gpConfidenceTube k Z lam Y betaSqrt S ↔
      ∀ x ∈ S, gpLowerBound k Z lam Y betaSqrt x ≤ g x ∧
        g x ≤ gpUpperBound k Z lam Y betaSqrt x := Iff.rfl

/-- Absolute-deviation characterization of `ProbabilityTheory.gpConfidenceTube`. -/
theorem mem_gpConfidenceTube_iff_abs {k : X → X → ℝ} {Z : ι → X} {lam : ℝ} {Y : ι → ℝ}
    {betaSqrt : ℝ} {S : Set X} {g : X → ℝ} :
    g ∈ gpConfidenceTube k Z lam Y betaSqrt S ↔
      ∀ x ∈ S, |g x - gpRegMean k Z lam Y x| ≤ betaSqrt * gpRegStd k Z lam x := by
  rw [mem_gpConfidenceTube_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [gpLowerBound_def, gpUpperBound_def, abs_sub_le_iff]
  constructor
  · rintro ⟨hl, hu⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Contraction matrix $M_{Z, \lambda} = K_{ZZ} (K_{ZZ} + \lambda^2 I_\iota)^{-1}$. -/
noncomputable def gpContractionMatrix (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) : Matrix ι ι ℝ :=
  kernelGram k Z Z * (regKernelGram k Z lam)⁻¹

/-- Unfolding identity for `ProbabilityTheory.gpContractionMatrix`. -/
theorem gpContractionMatrix_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) :
    gpContractionMatrix k Z lam = kernelGram k Z Z * (regKernelGram k Z lam)⁻¹ := rfl

/-- Identity $I_\iota - M_{Z, \lambda} = \lambda^2 \tilde{K}_{ZZ}^{-1}$ for positive-semidefinite
$k$ and $\lambda \neq 0$. -/
theorem one_sub_gpContractionMatrix {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) :
    1 - gpContractionMatrix k Z lam = lam ^ 2 • (regKernelGram k Z lam)⁻¹ := by
  have hmul : kernelGram k Z Z * (regKernelGram k Z lam)⁻¹ +
      lam ^ 2 • (regKernelGram k Z lam)⁻¹ = 1 := by
    calc kernelGram k Z Z * (regKernelGram k Z lam)⁻¹ +
          lam ^ 2 • (regKernelGram k Z lam)⁻¹
        = (kernelGram k Z Z + lam ^ 2 • (1 : Matrix ι ι ℝ)) * (regKernelGram k Z lam)⁻¹ := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = regKernelGram k Z lam * (regKernelGram k Z lam)⁻¹ := by
          rw [regKernelGram_def, nuggetMatrix_def]
      _ = 1 := Matrix.mul_nonsing_inv _ (det_regKernelGram_pos hk Z hlam).ne'.isUnit
  rw [gpContractionMatrix_def]
  exact sub_eq_of_eq_add' hmul.symm

end InfoGainDefs

/-! ### Spectral bounds, information gain bounds, and RKHS error decomposition -/

section DeterministicDecomposition

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of `gpInformationGain`: $0 \le \gamma_{k, \lambda}(Z)$ for every positive
semidefinite kernel $k$ and every $\lambda \in \mathbb{R}$. -/
theorem gpInformationGain_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) (lam : ℝ) :
    0 ≤ gpInformationGain k Z lam := by
  have hK := posSemidef_kernelGram hk Z
  have hHerm := hK.isHermitian
  have hdet : (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z).det =
      ∏ i : ι, (1 + (lam ^ 2)⁻¹ * hHerm.eigenvalues i) := by
    have h1 := hHerm.det_one_sub_smul (-(lam ^ 2)⁻¹)
    simp only [RCLike.ofReal_real_eq_id, id_eq, neg_smul, sub_neg_eq_add, neg_mul] at h1
    exact h1
  have hge1 : 1 ≤ (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z).det := by
    rw [hdet]
    refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
      (fun x y hx hy ↦ by nlinarith) le_rfl fun i _ ↦ ?_
    have hnn : 0 ≤ (lam ^ 2)⁻¹ * hHerm.eigenvalues i :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg lam)) (hK.eigenvalues_nonneg i)
    linarith
  rw [gpInformationGain_def]
  exact mul_nonneg (by positivity) (Real.log_nonneg hge1)

/-- Trace upper bound $\gamma_{k, \lambda}(Z) \le \frac{1}{2} \lambda^{-2} \mathrm{tr}(K_{ZZ})$.
-/
theorem gpInformationGain_le_trace {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) (lam : ℝ) :
    gpInformationGain k Z lam ≤ (1 / 2 : ℝ) * (lam ^ 2)⁻¹ * (kernelGram k Z Z).trace := by
  have hK := posSemidef_kernelGram hk Z
  have hHerm := hK.isHermitian
  have hdet : (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z).det =
      ∏ i : ι, (1 + (lam ^ 2)⁻¹ * hHerm.eigenvalues i) := by
    have h1 := hHerm.det_one_sub_smul (-(lam ^ 2)⁻¹)
    simp only [RCLike.ofReal_real_eq_id, id_eq, neg_smul, sub_neg_eq_add, neg_mul] at h1
    exact h1
  have hpos : ∀ i : ι, 0 < 1 + (lam ^ 2)⁻¹ * hHerm.eigenvalues i := fun i ↦ by
    have hnn : 0 ≤ (lam ^ 2)⁻¹ * hHerm.eigenvalues i :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg lam)) (hK.eigenvalues_nonneg i)
    linarith
  rw [gpInformationGain_def, hdet, Real.log_prod fun i _ ↦ (hpos i).ne']
  have hsum : ∑ i : ι, Real.log (1 + (lam ^ 2)⁻¹ * hHerm.eigenvalues i) ≤
      (lam ^ 2)⁻¹ * (kernelGram k Z Z).trace := by
    calc ∑ i : ι, Real.log (1 + (lam ^ 2)⁻¹ * hHerm.eigenvalues i)
        ≤ ∑ i : ι, (lam ^ 2)⁻¹ * hHerm.eigenvalues i :=
          Finset.sum_le_sum fun i _ ↦ by
            have hle := Real.log_le_sub_one_of_pos (hpos i)
            linarith
      _ = (lam ^ 2)⁻¹ * ∑ i : ι, hHerm.eigenvalues i := by rw [← Finset.mul_sum]
      _ = (lam ^ 2)⁻¹ * (kernelGram k Z Z).trace := by
          rw [hHerm.trace_eq_sum_eigenvalues]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
  nlinarith

/-- Uniform diagonal bound $\gamma_{k, \lambda}(Z) \le \frac{1}{2} |\iota| \lambda^{-2} \kappa$
when $k(Z_i, Z_i) \le \kappa$. -/
theorem gpInformationGain_le_card_mul {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) (lam : ℝ) {κ : ℝ} (hκ : ∀ i, k (Z i) (Z i) ≤ κ) :
    gpInformationGain k Z lam ≤ (1 / 2 : ℝ) * (Fintype.card ι : ℝ) * (lam ^ 2)⁻¹ * κ := by
  have htr : (kernelGram k Z Z).trace ≤ (Fintype.card ι : ℝ) * κ := by
    calc (kernelGram k Z Z).trace
        = ∑ i : ι, k (Z i) (Z i) := by simp [Matrix.trace, kernelGram_apply]
      _ ≤ ∑ _ : ι, κ := Finset.sum_le_sum fun i _ ↦ hκ i
      _ = (Fintype.card ι : ℝ) * κ := by simp
  have hc : 0 ≤ (1 / 2 : ℝ) * (lam ^ 2)⁻¹ := by positivity
  calc gpInformationGain k Z lam
      ≤ (1 / 2 : ℝ) * (lam ^ 2)⁻¹ * (kernelGram k Z Z).trace :=
        gpInformationGain_le_trace hk Z lam
    _ ≤ (1 / 2 : ℝ) * (lam ^ 2)⁻¹ * ((Fintype.card ι : ℝ) * κ) :=
        mul_le_mul_of_nonneg_left htr hc
    _ = (1 / 2 : ℝ) * (Fintype.card ι : ℝ) * (lam ^ 2)⁻¹ * κ := by ring

/-- Boundedness of the batch information gain set over a domain $S$ with bounded kernel diagonal.
-/
theorem bddAbove_gpInformationGain_image {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {S : Set X} {κ : ℝ} (hκ : ∀ x ∈ S, k x x ≤ κ) (lam : ℝ) (D : ℕ) :
    BddAbove ((fun Z : Fin D → X ↦ gpInformationGain k Z lam) ''
      {Z : Fin D → X | ∀ i, Z i ∈ S}) := by
  refine ⟨(1 / 2 : ℝ) * (D : ℝ) * (lam ^ 2)⁻¹ * κ, ?_⟩
  rintro y ⟨Z, hZ, rfl⟩
  simpa using gpInformationGain_le_card_mul hk Z lam (fun i ↦ hκ (Z i) (hZ i))

/-- Upper bound $\gamma_{k, \lambda}(S, D) \le \frac{1}{2} D \lambda^{-2} \kappa$ on the maximum
information gain when $k(x, x) \le \kappa$ on $S$. -/
theorem gpMaxInformationGain_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {S : Set X} {D : ℕ} (hS : S.Nonempty ∨ D = 0) {κ : ℝ} (hκ : ∀ x ∈ S, k x x ≤ κ)
    (lam : ℝ) :
    gpMaxInformationGain k S lam D ≤ (1 / 2 : ℝ) * (D : ℝ) * (lam ^ 2)⁻¹ * κ := by
  rcases hS with ⟨x₀, hx₀⟩ | rfl
  · rw [gpMaxInformationGain_def]
    refine csSup_le ⟨gpInformationGain k (fun _ ↦ x₀) lam, ⟨fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩⟩ ?_
    rintro y ⟨Z, hZ, rfl⟩
    simpa using gpInformationGain_le_card_mul hk Z lam (fun i ↦ hκ (Z i) (hZ i))
  · simp [gpMaxInformationGain_zero]

/-- Pointwise information gain is bounded by `gpMaxInformationGain` on any batch $Z \in S^D$
when `k` has bounded diagonal on $S$. -/
theorem gpInformationGain_le_gpMaxInformationGain {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {S : Set X} {κ : ℝ} (hκ : ∀ x ∈ S, k x x ≤ κ) (lam : ℝ) {D : ℕ}
    {Z : Fin D → X} (hZ : ∀ i, Z i ∈ S) :
    gpInformationGain k Z lam ≤ gpMaxInformationGain k S lam D := by
  rw [gpMaxInformationGain_def]
  exact le_csSup (bddAbove_gpInformationGain_image hk hκ lam D) ⟨Z, hZ, rfl⟩

/-- Nonnegativity of `gpMaxInformationGain` when $S$ is nonempty or $D = 0$. -/
theorem gpMaxInformationGain_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {S : Set X} {D : ℕ} (hS : S.Nonempty ∨ D = 0) {κ : ℝ} (hκ : ∀ x ∈ S, k x x ≤ κ)
    (lam : ℝ) :
    0 ≤ gpMaxInformationGain k S lam D := by
  rcases hS with ⟨x₀, hx₀⟩ | rfl
  · exact (gpInformationGain_nonneg hk (fun _ : Fin D ↦ x₀) lam).trans
      (gpInformationGain_le_gpMaxInformationGain hk hκ lam fun _ ↦ hx₀)
  · simp

/-- Deterministic RKHS bias bound: for any $g$ in a scalar RKHS `H` with reproducing kernel
`RKHS.kernel H a b 1 = k a b`, any training batch $Z$, and $\lambda \neq 0$,
$$|g(x) - \mu_{Z, \lambda, G}(x)| \le \|g\|_{\mathcal{H}_k} \, \sigma_{Z, \lambda}(x),$$
where $G_i = g(Z_i)$. -/
theorem abs_sub_gpRegMean_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] [CompleteSpace H] {k : X → X → ℝ}
    (hk : ∀ a b, RKHS.kernel H a b 1 = k a b) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (g : H) (x : X) :
    |g x - gpRegMean k Z lam (fun i ↦ g (Z i)) x| ≤ ‖g‖ * gpRegStd k Z lam x := by
  have hk_pos := TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk
  have hk_symm : ∀ a b, k a b = k b a := fun a b ↦ by simpa using hk_pos.1.isHermitian.apply b a
  let φ : X → H := fun y ↦ RKHS.kerFun H y 1
  let w : ι → ℝ := gpDualWeights k Z lam x
  let r : H := φ x - ∑ i, w i • φ (Z i)
  have hmean : gpRegMean k Z lam (fun i ↦ g (Z i)) x = ⟪g, ∑ i, w i • φ (Z i)⟫_ℝ := by
    rw [gpRegMean_eq_dotProduct_gpDualWeights hk_symm, inner_sum]
    simp only [dotProduct, real_inner_smul_right, φ, RKHS.inner_kerFun]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w]
  have hgx : g x = ⟪g, φ x⟫_ℝ := by
    simp [φ]
  have hdiff : g x - gpRegMean k Z lam (fun i ↦ g (Z i)) x = ⟪g, r⟫_ℝ := by
    rw [hgx, hmean, ← inner_sub_right]
  have hvar := gpRegVar_eq_norm_sq_add_rkhs hk Z hlam x
  dsimp only at hvar
  have hr_le : ‖r‖ ≤ gpRegStd k Z lam x := by
    rw [gpRegStd_def, ← Real.sqrt_sq (norm_nonneg r)]
    refine Real.sqrt_le_sqrt ?_
    change ‖r‖ ^ 2 ≤ gpRegVar k Z lam x
    rw [hvar]
    have hnn : 0 ≤ lam ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by positivity
    linarith
  calc |g x - gpRegMean k Z lam (fun i ↦ g (Z i)) x|
      = |⟪g, r⟫_ℝ| := by rw [hdiff]
    _ ≤ ‖g‖ * ‖r‖ := abs_real_inner_le_norm g r
    _ ≤ ‖g‖ * gpRegStd k Z lam x := mul_le_mul_of_nonneg_left hr_le (norm_nonneg g)

/-- Symmetry of the contraction matrix $M_{Z, \lambda}$ for positive-semidefinite $k$ and
$\lambda \neq 0$. -/
theorem isSymm_gpContractionMatrix {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) :
    (gpContractionMatrix k Z lam).IsSymm := by
  have hsub := one_sub_gpContractionMatrix hk Z hlam
  have hsymm_inv : ((regKernelGram k Z lam)⁻¹).IsSymm :=
    (isSymm_regKernelGram (fun x y ↦ by simpa using hk.isHermitian.apply y x) Z lam).inv
  have h1 : gpContractionMatrix k Z lam = 1 - lam ^ 2 • (regKernelGram k Z lam)⁻¹ := by
    rw [← hsub, sub_sub_cancel]
  rw [h1, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    hsymm_inv.eq]

/-- Positive semidefiniteness of the contraction matrix $M_{Z, \lambda} =
K_{ZZ} (K_{ZZ} + \lambda^2 I_\iota)^{-1}$. -/
theorem posSemidef_gpContractionMatrix {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) :
    (gpContractionMatrix k Z lam).PosSemidef := by
  have hK := posSemidef_kernelGram hk Z
  have hHerm_M : (gpContractionMatrix k Z lam).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_gpContractionMatrix hk Z hlam).eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm_M fun eps ↦ ?_
  let v : ι → ℝ := (regKernelGram k Z lam)⁻¹ *ᵥ eps
  have hv_eq : kernelGram k Z Z *ᵥ v + lam ^ 2 • v = eps := by
    have hreg : regKernelGram k Z lam *ᵥ v = eps := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (det_regKernelGram_pos hk Z hlam).ne'.isUnit,
        Matrix.one_mulVec]
    rwa [regKernelGram_def, nuggetMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hreg
  have hquad : star eps ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ eps) =
      (kernelGram k Z Z *ᵥ v) ⬝ᵥ (kernelGram k Z Z *ᵥ v) +
        lam ^ 2 * (v ⬝ᵥ (kernelGram k Z Z *ᵥ v)) := by
    have hl : star eps ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ eps) =
        eps ⬝ᵥ (kernelGram k Z Z *ᵥ v) := by
      rw [gpContractionMatrix_def, ← Matrix.mulVec_mulVec]
      rfl
    rw [hl, ← hv_eq, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm v (kernelGram k Z Z *ᵥ v)]
  rw [hquad]
  have h1 : 0 ≤ (kernelGram k Z Z *ᵥ v) ⬝ᵥ (kernelGram k Z Z *ᵥ v) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ lam ^ 2 * (v ⬝ᵥ (kernelGram k Z Z *ᵥ v)) :=
    mul_nonneg (sq_nonneg lam) (by simpa using hK.dotProduct_mulVec_nonneg v)
  exact add_nonneg h1 h2

private lemma inner_toEuclideanLin_regInv_eq_sum {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (y z : EuclideanSpace ℝ ι) :
    let hK := posSemidef_kernelGram hk Z
    let hHerm := hK.isHermitian
    let b := hHerm.eigenvectorBasis
    let ν := hHerm.eigenvalues
    ⟪y, (regKernelGram k Z lam)⁻¹.toEuclideanLin z⟫_ℝ =
      ∑ i : ι, (⟪b i, y⟫_ℝ * ⟪b i, z⟫_ℝ) / (ν i + lam ^ 2) := by
  intro hK hHerm b ν
  have h_inv_b : ∀ i : ι,
      (regKernelGram k Z lam)⁻¹.toEuclideanLin (b i) = (ν i + lam ^ 2)⁻¹ • b i := fun i ↦ by
    have hmul : (regKernelGram k Z lam).toEuclideanLin (b i) = (ν i + lam ^ 2) • b i := by
      have hk_bi : (kernelGram k Z Z).toEuclideanLin (b i) = ν i • b i :=
        hHerm.toEuclideanLin_eigenvectorBasis i
      have hreg_eq : regKernelGram k Z lam = kernelGram k Z Z + lam ^ 2 • (1 : Matrix ι ι ℝ) := by
        rw [regKernelGram_def, nuggetMatrix_def]
      rw [hreg_eq, map_add, LinearMap.add_apply, hk_bi, map_smul,
        Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, ← add_smul]
    have hpos_den : ν i + lam ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (hK.eigenvalues_nonneg i) (sq_pos_of_ne_zero hlam)).ne'
    have hcancel := congrArg (regKernelGram k Z lam)⁻¹.toEuclideanLin hmul
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ (det_regKernelGram_pos hk Z hlam).ne'.isUnit,
      Matrix.toLpLin_one, LinearMap.id_apply, map_smul] at hcancel
    have hsmul := congrArg ((ν i + lam ^ 2)⁻¹ • ·) hcancel.symm
    simpa [smul_smul, inv_mul_cancel₀ hpos_den] using hsmul
  have hdecomp : z = ∑ i : ι, ⟪b i, z⟫_ℝ • b i := (b.sum_repr' z).symm
  conv_lhs => rw [hdecomp, map_sum]
  simp_rw [map_smul, h_inv_b, smul_smul, inner_sum, real_inner_smul_right,
    real_inner_comm y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_contraction_eq_sum {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (z : EuclideanSpace ℝ ι) :
    let hK := posSemidef_kernelGram hk Z
    let hHerm := hK.isHermitian
    let b := hHerm.eigenvectorBasis
    let ν := hHerm.eigenvalues
    ⟪z, (gpContractionMatrix k Z lam).toEuclideanLin z⟫_ℝ =
      ∑ i : ι, (ν i / (ν i + lam ^ 2)) * ⟪b i, z⟫_ℝ ^ 2 := by
  intro hK hHerm b ν
  have hsub := one_sub_gpContractionMatrix hk Z hlam
  have hM : gpContractionMatrix k Z lam = 1 - lam ^ 2 • (regKernelGram k Z lam)⁻¹ := by
    rw [← hsub, sub_sub_cancel]
  have hnorm : ⟪z, z⟫_ℝ = ∑ i : ι, ⟪b i, z⟫_ℝ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, real_inner_comm z] using
      (b.sum_sq_inner_right z).symm
  rw [hM, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    map_smul, LinearMap.smul_apply, inner_sub_right, real_inner_smul_right,
    inner_toEuclideanLin_regInv_eq_sum hk Z hlam z z, hnorm, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : ν i + lam ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hK.eigenvalues_nonneg i) (sq_pos_of_ne_zero hlam)).ne'
  dsimp only [b, ν] at hden ⊢
  calc ⟪hHerm.eigenvectorBasis i, z⟫_ℝ ^ 2 -
      lam ^ 2 * (⟪hHerm.eigenvectorBasis i, z⟫_ℝ * ⟪hHerm.eigenvectorBasis i, z⟫_ℝ /
        (hHerm.eigenvalues i + lam ^ 2))
      = (⟪hHerm.eigenvectorBasis i, z⟫_ℝ ^ 2 * (hHerm.eigenvalues i + lam ^ 2)) /
          (hHerm.eigenvalues i + lam ^ 2) -
        (lam ^ 2 * (⟪hHerm.eigenvectorBasis i, z⟫_ℝ * ⟪hHerm.eigenvectorBasis i, z⟫_ℝ)) /
          (hHerm.eigenvalues i + lam ^ 2) := by
        rw [mul_div_cancel_right₀ _ hden, mul_div_assoc']
    _ = (hHerm.eigenvalues i * ⟪hHerm.eigenvectorBasis i, z⟫_ℝ ^ 2) /
          (hHerm.eigenvalues i + lam ^ 2) := by
        rw [← sub_div]; congr 1; ring
    _ = hHerm.eigenvalues i / (hHerm.eigenvalues i + lam ^ 2) *
          ⟪hHerm.eigenvectorBasis i, z⟫_ℝ ^ 2 := by rw [div_mul_eq_mul_div]

private lemma augGram_eigen_bounds {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    (x : X) :
    let hK := posSemidef_kernelGram hk Z
    let hHerm := hK.isHermitian
    let b := hHerm.eigenvectorBasis
    let ν := hHerm.eigenvalues
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (kernelVec k Z x)
    (∀ i : ι, ν i = 0 → ⟪b i, y⟫_ℝ = 0) ∧
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < ν i), ⟪b i, y⟫_ℝ ^ 2 / ν i ≤ k x x := by
  intro hK hHerm b ν y
  have haug : ∀ (a : ℝ) (w : EuclideanSpace ℝ ι),
      0 ≤ a ^ 2 * k x x + 2 * a * ⟪w, y⟫_ℝ + ⟪w, (kernelGram k Z Z).toEuclideanLin w⟫_ℝ := by
    intro a w
    let z' : Option ι → X := fun o ↦ Option.elim o x Z
    let v' : Option ι → ℝ := fun o ↦ Option.elim o a w.ofLp
    have hq := (posSemidef_kernelGram hk z').dotProduct_mulVec_nonneg v'
    have hcalc : star v' ⬝ᵥ (kernelGram k z' z' *ᵥ v') =
        a ^ 2 * k x x + 2 * a * ⟪w, y⟫_ℝ + ⟪w, (kernelGram k Z Z).toEuclideanLin w⟫_ℝ := by
      have hk_symm : ∀ p q, k p q = k q p := fun p q ↦ by simpa using hk.isHermitian.apply q p
      have h1 : star v' ⬝ᵥ (kernelGram k z' z' *ᵥ v') =
          a * (a * k x x + ∑ j : ι, k x (Z j) * w.ofLp j) +
            ∑ i : ι, w.ofLp i * (a * k (Z i) x + ∑ j : ι, k (Z i) (Z j) * w.ofLp j) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, v', z', kernelGram_apply,
          Pi.star_apply, star_trivial, Option.elim_none, Option.elim_some]
        congr 1
        · congr 1
          ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2
          ring
      have hwy : ⟪w, y⟫_ℝ = ∑ i : ι, w.ofLp i * k (Z i) x := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, y, kernelVec_apply,
          mul_comm]
      have hwx : ∑ j : ι, k x (Z j) * w.ofLp j = ⟪w, y⟫_ℝ := by
        rw [hwy]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hk_symm x (Z j), mul_comm]
      have hwKw : ⟪w, (kernelGram k Z Z).toEuclideanLin w⟫_ℝ =
          ∑ i : ι, w.ofLp i * ∑ j : ι, k (Z i) (Z j) * w.ofLp j := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
          Matrix.mulVec, kernelGram_apply, mul_comm]
      have hsum2 : ∑ i : ι, w.ofLp i * (a * k (Z i) x + ∑ j : ι, k (Z i) (Z j) * w.ofLp j) =
          a * ⟪w, y⟫_ℝ + ⟪w, (kernelGram k Z Z).toEuclideanLin w⟫_ℝ := by
        simp only [mul_add, Finset.sum_add_distrib, ← hwKw]
        congr 1
        rw [hwy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hwx, hsum2]
      ring
    linarith [hcalc ▸ hq]
  constructor
  · intro i hi
    by_contra hne
    let t : ℝ := -(k x x + 1) / (2 * ⟪b i, y⟫_ℝ)
    have ht := haug 1 (t • b i)
    have hKbi : (kernelGram k Z Z).toEuclideanLin (t • b i) = 0 := by
      rw [map_smul, hHerm.toEuclideanLin_eigenvectorBasis i]
      dsimp only [ν] at hi
      simp [hi]
    rw [hKbi, inner_zero_right, add_zero, one_pow, one_mul, mul_one,
      real_inner_smul_left] at ht
    have hmul : 2 * t * ⟪b i, y⟫_ℝ = -(k x x + 1) := by
      dsimp only [t]
      field_simp [hne]
    linarith
  · let J : Finset ι := Finset.univ.filter (fun i : ι ↦ 0 < ν i)
    let w : EuclideanSpace ℝ ι := ∑ i ∈ J, (⟪b i, y⟫_ℝ / ν i) • b i
    have hquad := haug (-1) w
    have hwy : ⟪w, y⟫_ℝ = ∑ i ∈ J, ⟪b i, y⟫_ℝ ^ 2 / ν i := by
      simp only [w, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hwKw : ⟪w, (kernelGram k Z Z).toEuclideanLin w⟫_ℝ =
        ∑ i ∈ J, ⟪b i, y⟫_ℝ ^ 2 / ν i := by
      have hKw : (kernelGram k Z Z).toEuclideanLin w = ∑ i ∈ J, ⟪b i, y⟫_ℝ • b i := by
        simp only [w, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpos : ν i ≠ 0 := (Finset.mem_filter.mp hi).2.ne'
        rw [hHerm.toEuclideanLin_eigenvectorBasis i]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        dsimp only [ν, b] at hpos ⊢
        rw [smul_smul, div_mul_cancel₀ _ hpos]
      rw [hKw]
      simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [b.orthonormal.inner_eq_zero hji, mul_zero, mul_zero])
        (fun hni ↦ (hni hi).elim),
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      ring
    rw [hwy, hwKw] at hquad
    linarith

/-- Deterministic contraction noise bound: for every positive-semidefinite kernel $k$,
batch $Z \in X^\iota$, $\lambda \neq 0$, noise vector $\varepsilon \in \mathbb{R}^\iota$, and
query point $x \in X$,
$$\bigl| k_Z(x)^\top \tilde{K}_{ZZ}^{-1} \varepsilon \bigr|
  \le \sigma_{Z, \lambda}(x) \, \sqrt{\lambda^{-2} \varepsilon^\top M_{Z, \lambda} \varepsilon}.$$
-/
theorem abs_dotProduct_inv_regKernelGram_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (eps : ι → ℝ) (x : X) :
    |kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ eps)| ≤
      gpRegStd k Z lam x *
        Real.sqrt ((lam ^ 2)⁻¹ * (eps ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ eps))) := by
  have hK := posSemidef_kernelGram hk Z
  have hHerm := hK.isHermitian
  let b := hHerm.eigenvectorBasis
  let ν := hHerm.eigenvalues
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (kernelVec k Z x)
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 eps
  let J : Finset ι := Finset.univ.filter (fun i : ι ↦ 0 < ν i)
  obtain ⟨hzero, hbessel⟩ := augGram_eigen_bounds hk Z x
  have hinner_lhs : kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ eps) =
      ∑ i ∈ J, ⟪b i, y⟫_ℝ * ⟪b i, z⟫_ℝ / (ν i + lam ^ 2) := by
    have h0 : kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ eps) =
        ⟪y, (regKernelGram k Z lam)⁻¹.toEuclideanLin z⟫_ℝ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, y, z, dotProduct_comm]
    rw [h0, inner_toEuclideanLin_regInv_eq_sum hk Z hlam y z]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hvi : ν i = 0 := by
      have hle : ¬ 0 < ν i := by simpa [J] using hi
      exact le_antisymm (not_lt.mp hle) (hK.eigenvalues_nonneg i)
    have hzero_i : ⟪b i, y⟫_ℝ = 0 := hzero i hvi
    rw [hzero_i, zero_mul, zero_div]
  have hvar_eq : ∑ i : ι, ⟪b i, y⟫_ℝ ^ 2 / (ν i + lam ^ 2) =
      ∑ i ∈ J, ⟪b i, y⟫_ℝ ^ 2 / (ν i + lam ^ 2) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hvi : ν i = 0 := le_antisymm (not_lt.mp (by simpa [J] using hi)) (hK.eigenvalues_nonneg i)
    have hzero_i : ⟪b i, y⟫_ℝ = 0 := hzero i hvi
    rw [hzero_i, sq, zero_mul, zero_div]
  have hvar_lower :
      ∑ i ∈ J, lam ^ 2 * ⟪b i, y⟫_ℝ ^ 2 / (ν i * (ν i + lam ^ 2)) ≤
        gpRegVar k Z lam x := by
    have hcov : kernelVec k Z x ⬝ᵥ gpDualWeights k Z lam x =
        ∑ i ∈ J, ⟪b i, y⟫_ℝ ^ 2 / (ν i + lam ^ 2) := by
      rw [gpDualWeights_def, ← hvar_eq]
      have h0 : kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ kernelVec k Z x) =
          ⟪y, (regKernelGram k Z lam)⁻¹.toEuclideanLin y⟫_ℝ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, y, dotProduct_comm]
      rw [h0, inner_toEuclideanLin_regInv_eq_sum hk Z hlam y y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [gpRegVar_def, gpRegCov_def, hcov]
    have hsub : ∑ i ∈ J, lam ^ 2 * ⟪b i, y⟫_ℝ ^ 2 / (ν i * (ν i + lam ^ 2)) =
        ∑ i ∈ J, ⟪b i, y⟫_ℝ ^ 2 / ν i - ∑ i ∈ J, ⟪b i, y⟫_ℝ ^ 2 / (ν i + lam ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hv_pos : 0 < ν i := (Finset.mem_filter.mp hi).2
      have hden_pos : 0 < ν i + lam ^ 2 := by positivity
      field_simp [hv_pos.ne', hden_pos.ne']
      ring
    linarith [hbessel]
  have hnoise_lower :
      ∑ i ∈ J, ν i / (ν i + lam ^ 2) * (⟪b i, z⟫_ℝ ^ 2 / lam ^ 2) ≤
        (lam ^ 2)⁻¹ * (eps ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ eps)) := by
    have h0 : eps ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ eps) =
        ⟪z, (gpContractionMatrix k Z lam).toEuclideanLin z⟫_ℝ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, z, dotProduct_comm]
    rw [h0, inner_toEuclideanLin_contraction_eq_sum hk Z hlam z, Finset.mul_sum]
    have hterm : ∑ i : ι, (lam ^ 2)⁻¹ * (ν i / (ν i + lam ^ 2) * ⟪b i, z⟫_ℝ ^ 2) =
        ∑ i : ι, ν i / (ν i + lam ^ 2) * (⟪b i, z⟫_ℝ ^ 2 / lam ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i ∈ J, ν i / (ν i + lam ^ 2) * (⟪b i, z⟫_ℝ ^ 2 / lam ^ 2) ≤
      ∑ i : ι, (lam ^ 2)⁻¹ * (ν i / (ν i + lam ^ 2) * ⟪b i, z⟫_ℝ ^ 2)
    rw [hterm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
      mul_nonneg (div_nonneg (hK.eigenvalues_nonneg i)
        (add_nonneg (hK.eigenvalues_nonneg i) (sq_nonneg lam)))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcs :
      (∑ i ∈ J, ⟪b i, y⟫_ℝ * ⟪b i, z⟫_ℝ / (ν i + lam ^ 2)) ^ 2 ≤
        (∑ i ∈ J, lam ^ 2 * ⟪b i, y⟫_ℝ ^ 2 / (ν i * (ν i + lam ^ 2))) *
          (∑ i ∈ J, ν i / (ν i + lam ^ 2) * (⟪b i, z⟫_ℝ ^ 2 / lam ^ 2)) := by
    let f : ι → ℝ := fun i ↦ lam * ⟪b i, y⟫_ℝ / Real.sqrt (ν i * (ν i + lam ^ 2))
    let g : ι → ℝ := fun i ↦ Real.sqrt (ν i / (ν i + lam ^ 2)) * (⟪b i, z⟫_ℝ / lam)
    have hmul : ∑ i ∈ J, f i * g i =
        ∑ i ∈ J, ⟪b i, y⟫_ℝ * ⟪b i, z⟫_ℝ / (ν i + lam ^ 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hv_pos : 0 < ν i := (Finset.mem_filter.mp hi).2
      have hden_pos : 0 < ν i + lam ^ 2 := by positivity
      dsimp only [f, g]
      rw [Real.sqrt_mul hv_pos.le, Real.sqrt_div hv_pos.le]
      have hsqrt_v : Real.sqrt (ν i) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
      have hsqrt_d : Real.sqrt (ν i + lam ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
      field_simp [hsqrt_v, hsqrt_d, hlam]
      rw [Real.sq_sqrt hden_pos.le]
    have hfsq : ∑ i ∈ J, f i ^ 2 =
        ∑ i ∈ J, lam ^ 2 * ⟪b i, y⟫_ℝ ^ 2 / (ν i * (ν i + lam ^ 2)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hv_pos : 0 < ν i := (Finset.mem_filter.mp hi).2
      dsimp only [f]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hgsq : ∑ i ∈ J, g i ^ 2 =
        ∑ i ∈ J, ν i / (ν i + lam ^ 2) * (⟪b i, z⟫_ℝ ^ 2 / lam ^ 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hv_pos : 0 < ν i := (Finset.mem_filter.mp hi).2
      dsimp only [g]
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    rw [← hmul, ← hfsq, ← hgsq]
    exact Finset.sum_mul_sq_le_sq_mul_sq J f g
  have hsq_le :
      (kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ eps)) ^ 2 ≤
        gpRegVar k Z lam x *
          ((lam ^ 2)⁻¹ * (eps ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ eps))) := by
    rw [hinner_lhs]
    have h1_nn : 0 ≤ ∑ i ∈ J, lam ^ 2 * ⟪b i, y⟫_ℝ ^ 2 / (ν i * (ν i + lam ^ 2)) :=
      Finset.sum_nonneg fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; positivity
    have h2_nn : 0 ≤ ∑ i ∈ J, ν i / (ν i + lam ^ 2) * (⟪b i, z⟫_ℝ ^ 2 / lam ^ 2) :=
      Finset.sum_nonneg fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; positivity
    exact hcs.trans (mul_le_mul hvar_lower hnoise_lower h2_nn (gpRegVar_nonneg hk Z hlam x))
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (gpRegVar_nonneg hk Z hlam x), ← gpRegStd_def] at hsqrt
  exact hsqrt

end DeterministicDecomposition

/-! ### Self-normalized sub-Gaussian determinant concentration -/

section SubgaussianConcentration

variable {X Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

private lemma norm_toLp_sqrt_contraction_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0) (v : ι → ℝ) :
    let A : Matrix ι ι ℝ := lam⁻¹ • CFC.sqrt (gpContractionMatrix k Z lam)
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      (lam ^ 2)⁻¹ * (v ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ v)) := by
  intro A
  have hM_psd := posSemidef_gpContractionMatrix hk Z hlam
  have hAA : Aᵀ * A = (lam ^ 2)⁻¹ • gpContractionMatrix k Z lam := by
    have hsqrt_symm : (CFC.sqrt (gpContractionMatrix k Z lam))ᵀ =
        CFC.sqrt (gpContractionMatrix k Z lam) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt_symm,
      CFC.sqrt_mul_sqrt_self _ hM_psd.nonneg]
    congr 1
    ring
  rw [PaperLib.Matrix.norm_toLp_mulVec_sq, hAA, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Chowdhury–Gopalan self-normalized sub-Gaussian determinant MGF inequality**: for a
positive-semidefinite kernel $k$, batch $Z \in X^\iota$, regularization $\lambda > 0$, and centered
$\lambda$-sub-Gaussian noise $\varepsilon$,
$$\mathbb{E}\bigl[\exp\bigl(\tfrac{1}{2} \lambda^{-2} \varepsilon^\top
  M_{Z, \lambda} \varepsilon\bigr)\bigr] \le \exp\bigl(\gamma_{k, \lambda}(Z)\bigr).$$ -/
theorem integral_exp_half_quadForm_gpContractionMatrix_le {P : Measure Ω} [IsProbabilityMeasure P]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : 0 < lam)
    {eps : Ω → EuclideanSpace ℝ ι} (hε : HasSubgaussianVectorMGF eps 0 lam P) :
    Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * ((lam ^ 2)⁻¹ *
        ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp))))) P ∧
      ∫ ω, Real.exp ((1 / 2 : ℝ) * ((lam ^ 2)⁻¹ *
          ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp)))) ∂P ≤
        Real.exp (gpInformationGain k Z lam) := by
  let M : Matrix ι ι ℝ := gpContractionMatrix k Z lam
  let A : Matrix ι ι ℝ := lam⁻¹ • CFC.sqrt M
  have hM_psd : M.PosSemidef := posSemidef_gpContractionMatrix hk Z hlam.ne'
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  have hsqrt_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq]
  have hAA : Aᵀ * A = (lam ^ 2)⁻¹ • M := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt_symm,
      CFC.sqrt_mul_sqrt_self _ hM_psd.nonneg]
    congr 1
    ring
  have hAAt : A * Aᵀ = (lam ^ 2)⁻¹ • M := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt_symm,
      CFC.sqrt_mul_sqrt_self _ hM_psd.nonneg]
    congr 1
    ring
  have hsub_posDef : (1 - (1 : ℝ) • M).PosDef := by
    rw [one_smul, one_sub_gpContractionMatrix hk Z hlam.ne']
    exact (posDef_regKernelGram hk Z hlam.ne').inv.smul (sq_pos_of_ne_zero hlam.ne')
  have heig_lt_one : ∀ j : ι, hM_herm.eigenvalues j < 1 := by
    simpa only [one_mul] using (hM_herm.posDef_one_sub_smul_iff 1).mp hsub_posDef
  have hnorm_M_lt : ‖M‖ < 1 := by
    rw [← PaperLib.Matrix.IsHermitian.norm_eigenvalues_eq_l2_opNorm hM_herm, Pi.norm_def]
    exact_mod_cast (Finset.sup_lt_iff zero_lt_one).mpr fun i _ ↦ by
      rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg (hM_psd.eigenvalues_nonneg i)]
      exact heig_lt_one i
  have hcond : 2 * lam ^ 2 * ‖Aᵀ * A‖ * (1 / 2 : ℝ) < 1 := by
    rw [hAA, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg lam))]
    calc 2 * lam ^ 2 * ((lam ^ 2)⁻¹ * ‖M‖) * (1 / 2 : ℝ)
        = ‖M‖ := by field_simp [hlam.ne']
      _ < 1 := hnorm_M_lt
  obtain ⟨hint, hstd⟩ := hε.integral_exp_mul_quadForm_le_stdGaussian A (by norm_num) hcond
  have hcongr_lhs : ∀ ω, Real.exp ((1 / 2 : ℝ) * ((lam ^ 2)⁻¹ *
      ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp)))) =
      Real.exp ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (eps ω).ofLp)‖ ^ 2) := fun ω ↦ by
    change _ = Real.exp ((1 / 2 : ℝ) *
      ‖WithLp.toLp 2 ((lam⁻¹ • CFC.sqrt (gpContractionMatrix k Z lam)) *ᵥ (eps ω).ofLp)‖ ^ 2)
    rw [norm_toLp_sqrt_contraction_sq hk Z hlam.ne' (eps ω).ofLp]
  simp_rw [hcongr_lhs]
  refine ⟨hint, hstd.trans_eq ?_⟩
  have hrhs_eq : (fun z : EuclideanSpace ℝ ι ↦
      Real.exp (lam ^ 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 * (1 / 2 : ℝ) +
        inner ℝ (WithLp.toLp 2 (A *ᵥ (0 : EuclideanSpace ℝ ι).ofLp)) z * √(2 * (1 / 2 : ℝ)))) =
      fun z : EuclideanSpace ℝ ι ↦ Real.exp ((1 / 2 : ℝ) * ⟪z, M.toEuclideanLin z⟫_ℝ) := by
    ext z
    have h0 : A *ᵥ (0 : EuclideanSpace ℝ ι).ofLp = 0 := by simp
    rw [h0, show WithLp.toLp 2 (0 : ι → ℝ) = (0 : EuclideanSpace ℝ ι) from rfl, inner_zero_left,
      zero_mul, add_zero, PaperLib.Matrix.norm_toLp_mulVec_sq, Matrix.transpose_transpose, hAAt,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hinner : ⟪z, M.toEuclideanLin z⟫_ℝ = z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [show (M.toEuclideanLin z).ofLp = M *ᵥ z.ofLp from
        Matrix.ofLp_toLpLin (p := 2) (q := 2) M z, dotProduct_comm]
    rw [hinner]
    congr 1
    field_simp [hlam.ne']
  rw [hrhs_eq]
  have ht_eig : ∀ j : ι, 2 * (1 / 2 : ℝ) * hM_herm.eigenvalues j < 1 := fun j ↦ by
    simpa only [mul_one_div, div_self (two_ne_zero (α := ℝ)), one_mul] using heig_lt_one j
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hM_herm ht_eig
  change mgf (fun z : EuclideanSpace ℝ ι ↦ ⟪z, M.toEuclideanLin z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) (1 / 2 : ℝ) = Real.exp (gpInformationGain k Z lam)
  rw [hmgf]
  have hprod_pos : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ 1 - 2 * (1 / 2 : ℝ) * hM_herm.eigenvalues j :=
    fun j _ ↦ sub_nonneg.mpr (ht_eig j).le
  rw [Real.finsetProd_rpow Finset.univ _ hprod_pos (-1 / 2 : ℝ)]
  have hdet_eq : (∏ j : ι, (1 - 2 * (1 / 2 : ℝ) * hM_herm.eigenvalues j)) = (1 - M).det := by
    have h1 := hM_herm.det_one_sub_smul (1 : ℝ)
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_mul, one_smul] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hdet_eq]
  have hdet_inv : (1 - M).det = (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z).det⁻¹ := by
    have hprod_id : (1 - M) * (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z) = 1 := by
      rw [one_sub_gpContractionMatrix hk Z hlam.ne']
      have hreg_eq : 1 + (lam ^ 2)⁻¹ • kernelGram k Z Z =
          (lam ^ 2)⁻¹ • regKernelGram k Z lam := by
        rw [regKernelGram_def, nuggetMatrix_def, smul_add, smul_smul,
          inv_mul_cancel₀ (sq_pos_of_ne_zero hlam.ne').ne', one_smul, add_comm]
      rw [hreg_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (sq_pos_of_ne_zero hlam.ne').ne', one_smul,
        Matrix.nonsing_inv_mul _ (det_regKernelGram_pos hk Z hlam.ne').ne'.isUnit]
    have hdet_mul := congrArg Matrix.det hprod_id
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact eq_inv_of_mul_eq_one_left hdet_mul
  have hdet_pos : 0 < (1 + (lam ^ 2)⁻¹ • kernelGram k Z Z).det := by
    have := hsub_posDef.det_pos
    rw [one_smul, hdet_inv, inv_pos] at this
    exact this
  rw [hdet_inv, gpInformationGain_def, Real.rpow_def_of_pos (inv_pos.mpr hdet_pos),
    Real.log_inv]
  congr 1
  ring

/-- High-probability tail bound for the self-normalized contraction quadratic form
$Q = \lambda^{-2} \varepsilon^\top M_{Z, \lambda} \varepsilon$:
$$\mathbb{P}\bigl(Q > 2(\gamma_{k, \lambda}(Z) + \log(1/\delta))\bigr) \le \delta.$$ -/
theorem measureReal_quadForm_gpContractionMatrix_gt_le {P : Measure Ω} [IsProbabilityMeasure P]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) {lam : ℝ} (hlam : 0 < lam)
    {eps : Ω → EuclideanSpace ℝ ι} (hε : HasSubgaussianVectorMGF eps 0 lam P)
    {δ : ℝ} (hδ0 : 0 < δ) :
    P.real {ω | 2 * (gpInformationGain k Z lam + Real.log δ⁻¹) <
        (lam ^ 2)⁻¹ * ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp))} ≤ δ := by
  let Q : Ω → ℝ := fun ω ↦
    (lam ^ 2)⁻¹ * ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp))
  let F : Ω → ℝ := fun ω ↦ Real.exp ((1 / 2 : ℝ) * Q ω)
  obtain ⟨hint, hmgf⟩ := integral_exp_half_quadForm_gpContractionMatrix_le hk Z hlam hε
  let t : ℝ := Real.exp (gpInformationGain k Z lam + Real.log δ⁻¹)
  have ht_pos : 0 < t := Real.exp_pos _
  have hsub : {ω | 2 * (gpInformationGain k Z lam + Real.log δ⁻¹) < Q ω} ⊆
      {ω | t ≤ F ω} := fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq] at hω
    dsimp only [Set.mem_ofPred_eq, t, F]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmarkov : t * P.real {ω | t ≤ F ω} ≤ ∫ ω, F ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ (Real.exp_pos _).le) hint t
  have hle_t_inv : P.real {ω | t ≤ F ω} ≤ t⁻¹ * Real.exp (gpInformationGain k Z lam) := by
    have h1 : P.real {ω | t ≤ F ω} ≤ t⁻¹ * ∫ ω, F ω ∂P := by
      rw [← mul_le_mul_iff_right₀ ht_pos]
      calc t * P.real {ω | t ≤ F ω}
          ≤ ∫ ω, F ω ∂P := hmarkov
        _ = t * (t⁻¹ * ∫ ω, F ω ∂P) := by field_simp [ht_pos.ne']
    exact h1.trans (mul_le_mul_of_nonneg_left hmgf (inv_pos.mpr ht_pos).le)
  have hsimp : t⁻¹ * Real.exp (gpInformationGain k Z lam) = δ := by
    dsimp only [t]
    rw [← Real.exp_neg, ← Real.exp_add]
    have hadd : -(gpInformationGain k Z lam + Real.log δ⁻¹) + gpInformationGain k Z lam =
        Real.log δ := by rw [Real.log_inv]; ring
    rw [hadd, Real.exp_log hδ0]
  exact (measureReal_mono hsub).trans (hle_t_inv.trans_eq hsimp)

/-- **Uniform high-probability RKHS confidence tube** for general multiplier
$\beta^{1/2} \ge B_g + \sqrt{2(\gamma_{k, \lambda}(Z) + \log(1/\delta))}$:
$$\mathbb{P}\bigl(g \in \mathcal{G}_S(Z, \lambda, Y, \beta^{1/2})\bigr) \ge 1 - \delta.$$ -/
theorem measureReal_mem_gpConfidenceTube_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : X → X → ℝ} (hk : ∀ a b, RKHS.kernel H a b 1 = k a b)
    (Z : ι → X) {lam : ℝ} (hlam : 0 < lam) {eps : Ω → EuclideanSpace ℝ ι}
    (hε : HasSubgaussianVectorMGF eps 0 lam P) {g : H} {Bg : ℝ} (hg : ‖g‖ ≤ Bg)
    (S : Set X) {δ betaSqrt : ℝ} (hδ0 : 0 < δ)
    (hbeta : Bg + Real.sqrt (2 * (gpInformationGain k Z lam + Real.log δ⁻¹)) ≤ betaSqrt) :
    1 - δ ≤ P.real {ω | (g : X → ℝ) ∈ gpConfidenceTube k Z lam
        (fun i ↦ g (Z i) + (eps ω).ofLp i) betaSqrt S} := by
  have hk_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  let Q : Ω → ℝ := fun ω ↦
    (lam ^ 2)⁻¹ * ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp))
  let bad : Set Ω := {ω | 2 * (gpInformationGain k Z lam + Real.log δ⁻¹) < Q ω}
  let good : Set Ω := {ω | Q ω ≤ 2 * (gpInformationGain k Z lam + Real.log δ⁻¹)}
  have hbad_le : P.real bad ≤ δ :=
    measureReal_quadForm_gpContractionMatrix_gt_le hk_psd Z hlam hε hδ0
  let eps' : Ω → EuclideanSpace ℝ ι := hε.aemeasurable.mk eps
  let Q' : Ω → ℝ := fun ω ↦
    (lam ^ 2)⁻¹ * ((eps' ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps' ω).ofLp))
  let bad' : Set Ω := {ω | 2 * (gpInformationGain k Z lam + Real.log δ⁻¹) < Q' ω}
  have hQ_meas : Measurable Q' := by
    have hcont : Continuous fun z : EuclideanSpace ℝ ι ↦
        (lam ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ z.ofLp)) := by
      have heq : (fun z : EuclideanSpace ℝ ι ↦
          (lam ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ z.ofLp))) =
          fun z ↦ (lam ^ 2)⁻¹ * ⟪z, (gpContractionMatrix k Z lam).toEuclideanLin z⟫_ℝ := by
        ext z
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]
        rw [show ((gpContractionMatrix k Z lam).toEuclideanLin z).ofLp =
            gpContractionMatrix k Z lam *ᵥ z.ofLp from
          Matrix.ofLp_toLpLin (p := 2) (q := 2) _ z, dotProduct_comm]
      rw [heq]
      exact continuous_const.mul (continuous_id.inner
        (gpContractionMatrix k Z lam).toEuclideanLin.toContinuousLinearMap.continuous)
    exact hcont.measurable.comp hε.aemeasurable.measurable_mk
  have hbad_ae : bad =ᵐ[P] bad' := by
    filter_upwards [hε.aemeasurable.ae_eq_mk] with ω hω
    dsimp only [bad, bad', Q, Q']
    change (2 * (gpInformationGain k Z lam + Real.log δ⁻¹) <
      (lam ^ 2)⁻¹ * ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp))) ↔
      (2 * (gpInformationGain k Z lam + Real.log δ⁻¹) <
        (lam ^ 2)⁻¹ * ((eps' ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps' ω).ofLp)))
    rw [show eps' ω = eps ω from hω.symm]
  have hbad_eq : P.real bad = P.real bad' := by
    simp only [measureReal_def, measure_congr hbad_ae]
  have hcompl_eq : bad'ᶜ = {ω | Q' ω ≤ 2 * (gpInformationGain k Z lam + Real.log δ⁻¹)} := by
    ext ω; simp [bad']
  have hgood_ae : good =ᵐ[P] bad'ᶜ := by
    filter_upwards [hε.aemeasurable.ae_eq_mk] with ω hω
    rw [hcompl_eq]
    dsimp only [good, Q, Q']
    change ((lam ^ 2)⁻¹ * ((eps ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps ω).ofLp)) ≤
      2 * (gpInformationGain k Z lam + Real.log δ⁻¹)) ↔
      ((lam ^ 2)⁻¹ * ((eps' ω).ofLp ⬝ᵥ (gpContractionMatrix k Z lam *ᵥ (eps' ω).ofLp)) ≤
        2 * (gpInformationGain k Z lam + Real.log δ⁻¹))
    rw [show eps' ω = eps ω from hω.symm]
  have hgood_ge : 1 - δ ≤ P.real good := by
    have hbad'_meas : MeasurableSet bad' := measurableSet_lt measurable_const hQ_meas
    have hprob := probReal_compl_eq_one_sub (μ := P) hbad'_meas
    have hgood_eq : P.real good = P.real (bad'ᶜ) := by
      simp only [measureReal_def, measure_congr hgood_ae]
    rw [hgood_eq, hprob, ← hbad_eq]
    linarith
  have hgood_sub : good ⊆ {ω | (g : X → ℝ) ∈ gpConfidenceTube k Z lam
      (fun i ↦ g (Z i) + (eps ω).ofLp i) betaSqrt S} := fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq]
    rw [mem_gpConfidenceTube_iff_abs]
    intro x _
    have hmean_split : gpRegMean k Z lam (fun i ↦ g (Z i) + (eps ω).ofLp i) x =
        gpRegMean k Z lam (fun i ↦ g (Z i)) x +
          kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ (eps ω).ofLp) := by
      have hvec : (fun i ↦ g (Z i) + (eps ω).ofLp i) = (fun i ↦ g (Z i)) + (eps ω).ofLp := rfl
      rw [gpRegMean_def, gpRegMean_def, hvec, Matrix.mulVec_add, dotProduct_add]
    have hbias := abs_sub_gpRegMean_le hk Z hlam.ne' g x
    have hnoise := abs_dotProduct_inv_regKernelGram_le hk_psd Z hlam.ne' (eps ω).ofLp x
    have hQ_bound : Real.sqrt (Q ω) ≤
        Real.sqrt (2 * (gpInformationGain k Z lam + Real.log δ⁻¹)) :=
      Real.sqrt_le_sqrt hω
    calc |g x - gpRegMean k Z lam (fun i ↦ g (Z i) + (eps ω).ofLp i) x|
        = |(g x - gpRegMean k Z lam (fun i ↦ g (Z i)) x) -
            kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ (eps ω).ofLp)| := by
          rw [hmean_split]; ring_nf
      _ ≤ |g x - gpRegMean k Z lam (fun i ↦ g (Z i)) x| +
            |kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ (eps ω).ofLp)| :=
          abs_sub _ _
      _ ≤ ‖g‖ * gpRegStd k Z lam x +
            gpRegStd k Z lam x * Real.sqrt (Q ω) := add_le_add hbias hnoise
      _ = (‖g‖ + Real.sqrt (Q ω)) * gpRegStd k Z lam x := by ring
      _ ≤ (Bg + Real.sqrt (2 * (gpInformationGain k Z lam + Real.log δ⁻¹))) *
            gpRegStd k Z lam x :=
          mul_le_mul_of_nonneg_right (add_le_add hg hQ_bound) (gpRegStd_nonneg k Z lam x)
      _ ≤ betaSqrt * gpRegStd k Z lam x :=
          mul_le_mul_of_nonneg_right hbeta (gpRegStd_nonneg k Z lam x)
  exact hgood_ge.trans (measureReal_mono hgood_sub)

/-- Maximum-information-gain specialization of
`ProbabilityTheory.measureReal_mem_gpConfidenceTube_ge` for $Z \in S^D$ and
$\beta^{1/2} = B_g + 4 \sqrt{\gamma_{k, \lambda}(S, D) + 1 + \log(1/\delta)}$. -/
theorem measureReal_mem_gpConfidenceTube_maxInfoGain_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : X → X → ℝ} (hk : ∀ a b, RKHS.kernel H a b 1 = k a b)
    {D : ℕ} (Z : Fin D → X) {S : Set X} (hZ : ∀ i, Z i ∈ S) {κ : ℝ}
    (hκ : ∀ x ∈ S, k x x ≤ κ) {lam : ℝ} (hlam : 0 < lam) {eps : Ω → EuclideanSpace ℝ (Fin D)}
    (hε : HasSubgaussianVectorMGF eps 0 lam P) {g : H} {Bg : ℝ} (hg : ‖g‖ ≤ Bg)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let betaSqrt : ℝ :=
      Bg + 4 * Real.sqrt (gpMaxInformationGain k S lam D + 1 + Real.log δ⁻¹)
    1 - δ ≤ P.real {ω | (g : X → ℝ) ∈ gpConfidenceTube k Z lam
        (fun i ↦ g (Z i) + (eps ω).ofLp i) betaSqrt S} := by
  have hk_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  have hinfo : gpInformationGain k Z lam ≤ gpMaxInformationGain k S lam D :=
    gpInformationGain_le_gpMaxInformationGain hk_psd hκ lam hZ
  have hlog : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ0).mpr hδ1)
  have hinfo_nn : 0 ≤ gpInformationGain k Z lam := gpInformationGain_nonneg hk_psd Z lam
  have hrad : Real.sqrt (2 * (gpInformationGain k Z lam + Real.log δ⁻¹)) ≤
      4 * Real.sqrt (gpMaxInformationGain k S lam D + 1 + Real.log δ⁻¹) := by
    have h4 : 4 * Real.sqrt (gpMaxInformationGain k S lam D + 1 + Real.log δ⁻¹) =
        Real.sqrt (16 * (gpMaxInformationGain k S lam D + 1 + Real.log δ⁻¹)) := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h4]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  exact measureReal_mem_gpConfidenceTube_ge hk Z hlam hε hg S hδ0 (by linarith)

/-- **Unit-regularized surrogate scaling**: if the GP posterior uses regularization scale $1$
while the noise $\varepsilon$ remains $\lambda$-sub-Gaussian ($\lambda > 0$), then the confidence
tube holds with multiplier $\beta_{\mathrm{unit}}^{1/2} \ge B_g + \lambda \sqrt{2(\gamma_{k, 1}(Z)
+ \log(1/\delta))}$. -/
theorem measureReal_mem_gpConfidenceTube_unit_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : X → X → ℝ} (hk : ∀ a b, RKHS.kernel H a b 1 = k a b)
    (Z : ι → X) {lam : ℝ} (hlam : 0 < lam) {eps : Ω → EuclideanSpace ℝ ι}
    (hε : HasSubgaussianVectorMGF eps 0 lam P) {g : H} {Bg : ℝ} (hg : ‖g‖ ≤ Bg)
    (S : Set X) {δ betaUnit : ℝ} (hδ0 : 0 < δ)
    (hbeta : Bg + lam * Real.sqrt (2 * (gpInformationGain k Z 1 + Real.log δ⁻¹)) ≤ betaUnit) :
    1 - δ ≤ P.real {ω | (g : X → ℝ) ∈ gpConfidenceTube k Z 1
        (fun i ↦ g (Z i) + (eps ω).ofLp i) betaUnit S} := by
  let epsUnit : Ω → EuclideanSpace ℝ ι := fun ω ↦ lam⁻¹ • eps ω
  have hε_unit : HasSubgaussianVectorMGF epsUnit 0 1 P := by
    refine ⟨zero_le_one, fun α ↦ ?_⟩
    have hα := hε.2 (lam⁻¹ • α)
    have heq : (fun ω ↦ Real.exp (inner ℝ α (epsUnit ω - 0))) =
        fun ω ↦ Real.exp (inner ℝ (lam⁻¹ • α) (eps ω - 0)) := by
      ext ω
      simp only [epsUnit, sub_zero, real_inner_smul_left, real_inner_smul_right]
    rw [heq]
    refine ⟨hα.1, hα.2.trans_eq ?_⟩
    congr 1
    simp only [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam).le, mul_pow, one_pow, mul_one]
    field_simp [hlam.ne']
  have hk_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  have heps : ∀ ω i, (eps ω).ofLp i = lam * (epsUnit ω).ofLp i := fun ω i ↦ by
    simp [epsUnit, mul_inv_cancel_left₀ hlam.ne']
  let Q : Ω → ℝ := fun ω ↦
    (1 ^ 2)⁻¹ * ((epsUnit ω).ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ (epsUnit ω).ofLp))
  let bad : Set Ω := {ω | 2 * (gpInformationGain k Z 1 + Real.log δ⁻¹) < Q ω}
  let good : Set Ω := {ω | Q ω ≤ 2 * (gpInformationGain k Z 1 + Real.log δ⁻¹)}
  have hbad_le : P.real bad ≤ δ :=
    measureReal_quadForm_gpContractionMatrix_gt_le hk_psd Z zero_lt_one hε_unit hδ0
  let eps' : Ω → EuclideanSpace ℝ ι := hε_unit.aemeasurable.mk epsUnit
  let Q' : Ω → ℝ := fun ω ↦
    (1 ^ 2)⁻¹ * ((eps' ω).ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ (eps' ω).ofLp))
  let bad' : Set Ω := {ω | 2 * (gpInformationGain k Z 1 + Real.log δ⁻¹) < Q' ω}
  have hQ_meas : Measurable Q' := by
    have hcont : Continuous fun z : EuclideanSpace ℝ ι ↦
        (1 ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ z.ofLp)) := by
      have heq : (fun z : EuclideanSpace ℝ ι ↦
          (1 ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ z.ofLp))) =
          fun z ↦ (1 ^ 2)⁻¹ * ⟪z, (gpContractionMatrix k Z 1).toEuclideanLin z⟫_ℝ := by
        ext z
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]
        rw [show ((gpContractionMatrix k Z 1).toEuclideanLin z).ofLp =
            gpContractionMatrix k Z 1 *ᵥ z.ofLp from
          Matrix.ofLp_toLpLin (p := 2) (q := 2) _ z, dotProduct_comm]
      rw [heq]
      exact continuous_const.mul (continuous_id.inner
        (gpContractionMatrix k Z 1).toEuclideanLin.toContinuousLinearMap.continuous)
    exact hcont.measurable.comp hε_unit.aemeasurable.measurable_mk
  have hbad_ae : bad =ᵐ[P] bad' := by
    filter_upwards [hε_unit.aemeasurable.ae_eq_mk] with ω hω
    dsimp only [bad, bad', Q, Q']
    change (2 * (gpInformationGain k Z 1 + Real.log δ⁻¹) <
      (1 ^ 2)⁻¹ * ((epsUnit ω).ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ (epsUnit ω).ofLp))) ↔
      (2 * (gpInformationGain k Z 1 + Real.log δ⁻¹) <
        (1 ^ 2)⁻¹ * ((eps' ω).ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ (eps' ω).ofLp)))
    rw [show eps' ω = epsUnit ω from hω.symm]
  have hgood_ae : good =ᵐ[P] bad'ᶜ := by
    filter_upwards [hε_unit.aemeasurable.ae_eq_mk] with ω hω
    dsimp only [good, bad', Q, Q']
    change ((1 ^ 2)⁻¹ * ((epsUnit ω).ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ (epsUnit ω).ofLp)) ≤
      2 * (gpInformationGain k Z 1 + Real.log δ⁻¹)) ↔
      (¬ 2 * (gpInformationGain k Z 1 + Real.log δ⁻¹) <
        (1 ^ 2)⁻¹ * ((eps' ω).ofLp ⬝ᵥ (gpContractionMatrix k Z 1 *ᵥ (eps' ω).ofLp)))
    rw [show eps' ω = epsUnit ω from hω.symm, not_lt]
  have hgood_ge : 1 - δ ≤ P.real good := by
    have hbad'_meas : MeasurableSet bad' := measurableSet_lt measurable_const hQ_meas
    have hprob := probReal_compl_eq_one_sub (μ := P) hbad'_meas
    have hgood_eq : P.real good = P.real (bad'ᶜ) := by
      simp only [measureReal_def, measure_congr hgood_ae]
    have hbad_eq : P.real bad = P.real bad' := by
      simp only [measureReal_def, measure_congr hbad_ae]
    rw [hgood_eq, hprob, ← hbad_eq]
    linarith
  have hgood_sub : good ⊆ {ω | (g : X → ℝ) ∈ gpConfidenceTube k Z 1
      (fun i ↦ g (Z i) + (eps ω).ofLp i) betaUnit S} := fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq]
    rw [mem_gpConfidenceTube_iff_abs]
    intro x _
    have hmean_split : gpRegMean k Z 1 (fun i ↦ g (Z i) + (eps ω).ofLp i) x =
        gpRegMean k Z 1 (fun i ↦ g (Z i)) x +
          lam * (kernelVec k Z x ⬝ᵥ ((regKernelGram k Z 1)⁻¹ *ᵥ (epsUnit ω).ofLp)) := by
      have heps_vec : (fun i ↦ g (Z i) + (eps ω).ofLp i) =
          (fun i ↦ g (Z i)) + lam • (epsUnit ω).ofLp := by
        ext i; simp [heps ω i]
      rw [gpRegMean_def, gpRegMean_def, heps_vec, Matrix.mulVec_add,
        Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hbias := abs_sub_gpRegMean_le hk Z one_ne_zero g x
    have hnoise := abs_dotProduct_inv_regKernelGram_le hk_psd Z one_ne_zero (epsUnit ω).ofLp x
    have hQ_bound : Real.sqrt (Q ω) ≤
        Real.sqrt (2 * (gpInformationGain k Z 1 + Real.log δ⁻¹)) :=
      Real.sqrt_le_sqrt hω
    calc |g x - gpRegMean k Z 1 (fun i ↦ g (Z i) + (eps ω).ofLp i) x|
        = |(g x - gpRegMean k Z 1 (fun i ↦ g (Z i)) x) -
            lam * (kernelVec k Z x ⬝ᵥ ((regKernelGram k Z 1)⁻¹ *ᵥ (epsUnit ω).ofLp))| := by
          rw [hmean_split]; ring_nf
      _ ≤ |g x - gpRegMean k Z 1 (fun i ↦ g (Z i)) x| +
            |lam * (kernelVec k Z x ⬝ᵥ ((regKernelGram k Z 1)⁻¹ *ᵥ (epsUnit ω).ofLp))| :=
          abs_sub _ _
      _ = |g x - gpRegMean k Z 1 (fun i ↦ g (Z i)) x| +
            lam * |kernelVec k Z x ⬝ᵥ ((regKernelGram k Z 1)⁻¹ *ᵥ (epsUnit ω).ofLp)| := by
          rw [abs_mul, abs_of_pos hlam]
      _ ≤ ‖g‖ * gpRegStd k Z 1 x +
            lam * (gpRegStd k Z 1 x * Real.sqrt (Q ω)) :=
          add_le_add hbias (mul_le_mul_of_nonneg_left hnoise hlam.le)
      _ = (‖g‖ + lam * Real.sqrt (Q ω)) * gpRegStd k Z 1 x := by ring
      _ ≤ (Bg + lam * Real.sqrt (2 * (gpInformationGain k Z 1 + Real.log δ⁻¹))) *
            gpRegStd k Z 1 x :=
          mul_le_mul_of_nonneg_right (add_le_add hg (mul_le_mul_of_nonneg_left hQ_bound hlam.le))
            (gpRegStd_nonneg k Z 1 x)
      _ ≤ betaUnit * gpRegStd k Z 1 x :=
          mul_le_mul_of_nonneg_right hbeta (gpRegStd_nonneg k Z 1 x)
  exact hgood_ge.trans (measureReal_mono hgood_sub)

/-- **Sharpness against duplicate $\lambda$-scaling**: when the GP posterior uses regularization
$\lambda^2 I_D$ and $\varepsilon \sim \mathcal{N}(0, \lambda^2 I_D)$, inserting an extra factor of
$\lambda$ into $\beta^{1/2}_{\mathrm{dup}} := B_g + 4 \lambda \sqrt{\gamma_{k, \lambda}(S, D) + 1
+ \log(1/\delta)}$ violates the $1 - \delta$ confidence guarantee on `EuclideanSpace ℝ (Fin 2)`
with `rbfKernel (1 / 2)`, $D = 1$, $B_g = 10^{-2}$, $\lambda = 10^{-3}$, and $\delta = 1/4$. -/
theorem exists_not_measureReal_mem_gpConfidenceTube_dupLambda :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) ℝ) (_ : CompleteSpace H)
      (g : H) (Z : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (S : Set (EuclideanSpace ℝ (Fin 2)))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (eps : Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ a b, RKHS.kernel H a b 1 = rbfKernel (1 / 2) a b) ∧
      ‖g‖ ≤ (1 / 100 : ℝ) ∧
      (∀ i, Z i ∈ S) ∧
      HasLaw eps (multivariateGaussian 0
        (((1 / 1000 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P ∧
      HasSubgaussianVectorMGF eps 0 (1 / 1000 : ℝ) P ∧
      let betaDup : ℝ := (1 / 100 : ℝ) + 4 * (1 / 1000 : ℝ) *
        Real.sqrt (gpMaxInformationGain (rbfKernel (1 / 2)) S (1 / 1000 : ℝ) 1 + 1 +
          Real.log (1 / (1 / 4 : ℝ)))
      P.real {ω | (g : EuclideanSpace ℝ (Fin 2) → ℝ) ∈
          gpConfidenceTube (rbfKernel (1 / 2)) Z (1 / 1000 : ℝ)
            (fun i ↦ g (Z i) + (eps ω).ofLp i) betaDup S} < 1 - (1 / 4 : ℝ) := by
  let k := rbfKernel (V := EuclideanSpace ℝ (Fin 2)) (1 / 2)
  have hk_psd : Matrix.PosSemidef k := posSemidef_rbfKernel (by norm_num)
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk_psd⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k)
  have hk_eq : ∀ a b, RKHS.kernel H a b 1 = k a b := fun a b ↦ by
    rw [RKHS.OfKernel.kernel_ofKernel]; simp
  let Z : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let g : H := (1 / 100 : ℝ) • RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin 2)) 1
  let lam : ℝ := 1 / 1000
  let eps : ℝ → EuclideanSpace ℝ (Fin 1) := fun ξ ↦ WithLp.toLp 2 ![lam * ξ]
  have hnorm_g : ‖g‖ ≤ (1 / 100 : ℝ) := by
    have hker0 : ‖RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin 2)) 1‖ = 1 := by
      have hsq : ‖RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq,
          (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk_eq).2 0 0]
        simp [k]
      nlinarith [norm_nonneg (RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin 2)) 1)]
    rw [show g = (1 / 100 : ℝ) • RKHS.kerFun H 0 1 from rfl, norm_smul,
      Real.norm_of_nonneg (by norm_num), hker0, mul_one]
  have hZ_in : ∀ i, Z i ∈ S := fun _ ↦ Metric.mem_closedBall_self zero_le_one
  have heps_law : HasLaw eps
      (multivariateGaussian 0 ((lam ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) (gaussianReal 0 1) := by
    let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ![lam])
    have hTeps : (T : ℝ → EuclideanSpace ℝ (Fin 1)) = eps := by
      ext ξ i; fin_cases i; simp [T, eps, mul_comm]
    refine ⟨by fun_prop, ?_⟩
    rw [← hTeps]
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [T.integral_id_map IsGaussian.integrable_id, integral_id_gaussianReal,
        integral_id_multivariateGaussian, map_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis fun i j ↦ ?_
      fin_cases i; fin_cases j
      dsimp only
      have hS_psd : ((lam ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sq_nonneg lam)
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hS_psd,
        covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
      have hcoord (m : Fin 1) : (fun u : EuclideanSpace ℝ (Fin 1) ↦
          ⟪(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis m, u⟫_ℝ) ∘ (T : ℝ → _) =
          fun x : ℝ ↦ lam * x := by
        fin_cases m; ext x; simp [T, PiLp.inner_apply, mul_comm]
      rw [hcoord, covariance_self (by fun_prop), variance_const_mul,
        show (fun x : ℝ ↦ x) = id from rfl, variance_id_gaussianReal]
      simp [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec]
  have hε_sg : HasSubgaussianVectorMGF eps 0 lam (gaussianReal 0 1) := by
    refine ⟨by norm_num [lam], fun α ↦ ?_⟩
    let c : ℝ := α.ofLp 0
    have hinner : (fun ξ : ℝ ↦ Real.exp (inner ℝ α (eps ξ - 0))) =
        fun ξ : ℝ ↦ Real.exp ((c * lam) * ξ) := by
      ext ξ
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
        sub_zero, eps, c]
      congr 1
      simp only [Fin.isValue, star_trivial, Matrix.cons_val_zero]
      ring
    rw [hinner]
    refine ⟨integrable_exp_mul_gaussianReal _, ?_⟩
    have hmgf := mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 1)) (c * lam)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, zero_add] at hmgf
    rw [hmgf]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    rw [EuclideanSpace.norm_sq_eq]
    simp [c, Real.norm_eq_abs, sq]
    ring
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, g, Z, S, ℝ,
    inferInstance, gaussianReal 0 1, inferInstance, eps, hk_eq, hnorm_g, hZ_in, heps_law, hε_sg, ?_⟩
  dsimp only
  let betaDup : ℝ := (1 / 100 : ℝ) + 4 * (1 / 1000 : ℝ) *
    Real.sqrt (gpMaxInformationGain (rbfKernel (1 / 2)) S (1 / 1000 : ℝ) 1 + 1 +
      Real.log (1 / (1 / 4 : ℝ)))
  have hinfo_max : gpMaxInformationGain (rbfKernel (1 / 2)) S lam 1 ≤ 10 := by
    have h_card : ∀ Z' : Fin 1 → EuclideanSpace ℝ (Fin 2),
        gpInformationGain (rbfKernel (1 / 2)) Z' lam ≤ 10 := fun Z' ↦ by
      have hK1 : kernelGram (rbfKernel (1 / 2)) Z' Z' = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [kernelGram_apply]
      have hdet : Matrix.det (1 + (lam ^ 2)⁻¹ • kernelGram (rbfKernel (1 / 2)) Z' Z') =
          1 + (lam ^ 2)⁻¹ := by
        rw [hK1]
        simp
      rw [gpInformationGain_def, hdet]
      have hlt_pow : 1 + (lam ^ 2)⁻¹ < (2 : ℝ) ^ 20 := by norm_num [lam]
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by positivity)]
        linarith [Real.exp_one_gt_d9]
      have hlog_lt : Real.log (1 + (lam ^ 2)⁻¹) < Real.log ((2 : ℝ) ^ 20) :=
        Real.log_lt_log (by positivity) hlt_pow
      have hlt : (1 / 2 : ℝ) * Real.log (1 + (lam ^ 2)⁻¹) < 10 := calc
        (1 / 2 : ℝ) * Real.log (1 + (lam ^ 2)⁻¹)
            < (1 / 2 : ℝ) * Real.log ((2 : ℝ) ^ 20) := by linarith
        _ = 10 * Real.log 2 := by rw [Real.log_pow]; ring
        _ < 10 * 1 := by gcongr
        _ = 10 := by ring
      exact hlt.le
    rw [gpMaxInformationGain_def]
    refine csSup_le ⟨gpInformationGain k Z lam, ⟨Z, hZ_in, rfl⟩⟩ ?_
    rintro _ ⟨Z', _, rfl⟩
    exact h_card Z'
  have hlog4 : Real.log (1 / (1 / 4 : ℝ)) < 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num, Real.log_lt_iff_lt_exp (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    have hexp : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hbeta_lt : betaDup < 0.026 := by
    have hmax_nn : 0 ≤ gpMaxInformationGain k S lam 1 :=
      gpMaxInformationGain_nonneg hk_psd (D := 1)
        (Or.inl ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
        (κ := 1) (fun x _ ↦ by simp [k]) lam
    have hrad : gpMaxInformationGain k S lam 1 + 1 + Real.log (1 / (1 / 4 : ℝ)) < 16 := by
      linarith
    have hsqrt : Real.sqrt (gpMaxInformationGain k S lam 1 + 1 +
        Real.log (1 / (1 / 4 : ℝ))) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    change (1 / 100 : ℝ) + 4 * lam * Real.sqrt _ < 0.026
    nlinarith [show (4 : ℝ) * lam = 0.004 by norm_num [lam]]
  have hg0 : g 0 = 1 / 100 := by
    have h0 := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk_eq).2 0 0
    have hrk : RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin 2)) 1 0 = 1 := by
      simpa [k] using (RKHS.inner_kerFun 0 (1 : ℝ) (RKHS.kerFun H 0 1)).symm.trans h0
    simp [g, hrk]
  have hreg_inv : (regKernelGram k Z lam)⁻¹ = (1 + lam ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hreg : regKernelGram k Z lam = (1 + lam ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [regKernelGram_apply, k, Z]
    rw [hreg]
    exact Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j; simp; field_simp [show 1 + lam ^ 2 ≠ 0 by positivity])
  have hlam_pos : (0 : ℝ) < lam := by norm_num [lam]
  have hsig : gpRegStd k Z lam 0 = lam / Real.sqrt (1 + lam ^ 2) := by
    have hvar : gpRegVar k Z lam 0 = lam ^ 2 / (1 + lam ^ 2) := by
      rw [gpRegVar_def, gpRegCov_def, gpDualWeights_def, hreg_inv]
      simp [k, Z, dotProduct, Matrix.mulVec]
      have hden : 1 + lam ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [gpRegStd_def, hvar, Real.sqrt_div (sq_nonneg lam), Real.sqrt_sq hlam_pos.le]
  let a : ℝ := (1 / 100 : ℝ) * lam - 0.052
  let b : ℝ := (1 / 100 : ℝ) * lam + 0.052
  have hsub_ev : {ξ : ℝ | (g : EuclideanSpace ℝ (Fin 2) → ℝ) ∈
      gpConfidenceTube k Z lam (fun i ↦ g (Z i) + (eps ξ).ofLp i) betaDup S} ⊆
      Set.Icc a b := fun ξ hξ ↦ by
    have hmem := (mem_gpConfidenceTube_iff_abs.mp hξ) 0 (Metric.mem_closedBall_self zero_le_one)
    have hmu : gpRegMean k Z lam (fun i ↦ g (Z i) + (eps ξ).ofLp i) 0 =
        (1 + lam ^ 2)⁻¹ * (1 / 100 + lam * ξ) := by
      rw [gpRegMean_def, hreg_inv]
      simp [k, Z, eps, hg0, dotProduct, Matrix.mulVec]
    have hdiff : g 0 - gpRegMean k Z lam (fun i ↦ g (Z i) + (eps ξ).ofLp i) 0 =
        lam * ((1 / 100 : ℝ) * lam - ξ) / (1 + lam ^ 2) := by
      rw [hg0, hmu]
      have hden : 1 + lam ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have h1p : 0 < 1 + lam ^ 2 := by positivity
    have hsqrt_le : Real.sqrt (1 + lam ^ 2) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num [lam]
    have hbeta_nn : 0 ≤ betaDup := by
      have hmax_nn : 0 ≤ gpMaxInformationGain k S lam 1 :=
        gpMaxInformationGain_nonneg hk_psd (D := 1)
          (Or.inl ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
          (κ := 1) (fun x _ ↦ by simp [k]) lam
      dsimp only [betaDup]
      positivity
    rw [hdiff, abs_div, abs_mul, abs_of_pos hlam_pos, abs_of_pos h1p, hsig,
      div_le_iff₀ h1p] at hmem
    have hxi_bound : |(1 / 100 : ℝ) * lam - ξ| ≤ betaDup * Real.sqrt (1 + lam ^ 2) := by
      have hmul_le : lam * |(1 / 100 : ℝ) * lam - ξ| ≤
          lam * (betaDup * Real.sqrt (1 + lam ^ 2)) := by
        calc lam * |(1 / 100 : ℝ) * lam - ξ|
            ≤ betaDup * (lam / Real.sqrt (1 + lam ^ 2)) * (1 + lam ^ 2) := hmem
          _ = lam * (betaDup * Real.sqrt (1 + lam ^ 2)) := by
              nth_rw 2 [← Real.sq_sqrt h1p.le]
              have hs_ne : Real.sqrt (1 + lam ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
              field_simp [hs_ne]
      exact le_of_mul_le_mul_left hmul_le hlam_pos
    have hxi_lt : |(1 / 100 : ℝ) * lam - ξ| < 0.052 := by
      calc |(1 / 100 : ℝ) * lam - ξ|
          ≤ betaDup * Real.sqrt (1 + lam ^ 2) := hxi_bound
        _ < 0.026 * 2 := by
            have := mul_lt_mul_of_nonneg hbeta_lt hsqrt_le hbeta_nn (Real.sqrt_nonneg _)
            nlinarith
        _ = 0.052 := by norm_num
    rw [abs_sub_lt_iff] at hxi_lt
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hmeas_icc : (gaussianReal 0 1).real (Set.Icc a b) < 1 - (1 / 4 : ℝ) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        gaussianPDFReal_nonneg _ _ _)]
    have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun x ↦ by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp_le : Real.exp (-x ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [sq_nonneg x]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
    have hint_le : ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x ≤
        ∫ x in Set.Icc a b, (Real.sqrt (2 * Real.pi))⁻¹ := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn ?_
        measurableSet_Icc fun x _ ↦ hpdf_le x
      exact integrableOn_const (by simp [Real.volume_Icc])
    have hrhs_val : ∫ x in Set.Icc a b, (Real.sqrt (2 * Real.pi))⁻¹ =
        (0.104 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by dsimp [a, b]; norm_num)]
      have hba : b - a = 0.104 := by dsimp [a, b]; norm_num
      rw [hba]
    have hsqrt_gt := Real.sqrt_two_pi_gt
    have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < (2.5 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by linarith)
    calc ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x
        ≤ (0.104 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := hint_le.trans_eq hrhs_val
      _ < (0.104 : ℝ) * (2.5 : ℝ)⁻¹ := by linarith
      _ < 1 - (1 / 4 : ℝ) := by norm_num
  exact (measureReal_mono hsub_ev).trans_lt hmeas_icc

end SubgaussianConcentration

end ProbabilityTheory
