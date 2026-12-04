module

public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Kernel.WeakFeller
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Probability.Martingale.Basic

/-!
# Foliated Stratonovich Diffusions, Kernel Semigroup Invariance, and Kliemann Recurrence

Abstract Leibniz derivations, Stratonovich sum-of-squares generators, Markov kernel semigroup
invariance, Dynkin and Krylov–Bogoliubov invariance criteria, the leafwise Liouville theorem,
saturated supports and Kliemann's repaired recurrence closure inclusion, a uniform-partition
zero-semimartingale lemma, weighted flow pushforward cocycles, and `[Nontrivial]` witnesses on `ℝ`
and `AddCircle (1 : ℝ)`.

## Main declarations

* `ProbabilityTheory.IsLeibnizDerivationOn`, `ProbabilityTheory.stratonovichDriftOperator`,
  `ProbabilityTheory.bilinearCarreDuChamp_stratonovichDriftOperator`,
  `ProbabilityTheory.bilinearCarreDuChamp_stratonovichDriftOperator_self`,
  `ProbabilityTheory.stratonovichDriftOperator_sq_sub_eq`
* `ProbabilityTheory.kernelSemigroupOp`, `ProbabilityTheory.IsKernelSemigroupInvariant`,
  `ProbabilityTheory.IsInfinitesimallyInvariant`,
  `ProbabilityTheory.isInfinitesimallyInvariant_of_martingaleProblem`,
  `ProbabilityTheory.isInfinitesimallyInvariant_of_martingaleProblem_semigroup`,
  `ProbabilityTheory.isKernelSemigroupInvariant_of_isInfinitesimallyInvariant`,
  `ProbabilityTheory.intervalIntegral_cesaro_kernelSemigroupOp_sub`,
  `ProbabilityTheory.abs_cesaro_kernelSemigroupOp_sub_le`,
  `ProbabilityTheory.cesaroAverageMeasure`,
  `ProbabilityTheory.isKernelSemigroupInvariant_of_cesaro_tendsto`
* `ProbabilityTheory.integral_sum_sq_eq_zero_of_isInfinitesimallyInvariant`,
  `ProbabilityTheory.ae_forall_deriv_eq_zero_of_isInfinitesimallyInvariant`,
  `ProbabilityTheory.eq_zero_on_support_of_isInfinitesimallyInvariant`
* `ProbabilityTheory.IsSaturatedSet`, `ProbabilityTheory.support_kernel_subset_support`,
  `ProbabilityTheory.isSaturatedSet_support_of_kernel_support`,
  `ProbabilityTheory.support_subset_closure_recurrent`,
  `ProbabilityTheory.support_subset_closure_recurrentSet`
* `ProbabilityTheory.integral_sq_eq_zero_of_martingale_eq_neg_integral`,
  `ProbabilityTheory.ae_eq_zero_of_martingale_eq_neg_integral`,
  `ProbabilityTheory.ae_eq_zero_at_zero_of_martingale_eq_neg_integral`,
  `ProbabilityTheory.flowWeightedPushforward`, `ProbabilityTheory.flowWeightedPushforward_id_one`,
  `ProbabilityTheory.flowWeightedPushforward_comp`,
  `ProbabilityTheory.flowWeightedPushforward_cocycle`
* `ProbabilityTheory.exists_bilinearCarreDuChamp_stratonovichDriftOperator_pos_real`,
  `ProbabilityTheory.exists_harmonic_drift_diff_separation_addCircle`,
  `ProbabilityTheory.doublingCircle`,
  `ProbabilityTheory.not_support_subset_recurrentSet_haarAddCircle`
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section LeibnizDerivations

variable {E ι : Type*}

/-- A linear map on `E → ℝ` is a Leibniz derivation on $\mathcal{A}$ if
$D(fg) = f Dg + g Df$ on $\mathcal{A}$ and $D$ annihilates constants. -/
def IsLeibnizDerivationOn (𝒜 : Set (E → ℝ)) (D : (E → ℝ) →ₗ[ℝ] (E → ℝ)) : Prop :=
  (∀ ⦃f g : E → ℝ⦄, f ∈ 𝒜 → g ∈ 𝒜 → D (f * g) = f * D g + g * D f) ∧
    ∀ c : ℝ, D (fun _ ↦ c) = 0

lemma isLeibnizDerivationOn_def (𝒜 : Set (E → ℝ)) (D : (E → ℝ) →ₗ[ℝ] (E → ℝ)) :
    IsLeibnizDerivationOn 𝒜 D =
      ((∀ ⦃f g : E → ℝ⦄, f ∈ 𝒜 → g ∈ 𝒜 → D (f * g) = f * D g + g * D f) ∧
        ∀ c : ℝ, D (fun _ ↦ c) = 0) := rfl

@[simp, grind =] lemma isLeibnizDerivationOn_iff {𝒜 : Set (E → ℝ)}
    {D : (E → ℝ) →ₗ[ℝ] (E → ℝ)} : IsLeibnizDerivationOn 𝒜 D ↔
      (∀ ⦃f g : E → ℝ⦄, f ∈ 𝒜 → g ∈ 𝒜 → D (f * g) = f * D g + g * D f) ∧
        ∀ c : ℝ, D (fun _ ↦ c) = 0 := Iff.rfl

lemma IsLeibnizDerivationOn.map_mul {𝒜 : Set (E → ℝ)} {D : (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (hD : IsLeibnizDerivationOn 𝒜 D) {f g : E → ℝ} (hf : f ∈ 𝒜) (hg : g ∈ 𝒜) :
    D (f * g) = f * D g + g * D f := hD.1 hf hg

lemma IsLeibnizDerivationOn.map_const {𝒜 : Set (E → ℝ)} {D : (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (hD : IsLeibnizDerivationOn 𝒜 D) (c : ℝ) : D (fun _ ↦ c) = 0 := hD.2 c

lemma isLeibnizDerivationOn_zero (𝒜 : Set (E → ℝ)) :
    IsLeibnizDerivationOn 𝒜 (0 : (E → ℝ) →ₗ[ℝ] (E → ℝ)) :=
  ⟨fun _ _ _ _ ↦ by ext x; simp, fun _ ↦ rfl⟩

lemma IsLeibnizDerivationOn.add {𝒜 : Set (E → ℝ)} {D₁ D₂ : (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (h₁ : IsLeibnizDerivationOn 𝒜 D₁) (h₂ : IsLeibnizDerivationOn 𝒜 D₂) :
    IsLeibnizDerivationOn 𝒜 (D₁ + D₂) :=
  ⟨fun f g hf hg ↦ by
    ext x; simp [congrFun (h₁.map_mul hf hg) x, congrFun (h₂.map_mul hf hg) x]; ring,
    fun c ↦ by ext x; simp [h₁.map_const c, h₂.map_const c]⟩

lemma IsLeibnizDerivationOn.smul {𝒜 : Set (E → ℝ)} {D : (E → ℝ) →ₗ[ℝ] (E → ℝ)} (c : ℝ)
    (hD : IsLeibnizDerivationOn 𝒜 D) : IsLeibnizDerivationOn 𝒜 (c • D) :=
  ⟨fun f g hf hg ↦ by ext x; simp [congrFun (hD.map_mul hf hg) x]; ring,
    fun k ↦ by ext x; simp [hD.map_const k]⟩

/-- Stratonovich sum-of-squares generator $(L f)(x) = (V f)(x) + \frac{1}{2}\sum_i X_i(X_i f)(x)$.
-/
noncomputable def stratonovichDriftOperator [Fintype ι] (V : (E → ℝ) →ₗ[ℝ] (E → ℝ))
    (X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)) (f : E → ℝ) (x : E) : ℝ :=
  V f x + (1 / 2 : ℝ) * ∑ i, X i (X i f) x

lemma stratonovichDriftOperator_def [Fintype ι] (V : (E → ℝ) →ₗ[ℝ] (E → ℝ))
    (X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)) (f : E → ℝ) :
    stratonovichDriftOperator V X f = fun x ↦ V f x + (1 / 2 : ℝ) * ∑ i, X i (X i f) x := rfl

@[simp, grind =] lemma stratonovichDriftOperator_apply [Fintype ι] (V : (E → ℝ) →ₗ[ℝ] (E → ℝ))
    (X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)) (f : E → ℝ) (x : E) :
    stratonovichDriftOperator V X f x = V f x + (1 / 2 : ℝ) * ∑ i, X i (X i f) x := rfl

@[simp] lemma stratonovichDriftOperator_zero [Fintype ι] (V : (E → ℝ) →ₗ[ℝ] (E → ℝ))
    (X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)) : stratonovichDriftOperator V X 0 = 0 := by ext x; simp

lemma stratonovichDriftOperator_const [Fintype ι] {𝒜 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i)) (c : ℝ) :
    stratonovichDriftOperator V X (fun _ ↦ c) = 0 := by
  ext x; simp [hV.map_const c, fun i ↦ (hX i).map_const c]

lemma stratonovichDriftOperator_add [Fintype ι] (V : (E → ℝ) →ₗ[ℝ] (E → ℝ))
    (X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)) (f g : E → ℝ) (x : E) :
    stratonovichDriftOperator V X (f + g) x =
      stratonovichDriftOperator V X f x + stratonovichDriftOperator V X g x := by
  simp only [stratonovichDriftOperator_apply, map_add, Pi.add_apply, Finset.sum_add_distrib]
  ring

lemma stratonovichDriftOperator_smul [Fintype ι] (V : (E → ℝ) →ₗ[ℝ] (E → ℝ))
    (X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)) (c : ℝ) (f : E → ℝ) (x : E) :
    stratonovichDriftOperator V X (c • f) x = c * stratonovichDriftOperator V X f x := by
  simp only [stratonovichDriftOperator_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]; ring

/-- Exact bilinear carré du champ $\Gamma_L(f, g)(x) = \frac{1}{2}\sum_i (X_i f)(x)(X_i g)(x)$
for `ProbabilityTheory.stratonovichDriftOperator`. -/
theorem bilinearCarreDuChamp_stratonovichDriftOperator [Fintype ι] {𝒜 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i))
    {f g : E → ℝ} (hf : f ∈ 𝒜) (hg : g ∈ 𝒜) (hXf : ∀ i, X i f ∈ 𝒜)
    (hXg : ∀ i, X i g ∈ 𝒜) (x : E) :
    bilinearCarreDuChamp (stratonovichDriftOperator V X) f g x =
      (1 / 2 : ℝ) * ∑ i, X i f x * X i g x := by
  rw [bilinearCarreDuChamp_apply, stratonovichDriftOperator_apply,
    stratonovichDriftOperator_apply, stratonovichDriftOperator_apply,
    congrFun (hV.map_mul hf hg) x]
  have hsum : (∑ i, X i (X i (f * g)) x) = f x * ∑ i, X i (X i g) x +
      g x * ∑ i, X i (X i f) x + 2 * ∑ i, X i f x * X i g x := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hX i).map_mul hf hg, map_add, Pi.add_apply,
      congrFun ((hX i).map_mul hf (hXg i)) x, congrFun ((hX i).map_mul hg (hXf i)) x]
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.add_apply, Pi.mul_apply] at *; rw [hsum]; ring

/-- Diagonal carré du champ $\Gamma_L(f, f)(x) = \frac{1}{2}\sum_i (X_i f(x))^2$. -/
theorem bilinearCarreDuChamp_stratonovichDriftOperator_self [Fintype ι] {𝒜 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i))
    {f : E → ℝ} (hf : f ∈ 𝒜) (hXf : ∀ i, X i f ∈ 𝒜) (x : E) :
    bilinearCarreDuChamp (stratonovichDriftOperator V X) f f x =
      (1 / 2 : ℝ) * ∑ i, (X i f x) ^ 2 := by
  rw [bilinearCarreDuChamp_stratonovichDriftOperator hV hX hf hf hXf hXf x]; simp_rw [sq]

/-- Diagonal non-negativity $0 \le \Gamma_L(f, f)(x)$ for Stratonovich operators. -/
theorem bilinearCarreDuChamp_stratonovichDriftOperator_self_nonneg [Fintype ι] {𝒜 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i))
    {f : E → ℝ} (hf : f ∈ 𝒜) (hXf : ∀ i, X i f ∈ 𝒜) (x : E) :
    0 ≤ bilinearCarreDuChamp (stratonovichDriftOperator V X) f f x := by
  rw [bilinearCarreDuChamp_stratonovichDriftOperator_self hV hX hf hXf x]; positivity

/-- Square-dissipation identity $L(f^2)(x) - 2 f(x)(L f)(x) = \sum_i (X_i f(x))^2$. -/
theorem stratonovichDriftOperator_sq_sub_eq [Fintype ι] {𝒜 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i))
    {f : E → ℝ} (hf : f ∈ 𝒜) (hXf : ∀ i, X i f ∈ 𝒜) (x : E) :
    stratonovichDriftOperator V X (f ^ 2) x - 2 * f x * stratonovichDriftOperator V X f x =
      ∑ i, (X i f x) ^ 2 := by
  have h := bilinearCarreDuChamp_stratonovichDriftOperator_self hV hX hf hXf x
  rw [bilinearCarreDuChamp_self_eq] at h; linarith

end LeibnizDerivations

section KernelSemigroupsAndInvariance

variable {E : Type*} [MeasurableSpace E]

/-- Semigroup action $(T_t f)(x) = \int_E f(y)\,\kappa_t(x, \mathrm{d}y)$. -/
noncomputable def kernelSemigroupOp (κ : ℝ≥0 → Kernel E E) (t : ℝ≥0) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(κ t x)

lemma kernelSemigroupOp_def (κ : ℝ≥0 → Kernel E E) (t : ℝ≥0) (f : E → ℝ) :
    kernelSemigroupOp κ t f = fun x ↦ ∫ y, f y ∂(κ t x) := rfl

@[simp, grind =] lemma kernelSemigroupOp_apply (κ : ℝ≥0 → Kernel E E) (t : ℝ≥0) (f : E → ℝ)
    (x : E) : kernelSemigroupOp κ t f x = ∫ y, f y ∂(κ t x) := rfl

lemma kernelSemigroupOp_const (κ : ℝ≥0 → Kernel E E) (t : ℝ≥0) [IsMarkovKernel (κ t)]
    (c : ℝ) (x : E) : kernelSemigroupOp κ t (fun _ ↦ c) x = c := by simp [kernelSemigroupOp_apply]

lemma abs_kernelSemigroupOp_le (κ : ℝ≥0 → Kernel E E) (t : ℝ≥0) [IsMarkovKernel (κ t)]
    {f : E → ℝ} {C : ℝ} (hbdd : ∀ y, |f y| ≤ C) (x : E) : |kernelSemigroupOp κ t f x| ≤ C := by
  rw [kernelSemigroupOp_apply, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (μ := κ t x) (C := C)
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs (f y)).trans_le (hbdd y))).trans_eq (by simp)

lemma kernelSemigroupOp_add_time (κ : ℝ≥0 → Kernel E E) {s t : ℝ≥0}
    (hcomp : κ (s + t) = κ t ∘ₖ κ s) {f : E → ℝ} {x : E} (hf : Integrable f (κ (s + t) x)) :
    kernelSemigroupOp κ (s + t) f x = kernelSemigroupOp κ s (kernelSemigroupOp κ t f) x := by
  rw [kernelSemigroupOp_apply, hcomp]; exact Kernel.integral_comp (hcomp ▸ hf)

/-- A measure $\mu$ is invariant for $\kappa$ if $\mu.\mathrm{bind}\,(\kappa_t) = \mu$ for all
$t \ge 0$. -/
def IsKernelSemigroupInvariant (κ : ℝ≥0 → Kernel E E) (μ : Measure E) : Prop :=
  ∀ t : ℝ≥0, μ.bind (κ t) = μ

lemma isKernelSemigroupInvariant_def (κ : ℝ≥0 → Kernel E E) (μ : Measure E) :
    IsKernelSemigroupInvariant κ μ = (∀ t : ℝ≥0, μ.bind (κ t) = μ) := rfl

@[simp, grind =] lemma isKernelSemigroupInvariant_iff {κ : ℝ≥0 → Kernel E E} {μ : Measure E} :
    IsKernelSemigroupInvariant κ μ ↔ ∀ t : ℝ≥0, μ.bind (κ t) = μ := Iff.rfl

private lemma integral_bind_kernel_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {κ : Kernel α β} {μ : Measure α} {f : β → ℝ} (hf : Integrable f (μ.bind κ)) :
    ∫ x, (∫ y, f y ∂(κ x)) ∂μ = ∫ y, f y ∂(μ.bind κ) := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simp [Kernel.const_apply]
  · rwa [← Measure.comp_eq_comp_const_apply]

/-- Semigroup invariance gives $\int (T_t f)\,\mathrm{d}\mu = \int f\,\mathrm{d}\mu$. -/
theorem IsKernelSemigroupInvariant.integral_kernelSemigroupOp_eq
    {κ : ℝ≥0 → Kernel E E} {μ : Measure E} (hinv : IsKernelSemigroupInvariant κ μ)
    (t : ℝ≥0) {f : E → ℝ} (hf : Integrable f μ) :
    ∫ x, kernelSemigroupOp κ t f x ∂μ = ∫ x, f x ∂μ := by
  have hbind : μ.bind (κ t) = μ := hinv t
  simpa [hbind, kernelSemigroupOp_apply] using
    integral_bind_kernel_eq (κ := κ t) (μ := μ) (by simpa [hbind] using hf)

/-- Characterization of finite Borel semigroup invariance on $C_b(E, \mathbb{R})$. -/
theorem isKernelSemigroupInvariant_iff_forall_integral_eq
    [TopologicalSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    {κ : ℝ≥0 → Kernel E E} {μ : Measure E} [IsFiniteMeasure μ] [∀ t, IsMarkovKernel (κ t)] :
    IsKernelSemigroupInvariant κ μ ↔
      ∀ (t : ℝ≥0) (f : BoundedContinuousFunction E ℝ),
        ∫ x, kernelSemigroupOp κ t f x ∂μ = ∫ x, f x ∂μ := by
  refine ⟨fun h t f ↦ h.integral_kernelSemigroupOp_eq t (f.integrable μ), fun h t ↦ ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [← h t f, ← integral_bind_kernel_eq (f.integrable _)]; rfl

/-- A measure $\mu$ is infinitesimally invariant for $(L, \mathcal{D})$ if $L f \in L^1(\mu)$
and $\int (L f)\,\mathrm{d}\mu = 0$ for all $f \in \mathcal{D}$. -/
def IsInfinitesimallyInvariant (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) (μ : Measure E) : Prop :=
  ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → Integrable (L f) μ ∧ ∫ x, L f x ∂μ = 0

lemma isInfinitesimallyInvariant_def (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) (μ : Measure E) :
    IsInfinitesimallyInvariant L 𝒟 μ =
      (∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → Integrable (L f) μ ∧ ∫ x, L f x ∂μ = 0) := rfl

@[simp, grind =] lemma isInfinitesimallyInvariant_iff {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)}
    {μ : Measure E} : IsInfinitesimallyInvariant L 𝒟 μ ↔
      ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → Integrable (L f) μ ∧ ∫ x, L f x ∂μ = 0 := Iff.rfl

/-- **Dynkin invariance characterization (forward)**: constant-marginal martingale-problem
solutions yield infinitesimally invariant marginals. -/
theorem isInfinitesimallyInvariant_of_martingaleProblem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {μ : Measure E} (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P)
    (hXmeas : ∀ s : ℝ≥0, AEMeasurable (X s) P) (hmarg : ∀ s : ℝ≥0, P.map (X s) = μ)
    (hf_int : ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → Integrable f μ)
    (hLf_int : ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → Integrable (L f) μ)
    (hjoint : ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 →
      Integrable (Function.uncurry fun (s : ℝ) (w : Ω) ↦ L f (X s.toNNReal w))
        ((volume.restrict (Ioc 0 1)).prod P)) : IsInfinitesimallyInvariant L 𝒟 μ := by
  intro f hf; refine ⟨hLf_int hf, ?_⟩
  have hfi := hf_int hf; have hLf_i := hLf_int hf
  have hft : Integrable (fun w ↦ f (X 1 w)) P :=
    (integrable_map_measure (hmarg 1 ▸ hfi.aestronglyMeasurable) (hXmeas 1)).mp
      (by simpa [hmarg 1] using hfi)
  have hf0 : Integrable (fun w ↦ f (X 0 w)) P :=
    (integrable_map_measure (hmarg 0 ▸ hfi.aestronglyMeasurable) (hXmeas 0)).mp
      (by simpa [hmarg 0] using hfi)
  have hdyn := hX.integral_comp_sub_eq hf hft hf0
  have hdiff0 : (∫ w, f (X 1 w) ∂P) - (∫ w, f (X 0 w) ∂P) = 0 := by
    rw [← integral_map (hXmeas 1) (hmarg 1 ▸ hfi.aestronglyMeasurable),
      ← integral_map (hXmeas 0) (hmarg 0 ▸ hfi.aestronglyMeasurable), hmarg 1, hmarg 0, sub_self]
  have hswap : (∫ w, (∫ s in (0 : ℝ)..(1 : ℝ), L f (X s.toNNReal w)) ∂P) =
      ∫ s in (0 : ℝ)..(1 : ℝ), ∫ w, L f (X s.toNNReal w) ∂P := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    exact (integral_integral_swap (hjoint hf)).symm
  have hs_eq : ∀ s : ℝ, ∫ w, L f (X s.toNNReal w) ∂P = ∫ x, L f x ∂μ := fun s ↦ by
    rw [← integral_map (hXmeas s.toNNReal) (hmarg _ ▸ hLf_i.aestronglyMeasurable), hmarg _]
  rw [hdiff0, NNReal.coe_one] at hdyn; rw [hswap] at hdyn; simpa [hs_eq] using hdyn.symm

/-- Semigroup-marginal Dynkin forward invariance from `IsKernelSemigroupInvariant`. -/
theorem isInfinitesimallyInvariant_of_martingaleProblem_semigroup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {κ : ℝ≥0 → Kernel E E} {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {μ : Measure E}
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) (hXmeas : ∀ s : ℝ≥0, AEMeasurable (X s) P)
    (hinv : IsKernelSemigroupInvariant κ μ) (hmarg : ∀ s : ℝ≥0, P.map (X s) = μ.bind (κ s))
    (hf_int : ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → Integrable f μ)
    (hLf_int : ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → Integrable (L f) μ)
    (hjoint : ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 →
      Integrable (Function.uncurry fun (s : ℝ) (w : Ω) ↦ L f (X s.toNNReal w))
        ((volume.restrict (Ioc 0 1)).prod P)) : IsInfinitesimallyInvariant L 𝒟 μ :=
  isInfinitesimallyInvariant_of_martingaleProblem hX hXmeas
    (fun s ↦ (hmarg s).trans (hinv s)) hf_int hLf_int hjoint

private lemma abs_integral_sub_le_mul_eps {μ : Measure E} [IsFiniteMeasure μ]
    {u v : E → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) {ε : ℝ}
    (hle : ∀ x, |u x - v x| ≤ ε) : |(∫ x, u x ∂μ) - ∫ x, v x ∂μ| ≤ μ.real Set.univ * ε := by
  rw [← integral_sub hu hv, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [smul_eq_mul, mul_comm] using integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const ε)
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))

/-- **Dynkin invariance characterization (converse)**: infinitesimal invariance on a uniformly
dense Kolmogorov core $\mathcal{A}$ implies $\kappa$-semigroup invariance. -/
theorem isKernelSemigroupInvariant_of_isInfinitesimallyInvariant
    [TopologicalSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    {κ : ℝ≥0 → Kernel E E} {L : (E → ℝ) → E → ℝ} {𝒟 𝒜 : Set (E → ℝ)} {μ : Measure E}
    [IsFiniteMeasure μ] [∀ t, IsMarkovKernel (κ t)] (hμ : IsInfinitesimallyInvariant L 𝒟 μ)
    (h𝒜_meas : ∀ g ∈ 𝒜, IsBoundedMeasurable g)
    (h𝒜_kolm : ∀ (t : ℝ≥0) (g : E → ℝ), g ∈ 𝒜 →
      (∀ x, kernelSemigroupOp κ t g x - g x =
        ∫ s in (0 : ℝ)..(t : ℝ), kernelSemigroupOp κ s.toNNReal (L g) x) ∧
      (∀ s ≤ t, kernelSemigroupOp κ s (L g) = L (kernelSemigroupOp κ s g)) ∧
      (∀ s ≤ t, kernelSemigroupOp κ s g ∈ 𝒟) ∧
      Integrable (Function.uncurry fun (s : ℝ) (x : E) ↦
        kernelSemigroupOp κ s.toNNReal (L g) x) ((volume.restrict (Ioc 0 (t : ℝ))).prod μ))
    (hdense : ∀ (f : BoundedContinuousFunction E ℝ) (ε : ℝ), 0 < ε →
      ∃ g ∈ 𝒜, ∀ x, |f x - g x| ≤ ε) : IsKernelSemigroupInvariant κ μ := by
  refine isKernelSemigroupInvariant_iff_forall_integral_eq.mpr fun t f ↦ ?_
  have hdiff_le : ∀ ε : ℝ, 0 < ε →
      |(∫ x, kernelSemigroupOp κ t f x ∂μ) - ∫ x, f x ∂μ| ≤ 2 * (μ.real Set.univ) * ε := by
    intro ε hε; obtain ⟨g, hg𝒜, hfg⟩ := hdense f ε hε
    obtain ⟨hg_m, Cg, hCg⟩ := h𝒜_meas g hg𝒜
    have hg_int : Integrable g μ := (h𝒜_meas g hg𝒜).integrable_finite
    have hTg_int : Integrable (kernelSemigroupOp κ t g) μ := Integrable.of_bound
      (MeasureTheory.StronglyMeasurable.integral_kernel
        (hg_m.stronglyMeasurable.mono le_rfl)).aestronglyMeasurable (max Cg 0)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_kernelSemigroupOp_le κ t (fun y ↦ (hCg y).trans (le_max_left _ _)) x))
    have hTf_int : Integrable (kernelSemigroupOp κ t f) μ := Integrable.of_bound
      (MeasureTheory.StronglyMeasurable.integral_kernel
        f.continuous.measurable.stronglyMeasurable).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_kernelSemigroupOp_le κ t (fun y ↦ (Real.norm_eq_abs _).symm.trans_le
          (f.norm_coe_le_norm y)) x))
    obtain ⟨hkolm, hcomm, hsem_dom, hjoint⟩ := h𝒜_kolm t g hg𝒜
    have hsub : (∫ x, kernelSemigroupOp κ t g x ∂μ) - ∫ x, g x ∂μ = 0 := by
      rw [← integral_sub hTg_int hg_int, integral_congr_ae (ae_of_all _ hkolm)]
      simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]; rw [← integral_integral_swap hjoint]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
        rw [hcomm s.toNNReal hst]; exact (hμ (hsem_dom s.toNNReal hst)).2
    have hbd1 := abs_integral_sub_le_mul_eps hTf_int hTg_int (ε := ε) fun x ↦ by
      rw [kernelSemigroupOp_apply, kernelSemigroupOp_apply,
        ← integral_sub (f.integrable (κ t x)) (h𝒜_meas g hg𝒜).integrable_finite, ← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (μ := κ t x) (C := ε)
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hfg y))).trans_eq (by simp)
    have hbd2 := abs_integral_sub_le_mul_eps hg_int (f.integrable μ) (ε := ε)
      fun x ↦ by rw [abs_sub_comm]; exact hfg x
    have h12 : (∫ x, kernelSemigroupOp κ t f x ∂μ) - ∫ x, f x ∂μ =
        ((∫ x, kernelSemigroupOp κ t f x ∂μ) - ∫ x, kernelSemigroupOp κ t g x ∂μ) +
          ((∫ x, g x ∂μ) - ∫ x, f x ∂μ) := by linarith
    rw [h12]; exact (abs_add_le _ _).trans (by linarith)
  by_contra hne
  let d := |(∫ x, kernelSemigroupOp κ t f x ∂μ) - ∫ x, f x ∂μ|
  have hpos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  let M := max (2 * μ.real Set.univ) 1; have hM : 0 < M := by positivity
  have hε := hdiff_le (d / (2 * M)) (by positivity)
  have hmul : 2 * μ.real Set.univ * (d / (2 * M)) ≤ M * (d / (2 * M)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hhalf : M * (d / (2 * M)) = d / 2 := by field_simp [hM.ne']
  linarith

/-- **Krylov–Bogoliubov telescoping integral identity** for Markov kernel semigroups. -/
theorem intervalIntegral_cesaro_kernelSemigroupOp_sub
    {κ : ℝ≥0 → Kernel E E} {ν : Measure E} [∀ t, IsMarkovKernel (κ t)]
    (hcomp : ∀ s t : ℝ≥0, κ (s + t) = κ t ∘ₖ κ s) {f : E → ℝ} (hf : IsBoundedMeasurable f)
    {T : ℝ} (hT : 0 ≤ T) (h : ℝ≥0)
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν) volume 0 (T + (h : ℝ))) :
    (∫ t in (0 : ℝ)..T, ∫ x, kernelSemigroupOp κ t.toNNReal (kernelSemigroupOp κ h f) x ∂ν) -
      (∫ t in (0 : ℝ)..T, ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν) =
      (∫ t in T..(T + (h : ℝ)), ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν) -
        (∫ t in (0 : ℝ)..(h : ℝ), ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν) := by
  let F : ℝ → ℝ := fun u ↦ ∫ x, kernelSemigroupOp κ u.toNNReal f x ∂ν
  have hshift : (∫ t in (0 : ℝ)..T,
      ∫ x, kernelSemigroupOp κ t.toNNReal (kernelSemigroupOp κ h f) x ∂ν) =
      ∫ u in (h : ℝ)..(T + (h : ℝ)), F u := by
    have h0 : (∫ t in (0 : ℝ)..T,
        ∫ x, kernelSemigroupOp κ t.toNNReal (kernelSemigroupOp κ h f) x ∂ν) =
        ∫ t in (0 : ℝ)..T, F (t + (h : ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht; dsimp only [F]
      rw [show (t + (h : ℝ)).toNNReal = t.toNNReal + h by
        ext; simp [Real.coe_toNNReal t ht.1, add_nonneg ht.1 h.coe_nonneg]]
      exact integral_congr_ae (ae_of_all _ fun x ↦
        (kernelSemigroupOp_add_time κ (hcomp t.toNNReal h) hf.integrable_finite).symm)
    rw [h0, intervalIntegral.integral_comp_add_right (f := F) (h : ℝ), zero_add]
  have h0h := hint.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨h.coe_nonneg,
    by linarith⟩)))
  have hhT := hint.mono_set (uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨h.coe_nonneg,
    by linarith⟩)) (Set.mem_uIcc.mpr (Or.inl ⟨hT, by linarith [h.coe_nonneg]⟩)))
  have hTTh := hint.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hT,
    by linarith [h.coe_nonneg]⟩)))
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals hhT hTTh,
    ← intervalIntegral.integral_add_adjacent_intervals h0h hhT]; ring

/-- **Krylov–Bogoliubov uniform time-average bound** $(2h / T) C$. -/
theorem abs_cesaro_kernelSemigroupOp_sub_le
    {κ : ℝ≥0 → Kernel E E} {ν : Measure E} [IsProbabilityMeasure ν] [∀ t, IsMarkovKernel (κ t)]
    (hcomp : ∀ s t : ℝ≥0, κ (s + t) = κ t ∘ₖ κ s) {f : E → ℝ} (hf : IsBoundedMeasurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) {T : ℝ} (hT : 0 < T) (h : ℝ≥0)
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν) volume 0 (T + (h : ℝ))) :
    |T⁻¹ * (∫ t in (0 : ℝ)..T,
        ∫ x, kernelSemigroupOp κ t.toNNReal (kernelSemigroupOp κ h f) x ∂ν) -
      T⁻¹ * (∫ t in (0 : ℝ)..T, ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν)| ≤
      (2 * (h : ℝ) / T) * C := by
  have hF_bdd : ∀ t : ℝ, |∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν| ≤ C := fun t ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (μ := ν) (C := C)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_kernelSemigroupOp_le κ _ hbdd x))).trans_eq (by simp)
  have hbd : ∀ a b : ℝ, a ≤ b →
      |∫ t in a..b, ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν| ≤ (b - a) * C := fun a b hab ↦ by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ ↦ (Real.norm_eq_abs _).trans_le (hF_bdd t))).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hT),
    intervalIntegral_cesaro_kernelSemigroupOp_sub hcomp hf hT.le h hint]
  have htri : |(∫ t in T..(T + (h : ℝ)), ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν) -
      (∫ t in (0 : ℝ)..(h : ℝ), ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν)| ≤
      2 * (h : ℝ) * C := by
    have h1 := hbd T (T + (h : ℝ)) (by linarith [h.coe_nonneg])
    have h2 := hbd 0 (h : ℝ) h.coe_nonneg
    exact (abs_sub _ _).trans (by linarith)
  calc T⁻¹ * |(_ : ℝ) - _|
    _ ≤ T⁻¹ * (2 * (h : ℝ) * C) := mul_le_mul_of_nonneg_left htri (inv_pos.mpr hT).le
    _ = (2 * (h : ℝ) / T) * C := by ring

/-- Cesàro time-average measure $\mu_T = \frac{1}{T}\int_0^T (\nu.\mathrm{bind}\,(\kappa_t))\,
\mathrm{d}t$. -/
noncomputable def cesaroAverageMeasure (κ : ℝ≥0 → Kernel E E) (ν : Measure E) (T : ℝ)
    (hmeas : ∀ s : Set E, MeasurableSet s → Measurable (fun t : ℝ≥0 ↦ (ν.bind (κ t)) s)) :
    Measure E :=
  (⟨fun t ↦ ν.bind (κ t), Measure.measurable_of_measurable_coe _ hmeas⟩ : Kernel ℝ≥0 E) ∘ₘ
    ((ENNReal.ofReal T⁻¹) • ((volume.restrict (Ioc 0 T)).map Real.toNNReal))

lemma cesaroAverageMeasure_def (κ : ℝ≥0 → Kernel E E) (ν : Measure E) (T : ℝ)
    (hmeas : ∀ s : Set E, MeasurableSet s → Measurable (fun t : ℝ≥0 ↦ (ν.bind (κ t)) s)) :
    cesaroAverageMeasure κ ν T hmeas =
      (⟨fun t ↦ ν.bind (κ t), Measure.measurable_of_measurable_coe _ hmeas⟩ : Kernel ℝ≥0 E) ∘ₘ
        ((ENNReal.ofReal T⁻¹) • ((volume.restrict (Ioc 0 T)).map Real.toNNReal)) := rfl

lemma isProbabilityMeasure_cesaroAverageMeasure (κ : ℝ≥0 → Kernel E E) (ν : Measure E)
    [IsProbabilityMeasure ν] [∀ t, IsMarkovKernel (κ t)] {T : ℝ} (hT : 0 < T)
    (hmeas : ∀ s : Set E, MeasurableSet s → Measurable (fun t : ℝ≥0 ↦ (ν.bind (κ t)) s)) :
    IsProbabilityMeasure (cesaroAverageMeasure κ ν T hmeas) := by
  have : IsProbabilityMeasure
      ((ENNReal.ofReal T⁻¹) • ((volume.restrict (Ioc 0 T)).map Real.toNNReal)) := ⟨by
    simp [Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_inv_of_pos hT,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top]⟩
  have : IsMarkovKernel (⟨fun t ↦ ν.bind (κ t),
      Measure.measurable_of_measurable_coe _ hmeas⟩ : Kernel ℝ≥0 E) :=
    ⟨fun t ↦ (inferInstance : IsProbabilityMeasure ((κ t) ∘ₘ ν))⟩
  rw [cesaroAverageMeasure_def]; infer_instance

/-- Expectation identity $\int f\,\mathrm{d}\mu_T =
\frac{1}{T}\int_0^T \int (T_t f)\,\mathrm{d}\nu\,\mathrm{d}t$. -/
theorem integral_cesaroAverageMeasure (κ : ℝ≥0 → Kernel E E) (ν : Measure E)
    [IsProbabilityMeasure ν] [∀ t, IsMarkovKernel (κ t)] {T : ℝ} (hT : 0 < T)
    (hmeas : ∀ s : Set E, MeasurableSet s → Measurable (fun t : ℝ≥0 ↦ (ν.bind (κ t)) s))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ x, f x ∂(cesaroAverageMeasure κ ν T hmeas) =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, kernelSemigroupOp κ t.toNNReal f x ∂ν := by
  let τ := (ENNReal.ofReal T⁻¹) • ((volume.restrict (Ioc 0 T)).map Real.toNNReal)
  let M : Kernel ℝ≥0 E := ⟨fun t ↦ ν.bind (κ t), Measure.measurable_of_measurable_coe _ hmeas⟩
  have hP : IsProbabilityMeasure (M ∘ₘ τ) := isProbabilityMeasure_cesaroAverageMeasure κ ν hT hmeas
  have h1 : ∫ x, f x ∂(cesaroAverageMeasure κ ν T hmeas) =
      ∫ t, ∫ x, f x ∂(ν.bind (κ t)) ∂τ := by
    rw [cesaroAverageMeasure_def]; exact (integral_bind_kernel_eq hf.integrable_finite).symm
  have h2 : ∀ t : ℝ≥0, ∫ x, f x ∂(ν.bind (κ t)) = ∫ x, kernelSemigroupOp κ t f x ∂ν := fun t ↦
    by simpa [kernelSemigroupOp_apply] using
      (integral_bind_kernel_eq (κ := κ t) (μ := ν) hf.integrable_finite).symm
  simp_rw [h2] at h1
  rw [h1, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le)]
  congr 1
  have hsm : AEStronglyMeasurable (fun t : ℝ≥0 ↦ ∫ x, kernelSemigroupOp κ t f x ∂ν)
      ((volume.restrict (Ioc 0 T)).map Real.toNNReal) := by
    have hm : (fun t : ℝ≥0 ↦ ∫ x, kernelSemigroupOp κ t f x ∂ν) = fun t ↦ ∫ y, f y ∂(M t) :=
      funext fun t ↦ (h2 t).symm
    rw [hm]; exact (MeasureTheory.StronglyMeasurable.integral_kernel
      (hf.1.stronglyMeasurable.mono le_rfl)).aestronglyMeasurable
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hsm,
    intervalIntegral.integral_of_le hT.le]

/-- **Krylov–Bogoliubov weak Cesàro limit invariance**: any finite Borel weak limit of Cesàro
averages over $T_i \to \infty$ for a weakly Feller Markov kernel semigroup is invariant. -/
theorem isKernelSemigroupInvariant_of_cesaro_tendsto
    [TopologicalSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} [l.NeBot] {κ : ℝ≥0 → Kernel E E} {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [∀ t, IsMarkovKernel (κ t)]
    (hcomp : ∀ s t : ℝ≥0, κ (s + t) = κ t ∘ₖ κ s) (hWF : ∀ h : ℝ≥0, IsWeakFellerKernel (κ h))
    {T : ι → ℝ} (hT_top : Tendsto T l atTop) {μs : ι → Measure E}
    (hμs_avg : ∀ᶠ i in l, ∀ g : BoundedContinuousFunction E ℝ,
      ∫ x, g x ∂(μs i) =
        (T i)⁻¹ * ∫ t in (0 : ℝ)..(T i), ∫ x, kernelSemigroupOp κ t.toNNReal g x ∂ν)
    (hμs_lim : ∀ g : BoundedContinuousFunction E ℝ,
      Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) l (𝓝 (∫ x, g x ∂μ)))
    (hint : ∀ (h : ℝ≥0) (g : BoundedContinuousFunction E ℝ), ∀ᶠ i in l,
      IntervalIntegrable (fun t : ℝ ↦ ∫ x, kernelSemigroupOp κ t.toNNReal g x ∂ν)
        volume 0 (T i + (h : ℝ))) : IsKernelSemigroupInvariant κ μ := by
  refine isKernelSemigroupInvariant_iff_forall_integral_eq.mpr fun h f ↦ ?_
  let Thf : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (kernelSemigroupOp κ h f) ((hWF h).continuous_integral f) ‖f‖ fun x ↦
      (Real.norm_eq_abs _).trans_le (abs_kernelSemigroupOp_le κ h
        (fun y ↦ (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm y)) x)
  have hdiff_lim := (hμs_lim Thf).sub (hμs_lim f)
  have hzero_lim : Tendsto (fun i ↦ (∫ x, Thf x ∂(μs i)) - ∫ x, f x ∂(μs i)) l (𝓝 0) := by
    have hbound : Tendsto (fun i ↦ (2 * (h : ℝ) / T i) * ‖f‖) l (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using
        ((tendsto_inv_atTop_zero.comp hT_top).const_mul (2 * (h : ℝ))).mul_const ‖f‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbound (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hμs_avg, hint h f, hT_top.eventually_gt_atTop 0] with i havg hint_i hTi
    have hf_bm : IsBoundedMeasurable (f : E → ℝ) := ⟨f.continuous.measurable, ‖f‖,
      fun y ↦ (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm y)⟩
    rw [havg Thf, havg f, Real.norm_eq_abs]
    exact abs_cesaro_kernelSemigroupOp_sub_le hcomp hf_bm
      (fun y ↦ (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm y)) hTi h hint_i
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hzero_lim)

end KernelSemigroupsAndInvariance

section LeafwiseLiouville

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

/-- **Leafwise Liouville theorem (integral form)**: $\int \sum_i (X_i f)^2\,\mathrm{d}\mu = 0$
for infinitesimally invariant $L$, harmonic $f$ ($L f = 0$), and $f^2 \in \mathcal{D}$. -/
theorem integral_sum_sq_eq_zero_of_isInfinitesimallyInvariant {𝒜 𝒟 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)} {μ : Measure E} {f : E → ℝ}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i))
    (hfA : f ∈ 𝒜) (hXfA : ∀ i, X i f ∈ 𝒜)
    (hμ : IsInfinitesimallyInvariant (stratonovichDriftOperator V X) 𝒟 μ)
    (hf2D : f ^ 2 ∈ 𝒟) (hHarm : stratonovichDriftOperator V X f = 0) :
    ∫ x, ∑ i, (X i f x) ^ 2 ∂μ = 0 := by
  have hpt : (fun x ↦ ∑ i, (X i f x) ^ 2) = stratonovichDriftOperator V X (f ^ 2) := by
    ext x; have hsq := stratonovichDriftOperator_sq_sub_eq hV hX hfA hXfA x
    rw [hHarm] at hsq; simpa using hsq.symm
  rw [hpt]; exact (hμ hf2D).2

/-- **Leafwise Liouville theorem (a.e. form)**: $(X_i f)(x) = 0$ for all $i$ and
$\mu$-a.e. $x$. -/
theorem ae_forall_deriv_eq_zero_of_isInfinitesimallyInvariant {𝒜 𝒟 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)} {μ : Measure E} {f : E → ℝ}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i))
    (hfA : f ∈ 𝒜) (hXfA : ∀ i, X i f ∈ 𝒜)
    (hμ : IsInfinitesimallyInvariant (stratonovichDriftOperator V X) 𝒟 μ)
    (hf2D : f ^ 2 ∈ 𝒟) (hHarm : stratonovichDriftOperator V X f = 0) :
    ∀ᵐ x ∂μ, ∀ i, X i f x = 0 := by
  have hpt : (fun x ↦ ∑ i, (X i f x) ^ 2) = stratonovichDriftOperator V X (f ^ 2) := by
    ext x; have hsq := stratonovichDriftOperator_sq_sub_eq hV hX hfA hXfA x
    rw [hHarm] at hsq; simpa using hsq.symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (hpt ▸ (hμ hf2D).1)).mp
      (integral_sum_sq_eq_zero_of_isInfinitesimallyInvariant hV hX hfA hXfA hμ hf2D hHarm)
  filter_upwards [hae] with x hx i
  have hle : (X i f x) ^ 2 ≤ ∑ j, (X j f x) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (X j f x)) (Finset.mem_univ i)
  rw [hx] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- **Leafwise Liouville theorem (support form)**: under continuity of each $X_i f$, harmonic
observables satisfy $X_i f = 0$ on $\mathrm{supp}\,\mu$. -/
theorem eq_zero_on_support_of_isInfinitesimallyInvariant [TopologicalSpace E] {𝒜 𝒟 : Set (E → ℝ)}
    {V : (E → ℝ) →ₗ[ℝ] (E → ℝ)} {X : ι → (E → ℝ) →ₗ[ℝ] (E → ℝ)} {μ : Measure E} {f : E → ℝ}
    (hV : IsLeibnizDerivationOn 𝒜 V) (hX : ∀ i, IsLeibnizDerivationOn 𝒜 (X i))
    (hfA : f ∈ 𝒜) (hXfA : ∀ i, X i f ∈ 𝒜)
    (hμ : IsInfinitesimallyInvariant (stratonovichDriftOperator V X) 𝒟 μ)
    (hf2D : f ^ 2 ∈ 𝒟) (hHarm : stratonovichDriftOperator V X f = 0)
    (hcont : ∀ i, Continuous (X i f)) : ∀ x ∈ μ.support, ∀ i, X i f x = 0 := fun _ hx i ↦
  Measure.support_subset_of_isClosed (isClosed_singleton.preimage (hcont i))
    ((ae_forall_deriv_eq_zero_of_isInfinitesimallyInvariant hV hX hfA hXfA hμ hf2D hHarm).mono
      fun _ hy ↦ hy i) hx

end LeafwiseLiouville

section SaturatedSupportAndRecurrence

/-- A set $S \subseteq E$ is saturated for `leaf` if $x \in S \implies \mathrm{leaf}(x)
\subseteq S$. -/
def IsSaturatedSet {E : Type*} (leaf : E → Set E) (S : Set E) : Prop := ∀ x ∈ S, leaf x ⊆ S

lemma isSaturatedSet_def {E : Type*} (leaf : E → Set E) (S : Set E) :
    IsSaturatedSet leaf S = (∀ x ∈ S, leaf x ⊆ S) := rfl

@[simp, grind =] lemma isSaturatedSet_iff {E : Type*} {leaf : E → Set E} {S : Set E} :
    IsSaturatedSet leaf S ↔ ∀ x ∈ S, leaf x ⊆ S := Iff.rfl

lemma isSaturatedSet_empty {E : Type*} (leaf : E → Set E) : IsSaturatedSet leaf ∅ :=
  fun _ hx ↦ False.elim hx

lemma isSaturatedSet_univ {E : Type*} (leaf : E → Set E) :
    IsSaturatedSet leaf Set.univ := fun _ _ _ _ ↦ mem_univ _

lemma IsSaturatedSet.union {E : Type*} {leaf : E → Set E} {S₁ S₂ : Set E}
    (h₁ : IsSaturatedSet leaf S₁) (h₂ : IsSaturatedSet leaf S₂) :
    IsSaturatedSet leaf (S₁ ∪ S₂) := by
  rintro x (hx | hx); · exact (h₁ x hx).trans subset_union_left
  · exact (h₂ x hx).trans subset_union_right

lemma IsSaturatedSet.inter {E : Type*} {leaf : E → Set E} {S₁ S₂ : Set E}
    (h₁ : IsSaturatedSet leaf S₁) (h₂ : IsSaturatedSet leaf S₂) :
    IsSaturatedSet leaf (S₁ ∩ S₂) := fun x ⟨h1, h2⟩ ↦ subset_inter (h₁ x h1) (h₂ x h2)

lemma IsSaturatedSet.sUnion {E : Type*} {leaf : E → Set E} {𝒞 : Set (Set E)}
    (h𝒞 : ∀ S ∈ 𝒞, IsSaturatedSet leaf S) : IsSaturatedSet leaf (⋃₀ 𝒞) := by
  rintro x ⟨S, hSC, hxS⟩ y hy; exact mem_sUnion.mpr ⟨S, hSC, h𝒞 S hSC x hxS hy⟩

lemma IsSaturatedSet.sInter {E : Type*} {leaf : E → Set E} {𝒞 : Set (Set E)}
    (h𝒞 : ∀ S ∈ 𝒞, IsSaturatedSet leaf S) : IsSaturatedSet leaf (⋂₀ 𝒞) :=
  fun x hx _ hy S hSC ↦ h𝒞 S hSC x (hx S hSC) hy

/-- Closure of a saturated set remains saturated under lower semicontinuous leaves. -/
theorem IsSaturatedSet.closure {E : Type*} [TopologicalSpace E] {leaf : E → Set E} {S : Set E}
    (hlsc : ∀ U : Set E, IsOpen U → IsOpen {x : E | (leaf x ∩ U).Nonempty})
    (hS : IsSaturatedSet leaf S) : IsSaturatedSet leaf (closure S) := fun _ hx _ hy ↦
  mem_closure_iff.mpr fun U hUo hyU ↦
    let ⟨z, ⟨w, hwl, hwU⟩, hzS⟩ := mem_closure_iff.mp hx _ (hlsc U hUo) ⟨_, hy, hyU⟩
    ⟨w, hwU, hS z hzS hwl⟩

/-- **Weak Feller kernel support inclusion**: $\mathrm{supp}\,Q(x) \subseteq \mathrm{supp}\,\mu$
for $x \in \mathrm{supp}\,\mu$ when $Q$ is weakly Feller and $\mu$ is $Q$-invariant. -/
theorem support_kernel_subset_support {E : Type*} [TopologicalSpace E] [CompletelyRegularSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Q : Kernel E E} {μ : Measure E}
    [IsFiniteMeasure μ] (hQ : IsWeakFellerKernel Q) (hinv : Q.Invariant μ)
    {x : E} (hx : x ∈ μ.support) : (Q x).support ⊆ μ.support := by
  intro y hy; by_contra hy_not
  obtain ⟨U, hU_nhds, hμU⟩ := Measure.notMem_support_iff_exists.mp hy_not
  obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨φ, hφ_cont, hφy, hφVc⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen y V hVo hyV
  let g : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ 1 - (φ z : ℝ)) (continuous_const.sub continuous_subtype_val |>.comp hφ_cont) 1
    fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (φ z).2.2)]; linarith [(φ z).2.1]
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ sub_nonneg.mpr (φ z).2.2
  have hg_ae : ∀ᵐ z ∂μ, g z = 0 := ae_iff.mpr <| measure_mono_null (fun z hz ↦ by
    by_contra hzU; exact hz (by simp [g, hφVc fun hzV ↦ hzU (hVU hzV)])) hμU
  have hQ_eq : ∫ z, (∫ w, g w ∂(Q z)) ∂μ = 0 := by
    have : IsFiniteKernel Q := hQ.isFiniteKernel
    have hb := integral_bind_kernel_eq (κ := Q) (μ := μ) (g.integrable _)
    change ∫ z, (∫ w, g w ∂(Q z)) ∂μ = ∫ z, g z ∂(μ.bind Q) at hb
    rw [hb, hinv.def, integral_congr_ae hg_ae]; simp
  have hQg_int : Integrable (fun z ↦ ∫ w, g w ∂(Q z)) μ := by
    have : IsFiniteKernel Q := hQ.isFiniteKernel
    refine Integrable.of_bound (hQ.continuous_integral g).aestronglyMeasurable
      (‖g‖ * (Q.bound).toReal) (ae_of_all _ fun z ↦ ?_)
    refine (norm_integral_le_of_norm_le_const (μ := Q z) (C := ‖g‖)
      (ae_of_all _ fun w ↦ g.norm_coe_le_norm w)).trans ?_
    rw [Measure.real_def]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono Q.bound_lt_top.ne (Kernel.measure_le_bound Q z Set.univ))
      (norm_nonneg g)
  have hQg_ae := (integral_eq_zero_iff_of_nonneg (fun z ↦ integral_nonneg hg_nn) hQg_int).mp hQ_eq
  have hQx0 : ∫ w, g w ∂(Q x) = 0 := Measure.support_subset_of_isClosed
    (isClosed_singleton.preimage (hQ.continuous_integral g)) hQg_ae hx
  have hg_Qx := (integral_eq_zero_iff_of_nonneg hg_nn (hQ.integrable g x)).mp hQx0
  have hpos_m : 0 < (Q x) {z : E | 0 < g z} := (Measure.mem_support_iff_forall y).mp hy _
    ((isOpen_Ioi.preimage g.continuous).mem_nhds (by simp [g, hφy]))
  exact hpos_m.ne' (measure_mono_null (fun _ hz ↦ ne_of_gt hz) (ae_iff.mp hg_Qx))

/-- Saturation of invariant support when leaves sit inside kernel supports. -/
theorem isSaturatedSet_support_of_kernel_support {E : Type*} [TopologicalSpace E]
    [CompletelyRegularSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {κ : ℝ≥0 → Kernel E E} {μ : Measure E} [IsFiniteMeasure μ] (leaf : E → Set E) (t : ℝ≥0)
    (hinv : IsKernelSemigroupInvariant κ μ) (hWF : IsWeakFellerKernel (κ t))
    (hleaf : ∀ x ∈ μ.support, leaf x ⊆ (κ t x).support) : IsSaturatedSet leaf μ.support :=
  fun x hx ↦ (hleaf x hx).trans (support_kernel_subset_support hWF (hinv t) hx)

/-- **Repaired Kliemann recurrence inclusion**: $\mu(R^c) = 0 \implies \mathrm{supp}\,\mu \subseteq
\overline{R}$. -/
theorem support_subset_closure_recurrent {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {R : Set E} (hR : μ Rᶜ = 0) : μ.support ⊆ closure R :=
  Measure.support_subset_of_isClosed isClosed_closure
    (measure_mono_null (compl_subset_compl.mpr subset_closure) hR)

/-- Specialization of `ProbabilityTheory.support_subset_closure_recurrent` to
`Dynamics.recurrentSet`. -/
theorem support_subset_closure_recurrentSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} (T : E → E) (hR : μ (Dynamics.recurrentSet T)ᶜ = 0) :
    μ.support ⊆ closure (Dynamics.recurrentSet T) := support_subset_closure_recurrent hR

end SaturatedSupportAndRecurrence

section DoobMeyerZeroAndFlowCocycle

private lemma martingale_inc_orthog {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) {s u v w : ℝ≥0} (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w)
    {C : ℝ} (hMs : ∀ᵐ ω ∂P, |M s ω| ≤ C) (hMu : ∀ᵐ ω ∂P, |M u ω| ≤ C)
    (hMv : ∀ᵐ ω ∂P, |M v ω| ≤ C) (hMw : ∀ᵐ ω ∂P, |M w ω| ≤ C) :
    ∫ ω, (M u ω - M s ω) * (M w ω - M v ω) ∂P = 0 := by
  let Δ₁ : Ω → ℝ := fun ω ↦ M u ω - M s ω
  have hΔ₁_m : StronglyMeasurable[ℱ v] Δ₁ := ((hM.stronglyAdapted u).mono (ℱ.mono huv)).sub
    ((hM.stronglyAdapted s).mono (ℱ.mono (hsu.trans huv)))
  have hint : ∀ {r : ℝ≥0}, (∀ᵐ ω ∂P, |M r ω| ≤ C) → Integrable (Δ₁ * M r) P := fun {r} hMr ↦ by
    refine Integrable.of_bound ((hΔ₁_m.mono (ℱ.le v)).mul
      ((hM.stronglyMeasurable r).mono (ℱ.le r))).aestronglyMeasurable
      (max (2 * C) 0 * max C 0) ?_
    filter_upwards [hMu, hMs, hMr] with ω h1 h2 h3
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (((abs_sub _ _).trans (by linarith)).trans (le_max_left _ _))
      (h3.trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  have hw := hint hMw; have hv := hint hMv
  have hce : ∫ ω, (Δ₁ * M w) ω ∂P = ∫ ω, (Δ₁ * M v) ω ∂P := by
    rw [← integral_condExp (ℱ.le v) (f := Δ₁ * M w),
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hΔ₁_m hw (hM.integrable w))]
    refine integral_congr_ae ?_
    filter_upwards [hM.condExp_ae_eq hvw] with ω hω; simp [Pi.mul_apply, hω]
  rw [show (fun ω ↦ (M u ω - M s ω) * (M w ω - M v ω)) = fun ω ↦ (Δ₁ * M w) ω - (Δ₁ * M v) ω from
    funext fun ω ↦ by simp [Δ₁, mul_sub], integral_sub hw hv, hce, sub_self]

/-- **Doob–Meyer zero-semimartingale $L^2$ bound**: if $M$ is a martingale with $M_0 = 0$ a.s. and
$M_s = -\int_0^s a_u\,\mathrm{d}u$ a.s. ($|a_u| \le K$), then $\mathbb{E}[M_t^2] = 0$. -/
theorem integral_sq_eq_zero_of_martingale_eq_neg_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M a : ℝ≥0 → Ω → ℝ} {K : ℝ} {t : ℝ≥0}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (ha_eq : ∀ s ≤ t, M s =ᵐ[P] fun ω ↦ -∫ u in (0 : ℝ)..(s : ℝ), a u.toNNReal ω)
    (ha_int : ∀ᵐ ω ∂P, IntervalIntegrable (fun u : ℝ ↦ a u.toNNReal ω) volume 0 (t : ℝ))
    (ha_bdd : ∀ s ≤ t, ∀ ω, |a s ω| ≤ K) : ∫ ω, M t ω ^ 2 ∂P = 0 := by
  by_cases hΩ : Nonempty Ω
  · have hK : 0 ≤ K := (abs_nonneg _).trans (ha_bdd 0 bot_le hΩ.some)
    have hbdd_M : ∀ s ≤ t, ∀ᵐ ω ∂P, |M s ω| ≤ K * (t : ℝ) := fun s hs ↦ by
      filter_upwards [ha_eq s hs] with ω hω
      rw [hω, abs_neg, ← Real.norm_eq_abs]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (s : ℝ))
        (C := K) (f := fun u : ℝ ↦ a u.toNNReal ω) fun u hu ↦ by
          rw [uIoc_of_le s.coe_nonneg] at hu
          exact (Real.norm_eq_abs _).trans_le
            (ha_bdd u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hs) ω)
      simp only [sub_zero, abs_of_nonneg s.coe_nonneg] at hn
      exact hn.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hK)
    have hsq_le : ∀ n : ℕ, 0 < n →
        ∫ ω, M t ω ^ 2 ∂P ≤ P.real Set.univ * (K * (t : ℝ)) ^ 2 / (n : ℝ) := by
      intro n hn
      let pt : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) / (n : ℝ) * (t : ℝ), by positivity⟩
      have hpt_mono : Monotone pt := fun j k hjk ↦ mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (Nat.cast_nonneg n)) t.coe_nonneg
      have hpt_le : ∀ k ≤ n, pt k ≤ t := fun k hk ↦ NNReal.coe_le_coe.mp (show
        (k : ℝ) / (n : ℝ) * (t : ℝ) ≤ (t : ℝ) from by
          simpa using mul_le_mul_of_nonneg_right
            ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk)) t.coe_nonneg)
      have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt])
      have hptn : pt n = t := Subtype.ext (show (n : ℝ) / (n : ℝ) * (t : ℝ) = (t : ℝ) by
        rw [div_self (Nat.cast_ne_zero.mpr hn.ne'), one_mul])
      let D : ℕ → Ω → ℝ := fun k ω ↦ M (pt (k + 1)) ω - M (pt k) ω
      have hD_bdd : ∀ k ∈ Finset.range n, ∀ᵐ ω ∂P, |D k ω| ≤ 2 * (K * (t : ℝ)) := fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        filter_upwards [hbdd_M (pt (k + 1)) (hpt_le _ hk_lt),
          hbdd_M (pt k) (hpt_le _ hk_lt.le)] with ω h1 h2; exact (abs_sub _ _).trans (by linarith)
      have hMt_sum : (fun ω ↦ M t ω ^ 2) =ᵐ[P]
          fun ω ↦ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, D k ω * D j ω := by
        filter_upwards [hM0] with ω hω0
        have htel := Finset.sum_range_sub (fun k ↦ M (pt k) ω) n
        rw [hptn, hpt0, hω0, Pi.zero_apply, sub_zero] at htel; rw [← htel, sq, Finset.sum_mul_sum]
      have hint_pair : ∀ k ∈ Finset.range n, ∀ j ∈ Finset.range n,
          Integrable (fun ω ↦ D k ω * D j ω) P := fun k hk j hj ↦ by
        refine Integrable.of_bound
          ((((hM.stronglyMeasurable _).mono (ℱ.le _)).sub
            ((hM.stronglyMeasurable _).mono (ℱ.le _))).mul
            (((hM.stronglyMeasurable _).mono (ℱ.le _)).sub
              ((hM.stronglyMeasurable _).mono (ℱ.le _)))).aestronglyMeasurable
          (max (2 * (K * (t : ℝ))) 0 * max (2 * (K * (t : ℝ))) 0) ?_
        filter_upwards [hD_bdd k hk, hD_bdd j hj] with ω h1 h2
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (h1.trans (le_max_left _ _)) (h2.trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)
      have horth : ∀ k ∈ Finset.range n, ∀ j ∈ Finset.range n, k ≠ j →
          ∫ ω, D k ω * D j ω ∂P = 0 := by
        intro k hk j hj hkj
        wlog hlt : k < j generalizing k j
        · simp_rw [mul_comm (D k _) (D j _)]
          exact this j hj k hk hkj.symm ((lt_or_gt_of_ne hkj).resolve_left hlt)
        exact martingale_inc_orthog hM (hpt_mono (Nat.le_succ k)) (hpt_mono hlt)
          (hpt_mono (Nat.le_succ j)) (hbdd_M _ (hpt_le _ (Finset.mem_range.mp hk).le))
          (hbdd_M _ (hpt_le _ (Finset.mem_range.mp hk)))
          (hbdd_M _ (hpt_le _ (Finset.mem_range.mp hj).le))
          (hbdd_M _ (hpt_le _ (Finset.mem_range.mp hj)))
      have hdiag_le : ∀ k ∈ Finset.range n,
          ∫ ω, D k ω * D k ω ∂P ≤ P.real Set.univ * (K * (t : ℝ) / (n : ℝ)) ^ 2 := fun k hk ↦ by
        have hk_le : pt k ≤ pt (k + 1) := hpt_mono (Nat.le_succ k)
        have h1 := hpt_le _ (Finset.mem_range.mp hk); have h0_k := hk_le.trans h1
        have hD_ae : ∀ᵐ ω ∂P, |D k ω| ≤ K * (t : ℝ) / (n : ℝ) := by
          filter_upwards [ha_eq (pt (k + 1)) h1, ha_eq (pt k) h0_k, ha_int] with ω hM1 hM0 hωi
          have hi0 := hωi.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr
            (Or.inl ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr h0_k⟩)))
          have hik := hωi.mono_set (uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr h0_k⟩))
            (Set.mem_uIcc.mpr (Or.inl ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr h1⟩)))
          have hsub : D k ω = -∫ u in (pt k : ℝ)..(pt (k + 1) : ℝ), a u.toNNReal ω := by
            dsimp only [D]
            rw [hM1, hM0, ← intervalIntegral.integral_add_adjacent_intervals hi0 hik]; ring
          rw [hsub, abs_neg, ← Real.norm_eq_abs]
          have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const (C := K)
            (a := (pt k : ℝ)) (b := (pt (k + 1) : ℝ)) (f := fun u : ℝ ↦ a u.toNNReal ω)
            fun u hu ↦ by
              rw [uIoc_of_le (NNReal.coe_le_coe.mpr hk_le)] at hu
              exact (Real.norm_eq_abs _).trans_le
                (ha_bdd u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans h1) ω)
          have hdiff : (pt (k + 1) : ℝ) - (pt k : ℝ) = (t : ℝ) / (n : ℝ) := by
            change ((k + 1 : ℕ) : ℝ) / (n : ℝ) * (t : ℝ) - (k : ℝ) / (n : ℝ) * (t : ℝ) =
              (t : ℝ) / (n : ℝ); push_cast; ring
          rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hk_le)), hdiff] at hnrm
          linarith [show K * ((t : ℝ) / (n : ℝ)) = K * (t : ℝ) / (n : ℝ) by ring]
        have hsq_ae : (fun ω ↦ D k ω * D k ω) ≤ᵐ[P] fun _ ↦ (K * (t : ℝ) / (n : ℝ)) ^ 2 := by
          filter_upwards [hD_ae] with ω hω
          rw [← sq]; exact sq_le_sq' (by linarith [abs_nonneg (D k ω), (abs_le.mp hω).1])
            (abs_le.mp hω).2
        simpa [smul_eq_mul, mul_comm] using
          integral_mono_ae (hint_pair k hk k hk) (integrable_const _) hsq_ae
      rw [integral_congr_ae hMt_sum,
        integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun j hj ↦ hint_pair k hk j hj]
      calc ∑ k ∈ Finset.range n, ∫ ω, ∑ j ∈ Finset.range n, D k ω * D j ω ∂P
        _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ ω, D k ω * D j ω ∂P :=
            Finset.sum_congr rfl fun k hk ↦ integral_finsetSum _ fun j hj ↦ hint_pair k hk j hj
        _ = ∑ k ∈ Finset.range n, ∫ ω, D k ω * D k ω ∂P := Finset.sum_congr rfl fun k hk ↦
            Finset.sum_eq_single k (fun j hj hne ↦ horth k hk j hj hne.symm)
              (fun hkn ↦ absurd hk hkn)
        _ ≤ ∑ _k ∈ Finset.range n, P.real Set.univ * (K * (t : ℝ) / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum hdiag_le
        _ = P.real Set.univ * (K * (t : ℝ)) ^ 2 / (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr hn.ne']
    have hlim : Tendsto (fun n : ℕ ↦ P.real Set.univ * (K * (t : ℝ)) ^ 2 / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := P.real Set.univ * (K * (t : ℝ)) ^ 2)).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ by
      simpa using hsq_le (n + 1) (Nat.succ_pos n)) (integral_nonneg fun _ ↦ sq_nonneg _)
  · exact integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ False.elim (hΩ ⟨ω⟩))

/-- **Doob–Meyer zero-semimartingale lemma (path vanishing)**: $M_t = 0$ a.s. and
$\int_0^t a_u\,\mathrm{d}u = 0$ a.s. -/
theorem ae_eq_zero_of_martingale_eq_neg_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M a : ℝ≥0 → Ω → ℝ} {K : ℝ} {t : ℝ≥0}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (ha_eq : ∀ s ≤ t, M s =ᵐ[P] fun ω ↦ -∫ u in (0 : ℝ)..(s : ℝ), a u.toNNReal ω)
    (ha_int : ∀ᵐ ω ∂P, IntervalIntegrable (fun u : ℝ ↦ a u.toNNReal ω) volume 0 (t : ℝ))
    (ha_bdd : ∀ s ≤ t, ∀ ω, |a s ω| ≤ K) :
    M t =ᵐ[P] 0 ∧ (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), a u.toNNReal ω) =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ M t ω ^ 2) P := by
    refine Integrable.of_bound
      (((hM.stronglyMeasurable t).mono (ℱ.le t)).pow 2).aestronglyMeasurable
      (max (K * (t : ℝ)) 0 ^ 2) ?_
    filter_upwards [ha_eq t le_rfl] with ω hω
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := K) (f := fun u : ℝ ↦ a u.toNNReal ω) fun u hu ↦ by
        rw [uIoc_of_le t.coe_nonneg] at hu
        exact (Real.norm_eq_abs _).trans_le
          (ha_bdd u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2) ω)
    rw [Real.norm_eq_abs, abs_pow, hω, abs_neg, ← Real.norm_eq_abs]
    simp only [sub_zero, abs_of_nonneg t.coe_nonneg] at hn
    exact pow_le_pow_left₀ (abs_nonneg _) (hn.trans (le_max_left _ _)) 2
  have hsq : (fun ω ↦ M t ω ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp
      (integral_sq_eq_zero_of_martingale_eq_neg_integral hM hM0 ha_eq ha_int ha_bdd)
  have hMt : M t =ᵐ[P] 0 := hsq.mono fun _ h ↦ sq_eq_zero_iff.mp h
  refine ⟨hMt, ?_⟩
  filter_upwards [hMt, ha_eq t le_rfl] with ω h1 h2
  rw [h2, Pi.zero_apply] at h1; exact neg_eq_zero.mp h1

/-- **Doob–Meyer zero-semimartingale lemma (drift vanishing at $t = 0$)**: under right
continuity of $s \mapsto a_s(\omega)$ at $0$, $a_0(\omega) = 0$ a.s. -/
theorem ae_eq_zero_at_zero_of_martingale_eq_neg_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M a : ℝ≥0 → Ω → ℝ} {K : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (ha_eq : ∀ s ≤ T, M s =ᵐ[P] fun ω ↦ -∫ u in (0 : ℝ)..(s : ℝ), a u.toNNReal ω)
    (ha_int : ∀ᵐ ω ∂P, IntervalIntegrable (fun u : ℝ ↦ a u.toNNReal ω) volume 0 (T : ℝ))
    (ha_bdd : ∀ s ≤ T, ∀ ω, |a s ω| ≤ K)
    (hrc : ∀ᵐ ω ∂P, ContinuousAt (fun s : ℝ≥0 ↦ a s ω) 0) : ∀ᵐ ω ∂P, a 0 ω = 0 := by
  let tseq : ℕ → ℝ≥0 := fun m ↦ min T (1 / (m + 1 : ℝ≥0))
  have htseq_le : ∀ m, tseq m ≤ T := fun m ↦ min_le_left _ _
  have htseq_zero : ∀ m, (fun ω ↦ ∫ u in (0 : ℝ)..(tseq m : ℝ), a u.toNNReal ω) =ᵐ[P] 0 :=
    fun m ↦ (ae_eq_zero_of_martingale_eq_neg_integral hM hM0
      (fun s hs ↦ ha_eq s (hs.trans (htseq_le m)))
      (ha_int.mono fun ω hω ↦ hω.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr
        (Or.inl ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (htseq_le m)⟩))))
      (fun s hs ↦ ha_bdd s (hs.trans (htseq_le m)))).2
  filter_upwards [ae_all_iff.mpr htseq_zero, ha_int, hrc] with ω hω_int hω_ii hω_rc
  by_contra ha0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hω_rc (|a 0 ω| / 2) (by positivity)
  have htend : Tendsto (fun m : ℕ ↦ (tseq m : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ (tseq m).coe_nonneg) fun m ↦ by
        have hm := NNReal.coe_le_coe.mpr (min_le_right T (1 / ((m : ℝ≥0) + 1)))
        push_cast at hm; exact hm
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  have hsub_ii := hω_ii.mono_set (uIcc_subset_uIcc_left
    (Set.mem_uIcc.mpr (Or.inl ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (htseq_le m)⟩)))
  have hclose : ∀ u ∈ Icc (0 : ℝ) (tseq m : ℝ), |a u.toNNReal ω - a 0 ω| < |a 0 ω| / 2 :=
    fun u hu ↦ hδ (by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal u hu.1,
      abs_of_nonneg hu.1]; exact hu.2.trans_lt hm)
  have htm : (0 : ℝ) < (tseq m : ℝ) := lt_min hT (div_pos one_pos (by positivity))
  have h_zero : ∫ u in (0 : ℝ)..(tseq m : ℝ), a u.toNNReal ω = 0 := hω_int m
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · have hbd : ∀ u ∈ Icc (0 : ℝ) (tseq m : ℝ), a u.toNNReal ω ≤ a 0 ω / 2 := fun u hu ↦ by
      have hc := abs_lt.mp (hclose u hu); rw [abs_of_neg hneg] at hc; linarith [hc.2]
    have hl := intervalIntegral.integral_mono_on (tseq m).coe_nonneg hsub_ii
      intervalIntegrable_const hbd
    rw [h_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl; nlinarith
  · have hbd : ∀ u ∈ Icc (0 : ℝ) (tseq m : ℝ), a 0 ω / 2 ≤ a u.toNNReal ω := fun u hu ↦ by
      have hc := abs_lt.mp (hclose u hu); rw [abs_of_pos hpos] at hc; linarith [hc.1]
    have hl := intervalIntegral.integral_mono_on (tseq m).coe_nonneg intervalIntegrable_const
      hsub_ii hbd
    rw [h_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl; nlinarith

/-- Weighted pushforward measure `(μ.withDensity (fun x ↦ ENNReal.ofReal (max (J x) 0))).map φ`.
-/
noncomputable def flowWeightedPushforward {E : Type*} [MeasurableSpace E]
    (φ : E → E) (J : E → ℝ) (μ : Measure E) : Measure E :=
  (μ.withDensity (fun x ↦ ENNReal.ofReal (max (J x) 0))).map φ

lemma flowWeightedPushforward_def {E : Type*} [MeasurableSpace E]
    (φ : E → E) (J : E → ℝ) (μ : Measure E) : flowWeightedPushforward φ J μ =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (max (J x) 0))).map φ := rfl

@[simp, grind =] lemma flowWeightedPushforward_apply {E : Type*} [MeasurableSpace E] {φ : E → E}
    (hφ : Measurable φ) (J : E → ℝ) (μ : Measure E) {s : Set E} (hs : MeasurableSet s) :
    flowWeightedPushforward φ J μ s = ∫⁻ x in φ ⁻¹' s, ENNReal.ofReal (max (J x) 0) ∂μ := by
  rw [flowWeightedPushforward_def, Measure.map_apply hφ hs, withDensity_apply _ (hφ hs)]

@[simp] theorem flowWeightedPushforward_id_one {E : Type*} [MeasurableSpace E] (μ : Measure E) :
    flowWeightedPushforward id (fun _ ↦ 1) μ = μ := by simp [flowWeightedPushforward_def]

/-- **Weighted flow pushforward cocycle law** for nonnegative measurable weights $J_1, J_2$. -/
theorem flowWeightedPushforward_comp {E : Type*} [MeasurableSpace E]
    {φ₁ φ₂ : E → E} {J₁ J₂ : E → ℝ} {μ : Measure E} (hφ₁ : Measurable φ₁)
    (hφ₂ : Measurable φ₂) (hJ₁m : Measurable J₁) (hJ₂m : Measurable J₂)
    (hJ₁ : ∀ x, 0 ≤ J₁ x) (hJ₂ : ∀ x, 0 ≤ J₂ x) :
    flowWeightedPushforward φ₂ J₂ (flowWeightedPushforward φ₁ J₁ μ) =
      flowWeightedPushforward (φ₂ ∘ φ₁) (fun x ↦ J₂ (φ₁ x) * J₁ x) μ := by
  ext s hs
  have hm₁ : Measurable (fun x ↦ ENNReal.ofReal (max (J₁ x) 0)) := by fun_prop
  have hm₂ : Measurable (fun y ↦ ENNReal.ofReal (max (J₂ y) 0)) := by fun_prop
  rw [flowWeightedPushforward_apply hφ₂ J₂ _ hs, flowWeightedPushforward_def,
    setLIntegral_map (hφ₂ hs) hm₂ hφ₁,
    show (fun x ↦ ENNReal.ofReal (max (J₂ (φ₁ x)) 0)) =
      (fun y ↦ ENNReal.ofReal (max (J₂ y) 0)) ∘ φ₁ from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul μ hm₁ (hm₂.comp hφ₁) (hφ₁ (hφ₂ hs)),
    flowWeightedPushforward_apply (hφ₂.comp hφ₁) _ μ hs]
  refine setLIntegral_congr_fun ((hφ₂.comp hφ₁) hs) fun x _ ↦ ?_
  simp only [Pi.mul_apply, Function.comp_apply, max_eq_left (hJ₁ x), max_eq_left (hJ₂ (φ₁ x)),
    max_eq_left (mul_nonneg (hJ₂ (φ₁ x)) (hJ₁ x)), mul_comm (ENNReal.ofReal (J₁ x)),
    ENNReal.ofReal_mul (hJ₂ (φ₁ x))]

/-- **Random flow weighted pushforward cocycle theorem**: if a random flow
$\varphi : \mathbb{R}_{\ge 0} \to \Omega \to E \to E$ satisfies the skew-product cocycle law
$\varphi_{s+t}(\omega) = \varphi_s(\theta_t \omega) \circ \varphi_t(\omega)$ and nonnegative
measurable weights satisfy the multiplicative cocycle
$J_{s+t}(\omega, x) = J_s(\theta_t \omega, \varphi_t(\omega, x))\,J_t(\omega, x)$, then
`flowWeightedPushforward` composes as a cocycle on measures. -/
theorem flowWeightedPushforward_cocycle {Ω E : Type*} [MeasurableSpace E]
    (φ : ℝ≥0 → Ω → E → E) (θ : ℝ≥0 → Ω → Ω) (J : ℝ≥0 → Ω → E → ℝ) (μ : Measure E)
    (hφ_meas : ∀ t ω, Measurable (φ t ω)) (hJ_meas : ∀ t ω, Measurable (J t ω))
    (hJ_nonneg : ∀ t ω x, 0 ≤ J t ω x)
    (hφ_cocycle : ∀ s t ω, φ (s + t) ω = φ s (θ t ω) ∘ φ t ω)
    (hJ_cocycle : ∀ s t ω x, J (s + t) ω x = J s (θ t ω) (φ t ω x) * J t ω x)
    (s t : ℝ≥0) (ω : Ω) :
    flowWeightedPushforward (φ (s + t) ω) (J (s + t) ω) μ =
      flowWeightedPushforward (φ s (θ t ω)) (J s (θ t ω))
        (flowWeightedPushforward (φ t ω) (J t ω) μ) := by
  rw [flowWeightedPushforward_comp (hφ_meas t ω) (hφ_meas s (θ t ω))
    (hJ_meas t ω) (hJ_meas s (θ t ω)) (hJ_nonneg t ω) (hJ_nonneg s (θ t ω)),
    hφ_cocycle s t ω]
  congr 1
  exact funext fun x ↦ hJ_cocycle s t ω x

end DoobMeyerZeroAndFlowCocycle

section NontrivialWitnesses

private noncomputable def smoothRealSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f}
  add_mem' {f g} hf hg := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ f x + g x)
    exact hf.add hg
  zero_mem' := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ ↦ (0 : ℝ))
    exact contDiff_const
  smul_mem' c f hf := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ c * f x)
    exact contDiff_const.mul hf

private lemma mem_smoothRealSubmodule_iff {f : ℝ → ℝ} :
    f ∈ smoothRealSubmodule ↔ ContDiff ℝ (⊤ : ℕ∞) f := Iff.rfl

private noncomputable def realSmoothDerivOp : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
  LinearMap.ofIsCompl smoothRealSubmodule.exists_isCompl.choose_spec
    { toFun := fun f x ↦ deriv f.1 x
      map_add' := fun f g ↦ funext fun x ↦ by
        have hf : ContDiff ℝ (⊤ : ℕ∞) f.1 := mem_smoothRealSubmodule_iff.mp f.2
        have hg : ContDiff ℝ (⊤ : ℕ∞) g.1 := mem_smoothRealSubmodule_iff.mp g.2
        exact deriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
      map_smul' := fun c f ↦ funext fun x ↦ by
        have hf : ContDiff ℝ (⊤ : ℕ∞) f.1 := mem_smoothRealSubmodule_iff.mp f.2
        exact deriv_const_mul c (hf.differentiable (by simp) x) } 0

private lemma realSmoothDerivOp_eq {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    realSmoothDerivOp f = deriv f :=
  LinearMap.ofIsCompl_apply_left _ (⟨f, mem_smoothRealSubmodule_iff.mpr hf⟩ : smoothRealSubmodule)

private lemma isLeibnizDerivationOn_realSmoothDerivOp :
    IsLeibnizDerivationOn {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f} realSmoothDerivOp :=
  ⟨fun f g hf hg ↦ by
    have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf; have hg' : ContDiff ℝ (⊤ : ℕ∞) g := hg
    rw [realSmoothDerivOp_eq hf', realSmoothDerivOp_eq hg',
      show f * g = fun x ↦ f x * g x from rfl, realSmoothDerivOp_eq (hf'.mul hg')]
    ext x; simp only [Pi.add_apply, Pi.mul_apply]
    rw [deriv_fun_mul (hf'.differentiable (by simp) x) (hg'.differentiable (by simp) x)]; ring,
    fun c ↦ by rw [realSmoothDerivOp_eq (f := fun _ ↦ c) contDiff_const]; ext x; simp⟩

/-- Non-vanishing carré du champ witness on `[Nontrivial ℝ]`. -/
theorem exists_bilinearCarreDuChamp_stratonovichDriftOperator_pos_real :
    ∃ (V : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (X : Fin 1 → (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ))
      (𝒜 : Set (ℝ → ℝ)) (f : ℝ → ℝ) (x : ℝ),
      IsLeibnizDerivationOn 𝒜 V ∧ (∀ i, IsLeibnizDerivationOn 𝒜 (X i)) ∧
        f ∈ 𝒜 ∧ (∀ i, X i f ∈ 𝒜) ∧
        0 < bilinearCarreDuChamp (stratonovichDriftOperator V X) f f x := by
  have hsin : ContDiff ℝ (⊤ : ℕ∞) Real.sin := Real.contDiff_sin
  have hcos : realSmoothDerivOp Real.sin ∈ {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f} := by
    rw [realSmoothDerivOp_eq hsin]; simpa [Real.deriv_sin] using Real.contDiff_cos
  refine ⟨realSmoothDerivOp, fun _ ↦ realSmoothDerivOp, {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f},
    Real.sin, 0, isLeibnizDerivationOn_realSmoothDerivOp,
    fun _ ↦ isLeibnizDerivationOn_realSmoothDerivOp, hsin, fun _ ↦ hcos, ?_⟩
  rw [bilinearCarreDuChamp_stratonovichDriftOperator_self isLeibnizDerivationOn_realSmoothDerivOp
    (fun _ ↦ isLeibnizDerivationOn_realSmoothDerivOp) hsin (fun _ ↦ hcos) 0]
  simp [realSmoothDerivOp_eq hsin]

private noncomputable def smoothCircleSubmodule : Submodule ℝ (AddCircle (1 : ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))}
  add_mem' {f g} hf hg := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)) + g (t : AddCircle (1 : ℝ)))
    exact hf.add hg
  zero_mem' := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ ↦ (0 : ℝ))
    exact contDiff_const
  smul_mem' c f hf := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ c * f (t : AddCircle (1 : ℝ)))
    exact contDiff_const.mul hf

private lemma mem_smoothCircleSubmodule_iff {f : AddCircle (1 : ℝ) → ℝ} :
    f ∈ smoothCircleSubmodule ↔
      ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)) := Iff.rfl

private noncomputable def circleDeriv (f : AddCircle (1 : ℝ) → ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  deriv (fun t : ℝ ↦ f (x + (t : AddCircle (1 : ℝ)))) 0

private lemma circleDeriv_coe (f : AddCircle (1 : ℝ) → ℝ) (s : ℝ) :
    circleDeriv f (s : AddCircle (1 : ℝ)) = deriv (fun u : ℝ ↦ f (u : AddCircle (1 : ℝ))) s := by
  have heq : (fun t : ℝ ↦ f ((s : AddCircle (1 : ℝ)) + (t : AddCircle (1 : ℝ)))) =
      fun t : ℝ ↦ (fun u : ℝ ↦ f (u : AddCircle (1 : ℝ))) (s + t) :=
    funext fun t ↦ by rw [← AddCircle.coe_add]
  simpa [circleDeriv, heq] using deriv_comp_const_add (fun u : ℝ ↦ f (u : AddCircle (1 : ℝ))) s 0

private noncomputable def circleSmoothDerivOp :
    (AddCircle (1 : ℝ) → ℝ) →ₗ[ℝ] (AddCircle (1 : ℝ) → ℝ) :=
  LinearMap.ofIsCompl smoothCircleSubmodule.exists_isCompl.choose_spec
    { toFun := fun f x ↦ circleDeriv f.1 x
      map_add' := fun f g ↦ funext fun x ↦ by
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
        have hf : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f.1 (t : AddCircle (1 : ℝ)) :=
          mem_smoothCircleSubmodule_iff.mp f.2
        have hg : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ g.1 (t : AddCircle (1 : ℝ)) :=
          mem_smoothCircleSubmodule_iff.mp g.2
        simpa [circleDeriv_coe] using deriv_fun_add
          (hf.differentiable (by simp) s) (hg.differentiable (by simp) s)
      map_smul' := fun c f ↦ funext fun x ↦ by
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
        have hf : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f.1 (t : AddCircle (1 : ℝ)) :=
          mem_smoothCircleSubmodule_iff.mp f.2
        simp [circleDeriv_coe, deriv_const_mul c (hf.differentiable (by simp) s)] } 0

private lemma circleSmoothDerivOp_eq {f : AddCircle (1 : ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))) :
    circleSmoothDerivOp f = circleDeriv f :=
  LinearMap.ofIsCompl_apply_left _
    (⟨f, mem_smoothCircleSubmodule_iff.mpr hf⟩ : smoothCircleSubmodule)

private lemma smoothCircle_deriv_mem {f : AddCircle (1 : ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))) :
    ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ circleSmoothDerivOp f (t : AddCircle (1 : ℝ)) := by
  rw [show (fun t : ℝ ↦ circleSmoothDerivOp f (t : AddCircle (1 : ℝ))) =
    deriv (fun u : ℝ ↦ f (u : AddCircle (1 : ℝ))) from
      funext fun t ↦ by rw [circleSmoothDerivOp_eq hf, circleDeriv_coe]]
  exact (contDiff_infty_iff_deriv.mp hf).2

private lemma isLeibnizDerivationOn_circleSmoothDerivOp :
    IsLeibnizDerivationOn {f : AddCircle (1 : ℝ) → ℝ |
      ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))} circleSmoothDerivOp :=
  ⟨fun f g hf hg ↦ by
    have hf' : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)) := hf
    have hg' : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ g (t : AddCircle (1 : ℝ)) := hg
    ext x; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hfg : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ (f * g) (t : AddCircle (1 : ℝ)) := hf'.mul hg'
    simp only [circleSmoothDerivOp_eq hf', circleSmoothDerivOp_eq hg', circleSmoothDerivOp_eq hfg,
      Pi.add_apply, Pi.mul_apply, circleDeriv_coe]
    rw [deriv_fun_mul (hf'.differentiable (by simp) s) (hg'.differentiable (by simp) s)]; ring,
    fun c ↦ by
      ext x; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      simp [circleSmoothDerivOp_eq (f := fun _ ↦ c) contDiff_const, circleDeriv_coe]⟩

private lemma isInfinitesimallyInvariant_circle_haar :
    IsInfinitesimallyInvariant
      (stratonovichDriftOperator circleSmoothDerivOp (fun _ : Fin 1 ↦ circleSmoothDerivOp))
      {f : AddCircle (1 : ℝ) → ℝ | ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))}
      AddCircle.haarAddCircle := by
  intro f hf
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)) := hf
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hf' := smoothCircle_deriv_mem hf_cd; have hf'' := smoothCircle_deriv_mem hf'
  have hcont_L : Continuous (stratonovichDriftOperator circleSmoothDerivOp
      (fun _ : Fin 1 ↦ circleSmoothDerivOp) f) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
      rw [show stratonovichDriftOperator circleSmoothDerivOp
          (fun _ : Fin 1 ↦ circleSmoothDerivOp) f ∘ QuotientAddGroup.mk = fun t : ℝ ↦
          circleSmoothDerivOp f (t : AddCircle (1 : ℝ)) +
            (1 / 2 : ℝ) * circleSmoothDerivOp (circleSmoothDerivOp f) (t : AddCircle (1 : ℝ)) from
        funext fun t ↦ by simp [stratonovichDriftOperator_apply]]
      exact hf'.continuous.add (continuous_const.mul hf''.continuous)
  refine ⟨hcont_L.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  rw [← hvol, ← AddCircle.intervalIntegral_preimage 1 0]
  let F : ℝ → ℝ := fun t ↦ f (t : AddCircle (1 : ℝ)) +
    (1 / 2 : ℝ) * circleSmoothDerivOp f (t : AddCircle (1 : ℝ))
  have hF_d : ∀ s : ℝ, HasDerivAt F (stratonovichDriftOperator circleSmoothDerivOp
      (fun _ : Fin 1 ↦ circleSmoothDerivOp) f (s : AddCircle (1 : ℝ))) s := fun s ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)))
        (circleSmoothDerivOp f (s : AddCircle (1 : ℝ))) s := by
      rw [circleSmoothDerivOp_eq hf_cd, circleDeriv_coe]
      exact (hf_cd.differentiable (by simp) s).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ ↦ circleSmoothDerivOp f (t : AddCircle (1 : ℝ)))
        (circleSmoothDerivOp (circleSmoothDerivOp f) (s : AddCircle (1 : ℝ))) s := by
      rw [circleSmoothDerivOp_eq hf', circleDeriv_coe]
      exact (hf'.differentiable (by simp) s).hasDerivAt
    simpa [F, stratonovichDriftOperator_apply] using hd1.fun_add (hd2.const_mul (1 / 2 : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_d s)
    ((hcont_L.comp (QuotientAddGroup.isQuotientMap_mk _).continuous).intervalIntegrable 0 (0 + 1)),
    zero_add]
  have hper : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  simp [F, hper]

/-- **Drift vs harmonic separation on `AddCircle (1 : ℝ)`**: smooth derivations on
`AddCircle (1 : ℝ)` force every smooth harmonic observable to satisfy $X_0 f \equiv 0$, whereas
$\theta \mapsto \cos(2\pi\theta)$ is non-harmonic and separates drift from diffusion. -/
theorem exists_harmonic_drift_diff_separation_addCircle :
    ∃ (V : (AddCircle (1 : ℝ) → ℝ) →ₗ[ℝ] (AddCircle (1 : ℝ) → ℝ))
      (X : Fin 1 → (AddCircle (1 : ℝ) → ℝ) →ₗ[ℝ] (AddCircle (1 : ℝ) → ℝ))
      (𝒜 : Set (AddCircle (1 : ℝ) → ℝ)) (g : AddCircle (1 : ℝ) → ℝ),
      IsLeibnizDerivationOn 𝒜 V ∧ (∀ i, IsLeibnizDerivationOn 𝒜 (X i)) ∧ g ∈ 𝒜 ∧
      (∀ f ∈ 𝒜, stratonovichDriftOperator V X f = 0 → ∀ x, X 0 f x = 0) ∧
      stratonovichDriftOperator V X g 0 ≠ 0 ∧
      X 0 g ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 ∧
      bilinearCarreDuChamp (stratonovichDriftOperator V Fin.elim0) g g 0 = 0 ∧
      0 < bilinearCarreDuChamp (stratonovichDriftOperator V X) g g
        ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  let 𝒜 : Set (AddCircle (1 : ℝ) → ℝ) :=
    {f | ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))}
  let g : AddCircle (1 : ℝ) → ℝ := fun x ↦ (_root_.fourier (T := (1 : ℝ)) 1 x).re
  have hg_coe : ∀ t : ℝ, g (t : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * t) := fun t ↦ by
    simp only [g, _root_.fourier_coe_apply, Int.cast_one, mul_one, Complex.ofReal_one, div_one]
    rw [show (2 : ℂ) * Real.pi * Complex.I * (t : ℝ) = ↑(2 * Real.pi * t) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hg_mem : g ∈ 𝒜 := by
    change ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ g (t : AddCircle (1 : ℝ))
    simp_rw [hg_coe]; exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hDg_coe : ∀ t : ℝ, circleSmoothDerivOp g (t : AddCircle (1 : ℝ)) =
      -2 * Real.pi * Real.sin (2 * Real.pi * t) := fun t ↦ by
    rw [circleSmoothDerivOp_eq hg_mem, circleDeriv_coe]; simp_rw [hg_coe]
    exact (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t (((hasDerivAt_id t).const_mul
      (2 * Real.pi)).congr_deriv (mul_one _))).congr_deriv (by ring)).deriv
  have hD2g_coe : ∀ t : ℝ, circleSmoothDerivOp (circleSmoothDerivOp g) (t : AddCircle (1 : ℝ)) =
      -4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * t) := fun t ↦ by
    rw [circleSmoothDerivOp_eq (smoothCircle_deriv_mem hg_mem), circleDeriv_coe]
    simp_rw [hDg_coe]
    exact ((((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t (((hasDerivAt_id t).const_mul
      (2 * Real.pi)).congr_deriv (mul_one _))).const_mul (-2 * Real.pi)).congr_deriv
        (by ring)).deriv
  refine ⟨circleSmoothDerivOp, fun _ ↦ circleSmoothDerivOp, 𝒜, g,
    isLeibnizDerivationOn_circleSmoothDerivOp, fun _ ↦ isLeibnizDerivationOn_circleSmoothDerivOp,
    hg_mem, fun f hf hLf x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hf_cd : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)) := hf
    have hsupp : (AddCircle.haarAddCircle (T := (1 : ℝ))).support = Set.univ :=
      Measure.support_eq_univ
    exact eq_zero_on_support_of_isInfinitesimallyInvariant
      isLeibnizDerivationOn_circleSmoothDerivOp (fun _ ↦ isLeibnizDerivationOn_circleSmoothDerivOp)
      hf_cd (fun _ ↦ smoothCircle_deriv_mem hf_cd) isInfinitesimallyInvariant_circle_haar
      (hf_cd.pow 2) hLf (fun _ ↦ (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
        (smoothCircle_deriv_mem hf_cd).continuous) x (by rw [hsupp]; exact mem_univ x) 0
  · change stratonovichDriftOperator circleSmoothDerivOp (fun _ : Fin 1 ↦ circleSmoothDerivOp)
      g ((0 : ℝ) : AddCircle (1 : ℝ)) ≠ 0
    rw [stratonovichDriftOperator_apply, Fin.sum_univ_one, hDg_coe 0, hD2g_coe 0]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  · rw [hDg_coe (1 / 4), show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]; nlinarith [Real.pi_pos]
  · rw [bilinearCarreDuChamp_stratonovichDriftOperator_self (X := Fin.elim0)
      isLeibnizDerivationOn_circleSmoothDerivOp (fun i ↦ Fin.elim0 i) hg_mem
      (fun i ↦ Fin.elim0 i) 0]; simp
  · rw [bilinearCarreDuChamp_stratonovichDriftOperator_self
      isLeibnizDerivationOn_circleSmoothDerivOp (fun _ ↦ isLeibnizDerivationOn_circleSmoothDerivOp)
      hg_mem (fun _ ↦ smoothCircle_deriv_mem hg_mem) ((1 / 4 : ℝ) : AddCircle (1 : ℝ)),
      Fin.sum_univ_one, hDg_coe (1 / 4), show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]; positivity

/-- Circle-doubling map $T(x) = 2 \cdot x$ on `AddCircle (1 : ℝ)`. -/
def doublingCircle (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) := 2 • x

lemma doublingCircle_def : doublingCircle = fun x : AddCircle (1 : ℝ) ↦ 2 • x := rfl

@[simp, grind =] lemma doublingCircle_apply (x : AddCircle (1 : ℝ)) :
    doublingCircle x = 2 • x := rfl

/-- **Non-closed recurrent-set witness on `[Nontrivial (AddCircle (1 : ℝ))]`**: for `doublingCircle`
under `AddCircle.haarAddCircle`, $\mathrm{supp}\,\mu = \mathrm{univ}$ and
$\mu(\mathrm{Rec}(T)^c) = 0$, yet $\frac{1}{4} \notin \mathrm{Rec}(T)$. -/
theorem not_support_subset_recurrentSet_haarAddCircle :
    Nontrivial (AddCircle (1 : ℝ)) ∧
    (AddCircle.haarAddCircle (T := (1 : ℝ))).support = Set.univ ∧
    AddCircle.haarAddCircle (T := (1 : ℝ)) (Dynamics.recurrentSet doublingCircle)ᶜ = 0 ∧
    ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∉ Dynamics.recurrentSet doublingCircle ∧
    ¬ ((AddCircle.haarAddCircle (T := (1 : ℝ))).support ⊆
        Dynamics.recurrentSet doublingCircle) := by
  have hne : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    simp only [zsmul_eq_mul, mul_one] at hn
    have h4 : (4 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * (n : ℝ) = 1)
    omega
  have hsupp : (AddCircle.haarAddCircle (T := (1 : ℝ))).support = Set.univ :=
    Measure.support_eq_univ
  have hfull : AddCircle.haarAddCircle (T := (1 : ℝ)) (Dynamics.recurrentSet doublingCircle)ᶜ =
      0 := by
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    have hae := (AddCircle.ergodic_nsmul (T := (1 : ℝ)) (n := 2)
      (by decide)).toMeasurePreserving.conservative.ae_frequently_mem_of_mem_nhds
    have hae' : ∀ᵐ x ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
        x ∈ Dynamics.recurrentSet doublingCircle := by
      rw [← hvol]
      exact hae.mono fun x hx ↦ Dynamics.mem_recurrentSet_iff.mpr
        (Dynamics.isRecurrentPt_iff_frequently.mpr fun U hU ↦ by
          simpa [doublingCircle_def] using hx U hU)
    exact ae_iff.mp hae'
  have hnot_rec : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∉ Dynamics.recurrentSet doublingCircle := by
    intro hrec; rw [Dynamics.mem_recurrentSet_iff, Dynamics.isRecurrentPt_iff_isOpen] at hrec
    obtain ⟨n, hn2, hn_mem⟩ :=
      hrec ({0}ᶜ : Set (AddCircle (1 : ℝ))) isClosed_singleton.isOpen_compl hne 2
    have h2 : doublingCircle^[2] ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      change 2 • (2 • ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) = 0
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul]; norm_num [AddCircle.coe_period]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    rw [Function.iterate_add_apply, h2] at hn_mem
    have hk : ∀ m, doublingCircle^[m] (0 : AddCircle (1 : ℝ)) = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [doublingCircle]
    exact hn_mem (hk k)
  exact ⟨⟨⟨((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0, hne⟩⟩, hsupp, hfull, hnot_rec,
    fun hsub ↦ hnot_rec (hsub (by rw [hsupp]; exact mem_univ _))⟩

end NontrivialWitnesses

end ProbabilityTheory
