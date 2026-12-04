module

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Stationary Markov-Kernel Autocorrelation, Path-Law Covariance, and Spectral Representation

Lag-$\ell$ stationary autocovariance and normalized autocorrelation for discrete-time Markov
kernels, exact two-time path-law covariance identities under `TauCeti.Probability.markovChainLaw`,
orthonormal eigenfamily spectral expansions in real inner product spaces and $L^2(\pi)$,
finite-state reversible spectral autocorrelation formulas and bounds via
`Matrix.secondEigenvalueAbs`, and concrete non-vacuity and sharpness witnesses.

## Main declarations

* **Stationary lag-$\ell$ autocovariance and autocorrelation**:
  `ProbabilityTheory.kernelAutocov`, `ProbabilityTheory.kernelAutocov_zero`,
  `ProbabilityTheory.kernelAutocov_const`, `ProbabilityTheory.kernelAutocov_const_mul`,
  `ProbabilityTheory.inner_pow_markovOp_eq_kernelAutocov`,
  `ProbabilityTheory.inner_pow_markovOp_toLp_eq_kernelAutocov`,
  `ProbabilityTheory.kernelAutocorr`, `ProbabilityTheory.kernelAutocorr_zero`,
  `ProbabilityTheory.kernelAutocorr_add_const`, `ProbabilityTheory.kernelAutocorr_const_mul`,
  `ProbabilityTheory.abs_kernelAutocorr_le_one`.
* **Two-time path-law representation**:
  `ProbabilityTheory.map_pair_zero_markovChainLaw_eq_compProd`,
  `ProbabilityTheory.integral_mul_markovChainLaw_eq_kernelAutocov`.
* **Orthonormal eigenfamily spectral expansions**:
  `ProbabilityTheory.inner_pow_eq_sum_sq_mul_pow_of_orthonormal`,
  `ProbabilityTheory.abs_sum_sq_mul_pow_div_le_pow`,
  `ProbabilityTheory.abs_inner_pow_div_norm_sq_le_pow_of_orthonormal`,
  `ProbabilityTheory.kernelAutocov_eq_sum_sq_mul_pow_of_orthonormal`,
  `ProbabilityTheory.kernelAutocorr_eq_sum_sq_mul_pow_div_of_orthonormal`,
  `ProbabilityTheory.abs_kernelAutocorr_le_pow_of_orthonormal`.
* **Finite-state reversible spectral autocorrelation**:
  `ProbabilityTheory.l2Inner_pow_mulVec_eq_sum_meanZeroEigenvalues`,
  `ProbabilityTheory.abs_l2Inner_pow_mulVec_div_le_secondEigenvalueAbs_pow`,
  `ProbabilityTheory.kernelAutocov_toKernel_eq_l2Inner`,
  `ProbabilityTheory.abs_kernelAutocorr_toKernel_le_secondEigenvalueAbs_pow`.
* **Non-vacuity and sharpness witnesses**:
  `ProbabilityTheory.flipChainFinTwo_autocorr_witness`,
  `ProbabilityTheory.not_exists_real_spectral_autocov_directed_cycle_fin3`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Stationary Lag-$\ell$ Autocovariance, Autocorrelation, and Path-Law Bridge -/

section Autocorrelation

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Lag-$\ell$ uncentered stationary autocovariance of $g$ under a transition kernel $\kappa$ and
reference measure $\pi$: $\int_\Theta g(x)\,(P_\kappa^\ell g)(x)\,\mathrm{d}\pi(x)$. -/
def kernelAutocov (κ : Kernel Θ Θ) (π : Measure Θ) (g : Θ → ℝ) (ℓ : ℕ) : ℝ :=
  ∫ x, g x * markovOpFun (κ ^ ℓ) g x ∂π

/-- Definitional unfolding of `ProbabilityTheory.kernelAutocov`. -/
theorem kernelAutocov_def (κ : Kernel Θ Θ) (π : Measure Θ) (g : Θ → ℝ) (ℓ : ℕ) :
    kernelAutocov κ π g ℓ = ∫ x, g x * markovOpFun (κ ^ ℓ) g x ∂π := by rfl

/-- Pointwise integral evaluation of `ProbabilityTheory.kernelAutocov`. -/
@[simp, grind =]
theorem kernelAutocov_apply (κ : Kernel Θ Θ) (π : Measure Θ) (g : Θ → ℝ) (ℓ : ℕ) :
    kernelAutocov κ π g ℓ = ∫ x, g x * markovOpFun (κ ^ ℓ) g x ∂π := by rfl

/-- At lag $0$, `ProbabilityTheory.kernelAutocov` reduces to the second moment
$\int_\Theta g(x)^2\,\mathrm{d}\pi(x)$ for measurable $g$. -/
theorem kernelAutocov_zero (κ : Kernel Θ Θ) (π : Measure Θ) {g : Θ → ℝ} (hg : Measurable g) :
    kernelAutocov κ π g 0 = ∫ x, g x ^ 2 ∂π := by
  simp only [kernelAutocov_apply, pow_zero, Kernel.one_def, markovOpFun_def, Kernel.id_apply,
    integral_dirac' _ _ hg.stronglyMeasurable, sq]

/-- For a constant observable $c$ under a Markov kernel $\kappa$ and probability measure $\pi$,
`ProbabilityTheory.kernelAutocov` equals $c^2$ at every lag $\ell$. -/
theorem kernelAutocov_const (κ : Kernel Θ Θ) [IsMarkovKernel κ] (π : Measure Θ)
    [IsProbabilityMeasure π] (c : ℝ) (ℓ : ℕ) :
    kernelAutocov κ π (fun _ ↦ c) ℓ = c ^ 2 := by
  simp only [kernelAutocov_apply, markovOpFun_const, integral_const, probReal_univ, one_smul, sq]

/-- Scaling $g$ by a real constant $a$ scales `ProbabilityTheory.kernelAutocov` by $a^2$. -/
theorem kernelAutocov_const_mul (κ : Kernel Θ Θ) (π : Measure Θ) (a : ℝ) (g : Θ → ℝ) (ℓ : ℕ) :
    kernelAutocov κ π (fun x ↦ a * g x) ℓ = a ^ 2 * kernelAutocov κ π g ℓ := by
  simp only [kernelAutocov_apply, markovOpFun_def, integral_const_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- Identification of `ProbabilityTheory.kernelAutocov` with the $L^2(\pi)$ inner product
$\langle P_\kappa^\ell g, g \rangle_{L^2(\pi)}$. -/
theorem inner_pow_markovOp_eq_kernelAutocov (κ : Kernel Θ Θ) [IsMarkovKernel κ]
    {π : Measure Θ} [IsProbabilityMeasure π] (hinv : κ.Invariant π) (g : Lp ℝ 2 π) (ℓ : ℕ) :
    ⟪((markovOp κ hinv) ^ ℓ) g, g⟫ = kernelAutocov κ π g ℓ := by
  rw [L2.inner_def, kernelAutocov_apply]
  refine integral_congr_ae ((markovOp_pow_coeFn hinv ℓ g).mono fun x hx ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hx, markovOpFun_def, mul_comm]

/-- Identification of `ProbabilityTheory.kernelAutocov` with the $L^2(\pi)$ inner product for any
square-integrable observable $g \in L^2(\pi)$. -/
theorem inner_pow_markovOp_toLp_eq_kernelAutocov (κ : Kernel Θ Θ) [IsMarkovKernel κ]
    {π : Measure Θ} [IsProbabilityMeasure π] (hinv : κ.Invariant π) {g : Θ → ℝ}
    (hg : MemLp g 2 π) (ℓ : ℕ) :
    ⟪((markovOp κ hinv) ^ ℓ) (hg.toLp g), hg.toLp g⟫ = kernelAutocov κ π g ℓ := by
  rw [inner_pow_markovOp_eq_kernelAutocov]
  have hpow_inv : (κ ^ ℓ).Invariant π := hinv.pow ℓ
  have hae_comp : (fun x ↦ markovOpFun (κ ^ ℓ) (hg.toLp g) x) =ᵐ[π]
      fun x ↦ markovOpFun (κ ^ ℓ) g x :=
    (Measure.ae_ae_of_ae_comp (by rw [hpow_inv.def]; exact hg.coeFn_toLp)).mono fun _ hx ↦
      integral_congr_ae hx
  refine integral_congr_ae (hg.coeFn_toLp.mp (hae_comp.mono fun x h1 h2 ↦ ?_))
  dsimp only at h1 ⊢
  rw [h1, h2]

/-- Lag-$\ell$ normalized autocorrelation of $g$ under a transition kernel $\kappa$ and reference
measure $\pi$:
$\mathrm{Cov}_\pi(g(X_0), g(X_\ell)) / \mathrm{Var}_\pi(g(X_0))$. -/
def kernelAutocorr (κ : Kernel Θ Θ) (π : Measure Θ) (g : Θ → ℝ) (ℓ : ℕ) : ℝ :=
  kernelAutocov κ π (fun x ↦ g x - ∫ y, g y ∂π) ℓ / ∫ x, (g x - ∫ y, g y ∂π) ^ 2 ∂π

/-- Definitional unfolding of `ProbabilityTheory.kernelAutocorr`. -/
theorem kernelAutocorr_def (κ : Kernel Θ Θ) (π : Measure Θ) (g : Θ → ℝ) (ℓ : ℕ) :
    kernelAutocorr κ π g ℓ =
      kernelAutocov κ π (fun x ↦ g x - ∫ y, g y ∂π) ℓ /
        ∫ x, (g x - ∫ y, g y ∂π) ^ 2 ∂π := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.kernelAutocorr`. -/
@[simp, grind =]
theorem kernelAutocorr_apply (κ : Kernel Θ Θ) (π : Measure Θ) (g : Θ → ℝ) (ℓ : ℕ) :
    kernelAutocorr κ π g ℓ =
      kernelAutocov κ π (fun x ↦ g x - ∫ y, g y ∂π) ℓ /
        ∫ x, (g x - ∫ y, g y ∂π) ^ 2 ∂π := by rfl

/-- At lag $0$, `ProbabilityTheory.kernelAutocorr` equals $1$ whenever the centered observable has
nonzero second moment. -/
theorem kernelAutocorr_zero (κ : Kernel Θ Θ) (π : Measure Θ) {g : Θ → ℝ} (hg : Measurable g)
    (hvar : ∫ x, (g x - ∫ y, g y ∂π) ^ 2 ∂π ≠ 0) :
    kernelAutocorr κ π g 0 = 1 := by
  rw [kernelAutocorr_apply, kernelAutocov_zero κ π (hg.sub_const _), div_self hvar]

/-- Shifting an integrable observable $g$ by an additive constant $c$ under a probability measure
$\pi$ leaves `ProbabilityTheory.kernelAutocorr` invariant. -/
theorem kernelAutocorr_add_const (κ : Kernel Θ Θ) (π : Measure Θ) [IsProbabilityMeasure π]
    {g : Θ → ℝ} (hg : Integrable g π) (c : ℝ) (ℓ : ℕ) :
    kernelAutocorr κ π (fun x ↦ g x + c) ℓ = kernelAutocorr κ π g ℓ := by
  have hmean : ∫ y, (g y + c) ∂π = (∫ y, g y ∂π) + c := by
    rw [integral_add hg (integrable_const c), integral_const, probReal_univ, one_smul]
  have hsub : ∀ x, g x + c - ∫ y, (g y + c) ∂π = g x - ∫ y, g y ∂π := fun x ↦ by
    rw [hmean]
    ring
  simp_rw [kernelAutocorr_apply, hsub]

/-- Scaling an observable $g$ by a nonzero real constant $a \neq 0$ leaves
`ProbabilityTheory.kernelAutocorr` invariant. -/
theorem kernelAutocorr_const_mul (κ : Kernel Θ Θ) (π : Measure Θ) {a : ℝ} (ha : a ≠ 0)
    (g : Θ → ℝ) (ℓ : ℕ) :
    kernelAutocorr κ π (fun x ↦ a * g x) ℓ = kernelAutocorr κ π g ℓ := by
  have hsub : ∀ x, a * g x - ∫ y, a * g y ∂π = a * (g x - ∫ y, g y ∂π) := fun x ↦ by
    rw [integral_const_mul, mul_sub]
  have hsq : ∀ x, (a * (g x - ∫ y, g y ∂π)) ^ 2 = a ^ 2 * (g x - ∫ y, g y ∂π) ^ 2 := fun x ↦ by
    ring
  simp_rw [kernelAutocorr_apply, hsub, hsq]
  rw [kernelAutocov_const_mul, integral_const_mul, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

private lemma norm_pow_markovOp_le (κ : Kernel Θ Θ) [IsMarkovKernel κ] {π : Measure Θ}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) (ℓ : ℕ) (u : Lp ℝ 2 π) :
    ‖((markovOp κ hinv) ^ ℓ) u‖ ≤ ‖u‖ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (norm_markovOp_le hinv _).trans ih

private lemma integral_sq_eq_norm_toLp_sq {π : Measure Θ} {u_fun : Θ → ℝ}
    (hu : MemLp u_fun 2 π) :
    ∫ x, u_fun x ^ 2 ∂π = ‖hu.toLp u_fun‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hx, sq]

/-- Uniform $L^2(\pi)$ contraction bound on autocorrelation: for every $\pi$-invariant Markov
kernel $\kappa$ and every $g \in L^2(\pi)$, $|\mathrm{kernelAutocorr}\,\kappa\,\pi\,g\,\ell| \le 1$.
-/
theorem abs_kernelAutocorr_le_one (κ : Kernel Θ Θ) [IsMarkovKernel κ] {π : Measure Θ}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) {g : Θ → ℝ} (hg : MemLp g 2 π) (ℓ : ℕ) :
    |kernelAutocorr κ π g ℓ| ≤ 1 := by
  let g₀ : Θ → ℝ := fun x ↦ g x - ∫ y, g y ∂π
  have hg₀ : MemLp g₀ 2 π := hg.sub (memLp_const _)
  let u : Lp ℝ 2 π := hg₀.toLp g₀
  have hcov : kernelAutocov κ π g₀ ℓ = ⟪((markovOp κ hinv) ^ ℓ) u, u⟫ :=
    (inner_pow_markovOp_toLp_eq_kernelAutocov κ hinv hg₀ ℓ).symm
  have hvar : ∫ x, (g₀ x) ^ 2 ∂π = ‖u‖ ^ 2 := integral_sq_eq_norm_toLp_sq hg₀
  rw [kernelAutocorr_apply, hcov, hvar]
  have hcs : |⟪((markovOp κ hinv) ^ ℓ) u, u⟫| ≤ ‖u‖ ^ 2 := by
    calc
      |⟪((markovOp κ hinv) ^ ℓ) u, u⟫|
        ≤ ‖((markovOp κ hinv) ^ ℓ) u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (norm_pow_markovOp_le κ hinv ℓ u) (norm_nonneg _)
      _ = ‖u‖ ^ 2 := (sq _).symm
  by_cases hu : ‖u‖ ^ 2 = 0
  · simp [hu]
  · rw [abs_div, abs_of_nonneg (sq_nonneg ‖u‖)]
    exact div_le_one_of_le₀ hcs (sq_nonneg ‖u‖)

/-- Two-time marginal $(X_0, X_\ell)$ of `TauCeti.Probability.markovChainLaw π κ` equals the
composition-product measure $\pi \otimes_m \kappa^\ell$ for every finite initial measure $\pi$. -/
theorem map_pair_zero_markovChainLaw_eq_compProd (π : Measure Θ) [IsFiniteMeasure π]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] (ℓ : ℕ) :
    (TauCeti.Probability.markovChainLaw π κ).map (fun ω ↦ (ω 0, ω ℓ)) = π ⊗ₘ (κ ^ ℓ) := by
  classical
  induction ℓ with
  | zero =>
    have hm_diag : Measurable (fun x : Θ ↦ (x, x)) := measurable_id.prodMk measurable_id
    have hdiag : (fun ω : ℕ → Θ ↦ (ω 0, ω 0)) = (fun x ↦ (x, x)) ∘ (fun ω ↦ ω 0) := rfl
    rw [pow_zero, Kernel.one_def, hdiag, ← Measure.map_map hm_diag (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply hm_diag (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have hpre : (fun x : Θ ↦ (x, x)) ⁻¹' (A ×ˢ B) = A ∩ B := rfl
    rw [hpre, ← lintegral_indicator_one (hA.inter hB), ← Set.indicator_indicator,
      lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.id_apply, Measure.dirac_apply' x hB]
  | succ ℓ ih =>
    have hm_pref : Measurable (fun ω : ℕ → Θ ↦ ((fun i : Fin (ℓ + 1) ↦ ω i.1), ω (ℓ + 1))) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (ℓ + 1))
    let fPair : (Fin (ℓ + 1) → Θ) × Θ → Θ × Θ := fun p ↦ (p.1 0, p.2)
    have hm_pair : Measurable fPair :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
    have hproj :
        (fun ω : ℕ → Θ ↦ (ω 0, ω (ℓ + 1))) =
          fPair ∘ (fun ω ↦ ((fun i : Fin (ℓ + 1) ↦ ω i.1), ω (ℓ + 1))) := rfl
    have hpref_pair :
        ((TauCeti.Probability.markovChainLaw π κ).map
            (fun ω (i : Fin (ℓ + 1)) ↦ ω i.1)).map
            (fun w : Fin (ℓ + 1) → Θ ↦ (w 0, w (Fin.last ℓ))) =
          π ⊗ₘ (κ ^ ℓ) := by
      have hm_sub : Measurable (fun ω : ℕ → Θ ↦ fun i : Fin (ℓ + 1) ↦ ω i.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      have hm_end : Measurable (fun w : Fin (ℓ + 1) → Θ ↦ (w 0, w (Fin.last ℓ))) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply (Fin.last ℓ))
      rw [Measure.map_map hm_end hm_sub]
      exact ih
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [hproj, ← Measure.map_map hm_pair hm_pref,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
      Measure.map_apply hm_pair (hA.prod hB),
      Measure.compProd_apply (hm_pair (hA.prod hB)), Measure.compProd_apply_prod hA hB]
    have h_inner :
        (∫⁻ w : Fin (ℓ + 1) → Θ, (κ.comap (fun u : Fin (ℓ + 1) → Θ ↦ u (Fin.last ℓ))
          (measurable_pi_apply (Fin.last ℓ))) w (Prod.mk w ⁻¹' (fPair ⁻¹' (A ×ˢ B)))
          ∂((TauCeti.Probability.markovChainLaw π κ).map fun ω (i : Fin (ℓ + 1)) ↦ ω i.1)) =
          ∫⁻ w : Fin (ℓ + 1) → Θ, (if w 0 ∈ A then κ (w (Fin.last ℓ)) B else 0)
            ∂((TauCeti.Probability.markovChainLaw π κ).map fun ω (i : Fin (ℓ + 1)) ↦ ω i.1) := by
      refine lintegral_congr fun w ↦ ?_
      rw [Kernel.comap_apply]
      by_cases hwA : w 0 ∈ A
      · have hslice : Prod.mk w ⁻¹' (fPair ⁻¹' (A ×ˢ B)) = B := by
          ext y; simp [fPair, hwA]
        simp [hwA, hslice]
      · have hslice : Prod.mk w ⁻¹' (fPair ⁻¹' (A ×ˢ B)) = ∅ := by
          ext y; simp [fPair, hwA]
        simp [hwA, hslice]
    rw [h_inner]
    have hmeas_ind : Measurable (fun p : Θ × Θ ↦ if p.1 ∈ A then κ p.2 B else 0) :=
      Measurable.ite (measurable_fst hA)
        ((κ.measurable_coe hB).comp measurable_snd) measurable_const
    have hmap_int :
        (∫⁻ w : Fin (ℓ + 1) → Θ, (if w 0 ∈ A then κ (w (Fin.last ℓ)) B else 0)
          ∂((TauCeti.Probability.markovChainLaw π κ).map fun ω (i : Fin (ℓ + 1)) ↦ ω i.1)) =
          ∫⁻ p : Θ × Θ, (if p.1 ∈ A then κ p.2 B else 0) ∂(π ⊗ₘ (κ ^ ℓ)) := by
      rw [← hpref_pair, lintegral_map hmeas_ind
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply (Fin.last ℓ)))]
    rw [hmap_int, Measure.lintegral_compProd hmeas_ind, ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxA : x ∈ A
    · simp only [hxA, Set.indicator_of_mem, ↓reduceIte]
      rw [show κ ^ (ℓ + 1) = κ ∘ₖ (κ ^ ℓ) by rw [add_comm, Kernel.pow_add, pow_one],
        Kernel.comp_apply' _ _ _ hB]
    · simp [hxA]

/-- Stationary path-law covariance identity: under `TauCeti.Probability.markovChainLaw π κ` with
$\kappa$-invariant probability measure $\pi$ and measurable $g \in L^2(\pi)$,
$\int g(\omega_0)\,g(\omega_\ell)\,\mathrm{d}\mathbb{P}_\pi(\omega) =
\mathrm{kernelAutocov}\,\kappa\,\pi\,g\,\ell$. -/
theorem integral_mul_markovChainLaw_eq_kernelAutocov (π : Measure Θ) [IsProbabilityMeasure π]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] (hinv : κ.Invariant π) {g : Θ → ℝ}
    (hg_meas : Measurable g) (hg_lp : MemLp g 2 π) (ℓ : ℕ) :
    ∫ ω, g (ω 0) * g (ω ℓ) ∂(TauCeti.Probability.markovChainLaw π κ) =
      kernelAutocov κ π g ℓ := by
  have hmap := map_pair_zero_markovChainLaw_eq_compProd π κ ℓ
  have h1 : MemLp (fun p : Θ × Θ ↦ g p.1) 2 (π ⊗ₘ (κ ^ ℓ)) :=
    hg_lp.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd π (κ ^ ℓ)⟩
  have h2 : MemLp (fun p : Θ × Θ ↦ g p.2) 2 (π ⊗ₘ (κ ^ ℓ)) :=
    hg_lp.comp_measurePreserving ⟨measurable_snd, (Measure.snd_compProd π (κ ^ ℓ)).trans
      (hinv.pow ℓ).def⟩
  have hint : Integrable (fun p : Θ × Θ ↦ g p.1 * g p.2) (π ⊗ₘ (κ ^ ℓ)) :=
    h1.integrable_mul h2
  have hmap_int :
      ∫ ω, g (ω 0) * g (ω ℓ) ∂(TauCeti.Probability.markovChainLaw π κ) =
        ∫ p : Θ × Θ, g p.1 * g p.2 ∂(π ⊗ₘ (κ ^ ℓ)) := by
    rw [← hmap, integral_map
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply ℓ)).aemeasurable
      ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aestronglyMeasurable]
  rw [hmap_int, Measure.integral_compProd hint, kernelAutocov_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_const_mul, markovOpFun_def]

end Autocorrelation

/-! ### 2. Orthonormal Eigenfamily Spectral Expansion in Hilbert Spaces and $L^2(\pi)$ -/

section OrthonormalEigenfamily

private lemma clm_pow_apply_eigenvector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {x : H} {μ : ℝ} (hx : T x = μ • x) (ℓ : ℕ) :
    (T ^ ℓ) x = (μ ^ ℓ) • x := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, ← pow_succ]

/-- Finite orthonormal eigenfamily expansion for operator powers on a real inner product space:
if $T : H \to_L[\mathbb{R}] H$ satisfies $T e_i = \lambda_i e_i$ for an orthonormal family
$(e_i)_{i \in \iota}$ and $v = \sum_{i \in \iota} \beta_i e_i$, then
$\langle v, T^\ell v \rangle_{\mathbb{R}} = \sum_{i \in \iota} \beta_i^2 \lambda_i^\ell$. -/
theorem inner_pow_eq_sum_sq_mul_pow_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] {T : H →L[ℝ] H} {e : ι → H}
    (he : Orthonormal ℝ e) {lam : ι → ℝ} (heig : ∀ i, T (e i) = lam i • e i)
    {β : ι → ℝ} {v : H} (hv : v = ∑ i, β i • e i) (ℓ : ℕ) :
    ⟪v, (T ^ ℓ) v⟫ = ∑ i, β i ^ 2 * lam i ^ ℓ := by
  classical
  subst hv
  have hpow : (T ^ ℓ) (∑ j, β j • e j) = ∑ j, (β j * lam j ^ ℓ) • e j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, clm_pow_apply_eigenvector (heig j) ℓ, smul_smul]
  rw [hpow, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ j ∈ Finset.univ,
      ⟪β i • e i, (β j * lam j ^ ℓ) • e j⟫ =
        if i = j then β i ^ 2 * lam i ^ ℓ else 0 := fun j _ ↦ by
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, he.1 i]
      ring
    · simp only [hij, ↓reduceIte, he.2 hij]
      ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Weighted geometric bound for finite eigenvalue expansions: whenever $\sum_i \beta_i^2 > 0$
and $|\lambda_i| \le \rho$ for all $i \in \iota$, one has
$|\sum_i \beta_i^2 \lambda_i^\ell / \sum_i \beta_i^2| \le \rho^\ell$. -/
theorem abs_sum_sq_mul_pow_div_le_pow {ι : Type*} [Fintype ι] {β lam : ι → ℝ} {ρ : ℝ}
    (hβ : 0 < ∑ i, β i ^ 2) (hlam : ∀ i, |lam i| ≤ ρ) (ℓ : ℕ) :
    |(∑ i, β i ^ 2 * lam i ^ ℓ) / ∑ i, β i ^ 2| ≤ ρ ^ ℓ := by
  have hnum : |∑ i, β i ^ 2 * lam i ^ ℓ| ≤ (∑ i, β i ^ 2) * ρ ^ ℓ := by
    calc
      |∑ i, β i ^ 2 * lam i ^ ℓ|
        ≤ ∑ i, |β i ^ 2 * lam i ^ ℓ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, β i ^ 2 * |lam i| ^ ℓ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (β i)), abs_pow]
      _ ≤ ∑ i, β i ^ 2 * ρ ^ ℓ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hlam i) ℓ)
          (sq_nonneg (β i))
      _ = (∑ i, β i ^ 2) * ρ ^ ℓ := (Finset.sum_mul _ _ _).symm
  rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ, mul_comm]
  exact hnum

/-- Normalized Rayleigh quotient power bound for a finite orthonormal eigenfamily: if
$T e_i = \lambda_i e_i$ with $|\lambda_i| \le \rho$ and $v = \sum_i \beta_i e_i$ has
$\sum_i \beta_i^2 > 0$, then $|\langle v, T^\ell v \rangle_{\mathbb{R}} / \|v\|^2| \le \rho^\ell$.
-/
theorem abs_inner_pow_div_norm_sq_le_pow_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] {T : H →L[ℝ] H} {e : ι → H}
    (he : Orthonormal ℝ e) {lam : ι → ℝ} (heig : ∀ i, T (e i) = lam i • e i) {ρ : ℝ}
    (hlam : ∀ i, |lam i| ≤ ρ) {β : ι → ℝ} (hβ : 0 < ∑ i, β i ^ 2) {v : H}
    (hv : v = ∑ i, β i • e i) (ℓ : ℕ) :
    |⟪v, (T ^ ℓ) v⟫ / ‖v‖ ^ 2| ≤ ρ ^ ℓ := by
  have hnorm : ‖v‖ ^ 2 = ∑ i, β i ^ 2 := by
    have h0 := inner_pow_eq_sum_sq_mul_pow_of_orthonormal he heig hv 0
    simpa [real_inner_self_eq_norm_sq] using h0
  rw [inner_pow_eq_sum_sq_mul_pow_of_orthonormal he heig hv ℓ, hnorm]
  exact abs_sum_sq_mul_pow_div_le_pow hβ hlam ℓ

/-- $L^2(\pi)$ finite orthonormal eigenfamily formula for `ProbabilityTheory.kernelAutocov`: if
$(e_i)_{i \in \iota}$ is an orthonormal family of `markovOp κ hinv` eigenvectors with eigenvalues
$\lambda_i$ and $g \in L^2(\pi)$ expands as $\sum_i \beta_i e_i$, then
$\mathrm{kernelAutocov}\,\kappa\,\pi\,g\,\ell = \sum_i \beta_i^2 \lambda_i^\ell$. -/
theorem kernelAutocov_eq_sum_sq_mul_pow_of_orthonormal {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] {π : Measure Θ} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) {ι : Type*} [Fintype ι] {e : ι → Lp ℝ 2 π} (he : Orthonormal ℝ e)
    {lam : ι → ℝ} (heig : ∀ i, markovOp κ hinv (e i) = lam i • e i) {g : Θ → ℝ}
    (hg : MemLp g 2 π) {β : ι → ℝ} (hv : hg.toLp g = ∑ i, β i • e i) (ℓ : ℕ) :
    kernelAutocov κ π g ℓ = ∑ i, β i ^ 2 * lam i ^ ℓ := by
  rw [← inner_pow_markovOp_toLp_eq_kernelAutocov κ hinv hg ℓ, real_inner_comm,
    inner_pow_eq_sum_sq_mul_pow_of_orthonormal he heig hv ℓ]

/-- $L^2(\pi)$ finite orthonormal eigenfamily formula for `ProbabilityTheory.kernelAutocorr` when
the centered observable $g - \int g\,\mathrm{d}\pi$ expands as $\sum_i \beta_i e_i$ in orthonormal
eigenvectors of `markovOp κ hinv`. -/
theorem kernelAutocorr_eq_sum_sq_mul_pow_div_of_orthonormal {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] {π : Measure Θ} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) {ι : Type*} [Fintype ι] {e : ι → Lp ℝ 2 π} (he : Orthonormal ℝ e)
    {lam : ι → ℝ} (heig : ∀ i, markovOp κ hinv (e i) = lam i • e i) {g : Θ → ℝ}
    (hg : MemLp g 2 π) {β : ι → ℝ}
    (hv : (hg.sub (memLp_const (∫ y, g y ∂π))).toLp (fun x ↦ g x - ∫ y, g y ∂π) =
      ∑ i, β i • e i) (ℓ : ℕ) :
    kernelAutocorr κ π g ℓ = (∑ i, β i ^ 2 * lam i ^ ℓ) / ∑ i, β i ^ 2 := by
  let hg₀ : MemLp (fun x ↦ g x - ∫ y, g y ∂π) 2 π := hg.sub (memLp_const (∫ y, g y ∂π))
  have hcov : kernelAutocov κ π (fun x ↦ g x - ∫ y, g y ∂π) ℓ = ∑ i, β i ^ 2 * lam i ^ ℓ :=
    kernelAutocov_eq_sum_sq_mul_pow_of_orthonormal κ hinv he heig hg₀ hv ℓ
  have hvar : ∫ x, (g x - ∫ y, g y ∂π) ^ 2 ∂π = ∑ i, β i ^ 2 := by
    rw [integral_sq_eq_norm_toLp_sq hg₀, ← real_inner_self_eq_norm_sq]
    have h0 := inner_pow_eq_sum_sq_mul_pow_of_orthonormal he heig hv 0
    simpa using h0
  rw [kernelAutocorr_apply, hcov, hvar]

/-- Spectral geometric decay bound on `ProbabilityTheory.kernelAutocorr` for observables whose
centered $L^2(\pi)$ class lies in the span of a finite orthonormal eigenfamily of `markovOp κ hinv`
with eigenvalues bounded in magnitude by $\rho$. -/
theorem abs_kernelAutocorr_le_pow_of_orthonormal {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] {π : Measure Θ} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) {ι : Type*} [Fintype ι] {e : ι → Lp ℝ 2 π} (he : Orthonormal ℝ e)
    {lam : ι → ℝ} (heig : ∀ i, markovOp κ hinv (e i) = lam i • e i) {ρ : ℝ}
    (hlam : ∀ i, |lam i| ≤ ρ) {g : Θ → ℝ} (hg : MemLp g 2 π) {β : ι → ℝ}
    (hβ : 0 < ∑ i, β i ^ 2)
    (hv : (hg.sub (memLp_const (∫ y, g y ∂π))).toLp (fun x ↦ g x - ∫ y, g y ∂π) =
      ∑ i, β i • e i) (ℓ : ℕ) :
    |kernelAutocorr κ π g ℓ| ≤ ρ ^ ℓ := by
  rw [kernelAutocorr_eq_sum_sq_mul_pow_div_of_orthonormal κ hinv he heig hg hv ℓ]
  exact abs_sum_sq_mul_pow_div_le_pow hβ hlam ℓ

end OrthonormalEigenfamily

/-! ### 3. Finite-State Reversible Spectral Autocorrelation Formula -/

section FiniteSpectral

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma symmetrizedMarkovRestrict_pow_apply_val {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (ℓ : ℕ) (w : Matrix.meanZeroSubmodule π) :
    (((Matrix.symmetrizedMarkovRestrict hP hrev hπ ^ ℓ) w : Matrix.meanZeroSubmodule π) :
      EuclideanSpace ℝ S) =
      (Matrix.symmetrizedMarkov P π ^ ℓ).toEuclideanLin (w : EuclideanSpace ℝ S) := by
  induction ℓ with
  | zero => simp [Matrix.toLpLin_one]
  | succ ℓ ih =>
    rw [pow_succ', mul_apply_eq_comp, Matrix.coe_symmetrizedMarkovRestrict_apply, ih,
      pow_succ', Matrix.toLpLin_mul]
    rfl

private lemma symmetrizedMarkov_pow_mul_sqrt {P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (ℓ : ℕ) (g : S → ℝ) :
    (Matrix.symmetrizedMarkov P π ^ ℓ).toEuclideanLin
        (WithLp.toLp 2 (fun x ↦ √(π x) * g x)) =
      WithLp.toLp 2 (fun x ↦ √(π x) * (P ^ ℓ *ᵥ g) x) := by
  rw [Matrix.symmetrizedMarkov_pow hπ ℓ]
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.symmetrizedMarkov_apply,
    PiLp.toLp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  field_simp [hsy]

private lemma inner_meanZeroBasis_pow {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) (ℓ : ℕ)
    (w : Matrix.meanZeroSubmodule π) :
    ⟪Matrix.meanZeroEigenvectorBasis hP hrev hπ j,
        (Matrix.symmetrizedMarkovRestrict hP hrev hπ ^ ℓ) w⟫ =
      Matrix.meanZeroEigenvalues hP hrev hπ j ^ ℓ *
        ⟪Matrix.meanZeroEigenvectorBasis hP hrev hπ j, w⟫ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', mul_apply_eq_comp,
      ← (Matrix.isSymmetric_symmetrizedMarkovRestrict hP hrev hπ)
        (Matrix.meanZeroEigenvectorBasis hP hrev hπ j)
        ((Matrix.symmetrizedMarkovRestrict hP hrev hπ ^ ℓ) w),
      Matrix.apply_meanZeroEigenvectorBasis hP hrev hπ j, inner_smul_left, conj_trivial, ih]
    ring

/-- Finite-state reversible spectral autocovariance formula: for a reversible stochastic matrix $P$
with strictly positive stationary distribution $\pi$ and any $\pi$-mean-zero observable $g$,
expanding $v = \sqrt{\pi}\,g$ in `Matrix.meanZeroEigenvectorBasis` with coefficients $\beta_j$
gives $\langle g, P^\ell g \rangle_\pi = \sum_j \beta_j^2 \lambda_j^\ell$. -/
theorem l2Inner_pow_mulVec_eq_sum_meanZeroEigenvalues {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) (ℓ : ℕ) :
    let v : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * g x)
    let hv : v ∈ Matrix.meanZeroSubmodule π :=
      (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg g).mpr hg
    let w : Matrix.meanZeroSubmodule π := ⟨v, hv⟩
    let β : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)) → ℝ :=
      fun j ↦ ⟪Matrix.meanZeroEigenvectorBasis hP hrev hπ j, w⟫
    l2Inner π g (P ^ ℓ *ᵥ g) =
      ∑ j, β j ^ 2 * Matrix.meanZeroEigenvalues hP hrev hπ j ^ ℓ := by
  intro v hv w β
  let b := Matrix.meanZeroEigenvectorBasis hP hrev hπ
  let T := Matrix.symmetrizedMarkovRestrict hP hrev hπ
  have hl2 : l2Inner π g (P ^ ℓ *ᵥ g) = ⟪w, (T ^ ℓ) w⟫ := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g (P ^ ℓ *ᵥ g),
      ← symmetrizedMarkov_pow_mul_sqrt hπ ℓ g,
      ← symmetrizedMarkovRestrict_pow_apply_val hP hrev hπ ℓ w]
    rfl
  rw [hl2, ← b.sum_inner_mul_inner w ((T ^ ℓ) w)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_meanZeroBasis_pow hP hrev hπ j ℓ w]
  dsimp only [b, β]
  rw [real_inner_comm w _]
  ring

/-- Matrix-level spectral autocorrelation bound: for any reversible stochastic matrix $P$ with
strictly positive stationary distribution $\pi$ and any $\pi$-mean-zero observable $g$,
$|\langle g, P^\ell g \rangle_\pi / \langle g, g \rangle_\pi| \le \lambda_*(P)^\ell$. -/
theorem abs_l2Inner_pow_mulVec_div_le_secondEigenvalueAbs_pow {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) (ℓ : ℕ) :
    |l2Inner π g (P ^ ℓ *ᵥ g) / l2Inner π g g| ≤ P.secondEigenvalueAbs ^ ℓ := by
  have hnonneg : 0 ≤ l2Inner π g g := l2Inner_self_nonneg hπ_prob.nonneg g
  by_cases h0 : l2Inner π g g = 0
  · simp [h0, pow_nonneg (Matrix.secondEigenvalueAbs_nonneg P)]
  · have hpos : 0 < l2Inner π g g := lt_of_le_of_ne hnonneg (Ne.symm h0)
    have hcs : l2Inner π g (P ^ ℓ *ᵥ g) ^ 2 ≤
        l2Inner π g g * l2Inner π (P ^ ℓ *ᵥ g) (P ^ ℓ *ᵥ g) := by
      let v : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * g x)
      let u : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * (P ^ ℓ *ᵥ g) x)
      rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g (P ^ ℓ *ᵥ g),
        Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g g,
        Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg (P ^ ℓ *ᵥ g) (P ^ ℓ *ᵥ g),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      change ⟪v, u⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2
      rw [← mul_pow]
      exact sq_le_sq.mpr (by
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)] using
          abs_real_inner_le_norm v u)
    have hcontr := Matrix.l2Inner_pow_mulVec_le hP hrev hπ_prob hπ ℓ hg
    have hsq : (l2Inner π g (P ^ ℓ *ᵥ g) / l2Inner π g g) ^ 2 ≤
        (P.secondEigenvalueAbs ^ ℓ) ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hpos)]
      calc
        l2Inner π g (P ^ ℓ *ᵥ g) ^ 2
          ≤ l2Inner π g g * l2Inner π (P ^ ℓ *ᵥ g) (P ^ ℓ *ᵥ g) := hcs
        _ ≤ l2Inner π g g * (P.secondEigenvalueAbs ^ (2 * ℓ) * l2Inner π g g) :=
          mul_le_mul_of_nonneg_left hcontr hnonneg
        _ = (P.secondEigenvalueAbs ^ ℓ) ^ 2 * l2Inner π g g ^ 2 := by
          rw [← pow_mul, mul_comm ℓ 2]; ring
    exact abs_le_of_sq_le_sq hsq (pow_nonneg (Matrix.secondEigenvalueAbs_nonneg P) ℓ)

/-- Identification of `ProbabilityTheory.kernelAutocov` for `Matrix.rowStochastic.toKernel M`
with the discrete weighted inner product `l2Inner π g (P ^ ℓ *ᵥ g)`. -/
theorem kernelAutocov_toKernel_eq_l2Inner [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : Matrix.rowStochastic ℝ≥0 S) {π : S → ℝ} (hπ_prob : IsProbDist π) (g : S → ℝ)
    (ℓ : ℕ) :
    let P : Matrix S S ℝ := M.val.map NNReal.toReal
    kernelAutocov (Matrix.rowStochastic.toKernel M) hπ_prob.toPMF.toMeasure g ℓ =
      l2Inner π g (P ^ ℓ *ᵥ g) := by
  intro P
  have hval_pow : ∀ k : ℕ, (M ^ k).val = M.val ^ k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Submonoid.coe_mul, ih, pow_succ]
  rw [kernelAutocov_apply, integral_fintype Integrable.of_finite, l2Inner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmeas : hπ_prob.toPMF.toMeasure.real {x} = π x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ_prob.nonneg x)]
  rw [smul_eq_mul, hmeas, markovOpFun_def, integral_fintype Integrable.of_finite,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpow_entry :
      ((Matrix.rowStochastic.toKernel M ^ ℓ) x).real {y} = (P ^ ℓ) x y := by
    rw [← Matrix.rowStochastic.toKernel_pow, Measure.real,
      Matrix.rowStochastic.toKernel_apply_singleton (M ^ ℓ) x y,
      ENNReal.coe_toReal, hval_pow ℓ]
    exact congrFun (congrFun (Matrix.map_pow M.val NNReal.toRealHom ℓ) x) y
  rw [smul_eq_mul, hpow_entry]

/-- Kernel-level spectral autocorrelation bound: for any reversible row-stochastic matrix $M$ with
strictly positive stationary distribution $\pi$, the normalized lag-$\ell$ autocorrelation under
`Matrix.rowStochastic.toKernel M` satisfies
$|\mathrm{kernelAutocorr}\,(\mathrm{toKernel}\,M)\,\pi\,g\,\ell| \le \lambda_*(M)^\ell$. -/
theorem abs_kernelAutocorr_toKernel_le_secondEigenvalueAbs_pow [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S) {π : S → ℝ}
    (hrev : IsReversibleMeasure (M.val.map NNReal.toReal) π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (g : S → ℝ) (ℓ : ℕ) :
    let P : Matrix S S ℝ := M.val.map NNReal.toReal
    |kernelAutocorr (Matrix.rowStochastic.toKernel M) hπ_prob.toPMF.toMeasure g ℓ| ≤
      P.secondEigenvalueAbs ^ ℓ := by
  intro P
  let μ : Measure S := hπ_prob.toPMF.toMeasure
  let c : ℝ := ∫ y, g y ∂μ
  let g₀ : S → ℝ := fun x ↦ g x - c
  have hP : IsStochasticMatrix P := by
    refine ⟨fun i j ↦ NNReal.coe_nonneg _, fun i ↦ ?_⟩
    simp only [P, Matrix.map_apply]
    exact_mod_cast Matrix.sum_row_of_mem_rowStochastic M.property i
  have hg₀_mean : l2Inner π g₀ (fun _ ↦ 1) = 0 := by
    have hc_sum : c = ∑ x : S, π x * g x := by
      simp only [c, μ, integral_fintype Integrable.of_finite, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ_prob.nonneg x)]
    simp only [l2Inner_def, g₀, mul_one]
    calc
      ∑ x : S, π x * (g x - c)
        = (∑ x : S, π x * g x) - (∑ x : S, π x) * c := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 0 := by rw [hπ_prob.sum_eq_one, one_mul, hc_sum, sub_self]
  have hnum : kernelAutocov (Matrix.rowStochastic.toKernel M) μ g₀ ℓ =
      l2Inner π g₀ (P ^ ℓ *ᵥ g₀) :=
    kernelAutocov_toKernel_eq_l2Inner M hπ_prob g₀ ℓ
  have hden : ∫ x, (g₀ x) ^ 2 ∂μ = l2Inner π g₀ g₀ := by
    rw [← kernelAutocov_zero (Matrix.rowStochastic.toKernel M) μ (measurable_of_countable g₀),
      kernelAutocov_toKernel_eq_l2Inner M hπ_prob g₀ 0, pow_zero, Matrix.one_mulVec]
  rw [kernelAutocorr_apply]
  change |kernelAutocov (Matrix.rowStochastic.toKernel M) μ g₀ ℓ / ∫ x, (g₀ x) ^ 2 ∂μ| ≤
    P.secondEigenvalueAbs ^ ℓ
  rw [hnum, hden]
  exact abs_l2Inner_pow_mulVec_div_le_secondEigenvalueAbs_pow hP hrev hπ_prob hπ hg₀_mean ℓ

end FiniteSpectral

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive spectral witness on `Fin 2`: for `Matrix.flipChainFinTwo` with uniform stationary
distribution $\pi = (1/2, 1/2)$ and $\pi$-mean-zero observable $g = (1, -1)$, the lag-$\ell$
autocovariance and normalized autocorrelation equal
$(1/2)^\ell = \lambda_*(\mathrm{flipChainFinTwo})^\ell$. -/
theorem flipChainFinTwo_autocorr_witness (ℓ : ℕ) :
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let M : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
      ⟨Matrix.of (fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ≥0) else 1 / 4), by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
        fin_cases i <;> norm_num [Fin.sum_univ_two]⟩
    have hπ_prob : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
    l2Inner π g (fun _ ↦ 1) = 0 ∧
      l2Inner π g (Matrix.flipChainFinTwo ^ ℓ *ᵥ g) = (1 / 2 : ℝ) ^ ℓ ∧
      kernelAutocorr (Matrix.rowStochastic.toKernel M) hπ_prob.toPMF.toMeasure g ℓ =
        Matrix.flipChainFinTwo.secondEigenvalueAbs ^ ℓ := by
  intro π g M hπ_prob
  have hmean : l2Inner π g (fun _ ↦ 1) = 0 := by
    norm_num [l2Inner_def, Fin.sum_univ_two, g, π]
  have heig : Matrix.flipChainFinTwo *ᵥ g = (1 / 2 : ℝ) • g := by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g]
  have hpow : Matrix.flipChainFinTwo ^ ℓ *ᵥ g = ((1 / 2 : ℝ) ^ ℓ) • g := by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have hl2 : l2Inner π g (Matrix.flipChainFinTwo ^ ℓ *ᵥ g) = (1 / 2 : ℝ) ^ ℓ := by
    rw [hpow]
    simp only [l2Inner_def, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, g, π]
    norm_num
    ring
  have hM_eq : M.val.map NNReal.toReal = Matrix.flipChainFinTwo := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  have hmean_int : ∫ y, g y ∂hπ_prob.toPMF.toMeasure = 0 := by
    rw [integral_fintype Integrable.of_finite]
    have h0 : (hπ_prob.toPMF.toMeasure).real {0} = 1 / 2 := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        IsProbDist.toPMF_apply]; norm_num [π]
    have h1 : (hπ_prob.toPMF.toMeasure).real {1} = 1 / 2 := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1),
        IsProbDist.toPMF_apply]; norm_num [π]
    rw [Fin.sum_univ_two, smul_eq_mul, smul_eq_mul, h0, h1]
    norm_num [g]
  have hcorr : kernelAutocorr (Matrix.rowStochastic.toKernel M) hπ_prob.toPMF.toMeasure g ℓ =
      (1 / 2 : ℝ) ^ ℓ := by
    rw [kernelAutocorr_apply]
    simp only [hmean_int, sub_zero]
    rw [kernelAutocov_toKernel_eq_l2Inner M hπ_prob g ℓ,
      ← kernelAutocov_zero (Matrix.rowStochastic.toKernel M) hπ_prob.toPMF.toMeasure
        (measurable_of_countable g),
      kernelAutocov_toKernel_eq_l2Inner M hπ_prob g 0, pow_zero, Matrix.one_mulVec, hM_eq, hl2]
    have hl2_0 : l2Inner π g g = 1 := by
      norm_num [l2Inner_def, Fin.sum_univ_two, g, π]
    rw [hl2_0, div_one]
  refine ⟨hmean, hl2, ?_⟩
  rw [hcorr, Matrix.secondEigenvalueAbs_flipChainFinTwo]

/-- Sharpness witness showing reversibility is required for the real nonnegative-weight spectral
autocovariance expansion: for the non-reversible directed $3$-cycle $P$ on `Fin 3` with stationary
uniform distribution $\pi = (1/3, 1/3, 1/3)$ and $\pi$-mean-zero observable $g = (1, -1, 0)$, one
has $\langle g, P^2 g \rangle_\pi = -1/3 < 0$, precluding any representation
$\langle g, P^\ell g \rangle_\pi = \sum_j \beta_j^2 \lambda_j^\ell$ with real weights and
eigenvalues. -/
theorem not_exists_real_spectral_autocov_directed_cycle_fin3 :
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0
    let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let g : Fin 3 → ℝ := ![1, -1, 0]
    IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧ l2Inner π g (fun _ ↦ 1) = 0 ∧
      l2Inner π g (P ^ 2 *ᵥ g) = -(1 / 3 : ℝ) ∧
      ¬ ∃ (d : ℕ) (β lam : Fin d → ℝ),
          ∀ ℓ : ℕ, l2Inner π g (P ^ ℓ *ᵥ g) = ∑ j, β j ^ 2 * lam j ^ ℓ := by
  intro P π g
  have hP : IsStochasticMatrix P :=
    ⟨fun i j ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> norm_num, fun i ↦ by
      fin_cases i <;> norm_num [P, Fin.sum_univ_three]⟩
  have hstat : IsStationaryMeasure P π := by
    ext j; fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, P, π]
  have hmean : l2Inner π g (fun _ ↦ 1) = 0 := by
    norm_num [l2Inner_def, Fin.sum_univ_three, g, π]
  have hlag2 : l2Inner π g (P ^ 2 *ᵥ g) = -(1 / 3 : ℝ) := by
    have hP2 : P ^ 2 *ᵥ g = ![0, 1, -1] := by
      ext i; fin_cases i <;>
        norm_num [pow_two, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, P, g]
    rw [hP2]
    norm_num [l2Inner_def, Fin.sum_univ_three, g, π]
  refine ⟨hP, hstat, hmean, hlag2, ?_⟩
  rintro ⟨d, β, lam, hrep⟩
  have h2 := hrep 2
  rw [hlag2] at h2
  have hnonneg : 0 ≤ ∑ j : Fin d, β j ^ 2 * lam j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

end Witnesses

end ProbabilityTheory

end
