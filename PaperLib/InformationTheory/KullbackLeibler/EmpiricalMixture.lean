module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Constructions.BorelSpace.StdSimplex
public import TauCeti.Probability.Distributions.Mixture.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Empirical Kernel Mixtures, KL Chain-Rule Decompositions, and Mixture Concavity

This module develops measure-theoretic empirical mixtures of Markov kernels over general
measurable parameter and observation spaces, exact Kullback–Leibler decompositions for infinite
and finite-$T$ stochastic mixtures, and two-point mixture concavity and strict concavity
identities for channel mutual information and relative differential entropy:

1. **Uniform finite simplex weights and empirical kernel mixtures (`uniformFinSimplex`,
   `empiricalMixtureMeasure`, `empiricalMixtureKernel`)**: for `Q : Kernel Θ X` and $T \ge 1$, the
   equally weighted $T$-component empirical mixture
   $m_T(\theta) = T^{-1} \sum_{t=1}^T Q(\theta_t)$ as a `Measure X` and `Kernel (Fin T → Θ) X`,
   product marginalization `(empiricalMixtureKernel Q T) ∘ₘ ψ^⊗T = Q ∘ₘ ψ`, and the exact $T^{-1}$
   mean-squared event discrepancy identity and $T \to \infty$ convergence to zero.
2. **Jaakkola–Jordan KL–mutual information identity and positive target scaling**:
   $\mathrm{KL}(Q \circ_m \psi \Vert P) + I(\psi; Q) = \int \mathrm{KL}(Q(\theta) \Vert P)\,
   \mathrm{d}\psi$ in `ℝ≥0∞` and `ℝ`, plus relative entropy shift under positive target scaling.
3. **Empirical mixture KL chain-rule decomposition**: convexity upper bounds and the exact
   extended-real and real decompositions of $\int \mathrm{KL}(m_T(\theta) \Vert P)\,
   \mathrm{d}\psi^{\otimes T}$, Dirac specializations, and a concrete `Bool` strict witness.
4. **Mixture concavity and strict concavity**: real-valued two-point mixture excess identity and
   concavity of `channelMutualInfo`, and strict concavity of `relDiffEntropy` on distinct
   probability measures.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.uniformFinSimplex`, `ProbabilityTheory.empiricalMixtureMeasure`,
  `ProbabilityTheory.empiricalMixtureKernel`, `ProbabilityTheory.comp_pi_empiricalMixtureKernel`.
* `ProbabilityTheory.integral_sq_empiricalMixtureMeasure_sub`,
  `ProbabilityTheory.tendsto_integral_sq_empiricalMixtureMeasure_sub`.
* `InformationTheory.klDiv_comp_add_channelMutualInfo`,
  `InformationTheory.toReal_klDiv_comp_eq_sub_channelMutualInfo`,
  `InformationTheory.toReal_klDiv_eq_integral_llr_smul_add_log`,
  `InformationTheory.toReal_klDiv_eq_toReal_klDiv_smul_sub_add_log`.
* `InformationTheory.klDiv_empiricalMixtureMeasure_le`,
  `InformationTheory.lintegral_klDiv_empiricalMixtureKernel_le`,
  `InformationTheory.lintegral_klDiv_empiricalMixtureKernel`,
  `InformationTheory.integral_toReal_klDiv_empiricalMixtureKernel`,
  `InformationTheory.exists_bool_empiricalMixture_strict_klDiv_decomposition`.
* `InformationTheory.channelMutualInfo_mix_eq`, `InformationTheory.le_channelMutualInfo_mix`,
  `InformationTheory.relDiffEntropy_mix_strict_lt`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section UniformSimplex

/-- The uniform probability weight vector `(T⁻¹, ..., T⁻¹)` on `Fin T` for `T ≥ 1`. -/
noncomputable def uniformFinSimplex (T : ℕ) [NeZero T] : Convexity.StdSimplex ℝ≥0 (Fin T) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (T : ℝ≥0)⁻¹
  nonneg := fun _ ↦ by positivity
  total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [NeZero.ne T]

/-- Unfolding identity for `uniformFinSimplex`. -/
theorem uniformFinSimplex_def (T : ℕ) [NeZero T] :
    uniformFinSimplex T =
      { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (T : ℝ≥0)⁻¹
        nonneg := fun _ ↦ by positivity
        total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [NeZero.ne T] } := by rfl

/-- Each coordinate weight of `uniformFinSimplex T` equals `(T : ℝ≥0)⁻¹`. -/
@[simp, grind =]
theorem uniformFinSimplex_weights (T : ℕ) [NeZero T] (t : Fin T) :
    (uniformFinSimplex T).weights t = (T : ℝ≥0)⁻¹ := by rw [uniformFinSimplex_def]; simp

end UniformSimplex

section EmpiricalMixture

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- The equally weighted $T$-component empirical mixture measure
$\frac{1}{T} \sum_{t=1}^T Q(\theta_t)$ associated with `Q : Kernel Θ X` and `θ : Fin T → Θ`. -/
noncomputable def empiricalMixtureMeasure (Q : Kernel Θ X) {T : ℕ} [NeZero T]
    (θ : Fin T → Θ) : Measure X :=
  TauCeti.Probability.finiteMixtureMeasure (uniformFinSimplex T) (fun t ↦ Q (θ t))

/-- Unfolding identity for `empiricalMixtureMeasure`. -/
theorem empiricalMixtureMeasure_def (Q : Kernel Θ X) {T : ℕ} [NeZero T] (θ : Fin T → Θ) :
    empiricalMixtureMeasure Q θ =
      TauCeti.Probability.finiteMixtureMeasure (uniformFinSimplex T) (fun t ↦ Q (θ t)) := by rfl

/-- Explicit scaled-sum presentation `(T : ℝ≥0∞)⁻¹ • ∑ t : Fin T, Q (θ t)` of
`empiricalMixtureMeasure`. -/
theorem empiricalMixtureMeasure_eq_inv_smul_sum (Q : Kernel Θ X) {T : ℕ} [NeZero T]
    (θ : Fin T → Θ) : empiricalMixtureMeasure Q θ = (T : ℝ≥0∞)⁻¹ • ∑ t : Fin T, Q (θ t) := by
  rw [empiricalMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [uniformFinSimplex_weights, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne T)),
      ENNReal.coe_natCast]

/-- Evaluation of `empiricalMixtureMeasure Q θ` on any set `s : Set X`. -/
@[simp]
theorem empiricalMixtureMeasure_apply (Q : Kernel Θ X) {T : ℕ} [NeZero T]
    (θ : Fin T → Θ) (s : Set X) :
    empiricalMixtureMeasure Q θ s = (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, Q (θ t) s := by
  rw [empiricalMixtureMeasure_eq_inv_smul_sum, _root_.smul_apply, smul_eq_mul, _root_.sum_apply]

/-- Real-valued set evaluation `(empiricalMixtureMeasure Q θ).real s` for a Markov kernel `Q`. -/
theorem measureReal_empiricalMixtureMeasure (Q : Kernel Θ X) [IsMarkovKernel Q]
    {T : ℕ} [NeZero T] (θ : Fin T → Θ) (s : Set X) :
    (empiricalMixtureMeasure Q θ).real s = (T : ℝ)⁻¹ * ∑ t : Fin T, (Q (θ t)).real s := by
  rw [Measure.real_def, empiricalMixtureMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun t _ ↦ measure_ne_top (Q (θ t)) s]; rfl

/-- Every empirical mixture of a Markov kernel is a probability measure. -/
instance isProbabilityMeasure_empiricalMixtureMeasure (Q : Kernel Θ X) [IsMarkovKernel Q]
    {T : ℕ} [NeZero T] (θ : Fin T → Θ) : IsProbabilityMeasure (empiricalMixtureMeasure Q θ) := by
  rw [empiricalMixtureMeasure_def]; infer_instance

/-- When all $T$ parameter draws equal `θ₀`, `empiricalMixtureMeasure` reduces to `Q θ₀`. -/
@[simp]
theorem empiricalMixtureMeasure_const (Q : Kernel Θ X) {T : ℕ} [NeZero T] (θ₀ : Θ) :
    empiricalMixtureMeasure Q (fun _ : Fin T ↦ θ₀) = Q θ₀ := by
  rw [empiricalMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_const]

/-- For $T = 1$, `empiricalMixtureMeasure Q θ` equals the single component `Q (θ 0)`. -/
theorem empiricalMixtureMeasure_one (Q : Kernel Θ X) (θ : Fin 1 → Θ) :
    empiricalMixtureMeasure Q θ = Q (θ 0) := by
  rw [show θ = fun _ : Fin 1 ↦ θ 0 from funext fun i ↦ by fin_cases i; rfl,
    empiricalMixtureMeasure_const]

/-- Lebesgue integral of any extended-real function against `empiricalMixtureMeasure Q θ`. -/
theorem lintegral_empiricalMixtureMeasure (Q : Kernel Θ X) {T : ℕ} [NeZero T]
    (θ : Fin T → Θ) (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂empiricalMixtureMeasure Q θ =
      (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, ∫⁻ x, f x ∂Q (θ t) := by
  rw [empiricalMixtureMeasure_eq_inv_smul_sum, lintegral_smul_measure, smul_eq_mul,
    lintegral_finsetSum_measure]

/-- Integrability of a Banach-space observable against `empiricalMixtureMeasure Q θ`. -/
theorem integrable_empiricalMixtureMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (Q : Kernel Θ X) {T : ℕ} [NeZero T] (θ : Fin T → Θ) (f : X → E) :
    Integrable f (empiricalMixtureMeasure Q θ) ↔ ∀ t : Fin T, Integrable f (Q (θ t)) := by
  rw [empiricalMixtureMeasure_def, TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
  refine forall_congr' fun t ↦ ⟨fun h ↦ h ?_, fun h _ ↦ h⟩
  rw [uniformFinSimplex_weights]; exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos T))

/-- Bochner integral of an integrable observable against `empiricalMixtureMeasure Q θ`. -/
theorem integral_empiricalMixtureMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Kernel Θ X) {T : ℕ} [NeZero T] (θ : Fin T → Θ) {f : X → E}
    (hf : Integrable f (empiricalMixtureMeasure Q θ)) :
    ∫ x, f x ∂empiricalMixtureMeasure Q θ = (T : ℝ)⁻¹ • ∑ t : Fin T, ∫ x, f x ∂Q (θ t) := by
  rw [empiricalMixtureMeasure_def] at hf ⊢
  rw [TauCeti.Probability.integral_finiteMixtureMeasure hf, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [uniformFinSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast]

/-- Characteristic function of `empiricalMixtureMeasure Q θ` on a real inner-product space. -/
theorem charFun_empiricalMixtureMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : Kernel Θ E) [IsMarkovKernel Q] {T : ℕ} [NeZero T] (θ : Fin T → Θ) (u : E) :
    charFun (empiricalMixtureMeasure Q θ) u = (T : ℂ)⁻¹ * ∑ t : Fin T, charFun (Q (θ t)) u := by
  have hint : Integrable (fun x : E ↦ Complex.exp (inner ℝ x u * Complex.I))
      (empiricalMixtureMeasure Q θ) :=
    (integrable_const (1 : ℂ)).mono (by fun_prop) (by filter_upwards with x; simp)
  rw [charFun_apply, integral_empiricalMixtureMeasure Q θ hint, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  simp_rw [charFun_apply]

/-- Measurability of `θ ↦ empiricalMixtureMeasure Q θ` on the $T$-fold product space. -/
@[fun_prop]
theorem measurable_empiricalMixtureMeasure (Q : Kernel Θ X) (T : ℕ) [NeZero T] :
    Measurable (fun θ : Fin T → Θ ↦ empiricalMixtureMeasure Q θ) := by
  simp_rw [empiricalMixtureMeasure_def]
  exact TauCeti.Probability.measurable_finiteMixtureMeasure measurable_const fun t ↦
    Q.measurable.comp (measurable_pi_apply t)

/-- The kernel `(Fin T → Θ) ↝ X` mapping `θ` to `empiricalMixtureMeasure Q θ`. -/
noncomputable def empiricalMixtureKernel (Q : Kernel Θ X) (T : ℕ) [NeZero T] :
    Kernel (Fin T → Θ) X where
  toFun := empiricalMixtureMeasure Q
  measurable' := measurable_empiricalMixtureMeasure Q T

/-- Unfolding identity for `empiricalMixtureKernel`. -/
theorem empiricalMixtureKernel_def (Q : Kernel Θ X) (T : ℕ) [NeZero T] :
    empiricalMixtureKernel Q T =
      { toFun := empiricalMixtureMeasure Q
        measurable' := measurable_empiricalMixtureMeasure Q T } := by rfl

/-- Pointwise evaluation of `empiricalMixtureKernel`. -/
@[simp, grind =]
theorem empiricalMixtureKernel_apply (Q : Kernel Θ X) (T : ℕ) [NeZero T] (θ : Fin T → Θ) :
    empiricalMixtureKernel Q T θ = empiricalMixtureMeasure Q θ := by rfl

/-- `empiricalMixtureKernel Q T` is a Markov kernel whenever `Q` is a Markov kernel. -/
instance isMarkovKernel_empiricalMixtureKernel (Q : Kernel Θ X) [IsMarkovKernel Q]
    (T : ℕ) [NeZero T] : IsMarkovKernel (empiricalMixtureKernel Q T) :=
  ⟨fun θ ↦ by simp only [empiricalMixtureKernel_apply]; infer_instance⟩

/-- **Marginalization identity for empirical kernel mixtures**: pushing $\psi^{\otimes T}$
forward through `empiricalMixtureKernel Q T` recovers `Q ∘ₘ ψ` for every $T \ge 1$. -/
theorem comp_pi_empiricalMixtureKernel (Q : Kernel Θ X)
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] (T : ℕ) [NeZero T] :
    (empiricalMixtureKernel Q T) ∘ₘ (Measure.pi fun _ : Fin T ↦ ψ) = Q ∘ₘ ψ := by
  ext s hs
  let μ : Measure (Fin T → Θ) := Measure.pi fun _ : Fin T ↦ ψ
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hmeas : ∀ t : Fin T, Measurable fun θ : Fin T → Θ ↦ (T : ℝ≥0∞)⁻¹ * Q (θ t) s :=
    fun t ↦ measurable_const.mul ((Kernel.measurable_coe Q hs).comp (measurable_pi_apply t))
  have hsum : (fun θ : Fin T → Θ ↦ empiricalMixtureKernel Q T θ s) =
      fun θ ↦ ∑ t : Fin T, (T : ℝ≥0∞)⁻¹ * Q (θ t) s := by
    ext θ; rw [empiricalMixtureKernel_apply, empiricalMixtureMeasure_apply, Finset.mul_sum]
  rw [hsum, lintegral_finsetSum _ fun t _ ↦ hmeas t]
  have hterm (t : Fin T) : ∫⁻ θ : Fin T → Θ, (T : ℝ≥0∞)⁻¹ * Q (θ t) s ∂μ =
      (T : ℝ≥0∞)⁻¹ * ∫⁻ u, Q u s ∂ψ := by
    rw [lintegral_const_mul (T : ℝ≥0∞)⁻¹ (f := fun θ : Fin T → Θ ↦ Q (θ t) s)
        ((Kernel.measurable_coe Q hs).comp (measurable_pi_apply t)),
      (measurePreserving_eval (fun _ : Fin T ↦ ψ) t).lintegral_comp (Kernel.measurable_coe Q hs)]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne T))
      (ENNReal.natCast_ne_top T), one_mul]

private lemma measurePreserving_pair_pi_of_ne (ψ : Measure Θ) [IsProbabilityMeasure ψ]
    {T : ℕ} {t₁ t₂ : Fin T} (hne : t₁ ≠ t₂) :
    MeasurePreserving (fun θ : Fin T → Θ ↦ (θ t₁, θ t₂))
      (Measure.pi fun _ : Fin T ↦ ψ) (ψ.prod ψ) := by
  have hmeas : Measurable (fun θ : Fin T → Θ ↦ (θ t₁, θ t₂)) :=
    (measurable_pi_apply t₁).prodMk (measurable_pi_apply t₂)
  refine ⟨hmeas, (Measure.prod_eq fun s u hs hu ↦ ?_).symm⟩
  let S : Fin T → Set Θ := fun i ↦ if i = t₁ then s else if i = t₂ then u else Set.univ
  have hpre : (fun θ : Fin T → Θ ↦ (θ t₁, θ t₂)) ⁻¹' (s ×ˢ u) = Set.pi Set.univ S := by
    ext θ; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨by simpa [S] using h t₁,
      by simpa [S, hne.symm] using h t₂⟩⟩
    dsimp only [S]; split_ifs with hi1 hi2
    · exact hi1 ▸ h1
    · exact hi2 ▸ h2
    · exact trivial
  rw [Measure.map_apply hmeas (hs.prod hu), hpre, Measure.pi_pi]
  have hprod : (∏ i : Fin T, ψ (S i)) = ∏ i ∈ ({t₁, t₂} : Finset (Fin T)), ψ (S i) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [S, hi.1, hi.2]
  rw [hprod, Finset.prod_pair hne]; simp [S, hne.symm]

/-- **Empirical mixture event variance**: for a Markov kernel `Q`, mixing probability measure `ψ`,
sample size `T ≥ 1`, and measurable event `A`, the mean-squared discrepancy between
`(empiricalMixtureMeasure Q θ).real A` and `(Q ∘ₘ ψ).real A` under $\psi^{\otimes T}$ equals
$T^{-1}$ times the single-draw event variance. -/
theorem integral_sq_empiricalMixtureMeasure_sub (Q : Kernel Θ X) [IsMarkovKernel Q]
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] (T : ℕ) [NeZero T]
    {A : Set X} (hA : MeasurableSet A) :
    ∫ θ : Fin T → Θ, ((empiricalMixtureMeasure Q θ).real A - (Q ∘ₘ ψ).real A) ^ 2
        ∂(Measure.pi fun _ : Fin T ↦ ψ) =
      (T : ℝ)⁻¹ * ∫ θ₀ : Θ, ((Q θ₀).real A - (Q ∘ₘ ψ).real A) ^ 2 ∂ψ := by
  let μ : Measure (Fin T → Θ) := Measure.pi fun _ : Fin T ↦ ψ
  let m : ℝ := (Q ∘ₘ ψ).real A
  let g : Θ → ℝ := fun θ₀ ↦ (Q θ₀).real A - m
  have hg_meas : Measurable g :=
    ((Kernel.measurable_coe Q hA).ennreal_toReal).sub measurable_const
  have hg_bound (θ₀ : Θ) : ‖g θ₀‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    have hq0 : 0 ≤ (Q θ₀).real A := measureReal_nonneg
    have hq1 : (Q θ₀).real A ≤ 1 := measureReal_le_one
    have hm0 : 0 ≤ m := measureReal_nonneg
    have hm1 : m ≤ 1 := measureReal_le_one
    exact ⟨by linarith, by linarith⟩
  have hprod_int (t₁ t₂ : Fin T) : Integrable (fun θ : Fin T → Θ ↦ g (θ t₁) * g (θ t₂)) μ :=
    (integrable_const (4 : ℝ)).mono'
      (((hg_meas.comp (measurable_pi_apply t₁)).mul
        (hg_meas.comp (measurable_pi_apply t₂))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [norm_mul]
        nlinarith [hg_bound (θ t₁), hg_bound (θ t₂), norm_nonneg (g (θ t₁)),
          norm_nonneg (g (θ t₂))])
  have hg_zero : ∫ θ₀ : Θ, g θ₀ ∂ψ = 0 := by
    have hm_eq : ∫ θ₀ : Θ, (Q θ₀).real A ∂ψ = m := by
      simpa only [m, Measure.real_def, Measure.bind_apply hA (Kernel.aemeasurable Q)] using
        integral_toReal (Kernel.measurable_coe Q hA).aemeasurable
          (Filter.Eventually.of_forall fun θ₀ ↦ measure_lt_top (Q θ₀) A)
    have hq_int : Integrable (fun θ₀ : Θ ↦ (Q θ₀).real A) ψ :=
      (integrable_const (1 : ℝ)).mono'
        (Kernel.measurable_coe Q hA).ennreal_toReal.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ₀ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [show g = fun θ₀ ↦ (Q θ₀).real A - m from rfl, integral_sub hq_int (integrable_const m),
      hm_eq, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hexpand : (fun θ : Fin T → Θ ↦ ((empiricalMixtureMeasure Q θ).real A - m) ^ 2) =
      fun θ ↦ ((T : ℝ)⁻¹) ^ 2 * ∑ t₁ : Fin T, ∑ t₂ : Fin T, g (θ t₁) * g (θ t₂) :=
    funext fun θ ↦ by
      have hdiff : (empiricalMixtureMeasure Q θ).real A - m =
          (T : ℝ)⁻¹ * ∑ t : Fin T, g (θ t) := by
        rw [measureReal_empiricalMixtureMeasure]
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hT_ne]
      rw [hdiff, mul_pow, sq (∑ t : Fin T, g (θ t)), Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  change ∫ θ : Fin T → Θ, ((empiricalMixtureMeasure Q θ).real A - m) ^ 2 ∂μ =
    (T : ℝ)⁻¹ * ∫ θ₀ : Θ, (g θ₀) ^ 2 ∂ψ
  rw [hexpand, integral_const_mul,
    integral_finsetSum _ fun t₁ _ ↦ integrable_finsetSum _ fun t₂ _ ↦ hprod_int t₁ t₂]
  have hpair (t₁ t₂ : Fin T) : ∫ θ : Fin T → Θ, g (θ t₁) * g (θ t₂) ∂μ =
      if t₂ = t₁ then ∫ θ₀ : Θ, (g θ₀) ^ 2 ∂ψ else 0 := by
    split_ifs with h12
    · subst h12
      have hmp := measurePreserving_eval (fun _ : Fin T ↦ ψ) t₂
      conv_rhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (hg_meas.pow_const 2).aestronglyMeasurable)]
      simp only [sq]
      rfl
    · have hmp := measurePreserving_pair_pi_of_ne ψ (Ne.symm h12)
      have hfg : Measurable (fun p : Θ × Θ ↦ g p.1 * g p.2) :=
        (hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)
      have hmap : ∫ p : Θ × Θ, g p.1 * g p.2 ∂(ψ.prod ψ) =
          ∫ θ : Fin T → Θ, g (θ t₁) * g (θ t₂) ∂μ := by
        conv_lhs => rw [← hmp.map_eq]
        exact integral_map hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hfg.aestronglyMeasurable)
      rw [← hmap, integral_prod_mul (f := g) (g := g), hg_zero, mul_zero]
  have hrow (t₁ : Fin T) : (∫ θ : Fin T → Θ, ∑ t₂ : Fin T, g (θ t₁) * g (θ t₂) ∂μ) =
      ∫ θ₀ : Θ, (g θ₀) ^ 2 ∂ψ := by
    rw [integral_finsetSum _ fun t₂ _ ↦ hprod_int t₁ t₂,
      Finset.sum_congr rfl fun t₂ _ ↦ hpair t₁ t₂, Finset.sum_ite_eq']; simp
  rw [Finset.sum_congr rfl fun t₁ _ ↦ hrow t₁, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hT_ne]

/-- As $T = n + 1 \to \infty$, the mean-squared event discrepancy between
`empiricalMixtureMeasure Q θ` and `Q ∘ₘ ψ` tends to `0`. -/
theorem tendsto_integral_sq_empiricalMixtureMeasure_sub (Q : Kernel Θ X) [IsMarkovKernel Q]
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ ∫ θ : Fin (n + 1) → Θ,
        ((empiricalMixtureMeasure Q θ).real A - (Q ∘ₘ ψ).real A) ^ 2
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ ψ)) atTop (nhds 0) := by
  simp_rw [integral_sq_empiricalMixtureMeasure_sub Q ψ _ hA, Nat.cast_add, Nat.cast_one]
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [zero_mul] using hinv.mul_const _

end EmpiricalMixture

end ProbabilityTheory

namespace InformationTheory

section KLDecompositions

private lemma countableOrCountablyGenerated_pi_fin {Θ X : Type*} [MeasurableSpace X]
    [h : MeasurableSpace.CountableOrCountablyGenerated Θ X] (T : ℕ) :
    MeasurableSpace.CountableOrCountablyGenerated (Fin T → Θ) X := by
  rcases h with hΘ | hX
  · exact ⟨Or.inl inferInstance⟩
  · exact ⟨Or.inr hX⟩

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- **Jaakkola–Jordan KL–mutual information identity** in `ℝ≥0∞`:
`klDiv (Q ∘ₘ ψ) P + channelMutualInfo ψ Q = ∫⁻ θ, klDiv (Q θ) P ∂ψ`. -/
theorem klDiv_comp_add_channelMutualInfo (Q : Kernel Θ X) [IsMarkovKernel Q]
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] (P : Measure X) [IsProbabilityMeasure P]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] :
    klDiv (Q ∘ₘ ψ) P + channelMutualInfo ψ Q = ∫⁻ θ, klDiv (Q θ) P ∂ψ := by
  rw [add_comm]; exact channelMutualInfo_add_klDiv_comp ψ Q P

/-- **Jaakkola–Jordan KL–mutual information identity** in `ℝ`: when `∫⁻ θ, klDiv (Q θ) P ∂ψ ≠ ∞`,
`(klDiv (Q ∘ₘ ψ) P).toReal` equals expected component KL minus `(channelMutualInfo ψ Q).toReal`.
-/
theorem toReal_klDiv_comp_eq_sub_channelMutualInfo (Q : Kernel Θ X) [IsMarkovKernel Q]
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] (P : Measure X) [IsProbabilityMeasure P]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (hfin : ∫⁻ θ, klDiv (Q θ) P ∂ψ ≠ ∞) :
    (klDiv (Q ∘ₘ ψ) P).toReal =
      (∫ θ, (klDiv (Q θ) P).toReal ∂ψ) - (channelMutualInfo ψ Q).toReal := by
  have hid := klDiv_comp_add_channelMutualInfo Q ψ P
  have h1 : klDiv (Q ∘ₘ ψ) P ≠ ∞ := fun htop ↦ hfin (by rw [← hid, htop, top_add])
  have h2 : channelMutualInfo ψ Q ≠ ∞ := fun htop ↦ hfin (by rw [← hid, htop, add_top])
  have hmeas : Measurable fun θ ↦ klDiv (Q θ) P := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv Q (Kernel.const Θ P)
  have htoReal := (integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin)).symm
  have hadd : (klDiv (Q ∘ₘ ψ) P).toReal + (channelMutualInfo ψ Q).toReal =
      (∫⁻ θ, klDiv (Q θ) P ∂ψ).toReal := by rw [← hid, ENNReal.toReal_add h1 h2]
  linarith

/-- **Unnormalized target log-likelihood-ratio shift**: for probability measures `m, P` with
`klDiv m P ≠ ∞` and `c ≠ 0`, `(klDiv m P).toReal = (∫ x, llr m (c • P) x ∂m) + Real.log c`. -/
theorem toReal_klDiv_eq_integral_llr_smul_add_log {m P : Measure X}
    [IsProbabilityMeasure m] [IsProbabilityMeasure P] (hmP : klDiv m P ≠ ∞)
    {c : ℝ≥0} (hc : c ≠ 0) :
    (klDiv m P).toReal = (∫ x, llr m (c • P) x ∂m) + Real.log c := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hmP
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (llr_smul_nnreal_right hac c hc),
    integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    sub_add_cancel]

/-- **Unnormalized target KL shift**: for probability measures `m, P` with `klDiv m P ≠ ∞` and
`c ≠ 0`, `(klDiv m P).toReal = (klDiv m (c • P)).toReal - ((c : ℝ) - 1) + Real.log c`. -/
theorem toReal_klDiv_eq_toReal_klDiv_smul_sub_add_log {m P : Measure X}
    [IsProbabilityMeasure m] [IsProbabilityMeasure P] (hmP : klDiv m P ≠ ∞)
    {c : ℝ≥0} (hc : c ≠ 0) :
    (klDiv m P).toReal = (klDiv m (c • P)).toReal - ((c : ℝ) - 1) + Real.log c := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hmP
  rw [toReal_klDiv_smul_right hac hint hc]; simp only [probReal_univ, mul_one]; ring

/-- **Pointwise convexity bound for empirical mixture KL divergence**:
`klDiv (empiricalMixtureMeasure Q θ) P ≤ (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, klDiv (Q (θ t)) P`. -/
theorem klDiv_empiricalMixtureMeasure_le (Q : Kernel Θ X) [IsMarkovKernel Q]
    {T : ℕ} [NeZero T] (θ : Fin T → Θ) (P : Measure X) [IsFiniteMeasure P] :
    klDiv (empiricalMixtureMeasure Q θ) P ≤ (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, klDiv (Q (θ t)) P := by
  have hw : ∑ _t : Fin T, (T : ℝ≥0)⁻¹ = 1 := by simp [NeZero.ne T]
  have hP : ∑ _t : Fin T, (T : ℝ≥0)⁻¹ • P = P := by rw [← Finset.sum_smul, hw, one_smul]
  have hQ : ∑ t : Fin T, (T : ℝ≥0)⁻¹ • Q (θ t) = empiricalMixtureMeasure Q θ := by
    rw [empiricalMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [uniformFinSimplex_weights, Measure.coe_nnreal_smul]
  have hle := klDiv_finset_sum_le (s := Finset.univ) hw (μ := fun t ↦ Q (θ t)) (ν := fun _ ↦ P)
  rw [hQ, hP] at hle; refine hle.trans_eq ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne T)), ENNReal.coe_natCast]

/-- **Expected convexity bound for empirical mixture KL divergence** under $\psi^{\otimes T}$. -/
theorem lintegral_klDiv_empiricalMixtureKernel_le (Q : Kernel Θ X) [IsMarkovKernel Q]
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] (P : Measure X) [IsFiniteMeasure P]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (T : ℕ) [NeZero T] :
    (∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) P ∂(Measure.pi fun _ : Fin T ↦ ψ)) ≤
      ∫⁻ θ₀ : Θ, klDiv (Q θ₀) P ∂ψ := by
  let μ : Measure (Fin T → Θ) := Measure.pi fun _ : Fin T ↦ ψ
  have hm₀ : Measurable fun θ₀ : Θ ↦ klDiv (Q θ₀) P := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv Q (Kernel.const Θ P)
  have hmt (t : Fin T) : Measurable fun θ : Fin T → Θ ↦ klDiv (Q (θ t)) P :=
    hm₀.comp (measurable_pi_apply t)
  calc (∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) P ∂μ)
      ≤ ∫⁻ θ : Fin T → Θ, ((T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, klDiv (Q (θ t)) P) ∂μ :=
        lintegral_mono fun θ ↦ by
          rw [empiricalMixtureKernel_apply]; exact klDiv_empiricalMixtureMeasure_le Q θ P
    _ = (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, ∫⁻ θ : Fin T → Θ, klDiv (Q (θ t)) P ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun t _ ↦ hmt t),
          lintegral_finsetSum _ fun t _ ↦ hmt t]
    _ = (T : ℝ≥0∞)⁻¹ * ∑ _t : Fin T, ∫⁻ θ₀ : Θ, klDiv (Q θ₀) P ∂ψ :=
        congrArg _ (Finset.sum_congr rfl fun t _ ↦
          (measurePreserving_eval (fun _ : Fin T ↦ ψ) t).lintegral_comp hm₀)
    _ = ∫⁻ θ₀ : Θ, klDiv (Q θ₀) P ∂ψ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne T))
            (ENNReal.natCast_ne_top T), one_mul]

/-- **Exact extended-real empirical mixture KL chain-rule decomposition** under
$\psi^{\otimes T}$. -/
theorem lintegral_klDiv_empiricalMixtureKernel (Q : Kernel Θ X) [IsMarkovKernel Q]
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] (P : Measure X) [IsProbabilityMeasure P]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (T : ℕ) [NeZero T] :
    (∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) P ∂(Measure.pi fun _ : Fin T ↦ ψ)) =
      klDiv (Q ∘ₘ ψ) P + ∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) (Q ∘ₘ ψ)
        ∂(Measure.pi fun _ : Fin T ↦ ψ) := by
  have : MeasurableSpace.CountableOrCountablyGenerated (Fin T → Θ) X :=
    countableOrCountablyGenerated_pi_fin T
  let μ : Measure (Fin T → Θ) := Measure.pi fun _ : Fin T ↦ ψ
  let κ : Kernel (Fin T → Θ) X := empiricalMixtureKernel Q T
  have hcomp : κ ∘ₘ μ = Q ∘ₘ ψ := comp_pi_empiricalMixtureKernel Q ψ T
  have h1 := channelMutualInfo_add_klDiv_comp μ κ P
  have h2 := channelMutualInfo_eq_lintegral_klDiv μ κ
  rw [hcomp] at h1 h2; rw [add_comm, h2] at h1; exact h1.symm

private lemma measure_pi_const_dirac (θ₀ : Θ) (T : ℕ) :
    (Measure.pi fun _ : Fin T ↦ Measure.dirac θ₀) = Measure.dirac (fun _ : Fin T ↦ θ₀) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (.univ_pi hs)]
  by_cases h : (fun _ : Fin T ↦ θ₀) ∈ Set.pi Set.univ s
  · simp [h, fun i : Fin T ↦ h i (Set.mem_univ i)]
  · simp only [Set.mem_univ_pi, not_forall] at h; rcases h with ⟨i₀, hi₀⟩
    have hpi : (fun _ : Fin T ↦ θ₀) ∉ Set.pi Set.univ s :=
      fun hm ↦ hi₀ (hm i₀ (Set.mem_univ i₀))
    rw [Set.indicator_of_notMem hpi]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀])).symm

/-- Under `Measure.dirac θ₀`, expected empirical-mixture KL divergence to `Q θ₀` vanishes. -/
theorem lintegral_klDiv_empiricalMixtureKernel_dirac_self (Q : Kernel Θ X) [IsMarkovKernel Q]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (θ₀ : Θ) (T : ℕ) [NeZero T] :
    (∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) (Q θ₀)
        ∂(Measure.pi fun _ : Fin T ↦ Measure.dirac θ₀)) = 0 := by
  have : MeasurableSpace.CountableOrCountablyGenerated (Fin T → Θ) X :=
    countableOrCountablyGenerated_pi_fin T
  have hm : Measurable fun θ : Fin T → Θ ↦ klDiv (empiricalMixtureKernel Q T θ) (Q θ₀) := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv (empiricalMixtureKernel Q T) (Kernel.const (Fin T → Θ) (Q θ₀))
  rw [measure_pi_const_dirac, lintegral_dirac' _ hm, empiricalMixtureKernel_apply,
    empiricalMixtureMeasure_const, klDiv_self]

/-- Under `Measure.dirac θ₀`, expected empirical-mixture KL divergence to `P` equals
`klDiv (Q θ₀) P`. -/
theorem lintegral_klDiv_empiricalMixtureKernel_dirac (Q : Kernel Θ X) [IsMarkovKernel Q]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (θ₀ : Θ) (P : Measure X)
    [IsFiniteMeasure P] (T : ℕ) [NeZero T] :
    (∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) P
        ∂(Measure.pi fun _ : Fin T ↦ Measure.dirac θ₀)) = klDiv (Q θ₀) P := by
  have : MeasurableSpace.CountableOrCountablyGenerated (Fin T → Θ) X :=
    countableOrCountablyGenerated_pi_fin T
  have hm : Measurable fun θ : Fin T → Θ ↦ klDiv (empiricalMixtureKernel Q T θ) P := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv (empiricalMixtureKernel Q T) (Kernel.const (Fin T → Θ) P)
  rw [measure_pi_const_dirac, lintegral_dirac' _ hm, empiricalMixtureKernel_apply,
    empiricalMixtureMeasure_const]

/-- **Real-valued empirical mixture KL chain-rule decomposition** when finite. -/
theorem integral_toReal_klDiv_empiricalMixtureKernel (Q : Kernel Θ X) [IsMarkovKernel Q]
    (ψ : Measure Θ) [IsProbabilityMeasure ψ] (P : Measure X) [IsProbabilityMeasure P]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (T : ℕ) [NeZero T]
    (hfin : (∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) P
        ∂(Measure.pi fun _ : Fin T ↦ ψ)) ≠ ∞) :
    (∫ θ : Fin T → Θ, (klDiv (empiricalMixtureKernel Q T θ) P).toReal
        ∂(Measure.pi fun _ : Fin T ↦ ψ)) =
      (klDiv (Q ∘ₘ ψ) P).toReal +
        ∫ θ : Fin T → Θ, (klDiv (empiricalMixtureKernel Q T θ) (Q ∘ₘ ψ)).toReal
          ∂(Measure.pi fun _ : Fin T ↦ ψ) := by
  have : MeasurableSpace.CountableOrCountablyGenerated (Fin T → Θ) X :=
    countableOrCountablyGenerated_pi_fin T
  have hid := lintegral_klDiv_empiricalMixtureKernel Q ψ P T
  have h1 : klDiv (Q ∘ₘ ψ) P ≠ ∞ := fun htop ↦ hfin (by rw [hid, htop, top_add])
  have h2 : (∫⁻ θ : Fin T → Θ, klDiv (empiricalMixtureKernel Q T θ) (Q ∘ₘ ψ)
      ∂(Measure.pi fun _ : Fin T ↦ ψ)) ≠ ∞ := fun htop ↦ hfin (by rw [hid, htop, add_top])
  have hm1 : Measurable fun θ : Fin T → Θ ↦ klDiv (empiricalMixtureKernel Q T θ) P := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv (empiricalMixtureKernel Q T) (Kernel.const (Fin T → Θ) P)
  have hm2 : Measurable fun θ : Fin T → Θ ↦ klDiv (empiricalMixtureKernel Q T θ) (Q ∘ₘ ψ) := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv (empiricalMixtureKernel Q T) (Kernel.const (Fin T → Θ) (Q ∘ₘ ψ))
  rw [← (integral_toReal hm1.aemeasurable (ae_lt_top hm1 hfin)).symm, hid,
    ENNReal.toReal_add h1 h2, (integral_toReal hm2.aemeasurable (ae_lt_top hm2 h2)).symm]

end KLDecompositions

section Witness

private lemma measure_pi_fin_one_eq_map {Θ : Type*} [MeasurableSpace Θ] (ψ : Measure Θ)
    [SigmaFinite ψ] : (Measure.pi fun _ : Fin 1 ↦ ψ) = ψ.map (fun x _ ↦ x) := by
  refine Measure.pi_eq (μ := fun _ : Fin 1 ↦ ψ) fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop : Measurable fun (x : Θ) (_ : Fin 1) ↦ x) (.univ_pi hs)]
  have hpre : (fun x : Θ ↦ fun _ : Fin 1 ↦ x) ⁻¹' Set.pi Set.univ s = s 0 := by
    ext x; simp [Fin.forall_fin_one]
  rw [hpre, Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]

private lemma klDiv_ne_top_of_ac_bool (μ ν : Measure Bool) [IsFiniteMeasure μ]
    (h : μ ≪ ν) : klDiv μ ν ≠ ∞ := by
  rw [klDiv_of_ac_of_integrable h Integrable.of_finite]; exact ENNReal.ofReal_ne_top

/-- Concrete `Bool` witness with strictly positive infinite-mixture KL divergence and strictly
positive empirical-mixture fluctuation divergence at $T = 1$. -/
theorem exists_bool_empiricalMixture_strict_klDiv_decomposition :
    ∃ (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q) (ψ P : Measure Bool)
      (_ : IsProbabilityMeasure ψ) (_ : IsProbabilityMeasure P),
      0 < (klDiv (Q ∘ₘ ψ) P).toReal ∧
      0 < (∫ θ : Fin 1 → Bool, (klDiv (empiricalMixtureKernel Q 1 θ) (Q ∘ₘ ψ)).toReal
        ∂(Measure.pi fun _ : Fin 1 ↦ ψ)) ∧
      (∫ θ : Fin 1 → Bool, (klDiv (empiricalMixtureKernel Q 1 θ) P).toReal
          ∂(Measure.pi fun _ : Fin 1 ↦ ψ)) =
        (klDiv (Q ∘ₘ ψ) P).toReal +
          ∫ θ : Fin 1 → Bool, (klDiv (empiricalMixtureKernel Q 1 θ) (Q ∘ₘ ψ)).toReal
            ∂(Measure.pi fun _ : Fin 1 ↦ ψ) := by
  let qTrue : Measure Bool := ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  let qFalse : Measure Bool := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  let Q : Kernel Bool Bool :=
    { toFun := fun b ↦ cond b qTrue qFalse, measurable' := .of_discrete }
  have hqT : qTrue Set.univ = 1 := by
    simp only [qTrue, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)
  have hqF : qFalse Set.univ = 1 := by
    simp only [qFalse, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)
  have hQ : IsMarkovKernel Q := ⟨fun b ↦ ⟨by cases b <;> dsimp [Q] <;> [exact hqF; exact hqT]⟩⟩
  let ψ : Measure Bool := qFalse; let P : Measure Bool := qFalse
  have hψ : IsProbabilityMeasure ψ := ⟨hqF⟩; have hP : IsProbabilityMeasure P := ⟨hqF⟩
  have hm_true : (Q ∘ₘ ψ) {true} = ((5 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [Measure.bind_apply (measurableSet_singleton true) (Kernel.aemeasurable _),
      lintegral_fintype]
    have h58 : ((3 / 4 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((5 / 8 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)
    simpa [Q, ψ, qTrue, qFalse] using h58
  have hm_ne_P : Q ∘ₘ ψ ≠ P := fun heq ↦ by
    have h1 := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) heq
    have h2 : (P {true}).toReal = 1 / 2 := by simp [P, qFalse]
    have h3 : ((Q ∘ₘ ψ) {true}).toReal = 5 / 8 := by rw [hm_true]; norm_num
    linarith
  have hac_bool (μ ν : Measure Bool) (hν : ∀ b, ν {b} ≠ 0) : μ ≪ ν := fun s hνs ↦ by
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩; · simp
    exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hb) hνs) (hν b)
  have hm_pos (b : Bool) : (Q ∘ₘ ψ) {b} ≠ 0 := by
    cases b
    · rw [Measure.bind_apply (measurableSet_singleton false) (Kernel.aemeasurable _),
        lintegral_fintype]; simp [Q, ψ, qTrue, qFalse]
    · rw [hm_true]; simp
  have hP_pos (b : Bool) : P {b} ≠ 0 := by cases b <;> simp [P, qFalse]
  refine ⟨Q, hQ, ψ, P, hψ, hP, ENNReal.toReal_pos (mt klDiv_eq_zero_iff.mp hm_ne_P)
    (klDiv_ne_top_of_ac_bool _ _ (hac_bool _ _ hP_pos)), ?_, ?_⟩
  · have hvar_eq : (∫ θ : Fin 1 → Bool, (klDiv (empiricalMixtureKernel Q 1 θ) (Q ∘ₘ ψ)).toReal
        ∂(Measure.pi fun _ : Fin 1 ↦ ψ)) = (channelMutualInfo ψ Q).toReal := by
      rw [measure_pi_fin_one_eq_map ψ, integral_map (by fun_prop)
        Measurable.of_discrete.aestronglyMeasurable]
      simp_rw [empiricalMixtureKernel_apply, empiricalMixtureMeasure_one]
      have hm : Measurable fun b ↦ klDiv (Q b) (Q ∘ₘ ψ) := by
        simpa only [Kernel.const_apply] using
          Kernel.measurable_klDiv Q (Kernel.const Bool (Q ∘ₘ ψ))
      have hfin : (∫⁻ b, klDiv (Q b) (Q ∘ₘ ψ) ∂ψ) ≠ ∞ := by
        rw [lintegral_fintype]
        exact ENNReal.sum_ne_top.mpr fun b _ ↦ ENNReal.mul_ne_top
          (klDiv_ne_top_of_ac_bool (Q b) (Q ∘ₘ ψ) (hac_bool _ _ hm_pos)) (measure_ne_top ψ {b})
      rw [channelMutualInfo_eq_lintegral_klDiv ψ Q,
        ← integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
    have hmi_ne : channelMutualInfo ψ Q ≠ 0 := fun hzero ↦ by
      have hae := (channelMutualInfo_eq_zero_iff_ae_eq (μ := ψ) (κ := Q)).mp hzero
      have hqt : Q true = Q ∘ₘ ψ := by
        by_contra hne
        have hle : ψ {true} ≤ ψ {b | Q b ≠ Q ∘ₘ ψ} :=
          measure_mono (Set.singleton_subset_iff.mpr hne)
        rw [ae_iff.mp hae] at hle; simp [ψ, qFalse] at hle
      have h1 := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) hqt
      have h2 : (Q true {true}).toReal = 3 / 4 := by simp [Q, qTrue]
      have h3 : ((Q ∘ₘ ψ) {true}).toReal = 5 / 8 := by rw [hm_true]; norm_num
      linarith
    have hfin : channelMutualInfo ψ Q ≠ ∞ := by
      rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype]
      exact ENNReal.sum_ne_top.mpr fun b _ ↦ ENNReal.mul_ne_top
        (klDiv_ne_top_of_ac_bool (Q b) (Q ∘ₘ ψ) (hac_bool _ _ hm_pos)) (measure_ne_top ψ {b})
    rw [hvar_eq]; exact ENNReal.toReal_pos hmi_ne hfin
  · refine integral_toReal_klDiv_empiricalMixtureKernel Q ψ P 1 ?_
    rw [lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun θ _ ↦ ENNReal.mul_ne_top
      (klDiv_ne_top_of_ac_bool (empiricalMixtureKernel Q 1 θ) P (hac_bool _ _ hP_pos))
      (measure_ne_top (Measure.pi fun _ : Fin 1 ↦ ψ) {θ})

end Witness

section Concavity

private lemma isProbabilityMeasure_ennreal_smul_add {Θ : Type*} [MeasurableSpace Θ]
    (ψ₁ ψ₂ : Measure Θ) [IsProbabilityMeasure ψ₁] [IsProbabilityMeasure ψ₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂) :=
  ⟨by simp [add_apply, smul_apply, ← ENNReal.coe_add, hab]⟩

private lemma klDiv_left_smul_add_ne_top {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ≥0} (hab : a + b = 1) (ha : a ≠ 0) :
    klDiv μ ((a : ℝ≥0∞) • μ + (b : ℝ≥0∞) • ν) ≠ ∞ := by
  let ρ : Measure X := (a : ℝ≥0∞) • μ + (b : ℝ≥0∞) • ν
  have hρ : IsProbabilityMeasure ρ := isProbabilityMeasure_ennreal_smul_add μ ν hab
  have hμρ : μ ≪ ρ := (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr ha)).trans
    (Measure.absolutelyContinuous_of_le fun _ ↦ le_self_add)
  have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  have ha_le_one : (a : ℝ) ≤ 1 := by
    have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    linarith [b.coe_nonneg]
  set c : ℝ := (a : ℝ)⁻¹
  have hc_ge_one : 1 ≤ c := (one_le_inv₀ ha_pos).mpr ha_le_one
  have hrn_le : ∀ᵐ x ∂ρ, (μ.rnDeriv ρ x).toReal ≤ c := by
    have hρ_eq : ρ = a • μ + b • ν := by simp [ρ, Measure.coe_nnreal_smul]
    filter_upwards [hρ_eq ▸ Measure.rnDeriv_add' (a • μ) (b • ν) ρ,
      Measure.rnDeriv_smul_left' μ ρ a, Measure.rnDeriv_smul_left' ν ρ b, ρ.rnDeriv_self,
      Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ] with x hadd hμ hν hself hμlt hνlt
    simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hμ hν
    have h1' := congrArg ENNReal.toReal
      (show (a : ℝ≥0∞) * μ.rnDeriv ρ x + (b : ℝ≥0∞) * ν.rnDeriv ρ x = 1 by
        rw [← hμ, ← hν, ← hadd, hself])
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμlt.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hνlt.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_one] at h1'
    have hle_one : (a : ℝ) * (μ.rnDeriv ρ x).toReal ≤ 1 := by
      linarith [mul_nonneg b.coe_nonneg (ENNReal.toReal_nonneg (a := ν.rnDeriv ρ x))]
    have hle_inv := (le_inv_mul_iff₀ ha_pos).mpr hle_one
    rwa [mul_one] at hle_inv
  have hklFun_le (r : ℝ) (hr0 : 0 ≤ r) (hrc : r ≤ c) : klFun r ≤ c * Real.log c + 1 := by
    rw [klFun_apply]
    rcases le_or_gt r 1 with hr1 | hr1
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0 (Real.log_nonpos hr0 hr1),
        Real.log_nonneg hc_ge_one]
    · have hmul := (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hr1) hrc)
        hr0).trans (mul_le_mul_of_nonneg_right hrc (Real.log_nonneg hc_ge_one))
      linarith
  rw [klDiv_eq_lintegral_klFun_of_ac hμρ]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (c * Real.log c + 1)) ENNReal.ofReal_ne_top ?_
  calc (∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ρ x).toReal) ∂ρ)
      ≤ ∫⁻ _, ENNReal.ofReal (c * Real.log c + 1) ∂ρ :=
        lintegral_mono_ae (hrn_le.mono fun _ hx ↦
          ENNReal.ofReal_le_ofReal (hklFun_le _ ENNReal.toReal_nonneg hx))
    _ = ENNReal.ofReal (c * Real.log c + 1) := by rw [lintegral_const, measure_univ, mul_one]

/-- **Real-valued two-point mixture excess identity for `channelMutualInfo`** when both input
laws have finite mutual information across `Q`. -/
theorem channelMutualInfo_mix_eq {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    (ψ₁ ψ₂ : Measure Θ) [IsProbabilityMeasure ψ₁] [IsProbabilityMeasure ψ₂]
    (Q : Kernel Θ X) [IsMarkovKernel Q] {a b : ℝ≥0} (hab : a + b = 1)
    (hfin₁ : channelMutualInfo ψ₁ Q ≠ ∞) (hfin₂ : channelMutualInfo ψ₂ Q ≠ ∞) :
    (channelMutualInfo ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂) Q).toReal =
      (a : ℝ) * (channelMutualInfo ψ₁ Q).toReal + (b : ℝ) * (channelMutualInfo ψ₂ Q).toReal +
        (a : ℝ) * (klDiv (Q ∘ₘ ψ₁) (Q ∘ₘ ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂))).toReal +
        (b : ℝ) * (klDiv (Q ∘ₘ ψ₂) (Q ∘ₘ ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂))).toReal := by
  let ψm : Measure Θ := (a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂
  have hcomp_m : Q ∘ₘ ψm = (a : ℝ≥0∞) • (Q ∘ₘ ψ₁) + (b : ℝ≥0∞) • (Q ∘ₘ ψ₂) := by
    rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul]
  have hch := channelMutualInfo_smul_add_smul_eq ψ₁ ψ₂ Q hab
  change channelMutualInfo ψm Q =
    (a : ℝ≥0∞) * (channelMutualInfo ψ₁ Q + klDiv (Q ∘ₘ ψ₁) (Q ∘ₘ ψm)) +
      (b : ℝ≥0∞) * (channelMutualInfo ψ₂ Q + klDiv (Q ∘ₘ ψ₂) (Q ∘ₘ ψm)) at hch
  have hsub₁ : (a : ℝ≥0∞) * (channelMutualInfo ψ₁ Q + klDiv (Q ∘ₘ ψ₁) (Q ∘ₘ ψm)) ≠ ∞ ∧
      ((a : ℝ≥0∞) * (channelMutualInfo ψ₁ Q + klDiv (Q ∘ₘ ψ₁) (Q ∘ₘ ψm))).toReal =
        (a : ℝ) * (channelMutualInfo ψ₁ Q).toReal +
          (a : ℝ) * (klDiv (Q ∘ₘ ψ₁) (Q ∘ₘ ψm)).toReal := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    have hkl₁ : klDiv (Q ∘ₘ ψ₁) (Q ∘ₘ ψm) ≠ ∞ := by
      rw [hcomp_m]; exact klDiv_left_smul_add_ne_top (Q ∘ₘ ψ₁) (Q ∘ₘ ψ₂) hab ha
    refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hfin₁, hkl₁⟩), ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hfin₁ hkl₁, mul_add]
  have hsub₂ : (b : ℝ≥0∞) * (channelMutualInfo ψ₂ Q + klDiv (Q ∘ₘ ψ₂) (Q ∘ₘ ψm)) ≠ ∞ ∧
      ((b : ℝ≥0∞) * (channelMutualInfo ψ₂ Q + klDiv (Q ∘ₘ ψ₂) (Q ∘ₘ ψm))).toReal =
        (b : ℝ) * (channelMutualInfo ψ₂ Q).toReal +
          (b : ℝ) * (klDiv (Q ∘ₘ ψ₂) (Q ∘ₘ ψm)).toReal := by
    rcases eq_or_ne b 0 with rfl | hb; · simp
    have hkl₂ : klDiv (Q ∘ₘ ψ₂) (Q ∘ₘ ψm) ≠ ∞ := by
      rw [hcomp_m, add_comm]
      exact klDiv_left_smul_add_ne_top (Q ∘ₘ ψ₂) (Q ∘ₘ ψ₁) (add_comm a b ▸ hab) hb
    refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hfin₂, hkl₂⟩), ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hfin₂ hkl₂, mul_add]
  rw [hch, ENNReal.toReal_add hsub₁.1 hsub₂.1, hsub₁.2, hsub₂.2]; ring

/-- **Real-valued concavity of channel mutual information** in the mixing law. -/
theorem le_channelMutualInfo_mix {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    (ψ₁ ψ₂ : Measure Θ) [IsProbabilityMeasure ψ₁] [IsProbabilityMeasure ψ₂]
    (Q : Kernel Θ X) [IsMarkovKernel Q] {a b : ℝ≥0} (hab : a + b = 1)
    (hfin₁ : channelMutualInfo ψ₁ Q ≠ ∞) (hfin₂ : channelMutualInfo ψ₂ Q ≠ ∞) :
    (a : ℝ) * (channelMutualInfo ψ₁ Q).toReal + (b : ℝ) * (channelMutualInfo ψ₂ Q).toReal ≤
      (channelMutualInfo ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂) Q).toReal := by
  rw [channelMutualInfo_mix_eq ψ₁ ψ₂ Q hab hfin₁ hfin₂]
  linarith [mul_nonneg a.coe_nonneg (ENNReal.toReal_nonneg (a := klDiv (Q ∘ₘ ψ₁)
    (Q ∘ₘ ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂)))),
    mul_nonneg b.coe_nonneg (ENNReal.toReal_nonneg (a := klDiv (Q ∘ₘ ψ₂)
    (Q ∘ₘ ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂))))]

private lemma scalar_mul_log_mix_eq_klFun {a b x₁ x₂ : ℝ} (hab : a + b = 1)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hu_pos : 0 < a * x₁ + b * x₂) :
    a * (x₁ * Real.log x₁) + b * (x₂ * Real.log x₂) -
        (a * x₁ + b * x₂) * Real.log (a * x₁ + b * x₂) =
      a * (a * x₁ + b * x₂) * klFun (x₁ / (a * x₁ + b * x₂)) +
        b * (a * x₁ + b * x₂) * klFun (x₂ / (a * x₁ + b * x₂)) := by
  set u := a * x₁ + b * x₂
  have hterm (x : ℝ) (hx : 0 ≤ x) : u * ((x / u) * Real.log (x / u) + 1 - x / u) =
      x * Real.log x - x * Real.log u + (u - x) := by
    rcases hx.eq_or_lt with rfl | hx_pos; · simp
    rw [Real.log_div hx_pos.ne' hu_pos.ne']; field_simp [hu_pos.ne']; ring
  rw [klFun_apply, klFun_apply, mul_assoc a u _, hterm x₁ hx₁, mul_assoc b u _, hterm x₂ hx₂]
  have hu_eq : a * (u - x₁) + b * (u - x₂) = 0 := by
    have h1 : a * (u - x₁) + b * (u - x₂) = (a + b) * u - u := by
      change a * (u - x₁) + b * (u - x₂) = (a + b) * u - (a * x₁ + b * x₂); ring
    rw [h1, hab, one_mul, sub_self]
  linarith

private lemma scalar_mul_log_mix_gap_nonneg {a b x₁ x₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    0 ≤ a * (x₁ * Real.log x₁) + b * (x₂ * Real.log x₂) -
      (a * x₁ + b * x₂) * Real.log (a * x₁ + b * x₂) := by
  set u := a * x₁ + b * x₂
  rcases (by positivity : 0 ≤ u).eq_or_lt with hu0 | hu_pos
  · have h1 : a * (x₁ * Real.log x₁) = 0 := by
      rcases mul_eq_zero.mp (by nlinarith : a * x₁ = 0) with rfl | rfl <;> simp
    have h2 : b * (x₂ * Real.log x₂) = 0 := by
      rcases mul_eq_zero.mp (by nlinarith : b * x₂ = 0) with rfl | rfl <;> simp
    simp [← hu0, h1, h2]
  · rw [scalar_mul_log_mix_eq_klFun hab hx₁ hx₂ hu_pos]
    exact add_nonneg
      (mul_nonneg (mul_nonneg ha hu_pos.le) (klFun_nonneg (div_nonneg hx₁ hu_pos.le)))
      (mul_nonneg (mul_nonneg hb hu_pos.le) (klFun_nonneg (div_nonneg hx₂ hu_pos.le)))

private lemma scalar_mul_log_mix_eq_iff {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    a * (x₁ * Real.log x₁) + b * (x₂ * Real.log x₂) -
        (a * x₁ + b * x₂) * Real.log (a * x₁ + b * x₂) = 0 ↔ x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · set u := a * x₁ + b * x₂
    rcases (by positivity : 0 ≤ u).eq_or_lt with hu0 | hu_pos
    · rw [(mul_eq_zero.mp (by nlinarith : a * x₁ = 0)).resolve_left ha.ne',
        (mul_eq_zero.mp (by nlinarith : b * x₂ = 0)).resolve_left hb.ne']
    · rw [scalar_mul_log_mix_eq_klFun hab hx₁ hx₂ hu_pos] at h
      have hkl₁ := mul_nonneg (mul_nonneg ha.le hu_pos.le)
        (klFun_nonneg (div_nonneg hx₁ hu_pos.le))
      have hkl₂ := mul_nonneg (mul_nonneg hb.le hu_pos.le)
        (klFun_nonneg (div_nonneg hx₂ hu_pos.le))
      have h1 : x₁ / u = 1 := (klFun_eq_zero_iff (div_nonneg hx₁ hu_pos.le)).mp
        ((mul_eq_zero.mp (by linarith : a * u * klFun (x₁ / u) = 0)).resolve_left
          (mul_pos ha hu_pos).ne')
      have h2 : x₂ / u = 1 := (klFun_eq_zero_iff (div_nonneg hx₂ hu_pos.le)).mp
        ((mul_eq_zero.mp (by linarith : b * u * klFun (x₂ / u) = 0)).resolve_left
          (mul_pos hb hu_pos).ne')
      rw [(div_eq_one_iff_eq hu_pos.ne').mp h1, (div_eq_one_iff_eq hu_pos.ne').mp h2]
  · subst h
    simp_rw [show a * x₁ + b * x₁ = x₁ by linear_combination x₁ * hab]
    linear_combination (x₁ * Real.log x₁) * hab

private lemma scalar_mul_log_mix_lower {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    -(a * |x₁ * Real.log x₁| + b * |x₂ * Real.log x₂| +
        (a * |Real.log a|) * x₁ + (b * |Real.log b|) * x₂) ≤
      (a * x₁ + b * x₂) * Real.log (a * x₁ + b * x₂) := by
  set u := a * x₁ + b * x₂
  rcases le_total 1 u with hu1 | hu1
  · refine (?_ : _ ≤ (0 : ℝ)).trans (mul_nonneg (by positivity) (Real.log_nonneg hu1))
    linarith [show 0 ≤ a * |x₁ * Real.log x₁| + b * |x₂ * Real.log x₂| +
      (a * |Real.log a|) * x₁ + (b * |Real.log b|) * x₂ by positivity]
  · have hstep (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (hle : c * x ≤ u) :
        -(c * |x * Real.log x| + (c * |Real.log c|) * x) ≤ c * x * Real.log u := by
      rcases hx.eq_or_lt with rfl | hx_pos; · simp
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hc hx_pos) hle)
        (mul_pos hc hx_pos).le
      rw [Real.log_mul hc.ne' hx_pos.ne',
        show c * x * (Real.log c + Real.log x) = c * (x * Real.log x) + (c * Real.log c) * x by
          ring] at h1
      have ha1 := mul_le_mul_of_nonneg_left (neg_abs_le (x * Real.log x)) hc.le
      have ha2 : -((c * |Real.log c|) * x) ≤ (c * Real.log c) * x := by
        nlinarith [neg_abs_le (Real.log c), mul_pos hc hx_pos]
      linarith
    have hu_eq : u * Real.log u = a * x₁ * Real.log u + b * x₂ * Real.log u := by
      change (a * x₁ + b * x₂) * Real.log u = a * x₁ * Real.log u + b * x₂ * Real.log u; ring
    linarith [hstep a x₁ ha hx₁ (by linarith [mul_nonneg hb.le hx₂]),
      hstep b x₂ hb hx₂ (by linarith [mul_nonneg ha.le hx₁])]

/-- **Strict concavity of relative differential entropy**: for a $\sigma$-finite reference measure
`refΘ`, distinct probability measures `ψ₁ ≠ ψ₂` with finite relative differential entropy, and
weights `a, b > 0` with `a + b = 1`,
`(a : ℝ) * (relDiffEntropy refΘ ψ₁).toReal + (b : ℝ) * (relDiffEntropy refΘ ψ₂).toReal <
  (relDiffEntropy refΘ ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂)).toReal`. -/
theorem relDiffEntropy_mix_strict_lt {Θ : Type*} [MeasurableSpace Θ]
    (refΘ : Measure Θ) [SigmaFinite refΘ] (ψ₁ ψ₂ : Measure Θ)
    [IsProbabilityMeasure ψ₁] [IsProbabilityMeasure ψ₂] (hne : ψ₁ ≠ ψ₂)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h1_top : relDiffEntropy refΘ ψ₁ ≠ ⊤) (h1_bot : relDiffEntropy refΘ ψ₁ ≠ ⊥)
    (h2_top : relDiffEntropy refΘ ψ₂ ≠ ⊤) (h2_bot : relDiffEntropy refΘ ψ₂ ≠ ⊥) :
    (a : ℝ) * (relDiffEntropy refΘ ψ₁).toReal + (b : ℝ) * (relDiffEntropy refΘ ψ₂).toReal <
      (relDiffEntropy refΘ ((a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂)).toReal := by
  have hac₁ : ψ₁ ≪ refΘ := fun s hs ↦ by
    by_contra h0; exact h1_bot (relDiffEntropy_of_not_absolutelyContinuous fun h ↦ h0 (h hs))
  have hac₂ : ψ₂ ≪ refΘ := fun s hs ↦ by
    by_contra h0; exact h2_bot (relDiffEntropy_of_not_absolutelyContinuous fun h ↦ h0 (h hs))
  have hint₁ : Integrable (fun θ ↦ (ψ₁.rnDeriv refΘ θ).toReal *
      Real.log (ψ₁.rnDeriv refΘ θ).toReal) refΘ :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac₁).mpr
      ⟨fun h ↦ h1_bot (by simp [relDiffEntropy_def, h]),
        fun h ↦ h1_top (by simp [relDiffEntropy_def, h])⟩
  have hint₂ : Integrable (fun θ ↦ (ψ₂.rnDeriv refΘ θ).toReal *
      Real.log (ψ₂.rnDeriv refΘ θ).toReal) refΘ :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac₂).mpr
      ⟨fun h ↦ h2_bot (by simp [relDiffEntropy_def, h]),
        fun h ↦ h2_top (by simp [relDiffEntropy_def, h])⟩
  let ψm : Measure Θ := (a : ℝ≥0∞) • ψ₁ + (b : ℝ≥0∞) • ψ₂
  have hac_m : ψm ≪ refΘ := (hac₁.smul_left _).add_left (hac₂.smul_left _)
  let ρ₁ : Θ → ℝ := fun θ ↦ (ψ₁.rnDeriv refΘ θ).toReal
  let ρ₂ : Θ → ℝ := fun θ ↦ (ψ₂.rnDeriv refΘ θ).toReal
  let ρm : Θ → ℝ := fun θ ↦ (ψm.rnDeriv refΘ θ).toReal
  have hrn_m : ρm =ᵐ[refΘ] fun θ ↦ (a : ℝ) * ρ₁ θ + (b : ℝ) * ρ₂ θ := by
    filter_upwards [Measure.rnDeriv_add ((a : ℝ≥0) • ψ₁) ((b : ℝ≥0) • ψ₂) refΘ,
      Measure.rnDeriv_smul_left ψ₁ refΘ a, Measure.rnDeriv_smul_left ψ₂ refΘ b,
      Measure.rnDeriv_ne_top ψ₁ refΘ, Measure.rnDeriv_ne_top ψ₂ refΘ]
      with θ h1 h2 h3 hne1 hne2
    change ((((a : ℝ≥0) • ψ₁ + (b : ℝ≥0) • ψ₂).rnDeriv refΘ) θ).toReal =
      (a : ℝ) * ρ₁ θ + (b : ℝ) * ρ₂ θ
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hne1)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hne2),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have ha_real : (0 : ℝ) < a := NNReal.coe_pos.mpr ha
  have hb_real : (0 : ℝ) < b := NNReal.coe_pos.mpr hb
  have hint_m : Integrable (fun θ ↦ ρm θ * Real.log (ρm θ)) refΘ := by
    have hm1 : Measurable fun θ ↦ (ψm.rnDeriv refΘ θ).toReal :=
      (Measure.measurable_rnDeriv ψm refΘ).ennreal_toReal
    have hdom : Integrable (fun θ ↦ (a : ℝ) * |ρ₁ θ * Real.log (ρ₁ θ)| +
        (b : ℝ) * |ρ₂ θ * Real.log (ρ₂ θ)| + ((a : ℝ) * |Real.log a|) * ρ₁ θ +
        ((b : ℝ) * |Real.log b|) * ρ₂ θ) refΘ :=
      (((hint₁.abs.const_mul _).add (hint₂.abs.const_mul _)).add
        ((Measure.integrable_toReal_rnDeriv (μ := ψ₁) (ν := refΘ)).const_mul _)).add
        ((Measure.integrable_toReal_rnDeriv (μ := ψ₂) (ν := refΘ)).const_mul _)
    refine Integrable.mono' hdom (hm1.mul (Real.measurable_log.comp hm1)).aestronglyMeasurable ?_
    filter_upwards [hrn_m] with θ hθ
    rw [Real.norm_eq_abs, hθ]
    have hup := scalar_mul_log_mix_gap_nonneg ha_real.le hb_real.le hab_real
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (x₁ := ρ₁ θ) (x₂ := ρ₂ θ)
    have hlo := scalar_mul_log_mix_lower ha_real hb_real
      (ENNReal.toReal_nonneg (a := ψ₁.rnDeriv refΘ θ))
      (ENNReal.toReal_nonneg (a := ψ₂.rnDeriv refΘ θ))
    have hp1 : 0 ≤ ((a : ℝ) * |Real.log a|) * ρ₁ θ := by positivity
    have hp2 : 0 ≤ ((b : ℝ) * |Real.log b|) * ρ₂ θ := by positivity
    refine abs_le.mpr ⟨by linarith, ?_⟩
    nlinarith [le_abs_self (ρ₁ θ * Real.log (ρ₁ θ)), le_abs_self (ρ₂ θ * Real.log (ρ₂ θ))]
  let gap : Θ → ℝ := fun θ ↦ (a : ℝ) * (ρ₁ θ * Real.log (ρ₁ θ)) +
    (b : ℝ) * (ρ₂ θ * Real.log (ρ₂ θ)) - ρm θ * Real.log (ρm θ)
  have hint_gap : Integrable gap refΘ :=
    ((hint₁.const_mul _).add (hint₂.const_mul _)).sub hint_m
  have hgap_nonneg : ∀ᵐ θ ∂refΘ, 0 ≤ gap θ := hrn_m.mono fun θ hθ ↦ by
    simp only [gap, hθ]
    exact scalar_mul_log_mix_gap_nonneg ha_real.le hb_real.le hab_real
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hgap_pos : 0 < ∫ θ, gap θ ∂refΘ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hgap_nonneg) fun hzero ↦ hne ?_
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hgap_nonneg hint_gap).mp hzero.symm
    have hae_rn : ψ₁.rnDeriv refΘ =ᵐ[refΘ] ψ₂.rnDeriv refΘ := by
      filter_upwards [hae_zero, hrn_m, Measure.rnDeriv_ne_top ψ₁ refΘ,
        Measure.rnDeriv_ne_top ψ₂ refΘ] with θ hgap0 hθ hne1 hne2
      simp only [gap, Pi.zero_apply, hθ] at hgap0
      exact (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp
        ((scalar_mul_log_mix_eq_iff ha_real hb_real hab_real
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hgap0)
    rw [← Measure.withDensity_rnDeriv_eq ψ₁ refΘ hac₁,
      ← Measure.withDensity_rnDeriv_eq ψ₂ refΘ hac₂]
    exact withDensity_congr_ae hae_rn
  have hint_ab : Integrable (fun θ ↦ (a : ℝ) * (ρ₁ θ * Real.log (ρ₁ θ)) +
      (b : ℝ) * (ρ₂ θ * Real.log (ρ₂ θ))) refΘ :=
    (hint₁.const_mul (a : ℝ)).add (hint₂.const_mul (b : ℝ))
  have hint_eq : ∫ θ, gap θ ∂refΘ = (a : ℝ) * (∫ θ, ρ₁ θ * Real.log (ρ₁ θ) ∂refΘ) +
      (b : ℝ) * (∫ θ, ρ₂ θ * Real.log (ρ₂ θ) ∂refΘ) - ∫ θ, ρm θ * Real.log (ρm θ) ∂refΘ := by
    change ∫ θ, (((a : ℝ) * (ρ₁ θ * Real.log (ρ₁ θ)) + (b : ℝ) * (ρ₂ θ * Real.log (ρ₂ θ))) -
      ρm θ * Real.log (ρm θ)) ∂refΘ = _
    rw [integral_sub hint_ab hint_m,
      integral_add (hint₁.const_mul (a : ℝ)) (hint₂.const_mul (b : ℝ)),
      integral_const_mul, integral_const_mul]
  rw [hint_eq] at hgap_pos
  change (a : ℝ) * (relDiffEntropy refΘ ψ₁).toReal + (b : ℝ) * (relDiffEntropy refΘ ψ₂).toReal <
    (relDiffEntropy refΘ ψm).toReal
  rw [relDiffEntropy_of_integrable hac₁ hint₁, relDiffEntropy_of_integrable hac₂ hint₂,
    relDiffEntropy_of_integrable hac_m hint_m, EReal.toReal_coe, EReal.toReal_coe,
    EReal.toReal_coe]
  linarith

end Concavity

end InformationTheory
