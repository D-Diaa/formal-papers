module

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import PaperLib.Probability.Kernel.CondExpKernel
public import Mathlib.Probability.HasCondDistrib
public import TauCeti.Probability.Exchangeability.Basic

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Exchangeability.Map

/-!
# Measure-Valued Pólya Urn Sequences and Reversible Idempotent Kernels

This module formalizes reversible idempotent reinforcement kernels and measure-valued Pólya urn
sequences, introducing measure-valued Pólya urn sequences (`PaperLib.ProbabilityTheory.IsMVPS`),
the normalized MVPS predictive kernel (`PaperLib.ProbabilityTheory.mvpsPredictiveKernel`) and
affine predictive mixture kernel (`PaperLib.ProbabilityTheory.affinePredictiveKernel`), kernel
reversibility (`PaperLib.ProbabilityTheory.IsReversible`), the invariant sub-$\sigma$-algebra
(`PaperLib.ProbabilityTheory.invariantSigmaAlgebra`), and the conditional representation theorem
for exchangeable probability-kernel MVPS processes.

## Main declarations

- `PaperLib.ProbabilityTheory.mvpsPredictiveKernel`,
  `PaperLib.ProbabilityTheory.affinePredictiveKernel`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_mvpsPredictiveKernel`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_affinePredictiveKernel`,
  `PaperLib.ProbabilityTheory.mvpsPredictiveKernel_eq_affinePredictiveKernel`: normalized MVPS and
  affine predictive transition kernels and their Markov and balanced-weight equivalence properties.
- `PaperLib.ProbabilityTheory.IsMVPS`,
  `PaperLib.ProbabilityTheory.hasCondDistrib_iff_forall_condExp`,
  `PaperLib.ProbabilityTheory.isMVPS_iff_affine`,
  `PaperLib.ProbabilityTheory.isMVPS_const_of_iIndepFun`: measure-valued Pólya urn sequence
  predicate, conditional disintegration equivalence against conditional expectations, affine
  predictive equivalence, i.i.d. specialization, Ionescu–Tulcea existence
  (`PaperLib.ProbabilityTheory.exists_isMVPS_measure`), and positive/negative witnesses.
- `PaperLib.ProbabilityTheory.IsReversible`,
  `PaperLib.ProbabilityTheory.isReversible_iff_setLIntegral`,
  `PaperLib.ProbabilityTheory.isReversible_iff_setIntegral`,
  `PaperLib.ProbabilityTheory.IsReversible.comp_eq_self`: kernel reversibility with respect to a
  reference measure and stationarity.
- `PaperLib.ProbabilityTheory.invariantSigmaAlgebra`,
  `PaperLib.ProbabilityTheory.invariantSigmaAlgebra_le`,
  `PaperLib.ProbabilityTheory.measurableSet_invariantSigmaAlgebra_iff`: invariant
  sub-$\sigma$-algebra of a Markov kernel.
- `PaperLib.ProbabilityTheory.ae_eq_condExpKernel_invariantSigmaAlgebra`,
  `PaperLib.ProbabilityTheory.isReversible_of_isMVPS`,
  `PaperLib.ProbabilityTheory.isReversible_and_isAEIdempotent_of_isMVPS`,
  `PaperLib.ProbabilityTheory.exists_condExpKernel_of_isMVPS`,
  `PaperLib.ProbabilityTheory.kernelToProba`,
  `PaperLib.ProbabilityTheory.ae_map_kernelToProba_eq_dirac`,
  `PaperLib.ProbabilityTheory.hasCondDistrib_kernelToProba_affinePredictiveKernel`,
  `PaperLib.ProbabilityTheory.exchangeable_kernelToProba`,
  `PaperLib.ProbabilityTheory.isMVPS_kernelToProba_of_exchangeable`,
  `PaperLib.ProbabilityTheory.isMVPS_kernelToProba_of_polish`: conditional representation of
  reversible almost-everywhere idempotent Markov kernels, exchangeability-induced reversibility
  and idempotence for MVPS processes, and reduction of the measure-valued process $(R_{X_n})$ to
  an empirical-measure predictive rule.
-/

public section

section PredictiveKernels

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

variable {α : Type*} [MeasurableSpace α]

/-- The normalized **MVPS predictive kernel**
$\Pi^{\mathrm{MVPS}}_{n, \theta, \nu, R}(x; B) =
(\theta\,\nu(B) + \sum_{i=0}^{n-1} R_{x_i}(B)) /
(\theta + \sum_{i=0}^{n-1} R_{x_i}(\alpha))$ on `(Fin n → α) → Measure α`. -/
noncomputable def mvpsPredictiveKernel (n : ℕ) (θ : ℝ) (ν : Measure α) (R : Kernel α α) :
    Kernel (Fin n → α) α where
  toFun x := (ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ)⁻¹ •
    (ENNReal.ofReal θ • ν + ∑ i : Fin n, R (x i))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have h_eq : (fun x : Fin n → α ↦
        ((ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ)⁻¹ •
          (ENNReal.ofReal θ • ν + ∑ i : Fin n, R (x i))) B) =
        fun x ↦ (ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ)⁻¹ *
          (ENNReal.ofReal θ * ν B + ∑ i : Fin n, R (x i) B) := by
      ext x
      simp [smul_eq_mul, mul_add]
    rw [h_eq]
    have h_univ : Measurable fun x : Fin n → α ↦
        ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ :=
      measurable_const.add (Finset.measurable_sum univ fun i _ ↦
        (R.measurable_coe MeasurableSet.univ).comp (measurable_pi_apply i))
    have h_num : Measurable fun x : Fin n → α ↦
        ENNReal.ofReal θ * ν B + ∑ i : Fin n, R (x i) B :=
      measurable_const.add (Finset.measurable_sum univ fun i _ ↦
        (R.measurable_coe hB).comp (measurable_pi_apply i))
    exact h_univ.inv.mul h_num

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.mvpsPredictiveKernel`. -/
lemma mvpsPredictiveKernel_def (n : ℕ) (θ : ℝ) (ν : Measure α) (R : Kernel α α) :
    ⇑(mvpsPredictiveKernel n θ ν R) = fun x : Fin n → α ↦
      (ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ)⁻¹ •
        (ENNReal.ofReal θ • ν + ∑ i : Fin n, R (x i)) := by
  rfl

/-- Pointwise measure evaluation of `PaperLib.ProbabilityTheory.mvpsPredictiveKernel`. -/
@[simp, grind =]
lemma mvpsPredictiveKernel_apply (n : ℕ) (θ : ℝ) (ν : Measure α) (R : Kernel α α)
    (x : Fin n → α) :
    mvpsPredictiveKernel n θ ν R x =
      (ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ)⁻¹ •
        (ENNReal.ofReal θ • ν + ∑ i : Fin n, R (x i)) := by
  rfl

/-- Set evaluation of `PaperLib.ProbabilityTheory.mvpsPredictiveKernel`. -/
lemma mvpsPredictiveKernel_apply_set (n : ℕ) (θ : ℝ) (ν : Measure α) (R : Kernel α α)
    (x : Fin n → α) (B : Set α) :
    mvpsPredictiveKernel n θ ν R x B =
      (ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ)⁻¹ *
        (ENNReal.ofReal θ * ν B + ∑ i : Fin n, R (x i) B) := by
  simp [mvpsPredictiveKernel_apply, smul_eq_mul, mul_add]

/-- At prefix length $n = 0$ and $\theta > 0$, `PaperLib.ProbabilityTheory.mvpsPredictiveKernel`
reduces to the constant kernel `ν`. -/
@[simp]
theorem mvpsPredictiveKernel_zero {θ : ℝ} (hθ : 0 < θ) (ν : Measure α) (R : Kernel α α) :
    mvpsPredictiveKernel 0 θ ν R = Kernel.const (Fin 0 → α) ν := by
  ext x B _
  have hθ_ne_zero : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  simp only [mvpsPredictiveKernel_apply_set, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Kernel.const_apply]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hθ_ne_zero ENNReal.ofReal_ne_top, one_mul]

/-- When $R$ is the constant kernel `Kernel.const α ν`, for $\theta > 0$ and a probability measure
$\nu$, `PaperLib.ProbabilityTheory.mvpsPredictiveKernel` reduces to the constant kernel `ν`. -/
@[simp]
theorem mvpsPredictiveKernel_const (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (ν : Measure α)
    [IsProbabilityMeasure ν] :
    mvpsPredictiveKernel n θ ν (Kernel.const α ν) = Kernel.const (Fin n → α) ν := by
  ext x B _
  simp only [mvpsPredictiveKernel_apply_set, Kernel.const_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h_eq : ENNReal.ofReal θ * ν B + (n : ℝ≥0∞) * ν B =
      (ENNReal.ofReal θ + (n : ℝ≥0∞)) * ν B := (add_mul _ _ _).symm
  have hne_zero : ENNReal.ofReal θ + (n : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (ENNReal.ofReal_pos.mpr hθ) (by positivity))
  have hne_top : ENNReal.ofReal θ + (n : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.natCast_ne_top n⟩
  rw [h_eq, ← mul_assoc, ENNReal.inv_mul_cancel hne_zero hne_top, one_mul]

/-- For $\theta > 0$, a probability measure $\nu$, and a kernel $R$ with $R_x(\alpha) < \infty$
everywhere, `PaperLib.ProbabilityTheory.mvpsPredictiveKernel` is a Markov kernel. -/
theorem isMarkovKernel_mvpsPredictiveKernel (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (ν : Measure α)
    [IsProbabilityMeasure ν] (R : Kernel α α) (hR : ∀ x, R x Set.univ < ∞) :
    IsMarkovKernel (mvpsPredictiveKernel n θ ν R) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [mvpsPredictiveKernel_apply_set, measure_univ, mul_one]
  have hne_zero : ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (ENNReal.ofReal_pos.mpr hθ) (by positivity))
  have hne_top : ENNReal.ofReal θ + ∑ i : Fin n, R (x i) Set.univ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.sum_lt_top.mpr (fun i _ ↦ hR (x i)) |>.ne⟩
  exact ENNReal.inv_mul_cancel hne_zero hne_top

/-- The **affine predictive mixture kernel** $\Pi^{\mathrm{mix}}_{n, a, \nu, R}(x; B) =
(1 - a)\,\nu(B) + \frac{a}{n} \sum_{i=0}^{n-1} R_{x_i}(B)$ for $n \ge 1$, and constant $\nu$ for
$n = 0$. -/
noncomputable def affinePredictiveKernel (n : ℕ) (a : ℝ) (ν : Measure α) (R : Kernel α α) :
    Kernel (Fin n → α) α where
  toFun x := if n = 0 then ν else
    ENNReal.ofReal (1 - a) • ν + ENNReal.ofReal (a / n) • ∑ i : Fin n, R (x i)
  measurable' := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact measurable_const
    · simp only [hn, ↓reduceIte]
      refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
      have h_eq : (fun x : Fin n → α ↦
          (ENNReal.ofReal (1 - a) • ν + ENNReal.ofReal (a / n) • ∑ i : Fin n, R (x i)) B) =
          fun x ↦ ENNReal.ofReal (1 - a) * ν B +
            ENNReal.ofReal (a / n) * ∑ i : Fin n, R (x i) B := by
        ext x
        simp [smul_eq_mul]
      rw [h_eq]
      exact measurable_const.add (measurable_const.mul
        (Finset.measurable_sum univ fun i _ ↦ (R.measurable_coe hB).comp (measurable_pi_apply i)))

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.affinePredictiveKernel`. -/
lemma affinePredictiveKernel_def (n : ℕ) (a : ℝ) (ν : Measure α) (R : Kernel α α) :
    ⇑(affinePredictiveKernel n a ν R) = fun x : Fin n → α ↦ if n = 0 then ν else
      ENNReal.ofReal (1 - a) • ν + ENNReal.ofReal (a / n) • ∑ i : Fin n, R (x i) := by
  rfl

/-- At $n = 0$, `PaperLib.ProbabilityTheory.affinePredictiveKernel` is the constant kernel `ν`. -/
@[simp, grind =]
lemma affinePredictiveKernel_zero (a : ℝ) (ν : Measure α) (R : Kernel α α) :
    affinePredictiveKernel 0 a ν R = Kernel.const (Fin 0 → α) ν := by
  ext x B _
  simp [affinePredictiveKernel_def]

/-- For $n \ge 1$, pointwise evaluation of `PaperLib.ProbabilityTheory.affinePredictiveKernel`. -/
@[simp, grind =]
lemma affinePredictiveKernel_apply {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (ν : Measure α)
    (R : Kernel α α) (x : Fin n → α) :
    affinePredictiveKernel n a ν R x =
      ENNReal.ofReal (1 - a) • ν + ENNReal.ofReal (a / n) • ∑ i : Fin n, R (x i) := by
  have hne : n ≠ 0 := by omega
  simp [affinePredictiveKernel_def, hne]

/-- Set evaluation of `PaperLib.ProbabilityTheory.affinePredictiveKernel` for $n \ge 1$. -/
lemma affinePredictiveKernel_apply_set {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (ν : Measure α)
    (R : Kernel α α) (x : Fin n → α) (B : Set α) :
    affinePredictiveKernel n a ν R x B =
      ENNReal.ofReal (1 - a) * ν B + ENNReal.ofReal (a / n) * ∑ i : Fin n, R (x i) B := by
  simp [affinePredictiveKernel_apply hn, smul_eq_mul]

/-- For $a \in [0, 1]$, a probability measure $\nu$, and a Markov kernel $R$,
`PaperLib.ProbabilityTheory.affinePredictiveKernel` is a Markov kernel. -/
theorem isMarkovKernel_affinePredictiveKernel (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ν : Measure α) [IsProbabilityMeasure ν] (R : Kernel α α) [IsMarkovKernel R] :
    IsMarkovKernel (affinePredictiveKernel n a ν R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [affinePredictiveKernel_zero]
    infer_instance
  · refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [affinePredictiveKernel_apply_set hn a ν R x Set.univ, measure_univ, mul_one]
    have hsum : ∑ i : Fin n, R (x i) Set.univ = (n : ℝ≥0∞) := by simp [measure_univ]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hsum, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (div_nonneg ha.1 hn_pos.le),
      ← ENNReal.ofReal_add (sub_nonneg.mpr ha.2)
        (mul_nonneg (div_nonneg ha.1 hn_pos.le) hn_pos.le),
      div_mul_cancel₀ _ hn_pos.ne', sub_add_cancel, ENNReal.ofReal_one]

/-- When $R$ is a Markov kernel, $\theta > 0$, and $n \ge 1$, the MVPS predictive kernel equals the
affine predictive mixture kernel with weight $a = n / (n + \theta)$. -/
theorem mvpsPredictiveKernel_eq_affinePredictiveKernel {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) (ν : Measure α) (R : Kernel α α) [IsMarkovKernel R] :
    mvpsPredictiveKernel n θ ν R =
      affinePredictiveKernel n ((n : ℝ) / ((n : ℝ) + θ)) ν R := by
  ext x B _
  rw [mvpsPredictiveKernel_apply_set, affinePredictiveKernel_apply_set hn]
  have hsum : ∑ i : Fin n, R (x i) Set.univ = (n : ℝ≥0∞) := by simp [measure_univ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : (0 : ℝ) < (n : ℝ) + θ := by positivity
  rw [hsum, add_comm (ENNReal.ofReal θ), ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_add hn_pos.le hθ.le, ← ENNReal.ofReal_inv_of_pos hden_pos, mul_add,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
  have h1 : ((n : ℝ) + θ)⁻¹ * θ = 1 - (n : ℝ) / ((n : ℝ) + θ) := by
    field_simp [hden_pos.ne']
    ring
  have h2 : ((n : ℝ) + θ)⁻¹ = (n : ℝ) / ((n : ℝ) + θ) / (n : ℝ) := by
    field_simp [hden_pos.ne', hn_pos.ne']
  rw [h1, h2]

end PaperLib.ProbabilityTheory

end PredictiveKernels

section MVPSPredicate

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A sequence $X = (X_n)_{n \ge 0}$ on $(\Omega, P)$ is a **measure-valued Pólya urn sequence**
with parameters $(\theta, \nu, R)$, denoted `IsMVPS P X θ ν R`, if $P$ and $\nu$ are probability
measures, $\theta > 0$, $R_x(\alpha) < \infty$ for all $x \in \alpha$, $X_0$ has law $\nu$ under
$P$, and for every $n \ge 1$, the conditional distribution of $X_n$ given $(X_0, \dots, X_{n-1})$
is `mvpsPredictiveKernel n θ ν R`. -/
@[expose]
def IsMVPS (P : Measure Ω) (X : ℕ → Ω → α) (θ : ℝ) (ν : Measure α) (R : Kernel α α) : Prop :=
  IsProbabilityMeasure P ∧ 0 < θ ∧ IsProbabilityMeasure ν ∧ (∀ x, R x Set.univ < ∞) ∧
    HasLaw (X 0) ν P ∧
    ∀ n : ℕ, 1 ≤ n →
      HasCondDistrib (X n) (fun ω (i : Fin n) ↦ X i.val ω) (mvpsPredictiveKernel n θ ν R) P

/-- Unfolding identity for `PaperLib.ProbabilityTheory.IsMVPS`. -/
lemma isMVPS_def (P : Measure Ω) (X : ℕ → Ω → α) (θ : ℝ) (ν : Measure α) (R : Kernel α α) :
    IsMVPS P X θ ν R ↔
      IsProbabilityMeasure P ∧ 0 < θ ∧ IsProbabilityMeasure ν ∧ (∀ x, R x Set.univ < ∞) ∧
        HasLaw (X 0) ν P ∧
        ∀ n : ℕ, 1 ≤ n →
          HasCondDistrib (X n) (fun ω (i : Fin n) ↦ X i.val ω) (mvpsPredictiveKernel n θ ν R) P :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMVPS`. -/
@[grind =]
lemma isMVPS_iff (P : Measure Ω) (X : ℕ → Ω → α) (θ : ℝ) (ν : Measure α) (R : Kernel α α) :
    IsMVPS P X θ ν R ↔
      IsProbabilityMeasure P ∧ 0 < θ ∧ IsProbabilityMeasure ν ∧ (∀ x, R x Set.univ < ∞) ∧
        HasLaw (X 0) ν P ∧
        ∀ n : ℕ, 1 ≤ n →
          HasCondDistrib (X n) (fun ω (i : Fin n) ↦ X i.val ω) (mvpsPredictiveKernel n θ ν R) P :=
  Iff.rfl

/-- An `IsMVPS` ambient measure `P` is a probability measure. -/
lemma IsMVPS.isProbabilityMeasure {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} (h : IsMVPS P X θ ν R) : IsProbabilityMeasure P :=
  h.1

/-- The weight parameter `θ` of an `IsMVPS` is strictly positive. -/
lemma IsMVPS.pos {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} (h : IsMVPS P X θ ν R) : 0 < θ :=
  h.2.1

/-- The base marginal `ν` of an `IsMVPS` is a probability measure. -/
lemma IsMVPS.isProbabilityMeasure_base {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} (h : IsMVPS P X θ ν R) : IsProbabilityMeasure ν :=
  h.2.2.1

/-- The reinforcement kernel `R` of an `IsMVPS` assigns finite total mass to every point. -/
lemma IsMVPS.finite_univ {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} (h : IsMVPS P X θ ν R) (x : α) : R x Set.univ < ∞ :=
  h.2.2.2.1 x

/-- The initial coordinate `X 0` of an `IsMVPS` has law `ν` under `P`. -/
lemma IsMVPS.hasLaw_zero {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} (h : IsMVPS P X θ ν R) : HasLaw (X 0) ν P :=
  h.2.2.2.2.1

/-- At every index $n \ge 1$, `X n` has conditional distribution `mvpsPredictiveKernel n θ ν R`
given `(X 0, ..., X (n - 1))` under `P`. -/
lemma IsMVPS.hasCondDistrib {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} (h : IsMVPS P X θ ν R) {n : ℕ} (hn : 1 ≤ n) :
    HasCondDistrib (X n) (fun ω (i : Fin n) ↦ X i.val ω) (mvpsPredictiveKernel n θ ν R) P :=
  h.2.2.2.2.2 n hn

/-- Every coordinate `X n` of an `IsMVPS` is `P`-almost everywhere measurable. -/
lemma IsMVPS.aemeasurable {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} (h : IsMVPS P X θ ν R) (n : ℕ) : AEMeasurable (X n) P := by
  rcases n with _ | n
  · exact h.hasLaw_zero.aemeasurable
  · exact (h.hasCondDistrib (Nat.succ_pos n)).aemeasurable_snd

/-- **Conditional disintegration equivalence**: on a finite measure space $(\Omega, P)$, for
measurable maps $Y : \Omega \to \alpha$ and $Z : \Omega \to W$ and a Markov kernel $\kappa$, $Y$
has conditional distribution $\kappa$ given $Z$ under $P$ if and only if for every measurable set
$B \subseteq \alpha$, $\omega \mapsto \kappa(Z(\omega))(B)_{\mathbb{R}}$ agrees $P$-a.e. with
the conditional expectation $P(Y \in B \mid \sigma(Z))$. -/
theorem hasCondDistrib_iff_forall_condExp {W : Type*} [mW : MeasurableSpace W]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → α} {Z : Ω → W} {κ : Kernel W α}
    [IsMarkovKernel κ] (hY : Measurable Y) (hZ : Measurable Z) :
    HasCondDistrib Y Z κ P ↔
      ∀ B : Set α, MeasurableSet B →
        (fun ω ↦ (κ (Z ω)).real B) =ᵐ[P] P⟦Y ⁻¹' B | mW.comap Z⟧ := by
  constructor
  · intro h B hB
    have hf_meas : StronglyMeasurable[mW.comap Z] (fun ω ↦ (κ (Z ω)).real B) :=
      ((κ.measurable_coe hB).ennreal_toReal.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have h_int : Integrable (fun ω ↦ (κ (Z ω)).real B) P := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (hf_meas.mono hZ.comap_le).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le
      ((integrable_const (1 : ℝ)).indicator (hY hB)) (fun _ _ _ ↦ h_int.integrableOn)
      (fun s hs _ ↦ ?_) hf_meas.aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    have hL : ∫ ω in Z ⁻¹' A, (κ (Z ω)).real B ∂P =
        ((P.map Z ⊗ₘ κ) (A ×ˢ B)).toReal := by
      simp_rw [measureReal_def]
      rw [← setIntegral_map hA ((κ.measurable_coe hB).ennreal_toReal.aestronglyMeasurable)
          hZ.aemeasurable,
        integral_toReal (κ.measurable_coe hB).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
        ← Measure.compProd_apply_prod hA hB]
    have hR : ∫ ω in Z ⁻¹' A, (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ((P.map fun ω ↦ (Z ω, Y ω)) (A ×ˢ B)).toReal := by
      rw [setIntegral_indicator (hY hB), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.map_apply (hZ.prodMk hY) (hA.prod hB), Set.mk_preimage_prod]
    rw [hL, hR, h.map_eq]
  · intro h
    refine ⟨(hZ.prodMk hY).aemeasurable, Measure.ext_prod fun {A} {B} hA hB ↦ ?_⟩
    have h_toReal : ((P.map fun ω ↦ (Z ω, Y ω)) (A ×ˢ B)).toReal =
        ((P.map Z ⊗ₘ κ) (A ×ˢ B)).toReal := by
      have h1 : ((P.map fun ω ↦ (Z ω, Y ω)) (A ×ˢ B)).toReal =
          ∫ ω in Z ⁻¹' A, (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [setIntegral_indicator (hY hB), setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, Measure.map_apply (hZ.prodMk hY) (hA.prod hB), Set.mk_preimage_prod]
      have h2 : ((P.map Z ⊗ₘ κ) (A ×ˢ B)).toReal =
          ∫ ω in Z ⁻¹' A, (κ (Z ω)).real B ∂P := by
        simp_rw [measureReal_def]
        rw [Measure.compProd_apply_prod hA hB,
          ← integral_toReal (κ.measurable_coe hB).aemeasurable
            (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
          setIntegral_map hA ((κ.measurable_coe hB).ennreal_toReal.aestronglyMeasurable)
            hZ.aemeasurable]
      have h_ce := setIntegral_condExp (μ := P) hZ.comap_le
        ((integrable_const (1 : ℝ)).indicator (hY hB)) ⟨A, hA, rfl⟩
      rw [h1, h2, ← h_ce]
      exact integral_congr_ae (ae_restrict_of_ae (h B hB).symm)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_toReal

/-- When $R$ is a Markov kernel, $(X_n)_{n \ge 0}$ is $\mathrm{MVPS}(\theta, \nu, R)$ if and only
if $P$ and $\nu$ are probability measures, $\theta > 0$, $X_0$ has law $\nu$, and for all
$n \ge 1$, $X_n$ has conditional distribution `affinePredictiveKernel n (n / (n + θ)) ν R` given
the first $n$ coordinates. -/
theorem isMVPS_iff_affine (P : Measure Ω) (X : ℕ → Ω → α) (θ : ℝ) (ν : Measure α)
    (R : Kernel α α) [IsMarkovKernel R] :
    IsMVPS P X θ ν R ↔
      IsProbabilityMeasure P ∧ 0 < θ ∧ IsProbabilityMeasure ν ∧ HasLaw (X 0) ν P ∧
        ∀ n : ℕ, 1 ≤ n →
          HasCondDistrib (X n) (fun ω (i : Fin n) ↦ X i.val ω)
            (affinePredictiveKernel n ((n : ℝ) / ((n : ℝ) + θ)) ν R) P := by
  rw [isMVPS_iff]
  constructor
  · rintro ⟨hP, hθ, hν, -, h0, hcond⟩
    refine ⟨hP, hθ, hν, h0, fun n hn ↦ ?_⟩
    rw [← mvpsPredictiveKernel_eq_affinePredictiveKernel hn hθ ν R]
    exact hcond n hn
  · rintro ⟨hP, hθ, hν, h0, hcond⟩
    refine ⟨hP, hθ, hν, fun x ↦ measure_lt_top (R x) Set.univ, h0, fun n hn ↦ ?_⟩
    rw [mvpsPredictiveKernel_eq_affinePredictiveKernel hn hθ ν R]
    exact hcond n hn

/-- Any i.i.d. sequence with common law $\nu$ is `IsMVPS P X θ ν (Kernel.const α ν)` for every
$\theta > 0$. -/
theorem isMVPS_const_of_iIndepFun {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure α} [IsProbabilityMeasure ν] (hIndep : iIndepFun X P)
    (hLaw : ∀ n, HasLaw (X n) ν P) :
    IsMVPS P X θ ν (Kernel.const α ν) := by
  have hP : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  refine ⟨hP, hθ, inferInstance, fun _ ↦ measure_lt_top ν Set.univ, hLaw 0, fun n _ ↦ ?_⟩
  rw [mvpsPredictiveKernel_const n hθ ν]
  have hX_ae : ∀ k, AEMeasurable (X k) P := fun k ↦ (hLaw k).aemeasurable
  have hind_fin := hIndep.indepFun_finset₀ (Finset.range n) {n}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hX_ae
  have h_indep : (fun ω (i : Fin n) ↦ X i.val ω) ⟂ᵢ[P] X n := by
    have hcomp := hind_fin.comp
      (Measurable.of_eval fun i : Fin n ↦
        measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range n))
      (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
    exact hcomp
  have hZ_law : HasLaw (fun ω (i : Fin n) ↦ X i.val ω)
      (P.map fun ω (i : Fin n) ↦ X i.val ω) P :=
    hasLaw_map (AEMeasurable.of_eval fun i ↦ hX_ae i.val)
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hZ_law (hLaw n)).mp h_indep
  simpa [HasCondDistrib, Measure.compProd_const] using hprod

private def icToFinSuccEquiv (n : ℕ) : (Finset.Iic n) ≃ Fin (n + 1) where
  toFun j := ⟨j.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp j.2)⟩
  invFun i := ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def icPiMeasurableEquivFin (n : ℕ) :
    (Π _ : Finset.Iic n, α) ≃ᵐ (Fin (n + 1) → α) where
  toEquiv := Equiv.piCongrLeft (fun _ ↦ α) (icToFinSuccEquiv n)
  measurable_toFun := Measurable.of_eval fun i ↦ by
    simpa [Equiv.piCongrLeft] using measurable_pi_apply ((icToFinSuccEquiv n).symm i)
  measurable_invFun := Measurable.of_eval fun j ↦ by
    simpa [Equiv.piCongrLeft] using measurable_pi_apply ((icToFinSuccEquiv n) j)

/-- **Ionescu–Tulcea existence of MVPS laws**: for any $\theta > 0$, probability measure $\nu$, and
kernel $R$ with $R_x(\alpha) < \infty$ everywhere, there exists a probability measure $P$ on path
space $\mathbb{N} \to \alpha$ making the canonical coordinate process `(fun n x ↦ x n)` into an
`IsMVPS P (fun n x ↦ x n) θ ν R`. -/
theorem exists_isMVPS_measure {θ : ℝ} (hθ : 0 < θ) (ν : Measure α) [IsProbabilityMeasure ν]
    (R : Kernel α α) (hR : ∀ x, R x Set.univ < ∞) :
    ∃ P : Measure (ℕ → α), IsMVPS P (fun n x ↦ x n) θ ν R := by
  have : ∀ n, IsMarkovKernel (mvpsPredictiveKernel n θ ν R) :=
    fun n ↦ isMarkovKernel_mvpsPredictiveKernel n hθ ν R hR
  let κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, (fun _ : ℕ ↦ α) i) α := fun n ↦
    (mvpsPredictiveKernel (n + 1) θ ν R).comap
      (icPiMeasurableEquivFin (α := α) n) (icPiMeasurableEquivFin (α := α) n).measurable
  let P : Measure (ℕ → α) := Kernel.trajMeasure ν κ
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  refine ⟨P, hP_prob, hθ, inferInstance, hR, ?_, fun n hn ↦ ?_⟩
  · refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    dsimp only
    let eval0 : (Π _ : Finset.Iic 0, α) → α := fun y ↦ y ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    have h_comp : (fun x : ℕ → α ↦ x 0) = eval0 ∘ Preorder.frestrictLe 0 := rfl
    have h_eval0 : Measurable eval0 :=
      measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
    rw [h_comp, ← Measure.map_map h_eval0 (Preorder.measurable_frestrictLe 0)]
    have h_fres : P.map (Preorder.frestrictLe 0) =
        ν.map (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ α).symm := by
      simp only [P, Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    rw [h_fres, Measure.map_map h_eval0 (MeasurableEquiv.piUnique _).symm.measurable]
    have h_id : (eval0 ∘ (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ α).symm) = id := rfl
    rw [h_id, Measure.map_id]
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    have h_traj :
        HasCondDistrib (fun x : ℕ → α ↦ x (m + 1)) (Preorder.frestrictLe m) (κ m) P :=
      ⟨((Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))).aemeasurable,
        (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ ↦ α)
          (κ := κ) (μ₀ := ν) (a := m)).symm⟩
    have h_equiv := h_traj.measurableEquiv_comp_right (icPiMeasurableEquivFin (α := α) m)
    have h_lhs : (icPiMeasurableEquivFin (α := α) m) ∘
        (Preorder.frestrictLe (π := fun _ ↦ α) m) =
        fun x (i : Fin (m + 1)) ↦ x i.val := by
      ext x i
      simp [icPiMeasurableEquivFin, icToFinSuccEquiv, Equiv.piCongrLeft,
        Preorder.frestrictLe_apply]
    have h_ker : (κ m).comap (icPiMeasurableEquivFin (α := α) m).symm
        (icPiMeasurableEquivFin (α := α) m).symm.measurable =
        mvpsPredictiveKernel (m + 1) θ ν R := by
      ext x B _
      simp [κ, Kernel.comap_apply]
    have h_cd : HasCondDistrib (fun x : ℕ → α ↦ x (m + 1))
        ((icPiMeasurableEquivFin (α := α) m) ∘ Preorder.frestrictLe m)
        ((κ m).comap (icPiMeasurableEquivFin (α := α) m).symm
          (icPiMeasurableEquivFin (α := α) m).symm.measurable) P := h_equiv
    rwa [h_lhs, h_ker] at h_cd

/-- Positive non-degenerate witness for `PaperLib.ProbabilityTheory.IsMVPS`: on `Bool` with the
fair coin base measure $\nu = \frac{1}{2} \delta_{\mathrm{true}} +
\frac{1}{2} \delta_{\mathrm{false}}$, $\theta = 1$, and the non-constant identity reinforcement
kernel $R = \mathrm{Kernel.id}$, there exists a path law $P$ on $\mathbb{N} \to \mathrm{Bool}$
making the coordinate process an `IsMVPS`. -/
theorem exists_isMVPS :
    ∃ (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool) (ν : Measure Bool)
      (R : Kernel Bool Bool),
      ν {true} = 1 / 2 ∧ R true ≠ R false ∧ IsMVPS P X 1 ν R := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  obtain ⟨P, hP⟩ := exists_isMVPS_measure zero_lt_one ν Kernel.id
    (fun x ↦ measure_lt_top (Kernel.id x) Set.univ)
  refine ⟨P, fun n x ↦ x n, ν, Kernel.id, ?_, ?_, hP⟩
  · simp [ν]
  · intro heq
    have h1 := congrArg (fun m : Measure Bool ↦ m {true}) heq
    simp [Kernel.id_apply] at h1

/-- Negative witness for `PaperLib.ProbabilityTheory.IsMVPS`: on `Bool` with fair coin $\nu$ and
constant kernel `Kernel.const Bool ν`, the duplicated sequence `X n b = b` has initial law `ν` yet
fails `IsMVPS`. -/
theorem exists_not_isMVPS :
    ∃ (P : Measure Bool) (X : ℕ → Bool → Bool) (ν : Measure Bool) (R : Kernel Bool Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ HasLaw (X 0) ν P ∧
        ¬ IsMVPS P X 1 ν R := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  refine ⟨ν, fun _ b ↦ b, ν, Kernel.const Bool ν, hν_prob, hν_prob, HasLaw.id, fun h ↦ ?_⟩
  have h1 := h.hasCondDistrib le_rfl
  rw [mvpsPredictiveKernel_const 1 zero_lt_one ν] at h1
  have hmap := congrArg (fun m : Measure ((Fin 1 → Bool) × Bool) ↦
    m ({fun _ : Fin 1 ↦ true} ×ˢ {false})) h1.map_eq
  have h_lhs : (ν.map fun b : Bool ↦ (fun _ : Fin 1 ↦ b, b))
      ({fun _ : Fin 1 ↦ true} ×ˢ {false}) = 0 := by
    rw [Measure.map_apply (by fun_prop)
      ((measurableSet_singleton _).prod (measurableSet_singleton _))]
    have hempty : (fun b : Bool ↦ (fun _ : Fin 1 ↦ b, b)) ⁻¹'
        ({fun _ : Fin 1 ↦ true} ×ˢ {false}) = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, funext_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hb
      simp [hb 0]
    rw [hempty, measure_empty]
  have h_rhs : (ν.map (fun b (_ : Fin 1) ↦ b) ⊗ₘ Kernel.const (Fin 1 → Bool) ν)
      ({fun _ : Fin 1 ↦ true} ×ˢ {false}) = 1 / 4 := by
    rw [Measure.compProd_const, Measure.prod_prod,
      Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have hpre : (fun b (_ : Fin 1) ↦ b) ⁻¹' {fun _ : Fin 1 ↦ true} = {true} := by
      ext b
      simp [funext_iff]
    rw [hpre]
    have hnt : ν {true} = 1 / 2 := by simp [ν]
    have hnf : ν {false} = 1 / 2 := by simp [ν]
    rw [hnt, hnf, one_div]
    rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    norm_num
  rw [h_lhs, h_rhs, one_div] at hmap
  exact absurd hmap.symm (ENNReal.inv_ne_zero.mpr (by simp))

end PaperLib.ProbabilityTheory

end MVPSPredicate

section ReversibleAndInvariant

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

variable {α : Type*} [mα : MeasurableSpace α]

/-- A kernel $R : \mathrm{Kernel}\,\alpha\,\alpha$ is **reversible** with respect to a measure
$\nu$ (`IsReversible ν R`) if the joint measure $\nu \otimes R$ is invariant under coordinate
swap: $(\nu \otimes R).\mathrm{map}\,\mathrm{Prod.swap} = \nu \otimes R$. -/
def IsReversible (ν : Measure α) (R : Kernel α α) : Prop :=
  (ν ⊗ₘ R).map Prod.swap = ν ⊗ₘ R

/-- Unfolding identity for `PaperLib.ProbabilityTheory.IsReversible`. -/
lemma isReversible_def (ν : Measure α) (R : Kernel α α) :
    IsReversible ν R ↔ (ν ⊗ₘ R).map Prod.swap = ν ⊗ₘ R :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsReversible`. -/
@[simp, grind =]
lemma isReversible_iff (ν : Measure α) (R : Kernel α α) :
    IsReversible ν R ↔ (ν ⊗ₘ R).map Prod.swap = ν ⊗ₘ R :=
  Iff.rfl

/-- Reversibility implies symmetry of set Lebesgue integrals over measurable rectangles. -/
theorem IsReversible.setLIntegral_eq {ν : Measure α} [SFinite ν] {R : Kernel α α}
    [IsSFiniteKernel R] (h : IsReversible ν R) {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ x in A, R x B ∂ν = ∫⁻ x in B, R x A ∂ν := by
  have hAB : (ν ⊗ₘ R) (A ×ˢ B) = ((ν ⊗ₘ R).map Prod.swap) (A ×ˢ B) :=
    congrArg (fun m : Measure (α × α) ↦ m (A ×ˢ B)) h.symm
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply measurable_swap (hA.prod hB),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hB hA] at hAB
  exact hAB

/-- For a finite measure $\nu$ and finite kernel $R$, reversibility is equivalent to symmetry of
set Lebesgue integrals $\int_A R_x(B)\,d\nu(x) = \int_B R_x(A)\,d\nu(x)$ for all measurable sets
$A, B$. -/
theorem isReversible_iff_setLIntegral (ν : Measure α) [IsFiniteMeasure ν] (R : Kernel α α)
    [IsFiniteKernel R] :
    IsReversible ν R ↔
      ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
        ∫⁻ x in A, R x B ∂ν = ∫⁻ x in B, R x A ∂ν := by
  refine ⟨fun h _ _ hA hB ↦ h.setLIntegral_eq hA hB, fun h ↦ ?_⟩
  rw [isReversible_iff, eq_comm]
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply measurable_swap (hA.prod hB),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hB hA]
  exact h A B hA hB

/-- For a finite measure $\nu$ and finite kernel $R$, reversibility is equivalent to symmetry of
real set Bochner integrals $\int_A R_x(B)_{\mathbb{R}}\,d\nu(x) =
\int_B R_x(A)_{\mathbb{R}}\,d\nu(x)$ for all measurable sets $A, B$. -/
theorem isReversible_iff_setIntegral (ν : Measure α) [IsFiniteMeasure ν] (R : Kernel α α)
    [IsFiniteKernel R] :
    IsReversible ν R ↔
      ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
        ∫ x in A, (R x).real B ∂ν = ∫ x in B, (R x).real A ∂ν := by
  rw [isReversible_iff_setLIntegral]
  have h_toReal : ∀ (A B : Set α), MeasurableSet A → MeasurableSet B →
      ∫ x in A, (R x).real B ∂ν = (∫⁻ x in A, R x B ∂ν).toReal := fun A B _ hB ↦ by
    simp_rw [measureReal_def]
    exact integral_toReal (R.measurable_coe hB).aemeasurable
      (Eventually.of_forall fun x ↦ measure_lt_top (R x) B)
  have h_ne_top : ∀ (A B : Set α), MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, R x B ∂ν ≠ ⊤ := fun A B hA hB ↦ by
    rw [← Measure.compProd_apply_prod hA hB]
    exact measure_ne_top _ _
  refine ⟨fun h A B hA hB ↦ ?_, fun h A B hA hB ↦ ?_⟩
  · rw [h_toReal A B hA hB, h_toReal B A hB hA, h A B hA hB]
  · exact (ENNReal.toReal_eq_toReal_iff' (h_ne_top A B hA hB) (h_ne_top B A hB hA)).mp
      (by rw [← h_toReal A B hA hB, ← h_toReal B A hB hA]; exact h A B hA hB)

/-- Every $\nu$-reversible Markov kernel leaves $\nu$ stationary: $R \circ_m \nu = \nu$. -/
theorem IsReversible.comp_eq_self {ν : Measure α} [SFinite ν] {R : Kernel α α}
    [IsMarkovKernel R] (h : IsReversible ν R) :
    R ∘ₘ ν = ν := by
  have h_swap : (ν ⊗ₘ R).map Prod.swap = ν ⊗ₘ R := h
  rw [← Measure.snd_compProd ν R]
  calc
    (ν ⊗ₘ R).snd = ((ν ⊗ₘ R).map Prod.swap).snd := by rw [h_swap]
    _ = (ν ⊗ₘ R).fst := by
      rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
      rfl
    _ = ν := Measure.fst_compProd ν R

/-- The **invariant sub-$\sigma$-algebra** of a Markov kernel $R$ with respect to $\nu$, consisting
of measurable sets $B \subseteq \alpha$ for which $R_\cdot(B) = \mathbf{1}_B$ $\nu$-a.e. -/
@[instance_reducible]
def invariantSigmaAlgebra (ν : Measure α) (R : Kernel α α) [IsMarkovKernel R] :
    MeasurableSpace α where
  MeasurableSet' B := MeasurableSet B ∧ (fun x ↦ R x B) =ᵐ[ν] B.indicator (1 : α → ℝ≥0∞)
  measurableSet_empty := ⟨MeasurableSet.empty, EventuallyEq.of_eq (by funext x; simp)⟩
  measurableSet_compl B hB := by
    refine ⟨hB.1.compl, ?_⟩
    filter_upwards [hB.2] with x hx
    rw [measure_compl hB.1 (measure_ne_top (R x) B), hx, measure_univ]
    by_cases hxB : x ∈ B <;> simp [hxB]
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion (fun n ↦ (hf n).1), ?_⟩
    have hall : ∀ᵐ x ∂ν, ∀ n, R x (f n) = (f n).indicator (1 : α → ℝ≥0∞) x :=
      ae_all_iff.mpr fun n ↦ (hf n).2
    filter_upwards [hall] with x hx
    by_cases hxU : x ∈ ⋃ n, f n
    · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
      rw [Set.indicator_of_mem hxU, Pi.one_apply]
      have h1 : (1 : ℝ≥0∞) ≤ R x (⋃ m, f m) := by
        calc
          (1 : ℝ≥0∞) = R x (f n) := by rw [hx n, Set.indicator_of_mem hxn, Pi.one_apply]
          _ ≤ R x (⋃ m, f m) := measure_mono (Set.subset_iUnion f n)
      exact le_antisymm prob_le_one h1
    · rw [Set.indicator_of_notMem hxU]
      refine measure_iUnion_null fun n ↦ ?_
      have hx_not : x ∉ f n := fun hmem ↦ hxU (Set.mem_iUnion.mpr ⟨n, hmem⟩)
      rw [hx n, Set.indicator_of_notMem hx_not]

/-- The invariant $\sigma$-algebra of a Markov kernel is a sub-$\sigma$-algebra of the ambient
$\sigma$-algebra. -/
lemma invariantSigmaAlgebra_le (ν : Measure α) (R : Kernel α α) [IsMarkovKernel R] :
    invariantSigmaAlgebra ν R ≤ mα :=
  fun _ hB ↦ hB.1

/-- Membership characterization for measurable sets of
`PaperLib.ProbabilityTheory.invariantSigmaAlgebra`. -/
@[simp]
lemma measurableSet_invariantSigmaAlgebra_iff (ν : Measure α) (R : Kernel α α) [IsMarkovKernel R]
    (B : Set α) :
    MeasurableSet[invariantSigmaAlgebra ν R] B ↔
      MeasurableSet B ∧ (fun x ↦ R x B) =ᵐ[ν] B.indicator (1 : α → ℝ≥0∞) :=
  Iff.rfl

end PaperLib.ProbabilityTheory

end ReversibleAndInvariant

section ReversibleIdempotentTheorem

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

private def finTwoMeasurableEquiv (α : Type*) [MeasurableSpace α] :
    (Fin 2 → α) ≃ᵐ α × α where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  measurable_invFun := Measurable.of_eval fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd

private lemma integrable_kernel_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (R : Kernel α α) [IsMarkovKernel R] {A : Set α} (hA : MeasurableSet A) :
    Integrable (fun x ↦ (R x).real A) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (R.measurable_coe hA).ennreal_toReal.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma integrable_kernel_real_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (R : Kernel α α) [IsMarkovKernel R] {A : Set α} (hA : MeasurableSet A) :
    Integrable (fun x ↦ ((R x).real A) ^ 2) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((R.measurable_coe hA).ennreal_toReal.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h0 : 0 ≤ (R x).real A := measureReal_nonneg
  have h1 : (R x).real A ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  nlinarith

private lemma ae_ae_eq_const_of_reversible_idempotent {α : Type*} [mα : MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {R : Kernel α α} [IsMarkovKernel R]
    (hrev : IsReversible ν R) (hidemp : ∀ᵐ x ∂ν, (R ∘ₖ R) x = R x)
    {A : Set α} (hA : MeasurableSet A) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂(R x), (R y).real A = (R x).real A := by
  let f : α → ℝ := fun x ↦ (R x).real A
  have hR_comp : R ∘ₘ ν = ν := hrev.comp_eq_self
  have h_mean : ∀ᵐ x ∂ν, ∫ y, f y ∂(R x) = f x := by
    filter_upwards [hidemp] with x hx
    simp_rw [f, measureReal_def]
    rw [integral_toReal (R.measurable_coe hA).aemeasurable
        (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
      ← Kernel.comp_apply' R R x hA, hx]
  have hf2_int_ν : Integrable (fun y ↦ f y ^ 2) ν := integrable_kernel_real_sq ν R hA
  have hf2_int_comp : Integrable (fun y ↦ f y ^ 2) ((R ∘ₖ Kernel.const Unit ν) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, hR_comp]
    exact hf2_int_ν
  have h_outer_int : Integrable (fun x ↦ ∫ y, f y ^ 2 ∂(R x)) ν := by
    simpa using hf2_int_comp.integral_comp
  have h_outer_eq : ∫ x, ∫ y, f y ^ 2 ∂(R x) ∂ν = ∫ x, f x ^ 2 ∂ν := by
    have hcomp := Kernel.integral_comp hf2_int_comp
    rw [← Measure.comp_eq_comp_const_apply, hR_comp] at hcomp
    simpa [Kernel.comp_apply, Kernel.const_apply] using hcomp.symm
  have h_var_ae : (fun x ↦ ∫ y, (f y - f x) ^ 2 ∂(R x)) =ᵐ[ν]
      fun x ↦ (∫ y, f y ^ 2 ∂(R x)) - f x ^ 2 := by
    filter_upwards [h_mean] with x hx
    have h_eq : (fun y ↦ (f y - f x) ^ 2) =
        fun y ↦ (f y ^ 2 - 2 * f x * f y) + f x ^ 2 := by
      ext y; ring
    have h_int1 : Integrable (fun y ↦ f y ^ 2) (R x) := integrable_kernel_real_sq (R x) R hA
    have h_int2 : Integrable (fun y ↦ 2 * f x * f y) (R x) :=
      (integrable_kernel_real (R x) R hA).const_mul (2 * f x)
    have h_int12 : Integrable (fun y ↦ f y ^ 2 - 2 * f x * f y) (R x) := h_int1.sub h_int2
    rw [h_eq, integral_add h_int12 (integrable_const _),
      integral_sub h_int1 h_int2, integral_const_mul, hx, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    ring
  have h_var_zero : ∫ x, ∫ y, (f y - f x) ^ 2 ∂(R x) ∂ν = 0 := by
    rw [integral_congr_ae h_var_ae, integral_sub h_outer_int hf2_int_ν, h_outer_eq, sub_self]
  have h_outer_zero : ∀ᵐ x ∂ν, ∫ y, (f y - f x) ^ 2 ∂(R x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _) (h_outer_int.sub hf2_int_ν |>.congr h_var_ae.symm)).1
      h_var_zero
  filter_upwards [h_outer_zero] with x hx
  have h_sq_int : Integrable (fun y ↦ (f y - f x) ^ 2) (R x) := by
    have h_eq : (fun y ↦ (f y - f x) ^ 2) = fun y ↦ (f y ^ 2 - 2 * f x * f y) + f x ^ 2 := by
      ext y; ring
    rw [h_eq]
    exact ((integrable_kernel_real_sq (R x) R hA).sub
      ((integrable_kernel_real (R x) R hA).const_mul (2 * f x))).add (integrable_const _)
  have hae : (fun y ↦ (f y - f x) ^ 2) =ᵐ[R x] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) h_sq_int).1 hx
  filter_upwards [hae] with y hy
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hy)

private lemma stronglyMeasurable_kernel_real_invariantSigmaAlgebra {α : Type*}
    [mα : MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {R : Kernel α α}
    [IsMarkovKernel R] (hrev : IsReversible ν R) (hidemp : ∀ᵐ x ∂ν, (R ∘ₖ R) x = R x)
    {A : Set α} (hA : MeasurableSet A) :
    StronglyMeasurable[invariantSigmaAlgebra ν R] (fun x ↦ (R x).real A) := by
  let f : α → ℝ := fun x ↦ (R x).real A
  have hf_meas : Measurable f := (R.measurable_coe hA).ennreal_toReal
  have hae_const := ae_ae_eq_const_of_reversible_idempotent hrev hidemp hA
  refine Measurable.stronglyMeasurable (measurable_of_Ioi fun c ↦ ?_)
  rw [measurableSet_invariantSigmaAlgebra_iff]
  refine ⟨hf_meas measurableSet_Ioi, ?_⟩
  filter_upwards [hae_const] with x hx
  by_cases hxc : c < f x
  · have hx_mem : x ∈ f ⁻¹' Set.Ioi c := hxc
    rw [Set.indicator_of_mem hx_mem, Pi.one_apply]
    have hae_mem : R x (f ⁻¹' Set.Ioi c)ᶜ = 0 := by
      have hae : ∀ᵐ y ∂(R x), y ∈ f ⁻¹' Set.Ioi c :=
        hx.mono fun y hy ↦ by change c < f y; rw [show f y = f x from hy]; exact hxc
      rw [show (f ⁻¹' Set.Ioi c)ᶜ = {y | ¬ y ∈ f ⁻¹' Set.Ioi c} from rfl, ← ae_iff]
      exact hae
    rwa [← prob_compl_eq_zero_iff (hf_meas measurableSet_Ioi)]
  · have hx_nmem : x ∉ f ⁻¹' Set.Ioi c := hxc
    rw [Set.indicator_of_notMem hx_nmem]
    have hae : ∀ᵐ y ∂(R x), y ∉ f ⁻¹' Set.Ioi c :=
      hx.mono fun y hy ↦ by change ¬ c < f y; rw [show f y = f x from hy]; exact hxc
    rw [show f ⁻¹' Set.Ioi c = {y | ¬ y ∉ f ⁻¹' Set.Ioi c} by ext y; simp, ← ae_iff]
    exact hae

/-- **Conditional representation of reversible idempotent Markov kernels**: on a standard Borel
space, any $\nu$-reversible Markov kernel $R$ that is $\nu$-almost everywhere idempotent agrees
$\nu$-almost everywhere with `condExpKernel ν (invariantSigmaAlgebra ν R)`. -/
theorem ae_eq_condExpKernel_invariantSigmaAlgebra {α : Type*} [mα : MeasurableSpace α]
    [StandardBorelSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {R : Kernel α α}
    [IsMarkovKernel R] (hrev : IsReversible ν R) (hidemp : ∀ᵐ x ∂ν, (R ∘ₖ R) x = R x) :
    ∀ᵐ x ∂ν, R x = condExpKernel ν (invariantSigmaAlgebra ν R) x := by
  have hG : invariantSigmaAlgebra ν R ≤ mα := invariantSigmaAlgebra_le ν R
  have h_pm : (fun x ↦ (⟨R x, inferInstance⟩ : ProbabilityMeasure α)) =ᵐ[ν]
      fun x ↦ ⟨condExpKernel ν (invariantSigmaAlgebra ν R) x, inferInstance⟩ := by
    refine ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq fun A hA ↦ ?_
    have hf_G : StronglyMeasurable[invariantSigmaAlgebra ν R] (fun x ↦ (R x).real A) :=
      stronglyMeasurable_kernel_real_invariantSigmaAlgebra hrev hidemp hA
    have hf_int : Integrable (fun x ↦ (R x).real A) ν := integrable_kernel_real ν R hA
    have hf_ce : (fun x ↦ (R x).real A) =ᵐ[ν] ν⟦A | invariantSigmaAlgebra ν R⟧ := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hG
        ((integrable_const (1 : ℝ)).indicator hA) (fun _ _ _ ↦ hf_int.integrableOn)
        (fun B hB_G _ ↦ ?_) hf_G.aestronglyMeasurable
      rcases (measurableSet_invariantSigmaAlgebra_iff ν R B).mp hB_G with ⟨hB, hB_ae⟩
      have hL : ∫ x in B, (R x).real A ∂ν = (∫⁻ x in B, R x A ∂ν).toReal := by
        simp_rw [measureReal_def]
        exact integral_toReal (R.measurable_coe hA).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
      have hR : ∫ x in B, A.indicator (1 : α → ℝ) x ∂ν = (ν (A ∩ B)).toReal := by
        rw [integral_indicator_one hA, measureReal_restrict_apply hA, Set.inter_comm,
          measureReal_def]
      have h_lint : ∫⁻ x in A, R x B ∂ν = ν (A ∩ B) := by
        rw [lintegral_congr_ae (ae_restrict_of_ae hB_ae), ← lintegral_indicator hA]
        have h_ind : A.indicator (B.indicator (1 : α → ℝ≥0∞)) =
            (A ∩ B).indicator (1 : α → ℝ≥0∞) := by
          ext x
          by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
        rw [h_ind, lintegral_indicator_one (hA.inter hB)]
      change ∫ x in B, (R x).real A ∂ν = ∫ x in B, A.indicator (1 : α → ℝ) x ∂ν
      rw [hL, hR, hrev.setLIntegral_eq hB hA, h_lint]
    have h_eq_real : (fun x ↦ (R x).real A) =ᵐ[ν]
        fun x ↦ (condExpKernel ν (invariantSigmaAlgebra ν R) x).real A :=
      hf_ce.trans (condExpKernel_ae_eq_condExp hG hA).symm
    filter_upwards [h_eq_real] with x hx
    simp only [ProbabilityMeasure.coe_mk] at hx ⊢
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp hx
  filter_upwards [h_pm] with x hx
  exact congrArg ProbabilityMeasure.toMeasure hx

private lemma map_pair_zero_one_eq_of_isMVPS {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} [IsMarkovKernel R] (hmvps : IsMVPS P X θ ν R) :
    P.map (fun ω ↦ (X 0 ω, X 1 ω)) =
      ENNReal.ofReal (1 - 1 / (1 + θ)) • (ν.prod ν) +
        ENNReal.ofReal (1 / (1 + θ)) • (ν ⊗ₘ R) := by
  have hP := hmvps.isProbabilityMeasure
  have hθ := hmvps.pos
  have hν := hmvps.isProbabilityMeasure_base
  have : IsMarkovKernel (mvpsPredictiveKernel 1 θ ν R) :=
    isMarkovKernel_mvpsPredictiveKernel 1 hθ ν R (fun x ↦ measure_lt_top (R x) Set.univ)
  let e₁ : (Fin 1 → α) ≃ᵐ α := MeasurableEquiv.funUnique (Fin 1) α
  have hcond1 := (hmvps.hasCondDistrib le_rfl).measurableEquiv_comp_right e₁
  have h_comp : e₁ ∘ (fun ω (i : Fin 1) ↦ X i.val ω) = X 0 := rfl
  rw [h_comp] at hcond1
  have h_law01 := (hmvps.hasLaw_zero.prodMk_of_hasCondDistrib hcond1).map_eq
  rw [h_law01]
  ext S hS
  rw [Measure.compProd_apply hS, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← Measure.compProd_const, Measure.compProd_apply hS, Measure.compProd_apply hS]
  have h_ker : ∀ x : α, ((mvpsPredictiveKernel 1 θ ν R).comap e₁.symm e₁.symm.measurable) x =
      ENNReal.ofReal (1 - 1 / (1 + θ)) • ν + ENNReal.ofReal (1 / (1 + θ)) • R x := by
    intro x
    rw [Kernel.comap_apply, mvpsPredictiveKernel_eq_affinePredictiveKernel le_rfl hθ ν R,
      affinePredictiveKernel_apply le_rfl]
    simp [e₁]
  simp_rw [h_ker, add_apply, smul_apply, smul_eq_mul]
  have h_meas_ν : Measurable fun x : α ↦ ν (Prod.mk x ⁻¹' S) :=
    Kernel.measurable_kernel_prodMk_left (κ := Kernel.const α ν) hS
  have h_meas_R : Measurable fun x : α ↦ R x (Prod.mk x ⁻¹' S) :=
    Kernel.measurable_kernel_prodMk_left hS
  have h_meas_lhs : Measurable fun x : α ↦
      ENNReal.ofReal (1 - 1 / (1 + θ)) * ν (Prod.mk x ⁻¹' S) :=
    measurable_const.mul h_meas_ν
  rw [lintegral_add_left h_meas_lhs, lintegral_const_mul _ h_meas_ν,
    lintegral_const_mul _ h_meas_R]
  rfl

/-- An exchangeable probability-kernel $\mathrm{MVPS}(\theta, \nu, R)$ has $\nu$-reversible
reinforcement kernel $R$. -/
theorem isReversible_of_isMVPS
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α} {R : Kernel α α}
    [IsMarkovKernel R] (hX : TauCeti.Probability.Exchangeable P X)
    (hmvps : IsMVPS P X θ ν R) :
    IsReversible ν R := by
  have hθ := hmvps.pos
  have hν := hmvps.isProbabilityMeasure_base
  have h_exch2 : P.map (fun ω ↦ (X 1 ω, X 0 ω)) = P.map (fun ω ↦ (X 0 ω, X 1 ω)) := by
    have hperm := hX 2 (Equiv.swap (0 : Fin 2) 1)
    have hmap := congrArg (Measure.map (finTwoMeasurableEquiv α)) hperm
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
      TauCeti.Probability.blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable (finTwoMeasurableEquiv α).measurable.aemeasurable
        (AEMeasurable.of_eval fun i ↦ hmvps.aemeasurable _),
      AEMeasurable.map_map_of_aemeasurable (finTwoMeasurableEquiv α).measurable.aemeasurable
        (AEMeasurable.of_eval fun i ↦ hmvps.aemeasurable _)] at hmap
    exact hmap
  have h_swap : (P.map (fun ω ↦ (X 0 ω, X 1 ω))).map Prod.swap =
      P.map (fun ω ↦ (X 0 ω, X 1 ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
      ((hmvps.aemeasurable 0).prodMk (hmvps.aemeasurable 1))]
    exact h_exch2
  rw [map_pair_zero_one_eq_of_isMVPS hmvps, Measure.map_add _ _ measurable_swap,
    Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.prod_swap] at h_swap
  ext S _
  have h_eval := congrArg (fun m : Measure (α × α) ↦ m S) h_swap
  simp only [add_apply, smul_apply, smul_eq_mul] at h_eval
  have h_ne_top : ENNReal.ofReal (1 - 1 / (1 + θ)) * (ν.prod ν) S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.add_right_inj h_ne_top] at h_eval
  have ha1_pos : (0 : ℝ) < 1 / (1 + θ) := by positivity
  have ha1_ne_zero : ENNReal.ofReal (1 / (1 + θ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr ha1_pos).ne'
  exact (ENNReal.mul_right_inj ha1_ne_zero ENNReal.ofReal_ne_top).mp h_eval

private lemma setLIntegral_comp_self_eq_of_isMVPS {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} [IsMarkovKernel R] (hX : TauCeti.Probability.Exchangeable P X)
    (hmvps : IsMVPS P X θ ν R) (hrev : IsReversible ν R)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, (R ∘ₖ R) x B ∂ν = ∫⁻ x in A, R x B ∂ν := by
  have hP := hmvps.isProbabilityMeasure
  have hθ := hmvps.pos
  have hν := hmvps.isProbabilityMeasure_base
  have hR_comp : R ∘ₘ ν = ν := hrev.comp_eq_self
  let a₁ : ℝ := 1 / (1 + θ)
  let a₂ : ℝ := 2 / (2 + θ)
  have h_law01 := map_pair_zero_one_eq_of_isMVPS hmvps
  have h_exch02 : P.map (fun ω ↦ (X 0 ω, X 2 ω)) = P.map (fun ω ↦ (X 0 ω, X 1 ω)) :=
    ((hX.contractable (fun i ↦ hmvps.aemeasurable i)).identDistrib_pair
      (hmvps.aemeasurable 0) (hmvps.aemeasurable 2) (hmvps.aemeasurable 0)
      (hmvps.aemeasurable 1) (by decide) (by decide)).map_eq
  have h_meas_02 : P (X 0 ⁻¹' A ∩ X 2 ⁻¹' B) = P (X 0 ⁻¹' A ∩ X 1 ⁻¹' B) := by
    have h1 := Measure.map_apply_of_aemeasurable
      ((hmvps.aemeasurable 0).prodMk (hmvps.aemeasurable 2)) (hA.prod hB)
    have h2 := Measure.map_apply_of_aemeasurable
      ((hmvps.aemeasurable 0).prodMk (hmvps.aemeasurable 1)) (hA.prod hB)
    rw [← Set.mk_preimage_prod, ← h1, h_exch02, h2, Set.mk_preimage_prod]
  have : IsMarkovKernel (mvpsPredictiveKernel 2 θ ν R) :=
    isMarkovKernel_mvpsPredictiveKernel 2 hθ ν R (fun x ↦ measure_lt_top (R x) Set.univ)
  let e₂ := finTwoMeasurableEquiv α
  have hcond2 := (hmvps.hasCondDistrib (by decide : 1 ≤ 2)).measurableEquiv_comp_right e₂
  have h_comp2 : e₂ ∘ (fun ω (i : Fin 2) ↦ X i.val ω) = fun ω ↦ (X 0 ω, X 1 ω) := rfl
  rw [h_comp2] at hcond2
  let μ₀₁ : Measure (α × α) := P.map fun ω ↦ (X 0 ω, X 1 ω)
  have h_eval_02 : P (X 0 ⁻¹' A ∩ X 2 ⁻¹' B) =
      (μ₀₁ ⊗ₘ ((mvpsPredictiveKernel 2 θ ν R).comap e₂.symm e₂.symm.measurable))
        ((A ×ˢ Set.univ) ×ˢ B) := by
    have h_map := Measure.map_apply_of_aemeasurable
      (((hmvps.aemeasurable 0).prodMk (hmvps.aemeasurable 1)).prodMk (hmvps.aemeasurable 2))
      ((hA.prod MeasurableSet.univ).prod hB)
    rw [hcond2.map_eq] at h_map
    have h_set_eq : X 0 ⁻¹' A ∩ X 2 ⁻¹' B =
        (fun ω ↦ ((X 0 ω, X 1 ω), X 2 ω)) ⁻¹' ((A ×ˢ Set.univ) ×ˢ B) := by
      ext ω; simp
    rw [h_set_eq, h_map]
  have h_ker2 : ∀ p : α × α,
      ((mvpsPredictiveKernel 2 θ ν R).comap e₂.symm e₂.symm.measurable) p B =
        ENNReal.ofReal (1 - a₂) * ν B + ENNReal.ofReal (a₂ / 2) * (R p.1 B + R p.2 B) := fun p ↦ by
    rw [Kernel.comap_apply, mvpsPredictiveKernel_eq_affinePredictiveKernel (by decide) hθ ν R,
      affinePredictiveKernel_apply_set (by decide)]
    dsimp [e₂, finTwoMeasurableEquiv, a₂]
    simp [Fin.sum_univ_two]
  rw [Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB] at h_eval_02
  simp_rw [h_ker2] at h_eval_02
  have h_meas_R1 : Measurable fun p : α × α ↦ R p.1 B := (R.measurable_coe hB).comp measurable_fst
  have h_meas_R2 : Measurable fun p : α × α ↦ R p.2 B := (R.measurable_coe hB).comp measurable_snd
  have h_meas_sum : Measurable fun p : α × α ↦ R p.1 B + R p.2 B := h_meas_R1.add h_meas_R2
  rw [lintegral_add_left measurable_const,
    lintegral_const_mul (ENNReal.ofReal (a₂ / 2)) h_meas_sum,
    lintegral_add_left h_meas_R1, setLIntegral_const] at h_eval_02
  have h_μ₀₁_univ : μ₀₁ (A ×ˢ Set.univ) = ν A := by
    have h_set_eq : (fun x : Ω ↦ (X 0 x, X 1 x)) ⁻¹' (A ×ˢ Set.univ) = X 0 ⁻¹' A := by
      ext ω; simp
    rw [show μ₀₁ = P.map fun ω ↦ (X 0 ω, X 1 ω) from rfl,
      Measure.map_apply_of_aemeasurable ((hmvps.aemeasurable 0).prodMk (hmvps.aemeasurable 1))
        (hA.prod MeasurableSet.univ),
      h_set_eq, ← hmvps.hasLaw_zero.map_eq,
      Measure.map_apply_of_aemeasurable (hmvps.aemeasurable 0) hA]
  have h_int_p1 : ∫⁻ p in A ×ˢ Set.univ, R p.1 B ∂μ₀₁ = ∫⁻ x in A, R x B ∂ν := by
    have h_fst : μ₀₁.map Prod.fst = ν := by
      rw [show μ₀₁ = P.map fun ω ↦ (X 0 ω, X 1 ω) from rfl,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          ((hmvps.aemeasurable 0).prodMk (hmvps.aemeasurable 1))]
      exact hmvps.hasLaw_zero.map_eq
    rw [← lintegral_indicator (hA.prod MeasurableSet.univ)]
    have h_ind : (A ×ˢ Set.univ).indicator (fun p : α × α ↦ R p.1 B) =
        fun p ↦ A.indicator (fun x ↦ R x B) p.1 := by
      ext ⟨x, y⟩; by_cases hx : x ∈ A <;> simp [hx]
    rw [h_ind, ← lintegral_map ((R.measurable_coe hB).indicator hA) measurable_fst, h_fst,
      lintegral_indicator hA]
  have h_int_p2 : ∫⁻ p in A ×ˢ Set.univ, R p.2 B ∂μ₀₁ =
      ENNReal.ofReal (1 - a₁) * (ν A * ν B) + ENNReal.ofReal a₁ * ∫⁻ x in A, (R ∘ₖ R) x B ∂ν := by
    rw [show μ₀₁ = ENNReal.ofReal (1 - a₁) • (ν.prod ν) + ENNReal.ofReal a₁ • (ν ⊗ₘ R) from
        h_law01,
      Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    have h_ind_eq : (A ×ˢ Set.univ).indicator (fun p : α × α ↦ R p.2 B) =
        fun p ↦ A.indicator (1 : α → ℝ≥0∞) p.1 * R p.2 B := by
      ext ⟨x, y⟩; by_cases hx : x ∈ A <;> simp [hx]
    have h_ind_meas : Measurable fun p : α × α ↦ A.indicator (1 : α → ℝ≥0∞) p.1 * R p.2 B :=
      ((measurable_one.indicator hA).comp measurable_fst).mul h_meas_R2
    have h_prod_int : ∫⁻ p in A ×ˢ Set.univ, R p.2 B ∂(ν.prod ν) = ν A * ν B := by
      rw [← lintegral_indicator (hA.prod MeasurableSet.univ), h_ind_eq,
        MeasureTheory.lintegral_prod _ h_ind_meas.aemeasurable]
      simp_rw [lintegral_const_mul _ (R.measurable_coe hB), ← Measure.bind_apply hB R.aemeasurable,
        hR_comp, lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]
    have h_cp_int : ∫⁻ p in A ×ˢ Set.univ, R p.2 B ∂(ν ⊗ₘ R) = ∫⁻ x in A, (R ∘ₖ R) x B ∂ν := by
      rw [← lintegral_indicator (hA.prod MeasurableSet.univ), h_ind_eq,
        Measure.lintegral_compProd h_ind_meas]
      simp_rw [lintegral_const_mul _ (R.measurable_coe hB), ← Kernel.comp_apply' R R _ hB]
      have h_ind_A : (fun x ↦ A.indicator (1 : α → ℝ≥0∞) x * (R ∘ₖ R) x B) =
          A.indicator (fun x ↦ (R ∘ₖ R) x B) := by
        ext x; by_cases hx : x ∈ A <;> simp [hx]
      rw [h_ind_A, lintegral_indicator hA]
    rw [h_prod_int, h_cp_int]
    simp only [smul_eq_mul]
  have h_eval_01 : P (X 0 ⁻¹' A ∩ X 1 ⁻¹' B) =
      ENNReal.ofReal (1 - a₁) * (ν A * ν B) + ENNReal.ofReal a₁ * ∫⁻ x in A, R x B ∂ν := by
    have h_map := Measure.map_apply_of_aemeasurable
      ((hmvps.aemeasurable 0).prodMk (hmvps.aemeasurable 1)) (hA.prod hB)
    rw [← Set.mk_preimage_prod, ← h_map, h_law01, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.prod_prod, Measure.compProd_apply_prod hA hB]
  rw [h_μ₀₁_univ, h_int_p1, h_int_p2] at h_eval_02
  rw [← h_meas_02, h_eval_02] at h_eval_01
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; positivity
  have ha₂_pos : 0 < a₂ := by dsimp [a₂]; positivity
  have h_c1 : (1 - a₂) + (a₂ / 2) * (1 - a₁) = 1 - a₁ := by
    dsimp [a₁, a₂]; field_simp [(by positivity : 1 + θ ≠ 0), (by positivity : 2 + θ ≠ 0)]; ring
  have h_c2 : a₁ = a₂ / 2 + (a₂ / 2) * a₁ := by
    dsimp [a₁, a₂]; field_simp [(by positivity : 1 + θ ≠ 0), (by positivity : 2 + θ ≠ 0)]; ring
  have ha1_le1 : a₁ ≤ 1 := by dsimp [a₁]; rw [div_le_one (by positivity)]; linarith
  have ha2_le1 : a₂ ≤ 1 := by dsimp [a₂]; rw [div_le_one (by positivity)]; linarith
  have h_lhs_simp :
      ENNReal.ofReal (1 - a₂) * ν B * ν A +
          ENNReal.ofReal (a₂ / 2) *
            (∫⁻ x in A, R x B ∂ν +
              (ENNReal.ofReal (1 - a₁) * (ν A * ν B) +
                ENNReal.ofReal a₁ * ∫⁻ x in A, (R ∘ₖ R) x B ∂ν)) =
        (ENNReal.ofReal (1 - a₁) * (ν A * ν B) + ENNReal.ofReal (a₂ / 2) * ∫⁻ x in A, R x B ∂ν) +
          ENNReal.ofReal ((a₂ / 2) * a₁) * ∫⁻ x in A, (R ∘ₖ R) x B ∂ν := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg ha₂_pos.le zero_le_two),
      ← ENNReal.ofReal_mul (div_nonneg ha₂_pos.le zero_le_two),
      mul_assoc (ENNReal.ofReal (a₂ / 2 * (1 - a₁)))]
    have h_mul_comm : ENNReal.ofReal (1 - a₂) * ν B * ν A =
        ENNReal.ofReal (1 - a₂) * (ν A * ν B) := by ring
    rw [h_mul_comm]
    calc
      ENNReal.ofReal (1 - a₂) * (ν A * ν B) +
          (ENNReal.ofReal (a₂ / 2) * ∫⁻ x in A, R x B ∂ν +
            (ENNReal.ofReal (a₂ / 2 * (1 - a₁)) * (ν A * ν B) +
              ENNReal.ofReal (a₂ / 2 * a₁) * ∫⁻ x in A, (R ∘ₖ R) x B ∂ν))
        = ((ENNReal.ofReal (1 - a₂) + ENNReal.ofReal (a₂ / 2 * (1 - a₁))) * (ν A * ν B) +
            ENNReal.ofReal (a₂ / 2) * ∫⁻ x in A, R x B ∂ν) +
            ENNReal.ofReal (a₂ / 2 * a₁) * ∫⁻ x in A, (R ∘ₖ R) x B ∂ν := by ring
      _ = (ENNReal.ofReal (1 - a₁) * (ν A * ν B) +
            ENNReal.ofReal (a₂ / 2) * ∫⁻ x in A, R x B ∂ν) +
            ENNReal.ofReal (a₂ / 2 * a₁) * ∫⁻ x in A, (R ∘ₖ R) x B ∂ν := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha2_le1)
          (mul_nonneg (div_nonneg ha₂_pos.le zero_le_two) (sub_nonneg.mpr ha1_le1)), h_c1]
  have h_rhs_simp :
      ENNReal.ofReal (1 - a₁) * (ν A * ν B) + ENNReal.ofReal a₁ * ∫⁻ x in A, R x B ∂ν =
        (ENNReal.ofReal (1 - a₁) * (ν A * ν B) +
          ENNReal.ofReal (a₂ / 2) * ∫⁻ x in A, R x B ∂ν) +
          ENNReal.ofReal ((a₂ / 2) * a₁) * ∫⁻ x in A, R x B ∂ν := by
    nth_rw 2 [h_c2]
    rw [ENNReal.ofReal_add (div_nonneg ha₂_pos.le zero_le_two)
      (mul_nonneg (div_nonneg ha₂_pos.le zero_le_two) ha₁_pos.le), add_mul, add_assoc]
  rw [h_lhs_simp, h_rhs_simp] at h_eval_01
  have h_int_ne_top : ∫⁻ x in A, R x B ∂ν ≠ ⊤ := by
    rw [← Measure.compProd_apply_prod hA hB]; exact measure_ne_top _ _
  have h_cancel_ne_top :
      ENNReal.ofReal (1 - a₁) * (ν A * ν B) + ENNReal.ofReal (a₂ / 2) * ∫⁻ x in A, R x B ∂ν ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_int_ne_top⟩
  rw [ENNReal.add_right_inj h_cancel_ne_top] at h_eval_01
  have h_coeff_ne_zero : ENNReal.ofReal (a₂ / 2 * a₁) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (div_pos ha₂_pos zero_lt_two) ha₁_pos)).ne'
  exact (ENNReal.mul_right_inj h_coeff_ne_zero ENNReal.ofReal_ne_top).mp h_eval_01

/-- **Exchangeable probability-kernel MVPS reversibility and a.e. idempotence**: on a countably
generated (in particular standard Borel) space, every exchangeable `IsMVPS P X θ ν R` with Markov
kernel $R$ satisfies `IsReversible ν R` and $(R \circ_k R)_x = R_x$ for $\nu$-a.e. $x$. -/
theorem isReversible_and_isAEIdempotent_of_isMVPS
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α} {R : Kernel α α}
    [IsMarkovKernel R] (hX : TauCeti.Probability.Exchangeable P X)
    (hmvps : IsMVPS P X θ ν R) :
    IsReversible ν R ∧ ∀ᵐ x ∂ν, (R ∘ₖ R) x = R x := by
  have hν := hmvps.isProbabilityMeasure_base
  have hrev : IsReversible ν R := isReversible_of_isMVPS hX hmvps
  refine ⟨hrev, ?_⟩
  have h_pm : (fun x ↦ (⟨(R ∘ₖ R) x, inferInstance⟩ : ProbabilityMeasure α)) =ᵐ[ν]
      fun x ↦ ⟨R x, inferInstance⟩ := by
    refine ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq fun B hB ↦ ?_
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((R ∘ₖ R).measurable_coe hB)
      (R.measurable_coe hB) fun A hA _ ↦
        setLIntegral_comp_self_eq_of_isMVPS hX hmvps hrev hA hB
  filter_upwards [h_pm] with x hx
  exact congrArg ProbabilityMeasure.toMeasure hx

/-- On a standard Borel space, every exchangeable probability-kernel `IsMVPS P X θ ν R` admits a
sub-$\sigma$-algebra $G \le m_\alpha$ such that $R_x = \nu(\cdot \mid G)(x)$ for $\nu$-a.e.
$x$. -/
theorem exists_condExpKernel_of_isMVPS
    {Ω α : Type*} [MeasurableSpace Ω] [mα : MeasurableSpace α] [instSB : StandardBorelSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    {R : Kernel α α} [IsMarkovKernel R] (hX : TauCeti.Probability.Exchangeable P X)
    (hmvps : IsMVPS P X θ ν R) :
    ∃ G : MeasurableSpace α, G ≤ mα ∧
      ∀ᵐ x ∂ν, R x = @condExpKernel α mα instSB ν
        (@IsFiniteMeasure.mk α mα ν (hmvps.2.2.1.1.trans_lt ENNReal.one_lt_top)) G x := by
  have hν := hmvps.isProbabilityMeasure_base
  obtain ⟨hrev, hidemp⟩ := isReversible_and_isAEIdempotent_of_isMVPS hX hmvps
  exact ⟨invariantSigmaAlgebra ν R, invariantSigmaAlgebra_le ν R,
    ae_eq_condExpKernel_invariantSigmaAlgebra hrev hidemp⟩

/-- The canonical measurable map sending $x \in \alpha$ to the probability measure $R_x$ bundled as
a `ProbabilityMeasure α`, for a Markov kernel $R : \mathrm{Kernel}\,\alpha\,\alpha$. -/
noncomputable def kernelToProba {α : Type*} [MeasurableSpace α] (R : Kernel α α)
    [IsMarkovKernel R] (x : α) : ProbabilityMeasure α :=
  ⟨R x, IsMarkovKernel.isProbabilityMeasure x⟩

/-- Underlying measure coercion of `PaperLib.ProbabilityTheory.kernelToProba`. -/
@[simp, grind =]
lemma kernelToProba_coe {α : Type*} [MeasurableSpace α] (R : Kernel α α)
    [IsMarkovKernel R] (x : α) :
    (kernelToProba R x : Measure α) = R x := by
  rfl

/-- Measurability of `PaperLib.ProbabilityTheory.kernelToProba R` into the Giry $\sigma$-algebra on
`ProbabilityMeasure α`. -/
@[fun_prop]
theorem measurable_kernelToProba {α : Type*} [MeasurableSpace α] (R : Kernel α α)
    [IsMarkovKernel R] :
    Measurable (kernelToProba R) :=
  R.measurable.subtype_mk

/-- When $R_x = \mathrm{condExpKernel}\,\nu\,G\,x$ for $\nu$-a.e. $x$ on a standard Borel space
with $G \le m_\alpha$, the pushforward $(R_x).\mathrm{map}\,(\mathrm{kernelToProba}\,R)$ equals
the Dirac measure $\delta_{R_x}$ for $\nu$-almost every $x$. -/
theorem ae_map_kernelToProba_eq_dirac {α : Type*} {G : MeasurableSpace α}
    [mα : MeasurableSpace α] [StandardBorelSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {R : Kernel α α} [IsMarkovKernel R] (hG : G ≤ mα)
    (hR : ∀ᵐ x ∂ν, R x = condExpKernel ν G x) :
    ∀ᵐ x ∂ν, (R x).map (kernelToProba R) = Measure.dirac (kernelToProba R x) := by
  have hae_R : ∀ᵐ x ∂ν, ∀ᵐ y ∂(condExpKernel ν G x), R y = condExpKernel ν G y := by
    refine ae_of_ae_trim hG (Measure.ae_ae_of_ae_comp ?_)
    rwa [condExpKernel_comp_trim hG]
  have h_code_eq : ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex α,
      ∀ᵐ x ∂ν, ∀ᵐ y ∂(condExpKernel ν G x),
        (condExpKernel ν G y).real s.1 = (condExpKernel ν G x).real s.1 := by
    intro s
    have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
    let g : α → ℝ := fun x ↦ (condExpKernel ν G x).real s.1
    have hg_meas : AEStronglyMeasurable[G] g ν :=
      ((measurable_condExpKernel hs).ennreal_toReal.stronglyMeasurable).aestronglyMeasurable
    have hg_memLp : MemLp g 2 ν :=
      MemLp.of_bound (hg_meas.mono hG) 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    have h_var := fiberIntegral_sq_sub_condExpKernel_ae_eq_zero hG hg_memLp hg_meas
    have h_sq_int : ∀ x, Integrable (fun y ↦ (g y - g x) ^ 2) (condExpKernel ν G x) := fun x ↦ by
      refine Integrable.mono' (integrable_const (4 : ℝ))
        (((measurable_condExpKernel hs).mono hG le_rfl).ennreal_toReal.sub
          measurable_const |>.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ g y := measureReal_nonneg
      have h2 : g y ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have h3 : 0 ≤ g x := measureReal_nonneg
      have h4 : g x ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      nlinarith
    filter_upwards [h_var] with x hx
    have hae : (fun y ↦ (g y - g x) ^ 2) =ᵐ[condExpKernel ν G x] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (h_sq_int x)).1 hx
    filter_upwards [hae] with y hy
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hy)
  have h_code_all : ∀ᵐ x ∂ν, ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex α,
      ∀ᵐ y ∂(condExpKernel ν G x),
        (condExpKernel ν G y).real s.1 = (condExpKernel ν G x).real s.1 :=
    ae_all_iff.mpr h_code_eq
  filter_upwards [hR, hae_R, h_code_all] with x hxR hx_y hx_code
  have hx_code' : ∀ᵐ y ∂(condExpKernel ν G x),
      ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex α,
        (condExpKernel ν G y).real s.1 = (condExpKernel ν G x).real s.1 :=
    ae_all_iff.mpr hx_code
  have h_const : ∀ᵐ y ∂(R x), kernelToProba R y = kernelToProba R x := by
    rw [hxR]
    filter_upwards [hx_y, hx_code'] with y hyR hy_code
    refine TauCeti.MeasureTheory.probabilityMeasureCode_injective (funext fun s ↦ ?_)
    simp only [TauCeti.MeasureTheory.probabilityMeasureCode_apply, kernelToProba_coe]
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (by rw [hyR, hxR]; exact hy_code s)
  rw [Measure.map_congr h_const, Measure.map_const, measure_univ, one_smul]

/-- **Empirical-measure predictive reduction**: when $R_x = \mathrm{condExpKernel}\,\nu\,G\,x$
$\nu$-a.e. ($G \le m_\alpha$) and $(X_n)$ satisfies $X_0 \sim \nu$ together with the affine
predictive rule `affinePredictiveKernel n (a n) ν R` ($a_n \in [0, 1]$), the measure-valued
sequence $Y_n := R_{X_n}$ has initial law $\nu \circ (\mathrm{kernelToProba}\,R)^{-1}$ and
satisfies the empirical-measure (Dirac) affine predictive rule with weights $(a_n)$. -/
theorem hasCondDistrib_kernelToProba_affinePredictiveKernel {Ω α : Type*}
    {G : MeasurableSpace α} [MeasurableSpace Ω] [mα : MeasurableSpace α] [StandardBorelSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    {ν : Measure α} [IsProbabilityMeasure ν] {R : Kernel α α} [IsMarkovKernel R]
    (hG : G ≤ mα) (hR : ∀ᵐ x ∂ν, R x = condExpKernel ν G x)
    {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → a n ∈ Set.Icc (0 : ℝ) 1)
    (hX0 : HasLaw (X 0) ν P)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      HasCondDistrib (X n) (fun ω (i : Fin n) ↦ X i.val ω)
        (affinePredictiveKernel n (a n) ν R) P) :
    HasLaw (fun ω ↦ kernelToProba R (X 0 ω)) (ν.map (kernelToProba R)) P ∧
      ∀ n : ℕ, 1 ≤ n →
        HasCondDistrib (fun ω ↦ kernelToProba R (X n ω))
          (fun ω (i : Fin n) ↦ kernelToProba R (X i.val ω))
          (affinePredictiveKernel n (a n) (ν.map (kernelToProba R))
            (Kernel.deterministic id measurable_id)) P := by
  have hR_comp : R ∘ₘ ν = ν := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.bind_apply hB R.aemeasurable,
      lintegral_congr_ae (hR.mono fun x hx ↦ by rw [hx]),
      ← lintegral_trim hG (measurable_condExpKernel hB),
      ← Measure.bind_apply hB (Kernel.aemeasurable (condExpKernel ν G))]
    exact congrArg (fun m : Measure α ↦ m B) (condExpKernel_comp_trim hG)
  have hX_law : ∀ n : ℕ, HasLaw (X n) ν P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · exact hX0
      · have hcm := hcond (m + 1) (Nat.succ_pos m)
        refine ⟨hcm.aemeasurable_snd, ?_⟩
        let Z : Ω → Fin (m + 1) → α := fun ω i ↦ X i.val ω
        have h_snd : P.map (X (m + 1)) =
            (affinePredictiveKernel (m + 1) (a (m + 1)) ν R) ∘ₘ (P.map Z) := by
          have : IsMarkovKernel (affinePredictiveKernel (m + 1) (a (m + 1)) ν R) :=
            isMarkovKernel_affinePredictiveKernel (m + 1) (ha (m + 1) (Nat.succ_pos m)) ν R
          rw [← Measure.snd_map_prodMk₀ hcm.aemeasurable_fst hcm.aemeasurable_snd, hcm.map_eq,
            Measure.snd_compProd]
        rw [h_snd]
        ext B hB
        rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
        simp_rw [affinePredictiveKernel_apply_set (Nat.succ_pos m)]
        have h_meas_sum : Measurable fun x : Fin (m + 1) → α ↦
            ∑ i : Fin (m + 1), R (x i) B :=
          Finset.measurable_sum Finset.univ fun i _ ↦
            (R.measurable_coe hB).comp (measurable_pi_apply i)
        have h_meas_each : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
            Measurable fun x : Fin (m + 1) → α ↦ R (x i) B := fun i _ ↦
          (R.measurable_coe hB).comp (measurable_pi_apply i)
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul _ h_meas_sum, lintegral_finsetSum Finset.univ h_meas_each]
        have h_term : ∀ i : Fin (m + 1), ∫⁻ x, R (x i) B ∂(P.map Z) = ν B := fun i ↦ by
          have h_pi : (P.map Z).map (fun x : Fin (m + 1) → α ↦ x i) = ν := by
            rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
              hcm.aemeasurable_fst]
            exact (ih i.val i.isLt).map_eq
          rw [← lintegral_map (R.measurable_coe hB) (measurable_pi_apply i), h_pi,
            ← Measure.bind_apply hB R.aemeasurable, hR_comp]
        simp_rw [h_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have ha_mem := ha (m + 1) (Nat.succ_pos m)
        have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have h_univ_map : (P.map Z) Set.univ = 1 := measure_univ
        rw [h_univ_map, mul_one]
        have h_factor : ENNReal.ofReal (1 - a (m + 1)) * ν B +
            ENNReal.ofReal (a (m + 1) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ≥0∞) * ν B) =
            (ENNReal.ofReal (1 - a (m + 1)) +
              ENNReal.ofReal (a (m + 1) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ≥0∞)) *
              ν B := by
          ring
        rw [h_factor, ← ENNReal.ofReal_natCast (m + 1),
          ← ENNReal.ofReal_mul (div_nonneg ha_mem.1 hm_pos.le),
          ← ENNReal.ofReal_add (sub_nonneg.mpr ha_mem.2)
            (mul_nonneg (div_nonneg ha_mem.1 hm_pos.le) hm_pos.le),
          div_mul_cancel₀ _ hm_pos.ne', sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have hφ : Measurable (kernelToProba R) := measurable_kernelToProba R
  refine ⟨(hasLaw_map hφ.aemeasurable).comp hX0, fun n hn ↦ ?_⟩
  let φ := kernelToProba R
  let Φ : (Fin n → α) → (Fin n → ProbabilityMeasure α) := fun x i ↦ φ (x i)
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ hφ.comp (measurable_pi_apply i)
  have hcm := hcond n hn
  have hae_dirac := ae_map_kernelToProba_eq_dirac hG hR
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_dirac)
  have hZ_null : ∀ i : Fin n,
      (P.map fun ω (j : Fin n) ↦ X j.val ω) {x : Fin n → α | x i ∈ N} = 0 := fun i ↦ by
    have h_pre_eq : {x : Fin n → α | x i ∈ N} = (fun x : Fin n → α ↦ x i) ⁻¹' N := rfl
    rw [h_pre_eq,
      Measure.map_apply_of_aemeasurable hcm.aemeasurable_fst ((measurable_pi_apply i) hN_meas)]
    have h_pre : (fun ω (j : Fin n) ↦ X j.val ω) ⁻¹' ((fun x : Fin n → α ↦ x i) ⁻¹' N) =
        X i.val ⁻¹' N := rfl
    rw [h_pre, ← Measure.map_apply_of_aemeasurable (hX_law i.val).aemeasurable hN_meas,
      (hX_law i.val).map_eq, hN_zero]
  have h_ae_Z : ∀ᵐ x ∂(P.map fun ω (j : Fin n) ↦ X j.val ω),
      ∀ i : Fin n, (R (x i)).map φ = Measure.dirac (φ (x i)) := by
    rw [ae_all_iff]
    intro i
    have h_not_mem : ∀ᵐ x ∂(P.map fun ω (j : Fin n) ↦ X j.val ω), x i ∉ N := by
      rw [ae_iff]
      simpa using hZ_null i
    filter_upwards [h_not_mem] with x hx
    by_contra hne
    exact hx (hN_sub hne)
  refine ⟨((hΦ.comp_aemeasurable hcm.aemeasurable_fst).prodMk
    (hφ.comp_aemeasurable hcm.aemeasurable_snd)), ?_⟩
  have h_lhs : P.map (fun ω ↦ (fun i : Fin n ↦ φ (X i.val ω), φ (X n ω))) =
      (P.map (fun ω (i : Fin n) ↦ X i.val ω) ⊗ₘ affinePredictiveKernel n (a n) ν R).map
        (Prod.map Φ φ) := by
    rw [← hcm.map_eq, AEMeasurable.map_map_of_aemeasurable
      (hΦ.prodMap hφ).aemeasurable hcm.aemeasurable]
    rfl
  have h_rhs_base : P.map (fun ω (i : Fin n) ↦ φ (X i.val ω)) =
      (P.map fun ω (i : Fin n) ↦ X i.val ω).map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hcm.aemeasurable_fst]
    rfl
  rw [h_lhs, h_rhs_base]
  have : IsMarkovKernel (affinePredictiveKernel n (a n) ν R) :=
    isMarkovKernel_affinePredictiveKernel n (ha n hn) ν R
  have : IsMarkovKernel (affinePredictiveKernel n (a n) (ν.map φ)
      (Kernel.deterministic id measurable_id)) :=
    isMarkovKernel_affinePredictiveKernel n (ha n hn) (ν.map φ) _
  ext S hS
  rw [Measure.map_apply (hΦ.prodMap hφ) hS,
    Measure.compProd_apply (hS.preimage (hΦ.prodMap hφ)),
    Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hΦ]
  refine lintegral_congr_ae ?_
  filter_upwards [h_ae_Z] with x hx
  have h_pre_eq : Prod.mk x ⁻¹' (Prod.map Φ φ ⁻¹' S) = φ ⁻¹' (Prod.mk (Φ x) ⁻¹' S) := rfl
  rw [h_pre_eq, ← Measure.map_apply hφ (measurable_prodMk_left hS)]
  congr 1
  ext B hB
  dsimp only [φ, Φ]
  rw [Measure.map_apply hφ hB, affinePredictiveKernel_apply_set hn,
    affinePredictiveKernel_apply_set hn, Measure.map_apply hφ hB]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply hφ hB, show (R (x i)).map (kernelToProba R) =
    Measure.dirac (kernelToProba R (x i)) from hx i, Kernel.deterministic_apply, id_eq]

/-- Measurable post-processing `kernelToProba R` preserves `TauCeti.Probability.Exchangeable`. -/
theorem exchangeable_kernelToProba {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → α}
    (hX : TauCeti.Probability.Exchangeable P X) (hX_ae : ∀ n, AEMeasurable (X n) P)
    (R : Kernel α α) [IsMarkovKernel R] :
    TauCeti.Probability.Exchangeable P (fun n ω ↦ kernelToProba R (X n ω)) :=
  hX.map_values (measurable_kernelToProba R) hX_ae

/-- **Measure-valued representation for exchangeable MVPS**: on a standard Borel space, if
$(X_n)$ is an exchangeable probability-kernel `IsMVPS P X θ ν R`, then $Y_n = R_{X_n}$ is
exchangeable and satisfies
`IsMVPS P Y θ (ν.map (kernelToProba R)) (Kernel.deterministic id measurable_id)`. -/
theorem isMVPS_kernelToProba_of_exchangeable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] {P : Measure Ω} {X : ℕ → Ω → α}
    {θ : ℝ} {ν : Measure α} {R : Kernel α α} [IsMarkovKernel R]
    (hX : TauCeti.Probability.Exchangeable P X) (hmvps : IsMVPS P X θ ν R) :
    TauCeti.Probability.Exchangeable P (fun n ω ↦ kernelToProba R (X n ω)) ∧
      IsMVPS P (fun n ω ↦ kernelToProba R (X n ω)) θ (ν.map (kernelToProba R))
        (Kernel.deterministic id measurable_id) := by
  have hP := hmvps.isProbabilityMeasure
  have hθ := hmvps.pos
  have hν := hmvps.isProbabilityMeasure_base
  obtain ⟨hrev, hidemp⟩ := isReversible_and_isAEIdempotent_of_isMVPS hX hmvps
  have hR := ae_eq_condExpKernel_invariantSigmaAlgebra hrev hidemp
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n : ℝ) + θ)
  have ha : ∀ n, 1 ≤ n → a n ∈ Set.Icc (0 : ℝ) 1 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨div_nonneg hn_pos.le (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hcond : ∀ n : ℕ, 1 ≤ n →
      HasCondDistrib (X n) (fun ω (i : Fin n) ↦ X i.val ω)
        (affinePredictiveKernel n (a n) ν R) P :=
    (isMVPS_iff_affine P X θ ν R).mp hmvps |>.2.2.2.2
  obtain ⟨hY0, hYcond⟩ := hasCondDistrib_kernelToProba_affinePredictiveKernel
    (invariantSigmaAlgebra_le ν R) hR ha hmvps.hasLaw_zero hcond
  have h_exch_Y := exchangeable_kernelToProba hX (fun n ↦ hmvps.aemeasurable n) R
  have hν_map : IsProbabilityMeasure (ν.map (kernelToProba R)) := inferInstance
  refine ⟨h_exch_Y, (isMVPS_iff_affine P _ θ (ν.map (kernelToProba R))
    (Kernel.deterministic id measurable_id)).mpr ⟨hP, hθ, hν_map, hY0, hYcond⟩⟩

/-- **Polish-space measure-valued representation for exchangeable MVPS**: when $\alpha$ is a Polish
Borel space, `ProbabilityMeasure α` is standard Borel and the measure-valued sequence $(R_{X_n})$
of any exchangeable probability-kernel `IsMVPS P X θ ν R` is an exchangeable MVPS on the standard
Borel space `ProbabilityMeasure α` driven by `Kernel.deterministic id measurable_id`. -/
theorem isMVPS_kernelToProba_of_polish {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [PolishSpace α] [MeasurableSpace α] [BorelSpace α] {P : Measure Ω} {X : ℕ → Ω → α}
    {θ : ℝ} {ν : Measure α} {R : Kernel α α} [IsMarkovKernel R]
    (hX : TauCeti.Probability.Exchangeable P X) (hmvps : IsMVPS P X θ ν R) :
    StandardBorelSpace (ProbabilityMeasure α) ∧
      TauCeti.Probability.Exchangeable P (fun n ω ↦ kernelToProba R (X n ω)) ∧
        IsMVPS P (fun n ω ↦ kernelToProba R (X n ω)) θ (ν.map (kernelToProba R))
          (Kernel.deterministic id measurable_id) := by
  have : BorelSpace (ProbabilityMeasure α) :=
    ⟨MeasureTheory.ProbabilityMeasure.measurableSpace_eq_borel α⟩
  exact ⟨inferInstance, isMVPS_kernelToProba_of_exchangeable hX hmvps⟩

end PaperLib.ProbabilityTheory

end ReversibleIdempotentTheorem
