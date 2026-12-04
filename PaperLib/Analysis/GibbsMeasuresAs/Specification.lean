module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.PMF

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Kernel.Invariance

/-!
# Conditional Consistency, Effective Hamiltonians, and Detailed-Balance Reversibility

This module develops local conditional consistency, coarse-grained marginalization, and reversible
Markov dynamics for Gibbs measures across general measurable spaces, product state spaces, and
countable discrete state spaces:

1. **Positive-mass scaling and event conditioning**: scaling a reference measure by a finite nonzero
   scalar `c ∈ (0, ∞)` multiplies the partition function by `c`, shifts the log-partition function
   by `log c`, and leaves both `Measure.tilted` and `MeasureTheory.gibbsMeasure` invariant
   (`MeasureTheory.smul_tilted`, `MeasureTheory.gibbsMeasure_smul`). Conditioning a tilted or Gibbs
   measure on any measurable event `s` commutes with restricting the reference measure to `s`
   (`ProbabilityTheory.cond_tilted`, `MeasureTheory.cond_gibbsMeasure`,
   `MeasureTheory.gibbsMeasure_cond`).
2. **Coarse-grained effective Hamiltonians, conditional Gibbs specifications, and heat-bath DLR
   consistency**: on a product space `X × Y`, integrating out `X` defines the effective Hamiltonian
   `MeasureTheory.effectiveHamiltonian` via the fiberwise Helmholtz free energy, whose Gibbs
   measure on `Y` equals the second marginal of the joint Gibbs measure on `X × Y`
   (`MeasureTheory.snd_gibbsMeasure_prod`). The conditional Gibbs specification kernel
   `MeasureTheory.gibbsCondKernel` and single-subsystem heat-bath resampling kernel
   `MeasureTheory.gibbsHeatBathKernel` satisfy detailed balance (`Kernel.IsReversible`) and
   invariance (`MeasureTheory.IsGibbsConsistent`) with respect to the joint Gibbs measure, and a
   measure on `X × Y` is locally Gibbs-consistent with prescribed `Y`-marginal if and only if it
   equals the joint Gibbs measure
   (`MeasureTheory.isGibbsConsistent_and_snd_eq_iff_eq_gibbsMeasure_prod`), with universal
   two-point × singleton theorems and explicit witnesses on `Bool × Bool`.
3. **Countable Metropolis–Hastings detailed balance**: given any Markov proposal kernel `κ₀`
   reversible with respect to a reference measure `ν` on a countable measurable space with
   measurable singletons, the Metropolis–Hastings kernel `ProbabilityTheory.Kernel.metropolis` is a
   Markov kernel satisfying detailed balance and stationarity with respect to
   `MeasureTheory.gibbsMeasure ν β H`
   (`ProbabilityTheory.Kernel.isReversible_metropolis_gibbsMeasure`,
   `ProbabilityTheory.Kernel.invariant_metropolis_gibbsMeasure`).

## Main declarations

- `MeasureTheory.smul_tilted`, `MeasureTheory.gibbsPartition_smul_measure`,
  `MeasureTheory.logPartition_smul_measure`, `MeasureTheory.gibbsMeasure_smul`: positive scalar
  equivariance of partition functions and scale invariance of tilted and Gibbs measures.
- `ProbabilityTheory.cond_tilted`, `MeasureTheory.cond_gibbsMeasure`,
  `MeasureTheory.gibbsMeasure_cond`: commutation of event conditioning with exponential tilting and
  Gibbs reweighting.
- `MeasureTheory.effectiveHamiltonian`, `MeasureTheory.gibbsCondKernel`,
  `MeasureTheory.gibbsHeatBathKernel`, `MeasureTheory.IsGibbsConsistent`: coarse-grained effective
  Hamiltonian, conditional Gibbs specification kernel, heat-bath resampling kernel, and local DLR
  consistency predicate.
- `MeasureTheory.integrable_gibbsPartition_slice`, `MeasureTheory.gibbsPartition_prod`,
  `MeasureTheory.gibbsPartition_effectiveHamiltonian`, `MeasureTheory.snd_gibbsMeasure_prod`:
  fiberwise partition integrability, Fubini factorization of the product partition function, and
  marginalization of a joint Gibbs measure onto its effective Hamiltonian.
- `MeasureTheory.isReversible_gibbsHeatBathKernel`, `MeasureTheory.invariant_gibbsHeatBathKernel`,
  `MeasureTheory.isGibbsConsistent_gibbsMeasure_prod`,
  `MeasureTheory.bind_gibbsHeatBathKernel_apply`,
  `MeasureTheory.bind_gibbsHeatBathKernel_eq_of_snd_eq`,
  `MeasureTheory.IsGibbsConsistent.eq_of_snd_eq`,
  `MeasureTheory.isGibbsConsistent_and_snd_eq_iff_eq_gibbsMeasure_prod`,
  `MeasureTheory.isGibbsConsistent_twoPoint_prod`,
  `MeasureTheory.not_isGibbsConsistent_dirac_twoPoint_prod`,
  `MeasureTheory.exists_isGibbsConsistent_bool_prod`,
  `MeasureTheory.exists_not_isGibbsConsistent_bool_prod`: heat-bath detailed balance, marginal
  integral formula and uniqueness, DLR characterization of product Gibbs states, and discrete
  two-point and `Bool × Bool` witnesses.
- `ProbabilityTheory.Kernel.metropolisPMF`,
  `ProbabilityTheory.Kernel.metropolis`, `ProbabilityTheory.Kernel.instIsMarkovKernelMetropolis`,
  `ProbabilityTheory.Kernel.metropolis_apply_singleton_of_ne`,
  `ProbabilityTheory.Kernel.metropolis_apply_singleton_self`,
  `ProbabilityTheory.Kernel.isReversible_metropolis_gibbsMeasure`,
  `ProbabilityTheory.Kernel.invariant_metropolis_gibbsMeasure`: Metropolis–Hastings row PMF and
  Markov kernel construction, transition weights, detailed balance, and Gibbs invariance.
-/

@[expose] public section

open scoped ENNReal ProbabilityTheory

/-! ### Positive-mass scaling and event conditioning -/

namespace MeasureTheory

section Scaling

variable {X : Type*} [MeasurableSpace X]

/-- Scaling a reference measure $\mu$ by a finite nonzero factor $c \in (0, \infty)$ leaves its
exponential tilt $\mu.\mathrm{tilted}(f)$ unchanged unconditionally (including when $\mu = 0$ or
$\exp \circ f$ is not $\mu$-integrable). -/
theorem smul_tilted {μ : Measure X} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) (f : X → ℝ) :
    (c • μ).tilted f = μ.tilted f := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc₀ hc_top
  rw [Measure.tilted, Measure.tilted, integral_smul_measure, smul_eq_mul,
    withDensity_smul_measure]
  ext s hs
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul' _ _ hc_top]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  nth_rw 1 [← ENNReal.ofReal_toReal hc_top]
  rw [← ENNReal.ofReal_mul hc_pos.le, mul_div_assoc', mul_div_mul_left _ _ hc_pos.ne']

/-- Scaling the reference measure $\nu$ by $c \in \mathbb{R}_{\ge 0}^\infty$ multiplies the Gibbs
partition function by `c.toReal`. -/
theorem gibbsPartition_smul_measure (ν : Measure X) (c : ℝ≥0∞) (β : ℝ) (H : X → ℝ) :
    gibbsPartition (c • ν) β H = c.toReal * gibbsPartition ν β H := by
  rw [gibbsPartition_def, integral_smul_measure, smul_eq_mul, gibbsPartition_def]

/-- Against a nonzero reference measure $\nu$ with $\exp(-\beta H)$ integrable, scaling $\nu$ by a
finite nonzero scalar $c \in (0, \infty)$ shifts `logPartition` by $\log c$. -/
theorem logPartition_smul_measure {ν : Measure X} [NeZero ν] {c : ℝ≥0∞} (hc₀ : c ≠ 0)
    (hc_top : c ≠ ∞) {β : ℝ} {H : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    logPartition (c • ν) β H = logPartition ν β H + Real.log c.toReal := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc₀ hc_top
  rw [logPartition_def, gibbsPartition_smul_measure,
    Real.log_mul hc_pos.ne' (gibbsPartition_pos hZ).ne', logPartition_def, add_comm]

/-- Scaling the reference measure $\nu$ by a finite nonzero factor $c \in (0, \infty)$ leaves
`gibbsMeasure ν β H` invariant unconditionally. -/
theorem gibbsMeasure_smul {ν : Measure X} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ∞)
    (β : ℝ) (H : X → ℝ) :
    gibbsMeasure (c • ν) β H = gibbsMeasure ν β H := by
  rw [gibbsMeasure_def, gibbsMeasure_def, smul_tilted hc₀ hc_top]

end Scaling

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- Conditioning an exponentially tilted measure $\mu.\mathrm{tilted}(f)$ (with $\exp \circ f$
integrable against $\mu$) on a measurable event $s$ agrees with tilting the restricted measure
$\mu|_s$ by $f$, including when $\mu(s) = 0$ where both sides vanish. -/
theorem cond_tilted {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {s : Set X}
    (hf : Integrable (fun x ↦ Real.exp (f x)) μ) (hs : MeasurableSet s) :
    cond (μ.tilted f) s = (μ.restrict s).tilted f := by
  by_cases hμs : μ s = 0
  · have hrs : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr hμs
    have hts : μ.tilted f s = 0 := tilted_absolutelyContinuous μ f hμs
    simp [hrs, hts]
  · have hμ0 : NeZero μ := ⟨fun h ↦ hμs (by simp [h])⟩
    have hrs0 : NeZero (μ.restrict s) := ⟨fun h ↦ hμs (Measure.restrict_eq_zero.mp h)⟩
    have hZ : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos hf
    have hZs : 0 < ∫ x in s, Real.exp (f x) ∂μ := integral_exp_pos hf.integrableOn
    have hts : μ.tilted f s =
        ENNReal.ofReal ((∫ a in s, Real.exp (f a) ∂μ) / ∫ x, Real.exp (f x) ∂μ) := by
      rw [tilted_apply_eq_ofReal_integral' f hs]
      simp_rw [div_eq_mul_inv, integral_mul_const]
    ext t ht
    rw [cond_apply hs, hts, tilted_apply' _ _ (hs.inter ht), tilted_apply' _ _ ht,
      Measure.restrict_restrict ht, Set.inter_comm t s]
    have h_pos : 0 < (∫ a in s, Real.exp (f a) ∂μ) / ∫ x, Real.exp (f x) ∂μ := div_pos hZs hZ
    rw [← ENNReal.ofReal_inv_of_pos h_pos, inv_div,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (hs.inter ht) fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hZ.le hZs.le)]
    congr 1
    field_simp [hZ.ne', hZs.ne']

end ProbabilityTheory

namespace MeasureTheory

section Conditioning

variable {X : Type*} [MeasurableSpace X]

/-- Conditioning `gibbsMeasure ν β H` (with $\exp(-\beta H)$ integrable against $\nu$) on a
measurable event $s$ yields the Gibbs measure with restricted reference measure $\nu|_s$. -/
theorem cond_gibbsMeasure {ν : Measure X} {β : ℝ} {H : X → ℝ} {s : Set X}
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hs : MeasurableSet s) :
    ProbabilityTheory.cond (gibbsMeasure ν β H) s = gibbsMeasure (ν.restrict s) β H := by
  rw [gibbsMeasure_def, ProbabilityTheory.cond_tilted hZ hs, gibbsMeasure_def]

/-- For a measurable event $s$ of finite positive $\nu$-measure and $\nu$-integrable
$\exp(-\beta H)$, the Gibbs measure relative to the conditional reference $\nu(\cdot \mid s)$
equals the conditional Gibbs measure $(\mu_{\nu,\beta,H})(\cdot \mid s)$. -/
theorem gibbsMeasure_cond {ν : Measure X} {β : ℝ} {H : X → ℝ} {s : Set X}
    (hν₀ : ν s ≠ 0) (hν_top : ν s ≠ ∞)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hs : MeasurableSet s) :
    gibbsMeasure (ProbabilityTheory.cond ν s) β H =
      ProbabilityTheory.cond (gibbsMeasure ν β H) s := by
  rw [ProbabilityTheory.cond, gibbsMeasure_smul (ENNReal.inv_ne_zero.mpr hν_top)
    (ENNReal.inv_ne_top.mpr hν₀), cond_gibbsMeasure hZ hs]

end Conditioning

/-! ### Effective Hamiltonian, conditional Gibbs specification, and heat-bath DLR consistency -/

section EffectiveHamiltonianDef

variable {X Y : Type*} [MeasurableSpace X]

/-- The **coarse-grained effective Hamiltonian**
$H_{\mathrm{eff}}(y) = F_{\nu_X}(\beta, H(\cdot, y))$ obtained by integrating out the first
subsystem $X$ with reference measure $\nu_X$. -/
noncomputable def effectiveHamiltonian (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (y : Y) : ℝ :=
  helmholtzFreeEnergy νX β (fun x ↦ H (x, y))

/-- Defining formula for `MeasureTheory.effectiveHamiltonian`. -/
theorem effectiveHamiltonian_def (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) :
    effectiveHamiltonian νX β H = fun y ↦ helmholtzFreeEnergy νX β (fun x ↦ H (x, y)) :=
  rfl

/-- Pointwise evaluation of `effectiveHamiltonian νX β H` at `y : Y` as the fiberwise Helmholtz
free energy. -/
@[simp, grind =]
theorem effectiveHamiltonian_apply (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (y : Y) :
    effectiveHamiltonian νX β H y = helmholtzFreeEnergy νX β (fun x ↦ H (x, y)) :=
  rfl

end EffectiveHamiltonianDef

section SpecificationAndDLR

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **conditional Gibbs specification kernel** from $Y$ to $X$ sending an external configuration
$y \in Y$ to the fiberwise Gibbs measure $\mu_{\nu_X,\beta,H(\cdot, y)}$ on $X$. -/
noncomputable def gibbsCondKernel (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (hH : Measurable H) :
    ProbabilityTheory.Kernel Y X where
  toFun y := gibbsMeasure νX β (fun x ↦ H (x, y))
  measurable' := by
    simp_rw [gibbsMeasure_def]
    exact Measure.measurable_tilted νX ((measurable_const.mul (hH.comp measurable_swap)).neg)

/-- Defining formula for `MeasureTheory.gibbsCondKernel` on configurations $y \in Y$. -/
theorem gibbsCondKernel_def (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (hH : Measurable H) :
    ⇑(gibbsCondKernel νX β H hH) = fun y ↦ gibbsMeasure νX β (fun x ↦ H (x, y)) :=
  rfl

/-- Evaluating `gibbsCondKernel νX β H hH` at `y : Y` returns the fiberwise Gibbs measure on
`X`. -/
@[simp, grind =]
theorem gibbsCondKernel_apply (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (hH : Measurable H)
    (y : Y) :
    gibbsCondKernel νX β H hH y = gibbsMeasure νX β (fun x ↦ H (x, y)) :=
  rfl

/-- Every conditional Gibbs specification kernel is uniformly bounded by $1$, hence finite. -/
instance instIsFiniteKernelGibbsCondKernel (νX : Measure X) (β : ℝ) (H : X × Y → ℝ)
    (hH : Measurable H) :
    ProbabilityTheory.IsFiniteKernel (gibbsCondKernel νX β H hH) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y ↦ by rw [gibbsCondKernel_apply]; exact prob_le_one⟩⟩

/-- When $\nu_X \neq 0$ and $\exp(-\beta H(\cdot, y))$ is $\nu_X$-integrable for every $y \in Y$,
`gibbsCondKernel νX β H hH` is a Markov kernel. -/
theorem isMarkovKernel_gibbsCondKernel {νX : Measure X} [NeZero νX] {β : ℝ} {H : X × Y → ℝ}
    (hH : Measurable H) (hZ_slice : ∀ y, Integrable (fun x ↦ Real.exp (-(β * H (x, y)))) νX) :
    ProbabilityTheory.IsMarkovKernel (gibbsCondKernel νX β H hH) :=
  ⟨fun y ↦ isProbabilityMeasure_gibbsMeasure (hZ_slice y)⟩

/-- The **single-subsystem heat-bath resampling kernel** on $X \times Y$, which resamples the first
coordinate from $\mu_{\nu_X,\beta,H(\cdot, y)}$ while keeping the second coordinate $y$ fixed via
$\delta_y$. -/
noncomputable def gibbsHeatBathKernel (νX : Measure X) (β : ℝ) (H : X × Y → ℝ)
    (hH : Measurable H) : ProbabilityTheory.Kernel (X × Y) (X × Y) :=
  ((gibbsCondKernel νX β H hH).comap Prod.snd measurable_snd) ×ₖ
    ProbabilityTheory.Kernel.deterministic Prod.snd measurable_snd

/-- Defining formula for `MeasureTheory.gibbsHeatBathKernel`. -/
theorem gibbsHeatBathKernel_def (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (hH : Measurable H) :
    gibbsHeatBathKernel νX β H hH =
      ((gibbsCondKernel νX β H hH).comap Prod.snd measurable_snd) ×ₖ
        ProbabilityTheory.Kernel.deterministic Prod.snd measurable_snd :=
  rfl

/-- Evaluating `gibbsHeatBathKernel νX β H hH` at `z : X × Y` yields the product of the fiberwise
Gibbs measure at `z.2` and `Measure.dirac z.2`. -/
@[simp, grind =]
theorem gibbsHeatBathKernel_apply (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (hH : Measurable H)
    (z : X × Y) :
    gibbsHeatBathKernel νX β H hH z =
      (gibbsMeasure νX β (fun x ↦ H (x, z.2))).prod (Measure.dirac z.2) := by
  rw [gibbsHeatBathKernel_def, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.comap_apply, gibbsCondKernel_apply,
    ProbabilityTheory.Kernel.deterministic_apply]

/-- When $\nu_X \neq 0$ and $\exp(-\beta H(\cdot, y))$ is $\nu_X$-integrable for every $y \in Y$,
`gibbsHeatBathKernel νX β H hH` is a Markov kernel. -/
theorem isMarkovKernel_gibbsHeatBathKernel {νX : Measure X} [NeZero νX] {β : ℝ} {H : X × Y → ℝ}
    (hH : Measurable H) (hZ_slice : ∀ y, Integrable (fun x ↦ Real.exp (-(β * H (x, y)))) νX) :
    ProbabilityTheory.IsMarkovKernel (gibbsHeatBathKernel νX β H hH) := by
  have := isMarkovKernel_gibbsCondKernel hH hZ_slice
  rw [gibbsHeatBathKernel_def]
  infer_instance

/-- A measure $\mu$ on $X \times Y$ is **locally Gibbs-consistent** (DLR-consistent on $X$) with
$(\nu_X, \beta, H)$ if $\mu$ is invariant under the heat-bath resampling kernel
`gibbsHeatBathKernel νX β H hH`. -/
def IsGibbsConsistent (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (hH : Measurable H)
    (μ : Measure (X × Y)) : Prop :=
  (gibbsHeatBathKernel νX β H hH).Invariant μ

/-- Defining characterization of `MeasureTheory.IsGibbsConsistent`. -/
theorem isGibbsConsistent_def (νX : Measure X) (β : ℝ) (H : X × Y → ℝ) (hH : Measurable H)
    (μ : Measure (X × Y)) :
    IsGibbsConsistent νX β H hH μ ↔ (gibbsHeatBathKernel νX β H hH).Invariant μ :=
  Iff.rfl

/-- Simp characterization unfolding `MeasureTheory.IsGibbsConsistent` as invariance under
`gibbsHeatBathKernel`. -/
@[simp, grind =]
theorem isGibbsConsistent_iff {νX : Measure X} {β : ℝ} {H : X × Y → ℝ} {hH : Measurable H}
    {μ : Measure (X × Y)} :
    IsGibbsConsistent νX β H hH μ ↔ (gibbsHeatBathKernel νX β H hH).Invariant μ :=
  Iff.rfl

/-- **Fiberwise partition function integrability**: for $s$-finite measures $\nu_X$ and $\nu_Y$
with $\exp(-\beta H)$ integrable against $\nu_X \otimes \nu_Y$, the fiberwise partition function
$y \mapsto Z_{\nu_X}(\beta, H(\cdot, y))$ is $\nu_Y$-integrable. -/
theorem integrable_gibbsPartition_slice {νX : Measure X} {νY : Measure Y} [SFinite νX] [SFinite νY]
    {β : ℝ} {H : X × Y → ℝ} (hZ : Integrable (fun z ↦ Real.exp (-(β * H z))) (νX.prod νY)) :
    Integrable (fun y ↦ gibbsPartition νX β (fun x ↦ H (x, y))) νY := by
  simpa only [gibbsPartition_def] using hZ.integral_prod_right

/-- **Fubini factorization of the product partition function**: for $s$-finite measures $\nu_X$ and
$\nu_Y$ with $\exp(-\beta H)$ integrable against $\nu_X \otimes \nu_Y$, the joint partition function
integrates the fiberwise partition functions over $Y$. -/
theorem gibbsPartition_prod {νX : Measure X} {νY : Measure Y} [SFinite νX] [SFinite νY] {β : ℝ}
    {H : X × Y → ℝ} (hZ : Integrable (fun z ↦ Real.exp (-(β * H z))) (νX.prod νY)) :
    gibbsPartition (νX.prod νY) β H = ∫ y, gibbsPartition νX β (fun x ↦ H (x, y)) ∂νY := by
  rw [gibbsPartition_def, integral_prod_symm _ hZ]
  simp_rw [gibbsPartition_def]

/-- **Coarse-grained partition function identity**: for $s$-finite $\nu_X, \nu_Y$ with
$\nu_X \neq 0$, $\beta \neq 0$, and $\exp(-\beta H) \in L^1(\nu_X \otimes \nu_Y)$, the effective
Boltzmann factor $\exp(-\beta H_{\mathrm{eff}})$ is $\nu_Y$-integrable and its partition function
equals the joint partition function $Z_{\nu_X \otimes \nu_Y}(\beta, H)$. -/
theorem gibbsPartition_effectiveHamiltonian {νX : Measure X} {νY : Measure Y}
    [SFinite νX] [SFinite νY] [NeZero νX] {β : ℝ} {H : X × Y → ℝ} (hβ : β ≠ 0)
    (hZ : Integrable (fun z ↦ Real.exp (-(β * H z))) (νX.prod νY)) :
    Integrable (fun y ↦ Real.exp (-(β * effectiveHamiltonian νX β H y))) νY ∧
      gibbsPartition νY β (effectiveHamiltonian νX β H) = gibbsPartition (νX.prod νY) β H := by
  have hae : (fun y ↦ Real.exp (-(β * effectiveHamiltonian νX β H y))) =ᵐ[νY]
      fun y ↦ gibbsPartition νX β (fun x ↦ H (x, y)) := by
    filter_upwards [hZ.prod_left_ae] with y hy
    rw [effectiveHamiltonian_apply, mul_helmholtzFreeEnergy hβ, neg_neg, exp_logPartition hy]
  refine ⟨(integrable_gibbsPartition_slice hZ).congr hae.symm, ?_⟩
  rw [gibbsPartition_def, integral_congr_ae hae, ← gibbsPartition_prod hZ]

/-- **Marginalization onto the effective Hamiltonian**: for $s$-finite $\nu_X, \nu_Y$ with
$\nu_X \neq 0$, $\beta \neq 0$, and $\exp(-\beta H) \in L^1(\nu_X \otimes \nu_Y)$, the $Y$-marginal
of the joint Gibbs measure $\mu_{\nu_X \otimes \nu_Y,\beta,H}$ is the Gibbs measure on $Y$ with
effective Hamiltonian $H_{\mathrm{eff}}$. -/
theorem snd_gibbsMeasure_prod {νX : Measure X} {νY : Measure Y}
    [SFinite νX] [SFinite νY] [NeZero νX] {β : ℝ} {H : X × Y → ℝ} (hβ : β ≠ 0)
    (hZ : Integrable (fun z ↦ Real.exp (-(β * H z))) (νX.prod νY)) :
    (gibbsMeasure (νX.prod νY) β H).snd = gibbsMeasure νY β (effectiveHamiltonian νX β H) := by
  rcases eq_zero_or_neZero νY with rfl | hνY
  · have h0 : νX.prod (0 : Measure Y) = 0 := by
      ext s hs
      rw [Measure.prod_apply hs]
      simp
    simp [h0]
  · have hprod_ne : NeZero (νX.prod νY) :=
      ⟨fun h ↦ by
        have h1 : (νX.prod νY) Set.univ = 0 := by simp [h]
        rw [← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero] at h1
        exact h1.elim (NeZero.ne _) (NeZero.ne _)⟩
    obtain ⟨_, hpart_eq⟩ := gibbsPartition_effectiveHamiltonian hβ hZ
    have hae : (fun y ↦ Real.exp (-(β * effectiveHamiltonian νX β H y))) =ᵐ[νY]
        fun y ↦ gibbsPartition νX β (fun x ↦ H (x, y)) := by
      filter_upwards [hZ.prod_left_ae] with y hy
      rw [effectiveHamiltonian_apply, mul_helmholtzFreeEnergy hβ, neg_neg, exp_logPartition hy]
    have hZ_pos : 0 < gibbsPartition (νX.prod νY) β H := gibbsPartition_pos hZ
    ext B hB
    rw [Measure.snd_apply hB, gibbsMeasure_apply' _ _ _ (measurable_snd hB),
      gibbsMeasure_apply' _ _ _ hB, hpart_eq]
    have hpre : Prod.snd ⁻¹' B = (Set.univ : Set X) ×ˢ B := by ext; simp
    rw [hpre, ← Measure.prod_restrict, lintegral_prod_symm]
    · rw [Measure.restrict_univ]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hZ.prod_left_ae, ae_restrict_of_ae hae] with y hy hy_eq
      rw [hy_eq]
      simp_rw [ENNReal.ofReal_div_of_pos hZ_pos, div_eq_mul_inv]
      rw [lintegral_mul_const'' _ hy.1.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ← gibbsPartition_def]
    · rw [Measure.prod_restrict]
      exact ((hZ.1.aemeasurable.div_const _).ennreal_ofReal).restrict

private lemma gibbsHeatBathKernel_apply_set (νX : Measure X) (β : ℝ) (H : X × Y → ℝ)
    (hH : Measurable H) (z : X × Y) {F : Set (X × Y)} (hF : MeasurableSet F) :
    gibbsHeatBathKernel νX β H hH z F =
      ENNReal.ofReal (gibbsPartition νX β (fun x ↦ H (x, z.2)))⁻¹ *
        ∫⁻ x' in (fun x ↦ (x, z.2)) ⁻¹' F,
          ENNReal.ofReal (Real.exp (-(β * H (x', z.2)))) ∂νX := by
  rw [gibbsHeatBathKernel_apply, Measure.prod_apply hF]
  have hslice (x' : X) :
      Measure.dirac z.2 (Prod.mk x' ⁻¹' F) =
        ((fun x ↦ (x, z.2)) ⁻¹' F).indicator (fun _ ↦ (1 : ℝ≥0∞)) x' := by
    rw [Measure.dirac_apply' _ (measurable_prodMk_left hF)]
    rfl
  simp_rw [hslice]
  have hmeas_slice : MeasurableSet ((fun x ↦ (x, z.2)) ⁻¹' F) :=
    (measurable_id.prodMk measurable_const) hF
  have hmeas_exp : Measurable fun x' : X ↦ ENNReal.ofReal (Real.exp (-(β * H (x', z.2)))) :=
    ((measurable_const.mul
      (hH.comp (measurable_id.prodMk measurable_const))).neg.exp).ennreal_ofReal
  rw [lintegral_indicator hmeas_slice, setLIntegral_one, gibbsMeasure_apply' _ _ _ hmeas_slice]
  simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm _ (ENNReal.ofReal _⁻¹)]
  rw [lintegral_const_mul _ hmeas_exp]

/-- **Heat-bath detailed balance**: for $s$-finite $\nu_X, \nu_Y$ and jointly measurable $H$, the
single-subsystem heat-bath kernel `gibbsHeatBathKernel νX β H hH` is reversible with respect to the
joint Gibbs measure `gibbsMeasure (νX.prod νY) β H`. -/
theorem isReversible_gibbsHeatBathKernel {νX : Measure X} {νY : Measure Y}
    [SFinite νX] [SFinite νY] {β : ℝ} {H : X × Y → ℝ} (hH : Measurable H) :
    (gibbsHeatBathKernel νX β H hH).IsReversible (gibbsMeasure (νX.prod νY) β H) := by
  intro E F hE hF
  have hflux (A B : Set (X × Y)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ z in A, gibbsHeatBathKernel νX β H hH z B ∂gibbsMeasure (νX.prod νY) β H =
        ∫⁻ y,
          ENNReal.ofReal (gibbsPartition (νX.prod νY) β H)⁻¹ *
            ENNReal.ofReal (gibbsPartition νX β (fun x ↦ H (x, y)))⁻¹ *
            ((∫⁻ x in (fun x ↦ (x, y)) ⁻¹' A, ENNReal.ofReal (Real.exp (-(β * H (x, y)))) ∂νX) *
              (∫⁻ x' in (fun x ↦ (x, y)) ⁻¹' B, ENNReal.ofReal (Real.exp (-(β * H (x', y)))) ∂νX))
          ∂νY := by
    rw [← lintegral_indicator hA, lintegral_gibbsMeasure]
    have hmeas_int : Measurable fun z : X × Y ↦
        ENNReal.ofReal (Real.exp (-(β * H z)) / gibbsPartition (νX.prod νY) β H) *
          A.indicator (fun z ↦ gibbsHeatBathKernel νX β H hH z B) z :=
      (((measurable_const.mul hH).neg.exp.div_const _).ennreal_ofReal).mul
        (((gibbsHeatBathKernel νX β H hH).measurable_coe hB).indicator hA)
    rw [lintegral_prod_symm _ hmeas_int.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hslice_A : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' A) :=
      (measurable_id.prodMk measurable_const) hA
    have hmeas_exp : Measurable fun x : X ↦ ENNReal.ofReal (Real.exp (-(β * H (x, y)))) :=
      ((measurable_const.mul
        (hH.comp (measurable_id.prodMk measurable_const))).neg.exp).ennreal_ofReal
    have hinner (x : X) :
        ENNReal.ofReal (Real.exp (-(β * H (x, y))) / gibbsPartition (νX.prod νY) β H) *
            A.indicator (fun z ↦ gibbsHeatBathKernel νX β H hH z B) (x, y) =
          ((fun x ↦ (x, y)) ⁻¹' A).indicator
            (fun x ↦ ENNReal.ofReal (gibbsPartition (νX.prod νY) β H)⁻¹ *
              ENNReal.ofReal (gibbsPartition νX β (fun x' ↦ H (x', y)))⁻¹ *
              (ENNReal.ofReal (Real.exp (-(β * H (x, y)))) *
                ∫⁻ x' in (fun x' ↦ (x', y)) ⁻¹' B,
                  ENNReal.ofReal (Real.exp (-(β * H (x', y)))) ∂νX)) x := by
      by_cases hx : (x, y) ∈ A
      · have hx' : x ∈ (fun x ↦ (x, y)) ⁻¹' A := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx',
          gibbsHeatBathKernel_apply_set _ _ _ hH _ hB, div_eq_mul_inv,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
      · have hx' : x ∉ (fun x ↦ (x, y)) ⁻¹' A := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', mul_zero]
    simp_rw [hinner]
    rw [lintegral_indicator hslice_A]
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ ((hmeas_exp.mul_const _).const_mul _),
      lintegral_const_mul _ (hmeas_exp.mul_const _), lintegral_mul_const _ hmeas_exp]
  rw [hflux E F hE hF, hflux F E hF hE]
  refine lintegral_congr fun y ↦ ?_
  rw [mul_comm (∫⁻ x in (fun x ↦ (x, y)) ⁻¹' E, _ ∂νX)]

/-- **Heat-bath stationarity**: for $s$-finite $\nu_X, \nu_Y$ and jointly measurable $H$, the joint
Gibbs measure `gibbsMeasure (νX.prod νY) β H` is invariant under `gibbsHeatBathKernel νX β H hH`
(without requiring slice integrability on $\nu_Y$-null fibers). -/
theorem invariant_gibbsHeatBathKernel {νX : Measure X} {νY : Measure Y}
    [SFinite νX] [SFinite νY] {β : ℝ} {H : X × Y → ℝ} (hH : Measurable H) :
    (gibbsHeatBathKernel νX β H hH).Invariant (gibbsMeasure (νX.prod νY) β H) := by
  ext F hF
  rw [Measure.bind_apply hF (gibbsHeatBathKernel νX β H hH).aemeasurable]
  by_cases hZ : Integrable (fun z ↦ Real.exp (-(β * H z))) (νX.prod νY)
  · rcases eq_zero_or_neZero νX with rfl | hνX
    · have h0 : (0 : Measure X).prod νY = 0 := by simp
      simp [h0]
    · rcases eq_zero_or_neZero νY with rfl | hνY
      · have h0 : νX.prod (0 : Measure Y) = 0 := by
          ext s hs
          rw [Measure.prod_apply hs]
          simp
        simp [h0]
      · have hrev := isReversible_gibbsHeatBathKernel (νX := νX) (νY := νY) (β := β) hH
          MeasurableSet.univ hF
        rw [Measure.restrict_univ] at hrev
        rw [hrev, ← lintegral_indicator hF, lintegral_gibbsMeasure, gibbsMeasure_apply' _ _ _ hF,
          ← lintegral_indicator hF]
        have hmeas1 : Measurable fun z : X × Y ↦
            ENNReal.ofReal (Real.exp (-(β * H z)) / gibbsPartition (νX.prod νY) β H) *
              F.indicator (fun z ↦ gibbsHeatBathKernel νX β H hH z Set.univ) z :=
          (((measurable_const.mul hH).neg.exp.div_const _).ennreal_ofReal).mul
            (((gibbsHeatBathKernel νX β H hH).measurable_coe MeasurableSet.univ).indicator hF)
        have hmeas2 : Measurable fun z : X × Y ↦
            F.indicator
              (fun x ↦ ENNReal.ofReal (Real.exp (-(β * H x)) / gibbsPartition (νX.prod νY) β H))
              z :=
          (((measurable_const.mul hH).neg.exp.div_const _).ennreal_ofReal).indicator hF
        rw [lintegral_prod_symm _ hmeas1.aemeasurable, lintegral_prod_symm _ hmeas2.aemeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [hZ.prod_left_ae] with y hy
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : (x, y) ∈ F
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, gibbsHeatBathKernel_apply,
            ← Set.univ_prod_univ, Measure.prod_prod]
          have : IsProbabilityMeasure (gibbsMeasure νX β (fun x ↦ H (x, y))) :=
            isProbabilityMeasure_gibbsMeasure hy
          simp
        · simp [hx]
  · simp [gibbsMeasure_of_not_integrable hZ]

/-- Every joint product Gibbs measure `gibbsMeasure (νX.prod νY) β H` on $s$-finite factors is
locally DLR-consistent on $X$. -/
theorem isGibbsConsistent_gibbsMeasure_prod {νX : Measure X} {νY : Measure Y}
    [SFinite νX] [SFinite νY] {β : ℝ} {H : X × Y → ℝ} (hH : Measurable H) :
    IsGibbsConsistent νX β H hH (gibbsMeasure (νX.prod νY) β H) :=
  invariant_gibbsHeatBathKernel hH

/-- **Marginal integral formula for the heat-bath kernel**: for every measure $\mu$ on $X \times Y$
and measurable set $E \subseteq X \times Y$, pushing $\mu$ through `gibbsHeatBathKernel νX β H hH`
integrates the conditional fiber product `(gibbsCondKernel νX β H hH y).prod (Measure.dirac y)`
against the second marginal `μ.snd`. -/
theorem bind_gibbsHeatBathKernel_apply {νX : Measure X} {β : ℝ} {H : X × Y → ℝ}
    {hH : Measurable H} (μ : Measure (X × Y)) {E : Set (X × Y)} (hE : MeasurableSet E) :
    (μ.bind (gibbsHeatBathKernel νX β H hH)) E =
      ∫⁻ y, ((gibbsCondKernel νX β H hH y).prod (Measure.dirac y)) E ∂μ.snd := by
  let η : ProbabilityTheory.Kernel Y (X × Y) :=
    gibbsCondKernel νX β H hH ×ₖ ProbabilityTheory.Kernel.id
  have hker : gibbsHeatBathKernel νX β H hH = η.comap Prod.snd measurable_snd := by
    ext z : 1
    rw [gibbsHeatBathKernel_apply, ProbabilityTheory.Kernel.comap_apply,
      ProbabilityTheory.Kernel.prod_apply, gibbsCondKernel_apply,
      ProbabilityTheory.Kernel.id_apply]
  have hηE : Measurable fun y ↦ η y E := η.measurable_coe hE
  rw [hker, Measure.bind_apply hE (η.comap Prod.snd measurable_snd).aemeasurable]
  simp_rw [ProbabilityTheory.Kernel.comap_apply']
  rw [← lintegral_map hηE measurable_snd, ← Measure.snd]
  refine lintegral_congr fun y ↦ ?_
  rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply]

/-- Pushing a measure $\mu$ on $X \times Y$ through the heat-bath kernel depends on $\mu$ only
through its second marginal $\mu.\mathrm{snd}$. -/
theorem bind_gibbsHeatBathKernel_eq_of_snd_eq {νX : Measure X} {β : ℝ} {H : X × Y → ℝ}
    (hH : Measurable H) {μ₁ μ₂ : Measure (X × Y)} (h : μ₁.snd = μ₂.snd) :
    μ₁.bind (gibbsHeatBathKernel νX β H hH) = μ₂.bind (gibbsHeatBathKernel νX β H hH) := by
  ext E hE
  rw [bind_gibbsHeatBathKernel_apply μ₁ hE, bind_gibbsHeatBathKernel_apply μ₂ hE, h]

/-- **DLR marginal uniqueness**: two locally Gibbs-consistent measures on $X \times Y$ with equal
$Y$-marginals are equal. -/
theorem IsGibbsConsistent.eq_of_snd_eq {νX : Measure X} {β : ℝ} {H : X × Y → ℝ}
    {hH : Measurable H} {μ₁ μ₂ : Measure (X × Y)}
    (h₁ : IsGibbsConsistent νX β H hH μ₁) (h₂ : IsGibbsConsistent νX β H hH μ₂)
    (hsnd : μ₁.snd = μ₂.snd) : μ₁ = μ₂ := by
  rw [← h₁.def, bind_gibbsHeatBathKernel_eq_of_snd_eq hH hsnd, h₂.def]

/-- **DLR characterization of product Gibbs measures**: for $s$-finite $\nu_X, \nu_Y$ with
$\nu_X \neq 0$, $\beta \neq 0$, and $\exp(-\beta H) \in L^1(\nu_X \otimes \nu_Y)$, a measure $\mu$
on $X \times Y$ is locally Gibbs-consistent on $X$ with $Y$-marginal
$\mu_{\nu_Y,\beta,H_{\mathrm{eff}}}$ if and only if $\mu = \mu_{\nu_X \otimes \nu_Y,\beta,H}$. -/
theorem isGibbsConsistent_and_snd_eq_iff_eq_gibbsMeasure_prod {νX : Measure X} {νY : Measure Y}
    [SFinite νX] [SFinite νY] [NeZero νX] {β : ℝ} {H : X × Y → ℝ} (hH : Measurable H)
    (hβ : β ≠ 0) (hZ : Integrable (fun z ↦ Real.exp (-(β * H z))) (νX.prod νY))
    {μ : Measure (X × Y)} :
    IsGibbsConsistent νX β H hH μ ∧
        μ.snd = gibbsMeasure νY β (effectiveHamiltonian νX β H) ↔
      μ = gibbsMeasure (νX.prod νY) β H := by
  refine ⟨fun ⟨hcons, hsnd⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · exact hcons.eq_of_snd_eq (isGibbsConsistent_gibbsMeasure_prod hH)
      (hsnd.trans (snd_gibbsMeasure_prod hβ hZ).symm)
  · subst hμ
    exact ⟨isGibbsConsistent_gibbsMeasure_prod hH, snd_gibbsMeasure_prod hβ hZ⟩

end SpecificationAndDLR

/-! ### Discrete two-point consistency theorems and `Bool × Bool` witnesses -/

section TwoPointConsistency

/-- On any product space $X \times Y$ with two-point uniform reference
$\nu_X = \tfrac{1}{2}(\delta_{x_0} + \delta_{x_1})$ and singleton reference $\nu_Y = \delta_{y_0}$,
the joint Gibbs measure $\mu_{\nu_X \otimes \nu_Y,\beta,H}$ is locally Gibbs-consistent for every
$\beta \in \mathbb{R}$ and jointly measurable $H : X \times Y \to \mathbb{R}$. -/
theorem isGibbsConsistent_twoPoint_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (x₀ x₁ : X) (y₀ : Y) (β : ℝ) {H : X × Y → ℝ} (hH : Measurable H) :
    IsGibbsConsistent ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H hH
      (gibbsMeasure
        (((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)).prod (Measure.dirac y₀)) β H) :=
  isGibbsConsistent_gibbsMeasure_prod hH

/-- On a measurable space $X$ with measurable singletons and distinct points $x_0 \neq x_1$, the
Dirac mass $\delta_{(x_1, y_0)}$ on $X \times Y$ is not locally Gibbs-consistent with respect to the
two-point uniform reference $\nu_X = \tfrac{1}{2}(\delta_{x_0} + \delta_{x_1})$, for any
$y_0 \in Y$, $\beta \in \mathbb{R}$, and jointly measurable $H : X \times Y \to \mathbb{R}$. -/
theorem not_isGibbsConsistent_dirac_twoPoint_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) (y₀ : Y) (β : ℝ) {H : X × Y → ℝ} (hH : Measurable H) :
    ¬ IsGibbsConsistent ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H hH
        (Measure.dirac (x₁, y₀)) := by
  set νX : Measure X := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)
  have : NeZero νX := ⟨fun h ↦ by have := congrArg (· {x₀}) h; simp [νX] at this⟩
  rw [isGibbsConsistent_iff, ProbabilityTheory.Kernel.Invariant]
  intro heq
  have h_eval := congrArg (fun m : Measure (X × Y) ↦ m ({x₀} ×ˢ Set.univ)) heq
  have h_rhs : (Measure.dirac (x₁, y₀) : Measure (X × Y)) ({x₀} ×ˢ Set.univ) = 0 := by
    rw [Measure.dirac_apply' _ ((measurableSet_singleton x₀).prod MeasurableSet.univ)]
    simp [hx.symm]
  have h_lhs :
      ((Measure.dirac (x₁, y₀)).bind (gibbsHeatBathKernel νX β H hH))
        ({x₀} ×ˢ Set.univ) ≠ 0 := by
    rw [Measure.dirac_bind (gibbsHeatBathKernel νX β H hH).measurable, gibbsHeatBathKernel_apply,
      Measure.prod_prod, measure_univ, mul_one, gibbsMeasure_singleton]
    have hZ_slice : Integrable (fun x ↦ Real.exp (-(β * H (x, y₀)))) νX :=
      ((integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top)).smul_measure
        (by norm_num)
    have h_dens_pos :
        0 < Real.exp (-(β * H (x₀, y₀))) / gibbsPartition νX β (fun x ↦ H (x, y₀)) :=
      div_pos (Real.exp_pos _) (gibbsPartition_pos hZ_slice)
    have h_ν_x₀ : νX {x₀} ≠ 0 := by simp [νX]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr h_dens_pos).ne' h_ν_x₀
  exact h_lhs (h_eval.trans h_rhs)

end TwoPointConsistency

section BoolProdWitnesses

private noncomputable def uniformBoolRef : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_uniformBoolRef : IsProbabilityMeasure uniformBoolRef := by
  refine ⟨?_⟩
  simp only [uniformBoolRef, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def boolSpinHamiltonian (z : Bool × Bool) : ℝ :=
  if z.1 then 1 else 0

private lemma integrable_exp_boolSpinHamiltonian {μ : Measure (Bool × Bool)} [IsFiniteMeasure μ] :
    Integrable (fun z ↦ Real.exp (-(1 * boolSpinHamiltonian z))) μ := by
  refine .of_bound (measurable_of_finite _).aestronglyMeasurable 1 (.of_forall fun z ↦ ?_)
  rcases z with ⟨_ | _, _ | _⟩ <;> simp [boolSpinHamiltonian]

/-- Positive non-vacuity witness on `Bool × Bool`: there exist a probability reference measure
$\nu_X$ on `Bool`, $\beta > 0$, a nonconstant measurable Hamiltonian
$H : \mathrm{Bool} \times \mathrm{Bool} \to \mathbb{R}$, and a probability measure $\mu$ on
`Bool × Bool` satisfying `IsGibbsConsistent νX β H hH μ`. -/
theorem exists_isGibbsConsistent_bool_prod :
    ∃ (νX : Measure Bool) (β : ℝ) (H : Bool × Bool → ℝ) (hH : Measurable H)
      (μ : Measure (Bool × Bool)),
      IsProbabilityMeasure νX ∧ 0 < β ∧ IsProbabilityMeasure μ ∧
        IsGibbsConsistent νX β H hH μ := by
  have hν : IsProbabilityMeasure uniformBoolRef := isProbabilityMeasure_uniformBoolRef
  have hZ := integrable_exp_boolSpinHamiltonian (μ := uniformBoolRef.prod uniformBoolRef)
  have hprob : IsProbabilityMeasure
      (gibbsMeasure (uniformBoolRef.prod uniformBoolRef) 1 boolSpinHamiltonian) :=
    isProbabilityMeasure_gibbsMeasure hZ
  exact ⟨uniformBoolRef, 1, boolSpinHamiltonian, measurable_of_finite _,
    gibbsMeasure (uniformBoolRef.prod uniformBoolRef) 1 boolSpinHamiltonian,
    hν, zero_lt_one, hprob, isGibbsConsistent_gibbsMeasure_prod (measurable_of_finite _)⟩

/-- Negative non-tautology witness on `Bool × Bool`: there exist a probability reference measure
$\nu_X$ on `Bool`, $\beta > 0$, a measurable Hamiltonian
$H : \mathrm{Bool} \times \mathrm{Bool} \to \mathbb{R}$, and a probability measure $\mu$ on
`Bool × Bool` such that `¬ IsGibbsConsistent νX β H hH μ`. -/
theorem exists_not_isGibbsConsistent_bool_prod :
    ∃ (νX : Measure Bool) (β : ℝ) (H : Bool × Bool → ℝ) (hH : Measurable H)
      (μ : Measure (Bool × Bool)),
      IsProbabilityMeasure νX ∧ 0 < β ∧ IsProbabilityMeasure μ ∧
        ¬ IsGibbsConsistent νX β H hH μ :=
  ⟨uniformBoolRef, 1, boolSpinHamiltonian, measurable_of_finite _, Measure.dirac (true, true),
    isProbabilityMeasure_uniformBoolRef, zero_lt_one, inferInstance,
    not_isGibbsConsistent_dirac_twoPoint_prod Bool.false_ne_true true 1 (measurable_of_finite _)⟩

end BoolProdWitnesses

end MeasureTheory

/-! ### Metropolis–Hastings detailed balance on countable spaces -/

namespace Real

private lemma exp_mul_min_one_exp_sub (a b : ℝ) :
    Real.exp a * min 1 (Real.exp (b - a)) = min (Real.exp a) (Real.exp b) := by
  rw [mul_min_of_nonneg _ _ (Real.exp_pos a).le, mul_one, ← Real.exp_add, add_sub_cancel]

end Real

namespace ProbabilityTheory.Kernel

section MetropolisWeights

variable {X : Type*} [MeasurableSpace X]

private noncomputable def metropolisWeight (κ₀ : Kernel X X) (β : ℝ) (H : X → ℝ)
    (x y : X) : ℝ≥0∞ :=
  let α_wt : X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (min 1 (Real.exp (-(β * (H z - H x)))))
  ({x} : Set X).indicator
      (fun _ ↦ κ₀ x {x} + ∑' z, ({x}ᶜ : Set X).indicator (fun z ↦ κ₀ x {z} * (1 - α_wt z)) z) y +
    ({x}ᶜ : Set X).indicator (fun z ↦ κ₀ x {z} * α_wt z) y

private lemma metropolisWeight_of_ne (κ₀ : Kernel X X) (β : ℝ) (H : X → ℝ) {x y : X}
    (hyx : y ≠ x) :
    metropolisWeight κ₀ β H x y =
      κ₀ x {y} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x))))) := by
  simp [metropolisWeight, hyx]

private lemma metropolisWeight_self (κ₀ : Kernel X X) (β : ℝ) (H : X → ℝ) (x : X) :
    metropolisWeight κ₀ β H x x =
      κ₀ x {x} + ∑' z, ({x}ᶜ : Set X).indicator
        (fun z ↦ κ₀ x {z} * (1 - ENNReal.ofReal (min 1 (Real.exp (-(β * (H z - H x))))))) z := by
  simp [metropolisWeight]

end MetropolisWeights

section Metropolis

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

private lemma hasSum_metropolisWeight (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ) (H : X → ℝ)
    (x : X) : HasSum (metropolisWeight κ₀ β H x) 1 := by
  classical
  refine CompleteLattice.summable.hasSum_iff.mpr ?_
  rw [tsum_eq_add_tsum_ite x, metropolisWeight_self, add_assoc, ← tsum_add]
  have h_congr :
      (∑' z, (({x}ᶜ : Set X).indicator
          (fun z ↦ κ₀ x {z} * (1 - ENNReal.ofReal (min 1 (Real.exp (-(β * (H z - H x))))))) z +
        if z = x then 0 else metropolisWeight κ₀ β H x z)) =
      ∑' z, if z = x then 0 else κ₀ x {z} := by
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z = x
    · simp [hz]
    · simp only [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hz), hz, ↓reduceIte,
        metropolisWeight_of_ne _ _ _ hz]
      rw [add_comm, ← mul_add,
        add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr (min_le_left _ _)), mul_one]
  rw [h_congr, ← tsum_eq_add_tsum_ite (f := fun z ↦ κ₀ x {z}) x]
  simpa using (κ₀.toPMF x).tsum_coe

/-- The row probability mass function of the Metropolis–Hastings transition kernel out of state
$x \in X$, assigning off-diagonal acceptance weight
$\kappa_0(x, \{y\}) \min(1, \exp(-\beta(H(y) - H(x))))$ and diagonal holding weight collecting
self-proposals and rejected proposals. -/
@[no_expose] noncomputable def metropolisPMF (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ)
    (H : X → ℝ) (x : X) : PMF X :=
  ⟨metropolisWeight κ₀ β H x, hasSum_metropolisWeight κ₀ β H x⟩

/-- Off-diagonal evaluation of `metropolisPMF κ₀ β H x` at $y \neq x$. -/
@[simp, grind =]
theorem metropolisPMF_apply_of_ne (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ)
    (H : X → ℝ) {x y : X} (hyx : y ≠ x) :
    metropolisPMF κ₀ β H x y =
      κ₀ x {y} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x))))) :=
  metropolisWeight_of_ne κ₀ β H hyx

/-- Diagonal evaluation of `metropolisPMF κ₀ β H x` at $x$. -/
theorem metropolisPMF_apply_self (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ)
    (H : X → ℝ) (x : X) :
    metropolisPMF κ₀ β H x x =
      κ₀ x {x} + ∑' z, ({x}ᶜ : Set X).indicator
        (fun z ↦ κ₀ x {z} * (1 - ENNReal.ofReal (min 1 (Real.exp (-(β * (H z - H x))))))) z :=
  metropolisWeight_self κ₀ β H x

/-- The **Metropolis–Hastings transition kernel** on a countable measurable space with measurable
singletons, built from a Markov proposal kernel $\kappa_0$, inverse temperature $\beta$, and
Hamiltonian $H$ with acceptance ratio $\min(1, \exp(-\beta(H(y) - H(x))))$. -/
noncomputable def metropolis (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ) (H : X → ℝ) :
    Kernel X X :=
  ofPMF (metropolisPMF κ₀ β H)

/-- Defining formula for `ProbabilityTheory.Kernel.metropolis` in terms of `Kernel.ofPMF` and
`ProbabilityTheory.Kernel.metropolisPMF`. -/
theorem metropolis_def (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ) (H : X → ℝ) :
    metropolis κ₀ β H = ofPMF (metropolisPMF κ₀ β H) :=
  rfl

/-- The Metropolis–Hastings kernel `metropolis κ₀ β H` is a Markov kernel. -/
instance instIsMarkovKernelMetropolis (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ)
    (H : X → ℝ) : IsMarkovKernel (metropolis κ₀ β H) := by
  rw [metropolis_def]
  infer_instance

/-- Off-diagonal transition probability of `metropolis κ₀ β H`: for $y \neq x$, the transition mass
from $x$ to $\{y\}$ is $\kappa_0(x, \{y\}) \min(1, \exp(-\beta(H(y) - H(x))))$. -/
theorem metropolis_apply_singleton_of_ne (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ)
    (H : X → ℝ) {x y : X} (hyx : y ≠ x) :
    metropolis κ₀ β H x {y} =
      κ₀ x {y} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x))))) := by
  rw [metropolis_def, ofPMF_apply_singleton, metropolisPMF_apply_of_ne _ _ _ hyx]

/-- Diagonal holding probability of `metropolis κ₀ β H` at $x$: one minus the total off-diagonal
accepted transition probability out of $x$. -/
theorem metropolis_apply_singleton_self (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (β : ℝ)
    (H : X → ℝ) (x : X) :
    metropolis κ₀ β H x {x} =
      1 - ∑' y, ({x}ᶜ : Set X).indicator
        (fun y ↦ κ₀ x {y} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x)))))) y := by
  classical
  have hsum : ∑' y, metropolis κ₀ β H x {y} = 1 := by
    simp_rw [metropolis_def, ofPMF_apply_singleton]
    exact (metropolisPMF κ₀ β H x).tsum_coe
  rw [tsum_eq_add_tsum_ite x] at hsum
  have h_ite :
      (∑' y, if y = x then 0 else metropolis κ₀ β H x {y}) =
        ∑' y, ({x}ᶜ : Set X).indicator
          (fun y ↦ κ₀ x {y} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x)))))) y := by
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y = x
    · simp [hy]
    · simp [hy, metropolis_apply_singleton_of_ne _ _ _ hy]
  rw [h_ite] at hsum
  have h_ne_top :
      (∑' y, ({x}ᶜ : Set X).indicator
        (fun y ↦ κ₀ x {y} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x)))))) y) ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hsum
    exact ENNReal.top_ne_one hsum
  exact ENNReal.eq_sub_of_add_eq h_ne_top hsum

/-- **Metropolis–Hastings detailed balance**: if a Markov proposal kernel $\kappa_0$ on a countable
space with measurable singletons is reversible with respect to $\nu$, then `metropolis κ₀ β H` is
reversible with respect to `gibbsMeasure ν β H` (unconditionally, including when $\exp(-\beta H)$ is
not $\nu$-integrable, where `gibbsMeasure ν β H = 0`). -/
theorem isReversible_metropolis_gibbsMeasure {ν : MeasureTheory.Measure X}
    {κ₀ : Kernel X X} [IsMarkovKernel κ₀] (hrev : κ₀.IsReversible ν) (β : ℝ) (H : X → ℝ) :
    (metropolis κ₀ β H).IsReversible (MeasureTheory.gibbsMeasure ν β H) := by
  rw [isReversible_iff_singleton]
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    have hκ₀ : ν {x} * κ₀ x {y} = ν {y} * κ₀ y {x} :=
      isReversible_iff_singleton.mp hrev x y
    rw [MeasureTheory.gibbsMeasure_singleton, MeasureTheory.gibbsMeasure_singleton,
      metropolis_apply_singleton_of_ne _ _ _ hyx, metropolis_apply_singleton_of_ne _ _ _ hxy]
    have hexp_xy :
        Real.exp (-(β * H x)) * min 1 (Real.exp (-(β * (H y - H x)))) =
          min (Real.exp (-(β * H x))) (Real.exp (-(β * H y))) := by
      have hsub : -(β * (H y - H x)) = -(β * H y) - -(β * H x) := by ring
      rw [hsub, Real.exp_mul_min_one_exp_sub]
    have hexp_yx :
        Real.exp (-(β * H y)) * min 1 (Real.exp (-(β * (H x - H y)))) =
          min (Real.exp (-(β * H x))) (Real.exp (-(β * H y))) := by
      have hsub : -(β * (H x - H y)) = -(β * H x) - -(β * H y) := by ring
      rw [hsub, Real.exp_mul_min_one_exp_sub, min_comm]
    calc
      ENNReal.ofReal (Real.exp (-(β * H x)) / MeasureTheory.gibbsPartition ν β H) * ν {x} *
          (κ₀ x {y} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x))))))
        = (ν {x} * κ₀ x {y}) *
            (ENNReal.ofReal (Real.exp (-(β * H x)) / MeasureTheory.gibbsPartition ν β H) *
              ENNReal.ofReal (min 1 (Real.exp (-(β * (H y - H x)))))) := by ring
      _ = (ν {y} * κ₀ y {x}) *
            ENNReal.ofReal ((MeasureTheory.gibbsPartition ν β H)⁻¹ *
              min (Real.exp (-(β * H x))) (Real.exp (-(β * H y)))) := by
          rw [hκ₀, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le
            MeasureTheory.gibbsPartition_nonneg)]
          congr 2
          rw [div_eq_inv_mul, mul_assoc, hexp_xy]
      _ = (ν {y} * κ₀ y {x}) *
            (ENNReal.ofReal (Real.exp (-(β * H y)) / MeasureTheory.gibbsPartition ν β H) *
              ENNReal.ofReal (min 1 (Real.exp (-(β * (H x - H y)))))) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le
            MeasureTheory.gibbsPartition_nonneg)]
          congr 2
          rw [div_eq_inv_mul, mul_assoc, hexp_yx]
      _ = ENNReal.ofReal (Real.exp (-(β * H y)) / MeasureTheory.gibbsPartition ν β H) * ν {y} *
            (κ₀ y {x} * ENNReal.ofReal (min 1 (Real.exp (-(β * (H x - H y)))))) := by ring

/-- **Metropolis–Hastings stationarity**: if a Markov proposal kernel $\kappa_0$ on a countable
space with measurable singletons is reversible with respect to $\nu$, then `metropolis κ₀ β H`
leaves `gibbsMeasure ν β H` invariant. -/
theorem invariant_metropolis_gibbsMeasure {ν : MeasureTheory.Measure X}
    {κ₀ : Kernel X X} [IsMarkovKernel κ₀] (hrev : κ₀.IsReversible ν) (β : ℝ) (H : X → ℝ) :
    (metropolis κ₀ β H).Invariant (MeasureTheory.gibbsMeasure ν β H) :=
  (isReversible_metropolis_gibbsMeasure hrev β H).invariant

end Metropolis

end ProbabilityTheory.Kernel
