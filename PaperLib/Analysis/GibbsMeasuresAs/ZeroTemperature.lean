module

public import PaperLib.Analysis.GibbsMeasuresAs.Thermodynamics

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Zero-Temperature Ground-State Asymptotics and High-Temperature Limits of Gibbs Measures

On a general measurable space $(X, \mathcal{B})$ with reference measure $\nu$ (possibly infinite)
and Hamiltonian $H : X \to \mathbb{R}$, this module establishes:

1. **Essential-infimum grounding and sublevel finiteness**: when $\mathrm{ess\,inf}_\nu H = c \in
   \mathbb{R}$, $\nu \neq 0$, $H \ge c$ $\nu$-a.e., and $\nu\{H - c < R\} > 0$ for all $R > 0$,
   while $\exp(-\beta H) \in L^1(\nu)$ ($\beta > 0$) forces $\nu\{H < R\} < \infty$ and
   $\nu\{H = c\} < \infty$.
2. **Half-line analyticity and energy–variance differentiation**: when $\exp(-\beta H) \in L^1(\nu)$
   for all $\beta > 0$, $(0, \infty) \subseteq \mathrm{int}(\mathcal{I}_{\nu,H})$, so $Z_\nu$,
   $\log Z_\nu$, $F_\nu$, and $\beta \mapsto \int H\,d\mu_{\nu,\beta,H}$ are real-analytic and
   $C^\infty$ on $(0, \infty)$ with $\frac{d}{d\beta}\int H\,d\mu_{\nu,\beta,H} =
   -\mathrm{Var}_{\mu_{\nu,\beta,H}}(H)$ and $\int H\,d\mu_{\nu,\beta_1,H} -
   \int H\,d\mu_{\nu,\beta_2,H} = \int_{\beta_1}^{\beta_2} \mathrm{Var}_{\mu_{\nu,b,H}}(H)\,db$.
3. **Exponential tail ratios and universal zero-temperature limits**: for $R > 0$ and $k \in
   \mathbb{N}$, $\int_{\{H - c \ge R\}} (H - c)^k e^{-\beta(H - c)}\,d\nu = o(Z_\nu(\beta, H - c))$
   as $\beta \to +\infty$, yielding $\int H\,d\mu_{\nu,\beta,H} \to c$, $F_\nu(\beta, H) \to c$, and
   $Z_\nu(\beta, H - c) \to \nu_{\mathbb{R}}\{H = c\}$ without assuming $\nu\{H = c\} > 0$ or
   $\nu(X) < \infty$.
4. **Super-algebraic cooling and high-temperature continuity**: when $\nu\{H = c\} > 0$,
   $\beta \int (H - c)\,d\mu_{\nu,\beta,H} \to 0$ and $\beta^2 \mathrm{Var}_{\mu_{\nu,\beta,H}}(H)
   \to 0$ as $\beta \to +\infty$; when $0 \in \mathrm{int}(\mathcal{I}_{\nu,H})$, expected energy
   and variance converge to their $\beta = 0$ values as $\beta \to 0$. Concrete witnesses on `Bool`
   and $(0, \infty)$ with $H(x) = x$ demonstrate both regimes and sharpness of $\nu\{H = c\} > 0$.

## Main declarations

- `MeasureTheory.measure_ne_zero_of_essInf_coe_eq`, `MeasureTheory.neZero_of_essInf_coe_eq`,
  `MeasureTheory.sigmaFinite_of_integrable_exp_Ioi`, `MeasureTheory.ae_le_of_essInf_coe_eq`,
  `MeasureTheory.ae_sub_nonneg_of_essInf_coe_eq`,
  `MeasureTheory.measure_sub_lt_pos_of_essInf_coe_eq`, `MeasureTheory.integrable_exp_sub_iff`,
  `MeasureTheory.measure_lt_lt_top_of_integrable_exp`, `MeasureTheory.measure_sub_lt_lt_top`,
  `MeasureTheory.measure_eq_lt_top_of_integrable_exp`: essential-infimum grounding and sublevel
  finiteness.
- `MeasureTheory.Ioi_subset_interior_integrableExpSet_neg`,
  `MeasureTheory.analyticOnNhd_Ioi_gibbsPartition`, `MeasureTheory.contDiffOn_Ioi_gibbsPartition`,
  `MeasureTheory.analyticOnNhd_Ioi_logPartition`, `MeasureTheory.contDiffOn_Ioi_logPartition`,
  `MeasureTheory.analyticOnNhd_Ioi_helmholtzFreeEnergy`,
  `MeasureTheory.contDiffOn_Ioi_helmholtzFreeEnergy`,
  `MeasureTheory.analyticOnNhd_Ioi_integral_gibbsMeasure`,
  `MeasureTheory.contDiffOn_Ioi_integral_gibbsMeasure`,
  `MeasureTheory.integrable_abs_pow_mul_exp_of_pos`,
  `MeasureTheory.hasDerivAt_integral_gibbsMeasure_of_pos`,
  `MeasureTheory.deriv_integral_gibbsMeasure_of_pos`,
  `MeasureTheory.deriv_integral_gibbsMeasure_nonpos_of_pos`: half-line analyticity, smoothness,
  moments, and energy–variance differentiation.
- `MeasureTheory.tendsto_setIntegral_pow_sub_mul_exp_div_gibbsPartition`,
  `MeasureTheory.isLittleO_setIntegral_pow_sub_mul_exp_gibbsPartition`,
  `MeasureTheory.tendsto_setIntegral_sub_mul_exp_gt_div_le`,
  `MeasureTheory.isLittleO_setIntegral_gt_mul_exp_of_pos`: exponential decay of superlevel
  tail-moment and sublevel energy-tail ratios.
- `MeasureTheory.tendsto_integral_sub_gibbsMeasure_atTop`,
  `MeasureTheory.tendsto_integral_gibbsMeasure_atTop`,
  `MeasureTheory.tendsto_helmholtzFreeEnergy_atTop`,
  `MeasureTheory.tendsto_gibbsPartition_sub_atTop`,
  `MeasureTheory.tendsto_mul_integral_sub_gibbsMeasure_atTop`,
  `MeasureTheory.tendsto_sq_mul_variance_gibbsMeasure_atTop`,
  `MeasureTheory.integral_gibbsMeasure_sub_eq_intervalIntegral_variance`,
  `MeasureTheory.tendsto_intervalIntegral_variance_gibbsMeasure_atTop`: zero-temperature limits
  and integrated variance identities.
- `MeasureTheory.integrableExpSet_neg_eq_univ_of_bounded`,
  `MeasureTheory.zero_mem_interior_integrableExpSet_of_bounded`,
  `MeasureTheory.tendsto_integral_gibbsMeasure_nhds_zero`,
  `MeasureTheory.tendsto_variance_gibbsMeasure_nhds_zero`,
  `MeasureTheory.tendsto_sq_mul_variance_gibbsMeasure_nhds_zero`,
  `MeasureTheory.tendsto_mul_integral_sub_gibbsMeasure_nhdsGT_zero`,
  `MeasureTheory.tendsto_sq_mul_variance_gibbsMeasure_nhdsGT_zero`,
  `MeasureTheory.integral_gibbsMeasure_bool_ite`,
  `MeasureTheory.tendsto_mul_integral_gibbsMeasure_bool_atTop`,
  `MeasureTheory.tendsto_sq_mul_variance_gibbsMeasure_bool_atTop`,
  `MeasureTheory.tendsto_sq_mul_variance_gibbsMeasure_bool_nhds_zero`,
  `MeasureTheory.not_tendsto_mul_integral_id_gibbsMeasure_restrict_Ioi_atTop`,
  `MeasureTheory.not_tendsto_sq_mul_variance_id_gibbsMeasure_restrict_Ioi_atTop`: high-temperature
  limits and discrete vs. atomless witnesses.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Essential-infimum grounding and sublevel finiteness -/

section GroundedRegularity

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {H : X → ℝ} {c : ℝ}

/-- If $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$, then $\nu \neq 0$. -/
theorem measure_ne_zero_of_essInf_coe_eq
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal)) : ν ≠ 0 := by
  rintro rfl; rw [essInf_measure_zero] at he; exact EReal.top_ne_coe c he

/-- `NeZero` packaging of `MeasureTheory.measure_ne_zero_of_essInf_coe_eq`. -/
theorem neZero_of_essInf_coe_eq
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal)) : NeZero ν :=
  ⟨measure_ne_zero_of_essInf_coe_eq he⟩

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then $\nu$ is $\sigma$-finite. -/
theorem sigmaFinite_of_integrable_exp_Ioi
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) : SigmaFinite ν :=
  sigmaFinite_of_integrable_exp (hInt 1 zero_lt_one)

/-- If $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$, then $c \le H(x)$ for $\nu$-a.e. $x \in X$. -/
theorem ae_le_of_essInf_coe_eq
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal)) : ∀ᵐ x ∂ν, c ≤ H x := by
  filter_upwards [ae_essInf_le (μ := ν) (f := fun x ↦ (H x : EReal))] with x hx
  rwa [he, EReal.coe_le_coe_iff] at hx

/-- If $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$, then $0 \le H(x) - c$ for $\nu$-a.e. $x$. -/
theorem ae_sub_nonneg_of_essInf_coe_eq
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal)) : ∀ᵐ x ∂ν, 0 ≤ H x - c :=
  (ae_le_of_essInf_coe_eq he).mono fun _ hx ↦ sub_nonneg.mpr hx

/-- If $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$, every strict ground-energy neighborhood
$\{x : H(x) - c < R\}$ ($R > 0$) has strictly positive $\nu$-measure. -/
theorem measure_sub_lt_pos_of_essInf_coe_eq {R : ℝ}
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal)) (hR : 0 < R) :
    0 < ν {x | H x - c < R} := by
  rw [pos_iff_ne_zero]; intro hzero
  have hnot : ∀ᵐ x ∂ν, ¬ (H x - c < R) := ae_iff.mpr (by simpa using hzero)
  have hae : ∀ᵐ x ∂ν, ((c + R : ℝ) : EReal) ≤ (H x : EReal) :=
    hnot.mono fun x hx ↦ EReal.coe_le_coe_iff.mpr (by linarith [not_lt.mp hx])
  have hle := le_essInf_of_ae_le _ hae
  rw [he, EReal.coe_le_coe_iff] at hle; linarith

/-- Subtracting an additive constant $c$ from $H$ preserves $\nu$-integrability of $\exp(-\beta H)$
for every $\beta \in \mathbb{R}$. -/
theorem integrable_exp_sub_iff {β : ℝ} (c : ℝ) :
    Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν ↔
      Integrable (fun x ↦ Real.exp (-(β * H x))) ν := by
  have hpt : (fun x ↦ Real.exp (-(β * (H x - c)))) =
      fun x ↦ Real.exp (β * c) * Real.exp (-(β * H x)) := by
    ext x; rw [← Real.exp_add]; congr 1; ring
  rw [hpt, integrable_const_mul_iff (Real.exp_pos (β * c)).ne'.isUnit]

/-- If $\exp(-\beta H) \in L^1(\nu)$ at some $\beta > 0$, then every sublevel set
$\{x : H(x) < R\}$ ($R \in \mathbb{R}$) has finite $\nu$-measure. -/
theorem measure_lt_lt_top_of_integrable_exp {β : ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (R : ℝ) :
    ν {x | H x < R} < ∞ := by
  set s : Set X := {x | H x < R}
  set δ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(β * R)))
  have hδ₀ : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hle : δ * ν s ≤ ∫⁻ x, ‖Real.exp (-(β * H x))‖ₑ ∂ν := by
    calc
      δ * ν s = ∫⁻ _ in s, δ ∂ν := (setLIntegral_const s δ).symm
      _ ≤ ∫⁻ x in s, ‖Real.exp (-(β * H x))‖ₑ ∂ν := by
          refine setLIntegral_mono_ae hZ.1.eNorm.restrict (.of_forall fun x hx ↦ ?_)
          rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (by linarith [mul_lt_mul_of_pos_left (show H x < R from hx) hβ]))
      _ ≤ ∫⁻ x, ‖Real.exp (-(β * H x))‖ₑ ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
  by_contra! htop
  rw [top_le_iff.mp htop, ENNReal.mul_top hδ₀] at hle; exact hZ.2.ne (top_le_iff.mp hle)

/-- If $\exp(-\beta H) \in L^1(\nu)$ at some $\beta > 0$, then every shifted sublevel set
$\{x : H(x) - c < R\}$ ($c, R \in \mathbb{R}$) has finite $\nu$-measure. -/
theorem measure_sub_lt_lt_top {β : ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (c R : ℝ) :
    ν {x | H x - c < R} < ∞ :=
  measure_lt_lt_top_of_integrable_exp hβ ((integrable_exp_sub_iff c).mpr hZ) R

/-- If $\exp(-\beta H) \in L^1(\nu)$ at some $\beta > 0$, then $\{x : H(x) = c\}$ has finite
$\nu$-measure. -/
theorem measure_eq_lt_top_of_integrable_exp {β : ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (c : ℝ) :
    ν {x | H x = c} < ∞ := by
  refine lt_of_le_of_lt (measure_mono fun x hx ↦ ?_)
    (measure_lt_lt_top_of_integrable_exp hβ hZ (c + 1))
  have hxc : H x = c := hx; change H x < c + 1; linarith

/-- Subtracting a constant $c$ from $H$ multiplies `gibbsPartition ν β` by $\exp(\beta c)$. -/
theorem gibbsPartition_sub_const (ν : Measure X) (β : ℝ) (H : X → ℝ) (c : ℝ) :
    gibbsPartition ν β (fun x ↦ H x - c) = Real.exp (β * c) * gibbsPartition ν β H := by
  simpa only [sub_eq_add_neg, mul_neg, neg_neg] using gibbsPartition_add_const ν β H (-c)

/-- Subtracting $c$ from $H$ subtracts $c$ from `helmholtzFreeEnergy` ($\nu \ne 0$, $\beta \ne 0$,
$\exp(-\beta H) \in L^1(\nu)$). -/
theorem helmholtzFreeEnergy_sub_const [NeZero ν] {β : ℝ} (hβ : β ≠ 0)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (c : ℝ) :
    helmholtzFreeEnergy ν β (fun x ↦ H x - c) = helmholtzFreeEnergy ν β H - c := by
  simpa only [sub_eq_add_neg] using helmholtzFreeEnergy_add_const hβ hZ (-c)

/-- Subtracting a constant $c$ from the Hamiltonian leaves `gibbsMeasure` unchanged. -/
theorem gibbsMeasure_sub_const (ν : Measure X) (β : ℝ) (H : X → ℝ) (c : ℝ) :
    gibbsMeasure ν β (fun x ↦ H x - c) = gibbsMeasure ν β H := by
  simpa only [sub_eq_add_neg] using gibbsMeasure_add_const ν β H (-c)

end GroundedRegularity

/-! ### Half-line exponential integrability and global analyticity on $(0, \infty)$ -/

section HalfLineRegularity

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {H : X → ℝ}

private lemma gibbsPartition_fun_eq_mgf (ν : Measure X) (H : X → ℝ) :
    (fun β ↦ gibbsPartition ν β H) = ProbabilityTheory.mgf (-H) ν :=
  funext fun β ↦ gibbsPartition_eq_mgf_neg ν β H

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then $(0, \infty)$ is contained in
`ProbabilityTheory.integrableExpSet (-H) ν`. -/
theorem Ioi_subset_integrableExpSet_neg
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    Set.Ioi (0 : ℝ) ⊆ ProbabilityTheory.integrableExpSet (-H) ν := by
  intro β hβ
  simpa only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Pi.neg_apply, mul_neg]
    using hInt β hβ

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then $(0, \infty)$ lies inside the
interior of `ProbabilityTheory.integrableExpSet (-H) ν`. -/
theorem Ioi_subset_interior_integrableExpSet_neg
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    Set.Ioi (0 : ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet (-H) ν) :=
  interior_maximal (Ioi_subset_integrableExpSet_neg hInt) isOpen_Ioi

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then $H$ is $\nu$-almost everywhere
measurable. -/
theorem aemeasurable_of_integrable_exp_Ioi
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    AEMeasurable H ν := by
  have h1 : (1 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν) :=
    Ioi_subset_interior_integrableExpSet_neg hInt zero_lt_one
  simpa only [neg_neg] using
    (ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet h1).neg

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then $\beta \mapsto Z_\nu(\beta, H)$ is
real-analytic on neighborhoods of $(0, \infty)$. -/
theorem analyticOnNhd_Ioi_gibbsPartition
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    AnalyticOnNhd ℝ (fun β ↦ gibbsPartition ν β H) (Set.Ioi 0) := by
  rw [gibbsPartition_fun_eq_mgf]
  exact ProbabilityTheory.analyticOnNhd_mgf.mono (Ioi_subset_interior_integrableExpSet_neg hInt)

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then $\beta \mapsto Z_\nu(\beta, H)$ is
smooth ($C^\infty$) on $(0, \infty)$. -/
theorem contDiffOn_Ioi_gibbsPartition
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    ContDiffOn ℝ ⊤ (fun β ↦ gibbsPartition ν β H) (Set.Ioi 0) :=
  fun β hβ ↦ (analyticOnNhd_Ioi_gibbsPartition hInt β hβ).contDiffAt.contDiffWithinAt

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then
$\beta \mapsto \log Z_\nu(\beta, H)$ is real-analytic on neighborhoods of $(0, \infty)$. -/
theorem analyticOnNhd_Ioi_logPartition
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    AnalyticOnNhd ℝ (fun β ↦ logPartition ν β H) (Set.Ioi 0) :=
  fun _ hβ ↦ analyticAt_logPartition (Ioi_subset_interior_integrableExpSet_neg hInt hβ)

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then
$\beta \mapsto \log Z_\nu(\beta, H)$ is smooth ($C^\infty$) on $(0, \infty)$. -/
theorem contDiffOn_Ioi_logPartition
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    ContDiffOn ℝ ⊤ (fun β ↦ logPartition ν β H) (Set.Ioi 0) :=
  fun β hβ ↦ (analyticOnNhd_Ioi_logPartition hInt β hβ).contDiffAt.contDiffWithinAt

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then
$\beta \mapsto F_\nu(\beta, H)$ is real-analytic on neighborhoods of $(0, \infty)$. -/
theorem analyticOnNhd_Ioi_helmholtzFreeEnergy
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    AnalyticOnNhd ℝ (fun β ↦ helmholtzFreeEnergy ν β H) (Set.Ioi 0) := by
  intro β hβ
  have hβ0 : β ≠ 0 := hβ.ne'
  simp_rw [helmholtzFreeEnergy_def]
  exact (analyticOnNhd_Ioi_logPartition hInt β hβ).neg.div analyticAt_id hβ0

/-- If $\exp(-\beta H) \in L^1(\nu)$ for every $\beta > 0$, then
$\beta \mapsto F_\nu(\beta, H)$ is smooth ($C^\infty$) on $(0, \infty)$. -/
theorem contDiffOn_Ioi_helmholtzFreeEnergy
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    ContDiffOn ℝ ⊤ (fun β ↦ helmholtzFreeEnergy ν β H) (Set.Ioi 0) :=
  fun β hβ ↦ (analyticOnNhd_Ioi_helmholtzFreeEnergy hInt β hβ).contDiffAt.contDiffWithinAt

/-- If $\exp(-\beta' H) \in L^1(\nu)$ for every $\beta' > 0$, then $H \in L^p(\mu_{\nu,\beta,H})$
at every $\beta > 0$ and finite $p \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_gibbsMeasure_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β)
    (p : ℝ≥0) : MemLp H p (gibbsMeasure ν β H) :=
  memLp_gibbsMeasure_of_mem_interior (Ioi_subset_interior_integrableExpSet_neg hInt hβ) p

/-- If $\exp(-\beta' H) \in L^1(\nu)$ for every $\beta' > 0$, then $H \in L^1(\mu_{\nu,\beta,H})$
at every $\beta > 0$. -/
theorem integrable_gibbsMeasure_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β) :
    Integrable H (gibbsMeasure ν β H) :=
  integrable_gibbsMeasure_of_mem_interior (Ioi_subset_interior_integrableExpSet_neg hInt hβ)

/-- If $\exp(-\beta' H) \in L^1(\nu)$ for every $\beta' > 0$, then
$x \mapsto H(x)^k \exp(-\beta H(x))$ belongs to $L^1(\nu)$ for all $\beta > 0$ and
$k \in \mathbb{N}$. -/
theorem integrable_pow_mul_exp_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) : Integrable (fun x ↦ H x ^ k * Real.exp (-(β * H x))) ν := by
  have hneg := ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (Ioi_subset_interior_integrableExpSet_neg hInt hβ) k
  refine (hneg.const_mul ((-1 : ℝ) ^ k)).congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.neg_apply]; rw [← mul_assoc, ← mul_pow, mul_neg]; ring_nf

/-- If $\exp(-\beta' H) \in L^1(\nu)$ for every $\beta' > 0$, then
$x \mapsto |H(x)|^k \exp(-\beta H(x))$ belongs to $L^1(\nu)$ for all $\beta > 0$ and
$k \in \mathbb{N}$. -/
theorem integrable_abs_pow_mul_exp_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) : Integrable (fun x ↦ |H x| ^ k * Real.exp (-(β * H x))) ν := by
  simpa only [Pi.neg_apply, abs_neg, mul_neg] using
    ProbabilityTheory.integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet
      (Ioi_subset_interior_integrableExpSet_neg hInt hβ) k

/-- If $\exp(-\beta' H) \in L^1(\nu)$ for every $\beta' > 0$, the $k$-th derivative of
$Z_\nu(\cdot, H)$ at $\beta > 0$ equals $\int (-H(x))^k \exp(-\beta H(x))\,d\nu(x)$. -/
theorem iteratedDeriv_gibbsPartition_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) :
    iteratedDeriv k (fun b ↦ gibbsPartition ν b H) β =
      ∫ x, (-H x) ^ k * Real.exp (-(β * H x)) ∂ν := by
  rw [gibbsPartition_fun_eq_mgf,
    ProbabilityTheory.iteratedDeriv_mgf (Ioi_subset_interior_integrableExpSet_neg hInt hβ) k]
  simp_rw [Pi.neg_apply, mul_neg]

/-- If $\exp(-\beta' H) \in L^1(\nu)$ for all $\beta' > 0$, then at $\beta > 0$,
$\frac{d}{d\beta} \log Z_\nu(\beta, H) = -\int H\,d\mu_{\nu,\beta,H}$. -/
theorem deriv_logPartition_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β) :
    deriv (fun b ↦ logPartition ν b H) β = -∫ x, H x ∂gibbsMeasure ν β H :=
  deriv_logPartition (Ioi_subset_interior_integrableExpSet_neg hInt hβ)

/-- If $\exp(-\beta' H) \in L^1(\nu)$ for all $\beta' > 0$, then at $\beta > 0$,
$\frac{d^2}{d\beta^2} \log Z_\nu(\beta, H) = \mathrm{Var}_{\mu_{\nu,\beta,H}}(H)$. -/
theorem iteratedDeriv_two_logPartition_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β) :
    iteratedDeriv 2 (fun b ↦ logPartition ν b H) β =
      ProbabilityTheory.variance H (gibbsMeasure ν β H) :=
  iteratedDeriv_two_logPartition (Ioi_subset_interior_integrableExpSet_neg hInt hβ)

private lemma integral_gibbsMeasure_eventuallyEq_neg_deriv_logPartition
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β) :
    (fun b ↦ ∫ x, H x ∂gibbsMeasure ν b H) =ᶠ[𝓝 β]
      fun b ↦ -deriv (fun t ↦ logPartition ν t H) b := by
  filter_upwards [isOpen_Ioi.eventually_mem hβ] with b hb
  rw [deriv_logPartition_of_pos hInt hb, neg_neg]

/-- If $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, then
$\beta \mapsto \int H\,d\mu_{\nu,\beta,H}$ is real-analytic on neighborhoods of $(0, \infty)$. -/
theorem analyticOnNhd_Ioi_integral_gibbsMeasure
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    AnalyticOnNhd ℝ (fun β ↦ ∫ x, H x ∂gibbsMeasure ν β H) (Set.Ioi 0) :=
  fun β hβ ↦ ((analyticOnNhd_Ioi_logPartition hInt β hβ).deriv.neg).congr
    (integral_gibbsMeasure_eventuallyEq_neg_deriv_logPartition hInt hβ).symm

/-- If $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, then
$\beta \mapsto \int H\,d\mu_{\nu,\beta,H}$ is smooth ($C^\infty$) on $(0, \infty)$. -/
theorem contDiffOn_Ioi_integral_gibbsMeasure
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    ContDiffOn ℝ ⊤ (fun β ↦ ∫ x, H x ∂gibbsMeasure ν β H) (Set.Ioi 0) :=
  fun β hβ ↦ (analyticOnNhd_Ioi_integral_gibbsMeasure hInt β hβ).contDiffAt.contDiffWithinAt

/-- **Energy–variance derivative identity**: if $\exp(-\beta' H) \in L^1(\nu)$ for all $\beta' > 0$,
then at every $\beta > 0$, $\beta' \mapsto \int H\,d\mu_{\nu,\beta',H}$ has derivative
$-\mathrm{Var}_{\mu_{\nu,\beta,H}}(H)$. -/
theorem hasDerivAt_integral_gibbsMeasure_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b ↦ ∫ x, H x ∂gibbsMeasure ν b H)
      (-ProbabilityTheory.variance H (gibbsMeasure ν β H)) β := by
  rw [(integral_gibbsMeasure_eventuallyEq_neg_deriv_logPartition hInt hβ).hasDerivAt_iff]
  exact (hasDerivAt_deriv_logPartition (Ioi_subset_interior_integrableExpSet_neg hInt hβ)).neg

/-- Functional-derivative form of `MeasureTheory.hasDerivAt_integral_gibbsMeasure_of_pos`. -/
theorem deriv_integral_gibbsMeasure_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β) :
    deriv (fun b ↦ ∫ x, H x ∂gibbsMeasure ν b H) β =
      -ProbabilityTheory.variance H (gibbsMeasure ν β H) :=
  (hasDerivAt_integral_gibbsMeasure_of_pos hInt hβ).deriv

/-- Expected energy is nonincreasing in inverse temperature: if $\exp(-\beta' H) \in L^1(\nu)$
for all $\beta' > 0$, then $\frac{d}{d\beta}\int H\,d\mu_{\nu,\beta,H} \le 0$ for all
$\beta > 0$. -/
theorem deriv_integral_gibbsMeasure_nonpos_of_pos
    (hInt : ∀ β' > 0, Integrable (fun x ↦ Real.exp (-(β' * H x))) ν) {β : ℝ} (hβ : 0 < β) :
    deriv (fun b ↦ ∫ x, H x ∂gibbsMeasure ν b H) β ≤ 0 := by
  rw [deriv_integral_gibbsMeasure_of_pos hInt hβ]
  exact neg_nonpos.mpr (ProbabilityTheory.variance_nonneg H _)

/-- Sublevel lower bound on the shifted partition function: for $\beta > 0$ and $r \in \mathbb{R}$,
$\nu_{\mathbb{R}}\{x : H(x) - c < r\} \exp(-\beta r) \le Z_\nu(\beta, H - c)$. -/
theorem mul_exp_le_gibbsPartition_sub {β : ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν) (hH : AEMeasurable H ν) (c r : ℝ) :
    ν.real {x | H x - c < r} * Real.exp (-(β * r)) ≤
      gibbsPartition ν β (fun x ↦ H x - c) := by
  have hZ₀ : Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    (integrable_exp_sub_iff c).mpr hZ
  set s : Set X := {x | H x - c < r}
  have hs_meas : NullMeasurableSet s ν :=
    nullMeasurableSet_lt (hH.sub_const c) aemeasurable_const
  calc
    ν.real s * Real.exp (-(β * r)) = ∫ _ in s, Real.exp (-(β * r)) ∂ν := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in s, Real.exp (-(β * (H x - c))) ∂ν := by
        refine setIntegral_mono_on₀ (integrableOn_const (measure_sub_lt_lt_top hβ hZ c r).ne)
          hZ₀.integrableOn hs_meas fun x hx ↦ Real.exp_le_exp.mpr ?_
        linarith [mul_lt_mul_of_pos_left (show H x - c < r from hx) hβ]
    _ ≤ gibbsPartition ν β (fun x ↦ H x - c) := by
        rw [gibbsPartition_def]
        exact setIntegral_le_integral hZ₀ (.of_forall fun _ ↦ (Real.exp_pos _).le)

end HalfLineRegularity

/-! ### Exponentially small tail ratios as $\beta \to +\infty$ -/

section TailAsymptotics

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {H : X → ℝ} {c : ℝ}

/-- **Gibbs tail-ratio asymptotics**: if $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$ and
$\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, then for every $R > 0$ and $k \in \mathbb{N}$,
$\frac{1}{Z_\nu(\beta, H - c)} \int_{\{H - c \ge R\}} (H(x) - c)^k \exp(-\beta(H(x) - c))\,d\nu(x)
\to 0$ as $\beta \to +\infty$. -/
theorem tendsto_setIntegral_pow_sub_mul_exp_div_gibbsPartition
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    Filter.Tendsto
      (fun β ↦
        (∫ x in {x | R ≤ H x - c}, (H x - c) ^ k * Real.exp (-(β * (H x - c))) ∂ν) /
          gibbsPartition ν β (fun x ↦ H x - c))
      Filter.atTop (𝓝 0) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have hH_meas : AEMeasurable H ν := aemeasurable_of_integrable_exp_Ioi hInt
  have hInt₀ : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    fun β hβ ↦ (integrable_exp_sub_iff c).mpr (hInt β hβ)
  set s_tail : Set X := {x | R ≤ H x - c}
  have hs_tail : NullMeasurableSet s_tail ν :=
    nullMeasurableSet_le aemeasurable_const (hH_meas.sub_const c)
  set m₀ : ℝ := ν.real {x | H x - c < R / 2}
  have hm₀_pos : 0 < m₀ :=
    ENNReal.toReal_pos
      (pos_iff_ne_zero.mp (measure_sub_lt_pos_of_essInf_coe_eq he (half_pos hR)))
      (measure_sub_lt_lt_top zero_lt_one (hInt 1 zero_lt_one) c (R / 2)).ne
  have h_dom_int : Integrable (fun x ↦ |H x - c| ^ k * Real.exp (-(1 * (H x - c)))) ν := by
    simpa only [Pi.neg_apply, abs_neg, mul_neg] using
      ProbabilityTheory.integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet
        (Ioi_subset_interior_integrableExpSet_neg hInt₀ zero_lt_one) k
  set I₁ : ℝ := ∫ x in s_tail, |H x - c| ^ k * Real.exp (-(1 * (H x - c))) ∂ν
  have h_upper_tendsto :
      Filter.Tendsto (fun β : ℝ ↦ (I₁ / m₀ * Real.exp R) * Real.exp (-(R / 2) * β))
        Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hR)))).const_mul
        (I₁ / m₀ * Real.exp R)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ₁
    have h_num_nonneg : 0 ≤ ∫ x in s_tail, (H x - c) ^ k * Real.exp (-(β * (H x - c))) ∂ν :=
      setIntegral_nonneg_of_ae ((ae_sub_nonneg_of_essInf_coe_eq he).mono fun x hx ↦
        mul_nonneg (pow_nonneg hx k) (Real.exp_pos _).le)
    exact div_nonneg h_num_nonneg gibbsPartition_nonneg
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ₁
    have hβ : 0 < β := zero_lt_one.trans_le hβ₁
    have h_num_le :
        ∫ x in s_tail, (H x - c) ^ k * Real.exp (-(β * (H x - c))) ∂ν ≤
          Real.exp (-((β - 1) * R)) * I₁ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on₀ (integrable_pow_mul_exp_of_pos hInt₀ hβ k).integrableOn
        (h_dom_int.const_mul _).integrableOn hs_tail fun x hx ↦ ?_
      have hy : R ≤ H x - c := hx
      have hy0 : 0 ≤ H x - c := hR.le.trans hy
      rw [abs_of_nonneg hy0, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hy0 k)
      nlinarith
    have h_den_ge : m₀ * Real.exp (-(β * (R / 2))) ≤ gibbsPartition ν β (fun x ↦ H x - c) :=
      mul_exp_le_gibbsPartition_sub hβ (hInt β hβ) hH_meas c (R / 2)
    have h_den_pos : 0 < m₀ * Real.exp (-(β * (R / 2))) := by positivity
    have hI₁_nonneg : 0 ≤ I₁ :=
      setIntegral_nonneg_of_ae (.of_forall fun _ ↦ by positivity)
    calc
      (∫ x in s_tail, (H x - c) ^ k * Real.exp (-(β * (H x - c))) ∂ν) /
          gibbsPartition ν β (fun x ↦ H x - c)
        ≤ (Real.exp (-((β - 1) * R)) * I₁) / (m₀ * Real.exp (-(β * (R / 2)))) := by
          exact div_le_div₀ (by positivity) h_num_le h_den_pos h_den_ge
      _ = (I₁ / m₀ * Real.exp R) * Real.exp (-(R / 2) * β) := by
          have hexp : Real.exp (-((β - 1) * R)) / Real.exp (-(β * (R / 2))) =
              Real.exp R * Real.exp (-(R / 2) * β) := by
            rw [← Real.exp_sub, ← Real.exp_add]
            congr 1
            ring
          calc
            (Real.exp (-((β - 1) * R)) * I₁) / (m₀ * Real.exp (-(β * (R / 2))))
              = (I₁ / m₀) * (Real.exp (-((β - 1) * R)) / Real.exp (-(β * (R / 2)))) := by ring
            _ = (I₁ / m₀ * Real.exp R) * Real.exp (-(R / 2) * β) := by
                  rw [hexp]
                  ring

/-- Little-$o$ packaging of `MeasureTheory.tendsto_setIntegral_pow_sub_mul_exp_div_gibbsPartition`:
for every $R > 0$ and $k \in \mathbb{N}$, the shifted $k$-th tail moment integral is
$o(Z_\nu(\beta, H - c))$ as $\beta \to +\infty$. -/
theorem isLittleO_setIntegral_pow_sub_mul_exp_gibbsPartition
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (fun β ↦
      ∫ x in {x | R ≤ H x - c}, (H x - c) ^ k * Real.exp (-(β * (H x - c))) ∂ν) =o[Filter.atTop]
      (fun β ↦ gibbsPartition ν β (fun x ↦ H x - c)) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr
    (tendsto_setIntegral_pow_sub_mul_exp_div_gibbsPartition he hInt hR k)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ hZ0
  exact absurd hZ0 (gibbsPartition_pos ((integrable_exp_sub_iff c).mpr (hInt β hβ))).ne'

private lemma setIntegral_sub_mul_exp_le_lower
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) {R : ℝ}
    (hpos : 0 < ν {x | 0 < H x - c ∧ H x - c ≤ R}) :
    ∃ I_R > 0, ∀ β > 0,
      I_R * Real.exp (-(β * R)) ≤
        ∫ x in {x | H x - c ≤ R}, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν := by
  have hH_meas : AEMeasurable H ν := aemeasurable_of_integrable_exp_Ioi hInt
  have hInt₀ : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    fun β hβ ↦ (integrable_exp_sub_iff c).mpr (hInt β hβ)
  set s_le : Set X := {x | H x - c ≤ R}
  set s_pos : Set X := {x | 0 < H x - c ∧ H x - c ≤ R}
  have hs_le : NullMeasurableSet s_le ν :=
    nullMeasurableSet_le (hH_meas.sub_const c) aemeasurable_const
  have hs_le_lt_top : ν s_le < ∞ :=
    lt_of_le_of_lt
      (measure_mono fun x hx ↦ lt_of_le_of_lt (show H x - c ≤ R from hx) (lt_add_one R))
      (measure_sub_lt_lt_top zero_lt_one (hInt 1 zero_lt_one) c (R + 1))
  have hs_pos_le : s_pos ⊆ s_le := fun _ hx ↦ hx.2
  have h_nonneg_le : ∀ᵐ x ∂ν.restrict s_le, 0 ≤ H x - c :=
    ae_restrict_of_ae (ae_sub_nonneg_of_essInf_coe_eq he)
  have h_bdd_le : ∀ᵐ x ∂ν.restrict s_le, H x - c ≤ R := ae_restrict_mem₀ hs_le
  have : IsFiniteMeasure (ν.restrict s_le) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_le_lt_top⟩
  have h_int_sub : Integrable (fun x ↦ H x - c) (ν.restrict s_le) := by
    refine Integrable.of_bound ((hH_meas.sub_const c).restrict.aestronglyMeasurable) R ?_
    filter_upwards [h_nonneg_le, h_bdd_le] with x hx0 hxR
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hxR
  refine ⟨∫ x in s_le, (H x - c) ∂ν, ?_, fun β hβ ↦ ?_⟩
  · refine lt_of_le_of_ne (integral_nonneg_of_ae h_nonneg_le) (fun hI0 ↦ ?_)
    have hae0 : (fun x ↦ H x - c) =ᵐ[ν.restrict s_le] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_nonneg_le h_int_sub).mp hI0.symm
    have hnull : (ν.restrict s_le) {x | H x - c ≠ 0} = 0 := ae_iff.mp hae0
    have h_meas_pos : 0 < (ν.restrict s_le) s_pos := by
      rwa [Measure.restrict_apply₀' hs_le, Set.inter_eq_left.mpr hs_pos_le]
    exact h_meas_pos.ne' (measure_mono_null (fun _ hx ↦ hx.1.ne') hnull)
  · rw [← integral_mul_const]
    refine integral_mono_ae (h_int_sub.mul_const _) ?_ ?_
    · simpa only [pow_one] using (integrable_pow_mul_exp_of_pos hInt₀ hβ 1).restrict
    · filter_upwards [h_nonneg_le, h_bdd_le] with x hx0 hxR
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) hx0

/-- **Sublevel energy-tail ratio asymptotics**: if $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$,
$\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, and $\nu\{x : 0 < H(x) - c \le R\} > 0$, then
$\frac{\int_{\{H - c > R\}} (H - c) \exp(-\beta(H - c))\,d\nu}
     {\int_{\{H - c \le R\}} (H - c) \exp(-\beta(H - c))\,d\nu} \to 0$ as $\beta \to +\infty$. -/
theorem tendsto_setIntegral_sub_mul_exp_gt_div_le
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) {R : ℝ}
    (hpos : 0 < ν {x | 0 < H x - c ∧ H x - c ≤ R}) :
    Filter.Tendsto
      (fun β ↦
        (∫ x in {x | R < H x - c}, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) /
          (∫ x in {x | H x - c ≤ R}, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν))
      Filter.atTop (𝓝 0) := by
  have hInt₀ : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    fun β hβ ↦ (integrable_exp_sub_iff c).mpr (hInt β hβ)
  obtain ⟨I_R, hI_pos, h_den_ge⟩ := setIntegral_sub_mul_exp_le_lower he hInt hpos
  set s_gt : Set X := {x | R < H x - c}
  have h_dom_int :
      Integrable (fun x ↦ (H x - c) * Real.exp (-(1 * (H x - c - R)))) (ν.restrict s_gt) := by
    have h1 : Integrable (fun x ↦ (H x - c) * Real.exp (-(1 * (H x - c)))) (ν.restrict s_gt) := by
      simpa only [pow_one] using (integrable_pow_mul_exp_of_pos hInt₀ zero_lt_one 1).restrict
    refine (h1.const_mul (Real.exp R)).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have h_zero_int : ∫ _ in s_gt, (0 : ℝ) ∂ν = 0 := integral_zero X ℝ
  have h_num_tendsto :
      Filter.Tendsto
        (fun β ↦
          I_R⁻¹ * ∫ x in s_gt, (H x - c) * Real.exp (-(β * (H x - c - R))) ∂ν)
        Filter.atTop (𝓝 0) := by
    have h_int_tendsto :
        Filter.Tendsto
          (fun β ↦ ∫ x in s_gt, (H x - c) * Real.exp (-(β * (H x - c - R))) ∂ν)
          Filter.atTop (𝓝 0) := by
      rw [← h_zero_int]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (H x - c) * Real.exp (-(1 * (H x - c - R)))) ?_ ?_ h_dom_int ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
        have hβ1 : Integrable (fun x ↦ (H x - c) * Real.exp (-(β * (H x - c))))
            (ν.restrict s_gt) := by
          simpa only [pow_one] using (integrable_pow_mul_exp_of_pos hInt₀ hβ 1).restrict
        refine (hβ1.const_mul (Real.exp (β * R))).1.congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ₁
        filter_upwards [ae_restrict_of_ae (ae_sub_nonneg_of_essInf_coe_eq he),
          ae_restrict_mem₀ (nullMeasurableSet_lt aemeasurable_const
            ((aemeasurable_of_integrable_exp_Ioi hInt).sub_const c))] with x hx0 hxgt
        have hx_diff : 0 < H x - c - R := sub_pos.mpr hxgt
        have h_nn : 0 ≤ (H x - c) * Real.exp (-(β * (H x - c - R))) :=
          mul_nonneg hx0 (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx0
      · filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_lt aemeasurable_const
          ((aemeasurable_of_integrable_exp_Ioi hInt).sub_const c))] with x hxgt
        have hx_pos : 0 < H x - c - R := sub_pos.mpr hxgt
        have h_exp :
            Filter.Tendsto (fun β : ℝ ↦ Real.exp (-(β * (H x - c - R))))
              Filter.atTop (𝓝 0) := by
          simpa only [mul_neg, id_eq, Function.comp_def] using Real.tendsto_exp_atBot.comp
            (Filter.tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hx_pos))
        simpa only [mul_zero] using h_exp.const_mul (H x - c)
    simpa only [mul_zero] using h_int_tendsto.const_mul I_R⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_num_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have h_num_nn :
        0 ≤ ∫ x in s_gt, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν :=
      setIntegral_nonneg_of_ae ((ae_sub_nonneg_of_essInf_coe_eq he).mono fun x hx ↦
        mul_nonneg hx (Real.exp_pos _).le)
    exact div_nonneg h_num_nn (le_trans (by positivity) (h_den_ge β hβ))
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have h_den_pos : 0 < I_R * Real.exp (-(β * R)) := by positivity
    have h_num_nn :
        0 ≤ ∫ x in s_gt, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν :=
      setIntegral_nonneg_of_ae ((ae_sub_nonneg_of_essInf_coe_eq he).mono fun x hx ↦
        mul_nonneg hx (Real.exp_pos _).le)
    calc
      (∫ x in s_gt, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) /
          (∫ x in {x | H x - c ≤ R}, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν)
        ≤ (∫ x in s_gt, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) /
            (I_R * Real.exp (-(β * R))) :=
          div_le_div_of_nonneg_left h_num_nn h_den_pos (h_den_ge β hβ)
      _ = I_R⁻¹ * ∫ x in s_gt, (H x - c) * Real.exp (-(β * (H x - c - R))) ∂ν := by
          rw [div_eq_mul_inv, mul_inv, ← integral_mul_const, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [← Real.exp_neg, neg_neg]
          calc
            (H x - c) * Real.exp (-(β * (H x - c))) * (I_R⁻¹ * Real.exp (β * R))
              = I_R⁻¹ * ((H x - c) * (Real.exp (-(β * (H x - c))) * Real.exp (β * R))) := by ring
            _ = I_R⁻¹ * ((H x - c) * Real.exp (-(β * (H x - c - R)))) := by
                rw [← Real.exp_add]; congr 3; ring

/-- Little-$o$ packaging of `MeasureTheory.tendsto_setIntegral_sub_mul_exp_gt_div_le`: when
$\nu\{x : 0 < H(x) - c \le R\} > 0$, the strict-superlevel tail energy integral is
$o\left(\int_{\{H - c \le R\}} (H - c)\exp(-\beta(H - c))\,d\nu\right)$ as $\beta \to +\infty$. -/
theorem isLittleO_setIntegral_gt_mul_exp_of_pos
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) {R : ℝ}
    (hpos : 0 < ν {x | 0 < H x - c ∧ H x - c ≤ R}) :
    (fun β ↦
      ∫ x in {x | R < H x - c}, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) =o[Filter.atTop]
      (fun β ↦
        ∫ x in {x | H x - c ≤ R}, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) := by
  obtain ⟨I_R, hI_pos, h_den_ge⟩ := setIntegral_sub_mul_exp_le_lower he hInt hpos
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr
    (tendsto_setIntegral_sub_mul_exp_gt_div_le he hInt hpos)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ h0
  exact absurd h0 (lt_of_lt_of_le (by positivity) (h_den_ge β hβ)).ne'

end TailAsymptotics

/-! ### General zero-temperature ground-state theorems and integrated variance -/

section ZeroTemperatureLimits

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {H : X → ℝ} {c : ℝ}

/-- **Zero-temperature energy gap convergence**: if $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$ and
$\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, then
$\int (H(x) - c)\,d\mu_{\nu,\beta,H}(x) \to 0$ as $\beta \to +\infty$ (even when
$\nu\{x : H(x) = c\} = 0$ or $\nu(X) = \infty$). -/
theorem tendsto_integral_sub_gibbsMeasure_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    Filter.Tendsto (fun β ↦ ∫ x, (H x - c) ∂gibbsMeasure ν β H) Filter.atTop (𝓝 0) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have hH_meas : AEMeasurable H ν := aemeasurable_of_integrable_exp_Ioi hInt
  have hInt₀ : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    fun β hβ ↦ (integrable_exp_sub_iff c).mpr (hInt β hβ)
  have hae_nonneg : ∀ᵐ x ∂ν, 0 ≤ H x - c := ae_sub_nonneg_of_essInf_coe_eq he
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have h_nonneg : 0 ≤ ∫ x, (H x - c) ∂gibbsMeasure ν β H :=
      integral_nonneg_of_ae ((gibbsMeasure_absolutelyContinuous ν β H).ae_le hae_nonneg)
    exact ha.trans_le h_nonneg
  · set R : ℝ := ε / 2
    have hR : 0 < R := half_pos hε
    set s_tail : Set X := {x | R ≤ H x - c}
    have hs_tail : NullMeasurableSet s_tail ν :=
      nullMeasurableSet_le aemeasurable_const (hH_meas.sub_const c)
    have h_tail := tendsto_setIntegral_pow_sub_mul_exp_div_gibbsPartition he hInt hR 1
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      (tendsto_order.mp h_tail).2 (ε / 2) (half_pos hε)] with β hβ h_tail_lt
    have hZ₀_pos : 0 < gibbsPartition ν β (fun x ↦ H x - c) := gibbsPartition_pos (hInt₀ β hβ)
    have h_int₁ : Integrable (fun x ↦ (H x - c) * Real.exp (-(β * (H x - c)))) ν := by
      simpa only [pow_one] using integrable_pow_mul_exp_of_pos hInt₀ hβ 1
    have h_eq_div :
        ∫ x, (H x - c) ∂gibbsMeasure ν β H =
          (∫ x, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) /
            gibbsPartition ν β (fun x ↦ H x - c) := by
      rw [← gibbsMeasure_sub_const ν β H c, integral_gibbsMeasure]
      simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _)]
      rw [integral_div]
    have h_compl_le :
        ∫ x in s_tailᶜ, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν ≤
          R * gibbsPartition ν β (fun x ↦ H x - c) := by
      calc
        ∫ x in s_tailᶜ, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν
          ≤ ∫ x in s_tailᶜ, R * Real.exp (-(β * (H x - c))) ∂ν := by
              refine setIntegral_mono_on₀ h_int₁.integrableOn
                ((hInt₀ β hβ).const_mul R).integrableOn hs_tail.compl fun x hx ↦ ?_
              have hlt : H x - c < R := not_le.mp hx
              exact mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
        _ ≤ ∫ x, R * Real.exp (-(β * (H x - c))) ∂ν :=
              setIntegral_le_integral ((hInt₀ β hβ).const_mul R)
                (.of_forall fun _ ↦ by positivity)
        _ = R * gibbsPartition ν β (fun x ↦ H x - c) := by
              rw [integral_const_mul, gibbsPartition_def]
    rw [h_eq_div, ← integral_add_compl₀ hs_tail h_int₁, add_div]
    have h_second_le :
        (∫ x in s_tailᶜ, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) /
            gibbsPartition ν β (fun x ↦ H x - c) ≤ R :=
      (div_le_iff₀ hZ₀_pos).mpr h_compl_le
    simp only [pow_one] at h_tail_lt
    have h_tail_lt' :
        (∫ x in s_tail, (H x - c) * Real.exp (-(β * (H x - c))) ∂ν) /
          gibbsPartition ν β (fun x ↦ H x - c) < ε / 2 := h_tail_lt
    have hR_def : R = ε / 2 := rfl
    linarith

/-- **Zero-temperature expected energy limit**: if $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$ and
$\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, then
$\int H\,d\mu_{\nu,\beta,H} \to c$ as $\beta \to +\infty$. -/
theorem tendsto_integral_gibbsMeasure_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    Filter.Tendsto (fun β ↦ ∫ x, H x ∂gibbsMeasure ν β H) Filter.atTop (𝓝 c) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have hsub := (tendsto_integral_sub_gibbsMeasure_atTop he hInt).add_const c
  rw [zero_add] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure (hInt β hβ)
  rw [integral_sub (integrable_gibbsMeasure_of_pos hInt hβ) (integrable_const c),
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_add_cancel]

/-- **Zero-temperature Helmholtz free energy limit**: if
$\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$ and $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$,
then $F_\nu(\beta, H) \to c$ as $\beta \to +\infty$. -/
theorem tendsto_helmholtzFreeEnergy_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    Filter.Tendsto (fun β ↦ helmholtzFreeEnergy ν β H) Filter.atTop (𝓝 c) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have hH_meas : AEMeasurable H ν := aemeasurable_of_integrable_exp_Ioi hInt
  have hInt₀ : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    fun β hβ ↦ (integrable_exp_sub_iff c).mpr (hInt β hβ)
  have hae_nonneg : ∀ᵐ x ∂ν, 0 ≤ H x - c := ae_sub_nonneg_of_essInf_coe_eq he
  suffices h0 : Filter.Tendsto (fun β ↦ helmholtzFreeEnergy ν β (fun x ↦ H x - c))
      Filter.atTop (𝓝 0) by
    have hadd := h0.add_const c
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [helmholtzFreeEnergy_sub_const hβ.ne' (hInt β hβ) c, sub_add_cancel]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · have h_low_tendsto :
        Filter.Tendsto (fun β : ℝ ↦ -Real.log (gibbsPartition ν 1 (fun x ↦ H x - c)) / β)
          Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_order.mp h_low_tendsto).1 a ha] with β hβ₁ h_gt
    have hβ : 0 < β := zero_lt_one.trans_le hβ₁
    have hZ_le : gibbsPartition ν β (fun x ↦ H x - c) ≤
        gibbsPartition ν 1 (fun x ↦ H x - c) := by
      rw [gibbsPartition_def, gibbsPartition_def]
      refine integral_mono_ae (hInt₀ β hβ) (hInt₀ 1 zero_lt_one) (hae_nonneg.mono fun x hx ↦ ?_)
      dsimp only
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hlog_le : Real.log (gibbsPartition ν β (fun x ↦ H x - c)) ≤
        Real.log (gibbsPartition ν 1 (fun x ↦ H x - c)) :=
      Real.log_le_log (gibbsPartition_pos (hInt₀ β hβ)) hZ_le
    refine h_gt.trans_le ?_
    rw [helmholtzFreeEnergy_def, logPartition_def]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) hβ.le
  · set r : ℝ := ε / 2
    have hr : 0 < r := half_pos hε
    set m : ℝ := ν.real {x | H x - c < r}
    have hm_pos : 0 < m :=
      ENNReal.toReal_pos
        (pos_iff_ne_zero.mp (measure_sub_lt_pos_of_essInf_coe_eq he hr))
        (measure_sub_lt_lt_top zero_lt_one (hInt 1 zero_lt_one) c r).ne
    have h_up_tendsto :
        Filter.Tendsto (fun β : ℝ ↦ -Real.log m / β + r) Filter.atTop (𝓝 r) := by
      simpa only [zero_add, id_eq] using
        (tendsto_const_nhds.div_atTop Filter.tendsto_id).add_const r
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      (tendsto_order.mp h_up_tendsto).2 ε (half_lt_self hε)] with β hβ h_lt
    refine lt_of_le_of_lt ?_ h_lt
    have hZ_ge : m * Real.exp (-(β * r)) ≤ gibbsPartition ν β (fun x ↦ H x - c) :=
      mul_exp_le_gibbsPartition_sub hβ (hInt β hβ) hH_meas c r
    have hlog_ge : Real.log m - β * r ≤ Real.log (gibbsPartition ν β (fun x ↦ H x - c)) := by
      have := Real.log_le_log (by positivity) hZ_ge
      rwa [Real.log_mul hm_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
    rw [helmholtzFreeEnergy_def, logPartition_def]
    have h_div : -(Real.log m - β * r) / β = -Real.log m / β + r := by
      have hβ0 : β ≠ 0 := hβ.ne'
      field_simp
      ring
    rw [← h_div]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog_ge) hβ.le

/-- **Zero-temperature shifted partition limit**: if
$\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$ and $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$,
then $Z_\nu(\beta, H - c) \to \nu_{\mathbb{R}}\{x : H(x) = c\}$ as $\beta \to +\infty$. -/
theorem tendsto_gibbsPartition_sub_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν) :
    Filter.Tendsto (fun β ↦ gibbsPartition ν β (fun x ↦ H x - c))
      Filter.atTop (𝓝 (ν.real {x | H x = c})) := by
  have hH_meas : AEMeasurable H ν := aemeasurable_of_integrable_exp_Ioi hInt
  have hInt₀ : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    fun β hβ ↦ (integrable_exp_sub_iff c).mpr (hInt β hβ)
  set s₀ : Set X := {x | H x = c}
  have hs₀ : NullMeasurableSet s₀ ν := hH_meas.nullMeasurable (measurableSet_singleton c)
  have h_ind_eq : ∫ x, s₀.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real s₀ := by
    rw [integral_indicator₀ hs₀, setIntegral_const, smul_eq_mul, mul_one]
  rw [← h_ind_eq]
  simp_rw [gibbsPartition_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ Real.exp (-(1 * (H x - c)))) ?_ ?_ (hInt₀ 1 zero_lt_one) ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (hInt₀ β hβ).1
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ₁
    filter_upwards [ae_sub_nonneg_of_essInf_coe_eq he] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · filter_upwards [ae_sub_nonneg_of_essInf_coe_eq he] with x hx
    by_cases hxc : H x = c
    · have hx_mem : x ∈ s₀ := hxc
      simp [hx_mem, hxc]
    · have hx_nmem : x ∉ s₀ := hxc
      have hx_pos : 0 < H x - c := lt_of_le_of_ne hx (sub_ne_zero.mpr hxc).symm
      rw [Set.indicator_of_notMem hx_nmem]
      have h_lin : Filter.Tendsto (fun β : ℝ ↦ -(β * (H x - c))) Filter.atTop Filter.atBot := by
        simpa only [mul_neg, id_eq] using
          Filter.tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hx_pos)
      exact Real.tendsto_exp_atBot.comp h_lin

private lemma tendsto_integral_mul_sub_pow_mul_exp_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun β ↦ ∫ x, (β * (H x - c)) ^ k * Real.exp (-(β * (H x - c))) ∂ν)
      Filter.atTop (𝓝 0) := by
  have hInt₀ : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * (H x - c)))) ν :=
    fun β hβ ↦ (integrable_exp_sub_iff c).mpr (hInt β hβ)
  set Ck : ℝ := ((k : ℝ) / (2⁻¹ : ℝ)) ^ k
  have h_pt_bound {β y : ℝ} (hβ : 0 ≤ β) (hy : 0 ≤ y) :
      (β * y) ^ k * Real.exp (-(β * y)) ≤ Ck * Real.exp (-(2⁻¹ * y) * β) := by
    have hrpow := ProbabilityTheory.rpow_abs_le_mul_exp_abs (β * y)
      (Nat.cast_nonneg k) (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    have hpow : (β * y) ^ k ≤ Ck * Real.exp (2⁻¹ * (β * y)) := by
      simpa only [Real.rpow_natCast, abs_of_nonneg (mul_nonneg hβ hy),
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using hrpow
    calc
      (β * y) ^ k * Real.exp (-(β * y))
        ≤ Ck * Real.exp (2⁻¹ * (β * y)) * Real.exp (-(β * y)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Ck * Real.exp (-(2⁻¹ * y) * β) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h_zero_int : ∫ _ : X, (0 : ℝ) ∂ν = 0 := integral_zero X ℝ
  rw [← h_zero_int]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ Ck * Real.exp (-(1 * (H x - c)))) ?_ ?_ ((hInt₀ 1 zero_lt_one).const_mul Ck) ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have hpow := integrable_pow_mul_exp_of_pos hInt₀ hβ k
    refine ((hpow.const_mul (β ^ k)).congr (.of_forall fun x ↦ ?_)).1
    dsimp only
    rw [mul_pow, mul_assoc]
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with β hβ₂
    filter_upwards [ae_sub_nonneg_of_essInf_coe_eq he] with x hx
    have hβ0 : 0 ≤ β := by linarith
    have h_nonneg : 0 ≤ (β * (H x - c)) ^ k * Real.exp (-(β * (H x - c))) := by
      have : 0 ≤ β * (H x - c) := mul_nonneg hβ0 hx
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
    refine (h_pt_bound hβ0 hx).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  · filter_upwards [ae_sub_nonneg_of_essInf_coe_eq he] with x hx
    rcases hx.eq_or_lt with h_eq | hx_pos
    · simp [← h_eq, zero_pow hk]
    · have h_upper :
          Filter.Tendsto (fun β : ℝ ↦ Ck * Real.exp (-(2⁻¹ * (H x - c)) * β))
            Filter.atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, id_eq] using
          (Real.tendsto_exp_atBot.comp
            (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))).const_mul Ck
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ0
        have : 0 ≤ β * (H x - c) := mul_nonneg hβ0 hx_pos.le
        positivity
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ0
        exact h_pt_bound hβ0 hx_pos.le

private lemma tendsto_pow_mul_integral_sub_pow_gibbsMeasure_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (h_mass : 0 < ν {x | H x = c}) {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun β ↦ β ^ k * ∫ x, (H x - c) ^ k ∂gibbsMeasure ν β H)
      Filter.atTop (𝓝 0) := by
  have hm_ne : ν.real {x | H x = c} ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (pos_iff_ne_zero.mp h_mass)
      (measure_eq_lt_top_of_integrable_exp zero_lt_one (hInt 1 zero_lt_one) c).ne).ne'
  have h_div := (tendsto_integral_mul_sub_pow_mul_exp_atTop he hInt hk).div
    (tendsto_gibbsPartition_sub_atTop he hInt) hm_ne
  rw [zero_div] at h_div
  refine h_div.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [Pi.div_apply, ← gibbsMeasure_sub_const ν β H c, integral_gibbsMeasure,
    ← integral_const_mul, ← integral_div]
  congr 1 with x
  dsimp only [smul_eq_mul]
  rw [mul_pow]
  ring

/-- **Super-linear zero-temperature energy cooling**: if
$\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$, $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$,
and the ground-state set has positive reference mass $\nu\{x : H(x) = c\} > 0$, then
$\beta \int (H(x) - c)\,d\mu_{\nu,\beta,H}(x) \to 0$ as $\beta \to +\infty$. -/
theorem tendsto_mul_integral_sub_gibbsMeasure_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (h_mass : 0 < ν {x | H x = c}) :
    Filter.Tendsto (fun β ↦ β * ∫ x, (H x - c) ∂gibbsMeasure ν β H) Filter.atTop (𝓝 0) := by
  simpa only [pow_one] using
    tendsto_pow_mul_integral_sub_pow_gibbsMeasure_atTop he hInt h_mass one_ne_zero

/-- **Super-quadratic zero-temperature variance cooling**: if
$\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$, $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$,
and $\nu\{x : H(x) = c\} > 0$, then $\beta^2 \mathrm{Var}_{\mu_{\nu,\beta,H}}(H) \to 0$ as
$\beta \to +\infty$. -/
theorem tendsto_sq_mul_variance_gibbsMeasure_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (h_mass : 0 < ν {x | H x = c}) :
    Filter.Tendsto (fun β ↦ β ^ 2 * ProbabilityTheory.variance H (gibbsMeasure ν β H))
      Filter.atTop (𝓝 0) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have h_sq := tendsto_pow_mul_integral_sub_pow_gibbsMeasure_atTop he hInt h_mass two_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sq ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β _
    exact mul_nonneg (sq_nonneg β) (ProbabilityTheory.variance_nonneg H _)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have : IsProbabilityMeasure (gibbsMeasure ν β H) :=
      isProbabilityMeasure_gibbsMeasure (hInt β hβ)
    have hH_asm : AEStronglyMeasurable H (gibbsMeasure ν β H) :=
      (integrable_gibbsMeasure_of_pos hInt hβ).1
    have hvar_le : ProbabilityTheory.variance H (gibbsMeasure ν β H) ≤
        ∫ x, (H x - c) ^ 2 ∂gibbsMeasure ν β H := by
      rw [← ProbabilityTheory.variance_sub_const hH_asm c]
      exact ProbabilityTheory.variance_le_expectation_sq (hH_asm.sub (by fun_prop))
    exact mul_le_mul_of_nonneg_left hvar_le (sq_nonneg β)

/-- **Integrated fluctuation–dissipation identity**: if $\exp(-\beta H) \in L^1(\nu)$ for every
$\beta > 0$, then for all $\beta_1, \beta_2 > 0$,
$\int H\,d\mu_{\nu,\beta_1,H} - \int H\,d\mu_{\nu,\beta_2,H} =
\int_{\beta_1}^{\beta_2} \mathrm{Var}_{\mu_{\nu,b,H}}(H)\,db$. -/
theorem integral_gibbsMeasure_sub_eq_intervalIntegral_variance
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (∫ x, H x ∂gibbsMeasure ν β₁ H) - (∫ x, H x ∂gibbsMeasure ν β₂ H) =
      ∫ b in β₁..β₂, ProbabilityTheory.variance H (gibbsMeasure ν b H) := by
  have huIcc_sub : Set.uIcc β₁ β₂ ⊆ Set.Ioi 0 := by
    intro b hb
    exact lt_of_lt_of_le (lt_min hβ₁ hβ₂) hb.1
  have hderiv : ∀ b ∈ Set.uIcc β₁ β₂,
      HasDerivAt (fun t ↦ -∫ x, H x ∂gibbsMeasure ν t H)
        (ProbabilityTheory.variance H (gibbsMeasure ν b H)) b := by
    intro b hb
    simpa only [Pi.neg_def, neg_neg] using
      (hasDerivAt_integral_gibbsMeasure_of_pos hInt (huIcc_sub hb)).neg
  have hcont_Ioi : ContinuousOn
      (fun b ↦ ProbabilityTheory.variance H (gibbsMeasure ν b H)) (Set.Ioi 0) := by
    refine ContinuousOn.congr ?_ (fun b hb ↦ (iteratedDeriv_two_logPartition_of_pos hInt hb).symm)
    intro b hb
    have han : AnalyticAt ℝ (iteratedDeriv 2 (fun t ↦ logPartition ν t H)) b := by
      rw [iteratedDeriv_eq_iterate]
      exact (analyticOnNhd_Ioi_logPartition hInt).iterated_deriv 2 b hb
    exact han.continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun b ↦ ProbabilityTheory.variance H (gibbsMeasure ν b H)) volume β₁ β₂ :=
    (hcont_Ioi.mono huIcc_sub).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Improper variance integral representation**: if $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$
and $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, then for every $\beta > 0$,
$\int (H - c)\,d\mu_{\nu,\beta,H} =
\lim_{B \to +\infty} \int_\beta^B \mathrm{Var}_{\mu_{\nu,t,H}}(H)\,dt$. -/
theorem tendsto_intervalIntegral_variance_gibbsMeasure_atTop
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto
      (fun B ↦ ∫ b in β..B, ProbabilityTheory.variance H (gibbsMeasure ν b H))
      Filter.atTop (𝓝 (∫ x, (H x - c) ∂gibbsMeasure ν β H)) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure (hInt β hβ)
  have hsub_eq :
      (∫ x, H x ∂gibbsMeasure ν β H) - c = ∫ x, (H x - c) ∂gibbsMeasure ν β H := by
    rw [integral_sub (integrable_gibbsMeasure_of_pos hInt hβ) (integrable_const c),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlim :
      Filter.Tendsto
        (fun B ↦ (∫ x, H x ∂gibbsMeasure ν β H) - ∫ x, H x ∂gibbsMeasure ν B H)
        Filter.atTop (𝓝 (∫ x, (H x - c) ∂gibbsMeasure ν β H)) := by
    rw [← hsub_eq]
    exact tendsto_const_nhds.sub (tendsto_integral_gibbsMeasure_atTop he hInt)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with B hB
  exact integral_gibbsMeasure_sub_eq_intervalIntegral_variance hInt hβ hB

end ZeroTemperatureLimits

/-! ### High-temperature ($\beta \to 0$) limit and concrete witnesses -/

section HighTemperatureAndWitnesses

variable {X : Type*} [MeasurableSpace X]

/-- Against a finite measure $\nu$, any $\nu$-almost everywhere bounded measurable Hamiltonian $H$
satisfies `ProbabilityTheory.integrableExpSet (-H) ν = Set.univ`. -/
theorem integrableExpSet_neg_eq_univ_of_bounded {ν : Measure X} [IsFiniteMeasure ν] {H : X → ℝ}
    (hH : AEMeasurable H ν) (hM : ∃ M, ∀ᵐ x ∂ν, |H x| ≤ M) :
    ProbabilityTheory.integrableExpSet (-H) ν = Set.univ := by
  obtain ⟨M, hM_ae⟩ := hM
  ext β
  simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
    Pi.neg_apply, mul_neg]
  refine Integrable.of_bound ((hH.const_mul β).neg.exp).aestronglyMeasurable
    (Real.exp (|β| * M)) (hM_ae.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc
    -(β * H x) ≤ |-(β * H x)| := le_abs_self _
    _ = |β| * |H x| := by rw [abs_neg, abs_mul]
    _ ≤ |β| * M := mul_le_mul_of_nonneg_left hx (abs_nonneg β)

/-- Against a finite measure $\nu$, if $H$ is $\nu$-almost everywhere measurable and $\nu$-almost
everywhere bounded, then $0$ belongs to the interior of
`ProbabilityTheory.integrableExpSet (-H) ν`. -/
theorem zero_mem_interior_integrableExpSet_of_bounded {ν : Measure X} [IsFiniteMeasure ν]
    {H : X → ℝ} (hH : AEMeasurable H ν) (hM : ∃ M, ∀ᵐ x ∂ν, |H x| ≤ M) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν) := by
  rw [integrableExpSet_neg_eq_univ_of_bounded hH hM, interior_univ]
  exact Set.mem_univ 0

/-- **High-temperature expected energy limit**: if $0$ belongs to the interior of
`ProbabilityTheory.integrableExpSet (-H) ν`, then $\int H\,d\mu_{\nu,\beta,H} \to
\int H\,d\mu_{\nu,0,H}$ as $\beta \to 0$. -/
theorem tendsto_integral_gibbsMeasure_nhds_zero {ν : Measure X} {H : X → ℝ}
    (h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    Filter.Tendsto (fun β ↦ ∫ x, H x ∂gibbsMeasure ν β H)
      (𝓝 0) (𝓝 (∫ x, H x ∂gibbsMeasure ν 0 H)) := by
  have hev : (fun β ↦ ∫ x, H x ∂gibbsMeasure ν β H) =ᶠ[𝓝 0]
      fun β ↦ -deriv (fun b ↦ logPartition ν b H) β := by
    filter_upwards [isOpen_interior.eventually_mem h0] with β hβ
    rw [deriv_logPartition hβ, neg_neg]
  have hcont : ContinuousAt (fun β ↦ ∫ x, H x ∂gibbsMeasure ν β H) 0 :=
    ((analyticAt_logPartition h0).deriv.neg.continuousAt).congr hev.symm
  exact hcont.tendsto

/-- **High-temperature energy variance limit**: if $0$ belongs to the interior of
`ProbabilityTheory.integrableExpSet (-H) ν`, then
$\mathrm{Var}_{\mu_{\nu,\beta,H}}(H) \to \mathrm{Var}_{\mu_{\nu,0,H}}(H)$ as $\beta \to 0$. -/
theorem tendsto_variance_gibbsMeasure_nhds_zero {ν : Measure X} {H : X → ℝ}
    (h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    Filter.Tendsto (fun β ↦ ProbabilityTheory.variance H (gibbsMeasure ν β H))
      (𝓝 0) (𝓝 (ProbabilityTheory.variance H (gibbsMeasure ν 0 H))) := by
  have hev : (fun β ↦ ProbabilityTheory.variance H (gibbsMeasure ν β H)) =ᶠ[𝓝 0]
      iteratedDeriv 2 (fun b ↦ logPartition ν b H) := by
    filter_upwards [isOpen_interior.eventually_mem h0] with β hβ
    exact (iteratedDeriv_two_logPartition hβ).symm
  have han : AnalyticAt ℝ (iteratedDeriv 2 (fun b ↦ logPartition ν b H)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    have hfn : (fun b ↦ logPartition ν b H) = ProbabilityTheory.cgf (-H) ν :=
      funext fun b ↦ logPartition_eq_cgf_neg ν b H
    rw [hfn]
    exact ProbabilityTheory.analyticOnNhd_cgf.iterated_deriv 2 0 h0
  exact (han.continuousAt.congr hev.symm).tendsto

/-- **High-temperature rescaled variance vanishing**: if $0$ belongs to the interior of
`ProbabilityTheory.integrableExpSet (-H) ν`, then
$\beta^2 \mathrm{Var}_{\mu_{\nu,\beta,H}}(H) \to 0$ as $\beta \to 0$. -/
theorem tendsto_sq_mul_variance_gibbsMeasure_nhds_zero {ν : Measure X} {H : X → ℝ}
    (h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    Filter.Tendsto (fun β ↦ β ^ 2 * ProbabilityTheory.variance H (gibbsMeasure ν β H))
      (𝓝 0) (𝓝 0) := by
  have hsq : Filter.Tendsto (fun β : ℝ ↦ β ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)).tendsto
  simpa only [zero_mul] using hsq.mul (tendsto_variance_gibbsMeasure_nhds_zero h0)

/-- **High-temperature rescaled energy decay**: if $\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$,
$\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$, and $H \le R$ $\nu$-a.e., then
$\beta \int (H(x) - c)\,d\mu_{\nu,\beta,H}(x) \to 0$ as $\beta \to 0^+$. -/
theorem tendsto_mul_integral_sub_gibbsMeasure_nhdsGT_zero {ν : Measure X} {H : X → ℝ} {c : ℝ}
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    {R : ℝ} (hR : ∀ᵐ x ∂ν, H x ≤ R) :
    Filter.Tendsto (fun β ↦ β * ∫ x, (H x - c) ∂gibbsMeasure ν β H) (𝓝[>] 0) (𝓝 0) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have hup : Filter.Tendsto (fun β : ℝ ↦ β * (R - c)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((continuous_mul_const (R - c)).continuousAt (x := (0 : ℝ)).tendsto).mono_left
        nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    have h_nn : ∀ᵐ x ∂gibbsMeasure ν β H, 0 ≤ H x - c :=
      (gibbsMeasure_absolutelyContinuous ν β H).ae_le (ae_sub_nonneg_of_essInf_coe_eq he)
    exact mul_nonneg (le_of_lt hβ) (integral_nonneg_of_ae h_nn)
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    have : IsProbabilityMeasure (gibbsMeasure ν β H) :=
      isProbabilityMeasure_gibbsMeasure (hInt β hβ)
    have h_le : ∀ᵐ x ∂gibbsMeasure ν β H, H x - c ≤ R - c :=
      (gibbsMeasure_absolutelyContinuous ν β H).ae_le (hR.mono fun _ hx ↦ sub_le_sub_right hx c)
    have h_int : Integrable (fun x ↦ H x - c) (gibbsMeasure ν β H) :=
      (integrable_gibbsMeasure_of_pos hInt hβ).sub (integrable_const c)
    have hint_le : ∫ x, (H x - c) ∂gibbsMeasure ν β H ≤ R - c := by
      calc
        ∫ x, (H x - c) ∂gibbsMeasure ν β H
          ≤ ∫ _ : X, (R - c) ∂gibbsMeasure ν β H :=
            integral_mono_ae h_int (integrable_const _) h_le
        _ = R - c := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact mul_le_mul_of_nonneg_left hint_le (le_of_lt hβ)

/-- **High-temperature rescaled variance decay for bounded-above Hamiltonians**: if
$\mathrm{ess\,inf}_\nu H = c \in \mathbb{R}$, $\exp(-\beta H) \in L^1(\nu)$ for all $\beta > 0$,
and $H \le R$ $\nu$-a.e., then $\beta^2 \mathrm{Var}_{\mu_{\nu,\beta,H}}(H) \to 0$ as
$\beta \to 0^+$. -/
theorem tendsto_sq_mul_variance_gibbsMeasure_nhdsGT_zero {ν : Measure X} {H : X → ℝ} {c : ℝ}
    (he : essInf (fun x ↦ (H x : EReal)) ν = (c : EReal))
    (hInt : ∀ β > 0, Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    {R : ℝ} (hR : ∀ᵐ x ∂ν, H x ≤ R) :
    Filter.Tendsto (fun β ↦ β ^ 2 * ProbabilityTheory.variance H (gibbsMeasure ν β H))
      (𝓝[>] 0) (𝓝 0) := by
  have : NeZero ν := neZero_of_essInf_coe_eq he
  have hup : Filter.Tendsto (fun β : ℝ ↦ β ^ 2 * (R - c) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (((continuous_pow 2).mul_const ((R - c) ^ 2)).continuousAt
        (x := (0 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β _
    exact mul_nonneg (sq_nonneg β) (ProbabilityTheory.variance_nonneg H _)
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    have : IsProbabilityMeasure (gibbsMeasure ν β H) :=
      isProbabilityMeasure_gibbsMeasure (hInt β hβ)
    have hH_asm : AEStronglyMeasurable H (gibbsMeasure ν β H) :=
      (integrable_gibbsMeasure_of_pos hInt hβ).1
    have hMem2 : MemLp (fun x ↦ H x - c) 2 (gibbsMeasure ν β H) :=
      (memLp_gibbsMeasure_of_pos hInt hβ 2).sub (memLp_const c)
    have h_ae : ∀ᵐ x ∂gibbsMeasure ν β H, (H x - c) ^ 2 ≤ (R - c) ^ 2 := by
      filter_upwards [(gibbsMeasure_absolutelyContinuous ν β H).ae_le
        (ae_sub_nonneg_of_essInf_coe_eq he),
        (gibbsMeasure_absolutelyContinuous ν β H).ae_le hR] with x hx0 hxR
      exact pow_le_pow_left₀ hx0 (sub_le_sub_right hxR c) 2
    have hvar_le : ProbabilityTheory.variance H (gibbsMeasure ν β H) ≤ (R - c) ^ 2 := by
      rw [← ProbabilityTheory.variance_sub_const hH_asm c]
      calc
        ProbabilityTheory.variance (fun x ↦ H x - c) (gibbsMeasure ν β H)
          ≤ ∫ x, (H x - c) ^ 2 ∂gibbsMeasure ν β H :=
            ProbabilityTheory.variance_le_expectation_sq (hH_asm.sub (by fun_prop))
        _ ≤ ∫ _ : X, (R - c) ^ 2 ∂gibbsMeasure ν β H :=
            integral_mono_ae hMem2.integrable_sq (integrable_const _) h_ae
        _ = (R - c) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact mul_le_mul_of_nonneg_left hvar_le (sq_nonneg β)

/-! #### Discrete `Bool` witness with positive ground-state mass -/

/-- On `Bool` with counting measure, `b ↦ if b then 1 else 0` has essential infimum $0$. -/
theorem essInf_bool_count_ite :
    essInf (fun b : Bool ↦ ((if b then (1 : ℝ) else 0 : ℝ) : EReal)) Measure.count =
      (0 : EReal) := by
  rw [essInf_count, iInf_bool_eq]; simp

/-- On `Bool` with counting measure, the ground-state set of `b ↦ if b then 1 else 0` at $0$ has
positive measure. -/
theorem measure_groundState_bool_count_pos :
    0 < (Measure.count : Measure Bool) {b : Bool | (if b then (1 : ℝ) else 0) = 0} := by
  have hsub : ({false} : Set Bool) ⊆ {b : Bool | (if b then (1 : ℝ) else 0) = 0} := by
    intro b hb; simp_all
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Closed-form Gibbs expected energy on `Bool` with counting measure and $H(b) = \mathbf{1}_b$:
$\int H\,d\mu_{\mathrm{count},\beta,H} = (1 + e^\beta)^{-1}$. -/
theorem integral_gibbsMeasure_bool_ite (β : ℝ) :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂
      gibbsMeasure Measure.count β (fun b ↦ if b then 1 else 0) = (1 + Real.exp β)⁻¹ := by
  rw [integral_gibbsMeasure, gibbsPartition_def]
  have hZ : (∫ b : Bool, Real.exp (-(β * if b then (1 : ℝ) else 0)) ∂Measure.count) =
      1 + Real.exp (-β) := by
    rw [integral_count, Fintype.sum_bool]
    simp [add_comm]
  have hnum :
      (∫ b : Bool, (Real.exp (-(β * if b then (1 : ℝ) else 0)) /
          (1 + Real.exp (-β))) • (if b then (1 : ℝ) else 0) ∂Measure.count) =
        Real.exp (-β) / (1 + Real.exp (-β)) := by
    rw [integral_count, Fintype.sum_bool]
    simp [smul_eq_mul]
  rw [hZ, hnum]
  calc
    Real.exp (-β) / (1 + Real.exp (-β))
      = (Real.exp (-β) * Real.exp β) / ((1 + Real.exp (-β)) * Real.exp β) :=
        (mul_div_mul_right _ _ (Real.exp_pos β).ne').symm
    _ = (1 + Real.exp β)⁻¹ := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, add_comm (Real.exp β) 1, one_div]

/-- Positive-mass zero-temperature witness on `Bool`: $\beta \int H\,d\mu_{\mathrm{count},\beta,H}
\to 0$ as $\beta \to +\infty$. -/
theorem tendsto_mul_integral_gibbsMeasure_bool_atTop :
    Filter.Tendsto
      (fun β ↦ β * ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂
        gibbsMeasure Measure.count β (fun b ↦ if b then 1 else 0))
      Filter.atTop (𝓝 0) := by
  have hInt : ∀ β > 0,
      Integrable (fun b : Bool ↦ Real.exp (-(β * if b then (1 : ℝ) else 0))) Measure.count :=
    fun _ _ ↦ Integrable.of_finite
  simpa only [sub_zero] using
    tendsto_mul_integral_sub_gibbsMeasure_atTop essInf_bool_count_ite hInt
      measure_groundState_bool_count_pos

/-- Positive-mass zero-temperature variance witness on `Bool`:
$\beta^2 \mathrm{Var}_{\mu_{\mathrm{count},\beta,H}}(H) \to 0$ as $\beta \to +\infty$. -/
theorem tendsto_sq_mul_variance_gibbsMeasure_bool_atTop :
    Filter.Tendsto
      (fun β ↦ β ^ 2 * ProbabilityTheory.variance (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (gibbsMeasure Measure.count β (fun b ↦ if b then 1 else 0)))
      Filter.atTop (𝓝 0) := by
  have hInt : ∀ β > 0,
      Integrable (fun b : Bool ↦ Real.exp (-(β * if b then (1 : ℝ) else 0))) Measure.count :=
    fun _ _ ↦ Integrable.of_finite
  exact tendsto_sq_mul_variance_gibbsMeasure_atTop essInf_bool_count_ite hInt
    measure_groundState_bool_count_pos

/-- High-temperature rescaled variance witness on `Bool`:
$\beta^2 \mathrm{Var}_{\mu_{\mathrm{count},\beta,H}}(H) \to 0$ as $\beta \to 0$. -/
theorem tendsto_sq_mul_variance_gibbsMeasure_bool_nhds_zero :
    Filter.Tendsto
      (fun β ↦ β ^ 2 * ProbabilityTheory.variance (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (gibbsMeasure Measure.count β (fun b ↦ if b then 1 else 0)))
      (𝓝 0) (𝓝 0) := by
  refine tendsto_sq_mul_variance_gibbsMeasure_nhds_zero
    (zero_mem_interior_integrableExpSet_of_bounded Measurable.of_discrete.aemeasurable
      ⟨1, .of_forall fun b ↦ ?_⟩)
  cases b <;> norm_num

/-! #### Atomless ground-state-null sharpness witness on $(0, \infty)$ -/

/-- On $(0, \infty)$ with Lebesgue measure, $H(x) = x$ has essential infimum $0$. -/
theorem essInf_coe_id_restrict_Ioi_zero :
    essInf (fun x : ℝ ↦ (x : EReal)) (volume.restrict (Set.Ioi (0 : ℝ))) = (0 : EReal) := by
  have hle : (0 : EReal) ≤ essInf (fun x : ℝ ↦ (x : EReal)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    le_essInf_of_ae_le _ ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
      EReal.coe_le_coe_iff.mpr (le_of_lt hx))
  refine le_antisymm ?_ hle
  by_contra! hlt
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧
      (r : EReal) ≤ essInf (fun x : ℝ ↦ (x : EReal)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    generalize essInf (fun x : ℝ ↦ (x : EReal)) (volume.restrict (Set.Ioi (0 : ℝ))) = z at hlt ⊢
    induction z with
    | bot => exact absurd hlt (by simp)
    | coe a => exact ⟨a, EReal.coe_lt_coe_iff.mp hlt, le_rfl⟩
    | top => exact ⟨1, zero_lt_one, le_top⟩
  have hsub : Set.Ioo (0 : ℝ) r ⊆
      {x : ℝ | (x : EReal) <
        essInf (fun x : ℝ ↦ (x : EReal)) (volume.restrict (Set.Ioi (0 : ℝ)))} :=
    fun x hx ↦ lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hx.2) hr_le
  have hmeas_zero : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioo (0 : ℝ) r) = 0 :=
    le_bot_iff.mp ((measure_mono hsub).trans_eq (meas_lt_essInf (μ := volume.restrict (Set.Ioi 0))))
  rw [Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero] at hmeas_zero
  exact (ENNReal.ofReal_pos.mpr hr_pos).ne' hmeas_zero

/-- On $(0, \infty)$ with Lebesgue measure, $\exp(-\beta x)$ is integrable for all $\beta > 0$. -/
theorem integrable_exp_neg_mul_restrict_Ioi_zero :
    ∀ β > 0, Integrable (fun x : ℝ ↦ Real.exp (-(β * x))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  intro β hβ
  simpa only [IntegrableOn, neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0

/-- On $(0, \infty)$ with Lebesgue measure, the ground-state set $\{x : x = 0\}$ is null. -/
theorem measure_eq_zero_restrict_Ioi_zero :
    (volume.restrict (Set.Ioi (0 : ℝ))) {x : ℝ | x = 0} = 0 := by
  have hs : {x : ℝ | x = 0} = ({0} : Set ℝ) := rfl
  rw [hs, Measure.restrict_apply (measurableSet_singleton 0)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

/-- Even with $\nu\{x = 0\} = 0$ and $\nu((0, \infty)) = \infty$,
$\int x\,d\mu_{\mathrm{Leb}|_{(0,\infty)},\beta,\mathrm{id}} \to 0$ as $\beta \to +\infty$. -/
theorem tendsto_integral_id_gibbsMeasure_restrict_Ioi_atTop :
    Filter.Tendsto
      (fun β ↦ ∫ x, x ∂gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id)
      Filter.atTop (𝓝 0) :=
  tendsto_integral_gibbsMeasure_atTop essInf_coe_id_restrict_Ioi_zero
    integrable_exp_neg_mul_restrict_Ioi_zero

/-- Exact partition function on $(0, \infty)$: $Z_{\mathrm{Leb}|_{(0,\infty)}}(\beta, \mathrm{id}) =
\beta^{-1}$ for $\beta > 0$. -/
theorem gibbsPartition_id_restrict_Ioi_of_pos {β : ℝ} (hβ : 0 < β) :
    gibbsPartition (volume.restrict (Set.Ioi (0 : ℝ))) β id = β⁻¹ := by
  rw [gibbsPartition_def]; simp_rw [id_eq, ← neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0]
  have hβ0 : β ≠ 0 := hβ.ne'
  simp only [mul_zero, Real.exp_zero]; field_simp

private lemma logPartition_id_restrict_Ioi_eventuallyEq {β : ℝ} (hβ : 0 < β) :
    (fun b ↦ logPartition (volume.restrict (Set.Ioi (0 : ℝ))) b id) =ᶠ[𝓝 β] -Real.log := by
  filter_upwards [isOpen_Ioi.eventually_mem hβ] with b hb
  rw [Pi.neg_apply, logPartition_def, gibbsPartition_id_restrict_Ioi_of_pos hb, Real.log_inv]

/-- Exact equipartition on $(0, \infty)$:
$\beta \int x\,d\mu_{\mathrm{Leb}|_{(0,\infty)},\beta,\mathrm{id}} = 1$ for $\beta > 0$. -/
theorem mul_integral_id_gibbsMeasure_restrict_Ioi_of_pos {β : ℝ} (hβ : 0 < β) :
    β * ∫ x, x ∂gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id = 1 := by
  have hd := deriv_logPartition_of_pos integrable_exp_neg_mul_restrict_Ioi_zero (H := id) hβ
  have hlog_d : deriv (fun b ↦ logPartition (volume.restrict (Set.Ioi (0 : ℝ))) b id) β = -β⁻¹ := by
    rw [(logPartition_id_restrict_Ioi_eventuallyEq hβ).deriv_eq, deriv.neg, Real.deriv_log]
  have hint_eq : ∫ x, x ∂gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id = β⁻¹ := by
    change _ = -∫ x, x ∂gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id at hd; linarith
  rw [hint_eq, mul_inv_cancel₀ hβ.ne']

/-- **Hypothesis-sharpness witness (energy cooling)**: without $\nu\{x : H(x) = c\} > 0$,
$\beta \int (H(x) - c)\,d\mu_{\nu,\beta,H}(x)$ need not converge to $0$ as $\beta \to +\infty$. -/
theorem not_tendsto_mul_integral_id_gibbsMeasure_restrict_Ioi_atTop :
    ¬ Filter.Tendsto
        (fun β ↦ β * ∫ x, x ∂gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id)
        Filter.atTop (𝓝 0) := by
  intro h0
  have h1 : Filter.Tendsto
      (fun β ↦ β * ∫ x, x ∂gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id)
      Filter.atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop 0).mono fun _ hβ ↦
      (mul_integral_id_gibbsMeasure_restrict_Ioi_of_pos hβ).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- Exact rescaled variance on $(0, \infty)$:
$\beta^2 \mathrm{Var}_{\mu_{\mathrm{Leb}|_{(0,\infty)},\beta,\mathrm{id}}}(\mathrm{id}) = 1$
for $\beta > 0$. -/
theorem sq_mul_variance_id_gibbsMeasure_restrict_Ioi_of_pos {β : ℝ} (hβ : 0 < β) :
    β ^ 2 * ProbabilityTheory.variance id
      (gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id) = 1 := by
  have hd₂ := iteratedDeriv_two_logPartition_of_pos
    integrable_exp_neg_mul_restrict_Ioi_zero (H := id) hβ
  have hd₁_ev : deriv (fun b ↦ logPartition (volume.restrict (Set.Ioi (0 : ℝ))) b id) =ᶠ[𝓝 β]
      -Inv.inv := by
    filter_upwards [isOpen_Ioi.eventually_mem hβ] with b hb
    rw [Pi.neg_apply, (logPartition_id_restrict_Ioi_eventuallyEq hb).deriv_eq, deriv.neg,
      Real.deriv_log]
  have hvar_eq : ProbabilityTheory.variance id
      (gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id) = (β ^ 2)⁻¹ := by
    rw [← hd₂, iteratedDeriv_succ, iteratedDeriv_one, hd₁_ev.deriv_eq, deriv.neg, deriv_inv,
      neg_neg]
  rw [hvar_eq, mul_inv_cancel₀ (pow_ne_zero 2 hβ.ne')]

/-- **Hypothesis-sharpness witness (variance cooling)**: without $\nu\{x : H(x) = c\} > 0$,
$\beta^2 \mathrm{Var}_{\mu_{\nu,\beta,H}}(H)$ need not converge to $0$ as $\beta \to +\infty$. -/
theorem not_tendsto_sq_mul_variance_id_gibbsMeasure_restrict_Ioi_atTop :
    ¬ Filter.Tendsto
        (fun β ↦ β ^ 2 * ProbabilityTheory.variance id
          (gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id))
        Filter.atTop (𝓝 0) := by
  intro h0
  have h1 : Filter.Tendsto
      (fun β ↦ β ^ 2 * ProbabilityTheory.variance id
        (gibbsMeasure (volume.restrict (Set.Ioi (0 : ℝ))) β id))
      Filter.atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop 0).mono fun _ hβ ↦
      (sq_mul_variance_id_gibbsMeasure_restrict_Ioi_of_pos hβ).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end HighTemperatureAndWitnesses

end MeasureTheory
