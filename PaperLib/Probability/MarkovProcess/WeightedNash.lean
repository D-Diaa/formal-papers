module

public import PaperLib.Probability.JumpDirichletHeatKernel.NashUltracontractivity
public import PaperLib.Probability.MarkovProcess.SuperPoincare

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Weighted Nash Inequalities and Bakry–Bolley–Gentil–Maheux Estimates

Bakry–Bolley–Gentil–Maheux (BBGM) weighted Nash inequalities, constant and exponential Lyapunov
functions, forward $L^1(V\,\mathrm{d}\mu) \to L^2(\mu)$ semigroup decay and pointwise weighted heat
kernel upper bounds for power-law and general rate functions, and general as well as power-law
converse weighted Nash theorems via short-time energy and Rayleigh-quotient retention bounds.

## Main declarations

* `ProbabilityTheory.IsLyapunovFunction`, `ProbabilityTheory.IsExpLyapunovFunction`,
  `ProbabilityTheory.IsLyapunovFunction.of_isExpLyapunovFunction_zero`,
  `ProbabilityTheory.SatisfiesWeightedNashInequality`,
  `ProbabilityTheory.SatisfiesGeneralWeightedNash`.
* `ProbabilityTheory.integral_sq_semigroup_le_of_weightedNash`,
  `ProbabilityTheory.integral_sq_semigroup_le_of_weightedNash_and_lyapunov`,
  `ProbabilityTheory.integral_sq_semigroup_le_of_weightedNash_exp`,
  `ProbabilityTheory.heatKernel_le_of_semigroup_weightedL1_to_L2`,
  `ProbabilityTheory.heatKernel_le_of_weightedNash_and_lyapunov`,
  `ProbabilityTheory.heatKernel_le_of_weightedNash_exp`,
  `ProbabilityTheory.weightedNash_of_semigroup_weightedL1_to_L2`,
  `ProbabilityTheory.weightedNash_of_heatKernel_upperBound`.
* `ProbabilityTheory.bbgmTailIntegral`, `ProbabilityTheory.bbgmTailIntegral_strictAntiOn`,
  `ProbabilityTheory.tendsto_bbgmTailIntegral_atTop`,
  `ProbabilityTheory.hasDerivAt_bbgmTailIntegral`,
  `ProbabilityTheory.integral_sq_semigroup_le_of_generalWeightedNash`,
  `ProbabilityTheory.integral_sq_semigroup_le_of_generalWeightedNash_and_lyapunov`,
  `ProbabilityTheory.heatKernel_le_of_generalWeightedNash_and_lyapunov`.
* `ProbabilityTheory.bbgmConverseRate`, `ProbabilityTheory.exp_retention_of_rayleigh_antitone`,
  `ProbabilityTheory.converseRate_le_of_semigroup_weightedL1_to_L2`,
  `ProbabilityTheory.generalWeightedNash_of_semigroup_weightedL1_to_L2`,
  `ProbabilityTheory.generalWeightedNash_of_semigroup_weightedL1_to_L2_half`,
  `ProbabilityTheory.converseRate_le_of_heatKernel_upperBound`,
  `ProbabilityTheory.generalWeightedNash_of_heatKernel_upperBound`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

private lemma abs_integral_mul_le_sqrt_mul_sqrt {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {u v : E → ℝ} (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have h_mem : ∀ {f : E → ℝ}, Integrable (fun x ↦ f x ^ 2) μ → MemLp (fun x ↦ |f x|) 2 μ :=
    fun {f} hf2 ↦ (memLp_two_iff_integrable_sq <|
      (funext fun x ↦ (Real.sqrt_sq_eq_abs (f x)).symm) ▸
        Real.continuous_sqrt.comp_aestronglyMeasurable hf2.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hf2)
  have h1 := Real.sqrt_le_sqrt (by simpa only [sq_abs] using
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (h_mem hu2) (h_mem hv2))
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
  exact (abs_integral_le_integral_abs.trans_eq (by simp_rw [abs_mul])).trans h1

private lemma integral_sq_eq_zero_of_integral_abs_mul_eq_zero {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {V g : E → ℝ} (hV_pos : ∀ x, 0 < V x)
    (hint : Integrable (fun x ↦ |g x| * V x) μ) (h0 : ∫ x, |g x| * V x ∂μ = 0) :
    ∫ x, g x ^ 2 ∂μ = 0 :=
  integral_eq_zero_of_ae <| ((integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (abs_nonneg (g x)) (hV_pos x).le) hint).mp h0).mono fun x hx ↦ by
      simp [abs_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (hV_pos x).ne')]

private lemma integral_mul_semigroup_le_of_kernel_bound {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {P : ℝ → (E → ℝ) → E → ℝ} {p : ℝ → E → E → ℝ} {V f : E → ℝ} {t M_t : ℝ}
    (hrep : ∀ x, P t f x = ∫ y, p t x y * f y ∂μ) (hker : ∀ x y, |p t x y| ≤ M_t * V x * V y)
    (hint_y : ∀ x, Integrable (fun y ↦ p t x y * f y) μ)
    (hint_fV : Integrable (fun x ↦ |f x| * V x) μ)
    (hint_x : Integrable (fun x ↦ f x * P t f x) μ) :
    ∫ x, f x * P t f x ∂μ ≤ M_t * (∫ x, |f x| * V x ∂μ) ^ 2 := by
  refine (integral_mono hint_x (hint_fV.const_mul (M_t * ∫ y, |f y| * V y ∂μ)) fun x ↦ ?_).trans_eq
    (by rw [integral_const_mul]; ring)
  have hP_le : |P t f x| ≤ M_t * V x * ∫ y, |f y| * V y ∂μ := by
    rw [hrep x]; exact abs_integral_le_integral_abs.trans <|
      (integral_mono (hint_y x).norm (hint_fV.const_mul _) fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        linarith [mul_le_mul_of_nonneg_right (hker x y) (abs_nonneg (f y))]
      ).trans_eq (integral_const_mul _ _)
  exact ((le_abs_self _).trans_eq (abs_mul _ _)).trans <|
    (mul_le_mul_of_nonneg_left hP_le (abs_nonneg _)).trans_eq (by ring)

section LyapunovDefs
variable {E : Type*} {P : ℝ → (E → ℝ) → E → ℝ} {V : E → ℝ}

/-- Positive function $V$ with $P_t V \le C_0 V$ ($C_0 > 0$) for all $t > 0$. -/
def IsLyapunovFunction (P : ℝ → (E → ℝ) → E → ℝ) (V : E → ℝ) (C₀ : ℝ) : Prop :=
  0 < C₀ ∧ (∀ x, 0 < V x) ∧ ∀ t, 0 < t → ∀ x, P t V x ≤ C₀ * V x

lemma isLyapunovFunction_def (P : ℝ → (E → ℝ) → E → ℝ) (V : E → ℝ) (C₀ : ℝ) :
    IsLyapunovFunction P V C₀ =
      (0 < C₀ ∧ (∀ x, 0 < V x) ∧ ∀ t, 0 < t → ∀ x, P t V x ≤ C₀ * V x) := rfl

@[simp, grind =] lemma isLyapunovFunction_iff {C₀ : ℝ} : IsLyapunovFunction P V C₀ ↔
    0 < C₀ ∧ (∀ x, 0 < V x) ∧ ∀ t, 0 < t → ∀ x, P t V x ≤ C₀ * V x := Iff.rfl

lemma IsLyapunovFunction.pos_const {C₀ : ℝ} (h : IsLyapunovFunction P V C₀) : 0 < C₀ := h.1

lemma IsLyapunovFunction.pos {C₀ : ℝ} (h : IsLyapunovFunction P V C₀) (x : E) : 0 < V x := h.2.1 x

lemma IsLyapunovFunction.apply {C₀ t : ℝ} (h : IsLyapunovFunction P V C₀) (ht : 0 < t) (x : E) :
    P t V x ≤ C₀ * V x := h.2.2 t ht x

/-- Monotonicity of `ProbabilityTheory.IsLyapunovFunction` in $C_0$. -/
theorem IsLyapunovFunction.mono_const {C₁ C₂ : ℝ} (h : IsLyapunovFunction P V C₁) (hC : C₁ ≤ C₂) :
    IsLyapunovFunction P V C₂ :=
  ⟨h.pos_const.trans_le hC, h.pos, fun _ ht x ↦
    (h.apply ht x).trans (mul_le_mul_of_nonneg_right hC (h.pos x).le)⟩

/-- A strictly positive superharmonic function ($P_t V \le V$) is a Lyapunov function
($C_0 = 1$). -/
theorem isLyapunovFunction_one_of_le (hV : ∀ x, 0 < V x) (hle : ∀ t, 0 < t → ∀ x, P t V x ≤ V x) :
    IsLyapunovFunction P V 1 :=
  ⟨zero_lt_one, hV, fun t ht x ↦ by simpa only [one_mul] using hle t ht x⟩

/-- Finite-horizon bound: $P_s V \le e^{c s} V$ ($c \ge 0$) on $(0, T]$ gives
$P_s V \le e^{c T} V$. -/
theorem le_exp_mul_of_exp_lyapunov_on {c T : ℝ} (hc : 0 ≤ c) (hV : ∀ x, 0 < V x)
    (hlyap : ∀ s ∈ Ioc 0 T, ∀ x, P s V x ≤ Real.exp (c * s) * V x) {s : ℝ} (hs : s ∈ Ioc 0 T)
    (x : E) :
    P s V x ≤ Real.exp (c * T) * V x :=
  (hlyap s hs x).trans <| mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hc)) (hV x).le

section ExpLyapunov
variable [MeasurableSpace E] {μ : Measure E}

/-- Exponential Lyapunov function $V \in L^2(\mu)$ with $V > 0$, $c \ge 0$, and
$P_t V \le e^{c t} V$. -/
def IsExpLyapunovFunction (μ : Measure E) (P : ℝ → (E → ℝ) → E → ℝ) (V : E → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ MemLp V 2 μ ∧ (∀ x, 0 < V x) ∧ ∀ t > 0, ∀ x, P t V x ≤ Real.exp (c * t) * V x

lemma isExpLyapunovFunction_def (μ : Measure E) (P : ℝ → (E → ℝ) → E → ℝ) (V : E → ℝ) (c : ℝ) :
    IsExpLyapunovFunction μ P V c =
      (0 ≤ c ∧ MemLp V 2 μ ∧ (∀ x, 0 < V x) ∧ ∀ t > 0, ∀ x, P t V x ≤ Real.exp (c * t) * V x) := rfl

@[simp, grind =] lemma isExpLyapunovFunction_iff {c : ℝ} : IsExpLyapunovFunction μ P V c ↔
    0 ≤ c ∧ MemLp V 2 μ ∧ (∀ x, 0 < V x) ∧ ∀ t > 0, ∀ x, P t V x ≤ Real.exp (c * t) * V x := Iff.rfl

lemma IsExpLyapunovFunction.nonneg_const {c : ℝ} (h : IsExpLyapunovFunction μ P V c) : 0 ≤ c := h.1

lemma IsExpLyapunovFunction.memLp {c : ℝ} (h : IsExpLyapunovFunction μ P V c) : MemLp V 2 μ := h.2.1

lemma IsExpLyapunovFunction.pos {c : ℝ} (h : IsExpLyapunovFunction μ P V c) (x : E) :
    0 < V x := h.2.2.1 x

lemma IsExpLyapunovFunction.apply {c t : ℝ} (h : IsExpLyapunovFunction μ P V c) (ht : 0 < t)
    (x : E) : P t V x ≤ Real.exp (c * t) * V x := h.2.2.2 t ht x

/-- Monotonicity of `ProbabilityTheory.IsExpLyapunovFunction` in the Lyapunov constant $c$. -/
theorem IsExpLyapunovFunction.mono_const {c₁ c₂ : ℝ} (h : IsExpLyapunovFunction μ P V c₁)
    (hc : c₁ ≤ c₂) :
    IsExpLyapunovFunction μ P V c₂ :=
  ⟨h.nonneg_const.trans hc, h.memLp, h.pos, fun _ ht x ↦ (h.apply ht x).trans <|
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc ht.le)) (h.pos x).le⟩

/-- An exponential Lyapunov function with constant $c = 0$ is a Lyapunov function ($C_0 = 1$). -/
theorem IsLyapunovFunction.of_isExpLyapunovFunction_zero (h : IsExpLyapunovFunction μ P V 0) :
    IsLyapunovFunction P V 1 :=
  ⟨zero_lt_one, h.pos, fun _ ht x ↦ by simpa only [zero_mul, Real.exp_zero] using h.apply ht x⟩
end ExpLyapunov
end LyapunovDefs

section WeightedNashDefs
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
  {𝒟 : Set (E → ℝ)} {V : E → ℝ}

/-- Weighted $L^1(V\,\mathrm{d}\mu)$ bound for positivity-preserving symmetric $P_t$ with
$P_t V \le C_0 V$. -/
theorem integral_abs_mul_le_of_lyapunov {P : ℝ → (E → ℝ) → E → ℝ} {C₀ t : ℝ} {f : E → ℝ}
    (hV_nn : ∀ x, 0 ≤ V x) (hpos : ∀ x, |P t f x| ≤ P t (fun y ↦ |f y|) x)
    (hsymm : ∫ x, P t (fun y ↦ |f y|) x * V x ∂μ = ∫ x, |f x| * P t V x ∂μ)
    (hlyap : ∀ x, P t V x ≤ C₀ * V x) (hint1 : Integrable (fun x ↦ |P t f x| * V x) μ)
    (hint2 : Integrable (fun x ↦ P t (fun y ↦ |f y|) x * V x) μ)
    (hint3 : Integrable (fun x ↦ |f x| * P t V x) μ) (hint4 : Integrable (fun x ↦ |f x| * V x) μ) :
    ∫ x, |P t f x| * V x ∂μ ≤ C₀ * ∫ x, |f x| * V x ∂μ :=
  (integral_mono hint1 hint2 fun x ↦ mul_le_mul_of_nonneg_right (hpos x) (hV_nn x)).trans <|
    hsymm.trans_le <| (integral_mono hint3 (hint4.const_mul C₀) fun x ↦ by
      linarith [mul_le_mul_of_nonneg_left (hlyap x) (abs_nonneg (f x))]).trans_eq
      (integral_const_mul C₀ _)

/-- Power-law weighted Nash inequality of spectral dimension $\nu$, constant $C_{\mathrm{N}}$,
and weight $V$. -/
def SatisfiesWeightedNashInequality (μ : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (𝒟 : Set (E → ℝ)) (V : E → ℝ) (ν C_N : ℝ) : Prop :=
  ∀ f ∈ 𝒟, (∫ x, f x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤ C_N * ℰ f f * (∫ x, |f x| * V x ∂μ) ^ (4 / ν)

lemma satisfiesWeightedNashInequality_def (μ : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (𝒟 : Set (E → ℝ)) (V : E → ℝ) (ν C_N : ℝ) : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N =
      (∀ f ∈ 𝒟, (∫ x, f x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤
        C_N * ℰ f f * (∫ x, |f x| * V x ∂μ) ^ (4 / ν)) := rfl

@[simp, grind =] lemma satisfiesWeightedNashInequality_iff {ν C_N : ℝ} :
    SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N ↔ ∀ f ∈ 𝒟, (∫ x, f x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤
      C_N * ℰ f f * (∫ x, |f x| * V x ∂μ) ^ (4 / ν) := Iff.rfl

lemma SatisfiesWeightedNashInequality.apply {ν C_N : ℝ}
    (hN : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N) {f : E → ℝ} (hf : f ∈ 𝒟) :
    (∫ x, f x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤ C_N * ℰ f f * (∫ x, |f x| * V x ∂μ) ^ (4 / ν) := hN f hf

/-- Monotonicity of `ProbabilityTheory.SatisfiesWeightedNashInequality` in $C_{\mathrm{N}}$. -/
theorem SatisfiesWeightedNashInequality.mono_const {ν C₁ C₂ : ℝ}
    (hN : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C₁) (hC : C₁ ≤ C₂)
    (hV : ∀ x, 0 ≤ V x) (hℰ : ∀ f ∈ 𝒟, 0 ≤ ℰ f f) : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C₂ :=
  fun f hf ↦ (hN f hf).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (hℰ f hf))
    (Real.rpow_nonneg (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV x)) _)

/-- Anti-monotonicity of `ProbabilityTheory.SatisfiesWeightedNashInequality` in $\mathcal{D}$. -/
theorem SatisfiesWeightedNashInequality.anti_set {𝒟₁ 𝒟₂ : Set (E → ℝ)} {ν C_N : ℝ}
    (hN : SatisfiesWeightedNashInequality μ ℰ 𝒟₂ V ν C_N) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    SatisfiesWeightedNashInequality μ ℰ 𝒟₁ V ν C_N := fun f hf ↦ hN f (hsub hf)

/-- Monotonicity of `ProbabilityTheory.SatisfiesWeightedNashInequality` under
$0 \le V_1 \le V_2$. -/
theorem SatisfiesWeightedNashInequality.mono_weight {V₁ V₂ : E → ℝ} {ν C_N : ℝ}
    (hN : SatisfiesWeightedNashInequality μ ℰ 𝒟 V₁ ν C_N) (hν : 0 < ν) (hCN : 0 ≤ C_N)
    (hℰ : ∀ f ∈ 𝒟, 0 ≤ ℰ f f) (hV₁ : ∀ x, 0 ≤ V₁ x) (hV : ∀ x, V₁ x ≤ V₂ x)
    (hint₁ : ∀ f ∈ 𝒟, Integrable (fun x ↦ |f x| * V₁ x) μ)
    (hint₂ : ∀ f ∈ 𝒟, Integrable (fun x ↦ |f x| * V₂ x) μ) :
    SatisfiesWeightedNashInequality μ ℰ 𝒟 V₂ ν C_N :=
  fun f hf ↦ (hN f hf).trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV₁ x))
      (integral_mono (hint₁ f hf) (hint₂ f hf) fun x ↦
        mul_le_mul_of_nonneg_left (hV x) (abs_nonneg _))
      (by positivity)) (mul_nonneg hCN (hℰ f hf))

/-- With unit weight $V \equiv 1$, `SatisfiesWeightedNashInequality` reduces to
`SatisfiesNashInequality`. -/
theorem satisfiesWeightedNashInequality_one_iff {ν C_N : ℝ} :
    SatisfiesWeightedNashInequality μ ℰ 𝒟 (fun _ ↦ 1) ν C_N ↔
      SatisfiesNashInequality μ ℰ 𝒟 ν C_N := by
  simp only [satisfiesWeightedNashInequality_iff, satisfiesNashInequality_iff, mul_one]

/-- General Bakry–Bolley–Gentil–Maheux weighted Nash inequality with weight $V$ and rate $\Psi$. -/
def SatisfiesGeneralWeightedNash (μ : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (𝒟 : Set (E → ℝ)) (V : E → ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ → Integrable (fun x ↦ |f x| * V x) μ → 0 < ∫ x, |f x| * V x ∂μ →
    Ψ ((∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| * V x ∂μ) ^ 2) ≤ ℰ f f / (∫ x, |f x| * V x ∂μ) ^ 2

lemma satisfiesGeneralWeightedNash_def (μ : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (𝒟 : Set (E → ℝ)) (V : E → ℝ) (Ψ : ℝ → ℝ) : SatisfiesGeneralWeightedNash μ ℰ 𝒟 V Ψ =
      (∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ → Integrable (fun x ↦ |f x| * V x) μ → 0 < ∫ x, |f x| * V x ∂μ →
        Ψ ((∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| * V x ∂μ) ^ 2) ≤
          ℰ f f / (∫ x, |f x| * V x ∂μ) ^ 2) := rfl

@[simp, grind =] lemma satisfiesGeneralWeightedNash_iff {Ψ : ℝ → ℝ} :
    SatisfiesGeneralWeightedNash μ ℰ 𝒟 V Ψ ↔ ∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ →
      Integrable (fun x ↦ |f x| * V x) μ → 0 < ∫ x, |f x| * V x ∂μ →
      Ψ ((∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| * V x ∂μ) ^ 2) ≤
        ℰ f f / (∫ x, |f x| * V x ∂μ) ^ 2 := Iff.rfl

lemma SatisfiesGeneralWeightedNash.apply {Ψ : ℝ → ℝ} (hG : SatisfiesGeneralWeightedNash μ ℰ 𝒟 V Ψ)
    {f : E → ℝ} (hf : f ∈ 𝒟) (h2 : 0 < ∫ x, f x ^ 2 ∂μ) (hint : Integrable (fun x ↦ |f x| * V x) μ)
    (h1 : 0 < ∫ x, |f x| * V x ∂μ) :
    Ψ ((∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| * V x ∂μ) ^ 2) ≤ ℰ f f / (∫ x, |f x| * V x ∂μ) ^ 2 :=
  hG f hf h2 hint h1

/-- Anti-monotonicity of `ProbabilityTheory.SatisfiesGeneralWeightedNash` in $\mathcal{D}$. -/
theorem SatisfiesGeneralWeightedNash.anti_set {𝒟₁ 𝒟₂ : Set (E → ℝ)} {Ψ : ℝ → ℝ}
    (hG : SatisfiesGeneralWeightedNash μ ℰ 𝒟₂ V Ψ) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    SatisfiesGeneralWeightedNash μ ℰ 𝒟₁ V Ψ := fun f hf ↦ hG f (hsub hf)

/-- Power-law weighted Nash ($C_{\mathrm{N}} > 0$) implies general weighted Nash with
$\Psi(r) = C_{\mathrm{N}}^{-1} r^{1 + 2 / \nu}$. -/
theorem satisfiesGeneralWeightedNash_of_weightedNash {ν C_N : ℝ} (hCN : 0 < C_N)
    (hN : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N) :
    SatisfiesGeneralWeightedNash μ ℰ 𝒟 V (fun r ↦ C_N⁻¹ * r ^ (1 + 2 / ν)) := by
  intro f hf hI2 _ hI1; let I₂ := ∫ x, f x ^ 2 ∂μ; let I₁ := ∫ x, |f x| * V x ∂μ
  have hI1_sq_pos : 0 < I₁ ^ 2 := sq_pos_of_pos hI1
  have hpow : (I₁ ^ 2) ^ (1 + 2 / ν) = I₁ ^ 2 * I₁ ^ (4 / ν) := by
    rw [← Real.rpow_natCast I₁ 2, ← Real.rpow_mul hI1.le, ← Real.rpow_add hI1]
    congr 1; push_cast; ring
  change C_N⁻¹ * (I₂ / I₁ ^ 2) ^ (1 + 2 / ν) ≤ ℰ f f / I₁ ^ 2
  rw [Real.div_rpow hI2.le hI1_sq_pos.le, hpow, inv_mul_eq_div, div_div,
    div_le_div_iff₀ (mul_pos (mul_pos hI1_sq_pos (Real.rpow_pos_of_pos hI1 _)) hCN) hI1_sq_pos]
  nlinarith [hN f hf]
end WeightedNashDefs

section BBGMForwardAndConverse
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
  {𝒟 : Set (E → ℝ)} {P : ℝ → (E → ℝ) → E → ℝ} {V : E → ℝ}

/-- Forward BBGM $L^1(V\,\mathrm{d}\mu) \to L^2(\mu)$ decay from a power-law weighted Nash
inequality, weighted $L^1$ control on $(0, t]$, and $L^2$ energy dissipation. -/
theorem integral_sq_semigroup_le_of_weightedNash {ν C_N C₀ t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N)
    (hC₀ : 0 < C₀) (ht : 0 < t) (hV_pos : ∀ x, 0 < V x)
    (hNash : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N)
    (hpres : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * V x) μ)
    (hwl1_bd : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, ∫ x, |P s g x| * V x ∂μ ≤ C₀ * ∫ x, |g x| * V x ∂μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ x, P s g x ^ 2 ∂μ) (Icc 0 t))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 t,
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r g x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    {f : E → ℝ} (hf : f ∈ 𝒟) :
    ∫ x, P t f x ^ 2 ∂μ ≤ nashL1ToL2Factor ν C_N t ^ 2 * C₀ ^ 2 * (∫ x, |f x| * V x ∂μ) ^ 2 := by
  let I₁ : ℝ := ∫ x, |f x| * V x ∂μ
  rcases eq_or_lt_of_le (integral_nonneg (μ := μ) fun x ↦ mul_nonneg (abs_nonneg (f x))
    (hV_pos x).le) with hI₁0 | hI₁_pos
  · have hPtf0 := le_antisymm ((hwl1_bd t ⟨ht, le_rfl⟩ f hf).trans_eq (by rw [← hI₁0, mul_zero]))
      (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV_pos x).le)
    rw [integral_sq_eq_zero_of_integral_abs_mul_eq_zero hV_pos
      (hwl1_int _ (hpres t ⟨ht, le_rfl⟩ f hf)) hPtf0, ← hI₁0]; simp
  · let ψ : ℝ → ℝ := fun s ↦ ∫ x, P s f x ^ 2 ∂μ; let W : ℝ := C₀ * I₁
    have hW_pos : 0 < W := mul_pos hC₀ hI₁_pos
    let θ : ℝ := 2 / ν; let κ : ℝ := 2 / (C_N * W ^ (4 / ν))
    have hW_rpow_pos : 0 < W ^ (4 / ν) := Real.rpow_pos_of_pos hW_pos _
    have hψ_deriv : ∀ s ∈ Ioo 0 t, 0 < ψ s → ∃ d, HasDerivAt ψ d s ∧ d ≤ -κ * ψ s ^ (1 + θ) := by
      intro s hs hψs; obtain ⟨d, hd, hd_le⟩ := hdiss f hf s hs; refine ⟨d, hd, hd_le.trans ?_⟩
      have hPsf_nn : 0 ≤ ∫ x, |P s f x| * V x ∂μ :=
        integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV_pos x).le
      have hPsf_rpow : (∫ x, |P s f x| * V x ∂μ) ^ (4 / ν) ≤ W ^ (4 / ν) :=
        Real.rpow_le_rpow hPsf_nn (hwl1_bd s ⟨hs.1, hs.2.le⟩ f hf) (by positivity)
      have hN_s := hNash (P s f) (hpres s ⟨hs.1, hs.2.le⟩ f hf)
      have hℰ_pos : 0 < C_N * ℰ (P s f) (P s f) := by
        by_contra hnp; push Not at hnp
        linarith [mul_nonpos_of_nonpos_of_nonneg hnp (Real.rpow_nonneg hPsf_nn (4 / ν)),
          Real.rpow_pos_of_pos hψs (1 + 2 / ν)]
      have hdiv : ψ s ^ (1 + θ) / (C_N * W ^ (4 / ν)) ≤ ℰ (P s f) (P s f) :=
        (div_le_iff₀ (mul_pos hCN hW_rpow_pos)).mpr
          (by linarith [hN_s.trans (mul_le_mul_of_nonneg_left hPsf_rpow hℰ_pos.le)])
      dsimp only [κ]; linarith [show 2 * (ψ s ^ (1 + θ) / (C_N * W ^ (4 / ν))) =
        (2 / (C_N * W ^ (4 / ν))) * ψ s ^ (1 + θ) by ring]
    have hode := power_ode_decay_le (show 0 < θ by positivity)
      (div_pos two_pos (mul_pos hCN hW_rpow_pos)) (hcont f hf)
      (fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hψ_deriv ht le_rfl
    change ψ t ≤ nashL1ToL2Factor ν C_N t ^ 2 * C₀ ^ 2 * I₁ ^ 2
    refine hode.trans_eq ?_; have h4t_pos : 0 < 4 * t / (ν * C_N) := by positivity
    rw [show -1 / θ = -(ν / 2) by dsimp only [θ]; field_simp [hν.ne'],
      show θ * κ * t = (4 * t / (ν * C_N)) * W ^ (-(4 / ν)) by
        dsimp only [θ, κ]; rw [Real.rpow_neg hW_pos.le]
        field_simp [hν.ne', hCN.ne', hW_rpow_pos.ne']; ring,
      Real.mul_rpow h4t_pos.le (Real.rpow_nonneg hW_pos.le _), ← Real.rpow_mul hW_pos.le,
      show -(4 / ν) * -(ν / 2) = ((2 : ℕ) : ℝ) by push_cast; field_simp [hν.ne']; ring,
      Real.rpow_natCast, Real.rpow_neg h4t_pos.le, ← Real.inv_rpow h4t_pos.le, inv_div,
      nashL1ToL2Factor_apply, ← Real.rpow_natCast (x := (ν * C_N / (4 * t)) ^ (ν / 4)),
      ← Real.rpow_mul (by positivity), show (ν / 4) * ((2 : ℕ) : ℝ) = ν / 2 by push_cast; ring]
    dsimp only [W]; ring

/-- Forward BBGM $L^1(V\,\mathrm{d}\mu) \to L^2(\mu)$ decay from `IsLyapunovFunction`. -/
theorem integral_sq_semigroup_le_of_weightedNash_and_lyapunov {ν C_N C₀ t : ℝ} (hν : 0 < ν)
    (hCN : 0 < C_N) (ht : 0 < t) (hlyap : IsLyapunovFunction P V C₀)
    (hNash : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N)
    (hpres : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hpos : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, ∀ x, |P s g x| ≤ P s (fun y ↦ |g y|) x)
    (hsymm : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, ∫ x, P s (fun y ↦ |g y|) x * V x ∂μ = ∫ x, |g x| * P s V x ∂μ)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * V x) μ)
    (hint2 : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, Integrable (fun x ↦ P s (fun y ↦ |g y|) x * V x) μ)
    (hint3 : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * P s V x) μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ x, P s g x ^ 2 ∂μ) (Icc 0 t))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 t,
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r g x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    {f : E → ℝ} (hf : f ∈ 𝒟) :
    ∫ x, P t f x ^ 2 ∂μ ≤ nashL1ToL2Factor ν C_N t ^ 2 * C₀ ^ 2 * (∫ x, |f x| * V x ∂μ) ^ 2 :=
  integral_sq_semigroup_le_of_weightedNash hν hCN hlyap.pos_const ht hlyap.pos hNash hpres hwl1_int
    (fun s hs g hg ↦ integral_abs_mul_le_of_lyapunov (fun x ↦ (hlyap.pos x).le) (hpos s hs g hg)
      (hsymm s hs g hg) (hlyap.apply hs.1) (hwl1_int _ (hpres s hs g hg))
      (hint2 s hs g hg) (hint3 s hs g hg) (hwl1_int g hg)) hcont hdiss hf

/-- Forward BBGM $L^1(V) \to L^2$ decay under $P_s V \le e^{c s} V$ ($c \ge 0$). -/
theorem integral_sq_semigroup_le_of_weightedNash_exp {ν C_N c t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N)
    (hc : 0 ≤ c) (ht : 0 < t) (hV_pos : ∀ x, 0 < V x)
    (hNash : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N)
    (hlyap : ∀ s ∈ Ioc 0 t, ∀ x, P s V x ≤ Real.exp (c * s) * V x)
    (hpres : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hpos : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, ∀ x, |P s g x| ≤ P s (fun y ↦ |g y|) x)
    (hsymm : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, ∫ x, P s (fun y ↦ |g y|) x * V x ∂μ = ∫ x, |g x| * P s V x ∂μ)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * V x) μ)
    (hint2 : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, Integrable (fun x ↦ P s (fun y ↦ |g y|) x * V x) μ)
    (hint3 : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * P s V x) μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ x, P s g x ^ 2 ∂μ) (Icc 0 t))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 t,
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r g x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    {f : E → ℝ} (hf : f ∈ 𝒟) :
    ∫ x, P t f x ^ 2 ∂μ ≤
      nashL1ToL2Factor ν C_N t ^ 2 * Real.exp (2 * c * t) * (∫ x, |f x| * V x ∂μ) ^ 2 := by
  have h := integral_sq_semigroup_le_of_weightedNash hν hCN (Real.exp_pos (c * t)) ht hV_pos hNash
    hpres hwl1_int (fun s hs g hg ↦ integral_abs_mul_le_of_lyapunov (fun x ↦ (hV_pos x).le)
      (hpos s hs g hg) (hsymm s hs g hg) (le_exp_mul_of_exp_lyapunov_on hc hV_pos hlyap hs)
      (hwl1_int _ (hpres s hs g hg)) (hint2 s hs g hg) (hint3 s hs g hg)
      (hwl1_int g hg)) hcont hdiss hf
  rwa [show Real.exp (c * t) ^ 2 = Real.exp (2 * c * t) by
    rw [sq, ← Real.exp_add]; congr 1; ring] at h

/-- Bilinear weighted $L^1(V\,\mathrm{d}\mu)$ bound from half-time $L^1(V) \to L^2$ decay. -/
theorem abs_integral_mul_le_of_weightedL1_to_L2 {A s : ℝ} {f g : E → ℝ} (hA : 0 ≤ A)
    (hV : ∀ x, 0 ≤ V x) (hsemi : P (2 * s) f = P s (P s f))
    (hsymm : ∫ x, P s (P s f) x * g x ∂μ = ∫ x, P s f x * P s g x ∂μ)
    (hf2 : Integrable (fun x ↦ P s f x ^ 2) μ) (hg2 : Integrable (fun x ↦ P s g x ^ 2) μ)
    (hf_bd : ∫ x, P s f x ^ 2 ∂μ ≤ A ^ 2 * (∫ x, |f x| * V x ∂μ) ^ 2)
    (hg_bd : ∫ x, P s g x ^ 2 ∂μ ≤ A ^ 2 * (∫ x, |g x| * V x ∂μ) ^ 2) :
    |∫ x, P (2 * s) f x * g x ∂μ| ≤ A ^ 2 * (∫ x, |f x| * V x ∂μ) * (∫ x, |g x| * V x ∂μ) := by
  have hsqrt : ∀ {u : E → ℝ}, ∫ x, P s u x ^ 2 ∂μ ≤ A ^ 2 * (∫ x, |u x| * V x ∂μ) ^ 2 →
      Real.sqrt (∫ x, P s u x ^ 2 ∂μ) ≤ A * ∫ x, |u x| * V x ∂μ := fun {u} hbd ↦ by
    rw [← mul_pow] at hbd; exact (Real.sqrt_le_sqrt hbd).trans_eq <| Real.sqrt_sq <|
      mul_nonneg hA (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV x))
  rw [hsemi, hsymm]; exact (abs_integral_mul_le_sqrt_mul_sqrt hf2 hg2).trans <|
    (mul_le_mul (hsqrt hf_bd) (hsqrt hg_bd) (Real.sqrt_nonneg _)
      (mul_nonneg hA (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV x)))).trans_eq (by ring)

private lemma sqrt_kernel_l2_le_of_duality {p : ℝ → E → E → ℝ} {A s : ℝ} {x : E} (hA : 0 ≤ A)
    (hV : ∀ z, 0 ≤ V z)
    (hl1_to_l2 : ∀ f ∈ 𝒟, ∫ z, P s f z ^ 2 ∂μ ≤ A ^ 2 * (∫ z, |f z| * V z ∂μ) ^ 2)
    (hp_l2 : Integrable (fun z ↦ p s x z ^ 2) μ) (hrep : P s (p s x) x = ∫ z, p s x z ^ 2 ∂μ)
    (happrox : ∃ f : ℕ → E → ℝ, (∀ n, f n ∈ 𝒟) ∧ (∀ n, Integrable (fun z ↦ P s (f n) z ^ 2) μ) ∧
      (∀ n, (∫ z, f n z * P s (p s x) z ∂μ) = ∫ z, P s (f n) z * p s x z ∂μ) ∧
      Tendsto (fun n ↦ ∫ z, f n z * P s (p s x) z ∂μ) atTop (𝓝 (P s (p s x) x)) ∧
      Tendsto (fun n ↦ ∫ z, |f n z| * V z ∂μ) atTop (𝓝 (V x))) :
    Real.sqrt (∫ z, p s x z ^ 2 ∂μ) ≤ A * V x := by
  obtain ⟨f, hf_mem, hf_l2, hf_symm, hf_lim1, hf_lim2⟩ := happrox
  have hle_n : ∀ n, ∫ z, f n z * P s (p s x) z ∂μ ≤
      A * (∫ z, |f n z| * V z ∂μ) * Real.sqrt (∫ z, p s x z ^ 2 ∂μ) := fun n ↦ by
    have hbd := hl1_to_l2 (f n) (hf_mem n); rw [← mul_pow] at hbd; rw [hf_symm n]
    exact (le_abs_self _).trans <| (abs_integral_mul_le_sqrt_mul_sqrt (hf_l2 n) hp_l2).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hbd).trans_eq <| Real.sqrt_sq <|
        mul_nonneg hA (integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (hV z)))
        (Real.sqrt_nonneg _))
  have hdual : ∫ z, p s x z ^ 2 ∂μ ≤ A * V x * Real.sqrt (∫ z, p s x z ^ 2 ∂μ) := by
    conv_lhs => rw [← hrep]
    exact le_of_tendsto_of_tendsto' hf_lim1 ((hf_lim2.const_mul A).mul_const _) hle_n
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ z, p s x z ^ 2 ∂μ)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hA (hV x)
  · exact le_of_mul_le_mul_right
      (by rwa [Real.mul_self_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]) hpos

/-- Pointwise weighted heat kernel bound $p(2 s, x, y) \le A^2 V(x) V(y)$ via half-time duality. -/
theorem heatKernel_le_of_semigroup_weightedL1_to_L2 {p : ℝ → E → E → ℝ} {A s : ℝ} {x y : E}
    (hA : 0 ≤ A) (hV : ∀ z, 0 ≤ V z)
    (hl1_to_l2 : ∀ f ∈ 𝒟, ∫ z, P s f z ^ 2 ∂μ ≤ A ^ 2 * (∫ z, |f z| * V z ∂μ) ^ 2)
    (hck : p (2 * s) x y = ∫ z, p s x z * p s y z ∂μ)
    (hl2 : ∀ u, u = x ∨ u = y → Integrable (fun z ↦ p s u z ^ 2) μ)
    (hrep : ∀ u, u = x ∨ u = y → P s (p s u) u = ∫ z, p s u z ^ 2 ∂μ)
    (happrox : ∀ u, u = x ∨ u = y → ∃ f : ℕ → E → ℝ, (∀ n, f n ∈ 𝒟) ∧
      (∀ n, Integrable (fun z ↦ P s (f n) z ^ 2) μ) ∧
      (∀ n, (∫ z, f n z * P s (p s u) z ∂μ) = ∫ z, P s (f n) z * p s u z ∂μ) ∧
      Tendsto (fun n ↦ ∫ z, f n z * P s (p s u) z ∂μ) atTop (𝓝 (P s (p s u) u)) ∧
      Tendsto (fun n ↦ ∫ z, |f n z| * V z ∂μ) atTop (𝓝 (V u))) :
    p (2 * s) x y ≤ A ^ 2 * V x * V y := by
  have hx := sqrt_kernel_l2_le_of_duality hA hV hl1_to_l2 (hl2 x (Or.inl rfl))
    (hrep x (Or.inl rfl)) (happrox x (Or.inl rfl))
  have hy := sqrt_kernel_l2_le_of_duality hA hV hl1_to_l2 (hl2 y (Or.inr rfl))
    (hrep y (Or.inr rfl)) (happrox y (Or.inr rfl))
  rw [hck]; exact ((le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (hl2 x (Or.inl rfl))
    (hl2 y (Or.inr rfl)))).trans <|
    (mul_le_mul hx hy (Real.sqrt_nonneg _) (mul_nonneg hA (hV x))).trans_eq (by ring)

private lemma sq_nashL1ToL2Factor_half_eq {ν C_N t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t) :
    nashL1ToL2Factor ν C_N (t / 2) ^ 2 = (ν * C_N / 2) ^ (ν / 2) * t ^ (-ν / 2) := by
  rw [sq_nashL1ToL2Factor_half hν hCN ht, nashUltracontractiveFactor_apply,
    show ν * C_N / (2 * t) = (ν * C_N / 2) * t⁻¹ by field_simp [ht.ne'],
    Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le, show -(ν / 2) = -ν / 2 by ring]

/-- Chained power-law forward BBGM heat kernel bound:
$p(t, x, y) \le (\nu C_{\mathrm{N}} / 2)^{\nu / 2} C_0^2 t^{-\nu / 2} V(x) V(y)$. -/
theorem heatKernel_le_of_weightedNash_and_lyapunov {p : ℝ → E → E → ℝ} {ν C_N C₀ t : ℝ} {x y : E}
    (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t) (hlyap : IsLyapunovFunction P V C₀)
    (hNash : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N)
    (hpres : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hpos : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, ∀ z, |P s g z| ≤ P s (fun u ↦ |g u|) z)
    (hsymm : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟,
      ∫ z, P s (fun u ↦ |g u|) z * V z ∂μ = ∫ z, |g z| * P s V z ∂μ)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun z ↦ |g z| * V z) μ)
    (hint2 : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, Integrable (fun z ↦ P s (fun u ↦ |g u|) z * V z) μ)
    (hint3 : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, Integrable (fun z ↦ |g z| * P s V z) μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ z, P s g z ^ 2 ∂μ) (Icc 0 (t / 2)))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 (t / 2),
      ∃ d, HasDerivAt (fun r ↦ ∫ z, P r g z ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    (hck : p t x y = ∫ z, p (t / 2) x z * p (t / 2) y z ∂μ)
    (hl2 : ∀ u, u = x ∨ u = y → Integrable (fun z ↦ p (t / 2) u z ^ 2) μ)
    (hrep : ∀ u, u = x ∨ u = y → P (t / 2) (p (t / 2) u) u = ∫ z, p (t / 2) u z ^ 2 ∂μ)
    (happrox : ∀ u, u = x ∨ u = y → ∃ f : ℕ → E → ℝ, (∀ n, f n ∈ 𝒟) ∧
      (∀ n, Integrable (fun z ↦ P (t / 2) (f n) z ^ 2) μ) ∧
      (∀ n, (∫ z, f n z * P (t / 2) (p (t / 2) u) z ∂μ) =
        ∫ z, P (t / 2) (f n) z * p (t / 2) u z ∂μ) ∧
      Tendsto (fun n ↦ ∫ z, f n z * P (t / 2) (p (t / 2) u) z ∂μ)
        atTop (𝓝 (P (t / 2) (p (t / 2) u) u)) ∧
      Tendsto (fun n ↦ ∫ z, |f n z| * V z ∂μ) atTop (𝓝 (V u))) :
    p t x y ≤ (ν * C_N / 2) ^ (ν / 2) * C₀ ^ 2 * t ^ (-ν / 2) * V x * V y := by
  have hker := heatKernel_le_of_semigroup_weightedL1_to_L2
    (mul_nonneg (nashL1ToL2Factor_nonneg hν.le hCN.le (half_pos ht).le) hlyap.pos_const.le)
    (fun z ↦ (hlyap.pos z).le)
    (fun f hf ↦ by
      have h := integral_sq_semigroup_le_of_weightedNash_and_lyapunov hν hCN (half_pos ht) hlyap
        hNash hpres hpos hsymm hwl1_int hint2 hint3 hcont hdiss hf
      rwa [← mul_pow] at h)
    (by rwa [mul_div_cancel₀ _ two_ne_zero]) hl2 hrep happrox
  rw [mul_div_cancel₀ _ two_ne_zero] at hker
  exact hker.trans_eq (by rw [mul_pow, sq_nashL1ToL2Factor_half_eq hν hCN ht]; ring)

/-- Power-law forward BBGM heat kernel bound under $P_s V \le e^{c s} V$ ($c \ge 0$)
on $(0, t/2]$. -/
theorem heatKernel_le_of_weightedNash_exp {p : ℝ → E → E → ℝ} {ν C_N c t : ℝ} {x y : E}
    (hν : 0 < ν) (hCN : 0 < C_N) (hc : 0 ≤ c) (ht : 0 < t) (hV_pos : ∀ z, 0 < V z)
    (hNash : SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν C_N)
    (hlyap : ∀ s ∈ Ioc 0 (t / 2), ∀ z, P s V z ≤ Real.exp (c * s) * V z)
    (hpres : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hpos : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, ∀ z, |P s g z| ≤ P s (fun u ↦ |g u|) z)
    (hsymm : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟,
      ∫ z, P s (fun u ↦ |g u|) z * V z ∂μ = ∫ z, |g z| * P s V z ∂μ)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun z ↦ |g z| * V z) μ)
    (hint2 : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, Integrable (fun z ↦ P s (fun u ↦ |g u|) z * V z) μ)
    (hint3 : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, Integrable (fun z ↦ |g z| * P s V z) μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ z, P s g z ^ 2 ∂μ) (Icc 0 (t / 2)))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 (t / 2),
      ∃ d, HasDerivAt (fun r ↦ ∫ z, P r g z ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    (hck : p t x y = ∫ z, p (t / 2) x z * p (t / 2) y z ∂μ)
    (hl2 : ∀ u, u = x ∨ u = y → Integrable (fun z ↦ p (t / 2) u z ^ 2) μ)
    (hrep : ∀ u, u = x ∨ u = y → P (t / 2) (p (t / 2) u) u = ∫ z, p (t / 2) u z ^ 2 ∂μ)
    (happrox : ∀ u, u = x ∨ u = y → ∃ f : ℕ → E → ℝ, (∀ n, f n ∈ 𝒟) ∧
      (∀ n, Integrable (fun z ↦ P (t / 2) (f n) z ^ 2) μ) ∧
      (∀ n, (∫ z, f n z * P (t / 2) (p (t / 2) u) z ∂μ) =
        ∫ z, P (t / 2) (f n) z * p (t / 2) u z ∂μ) ∧
      Tendsto (fun n ↦ ∫ z, f n z * P (t / 2) (p (t / 2) u) z ∂μ)
        atTop (𝓝 (P (t / 2) (p (t / 2) u) u)) ∧
      Tendsto (fun n ↦ ∫ z, |f n z| * V z ∂μ) atTop (𝓝 (V u))) :
    p t x y ≤ (ν * C_N / 2) ^ (ν / 2) * Real.exp (c * t) * t ^ (-ν / 2) * V x * V y := by
  have hexp_sq : Real.exp (c * t / 2) ^ 2 = Real.exp (c * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hker := heatKernel_le_of_semigroup_weightedL1_to_L2
    (mul_nonneg (nashL1ToL2Factor_nonneg hν.le hCN.le (half_pos ht).le) (Real.exp_pos _).le)
    (fun z ↦ (hV_pos z).le)
    (fun f hf ↦ by
      have h := integral_sq_semigroup_le_of_weightedNash_exp hν hCN hc (half_pos ht) hV_pos hNash
        hlyap hpres hpos hsymm hwl1_int hint2 hint3 hcont hdiss hf
      rwa [show 2 * c * (t / 2) = c * t by ring, ← hexp_sq, ← mul_pow] at h)
    (by rwa [mul_div_cancel₀ _ two_ne_zero]) hl2 hrep happrox
  rw [mul_div_cancel₀ _ two_ne_zero] at hker
  exact hker.trans_eq (by rw [mul_pow, sq_nashL1ToL2Factor_half_eq hν hCN ht, hexp_sq]; ring)

private lemma weightedNash_opt_aux {ν M I₂ I₁ E_u : ℝ} (hν : 0 < ν) (hM : 0 < M)
    (hI₂_nn : 0 ≤ I₂) (hI₁_nn : 0 ≤ I₁) (hEu_nn : 0 ≤ E_u)
    (hsum : ∀ t, 0 < t → I₂ ≤ t * E_u + M * I₁ ^ 2 * t ^ (-ν / 2)) :
    I₂ ^ (1 + 2 / ν) ≤ converseNashConst ν M * E_u * I₁ ^ (4 / ν) := by
  rcases eq_or_lt_of_le hI₂_nn with hI₂0 | hI₂_pos
  · rw [← hI₂0, Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg (converseNashConst_pos hν hM).le hEu_nn)
      (Real.rpow_nonneg hI₁_nn _)
  · rcases eq_or_lt_of_le hI₁_nn with hI₁0 | hI₁_pos
    · exfalso; let t₀ : ℝ := I₂ / (2 * (E_u + 1))
      have hb := hsum t₀ (div_pos hI₂_pos (by positivity))
      rw [← hI₁0, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] at hb
      have : t₀ * E_u < I₂ := by
        dsimp only [t₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    · let c : ℝ := I₁ ^ 2 / I₂; have hc_pos : 0 < c := by positivity
      let μ₀ : Measure Unit := ENNReal.ofReal c • Measure.dirac ()
      let u₀ : Unit → ℝ := fun _ ↦ I₂ / I₁
      let P₀ : ℝ → (Unit → ℝ) → Unit → ℝ := fun t _ _ ↦ (I₂ - t * E_u) / I₁
      have hint_eq : ∀ g : Unit → ℝ, ∫ x, g x ∂μ₀ = c * g () := fun g ↦ by
        simp [μ₀, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le]
      have hu2 : ∫ x, u₀ x ^ 2 ∂μ₀ = I₂ := by
        rw [hint_eq]; dsimp only [c, u₀]; field_simp [hI₁_pos.ne', hI₂_pos.ne']
      have hu1 : ∫ x, |u₀ x| ∂μ₀ = I₁ := by
        rw [hint_eq, abs_of_pos (div_pos hI₂_pos hI₁_pos)]; dsimp only [c, u₀]
        field_simp [hI₁_pos.ne', hI₂_pos.ne']
      have hPu : ∀ t, ∫ x, u₀ x * P₀ t u₀ x ∂μ₀ = I₂ - t * E_u := fun t ↦ by
        rw [hint_eq]; dsimp only [c, u₀, P₀]; field_simp [hI₁_pos.ne', hI₂_pos.ne']
      have hN := satisfiesNashInequality_of_ultracontractive (μ := μ₀) (ℰ := fun _ _ ↦ E_u)
        (C_set := {u₀}) (P := P₀) hν hM (fun _ _ ↦ hEu_nn)
        (fun u hu t ht ↦ by rw [Set.mem_singleton_iff.mp hu, hPu, hu1]; linarith [hsum t ht])
        (fun u hu t _ ↦ by rw [Set.mem_singleton_iff.mp hu, hu2, hPu]; linarith)
      have hres := hN u₀ (Set.mem_singleton u₀); rwa [hu2, hu1] at hres

/-- Power-law converse BBGM weighted Nash from $L^1(V\,\mathrm{d}\mu) \to L^2(\mu)$ decay. -/
theorem weightedNash_of_semigroup_weightedL1_to_L2 {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M)
    (hV : ∀ x, 0 ≤ V x) (hℰ : ∀ f ∈ 𝒟, 0 ≤ ℰ f f)
    (hdecay : ∀ f ∈ 𝒟, ∀ t, 0 < t →
      ∫ x, P t f x ^ 2 ∂μ ≤ M * t ^ (-ν / 2) * (∫ x, |f x| * V x ∂μ) ^ 2)
    (henergy : ∀ f ∈ 𝒟, ∀ t, 0 < t → (∫ x, f x ^ 2 ∂μ) - (∫ x, P t f x ^ 2 ∂μ) ≤ 2 * t * ℰ f f) :
    SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν (2 * converseNashConst ν M) := by
  intro f hf
  have hsum : ∀ s, 0 < s → ∫ x, f x ^ 2 ∂μ ≤
      s * ℰ f f + (M * 2 ^ (ν / 2)) * (∫ x, |f x| * V x ∂μ) ^ 2 * s ^ (-ν / 2) := fun s hs ↦ by
    have hd := hdecay f hf (s / 2) (half_pos hs)
    rw [show (s / 2) ^ (-ν / 2) = 2 ^ (ν / 2) * s ^ (-ν / 2) by
      rw [Real.div_rpow hs.le zero_le_two, show (-ν / 2 : ℝ) = -(ν / 2) by ring,
        Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]] at hd
    linarith [henergy f hf (s / 2) (half_pos hs)]
  refine (weightedNash_opt_aux hν (mul_pos hM (Real.rpow_pos_of_pos two_pos _))
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV x)) (hℰ f hf) hsum).trans_eq ?_
  rw [converseNashConst_apply, converseNashConst_apply,
    Real.mul_rpow hM.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
    show ν / 2 * (2 / ν) = 1 by field_simp [hν.ne'], Real.rpow_one]; ring

/-- Power-law converse BBGM weighted Nash from $|p(t, x, y)| \le M t^{-\nu / 2} V(x) V(y)$. -/
theorem weightedNash_of_heatKernel_upperBound {p : ℝ → E → E → ℝ} {ν M : ℝ} (hν : 0 < ν)
    (hM : 0 < M) (hV : ∀ x, 0 ≤ V x) (hℰ : ∀ f ∈ 𝒟, 0 ≤ ℰ f f)
    (hrep : ∀ t, 0 < t → ∀ f ∈ 𝒟, ∀ x, P t f x = ∫ y, p t x y * f y ∂μ)
    (hsq : ∀ t, 0 < t → ∀ f ∈ 𝒟, ∫ x, P t f x ^ 2 ∂μ = ∫ x, f x * P (2 * t) f x ∂μ)
    (hker : ∀ t, 0 < t → ∀ x y, |p t x y| ≤ M * t ^ (-ν / 2) * V x * V y)
    (hint_y : ∀ t, 0 < t → ∀ f ∈ 𝒟, ∀ x, Integrable (fun y ↦ p t x y * f y) μ)
    (hint_fV : ∀ f ∈ 𝒟, Integrable (fun x ↦ |f x| * V x) μ)
    (hint_x : ∀ t, 0 < t → ∀ f ∈ 𝒟, Integrable (fun x ↦ f x * P t f x) μ)
    (henergy : ∀ f ∈ 𝒟, ∀ t, 0 < t → (∫ x, f x ^ 2 ∂μ) - (∫ x, P t f x ^ 2 ∂μ) ≤ 2 * t * ℰ f f) :
    SatisfiesWeightedNashInequality μ ℰ 𝒟 V ν (converseNashConst ν M) := by
  intro f hf; refine weightedNash_opt_aux hν hM (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV x)) (hℰ f hf) fun s hs ↦ ?_
  have hq := integral_mul_semigroup_le_of_kernel_bound (hrep s hs f hf) (hker s hs)
    (hint_y s hs f hf) (hint_fV f hf) (hint_x s hs f hf)
  have he := henergy f hf (s / 2) (half_pos hs)
  rw [hsq (s / 2) (half_pos hs) f hf, mul_div_cancel₀ _ two_ne_zero] at he; linarith
end BBGMForwardAndConverse

section GeneralBBGM
noncomputable section

/-- Tail integral $\Psi(t) = \int_t^\infty \psi(r)^{-1}\,\mathrm{d}r$ in general BBGM bounds. -/
def bbgmTailIntegral (ψ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in Ioi t, (ψ r)⁻¹

lemma bbgmTailIntegral_def (ψ : ℝ → ℝ) : bbgmTailIntegral ψ = fun t ↦ ∫ r in Ioi t, (ψ r)⁻¹ := rfl

@[simp, grind =] lemma bbgmTailIntegral_apply (ψ : ℝ → ℝ) (t : ℝ) :
    bbgmTailIntegral ψ t = ∫ r in Ioi t, (ψ r)⁻¹ := rfl

/-- Nonnegativity of `ProbabilityTheory.bbgmTailIntegral` for $t \ge 0$ and $\psi > 0$. -/
theorem bbgmTailIntegral_nonneg {ψ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hψ : ∀ r > 0, 0 < ψ r) :
    0 ≤ bbgmTailIntegral ψ t :=
  setIntegral_nonneg measurableSet_Ioi fun r hr ↦ inv_nonneg.mpr (hψ r (ht.trans_lt hr)).le

private lemma bbgmTailIntegral_split {ψ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hint : ∀ u > 0, IntegrableOn (fun r ↦ (ψ r)⁻¹) (Ioi u) volume) :
    bbgmTailIntegral ψ a = (∫ r in a..b, (ψ r)⁻¹) + bbgmTailIntegral ψ b := by
  rw [bbgmTailIntegral_apply, bbgmTailIntegral_apply, (Ioc_union_Ioi_eq_Ioi hab).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint a ha).mono_set Ioc_subset_Ioi_self) (hint b (ha.trans_le hab)),
    intervalIntegral.integral_of_le hab]

/-- Strict antitonicity of `ProbabilityTheory.bbgmTailIntegral` on $(0, \infty)$. -/
theorem bbgmTailIntegral_strictAntiOn {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Ioi 0))
    (hψ : ∀ r > 0, 0 < ψ r) (hint : ∀ u > 0, IntegrableOn (fun r ↦ (ψ r)⁻¹) (Ioi u) volume) :
    StrictAntiOn (bbgmTailIntegral ψ) (Ioi 0) := by
  intro a ha b _ hab; rw [bbgmTailIntegral_split ha hab.le hint]
  have hinv_cont : ContinuousOn (fun r ↦ (ψ r)⁻¹) (Icc a b) :=
    (hcont.mono fun r (hr : r ∈ Icc a b) ↦ ha.trans_le hr.1).inv₀
      fun r hr ↦ (hψ r (ha.trans_le hr.1)).ne'
  linarith [intervalIntegral.integral_pos hab hinv_cont
    (fun r hr ↦ inv_nonneg.mpr (hψ r (ha.trans hr.1)).le)
    ⟨a, ⟨le_rfl, hab.le⟩, inv_pos.mpr (hψ a ha)⟩]

/-- Decay to $0$ of `ProbabilityTheory.bbgmTailIntegral` at $+\infty$. -/
theorem tendsto_bbgmTailIntegral_atTop {ψ : ℝ → ℝ}
    (hint : ∀ u > 0, IntegrableOn (fun r ↦ (ψ r)⁻¹) (Ioi u) volume) :
    Tendsto (bbgmTailIntegral ψ) atTop (𝓝 0) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 (hint 1 zero_lt_one) tendsto_id
  dsimp only [id] at hlim
  have hsub : Tendsto (fun t ↦
      (∫ r in Ioi (1 : ℝ), (ψ r)⁻¹) - ∫ r in (1 : ℝ)..t, (ψ r)⁻¹) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ r in Ioi (1 : ℝ), (ψ r)⁻¹)).sub hlim
  refine hsub.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  have hsp := bbgmTailIntegral_split zero_lt_one ht hint
  rw [bbgmTailIntegral_apply] at hsp; linarith

/-- Derivative of `ProbabilityTheory.bbgmTailIntegral` at $u > 0$: $\Psi'(u) = -\psi(u)^{-1}$. -/
theorem hasDerivAt_bbgmTailIntegral {ψ : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hcont : ContinuousOn ψ (Ioi 0)) (hψ : ∀ r > 0, 0 < ψ r)
    (hint : ∀ v > 0, IntegrableOn (fun r ↦ (ψ r)⁻¹) (Ioi v) volume) :
    HasDerivAt (bbgmTailIntegral ψ) (-(ψ u)⁻¹) u := by
  let a : ℝ := u / 2; have ha : 0 < a := half_pos hu; have hau : a < u := half_lt_self hu
  have hinv_cont : ContinuousOn (fun r ↦ (ψ r)⁻¹) (Ioi 0) := hcont.inv₀ fun r hr ↦ (hψ r hr).ne'
  have hderiv_int : HasDerivAt (fun x ↦ ∫ r in a..x, (ψ r)⁻¹) (ψ u)⁻¹ u :=
    intervalIntegral.integral_hasDerivAt_right
      ((hinv_cont.mono fun r hr ↦ by
        rw [uIcc_of_le hau.le] at hr; exact ha.trans_le hr.1).intervalIntegrable)
      (hinv_cont.stronglyMeasurableAtFilter isOpen_Ioi u hu)
      (hinv_cont.continuousAt (Ioi_mem_nhds hu))
  refine (hderiv_int.const_sub (bbgmTailIntegral ψ a)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hau) fun x hx ↦ ?_)
  dsimp only; linarith [bbgmTailIntegral_split ha (le_of_lt hx) hint]

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
  {𝒟 : Set (E → ℝ)} {P : ℝ → (E → ℝ) → E → ℝ} {V : E → ℝ}

/-- General-rate forward BBGM $L^1(V\,\mathrm{d}\mu) \to L^2(\mu)$ semigroup bound:
$\int (P_t f)^2\,\mathrm{d}\mu \le \Psi^{-1}(2 t)\,e^{2 c t}(\int |f| V\,\mathrm{d}\mu)^2$. -/
theorem integral_sq_semigroup_le_of_generalWeightedNash {ψ : ℝ → ℝ} {c t : ℝ}
    (ht : 0 < t) (hV_pos : ∀ x, 0 < V x) (hNash : SatisfiesGeneralWeightedNash μ ℰ 𝒟 V ψ)
    (hψ_cont : ContinuousOn ψ (Ioi 0)) (hψ_pos : ∀ r > 0, 0 < ψ r)
    (hψ_ratio : MonotoneOn (fun r ↦ ψ r / r) (Ioi 0))
    (hψ_int : ∀ u > 0, IntegrableOn (fun r ↦ (ψ r)⁻¹) (Ioi u) volume)
    (hpres : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * V x) μ)
    (hwl1_bd : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟,
      ∫ x, |P s g x| * V x ∂μ ≤ Real.exp (c * t) * ∫ x, |g x| * V x ∂μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ x, P s g x ^ 2 ∂μ) (Icc 0 t))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 t,
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r g x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    {f : E → ℝ} (hf : f ∈ 𝒟) :
    ∫ x, P t f x ^ 2 ∂μ ≤ genAntiInv (bbgmTailIntegral ψ) (2 * t) * Real.exp (2 * c * t) *
      (∫ x, |f x| * V x ∂μ) ^ 2 := by
  let I₁ : ℝ := ∫ x, |f x| * V x ∂μ
  rcases eq_or_lt_of_le (integral_nonneg (μ := μ) fun x ↦ mul_nonneg (abs_nonneg (f x))
    (hV_pos x).le) with hI₁0 | hI₁_pos
  · have hPtf0 := le_antisymm ((hwl1_bd t ⟨ht, le_rfl⟩ f hf).trans_eq (by rw [← hI₁0, mul_zero]))
      (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV_pos x).le)
    rw [integral_sq_eq_zero_of_integral_abs_mul_eq_zero hV_pos
      (hwl1_int _ (hpres t ⟨ht, le_rfl⟩ f hf)) hPtf0, ← hI₁0]; simp
  · let φ : ℝ → ℝ := fun s ↦ ∫ x, P s f x ^ 2 ∂μ; let W : ℝ := Real.exp (c * t) * I₁
    have hW_pos : 0 < W := mul_pos (Real.exp_pos _) hI₁_pos
    have hW_sq : W ^ 2 = Real.exp (2 * c * t) * I₁ ^ 2 := by
      dsimp only [W]; rw [mul_pow, sq, ← Real.exp_add]; congr 2; ring
    rcases eq_or_lt_of_le (integral_nonneg (μ := μ) fun x ↦ sq_nonneg (P t f x)) with hφt0 | hφt_pos
    · rw [← hφt0]
      exact mul_nonneg (mul_nonneg (genAntiInv_nonneg _ _) (Real.exp_pos _).le) (sq_nonneg _)
    · have hwl1_pos : ∀ s ∈ Ioc 0 t, 0 < φ s → 0 < ∫ x, |P s f x| * V x ∂μ := fun s hs hφs ↦
        lt_of_le_of_ne (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hV_pos x).le) fun h0 ↦
          hφs.ne' (integral_sq_eq_zero_of_integral_abs_mul_eq_zero hV_pos
            (hwl1_int _ (hpres s hs f hf)) h0.symm)
      have hℰ_pos : ∀ s ∈ Ioc 0 t, 0 < φ s → 0 < ℰ (P s f) (P s f) := fun s hs hφs ↦ by
        have h1 := hwl1_pos s hs hφs
        exact (div_pos_iff_of_pos_right (sq_pos_of_pos h1)).mp <|
          (hψ_pos _ (div_pos hφs (sq_pos_of_pos h1))).trans_le
            (hNash (P s f) (hpres s hs f hf) hφs (hwl1_int _ (hpres s hs f hf)) h1)
      have hφ_pos : ∀ s ∈ Icc 0 t, 0 < φ s := fun s hs ↦ by
        by_contra hnp; let s₀ : ℝ := sSup {r ∈ Icc 0 t | φ r = 0}
        have hs₀_mem : s₀ ∈ {r ∈ Icc 0 t | φ r = 0} :=
          ((hcont f hf).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
            ⟨s, hs, le_antisymm (not_lt.mp hnp) (integral_nonneg fun _ ↦ sq_nonneg _)⟩
            ⟨t, fun _ hr ↦ hr.1.2⟩
        have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
          have : φ t = 0 := heq ▸ hs₀_mem.2; linarith
        have hderiv_nonpos : ∀ r ∈ Ioo s₀ t, HasDerivAt φ (deriv φ r) r ∧ deriv φ r ≤ 0 := by
          intro r hr; have hr_in : r ∈ Ioo 0 t := ⟨hs₀_mem.1.1.trans_lt hr.1, hr.2⟩
          have hφr_pos : 0 < φ r := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦
            not_le_of_gt hr.1 (le_csSup ⟨t, fun _ hx ↦ hx.1.2⟩ ⟨⟨hr_in.1.le, hr.2.le⟩, h0.symm⟩)
          obtain ⟨d, hd, hd_le⟩ := hdiss f hf r hr_in
          rw [hd.deriv]; exact ⟨hd, hd_le.trans (by linarith [hℰ_pos r ⟨hr_in.1, hr.2.le⟩ hφr_pos])⟩
        obtain ⟨c₀, hc₀, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hs₀_lt
          ((hcont f hf).mono (Icc_subset_Icc_left hs₀_mem.1.1)) (fun r hr ↦ (hderiv_nonpos r hr).1)
        have : 0 < (φ t - φ s₀) / (t - s₀) := by
          rw [hs₀_mem.2, sub_zero]; exact div_pos hφt_pos (sub_pos.mpr hs₀_lt)
        linarith [(hderiv_nonpos c₀ hc₀).2]
      let w : ℝ → ℝ := fun s ↦ φ s / W ^ 2
      have hw_pos : ∀ s ∈ Icc 0 t, 0 < w s :=
        fun s hs ↦ div_pos (hφ_pos s hs) (sq_pos_of_pos hW_pos)
      have hψ_w : ∀ s ∈ Ioo 0 t, ψ (w s) ≤ ℰ (P s f) (P s f) / W ^ 2 := fun s hs ↦ by
        have hφs := hφ_pos s ⟨hs.1.le, hs.2.le⟩; have hI₁s_pos := hwl1_pos s ⟨hs.1, hs.2.le⟩ hφs
        let r₁ : ℝ := w s; let r₂ : ℝ := φ s / (∫ x, |P s f x| * V x ∂μ) ^ 2
        have hr₁_pos : 0 < r₁ := hw_pos s ⟨hs.1.le, hs.2.le⟩
        have hr₂_pos : 0 < r₂ := div_pos hφs (sq_pos_of_pos hI₁s_pos)
        have hmono := hψ_ratio hr₁_pos hr₂_pos <| div_le_div_of_nonneg_left hφs.le
          (sq_pos_of_pos hI₁s_pos) (pow_le_pow_left₀ hI₁s_pos.le (hwl1_bd s ⟨hs.1, hs.2.le⟩ f hf) 2)
        have hN := hNash (P s f) (hpres s ⟨hs.1, hs.2.le⟩ f hf) hφs
          (hwl1_int _ (hpres s ⟨hs.1, hs.2.le⟩ f hf)) hI₁s_pos
        have hstep : ψ r₁ / r₁ ≤ ℰ (P s f) (P s f) / φ s := by
          refine hmono.trans ((div_le_div_of_nonneg_right hN hr₂_pos.le).trans_eq ?_)
          dsimp only [r₂]; field_simp [hφs.ne', hI₁s_pos.ne']
        have hmul := mul_le_mul_of_nonneg_right hstep hr₁_pos.le
        rw [div_mul_cancel₀ _ hr₁_pos.ne'] at hmul
        refine hmul.trans_eq ?_; dsimp only [r₁, w]; field_simp [hφs.ne', hW_pos.ne']
      let g : ℝ → ℝ := fun s ↦ bbgmTailIntegral ψ (w s)
      have hΨ_cont : ContinuousOn (bbgmTailIntegral ψ) (Ioi 0) := fun u hu ↦
        (hasDerivAt_bbgmTailIntegral hu hψ_cont hψ_pos hψ_int).continuousAt.continuousWithinAt
      have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (deriv g s) s ∧ 2 ≤ deriv g s := fun s hs ↦ by
        obtain ⟨d, hd, hd_le⟩ := hdiss f hf s hs
        have hdg : HasDerivAt g (-(ψ (w s))⁻¹ * (d / W ^ 2)) s :=
          (hasDerivAt_bbgmTailIntegral (hw_pos s ⟨hs.1.le, hs.2.le⟩)
            hψ_cont hψ_pos hψ_int).comp s (hd.div_const (W ^ 2))
        rw [hdg.deriv]; refine ⟨hdg, ?_⟩
        have hψw_pos := hψ_pos (w s) (hw_pos s ⟨hs.1.le, hs.2.le⟩)
        have hdw_le : d / W ^ 2 ≤ -2 * ψ (w s) := by
          have := div_le_div_of_nonneg_right hd_le (sq_nonneg W)
          linarith [hψ_w s hs, show (-2 * ℰ (P s f) (P s f)) / W ^ 2 =
            -2 * (ℰ (P s f) (P s f) / W ^ 2) by ring]
        have hmul := mul_le_mul_of_nonpos_left hdw_le (neg_nonpos.mpr (inv_nonneg.mpr hψw_pos.le))
        refine le_trans ?_ hmul; field_simp [hψw_pos.ne']; linarith
      obtain ⟨c₀, hc₀, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht
        (hΨ_cont.comp ((hcont f hf).div_const _) hw_pos) (fun s hs ↦ (hg_deriv s hs).1)
      have hgt_ge : 2 * t ≤ bbgmTailIntegral ψ (w t) := by
        have h2 : 2 ≤ (g t - g 0) / (t - 0) := hslope ▸ (hg_deriv c₀ hc₀).2
        rw [sub_zero, le_div_iff₀ ht] at h2
        linarith [bbgmTailIntegral_nonneg (hw_pos 0 ⟨le_rfl, ht.le⟩).le hψ_pos]
      have hne : {s : ℝ | 0 < s ∧ bbgmTailIntegral ψ s ≤ 2 * t}.Nonempty := by
        obtain ⟨s, hs0, hslt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
          ((tendsto_bbgmTailIntegral_atTop hψ_int).eventually
            (Iio_mem_nhds (mul_pos two_pos ht)))).exists
        exact ⟨s, hs0, hslt.le⟩
      have hwt_le : w t ≤ genAntiInv (bbgmTailIntegral ψ) (2 * t) :=
        le_genAntiInv hne fun s hs hle ↦ by
          by_contra hlt; push Not at hlt
          linarith [bbgmTailIntegral_strictAntiOn hψ_cont hψ_pos hψ_int hs
            (hw_pos t ⟨ht.le, le_rfl⟩) hlt]
      have hfin := mul_le_mul_of_nonneg_right hwt_le (sq_nonneg W)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hW_pos).ne', hW_sq] at hfin
      exact hfin.trans_eq (by ring)

/-- General-rate forward BBGM $L^1(V) \to L^2$ decay from `IsExpLyapunovFunction`. -/
theorem integral_sq_semigroup_le_of_generalWeightedNash_and_lyapunov {ψ : ℝ → ℝ} {c t : ℝ}
    (ht : 0 < t) (hlyap : IsExpLyapunovFunction μ P V c)
    (hNash : SatisfiesGeneralWeightedNash μ ℰ 𝒟 V ψ)
    (hψ_cont : ContinuousOn ψ (Ioi 0)) (hψ_pos : ∀ r > 0, 0 < ψ r)
    (hψ_ratio : MonotoneOn (fun r ↦ ψ r / r) (Ioi 0))
    (hψ_int : ∀ u > 0, IntegrableOn (fun r ↦ (ψ r)⁻¹) (Ioi u) volume)
    (hpres : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hpos : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, ∀ x, |P s g x| ≤ P s (fun y ↦ |g y|) x)
    (hsymm : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, ∫ x, P s (fun y ↦ |g y|) x * V x ∂μ = ∫ x, |g x| * P s V x ∂μ)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * V x) μ)
    (hint2 : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, Integrable (fun x ↦ P s (fun y ↦ |g y|) x * V x) μ)
    (hint3 : ∀ s ∈ Ioc 0 t, ∀ g ∈ 𝒟, Integrable (fun x ↦ |g x| * P s V x) μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ x, P s g x ^ 2 ∂μ) (Icc 0 t))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 t,
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r g x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    {f : E → ℝ} (hf : f ∈ 𝒟) :
    ∫ x, P t f x ^ 2 ∂μ ≤ genAntiInv (bbgmTailIntegral ψ) (2 * t) * Real.exp (2 * c * t) *
      (∫ x, |f x| * V x ∂μ) ^ 2 :=
  integral_sq_semigroup_le_of_generalWeightedNash ht hlyap.pos hNash hψ_cont hψ_pos hψ_ratio hψ_int
    hpres hwl1_int (fun s hs g hg ↦ integral_abs_mul_le_of_lyapunov (fun x ↦ (hlyap.pos x).le)
      (hpos s hs g hg) (hsymm s hs g hg)
      (le_exp_mul_of_exp_lyapunov_on hlyap.nonneg_const hlyap.pos (fun _ hu ↦ hlyap.apply hu.1) hs)
      (hwl1_int _ (hpres s hs g hg)) (hint2 s hs g hg) (hint3 s hs g hg) (hwl1_int g hg))
    hcont hdiss hf

/-- General forward BBGM heat kernel bound: $p(t, x, y) \le \Psi^{-1}(t)\,e^{c t}\,V(x)\,V(y)$. -/
theorem heatKernel_le_of_generalWeightedNash_and_lyapunov {p : ℝ → E → E → ℝ} {ψ : ℝ → ℝ}
    {c t : ℝ} {x y : E} (ht : 0 < t) (hlyap : IsExpLyapunovFunction μ P V c)
    (hNash : SatisfiesGeneralWeightedNash μ ℰ 𝒟 V ψ)
    (hψ_cont : ContinuousOn ψ (Ioi 0)) (hψ_pos : ∀ r > 0, 0 < ψ r)
    (hψ_ratio : MonotoneOn (fun r ↦ ψ r / r) (Ioi 0))
    (hψ_int : ∀ u > 0, IntegrableOn (fun r ↦ (ψ r)⁻¹) (Ioi u) volume)
    (hpres : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, P s g ∈ 𝒟)
    (hpos : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, ∀ z, |P s g z| ≤ P s (fun u ↦ |g u|) z)
    (hsymm : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟,
      ∫ z, P s (fun u ↦ |g u|) z * V z ∂μ = ∫ z, |g z| * P s V z ∂μ)
    (hwl1_int : ∀ g ∈ 𝒟, Integrable (fun z ↦ |g z| * V z) μ)
    (hint2 : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, Integrable (fun z ↦ P s (fun u ↦ |g u|) z * V z) μ)
    (hint3 : ∀ s ∈ Ioc 0 (t / 2), ∀ g ∈ 𝒟, Integrable (fun z ↦ |g z| * P s V z) μ)
    (hcont : ∀ g ∈ 𝒟, ContinuousOn (fun s ↦ ∫ z, P s g z ^ 2 ∂μ) (Icc 0 (t / 2)))
    (hdiss : ∀ g ∈ 𝒟, ∀ s ∈ Ioo 0 (t / 2),
      ∃ d, HasDerivAt (fun r ↦ ∫ z, P r g z ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    (hck : p t x y = ∫ z, p (t / 2) x z * p (t / 2) y z ∂μ)
    (hl2 : ∀ u, u = x ∨ u = y → Integrable (fun z ↦ p (t / 2) u z ^ 2) μ)
    (hrep : ∀ u, u = x ∨ u = y → P (t / 2) (p (t / 2) u) u = ∫ z, p (t / 2) u z ^ 2 ∂μ)
    (happrox : ∀ u, u = x ∨ u = y → ∃ f : ℕ → E → ℝ, (∀ n, f n ∈ 𝒟) ∧
      (∀ n, Integrable (fun z ↦ P (t / 2) (f n) z ^ 2) μ) ∧
      (∀ n, (∫ z, f n z * P (t / 2) (p (t / 2) u) z ∂μ) =
        ∫ z, P (t / 2) (f n) z * p (t / 2) u z ∂μ) ∧
      Tendsto (fun n ↦ ∫ z, f n z * P (t / 2) (p (t / 2) u) z ∂μ) atTop
        (𝓝 (P (t / 2) (p (t / 2) u) u)) ∧
      Tendsto (fun n ↦ ∫ z, |f n z| * V z ∂μ) atTop (𝓝 (V u))) :
    p t x y ≤ genAntiInv (bbgmTailIntegral ψ) t * Real.exp (c * t) * V x * V y := by
  have hAsq := Real.sq_sqrt (mul_nonneg (genAntiInv_nonneg (bbgmTailIntegral ψ) t)
    (Real.exp_pos (c * t)).le)
  have hker := heatKernel_le_of_semigroup_weightedL1_to_L2 (Real.sqrt_nonneg _)
    (fun z ↦ (hlyap.pos z).le)
    (fun f hf ↦ by
      have h := integral_sq_semigroup_le_of_generalWeightedNash_and_lyapunov (half_pos ht) hlyap
        hNash hψ_cont hψ_pos hψ_ratio hψ_int hpres hpos hsymm hwl1_int hint2 hint3 hcont hdiss hf
      rwa [mul_div_cancel₀ _ two_ne_zero, show 2 * c * (t / 2) = c * t by ring, ← hAsq] at h)
    (by rwa [mul_div_cancel₀ _ two_ne_zero]) hl2 hrep happrox
  rwa [mul_div_cancel₀ _ two_ne_zero, hAsq] at hker

/-- Converse BBGM rate $\psi(r) = \sup_{t > 0} \frac{r}{t}\log\frac{r}{\Psi(t)}$. -/
def bbgmConverseRate (Ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ (r / t) * Real.log (r / Ψ t)) '' Ioi 0)

lemma bbgmConverseRate_def (Ψ : ℝ → ℝ) :
    bbgmConverseRate Ψ = fun r ↦ sSup ((fun t : ℝ ↦ (r / t) * Real.log (r / Ψ t)) '' Ioi 0) := rfl

@[simp, grind =] lemma bbgmConverseRate_apply (Ψ : ℝ → ℝ) (r : ℝ) :
    bbgmConverseRate Ψ r = sSup ((fun t : ℝ ↦ (r / t) * Real.log (r / Ψ t)) '' Ioi 0) := rfl

/-- Exponential $L^2$-norm retention $\varphi(0)\,e^{-2 t E_0 / \varphi(0)} \le \varphi(t)$ from
$\varphi'(s) \ge -2 (E_0 / \varphi(0)) \varphi(s)$ on $(0, t)$. -/
theorem exp_retention_of_rayleigh_antitone {φ : ℝ → ℝ} {t E₀ : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn φ (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt φ d s ∧ -(2 * (E₀ / φ 0)) * φ s ≤ d) :
    φ 0 * Real.exp (-2 * t * E₀ / φ 0) ≤ φ t := by
  let lam : ℝ := 2 * (E₀ / φ 0); let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * φ s
  have hg_deriv : ∀ s ∈ Ioo 0 t, ∃ d,
      HasDerivAt g (Real.exp (lam * s) * (lam * φ s + d)) s ∧ -(lam * φ s) ≤ d := fun s hs ↦ by
    obtain ⟨d, hd, hd_ge⟩ := hderiv s hs
    exact ⟨d, by convert ((hasDerivAt_id' s).const_mul lam).exp.mul hd using 1; ring,
      by dsimp only [lam]; linarith⟩
  have hg_mono : MonotoneOn g (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hg_deriv s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; obtain ⟨_, hdg, hd_ge⟩ := hg_deriv s hs
      rw [hdg.deriv]; exact mul_nonneg (Real.exp_pos _).le (by linarith))
  have hle : φ 0 ≤ Real.exp (lam * t) * φ t := by
    simpa only [g, mul_zero, Real.exp_zero, one_mul] using hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  calc φ 0 * Real.exp (-2 * t * E₀ / φ 0)
      = φ 0 * Real.exp (-(lam * t)) := by congr 2; dsimp only [lam]; ring
    _ ≤ Real.exp (lam * t) * φ t * Real.exp (-(lam * t)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = φ t := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma converse_log_ineq {I₂ I₁ E a Ψt : ℝ} (hI₂ : 0 < I₂) (hI₁ : 0 < I₁)
    (ha : 0 < a) (hΨt : 0 < Ψt) (hret : I₂ * Real.exp (-a * E / I₂) ≤ Ψt * I₁ ^ 2) :
    ((I₂ / I₁ ^ 2) / a) * Real.log ((I₂ / I₁ ^ 2) / Ψt) ≤ E / I₁ ^ 2 := by
  have hI₁sq : 0 < I₁ ^ 2 := sq_pos_of_pos hI₁; have hr_pos : 0 < I₂ / I₁ ^ 2 := div_pos hI₂ hI₁sq
  have hstep1 : (I₂ / I₁ ^ 2) / Ψt ≤ Real.exp (a * E / I₂) := by
    rw [div_le_iff₀ hΨt, div_le_iff₀ hI₁sq]
    have hmul := mul_le_mul_of_nonneg_right hret (Real.exp_pos (a * E / I₂)).le
    rw [mul_assoc, ← Real.exp_add, show -a * E / I₂ + a * E / I₂ = 0 by ring,
      Real.exp_zero, mul_one] at hmul; linarith
  have hlog : Real.log ((I₂ / I₁ ^ 2) / Ψt) ≤ a * E / I₂ := by
    simpa only [Real.log_exp] using Real.log_le_log (div_pos hr_pos hΨt) hstep1
  exact (mul_le_mul_of_nonneg_left hlog (div_pos hr_pos ha).le).trans_eq
    (by field_simp [hI₂.ne', hI₁.ne', ha.ne'])

/-- Pointwise-in-$t$ general converse weighted Nash inequality from $L^1(V) \to L^2$ decay. -/
theorem converseRate_le_of_semigroup_weightedL1_to_L2 {Ψ : ℝ → ℝ} (hΨ : ∀ t > 0, 0 < Ψ t)
    (hdecay : ∀ f ∈ 𝒟, ∀ t > 0, ∫ x, P t f x ^ 2 ∂μ ≤ Ψ t * (∫ x, |f x| * V x ∂μ) ^ 2)
    (hret : ∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ → ∀ t > 0,
      (∫ x, f x ^ 2 ∂μ) * Real.exp (-2 * t * ℰ f f / ∫ x, f x ^ 2 ∂μ) ≤ ∫ x, P t f x ^ 2 ∂μ)
    {f : E → ℝ} (hf : f ∈ 𝒟) (h2 : 0 < ∫ x, f x ^ 2 ∂μ) (h1 : 0 < ∫ x, |f x| * V x ∂μ)
    {t : ℝ} (ht : 0 < t) :
    let r := (∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| * V x ∂μ) ^ 2
    (r / (2 * t)) * Real.log (r / Ψ t) ≤ ℰ f f / (∫ x, |f x| * V x ∂μ) ^ 2 :=
  converse_log_ineq h2 h1 (mul_pos two_pos ht) (hΨ t ht) <| by
    simpa only [neg_mul] using (hret f hf h2 t ht).trans (hdecay f hf t ht)

/-- General-rate converse BBGM theorem from $L^1(V\,\mathrm{d}\mu) \to L^2(\mu)$ semigroup decay. -/
theorem generalWeightedNash_of_semigroup_weightedL1_to_L2 {Ψ : ℝ → ℝ} (hΨ : ∀ t > 0, 0 < Ψ t)
    (hdecay : ∀ f ∈ 𝒟, ∀ t > 0, ∫ x, P t f x ^ 2 ∂μ ≤ Ψ t * (∫ x, |f x| * V x ∂μ) ^ 2)
    (hret : ∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ → ∀ t > 0,
      (∫ x, f x ^ 2 ∂μ) * Real.exp (-2 * t * ℰ f f / ∫ x, f x ^ 2 ∂μ) ≤ ∫ x, P t f x ^ 2 ∂μ) :
    SatisfiesGeneralWeightedNash μ ℰ 𝒟 V (fun r ↦ (1 / 2) * bbgmConverseRate Ψ r) := by
  intro f hf h2 _ h1; let r : ℝ := (∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| * V x ∂μ) ^ 2
  have hsup : bbgmConverseRate Ψ r ≤ 2 * (ℰ f f / (∫ x, |f x| * V x ∂μ) ^ 2) := by
    refine csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_; rintro _ ⟨t, ht, rfl⟩
    have hpt := converseRate_le_of_semigroup_weightedL1_to_L2 hΨ hdecay hret hf h2 h1 ht
    dsimp only at hpt
    linarith [show (r / t) * Real.log (r / Ψ t) = 2 * ((r / (2 * t)) * Real.log (r / Ψ t)) by
      field_simp [ht.ne']]
  linarith

/-- Half-time-rescaled converse BBGM theorem with rate `bbgmConverseRate (fun t ↦ Ψ (t / 2))`. -/
theorem generalWeightedNash_of_semigroup_weightedL1_to_L2_half {Ψ : ℝ → ℝ} (hΨ : ∀ t > 0, 0 < Ψ t)
    (hdecay : ∀ f ∈ 𝒟, ∀ t > 0, ∫ x, P t f x ^ 2 ∂μ ≤ Ψ t * (∫ x, |f x| * V x ∂μ) ^ 2)
    (hret : ∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ → ∀ t > 0,
      (∫ x, f x ^ 2 ∂μ) * Real.exp (-2 * t * ℰ f f / ∫ x, f x ^ 2 ∂μ) ≤ ∫ x, P t f x ^ 2 ∂μ) :
    SatisfiesGeneralWeightedNash μ ℰ 𝒟 V (bbgmConverseRate (fun t ↦ Ψ (t / 2))) := by
  intro f hf h2 _ h1; refine csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  simpa only [mul_div_cancel₀ t (two_ne_zero (α := ℝ))] using
    converseRate_le_of_semigroup_weightedL1_to_L2 hΨ hdecay hret hf h2 h1 (half_pos ht)

/-- Pointwise-in-$t$ general converse weighted Nash from $|p(t, x, y)| \le \Psi(t) V(x) V(y)$. -/
theorem converseRate_le_of_heatKernel_upperBound {p : ℝ → E → E → ℝ} {Ψ : ℝ → ℝ}
    (hΨ : ∀ t > 0, 0 < Ψ t) (hrep : ∀ t > 0, ∀ f ∈ 𝒟, ∀ x, P t f x = ∫ y, p t x y * f y ∂μ)
    (hsq : ∀ t > 0, ∀ f ∈ 𝒟, ∫ x, P (t / 2) f x ^ 2 ∂μ = ∫ x, f x * P t f x ∂μ)
    (hker : ∀ t > 0, ∀ x y, |p t x y| ≤ Ψ t * V x * V y)
    (hint_y : ∀ t > 0, ∀ f ∈ 𝒟, ∀ x, Integrable (fun y ↦ p t x y * f y) μ)
    (hint_x : ∀ t > 0, ∀ f ∈ 𝒟, Integrable (fun x ↦ f x * P t f x) μ)
    (hret : ∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ → ∀ s > 0,
      (∫ x, f x ^ 2 ∂μ) * Real.exp (-2 * s * ℰ f f / ∫ x, f x ^ 2 ∂μ) ≤ ∫ x, P s f x ^ 2 ∂μ)
    {f : E → ℝ} (hf : f ∈ 𝒟) (h2 : 0 < ∫ x, f x ^ 2 ∂μ)
    (hint_fV : Integrable (fun x ↦ |f x| * V x) μ) (h1 : 0 < ∫ x, |f x| * V x ∂μ)
    {t : ℝ} (ht : 0 < t) :
    let r := (∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| * V x ∂μ) ^ 2
    (r / t) * Real.log (r / Ψ t) ≤ ℰ f f / (∫ x, |f x| * V x ∂μ) ^ 2 := by
  have hq := integral_mul_semigroup_le_of_kernel_bound (hrep t ht f hf) (hker t ht)
    (hint_y t ht f hf) hint_fV (hint_x t ht f hf)
  have hr := hret f hf h2 (t / 2) (half_pos ht)
  rw [show -2 * (t / 2) = -t by ring, hsq t ht f hf] at hr
  exact converse_log_ineq h2 h1 ht (hΨ t ht) (hr.trans hq)

/-- General-rate converse BBGM theorem from $|p(t, x, y)| \le \Psi(t) V(x) V(y)$. -/
theorem generalWeightedNash_of_heatKernel_upperBound {p : ℝ → E → E → ℝ} {Ψ : ℝ → ℝ}
    (hΨ : ∀ t > 0, 0 < Ψ t) (hrep : ∀ t > 0, ∀ f ∈ 𝒟, ∀ x, P t f x = ∫ y, p t x y * f y ∂μ)
    (hsq : ∀ t > 0, ∀ f ∈ 𝒟, ∫ x, P (t / 2) f x ^ 2 ∂μ = ∫ x, f x * P t f x ∂μ)
    (hker : ∀ t > 0, ∀ x y, |p t x y| ≤ Ψ t * V x * V y)
    (hint_y : ∀ t > 0, ∀ f ∈ 𝒟, ∀ x, Integrable (fun y ↦ p t x y * f y) μ)
    (hint_x : ∀ t > 0, ∀ f ∈ 𝒟, Integrable (fun x ↦ f x * P t f x) μ)
    (hret : ∀ f ∈ 𝒟, 0 < ∫ x, f x ^ 2 ∂μ → ∀ s > 0,
      (∫ x, f x ^ 2 ∂μ) * Real.exp (-2 * s * ℰ f f / ∫ x, f x ^ 2 ∂μ) ≤ ∫ x, P s f x ^ 2 ∂μ) :
    SatisfiesGeneralWeightedNash μ ℰ 𝒟 V (bbgmConverseRate Ψ) := by
  intro f hf h2 hint_fV h1; refine csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact converseRate_le_of_heatKernel_upperBound hΨ hrep hsq hker hint_y hint_x hret
    hf h2 hint_fV h1 ht
end
end GeneralBBGM

section Witnesses
private lemma integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f false + f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [add_comm]

/-- Positive witness for `ProbabilityTheory.IsLyapunovFunction` on $\mathbb{R}$ ($V(x)=1+x^2$). -/
theorem isLyapunovFunction_expDecay_witness :
    IsLyapunovFunction (fun t f (x : ℝ) ↦ Real.exp (-t) * f x) (fun x : ℝ ↦ 1 + x ^ 2) 1 :=
  ⟨zero_lt_one, fun x ↦ by positivity, fun _ ht x ↦ by
    rw [one_mul]; exact mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith))⟩

/-- Negative witness for `ProbabilityTheory.IsLyapunovFunction` on $\mathbb{R}$. -/
theorem not_isLyapunovFunction_expGrowth_witness :
    ¬ IsLyapunovFunction (fun t f (x : ℝ) ↦ Real.exp t * f x) (fun _ : ℝ ↦ 1) 1 := by
  rintro ⟨_, _, hle⟩; have h1 := hle 1 zero_lt_one 0; simp only [mul_one] at h1
  linarith [Real.add_one_lt_exp one_ne_zero]

/-- Positive witness for `IsExpLyapunovFunction` on `Bool` with nonconstant $V$. -/
theorem isExpLyapunovFunction_bool_witness :
    IsExpLyapunovFunction (Measure.count : Measure Bool)
      (fun t f x ↦ Real.exp t * f x) (fun b : Bool ↦ if b then 2 else 1) 1 :=
  ⟨zero_le_one, (memLp_two_iff_integrable_sq (Integrable.of_finite.aestronglyMeasurable)).mpr
    Integrable.of_finite, fun b ↦ by cases b <;> norm_num, fun _ _ _ ↦ by simp⟩

/-- Negative witness for `ProbabilityTheory.IsExpLyapunovFunction` on `Bool`. -/
theorem not_isExpLyapunovFunction_bool_witness :
    ¬ IsExpLyapunovFunction (Measure.count : Measure Bool)
      (fun t f x ↦ Real.exp (2 * t) * f x) (fun _ : Bool ↦ 1) 1 := by
  rintro ⟨_, _, _, hle⟩; have h1 := hle 1 zero_lt_one false; simp only [mul_one] at h1
  linarith [Real.exp_lt_exp.mpr (show (1 : ℝ) < 2 by norm_num)]

/-- Positive witness for `ProbabilityTheory.SatisfiesWeightedNashInequality` on `Bool`. -/
theorem satisfiesWeightedNashInequality_bool_witness :
    SatisfiesWeightedNashInequality (Measure.count : Measure Bool)
      (fun f g ↦ ∫ x, f x * g x ∂(Measure.count : Measure Bool)) univ (fun _ ↦ 1) 2 1 := by
  intro f _; rw [show (1 : ℝ) + 2 / 2 = 2 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num, one_mul,
    Real.rpow_two, Real.rpow_two]
  dsimp only; rw [integral_count_bool, integral_count_bool, integral_count_bool]
  simp only [mul_one, ← sq]
  have : f false ^ 2 + f true ^ 2 ≤ (|f false| + |f true|) ^ 2 := by
    nlinarith [sq_abs (f false), sq_abs (f true), show 0 ≤ 2 * |f false| * |f true| by positivity]
  nlinarith [sq_nonneg (f false), sq_nonneg (f true)]

/-- Negative witness for `ProbabilityTheory.SatisfiesWeightedNashInequality` on `Bool`. -/
theorem not_satisfiesWeightedNashInequality_bool_zero_witness (C_N : ℝ) :
    ¬ SatisfiesWeightedNashInequality (Measure.count : Measure Bool)
        (fun _ _ ↦ 0) univ (fun _ ↦ 1) 2 C_N := by
  intro hN; have h1 := hN (fun _ ↦ 1) trivial
  rw [integral_count_bool, show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.rpow_two] at h1
  norm_num at h1

/-- Positive witness for `ProbabilityTheory.SatisfiesGeneralWeightedNash` on `Bool`. -/
theorem satisfiesGeneralWeightedNash_bool_witness :
    SatisfiesGeneralWeightedNash (Measure.count : Measure Bool)
      (fun f g ↦ ∫ x, f x * g x ∂(Measure.count : Measure Bool)) univ (fun _ ↦ 1)
      (fun r ↦ r ^ 2) := by
  have h := satisfiesGeneralWeightedNash_of_weightedNash zero_lt_one
    satisfiesWeightedNashInequality_bool_witness
  intro f hf h2 hint h1; have h' := h f hf h2 hint h1; dsimp only at h' ⊢
  rwa [inv_one, one_mul, show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.rpow_two] at h'

/-- Negative witness for `ProbabilityTheory.SatisfiesGeneralWeightedNash` on `Bool`. -/
theorem not_satisfiesGeneralWeightedNash_bool_zero_witness :
    ¬ SatisfiesGeneralWeightedNash (Measure.count : Measure Bool)
        (fun _ _ ↦ 0) univ (fun _ ↦ 1) (fun r ↦ r ^ 2) := by
  intro hG; have h := hG (fun _ ↦ 1) trivial (by rw [integral_count_bool]; norm_num)
    Integrable.of_finite (by rw [integral_count_bool]; norm_num)
  rw [integral_count_bool, integral_count_bool] at h; norm_num at h

/-- Power-law closed form of `bbgmTailIntegral` for
$\psi(r) = C_{\mathrm{N}}^{-1} r^{1 + 2 / \nu}$. -/
theorem bbgmTailIntegral_rpow {ν C_N t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t) :
    bbgmTailIntegral (fun r ↦ C_N⁻¹ * r ^ (1 + 2 / ν)) t = (ν * C_N / 2) * t ^ (-2 / ν) := by
  have hcongr : ∀ r ∈ Ioi t, (C_N⁻¹ * r ^ (1 + 2 / ν))⁻¹ = C_N * r ^ (-(1 + 2 / ν)) := fun r hr ↦ by
    rw [mul_inv, inv_inv, Real.rpow_neg (ht.trans hr).le]
  rw [bbgmTailIntegral_apply, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [div_pos two_pos hν]) ht,
    show -(1 + 2 / ν) + 1 = -2 / ν by ring]; field_simp [hν.ne']

/-- Generalized inverse of the power-law BBGM tail integral:
$(\nu C_{\mathrm{N}} / (2 s))^{\nu / 2}$. -/
theorem genAntiInv_bbgmTailIntegral_rpow {ν C_N s : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (hs : 0 < s) :
    genAntiInv (bbgmTailIntegral (fun r ↦ C_N⁻¹ * r ^ (1 + 2 / ν))) s =
      (ν * C_N / (2 * s)) ^ (ν / 2) := by
  rw [genAntiInv_congr fun u hu ↦ by
      rw [bbgmTailIntegral_rpow hν hCN hu, show -2 / ν = -(2 / ν) by ring],
    genAntiInv_rpow (by positivity) (div_pos two_pos hν) hs,
    show ν * C_N / 2 / s = ν * C_N / (2 * s) by ring, one_div_div]

/-- Power-law witness for `bbgmConverseRate`:
$\psi(r) = \frac{\nu}{2 e} M^{-2/\nu} r^{1+2/\nu} > 0$. -/
theorem bddAbove_and_pos_bbgmConverseRate_rpow {ν M r : ℝ} (hν : 0 < ν) (hM : 0 < M) (hr : 0 < r) :
    BddAbove ((fun t : ℝ ↦ (r / t) * Real.log (r / (M * t ^ (-ν / 2)))) '' Ioi 0) ∧
    bbgmConverseRate (fun t ↦ M * t ^ (-ν / 2)) r =
      (ν / (2 * Real.exp 1)) * M ^ (-2 / ν) * r ^ (1 + 2 / ν) ∧
    0 < bbgmConverseRate (fun t ↦ M * t ^ (-ν / 2)) r := by
  let t₀ : ℝ := (M / r) ^ (2 / ν); have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hM hr) _
  let K : ℝ := (ν / (2 * Real.exp 1)) * M ^ (-2 / ν) * r ^ (1 + 2 / ν)
  have hK_eq : (r * ν / (2 * t₀)) * (Real.exp 1)⁻¹ = K := by
    dsimp only [t₀, K]; rw [Real.div_rpow hM.le hr.le, show -2 / ν = -(2 / ν) by ring,
      Real.rpow_neg hM.le, Real.rpow_add hr, Real.rpow_one]
    field_simp [(Real.exp_pos 1).ne', (Real.rpow_pos_of_pos hM (2 / ν)).ne',
      (Real.rpow_pos_of_pos hr (2 / ν)).ne']
  have hval : ∀ t > 0, (r / t) * Real.log (r / (M * t ^ (-ν / 2))) =
      (r * ν / (2 * t₀)) * (Real.log (t / t₀) / (t / t₀)) := fun t ht ↦ by
    have ht₀_pow : t₀ ^ (ν / 2) = M / r := by
      dsimp only [t₀]; rw [← Real.rpow_mul (div_pos hM hr).le,
        show (2 / ν) * (ν / 2) = 1 by field_simp [hν.ne'], Real.rpow_one]
    have harg : r / (M * t ^ (-ν / 2)) = (t / t₀) ^ (ν / 2) := by
      rw [Real.div_rpow ht.le ht₀.le, ht₀_pow, show -ν / 2 = -(ν / 2) by ring, Real.rpow_neg ht.le]
      field_simp [hM.ne', hr.ne', (Real.rpow_pos_of_pos ht (ν / 2)).ne']
    rw [harg, Real.log_rpow (div_pos ht ht₀)]; field_simp [ht.ne', ht₀.ne']
  have hle_K : ∀ t > 0, (r / t) * Real.log (r / (M * t ^ (-ν / 2))) ≤ K := fun t ht ↦ by
    rw [hval t ht, ← hK_eq]; have hu : 0 < t / t₀ := div_pos ht ht₀
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
    rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mpr
      (by linarith [show (t / t₀) / Real.exp 1 = (Real.exp 1)⁻¹ * (t / t₀) by ring]))
      (by positivity)
  have hbdd : BddAbove ((fun t : ℝ ↦ (r / t) * Real.log (r / (M * t ^ (-ν / 2)))) '' Ioi 0) :=
    ⟨K, by rintro _ ⟨t, ht, rfl⟩; exact hle_K t ht⟩
  have hhit : (r / (Real.exp 1 * t₀)) * Real.log (r / (M * (Real.exp 1 * t₀) ^ (-ν / 2))) = K := by
    rw [hval (Real.exp 1 * t₀) (mul_pos (Real.exp_pos 1) ht₀), mul_div_cancel_right₀ _ ht₀.ne',
      Real.log_exp, one_div, hK_eq]
  have heq : bbgmConverseRate (fun t ↦ M * t ^ (-ν / 2)) r = K :=
    le_antisymm (csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact hle_K t ht))
      (hhit ▸ le_csSup hbdd ⟨Real.exp 1 * t₀, mul_pos (Real.exp_pos 1) ht₀, rfl⟩)
  exact ⟨hbdd, heq, heq ▸ by positivity⟩
end Witnesses

end ProbabilityTheory
