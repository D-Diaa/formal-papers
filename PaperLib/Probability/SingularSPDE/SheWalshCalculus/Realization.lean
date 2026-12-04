module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Canonical Causal Space-Time White Noise and Whole-Line Walsh Integral Realization

Construction (under standard Lean axioms) of the whole-line Itô–Walsh stochastic integral on
$(0, T] \times \mathbb{R}$ driven by a causal space-time white noise $W$, together with the
canonical Hilbert-space Gaussian realization on $L^2((0, \infty) \times \mathbb{R}) \to \mathbb{R}$,
its causal filtration, universe-polymorphic `IsLineWalshIntegralFor` existence, the null-completed
white-noise filtration `whiteNoiseFiltration`, and a positive non-vacuity variance witness.

## Main declarations

* Rectangle kernels and $L^2$ helpers: `rectKernel`, `rectKernel_def`, `rectKernel_apply`,
  `memLp_two_prod_mul`, `memLp_rectKernel`, `memLp_rectProd`, `norm_sq_toLp_eq_integral_sq`.
* Independence and future-increment helpers: `indepFun_of_indep_indicator`,
  `whiteNoise_map_sub`, `integral_mul_whiteNoise_eq_zero_of_future`,
  `integral_mul_whiteNoise_mul_whiteNoise_of_future`.
* General whole-line Walsh integral construction: `walshIsometryOf`, `walshIntegralOf`,
  `isLineWalshIntegralFor_walshIntegralOf`.
* Canonical causal Gaussian realization: `canonicalSpaceTimeL2`, `canonicalWhiteNoiseSpace`,
  `canonicalWhiteNoiseMeasure`, `canonicalWhiteNoise`, `canonicalCausalFiltration`,
  `isLineSpaceTimeWhiteNoise_canonical`, `canonicalCausalFiltration_causal_past`,
  `canonicalCausalFiltration_indep_future`, `canonicalWalshIntegral`,
  `isLineWalshIntegralFor_canonical`, `exists_canonical_isLineWalshIntegralFor`.
* Null-completed white-noise filtration and non-vacuity witness: `whiteNoiseFiltration`,
  `whiteNoiseFiltration_causal_past`, `whiteNoiseFiltration_indep_future`,
  `exists_isLineWalshIntegralFor_of_whiteNoise`, `exists_canonical_isLineWalshIntegralFor_pos_var`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory.SheCore

section RectKernelsAndIndependence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Indicator-weighted rectangle kernel $\mathbf{1}_{(a, b]}(s)\,\varphi(y)$ on
$\mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def rectKernel (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0

/-- Definitional formula for `rectKernel`. -/
lemma rectKernel_def (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) :
    rectKernel a b φ z = if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0 := rfl

/-- Evaluation formula for `rectKernel`. -/
@[simp, grind =] lemma rectKernel_apply (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) :
    rectKernel a b φ z = if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0 := rfl

/-- Product of $L^2(\mu)$ and $L^2(\nu)$ real functions lies in $L^2(\mu \otimes \nu)$. -/
lemma memLp_two_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 * g p.2) 2 (μ.prod ν) := by
  have hasm : AEStronglyMeasurable (fun p : α × β ↦ f p.1 * g p.2) (μ.prod ν) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  exact (hf.integrable_sq.mul_prod hg.integrable_sq).congr
    (.of_forall fun _ ↦ (mul_pow _ _ 2).symm)

/-- A rectangle kernel $\mathbf{1}_{(a, b]}(s)\varphi(y)$ with $\varphi \in L^2(\mathbb{R})$
belongs to $L^2((0, \infty) \times \mathbb{R})$. -/
lemma memLp_rectKernel (a b : ℝ) {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    MemLp (rectKernel a b φ) 2 posHalfLineSpaceTimeMeasure := by
  have hind : MemLp ((Ioc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) 2
      ((volume : Measure ℝ).restrict (Ioi 0)) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr (by
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact (measure_mono inter_subset_left).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) |>.ne))
  have hprod : MemLp
      (fun z : ℝ × ℝ ↦ (Ioc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) z.1 * φ z.2)
      2 posHalfLineSpaceTimeMeasure := memLp_two_prod_mul hind hφ
  refine hprod.ae_eq (.of_forall fun z ↦ ?_)
  by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [rectKernel, hz, Set.mem_Ioc]

/-- Product of a rectangle kernel with an $L^2(\mu)$ random variable lies in
$L^2(\mathrm{posHalfLineSpaceTimeMeasure} \otimes \mu)$. -/
lemma memLp_rectProd {μ : Measure Ω} (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume : Measure ℝ)) {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hprod := memLp_two_prod_mul (memLp_rectKernel a b hφ) hY
  refine hprod.ae_eq (.of_forall fun p ↦ ?_)
  by_cases hp : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [rectKernel, hp]

/-- Squared $L^2$-norm of `hf.toLp f` equals the integral of $f^2$. -/
lemma norm_sq_toLp_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, sq]

/-- Independence against all $m$-measurable indicator functions implies independence against every
$m$-measurable real random variable. -/
theorem indepFun_of_indep_indicator {μ : Measure Ω} {m : MeasurableSpace Ω} {Z Y : Ω → ℝ}
    (hind : ∀ A : Set Ω, MeasurableSet[m] A → IndepFun Z (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (hY : Measurable[m] Y) : IndepFun Z Y μ := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s u hs hu ↦ ?_
  let A : Set Ω := Y ⁻¹' u
  have hA : MeasurableSet[m] A := hY hu
  have hpre : (A.indicator fun _ ↦ (1 : ℝ)) ⁻¹' ({1} : Set ℝ) = A := by
    ext om; by_cases h : om ∈ A <;> simp [h]
  simpa only [hpre] using
    indepFun_iff_measure_inter_preimage_eq_mul.mp (hind A hA) s {1} hs (measurableSet_singleton 1)

/-- Almost-sure linearity for differences of white-noise test evaluations. -/
lemma whiteNoise_map_sub {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp φ₁ 2 posHalfLineSpaceTimeMeasure)
    (h₂ : MemLp φ₂ 2 posHalfLineSpaceTimeMeasure) :
    W (φ₁ - φ₂) =ᵐ[μ] W φ₁ - W φ₂ := by
  have heq : φ₁ - φ₂ = φ₁ + (-1 : ℝ) • φ₂ := by ext z; simp [sub_eq_add_neg]
  rw [heq]
  filter_upwards [hW.map_add φ₁ ((-1 : ℝ) • φ₂) h₁ (h₂.const_smul (-1)),
    hW.map_smul (-1) φ₂ h₂] with om hadd hsmul
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

/-- Zero expectation of the product of an $\mathcal{F}_t$-measurable $L^2$ random variable with a
future white-noise test supported in $\{s > t\}$. -/
theorem integral_mul_whiteNoise_eq_zero_of_future {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hY2 : MemLp Y 2 μ) :
    ∫ om, Y om * W ψ om ∂μ = 0 := by
  have hind : IndepFun Y (W ψ) μ :=
    (indepFun_of_indep_indicator (hind_fut t ht ψ hψ hsupp) hYm).symm
  rw [hind.integral_fun_mul_eq_mul_integral hY2.aestronglyMeasurable
    (hW.memLp_two ψ).aestronglyMeasurable, hW.integral_eq_zero ψ hψ, mul_zero]

private lemma integral_mul_whiteNoise_sq_of_future {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hYb : MemLp Y ⊤ μ) :
    ∫ om, Y om * (W ψ om) ^ 2 ∂μ =
      (∫ om, Y om ∂μ) * ∫ z, (ψ z) ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  have hind1 : IndepFun Y (W ψ) μ :=
    (indepFun_of_indep_indicator (hind_fut t ht ψ hψ hsupp) hYm).symm
  have hind2 : IndepFun Y (fun om ↦ (W ψ om) ^ 2) μ := by
    simpa [Function.comp_def] using hind1.comp measurable_id (measurable_id.pow_const 2)
  have hsq_asm : AEStronglyMeasurable (fun om ↦ (W ψ om) ^ 2) μ :=
    (hW.memLp_two ψ).aestronglyMeasurable.pow 2
  rw [hind2.integral_fun_mul_eq_mul_integral hYb.aestronglyMeasurable hsq_asm]
  congr 1
  simpa only [sq] using hW.integral_mul_eq ψ ψ hψ hψ

/-- Factorization $\mathbb{E}[Y\,W(\psi_1) W(\psi_2)] = \mathbb{E}[Y]\,\langle \psi_1,
\psi_2\rangle$ for bounded $\mathcal{F}_t$-measurable $Y$ and future tests $\psi_1, \psi_2$
supported on $\{s > t\}$, proved via polarization using single-test independence. -/
theorem integral_mul_whiteNoise_mul_whiteNoise_of_future {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure)
    (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure)
    (hsupp₁ : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ₁ z = 0)
    (hsupp₂ : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ₂ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hYb : MemLp Y ⊤ μ) :
    ∫ om, Y om * (W ψ₁ om * W ψ₂ om) ∂μ =
      (∫ om, Y om ∂μ) * ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure := by
  let ψp := ψ₁ + ψ₂
  let ψm := ψ₁ - ψ₂
  have hψp : MemLp ψp 2 posHalfLineSpaceTimeMeasure := h₁.add h₂
  have hψm : MemLp ψm 2 posHalfLineSpaceTimeMeasure := h₁.sub h₂
  have hsp : ∀ z : ℝ × ℝ, z.1 ≤ t → ψp z = 0 := fun z hz ↦ by
    simp [ψp, hsupp₁ z hz, hsupp₂ z hz]
  have hsm : ∀ z : ℝ × ℝ, z.1 ≤ t → ψm z = 0 := fun z hz ↦ by
    simp [ψm, hsupp₁ z hz, hsupp₂ z hz]
  have hae : (fun om ↦ Y om * (W ψ₁ om * W ψ₂ om)) =ᵐ[μ]
      fun om ↦ (1 / 4 : ℝ) * (Y om * (W ψp om) ^ 2 - Y om * (W ψm om) ^ 2) := by
    filter_upwards [hW.map_add ψ₁ ψ₂ h₁ h₂, whiteNoise_map_sub hW h₁ h₂]
      with om hadd hsub
    dsimp only [ψp, ψm]
    rw [hadd, hsub, Pi.add_apply, Pi.sub_apply]; ring
  have hint_p : Integrable (fun om ↦ Y om * (W ψp om) ^ 2) μ := by
    have hsq : MemLp (fun om ↦ (W ψp om) ^ 2) 1 μ := by
      simpa only [sq] using (hW.memLp_two ψp).fun_mul (hW.memLp_two ψp)
    exact memLp_one_iff_integrable.mp (hYb.fun_mul hsq)
  have hint_m : Integrable (fun om ↦ Y om * (W ψm om) ^ 2) μ := by
    have hsq : MemLp (fun om ↦ (W ψm om) ^ 2) 1 μ := by
      simpa only [sq] using (hW.memLp_two ψm).fun_mul (hW.memLp_two ψm)
    exact memLp_one_iff_integrable.mp (hYb.fun_mul hsq)
  rw [integral_congr_ae hae, integral_const_mul, integral_sub hint_p hint_m,
    integral_mul_whiteNoise_sq_of_future hW hind_fut ht hψp hsp hYm hYb,
    integral_mul_whiteNoise_sq_of_future hW hind_fut ht hψm hsm hYm hYb,
    ← mul_sub, ← integral_sub hψp.integrable_sq hψm.integrable_sq, ← mul_assoc,
    mul_comm (1 / 4 : ℝ), mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [ψp, ψm, Pi.add_apply, Pi.sub_apply]; ring

end RectKernelsAndIndependence

section WalshConstruction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private structure LineWalshDetGen (T : ℝ) where
  ψ : ℝ × ℝ → ℝ
  hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure
  hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0

private structure LineWalshRectGen (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (T : ℝ) where
  a : ℝ
  b : ℝ
  φ : ℝ → ℝ
  Y : Ω → ℝ
  ha : 0 ≤ a
  hab : a ≤ b
  hbT : b ≤ T
  hφ : MemLp φ 2 (volume : Measure ℝ)
  hYm : Measurable[ℱ a] Y
  hYb : MemLp Y ⊤ μ

private abbrev LineWalshGen (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (T : ℝ) :=
  LineWalshDetGen T ⊕ LineWalshRectGen ℱ μ T

private noncomputable def lineWalshGenFun {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    (g : LineWalshGen ℱ μ T) : (ℝ × ℝ) × Ω → ℝ :=
  match g with
  | Sum.inl d => fun p ↦ d.ψ p.1
  | Sum.inr r => fun p ↦ if r.a < p.1.1 ∧ p.1.1 ≤ r.b then r.φ p.1.2 * r.Y p.2 else 0

private lemma lineWalshGenFun_memLp {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} (g : LineWalshGen ℱ μ T) :
    MemLp (lineWalshGenFun g) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  cases g with
  | inl d => exact d.hψ.comp_fst μ
  | inr r => exact memLp_rectProd r.a r.b r.hφ (r.hYb.mono_exponent le_top)

private noncomputable def lineWalshGenToSub {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} (g : LineWalshGen ℱ μ T) :
    lineWalshPredictableSubspace μ ℱ T := by
  refine ⟨(lineWalshGenFun_memLp g).toLp (lineWalshGenFun g), Submodule.le_topologicalClosure _
    (Submodule.subset_span ?_)⟩
  cases g with
  | inl d =>
    exact Or.inl ⟨d.ψ, d.hψ, lineWalshGenFun_memLp (ℱ := ℱ) (Sum.inl d), d.hsupp, rfl⟩
  | inr r =>
    exact Or.inr ⟨r.a, r.b, r.φ, r.Y, lineWalshGenFun_memLp (Sum.inr r),
      r.ha, r.hab, r.hbT, r.hφ, r.hYm, r.hYb, rfl⟩

private noncomputable def lineWalshGenOutFun {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (g : LineWalshGen ℱ μ T) : Ω → ℝ :=
  match g with
  | Sum.inl d => W d.ψ
  | Sum.inr r => fun om ↦ r.Y om * W (rectKernel r.a r.b r.φ) om

private lemma lineWalshGenOutFun_memLp {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (g : LineWalshGen ℱ μ T) : MemLp (lineWalshGenOutFun W g) 2 μ := by
  cases g with
  | inl d => exact hW.memLp_two d.ψ
  | inr r => exact r.hYb.fun_mul (hW.memLp_two (rectKernel r.a r.b r.φ))

private noncomputable def lineWalshGenToL2 {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (g : LineWalshGen ℱ μ T) : Lp ℝ 2 μ :=
  (lineWalshGenOutFun_memLp hW g).toLp (lineWalshGenOutFun W g)

private lemma inner_lineWalshGen_det_rect {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (d : LineWalshDetGen T) (r : LineWalshRectGen ℱ μ T) :
    ∫ om, W d.ψ om * (r.Y om * W (rectKernel r.a r.b r.φ) om) ∂μ =
      (∫ om, r.Y om ∂μ) *
        ∫ z, d.ψ z * rectKernel r.a r.b r.φ z ∂posHalfLineSpaceTimeMeasure := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let ψ₁ : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ r.a then d.ψ z else 0
  let ψ₂ : ℝ × ℝ → ℝ := fun z ↦ if r.a < z.1 then d.ψ z else 0
  have hψ₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure := by
    have hs : MeasurableSet {z : ℝ × ℝ | z.1 ≤ r.a} :=
      measurableSet_le measurable_fst measurable_const
    refine (d.hψ.indicator hs.nullMeasurableSet).ae_eq (.of_forall fun z ↦ ?_)
    by_cases hz : z.1 ≤ r.a <;> simp [ψ₁, Set.indicator, hz]
  have hψ₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure := by
    have hs : MeasurableSet {z : ℝ × ℝ | r.a < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    refine (d.hψ.indicator hs.nullMeasurableSet).ae_eq (.of_forall fun z ↦ ?_)
    by_cases hz : r.a < z.1 <;> simp [ψ₂, Set.indicator, hz]
  have hsplit : d.ψ = ψ₁ + ψ₂ := by
    ext z; by_cases hz : z.1 ≤ r.a
    · simp [ψ₁, ψ₂, hz, not_lt.mpr hz]
    · simp [ψ₁, ψ₂, hz, not_le.mp hz]
  have hrect_lp : MemLp (rectKernel r.a r.b r.φ) 2 posHalfLineSpaceTimeMeasure :=
    memLp_rectKernel r.a r.b r.hφ
  have hrect_supp : ∀ z : ℝ × ℝ, z.1 ≤ r.a → rectKernel r.a r.b r.φ z = 0 :=
    fun z hz ↦ by simp [rectKernel, not_lt.mpr hz]
  have hae : (fun om ↦ W d.ψ om * (r.Y om * W (rectKernel r.a r.b r.φ) om)) =ᵐ[μ]
      fun om ↦ (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om +
        r.Y om * (W ψ₂ om * W (rectKernel r.a r.b r.φ) om) := by
    have hadd := hW.map_add ψ₁ ψ₂ hψ₁ hψ₂
    rw [← hsplit] at hadd
    filter_upwards [hadd] with om hom
    simp only [hom, Pi.add_apply]; ring
  have hint1 : Integrable (fun om ↦ (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om) μ :=
    ((r.hYb.fun_mul (hW.memLp_two ψ₁) : MemLp _ 2 μ)).integrable_mul
      (hW.memLp_two (rectKernel r.a r.b r.φ))
  have hint2 :
      Integrable (fun om ↦ r.Y om * (W ψ₂ om * W (rectKernel r.a r.b r.φ) om)) μ := by
    have hprod : MemLp (fun om ↦ W ψ₂ om * W (rectKernel r.a r.b r.φ) om) 1 μ :=
      (hW.memLp_two ψ₂).fun_mul (hW.memLp_two (rectKernel r.a r.b r.φ))
    exact memLp_one_iff_integrable.mp (r.hYb.fun_mul hprod)
  obtain ⟨Z, hZm, hZae⟩ :=
    hcausal r.a r.ha ψ₁ hψ₁ fun z hz ↦ by simp [ψ₁, not_le.mpr hz]
  have hzero1 : ∫ om, (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om ∂μ = 0 := by
    have hcongr : (fun om ↦ (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om) =ᵐ[μ]
        fun om ↦ (r.Y om * Z om) * W (rectKernel r.a r.b r.φ) om := by
      filter_upwards [hZae] with om hom; rw [hom]
    rw [integral_congr_ae hcongr]
    exact integral_mul_whiteNoise_eq_zero_of_future hW hind_fut r.ha hrect_lp hrect_supp
      (r.hYm.mul hZm) (r.hYb.fun_mul ((hW.memLp_two ψ₁).ae_eq hZae))
  rw [integral_congr_ae hae, integral_add hint1 hint2, hzero1, zero_add,
    integral_mul_whiteNoise_mul_whiteNoise_of_future hW hind_fut r.ha hψ₂ hrect_lp
      (fun z hz ↦ by simp [ψ₂, not_lt.mpr hz]) hrect_supp r.hYm r.hYb]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : r.a < z.1 ∧ z.1 ≤ r.b
  · simp [ψ₂, rectKernel, hz]
  · simp [rectKernel, hz]

private lemma inner_lineWalshGen_rect_rect_le {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (r₁ r₂ : LineWalshRectGen ℱ μ T) (hle : r₁.a ≤ r₂.a) :
    ∫ om, (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) *
        (r₂.Y om * W (rectKernel r₂.a r₂.b r₂.φ) om) ∂μ =
      (∫ om, r₁.Y om * r₂.Y om ∂μ) *
        ∫ z, rectKernel r₁.a r₁.b r₁.φ z * rectKernel r₂.a r₂.b r₂.φ z
          ∂posHalfLineSpaceTimeMeasure := by
  let c : ℝ := min r₁.b r₂.a
  let ψ₁ : ℝ × ℝ → ℝ := rectKernel r₁.a c r₁.φ
  let ψ₂ : ℝ × ℝ → ℝ := rectKernel c r₁.b r₁.φ
  let ψ₃ : ℝ × ℝ → ℝ := rectKernel r₂.a r₂.b r₂.φ
  have hψ₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure := memLp_rectKernel r₁.a c r₁.hφ
  have hψ₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure := memLp_rectKernel c r₁.b r₁.hφ
  have hψ₃ : MemLp ψ₃ 2 posHalfLineSpaceTimeMeasure := memLp_rectKernel r₂.a r₂.b r₂.hφ
  have hsplit : rectKernel r₁.a r₁.b r₁.φ = ψ₁ + ψ₂ := by
    ext z; dsimp only [rectKernel, ψ₁, ψ₂, Pi.add_apply]
    by_cases h0 : r₁.a < z.1 ∧ z.1 ≤ r₁.b
    · rw [ite_eq_left h0]
      by_cases hc : z.1 ≤ c
      · have h1 : r₁.a < z.1 ∧ z.1 ≤ c := ⟨h0.1, hc⟩
        have h2 : ¬ (c < z.1 ∧ z.1 ≤ r₁.b) := fun h ↦ not_lt.mpr hc h.1
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · have h1 : ¬ (r₁.a < z.1 ∧ z.1 ≤ c) := fun h ↦ hc h.2
        have h2 : c < z.1 ∧ z.1 ≤ r₁.b := ⟨not_le.mp hc, h0.2⟩
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    · have h1 : ¬ (r₁.a < z.1 ∧ z.1 ≤ c) :=
        fun h ↦ h0 ⟨h.1, h.2.trans (min_le_left _ _)⟩
      have h2 : ¬ (c < z.1 ∧ z.1 ≤ r₁.b) :=
        fun h ↦ h0 ⟨lt_of_le_of_lt (le_min r₁.hab hle) h.1, h.2⟩
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hY12m : Measurable[ℱ r₂.a] (fun om ↦ r₁.Y om * r₂.Y om) :=
    (r₁.hYm.mono (ℱ.mono hle) le_rfl).mul r₂.hYm
  have hY12b : MemLp (fun om ↦ r₁.Y om * r₂.Y om) ⊤ μ := r₁.hYb.fun_mul r₂.hYb
  have hsupp₃ : ∀ z : ℝ × ℝ, z.1 ≤ r₂.a → ψ₃ z = 0 :=
    fun z hz ↦ by simp [ψ₃, not_lt.mpr hz]
  have hae : (fun om ↦
        (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) * (r₂.Y om * W ψ₃ om)) =ᵐ[μ]
      fun om ↦ ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om +
        (r₁.Y om * r₂.Y om) * (W ψ₂ om * W ψ₃ om) := by
    have hadd := hW.map_add ψ₁ ψ₂ hψ₁ hψ₂
    rw [← hsplit] at hadd
    filter_upwards [hadd] with om hom
    simp only [hom, Pi.add_apply]; ring
  have hint1 : Integrable (fun om ↦ ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om) μ :=
    ((hY12b.fun_mul (hW.memLp_two ψ₁) : MemLp _ 2 μ)).integrable_mul (hW.memLp_two ψ₃)
  have hint2 : Integrable (fun om ↦ (r₁.Y om * r₂.Y om) * (W ψ₂ om * W ψ₃ om)) μ :=
    memLp_one_iff_integrable.mp
      (hY12b.fun_mul ((hW.memLp_two ψ₂).fun_mul (hW.memLp_two ψ₃) : MemLp _ 1 μ))
  obtain ⟨Z, hZm, hZae⟩ := hcausal r₂.a r₂.ha ψ₁ hψ₁ fun z hz ↦ by
    have : ¬ z.1 ≤ c := not_le.mpr (lt_of_le_of_lt (min_le_right _ _) hz)
    simp [ψ₁, this]
  have hzero1 : ∫ om, ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om ∂μ = 0 := by
    have hcongr : (fun om ↦ ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om) =ᵐ[μ]
        fun om ↦ ((r₁.Y om * r₂.Y om) * Z om) * W ψ₃ om := by
      filter_upwards [hZae] with om hom; rw [hom]
    rw [integral_congr_ae hcongr]
    exact integral_mul_whiteNoise_eq_zero_of_future hW hind_fut r₂.ha hψ₃ hsupp₃
      (hY12m.mul hZm) (hY12b.fun_mul ((hW.memLp_two ψ₁).ae_eq hZae))
  have hsupp₂ : ∀ z : ℝ × ℝ, z.1 ≤ r₂.a → ψ₂ z = 0 := fun z hz ↦ by
    dsimp only [ψ₂, rectKernel, c]
    by_cases hbr : r₁.b ≤ r₂.a
    · have hnot : ¬ (min r₁.b r₂.a < z.1 ∧ z.1 ≤ r₁.b) := by
        rw [min_eq_left hbr]; intro h; linarith [h.1, h.2]
      exact ite_eq_right hnot
    · have hnot : ¬ (min r₁.b r₂.a < z.1 ∧ z.1 ≤ r₁.b) := by
        rw [min_eq_right (le_of_not_ge hbr)]; intro h; linarith [h.1, hz]
      exact ite_eq_right hnot
  rw [integral_congr_ae hae, integral_add hint1 hint2, hzero1, zero_add,
    integral_mul_whiteNoise_mul_whiteNoise_of_future hW hind_fut r₂.ha hψ₂ hψ₃
      hsupp₂ hsupp₃ hY12m hY12b]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : r₂.a < z.1 ∧ z.1 ≤ r₂.b
  · have hnot1 : ¬ (r₁.a < z.1 ∧ z.1 ≤ c) :=
      fun h ↦ not_lt.mpr (h.2.trans (min_le_right _ _)) hz.1
    have heq : rectKernel r₁.a r₁.b r₁.φ z = ψ₂ z := by
      rw [hsplit, Pi.add_apply]; simp [ψ₁, hnot1]
    rw [heq]
  · simp [ψ₃, hz]

private lemma inner_lineWalshGen_eq {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (g₁ g₂ : LineWalshGen ℱ μ T) :
    inner ℝ (lineWalshGenToL2 hW g₁) (lineWalshGenToL2 hW g₂) =
      inner ℝ (lineWalshGenToSub g₁) (lineWalshGenToSub g₂) := by
  have hlhs : inner ℝ (lineWalshGenToL2 hW g₁) (lineWalshGenToL2 hW g₂) =
      ∫ om, lineWalshGenOutFun W g₁ om * lineWalshGenOutFun W g₂ om ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(lineWalshGenOutFun_memLp hW g₁).coeFn_toLp,
      (lineWalshGenOutFun_memLp hW g₂).coeFn_toLp] with om h1 h2
    dsimp only [lineWalshGenToL2]
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hrhs : inner ℝ (lineWalshGenToSub g₁) (lineWalshGenToSub g₂) =
      ∫ p, lineWalshGenFun g₁ p * lineWalshGenFun g₂ p
        ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
    change inner ℝ (lineWalshGenToSub g₁).1 (lineWalshGenToSub g₂).1 = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(lineWalshGenFun_memLp g₁).coeFn_toLp,
      (lineWalshGenFun_memLp g₂).coeFn_toLp] with p h1 h2
    dsimp only [lineWalshGenToSub]
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  rw [hlhs, hrhs]
  cases g₁ with
  | inl d₁ =>
    cases g₂ with
    | inl d₂ =>
      dsimp only [lineWalshGenOutFun, lineWalshGenFun]
      have hprod : (fun p : (ℝ × ℝ) × Ω ↦ d₁.ψ p.1 * d₂.ψ p.1) =
          fun p ↦ (d₁.ψ p.1 * d₂.ψ p.1) * (1 : ℝ) := funext fun _ ↦ (mul_one _).symm
      rw [hW.integral_mul_eq d₁.ψ d₂.ψ d₁.hψ d₂.hψ, hprod,
        integral_prod_mul (f := fun z ↦ d₁.ψ z * d₂.ψ z) (g := fun _ : Ω ↦ (1 : ℝ))]
      simp
    | inr r₂ =>
      have hprod : (fun p : (ℝ × ℝ) × Ω ↦
          lineWalshGenFun (Sum.inl d₁ : LineWalshGen ℱ μ T) p *
            lineWalshGenFun (Sum.inr r₂) p) =
          fun p ↦ (d₁.ψ p.1 * rectKernel r₂.a r₂.b r₂.φ p.1) * r₂.Y p.2 := by
        ext ⟨z, om⟩; dsimp only [lineWalshGenFun, rectKernel]
        by_cases hz : r₂.a < z.1 ∧ z.1 ≤ r₂.b <;> simp [hz, mul_assoc]
      dsimp only [lineWalshGenOutFun]
      rw [hprod, integral_prod_mul (f := fun z ↦ d₁.ψ z * rectKernel r₂.a r₂.b r₂.φ z)
        (g := r₂.Y), mul_comm]
      exact inner_lineWalshGen_det_rect hW hcausal hind_fut d₁ r₂
  | inr r₁ =>
    cases g₂ with
    | inl d₂ =>
      have hprod : (fun p : (ℝ × ℝ) × Ω ↦
          lineWalshGenFun (Sum.inr r₁) p *
            lineWalshGenFun (Sum.inl d₂ : LineWalshGen ℱ μ T) p) =
          fun p ↦ (d₂.ψ p.1 * rectKernel r₁.a r₁.b r₁.φ p.1) * r₁.Y p.2 := by
        ext ⟨z, om⟩; dsimp only [lineWalshGenFun, rectKernel]
        by_cases hz : r₁.a < z.1 ∧ z.1 ≤ r₁.b <;> simp [hz]; ring
      dsimp only [lineWalshGenOutFun]
      rw [hprod, integral_prod_mul (f := fun z ↦ d₂.ψ z * rectKernel r₁.a r₁.b r₁.φ z)
        (g := r₁.Y), mul_comm]
      have hcomm :
          (∫ om, (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) * W d₂.ψ om ∂μ) =
          ∫ om, W d₂.ψ om * (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) ∂μ :=
        integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      rw [hcomm]
      exact inner_lineWalshGen_det_rect hW hcausal hind_fut d₂ r₁
    | inr r₂ =>
      have hprod : (fun p : (ℝ × ℝ) × Ω ↦
          lineWalshGenFun (Sum.inr r₁) p * lineWalshGenFun (Sum.inr r₂) p) =
          fun p ↦ (rectKernel r₁.a r₁.b r₁.φ p.1 * rectKernel r₂.a r₂.b r₂.φ p.1) *
            (r₁.Y p.2 * r₂.Y p.2) := by
        ext ⟨z, om⟩; dsimp only [lineWalshGenFun, rectKernel]
        by_cases h1 : r₁.a < z.1 ∧ z.1 ≤ r₁.b <;>
          by_cases h2 : r₂.a < z.1 ∧ z.1 ≤ r₂.b <;>
          simp [h1, h2]; ring
      dsimp only [lineWalshGenOutFun]
      rw [hprod, integral_prod_mul
        (f := fun z ↦ rectKernel r₁.a r₁.b r₁.φ z * rectKernel r₂.a r₂.b r₂.φ z)
        (g := fun om ↦ r₁.Y om * r₂.Y om), mul_comm]
      rcases le_total r₁.a r₂.a with hle | hle
      · exact inner_lineWalshGen_rect_rect_le hW hcausal hind_fut r₁ r₂ hle
      · have h1 : (∫ om, (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) *
            (r₂.Y om * W (rectKernel r₂.a r₂.b r₂.φ) om) ∂μ) =
            ∫ om, (r₂.Y om * W (rectKernel r₂.a r₂.b r₂.φ) om) *
              (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) ∂μ :=
          integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
        have h2 : (∫ om, r₁.Y om * r₂.Y om ∂μ) = ∫ om, r₂.Y om * r₁.Y om ∂μ :=
          integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
        have h3 : (∫ z, rectKernel r₁.a r₁.b r₁.φ z * rectKernel r₂.a r₂.b r₂.φ z
            ∂posHalfLineSpaceTimeMeasure) =
            ∫ z, rectKernel r₂.a r₂.b r₂.φ z * rectKernel r₁.a r₁.b r₁.φ z
              ∂posHalfLineSpaceTimeMeasure :=
          integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
        rw [h1, h2, h3]
        exact inner_lineWalshGen_rect_rect_le hW hcausal hind_fut r₂ r₁ hle

private lemma denseRange_lineWalshGenSpan {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} :
    DenseRange
      (Finsupp.linearCombination ℝ (lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T))) := by
  let S : Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) :=
    {u | (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2
          (posHalfLineSpaceTimeMeasure.prod μ)),
        (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
      ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
          2 (posHalfLineSpaceTimeMeasure.prod μ)),
        0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧
          Measurable[ℱ a] Y ∧ MemLp Y ⊤ μ ∧ u = h_lp.toLp _}
  let e := Finsupp.linearCombination ℝ (lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
  have himg : Subtype.val '' Set.range e = (Submodule.span ℝ S : Set _) := by
    have hcomp : Subtype.val '' Set.range e =
        (LinearMap.range ((lineWalshPredictableSubspace μ ℱ T).subtype.comp e) : Set _) := by
      ext x; simp [Set.mem_image, Set.mem_range]
    rw [hcomp]
    have hrange : LinearMap.range ((lineWalshPredictableSubspace μ ℱ T).subtype.comp e) =
        Submodule.span ℝ S := by
      rw [LinearMap.range_comp, Finsupp.range_linearCombination, Submodule.map_span]
      congr 1; ext u; constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        cases g with
        | inl d =>
          exact Or.inl
            ⟨d.ψ, d.hψ, lineWalshGenFun_memLp (ℱ := ℱ) (Sum.inl d), d.hsupp, rfl⟩
        | inr r => exact Or.inr ⟨r.a, r.b, r.φ, r.Y, lineWalshGenFun_memLp (Sum.inr r),
            r.ha, r.hab, r.hbT, r.hφ, r.hYm, r.hYb, rfl⟩
      · rintro (⟨ψ, hψ, h_lp, hsupp, rfl⟩ |
            ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYb, rfl⟩)
        · exact ⟨lineWalshGenToSub (Sum.inl ⟨ψ, hψ, hsupp⟩),
            ⟨Sum.inl ⟨ψ, hψ, hsupp⟩, rfl⟩, rfl⟩
        · exact ⟨lineWalshGenToSub (Sum.inr ⟨a, b, φ, Y, ha, hab, hbT, hφ, hYm, hYb⟩),
            ⟨Sum.inr ⟨a, b, φ, Y, ha, hab, hbT, hφ, hYm, hYb⟩, rfl⟩, rfl⟩
    exact congrArg SetLike.coe hrange
  intro x
  change x ∈ closure (Set.range e)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  change x.1 ∈ closure (Subtype.val '' Set.range e)
  rw [himg]
  exact x.2

/-- Linear $L^2$-isometry from `lineWalshPredictableSubspace μ ℱ T` into $L^2(\mu)$ associated to
any causal whole-line white noise `(μ, ℱ, W)` with independent future increments. -/
noncomputable def walshIsometryOf {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ) :
    lineWalshPredictableSubspace μ ℱ T →ₗᵢ[ℝ] Lp ℝ 2 μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let e := Finsupp.linearCombination ℝ (lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
  let f := Finsupp.linearCombination ℝ (lineWalshGenToL2 (ℱ := ℱ) (T := T) hW)
  refine f.extendOfIsometry (e := e) denseRange_lineWalshGenSpan fun c ↦ ?_
  have hsq : ‖f c‖ ^ 2 = ‖e c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
    rw [inner_lineWalshGen_eq hW hcausal hind_fut g₂ g₁]
  nlinarith [norm_nonneg (f c), norm_nonneg (e c)]

private lemma walshIsometryOf_integral_eq_zero {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (u : lineWalshPredictableSubspace μ ℱ T) :
    ∫ om, walshIsometryOf hW hcausal hind_fut u om ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp fun _ ↦ (1 : ℝ)
  have hint_eq : ∀ v : Lp ℝ 2 μ, (∫ om, v om ∂μ) = inner ℝ oneLp v := fun v ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with om hom
    dsimp only [oneLp]; rw [RCLike.inner_apply, conj_trivial, hom, mul_one]
  rw [hint_eq]
  let Φ : lineWalshPredictableSubspace μ ℱ T → ℝ :=
    fun x ↦ inner ℝ oneLp (walshIsometryOf hW hcausal hind_fut x)
  have hΦ_cont : Continuous Φ :=
    continuous_const.inner (walshIsometryOf hW hcausal hind_fut).continuous
  let e := Finsupp.linearCombination ℝ (lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
  refine denseRange_lineWalshGenSpan.induction_on
    u (isClosed_eq hΦ_cont continuous_const) fun c ↦ ?_
  change Φ (e c) = 0; dsimp only [Φ]
  have hval : walshIsometryOf hW hcausal hind_fut (e c) =
      Finsupp.linearCombination ℝ (lineWalshGenToL2 (ℱ := ℱ) (T := T) hW) c := by
    unfold walshIsometryOf
    exact LinearMap.extendOfIsometry_eq _ _ _ c
  rw [hval, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [real_inner_smul_right, ← hint_eq]
  have h0 : ∫ om, lineWalshGenToL2 (ℱ := ℱ) (T := T) hW g om ∂μ = 0 := by
    dsimp only [lineWalshGenToL2]
    rw [integral_congr_ae (lineWalshGenOutFun_memLp hW g).coeFn_toLp]
    cases g with
    | inl d => exact hW.integral_eq_zero d.ψ d.hψ
    | inr r =>
      exact integral_mul_whiteNoise_eq_zero_of_future hW hind_fut r.ha
        (memLp_rectKernel r.a r.b r.hφ)
        (fun z hz ↦ by simp [rectKernel, not_lt.mpr hz]) r.hYm (r.hYb.mono_exponent le_top)
  rw [h0, mul_zero]

/-- Whole-line Walsh stochastic integral operator induced by `walshIsometryOf`. -/
noncomputable def walshIntegralOf {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} (T : ℝ)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (H : ℝ × ℝ → Ω → ℝ) : Ω → ℝ :=
  @dite _ (IsLinePredictableWalshIntegrand μ ℱ T H) (Classical.propDecidable _)
    (fun h ↦ (walshIsometryOf (T := T) hW hcausal hind_fut
      ⟨h.choose.toLp (Function.uncurry H), h.choose_spec⟩ : Ω → ℝ))
    (fun _ ↦ 0)

private lemma toLp_eq_of_memLp_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hfg : f =ᵐ[ν] g) :
    hf.toLp f = hg.toLp g := by
  rw [Lp.ext_iff]
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hfg] with x h1 h2 h3
  exact (h1.trans h3).trans h2.symm

private lemma walshIntegralOf_toLp_eq {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    {u : lineWalshPredictableSubspace μ ℱ T}
    (hu : hH.choose.toLp (Function.uncurry H) = u.1) :
    walshIntegralOf T hW hcausal hind_fut H =
      (walshIsometryOf (T := T) hW hcausal hind_fut u : Ω → ℝ) := by
  rw [walshIntegralOf, dite_eq_left hH]
  have hsub : (⟨hH.choose.toLp (Function.uncurry H), hH.choose_spec⟩ :
      lineWalshPredictableSubspace μ ℱ T) = u := Subtype.ext hu
  rw [hsub]

/-- `walshIntegralOf` satisfies every axiom of `IsLineWalshIntegralFor`. -/
theorem isLineWalshIntegralFor_walshIntegralOf {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ) :
    IsLineWalshIntegralFor μ ℱ T W (walshIntegralOf T hW hcausal hind_fut) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let I := walshIsometryOf (ℱ := ℱ) (T := T) hW hcausal hind_fut
  have hgen :
      ∀ g : LineWalshGen ℱ μ T, I (lineWalshGenToSub g) = lineWalshGenToL2 hW g := fun g ↦ by
    dsimp only [I, walshIsometryOf]
    have h1 := LinearMap.extendOfIsometry_eq
      (f := Finsupp.linearCombination ℝ (lineWalshGenToL2 (ℱ := ℱ) (T := T) hW))
      (e := Finsupp.linearCombination ℝ (lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T)))
      denseRange_lineWalshGenSpan
      (fun c ↦ by
        let f := Finsupp.linearCombination ℝ (lineWalshGenToL2 (ℱ := ℱ) (T := T) hW)
        let e := Finsupp.linearCombination ℝ (lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
        have hsq : ‖f c‖ ^ 2 = ‖e c‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
            real_inner_smul_left, real_inner_smul_right]
          refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
          rw [inner_lineWalshGen_eq hW hcausal hind_fut g₂ g₁]
        nlinarith [norm_nonneg (f c), norm_nonneg (e c)])
      (Finsupp.single g 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using h1
  refine ⟨hW, hcausal, hind_fut, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ hsupp
    let d : LineWalshDetGen T := ⟨ψ, hψ, hsupp⟩
    let u := lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T) (Sum.inl d)
    have hH : IsLinePredictableWalshIntegrand μ ℱ T (fun z _ ↦ ψ z) :=
      ⟨lineWalshGenFun_memLp (Sum.inl d : LineWalshGen ℱ μ T), u.2⟩
    have hu : hH.choose.toLp (Function.uncurry fun z _ ↦ ψ z) = u.1 :=
      toLp_eq_of_memLp_eq _
        (lineWalshGenFun_memLp (Sum.inl d : LineWalshGen ℱ μ T)) EventuallyEq.rfl
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hH hu, hgen (Sum.inl d)]
    exact (lineWalshGenOutFun_memLp hW (Sum.inl d : LineWalshGen ℱ μ T)).coeFn_toLp
  · intro a b ha hab hbT φ hφ Y hYm hYb
    let r : LineWalshRectGen ℱ μ T := ⟨a, b, φ, Y, ha, hab, hbT, hφ, hYm, hYb⟩
    let u := lineWalshGenToSub (ℱ := ℱ) (μ := μ) (T := T) (Sum.inr r)
    have hH : IsLinePredictableWalshIntegrand μ ℱ T
        (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) :=
      ⟨lineWalshGenFun_memLp (Sum.inr r), u.2⟩
    have hu : hH.choose.toLp (Function.uncurry
        fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) = u.1 :=
      toLp_eq_of_memLp_eq _
        (lineWalshGenFun_memLp (Sum.inr r : LineWalshGen ℱ μ T)) EventuallyEq.rfl
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hH hu, hgen (Sum.inr r)]
    exact (lineWalshGenOutFun_memLp hW (Sum.inr r)).coeFn_toLp
  · intro H₁ H₂ h₁ h₂
    have hsum_lp : MemLp (Function.uncurry (H₁ + H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
      h₁.choose.add h₂.choose
    have hsum_eq : hsum_lp.toLp (Function.uncurry (H₁ + H₂)) =
        h₁.choose.toLp (Function.uncurry H₁) + h₂.choose.toLp (Function.uncurry H₂) := by
      rw [Lp.ext_iff]
      filter_upwards [hsum_lp.coeFn_toLp,
        Lp.coeFn_add (h₁.choose.toLp (Function.uncurry H₁))
          (h₂.choose.toLp (Function.uncurry H₂)),
        h₁.choose.coeFn_toLp, h₂.choose.coeFn_toLp] with p hp hadd h1 h2
      rw [hp, hadd, Pi.add_apply, h1, h2]; rfl
    have h12 : IsLinePredictableWalshIntegrand μ ℱ T (H₁ + H₂) :=
      ⟨hsum_lp, hsum_eq ▸ (lineWalshPredictableSubspace μ ℱ T).add_mem h₁.choose_spec
        h₂.choose_spec⟩
    let u₁ : lineWalshPredictableSubspace μ ℱ T := ⟨_, h₁.choose_spec⟩
    let u₂ : lineWalshPredictableSubspace μ ℱ T := ⟨_, h₂.choose_spec⟩
    have hu12 : h12.choose.toLp (Function.uncurry (H₁ + H₂)) = (u₁ + u₂).1 :=
      (toLp_eq_of_memLp_eq _ hsum_lp EventuallyEq.rfl).trans hsum_eq
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut h12 hu12,
      walshIntegralOf_toLp_eq hW hcausal hind_fut h₁ (u := u₁) rfl,
      walshIntegralOf_toLp_eq hW hcausal hind_fut h₂ (u := u₂) rfl, map_add]
    exact Lp.coeFn_add (I u₁) (I u₂)
  · intro c H hH
    have hsm_lp : MemLp (Function.uncurry (c • H)) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
      hH.choose.const_smul c
    have hsm_eq : hsm_lp.toLp (Function.uncurry (c • H)) =
        c • hH.choose.toLp (Function.uncurry H) := by
      rw [Lp.ext_iff]
      filter_upwards [hsm_lp.coeFn_toLp, Lp.coeFn_smul c (hH.choose.toLp (Function.uncurry H)),
        hH.choose.coeFn_toLp] with p hp hsm h1
      rw [hp, hsm, Pi.smul_apply, h1]; rfl
    have hcH : IsLinePredictableWalshIntegrand μ ℱ T (c • H) :=
      ⟨hsm_lp, hsm_eq ▸ (lineWalshPredictableSubspace μ ℱ T).smul_mem c hH.choose_spec⟩
    let u : lineWalshPredictableSubspace μ ℱ T := ⟨_, hH.choose_spec⟩
    have hcu : hcH.choose.toLp (Function.uncurry (c • H)) = (c • u).1 :=
      (toLp_eq_of_memLp_eq _ hsm_lp EventuallyEq.rfl).trans hsm_eq
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hcH hcu,
      walshIntegralOf_toLp_eq hW hcausal hind_fut hH (u := u) rfl, map_smul]
    exact Lp.coeFn_smul c (I u)
  · intro H hH
    let u : lineWalshPredictableSubspace μ ℱ T := ⟨_, hH.choose_spec⟩
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hH (u := u) rfl]
    refine ⟨Lp.memLp (I u), walshIsometryOf_integral_eq_zero hW hcausal hind_fut u, ?_⟩
    have hlhs : ∫ om, (I u om) ^ 2 ∂μ = ‖I u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun om ↦ by simp [sq])
    rw [hlhs, I.norm_map]
    change ‖hH.choose.toLp (Function.uncurry H)‖ ^ 2 = _
    rw [norm_sq_toLp_eq_integral_sq hH.choose]; rfl

end WalshConstruction

section CanonicalRealization

/-- Canonical Hilbert space $L^2((0, \infty) \times \mathbb{R})$ indexing the Gaussian
white-noise realization. -/
abbrev canonicalSpaceTimeL2 : Type := Lp ℝ 2 posHalfLineSpaceTimeMeasure

/-- Canonical sample space $\Omega_0 = L^2((0, \infty) \times \mathbb{R}) \to \mathbb{R}$ for the
centered space-time white noise. -/
abbrev canonicalWhiteNoiseSpace : Type := canonicalSpaceTimeL2 → ℝ

/-- Canonical centered Gaussian measure on `canonicalWhiteNoiseSpace` with inner-product covariance
kernel on `canonicalSpaceTimeL2`. -/
@[expose] noncomputable def canonicalWhiteNoiseMeasure : Measure canonicalWhiteNoiseSpace :=
  gaussianProcessLaw (0 : canonicalSpaceTimeL2 → ℝ) (fun u v ↦ inner ℝ u v)
    (isCovarianceKernel_inner (id : canonicalSpaceTimeL2 → canonicalSpaceTimeL2))

/-- Definitional formula for `canonicalWhiteNoiseMeasure`. -/
lemma canonicalWhiteNoiseMeasure_def :
    canonicalWhiteNoiseMeasure =
      gaussianProcessLaw (0 : canonicalSpaceTimeL2 → ℝ) (fun u v ↦ inner ℝ u v)
        (isCovarianceKernel_inner (id : canonicalSpaceTimeL2 → canonicalSpaceTimeL2)) := rfl

/-- `canonicalWhiteNoiseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalWhiteNoiseMeasure :
    IsProbabilityMeasure canonicalWhiteNoiseMeasure :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

private noncomputable def toCanonicalL2 (φ : ℝ × ℝ → ℝ) : canonicalSpaceTimeL2 :=
  by classical exact if h : MemLp φ 2 posHalfLineSpaceTimeMeasure then h.toLp φ else 0

private lemma toCanonicalL2_eq_toLp {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) :
    toCanonicalL2 φ = hφ.toLp φ := by
  classical
  simp [toCanonicalL2, hφ]

/-- Canonical whole-line space-time white noise evaluation $W(\varphi)(\omega) = \omega(\varphi)$
on `canonicalWhiteNoiseSpace` (evaluated at $0$ when $\varphi \notin L^2$). -/
@[expose] noncomputable def canonicalWhiteNoise (φ : ℝ × ℝ → ℝ)
    (ω : canonicalWhiteNoiseSpace) : ℝ :=
  by classical exact ω (if h : MemLp φ 2 posHalfLineSpaceTimeMeasure then h.toLp φ else 0)

/-- Definitional formula for `canonicalWhiteNoise`. -/
lemma canonicalWhiteNoise_def (φ : ℝ × ℝ → ℝ) (ω : canonicalWhiteNoiseSpace) :
    canonicalWhiteNoise φ ω =
      @dite _ (MemLp φ 2 posHalfLineSpaceTimeMeasure) (Classical.propDecidable _)
        (fun h ↦ ω (h.toLp φ)) (fun _ ↦ ω 0) := by
  classical
  dsimp only [canonicalWhiteNoise]
  split_ifs with h <;> rfl

/-- Evaluation of `canonicalWhiteNoise` on $L^2((0, \infty) \times \mathbb{R})$ test functions. -/
@[simp, grind =] lemma canonicalWhiteNoise_apply {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) (ω : canonicalWhiteNoiseSpace) :
    canonicalWhiteNoise φ ω = ω (hφ.toLp φ) := by
  classical
  simp [canonicalWhiteNoise, hφ]

private lemma canonicalWhiteNoise_eq_toCanonicalL2 (φ : ℝ × ℝ → ℝ) :
    canonicalWhiteNoise φ = fun ω ↦ ω (toCanonicalL2 φ) := by
  classical
  ext ω; rfl

private lemma measurable_canonicalWhiteNoise (φ : ℝ × ℝ → ℝ) :
    Measurable (canonicalWhiteNoise φ) := by
  rw [canonicalWhiteNoise_eq_toCanonicalL2]
  exact measurable_pi_apply _

/-- `canonicalWhiteNoise` under `canonicalWhiteNoiseMeasure` satisfies
`IsLineSpaceTimeWhiteNoise`. -/
theorem isLineSpaceTimeWhiteNoise_canonical :
    IsLineSpaceTimeWhiteNoise canonicalWhiteNoiseMeasure canonicalWhiteNoise := by
  classical
  let H := canonicalSpaceTimeL2
  let K : H → H → ℝ := fun u v ↦ inner ℝ u v
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner (id : H → H)
  let μ0 : Measure (H → ℝ) := gaussianProcessLaw (0 : H → ℝ) K hK
  have hμ : canonicalWhiteNoiseMeasure = μ0 := canonicalWhiteNoiseMeasure_def
  rw [hμ]
  have hgp : IsGaussianProcess canonicalWhiteNoise μ0 := by
    have heq : canonicalWhiteNoise = (fun u (om : H → ℝ) ↦ om u) ∘ toCanonicalL2 := by
      ext φ ω; exact congrFun (canonicalWhiteNoise_eq_toCanonicalL2 φ) ω
    rw [heq]
    exact (isGaussianProcess_eval_gaussianProcessLaw (0 : H → ℝ) K hK).comp_right toCanonicalL2
  have hmean : ∀ u : H, ∫ om, om u ∂μ0 = 0 :=
    fun u ↦ integral_eval_gaussianProcessLaw 0 K hK u
  have hlp : ∀ a : H, MemLp (fun om : H → ℝ ↦ om a) 2 μ0 := fun a ↦
    ((isGaussianProcess_eval_gaussianProcessLaw 0 K hK).hasGaussianLaw_eval a).memLp_two
  have hmul : ∀ u v : H, ∫ om, om u * om v ∂μ0 = inner ℝ u v := fun u v ↦ by
    have hcov := covariance_eq_sub (hlp u) (hlp v)
    rw [hmean u, zero_mul, sub_zero, covariance_eval_gaussianProcessLaw 0 K hK u v] at hcov
    simpa [Pi.mul_apply, K] using hcov.symm
  have hi : ∀ a b : H, Integrable (fun om : H → ℝ ↦ om a * om b) μ0 := fun a b ↦
    (hlp a).integrable_mul (hlp b)
  have hsum_sq : ∀ {n : ℕ} (c : Fin n → ℝ) (u : Fin n → H),
      ∫ om, (∑ i : Fin n, c i * om (u i)) ^ 2 ∂μ0 =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * inner ℝ (u i) (u j) := fun c u ↦ by
    have hexp : ∀ om : H → ℝ, (∑ i, c i * om (u i)) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (om (u i) * om (u j)) := fun om ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hmul]
  have hzero_sq : ∀ {f : (H → ℝ) → ℝ}, MemLp f 2 μ0 →
      (∫ om, f om ^ 2 ∂μ0 = 0) → f =ᵐ[μ0] 0 :=
    fun hf h0 ↦ by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp h0
      filter_upwards [hae] with om hom; exact sq_eq_zero_iff.mp hom
  refine ⟨hgp, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : toCanonicalL2 0 = 0 := by
      rw [toCanonicalL2_eq_toLp MemLp.zero]
      exact Lp.ext ((MemLp.coeFn_toLp MemLp.zero).trans (Lp.coeFn_zero ℝ 2 _).symm)
    rw [canonicalWhiteNoise_eq_toCanonicalL2]
    exact hzero_sq (hlp _) (by simp [h0, sq, hmul])
  · intro φ₁ φ₂ h₁ h₂
    have hadd : toCanonicalL2 (φ₁ + φ₂) = toCanonicalL2 φ₁ + toCanonicalL2 φ₂ := by
      rw [toCanonicalL2_eq_toLp (h₁.add h₂), toCanonicalL2_eq_toLp h₁,
        toCanonicalL2_eq_toLp h₂]
      exact MemLp.toLp_add h₁ h₂
    have hzero := hzero_sq ((hlp (toCanonicalL2 (φ₁ + φ₂))).sub
        ((hlp (toCanonicalL2 φ₁)).add (hlp (toCanonicalL2 φ₂)))) (by
      let u := toCanonicalL2 φ₁; let v := toCanonicalL2 φ₂
      let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
      let p : Fin 3 → H := fun i ↦ if i = 0 then u + v else if i = 1 then u else v
      have hfn : (fun om : H → ℝ ↦
          (om (toCanonicalL2 (φ₁ + φ₂)) -
            (om (toCanonicalL2 φ₁) + om (toCanonicalL2 φ₂))) ^ 2) =
          fun om ↦ (∑ i : Fin 3, c i * om (p i)) ^ 2 := funext fun om ↦ by
        simp only [hadd, Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ om, (om (toCanonicalL2 (φ₁ + φ₂)) -
        (om (toCanonicalL2 φ₁) + om (toCanonicalL2 φ₂))) ^ 2 ∂μ0 = 0
      rw [hfn, hsum_sq c p]
      simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false,
        inner_add_left, inner_add_right, real_inner_comm v u]
      ring)
    simp_rw [canonicalWhiteNoise_eq_toCanonicalL2]
    filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
  · intro c φ hφ
    have hsm : toCanonicalL2 (c • φ) = c • toCanonicalL2 φ := by
      rw [toCanonicalL2_eq_toLp (hφ.const_smul c), toCanonicalL2_eq_toLp hφ]
      exact MemLp.toLp_const_smul c hφ
    have hzero := hzero_sq
        ((hlp (toCanonicalL2 (c • φ))).sub ((hlp (toCanonicalL2 φ)).const_mul c)) (by
      let u := toCanonicalL2 φ
      let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -c
      let p : Fin 2 → H := fun i ↦ if i = 0 then c • u else u
      have hfn : (fun om : H → ℝ ↦
          (om (toCanonicalL2 (c • φ)) - c * om (toCanonicalL2 φ)) ^ 2) =
          fun om ↦ (∑ i : Fin 2, a i * om (p i)) ^ 2 := funext fun om ↦ by
        simp only [hsm, Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ om, (om (toCanonicalL2 (c • φ)) - c * om (toCanonicalL2 φ)) ^ 2 ∂μ0 = 0
      rw [hfn, hsum_sq a p]
      simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring)
    simp_rw [canonicalWhiteNoise_eq_toCanonicalL2]
    filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
  · intro φ _
    rw [canonicalWhiteNoise_eq_toCanonicalL2]
    exact hmean (toCanonicalL2 φ)
  · intro φ₁ φ₂ h₁ h₂
    rw [canonicalWhiteNoise_eq_toCanonicalL2 φ₁, canonicalWhiteNoise_eq_toCanonicalL2 φ₂,
      hmul, toCanonicalL2_eq_toLp h₁, toCanonicalL2_eq_toLp h₂, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z hz₁ hz₂
    simp [hz₁, hz₂, mul_comm]

private abbrev LinePastTest (t : ℝ) : Type :=
  {ψ : ℝ × ℝ → ℝ //
    MemLp ψ 2 posHalfLineSpaceTimeMeasure ∧ ∀ z : ℝ × ℝ, t < z.1 → ψ z = 0}

private lemma canonicalCausalSigma_mono {s t : ℝ} (hst : s ≤ t) :
    (if 0 ≤ s then
        ⨆ ψ : LinePastTest s, MeasurableSpace.comap (canonicalWhiteNoise ψ.1) inferInstance
      else ⊥) ≤
      if 0 ≤ t then
        ⨆ ψ : LinePastTest t, MeasurableSpace.comap (canonicalWhiteNoise ψ.1) inferInstance
      else ⊥ := by
  by_cases hs : 0 ≤ s
  · have ht : 0 ≤ t := hs.trans hst
    simp only [hs, ht, ↓reduceIte]
    exact iSup_le fun ψ ↦
      le_iSup_of_le ⟨ψ.1, ψ.2.1, fun z hz ↦ ψ.2.2 z (lt_of_le_of_lt hst hz)⟩ le_rfl
  · simp only [hs, ↓reduceIte]
    exact bot_le

private lemma canonicalCausalSigma_le (t : ℝ) :
    (if 0 ≤ t then
        ⨆ ψ : LinePastTest t, MeasurableSpace.comap (canonicalWhiteNoise ψ.1) inferInstance
      else ⊥) ≤ (inferInstance : MeasurableSpace canonicalWhiteNoiseSpace) := by
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    exact iSup_le fun ψ ↦ (measurable_canonicalWhiteNoise ψ.1).comap_le
  · simp only [ht, ↓reduceIte]
    exact bot_le

/-- Canonical causal filtration on `canonicalWhiteNoiseSpace` generated by `canonicalWhiteNoise`
tested against $L^2((0, \infty) \times \mathbb{R})$ kernels supported on $\{s \le t\}$ for
$t \ge 0$, and $\bot$ for $t < 0$. -/
@[expose] noncomputable def canonicalCausalFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace canonicalWhiteNoiseSpace) where
  seq t :=
    if 0 ≤ t then
      ⨆ ψ : {ψ : ℝ × ℝ → ℝ // MemLp ψ 2 posHalfLineSpaceTimeMeasure ∧
          ∀ z : ℝ × ℝ, t < z.1 → ψ z = 0},
        MeasurableSpace.comap (canonicalWhiteNoise ψ.1) inferInstance
    else ⊥
  mono' _ _ hst := by exact canonicalCausalSigma_mono hst
  le' t := by exact canonicalCausalSigma_le t

/-- Definitional characterization of `canonicalCausalFiltration` at time $t$. -/
lemma canonicalCausalFiltration_def (t : ℝ) :
    canonicalCausalFiltration t =
      if 0 ≤ t then
        ⨆ ψ : {ψ : ℝ × ℝ → ℝ // MemLp ψ 2 posHalfLineSpaceTimeMeasure ∧
            ∀ z : ℝ × ℝ, t < z.1 → ψ z = 0},
          MeasurableSpace.comap (canonicalWhiteNoise ψ.1) inferInstance
      else ⊥ := rfl

/-- Evaluation of `canonicalCausalFiltration` for $t \ge 0$. -/
@[simp, grind =] lemma canonicalCausalFiltration_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    canonicalCausalFiltration t =
      ⨆ ψ : {ψ : ℝ × ℝ → ℝ // MemLp ψ 2 posHalfLineSpaceTimeMeasure ∧
          ∀ z : ℝ × ℝ, t < z.1 → ψ z = 0},
        MeasurableSpace.comap (canonicalWhiteNoise ψ.1) inferInstance := by
  rw [canonicalCausalFiltration_def, ite_eq_left ht]

/-- `canonicalCausalFiltration` vanishes for $t < 0$. -/
@[simp, grind =] lemma canonicalCausalFiltration_of_neg {t : ℝ} (ht : t < 0) :
    canonicalCausalFiltration t = ⊥ := by
  rw [canonicalCausalFiltration_def, ite_eq_right (not_le.mpr ht)]

/-- Past white-noise tests supported on $\{s \le t\}$ are measurable with respect to
`canonicalCausalFiltration t`. -/
theorem canonicalCausalFiltration_causal_past (t : ℝ) (ht : 0 ≤ t) (ψ : ℝ × ℝ → ℝ)
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) :
    ∃ Y : canonicalWhiteNoiseSpace → ℝ,
      Measurable[canonicalCausalFiltration t] Y ∧
        canonicalWhiteNoise ψ =ᵐ[canonicalWhiteNoiseMeasure] Y := by
  refine ⟨canonicalWhiteNoise ψ, ?_, EventuallyEq.rfl⟩
  rw [canonicalCausalFiltration_of_nonneg ht]
  exact Measurable.of_comap_le (le_iSup_of_le (⟨ψ, hψ, hsupp⟩ : LinePastTest t) le_rfl)

/-- Future white-noise tests supported on $\{s > t\}$ are independent of every event in
`canonicalCausalFiltration t`. -/
theorem canonicalCausalFiltration_indep_future (t : ℝ) (ht : 0 ≤ t) (ψ : ℝ × ℝ → ℝ)
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0)
    (A : Set canonicalWhiteNoiseSpace) (hA : MeasurableSet[canonicalCausalFiltration t] A) :
    IndepFun (canonicalWhiteNoise ψ) (A.indicator fun _ ↦ (1 : ℝ))
      canonicalWhiteNoiseMeasure := by
  let X : Unit → canonicalWhiteNoiseSpace → ℝ := fun _ ↦ canonicalWhiteNoise ψ
  let Y : LinePastTest t → canonicalWhiteNoiseSpace → ℝ := fun φ ↦ canonicalWhiteNoise φ.1
  have hXY_gp : IsGaussianProcess (Sum.elim X Y) canonicalWhiteNoiseMeasure := by
    have hcomp := isLineSpaceTimeWhiteNoise_canonical.isGaussianProcess.comp_right
      (Sum.elim (fun _ : Unit ↦ ψ) (fun φ : LinePastTest t ↦ φ.1))
    refine hcomp.congr fun i ↦ ?_
    cases i with
    | inl _ => exact EventuallyEq.rfl
    | inr _ => exact EventuallyEq.rfl
  have hcov0 : ∀ (u : Unit) (φ : LinePastTest t),
      cov[X u, Y φ; canonicalWhiteNoiseMeasure] = 0 := fun _ φ ↦ by
    have hzero : (fun z : ℝ × ℝ ↦ ψ z * φ.1 z) = 0 := by
      ext z
      by_cases hz : z.1 ≤ t
      · simp [hsupp z hz]
      · simp [φ.2.2 z (not_le.mp hz)]
    dsimp only [X, Y]
    rw [isLineSpaceTimeWhiteNoise_canonical.covariance_eq hψ φ.2.1, hzero,
      Pi.zero_def, integral_zero]
  have hind_proc :
      IndepFun (fun (om : canonicalWhiteNoiseSpace) (_ : Unit) ↦ canonicalWhiteNoise ψ om)
        (fun om φ ↦ Y φ om) canonicalWhiteNoiseMeasure :=
    hXY_gp.indepFun_of_covariance_eq_zero
      (fun _ ↦ (measurable_canonicalWhiteNoise ψ).aemeasurable)
      (fun φ ↦ (measurable_canonicalWhiteNoise φ.1).aemeasurable) hcov0
  have hind_W : IndepFun (canonicalWhiteNoise ψ) (fun om (φ : LinePastTest t) ↦ Y φ om)
      canonicalWhiteNoiseMeasure := by
    simpa [Function.comp_def] using hind_proc.comp (measurable_pi_apply ()) measurable_id
  have hcomap :
      MeasurableSpace.comap (fun om (φ : LinePastTest t) ↦ Y φ om) MeasurableSpace.pi =
        canonicalCausalFiltration t := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, canonicalCausalFiltration_of_nonneg ht]
    exact iSup_congr fun φ ↦ MeasurableSpace.comap_comp
  have hA_meas : Measurable[canonicalCausalFiltration t] (A.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator hA
  exact indep_of_indep_of_le_right hind_W (hcomap ▸ hA_meas.comap_le)

/-- Canonical whole-line Walsh stochastic integral on `(canonicalWhiteNoiseSpace,
canonicalCausalFiltration, canonicalWhiteNoise)`. -/
noncomputable def canonicalWalshIntegral (T : ℝ) :
    (ℝ × ℝ → canonicalWhiteNoiseSpace → ℝ) → canonicalWhiteNoiseSpace → ℝ :=
  walshIntegralOf T isLineSpaceTimeWhiteNoise_canonical canonicalCausalFiltration_causal_past
    canonicalCausalFiltration_indep_future

/-- `canonicalWalshIntegral T` satisfies `IsLineWalshIntegralFor`. -/
theorem isLineWalshIntegralFor_canonical (T : ℝ) :
    IsLineWalshIntegralFor canonicalWhiteNoiseMeasure canonicalCausalFiltration T
      canonicalWhiteNoise (canonicalWalshIntegral T) :=
  isLineWalshIntegralFor_walshIntegralOf isLineSpaceTimeWhiteNoise_canonical
    canonicalCausalFiltration_causal_past canonicalCausalFiltration_indep_future

/-- **Universe-polymorphic canonical existence of a causal space-time white noise and its
adapted whole-line Walsh integral**: for every $T \in \mathbb{R}$ and universe $u$, there exists a
`[Nontrivial]` probability space $(\Omega, \mu)$ with filtration $\mathcal{F}$, space-time white
noise $W$, and Walsh integral $J$ satisfying `IsLineWalshIntegralFor μ ℱ T W J`. -/
theorem exists_canonical_isLineWalshIntegralFor.{u} (T : ℝ) :
    ∃ (Ω : Type u) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ)
      (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ), IsLineWalshIntegralFor μ ℱ T W J := by
  let Ω := ULift.{u, 0} canonicalWhiteNoiseSpace
  let e : Ω ≃ᵐ canonicalWhiteNoiseSpace := MeasurableEquiv.ulift
  let μ : Measure Ω := canonicalWhiteNoiseMeasure.comap e
  have hmp : MeasurePreserving e μ canonicalWhiteNoiseMeasure :=
    ⟨e.measurable, by
      rw [e.measurableEmbedding.map_comap]
      simp [e.surjective.range_eq]⟩
  let ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ (canonicalCausalFiltration t).comap e
      mono' := fun _ _ hst ↦ MeasurableSpace.comap_mono (canonicalCausalFiltration.mono hst)
      le' := fun t ↦ (MeasurableSpace.comap_mono (canonicalCausalFiltration.le t)).trans
        e.measurable.comap_le }
  let W : (ℝ × ℝ → ℝ) → Ω → ℝ := fun φ om ↦ canonicalWhiteNoise φ (e om)
  have hW : IsLineSpaceTimeWhiteNoise μ W := by
    have hcan := isLineSpaceTimeWhiteNoise_canonical
    have hgp : IsGaussianProcess W μ := by
      refine ⟨fun I ↦ ?_⟩
      have hlaw : (fun om ↦ I.restrict (W · om)) =
          (fun om₀ ↦ I.restrict (canonicalWhiteNoise · om₀)) ∘ e := rfl
      have hm_res : Measurable (fun om₀ : canonicalWhiteNoiseSpace ↦
          I.restrict (canonicalWhiteNoise · om₀)) :=
        (Finset.measurable_restrict I).comp (measurable_pi_iff.mpr fun _ ↦
          measurable_canonicalWhiteNoise _)
      rw [hlaw]
      exact ⟨(hm_res.comp e.measurable).aemeasurable, by
        rw [← Measure.map_map hm_res e.measurable, hmp.map_eq]
        exact (hcan.isGaussianProcess.hasGaussianLaw I).isGaussian_map⟩
    refine ⟨hgp, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmp.quasiMeasurePreserving.ae_eq_comp hcan.map_zero
    · intro φ₁ φ₂ h₁ h₂
      exact hmp.quasiMeasurePreserving.ae_eq_comp (hcan.map_add φ₁ φ₂ h₁ h₂)
    · intro c φ hφ
      exact hmp.quasiMeasurePreserving.ae_eq_comp (hcan.map_smul c φ hφ)
    · intro φ hφ
      rw [show (∫ om, W φ om ∂μ) =
          ∫ om₀, canonicalWhiteNoise φ om₀ ∂canonicalWhiteNoiseMeasure from
        hmp.integral_comp' (canonicalWhiteNoise φ)]
      exact hcan.integral_eq_zero φ hφ
    · intro φ₁ φ₂ h₁ h₂
      rw [show (∫ om, W φ₁ om * W φ₂ om ∂μ) =
          ∫ om₀, canonicalWhiteNoise φ₁ om₀ * canonicalWhiteNoise φ₂ om₀
            ∂canonicalWhiteNoiseMeasure from
        hmp.integral_comp'
          (fun om₀ ↦ canonicalWhiteNoise φ₁ om₀ * canonicalWhiteNoise φ₂ om₀)]
      exact hcan.integral_mul_eq φ₁ φ₂ h₁ h₂
  have hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y := by
    intro t ht ψ hψ hsupp
    obtain ⟨Y₀, hY₀m, hY₀ae⟩ := canonicalCausalFiltration_causal_past t ht ψ hψ hsupp
    refine ⟨Y₀ ∘ e, hY₀m.comp (measurable_iff_comap_le.mpr le_rfl), ?_⟩
    exact hmp.quasiMeasurePreserving.ae_eq_comp hY₀ae
  have hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ,
      MemLp ψ 2 posHalfLineSpaceTimeMeasure → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ := by
    intro t ht ψ hψ hsupp A hA
    rcases hA with ⟨B, hB, rfl⟩
    have hind₀ := canonicalCausalFiltration_indep_future t ht ψ hψ hsupp B hB
    have hind_pre : IndepFun (canonicalWhiteNoise ψ ∘ e)
        ((B.indicator fun _ ↦ (1 : ℝ)) ∘ e) μ := by
      refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s u hs hu ↦ ?_
      have hset1 : (canonicalWhiteNoise ψ ∘ e) ⁻¹' s =
          e ⁻¹' (canonicalWhiteNoise ψ ⁻¹' s) := rfl
      have hset2 : ((B.indicator fun _ ↦ (1 : ℝ)) ∘ e) ⁻¹' u =
          e ⁻¹' ((B.indicator fun _ ↦ (1 : ℝ)) ⁻¹' u) := rfl
      have hB_amb : MeasurableSet B := canonicalCausalFiltration.le t B hB
      rw [hset1, hset2, ← preimage_inter,
        hmp.measure_preimage (((measurable_canonicalWhiteNoise ψ) hs).inter
          ((measurable_const.indicator hB_amb) hu)).nullMeasurableSet,
        hmp.measure_preimage ((measurable_canonicalWhiteNoise ψ) hs).nullMeasurableSet,
        hmp.measure_preimage ((measurable_const.indicator hB_amb) hu).nullMeasurableSet]
      exact indepFun_iff_measure_inter_preimage_eq_mul.mp hind₀ s u hs hu
    have hind_eq :
        ((B.indicator fun _ ↦ (1 : ℝ)) ∘ e) = (e ⁻¹' B).indicator fun _ ↦ (1 : ℝ) := by
      ext om; by_cases h : e om ∈ B <;> simp [Set.indicator, h]
    change IndepFun (canonicalWhiteNoise ψ ∘ e) ((e ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) μ
    rw [← hind_eq]
    exact hind_pre
  refine ⟨Ω, e.symm.injective.nontrivial, inferInstance, μ, ℱ, W,
    walshIntegralOf T hW hcausal hind_fut,
    isLineWalshIntegralFor_walshIntegralOf hW hcausal hind_fut⟩

end CanonicalRealization

section CompleteWhiteNoiseFiltration

variable {Ω : Type*}

/-- Null-completion of a sub-$\sigma$-algebra $m_0$ inside $m_\Omega$ relative to a
measure $\mu$. -/
@[instance_reducible]
def completeSubMeasurableSpace (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' s :=
    MeasurableSet[mΩ] s ∧ ∃ t : Set Ω, MeasurableSet[m₀] t ∧ s =ᵐ[μ] t
  measurableSet_empty :=
    ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty _ m₀, EventuallyEqSet.rfl⟩
  measurableSet_compl s hs := by
    rcases hs with ⟨hsΩ, t, ht0, hst⟩
    exact ⟨hsΩ.compl, tᶜ, ht0.compl, hst.compl⟩
  measurableSet_iUnion f hf := by
    choose g hg0 hgf using fun n ↦ (hf n).2
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, ⋃ n, g n, MeasurableSet.iUnion hg0, ?_⟩
    filter_upwards [ae_all_iff.mpr hgf] with om hom
    exact ⟨fun h ↦ let ⟨n, hn⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨n, (hom n).mp hn⟩,
      fun h ↦ let ⟨n, hn⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨n, (hom n).mpr hn⟩⟩

private lemma le_completeSubMeasurableSpace (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (hm₀ : m₀ ≤ mΩ) : m₀ ≤ completeSubMeasurableSpace m₀ μ :=
  fun s hs ↦ ⟨hm₀ s hs, s, hs, EventuallyEqSet.rfl⟩

private lemma completeSubMeasurableSpace_le (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) : completeSubMeasurableSpace m₀ μ ≤ mΩ :=
  fun _ hs ↦ hs.1

private lemma completeSubMeasurableSpace_mono {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} (h₁₂ : m₁ ≤ m₂) :
    completeSubMeasurableSpace m₁ μ ≤ completeSubMeasurableSpace m₂ μ :=
  fun _ ⟨hsΩ, t, ht1, hst⟩ ↦ ⟨hsΩ, t, h₁₂ t ht1, hst⟩

variable [mΩ : MeasurableSpace Ω]

private noncomputable def whiteNoiseMk {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (φ : ℝ × ℝ → ℝ) : Ω → ℝ :=
  (hW.memLp_two φ).aemeasurable.mk (W φ)

private lemma measurable_whiteNoiseMk {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (φ : ℝ × ℝ → ℝ) :
    Measurable (whiteNoiseMk hW φ) :=
  (hW.memLp_two φ).aemeasurable.measurable_mk

private lemma whiteNoise_ae_eq_mk {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (φ : ℝ × ℝ → ℝ) :
    W φ =ᵐ[μ] whiteNoiseMk hW φ :=
  (hW.memLp_two φ).aemeasurable.ae_eq_mk

private abbrev PastTestSpace (t : ℝ) : Type :=
  {φ : ℝ × ℝ → ℝ //
    MemLp φ 2 posHalfLineSpaceTimeMeasure ∧ ∀ z : ℝ × ℝ, t < z.1 → φ z = 0}

@[instance_reducible]
private noncomputable def rawPastSigma {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (t : ℝ) : MeasurableSpace Ω :=
  ⨆ φ : PastTestSpace t, MeasurableSpace.comap (whiteNoiseMk hW φ.1) inferInstance

private lemma rawPastSigma_le {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (t : ℝ) : rawPastSigma hW t ≤ mΩ :=
  iSup_le fun φ ↦ (measurable_whiteNoiseMk hW φ.1).comap_le

private lemma rawPastSigma_mono {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {s t : ℝ} (hst : s ≤ t) :
    rawPastSigma hW s ≤ rawPastSigma hW t :=
  iSup_le fun φ ↦
    le_iSup_of_le ⟨φ.1, φ.2.1, fun z hz ↦ φ.2.2 z (lt_of_le_of_lt hst hz)⟩ le_rfl

/-- Canonical null-completed filtration generated by an arbitrary whole-line space-time white
noise $W$. -/
noncomputable def whiteNoiseFiltration (μ : Measure Ω) (W : (ℝ × ℝ → ℝ) → Ω → ℝ)
    (hW : IsLineSpaceTimeWhiteNoise μ W) : Filtration ℝ mΩ where
  seq t := completeSubMeasurableSpace (rawPastSigma hW t) μ
  mono' _ _ hst := completeSubMeasurableSpace_mono (rawPastSigma_mono hW hst)
  le' _ := completeSubMeasurableSpace_le _ _

/-- Past white-noise pairings supported on $\{s \le t\}$ are almost surely measurable for
`whiteNoiseFiltration`. -/
theorem whiteNoiseFiltration_causal_past {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (t : ℝ) (ψ : ℝ × ℝ → ℝ)
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) :
    ∃ Y : Ω → ℝ, Measurable[whiteNoiseFiltration μ W hW t] Y ∧ W ψ =ᵐ[μ] Y := by
  refine ⟨whiteNoiseMk hW ψ, ?_, whiteNoise_ae_eq_mk hW ψ⟩
  have hraw : Measurable[rawPastSigma hW t] (whiteNoiseMk hW ψ) :=
    Measurable.of_comap_le (le_iSup_of_le (⟨ψ, hψ, hsupp⟩ : PastTestSpace t) le_rfl)
  change Measurable[completeSubMeasurableSpace (rawPastSigma hW t) μ] _
  exact hraw.mono (le_completeSubMeasurableSpace _ _ (rawPastSigma_le hW t)) le_rfl

private lemma indepFun_congr_right {μ : Measure Ω} {f g₁ g₂ : Ω → ℝ}
    (h : IndepFun f g₁ μ) (hgg : g₁ =ᵐ[μ] g₂) : IndepFun f g₂ μ := by
  have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp h
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s u hs hu ↦ ?_
  have hu_ae : (g₁ ⁻¹' u : Set Ω) =ᵐ[μ] (g₂ ⁻¹' u : Set Ω) := hgg.preimage u
  have hinter : (f ⁻¹' s ∩ g₁ ⁻¹' u : Set Ω) =ᵐ[μ]
      (f ⁻¹' s ∩ g₂ ⁻¹' u : Set Ω) := EventuallyEqSet.rfl.inter hu_ae
  rw [← measure_congr hinter, ← measure_congr hu_ae]
  exact hind s u hs hu

/-- Future white-noise pairings supported on $\{s > t\}$ are independent of every event in
`whiteNoiseFiltration`. -/
theorem whiteNoiseFiltration_indep_future {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (t : ℝ) (ψ : ℝ × ℝ → ℝ)
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0)
    (A : Set Ω) (hA : MeasurableSet[whiteNoiseFiltration μ W hW t] A) :
    IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ := by
  rcases hA with ⟨_, B, hB_raw, hAB⟩
  let X : Unit → Ω → ℝ := fun _ ↦ W ψ
  let Y : PastTestSpace t → Ω → ℝ := fun φ ↦ whiteNoiseMk hW φ.1
  have hXY_gp : IsGaussianProcess (Sum.elim X Y) μ := by
    have hcomp := hW.isGaussianProcess.comp_right
      (Sum.elim (fun _ : Unit ↦ ψ) (fun φ : PastTestSpace t ↦ φ.1))
    refine hcomp.congr fun i ↦ ?_
    cases i with
    | inl _ => exact EventuallyEq.rfl
    | inr φ => exact whiteNoise_ae_eq_mk hW φ.1
  have hcov0 : ∀ (u : Unit) (φ : PastTestSpace t), cov[X u, Y φ; μ] = 0 := fun _ φ ↦ by
    have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
    have hmk_lp : MemLp (whiteNoiseMk hW φ.1) 2 μ :=
      (hW.memLp_two φ.1).ae_eq (whiteNoise_ae_eq_mk hW φ.1)
    have hmean_mk : ∫ om, whiteNoiseMk hW φ.1 om ∂μ = 0 :=
      (integral_congr_ae (whiteNoise_ae_eq_mk hW φ.1).symm).trans
        (hW.integral_eq_zero φ.1 φ.2.1)
    have hmul_mk : ∫ om, W ψ om * whiteNoiseMk hW φ.1 om ∂μ =
        ∫ z, ψ z * φ.1 z ∂posHalfLineSpaceTimeMeasure := by
      have hae : (fun om ↦ W ψ om * whiteNoiseMk hW φ.1 om) =ᵐ[μ]
          fun om ↦ W ψ om * W φ.1 om := by
        filter_upwards [(whiteNoise_ae_eq_mk hW φ.1).symm] with om hom; rw [hom]
      exact (integral_congr_ae hae).trans (hW.integral_mul_eq ψ φ.1 hψ φ.2.1)
    have hzero : (fun z : ℝ × ℝ ↦ ψ z * φ.1 z) = 0 := by
      ext z
      by_cases hz : z.1 ≤ t
      · simp [hsupp z hz]
      · simp [φ.2.2 z (not_le.mp hz)]
    dsimp only [X, Y]
    rw [covariance_eq_sub (hW.memLp_two ψ) hmk_lp, hmean_mk, mul_zero, sub_zero]
    simpa [Pi.mul_apply, hzero] using hmul_mk
  have hind_proc :
      IndepFun (fun (om : Ω) (_ : Unit) ↦ W ψ om) (fun (om : Ω) φ ↦ Y φ om) μ :=
    hXY_gp.indepFun_of_covariance_eq_zero (fun _ ↦ (hW.memLp_two ψ).aemeasurable)
      (fun φ ↦ (measurable_whiteNoiseMk hW φ.1).aemeasurable) hcov0
  have hind_W : IndepFun (W ψ) (fun (om : Ω) φ ↦ Y φ om) μ := by
    simpa [Function.comp_def] using hind_proc.comp (measurable_pi_apply ()) measurable_id
  have hcomap :
      MeasurableSpace.comap (fun om (φ : PastTestSpace t) ↦ Y φ om) MeasurableSpace.pi =
        rawPastSigma hW t := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_congr fun φ ↦ MeasurableSpace.comap_comp
  have hind_B : IndepFun (W ψ) (B.indicator fun _ ↦ (1 : ℝ)) μ := by
    have hB_meas : Measurable[rawPastSigma hW t] (B.indicator fun _ ↦ (1 : ℝ)) :=
      measurable_const.indicator hB_raw
    exact indep_of_indep_of_le_right hind_W (hcomap ▸ hB_meas.comap_le)
  have hind_ae : (B.indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] (A.indicator fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hAB] with om hom
    by_cases h : om ∈ A
    · have h' : om ∈ B := hom.mp h; simp [h, h']
    · have h' : om ∉ B := fun hb ↦ h (hom.mpr hb); simp [h, h']
  exact indepFun_congr_right hind_B hind_ae

/-- Existence of a whole-line Walsh stochastic integral on `whiteNoiseFiltration` for every
space-time white noise $W$ on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_isLineWalshIntegralFor_of_whiteNoise {μ : Measure Ω} (T : ℝ)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) :
    ∃ J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ,
      IsLineWalshIntegralFor μ (whiteNoiseFiltration μ W hW) T W J :=
  ⟨walshIntegralOf T hW (fun t _ ↦ whiteNoiseFiltration_causal_past hW t)
      (fun t _ ↦ whiteNoiseFiltration_indep_future hW t),
    isLineWalshIntegralFor_walshIntegralOf hW
      (fun t _ ↦ whiteNoiseFiltration_causal_past hW t)
      (fun t _ ↦ whiteNoiseFiltration_indep_future hW t)⟩

/-- **Positive non-vacuity witness**: for every $T > 0$, the canonical whole-line Walsh integral
realization satisfies `IsLineWalshIntegralFor` on a nontrivial space and admits a deterministic
rectangle integrand with strictly positive Walsh-integral variance $T > 0$. -/
theorem exists_canonical_isLineWalshIntegralFor_pos_var {T : ℝ} (hT : 0 < T) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ)
      (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (H : ℝ × ℝ → Ω → ℝ),
      IsLineWalshIntegralFor μ ℱ T W J ∧ IsLinePredictableWalshIntegrand μ ℱ T H ∧
        0 < ∫ om, (J H om) ^ 2 ∂μ := by
  let Ω := canonicalWhiteNoiseSpace
  let φ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ 1
  have hφ : MemLp φ 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1
      (Or.inr (by rw [Real.volume_Icc]; norm_num))
  let H : ℝ × ℝ → Ω → ℝ := fun z _ ↦ rectKernel 0 T φ z
  have hH_det : MemLp (rectKernel 0 T φ) 2 posHalfLineSpaceTimeMeasure := memLp_rectKernel 0 T hφ
  have hH_lp : MemLp (Function.uncurry H) 2
      (posHalfLineSpaceTimeMeasure.prod canonicalWhiteNoiseMeasure) := hH_det.comp_fst _
  have hH_pred : IsLinePredictableWalshIntegrand canonicalWhiteNoiseMeasure
      canonicalCausalFiltration T H :=
    ⟨hH_lp, Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨rectKernel 0 T φ,
      hH_det, hH_lp, fun z hz ↦ by
        have hnot : ¬ (0 < z.1 ∧ z.1 ≤ T) := fun h ↦ hz ⟨h.1, h.2⟩
        simp [rectKernel, hnot], rfl⟩))⟩
  have hJ := isLineWalshIntegralFor_canonical T
  have hisom := (hJ.isometry H hH_pred).2.2
  let s : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Icc 0 1
  have hs_meas : MeasurableSet s := measurableSet_Ioc.prod measurableSet_Icc
  have hs_vol : posHalfLineSpaceTimeMeasure s = ENNReal.ofReal T := by
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      Real.volume_Ioc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one]
  have hcongr : (fun zom : (ℝ × ℝ) × Ω ↦ (H zom.1 zom.2) ^ 2) =
      (s ×ˢ (univ : Set Ω)).indicator fun _ ↦ (1 : ℝ) := by
    ext ⟨z, _⟩
    by_cases hz : z ∈ s
    · have hz1 : 0 < z.1 ∧ z.1 ≤ T := hz.1
      have hz2 : z.2 ∈ Icc (0 : ℝ) 1 := hz.2
      simp [H, s, rectKernel, φ, hz, hz1, hz2]
    · by_cases h1 : 0 < z.1 ∧ z.1 ≤ T
      · have h2 : z.2 ∉ Icc (0 : ℝ) 1 := fun hm ↦ hz ⟨h1, hm⟩
        simp [H, s, rectKernel, φ, hz, h1, h2]
      · simp [H, s, rectKernel, hz, h1]
  have hvar : ∫ om, (canonicalWalshIntegral T H om) ^ 2 ∂canonicalWhiteNoiseMeasure = T := by
    rw [hisom, hcongr, integral_indicator (hs_meas.prod MeasurableSet.univ), setIntegral_const,
      Measure.real_def, Measure.prod_prod, hs_vol, measure_univ, mul_one,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_one]
  exact ⟨Ω,
    Function.Surjective.nontrivial (f := fun om : Ω ↦ om 0) fun r ↦ ⟨fun _ ↦ r, rfl⟩,
    inferInstance, canonicalWhiteNoiseMeasure, canonicalCausalFiltration, canonicalWhiteNoise,
    canonicalWalshIntegral T, H, hJ, hH_pred, hvar.symm ▸ hT⟩

end CompleteWhiteNoiseFiltration

end ProbabilityTheory.SheCore
