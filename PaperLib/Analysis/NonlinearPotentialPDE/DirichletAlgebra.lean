/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DirichletCapacity
public import TauCeti.Analysis.Sobolev.W1p.LevelSet
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Subsequence

import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

/-!
# Linear Algebra and `W1p0` Bridge for `HasWeakDirichletGrad`

Linear Sobolev-space operations, $W_0^{1,p}(\Omega)$ equivalence, and capacity-quasi-continuous
uniqueness and stability for `HasWeakDirichletGrad p Ω`:

1. Conjugate-exponent Hölder bounds and integrability for vector-valued inner products and scalar
   products, together with an automatic integration-by-parts constructor
   (`hasWeakDirGrad_of_approx`) from $W^{1,p}(\Omega)$ and diffuse-measure a.e. $C_c^1(\Omega)$
   approximations and gradient indicator normalization.
2. Vector-space closure (`add'`, `smul'`, `neg`, `sub`), bijective correspondence between
   `HasWeakDirichletGrad` pairs and `TauCeti.W1p0` (producing Borel-measurable quasi-continuous
   representatives), level-set gradient vanishing, simultaneous Lebesgue-a.e. gradient and
   diffuse-measure a.e. value uniqueness, strong $W_0^{1,p}$ stability, and extraction of
   simultaneous $\nu$-a.e. convergent subsequences across all finite $p$-capacity diffuse measures.

## Main declarations

* `TauCeti.PDE.real_holderConjugate_conj`: `p / (p - 1)` is Hölder conjugate to `p` for `1 < p`.
* `TauCeti.PDE.lintegral_enorm_inner_le_eLpNorm_mul`: `lintegral` Hölder bound for real inner
  products of a.e. strongly measurable vector fields.
* `TauCeti.PDE.integrable_inner_of_memLp`: integrability of `x ↦ ⟪f x, g x⟫_ℝ` for
  $f \in L^p$ and $g \in L^{p'}$.
* `TauCeti.PDE.abs_integral_inner_le_eLpNorm_mul`: Bochner-integral Hölder bound for inner products
  of $L^p$ and $L^{p'}$ vector fields.
* `TauCeti.PDE.abs_integral_mul_le_eLpNorm_mul`: scalar Bochner-integral Hölder bound for $L^p$ and
  $L^{p'}$ functions.
* `TauCeti.PDE.indicator_ae_eq_restrict`: `s.indicator f =ᵐ[μ.restrict s] f` for measurable `s`.
* `TauCeti.PDE.hasWeakDirGrad_of_approx`: automatic `HasWeakDirichletGrad` constructor deriving
  global integration by parts from $W^{1,p}(\Omega)$ and diffuse-measure a.e. $C_c^1(\Omega)$
  approximation.
* `TauCeti.PDE.HasWeakDirichletGrad.congr_grad`: invariance of `HasWeakDirichletGrad` under
  replacing `gw` by `Ω.indicator gw'` for `gw =ᵐ[volume.restrict Ω] gw'`.
* `TauCeti.PDE.HasWeakDirichletGrad.indicator_grad`: normalizes a weak Dirichlet gradient to
  `Ω.indicator gw`.
* `TauCeti.PDE.hasWeakDirichletGrad_of_contDiff_one`: every compactly supported $C^1(\Omega)$
  function satisfies `HasWeakDirichletGrad` with its classical gradient.
* `TauCeti.PDE.HasWeakDirichletGrad.add'`, `TauCeti.PDE.HasWeakDirichletGrad.smul'`,
  `TauCeti.PDE.HasWeakDirichletGrad.neg`, `TauCeti.PDE.HasWeakDirichletGrad.sub`: linear algebra
  operations preserving `HasWeakDirichletGrad` on open sets for `1 < p`.
* `TauCeti.PDE.toW1p0_of_hasWeakDirichletGrad`: embeds `HasWeakDirichletGrad p Ω w gw` into
  `TauCeti.W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)`.
* `TauCeti.PDE.gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad`: weak Dirichlet gradients
  vanish `volume`-a.e. on every level set `{w = c}`.
* `TauCeti.PDE.ae_eq_of_ae_eq`: `volume`-a.e. equality on $\Omega$ of two `HasWeakDirichletGrad`
  functions forces both `volume`-a.e. gradient equality and $\nu$-a.e. equality for every finite
  $p$-capacity diffuse measure $\nu$.
* `TauCeti.PDE.exists_hasWeakDirichletGrad_of_w1p0`: constructs a Borel-measurable
  `HasWeakDirichletGrad` representative for every element of `TauCeti.W1p0`.
* `TauCeti.PDE.HasWeakDirichletGrad.of_tendsto_ae`: closure of `HasWeakDirichletGrad` under strong
  $W^{1,p}(\Omega)$ convergence together with $\nu$-a.e. convergence for all finite $p$-capacity
  diffuse measures $\nu$.
* `TauCeti.PDE.exists_subseq_ae_tendsto_of_hasWeakDirichletGrad`: extracts a subsequence converging
  $\nu$-a.e. simultaneously for all finite $p$-capacity diffuse measures $\nu$ from weak-gradient
  $L^p(\Omega)$ convergence.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Hölder Pairing and Automatic Integration-by-Parts Constructor -/

section HolderAndConstructor

variable {N : ℕ}

/-- Conjugate Hölder exponent `p / (p - 1)` is conjugate to `p` when `1 < p`. -/
theorem real_holderConjugate_conj {p : ℝ} (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
  field_simp [hp0.ne', hp1.ne']
  ring

/-- Hölder bound for the `ℝ`-valued inner product of two a.e. strongly measurable vector fields
with conjugate exponents `p` and `p / (p - 1)` (`1 < p`). -/
theorem lintegral_enorm_inner_le_eLpNorm_mul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p)
    {f g : α → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖⟪f x, g x⟫_ℝ‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ := by
  have hconj := real_holderConjugate_conj hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp)
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq0 : ENNReal.ofReal (p / (p - 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  calc ∫⁻ x, ‖⟪f x, g x⟫_ℝ‖ₑ ∂μ
      ≤ ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm (f x) (g x))
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.eNorm hg.eNorm
    _ = eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hg,
          ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le]

/-- Integrability of `x ↦ ⟪f x, g x⟫_ℝ` for `f ∈ L^p` and `g ∈ L^{p'}`. -/
theorem integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p)
    {f g : α → E} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine ⟨hf.aestronglyMeasurable.inner hg.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact (lintegral_enorm_inner_le_eLpNorm_mul hp hf.aestronglyMeasurable
    hg.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)

/-- Hölder integral bound `|∫ ⟪f, g⟫| ≤ ‖f‖_{L^p} * ‖g‖_{L^{p'}}`. -/
theorem abs_integral_inner_le_eLpNorm_mul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p)
    {f g : α → E} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) μ) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal *
        (eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ).toReal := by
  have h1 : ‖∫ x, ⟪f x, g x⟫_ℝ ∂μ‖ ≤ ∫ x, ‖⟪f x, g x⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
  have hint := integrable_inner_of_memLp hp hf hg
  have h2 : ∫ x, ‖⟪f x, g x⟫_ℝ‖ ∂μ = (∫⁻ x, ‖⟪f x, g x⟫_ℝ‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint.norm.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun x ↦ by rw [ofReal_norm]
  rw [← Real.norm_eq_abs]
  refine h1.trans (h2.le.trans ?_)
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (lintegral_enorm_inner_le_eLpNorm_mul hp hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- Scalar Hölder integral bound `|∫ f * g| ≤ ‖f‖_{L^p} * ‖g‖_{L^{p'}}`. -/
theorem abs_integral_mul_le_eLpNorm_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) μ) :
    |∫ x, f x * g x ∂μ| ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal *
        (eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ).toReal := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    abs_integral_inner_le_eLpNorm_mul hp hf hg

/-- Scalar Hölder integrability of `f * g` for `f ∈ L^p` and `g ∈ L^{p'}`. -/
private lemma integrable_mul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using integrable_inner_of_memLp hp hf hg

/-- The indicator of a measurable set `s` agrees with the function a.e. on `μ.restrict s`. -/
theorem indicator_ae_eq_restrict {α E : Type*} [MeasurableSpace α] [Zero E]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (f : α → E) :
    s.indicator f =ᵐ[μ.restrict s] f :=
  (ae_restrict_mem hs).mono fun _ hx ↦ indicator_of_mem hx _

/-- Pairing of `gradient` with a vector `v` equals `fderiv ℝ φ x v`. -/
private lemma inner_gradient_eq_fderiv {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (x v : EuclideanSpace ℝ (Fin N)) :
    ⟪gradient φ x, v⟫_ℝ = (fderiv ℝ φ x) v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- Automatic constructor for `HasWeakDirichletGrad`: once `w` and `gw` vanish outside `Ω`, lie in
`L^p(Ω)`, and are approximated in `W^{1,p}(Ω)` and `ν`-a.e. by `C_c^1(Ω)` functions, global
integration by parts holds automatically. -/
theorem hasWeakDirGrad_of_approx {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw0 : ∀ x ∈ Ωᶜ, w x = 0) (hgw0 : ∀ x ∈ Ωᶜ, gw x = 0)
    (hw_lp : MemLp w (ENNReal.ofReal p) (volume.restrict Ω))
    (hgw_lp : MemLp gw (ENNReal.ofReal p) (volume.restrict Ω))
    {φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_reg : ∀ j, ContDiff ℝ 1 (φSeq j) ∧ HasCompactSupport (φSeq j) ∧ tsupport (φSeq j) ⊆ Ω)
    (hφ_val : Tendsto (fun j ↦ eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hφ_grad : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hφ_ae : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν →
      ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (w x))) :
    HasWeakDirichletGrad p Ω w gw := by
  refine hasWeakDirichletGrad_iff.mpr
    ⟨hw0, hw_lp, hgw_lp, fun ψ hψ hψc v ↦ ?_, φSeq, hφ_reg, hφ_val, hφ_grad, hφ_ae⟩
  set q := p / (p - 1)
  have hdψ_lp : MemLp (fun x ↦ (fderiv ℝ ψ x) v) (ENNReal.ofReal q) (volume.restrict Ω) :=
    (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψc.fderiv_apply (𝕜 := ℝ) v)).restrict Ω
  have hψv_lp : MemLp (fun x ↦ ψ x • v) (ENNReal.ofReal q) (volume.restrict Ω) :=
    ((hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (hψc.mono' fun x hx ↦ by
        simp only [Function.mem_support, ne_eq] at hx
        exact subset_closure fun h0 ↦ hx (by simp [h0]))).restrict Ω
  have hibp_j : ∀ j, ∫ x in Ω, φSeq j x * (fderiv ℝ ψ x) v ∂volume =
      -∫ x in Ω, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume := fun j ↦ by
    have hmul_cd : ContDiff ℝ 1 (fun x ↦ φSeq j x * ψ x) := (hφ_reg j).1.mul hψ
    have hmul_cs : HasCompactSupport (fun x ↦ φSeq j x * ψ x) := (hφ_reg j).2.1.mul_right
    have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hmul_cd hmul_cs v
    have hprod : ∀ x, fderiv ℝ (fun y ↦ φSeq j y * ψ y) x v =
        φSeq j x * (fderiv ℝ ψ x) v + ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x := fun x ↦ by
      have hd := ((hφ_reg j).1.differentiable one_ne_zero x).hasFDerivAt.mul
        (hψ.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (φSeq j * ψ) x v = _
      rw [hd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_eq_fderiv]
      ring
    have h1_int : Integrable (fun x ↦ φSeq j x * (fderiv ℝ ψ x) v) volume :=
      ((hφ_reg j).1.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (hφ_reg j).2.1.mul_right
    have h2_int : Integrable (fun x ↦ ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x) volume :=
      ((((hφ_reg j).1.continuous_gradient one_ne_zero).inner continuous_const).mul
        hψ.continuous).integrable_of_hasCompactSupport
          (((hφ_reg j).2.1.fderiv_apply (𝕜 := ℝ) v).mono' (fun x hx ↦ by
            simp only [Function.mem_support, ne_eq] at hx
            exact subset_closure fun h0 ↦ hx (by simp [h0]))).mul_right
    have hsum0 : (∫ x, φSeq j x * (fderiv ℝ ψ x) v ∂volume) +
        ∫ x, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume = 0 := by
      rw [← integral_add h1_int h2_int]
      simpa only [hprod] using h0
    have hl : ∫ x in Ω, φSeq j x * (fderiv ℝ ψ x) v ∂volume =
        ∫ x, φSeq j x * (fderiv ℝ ψ x) v ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hφ_reg j).2.2 h), zero_mul]
    have hr : ∫ x in Ω, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume =
        ∫ x, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [inner_gradient_eq_fderiv, fderiv_of_notMem_tsupport ℝ fun h ↦ hx ((hφ_reg j).2.2 h),
          zero_apply, zero_mul]
    rw [hl, hr]; linarith
  have hLHS : Tendsto (fun j ↦ ∫ x in Ω, φSeq j x * (fderiv ℝ ψ x) v ∂volume) atTop
      (𝓝 (∫ x in Ω, w x * (fderiv ℝ ψ x) v ∂volume)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hto0 : Tendsto (fun j ↦ (eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal * (eLpNorm (fun x ↦ (fderiv ℝ ψ x) v) (ENNReal.ofReal q)
        (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hφ_val).mul_const _
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hto0) ε hε
    refine ⟨J, fun j hj ↦ ?_⟩
    have hφj_lp : MemLp (φSeq j) (ENNReal.ofReal p) (volume.restrict Ω) :=
      ((hφ_reg j).1.continuous.memLp_of_hasCompactSupport (hφ_reg j).2.1).restrict Ω
    rw [Real.dist_eq, ← integral_sub (integrable_mul_of_memLp hp hφj_lp hdψ_lp)
      (integrable_mul_of_memLp hp hw_lp hdψ_lp)]
    have hsub : (fun x ↦ φSeq j x * (fderiv ℝ ψ x) v - w x * (fderiv ℝ ψ x) v) =
        fun x ↦ (φSeq j x - w x) * (fderiv ℝ ψ x) v := funext fun x ↦ by ring
    rw [hsub]
    refine (abs_integral_mul_le_eLpNorm_mul hp (hφj_lp.sub hw_lp) hdψ_lp).trans_lt ?_
    have hlt := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)] at hlt
    exact hlt
  have hRHS : Tendsto (fun j ↦ -∫ x in Ω, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume) atTop
      (𝓝 (-∫ x in Ω, ⟪gw x, v⟫_ℝ * ψ x ∂volume)) := by
    refine Tendsto.neg (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    have hto0 : Tendsto (fun j ↦ (eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal * (eLpNorm (fun x ↦ ψ x • v) (ENNReal.ofReal q)
        (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hφ_grad).mul_const _
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hto0) ε hε
    refine ⟨J, fun j hj ↦ ?_⟩
    have hgφj_lp : MemLp (gradient (φSeq j)) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (((hφ_reg j).1.continuous_gradient one_ne_zero).memLp_of_hasCompactSupport
        (((hφ_reg j).2.1.fderiv ℝ).comp_left (map_zero _))).restrict Ω
    have heq1 : (fun x ↦ ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x) =
        fun x ↦ ⟪gradient (φSeq j) x, ψ x • v⟫_ℝ := funext fun x ↦ by
      rw [real_inner_smul_right, mul_comm]
    have heq2 : (fun x ↦ ⟪gw x, v⟫_ℝ * ψ x) = fun x ↦ ⟪gw x, ψ x • v⟫_ℝ := funext fun x ↦ by
      rw [real_inner_smul_right, mul_comm]
    rw [Real.dist_eq, heq1, heq2, ← integral_sub (integrable_inner_of_memLp hp hgφj_lp hψv_lp)
      (integrable_inner_of_memLp hp hgw_lp hψv_lp)]
    have hsub : (fun x ↦ ⟪gradient (φSeq j) x, ψ x • v⟫_ℝ - ⟪gw x, ψ x • v⟫_ℝ) =
        fun x ↦ ⟪gradient (φSeq j) x - gw x, ψ x • v⟫_ℝ := funext fun x ↦ by rw [inner_sub_left]
    rw [hsub]
    refine (abs_integral_inner_le_eLpNorm_mul hp (hgφj_lp.sub hgw_lp) hψv_lp).trans_lt ?_
    have hlt := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)] at hlt
    exact hlt
  have hset_eq : ∫ x in Ω, w x * (fderiv ℝ ψ x) v ∂volume =
      -∫ x in Ω, ⟪gw x, v⟫_ℝ * ψ x ∂volume :=
    tendsto_nhds_unique hLHS (hRHS.congr fun j ↦ (hibp_j j).symm)
  have hl_full : ∫ x in Ω, w x * (fderiv ℝ ψ x) v ∂volume =
      ∫ x, w x * (fderiv ℝ ψ x) v ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hw0 x hx, zero_mul]
  have hr_full : ∫ x in Ω, ⟪gw x, v⟫_ℝ * ψ x ∂volume =
      ∫ x, ⟪gw x, v⟫_ℝ * ψ x ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hgw0 x hx, inner_zero_left, zero_mul]
  rw [← hl_full, ← hr_full]
  exact hset_eq

/-- For `1 < p` on an open set `Ω`, replacing `gw` by `Ω.indicator gw'` for any `gw'` agreeing
`volume`-a.e. with `gw` on `Ω` preserves `HasWeakDirichletGrad`. -/
theorem HasWeakDirichletGrad.congr_grad {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw gw' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) (hgg' : gw =ᵐ[volume.restrict Ω] gw') :
    HasWeakDirichletGrad p Ω w (Ω.indicator gw') := by
  rcases hasWeakDirichletGrad_iff.mp hw with
    ⟨hw0, hw_lp, hgw_lp, _, φSeq, hφ_reg, hφ_val, hφ_grad, hφ_ae⟩
  have hind : gw =ᵐ[volume.restrict Ω] Ω.indicator gw' :=
    hgg'.trans ((indicator_ae_eq_restrict hΩ.measurableSet _).symm)
  refine hasWeakDirGrad_of_approx hp hw0 (fun x hx ↦ indicator_of_notMem hx _)
    hw_lp (hgw_lp.ae_eq hind) hφ_reg hφ_val ?_ hφ_ae
  refine hφ_grad.congr fun j ↦ eLpNorm_congr_ae ?_
  filter_upwards [hind] with x hx; rw [hx]

/-- Every `HasWeakDirichletGrad` gradient can be normalized to `Ω.indicator gw`. -/
theorem HasWeakDirichletGrad.indicator_grad {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    HasWeakDirichletGrad p Ω w (Ω.indicator gw) :=
  hw.congr_grad hp hΩ EventuallyEq.rfl

end HolderAndConstructor

/-! ### 2. Linear Operations, `W1p0` Equivalence, and Strong Convergence -/

section LinearAndW1p0

variable {N : ℕ}

/-- Every `C_c^1(Ω)` function has weak Dirichlet gradient equal to its classical gradient. -/
theorem hasWeakDirichletGrad_of_contDiff_one {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    HasWeakDirichletGrad p Ω φ (gradient φ) :=
  hasWeakDirGrad_of_approx hp
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφΩ h))
    (fun x hx ↦ by
      rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφΩ h), map_zero])
    ((hφ.continuous.memLp_of_hasCompactSupport hφc).restrict Ω)
    (((hφ.continuous_gradient one_ne_zero).memLp_of_hasCompactSupport
      ((hφc.fderiv ℝ).comp_left (map_zero _))).restrict Ω)
    (φSeq := fun _ ↦ φ) (fun _ ↦ ⟨hφ, hφc, hφΩ⟩) (by simp) (by simp)
    (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ tendsto_const_nhds)

/-- Sum of two `HasWeakDirichletGrad` functions. -/
theorem HasWeakDirichletGrad.add' {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw₁ gw₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h₁ : HasWeakDirichletGrad p Ω w₁ gw₁) (h₂ : HasWeakDirichletGrad p Ω w₂ gw₂) :
    HasWeakDirichletGrad p Ω (w₁ + w₂) (Ω.indicator (gw₁ + gw₂)) := by
  rcases hasWeakDirichletGrad_iff.mp h₁ with
    ⟨hw10, hw1_lp, hgw1_lp, _, φ₁, hφ1_r, hφ1_v, hφ1_g, hφ1_ae⟩
  rcases hasWeakDirichletGrad_iff.mp h₂ with
    ⟨hw20, hw2_lp, hgw2_lp, _, φ₂, hφ2_r, hφ2_v, hφ2_g, hφ2_ae⟩
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  refine hasWeakDirGrad_of_approx hp
    (fun x hx ↦ by simp [hw10 x hx, hw20 x hx]) (fun x hx ↦ indicator_of_notMem hx _)
    (hw1_lp.add hw2_lp)
    ((hgw1_lp.add hgw2_lp).ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm)
    (φSeq := fun j ↦ φ₁ j + φ₂ j)
    (fun j ↦ ⟨(hφ1_r j).1.add (hφ2_r j).1, (hφ1_r j).2.1.add (hφ2_r j).2.1,
      (tsupport_add _ _).trans (union_subset (hφ1_r j).2.2 (hφ2_r j).2.2)⟩)
    (?_) (?_) (fun ν hνf hνd ↦ by
      filter_upwards [hφ1_ae ν hνf hνd, hφ2_ae ν hνf hνd] with x hx1 hx2
      exact hx1.add hx2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hφ1_v.add hφ2_v) (fun _ ↦ zero_le) fun j ↦ ?_
    have hsplit : (fun x ↦ (φ₁ j + φ₂ j) x - (w₁ + w₂) x) =
        (fun x ↦ φ₁ j x - w₁ x) + fun x ↦ φ₂ j x - w₂ x := funext fun x ↦ by simp; ring
    rw [hsplit]; exact eLpNorm_add_le hpE_ge
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hφ1_g.add hφ2_g) (fun _ ↦ zero_le) fun j ↦ ?_
    have hgrad : ∀ x, gradient (φ₁ j + φ₂ j) x = gradient (φ₁ j) x + gradient (φ₂ j) x := fun x ↦ by
      simp only [gradient, fderiv_add ((hφ1_r j).1.differentiable one_ne_zero x)
        ((hφ2_r j).1.differentiable one_ne_zero x), map_add]
    have hae : (fun x ↦ gradient (φ₁ j + φ₂ j) x - Ω.indicator (gw₁ + gw₂) x) =ᵐ[volume.restrict Ω]
        (fun x ↦ gradient (φ₁ j) x - gw₁ x) + fun x ↦ gradient (φ₂ j) x - gw₂ x := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simp only [hgrad, indicator_of_mem hx, Pi.add_apply]; abel
    rw [eLpNorm_congr_ae hae]; exact eLpNorm_add_le hpE_ge

/-- Scalar multiple of a `HasWeakDirichletGrad` function. -/
theorem HasWeakDirichletGrad.smul' {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (c : ℝ) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    HasWeakDirichletGrad p Ω (c • w) (Ω.indicator (c • gw)) := by
  rcases hasWeakDirichletGrad_iff.mp hw with
    ⟨hw0, hw_lp, hgw_lp, _, φSeq, hφ_r, hφ_v, hφ_g, hφ_ae⟩
  refine hasWeakDirGrad_of_approx hp
    (fun x hx ↦ by simp [hw0 x hx]) (fun x hx ↦ indicator_of_notMem hx _)
    (hw_lp.const_smul c)
    ((hgw_lp.const_smul c).ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm)
    (φSeq := fun j ↦ c • φSeq j)
    (fun j ↦ ⟨(hφ_r j).1.const_smul c, (hφ_r j).2.1.smul_left,
      (closure_mono (s := Function.support (c • φSeq j)) (t := Function.support (φSeq j))
        fun x hx h0 ↦ hx (by simp [h0])).trans (hφ_r j).2.2⟩)
    (?_) (?_) (fun ν hνf hνd ↦ by
      filter_upwards [hφ_ae ν hνf hνd] with x hx
      exact hx.const_smul c)
  · have heq : ∀ j, eLpNorm (fun x ↦ (c • φSeq j) x - (c • w) x) (ENNReal.ofReal p)
        (volume.restrict Ω) = ‖c‖ₑ * eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
        (volume.restrict Ω) := fun j ↦ by
      have hs : (fun x ↦ (c • φSeq j) x - (c • w) x) = c • fun x ↦ φSeq j x - w x :=
        funext fun x ↦ by simp [mul_sub]
      rw [hs, eLpNorm_const_smul]
    simp_rw [heq]
    simpa using ENNReal.Tendsto.const_mul hφ_v (Or.inr eNorm_ne_top)
  · have heq : ∀ j, eLpNorm (fun x ↦ gradient (c • φSeq j) x - Ω.indicator (c • gw) x)
        (ENNReal.ofReal p) (volume.restrict Ω) = ‖c‖ₑ *
        eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      fun j ↦ by
        have hae : (fun x ↦ gradient (c • φSeq j) x - Ω.indicator (c • gw) x) =ᵐ[volume.restrict Ω]
            c • fun x ↦ gradient (φSeq j) x - gw x := by
          filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
          have hgr : gradient (c • φSeq j) x = c • gradient (φSeq j) x := by
            simp only [gradient, fderiv_const_smul ((hφ_r j).1.differentiable one_ne_zero x),
              map_smul]
          simp only [hgr, indicator_of_mem hx, Pi.smul_apply, smul_sub]
        rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
    simp_rw [heq]
    simpa using ENNReal.Tendsto.const_mul hφ_g (Or.inr eNorm_ne_top)

/-- Negation of a `HasWeakDirichletGrad` function. -/
theorem HasWeakDirichletGrad.neg {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    HasWeakDirichletGrad p Ω (-w) (Ω.indicator (-gw)) := by
  simpa only [neg_one_smul] using hw.smul' hp hΩ (-1)

/-- Difference of two `HasWeakDirichletGrad` functions. -/
theorem HasWeakDirichletGrad.sub {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw₁ gw₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h₁ : HasWeakDirichletGrad p Ω w₁ gw₁) (h₂ : HasWeakDirichletGrad p Ω w₂ gw₂) :
    HasWeakDirichletGrad p Ω (w₁ - w₂) (Ω.indicator (gw₁ - gw₂)) := by
  have h := h₁.add' hp hΩ (h₂.neg hp hΩ)
  rw [show w₁ + -w₂ = w₁ - w₂ from (sub_eq_add_neg w₁ w₂).symm] at h
  refine h.congr_grad hp hΩ ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  simp [indicator_of_mem hx, sub_eq_add_neg]

/-- Every `HasWeakDirichletGrad` pair determines an element of `TauCeti.W1p0`. -/
theorem toW1p0_of_hasWeakDirichletGrad {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    ∃ u : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      (W1p.value (u : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] w ∧
      (W1p.gradient (u : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict Ω] gw := by
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  obtain ⟨ψSeq, hψ_v, hψ_g, _⟩ := exists_testFunctionSeq_of_hasWeakDirichletGrad hp.le hΩ hΩb hw
  have hw_lp : MemLp w (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp hw).2.1
  have hgw_lp : MemLp gw (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp hw).2.2.1
  let uSeq : ℕ → W1p0 volume U (ENNReal.ofReal p) := fun j ↦
    ⟨W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) (ψSeq j),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψSeq j)⟩
  let vSeq : ℕ → Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun j ↦ W1p.value (uSeq j : W1p volume U (ENNReal.ofReal p))
  let gSeq : ℕ → Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun j ↦ W1p.gradient (uSeq j : W1p volume U (ENNReal.ofReal p))
  let wLp : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) := hw_lp.toLp w
  let gwLp : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    hgw_lp.toLp gw
  have hv_tend : Tendsto vSeq atTop (𝓝 wLp) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hψ_v.congr fun j ↦ eLpNorm_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U)
      (p := ENNReal.ofReal p) (ψSeq j), hw_lp.coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  have hg_tend : Tendsto gSeq atTop (𝓝 gwLp) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hψ_g.congr fun j ↦ eLpNorm_congr_ae ?_
    have hgj : gSeq j =ᵐ[volume.restrict Ω]
        gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) := by
      change W1p.gradient (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) (ψSeq j)) =ᵐ[_] _
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) (ENNReal.ofReal p) (ψSeq j)
    filter_upwards [hgj, hgw_lp.coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  have hcauchy : CauchySeq uSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := Metric.cauchySeq_iff.mp hv_tend.cauchySeq (ε / 2) (half_pos hε)
    obtain ⟨J₂, hJ₂⟩ := Metric.cauchySeq_iff.mp hg_tend.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨max J₁ J₂, fun m hm n hn ↦ ?_⟩
    have hv_lt : ‖W1p.value ((uSeq m : W1p volume U (ENNReal.ofReal p)) -
        (uSeq n : W1p volume U (ENNReal.ofReal p)))‖ < ε / 2 := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, ← dist_eq_norm]
      exact hJ₁ m ((le_max_left J₁ J₂).trans hm) n ((le_max_left J₁ J₂).trans hn)
    have hg_lt : ‖W1p.gradient ((uSeq m : W1p volume U (ENNReal.ofReal p)) -
        (uSeq n : W1p volume U (ENNReal.ofReal p)))‖ < ε / 2 := by
      rw [W1p.gradient_sub, ← dist_eq_norm]
      exact hJ₂ m ((le_max_right J₁ J₂).trans hm) n ((le_max_right J₁ J₂).trans hn)
    calc dist (uSeq m) (uSeq n) = ‖(uSeq m : W1p volume U (ENNReal.ofReal p)) -
            (uSeq n : W1p volume U (ENNReal.ofReal p))‖ := by
            rw [Subtype.dist_eq, dist_eq_norm]
      _ ≤ ‖W1p.value ((uSeq m : W1p volume U (ENNReal.ofReal p)) -
              (uSeq n : W1p volume U (ENNReal.ofReal p)))‖ +
            ‖W1p.gradient ((uSeq m : W1p volume U (ENNReal.ofReal p)) -
              (uSeq n : W1p volume U (ENNReal.ofReal p)))‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ < ε / 2 + ε / 2 := add_lt_add hv_lt hg_lt
      _ = ε := add_halves ε
  obtain ⟨u, hu⟩ := CompleteSpace.complete hcauchy
  have huv_eq : W1p.value (u : W1p volume U (ENNReal.ofReal p)) = wLp := by
    have hv2 : Tendsto vSeq atTop (𝓝 (W1p.value (u : W1p volume U (ENNReal.ofReal p)))) := by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        ((W1p.valueL (mu := volume) (Omega := U) (p := ENNReal.ofReal p)).continuous.comp
          continuous_subtype_val).tendsto u |>.comp hu
    exact tendsto_nhds_unique hv2 hv_tend
  have hug_eq : W1p.gradient (u : W1p volume U (ENNReal.ofReal p)) = gwLp := by
    have hg2 : Tendsto gSeq atTop (𝓝 (W1p.gradient (u : W1p volume U (ENNReal.ofReal p)))) := by
      simpa only [Function.comp_def, W1p.gradientL_apply] using
        ((W1p.gradientL (mu := volume) (Omega := U) (p := ENNReal.ofReal p)).continuous.comp
          continuous_subtype_val).tendsto u |>.comp hu
    exact tendsto_nhds_unique hg2 hg_tend
  exact ⟨u, huv_eq ▸ hw_lp.coeFn_toLp, hug_eq ▸ hgw_lp.coeFn_toLp⟩

/-- Weak gradient vanishes `volume`-a.e. on every level set `{w = c}`. -/
theorem gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) (c : ℝ) :
    ∀ᵐ x ∂(volume.restrict Ω), w x = c → gw x = 0 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨u, huv, hug⟩ := toW1p0_of_hasWeakDirichletGrad hp hΩ hΩb hw
  filter_upwards [huv, hug, W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofReal_ne_top
    (u : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) c] with x hxv hxg hlv hwc
  rw [← hxg]; exact hlv (hxv.trans hwc)

/-- If two `HasWeakDirichletGrad` functions agree `volume`-a.e. on `Ω`, then their weak gradients
agree `volume`-a.e. on `Ω` AND the functions agree `ν`-a.e. for every finite `p`-capacity diffuse
measure `ν`. -/
theorem ae_eq_of_ae_eq {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw₁ gw₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h₁ : HasWeakDirichletGrad p Ω w₁ gw₁) (h₂ : HasWeakDirichletGrad p Ω w₂ gw₂)
    (hae : w₁ =ᵐ[volume.restrict Ω] w₂) :
    gw₁ =ᵐ[volume.restrict Ω] gw₂ ∧
    ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν → w₁ =ᵐ[ν.restrict Ω] w₂ := by
  have hsub := h₁.sub hp hΩ h₂
  have hzero : ∀ᵐ x ∂(volume.restrict Ω), (w₁ - w₂) x = 0 :=
    hae.mono fun x hx ↦ sub_eq_zero.mpr hx
  have hgrad0 : ∀ᵐ x ∂(volume.restrict Ω), Ω.indicator (gw₁ - gw₂) x = 0 := by
    filter_upwards [hzero, gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad
      hp hΩ hΩb hsub 0] with x hx0 hlv
    exact hlv hx0
  have hgeq : gw₁ =ᵐ[volume.restrict Ω] gw₂ := by
    filter_upwards [hgrad0, ae_restrict_mem hΩ.measurableSet] with x hgx hxΩ
    rw [indicator_of_mem hxΩ, Pi.sub_apply] at hgx
    exact sub_eq_zero.mp hgx
  have hsub0 : HasWeakDirichletGrad p Ω (w₁ - w₂) 0 := by
    have h := hsub.congr_grad hp hΩ (gw' := 0) hgrad0
    have hind0 : Ω.indicator (0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) = 0 :=
      funext fun x ↦ by simp
    rwa [hind0] at h
  refine ⟨hgeq, fun ν hνf hνd ↦ ?_⟩
  have hν0 := ae_eq_zero_of_hasWeakDirichletGrad_zero hp.le hΩ hΩb hsub0 hνd
  exact hν0.mono fun x hx ↦ sub_eq_zero.mp hx

/-- For `N ≠ 0`, `1 < p`, and a bounded open set `Ω`, every
`u : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)` admits a Borel-measurable representative `w` agreeing
`volume`-a.e. on `Ω` with `W1p.value u` and satisfying
`HasWeakDirichletGrad p Ω w (Ω.indicator (W1p.gradient u))`. -/
theorem exists_hasWeakDirichletGrad_of_w1p0 [NeZero N] {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (u : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable w ∧
      w =ᵐ[volume.restrict Ω] (W1p.value (u : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → ℝ) ∧
      HasWeakDirichletGrad p Ω w
        (Ω.indicator (W1p.gradient (u : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) := by
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  let uW : W1p volume U (ENNReal.ofReal p) := u
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hcl : uW ∈ closure (Set.range (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p))) := by
    rw [← coe_w1p0Submodule]; exact u.2
  have hget : ∀ n : ℕ, ∃ ψ : 𝓓(U, ℝ),
      dist (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) ψ) uW <
        (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n := fun n ↦ by
    rcases Metric.mem_closure_iff.mp hcl ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n) (by positivity) with
      ⟨_, ⟨ψ, rfl⟩, hlt⟩
    exact ⟨ψ, by rwa [dist_comm]⟩
  choose ψSeq hψ_dist using hget
  let uSeq : ℕ → W1p volume U (ENNReal.ofReal p) :=
    fun n ↦ W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) (ψSeq n)
  let vSeq : ℕ → Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) := fun n ↦ W1p.value (uSeq n)
  let gSeq : ℕ → Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ W1p.gradient (uSeq n)
  have hval_ae : ∀ n, (vSeq n : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω]
      (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) := fun n ↦
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := ENNReal.ofReal p) (ψSeq n)
  have hgrad_ae : ∀ n, (gSeq n : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict Ω] gradient (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) := fun n ↦ by
    change W1p.gradient (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) (ψSeq n)) =ᵐ[_] _
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) (ENNReal.ofReal p) (ψSeq n)
  have hfast : ∀ n, (eLpNorm (fun x ↦
      gradient (ψSeq (n + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
      gradient (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x) (ENNReal.ofReal p)
      (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    have hae : (fun x ↦ gradient (ψSeq (n + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
        gradient (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x) =ᵐ[volume.restrict Ω]
        ⇑(W1p.gradient (uSeq (n + 1) - uSeq n)) := by
      filter_upwards [hgrad_ae (n + 1), hgrad_ae n,
        Lp.coeFn_sub (gSeq (n + 1)) (gSeq n)] with x hx1 hx0 hsub
      rw [W1p.gradient_sub, hsub, Pi.sub_apply, hx1, hx0]
    rw [eLpNorm_congr_ae hae]
    have hnorm : (eLpNorm (⇑(W1p.gradient (uSeq (n + 1) - uSeq n))) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal = ‖W1p.gradient (uSeq (n + 1) - uSeq n)‖ :=
      (Lp.norm_def (W1p.gradient (uSeq (n + 1) - uSeq n))).symm
    rw [hnorm]
    calc ‖W1p.gradient (uSeq (n + 1) - uSeq n)‖ ≤ ‖uSeq (n + 1) - uSeq n‖ := W1p.norm_gradient_le _
      _ = dist (uSeq (n + 1)) (uSeq n) := (dist_eq_norm _ _).symm
      _ ≤ dist (uSeq (n + 1)) uW + dist uW (uSeq n) := dist_triangle _ _ _
      _ ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) + (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n := by
          rw [dist_comm uW (uSeq n)]
          exact add_le_add (hψ_dist (n + 1)).le (hψ_dist n).le
      _ ≤ 1 * (1 / 4 : ℝ) ^ n := by
          have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
          rw [pow_succ]; nlinarith
  obtain ⟨B, hBm, hBΩ, hBcap, hBcauchy⟩ := ae_cauchy_of_testFunctionSeq_fast hp.le hΩ zero_le_one
    hfast
  let w : EuclideanSpace ℝ (Fin N) → ℝ :=
    (Ω \ B).indicator fun x ↦ (liminf (fun n ↦ ((ψSeq n x : ℝ) : EReal)) atTop).toReal
  have hw_meas : Measurable w :=
    ((Measurable.liminf fun n ↦
      ((ψSeq n).contDiff.continuous.measurable).coe_real_ereal).ereal_toReal).indicator
      (hΩ.measurableSet.diff hBm)
  have hw_lim : ∀ x ∈ Ω \ B, Tendsto (fun n ↦ (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop
      (𝓝 (w x)) := fun x hx ↦ by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hBcauchy x hx)
    have hEL : Tendsto (fun n ↦ ((ψSeq n x : ℝ) : EReal)) atTop (𝓝 (L : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hL
    have hwx : w x = L := by
      simp only [w, indicator_of_mem hx, hEL.liminf_eq, EReal.toReal_coe]
    rwa [hwx]
  have hν_ae : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν →
      ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun n ↦ (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop
        (𝓝 (w x)) := fun ν hνf hνd ↦ by
    have hνB : ν B = 0 :=
      measure_eq_zero_of_forall_compact_relSobolevCapacity_zero hΩ hνd hBm hBΩ hBcap
    have hnotB : ∀ᵐ x ∂(ν.restrict Ω), x ∉ B := by
      rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
      exact measure_mono_null (fun x ⟨hx, _⟩ ↦ by simpa using hx) hνB
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hnotB] with x hxΩ hxB
    exact hw_lim x ⟨hxΩ, hxB⟩
  have ht : Tendsto uSeq atTop (𝓝 uW) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hgeo : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 8 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hgeo) ε hε
    refine ⟨M, fun n hn ↦ (hψ_dist n).trans ?_⟩
    have hlt := hM n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hψ_val_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦ (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x -
      W1p.value uW x) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
    have hv_lp : Tendsto vSeq atTop (𝓝 (W1p.value uW)) := by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        ((W1p.valueL (mu := volume) (Omega := U) (p := ENNReal.ofReal p)).continuous.tendsto
          uW).comp ht
    have hv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' vSeq (W1p.value uW)).mp hv_lp
    refine hv.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hval_ae n] with x hx
    rw [Pi.sub_apply, hx]
  have hψ_grad_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦
      gradient (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x -
      W1p.gradient uW x) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
    have hg_lp : Tendsto gSeq atTop (𝓝 (W1p.gradient uW)) := by
      simpa only [Function.comp_def, W1p.gradientL_apply] using
        ((W1p.gradientL (mu := volume) (Omega := U) (p := ENNReal.ofReal p)).continuous.tendsto
          uW).comp ht
    have hg := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' gSeq (W1p.gradient uW)).mp hg_lp
    refine hg.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hgrad_ae n] with x hx
    rw [Pi.sub_apply, hx]
  have hw_ae_u : w =ᵐ[volume.restrict Ω] (W1p.value uW : EuclideanSpace ℝ (Fin N) → ℝ) := by
    have hvol_fin : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
    have hvol_ae := hν_ae volume hvol_fin (isPCapDiffuseOn_volume_of_isBounded hp.le hΩb)
    obtain ⟨ns, hns, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm hp0 hψ_val_tend).exists_seq_tendsto_ae
    filter_upwards [hvol_ae, hns_ae] with x hxw hxu
    exact tendsto_nhds_unique (hxw.comp hns.tendsto_atTop) hxu
  refine ⟨w, hw_meas, hw_ae_u, ?_⟩
  refine hasWeakDirGrad_of_approx hp
    (fun x hx ↦ indicator_of_notMem (s := Ω \ B) (fun h ↦ hx h.1) _)
    (fun x hx ↦ indicator_of_notMem hx _)
    ((Lp.memLp (W1p.value uW)).ae_eq hw_ae_u.symm)
    ((Lp.memLp (W1p.gradient uW)).ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm)
    (φSeq := fun n ↦ (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ))
    (fun n ↦ ⟨(ψSeq n).contDiff.of_le (by simp), (ψSeq n).hasCompactSupport,
      (ψSeq n).tsupport_subset⟩)
    (hψ_val_tend.congr fun n ↦ eLpNorm_congr_ae (hw_ae_u.symm.mono fun x hx ↦ by simp [hx]))
    (hψ_grad_tend.congr fun n ↦ eLpNorm_congr_ae
      ((indicator_ae_eq_restrict hΩ.measurableSet (⇑(W1p.gradient uW))).symm.mono fun x hx ↦ by
        simp only [hx, uW]))
    hν_ae

/-- Stability of `HasWeakDirichletGrad` under strong `W_0^{1,p}` convergence combined with `ν`-a.e.
convergence for every finite `p`-capacity diffuse measure `ν`. -/
theorem HasWeakDirichletGrad.of_tendsto_ae {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {wSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gwSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hwSeq : ∀ n, HasWeakDirichletGrad p Ω (wSeq n) (gwSeq n))
    (hw0 : ∀ x ∈ Ωᶜ, w x = 0)
    (hw_lp : MemLp w (ENNReal.ofReal p) (volume.restrict Ω))
    (hgw_lp : MemLp gw (ENNReal.ofReal p) (volume.restrict Ω))
    (hval : Tendsto (fun n ↦ eLpNorm (fun x ↦ wSeq n x - w x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n ↦ eLpNorm (fun x ↦ gwSeq n x - gw x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hae : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν →
      ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun n ↦ wSeq n x) atTop (𝓝 (w x))) :
    HasWeakDirichletGrad p Ω w (Ω.indicator gw) := by
  set pE := ENNReal.ofReal p
  have hpE_ge : (1 : ℝ≥0∞) ≤ pE := ENNReal.one_le_ofReal.mpr hp.le
  have hpick : ∀ n : ℕ, ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      (ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω) ∧
      eLpNorm (fun x ↦ φ x - wSeq n x) pE (volume.restrict Ω) <
        ENNReal.ofReal ((1 / 4 : ℝ) ^ n) ∧
      eLpNorm (fun x ↦ gradient φ x - gwSeq n x) pE (volume.restrict Ω) <
        ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := fun n ↦ by
    rcases hasWeakDirichletGrad_iff.mp (hwSeq n) with
      ⟨_, _, _, _, φSeq, hφ_r, hφ_v, hφ_g, _⟩
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 4 : ℝ) ^ n) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨j, hjv, hjg⟩ :=
      ((hφ_v.eventually (gt_mem_nhds hpos)).and (hφ_g.eventually (gt_mem_nhds hpos))).exists
    exact ⟨φSeq j, hφ_r j, hjv, hjg⟩
  choose φSeq hφ_r hφ_v hφ_g using hpick
  have hgeo_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
  have hφ_val_w : Tendsto (fun n ↦ eLpNorm (fun x ↦ φSeq n x - w x) pE (volume.restrict Ω))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hgeo_tend.add hval) (fun _ ↦ zero_le) fun n ↦ ?_
    have hs : (fun x ↦ φSeq n x - w x) =
        (fun x ↦ φSeq n x - wSeq n x) + fun x ↦ wSeq n x - w x := funext fun x ↦ by simp
    rw [hs]
    exact (eLpNorm_add_le hpE_ge).trans (add_le_add (hφ_v n).le le_rfl)
  have hφ_grad_gw : Tendsto (fun n ↦ eLpNorm (fun x ↦ gradient (φSeq n) x - Ω.indicator gw x)
      pE (volume.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hgeo_tend.add hgrad) (fun _ ↦ zero_le) fun n ↦ ?_
    have hae_s : (fun x ↦ gradient (φSeq n) x - Ω.indicator gw x) =ᵐ[volume.restrict Ω]
        (fun x ↦ gradient (φSeq n) x - gwSeq n x) + fun x ↦ gwSeq n x - gw x := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simp only [indicator_of_mem hx, Pi.add_apply]; abel
    rw [eLpNorm_congr_ae hae_s]
    exact (eLpNorm_add_le hpE_ge).trans (add_le_add (hφ_g n).le le_rfl)
  have hdiff_hw : ∀ n, HasWeakDirichletGrad p Ω (fun x ↦ φSeq n x - wSeq n x)
      (Ω.indicator (fun x ↦ gradient (φSeq n) x - gwSeq n x)) := fun n ↦
    (hasWeakDirichletGrad_of_contDiff_one hp (hφ_r n).1 (hφ_r n).2.1 (hφ_r n).2.2).sub
      hp hΩ (hwSeq n)
  have hdiff_fast : ∀ n, (eLpNorm (Ω.indicator (fun x ↦ gradient (φSeq n) x - gwSeq n x)) pE
      (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    rw [eLpNorm_congr_ae (indicator_ae_eq_restrict hΩ.measurableSet _)]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hφ_g n).le
    simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n)] using hle
  refine hasWeakDirGrad_of_approx hp hw0 (fun x hx ↦ indicator_of_notMem hx _)
    hw_lp (hgw_lp.ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm)
    hφ_r hφ_val_w hφ_grad_gw fun ν hνf hνd ↦ ?_
  have hdiff_ae := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp.le hΩ hΩb hdiff_hw zero_le_one
    hdiff_fast hνd
  filter_upwards [hdiff_ae, hae ν hνf hνd] with x hxd hxw
  simpa using hxd.add hxw

/-- For `1 < p` on a bounded open set `Ω`, any sequence `wSeq` of `HasWeakDirichletGrad` functions
whose weak gradients converge to `gw` in `L^p(Ω)` (where `HasWeakDirichletGrad p Ω w gw`) admits
a strictly increasing subsequence converging to `w` `ν`-a.e. on `Ω` for every finite `p`-capacity
diffuse measure `ν`. -/
theorem exists_subseq_ae_tendsto_of_hasWeakDirichletGrad {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {wSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gwSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hwSeq : ∀ n, HasWeakDirichletGrad p Ω (wSeq n) (gwSeq n))
    (hw : HasWeakDirichletGrad p Ω w gw)
    (hgrad : Tendsto (fun n ↦ eLpNorm (fun x ↦ gwSeq n x - gw x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
        IsPCapDiffuseOn p Ω ν →
        ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun n ↦ wSeq (φ n) x) atTop (𝓝 (w x)) := by
  have hex : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      eLpNorm (fun x ↦ gwSeq n x - gw x) (ENNReal.ofReal p) (volume.restrict Ω) <
        ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k ↦
    (Filter.tendsto_atTop'.mp hgrad _
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))).imp fun _ hN n hn ↦ hN n hn
  choose N₀ hN₀ using hex
  let φ : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_fast : ∀ k, (eLpNorm (Ω.indicator (fun x ↦ gwSeq (φ k) x - gw x))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [eLpNorm_congr_ae (indicator_ae_eq_restrict hΩ.measurableSet _)]
    have hlt : eLpNorm (fun x ↦ gwSeq (φ k) x - gw x) (ENNReal.ofReal p) (volume.restrict Ω) <
        ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
      cases k with
      | zero => exact hN₀ 0 (φ 0) le_rfl
      | succ m => exact hN₀ (m + 1) _ (le_max_right _ _)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
    simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k)] using hle
  refine ⟨φ, hφ_mono, fun ν hνf hνd ↦ ?_⟩
  have hsub_ae := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp.le hΩ hΩb
    (fun k ↦ (hwSeq (φ k)).sub hp hΩ hw) zero_le_one hφ_fast hνd
  filter_upwards [hsub_ae] with x hx
  simpa using hx.add (tendsto_const_nhds (x := w x))

end LinearAndW1p0

end TauCeti.PDE
