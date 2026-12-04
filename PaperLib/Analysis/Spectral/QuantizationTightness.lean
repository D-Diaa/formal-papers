/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Spatial Multiplication Operators, Cesàro Density-One Extraction, and Quantization Tightness

This module provides reusable, paper-independent functional-analytic infrastructure for
semiclassical and microlocal quantum ergodicity on compact Borel phase spaces `(α, μ)`:

## Main definitions

* `PaperLib.Analysis.Spectral.spatialMulLpCLM`: the bounded `ℂ`-linear multiplication operator
  `u ↦ (f : X → ℂ) · u` on `L²(X, ℂ; μ)` for `f ∈ C(X, ℝ)` on a compact Borel space `X`.
* `PaperLib.Analysis.Spectral.spatialMulLpOp`: the continuous `ℝ`-linear quantization map
  `C(X, ℝ) →L[ℝ] (L²(X, ℂ; μ) →L[ℂ] L²(X, ℂ; μ))` sending `f` to `spatialMulLpCLM μ f`.

## Main results

* `PaperLib.Analysis.Spectral.norm_complexOfRealCLM_compLp`: isometric preservation of `L²` norms
  under real-to-complex embedding `Complex.ofRealCLM.compLp`.
* `PaperLib.Analysis.Spectral.memLp_spatialMul`, `PaperLib.Analysis.Spectral.spatialMulLpCLM_def`,
  `PaperLib.Analysis.Spectral.spatialMulLpCLM_coeFn`,
  `PaperLib.Analysis.Spectral.norm_spatialMulLpCLM_le`,
  `PaperLib.Analysis.Spectral.spatialMulLpCLM_one`,
  `PaperLib.Analysis.Spectral.spatialMulLpCLM_mul`,
  `PaperLib.Analysis.Spectral.isSelfAdjoint_spatialMulLpCLM`,
  `PaperLib.Analysis.Spectral.re_inner_spatialMulLpCLM_nonneg`,
  `PaperLib.Analysis.Spectral.re_inner_spatialMulLpCLM_ofReal`: measurability, unfolding,
  unitality, exact multiplicativity, self-adjointness, positivity, and real-state quadratic-form
  compatibility of `spatialMulLpCLM`.
* `PaperLib.Analysis.Spectral.exists_density_one_nat_of_cesaro_zero`,
  `PaperLib.Analysis.Spectral.exists_density_one_of_cesaro_variance_zero`: diagonal Markov
  extraction of a single index-density-`1` subsequence on which Cesàro-vanishing variances converge
  simultaneously for all continuous observables `a ∈ C(α, ℝ)`.
* `PaperLib.Analysis.Spectral.tendsto_norm_sq_sub_re_inner_sq_of_asymp_mul`,
  `PaperLib.Analysis.Spectral.injective_of_selfAdjoint_asympMul_cosphereQE`: under standard Lean
  axioms, self-adjointness and asymptotic symbol multiplicativity imply
  `‖Op a (φ j)‖² - Re ⟪φ j, Op (a * a) (φ j)⟫_ℂ → 0`, forcing any cosphere-equidistributed
  quantization `Op` to be injective on `C(α, ℝ)` (ruling out fiber-averaging spatial collapse).
* `PaperLib.Analysis.Spectral.injective_spatialMulLpOp`: injectivity of the spatial multiplication
  quantization `spatialMulLpOp μ` on any compact Borel space with open-positive finite measure
  (accompanied by private non-degenerate `[0, 1]` and two-component chiral fiber separation
  witnesses).

## References

* Y. Colin de Verdière, *Ergodicité et fonctions propres du laplacien*, Comm. Math. Phys. 102
  (1985), no. 3, 497–502.
* M. Zworski, *Semiclassical Analysis*, GSM 138, Amer. Math. Soc., 2012, Chapter 15.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.Analysis.Spectral

section SpatialMultiplier

/-- Exact `L²` norm preservation of the canonical real-to-complex embedding
`Complex.ofRealCLM.compLp : L²(X, ℝ; μ) → L²(X, ℂ; μ)`. -/
theorem norm_complexOfRealCLM_compLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℝ 2 μ) : ‖Complex.ofRealCLM.compLp u‖ = ‖u‖ := by
  have hnorm : ∀ᵐ x ∂μ, ‖(Complex.ofRealCLM.compLp u : X → ℂ) x‖ = ‖(u : X → ℝ) x‖ :=
    (Complex.ofRealCLM.coeFn_compLp u).mono fun x hx ↦ by
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have heq : eLpNorm (Complex.ofRealCLM.compLp u : X → ℂ) 2 μ = eLpNorm (u : X → ℝ) 2 μ :=
    le_antisymm
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hnorm.mono fun _ h ↦ h.le))
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hnorm.mono fun _ h ↦ h.ge))
  rw [Lp.norm_def, Lp.norm_def, heq]

/-- Square-integrability of `x ↦ (f x : ℂ) * u x` for continuous `f : C(X, ℝ)` on a compact
space `X` and `u ∈ L²(X, ℂ; μ)`. -/
theorem memLp_spatialMul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) (u : Lp ℂ 2 μ) :
    MemLp (fun x ↦ (f x : ℂ) * u x) 2 μ :=
  ((Lp.memLp u).norm.const_mul ‖f‖).mono'
    ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u))
    (ae_of_all μ fun x ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))

/-- Bounded `ℂ`-linear spatial multiplication operator `u ↦ (f : X → ℂ) · u` on `L²(X, ℂ; μ)`
for a continuous real-valued observable `f ∈ C(X, ℝ)` on a compact Borel space `X`. -/
def spatialMulLpCLM {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_spatialMul μ f u).toLp (fun x ↦ (f x : ℂ) * u x)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_spatialMul μ f (u + v)).coeFn_toLp,
          (memLp_spatialMul μ f u).coeFn_toLp, (memLp_spatialMul μ f v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((memLp_spatialMul μ f u).toLp _)
            ((memLp_spatialMul μ f v).toLp _)] with x h1 h2 h3 h4 h5
        simp only [h1, h5, Pi.add_apply, h2, h3, h4, mul_add]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_spatialMul μ f (c • u)).coeFn_toLp,
          (memLp_spatialMul μ f u).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_spatialMul μ f u).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, smul_eq_mul]
        ring }
    ‖f‖
    fun u ↦ by
      change ‖(memLp_spatialMul μ f u).toLp (fun x ↦ (f x : ℂ) * u x)‖ ≤ ‖f‖ * ‖u‖
      rw [Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm ((memLp_spatialMul μ f u).toLp (fun x ↦ (f x : ℂ) * u x)) 2 μ ≤
          ENNReal.ofReal ‖f‖ * eLpNorm u 2 μ := by
        calc eLpNorm ((memLp_spatialMul μ f u).toLp (fun x ↦ (f x : ℂ) * u x)) 2 μ
            = eLpNorm (fun x ↦ (f x : ℂ) * u x) 2 μ :=
              eLpNorm_congr_ae (memLp_spatialMul μ f u).coeFn_toLp
          _ ≤ eLpNorm (‖f‖ • (u : X → ℂ)) 2 μ :=
              eLpNorm_mono_ae
                ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.mul
                  (Lp.aestronglyMeasurable u))
                (ae_of_all μ fun x ↦ by
                  rw [norm_mul, Complex.norm_real, Pi.smul_apply, norm_smul,
                    Real.norm_of_nonneg (norm_nonneg f)]
                  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))
          _ = ENNReal.ofReal ‖f‖ * eLpNorm u 2 μ := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg f)]
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg f)] at hto

/-- Definitional expansion of `spatialMulLpCLM` as `MemLp.toLp`. -/
theorem spatialMulLpCLM_def {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) (u : Lp ℂ 2 μ) :
    spatialMulLpCLM μ f u = (memLp_spatialMul μ f u).toLp (fun x ↦ (f x : ℂ) * u x) := by rfl

/-- Almost-everywhere evaluation of `spatialMulLpCLM`. -/
theorem spatialMulLpCLM_coeFn {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) (u : Lp ℂ 2 μ) :
    (spatialMulLpCLM μ f u : X → ℂ) =ᵐ[μ] fun x ↦ (f x : ℂ) * u x := by
  exact (memLp_spatialMul μ f u).coeFn_toLp

/-- Operator norm bound `‖spatialMulLpCLM μ f‖ ≤ ‖f‖`. -/
theorem norm_spatialMulLpCLM_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) :
    ‖spatialMulLpCLM μ f‖ ≤ ‖f‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- `spatialMulLpCLM μ 1` is the identity operator on `L²(X, ℂ; μ)`. -/
@[simp]
theorem spatialMulLpCLM_one {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) :
    spatialMulLpCLM μ 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  ext1 u; apply Lp.ext
  filter_upwards [spatialMulLpCLM_coeFn μ 1 u] with x hx
  simp [hx]

/-- Exact multiplicativity of `spatialMulLpCLM`: `M_{f * g} = M_f ∘ M_g`. -/
theorem spatialMulLpCLM_mul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f g : C(X, ℝ)) :
    spatialMulLpCLM μ (f * g) = (spatialMulLpCLM μ f).comp (spatialMulLpCLM μ g) := by
  ext1 u; apply Lp.ext
  filter_upwards [spatialMulLpCLM_coeFn μ (f * g) u,
    spatialMulLpCLM_coeFn μ f (spatialMulLpCLM μ g u),
    spatialMulLpCLM_coeFn μ g u] with x h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply, h1, h2, h3, ContinuousMap.mul_apply,
    Complex.ofReal_mul, mul_assoc]

/-- Exact self-adjointness of `spatialMulLpCLM μ f` for every real-valued `f ∈ C(X, ℝ)`. -/
theorem isSelfAdjoint_spatialMulLpCLM {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) :
    IsSelfAdjoint (spatialMulLpCLM μ f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪spatialMulLpCLM μ f u, v⟫_ℂ = ⟪u, spatialMulLpCLM μ f v⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [spatialMulLpCLM_coeFn μ f u, spatialMulLpCLM_coeFn μ f v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Positivity of `spatialMulLpCLM μ f` for every nonnegative `f ∈ C(X, ℝ)`. -/
theorem re_inner_spatialMulLpCLM_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x)
    (u : Lp ℂ 2 μ) :
    0 ≤ (⟪u, spatialMulLpCLM μ f u⟫_ℂ).re := by
  rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [spatialMulLpCLM_coeFn μ f u] with x hx
  change 0 ≤ (⟪u x, (spatialMulLpCLM μ f u : X → ℂ) x⟫_ℂ).re
  rw [hx, RCLike.inner_apply, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hf x) (Complex.normSq_nonneg _)

/-- On real-embedded `L²(X, ℝ; μ)` states, `Re ⟪u, M_f u⟫_ℂ = ∫ x, f x * (u x)^2 ∂μ`. -/
theorem re_inner_spatialMulLpCLM_ofReal {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) (u : Lp ℝ 2 μ) :
    (⟪Complex.ofRealCLM.compLp u,
        spatialMulLpCLM μ f (Complex.ofRealCLM.compLp u)⟫_ℂ).re =
      ∫ x, f x * (u x) ^ 2 ∂μ := by
  rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u,
    spatialMulLpCLM_coeFn μ f (Complex.ofRealCLM.compLp u)] with x hu hfu
  change (⟪(Complex.ofRealCLM.compLp u : X → ℂ) x,
      (spatialMulLpCLM μ f (Complex.ofRealCLM.compLp u) : X → ℂ) x⟫_ℂ).re = f x * (u x) ^ 2
  rw [hfu, hu, Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Bundled continuous `ℝ`-linear multiplication quantization
`f ↦ spatialMulLpCLM μ f : C(X, ℝ) →L[ℝ] (L²(X, ℂ; μ) →L[ℂ] L²(X, ℂ; μ))`. -/
def spatialMulLpOp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) :
    C(X, ℝ) →L[ℝ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := spatialMulLpCLM μ
      map_add' := fun f g ↦ by
        ext1 u; apply Lp.ext
        filter_upwards [spatialMulLpCLM_coeFn μ (f + g) u, spatialMulLpCLM_coeFn μ f u,
          spatialMulLpCLM_coeFn μ g u, Lp.coeFn_add (spatialMulLpCLM μ f u)
            (spatialMulLpCLM μ g u)] with x h1 h2 h3 h4
        simp only [FunLike.coe_add, Pi.add_apply, h1, h4, h2, h3,
          ContinuousMap.add_apply, Complex.ofReal_add, add_mul]
      map_smul' := fun c f ↦ by
        ext1 u; apply Lp.ext
        filter_upwards [spatialMulLpCLM_coeFn μ (c • f) u, spatialMulLpCLM_coeFn μ f u,
          Lp.coeFn_smul c (spatialMulLpCLM μ f u)] with x h1 h2 h3
        simp only [FunLike.coe_smul, Pi.smul_apply, h1, h3, h2,
          ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.real_smul, mul_assoc] }
    1
    fun f ↦ by rw [one_mul]; exact norm_spatialMulLpCLM_le μ f

/-- Pointwise evaluation of `spatialMulLpOp`. -/
@[simp, grind =]
theorem spatialMulLpOp_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (f : C(X, ℝ)) :
    spatialMulLpOp μ f = spatialMulLpCLM μ f := by rfl

end SpatialMultiplier

section DensityOneAndTightness

/-- Any subset `S ⊆ ℕ` of natural density `1` is infinite. -/
theorem infinite_of_ncard_div_tendsto_one {S : Set ℕ}
    (hS : Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1)) :
    S.Infinite := fun hfin ↦ by
  have hup : Tendsto (fun L : ℕ ↦ (S.ncard : ℝ) * (L : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (S.ncard : ℝ)
  have h0 : Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun L ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Set.ncard_le_ncard inter_subset_left hfin)) (by positivity))
  exact zero_ne_one (tendsto_nhds_unique h0 hS)

/-- Diagonal Markov extraction: if countably many nonnegative sequences `d m : ℕ → ℝ` each have
Cesàro averages tending to `0`, then there exists a single subset `S ⊆ ℕ` of natural density `1`
along which `d m j → 0` simultaneously for every `m : ℕ`. -/
theorem exists_density_one_nat_of_cesaro_zero {d : ℕ → ℕ → ℝ} (hd_nn : ∀ m j, 0 ≤ d m j)
    (hd_ces : ∀ m,
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (N + 1), d m j) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) ∧
      ∀ m : ℕ, Tendsto (fun j : S ↦ d m j.1) atTop (𝓝 0) := by
  have hncard_Iio (n : ℕ) : (Iio n).ncard = n := by
    rw [show Iio n = ↑(Finset.range n) by ext; simp, Set.ncard_coe_finset, Finset.card_range]
  let δ : ℕ → ℕ → ℝ := fun k j ↦ ∑ m ∈ Finset.range (k + 1), d m j
  have hδ_nn (k j : ℕ) : 0 ≤ δ k j := Finset.sum_nonneg fun m _ ↦ hd_nn m j
  have hδ_ces (k : ℕ) :
      Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, δ k j) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hsum (s : Finset ℕ) : Tendsto (fun J : ℕ ↦ ∑ m ∈ s,
        (((J + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (J + 1), d m j)) atTop (𝓝 0) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih => simp_rw [Finset.sum_insert hat]; simpa using (hd_ces a).add ih
    exact (hsum (Finset.range (k + 1))).congr fun J ↦ by
      dsimp only [δ]; push_cast; rw [Finset.sum_comm, Finset.mul_sum]
  have hexM (k : ℕ) : ∃ M : ℕ, 1 ≤ M ∧ ∀ L ≥ M,
      (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, δ k j < (1 / 4 : ℝ) ^ (k + 1) := by
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
    obtain ⟨M₀, hM₀⟩ := ((tendsto_order.1 (hδ_ces k)).2 _ hpos).exists_forall_of_atTop
    exact ⟨max M₀ 1, le_max_right _ _, fun L hL ↦ hM₀ L ((le_max_left _ _).trans hL)⟩
  choose M_cut hM_ge1 hM_bd using hexM
  let N_seq : ℕ → ℕ := Nat.rec (M_cut 0) fun k prev ↦ max (prev + 1) (M_cut (k + 1))
  have hN_strict : StrictMono N_seq :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hN_ge_M (k : ℕ) : M_cut k ≤ N_seq k := by
    cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hN_ge_succ (k : ℕ) : k + 1 ≤ N_seq k := by
    induction k with
    | zero => exact hM_ge1 0
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hN_strict (Nat.lt_succ_self k)))
  let Bseg : ℕ → Set ℕ :=
    fun k ↦ {j : ℕ | N_seq k ≤ j ∧ j < N_seq (k + 1) ∧ (1 / 2 : ℝ) ^ (k + 1) ≤ δ k j}
  have hseg_markov (r L : ℕ) :
      ((Bseg r ∩ Iio L).ncard : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) * (L : ℝ) := by
    classical
    rcases le_or_gt L (N_seq r) with hL_le | hL_gt
    · rw [show Bseg r ∩ Iio L = ∅ from eq_empty_iff_forall_notMem.2 fun j hj ↦
        Nat.not_lt.2 (hL_le.trans hj.1.1) hj.2, Set.ncard_empty, Nat.cast_zero]
      positivity
    · have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hL_gt)
      let _ : DecidablePred (fun j : ℕ ↦ j ∈ Bseg r) := Classical.decPred _
      let F_bad := Finset.filter (fun j : ℕ ↦ j ∈ Bseg r) (Finset.range L)
      have hcard_eq : (Bseg r ∩ Iio L).ncard = F_bad.card := by
        rw [show Bseg r ∩ Iio L = (F_bad : Set ℕ) by ext j; simp [F_bad, and_comm],
          Set.ncard_coe_finset]
      have hmarkov : (F_bad.card : ℝ) * (1 / 2 : ℝ) ^ (r + 1) ≤ ∑ j ∈ Finset.range L, δ r j :=
        (by simp [nsmul_eq_mul] : (F_bad.card : ℝ) * (1 / 2 : ℝ) ^ (r + 1) =
          ∑ _j ∈ F_bad, (1 / 2 : ℝ) ^ (r + 1)).trans_le <|
          (Finset.sum_le_sum fun j hj ↦ ((Finset.mem_filter.mp hj).2).2.2).trans <|
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hδ_nn r j
      have hmul := mul_lt_mul_of_pos_left (hM_bd r L ((hN_ge_M r).trans hL_gt.le)) hL_pos
      rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul, mul_comm (L : ℝ),
        show (1 / 4 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1) by
          rw [← mul_pow]; norm_num] at hmul
      rw [hcard_eq]; have : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1) := by positivity
      nlinarith
  let B : Set ℕ := Iio (N_seq 0) ∪ ⋃ k : ℕ, Bseg k
  let S : Set ℕ := Bᶜ
  have hB_zero : Tendsto (fun L : ℕ ↦ ((B ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, (1 / 2 : ℝ) ^ r₀ < ε / 2 :=
      exists_pow_lt_of_lt_one (half_pos hε) (by norm_num)
    let Nr : ℝ := Nat.cast (N_seq r₀)
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (Nr / (ε / 2))
    refine ⟨max L₀ 1, fun L hL ↦ ?_⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hL)
    have hdiv_lt : Nr / (L : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hL_pos]
      have h1 := (div_lt_iff₀ (half_pos hε)).1 hL₀
      have h2 : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast ((le_max_left _ _).trans hL)
      nlinarith
    have hcov : B ∩ Iio L ⊆ Iio (N_seq r₀) ∪ ⋃ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L) := by
      rintro j ⟨hj0 | hjU, hjL⟩
      · exact Or.inl (lt_of_lt_of_le hj0 (hN_strict.monotone (Nat.zero_le r₀)))
      · obtain ⟨r, hjr⟩ := mem_iUnion.1 hjU
        by_cases hrr₀ : r < r₀
        · exact Or.inl (lt_of_lt_of_le hjr.2.1 (hN_strict.monotone (Nat.succ_le_of_lt hrr₀)))
        · exact Or.inr (mem_iUnion₂.2 ⟨r, Finset.mem_Ico.2 ⟨not_lt.1 hrr₀,
            lt_of_le_of_lt ((Nat.le_of_succ_le (hN_ge_succ r)).trans hjr.1) hjL⟩, hjr, hjL⟩)
    have hfin_u : (⋃ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L)).Finite :=
      (Finset.Ico r₀ L).finite_toSet.biUnion fun _ _ ↦ (finite_Iio L).subset inter_subset_right
    have hbi (t : Finset ℕ) :
        (⋃ r ∈ t, (Bseg r ∩ Iio L)).ncard ≤ ∑ r ∈ t, (Bseg r ∩ Iio L).ncard := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert has]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hncard_le : (B ∩ Iio L).ncard ≤
        N_seq r₀ + ∑ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L).ncard :=
      (Set.ncard_le_ncard hcov ((finite_Iio _).union hfin_u)).trans <|
        (Set.ncard_union_le _ _).trans (by rw [hncard_Iio]; gcongr; exact hbi _)
    have hgeom : ∑ r ∈ Finset.Ico r₀ L, (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ r₀ := by
      rcases lt_or_ge r₀ L with hlt | hge
      · have htel (m : ℕ) (hm : r₀ ≤ m) :
            ∑ r ∈ Finset.Ico r₀ m, (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r₀ - (1 / 2 : ℝ) ^ m := by
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
        rw [htel L hlt.le]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L]
      · rw [Finset.Ico_eq_empty (not_lt.2 hge), Finset.sum_empty]; positivity
    have hB_real : ((B ∩ Iio L).ncard : ℝ) ≤ Nr + (1 / 2 : ℝ) ^ r₀ * (L : ℝ) := by
      have h1 : ((B ∩ Iio L).ncard : ℝ) ≤
          Nr + ∑ r ∈ Finset.Ico r₀ L, ((Bseg r ∩ Iio L).ncard : ℝ) := by
        dsimp only [Nr]; exact_mod_cast hncard_le
      have h2 := (Finset.sum_le_sum fun r (_ : r ∈ Finset.Ico r₀ L) ↦ hseg_markov r L).trans
        ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hgeom hL_pos.le))
      linarith
    have hdiv := div_le_div_of_nonneg_right hB_real hL_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hL_pos.ne'] at hdiv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith
  have hS_dens : Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    have hdiff := (tendsto_const_nhds (x := (1 : ℝ))).sub hB_zero
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL_ne : (L : ℝ) ≠ 0 := by positivity
    have hunion : (S ∩ Iio L) ∪ (B ∩ Iio L) = Iio L := by
      ext j; simp only [S, mem_union, mem_inter_iff, mem_compl_iff]
      exact ⟨fun h ↦ h.elim And.right And.right, fun hj ↦
        (Classical.em (j ∈ B)).elim (fun hjB ↦ Or.inr ⟨hjB, hj⟩) (fun hjB ↦ Or.inl ⟨hjB, hj⟩)⟩
    have hsum_card : (S ∩ Iio L).ncard + (B ∩ Iio L).ncard = L := by
      rw [← Set.ncard_union_eq (disjoint_compl_left.mono inter_subset_left inter_subset_left)
        ((finite_Iio L).subset inter_subset_right) ((finite_Iio L).subset inter_subset_right),
        hunion, hncard_Iio]
    have hcast : ((S ∩ Iio L).ncard : ℝ) + ((B ∩ Iio L).ncard : ℝ) = (L : ℝ) := by
      exact_mod_cast hsum_card
    rw [eq_sub_of_add_eq hcast, sub_div, div_self hL_ne]
  have hS_inf := infinite_of_ncard_div_tendsto_one hS_dens
  refine ⟨S, hS_dens, fun m ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 / 2 : ℝ) ^ r < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let k₀ : ℕ := max m r
  obtain ⟨s₀, hs₀S, hs₀_gt⟩ := hS_inf.exists_gt (N_seq k₀)
  have : Nonempty S := ⟨⟨s₀, hs₀S⟩⟩
  refine eventually_atTop.2 ⟨⟨s₀, hs₀S⟩, fun j (hj : s₀ ≤ j.1) ↦ ?_⟩
  have hj_ge : N_seq k₀ ≤ j.1 := le_trans hs₀_gt.le hj
  have hex_k : ∃ k : ℕ, N_seq k ≤ j.1 ∧ j.1 < N_seq (k + 1) := by
    have hbd (n : ℕ) (hlt : j.1 < N_seq n) : ∃ k : ℕ, N_seq k ≤ j.1 ∧ j.1 < N_seq (k + 1) := by
      induction n with
      | zero => exact absurd hlt (not_lt.2 ((hN_strict.monotone (Nat.zero_le k₀)).trans hj_ge))
      | succ n ih => exact (le_or_gt (N_seq n) j.1).elim (fun hle ↦ ⟨n, hle, hlt⟩) ih
    exact hbd (j.1 + 1) (lt_of_lt_of_le (Nat.lt_succ_self j.1)
      ((Nat.le_succ _).trans (hN_ge_succ (j.1 + 1))))
  obtain ⟨k, hk_spec, hk_lt⟩ := hex_k
  have hk₀_le_k : k₀ ≤ k :=
    Nat.lt_succ_iff.1 (hN_strict.lt_iff_lt.1 (lt_of_le_of_lt hj_ge hk_lt))
  have hδ_lt : δ k j.1 < (1 / 2 : ℝ) ^ (k + 1) := by
    by_contra hge
    exact j.2 (Or.inr (mem_iUnion.2 ⟨k, hk_spec, hk_lt, not_lt.1 hge⟩))
  have hd_le_δ : d m j.1 ≤ δ k j.1 :=
    Finset.single_le_sum (fun n _ ↦ hd_nn n j.1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_left m r).trans hk₀_le_k)))
  have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (((le_max_right m r).trans hk₀_le_k).trans (Nat.le_succ k))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn m j.1)]
  exact lt_of_le_of_lt (le_trans (le_of_lt (lt_of_le_of_lt hd_le_δ hδ_lt)) hpow_le) hr

/-- Simultaneous density-one convergence on a separable space `C(α, ℝ)` for a continuous linear
quantization `Op : C(α, ℝ) →L[ℝ] (H₀ →L[ℂ] H₀)` on unit states `φ : ℕ → H₀`. -/
theorem exists_density_one_of_cesaro_variance_zero {α H₀ : Type*}
    [TopologicalSpace α] [CompactSpace α] [TopologicalSpace.SeparableSpace C(α, ℝ)]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (φ : ℕ → H₀) (hφ : ∀ j, ‖φ j‖ = 1) (Op : C(α, ℝ) →L[ℝ] (H₀ →L[ℂ] H₀))
    (hOp_idx : ∀ a : C(α, ℝ),
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (N + 1),
          ((⟪φ j, Op a (φ j)⟫_ℂ).re - ∫ w, a w ∂μ) ^ 2) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) ∧
      ∀ a : C(α, ℝ),
        Tendsto (fun j : S ↦ (⟪φ j.1, Op a (φ j.1)⟫_ℂ).re) atTop (𝓝 (∫ w, a w ∂μ)) := by
  obtain ⟨a_seq, ha_dense⟩ := TopologicalSpace.exists_dense_seq C(α, ℝ)
  obtain ⟨S, hS_L, hS_seq⟩ := exists_density_one_nat_of_cesaro_zero
    (d := fun m j ↦ ((⟪φ j, Op (a_seq m) (φ j)⟫_ℂ).re - ∫ w, a_seq m w ∂μ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) fun m ↦ hOp_idx (a_seq m)
  refine ⟨S, hS_L, fun a ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let K_op : ℝ := ‖Op‖ + 2
  have hK_pos : 0 < K_op := by positivity
  obtain ⟨_, ⟨m, rfl⟩, hm_dist⟩ :=
    Metric.mem_closure_iff.mp (ha_dense a) (ε / (2 * K_op)) (by positivity)
  rw [dist_eq_norm] at hm_dist
  have hseq_abs : Tendsto (fun j : S ↦ |(⟪φ j.1, Op (a_seq m) (φ j.1)⟫_ℂ).re -
      ∫ w, a_seq m w ∂μ|) atTop (𝓝 0) := by
    have hsqrt := (hS_seq m).sqrt; rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun j ↦ Real.sqrt_sq_eq_abs _
  filter_upwards [(tendsto_order.1 hseq_abs).2 (ε / 2) (half_pos hε)] with j hj
  rw [Real.dist_eq]
  have hop_diff : |(⟪φ j.1, Op (a - a_seq m) (φ j.1)⟫_ℂ).re| ≤ ‖Op‖ * ‖a - a_seq m‖ := by
    refine (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    rw [hφ j.1, one_mul]
    exact ((Op (a - a_seq m)).le_opNorm _).trans (by rw [hφ j.1, mul_one]; exact Op.le_opNorm _)
  have hint_diff : |(∫ w, a w ∂μ) - ∫ w, a_seq m w ∂μ| ≤ ‖a - a_seq m‖ := by
    have ha_int : Integrable a μ :=
      a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ham_int : Integrable (a_seq m) μ :=
      (a_seq m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub ha_int ham_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all μ fun w ↦
      ContinuousMap.norm_coe_le_norm (a - a_seq m) w)).trans (by rw [probReal_univ, mul_one])
  have hsplit : (⟪φ j.1, Op a (φ j.1)⟫_ℂ).re - ∫ w, a w ∂μ =
      (⟪φ j.1, Op (a - a_seq m) (φ j.1)⟫_ℂ).re +
        ((⟪φ j.1, Op (a_seq m) (φ j.1)⟫_ℂ).re - ∫ w, a_seq m w ∂μ) -
        ((∫ w, a w ∂μ) - ∫ w, a_seq m w ∂μ) := by
    have hsub_op : (⟪φ j.1, Op (a - a_seq m) (φ j.1)⟫_ℂ).re =
        (⟪φ j.1, Op a (φ j.1)⟫_ℂ).re - (⟪φ j.1, Op (a_seq m) (φ j.1)⟫_ℂ).re := by
      rw [Op.map_sub, FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_re]
    linarith
  have htail : |(⟪φ j.1, Op (a - a_seq m) (φ j.1)⟫_ℂ).re| +
      |(∫ w, a w ∂μ) - ∫ w, a_seq m w ∂μ| < ε / 2 :=
    (add_le_add hop_diff hint_diff).trans_lt <|
      (show ‖Op‖ * ‖a - a_seq m‖ + ‖a - a_seq m‖ ≤ K_op * ‖a - a_seq m‖ by
        dsimp only [K_op]; nlinarith [norm_nonneg (a - a_seq m)]).trans_lt <|
        (mul_lt_mul_of_pos_left hm_dist hK_pos).trans_eq (by field_simp [hK_pos.ne'])
  rw [hsplit]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- **Quadratic-norm identity from self-adjointness and asymptotic symbol multiplicativity**:
for any self-adjoint asymptotically multiplicative quantization `Op` on unit vectors `φ`,
`‖Op a (φ j)‖² - Re ⟪φ j, Op (a * a) (φ j)⟫_ℂ → 0`. -/
theorem tendsto_norm_sq_sub_re_inner_sq_of_asymp_mul {α H₀ : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (Op : C(α, ℝ) →L[ℝ] (H₀ →L[ℂ] H₀)) (φ : ℕ → H₀) (hφ : ∀ j, ‖φ j‖ = 1)
    (a : C(α, ℝ)) (hsa : IsSelfAdjoint (Op a))
    (hmul : Tendsto (fun j ↦ ‖Op (a * a) (φ j) - Op a (Op a (φ j))‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ‖Op a (φ j)‖ ^ 2 - (⟪φ j, Op (a * a) (φ j)⟫_ℂ).re) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun j ↦ ?_) hmul
  have hsym : ⟪Op a (φ j), Op a (φ j)⟫_ℂ = ⟪φ j, Op a (Op a (φ j))⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) (φ j) (Op a (φ j))
  have hnsq : ‖Op a (φ j)‖ ^ 2 = (⟪φ j, Op a (Op a (φ j))⟫_ℂ).re := by
    rw [← hsym, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rw [Real.norm_eq_abs, hnsq, ← Complex.sub_re, ← inner_sub_right]
  calc |((⟪φ j, Op a (Op a (φ j)) - Op (a * a) (φ j)⟫_ℂ)).re|
      ≤ ‖⟪φ j, Op a (Op a (φ j)) - Op (a * a) (φ j)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖φ j‖ * ‖Op a (Op a (φ j)) - Op (a * a) (φ j)‖ := norm_inner_le_norm _ _
    _ = ‖Op (a * a) (φ j) - Op a (Op a (φ j))‖ := by rw [hφ j, one_mul, norm_sub_rev]

/-- **Symbol-calculus tightness (injectivity of `Op`, ruling out `Op_{avg}` and fiber-odd
annihilation)**: under standard Lean axioms, any continuous linear quantization `Op` on a compact
Borel space `(α, μ)` with open-positive finite measure `μ` that is self-adjoint, asymptotically
multiplicative on unit vectors `φ`, and equidistributed along an infinite subset `S ⊆ ℕ` is
injective on `C(α, ℝ)` (in particular, `Op a ≠ 0` for every nonzero `a ∈ C(α, ℝ)`). -/
theorem injective_of_selfAdjoint_asympMul_cosphereQE {α H₀ : Type*}
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure] [IsFiniteMeasure μ]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (Op : C(α, ℝ) →L[ℝ] (H₀ →L[ℂ] H₀)) (φ : ℕ → H₀) (hφ : ∀ j, ‖φ j‖ = 1)
    (hsa : ∀ a : C(α, ℝ), IsSelfAdjoint (Op a))
    (hmul : ∀ a c : C(α, ℝ), Tendsto (fun j ↦ ‖Op (a * c) (φ j) - Op a (Op c (φ j))‖) atTop (𝓝 0))
    {S : Set ℕ} (hS_inf : S.Infinite)
    (hQE : ∀ a : C(α, ℝ), Tendsto (fun j : S ↦ (⟪φ j.1, Op a (φ j.1)⟫_ℂ).re) atTop
      (𝓝 (∫ w, a w ∂μ))) :
    Function.Injective Op := by
  rw [injective_iff_map_eq_zero]
  intro a ha0
  by_contra hne
  have hex : ∃ w₀ : α, a w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
  obtain ⟨w₀, hw₀⟩ := hex
  have hpos : 0 < ∫ w, (a * a) w ∂μ :=
    (a * a).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _)
      (fun w ↦ mul_self_nonneg (a w)) (mul_ne_zero hw₀ hw₀)
  obtain ⟨s₀, hs₀⟩ := hS_inf.nonempty
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hval : Tendsto (Subtype.val : S → ℕ) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    obtain ⟨s, hsS, hsN⟩ := hS_inf.exists_gt N
    exact ⟨⟨s, hsS⟩, fun j hj ↦ le_trans hsN.le hj⟩
  have hlim0 : Tendsto (fun j : ℕ ↦ (⟪φ j, Op (a * a) (φ j)⟫_ℂ).re) atTop (𝓝 0) := by
    have hns := tendsto_norm_sq_sub_re_inner_sq_of_asymp_mul Op φ hφ a (hsa a) (hmul a a)
    simpa [ha0] using hns.neg
  have heq : ∫ w, (a * a) w ∂μ = 0 := tendsto_nhds_unique (hQE (a * a)) (hlim0.comp hval)
  linarith

/-- **Injectivity of spatial multiplication quantization**: on any compact Borel space `(X, μ)`
with open-positive finite measure `μ`,
`spatialMulLpOp μ : C(X, ℝ) →L[ℝ] (L²(X, ℂ; μ) →L[ℂ] L²(X, ℂ; μ))` is injective. -/
theorem injective_spatialMulLpOp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] :
    Function.Injective (spatialMulLpOp μ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf0
  by_contra hne
  have hex : ∃ x₀ : X, f x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  let u1 : Lp ℝ 2 μ := MemLp.toLp (fun _ : X ↦ (1 : ℝ)) (memLp_const (1 : ℝ))
  have h1 : ∫ x, (f * f) x * (u1 x) ^ 2 ∂μ = ∫ x, (f * f) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ) (μ := μ) (p := 2))] with x hx
    rw [show (u1 : X → ℝ) x = 1 from hx]; ring
  have hzero : ∫ x, (f * f) x * (u1 x) ^ 2 ∂μ = 0 := by
    rw [← re_inner_spatialMulLpCLM_ofReal μ (f * f) u1, spatialMulLpCLM_mul,
      show spatialMulLpCLM μ f = 0 from hf0]
    simp
  have hpos : 0 < ∫ x, (f * f) x ∂μ :=
    (f * f).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _)
      (fun x ↦ mul_self_nonneg (f x)) (mul_ne_zero hx₀ hx₀)
  linarith

/-- **Non-degenerate quantization witness** under standard Lean axioms: on any compact Borel space
`(X, μ)` with open-positive finite measure `μ` (such as `[0, 1]` with Lebesgue measure),
`spatialMulLpOp μ : C(X, ℝ) →L[ℝ] (L²(X, ℂ; μ) →L[ℂ] L²(X, ℂ; μ))` is unital, self-adjoint,
positive, exactly multiplicative, injective, and reproduces `∫ x, f x * (u x)² ∂μ` on real-embedded
`L²(X, ℝ; μ)` states. -/
private theorem spatialMulLpOp_nondegenerate_witness {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] :
    spatialMulLpOp μ 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) ∧
    (∀ f : C(X, ℝ), IsSelfAdjoint (spatialMulLpOp μ f)) ∧
    (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∀ u : Lp ℂ 2 μ, 0 ≤ (⟪u, spatialMulLpOp μ f u⟫_ℂ).re) ∧
    (∀ f g : C(X, ℝ), spatialMulLpOp μ (f * g) = (spatialMulLpOp μ f).comp (spatialMulLpOp μ g)) ∧
    Function.Injective (spatialMulLpOp μ) ∧
    (∀ (f : C(X, ℝ)) (u : Lp ℝ 2 μ),
      (⟪Complex.ofRealCLM.compLp u, spatialMulLpOp μ f (Complex.ofRealCLM.compLp u)⟫_ℂ).re =
        ∫ x, f x * (u x) ^ 2 ∂μ) :=
  ⟨spatialMulLpCLM_one μ, isSelfAdjoint_spatialMulLpCLM μ,
    fun _ hf u ↦ re_inner_spatialMulLpCLM_nonneg μ hf u,
    spatialMulLpCLM_mul μ, injective_spatialMulLpOp μ, re_inner_spatialMulLpCLM_ofReal μ⟩

/-- **Concrete `[0, 1]` non-degenerate witness** under standard Lean axioms: on the compact
nontrivial Borel space `Set.Icc (0 : ℝ) 1` equipped with the restriction of Lebesgue measure,
`spatialMulLpOp μ` is unital, self-adjoint, positive, exactly multiplicative, injective, and
reproduces `∫ x, f x * (u x)² ∂μ` on real-embedded `L²` states. -/
private theorem spatialMulLpOp_Icc_nondegenerate_witness :
    let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    IsFiniteMeasure μ ∧
    μ.IsOpenPosMeasure ∧
    spatialMulLpOp μ 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) ∧
    (∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), IsSelfAdjoint (spatialMulLpOp μ f)) ∧
    (∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ x, 0 ≤ f x) →
      ∀ u : Lp ℂ 2 μ, 0 ≤ (⟪u, spatialMulLpOp μ f u⟫_ℂ).re) ∧
    (∀ f g : C(Set.Icc (0 : ℝ) 1, ℝ),
      spatialMulLpOp μ (f * g) = (spatialMulLpOp μ f).comp (spatialMulLpOp μ g)) ∧
    Function.Injective (spatialMulLpOp μ) ∧
    (∀ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : Lp ℝ 2 μ),
      (⟪Complex.ofRealCLM.compLp u, spatialMulLpOp μ f (Complex.ofRealCLM.compLp u)⟫_ℂ).re =
        ∫ x, f x * (u x) ^ 2 ∂μ) := by
  set μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  change Nontrivial (Set.Icc (0 : ℝ) 1) ∧ IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
    spatialMulLpOp μ 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) ∧
    (∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), IsSelfAdjoint (spatialMulLpOp μ f)) ∧
    (∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ x, 0 ≤ f x) →
      ∀ u : Lp ℂ 2 μ, 0 ≤ (⟪u, spatialMulLpOp μ f u⟫_ℂ).re) ∧
    (∀ f g : C(Set.Icc (0 : ℝ) 1, ℝ),
      spatialMulLpOp μ (f * g) = (spatialMulLpOp μ f).comp (spatialMulLpOp μ g)) ∧
    Function.Injective (spatialMulLpOp μ) ∧
    (∀ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : Lp ℝ 2 μ),
      (⟪Complex.ofRealCLM.compLp u, spatialMulLpOp μ f (Complex.ofRealCLM.compLp u)⟫_ℂ).re =
        ∫ x, f x * (u x) ^ 2 ∂μ)
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hemb.comap_apply, image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  have hop : μ.IsOpenPosMeasure := by
    refine ⟨fun U hU hne ↦ ?_⟩
    rw [hemb.comap_apply]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨⟨x, hx⟩, hxV⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x hxV
    have hmM : max 0 (x - ε / 2) < min 1 (x + ε / 2) := by
      refine lt_min (max_lt zero_lt_one ?_) (max_lt ?_ ?_) <;> linarith [hx.1, hx.2]
    have hsub : Ioo (max 0 (x - ε / 2)) (min 1 (x + ε / 2)) ⊆
        Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) 1)) := by
      intro y hy
      have hy0 : 0 ≤ y := (le_max_left _ _).trans hy.1.le
      have hy1 : y ≤ 1 := hy.2.le.trans (min_le_left _ _)
      have hyV : y ∈ V := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        have hy_lo : x - ε / 2 < y := (le_max_right _ _).trans_lt hy.1
        have hy_hi : y < x + ε / 2 := hy.2.trans_le (min_le_right _ _)
        constructor <;> linarith
      exact ⟨⟨y, hy0, hy1⟩, hyV, rfl⟩
    have hpos_Ioo : 0 < volume (Ioo (max 0 (x - ε / 2)) (min 1 (x + ε / 2))) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hmM
    exact (hpos_Ioo.trans_le (measure_mono hsub)).ne'
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, by simp⟩⟩
  exact ⟨hnt, hfin, hop, spatialMulLpOp_nondegenerate_witness μ⟩

/-- **Fiber-averaging collapse separation witness**: on the two-component chiral fiber `Bool`
with balanced measure `μ₂ = \frac{1}{2}(\delta_{\mathrm{true}} + \delta_{\mathrm{false}})`,
the fiber-odd symbol `a_odd b = ±1` is nonzero (`a_odd * a_odd = 1`), yet any fiber-averaging
quantization `Op_avg(a) = M_{\bar{a}}` annihilates `a_odd` (`Op_avg a_odd = 0`) and violates
multiplicativity `Op_avg (a_odd * a_odd) ≠ (Op_avg a_odd) ∘ (Op_avg a_odd)`, whereas
`spatialMulLpOp μ₂` is injective (`spatialMulLpOp μ₂ a_odd ≠ 0`). -/
private theorem fiberAvg_kills_odd_symbol_witness :
    let μ₂ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
    let a_odd : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else -1, continuous_of_discreteTopology⟩
    let fiberAvg : C(Bool, ℝ) → C(Bool, ℝ) :=
      fun a ↦ ContinuousMap.const Bool ((a true + a false) / 2)
    a_odd ≠ 0 ∧
    fiberAvg a_odd = 0 ∧
    spatialMulLpOp μ₂ (fiberAvg a_odd) = 0 ∧
    spatialMulLpOp μ₂ (fiberAvg (a_odd * a_odd)) ≠
      (spatialMulLpOp μ₂ (fiberAvg a_odd)).comp (spatialMulLpOp μ₂ (fiberAvg a_odd)) ∧
    spatialMulLpOp μ₂ a_odd ≠ 0 := by
  set μ₂ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  set a_odd : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else -1, continuous_of_discreteTopology⟩
  set fiberAvg : C(Bool, ℝ) → C(Bool, ℝ) :=
    fun a ↦ ContinuousMap.const Bool ((a true + a false) / 2)
  change a_odd ≠ 0 ∧ fiberAvg a_odd = 0 ∧ spatialMulLpOp μ₂ (fiberAvg a_odd) = 0 ∧
    spatialMulLpOp μ₂ (fiberAvg (a_odd * a_odd)) ≠
      (spatialMulLpOp μ₂ (fiberAvg a_odd)).comp (spatialMulLpOp μ₂ (fiberAvg a_odd)) ∧
    spatialMulLpOp μ₂ a_odd ≠ 0
  have hodd_ne : a_odd ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : C(Bool, ℝ) ↦ f true) h
    norm_num [a_odd] at h1
  have havg_zero : fiberAvg a_odd = 0 := by
    ext b; simp [fiberAvg, a_odd]
  have havg_sq : fiberAvg (a_odd * a_odd) = 1 := by
    ext b; simp [fiberAvg, a_odd]
  have hprob : IsProbabilityMeasure μ₂ := by
    refine ⟨?_⟩
    simp only [μ₂, smul_apply, add_apply, Measure.dirac_apply_of_mem, mem_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hop : μ₂.IsOpenPosMeasure := by
    refine ⟨fun U _ ⟨b, hb⟩ ↦ ?_⟩
    have hdir_pos : 0 < μ₂ {b} := by
      cases b <;> simp [μ₂, smul_apply, ENNReal.ofNat_ne_top]
    exact (hdir_pos.trans_le (measure_mono (singleton_subset_iff.mpr hb))).ne'
  have h1_ne : ContinuousLinearMap.id ℂ (Lp ℂ 2 μ₂) ≠ 0 := fun h ↦ by
    let u1 : Lp ℂ 2 μ₂ := MemLp.toLp (fun _ : Bool ↦ (1 : ℂ)) (memLp_const (1 : ℂ))
    have hu_norm : ‖u1‖ = 1 := by
      have hsq : ∫ b, ‖(u1 : Bool → ℂ) b‖ ^ 2 ∂μ₂ = 1 := by
        have hcongr : ∫ b, ‖(u1 : Bool → ℂ) b‖ ^ 2 ∂μ₂ = ∫ _b : Bool, (1 : ℝ) ∂μ₂ := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℂ) (μ := μ₂) (p := 2))] with b hb
          rw [hb]; simp
        rw [hcongr, integral_const, probReal_univ, smul_eq_mul, mul_one]
      have hnorm2 : ‖u1‖ ^ 2 = 1 := by
        have hin : (⟪u1, u1⟫_ℂ).re = ∫ b, ‖(u1 : Bool → ℂ) b‖ ^ 2 ∂μ₂ := by
          rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
          refine integral_congr_ae (.of_forall fun b ↦ ?_)
          change (⟪(u1 : Bool → ℂ) b, (u1 : Bool → ℂ) b⟫_ℂ).re = ‖(u1 : Bool → ℂ) b‖ ^ 2
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        have hnsq : (⟪u1, u1⟫_ℂ).re = ‖u1‖ ^ 2 := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        linarith
      exact (sq_eq_one_iff.mp hnorm2).resolve_right (by linarith [norm_nonneg u1])
    have hid := congrArg (fun T : Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₂ ↦ ‖T u1‖) h
    simp [hu_norm] at hid
  refine ⟨hodd_ne, havg_zero, ?_, ?_, ?_⟩
  · rw [havg_zero, map_zero]
  · rw [havg_sq, havg_zero, map_zero, ContinuousLinearMap.comp_zero, spatialMulLpOp_apply,
      spatialMulLpCLM_one]
    exact h1_ne
  · exact (injective_spatialMulLpOp μ₂).ne_iff' (by rw [map_zero]) |>.mpr hodd_ne

end DensityOneAndTightness

end PaperLib.Analysis.Spectral
