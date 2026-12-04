/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CutoffEnergy

import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.ApproxGradConv
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedMeasures
import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Dal Maso–Murat–Orsina–Prignet Stability for Nonnegative $W_0^{1,p}$ Approximations

This module completes the renormalized stability theorem for nonnegative $W_0^{1,p}(\Omega)$
weak solutions of $-\Delta_p v_n = \mu_{0,n} + s_n\,\mathrm{d}x$ approximating a limit
capacity decomposition $\nu = \nu_0 + \mu_s$ ($\nu_0 = f - \mathrm{div}\,g$):

1. `exists_strongTruncLimit_approx`: diagonal extraction of a `StrongTruncLimit` subsequence from
   `GradConvLimit` and `tendsto_gradTrunc_Lp_approx`.
2. `tendsto_integral_sSeq_one_sub_rampPos_zero`: vanishing of the singular density pairing against
   `1 - rampPos R (T_{2R}(w_{\varphi(n)}))` via capacity cutoffs and localized truncation energy
   bounds.
3. `toRenormLimit_approx` and `tendstoNarrowOn_lamPos_approx`: passage to the compactly supported
   limit renormalized equation and narrow identification $\lambda_k^+ \to \mu_s$ on $\Omega$.
4. `TauCeti.PDE.renormalizedStability_of_w1p0_approx`: complete stability theorem exporting a
   subsequence converging a.e. on $\Omega$ to a nonnegative `IsRenormalizedPLaplaceSol`.

## Main declarations

* `TauCeti.PDE.renormalizedStability_of_w1p0_approx`: Dal Maso–Murat–Orsina–Prignet renormalized
  stability theorem for sequences of nonnegative $W_0^{1,p}(\Omega)$ approximating weak solutions.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

section ApproxStability

variable {N : ℕ}

private lemma integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r) {v : α → E}
    (hv : MemLp v (ENNReal.ofReal r) μ) : Integrable (fun x ↦ ‖v x‖ ^ r) μ := by
  simpa [ENNReal.toReal_ofReal hr.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma conj_conj_eq {p : ℝ} (hp1 : 1 < p) : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'; field_simp; ring

private lemma integrable_mul_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : AEStronglyMeasurable a μ)
    (hb : ∀ x, |a x| ≤ B) (hf : Integrable f μ) : Integrable (fun x ↦ a x * f x) μ :=
  (hf.norm.const_mul B).mono' (ha.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb x) le_rfl (abs_nonneg _) hB)

private lemma memLp_smul_of_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞} {a : α → ℝ} {v : α → E} {B : ℝ} (hB : 0 ≤ B)
    (ha : AEStronglyMeasurable a μ) (hv : MemLp v r μ) (hb : ∀ᵐ x ∂μ, |a x| ≤ B) :
    MemLp (fun x ↦ a x • v x) r μ :=
  (hv.const_smul B).mono (ha.smul hv.aestronglyMeasurable) (hb.mono fun _ hx ↦ by
    change ‖a _ • v _‖ ≤ ‖B • v _‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma eLpNorm_smul_toReal_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞} {a : α → ℝ} {v : α → E} {B : ℝ} (hB : 0 ≤ B)
    (hav : AEStronglyMeasurable (fun x ↦ a x • v x) μ) (hv : MemLp v r μ) (hb : ∀ x, |a x| ≤ B) :
    (eLpNorm (fun x ↦ a x • v x) r μ).toReal ≤ B * (eLpNorm v r μ).toReal := by
  have hle : eLpNorm (fun x ↦ a x • v x) r μ ≤ ENNReal.ofReal B * eLpNorm v r μ := by
    conv_rhs => rw [← Real.norm_of_nonneg hB, ofReal_norm, ← eLpNorm_const_smul]
    exact eLpNorm_mono hav fun x ↦ by
      change ‖a x • v x‖ ≤ ‖B • v x‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at htr

private lemma eLpNorm_le_of_integral_rpow {r C : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω))
    (hen : ∫ x in Ω, ‖v x‖ ^ r ∂volume ≤ C) :
    (eLpNorm v (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤ C ^ (1 / r) := by
  have hpow := Real.rpow_le_rpow (by positivity)
    (eLpNorm_toReal_rpow_eq_integral hr hv ▸ hen) (by positivity : 0 ≤ 1 / r)
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one] at hpow

private lemma mul_div_le_of_add_one {a c ε : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hε : 0 ≤ ε) :
    a * (ε / (c * (a + 1))) ≤ ε / c := by
  rw [show a * (ε / (c * (a + 1))) = ε * (a / (c * (a + 1))) by ring,
    show ε / c = ε * (1 / c) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hε; rw [div_le_div_iff₀ (by positivity) hc]; nlinarith

private lemma eq_coe_symmTruncEReal_of_abs_lt {m : ℝ} (hm : 0 < m) {z : EReal}
    (h : |symmTruncEReal m z| < m) : z = (symmTruncEReal m z : EReal) := by
  cases z with
  | bot | top => simp [abs_of_pos hm] at h
  | coe t =>
    rw [symmTruncEReal_coe, symmTrunc_def] at h ⊢
    by_cases h1 : t ≤ -m
    · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg, abs_of_pos hm] at h
      exact (lt_irrefl m h).elim
    · by_cases h2 : m ≤ t
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_pos hm] at h
        exact (lt_irrefl m h).elim
      · push Not at h1 h2; rw [min_eq_right h2.le, max_eq_right h1.le]

private structure ApproxStabCtx {N : ℕ} (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) where
  hp1 : 1 < p
  hpN : p ≤ (N : ℝ)
  hΩ : IsOpen Ω
  hΩb : Bornology.IsBounded Ω
  μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N))
  fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  hw_m : ∀ n, Measurable (w n)
  hw_nn : ∀ n x, 0 ≤ w n x
  hμ₀_fin : ∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω)
  hμ₀_diff : ∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n)
  hμ₀_rep : ∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n)
  hs_nn : ∀ n x, 0 ≤ sSeq n x
  hs_int : ∀ n, IntegrableOn (sSeq n) Ω volume
  huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀Seq n + densityMeasure Ω (sSeq n)) 0 0 0
    (fSeq n + sSeq n) (gSeq n) (fun x ↦ (w n x : EReal))
  hv_eq : ∀ n, ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
    HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
    ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradPhi x⟫_ℝ ∂volume =
      (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume
  M_data : ℝ
  hM_nn : 0 ≤ M_data
  hEn : ∀ n {m : ℝ}, 0 < m →
    ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data)
  hdLim : IsCapacityDecomp p Ω ν ν₀ μs f g
  hf_l1 : Tendsto (fun n ↦ ∫ x in Ω, |fSeq n x - f x| ∂volume) atTop (𝓝 0)
  hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
    Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * ψ x ∂volume))
  hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
    (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0)
  hs_narrow : TendstoNarrowOn Ω atTop
    (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (sSeq n x))).restrict Ω) μs

/-! ### 1. Strong Truncation Limit and Singular-Cutoff Vanishing -/

private lemma exists_strongTruncLimit_approx [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxStabCtx p Ω ν ν₀ μs f g)
    (L : GradConvLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq
      (fun n x ↦ (C.w n x : EReal)) C.huSeq C.M_data) :
    ∃ (S : StrongTruncLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq
        (fun n x ↦ (C.w n x : EReal)) C.huSeq)
      (sub : ℕ → ℕ), StrictMono sub ∧ S.φ = L.φ ∘ sub ∧ ∀ x, 0 ≤ S.u x := by
  have hp0 : 0 < p := zero_lt_one.trans C.hp1
  have hstrong : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (L.φ n)) k x -
        L.gradTruncLim k x) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := fun _ hk ↦
    tendsto_gradTrunc_Lp_approx C.hp1 C.hpN C.hΩ C.hΩb C.hw_m C.hw_nn C.hμ₀_fin C.hμ₀_diff
      C.hμ₀_rep C.hs_nn C.hs_int C.huSeq C.hv_eq C.hM_nn C.hEn L C.hdLim C.hf_weak C.hg_conv
      C.hs_narrow hk
  have hstrong_tr : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (L.φ n)) k x -
        L.gradTruncLim k x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) :=
    fun k hk ↦ by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hstrong k hk)
  have hstep : ∀ n prev : ℕ, ∃ j : ℕ, prev < j ∧ ∀ m ≤ n,
      (eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (L.φ j)) ((m : ℝ) + 1) x -
        L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        (1 / 4 : ℝ) ^ n := fun n prev ↦ by
    have hev_all : ∀ m ∈ Finset.range (n + 1), ∀ᶠ j in atTop,
        (eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (L.φ j)) ((m : ℝ) + 1) x -
          L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (1 / 4 : ℝ) ^ n := fun m _ ↦
      ((hstrong_tr ((m : ℝ) + 1) (by positivity)).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n))).mono fun _ hj ↦ hj.le
    obtain ⟨J, hJ⟩ :=
      eventually_atTop.mp ((Filter.eventually_all_finset (Finset.range (n + 1))).mpr hev_all)
    refine ⟨max J (prev + 1), by omega, fun m hm ↦ ?_⟩
    exact hJ (max J (prev + 1)) (le_max_left _ _) m (Finset.mem_range.mpr (by omega))
  let sub : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    (fun n prev ↦ Classical.choose (hstep (n + 1) prev))
  have hsub_mono : StrictMono sub :=
    strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hstep (n + 1) (sub n))).1
  have hsub_bd : ∀ n m, m ≤ n →
      (eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (L.φ (sub n))) ((m : ℝ) + 1) x -
        L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        (1 / 4 : ℝ) ^ n := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (sub k))).2
  let φ' : ℕ → ℕ := L.φ ∘ sub
  have hφ'_mono : StrictMono φ' := L.strictMono_φ.comp hsub_mono
  let u : EuclideanSpace ℝ (Fin N) → EReal :=
    Ω.indicator fun x ↦ liminf (fun n ↦ (C.w (φ' n) x : EReal)) atTop
  have hmeas_u : Measurable u :=
    (Measurable.liminf fun n ↦ (EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
      (C.hw_m (φ' n))).indicator C.hΩ.measurableSet
  have hzero_compl : ∀ x ∈ Ωᶜ, u x = 0 := fun x hx ↦ indicator_of_notMem hx _
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    dsimp only [u]
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ]
      exact le_liminf_of_le
        (h := Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (C.hw_nn (φ' n) x))
    · rw [indicator_of_notMem hxΩ]
  have hu_ae_eq : u =ᵐ[volume.restrict Ω] L.uLim := by
    filter_upwards [ae_restrict_mem C.hΩ.measurableSet, L.ae_tendsto_uLim] with x hxΩ hx
    dsimp only [u]; rw [indicator_of_mem hxΩ]
    exact (hx.comp hsub_mono.tendsto_atTop).liminf_eq
  have hae_fin : ∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤ := by
    filter_upwards [hu_ae_eq, L.ae_finite_uLim] with x heq hf; rwa [heq]
  have hae_u :
      ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ (C.w (φ' n) x : EReal)) atTop (𝓝 (u x)) := by
    filter_upwards [hu_ae_eq, L.ae_tendsto_uLim] with x heq hx
    rw [heq]; exact hx.comp hsub_mono.tendsto_atTop
  have hdecay : Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 1) * (3 * C.M_data)) ^ (1 / p)) / ((m : ℝ) + 1))
      atTop (𝓝 0) := by
    have hpow_eq : ∀ m : ℕ, ((((m : ℝ) + 1) * (3 * C.M_data)) ^ (1 / p)) / ((m : ℝ) + 1) =
        (3 * C.M_data) ^ (1 / p) * (((m : ℝ) + 1) ^ (-(1 - 1 / p))) := fun m ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [Real.mul_rpow hm.le (mul_nonneg (by norm_num) C.hM_nn), Real.rpow_neg hm.le,
        Real.rpow_sub hm, Real.rpow_one]
      field_simp
    simp_rw [hpow_eq]
    have hexp : 0 < 1 - 1 / p := by have h1 : 1 / p < 1 := (div_lt_one hp0).mpr C.hp1; linarith
    have ht1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (3 * C.M_data) ^ (1 / p))).mul
      ((tendsto_rpow_neg_atTop hexp).comp ht1)
  have hm_ex : ∀ j : ℕ, ∃ m : ℕ,
      ((((m : ℝ) + 1) * (3 * C.M_data)) ^ (1 / p)) / ((m : ℝ) + 1) ≤ (1 / 4 : ℝ) ^ j :=
    fun j ↦ by
      obtain ⟨m, hm⟩ := (hdecay.eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ j))).exists
      exact ⟨m, hm.le⟩
  choose mSeq hmSeq using hm_ex
  have hscale_hw : ∀ j : ℕ, HasWeakDirichletGrad p Ω
      ((((mSeq j : ℝ) + 1)⁻¹) • L.tLim ((mSeq j : ℝ) + 1))
      (Ω.indicator ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1))) := fun j ↦
    (L.hasWeakDirichletGrad_tLim ((mSeq j : ℝ) + 1) (by positivity)).smul' C.hp1 C.hΩ _
  have hscale_fast : ∀ j : ℕ,
      (eLpNorm (Ω.indicator ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1)))
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ j := fun j ↦ by
    have hm : (0 : ℝ) < (mSeq j : ℝ) + 1 := by positivity
    have hglp := (hasWeakDirichletGrad_iff.mp
      (L.hasWeakDirichletGrad_tLim ((mSeq j : ℝ) + 1) hm)).2.2.1
    have h1 := eLpNorm_le_of_integral_rpow hp0 hglp (L.energy_tLim_le _ hm)
    have hind : eLpNorm (Ω.indicator ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1)))
        (ENNReal.ofReal p) (volume.restrict Ω) =
        eLpNorm ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1))
          (ENNReal.ofReal p) (volume.restrict Ω) :=
      eLpNorm_congr_ae (indicator_ae_eq_restrict C.hΩ.measurableSet _)
    have hsm : eLpNorm ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1))
        (ENNReal.ofReal p) (volume.restrict Ω) =
        ENNReal.ofReal (((mSeq j : ℝ) + 1)⁻¹) *
          eLpNorm (L.gradTruncLim ((mSeq j : ℝ) + 1)) (ENNReal.ofReal p) (volume.restrict Ω) := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [hind, hsm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_mul]
    calc ((mSeq j : ℝ) + 1)⁻¹ * (eLpNorm (L.gradTruncLim ((mSeq j : ℝ) + 1))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal
        ≤ ((mSeq j : ℝ) + 1)⁻¹ * (((mSeq j : ℝ) + 1) * (3 * C.M_data)) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((((mSeq j : ℝ) + 1) * (3 * C.M_data)) ^ (1 / p)) / ((mSeq j : ℝ) + 1) := by ring
      _ ≤ (1 / 4 : ℝ) ^ j := hmSeq j
  have hdiff_ae_int : ∀ (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
      IsFiniteMeasure (μ.restrict Ω) → IsPCapDiffuseOn p Ω μ →
      ∀ᵐ x ∂(μ.restrict Ω),
        Tendsto (fun n ↦ symmTruncEReal ((m : ℝ) + 1) (C.w (φ' n) x : EReal)) atTop
          (𝓝 (L.tLim ((m : ℝ) + 1) x)) := fun m μ _ hμd ↦ by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfast_shift : ∀ n : ℕ,
        (eLpNorm (Ω.indicator (renormGradTrunc (C.huSeq (φ' (n + m))) ((m : ℝ) + 1) -
          L.gradTruncLim ((m : ℝ) + 1))) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          1 * (1 / 4 : ℝ) ^ n := fun n ↦ by
      have heq : eLpNorm (Ω.indicator (renormGradTrunc (C.huSeq (φ' (n + m))) ((m : ℝ) + 1) -
          L.gradTruncLim ((m : ℝ) + 1))) (ENNReal.ofReal p) (volume.restrict Ω) =
          eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (L.φ (sub (n + m)))) ((m : ℝ) + 1) x -
            L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem C.hΩ.measurableSet] with x hxΩ
        simp [indicator_of_mem hxΩ, φ']
      rw [heq, one_mul]
      exact (hsub_bd (n + m) m (by omega)).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
    have hzero := ae_tendsto_zero_of_hasWeakDirichletGrad_fast C.hp1.le C.hΩ C.hΩb
      (fun n ↦ (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (φ' (n + m))) hm).sub C.hp1 C.hΩ
        (L.hasWeakDirichletGrad_tLim ((m : ℝ) + 1) hm)) zero_le_one hfast_shift hμd
    refine hzero.mono fun x hx ↦ ?_
    have hadd : Tendsto (fun n ↦ symmTruncEReal ((m : ℝ) + 1) (C.w (φ' (n + m)) x : EReal)) atTop
        (𝓝 (L.tLim ((m : ℝ) + 1) x)) := by
      simpa using hx.add (tendsto_const_nhds (x := L.tLim ((m : ℝ) + 1) x))
    exact (tendsto_add_atTop_iff_nat m).mp hadd
  have hae_diffuse_both : ∀ μ : Measure (EuclideanSpace ℝ (Fin N)),
      IsFiniteMeasure (μ.restrict Ω) → IsPCapDiffuseOn p Ω μ →
      ∀ᵐ x ∂(μ.restrict Ω),
        (u x ≠ ⊥ ∧ u x ≠ ⊤) ∧ Tendsto (fun n ↦ (C.w (φ' n) x : EReal)) atTop (𝓝 (u x)) :=
    fun μ hμf hμd ↦ by
      have hscale_zero := ae_tendsto_zero_of_hasWeakDirichletGrad_fast C.hp1.le C.hΩ C.hΩb
        hscale_hw zero_le_one hscale_fast hμd
      have hall_m : ∀ᵐ x ∂(μ.restrict Ω), ∀ m : ℕ,
          Tendsto (fun n ↦ symmTruncEReal ((m : ℝ) + 1) (C.w (φ' n) x : EReal)) atTop
            (𝓝 (L.tLim ((m : ℝ) + 1) x)) :=
        ae_all_iff.mpr fun m ↦ hdiff_ae_int m μ hμf hμd
      filter_upwards [ae_restrict_mem C.hΩ.measurableSet, hscale_zero, hall_m] with x hxΩ hsc hm_all
      obtain ⟨j, hj⟩ := (hsc.eventually
        (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).exists
      change (((mSeq j : ℝ) + 1)⁻¹) * L.tLim ((mSeq j : ℝ) + 1) x ∈
        Metric.ball (0 : ℝ) (1 / 2) at hj
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((mSeq j : ℝ) + 1)⁻¹)] at hj
      set Mj : ℝ := (mSeq j : ℝ) + 1
      have hMj_pos : 0 < Mj := by positivity
      have hlt_Mj : |L.tLim Mj x| < Mj := by
        linarith [(inv_mul_lt_iff₀ hMj_pos).mp hj]
      have ht_Mj := hm_all (mSeq j)
      have hev_lt : ∀ᶠ n in atTop, |symmTruncEReal Mj (C.w (φ' n) x : EReal)| < Mj :=
        (ht_Mj.abs).eventually (Iio_mem_nhds hlt_Mj)
      have ht_u :
          Tendsto (fun n ↦ (C.w (φ' n) x : EReal)) atTop (𝓝 ((L.tLim Mj x : ℝ) : EReal)) := by
        have hcoe := (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp ht_Mj
        refine hcoe.congr'
          (hev_lt.mono fun n hn ↦ (eq_coe_symmTruncEReal_of_abs_lt hMj_pos hn).symm)
      have hu_eq : u x = ((L.tLim Mj x : ℝ) : EReal) := by
        dsimp only [u]; rw [indicator_of_mem hxΩ]; exact ht_u.liminf_eq
      rw [hu_eq]
      exact ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ht_u⟩
  have htrunc_ae_diffuse : ∀ k : ℝ, 0 < k → ∀ μ : Measure (EuclideanSpace ℝ (Fin N)),
      IsFiniteMeasure (μ.restrict Ω) → IsPCapDiffuseOn p Ω μ →
      (fun x ↦ symmTruncEReal k (u x)) =ᵐ[μ.restrict Ω] L.tLim k := fun k hk μ hμf hμd ↦ by
    have hfast_mono : ∀ j prev : ℕ, ∃ n : ℕ, prev < n ∧
        (eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (φ' n)) k x - L.gradTruncLim k x)
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ (1 / 4 : ℝ) ^ j := fun j prev ↦ by
      have ht := (hstrong_tr k hk).comp hsub_mono.tendsto_atTop
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp
        (ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ j)))
      exact ⟨max N0 (prev + 1), by omega, (hN0 _ (le_max_left _ _)).le⟩
    let idx : ℕ → ℕ := Nat.rec (Classical.choose (hfast_mono 0 0))
      (fun j prev ↦ Classical.choose (hfast_mono (j + 1) prev))
    have hidx_mono : StrictMono idx :=
      strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hfast_mono (j + 1) (idx j))).1
    have hidx_bd : ∀ j : ℕ,
        (eLpNorm (Ω.indicator (renormGradTrunc (C.huSeq (φ' (idx j))) k - L.gradTruncLim k))
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ j := fun j ↦ by
      have heq : eLpNorm (Ω.indicator (renormGradTrunc (C.huSeq (φ' (idx j))) k -
          L.gradTruncLim k)) (ENNReal.ofReal p) (volume.restrict Ω) =
          eLpNorm (fun x ↦ renormGradTrunc (C.huSeq (φ' (idx j))) k x - L.gradTruncLim k x)
            (ENNReal.ofReal p) (volume.restrict Ω) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem C.hΩ.measurableSet] with x hxΩ
        simp [indicator_of_mem hxΩ]
      rw [heq, one_mul]
      cases j with
      | zero => exact (Classical.choose_spec (hfast_mono 0 0)).2
      | succ r => exact (Classical.choose_spec (hfast_mono (r + 1) (idx r))).2
    have hzero := ae_tendsto_zero_of_hasWeakDirichletGrad_fast C.hp1.le C.hΩ C.hΩb
      (fun j ↦ (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (φ' (idx j))) hk).sub C.hp1 C.hΩ
        (L.hasWeakDirichletGrad_tLim k hk)) zero_le_one hidx_bd hμd
    filter_upwards [hae_diffuse_both μ hμf hμd, hzero] with x ⟨_, hxu⟩ hxz
    have ht1 : Tendsto (fun j ↦ symmTruncEReal k (C.w (φ' (idx j)) x : EReal)) atTop
        (𝓝 (symmTruncEReal k (u x))) :=
      ((continuous_symmTruncEReal hk.le).continuousAt.tendsto.comp hxu).comp
        hidx_mono.tendsto_atTop
    have ht2 : Tendsto (fun j ↦ symmTruncEReal k (C.w (φ' (idx j)) x : EReal)) atTop
        (𝓝 (L.tLim k x)) := by
      simpa using hxz.add (tendsto_const_nhds (x := L.tLim k x))
    exact tendsto_nhds_unique ht1 ht2
  have htrunc_zero : ∀ k : ℝ, 0 < k → symmTruncEReal k (0 : EReal) = 0 := fun k hk ↦ by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, symmTruncEReal_coe, symmTrunc_def,
      min_eq_right hk.le, max_eq_right (by linarith)]
  have hvol_trunc_ae : ∀ k : ℝ, 0 < k →
      (fun x ↦ symmTruncEReal k (u x)) =ᵐ[volume.restrict Ω] L.tLim k := fun k hk ↦ by
    filter_upwards [hu_ae_eq, L.tLim_ae k hk] with x hxu hxt; rw [hxu, hxt]
  have hhw_trunc : ∀ k : ℝ, 0 < k →
      HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (L.gradTruncLim k) :=
    fun k hk ↦ by
      rcases hasWeakDirichletGrad_iff.mp (L.hasWeakDirichletGrad_tLim k hk) with
        ⟨ht_zero, ht_lp, hgt_lp, hibp, φs, hφs_c, hφs_lp, hφs_glp, hφs_dif⟩
      have hvol_ae := hvol_trunc_ae k hk
      have hfull_ae : (fun x ↦ symmTruncEReal k (u x)) =ᵐ[volume] L.tLim k := by
        have h1 : ∀ᵐ x ∂volume, x ∈ Ω → symmTruncEReal k (u x) = L.tLim k x :=
          (ae_restrict_iff' C.hΩ.measurableSet).mp hvol_ae
        filter_upwards [h1] with x hx
        by_cases hxΩ : x ∈ Ω
        · exact hx hxΩ
        · rw [hzero_compl x hxΩ, htrunc_zero k hk, ht_zero x hxΩ]
      refine hasWeakDirichletGrad_iff.mpr ⟨fun x hx ↦ by rw [hzero_compl x hx, htrunc_zero k hk],
        ht_lp.ae_eq hvol_ae.symm, hgt_lp, fun ψ hψc hψcs v ↦ ?_,
        φs, hφs_c, ?_, hφs_glp, fun μ hμf hμd ↦ ?_⟩
      · rw [← hibp ψ hψc hψcs v]
        exact integral_congr_ae (hfull_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      · refine hφs_lp.congr fun j ↦
          eLpNorm_congr_ae (hvol_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      · filter_upwards [hφs_dif μ hμf hμd, htrunc_ae_diffuse k hk μ hμf hμd] with x hlim heq
        rwa [heq]
  exact ⟨⟨φ', hφ'_mono, u, L.gradULim, L.gradTruncLim, hmeas_u, hzero_compl, hae_fin, hae_u,
    L.aestronglyMeasurable_gradULim,
    L.ae_tendsto_gradULim.mono fun x hx ↦ hx.comp hsub_mono.tendsto_atTop,
    hhw_trunc,
    fun k hk ↦ by filter_upwards [L.gradTruncLim_ae k hk, hu_ae_eq] with x hg hxu; rwa [hxu],
    fun k hk ↦ by filter_upwards [L.gradTruncLim_ae_strict k hk, hu_ae_eq] with x hg hxu; rwa [hxu],
    fun k hk ↦ ((L.tendsto_trunc_Lp k hk).comp hsub_mono.tendsto_atTop).congr fun n ↦
      eLpNorm_congr_ae ((hvol_trunc_ae k hk).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; rfl),
    fun k hk ↦ (L.ae_tendsto_gradTrunc k hk).mono fun x hx ↦ hx.comp hsub_mono.tendsto_atTop,
    fun k hk ↦ (hstrong k hk).comp hsub_mono.tendsto_atTop,
    fun k hk {Φ} hΦ ↦ (L.tendsto_weak_fluxTrunc k hk hΦ).comp hsub_mono.tendsto_atTop,
    fun μ hμf hμd ↦ (hae_diffuse_both μ hμf hμd).mono fun _ h ↦ h.1,
    fun μ hμf hμd ↦ (hae_diffuse_both μ hμf hμd).mono fun _ h ↦ h.2,
    fun k hk μ hμf hμd ↦ (hae_diffuse_both μ hμf hμd).mono fun _ h ↦
      (continuous_symmTruncEReal hk.le).continuousAt.tendsto.comp h.2,
    fun hr1 hrN ↦ L.memLp_fluxLim hr1 hrN,
    fun hr1 hrN ↦ (L.tendsto_flux_Lr hr1 hrN).comp hsub_mono.tendsto_atTop⟩,
    sub, hsub_mono, rfl, hu_nn⟩

private lemma integrable_sSeq_one_sub_rampPos {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {s w : EuclideanSpace ℝ (Fin N) → ℝ} (hs_int : IntegrableOn s Ω volume)
    (hw_m : Measurable w) {R : ℝ} (hR : 0 < R) :
    Integrable (fun x ↦ s x * (1 - rampPos R (symmTruncEReal (2 * R) (w x : EReal))))
      (volume.restrict Ω) := by
  have hrp := rampPos_props hR
  exact (integrable_mul_of_bound
    (a := fun x ↦ 1 - rampPos R (symmTruncEReal (2 * R) (w x : EReal))) zero_le_one
    (((continuous_const (y := (1 : ℝ))).sub (hrp.1.continuous.comp
      (continuous_symmTruncEReal (by linarith : 0 ≤ 2 * R)))).measurable.comp
      ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp hw_m)).aestronglyMeasurable
    (fun x ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (hrp.2.1 _).2)]
      linarith [(hrp.2.1 (symmTruncEReal (2 * R) (w x : EReal))).1])
    hs_int).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma tendsto_integral_sSeq_one_sub_rampPos_zero [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxStabCtx p Ω ν ν₀ μs f g)
    (L : GradConvLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq
      (fun n x ↦ (C.w n x : EReal)) C.huSeq C.M_data)
    {sub : ℕ → ℕ} (hsub_mono : StrictMono sub) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (L.φ (sub n)) x *
        (1 - rampPos R (symmTruncEReal (2 * R) ((C.w (L.φ (sub n)) x : ℝ) : EReal))) ∂volume)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans C.hp1
  have h2R : 0 < 2 * R := by linarith
  set q := p / (p - 1); have hq1 : 1 < q := (one_lt_div (sub_pos.mpr C.hp1)).mpr (by linarith)
  have hdS := C.hdLim.toSigned hp0
  rcases isSignedCapacityDecomp_iff.mp hdS with ⟨_, _, hμs_fin, _, _, _, _, _, _, hf_int, hg_lp, _⟩
  have hrp := rampPos_props hR
  obtain ⟨Cst, hCst_pos, hCst_b⟩ := exists_deriv_rampPos_bound
  let h : ℝ → ℝ := fun t ↦ 1 - rampPos R t
  have hh_cd : ContDiff ℝ 1 h := contDiff_const.sub hrp.1
  have hh_der : ∀ t, deriv h t = -deriv (rampPos R) t := fun t ↦ by
    change deriv (fun s ↦ 1 - rampPos R s) t = _; rw [deriv_const_sub]
  have hh_rng : ∀ t, 0 ≤ h t ∧ h t ≤ 1 := fun t ↦
    ⟨by linarith [(hrp.2.1 t).2], by linarith [(hrp.2.1 t).1]⟩
  have hh_b : ∀ t, |h t| ≤ 1 := fun t ↦ by rw [abs_of_nonneg (hh_rng t).1]; exact (hh_rng t).2
  have hh_db : ∀ t, |deriv h t| ≤ Cst / R := fun t ↦ by
    rw [hh_der, abs_neg, abs_of_nonneg (hCst_b hR t).1]; exact (hCst_b hR t).2.1
  set Gb := (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1; have hMnn := C.hM_nn
  set Ek2 := (2 * R * (3 * C.M_data)) ^ (1 / p)
  set J2 := (2 * R * (3 * C.M_data)) ^ ((p - 1) / p)
  have hEk2 : 0 ≤ Ek2 := (by positivity); have hJ2 : 0 ≤ J2 := by positivity
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  set δ : ℝ := ε / 8; have hδ : 0 < δ := by positivity
  obtain ⟨K, _, hK_comp, _, hK_sub, _, _, hK_cap, _, hK_mass, _, _, _⟩ :=
    exists_disjoint_compact_cap_zero_of_signedCapacityDecomp C.hΩ hdS hδ
  set ε_cut : ℝ := min 1 ((ε / (8 * ((Cst / R) * Gb + 1))) ^ p)
  have hε_cut : 0 < ε_cut := lt_min zero_lt_one (by positivity)
  set η_grad : ℝ := min
    ((ε_cut / (12 * (2 * R * (J2 + Gb) + 1))) ^ p) ((ε / (16 * (J2 + Gb + 1))) ^ p)
  set η_f : ℝ := min (ε_cut / (12 * (2 * R + 1))) (ε / 16)
  set η_g : ℝ := (ε_cut / (12 * (Ek2 + 1))) ^ q
  set η_cut : ℝ := min η_grad (min η_f η_g)
  have hη_cut : 0 < η_cut := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  obtain ⟨ψ, hψ_cd0, hψ_cs, hψ_ts, hψ_rng, hψ_K, hψ_grad, hψ_f, hψ_g⟩ :=
    exists_smoothCutoff_of_compact_cap_zero C.hp1 C.hΩ C.hΩb C.hΩ Subset.rfl hK_comp hK_sub hK_cap
      hf_int hg_lp hη_cut
  have hψ_cd : ContDiff ℝ 1 ψ := hψ_cd0.of_le (by simp)
  have hψ_b : ∀ x, |ψ x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hψ_rng x).1]; exact (hψ_rng x).2
  have hψ_hw := hasWeakDirichletGrad_of_contDiff_one C.hp1 hψ_cd hψ_cs hψ_ts
  have hψg_lp := (hasWeakDirichletGrad_iff.mp hψ_hw).2.2.1
  have hψg_norm : (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      ε / (16 * (J2 + Gb + 1)) := by
    have h1 := eLpNorm_le_of_integral_rpow hp0 hψg_lp
      (hψ_grad.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hev_cut := hsub_mono.tendsto_atTop.eventually
    (eventually_cutoff_energy_le_approx C.hp1 C.hΩ C.hΩb C.hw_m C.hw_nn C.hμ₀_fin
      C.hμ₀_diff C.hμ₀_rep C.hs_nn C.huSeq C.hv_eq C.hM_nn C.hEn L hf_int hg_lp C.hf_weak
      C.hg_conv h2R hε_cut hψ_cd hψ_cs hψ_ts hψ_rng
      (hψ_grad.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hψ_f.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (hψ_g.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hη_μs : ∫ x in Ω, (1 - ψ x) ∂μs < δ :=
    (integral_le_measure_diff_of_eq_zero_on_compact C.hΩ hK_comp hμs_fin
      (f := fun x ↦ 1 - ψ x) (continuous_const.sub hψ_cd.continuous)
      (fun x ↦ ⟨by linarith [(hψ_rng x).2], by linarith [(hψ_rng x).1]⟩)
      (fun x hx ↦ by rw [hψ_K x hx, sub_self])).trans_lt hK_mass
  have hs_1m_tend : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (L.φ (sub n)) x * (1 - ψ x) ∂volume) atTop
      (𝓝 (∫ x in Ω, (1 - ψ x) ∂μs)) :=
    (((tendstoNarrowOn_iff.mp C.hs_narrow) (fun x ↦ 1 - ψ x) (continuous_const.sub hψ_cd.continuous)
      ⟨1, fun x ↦ by rw [abs_of_nonneg (by linarith [(hψ_rng x).2])]; linarith [(hψ_rng x).1]⟩).comp
      (L.strictMono_φ.comp hsub_mono).tendsto_atTop).congr fun n ↦
        integral_densityMeasure_eq C.hΩ.measurableSet (C.hs_nn _) (C.hs_int _)
  have hev_g_bdd := ((eventually_eLpNorm_le_add_of_tendsto hq1.le zero_lt_one
    (fun n ↦ (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ (sub n)))).2.1) hg_lp
    (C.hg_conv.comp (L.strictMono_φ.comp hsub_mono).tendsto_atTop)).mono fun _ h ↦ h.1)
  have hev_f_l1 : ∀ᶠ n in atTop, ∫ x in Ω, |C.fSeq (L.φ (sub n)) x - f x| ∂volume ≤ ε / 16 :=
    ((C.hf_l1.comp (L.strictMono_φ.comp hsub_mono).tendsto_atTop).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 16))).mono fun _ h ↦ h.le
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hev_cut.and ((hs_1m_tend.eventually
    (Iio_mem_nhds hη_μs)).and (hev_g_bdd.and hev_f_l1)))
  refine ⟨N0, fun n hn ↦ ?_⟩
  rcases hN0 n hn with ⟨hcut, hs1m, hgb, hfl1⟩
  set m := L.φ (sub n)
  let rSeq : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ h (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal))
  have hr_m : Measurable rSeq :=
    (hh_cd.continuous.comp (continuous_symmTruncEReal h2R.le)).measurable.comp
      ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (C.hw_m m))
  have htr_hw := hasWeakDirichletGrad_renormGradTrunc (C.huSeq m) h2R
  have hζ_hw0 := hasWeakDirichletGrad_mul_comp_contDiff C.hp1 C.hΩ C.hΩb htr_hw hψ_hw hh_cd
    zero_le_one (by positivity : 0 ≤ Cst / R) zero_le_one hh_b hh_db hψ_b
  let ζ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ψ x * rSeq x
  let gζ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := Ω.indicator fun x ↦
    (-(deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) * ψ x)) •
      renormGradTrunc (C.huSeq m) (2 * R) x + rSeq x • gradient ψ x
  have hζ_hw : HasWeakDirichletGrad p Ω ζ gζ := by
    rw [show (fun x ↦ rSeq x * ψ x) = ζ from funext fun _ ↦ mul_comm _ _] at hζ_hw0
    exact hζ_hw0.congr_grad C.hp1 C.hΩ (by
      filter_upwards [ae_restrict_mem C.hΩ.measurableSet] with x hxΩ
      simp only [indicator_of_mem hxΩ, hh_der, neg_mul, rSeq])
  have hζ_b : ∀ x, |ζ x| ≤ 1 := fun x ↦ by
    dsimp only [ζ]; rw [abs_mul, abs_of_nonneg (hψ_rng x).1, abs_of_nonneg (hh_rng _).1]
    exact (mul_le_of_le_one_right (hψ_rng x).1 (hh_rng _).2).trans (hψ_rng x).2
  have heq_pde := C.hv_eq m ζ gζ hζ_hw ⟨1, hζ_b⟩
  have hμ₀_pair := pairing_of_hasDivergenceRepOn C.hp1 (C.hμ₀_fin m) (C.hμ₀_diff m) (C.hμ₀_rep m)
    hζ_hw zero_le_one hζ_b
  have hgt_lp := (hasWeakDirichletGrad_iff.mp htr_hw).2.2.1
  have hgt_fl_lp := memLp_pLaplaceVec_of_memLp C.hp1 hgt_lp
  have hgn_lp := (hasDivergenceRepOn_iff.mp (C.hμ₀_rep m)).2.1
  have hD_lp : MemLp (fun x ↦
      (-(deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) * ψ x)) •
        renormGradTrunc (C.huSeq m) (2 * R) x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    memLp_smul_of_bound (by positivity : 0 ≤ Cst / R)
      ((((hrp.1.continuous_deriv le_rfl).comp (continuous_symmTruncEReal h2R.le)).measurable.comp
        ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
          (C.hw_m m))).aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable).neg hgt_lp
      (Eventually.of_forall fun x ↦ by
        rw [abs_neg, abs_mul, abs_of_nonneg (hCst_b hR _).1, abs_of_nonneg (hψ_rng x).1]
        exact (mul_le_of_le_one_right (hCst_b hR _).1 (hψ_rng x).2).trans (hCst_b hR _).2.1)
  have hR_lp := memLp_smul_of_bound zero_le_one hr_m.aestronglyMeasurable hψg_lp
    (Eventually.of_forall fun _ ↦ hh_b _)
  have hLHS_split : ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (C.huSeq m) x), gζ x⟫_ℝ ∂volume =
      -(∫ x in Ω, deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) * ψ x *
        ‖renormGradTrunc (C.huSeq m) (2 * R) x‖ ^ p ∂volume) +
      ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * R) x),
        rSeq x • gradient ψ x⟫_ℝ ∂volume := by
    have hi1 : Integrable (fun x ↦
        deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) * ψ x *
          ‖renormGradTrunc (C.huSeq m) (2 * R) x‖ ^ p) (volume.restrict Ω) :=
      integrable_mul_of_bound (a := fun x ↦
          deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) * ψ x)
        (by positivity : 0 ≤ Cst / R)
        ((((hrp.1.continuous_deriv le_rfl).comp (continuous_symmTruncEReal h2R.le)).measurable.comp
          ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
            (C.hw_m m))).aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (fun x ↦ by
          rw [abs_mul, abs_of_nonneg (hCst_b hR _).1, abs_of_nonneg (hψ_rng x).1]
          exact (mul_le_of_le_one_right (hCst_b hR _).1 (hψ_rng x).2).trans (hCst_b hR _).2.1)
        (integrable_norm_rpow_of_memLp hp0 hgt_lp)
    have hi1_neg : Integrable (fun x ↦
        -(deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) * ψ x *
          ‖renormGradTrunc (C.huSeq m) (2 * R) x‖ ^ p)) (volume.restrict Ω) := hi1.neg
    have hi2 := integrable_inner_of_memLp hq1 hgt_fl_lp (by rw [conj_conj_eq C.hp1]; exact hR_lp)
    rw [← integral_neg, ← integral_add hi1_neg hi2]
    refine integral_congr_ae ?_
    filter_upwards [gradTrunc_ae_strict (C.huSeq m) C.hp1 C.hΩ C.hΩb h2R,
      ae_restrict_mem C.hΩ.measurableSet] with x hgt hxΩ
    simp only [gζ, indicator_of_mem hxΩ, inner_add_right, inner_smul_right]
    by_cases h2 :
        ((-(2 * R) : ℝ) : EReal) < (C.w m x : EReal) ∧ (C.w m x : EReal) < ((2 * R : ℝ) : EReal)
    · rw [show renormGradTrunc (C.huSeq m) (2 * R) x = renormGradU (C.huSeq m) x by
        simp only [hgt, h2, and_self, ↓reduceIte], inner_pLaplaceVec_self C.hp1]; ring
    · have h2R_le : 2 * R ≤ C.w m x := by
        by_contra hlt; push Not at hlt
        exact h2 ⟨EReal.coe_lt_coe_iff.mpr (by linarith [C.hw_nn m x]),
          EReal.coe_lt_coe_iff.mpr hlt⟩
      have hr0 : rSeq x = 0 := by
        dsimp only [rSeq, h]
        rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left h2R_le,
          max_eq_right (by linarith), hrp.2.2.2.1 (2 * R) le_rfl, sub_self]
      rw [show renormGradTrunc (C.huSeq m) (2 * R) x = 0 by simp only [hgt, h2, ↓reduceIte], hr0,
        pLaplaceVec_zero, inner_zero_left, inner_zero_right, norm_zero, Real.zero_rpow hp0.ne']
      ring
  have hLHS_le : ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (C.huSeq m) x), gζ x⟫_ℝ ∂volume ≤
      ε / 16 := by
    have hneg : 0 ≤ ∫ x in Ω, deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) *
        ψ x * ‖renormGradTrunc (C.huSeq m) (2 * R) x‖ ^ p ∂volume :=
      integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (hCst_b hR _).1 (hψ_rng x).1) (by positivity)
    have hRn : (eLpNorm (fun x ↦ rSeq x • gradient ψ x) (ENNReal.ofReal (q / (q - 1)))
        (volume.restrict Ω)).toReal ≤ (eLpNorm (gradient ψ) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal := by
      rw [conj_conj_eq C.hp1]
      simpa only [one_mul] using
        (eLpNorm_smul_toReal_le zero_le_one hR_lp.aestronglyMeasurable hψg_lp (fun _ ↦ hh_b _))
    have hinner := (abs_integral_inner_le_eLpNorm_mul hq1 hgt_fl_lp
      (by rw [conj_conj_eq C.hp1]; exact hR_lp)).trans
      (mul_le_mul (eLpNorm_pLaplaceVec_le_of_energy C.hp1 hgt_lp (C.hEn m h2R)) hRn
        ENNReal.toReal_nonneg (by positivity))
    have hGb : 0 ≤ Gb := by positivity
    have hbd := hinner.trans (mul_le_mul_of_nonneg_left (hψg_norm.trans
      (div_le_div_of_nonneg_left hε.le (by positivity)
        (by linarith : 16 * (J2 + 1) ≤ 16 * (J2 + Gb + 1)))) (by positivity))
    have hmul := hbd.trans
      (mul_div_le_of_add_one (by positivity) (by norm_num : (0 : ℝ) < 16) hε.le)
    linarith [le_abs_self (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * R) x),
      rSeq x • gradient ψ x⟫_ℝ ∂volume)]
  have hf_bd : |∫ x in Ω, C.fSeq m x * ζ x ∂volume| ≤ ε / 8 := by
    have hfm_int : Integrable (C.fSeq m) (volume.restrict Ω) :=
      (hasDivergenceRepOn_iff.mp (C.hμ₀_rep m)).1
    have hζ_m : Measurable ζ := hψ_cd.continuous.measurable.mul hr_m
    have hi1 : Integrable (fun x ↦ (C.fSeq m x - f x) * ζ x) (volume.restrict Ω) :=
      (hfm_int.sub hf_int).norm.mono'
        ((hfm_int.aestronglyMeasurable.sub hf_int.aestronglyMeasurable).mul
          hζ_m.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hζ_b x))
    have hi2 : Integrable (fun x ↦ f x * ζ x) (volume.restrict Ω) :=
      hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul hζ_m.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hζ_b x))
    have hsp : ∫ x in Ω, C.fSeq m x * ζ x ∂volume =
        (∫ x in Ω, (C.fSeq m x - f x) * ζ x ∂volume) + ∫ x in Ω, f x * ζ x ∂volume := by
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have h1 : |∫ x in Ω, (C.fSeq m x - f x) * ζ x ∂volume| ≤ ε / 16 := by
      rw [← Real.norm_eq_abs]
      refine ((norm_integral_le_integral_norm _).trans (integral_mono hi1.norm
        (hfm_int.sub hf_int).abs fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hζ_b x))).trans hfl1
    have hfψ_int : Integrable (fun x ↦ |f x| * ψ x) (volume.restrict Ω) :=
      hf_int.norm.mono' (hf_int.norm.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hψ_rng x).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hψ_rng x).2)
    have h2 : |∫ x in Ω, f x * ζ x ∂volume| ≤ ε / 16 := by
      rw [← Real.norm_eq_abs]
      refine ((norm_integral_le_integral_norm _).trans (integral_mono hi2.norm hfψ_int fun x ↦ by
        dsimp only [ζ]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hψ_rng x).1,
          abs_of_nonneg (hh_rng _).1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hψ_rng x).1 (hh_rng _).2) (abs_nonneg _))).trans ?_
      exact hψ_f.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  have hg_bd : |∫ x in Ω, ⟪gζ x, C.gSeq m x⟫_ℝ ∂volume| ≤ 3 * ε / 16 := by
    have hsp : ∫ x in Ω, ⟪gζ x, C.gSeq m x⟫_ℝ ∂volume =
        (∫ x in Ω, ⟪(-(deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) *
          ψ x)) • renormGradTrunc (C.huSeq m) (2 * R) x, C.gSeq m x⟫_ℝ ∂volume) +
        ∫ x in Ω, ⟪rSeq x • gradient ψ x, C.gSeq m x⟫_ℝ ∂volume := by
      rw [← integral_add (integrable_inner_of_memLp C.hp1 hD_lp hgn_lp)
        (integrable_inner_of_memLp C.hp1 hR_lp hgn_lp)]
      refine setIntegral_congr_fun C.hΩ.measurableSet fun x hxΩ ↦ ?_
      simp only [gζ, indicator_of_mem hxΩ, inner_add_left]
    have hD_en : ∫ x in Ω, ‖(-(deriv (rampPos R) (symmTruncEReal (2 * R)
        ((C.w m x : ℝ) : EReal)) * ψ x)) • renormGradTrunc (C.huSeq m) (2 * R) x‖ ^ p ∂volume ≤
        (Cst / R) ^ p * ε_cut := by
      have hgt_int := integrable_norm_rpow_of_memLp hp0 hgt_lp
      have hψgt_int : Integrable (fun x ↦ ψ x * ‖renormGradTrunc (C.huSeq m) (2 * R) x‖ ^ p)
          (volume.restrict Ω) :=
        integrable_mul_of_bound zero_le_one hψ_cd.continuous.aestronglyMeasurable hψ_b hgt_int
      refine (integral_mono (integrable_norm_rpow_of_memLp hp0 hD_lp)
        (hψgt_int.const_mul ((Cst / R) ^ p)) fun x ↦ ?_).trans ?_
      · have hcb := hCst_b hR (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal))
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hcb.1,
          abs_of_nonneg (hψ_rng x).1, Real.mul_rpow (mul_nonneg hcb.1 (hψ_rng x).1)
            (norm_nonneg _), Real.mul_rpow hcb.1 (hψ_rng x).1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (Real.rpow_le_rpow hcb.1 hcb.2.1 hp0.le)
          (Real.rpow_le_self_of_le_one (hψ_rng x).1 (hψ_rng x).2 C.hp1.le)
          (Real.rpow_nonneg (hψ_rng x).1 _) (by positivity)) (Real.rpow_nonneg (norm_nonneg _) p)
      · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcut (by positivity)
    have hD_norm : (eLpNorm (fun x ↦ (-(deriv (rampPos R) (symmTruncEReal (2 * R)
        ((C.w m x : ℝ) : EReal)) * ψ x)) • renormGradTrunc (C.huSeq m) (2 * R) x)
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        (Cst / R) * (ε / (8 * ((Cst / R) * Gb + 1))) := by
      have h1 := eLpNorm_le_of_integral_rpow hp0 hD_lp hD_en
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
      have h2 : ε_cut ^ (1 / p) ≤ ε / (8 * ((Cst / R) * Gb + 1)) := by
        have h3 := Real.rpow_le_rpow hε_cut.le (min_le_right _ _) (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h3
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hB1 : |∫ x in Ω, ⟪(-(deriv (rampPos R) (symmTruncEReal (2 * R) ((C.w m x : ℝ) : EReal)) *
        ψ x)) • renormGradTrunc (C.huSeq m) (2 * R) x, C.gSeq m x⟫_ℝ ∂volume| ≤ ε / 8 := by
      refine ((abs_integral_inner_le_eLpNorm_mul C.hp1 hD_lp hgn_lp).trans
        (mul_le_mul hD_norm hgb ENNReal.toReal_nonneg (by positivity))).trans ?_
      rw [show (Cst / R) * (ε / (8 * ((Cst / R) * Gb + 1))) * Gb =
        ((Cst / R) * Gb) * (ε / (8 * ((Cst / R) * Gb + 1))) by ring]
      exact mul_div_le_of_add_one (by positivity) (by norm_num : (0 : ℝ) < 8) hε.le
    have hB2 : |∫ x in Ω, ⟪rSeq x • gradient ψ x, C.gSeq m x⟫_ℝ ∂volume| ≤ ε / 16 := by
      have hRn : (eLpNorm (fun x ↦ rSeq x • gradient ψ x) (ENNReal.ofReal p)
          (volume.restrict Ω)).toReal ≤ ε / (16 * (J2 + Gb + 1)) := by
        refine le_trans ?_ hψg_norm
        simpa only [one_mul] using
          eLpNorm_smul_toReal_le zero_le_one hR_lp.aestronglyMeasurable hψg_lp (fun _ ↦ hh_b _)
      refine ((abs_integral_inner_le_eLpNorm_mul C.hp1 hR_lp hgn_lp).trans
        (mul_le_mul hRn hgb ENNReal.toReal_nonneg (by positivity))).trans ?_
      have hle : (ε / (16 * (J2 + Gb + 1))) * Gb ≤ Gb * (ε / (16 * (Gb + 1))) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε.le (by positivity)
          (by linarith : 16 * (Gb + 1) ≤ 16 * (J2 + Gb + 1))) (by positivity)
      exact hle.trans (mul_div_le_of_add_one (by positivity) (by norm_num : (0 : ℝ) < 16) hε.le)
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  have hs_ζ_le : ∫ x in Ω, C.sSeq m x * ζ x ∂volume ≤ 3 * ε / 8 := by
    linarith [neg_le_abs (∫ x in Ω, C.fSeq m x * ζ x ∂volume),
      neg_le_abs (∫ x in Ω, ⟪gζ x, C.gSeq m x⟫_ℝ ∂volume)]
  have hr_nn : 0 ≤ ∫ x in Ω, C.sSeq m x * rSeq x ∂volume :=
    integral_nonneg fun x ↦ mul_nonneg (C.hs_nn m x) (hh_rng _).1
  have hr_split : ∫ x in Ω, C.sSeq m x * rSeq x ∂volume ≤
      (∫ x in Ω, C.sSeq m x * (1 - ψ x) ∂volume) + ∫ x in Ω, C.sSeq m x * ζ x ∂volume := by
    have hi1 : Integrable (fun x ↦ C.sSeq m x * (1 - ψ x)) (volume.restrict Ω) :=
      (integrable_mul_of_bound (a := fun x ↦ 1 - ψ x) zero_le_one
        ((continuous_const (y := (1 : ℝ))).sub hψ_cd.continuous).aestronglyMeasurable
        (fun x ↦ by rw [abs_of_nonneg (by linarith [(hψ_rng x).2])]; linarith [(hψ_rng x).1])
        (C.hs_int m)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hi2 : Integrable (fun x ↦ C.sSeq m x * ζ x) (volume.restrict Ω) :=
      (integrable_mul_of_bound zero_le_one (hψ_cd.continuous.aestronglyMeasurable.mul
        hr_m.aestronglyMeasurable) hζ_b (C.hs_int m)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hir : Integrable (fun x ↦ C.sSeq m x * rSeq x) (volume.restrict Ω) :=
      (integrable_mul_of_bound zero_le_one hr_m.aestronglyMeasurable (fun _ ↦ hh_b _)
        (C.hs_int m)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [← integral_add hi1 hi2]
    refine integral_mono hir (hi1.add hi2) fun x ↦ ?_
    dsimp only [ζ]
    have hle1 : C.sSeq m x * (1 - ψ x) * rSeq x ≤ C.sSeq m x * (1 - ψ x) :=
      mul_le_of_le_one_right (mul_nonneg (C.hs_nn m x) (by linarith [(hψ_rng x).2])) (hh_rng _).2
    linarith
  dsimp only [δ] at hs1m; rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]
  exact hr_split.trans_lt (by linarith)

/-! ### 2. Limit Renormalized Equation and Narrow Convergence -/

private noncomputable def toRenormLimit_approx [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxStabCtx p Ω ν ν₀ μs f g)
    (L : GradConvLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq
      (fun n x ↦ (C.w n x : EReal)) C.huSeq C.M_data)
    (S : StrongTruncLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq
      (fun n x ↦ (C.w n x : EReal)) C.huSeq)
    {sub : ℕ → ℕ} (hsub_mono : StrictMono sub) (hS_φ : S.φ = L.φ ∘ sub) :
    RenormLimit p Ω ν₀ 0 where
  u := S.u; gradU := S.gradU; gradTrunc := S.gradTrunc; meas_u := S.meas_u
  zero_compl_u := S.zero_compl_u; ae_finite_u := S.ae_finite_u
  aestronglyMeasurable_gradU := S.aestronglyMeasurable_gradU
  hasWeakDirichletGrad_trunc := S.hasWeakDirichletGrad_trunc; gradTrunc_ae := S.gradTrunc_ae
  gradTrunc_ae_strict := S.gradTrunc_ae_strict
  finite_μ₀Pos := (isSignedCapacityDecomp_iff.mp (C.hdLim.toSigned (zero_lt_one.trans C.hp1))).1
  finite_μ₀Neg := (isSignedCapacityDecomp_iff.mp (C.hdLim.toSigned (zero_lt_one.trans C.hp1))).2.1
  diffuse_μ₀Pos :=
    (isSignedCapacityDecomp_iff.mp (C.hdLim.toSigned (zero_lt_one.trans C.hp1))).2.2.2.2.1
  diffuse_μ₀Neg :=
    (isSignedCapacityDecomp_iff.mp (C.hdLim.toSigned (zero_lt_one.trans C.hp1))).2.2.2.2.2.1
  renorm_compact := fun {R} hR {h} hh_cd hh_zero {φ gradPhi} hφ {Mφ} hMφ hφ_b ↦ by
    have hp0 : 0 < p := zero_lt_one.trans C.hp1
    have hq1 : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr C.hp1)).mpr (by linarith)
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by simpa [Measure.restrict_apply_univ] using C.hΩb.measure_lt_top⟩
    have hdS := C.hdLim.toSigned hp0
    rcases isSignedCapacityDecomp_iff.mp hdS with ⟨_, _, _, _, _, _, _, _, _, hf_int, hg_lp, _⟩
    obtain ⟨Mh0, hMh0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hh_cd.continuous.continuousOn
    obtain ⟨Dh0, hDh0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (hh_cd.continuous_deriv le_rfl).continuousOn
    set Mh := max Mh0 0; set Dh := max Dh0 0
    have hMh_nn : 0 ≤ Mh := le_max_right _ _; have hDh_nn : 0 ≤ Dh := le_max_right _ _
    have hh_b : ∀ t, |h t| ≤ Mh := fun t ↦ by
      by_cases ht : |t| ≤ R
      · exact (by simpa only [Real.norm_eq_abs] using hMh0 t (abs_le.mp ht) : |h t| ≤ Mh0).trans
          (le_max_left _ _)
      · rw [hh_zero t (le_of_not_ge ht), abs_zero]; exact hMh_nn
    have hh_db : ∀ t, |deriv h t| ≤ Dh := fun t ↦ by
      by_cases ht : |t| ≤ R
      · exact (by simpa only [Real.norm_eq_abs] using hDh0 t (abs_le.mp ht) :
          |deriv h t| ≤ Dh0).trans (le_max_left _ _)
      · push Not at ht
        have heq : h =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
          exact hh_zero s hs.le
        rw [heq.deriv_eq, deriv_const, abs_zero]; exact hDh_nn
    have hφ_lp := (hasWeakDirichletGrad_iff.mp hφ).2.1
    have hgφ_lp := (hasWeakDirichletGrad_iff.mp hφ).2.2.1
    have hTr_m : ∀ n, Measurable (fun x ↦ symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) :=
      fun n ↦ (continuous_symmTruncEReal hR.le).measurable.comp
        ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (C.hw_m (S.φ n)))
    have hTrU_m : Measurable (fun x ↦ symmTruncEReal R (S.u x)) :=
      (continuous_symmTruncEReal hR.le).measurable.comp S.meas_u
    have hTr_ae : ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun n ↦ symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) atTop
          (𝓝 (symmTruncEReal R (S.u x))) :=
      S.ae_tendsto_u.mono fun _ hx ↦ (continuous_symmTruncEReal hR.le).continuousAt.tendsto.comp hx
    have hT1 : Tendsto (fun n ↦ ∫ x in Ω, h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) *
          ⟪pLaplaceVec p (renormGradTrunc (C.huSeq (S.φ n)) R x), gradPhi x⟫_ℝ ∂volume) atTop
        (𝓝 (∫ x in Ω, h (symmTruncEReal R (S.u x)) *
          ⟪pLaplaceVec p (S.gradTrunc R x), gradPhi x⟫_ℝ ∂volume)) :=
      tendsto_integral_smul_inner_of_weak hq1 hMh_nn
        (fun n ↦ memLp_pLaplaceVec_of_memLp C.hp1
          (hasWeakDirichletGrad_iff.mp
            (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (S.φ n)) hR)).2.2.1)
        (fun n ↦ eLpNorm_pLaplaceVec_le_of_energy C.hp1
          (hasWeakDirichletGrad_iff.mp
            (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (S.φ n)) hR)).2.2.1
          (C.hEn (S.φ n) hR))
        (by rw [conj_conj_eq C.hp1]; exact hgφ_lp)
        (fun n ↦ (hh_cd.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable)
        (hh_cd.continuous.measurable.comp hTrU_m).aestronglyMeasurable
        (fun n ↦ Eventually.of_forall fun _ ↦ hh_b _) (Eventually.of_forall fun _ ↦ hh_b _)
        (hTr_ae.mono fun _ hx ↦ hh_cd.continuous.continuousAt.tendsto.comp hx)
        (fun {Φ} hΦ ↦ S.tendsto_weak_fluxTrunc R hR (by rwa [conj_conj_eq C.hp1] at hΦ))
    have hT2 := tendsto_integral_deriv_comp_norm_rpow C.hp1 C.hΩ S hR hh_cd hDh_nn hh_db
      hφ_lp.aestronglyMeasurable hφ_b
    have hT3 : Tendsto (fun n ↦ ∫ x in Ω, C.fSeq (S.φ n) x *
          (h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x) ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * (h (symmTruncEReal R (S.u x)) * φ x) ∂volume)) :=
      tendsto_integral_mul_of_weakL1_ae
        (fun n ↦ (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (S.φ n))).1) hf_int
        (fun ψ hψm hψb ↦ (C.hf_weak ψ hψm hψb).comp S.strictMono_φ.tendsto_atTop)
        (fun n ↦ (hh_cd.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable.mul
          hφ_lp.aestronglyMeasurable)
        ((hh_cd.continuous.measurable.comp hTrU_m).aestronglyMeasurable.mul
          hφ_lp.aestronglyMeasurable)
        (by positivity : 0 ≤ Mh * Mφ)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
        (Eventually.of_forall fun x ↦ by
          rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
        (hTr_ae.mono fun x hx ↦ (hh_cd.continuous.continuousAt.tendsto.comp hx).mul_const (φ x))
    have hT4 := tendsto_integral_comp_grad_inner_g C.hp1 C.hΩ S hg_lp C.hg_conv hR hh_cd hMh_nn
      hDh_nn hh_b hh_db hφ_lp.aestronglyMeasurable hgφ_lp hMφ hφ_b
    have hs_tail := tendsto_integral_sSeq_one_sub_rampPos_zero C L hsub_mono hR
    have hTs : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (S.φ n) x *
          (h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x) ∂volume) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using
        (hs_tail.const_mul (Mh * Mφ)))
      have hi_l : Integrable (fun x ↦ C.sSeq (S.φ n) x *
          (h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x)) (volume.restrict Ω) :=
        (integrable_mul_of_bound
          (a := fun x ↦ h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x)
          (by positivity : 0 ≤ Mh * Mφ)
          ((hh_cd.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable.mul
            hφ_lp.aestronglyMeasurable)
          (fun x ↦ by rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
          (C.hs_int (S.φ n))).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have h2R : 0 < 2 * R := by linarith
      have hrp := rampPos_props hR
      have hi_r := integrable_sSeq_one_sub_rampPos (C.hs_int (L.φ (sub n)))
        (C.hw_m (L.φ (sub n))) hR
      rw [Real.norm_eq_abs, ← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono hi_l.norm
        (hi_r.const_mul (Mh * Mφ)) fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (C.hs_nn _ _), abs_mul, hS_φ,
        Function.comp_apply]
      by_cases hwx : C.w (L.φ (sub n)) x < R
      · have htr2 : symmTruncEReal (2 * R) ((C.w (L.φ (sub n)) x : ℝ) : EReal) =
            C.w (L.φ (sub n)) x := by
          rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
            max_eq_right (by linarith [C.hw_nn (L.φ (sub n)) x])]
        rw [htr2, hrp.2.2.1 _ hwx.le, sub_zero]
        calc C.sSeq (L.φ (sub n)) x * (|h _| * |φ x|) ≤ C.sSeq (L.φ (sub n)) x * (Mh * Mφ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
                (C.hs_nn _ _)
          _ = Mh * Mφ * (C.sSeq (L.φ (sub n)) x * 1) := by ring
      · push Not at hwx
        have hzh : h (symmTruncEReal R ((C.w (L.φ (sub n)) x : ℝ) : EReal)) = 0 := by
          rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left hwx, max_eq_right (by linarith)]
          exact hh_zero R (by rw [abs_of_pos hR])
        rw [hzh, abs_zero, zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (C.hs_nn _ _) (sub_nonneg.mpr (hrp.2.1 _).2))
    let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
      (deriv h (symmTruncEReal R (S.u x)) * φ x) • S.gradTrunc R x +
        h (symmTruncEReal R (S.u x)) • gradPhi x
    have hlim_fg : (∫ x in Ω, h (symmTruncEReal R (S.u x)) *
          ⟪pLaplaceVec p (S.gradTrunc R x), gradPhi x⟫_ℝ ∂volume) +
        (∫ x in Ω, deriv h (symmTruncEReal R (S.u x)) * φ x * ‖S.gradTrunc R x‖ ^ p ∂volume) =
        (∫ x in Ω, f x * (h (symmTruncEReal R (S.u x)) * φ x) ∂volume) +
        (∫ x in Ω, ⟪V x, g x⟫_ℝ ∂volume) := by
      have hT3s := (hT3.add hTs).congr fun n ↦ by
        have hfm_int : Integrable (C.fSeq (S.φ n)) (volume.restrict Ω) :=
          (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (S.φ n))).1
        have hbd_m : ∀ (F : EuclideanSpace ℝ (Fin N) → ℝ), Integrable F (volume.restrict Ω) →
            Integrable (fun x ↦ F x * (h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x))
              (volume.restrict Ω) := fun F hF ↦
          (integrable_mul_of_bound
            (a := fun x ↦ h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x)
            (by positivity : 0 ≤ Mh * Mφ)
            ((hh_cd.continuous.measurable.comp (hTr_m n)).aestronglyMeasurable.mul
              hφ_lp.aestronglyMeasurable)
            (fun x ↦ by rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
            hF).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        rw [← integral_add (hbd_m _ hfm_int) (hbd_m _ (C.hs_int (S.φ n)))]
      rw [add_zero] at hT3s
      refine tendsto_nhds_unique (hT1.add hT2) ((hT3s.add hT4).congr fun n ↦ ?_)
      have hadd_f : ∫ x in Ω, (C.fSeq (S.φ n) x *
            (h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x) +
            C.sSeq (S.φ n) x *
            (h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x)) ∂volume =
          ∫ x in Ω, (C.fSeq (S.φ n) + C.sSeq (S.φ n)) x *
            (h (symmTruncEReal R ((C.w (S.φ n) x : ℝ) : EReal)) * φ x) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
      rw [hadd_f]
      exact (renorm_mul_comp_compact (C.huSeq (S.φ n)) C.hp1 C.hΩ C.hΩb hR hh_cd hh_zero hφ hMφ
        hφ_b).symm
    have hprod_hw : HasWeakDirichletGrad p Ω (fun x ↦ h (symmTruncEReal R (S.u x)) * φ x)
        (Ω.indicator V) :=
      hasWeakDirichletGrad_mul_comp_contDiff C.hp1 C.hΩ C.hΩb (S.hasWeakDirichletGrad_trunc R hR)
        hφ hh_cd hMh_nn hDh_nn hMφ hh_b hh_db hφ_b
    have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad C.hp1 hdS hprod_hw
      (by positivity : 0 ≤ Mh * Mφ) (fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
    have hVg : ∫ x in Ω, ⟪Ω.indicator V x, g x⟫_ℝ ∂volume = ∫ x in Ω, ⟪V x, g x⟫_ℝ ∂volume :=
      setIntegral_congr_fun C.hΩ.measurableSet fun x hxΩ ↦ by rw [indicator_of_mem hxΩ]
    rw [hVg] at hpair
    linarith

private lemma lamNeg_eq_zero_of_nonneg [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ν₀ νs : Measure (EuclideanSpace ℝ (Fin N))} (D : RenormLimit p Ω ν₀ νs)
    (hD_nn : ∀ x, 0 ≤ D.u x) {k : ℝ} (hk : 0 < k) : lamNeg hp1 hΩ hΩb D k = 0 := by
  have h0 := lamNeg_compl_eq_zero hp1 hΩ hΩb D hk
  rw [show {x | x ∈ Ω ∧ D.u x = ((-k : ℝ) : EReal)}ᶜ = univ by
    ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true]
    rintro ⟨_, heq⟩
    have hle : (0 : EReal) ≤ D.u x := hD_nn x
    rw [heq] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith)))] at h0
  exact Measure.measure_univ_eq_zero.mp h0

private theorem tendstoNarrowOn_lamPos_approx [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxStabCtx p Ω ν ν₀ μs f g)
    (L : GradConvLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq
      (fun n x ↦ (C.w n x : EReal)) C.huSeq C.M_data)
    (S : StrongTruncLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq
      (fun n x ↦ (C.w n x : EReal)) C.huSeq)
    {sub : ℕ → ℕ} (hsub_mono : StrictMono sub) (hS_φ : S.φ = L.φ ∘ sub)
    (hS_nn : ∀ x, 0 ≤ S.u x)
    (D : RenormLimit p Ω ν₀ 0) (hDu : D.u = S.u) (hDgU : D.gradU = S.gradU) :
    TendstoNarrowOn Ω atTop (lamPos C.hp1 C.hΩ C.hΩb D) μs := by
  have hp0 : 0 < p := zero_lt_one.trans C.hp1
  have h1_lt : (1 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) :=
    (one_lt_div (sub_pos.mpr (C.hp1.trans_le C.hpN))).mpr (by linarith [C.hp1.trans_le C.hpN])
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using C.hΩb.measure_lt_top⟩
  have hdS := C.hdLim.toSigned hp0
  rcases isSignedCapacityDecomp_iff.mp hdS with
    ⟨hν₀_fin, _, hμs_fin, _, hν₀_dif, _, _, _, _, hf_int, hg_lp, _⟩
  have hrp := rampPos_props (M := (1 : ℝ)) zero_lt_one
  obtain ⟨Dh, hDh_pos, hDh_all⟩ := exists_deriv_rampPos_bound
  have hDh_abs : ∀ t, |deriv (rampPos 1) t| ≤ Dh := fun t ↦ by
    have h := hDh_all zero_lt_one t; rw [abs_of_nonneg h.1]; simpa using h.2.1
  have hrp_zero0 : ∀ t : ℝ, t ≤ 0 → rampPos 1 t = 0 := fun t ht ↦ hrp.2.2.1 t (by linarith)
  have hrp_one2 : ∀ t : ℝ, 2 ≤ t → rampPos 1 t = 1 := fun t ht ↦ hrp.2.2.2.1 t (by linarith)
  have hrp_b : ∀ t : ℝ, |rampPos 1 t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (hrp.2.1 t).1]; exact (hrp.2.1 t).2
  have hfl_lp : MemLp (fun x ↦ pLaplaceVec p (S.gradU x)) 1 (volume.restrict Ω) := by
    simpa only [ENNReal.ofReal_one] using S.memLp_flux le_rfl h1_lt
  have hfl_int : Integrable (fun x ↦ ‖pLaplaceVec p (S.gradU x)‖) (volume.restrict Ω) :=
    (memLp_one_iff_integrable.mp hfl_lp).norm
  have hgt2_int : Integrable (fun x ↦ ‖S.gradTrunc 2 x‖ ^ p) (volume.restrict Ω) :=
    integrable_norm_rpow_of_memLp hp0
      (hasWeakDirichletGrad_iff.mp (S.hasWeakDirichletGrad_trunc 2 zero_lt_two)).2.2.1
  have hTr2_m : Measurable (fun x ↦ symmTruncEReal 2 (S.u x)) :=
    (continuous_symmTruncEReal (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp S.meas_u
  have hC1_tend : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
      {Bψ Gψ : ℝ} (hBψ : 0 ≤ Bψ) (hGψ : 0 ≤ Gψ)
      (hψ_b : ∀ x, |ψ x| ≤ Bψ) (hψ_g : ∀ x, ‖gradient ψ x‖ ≤ Gψ),
      Tendsto (fun k : ℝ ↦ ∫ x in Ω, ψ x ∂(lamPos C.hp1 C.hΩ C.hΩb D k)) atTop
        (𝓝 (∫ x in Ω, ψ x ∂μs)) := by
    intro ψ hψ_cd Bψ Gψ hBψ hGψ hψ_b hψ_g
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ rampPos 1 (symmTruncEReal 2 (S.u x)) * ψ x
    let gφ0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      Ω.indicator fun x ↦ deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) • S.gradTrunc 2 x
    let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      Ω.indicator fun x ↦ ψ x • gφ0 x + rampPos 1 (symmTruncEReal 2 (S.u x)) • gradient ψ x
    have hw0 : HasWeakDirichletGrad p Ω (fun x ↦ rampPos 1 (symmTruncEReal 2 (S.u x))) gφ0 :=
      (S.hasWeakDirichletGrad_trunc 2 zero_lt_two).comp_contDiff_zero C.hp1 C.hΩ hrp.1
        (hrp_zero0 0 le_rfl) hDh_pos.le hDh_abs
    have hφ_hw : HasWeakDirichletGrad p Ω φ gφ :=
      hw0.mul_contDiff_bounded C.hp1 C.hΩ hψ_cd hBψ hGψ hψ_b hψ_g
    have hφ_b : ∀ x, |φ x| ≤ Bψ := fun x ↦ by
      dsimp only [φ]; rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans (hψ_b x)
    have hT_en := tendsto_integral_deriv_comp_norm_rpow C.hp1 C.hΩ S zero_lt_two hrp.1 hDh_pos.le
      hDh_abs hψ_cd.continuous.aestronglyMeasurable hψ_b
    have hT_fl : Tendsto (fun n ↦
          ∫ x in Ω, rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal)) *
            ⟪pLaplaceVec p (renormGradU (C.huSeq (S.φ n)) x), gradient ψ x⟫_ℝ ∂volume) atTop
        (𝓝 (∫ x in Ω, rampPos 1 (symmTruncEReal 2 (S.u x)) *
          ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume)) :=
      tendsto_integral_mul_inner_of_L1 zero_le_one
        (memLp_one_iff_integrable.mp hfl_lp)
        (by simpa only [ENNReal.ofReal_one] using S.tendsto_flux_Lr le_rfl h1_lt)
        (fun n ↦ (memLp_pLaplaceVec_renormGradU (C.huSeq (S.φ n))
          (r := (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2) (by linarith)
          (by linarith)).aestronglyMeasurable)
        (hψ_cd.continuous_gradient one_ne_zero).aestronglyMeasurable hψ_g
        (fun n ↦ (hrp.1.continuous.measurable.comp
          ((continuous_symmTruncEReal zero_le_two).measurable.comp
            ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
              (C.hw_m (S.φ n))))).aestronglyMeasurable)
        (fun _ _ ↦ hrp_b _)
        (S.ae_tendsto_u.mono fun _ hx ↦
          (hrp.1.continuous.comp (continuous_symmTruncEReal zero_le_two)).continuousAt.tendsto.comp
            hx)
    have h1m_m : ∀ k, Measurable (fun x ↦
        (1 - rampPos 1 (symmTruncEReal 2 ((C.w k x : ℝ) : EReal))) * ψ x) := fun k ↦
      (((continuous_const (y := (1 : ℝ))).sub hrp.1.continuous).measurable.comp
        ((continuous_symmTruncEReal zero_le_two).measurable.comp
          ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (C.hw_m k)))).mul
        hψ_cd.continuous.measurable
    have h1m_b : ∀ k x,
        |(1 - rampPos 1 (symmTruncEReal 2 ((C.w k x : ℝ) : EReal))) * ψ x| ≤ Bψ := fun k x ↦ by
      have hr := hrp.2.1 (symmTruncEReal 2 ((C.w k x : ℝ) : EReal))
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hr.1])).trans (hψ_b x)
    have hT_ms : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (S.φ n) x *
          (rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal)) * ψ x) ∂volume) atTop
        (𝓝 (∫ x in Ω, ψ x ∂μs)) := by
      have h1 : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (S.φ n) x * ψ x ∂volume) atTop
          (𝓝 (∫ x in Ω, ψ x ∂μs)) :=
        ((tendstoNarrowOn_iff.mp C.hs_narrow ψ hψ_cd.continuous ⟨Bψ, hψ_b⟩).comp
          S.strictMono_φ.tendsto_atTop).congr fun n ↦
            integral_densityMeasure_eq C.hΩ.measurableSet (C.hs_nn _) (C.hs_int _)
      have htail1 : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (L.φ (sub n)) x *
            (1 - rampPos 1 (symmTruncEReal 2 ((C.w (L.φ (sub n)) x : ℝ) : EReal))) ∂volume)
          atTop (𝓝 0) := by
        simpa only [mul_one] using
          tendsto_integral_sSeq_one_sub_rampPos_zero C L hsub_mono zero_lt_one
      have h2 : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (S.φ n) x *
            ((1 - rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal))) * ψ x) ∂volume)
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using htail1.const_mul Bψ)
        have hi_l : Integrable (fun x ↦ C.sSeq (S.φ n) x *
            ((1 - rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal))) * ψ x))
            (volume.restrict Ω) :=
          (integrable_mul_of_bound hBψ (h1m_m _).aestronglyMeasurable (h1m_b _)
            (C.hs_int (S.φ n))).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        have hi_r : Integrable (fun x ↦ C.sSeq (L.φ (sub n)) x *
            (1 - rampPos 1 (symmTruncEReal 2 ((C.w (L.φ (sub n)) x : ℝ) : EReal))))
            (volume.restrict Ω) := by
          simpa only [show (2 : ℝ) * 1 = 2 by norm_num] using
            integrable_sSeq_one_sub_rampPos (C.hs_int (L.φ (sub n)))
              (C.hw_m (L.φ (sub n))) zero_lt_one
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans (integral_mono hi_l.norm
          (hi_r.const_mul Bψ) fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (C.hs_nn _ _), abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (hrp.2.1 _).2), hS_φ, Function.comp_apply]
        calc C.sSeq (L.φ (sub n)) x *
              ((1 - rampPos 1 (symmTruncEReal 2 ((C.w (L.φ (sub n)) x : ℝ) : EReal))) * |ψ x|)
            ≤ C.sSeq (L.φ (sub n)) x *
              ((1 - rampPos 1 (symmTruncEReal 2 ((C.w (L.φ (sub n)) x : ℝ) : EReal))) * Bψ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_b x)
                (sub_nonneg.mpr (hrp.2.1 _).2)) (C.hs_nn _ _)
          _ = Bψ * (C.sSeq (L.φ (sub n)) x *
              (1 - rampPos 1 (symmTruncEReal 2 ((C.w (L.φ (sub n)) x : ℝ) : EReal)))) := by ring
      simpa only [sub_zero] using (h1.sub h2).congr fun n ↦ by
        have hsr1 : Integrable (fun x ↦ C.sSeq (S.φ n) x * ψ x) (volume.restrict Ω) :=
          (integrable_mul_of_bound hBψ hψ_cd.continuous.aestronglyMeasurable hψ_b
            (C.hs_int (S.φ n))).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        have hsr2 : Integrable (fun x ↦ C.sSeq (S.φ n) x *
            ((1 - rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal))) * ψ x))
            (volume.restrict Ω) :=
          (integrable_mul_of_bound hBψ (h1m_m _).aestronglyMeasurable (h1m_b _)
            (C.hs_int (S.φ n))).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        rw [← integral_sub hsr1 hsr2]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hT_f : Tendsto (fun n ↦ ∫ x in Ω, C.fSeq (S.φ n) x *
          (rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal)) * ψ x) ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * φ x ∂volume)) :=
      tendsto_integral_mul_of_weakL1_ae
        (fun n ↦ (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (S.φ n))).1) hf_int
        (fun η hηm hηb ↦ (C.hf_weak η hηm hηb).comp S.strictMono_φ.tendsto_atTop)
        (fun n ↦ ((hrp.1.continuous.measurable.comp ((continuous_symmTruncEReal
          zero_le_two).measurable.comp ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
          (C.hw_m (S.φ n))))).aestronglyMeasurable).mul hψ_cd.continuous.aestronglyMeasurable)
        ((hrp.1.continuous.measurable.comp hTr2_m).aestronglyMeasurable.mul
          hψ_cd.continuous.aestronglyMeasurable)
        hBψ (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans (hψ_b x))
        (Eventually.of_forall hφ_b)
        (S.ae_tendsto_u.mono fun x hx ↦
          ((hrp.1.continuous.comp (continuous_symmTruncEReal
            zero_le_two)).continuousAt.tendsto.comp hx).mul_const (ψ x))
    have hgψ_lp : MemLp (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω) :=
      MemLp.of_bound (hψ_cd.continuous_gradient one_ne_zero).aestronglyMeasurable Gψ
        (Eventually.of_forall hψ_g)
    have hT_g := tendsto_integral_comp_grad_inner_g C.hp1 C.hΩ S hg_lp C.hg_conv zero_lt_two hrp.1
      zero_le_one hDh_pos.le hrp_b hDh_abs hψ_cd.continuous.aestronglyMeasurable hgψ_lp hBψ hψ_b
    have htail_fg : (∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
          ‖S.gradTrunc 2 x‖ ^ p ∂volume) +
        (∫ x in Ω, rampPos 1 (symmTruncEReal 2 (S.u x)) *
          ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume) -
        (∫ x in Ω, ψ x ∂μs) =
        (∫ x in Ω, f x * φ x ∂volume) +
        (∫ x in Ω, ⟪(deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x) • S.gradTrunc 2 x +
          rampPos 1 (symmTruncEReal 2 (S.u x)) • gradient ψ x, g x⟫_ℝ ∂volume) := by
      have hcomb := tendsto_nhds_unique (hT_en.add hT_fl) (((hT_f.add hT_ms).add hT_g).congr
        fun n ↦ by
        have htail := renorm_tail_pos_eq C.hp1 C.hpN C.hΩ C.hΩb (C.huSeq (S.φ n)) zero_lt_two
          hrp.1 hrp_zero0 hrp_one2 hψ_cd hBψ hGψ hψ_b hψ_g
        simp only [Measure.restrict_zero, integral_zero_measure, sub_zero] at htail
        have hfm_int : Integrable (C.fSeq (S.φ n)) (volume.restrict Ω) :=
          (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (S.φ n))).1
        have hbd_m : ∀ (F : EuclideanSpace ℝ (Fin N) → ℝ), Integrable F (volume.restrict Ω) →
            Integrable (fun x ↦ F x *
              (rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal)) * ψ x))
              (volume.restrict Ω) := fun F hF ↦
          (integrable_mul_of_bound (a := fun x ↦
              rampPos 1 (symmTruncEReal 2 ((C.w (S.φ n) x : ℝ) : EReal)) * ψ x) hBψ
            ((hrp.1.continuous.measurable.comp
              ((continuous_symmTruncEReal zero_le_two).measurable.comp
              ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
                (C.hw_m (S.φ n))))).aestronglyMeasurable.mul
              hψ_cd.continuous.aestronglyMeasurable)
            (fun x ↦ by
              rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1]
              exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans (hψ_b x))
            hF).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        rw [← integral_add (hbd_m _ hfm_int) (hbd_m _ (C.hs_int (S.φ n)))]
        have hadd_f : ∫ x in Ω, (C.fSeq (S.φ n) x * (rampPos 1 (symmTruncEReal 2
            ((C.w (S.φ n) x : ℝ) : EReal)) * ψ x) + C.sSeq (S.φ n) x * (rampPos 1 (symmTruncEReal 2
            ((C.w (S.φ n) x : ℝ) : EReal)) * ψ x)) ∂volume =
            ∫ x in Ω, (C.fSeq (S.φ n) x + C.sSeq (S.φ n) x) * (rampPos 1 (symmTruncEReal 2
            ((C.w (S.φ n) x : ℝ) : EReal)) * ψ x) ∂volume :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
        rw [hadd_f]; exact htail.symm)
      linarith
    have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad C.hp1 hdS hφ_hw hBψ hφ_b
    have hgφ_eq_g : ∫ x in Ω, ⟪gφ x, g x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪(deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x) • S.gradTrunc 2 x +
          rampPos 1 (symmTruncEReal 2 (S.u x)) • gradient ψ x, g x⟫_ℝ ∂volume :=
      setIntegral_congr_fun C.hΩ.measurableSet fun x hxΩ ↦ by
        simp only [gφ, gφ0, indicator_of_mem hxΩ, smul_smul, mul_comm (ψ x)]
    rw [hgφ_eq_g] at hpair
    have hStepA : (∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
          ‖S.gradTrunc 2 x‖ ^ p ∂volume) +
        (∫ x in Ω, rampPos 1 (symmTruncEReal 2 (S.u x)) *
          ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ ∂volume) -
        (∫ x in Ω, ψ x ∂μs) =
        (∫ x in Ω, φ x ∂ν₀) - (∫ x in Ω, φ x ∂(0 : Measure (EuclideanSpace ℝ (Fin N)))) := by
          linarith
    let FJ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      rampPos 1 (symmTruncEReal 2 (S.u x)) * ⟪pLaplaceVec p (S.gradU x), gradient ψ x⟫_ℝ
    have hFJ_int : Integrable FJ (volume.restrict Ω) :=
      (hfl_int.const_mul Gψ).mono'
        ((hrp.1.continuous.measurable.comp hTr2_m).aestronglyMeasurable.mul
          (hfl_lp.aestronglyMeasurable.inner (hψ_cd.continuous_gradient
            one_ne_zero).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrp.2.1 _).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans
            ((abs_real_inner_le_norm _ _).trans
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hψ_g x) (norm_nonneg _))))
    have hStepB : ∀ k : ℝ, 2 < k →
        ∫ x in Ω, ψ x ∂(lamPos C.hp1 C.hΩ C.hΩb D k) =
        (∫ x in Ω, ψ x ∂μs) +
          ((∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, FJ x ∂volume) -
            (∫ x in Ω, FJ x ∂volume)) +
          ((∫ x in Ω, φ x ∂ν₀) -
            (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂ν₀)) :=
      fun k hk2 ↦ by
        have hk : 0 < k := by linarith
        have hreq := renormLimit_eq C.hp1 C.hΩ C.hΩb D hk hφ_hw hBψ hφ_b
        rw [hDu, hDgU] at hreq
        set S_k : Set (EuclideanSpace ℝ (Fin N)) :=
          {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}
        have hSk_m : MeasurableSet S_k :=
          C.hΩ.measurableSet.inter ((measurableSet_lt measurable_const S.meas_u).inter
            (measurableSet_lt S.meas_u measurable_const))
        have hSk_sub : S_k ⊆ Ω := fun _ h ↦ h.1
        have hlamP_eq : ∫ x in Ω, φ x ∂(lamPos C.hp1 C.hΩ C.hΩb D k) =
            ∫ x in Ω, ψ x ∂(lamPos C.hp1 C.hΩ C.hΩb D k) := by
          have hae : ∀ᵐ x ∂((lamPos C.hp1 C.hΩ C.hΩb D k).restrict Ω),
              x ∈ Ω ∧ S.u x = (k : EReal) := by
            have h0 := lamPos_compl_eq_zero C.hp1 C.hΩ C.hΩb D hk
            rw [hDu] at h0; exact ae_restrict_of_ae (ae_iff.mpr h0)
          refine integral_congr_ae (hae.mono fun x ⟨_, hux⟩ ↦ ?_)
          dsimp only [φ]
          have htr2 : symmTruncEReal 2 (S.u x) = 2 := by
            rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_left hk2.le,
              max_eq_right (by norm_num)]
          rw [htr2, hrp_one2 2 le_rfl, one_mul]
        have hgrad_split : ∫ x in S_k, ⟪pLaplaceVec p (S.gradU x), gφ x⟫_ℝ ∂volume =
            (∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
              ‖S.gradTrunc 2 x‖ ^ p ∂volume) + (∫ x in S_k, FJ x ∂volume) := by
          have hT1_int : Integrable (fun x ↦ deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
              ‖S.gradTrunc 2 x‖ ^ p) (volume.restrict Ω) :=
            (hgt2_int.const_mul (Dh * Bψ)).mono'
              ((((hrp.1.continuous_deriv le_rfl).measurable.comp hTr2_m).aestronglyMeasurable.mul
                hψ_cd.continuous.aestronglyMeasurable).mul hgt2_int.aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul (hDh_abs _) (hψ_b x) (abs_nonneg _) hDh_pos.le)
                  (Real.rpow_nonneg (norm_nonneg _) p))
          have hT1_sk : ∫ x in S_k, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
                ‖S.gradTrunc 2 x‖ ^ p ∂volume =
              ∫ x in Ω, deriv (rampPos 1) (symmTruncEReal 2 (S.u x)) * ψ x *
                ‖S.gradTrunc 2 x‖ ^ p ∂volume := by
            rw [← inter_eq_right.mpr hSk_sub, ← setIntegral_indicator hSk_m]
            refine setIntegral_congr_ae C.hΩ.measurableSet ?_
            filter_upwards [(ae_restrict_iff' C.hΩ.measurableSet).mp
              (S.gradTrunc_ae_strict 2 zero_lt_two)] with x hgt hxΩ
            by_cases hx2 : ((-2 : ℝ) : EReal) < S.u x ∧ S.u x < (2 : EReal)
            · have hxSk : x ∈ S_k := ⟨hxΩ,
                (EReal.coe_lt_coe_iff.mpr (by linarith : -k < -2)).trans hx2.1,
                hx2.2.trans (EReal.coe_lt_coe_iff.mpr hk2)⟩
              rw [indicator_of_mem hxSk]
            · by_cases hxSk : x ∈ S_k
              · rw [indicator_of_mem hxSk]
              · rw [indicator_of_notMem hxSk, hgt hxΩ]
                split_ifs with h2
                · exact absurd h2 hx2
                · simp [Real.zero_rpow hp0.ne']
          rw [← hT1_sk, ← integral_add (IntegrableOn.mono_set hT1_int hSk_sub)
            (IntegrableOn.mono_set hFJ_int hSk_sub)]
          refine setIntegral_congr_ae hSk_m ?_
          filter_upwards [(ae_restrict_iff' C.hΩ.measurableSet).mp
            (S.gradTrunc_ae_strict 2 zero_lt_two)] with x hgt hxSk
          have hxΩ : x ∈ Ω := hxSk.1
          simp only [gφ, gφ0, indicator_of_mem hxΩ, inner_add_right, inner_smul_right, FJ]
          have hinner_eq : ⟪pLaplaceVec p (S.gradU x), S.gradTrunc 2 x⟫_ℝ =
              ‖S.gradTrunc 2 x‖ ^ p := by
            rw [hgt hxΩ]; split_ifs
            · exact inner_pLaplaceVec_self C.hp1 (S.gradU x)
            · simp [Real.zero_rpow hp0.ne']
          rw [hinner_eq]; ring
        have hlamN0 := lamNeg_eq_zero_of_nonneg C.hp1 C.hΩ C.hΩb D (fun x ↦ hDu ▸ hS_nn x) hk
        rw [hlamP_eq, hgrad_split, hlamN0] at hreq
        simp only [Measure.restrict_zero, integral_zero_measure, sub_zero, add_zero] at hreq hStepA
        linarith
    have hlimJ := tendsto_setIntegral_sublevel S.meas_u S.ae_finite_u hFJ_int
    have hφ_intP : Integrable φ (ν₀.restrict Ω) :=
      (integrable_const Bψ).mono'
        ((hrp.1.continuous.measurable.comp hTr2_m).aestronglyMeasurable.mul
          hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_b x)
    have hlimP := tendsto_setIntegral_sublevel S.meas_u
      (S.ae_finite_u_diffuse ν₀ hν₀_fin hν₀_dif) hφ_intP
    have hcomb : Tendsto (fun k : ℝ ↦ (∫ x in Ω, ψ x ∂μs) +
        ((∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, FJ x ∂volume) -
          (∫ x in Ω, FJ x ∂volume)) +
        ((∫ x in Ω, φ x ∂ν₀) -
          (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < S.u y ∧ S.u y < (k : EReal)}, φ x ∂ν₀)))
        atTop (𝓝 (∫ x in Ω, ψ x ∂μs)) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := ∫ x in Ω, ψ x ∂μs)).add
        (hlimJ.sub_const (∫ x in Ω, FJ x ∂volume))).add
        ((tendsto_const_nhds (x := ∫ x in Ω, φ x ∂ν₀)).sub hlimP)
    exact hcomb.congr' (eventually_atTop.mpr ⟨3, fun k hk ↦ (hStepB k (by linarith)).symm⟩)
  have hmass_tend : Tendsto (fun k : ℝ ↦ (lamPos C.hp1 C.hΩ C.hΩb D k Ω).toReal) atTop
      (𝓝 (μs Ω).toReal) := by
    have h1 := hC1_tend (ψ := fun _ ↦ (1 : ℝ)) contDiff_const zero_le_one le_rfl
      (fun _ ↦ by norm_num) (fun _ ↦ by simp [gradient])
    simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] using h1
  set M : ℝ := (μs Ω).toReal + 1; have hM_pos : 0 < M := by positivity
  have hev_mass : ∀ᶠ k : ℝ in atTop, (lamPos C.hp1 C.hΩ C.hΩb D k Ω).toReal ≤ M :=
    (hmass_tend.eventually (Iio_mem_nhds (by linarith : (μs Ω).toReal < M))).mono fun _ h ↦ h.le
  refine tendstoNarrowOn_iff.mpr fun ψ hψ_cont ⟨Bψ0, hψ_b0⟩ ↦ ?_
  set Bψ := max Bψ0 0; have hψ_b : ∀ x, |ψ x| ≤ Bψ := fun x ↦ (hψ_b0 x).trans (le_max_left _ _)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hη : 0 < ε / (3 * M) := by positivity
  obtain ⟨g0, hg0_cd, hg0_cs, hg0_near⟩ :=
    exists_contDiff_compactSupport_approx_on_isCompact C.hΩb.isCompact_closure hψ_cont hη
  obtain ⟨Bg, Gg, hBg, hGg, hg0_b, hg0_g⟩ :=
    exists_val_and_grad_bound_of_hasCompactSupport hg0_cd hg0_cs
  have hev_g : ∀ᶠ k : ℝ in atTop,
      |(∫ x in Ω, g0 x ∂(lamPos C.hp1 C.hΩ C.hΩb D k)) - (∫ x in Ω, g0 x ∂μs)| < ε / 3 :=
    ((hC1_tend hg0_cd hBg hGg hg0_b hg0_g).eventually
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))).mono fun k hk ↦ by
        simpa only [Metric.mem_ball, Real.dist_eq] using hk
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hev_mass.and hev_g))
  have hbound_meas : ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure (μ.restrict Ω) →
      |(∫ x in Ω, ψ x ∂μ) - (∫ x in Ω, g0 x ∂μ)| ≤ (ε / (3 * M)) * (μ Ω).toReal := fun μ _ ↦ by
    have hi_b : ∀ {f0 : EuclideanSpace ℝ (Fin N) → ℝ} {B0 : ℝ},
        AEStronglyMeasurable f0 (μ.restrict Ω) → (∀ x, |f0 x| ≤ B0) →
        Integrable f0 (μ.restrict Ω) := fun hm hb ↦ (integrable_const _).mono' hm
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)
    have hψ_i := hi_b hψ_cont.aestronglyMeasurable hψ_b
    have hg_i := hi_b hg0_cd.continuous.aestronglyMeasurable hg0_b
    have hψg_i : Integrable (fun x ↦ ψ x - g0 x) (μ.restrict Ω) := hψ_i.sub hg_i
    rw [← integral_sub hψ_i hg_i, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] using setIntegral_mono_on
      hψg_i.norm (integrable_const (ε / (3 * M))) C.hΩ.measurableSet fun x hxΩ ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hg0_near x (subset_closure hxΩ)).le
  refine ⟨K0, fun k hk ↦ ?_⟩; rcases hK0 k hk with ⟨hk0, hkm, hkg⟩
  have h1 := (hbound_meas (lamPos C.hp1 C.hΩ C.hΩb D k)
    (isFiniteMeasure_lamPos C.hp1 C.hΩ C.hΩb D hk0)).trans (mul_le_mul_of_nonneg_left hkm hη.le)
  have h2 := (hbound_meas μs hμs_fin).trans
    (mul_le_mul_of_nonneg_left (by linarith : (μs Ω).toReal ≤ M) hη.le)
  rw [show (ε / (3 * M)) * M = ε / 3 by field_simp [hM_pos.ne']] at h1 h2; rw [Real.dist_eq]
  have h12 := abs_sub_le (∫ x in Ω, ψ x ∂(lamPos C.hp1 C.hΩ C.hΩb D k))
    (∫ x in Ω, g0 x ∂(lamPos C.hp1 C.hΩ C.hΩb D k)) (∫ x in Ω, ψ x ∂μs)
  have h23 := abs_sub_le (∫ x in Ω, g0 x ∂(lamPos C.hp1 C.hΩ C.hΩb D k))
    (∫ x in Ω, g0 x ∂μs) (∫ x in Ω, ψ x ∂μs)
  rw [abs_sub_comm (∫ x in Ω, g0 x ∂μs)] at h23; linarith

/-! ### 3. Main Renormalized Stability Theorem for Nonnegative `W_0^{1,p}` Approximations -/

/-- **Dal Maso–Murat–Orsina–Prignet renormalized stability for nonnegative $W_0^{1,p}(\Omega)$
approximating weak solutions**: if $v_n \in W_0^{1,p}(\Omega)$ are nonnegative weak solutions of
$-\Delta_p v_n = \mu_{0,n} + s_n\,\mathrm{d}x$ with $\mu_{0,n} = f_n - \mathrm{div}\,g_n$,
$\mu_{0,n} \le \nu_0$, $f_n \to f_{\lim}$ in $L^1(\Omega)$, $g_n \to g_{\lim}$ in $L^{p'}(\Omega)$,
and $s_n\,\mathrm{d}x \rightharpoonup \mu_s$ narrowly on $\Omega$ toward a capacity decomposition
$\nu = \nu_0 + \mu_s$, then a subsequence of $v_n$ converges a.e. on $\Omega$ to a nonnegative
renormalized $p$-Laplace solution $v_{\lim}$ of $-\Delta_p v_{\lim} = \nu$. -/
theorem renormalizedStability_of_w1p0_approx [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {fLim : EuclideanSpace ℝ (Fin N) → ℝ}
    {gLim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsCapacityDecomp p Ω ν ν₀ μs fLim gLim)
    (vSeq : ℕ → W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hv_mem : ∀ n, vSeq n ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hv_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] W1p.value (vSeq n))
    (μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N))) (fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hμ₀_fin : ∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω))
    (hμ₀_diff : ∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n))
    (hμ₀_rep : ∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n))
    (hμ₀_le : ∀ n, (μ₀Seq n).restrict Ω ≤ ν₀.restrict Ω)
    (hs_nn : ∀ n x, 0 ≤ sSeq n x) (hs_int : ∀ n, IntegrableOn (sSeq n) Ω volume)
    (hv_eq : ∀ n, ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (vSeq n) x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume)
    (hf_l1 : Tendsto (fun n ↦ ∫ x in Ω, |fSeq n x - fLim x| ∂volume) atTop (𝓝 0))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - gLim x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hs_narrow : TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (sSeq n x))).restrict Ω) μs) :
    ∃ (φ : ℕ → ℕ) (vLim : EuclideanSpace ℝ (Fin N) → EReal), StrictMono φ ∧
      IsRenormalizedPLaplaceSol p Ω ν vLim ∧ ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun n ↦ (W1p.value (vSeq (φ n)) x : EReal)) atTop (𝓝 (vLim x)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hdS := hdLim.toSigned hp0
  rcases isSignedCapacityDecomp_iff.mp hdS with ⟨hν₀_fin, _, _, _, _, _, _, _, _, hf_int, _, _⟩
  have hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, fLim x * ψ x ∂volume)) := fun ψ hψm ⟨M0, hM0⟩ ↦ by
    set M := max M0 0; have hψ_b : ∀ x, |ψ x| ≤ M := fun x ↦ (hM0 x).trans (le_max_left _ _)
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm
      (f := fun n ↦ (∫ x in Ω, fSeq n x * ψ x ∂volume) - (∫ x in Ω, fLim x * ψ x ∂volume))
      (fun n ↦ ?_) (by simpa only [mul_zero] using hf_l1.const_mul M))
    have hfm := (hasDivergenceRepOn_iff.mp (hμ₀_rep n)).1
    have hbd : ∀ (F : EuclideanSpace ℝ (Fin N) → ℝ), Integrable F (volume.restrict Ω) →
        Integrable (fun x ↦ F x * ψ x) (volume.restrict Ω) := fun F hF ↦
      (integrable_mul_of_bound (le_max_right _ _) hψm.aestronglyMeasurable hψ_b hF).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [← integral_sub (hbd _ hfm) (hbd _ hf_int), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      ((hbd _ hfm).sub (hbd _ hf_int)).norm ((hfm.sub hf_int).abs.const_mul M) fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hψ_b x) (abs_nonneg _)
  have hEx : ∀ n, ∃ (w : EuclideanSpace ℝ (Fin N) → ℝ)
      (hu : IsSignedRenormalizedPLaplaceSol p Ω (μ₀Seq n + densityMeasure Ω (sSeq n)) 0 0 0
        (fSeq n + sSeq n) (gSeq n) (fun x ↦ (w x : EReal))),
      Measurable w ∧ (∀ x, 0 ≤ w x) ∧ w =ᵐ[volume.restrict Ω] (W1p.value (vSeq n) : _) ∧
      renormGradU hu =ᵐ[volume.restrict Ω] Ω.indicator (W1p.gradient (vSeq n) : _) := fun n ↦
    exists_isSignedRenormalizedPLaplaceSol_of_w1p0 hp1 hpN hΩ hΩb (hv_mem n) (hv_nn n)
      (hμ₀_fin n) (hμ₀_diff n) (hμ₀_rep n) (hs_nn n) (hs_int n) (hv_eq n)
  choose w huSeq hw_m hw_nn hw_ae hhu_grad using hEx
  have hv_eq_hu : ∀ n, ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume := by
    intro n φ gradPhi hφ hM
    rw [← hv_eq n φ gradPhi hφ hM]
    refine setIntegral_congr_ae hΩ.measurableSet ?_
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp (hhu_grad n)] with x hx hxΩ
    rw [hx hxΩ, indicator_of_mem hxΩ]
  have hs_mass_tend : Tendsto (fun n ↦ ∫ x in Ω, sSeq n x ∂volume) atTop (𝓝 (μs Ω).toReal) := by
    have h1 := (tendstoNarrowOn_iff.mp hs_narrow (fun _ ↦ (1 : ℝ)) continuous_const
      ⟨1, fun _ ↦ by norm_num⟩).congr fun n ↦
        integral_densityMeasure_eq hΩ.measurableSet (hs_nn n) (hs_int n)
    simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real] using h1
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hs_mass_tend.eventually (Metric.ball_mem_nhds _ one_pos))
  let supMs : ℝ := (Finset.range (N0 + 1)).sup' (by simp) fun n ↦ ∫ x in Ω, sSeq n x ∂volume
  set Ms : ℝ := max supMs ((μs Ω).toReal + 1)
  have hs_bdd : ∀ n, ∫ x in Ω, sSeq n x ∂volume ≤ Ms := fun n ↦ by
    by_cases hn : n ≤ N0
    · exact (Finset.le_sup' (fun k ↦ ∫ x in Ω, sSeq k x ∂volume)
        (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
    · have hb := hN0 n (by omega); rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).2, le_max_right supMs ((μs Ω).toReal + 1)]
  set M_data : ℝ := (ν₀ Ω).toReal + Ms; have hM_nn : 0 ≤ M_data := by positivity
  have hTV : ∀ n {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂(μ₀Seq n + densityMeasure Ω (sSeq n))) -
        (∫ x in Ω, ψ x ∂0)| ≤ B * M_data := fun n {ψ B} hψm hB hψb ↦ by
    have hνs_fin := isFiniteMeasure_densityMeasure hΩ.measurableSet (hs_nn n) (hs_int n)
    have hi_b : ∀ μ : Measure (EuclideanSpace ℝ (Fin N)),
        IsFiniteMeasure (μ.restrict Ω) → IntegrableOn ψ Ω μ := fun μ _ ↦
      (integrable_const B).mono' hψm.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψb x)
    have h1 := hi_b (μ₀Seq n) (hμ₀_fin n); have h2 := hi_b (densityMeasure Ω (sSeq n)) hνs_fin
    rw [Measure.restrict_zero, integral_zero_measure, sub_zero, Measure.restrict_add,
      integral_add_measure h1 h2, ← Real.norm_eq_abs]
    have hm1 : ‖∫ x in Ω, ψ x ∂(μ₀Seq n)‖ ≤ B * (ν₀ Ω).toReal := by
      have hle : (μ₀Seq n Ω).toReal ≤ (ν₀ Ω).toReal := ENNReal.toReal_mono
        (by simpa [Measure.restrict_apply_univ] using
          (@measure_lt_top _ _ (ν₀.restrict Ω) hν₀_fin univ).ne)
        (by simpa [Measure.restrict_apply_univ] using hμ₀_le n univ)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono h1.norm (integrable_const B)
        fun x ↦ by rw [Real.norm_eq_abs]; exact hψb x).trans ?_)
      simpa [Measure.real, mul_comm] using mul_le_mul_of_nonneg_left hle hB
    have hm2 : ‖∫ x in Ω, ψ x ∂(densityMeasure Ω (sSeq n))‖ ≤ B * Ms := by
      have hid := (integrable_mul_of_bound hB hψm.aestronglyMeasurable hψb
        (hs_int n)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [integral_densityMeasure_eq hΩ.measurableSet (hs_nn n) (hs_int n)]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hid.norm
        ((hs_int n).const_mul B) fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn n x), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hψb x) (hs_nn n x)).trans ?_)
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hs_bdd n) hB
    exact (norm_add_le _ _).trans ((add_le_add hm1 hm2).trans_eq (by ring))
  have hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data) := fun n {m} hm ↦
    (integral_norm_gradTrunc_rpow_le (huSeq n) hp1 hΩ hΩb (hTV n) hm).trans (by
      simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (by linarith) hm.le)
  let C : ApproxStabCtx p Ω ν ν₀ μs fLim gLim :=
    { hp1, hpN, hΩ, hΩb, μ₀Seq, fSeq, sSeq, gSeq, w, hw_m, hw_nn, hμ₀_fin, hμ₀_diff, hμ₀_rep,
      hs_nn, hs_int, huSeq, hv_eq := hv_eq_hu, M_data, hM_nn, hEn, hdLim, hf_l1, hf_weak,
      hg_conv, hs_narrow }
  obtain ⟨L⟩ := exists_gradConvLimit hp1 hpN hΩ hΩb huSeq hM_nn
    (fun _ ↦ by simp [hM_nn]) (fun _ ↦ by simp [hM_nn]) hTV
  obtain ⟨S, sub, hsub_mono, hS_φ, hS_nn⟩ := exists_strongTruncLimit_approx C L
  let D := toRenormLimit_approx C L S hsub_mono hS_φ
  refine ⟨S.φ, S.u, S.strictMono_φ, isRenormalizedPLaplaceSol_iff.mpr ⟨ν₀, μs, fLim, gLim, hdLim,
    S.meas_u, hdS, S.zero_compl_u, S.ae_finite_u, S.gradU, S.gradTrunc, lamPos hp1 hΩ hΩb D,
    lamNeg hp1 hΩ hΩb D, S.aestronglyMeasurable_gradU,
    fun k hk ↦ ⟨S.hasWeakDirichletGrad_trunc k hk, S.gradTrunc_ae k hk⟩,
    fun r hr1 hrN ↦ S.memLp_flux hr1.le hrN,
    fun k hk ↦ ⟨isFiniteMeasure_lamPos hp1 hΩ hΩb D hk, isFiniteMeasure_lamNeg hp1 hΩ hΩb D hk,
      isPCapDiffuseOn_lamPos hp1 hΩ hΩb D hk, isPCapDiffuseOn_lamNeg hp1 hΩ hΩb D hk,
      lamPos_compl_eq_zero hp1 hΩ hΩb D hk, lamNeg_compl_eq_zero hp1 hΩ hΩb D hk⟩,
    tendstoNarrowOn_lamPos_approx C L S hsub_mono hS_φ hS_nn D rfl rfl,
    tendstoNarrowOn_iff.mpr fun _ _ _ ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨1, fun k hk ↦ by simp only [lamNeg_eq_zero_of_nonneg hp1 hΩ hΩb D hS_nn (by linarith),
        Measure.restrict_zero, integral_zero_measure]⟩),
    fun k hk φ gradPhi hφ ⟨M0, hM0⟩ ↦ renormLimit_eq hp1 hΩ hΩb D hk hφ (le_max_right M0 0)
      (fun x ↦ (hM0 x).trans (le_max_left M0 0))⟩,
    (ae_all_iff.mpr fun n ↦ hw_ae (S.φ n)).and S.ae_tendsto_u |>.mono fun x ⟨hxn, hx⟩ ↦
      hx.congr fun n ↦ by dsimp only [C]; rw [hxn n]⟩

end ApproxStability

end TauCeti.PDE
