/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CutoffEnergy

import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Away-from-Singular-Support Truncation Energy Upper Bound

This module establishes the complementary (away-from-singular-support) truncation energy upper
bound in the Dal Maso–Murat–Orsina–Prignet renormalized stability proof: for a `C^1` cutoff
`0 ≤ η ≤ 1` with bounded gradient, testing
`bumpPlateau M (T_{2M}(u_{L.φ n})) * ((T_k(u_{L.φ n}) - L.tLim k) * η)` via
`renorm_mul_comp_compact` and passing `n → ∞` then `M → ∞` controls the localized truncation
energy `∫_Ω η ‖∇T_k(u_{L.φ n})‖^p` in terms of `∫_Ω ‖L.gradTruncLim k‖^p` and the singular
measure masses `∫_Ω η dμsPos` and `∫_Ω η dμsNeg`.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.eventually_energy_away_from_cutoffs`: asymptotic
  away-from-singular-support upper bound `∀ᶠ n, ∫_Ω η ‖∇T_k(u_{L.φ n})‖^p ≤`
  `∫_Ω ‖L.gradTruncLim k‖^p + 8 * k * (∫_Ω η dμsPos + ∫_Ω η dμsNeg) + ε`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.NonlinearPotentialPDE

open PaperLib.MeasureTheory

section AwayFromSingularSupport

variable {N : ℕ}

private lemma integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r) {v : α → E}
    (hv : MemLp v (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ‖v x‖ ^ r) μ := by
  have h := memLp_one_iff_integrable.mp
    (hv.norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal hr.le] using h

private lemma conj_conj_eq {p : ℝ} (hp1 : 1 < p) : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp; ring

private lemma integrableOn_f_of_signedDecomp {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hd : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g) :
    IntegrableOn f Ω volume := by
  rcases isSignedCapacityDecomp_iff.mp hd with
    ⟨_, _, _, _, _, _, _, _, _, hf_int, _, _⟩
  exact hf_int

private lemma memLp_g_of_signedDecomp {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hd : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g) :
    MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
  rcases isSignedCapacityDecomp_iff.mp hd with
    ⟨_, _, _, _, _, _, _, _, _, _, hg_lp, _⟩
  exact hg_lp

private lemma memLp_of_hasWeakDirichletGrad {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    MemLp w (ENNReal.ofReal p) (volume.restrict Ω) := by
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨_, hw_lp, _, _, _⟩
  exact hw_lp

private lemma memLp_grad_of_hasWeakDirichletGrad {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    MemLp gw (ENNReal.ofReal p) (volume.restrict Ω) := by
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨_, _, hgw_lp, _, _⟩
  exact hgw_lp

/-- Away-from-singular-support truncation energy upper bound: under `1 < p ≤ N` on a bounded open
set `Ω`, for any `C^1` cutoff `0 ≤ η ≤ 1` with bounded gradient, any `k > 0`, and any `ε > 0`,
testing `bumpPlateau M (T_{2M}(u_{L.φ n})) * ((T_k(u_{L.φ n}) - L.tLim k) * η)` via
`renorm_mul_comp_compact` yields `∀ᶠ n, ∫_Ω η ‖∇T_k(u_{L.φ n})‖^p ≤`
`∫_Ω ‖L.gradTruncLim k‖^p + 8 * k * (∫_Ω η dμsPos + ∫_Ω η dμsNeg) + ε`. -/
theorem eventually_energy_away_from_cutoffs {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {C_E M_data : ℝ} (hC_E : 0 ≤ C_E)
    (hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * C_E)
    (L : GradConvLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq M_data)
    {μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : IntegrableOn f Ω volume)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    {Gη : ℝ} (hGη : 0 ≤ Gη)
    (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_g : ∀ x, ‖gradient η x‖ ≤ Gη)
    {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∫ x in Ω, η x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume ≤
        (∫ x in Ω, ‖L.gradTruncLim k x‖ ^ p ∂volume) +
          8 * k * ((∫ x in Ω, η x ∂μsPos) + (∫ x in Ω, η x ∂μsNeg)) + ε := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set q := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hpq : p.HolderConjugate q := real_holderConjugate_conj hp1
  have hq_conj : q / (q - 1) = p := conj_conj_eq hp1
  set δ₀ : ℝ := ε / (8 * k + 2)
  have hδ₀ : 0 < δ₀ := div_pos hε (by positivity)
  have hη_abs : ∀ x, |η x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hη_rng x).1]; exact (hη_rng x).2
  have hfSeq_int : ∀ n, IntegrableOn (fSeq (L.φ n)) Ω volume :=
    fun n ↦ integrableOn_f_of_signedDecomp (huSeq (L.φ n)).2.1
  have hgSeq_lp : ∀ n, MemLp (gSeq (L.φ n)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    fun n ↦ memLp_g_of_signedDecomp (huSeq (L.φ n)).2.1
  have hf_weak_sub : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq (L.φ n) x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)) :=
    fun ψ hψm hψb ↦ (hf_weak ψ hψm hψb).comp L.strictMono_φ.tendsto_atTop
  have hg_conv_sub : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq (L.φ n) x - g x)
      (ENNReal.ofReal q) (volume.restrict Ω)) atTop (𝓝 0) :=
    hg_conv.comp L.strictMono_φ.tendsto_atTop
  have hμsP_sub : TendstoNarrowOn Ω atTop (fun n ↦ μsPosSeq (L.φ n)) μsPos :=
    tendstoNarrowOn_iff.mpr fun ψ hψc hψb ↦
      ((tendstoNarrowOn_iff.mp hμsPos) ψ hψc hψb).comp L.strictMono_φ.tendsto_atTop
  have hμsN_sub : TendstoNarrowOn Ω atTop (fun n ↦ μsNegSeq (L.φ n)) μsNeg :=
    tendstoNarrowOn_iff.mpr fun ψ hψc hψb ↦
      ((tendstoNarrowOn_iff.mp hμsNeg) ψ hψc hψb).comp L.strictMono_φ.tendsto_atTop
  have hN2 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le hp1 hpN
  have hNfrac : 1 < (N : ℝ) / ((N : ℝ) - 1) := (one_lt_div (sub_pos.mpr hN2)).mpr (by linarith)
  have hJ_int : Integrable (fun x ↦ pLaplaceVec p (L.gradULim x)) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (by simpa using L.memLp_fluxLim le_rfl hNfrac)
  have hJ_L1 : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq (L.φ n)) x) - pLaplaceVec p (L.gradULim x))
      1 (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa using L.tendsto_flux_Lr le_rfl hNfrac
  obtain ⟨M₁, _, hMT1A⟩ := eventually_integral_deriv_rampPos_le hp1 hpN hΩ hΩb
    (fun n ↦ huSeq (L.φ n)) hf hf_weak_sub hg_lp hg_conv_sub hμsP_sub
    L.ae_finite_uLim L.ae_tendsto_uLim hJ_int hJ_L1 hη_cd zero_le_one hGη
    (fun x ↦ (hη_rng x).1) (fun x ↦ (hη_rng x).2) hη_g hδ₀
  obtain ⟨M₂, _, hMT1B⟩ := eventually_integral_deriv_rampNeg_le hp1 hpN hΩ hΩb
    (fun n ↦ huSeq (L.φ n)) hf hf_weak_sub hg_lp hg_conv_sub hμsN_sub
    L.ae_finite_uLim L.ae_tendsto_uLim hJ_int hJ_L1 hη_cd zero_le_one hGη
    (fun x ↦ (hη_rng x).1) (fun x ↦ (hη_rng x).2) hη_g hδ₀
  obtain ⟨C_st, hCst_pos, hCst_b⟩ := exists_deriv_rampPos_bound
  set G_b : ℝ := (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1
  have hGb_pos : 0 < G_b := by positivity
  set Cg : ℝ := G_b ^ q
  set M : ℝ := max (max (max M₁ M₂) (k + 1)) (4 * k * C_st * Cg / δ₀ + 1)
  have hM_ge1 : M₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hM_ge2 : M₂ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hkM : k < M := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hM_pos : 0 < M := hk.trans hkM
  have h2M_pos : 0 < 2 * M := by linarith
  have hM_g_le : 4 * k * (C_st / M) * Cg ≤ δ₀ := by
    have hM_ge : 4 * k * C_st * Cg / δ₀ ≤ M := by
      have := le_max_right (max (max M₁ M₂) (k + 1)) (4 * k * C_st * Cg / δ₀ + 1)
      linarith
    have h1 : 4 * k * (C_st / M) * Cg = (4 * k * C_st * Cg) / M := by ring
    rw [h1, div_le_iff₀ hM_pos]
    exact (div_le_iff₀ hδ₀).mp hM_ge |>.trans_eq (mul_comm _ _)
  rcases bumpPlateau_props hM_pos with ⟨hb_cd, hb_rng, hb_one, hb_zero, hb_der⟩
  have hrN_der := (rampNeg_props hM_pos).2.2.2.2
  let bSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ bumpPlateau M (symmTruncEReal (2 * M) (uSeq (L.φ n) x))
  let bLim : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ bumpPlateau M (symmTruncEReal (2 * M) (L.uLim x))
  let bdSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ deriv (bumpPlateau M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))
  let dSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ symmTruncEReal k (uSeq (L.φ n) x) - L.tLim k x
  let φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ dSeq n x * η x
  have hd_b : ∀ n x, |dSeq n x| ≤ 2 * k := fun n x ↦ by
    linarith [abs_sub (symmTruncEReal k (uSeq (L.φ n) x)) (L.tLim k x),
      abs_symmTruncEReal_le hk.le (uSeq (L.φ n) x), L.abs_tLim_le hk x]
  have hφ_b : ∀ n x, |φSeq n x| ≤ 2 * k := fun n x ↦ by
    dsimp only [φSeq]
    rw [abs_mul, abs_of_nonneg (hη_rng x).1]
    exact (mul_le_mul (hd_b n x) (hη_rng x).2 (hη_rng x).1 (by linarith)).trans_eq (mul_one _)
  have hb_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ bSeq n x) atTop (𝓝 (bLim x)) :=
    L.ae_tendsto_uLim.mono fun x hx ↦
      ((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).continuousAt.tendsto).comp hx
  have hd_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ dSeq n x) atTop (𝓝 0) := by
    filter_upwards [L.ae_tendsto_uLim, L.tLim_ae k hk] with x hux ht
    dsimp only [dSeq]
    rw [ht]
    simpa using ((continuous_symmTruncEReal hk.le).continuousAt.tendsto.comp hux).sub
      (tendsto_const_nhds (x := symmTruncEReal k (L.uLim x)))
  have hgkLim_lp : MemLp (L.gradTruncLim k) (ENNReal.ofReal p) (volume.restrict Ω) :=
    memLp_grad_of_hasWeakDirichletGrad (L.hasWeakDirichletGrad_tLim k hk)
  have hJ2M_b : ∀ n,
      (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x))
        (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ (2 * M * C_E) ^ ((p - 1) / p) :=
    fun n ↦ eLpNorm_pLaplaceVec_le_of_energy hp1
      (memLp_grad_of_hasWeakDirichletGrad
        (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) h2M_pos))
      (hEn (L.φ n) h2M_pos)
  have hd_lp_all : ∀ n, MemLp (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω) := fun n ↦
    (memLp_of_hasWeakDirichletGrad
      (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk)).sub
      (memLp_of_hasWeakDirichletGrad (L.hasWeakDirichletGrad_tLim k hk))
  have hsm_lp_all : ∀ n {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      MemLp v (ENNReal.ofReal p) (volume.restrict Ω) →
      MemLp (fun x ↦ (bSeq n x * η x) • v x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n {v} hv ↦ hv.mono
      ((((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
        (huSeq (L.φ n)).1).aestronglyMeasurable.mul
        hη_cd.continuous.aestronglyMeasurable).smul hv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_rng _).1,
          abs_of_nonneg (hη_rng x).1]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((mul_le_mul (hb_rng _).2 (hη_rng x).2 (hη_rng x).1 zero_le_one).trans_eq (one_mul _)))
  have hV_lp_all : ∀ n, MemLp (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
      (ENNReal.ofReal p) (volume.restrict Ω) := fun n ↦
    ((hd_lp_all n).const_smul Gη).mono
      ((((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
        (huSeq (L.φ n)).1).aestronglyMeasurable.mul (hd_lp_all n).aestronglyMeasurable).smul
        (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change ‖(bSeq n x * dSeq n x) • gradient η x‖ ≤ ‖Gη • dSeq n x‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hb_rng _).1, abs_of_nonneg hGη]
        calc bSeq n x * |dSeq n x| * ‖gradient η x‖
            ≤ 1 * |dSeq n x| * Gη :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hb_rng _).2 (abs_nonneg _))
                (hη_g x) (norm_nonneg _) (by positivity)
          _ = Gη * |dSeq n x| := by ring)
  have hV_norm_all : ∀ n, (eLpNorm (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      Gη * (eLpNorm (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal := fun n ↦ by
    have hm : eLpNorm (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
        (ENNReal.ofReal p) (volume.restrict Ω) ≤
        eLpNorm (Gη • dSeq n) (ENNReal.ofReal p) (volume.restrict Ω) :=
      eLpNorm_mono (hV_lp_all n).aestronglyMeasurable fun x ↦ by
        change ‖(bSeq n x * dSeq n x) • gradient η x‖ ≤ ‖Gη • dSeq n x‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hb_rng _).1, abs_of_nonneg hGη]
        calc bSeq n x * |dSeq n x| * ‖gradient η x‖
            ≤ 1 * |dSeq n x| * Gη :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hb_rng _).2 (abs_nonneg _))
                (hη_g x) (norm_nonneg _) (by positivity)
          _ = Gη * |dSeq n x| := by ring
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hGη] at hm
    have hne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Gη)) (hd_lp_all n).eLpNorm_ne_top
    have htr := ENNReal.toReal_mono hne hm
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hGη] at htr
  have hdiff_lp_all : ∀ n, MemLp (fun x ↦ ((bSeq n x - bLim x) * η x) • L.gradTruncLim k x)
      (ENNReal.ofReal p) (volume.restrict Ω) := fun n ↦
    (hgkLim_lp.const_smul (2 : ℝ)).mono
      (((((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
        (huSeq (L.φ n)).1).aestronglyMeasurable.sub
        ((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
          L.meas_uLim).aestronglyMeasurable).mul
        hη_cd.continuous.aestronglyMeasurable).smul hgkLim_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change ‖((bSeq n x - bLim x) * η x) • L.gradTruncLim k x‖ ≤
          ‖(2 : ℝ) • L.gradTruncLim k x‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hη_rng x).1, abs_of_nonneg (a := (2 : ℝ)) zero_le_two]
        have hbl : |bSeq n x - bLim x| ≤ 2 := abs_le.mpr
          ⟨by linarith [(hb_rng (symmTruncEReal (2 * M) (uSeq (L.φ n) x))).1,
              (hb_rng (symmTruncEReal (2 * M) (L.uLim x))).2],
           by linarith [(hb_rng (symmTruncEReal (2 * M) (uSeq (L.φ n) x))).2,
              (hb_rng (symmTruncEReal (2 * M) (L.uLim x))).1]⟩
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hbl (hη_rng x).2 (hη_rng x).1 zero_le_two).trans_eq (mul_one _))
          (norm_nonneg _))
  have hb_one_of_strict : ∀ {z : EReal}, ((-k : ℝ) : EReal) < z → z < (k : EReal) →
      bumpPlateau M (symmTruncEReal (2 * M) z) = 1 := fun {z} h1 h2 ↦ by
    cases z with
    | bot => simp at h1
    | top => simp at h2
    | coe t =>
      have ht1 := EReal.coe_lt_coe_iff.mp h1
      have ht2 := EReal.coe_lt_coe_iff.mp h2
      rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
        max_eq_right (by linarith)]
      exact hb_one t (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hterm1b : Tendsto (fun n ↦ ∫ x in Ω,
      bSeq n x * η x * ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
        L.gradTruncLim k x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume)) := by
    have hlim_eq : ∫ x in Ω, ⟪pLaplaceVec p (L.gradTruncLim (2 * M) x),
        (bLim x * η x) • L.gradTruncLim k x⟫_ℝ ∂volume =
        ∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [L.gradTruncLim_ae_strict k hk,
        L.gradTruncLim_ae_strict (2 * M) h2M_pos] with x hgk hg2M
      rw [inner_smul_right]
      by_cases hlt : ((-k : ℝ) : EReal) < L.uLim x ∧ L.uLim x < (k : EReal)
      · have hlt2M : ((-(2 * M) : ℝ) : EReal) < L.uLim x ∧ L.uLim x < ((2 * M : ℝ) : EReal) :=
          ⟨lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) hlt.1,
           lt_trans hlt.2 (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
        rw [hgk, hg2M, show bLim x = 1 from hb_one_of_strict hlt.1 hlt.2, one_mul]
        simp only [hlt, hlt2M, and_self, ↓reduceIte, inner_pLaplaceVec_self hp1]
      · rw [hgk]
        simp only [hlt, ↓reduceIte, inner_zero_right, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
    have hΦ_lp : MemLp (fun x ↦ (bLim x * η x) • L.gradTruncLim k x)
        (ENNReal.ofReal p) (volume.restrict Ω) :=
      hgkLim_lp.mono
        ((((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
          L.meas_uLim).mul hη_cd.continuous.measurable).aestronglyMeasurable.smul
          hgkLim_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_rng _).1,
            abs_of_nonneg (hη_rng x).1]
          exact mul_le_of_le_one_left (norm_nonneg _)
            ((mul_le_mul (hb_rng _).2 (hη_rng x).2 (hη_rng x).1 zero_le_one).trans_eq (one_mul _)))
    have hweak := L.tendsto_weak_fluxTrunc (2 * M) h2M_pos hΦ_lp
    rw [hlim_eq] at hweak
    have hrem : Tendsto (fun n ↦ ∫ x in Ω,
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          ((bSeq n x - bLim x) * η x) • L.gradTruncLim k x⟫_ℝ ∂volume) atTop (𝓝 0) := by
      have hsm_zero : Tendsto (fun n ↦ eLpNorm
          (fun x ↦ ((bSeq n x - bLim x) * η x) • L.gradTruncLim k x)
          (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) :=
        tendsto_eLpNorm_smul_zero zero_le_two hgkLim_lp
          (fun n ↦
            ((((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
              (huSeq (L.φ n)).1).aestronglyMeasurable.sub
              ((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
                L.meas_uLim).aestronglyMeasurable).mul hη_cd.continuous.aestronglyMeasurable))
          (fun n ↦ Eventually.of_forall fun x ↦ by
            rw [abs_mul, abs_of_nonneg (hη_rng x).1]
            have hbl : |bSeq n x - bLim x| ≤ 2 := abs_le.mpr
              ⟨by linarith [(hb_rng (symmTruncEReal (2 * M) (uSeq (L.φ n) x))).1,
                  (hb_rng (symmTruncEReal (2 * M) (L.uLim x))).2],
               by linarith [(hb_rng (symmTruncEReal (2 * M) (uSeq (L.φ n) x))).2,
                  (hb_rng (symmTruncEReal (2 * M) (L.uLim x))).1]⟩
            exact (mul_le_mul hbl (hη_rng x).2 (hη_rng x).1 zero_le_two).trans_eq (mul_one _))
          (hb_ae.mono fun x hx ↦ by
            simpa using (hx.sub (tendsto_const_nhds (x := bLim x))).mul_const (η x))
      have hbd_zero : Tendsto (fun n ↦ (2 * M * C_E) ^ ((p - 1) / p) *
          (eLpNorm (fun x ↦ ((bSeq n x - bLim x) * η x) • L.gradTruncLim k x)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsm_zero)
      refine squeeze_zero_norm (fun n ↦ ?_) hbd_zero
      have hJn_lp := memLp_pLaplaceVec_of_memLp hp1
        (memLp_grad_of_hasWeakDirichletGrad
          (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) h2M_pos))
      have hcs := abs_integral_inner_le_eLpNorm_mul hq1 hJn_lp
        (show MemLp (fun x ↦ ((bSeq n x - bLim x) * η x) • L.gradTruncLim k x)
          (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) by rw [hq_conj]; exact hdiff_lp_all n)
      rw [hq_conj] at hcs
      rw [Real.norm_eq_abs]
      exact hcs.trans (mul_le_mul_of_nonneg_right (hJ2M_b n) ENNReal.toReal_nonneg)
    have hsplit : ∀ n, (∫ x in Ω, bSeq n x * η x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), L.gradTruncLim k x⟫_ℝ ∂volume) =
        (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          (bLim x * η x) • L.gradTruncLim k x⟫_ℝ ∂volume) +
        (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          ((bSeq n x - bLim x) * η x) • L.gradTruncLim k x⟫_ℝ ∂volume) := fun n ↦ by
      have hJn_lp := memLp_pLaplaceVec_of_memLp hp1
        (memLp_grad_of_hasWeakDirichletGrad
          (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) h2M_pos))
      rw [← integral_add
        (integrable_inner_of_memLp hq1 hJn_lp
          (show MemLp (fun x ↦ (bLim x * η x) • L.gradTruncLim k x)
            (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) by rw [hq_conj]; exact hΦ_lp))
        (integrable_inner_of_memLp hq1 hJn_lp
          (show MemLp (fun x ↦ ((bSeq n x - bLim x) * η x) • L.gradTruncLim k x)
            (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) by
            rw [hq_conj]; exact hdiff_lp_all n))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_right, inner_smul_right]; ring
    simp_rw [hsplit]
    simpa using hweak.add hrem
  have hterm1c : Tendsto (fun n ↦ ∫ x in Ω,
      bSeq n x * dSeq n x * ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
        gradient η x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ Gη * (2 * M * C_E) ^ ((p - 1) / p) *
        (eLpNorm (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (L.tendsto_trunc_Lp k hk))
    refine squeeze_zero_norm (fun n ↦ ?_) hbd
    have hJn_lp := memLp_pLaplaceVec_of_memLp hp1
      (memLp_grad_of_hasWeakDirichletGrad
        (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) h2M_pos))
    have heq : ∫ x in Ω, bSeq n x * dSeq n x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), gradient η x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          (bSeq n x * dSeq n x) • gradient η x⟫_ℝ ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_right])
    rw [heq, Real.norm_eq_abs]
    have hcs := abs_integral_inner_le_eLpNorm_mul hq1 hJn_lp (hq_conj.symm ▸ hV_lp_all n)
    rw [hq_conj] at hcs
    calc |∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
            (bSeq n x * dSeq n x) • gradient η x⟫_ℝ ∂volume|
        ≤ (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x))
            (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
          (eLpNorm (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal := hcs
      _ ≤ (2 * M * C_E) ^ ((p - 1) / p) *
          (Gη * (eLpNorm (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) :=
          mul_le_mul (hJ2M_b n) (hV_norm_all n) ENNReal.toReal_nonneg (by positivity)
      _ = Gη * (2 * M * C_E) ^ ((p - 1) / p) *
          (eLpNorm (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by ring
  have hterm3 : Tendsto (fun n ↦ ∫ x in Ω, fSeq (L.φ n) x * (bSeq n x * φSeq n x) ∂volume)
      atTop (𝓝 0) := by
    have h0 : ∫ x in Ω, f x * (0 : ℝ) ∂volume = 0 := by simp
    rw [← h0]
    exact tendsto_integral_mul_of_weakL1_ae hfSeq_int hf hf_weak_sub
      (fun n ↦
        (((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
          (huSeq (L.φ n)).1).aestronglyMeasurable.mul
          ((((continuous_symmTruncEReal hk.le).measurable.comp
            (huSeq (L.φ n)).1).aestronglyMeasurable.sub
            (L.meas_tLim k hk).aestronglyMeasurable).mul
            hη_cd.continuous.aestronglyMeasurable)))
      aestronglyMeasurable_const (by linarith : 0 ≤ 2 * k)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hb_rng _).1]
        exact (mul_le_mul (hb_rng _).2 (hφ_b n x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (Eventually.of_forall fun _ ↦ by rw [abs_zero]; linarith)
      (by
        filter_upwards [hb_ae, hd_ae] with x hbx hdx
        simpa [φSeq] using hbx.mul (hdx.mul_const (η x)))
  have hterm4b : Tendsto (fun n ↦ ∫ x in Ω,
      bSeq n x * η x * ⟪renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x,
        gSeq (L.φ n) x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    have hgn_b : ∀ n, (eLpNorm (fun x ↦ (bSeq n x * η x) •
        (renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x)) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal ≤ (k * C_E) ^ (1 / p) + (k * (3 * M_data)) ^ (1 / p) :=
      fun n ↦ by
      have hgn_lp := memLp_grad_of_hasWeakDirichletGrad
        (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk)
      have h1 : (eLpNorm (renormGradTrunc (huSeq (L.φ n)) k) (ENNReal.ofReal p)
          (volume.restrict Ω)).toReal ≤ (k * C_E) ^ (1 / p) := by
        have heq := eLpNorm_toReal_rpow_eq_integral hp0 hgn_lp
        have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ hEn (L.φ n) hk)
          (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
          Real.rpow_one] at hpow
      have h2 : (eLpNorm (L.gradTruncLim k) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (k * (3 * M_data)) ^ (1 / p) := by
        have heq := eLpNorm_toReal_rpow_eq_integral hp0 hgkLim_lp
        have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ L.energy_tLim_le k hk)
          (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
          Real.rpow_one] at hpow
      have hmono : eLpNorm (fun x ↦ (bSeq n x * η x) •
          (renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x)) (ENNReal.ofReal p)
          (volume.restrict Ω) ≤
            eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x)
              (ENNReal.ofReal p) (volume.restrict Ω) :=
        eLpNorm_mono (hsm_lp_all n (hgn_lp.sub hgkLim_lp)).aestronglyMeasurable fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_rng _).1,
            abs_of_nonneg (hη_rng x).1]
          exact mul_le_of_le_one_left (norm_nonneg _)
            ((mul_le_mul (hb_rng _).2 (hη_rng x).2 (hη_rng x).1 zero_le_one).trans_eq (one_mul _))
      have hadd := eLpNorm_add_le (f := renormGradTrunc (huSeq (L.φ n)) k)
        (g := -L.gradTruncLim k) (p := ENNReal.ofReal p) (μ := volume.restrict Ω)
        (ENNReal.one_le_ofReal.mpr hp1.le)
      have heqf : (renormGradTrunc (huSeq (L.φ n)) k + -L.gradTruncLim k) =
          fun x ↦ renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x :=
        funext fun x ↦ (sub_eq_add_neg _ _).symm
      rw [heqf, eLpNorm_neg] at hadd
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hgn_lp.eLpNorm_ne_top, hgkLim_lp.eLpNorm_ne_top⟩)
        (hmono.trans hadd)
      rw [ENNReal.toReal_add hgn_lp.eLpNorm_ne_top hgkLim_lp.eLpNorm_ne_top] at htr
      linarith
    have hp1_gdiff : Tendsto (fun n ↦ ∫ x in Ω, ⟪(bSeq n x * η x) •
        (renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x),
        gSeq (L.φ n) x - g x⟫_ℝ ∂volume) atTop (𝓝 0) := by
      have hbd : Tendsto (fun n ↦ ((k * C_E) ^ (1 / p) + (k * (3 * M_data)) ^ (1 / p)) *
          (eLpNorm (fun x ↦ gSeq (L.φ n) x - g x) (ENNReal.ofReal q)
            (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_conv_sub)
      refine squeeze_zero_norm (fun n ↦ ?_) hbd
      have hgn_lp := memLp_grad_of_hasWeakDirichletGrad
        (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk)
      rw [Real.norm_eq_abs]
      exact (abs_integral_inner_le_eLpNorm_mul hp1 (hsm_lp_all n (hgn_lp.sub hgkLim_lp))
        ((hgSeq_lp n).sub hg_lp)).trans (mul_le_mul_of_nonneg_right (hgn_b n) ENNReal.toReal_nonneg)
    have hηg_lp : MemLp (fun x ↦ η x • g x) (ENNReal.ofReal q) (volume.restrict Ω) :=
      hg_lp.mono (hη_cd.continuous.aestronglyMeasurable.smul hg_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη_rng x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hη_rng x).2)
    have hp2_weak : Tendsto (fun n ↦ ∫ x in Ω, bSeq n x * η x *
        ⟪renormGradTrunc (huSeq (L.φ n)) k x, g x⟫_ℝ ∂volume) atTop
        (𝓝 (∫ x in Ω, η x * ⟪L.gradTruncLim k x, g x⟫_ℝ ∂volume)) := by
      have heq1 : ∀ n, ∫ x in Ω, bSeq n x * η x *
          ⟪renormGradTrunc (huSeq (L.φ n)) k x, g x⟫_ℝ ∂volume =
          ∫ x in Ω, ⟪η x • g x, renormGradTrunc (huSeq (L.φ n)) k x⟫_ℝ ∂volume := fun n ↦ by
        refine integral_congr_ae ?_
        filter_upwards [gradTrunc_ae_strict (huSeq (L.φ n)) hp1 hΩ hΩb hk] with x hgk
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (g x)]
        by_cases hlt : ((-k : ℝ) : EReal) < uSeq (L.φ n) x ∧ uSeq (L.φ n) x < (k : EReal)
        · rw [show bSeq n x = 1 from hb_one_of_strict hlt.1 hlt.2, one_mul]
        · simp only [hgk, hlt, ↓reduceIte, inner_zero_right, mul_zero]
      have heq2 : ∫ x in Ω, η x * ⟪L.gradTruncLim k x, g x⟫_ℝ ∂volume =
          ∫ x in Ω, ⟪η x • g x, L.gradTruncLim k x⟫_ℝ ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (g x)])
      simp_rw [heq1]; rw [heq2]
      exact L.tendsto_weak_gradTrunc k hk hηg_lp
    have hp3_dct : Tendsto (fun n ↦ ∫ x in Ω, bSeq n x * η x *
        ⟪L.gradTruncLim k x, g x⟫_ℝ ∂volume) atTop
        (𝓝 (∫ x in Ω, η x * ⟪L.gradTruncLim k x, g x⟫_ℝ ∂volume)) := by
      have hdom := integrable_inner_of_memLp hp1 hgkLim_lp hg_lp
      have hlim_eq : ∫ x in Ω, bLim x * η x * ⟪L.gradTruncLim k x, g x⟫_ℝ ∂volume =
          ∫ x in Ω, η x * ⟪L.gradTruncLim k x, g x⟫_ℝ ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [L.gradTruncLim_ae_strict k hk] with x hgk
        by_cases hlt : ((-k : ℝ) : EReal) < L.uLim x ∧ L.uLim x < (k : EReal)
        · rw [show bLim x = 1 from hb_one_of_strict hlt.1 hlt.2, one_mul]
        · simp only [hgk, hlt, ↓reduceIte, inner_zero_left, mul_zero]
      rw [← hlim_eq]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖⟪L.gradTruncLim k x, g x⟫_ℝ‖)
        (fun n ↦
          ((((hb_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).measurable.comp
            (huSeq (L.φ n)).1).aestronglyMeasurable.mul
            hη_cd.continuous.aestronglyMeasurable).mul hdom.aestronglyMeasurable))
        hdom.norm (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hb_rng _).1,
            abs_of_nonneg (hη_rng x).1, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _)
            ((mul_le_mul (hb_rng _).2 (hη_rng x).2 (hη_rng x).1 zero_le_one).trans_eq (one_mul _)))
        (hb_ae.mono fun x hx ↦ (hx.mul_const (η x)).mul_const _)
    have hsplit : ∀ n, (∫ x in Ω, bSeq n x * η x *
        ⟪renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x, gSeq (L.φ n) x⟫_ℝ ∂volume) =
        (∫ x in Ω, ⟪(bSeq n x * η x) •
          (renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x),
          gSeq (L.φ n) x - g x⟫_ℝ ∂volume) +
        ((∫ x in Ω, bSeq n x * η x * ⟪renormGradTrunc (huSeq (L.φ n)) k x, g x⟫_ℝ ∂volume) -
         (∫ x in Ω, bSeq n x * η x * ⟪L.gradTruncLim k x, g x⟫_ℝ ∂volume)) := fun n ↦ by
      have hgn_lp := memLp_grad_of_hasWeakDirichletGrad
        (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk)
      have hi1 : Integrable (fun x ↦
          ⟪(bSeq n x * η x) • (renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x),
            gSeq (L.φ n) x - g x⟫_ℝ) (volume.restrict Ω) :=
        integrable_inner_of_memLp hp1 (hsm_lp_all n (hgn_lp.sub hgkLim_lp)) ((hgSeq_lp n).sub hg_lp)
      have hi2 : Integrable (fun x ↦ bSeq n x * η x *
          ⟪renormGradTrunc (huSeq (L.φ n)) k x, g x⟫_ℝ) (volume.restrict Ω) :=
        (integrable_inner_of_memLp hp1 (hsm_lp_all n hgn_lp) hg_lp).congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_left, RCLike.conj_to_real])
      have hi3 : Integrable (fun x ↦ bSeq n x * η x *
          ⟪L.gradTruncLim k x, g x⟫_ℝ) (volume.restrict Ω) :=
        (integrable_inner_of_memLp hp1 (hsm_lp_all n hgkLim_lp) hg_lp).congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_left, RCLike.conj_to_real])
      have hi23 : Integrable (fun x ↦ bSeq n x * η x *
          ⟪renormGradTrunc (huSeq (L.φ n)) k x, g x⟫_ℝ -
          bSeq n x * η x * ⟪L.gradTruncLim k x, g x⟫_ℝ) (volume.restrict Ω) := hi2.sub hi3
      rw [← integral_sub hi2 hi3, ← integral_add hi1 hi23]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sub_left, inner_sub_left]
      ring
    simp_rw [hsplit]
    simpa using hp1_gdiff.add (hp2_weak.sub hp3_dct)
  have hterm4c : Tendsto (fun n ↦ ∫ x in Ω,
      bSeq n x * dSeq n x * ⟪gradient η x, gSeq (L.φ n) x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ Gη * G_b *
        (eLpNorm (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (L.tendsto_trunc_Lp k hk))
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards
      [eventually_eLpNorm_le_add_of_tendsto hq1.le zero_lt_one hgSeq_lp hg_lp hg_conv_sub] with
      n ⟨hn_gnorm, _⟩
    have heq : ∫ x in Ω, bSeq n x * dSeq n x * ⟪gradient η x, gSeq (L.φ n) x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪(bSeq n x * dSeq n x) • gradient η x, gSeq (L.φ n) x⟫_ℝ ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [inner_smul_left, RCLike.conj_to_real])
    rw [heq, Real.norm_eq_abs]
    calc |∫ x in Ω, ⟪(bSeq n x * dSeq n x) • gradient η x, gSeq (L.φ n) x⟫_ℝ ∂volume|
        ≤ (eLpNorm (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
          (eLpNorm (gSeq (L.φ n)) (ENNReal.ofReal q) (volume.restrict Ω)).toReal :=
          abs_integral_inner_le_eLpNorm_mul hp1 (hV_lp_all n) (hgSeq_lp n)
      _ ≤ (Gη * (eLpNorm (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) * G_b :=
          mul_le_mul (hV_norm_all n) hn_gnorm ENNReal.toReal_nonneg (by positivity)
      _ = Gη * G_b * (eLpNorm (dSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by ring
  have hev_conv : ∀ᶠ n in atTop,
      (∫ x in Ω, bSeq n x * η x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          L.gradTruncLim k x⟫_ℝ ∂volume) -
      (∫ x in Ω, bSeq n x * dSeq n x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), gradient η x⟫_ℝ ∂volume) +
      (∫ x in Ω, fSeq (L.φ n) x * (bSeq n x * φSeq n x) ∂volume) +
      (∫ x in Ω, bSeq n x * η x *
        ⟪renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x, gSeq (L.φ n) x⟫_ℝ ∂volume) +
      (∫ x in Ω, bSeq n x * dSeq n x * ⟪gradient η x, gSeq (L.φ n) x⟫_ℝ ∂volume) ≤
      (∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume) + δ₀ := by
    have ht := (((hterm1b.sub hterm1c).add hterm3).add hterm4b).add hterm4c
    have hlim : (∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume) - 0 + 0 + 0 + 0 <
        (∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume) + δ₀ := by linarith
    exact (ht.eventually (Iio_mem_nhds hlim)).mono fun n hn ↦ hn.le
  filter_upwards [hMT1A M hM_ge1, hMT1B M hM_ge2,
    eventually_eLpNorm_le_add_of_tendsto hq1.le zero_lt_one hgSeq_lp hg_lp hg_conv_sub,
    hev_conv] with
    n hn_mt1a hn_mt1b ⟨_, hn_gq⟩ hn_conv
  have hgn_lp := memLp_grad_of_hasWeakDirichletGrad
    (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk)
  have hg2M_lp := memLp_grad_of_hasWeakDirichletGrad
    (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) h2M_pos)
  have hJ2M_lp := memLp_pLaplaceVec_of_memLp hp1 hg2M_lp
  have hd_hw := (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk).sub hp1 hΩ
    (L.hasWeakDirichletGrad_tLim k hk)
  let gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦
      η x • (renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x) + dSeq n x • gradient η x
  have hφ_hw : HasWeakDirichletGrad p Ω (φSeq n) gradPhi := by
    have hm := hd_hw.mul_contDiff_bounded hp1 hΩ hη_cd zero_le_one hGη hη_abs hη_g
    have hφ_eq :
        (fun x ↦ ((fun x ↦ symmTruncEReal k (uSeq (L.φ n) x)) - L.tLim k) x * η x) = φSeq n :=
      funext fun _ ↦ rfl
    rw [hφ_eq] at hm
    refine hm.congr_grad hp1 hΩ ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    simp only [indicator_of_mem hxΩ, Pi.sub_apply]
    rfl
  have hcomp := renorm_mul_comp_compact (huSeq (L.φ n)) hp1 hΩ hΩb h2M_pos hb_cd hb_zero
    hφ_hw (by linarith : 0 ≤ 2 * k) (hφ_b n)
  have hL1_split : ∫ x in Ω, bSeq n x *
      ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), gradPhi x⟫_ℝ ∂volume =
      (∫ x in Ω, η x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume) -
      (∫ x in Ω, bSeq n x * η x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          L.gradTruncLim k x⟫_ℝ ∂volume) +
      (∫ x in Ω, bSeq n x * dSeq n x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), gradient η x⟫_ℝ ∂volume) := by
    have hi1 : Integrable (fun x ↦ η x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p)
        (volume.restrict Ω) := by
      have hnormk := integrable_norm_rpow_of_memLp hp0 hgn_lp
      exact hnormk.mono (hη_cd.continuous.aestronglyMeasurable.mul hnormk.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_rng x).1,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hη_rng x).2)
    have hi2 : Integrable (fun x ↦ bSeq n x * η x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), L.gradTruncLim k x⟫_ℝ)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hq1 hJ2M_lp
        (show MemLp (fun x ↦ (bSeq n x * η x) • L.gradTruncLim k x)
          (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) by
          rw [hq_conj]; exact hsm_lp_all n hgkLim_lp)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_right])
    have hi3 : Integrable (fun x ↦ bSeq n x * dSeq n x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), gradient η x⟫_ℝ)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hq1 hJ2M_lp
        (show MemLp (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
          (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) by
          rw [hq_conj]; exact hV_lp_all n)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_right])
    have hi12 : Integrable (fun x ↦ η x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p -
        bSeq n x * η x * ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          L.gradTruncLim k x⟫_ℝ) (volume.restrict Ω) := hi1.sub hi2
    rw [← integral_sub hi1 hi2, ← integral_add hi12 hi3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet,
      gradTrunc_ae_strict (huSeq (L.φ n)) hp1 hΩ hΩb hk,
      gradTrunc_ae_strict (huSeq (L.φ n)) hp1 hΩ hΩb h2M_pos] with x hxΩ hgk hg2M
    dsimp only [gradPhi]
    rw [indicator_of_mem hxΩ, inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right]
    have h1eq : bSeq n x * (η x *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x),
          renormGradTrunc (huSeq (L.φ n)) k x⟫_ℝ) =
        η x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p := by
      by_cases hlt : ((-k : ℝ) : EReal) < uSeq (L.φ n) x ∧ uSeq (L.φ n) x < (k : EReal)
      · have hlt2M : ((-(2 * M) : ℝ) : EReal) < uSeq (L.φ n) x ∧
            uSeq (L.φ n) x < ((2 * M : ℝ) : EReal) :=
          ⟨lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) hlt.1,
           lt_trans hlt.2 (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
        rw [hgk, hg2M, show bSeq n x = 1 from hb_one_of_strict hlt.1 hlt.2, one_mul]
        simp only [hlt, hlt2M, and_self, ↓reduceIte, inner_pLaplaceVec_self hp1]
      · rw [hgk]
        simp only [hlt, ↓reduceIte, inner_zero_right, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
    linarith
  have hnorm2M_int := integrable_norm_rpow_of_memLp hp0 hg2M_lp
  have hgq_int := integrable_norm_rpow_of_memLp hq0 (hgSeq_lp n)
  have hbd_le : ∀ t : ℝ, |deriv (bumpPlateau M) t| ≤
      deriv (rampPos M) t + (-deriv (rampNeg M) t) := fun t ↦ by
    rw [hb_der t, show -deriv (rampPos M) t - deriv (rampNeg M) t =
      -(deriv (rampPos M) t) + (-deriv (rampNeg M) t) by ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_of_nonneg (hCst_b hM_pos t).1,
      abs_of_nonneg (by rw [hrN_der t, neg_neg]; exact (hCst_b hM_pos (-t)).1)]
  have hbd_top : ∀ t : ℝ, deriv (rampPos M) t + (-deriv (rampNeg M) t) ≤ 2 * (C_st / M) :=
    fun t ↦ by
      have h1 := (hCst_b hM_pos t).2.1
      have h2 : -deriv (rampNeg M) t ≤ C_st / M := by
        rw [hrN_der t, neg_neg]; exact (hCst_b hM_pos (-t)).2.1
      linarith
  have hsm1_lp : MemLp (fun x ↦ (bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hg2M_lp.const_smul (2 * (C_st / M) * (2 * k))).mono
      (((((hb_cd.continuous_deriv le_rfl).measurable.comp
        ((continuous_symmTruncEReal h2M_pos.le).measurable.comp
          (huSeq (L.φ n)).1)).aestronglyMeasurable.mul
        ((((continuous_symmTruncEReal hk.le).measurable.comp
          (huSeq (L.φ n)).1).aestronglyMeasurable.sub
          (L.meas_tLim k hk).aestronglyMeasurable).mul
          hη_cd.continuous.aestronglyMeasurable)).smul hg2M_lp.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * (C_st / M) * (2 * k))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ((hbd_le _).trans (hbd_top _)) (hφ_b n x) (abs_nonneg _) (by positivity))
          (norm_nonneg _))
  have hP_int : Integrable
      (fun x ↦ deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
        ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p) (volume.restrict Ω) :=
    (hnorm2M_int.const_mul (C_st / M)).mono
      (((((rampPos_props hM_pos).1.continuous_deriv le_rfl).measurable.comp
        ((continuous_symmTruncEReal h2M_pos.le).measurable.comp
          (huSeq (L.φ n)).1)).aestronglyMeasurable.mul
        hη_cd.continuous.aestronglyMeasurable).mul hnorm2M_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have hd := hCst_b hM_pos (symmTruncEReal (2 * M) (uSeq (L.φ n) x))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hd.1, abs_of_nonneg (hη_rng x).1,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (div_nonneg hCst_pos.le hM_pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hd.2.1 (hη_rng x).2 (hη_rng x).1 (div_nonneg hCst_pos.le hM_pos.le)).trans_eq
            (mul_one _)) (Real.rpow_nonneg (norm_nonneg _) _))
  have hN_int : Integrable
      (fun x ↦ (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
        ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p) (volume.restrict Ω) :=
    (hnorm2M_int.const_mul (C_st / M)).mono
      (((((rampNeg_props hM_pos).1.continuous_deriv le_rfl).measurable.comp
        ((continuous_symmTruncEReal h2M_pos.le).measurable.comp
          (huSeq (L.φ n)).1)).neg.aestronglyMeasurable.mul
        hη_cd.continuous.aestronglyMeasurable).mul hnorm2M_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have hd1 : 0 ≤ -deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) := by
          rw [hrN_der, neg_neg]; exact (hCst_b hM_pos _).1
        have hd2 : -deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) ≤ C_st / M := by
          rw [hrN_der, neg_neg]; exact (hCst_b hM_pos _).2.1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hd1, abs_of_nonneg (hη_rng x).1,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (div_nonneg hCst_pos.le hM_pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hd2 (hη_rng x).2 (hη_rng x).1 (div_nonneg hCst_pos.le hM_pos.le)).trans_eq
            (mul_one _)) (Real.rpow_nonneg (norm_nonneg _) _))
  have hL2_le : -(∫ x in Ω, bdSeq n x * φSeq n x *
      ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) ≤
      2 * k * ((∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) +
        (∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume)) := by
    have hi_bd : Integrable (fun x ↦ bdSeq n x * φSeq n x *
        ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p) (volume.restrict Ω) :=
      (integrable_inner_of_memLp hq1 hJ2M_lp
        (show MemLp
          (fun x ↦ (bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x)
          (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) by rw [hq_conj]; exact hsm1_lp)).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [inner_smul_right, inner_pLaplaceVec_self hp1])
    have hPN : Integrable (fun x ↦
        deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p +
        (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p) (volume.restrict Ω) :=
      hP_int.add hN_int
    rw [← integral_neg, ← integral_add hP_int hN_int, ← integral_const_mul]
    refine integral_mono hi_bd.neg (hPN.const_mul (2 * k)) fun x ↦ ?_
    calc -(bdSeq n x * φSeq n x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p)
        ≤ |bdSeq n x * φSeq n x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p| := neg_le_abs _
      _ = |bdSeq n x| * |dSeq n x| * η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p := by
          dsimp only [φSeq]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hη_rng x).1,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          ring
      _ ≤ (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) +
            (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)))) *
            (2 * k) * η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (hbd_le _) (hd_b n x) (abs_nonneg _)
                (add_nonneg (hCst_b hM_pos _).1
                  (by rw [hrN_der, neg_neg]; exact (hCst_b hM_pos _).1)))
              (hη_rng x).1)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = 2 * k * (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
            ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p +
          (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
            ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p) := by ring
  have hRg_split : ∫ x in Ω, ⟪(bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x +
      bSeq n x • gradPhi x, gSeq (L.φ n) x⟫_ℝ ∂volume =
      (∫ x in Ω, ⟪(bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x,
        gSeq (L.φ n) x⟫_ℝ ∂volume) +
      (∫ x in Ω, bSeq n x * η x *
        ⟪renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x, gSeq (L.φ n) x⟫_ℝ ∂volume) +
      (∫ x in Ω, bSeq n x * dSeq n x * ⟪gradient η x, gSeq (L.φ n) x⟫_ℝ ∂volume) := by
    have hi1 := integrable_inner_of_memLp hp1 hsm1_lp (hgSeq_lp n)
    have hi2 : Integrable (fun x ↦ bSeq n x * η x *
        ⟪renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x, gSeq (L.φ n) x⟫_ℝ)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp1 (hsm_lp_all n (hgn_lp.sub hgkLim_lp)) (hgSeq_lp n)).congr
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply, inner_smul_left, RCLike.conj_to_real])
    have hi3 : Integrable (fun x ↦ bSeq n x * dSeq n x *
        ⟪gradient η x, gSeq (L.φ n) x⟫_ℝ) (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp1 (hV_lp_all n) (hgSeq_lp n)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_left, RCLike.conj_to_real])
    have hi12 : Integrable (fun x ↦
        ⟪(bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x,
          gSeq (L.φ n) x⟫_ℝ +
        bSeq n x * η x *
          ⟪renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x, gSeq (L.φ n) x⟫_ℝ)
        (volume.restrict Ω) := hi1.add hi2
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    dsimp only [gradPhi]
    simp only [indicator_of_mem hxΩ, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have h4a_le : ∫ x in Ω, ⟪(bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x,
      gSeq (L.φ n) x⟫_ℝ ∂volume ≤
      2 * k * ((∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) +
        (∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume)) +
      4 * k * (C_st / M) * (∫ x in Ω, ‖gSeq (L.φ n) x‖ ^ q ∂volume) := by
    have hPN : Integrable (fun x ↦
        deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p +
        (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p) (volume.restrict Ω) :=
      hP_int.add hN_int
    have hPN_c : Integrable (fun x ↦ 2 * k *
        (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p +
        (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
          ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p)) (volume.restrict Ω) :=
      hPN.const_mul (2 * k)
    have hgq_c : Integrable (fun x ↦ 4 * k * (C_st / M) * ‖gSeq (L.φ n) x‖ ^ q)
        (volume.restrict Ω) :=
      hgq_int.const_mul (4 * k * (C_st / M))
    rw [← integral_add hP_int hN_int, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hPN_c hgq_c]
    refine integral_mono (integrable_inner_of_memLp hp1 hsm1_lp (hgSeq_lp n))
      (hPN_c.add hgq_c) fun x ↦ ?_
    have hy := Real.young_inequality_of_nonneg
      (norm_nonneg (renormGradTrunc (huSeq (L.φ n)) (2 * M) x))
      (norm_nonneg (gSeq (L.φ n) x)) hpq
    have hy2 : ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ * ‖gSeq (L.φ n) x‖ ≤
        ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p + ‖gSeq (L.φ n) x‖ ^ q := by
      have h1 := div_le_self
        (Real.rpow_nonneg (norm_nonneg (renormGradTrunc (huSeq (L.φ n)) (2 * M) x)) p) hp1.le
      have h2 := div_le_self (Real.rpow_nonneg (norm_nonneg (gSeq (L.φ n) x)) q) hq1.le
      linarith
    have hcoeff1 : |bdSeq n x * φSeq n x| ≤
        2 * k * (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) +
          (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)))) * η x := by
      dsimp only [φSeq]
      rw [abs_mul, abs_mul, abs_of_nonneg (hη_rng x).1]
      calc |bdSeq n x| * (|dSeq n x| * η x)
          ≤ (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) +
              (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)))) *
              ((2 * k) * η x) :=
            mul_le_mul (hbd_le _) (mul_le_mul_of_nonneg_right (hd_b n x) (hη_rng x).1)
              (mul_nonneg (abs_nonneg _) (hη_rng x).1)
              (add_nonneg (hCst_b hM_pos _).1
                (by rw [hrN_der, neg_neg]; exact (hCst_b hM_pos _).1))
        _ = 2 * k * (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) +
              (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)))) * η x := by ring
    have hcoeff2 : |bdSeq n x * φSeq n x| ≤ 4 * k * (C_st / M) := by
      calc |bdSeq n x * φSeq n x|
          ≤ 2 * k * (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) +
              (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)))) * η x := hcoeff1
        _ ≤ 2 * k * (2 * (C_st / M)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hbd_top _) (by positivity))
              (hη_rng x).2 (hη_rng x).1 (by positivity)
        _ = 4 * k * (C_st / M) := by ring
    calc ⟪(bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x, gSeq (L.φ n) x⟫_ℝ
        ≤ |⟪(bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x,
            gSeq (L.φ n) x⟫_ℝ| := le_abs_self _
      _ = |bdSeq n x * φSeq n x| *
            |⟪renormGradTrunc (huSeq (L.φ n)) (2 * M) x, gSeq (L.φ n) x⟫_ℝ| := by
          rw [inner_smul_left, RCLike.conj_to_real, abs_mul]
      _ ≤ |bdSeq n x * φSeq n x| *
            (‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ * ‖gSeq (L.φ n) x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |bdSeq n x * φSeq n x| *
            (‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p + ‖gSeq (L.φ n) x‖ ^ q) :=
          mul_le_mul_of_nonneg_left hy2 (abs_nonneg _)
      _ ≤ 2 * k * (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) * η x *
            ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p +
          (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) * η x *
            ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p) +
          4 * k * (C_st / M) * ‖gSeq (L.φ n) x‖ ^ q := by
          have h1 := mul_le_mul_of_nonneg_right hcoeff1
            (Real.rpow_nonneg (norm_nonneg (renormGradTrunc (huSeq (L.φ n)) (2 * M) x)) p)
          have h2 := mul_le_mul_of_nonneg_right hcoeff2
            (Real.rpow_nonneg (norm_nonneg (gSeq (L.φ n) x)) q)
          linarith
  have hη_lim_le : ∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume ≤
      ∫ x in Ω, ‖L.gradTruncLim k x‖ ^ p ∂volume := by
    have hnormk := integrable_norm_rpow_of_memLp hp0 hgkLim_lp
    refine integral_mono
      (hnormk.mono (hη_cd.continuous.aestronglyMeasurable.mul hnormk.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_rng x).1,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hη_rng x).2))
      hnormk fun x ↦ mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hη_rng x).2
  have hg_err : 4 * k * (C_st / M) * (∫ x in Ω, ‖gSeq (L.φ n) x‖ ^ q ∂volume) ≤ δ₀ :=
    (mul_le_mul_of_nonneg_left hn_gq (by positivity)).trans hM_g_le
  have hMT_sum : 4 * k * ((∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) *
      η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) +
      (∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) *
        η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume)) ≤
      8 * k * ((∫ x in Ω, η x ∂μsPos) + (∫ x in Ω, η x ∂μsNeg)) + 8 * k * δ₀ := by
    have hsum : (∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) *
        η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) +
        (∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) *
          η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) ≤
        2 * ((∫ x in Ω, η x ∂μsPos) + (∫ x in Ω, η x ∂μsNeg)) + 2 * δ₀ := by linarith
    calc 4 * k * ((∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x)) *
            η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) +
            (∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq (L.φ n) x))) *
              η x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume))
        ≤ 4 * k * (2 * ((∫ x in Ω, η x ∂μsPos) + (∫ x in Ω, η x ∂μsNeg)) + 2 * δ₀) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 8 * k * ((∫ x in Ω, η x ∂μsPos) + (∫ x in Ω, η x ∂μsNeg)) + 8 * k * δ₀ := by ring
  have hδ₀_eq : (8 * k + 2) * δ₀ = ε := by
    dsimp only [δ₀]
    have hpos : (0 : ℝ) < 8 * k + 2 := by positivity
    field_simp
  change (∫ x in Ω, bSeq n x *
      ⟪pLaplaceVec p (renormGradTrunc (huSeq (L.φ n)) (2 * M) x), gradPhi x⟫_ℝ ∂volume) +
    (∫ x in Ω, bdSeq n x * φSeq n x * ‖renormGradTrunc (huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume) =
    (∫ x in Ω, fSeq (L.φ n) x * (bSeq n x * φSeq n x) ∂volume) +
    (∫ x in Ω, ⟪(bdSeq n x * φSeq n x) • renormGradTrunc (huSeq (L.φ n)) (2 * M) x +
      bSeq n x • gradPhi x, gSeq (L.φ n) x⟫_ℝ ∂volume) at hcomp
  rw [hL1_split, hRg_split] at hcomp
  linarith

end AwayFromSingularSupport

end PaperLib.Analysis.NonlinearPotentialPDE

end
