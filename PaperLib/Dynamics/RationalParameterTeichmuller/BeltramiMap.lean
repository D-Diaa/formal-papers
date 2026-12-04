/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.RationalParameterTeichmuller.BeurlingBeltrami
public import PaperLib.Dynamics.RationalParameterTeichmuller.SmoothBeltrami
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Measurable Compact-Support Beltrami Homeomorphisms

This file extends the smooth compact-support Beltrami solver of `SmoothBeltrami.lean` to
arbitrary measurable compactly supported Beltrami coefficients `μ` with `‖μ‖ ≤ k < 1`:

1. `exists_smooth_ae_approx_beltrami`: smooth compactly supported mollifications preserving the
   pointwise bound `‖μ_n z‖ ≤ k` everywhere and converging almost everywhere to `μ`.
2. `compactBeltramiMap_congr_ae_and_radius`: independence of `compactBeltramiMap` from the
   a.e. representative of `μ` and the enclosing support radius `R`.
3. `exists_uniform_compactBeltrami_homeo` and `compactBeltramiHomeo`: every measurable
   compactly supported `μ` with `k * ‖B_p‖ < 1` induces a homeomorphism `ℂ ≃ₜ ℂ` equal to
   `compactBeltramiMap`, together with uniform inverse displacement and inverse Morrey Hölder
   bounds depending only on `p, k, R`.
4. `tendstoUniformly_compactBeltramiHomeo_symm_of_ae_tendsto`: uniform convergence of both
   forward and inverse compact-support Beltrami homeomorphisms under a.e. convergence of `μ_n`.
5. `contDiffOn_compactBeltramiHomeo_of_contDiffOn`: local `C¹` regularity, Beltrami equation,
   and positive Jacobian on any open set `U ⊆ ℂ` where `μ` is smooth.
-/

public section

open Complex MeasureTheory Filter Metric Topology TauCeti
open scoped ENNReal NNReal ComplexConjugate ContDiff Convolution

namespace Dynamics

section MeasurableBeltrami

/-! ### 1. Smooth Pointwise-Bounded A.E. Approximation and Radius Independence -/

/-- Any measurable compactly supported Beltrami coefficient `μ` with `‖μ‖ ≤ k` a.e. and
`support μ ⊆ closedBall 0 R` admits a sequence of globally smooth functions `μn n` satisfying
`‖μn n z‖ ≤ k` pointwise everywhere, `support (μn n) ⊆ closedBall 0 (R + 1)`, and
`μn n z → μ z` almost everywhere. -/
theorem exists_smooth_ae_approx_beltrami {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R) :
    ∃ μn : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (μn n)) ∧
      (∀ n z, ‖μn n z‖ ≤ k) ∧
      (∀ n, Function.support (μn n) ⊆ closedBall (0 : ℂ) (R + 1)) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) := by
  classical
  -- Replace `μ` by an a.e.-equal representative bounded pointwise everywhere by `k`.
  set μ' : ℂ → ℂ := fun z ↦ if ‖μ z‖ ≤ k then μ z else 0
  have hμ'_ae : μ' =ᵐ[volume] μ := by
    filter_upwards [hμb] with z hz
    simp [μ', hz]
  have hμ'_b : ∀ z, ‖μ' z‖ ≤ k := fun z ↦ by
    dsimp only [μ']
    split_ifs with h
    · exact h
    · simpa using hk0
  have hμ'_supp : Function.support μ' ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    rw [Function.mem_support] at hz
    apply hsupp
    rw [Function.mem_support]
    intro h0
    exact hz (by simp [μ', h0])
  have hμ'_m : AEStronglyMeasurable μ' volume := hμm.congr hμ'_ae.symm
  have hμ'_mem : MemLp μ' 2 volume :=
    memLp_of_support_subset_closedBall hμ'_m (ae_of_all _ hμ'_b) hμ'_supp
  have hμ'_loc : LocallyIntegrable μ' volume := hμ'_mem.locallyIntegrable one_le_two
  -- Define shrinking smooth bump functions centered at `0`.
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(2 * ((n : ℝ) + 2))⁻¹, ((n : ℝ) + 2)⁻¹, by positivity, by
      have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h2 : (n : ℝ) + 2 < 2 * ((n : ℝ) + 2) := by linarith
      exact inv_strictAnti₀ h1 h2⟩
  set g : ℕ → ℂ → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] μ'
  have hg_sm : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed hμ'_loc
  have hg_b : ∀ n z, ‖g n z‖ ≤ k := by
    intro n z
    change ‖∫ t, ((φ n).normed volume t) • μ' (z - t) ∂volume‖ ≤ k
    have hle : ‖∫ t, ((φ n).normed volume t) • μ' (z - t) ∂volume‖ ≤
        ∫ t, (φ n).normed volume t * k ∂volume := by
      refine norm_integral_le_of_norm_le ((φ n).integrable_normed.mul_const k)
        (ae_of_all _ fun t ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hμ'_b (z - t)) ((φ n).nonneg_normed t)
    calc ‖∫ t, ((φ n).normed volume t) • μ' (z - t) ∂volume‖
        ≤ ∫ t, (φ n).normed volume t * k ∂volume := hle
      _ = (∫ t, (φ n).normed volume t ∂volume) * k := integral_mul_const k _
      _ = k := by rw [(φ n).integral_normed, one_mul]
  have hg_supp : ∀ n, Function.support (g n) ⊆ closedBall (0 : ℂ) (R + 1) := by
    intro n x hx
    have hsub := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
    rcases Set.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
    rw [(φ n).support_normed_eq, mem_ball_zero_iff] at ha
    have ha1 : ‖a‖ ≤ 1 := by
      have hr : (φ n).rOut ≤ 1 := by
        change ((n : ℝ) + 2)⁻¹ ≤ 1
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ha.le.trans hr
    have hbR : ‖b‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hμ'_supp hb
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le a b).trans (by linarith)
  have hφ_lim : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hLp_lim : Tendsto (fun n ↦ eLpNorm (g n - μ') 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hφ_lim hμ'_mem
  have hmeas : TendstoInMeasure volume g atTop μ' :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hLp_lim
  obtain ⟨ns, _, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨fun i ↦ g (ns i), fun i ↦ hg_sm (ns i), fun i z ↦ hg_b (ns i) z,
    fun i ↦ hg_supp (ns i), ?_⟩
  filter_upwards [hns_ae, hμ'_ae] with z hz1 hz2
  rwa [← hz2]

/-- Uniqueness of the `L^p` Beltrami fixed point `u = ν * (1 + B_p u)`. -/
theorem beltramiSourceLp_unique {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {k R : ℝ} (hk0 : 0 ≤ k) {ν : ℂ → ℂ}
    (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (hsupp : Function.support ν ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) (u : Lp ℂ p volume)
    (hu : (u : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ ν z * (1 + beurlingLp (F := ℂ) p hp1 hptop u z)) :
    u = thBeltramiSrcLp₁ hp1 hptop hk0 hνm hνb hsupp hcontr := by
  set B := beurlingLp (F := ℂ) p hp1 hptop
  set h := thBeltramiSrcLp₁ hp1 hptop hk0 hνm hνb hsupp hcontr
  have hdiff : u - h = mulBeltramiLp hνm hνb (B (u - h)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub u h, hu,
      beltramiSourceLp_ae_eq hp1 hptop hk0 hνm hνb hsupp hcontr,
      coeFn_mulBeltramiLp hνm hνb (B (u - h)), Lp.coeFn_sub (B u) (B h)] with
      z h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, map_sub, h5, Pi.sub_apply]; ring
  have hnorm : ‖u - h‖ ≤ k * ‖B‖ * ‖u - h‖ := by
    calc ‖u - h‖ = ‖mulBeltramiLp hνm hνb (B (u - h))‖ := by conv_lhs => rw [hdiff]
      _ ≤ k * ‖B (u - h)‖ := norm_mulBeltramiLp_le hk0 hνm hνb _
      _ ≤ k * (‖B‖ * ‖u - h‖) := by gcongr; exact B.le_opNorm _
      _ = k * ‖B‖ * ‖u - h‖ := by ring
  have h0 : ‖u - h‖ = 0 := by nlinarith [norm_nonneg (u - h)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- `compactBeltramiMap` depends only on the a.e. equivalence class of `μ` and is independent of
the enclosing support radius `R` (and bound `k`). -/
theorem compactBeltramiMap_congr_ae_and_radius {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {k₁ k₂ R₁ R₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {μ₁ μ₂ : ℂ → ℂ} (hμ₁m : AEStronglyMeasurable μ₁ volume)
    (hμ₁b : ∀ᵐ z ∂volume, ‖μ₁ z‖ ≤ k₁) (hsupp₁ : Function.support μ₁ ⊆ closedBall (0 : ℂ) R₁)
    (hcontr₁ : k₁ * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1)
    (hμ₂m : AEStronglyMeasurable μ₂ volume) (hμ₂b : ∀ᵐ z ∂volume, ‖μ₂ z‖ ≤ k₂)
    (hsupp₂ : Function.support μ₂ ⊆ closedBall (0 : ℂ) R₂)
    (hcontr₂ : k₂ * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1)
    (hae : μ₁ =ᵐ[volume] μ₂) :
    compactBeltramiMap hp1 hptop hk₁ hμ₁m hμ₁b hsupp₁ hcontr₁ =
      compactBeltramiMap hp1 hptop hk₂ hμ₂m hμ₂b hsupp₂ hcontr₂ := by
  set h₁ := thBeltramiSrcLp₁ hp1 hptop hk₁ hμ₁m hμ₁b hsupp₁ hcontr₁
  set h₂ := thBeltramiSrcLp₁ hp1 hptop hk₂ hμ₂m hμ₂b hsupp₂ hcontr₂
  have h12 : h₁ = h₂ := by
    refine beltramiSourceLp_unique hp1 hptop hk₂ hμ₂m hμ₂b hsupp₂ hcontr₂ h₁ ?_
    filter_upwards [beltramiSourceLp_ae_eq hp1 hptop hk₁ hμ₁m hμ₁b hsupp₁ hcontr₁, hae]
      with z hz1 hz2
    rw [hz1, hz2]
  have hfun_ae : beltramiSourceFun hp1 hptop hk₁ hμ₁m hμ₁b hsupp₁ hcontr₁ =ᵐ[volume]
      beltramiSourceFun hp1 hptop hk₂ hμ₂m hμ₂b hsupp₂ hcontr₂ := by
    filter_upwards [beltramiSourceFun_ae_eq hp1 hptop hk₁ hμ₁m hμ₁b hsupp₁ hcontr₁,
      beltramiSourceFun_ae_eq hp1 hptop hk₂ hμ₂m hμ₂b hsupp₂ hcontr₂] with z hz1 hz2
    rw [hz1, hz2]
    change (h₁ : ℂ → ℂ) z = (h₂ : ℂ → ℂ) z
    rw [h12]
  ext w
  change w + cauchyTransform (beltramiSourceFun hp1 hptop hk₁ hμ₁m hμ₁b hsupp₁ hcontr₁) w =
    w + cauchyTransform (beltramiSourceFun hp1 hptop hk₂ hμ₂m hμ₂b hsupp₂ hcontr₂) w
  congr 1
  rw [cauchyTransform_apply, cauchyTransform_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfun_ae] with z hz
  rw [hz]

/-! ### 2. Measurable Compact-Support Beltrami Homeomorphism and Uniform Inverse Bounds -/

/-- Uniform existence of a planar homeomorphism realizing `compactBeltramiMap` for any measurable
compactly supported Beltrami coefficient `μ` with `‖μ‖ ≤ k < 1` a.e. and `k * ‖B_p‖ < 1`,
together with uniform inverse displacement and inverse Morrey Hölder bounds depending only on
`p, k, R`. -/
theorem exists_uniform_compactBeltrami_homeo {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1)
    (R : ℝ) :
    ∃ (M_inv : ℝ) (C_inv : ℝ≥0), 0 ≤ M_inv ∧
      ∀ {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume)
        (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
        (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R),
        ∃ e : ℂ ≃ₜ ℂ,
          (∀ z, e z = compactBeltramiMap (p := (p : ℝ≥0∞))
            (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
            hk0 hμm hμb hsupp hcontr z) ∧
          (∀ w, ‖e.symm w - w‖ ≤ M_inv) ∧
          HolderWith C_inv (1 - 2 / p) (fun w ↦ e.symm w - w) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  obtain ⟨M_inv, C_inv, hMinv0, hsm⟩ :=
    exists_uniform_smooth_compactBeltrami_homeo (R := R + 1) hp2 hk0 hk1 hcontr
  refine ⟨M_inv, C_inv, hMinv0, fun {μ} hμm hμb hsupp ↦ ?_⟩
  set f := compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμb hsupp hcontr
  have hsupp1 : Function.support μ ⊆ closedBall (0 : ℂ) (R + 1) :=
    hsupp.trans (closedBall_subset_closedBall (by linarith))
  have hf_eq1 : compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμb hsupp1 hcontr = f :=
    compactBeltramiMap_congr_ae_and_radius hp1 hptop hk0 hk0 hμm hμb hsupp1 hcontr
      hμm hμb hsupp hcontr EventuallyEq.rfl
  obtain ⟨μn, hμn_sm, hμn_b, hμn_supp, hμn_ae⟩ :=
    exists_smooth_ae_approx_beltrami hk0 hμm hμb hsupp
  choose en hen_eq _ hen_disp hen_hol using
    fun n ↦ hsm (hμn_sm n) (hμn_b n) (hμn_supp n)
  have hfn_unif : TendstoUniformly (fun n ↦ ⇑(en n)) f atTop := by
    have h1 := tendstoUniformly_compactBeltramiMap_of_ae_tendsto hp2 hk0 hcontr
      (fun n ↦ (hμn_sm n).continuous.aestronglyMeasurable)
      (fun n ↦ ae_of_all _ (hμn_b n)) hμn_supp hμm hμb hsupp1 hμn_ae
    rw [hf_eq1, Metric.tendstoUniformly_iff] at h1
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h1 ε hε] with n hn z
    simpa only [hen_eq n z] using hn z
  -- Real Hölder exponent `α = 1 - 2 / p > 0`.
  set α : ℝ≥0 := 1 - 2 / p
  have hα_pos : (0 : ℝ) < (α : ℝ) := by
    exact_mod_cast (tsub_pos_iff_lt.mpr ((div_lt_one (zero_lt_two.trans hp2)).mpr hp2))
  -- Real-valued inverse Lipschitz + Hölder bound for each smooth inverse `(en n).symm`.
  have hinv_est : ∀ (n : ℕ) (u v : ℂ),
      dist ((en n).symm u) ((en n).symm v) ≤
        dist u v + (C_inv : ℝ) * dist u v ^ (α : ℝ) := by
    intro n u v
    have htri : dist ((en n).symm u) ((en n).symm v) ≤
        dist u v + dist ((en n).symm u - u) ((en n).symm v - v) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      calc ‖(en n).symm u - (en n).symm v‖
          = ‖(u - v) + (((en n).symm u - u) - ((en n).symm v - v))‖ := by congr 1; ring
        _ ≤ ‖u - v‖ + ‖((en n).symm u - u) - ((en n).symm v - v)‖ := norm_add_le _ _
    have hhol_real : dist ((en n).symm u - u) ((en n).symm v - v) ≤
        (C_inv : ℝ) * dist u v ^ (α : ℝ) := by
      have hed := hen_hol n u v
      rw [edist_dist, edist_dist] at hed
      have hrhs : (C_inv : ℝ≥0∞) * (ENNReal.ofReal (dist u v)) ^ (α : ℝ) =
          ENNReal.ofReal ((C_inv : ℝ) * dist u v ^ (α : ℝ)) := by
        rw [ENNReal.ofReal_mul C_inv.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα_pos.le]
      rw [hrhs] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    linarith
  -- Uniform Cauchy property of the inverse homeomorphisms `(en n).symm`.
  have hinv_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ w : ℂ,
      dist ((en n).symm w) ((en m).symm w) < ε := by
    intro ε hε
    have hcont0 : ContinuousAt (fun t : ℝ ↦ t + (C_inv : ℝ) * t ^ (α : ℝ)) 0 :=
      continuousAt_id.add (continuousAt_const.mul
        ((Real.continuous_rpow_const hα_pos.le).continuousAt))
    have hval0 : (0 : ℝ) + (C_inv : ℝ) * (0 : ℝ) ^ (α : ℝ) = 0 := by
      rw [Real.zero_rpow hα_pos.ne']; ring
    have hnhds : Set.Iio ε ∈ 𝓝 ((0 : ℝ) + (C_inv : ℝ) * (0 : ℝ) ^ (α : ℝ)) := by
      rw [hval0]; exact Iio_mem_nhds hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hcont0.preimage_mem_nhds hnhds)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hfn_unif) (δ / 2)
      (half_pos hδpos))
    refine ⟨N, fun m hm n hn w ↦ ?_⟩
    set z := (en m).symm w
    have hfmz : en m z = w := (en m).apply_symm_apply w
    have hstep : dist ((en n).symm w) ((en m).symm w) =
        dist ((en n).symm (en m z)) ((en n).symm (en n z)) := by
      rw [hfmz, (en n).symm_apply_apply]
    rw [hstep]
    have hdist_lt : dist (en m z) (en n z) < δ := by
      calc dist (en m z) (en n z)
          ≤ dist (en m z) (f z) + dist (f z) (en n z) := dist_triangle _ _ _
        _ = dist (f z) (en m z) + dist (f z) (en n z) := by rw [dist_comm (en m z) (f z)]
        _ < δ / 2 + δ / 2 := add_lt_add (hN m hm z) (hN n hn z)
        _ = δ := add_halves δ
    have hmem_ball : dist (en m z) (en n z) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hdist_lt
    exact (hinv_est n (en m z) (en n z)).trans_lt (hδ hmem_ball)
  -- Extract the pointwise (hence uniform) limit `g : ℂ → ℂ` of `(en n).symm`.
  have hpoint_lim : ∀ w : ℂ, ∃ y : ℂ, Tendsto (fun n ↦ (en n).symm w) atTop (𝓝 y) := by
    intro w
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hinv_cauchy ε hε
    exact ⟨N, fun n hn m hm ↦ hN m hm n hn w⟩
  choose g hg_lim using hpoint_lim
  have hg_unif : TendstoUniformly (fun n ↦ ⇑(en n).symm) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hinv_cauchy (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨N, fun n hn w ↦ ?_⟩
    have hle : dist ((en n).symm w) (g w) ≤ ε / 2 := by
      have hdist_lim : Tendsto (fun m ↦ dist ((en n).symm w) ((en m).symm w)) atTop
          (𝓝 (dist ((en n).symm w) (g w))) :=
        tendsto_const_nhds.dist (hg_lim w)
      refine le_of_tendsto hdist_lim ?_
      rw [eventually_atTop]
      exact ⟨N, fun m hm ↦ (hN m hm n hn w).le⟩
    rw [dist_comm]
    linarith
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro w₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hg_unif) (ε / 3)
      (by linarith))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
      ((en N).symm.continuous.continuousAt (x := w₀)) (ε / 3) (by linarith)
    refine ⟨δ, hδpos, fun w hw ↦ ?_⟩
    calc dist (g w) (g w₀)
        ≤ dist (g w) ((en N).symm w) + dist ((en N).symm w) (g w₀) := dist_triangle _ _ _
      _ ≤ dist (g w) ((en N).symm w) +
            (dist ((en N).symm w) ((en N).symm w₀) + dist ((en N).symm w₀) (g w₀)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          have h1 := hN N le_rfl w
          have h2 := hδ hw
          have h3 := hN N le_rfl w₀
          rw [dist_comm] at h3
          linarith
      _ = ε := by ring
  have hf_cont : Continuous f := continuous_compactBeltramiMap hp2 hk0 hμm hμb hsupp hcontr
  -- Verify `f (g w) = w` and `g (f z) = z`.
  have hfg : ∀ w, f (g w) = w := by
    intro w
    have h1 : Tendsto (fun n ↦ f ((en n).symm w)) atTop (𝓝 (f (g w))) :=
      (hf_cont.tendsto (g w)).comp (hg_lim w)
    have h2 : Tendsto (fun n ↦ f ((en n).symm w)) atTop (𝓝 w) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformly_iff.mp hfn_unif) ε hε] with n hn
      have := hn ((en n).symm w)
      rwa [(en n).apply_symm_apply w] at this
    exact tendsto_nhds_unique h1 h2
  have hgf : ∀ z, g (f z) = z := by
    intro z
    have h1 : Tendsto (fun n ↦ g (en n z)) atTop (𝓝 (g (f z))) :=
      (hg_cont.tendsto (f z)).comp (hfn_unif.tendsto_at z)
    have h2 : Tendsto (fun n ↦ g (en n z)) atTop (𝓝 z) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformly_iff.mp hg_unif) ε hε] with n hn
      have := hn (en n z)
      rwa [(en n).symm_apply_apply z] at this
    exact tendsto_nhds_unique h1 h2
  -- Inherit the uniform displacement and Morrey Hölder bounds.
  have hg_disp : ∀ w, ‖g w - w‖ ≤ M_inv := by
    intro w
    have hlim : Tendsto (fun n ↦ ‖(en n).symm w - w‖) atTop (𝓝 ‖g w - w‖) :=
      ((hg_lim w).sub tendsto_const_nhds).norm
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hen_disp n w)
  have hg_hol : HolderWith C_inv (1 - 2 / p) (fun w ↦ g w - w) := by
    intro x y
    have hlim : Tendsto (fun n ↦ edist ((en n).symm x - x) ((en n).symm y - y)) atTop
        (𝓝 (edist (g x - x) (g y - y))) :=
      ((hg_lim x).sub tendsto_const_nhds).edist ((hg_lim y).sub tendsto_const_nhds)
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hen_hol n x y)
  exact ⟨⟨⟨f, g, hgf, hfg⟩, hf_cont, hg_cont⟩, fun _ ↦ rfl, hg_disp, hg_hol⟩

/-- Canonical planar homeomorphism `ℂ ≃ₜ ℂ` realizing `compactBeltramiMap` for measurable
compactly supported `μ` with `‖μ‖ ≤ k < 1` a.e. and `k * ‖B_p‖ < 1`. -/
noncomputable def compactBeltramiHomeo {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    ℂ ≃ₜ ℂ :=
  Classical.choose <|
    (Classical.choose_spec (Classical.choose_spec
      (exists_uniform_compactBeltrami_homeo hp2 hk0 hk1 hcontr R))).2 hμm hμb hsupp

/-- `compactBeltramiHomeo` agrees pointwise with `compactBeltramiMap`. -/
theorem compactBeltramiHomeo_apply {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) (z : ℂ) :
    compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hsupp hcontr z =
      compactBeltramiMap (p := (p : ℝ≥0∞))
        (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
        hk0 hμm hμb hsupp hcontr z :=
  (Classical.choose_spec <|
    (Classical.choose_spec (Classical.choose_spec
      (exists_uniform_compactBeltrami_homeo hp2 hk0 hk1 hcontr R))).2 hμm hμb hsupp).1 z

/-- The inverse of `compactBeltramiHomeo` has `w ↦ e.symm w - w` uniformly Hölder continuous
with exponent `1 - 2 / p`. -/
theorem exists_holderWith_compactBeltramiHomeo_symm {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    ∃ C_inv : ℝ≥0, HolderWith C_inv (1 - 2 / p)
      (fun w ↦ (compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hsupp hcontr).symm w - w) :=
  ⟨Classical.choose (Classical.choose_spec
      (exists_uniform_compactBeltrami_homeo hp2 hk0 hk1 hcontr R)),
    (Classical.choose_spec <|
      (Classical.choose_spec (Classical.choose_spec
        (exists_uniform_compactBeltrami_homeo hp2 hk0 hk1 hcontr R))).2 hμm hμb hsupp).2.2⟩

/-- **Global uniform convergence of inverse compact-support Beltrami homeomorphisms** under
a.e. convergence of uniformly bounded, uniformly compactly supported Beltrami coefficients. -/
theorem tendstoUniformly_compactBeltramiHomeo_symm_of_ae_tendsto {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1)
    {μn : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    (hμnm : ∀ n, AEStronglyMeasurable (μn n) volume)
    (hμnb : ∀ n, ∀ᵐ z ∂volume, ‖μn n z‖ ≤ k)
    (hμns : ∀ n, Function.support (μn n) ⊆ closedBall (0 : ℂ) R)
    (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hμs : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) :
    TendstoUniformly
      (fun n ↦ ⇑(compactBeltramiHomeo hp2 hk0 hk1 (hμnm n) (hμnb n) (hμns n) hcontr).symm)
      (⇑(compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hμs hcontr).symm) atTop := by
  set en := fun n ↦ compactBeltramiHomeo hp2 hk0 hk1 (hμnm n) (hμnb n) (hμns n) hcontr
  set e := compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hμs hcontr
  have hfwd : TendstoUniformly (fun n ↦ ⇑(en n)) (⇑e) atTop := by
    have h1 := tendstoUniformly_compactBeltramiMap_of_ae_tendsto hp2 hk0 hcontr
      hμnm hμnb hμns hμm hμb hμs hae
    rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with n hn z
    simpa only [en, e, compactBeltramiHomeo_apply] using hn z
  obtain ⟨C_inv, hhol⟩ := exists_holderWith_compactBeltramiHomeo_symm hp2 hk0 hk1 hμm hμb hμs hcontr
  set α : ℝ≥0 := 1 - 2 / p
  have hα_pos : (0 : ℝ) < (α : ℝ) := by
    exact_mod_cast (tsub_pos_iff_lt.mpr ((div_lt_one (zero_lt_two.trans hp2)).mpr hp2))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hcont0 : ContinuousAt (fun t : ℝ ↦ t + (C_inv : ℝ) * t ^ (α : ℝ)) 0 :=
    continuousAt_id.add (continuousAt_const.mul
      ((Real.continuous_rpow_const hα_pos.le).continuousAt))
  have hval0 : (0 : ℝ) + (C_inv : ℝ) * (0 : ℝ) ^ (α : ℝ) = 0 := by
    rw [Real.zero_rpow hα_pos.ne']; ring
  have hnhds : Set.Iio ε ∈ 𝓝 ((0 : ℝ) + (C_inv : ℝ) * (0 : ℝ) ^ (α : ℝ)) := by
    rw [hval0]; exact Iio_mem_nhds hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hcont0.preimage_mem_nhds hnhds)
  filter_upwards [(Metric.tendstoUniformly_iff.mp hfwd) δ hδpos] with n hn w
  set z := (en n).symm w
  have hrew : dist (e.symm w) ((en n).symm w) = dist (e.symm (en n z)) (e.symm (e z)) := by
    rw [(en n).apply_symm_apply w, e.symm_apply_apply z]
  rw [hrew]
  have htri : dist (e.symm (en n z)) (e.symm (e z)) ≤
      dist (en n z) (e z) + dist (e.symm (en n z) - en n z) (e.symm (e z) - e z) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    calc ‖e.symm (en n z) - e.symm (e z)‖
        = ‖(en n z - e z) + ((e.symm (en n z) - en n z) - (e.symm (e z) - e z))‖ := by
          congr 1; ring
      _ ≤ ‖en n z - e z‖ + ‖(e.symm (en n z) - en n z) - (e.symm (e z) - e z)‖ :=
          norm_add_le _ _
  have hhol_real : dist (e.symm (en n z) - en n z) (e.symm (e z) - e z) ≤
      (C_inv : ℝ) * dist (en n z) (e z) ^ (α : ℝ) := by
    have hed := hhol (en n z) (e z)
    rw [edist_dist, edist_dist] at hed
    have hrhs : (C_inv : ℝ≥0∞) * (ENNReal.ofReal (dist (en n z) (e z))) ^ (α : ℝ) =
        ENNReal.ofReal ((C_inv : ℝ) * dist (en n z) (e z) ^ (α : ℝ)) := by
      rw [ENNReal.ofReal_mul C_inv.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα_pos.le]
    rw [hrhs] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have hdist_lt : dist (en n z) (e z) < δ := by
    rw [dist_comm]; exact hn z
  have hmem_ball : dist (en n z) (e z) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hdist_lt
  exact (htri.trans (by linarith)).trans_lt (hδ hmem_ball)

/-! ### 3. Local `C¹` Regularity on Open Sets Where `μ` Is Smooth -/

/-- If `f₁, f₂ : ℂ ≃ₜ ℂ` are `ℝ`-differentiable at `z = f₂.symm w` (with `f₂.symm` differentiable
at `w`), `∂f₂(z) ≠ 0`, and both solve the same Beltrami equation with coefficient `μ₀` at `z`,
then `f₁ ∘ f₂.symm` is `ℂ`-differentiable at `w`. -/
private theorem differentiableAt_comp_symm_of_eq_beltrami {f₁ f₂ : ℂ ≃ₜ ℂ} {w μ₀ : ℂ}
    (hf₁ : DifferentiableAt ℝ f₁ (f₂.symm w)) (hf₂ : DifferentiableAt ℝ f₂ (f₂.symm w))
    (hf₂s : DifferentiableAt ℝ f₂.symm w)
    (hd₂ : wirtingerDeriv f₂ (f₂.symm w) 1 ≠ 0)
    (hb₁ : conjWirtingerDeriv f₁ (f₂.symm w) 1 = μ₀ * wirtingerDeriv f₁ (f₂.symm w) 1)
    (hb₂ : conjWirtingerDeriv f₂ (f₂.symm w) 1 = μ₀ * wirtingerDeriv f₂ (f₂.symm w) 1) :
    DifferentiableAt ℂ (f₁ ∘ f₂.symm) w := by
  set z := f₂.symm w
  set a₁ := wirtingerDeriv f₁ z 1
  set a₂ := wirtingerDeriv f₂ z 1
  set as := wirtingerDeriv f₂.symm w 1
  set bs := conjWirtingerDeriv f₂.symm w 1
  have hcomp_id : (fderiv ℝ f₂ z).comp (fderiv ℝ f₂.symm w) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := (hf₂.hasFDerivAt.comp w hf₂s.hasFDerivAt).fderiv
    change fderiv ℝ (⇑f₂ ∘ ⇑f₂.symm) w = (fderiv ℝ f₂ z).comp (fderiv ℝ f₂.symm w) at h1
    rw [show (⇑f₂ ∘ ⇑f₂.symm) = id from funext f₂.apply_symm_apply, fderiv_id] at h1
    exact h1.symm
  rw [← wirtingerCLM_fderiv f₂ z, ← wirtingerCLM_fderiv f₂.symm w, hb₂, wirtingerCLM_comp,
    show ContinuousLinearMap.id ℝ ℂ = wirtingerCLM 1 0 from by ext v; simp [wirtingerCLM_apply]]
    at hcomp_id
  have hconj0 : a₂ * bs + μ₀ * a₂ * conj as = 0 := by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ • (L 1 + I • L I)) hcomp_id
    rw [wirtingerCLM_conj_eq, wirtingerCLM_conj_eq] at h1
    exact h1
  have hbs : bs = -(μ₀ * conj as) := by
    have hfac : a₂ * (bs + μ₀ * conj as) = 0 := by linear_combination hconj0
    have hzero := (mul_eq_zero.mp hfac).resolve_left hd₂
    linear_combination hzero
  have hfd : HasFDerivAt (f₁ ∘ f₂.symm)
      (wirtingerCLM (a₁ * as + μ₀ * a₁ * conj bs) 0) w := by
    have h1 := hf₁.hasFDerivAt.comp w hf₂s.hasFDerivAt
    have hclm : (fderiv ℝ f₁ z).comp (fderiv ℝ f₂.symm w) =
        wirtingerCLM (a₁ * as + μ₀ * a₁ * conj bs) 0 := by
      rw [← wirtingerCLM_fderiv f₁ z, ← wirtingerCLM_fderiv f₂.symm w, hb₁, wirtingerCLM_comp]
      congr 1
      change a₁ * bs + μ₀ * a₁ * conj as = 0
      rw [hbs]; ring
    rwa [hclm] at h1
  have hhd : HasDerivAt (f₁ ∘ f₂.symm) (a₁ * as + μ₀ * a₁ * conj bs) w := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [wirtingerCLM_apply, zero_mul, add_zero, smul_eq_mul, mul_comm] using hfd.isLittleO
  exact hhd.differentiableAt

/-- For smooth compactly supported `μ`, `compactBeltramiHomeo` and its inverse are both globally
`C¹`, with `∂e ≠ 0`, `∂̄e = μ * ∂e`, and `det De > 0` everywhere. -/
private theorem smooth_compactBeltramiHomeo_props {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1)
    {μ : ℂ → ℂ} (hμ_sm : ContDiff ℝ ∞ μ) (hμb : ∀ z, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R) :
    let e := compactBeltramiHomeo hp2 hk0 hk1 hμ_sm.continuous.aestronglyMeasurable
      (ae_of_all _ hμb) hsupp hcontr
    ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      (∀ z, conjWirtingerDeriv e z 1 = μ z * wirtingerDeriv e z 1) ∧
      (∀ z, wirtingerDeriv e z 1 ≠ 0) ∧
      (∀ z, 0 < (fderiv ℝ e z).det) := by
  intro e
  have he_eq : (e : ℂ → ℂ) = compactBeltramiMap (p := (p : ℝ≥0∞))
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
      hk0 hμ_sm.continuous.aestronglyMeasurable (ae_of_all _ hμb) hsupp hcontr :=
    funext (compactBeltramiHomeo_apply hp2 hk0 hk1 hμ_sm.continuous.aestronglyMeasurable
      (ae_of_all _ hμb) hsupp hcontr)
  obtain ⟨hc1, hbelt⟩ :=
    smooth_compactBeltramiMap_contDiff_and_beltrami hp2 hk0 hk1 hμ_sm hμb hsupp hcontr
  obtain ⟨_, hdet⟩ :=
    smooth_compactBeltramiMap_bijective_and_det_pos hp2 hk0 hk1 hμ_sm hμb hsupp hcontr
  obtain ⟨_, _, _, hsm⟩ :=
    exists_uniform_smooth_compactBeltrami_homeo (R := R) hp2 hk0 hk1 hcontr
  obtain ⟨e_sm, hesm_eq, hesm_c1, _, _⟩ := hsm hμ_sm hμb hsupp
  have he_eq_sm : e = e_sm := Homeomorph.ext fun z ↦ by
    rw [compactBeltramiHomeo_apply, hesm_eq]
  have hdf_ne : ∀ z, wirtingerDeriv e z 1 ≠ 0 := by
    intro z h0
    have hfd : fderiv ℝ e z = wirtingerCLM 0 0 := by
      rw [← wirtingerCLM_fderiv, show conjWirtingerDeriv e z 1 = μ z * wirtingerDeriv e z 1 from
        by simpa only [he_eq] using hbelt z, h0, mul_zero]
    have hd : 0 < (wirtingerCLM 0 0).toLinearMap.det := by
      have hdz : 0 < (fderiv ℝ e z).det := by simpa only [he_eq] using hdet z
      rwa [hfd] at hdz
    rw [det_wirtingerCLM] at hd
    simp at hd
  refine ⟨by simpa only [he_eq] using hc1, by simpa only [he_eq_sm] using hesm_c1,
    fun z ↦ by simpa only [he_eq] using hbelt z, hdf_ne,
    fun z ↦ by simpa only [he_eq] using hdet z⟩

/-- **Local `C¹` regularity of measurable compact-support Beltrami homeomorphisms**: on any open
set `U ⊆ ℂ` where `μ` is `C^∞` with `‖μ z‖ ≤ k`, `e := compactBeltramiHomeo μ` is `C¹` on `U`,
solves `∂̄e = μ * ∂e` pointwise on `U`, and satisfies `∂e ≠ 0` and `det De > 0` on `U`. -/
theorem contDiffOn_compactBeltramiHomeo_of_contDiffOn {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1)
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    {U : Set ℂ} (hU : IsOpen U) (hμU : ContDiffOn ℝ ∞ μ U)
    (hμbU : ∀ z ∈ U, ‖μ z‖ ≤ k) :
    let e := compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hsupp hcontr
    ContDiffOn ℝ 1 e U ∧
      (∀ z ∈ U, conjWirtingerDeriv e z 1 = μ z * wirtingerDeriv e z 1) ∧
      (∀ z ∈ U, wirtingerDeriv e z 1 ≠ 0) ∧
      (∀ z ∈ U, 0 < (fderiv ℝ e z).det) := by
  intro e
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  -- Prove the four local properties at every `z₀ ∈ U`.
  have hpoint : ∀ z₀ ∈ U, ContDiffAt ℝ 1 e z₀ ∧
      conjWirtingerDeriv e z₀ 1 = μ z₀ * wirtingerDeriv e z₀ 1 ∧
      wirtingerDeriv e z₀ 1 ≠ 0 ∧ 0 < (fderiv ℝ e z₀).det := by
    intro z₀ hz₀
    obtain ⟨ε, hεpos, hballU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    set r : ℝ := ε / 3
    have hrpos : 0 < r := by positivity
    have hcl_sub : closedBall z₀ r ⊆ ball z₀ (2 * r) :=
      closedBall_subset_ball (by linarith)
    have h2r_sub : ball z₀ (2 * r) ⊆ U :=
      (ball_subset_ball (by simp only [r]; linarith)).trans hballU
    obtain ⟨χ, hχ_sm, hχ_rng, hχ_one, _, hχ_tsupp⟩ :=
      (isCompact_closedBall z₀ r).exists_contDiff_cutoff isOpen_ball hcl_sub
    have hχ_01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦ hχ_rng ⟨z, rfl⟩
    have hχ_eq1 : ∀ z ∈ ball z₀ r, χ z = 1 := fun z hz ↦
      interior_subset (hχ_one (ball_subset_closedBall hz))
    have hχ_zero_out : ∀ z, z ∉ U → χ z = 0 := fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (h2r_sub (hχ_tsupp hmem))
    set R' : ℝ := max (R + 1) (‖z₀‖ + 2 * r)
    set μ_loc : ℂ → ℂ := fun z ↦ (χ z : ℝ) • μ z
    have hμloc_sm : ContDiff ℝ ∞ μ_loc := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ U
      · exact (hχ_sm.contDiffAt).smul (hμU.contDiffAt (hU.mem_nhds hz))
      · have hnot : z ∉ tsupport χ := fun hmem ↦ hz (h2r_sub (hχ_tsupp hmem))
        have hev : μ_loc =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with w hw
          simp [μ_loc, image_eq_zero_of_notMem_tsupport hw]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hμloc_b : ∀ z, ‖μ_loc z‖ ≤ k := by
      intro z
      dsimp only [μ_loc]
      by_cases hz : z ∈ U
      · rw [norm_smul, Real.norm_of_nonneg (hχ_01 z).1]
        calc χ z * ‖μ z‖ ≤ 1 * k :=
              mul_le_mul (hχ_01 z).2 (hμbU z hz) (norm_nonneg _) zero_le_one
          _ = k := one_mul k
      · rw [hχ_zero_out z hz, zero_smul, norm_zero]; exact hk0
    have hμloc_supp : Function.support μ_loc ⊆ closedBall (0 : ℂ) R' := by
      intro z hz
      rw [Function.mem_support] at hz
      have hχne : χ z ≠ 0 := fun h0 ↦ hz (by simp [μ_loc, h0])
      have hz2r : z ∈ ball z₀ (2 * r) := hχ_tsupp (subset_tsupport χ hχne)
      rw [mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        conv_lhs => rw [show z = (z - z₀) + z₀ by ring]
        exact norm_add_le _ _
      have hd : ‖z - z₀‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hz2r
      have hle : ‖z₀‖ + 2 * r ≤ R' := le_max_right _ _
      linarith
    set e_loc := compactBeltramiHomeo hp2 hk0 hk1 hμloc_sm.continuous.aestronglyMeasurable
      (ae_of_all _ hμloc_b) hμloc_supp hcontr
    obtain ⟨hel_c1, hels_c1, hel_belt, hel_dne, _⟩ :=
      smooth_compactBeltramiHomeo_props hp2 hk0 hk1 hcontr hμloc_sm hμloc_b hμloc_supp
    -- Smooth approximations `νn` agreeing with `μ` on `ball z₀ r` and converging to `μ` a.e.
    obtain ⟨μn, hμn_sm, hμn_b, hμn_supp, hμn_ae⟩ :=
      exists_smooth_ae_approx_beltrami hk0 hμm hμb hsupp
    set νn : ℕ → ℂ → ℂ := fun n z ↦ μ_loc z + (1 - χ z) • μn n z
    have hνn_sm : ∀ n, ContDiff ℝ ∞ (νn n) := fun n ↦
      hμloc_sm.add ((contDiff_const.sub hχ_sm).smul (hμn_sm n))
    have hνn_b : ∀ n z, ‖νn n z‖ ≤ k := by
      intro n z
      dsimp only [νn, μ_loc]
      by_cases hz : z ∈ U
      · calc ‖χ z • μ z + (1 - χ z) • μn n z‖
            ≤ ‖χ z • μ z‖ + ‖(1 - χ z) • μn n z‖ := norm_add_le _ _
          _ = χ z * ‖μ z‖ + (1 - χ z) * ‖μn n z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχ_01 z).1,
                Real.norm_of_nonneg (sub_nonneg.mpr (hχ_01 z).2)]
          _ ≤ χ z * k + (1 - χ z) * k := by
              gcongr
              · exact (hχ_01 z).1
              · exact hμbU z hz
              · exact sub_nonneg.mpr (hχ_01 z).2
              · exact hμn_b n z
          _ = k := by ring
      · rw [hχ_zero_out z hz, zero_smul, zero_add, sub_zero, one_smul]
        exact hμn_b n z
    have hνn_supp : ∀ n, Function.support (νn n) ⊆ closedBall (0 : ℂ) R' := by
      intro n z hz
      rw [Function.mem_support] at hz
      by_cases h1 : μ_loc z ≠ 0
      · exact hμloc_supp (Function.mem_support.mpr h1)
      · push Not at h1
        have h2 : μn n z ≠ 0 := fun h0 ↦ hz (by simp [νn, h1, h0])
        exact closedBall_subset_closedBall (le_max_left _ _)
          (hμn_supp n (Function.mem_support.mpr h2))
    have hνn_ae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ νn n z) atTop (𝓝 (μ z)) := by
      filter_upwards [hμn_ae] with z hz
      have h1 : Tendsto (fun n ↦ μ_loc z + (1 - χ z) • μn n z) atTop
          (𝓝 (μ_loc z + (1 - χ z) • μ z)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.smul hz)
      have h2 : μ_loc z + (1 - χ z) • μ z = μ z := by
        dsimp only [μ_loc]
        rw [← add_smul, add_sub_cancel, one_smul]
      rwa [h2] at h1
    set en := fun n ↦ compactBeltramiHomeo hp2 hk0 hk1
      (hνn_sm n).continuous.aestronglyMeasurable (ae_of_all _ (hνn_b n)) (hνn_supp n) hcontr
    have hsupp_R' : Function.support μ ⊆ closedBall (0 : ℂ) R' :=
      hsupp.trans (closedBall_subset_closedBall ((by linarith : R ≤ R + 1).trans (le_max_left _ _)))
    set e' := compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hsupp_R' hcontr
    have he_eq_e' : e = e' := Homeomorph.ext fun z ↦ by
      rw [compactBeltramiHomeo_apply, compactBeltramiHomeo_apply]
      exact congrFun (compactBeltramiMap_congr_ae_and_radius hp1 hptop hk0 hk0
        hμm hμb hsupp hcontr hμm hμb hsupp_R' hcontr EventuallyEq.rfl) z
    have hfwd : TendstoUniformly (fun n ↦ ⇑(en n)) (⇑e) atTop := by
      have h1 := tendstoUniformly_compactBeltramiMap_of_ae_tendsto hp2 hk0 hcontr
        (fun n ↦ (hνn_sm n).continuous.aestronglyMeasurable)
        (fun n ↦ ae_of_all _ (hνn_b n)) hνn_supp hμm hμb hsupp_R' hνn_ae
      rw [Metric.tendstoUniformly_iff] at h1 ⊢
      intro δ hδ
      filter_upwards [h1 δ hδ] with n hn z
      have h2 := hn z
      rw [← compactBeltramiHomeo_apply hp2 hk0 hk1 hμm hμb hsupp_R' hcontr z,
        ← compactBeltramiHomeo_apply hp2 hk0 hk1 (hνn_sm n).continuous.aestronglyMeasurable
          (ae_of_all _ (hνn_b n)) (hνn_supp n) hcontr z] at h2
      simpa only [en, he_eq_e'] using h2
    have hsymm : TendstoUniformly (fun n ↦ ⇑(en n).symm) (⇑e.symm) atTop := by
      have h1 := tendstoUniformly_compactBeltramiHomeo_symm_of_ae_tendsto hp2 hk0 hk1 hcontr
        (fun n ↦ (hνn_sm n).continuous.aestronglyMeasurable)
        (fun n ↦ ae_of_all _ (hνn_b n)) hνn_supp hμm hμb hsupp_R' hνn_ae
      simpa only [en, he_eq_e'] using h1
    -- Holomorphic transition `h = e ∘ e_loc.symm` on `W = e_loc '' ball z₀ r`.
    set W : Set ℂ := e_loc '' ball z₀ r
    have hW_open : IsOpen W := e_loc.isOpenMap _ isOpen_ball
    have hh_hol : DifferentiableOn ℂ (⇑e ∘ ⇑e_loc.symm) W := by
      have hunif : TendstoUniformlyOn (fun n ↦ ⇑(en n) ∘ ⇑e_loc.symm) (⇑e ∘ ⇑e_loc.symm)
          atTop W := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformly_iff.mp hfwd) δ hδ] with n hn w _
        exact hn (e_loc.symm w)
      refine hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n w hw ↦ ?_)
        hW_open
      obtain ⟨z, hz, rfl⟩ := hw
      have hzb : e_loc.symm (e_loc z) = z := e_loc.symm_apply_apply z
      obtain ⟨hen_c1, _, hen_belt, _, _⟩ :=
        smooth_compactBeltramiHomeo_props hp2 hk0 hk1 hcontr (hνn_sm n) (hνn_b n) (hνn_supp n)
      have hν_eq : νn n z = μ_loc z := by
        dsimp only [νn]; rw [hχ_eq1 z hz, sub_self, zero_smul, add_zero]
      have hd_el : wirtingerDeriv e_loc (e_loc.symm (e_loc z)) 1 ≠ 0 := by
        rw [hzb]; exact hel_dne z
      have hb_en : conjWirtingerDeriv (en n) (e_loc.symm (e_loc z)) 1 =
          μ_loc z * wirtingerDeriv (en n) (e_loc.symm (e_loc z)) 1 := by
        rw [hzb, ← hν_eq]; exact hen_belt z
      have hb_el : conjWirtingerDeriv e_loc (e_loc.symm (e_loc z)) 1 =
          μ_loc z * wirtingerDeriv e_loc (e_loc.symm (e_loc z)) 1 := by
        rw [hzb]; exact hel_belt z
      exact (differentiableAt_comp_symm_of_eq_beltrami (f₁ := en n) (f₂ := e_loc) (μ₀ := μ_loc z)
        (hen_c1.differentiable one_ne_zero _) (hel_c1.differentiable one_ne_zero _)
        (hels_c1.differentiable one_ne_zero _) hd_el hb_en hb_el).differentiableWithinAt
    -- Inverse transition `k = e_loc ∘ e.symm` is holomorphic near `e z₀`, forcing `deriv h ≠ 0`.
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.continuousAt_iff.mp
      (e.symm.continuous.continuousAt (x := e z₀)) (r / 2) (half_pos hrpos)
    have hδ_maps : ∀ w ∈ ball (e z₀) δ, e.symm w ∈ ball z₀ (r / 2) := fun w hw ↦ by
      have h1 := hδsub hw
      rwa [e.symm_apply_apply z₀] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hsymm) (r / 2) (half_pos hrpos))
    have hkn_mem : ∀ n ≥ N, ∀ w ∈ ball (e z₀) δ, (en n).symm w ∈ ball z₀ r := by
      intro n hn w hw
      have h1 : dist (e.symm w) ((en n).symm w) < r / 2 := hN n hn w
      have h2 : dist (e.symm w) z₀ < r / 2 := hδ_maps w hw
      rw [mem_ball]
      calc dist ((en n).symm w) z₀
          ≤ dist ((en n).symm w) (e.symm w) + dist (e.symm w) z₀ := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by rw [dist_comm ((en n).symm w)]; linarith
        _ = r := add_halves r
    have hk_hol : DifferentiableOn ℂ (⇑e_loc ∘ ⇑e.symm) (ball (e z₀) δ) := by
      have hunif : TendstoUniformlyOn (fun n ↦ ⇑e_loc ∘ ⇑(en n).symm)
          (⇑e_loc ∘ ⇑e.symm) atTop (ball (e z₀) δ) := by
        have huc := (isCompact_closedBall z₀ r).uniformContinuousOn_of_continuous
          e_loc.continuous.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        rw [Metric.tendstoUniformlyOn_iff]
        intro η hη
        obtain ⟨ρ, hρpos, hρ⟩ := huc η hη
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hsymm) ρ hρpos)
        rw [eventually_atTop]
        refine ⟨max N N₂, fun n hn w hw ↦ ?_⟩
        have hm1 : e.symm w ∈ closedBall z₀ r :=
          ball_subset_closedBall (ball_subset_ball (by linarith) (hδ_maps w hw))
        have hm2 : (en n).symm w ∈ closedBall z₀ r :=
          ball_subset_closedBall (hkn_mem n ((le_max_left _ _).trans hn) w hw)
        exact hρ (e.symm w) hm1 ((en n).symm w) hm2 (hN₂ n ((le_max_right _ _).trans hn) w)
      refine hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball
      rw [eventually_atTop]
      refine ⟨N, fun n hn w hw ↦ ?_⟩
      obtain ⟨hen_c1, hens_c1, hen_belt, hen_dne, _⟩ :=
        smooth_compactBeltramiHomeo_props hp2 hk0 hk1 hcontr (hνn_sm n) (hνn_b n) (hνn_supp n)
      have hz := hkn_mem n hn w hw
      have hν_eq : νn n ((en n).symm w) = μ_loc ((en n).symm w) := by
        dsimp only [νn]; rw [hχ_eq1 _ hz, sub_self, zero_smul, add_zero]
      have hb_en : conjWirtingerDeriv (en n) ((en n).symm w) 1 =
          μ_loc ((en n).symm w) * wirtingerDeriv (en n) ((en n).symm w) 1 := by
        rw [← hν_eq]; exact hen_belt ((en n).symm w)
      exact (differentiableAt_comp_symm_of_eq_beltrami (f₁ := e_loc) (f₂ := en n)
        (μ₀ := μ_loc ((en n).symm w))
        (hel_c1.differentiable one_ne_zero _) (hen_c1.differentiable one_ne_zero _)
        (hens_c1.differentiable one_ne_zero _) (hen_dne ((en n).symm w))
        (hel_belt ((en n).symm w)) hb_en).differentiableWithinAt
    -- Combine `e = h ∘ e_loc` near `z₀` and `k ∘ h = id` near `e_loc z₀`.
    have hw₀ : e_loc z₀ ∈ W := ⟨z₀, mem_ball_self hrpos, rfl⟩
    have hh_at : DifferentiableAt ℂ (⇑e ∘ ⇑e_loc.symm) (e_loc z₀) :=
      hh_hol.differentiableAt (hW_open.mem_nhds hw₀)
    have hk_at : DifferentiableAt ℂ (⇑e_loc ∘ ⇑e.symm) (e z₀) :=
      hk_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδpos))
    have hcomp_deriv : deriv (⇑e_loc ∘ ⇑e.symm) (e z₀) *
        deriv (⇑e ∘ ⇑e_loc.symm) (e_loc z₀) = 1 := by
      have hkh : ((⇑e_loc ∘ ⇑e.symm) ∘ (⇑e ∘ ⇑e_loc.symm)) = id := funext fun w ↦ by
        simp only [Function.comp_apply, id_eq, e.symm_apply_apply, e_loc.apply_symm_apply]
      have h1 : HasDerivAt ((⇑e_loc ∘ ⇑e.symm) ∘ (⇑e ∘ ⇑e_loc.symm))
          (deriv (⇑e_loc ∘ ⇑e.symm) (e z₀) * deriv (⇑e ∘ ⇑e_loc.symm) (e_loc z₀))
          (e_loc z₀) := by
        have hk' : HasDerivAt (⇑e_loc ∘ ⇑e.symm) (deriv (⇑e_loc ∘ ⇑e.symm) (e z₀))
            ((⇑e ∘ ⇑e_loc.symm) (e_loc z₀)) := by
          simpa only [Function.comp_apply, e_loc.symm_apply_apply] using hk_at.hasDerivAt
        exact hk'.comp (e_loc z₀) hh_at.hasDerivAt
      rw [hkh] at h1
      exact h1.unique (hasDerivAt_id (e_loc z₀))
    have hdh_ne : deriv (⇑e ∘ ⇑e_loc.symm) (e_loc z₀) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hcomp_deriv; exact zero_ne_one hcomp_deriv
    have he_comp : (⇑e : ℂ → ℂ) = (⇑e ∘ ⇑e_loc.symm) ∘ ⇑e_loc := funext fun z ↦ by
      simp only [Function.comp_apply, e_loc.symm_apply_apply]
    have hh_c1 : ContDiffAt ℝ 1 (⇑e ∘ ⇑e_loc.symm) (e_loc z₀) :=
      ((hh_hol.contDiffOn hW_open (n := (1 : ℕ∞))).contDiffAt
        (hW_open.mem_nhds hw₀)).restrict_scalars ℝ
    have he_c1 : ContDiffAt ℝ 1 e z₀ := by
      rw [he_comp]; exact hh_c1.comp z₀ hel_c1.contDiffAt
    set dh : ℂ := deriv (⇑e ∘ ⇑e_loc.symm) (e_loc z₀)
    have hfd_h : fderiv ℝ (⇑e ∘ ⇑e_loc.symm) (e_loc z₀) = wirtingerCLM dh 0 := by
      have h1 := (hh_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [h1]
      ext v
      simp [wirtingerCLM_apply, mul_comm, dh]
    have hfd_e : fderiv ℝ e z₀ =
        wirtingerCLM (dh * wirtingerDeriv e_loc z₀ 1)
          (μ z₀ * (dh * wirtingerDeriv e_loc z₀ 1)) := by
      have h1 : HasFDerivAt e
          ((fderiv ℝ (⇑e ∘ ⇑e_loc.symm) (e_loc z₀)).comp (fderiv ℝ e_loc z₀)) z₀ := by
        have hc := (hh_c1.differentiableAt one_ne_zero).hasFDerivAt.comp z₀
          (hel_c1.differentiable one_ne_zero z₀).hasFDerivAt
        rwa [← he_comp] at hc
      rw [h1.fderiv, hfd_h, ← wirtingerCLM_fderiv e_loc z₀, hel_belt z₀, wirtingerCLM_comp]
      have hμ_loc_eq : μ_loc z₀ = μ z₀ := by
        dsimp only [μ_loc]; rw [hχ_eq1 z₀ (mem_ball_self hrpos), one_smul]
      rw [hμ_loc_eq]
      congr 1 <;> ring
    have hd_e : wirtingerDeriv e z₀ 1 = dh * wirtingerDeriv e_loc z₀ 1 := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ • (L 1 - I • L I)) hfd_e
      simpa only [← wirtingerCLM_fderiv, wirtingerCLM_hol_eq] using this
    have hcd_e : conjWirtingerDeriv e z₀ 1 = μ z₀ * wirtingerDeriv e z₀ 1 := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ • (L 1 + I • L I)) hfd_e
      simpa only [← wirtingerCLM_fderiv, wirtingerCLM_conj_eq, hd_e] using this
    have hd_e_ne : wirtingerDeriv e z₀ 1 ≠ 0 := by
      rw [hd_e]; exact mul_ne_zero hdh_ne (hel_dne z₀)
    have hdet_pos : 0 < (fderiv ℝ e z₀).det := by
      rw [hfd_e]
      change 0 < (wirtingerCLM (dh * wirtingerDeriv e_loc z₀ 1)
        (μ z₀ * (dh * wirtingerDeriv e_loc z₀ 1))).toLinearMap.det
      rw [det_wirtingerCLM]
      set a := dh * wirtingerDeriv e_loc z₀ 1
      rw [norm_mul (μ z₀) a, mul_pow]
      have ha_pos : 0 < ‖a‖ ^ 2 := by
        rw [sq_pos_iff, norm_ne_zero_iff]; exact mul_ne_zero hdh_ne (hel_dne z₀)
      have hμ_lt : ‖μ z₀‖ ^ 2 < 1 := by
        have h1 : ‖μ z₀‖ < 1 := (hμbU z₀ hz₀).trans_lt hk1
        nlinarith [norm_nonneg (μ z₀)]
      nlinarith
    exact ⟨he_c1, hcd_e, hd_e_ne, hdet_pos⟩
  exact ⟨fun z hz ↦ (hpoint z hz).1.contDiffWithinAt, fun z hz ↦ (hpoint z hz).2.1,
    fun z hz ↦ (hpoint z hz).2.2.1, fun z hz ↦ (hpoint z hz).2.2.2⟩

end MeasurableBeltrami

end Dynamics
