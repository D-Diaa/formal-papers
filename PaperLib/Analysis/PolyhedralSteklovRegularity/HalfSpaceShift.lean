/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
public import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import PaperLib.Analysis.PolyhedralSteklovRegularity.FractionalShift
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Half-space interpolation, thin-strip, and varying-shift `L²` estimates

This module provides exhaustion utilities (`SmoothConvexExhaustion.subseq` and
`SmoothConvexExhaustion.eventually_subset_domain`) together with four quantitative estimates on
`W^{1,2}(\mathrm{normalHalfSpace}\ 0)`:
1. Density of restrictions of `𝓓(⊤, ℝ)` in `W^{1,2}(\mathrm{normalHalfSpace}\ 0)`.
2. Multiplicative `H¹` trace interpolation `‖Tr w‖² ≤ 2 ‖w‖_{L²} ‖∇ w‖_{L²}`.
3. Thin-strip bound `\int_{\{0 < t \le \delta\}} |w|^2 \le 4 \delta \|w\|_{H^1}^2`.
4. Quantitative varying-shift bound
   `\int_H |V(t + s(y), y) - V(t, y)|^2 \le c^2 \|\nabla V\|_{L^2(H)}^2`
   for continuous `0 \le s \le c`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace Gradient

namespace TauCeti

/-! ### Section 1: Exhaustion utilities -/

section ExhaustionUtils

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Re-indexing a smooth convex exhaustion along any sequence `φ : ℕ → ℕ` tending to `∞`. -/
@[expose] def SmoothConvexExhaustion.subseq {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ}
    (ex : SmoothConvexExhaustion Ω r R) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    SmoothConvexExhaustion Ω r R where
  domain k := ex.domain (φ k)
  definingFun k := ex.definingFun (φ k)
  scale k := ex.scale (φ k)
  isSmoothConvex k := ex.isSmoothConvex (φ k)
  subsetDomain k := ex.subsetDomain (φ k)
  closureSubset k := ex.closureSubset (φ k)
  halfLeScale k := ex.halfLeScale (φ k)
  scaleLtOne k := ex.scaleLtOne (φ k)
  tendstoScale := ex.tendstoScale.comp hφ
  smulSubset k := ex.smulSubset (φ k)

@[simp] theorem SmoothConvexExhaustion.subseq_domain {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ}
    (ex : SmoothConvexExhaustion Ω r R) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (k : ℕ) :
    (ex.subseq φ hφ).domain k = ex.domain (φ k) := rfl

@[simp] theorem SmoothConvexExhaustion.subseq_definingFun {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ}
    (ex : SmoothConvexExhaustion Ω r R) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (k : ℕ) :
    (ex.subseq φ hφ).definingFun k = ex.definingFun (φ k) := rfl

@[simp] theorem SmoothConvexExhaustion.subseq_scale {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ}
    (ex : SmoothConvexExhaustion Ω r R) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (k : ℕ) :
    (ex.subseq φ hφ).scale k = ex.scale (φ k) := rfl

/-- Every compact subset `K ⊆ Ω` is eventually contained in `ex.domain k`. -/
theorem SmoothConvexExhaustion.eventually_subset_domain
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω r R)
    {K : Set (WithLp 2 (ℝ × E))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∀ᶠ k in atTop, K ⊆ (ex.domain k : Set (WithLp 2 (ℝ × E))) := by
  let X := WithLp 2 (ℝ × E)
  have hloc : ∀ x : K, ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ k ≥ N, Metric.ball (x : X) δ ⊆ (ex.domain k : Set X) := fun x ↦ by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x.1 (hK_sub x.2)
    let δ : ℝ := ρ / 2
    have hδ : 0 < δ := half_pos hρ
    let M : ℝ := ‖(x : X)‖ + δ + 1
    have hM : 0 < M := by positivity
    let η : ℝ := min (1 / 2) (δ / (4 * M))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (ex.tendstoScale.eventually (Ioi_mem_nhds (a := 1 - η) (sub_lt_self 1 hη)))
    refine ⟨δ, N, hδ, fun k hk y hy ↦ ?_⟩
    have hl_half : (1 / 2 : ℝ) ≤ ex.scale k := ex.halfLeScale k
    have hl_pos : 0 < ex.scale k := lt_of_lt_of_le (by norm_num) hl_half
    have hl_lt1 : ex.scale k < 1 := ex.scaleLtOne k
    have hl_gt : 1 - η < ex.scale k := hN k hk
    have hyx : ‖y - x.1‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    have hy_norm : ‖y‖ ≤ M := by
      have htri : ‖y‖ ≤ ‖y - x.1‖ + ‖x.1‖ := by
        simpa using norm_add_le (y - x.1) x.1
      linarith only [htri, hyx]
    have hinv_sub : (ex.scale k)⁻¹ - 1 ≤ 2 * (1 - ex.scale k) := by
      have h1 : (ex.scale k)⁻¹ - 1 = (1 - ex.scale k) / ex.scale k := by
        field_simp [hl_pos.ne']
      rw [h1, div_le_iff₀ hl_pos]
      nlinarith only [hl_half, hl_lt1]
    have hdist : dist ((ex.scale k)⁻¹ • y) x.1 < ρ := by
      rw [dist_eq_norm]
      have hsplit : (ex.scale k)⁻¹ • y - x.1 = ((ex.scale k)⁻¹ - 1) • y + (y - x.1) := by
        rw [sub_smul, one_smul]; abel
      rw [hsplit]
      have hnn : 0 ≤ (ex.scale k)⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hl_pos).2 hl_lt1.le)
      have hterm1 : ‖((ex.scale k)⁻¹ - 1) • y‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
        have h1m : 1 - ex.scale k < δ / (4 * M) :=
          lt_of_lt_of_le (sub_lt_comm.mp hl_gt) (min_le_right _ _)
        have hmul : ((ex.scale k)⁻¹ - 1) * ‖y‖ ≤ (2 * (δ / (4 * M))) * M :=
          mul_le_mul (hinv_sub.trans (mul_le_mul_of_nonneg_left h1m.le (by norm_num)))
            hy_norm (norm_nonneg _) (by positivity)
        have hsimp : (2 * (δ / (4 * M))) * M = δ / 2 := by
          field_simp [hM.ne']; ring
        exact hmul.trans_eq hsimp
      calc ‖((ex.scale k)⁻¹ - 1) • y + (y - x.1)‖
          ≤ ‖((ex.scale k)⁻¹ - 1) • y‖ + ‖y - x.1‖ := norm_add_le _ _
        _ < δ / 2 + δ := add_lt_add_of_le_of_lt hterm1 hyx
        _ ≤ ρ := by dsimp only [δ]; linarith only [hρ]
    have hmem : (ex.scale k)⁻¹ • y ∈ (Ω : Set X) := hball hdist
    exact ex.smulSubset k ⟨(ex.scale k)⁻¹ • y, hmem, by
      simp [smul_smul, mul_inv_cancel₀ hl_pos.ne']⟩
  choose δ N hδ hN using hloc
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : X) (δ x) :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun x : K ↦ Metric.ball (x : X) (δ x))
    (fun _ ↦ Metric.isOpen_ball) hcov
  refine eventually_atTop.2 ⟨t.sup N, fun k hk y hy ↦ ?_⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
  exact hN x k (le_trans (Finset.le_sup hxt) hk) hyx

end ExhaustionUtils

/-! ### Section 2: Half-space density, trace interpolation, thin strip, and varying shift -/

section HalfSpaceEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Restrictions of global test functions are dense in `W^{1,2}(normalHalfSpace 0)`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_halfSpace :
    DenseRange (fun φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) ↦
      W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let R := W1p.restrictL (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2)
    (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
  have hsurj : Function.Surjective R := fun w ↦
    ⟨W1p.extendByReflectionL 0 w, W1p.restrictL_extendByReflectionL 0 w⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top) R.continuous

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Elementary 1D Cauchy–Schwarz for `intervalIntegral` of a continuous function. -/
private lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hba : 0 < b - a := sub_pos.2 hlt
    let I : ℝ := ∫ t in a..b, g t
    have h1 : IntervalIntegrable (fun t ↦ (b - a) ^ 2 * (g t) ^ 2) volume a b :=
      ((hg.pow 2).const_mul _).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun t ↦ 2 * (b - a) * I * g t) volume a b :=
      (hg.const_mul _).intervalIntegrable a b
    have h3 : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) volume a b :=
      continuous_const.intervalIntegrable a b
    have hnn : 0 ≤ ∫ t in a..b, ((b - a) * g t - I) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : ∫ t in a..b, ((b - a) * g t - I) ^ 2 =
        (b - a) * ((b - a) * (∫ t in a..b, (g t) ^ 2) - I ^ 2) := by
      have hcongr : (fun t ↦ ((b - a) * g t - I) ^ 2) =
          fun t ↦ ((b - a) ^ 2 * (g t) ^ 2 - 2 * (b - a) * I * g t) + I ^ 2 := by
        ext t; ring
      rw [hcongr, intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [I]
      ring
    rw [hexp] at hnn
    have hge : 0 ≤ (b - a) * (∫ t in a..b, (g t) ^ 2) - I ^ 2 :=
      nonneg_of_mul_nonneg_right hnn hba
    linarith

/-- Weighted AM–GM trace inequality on `normalHalfSpace 0` for a test function `φ ∈ 𝓓(⊤, ℝ)`. -/
private theorem testFun_halfSpace_trace_eps_bound {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let v := W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v‖ ^ 2 ≤
      ε⁻¹ * ‖W1p.value v‖ ^ 2 + ε * ‖W1p.gradient v‖ ^ 2 := by
  intro v
  let X := WithLp 2 (ℝ × E)
  let u : X → ℝ := φ
  have hu : ContDiff ℝ 1 u := φ.contDiff.of_le (by simp)
  have hsupp : HasCompactSupport u := φ.hasCompactSupport
  set F : X → ℝ := fun x ↦ ε⁻¹ * (u x) ^ 2 + ε * ‖fderiv ℝ u x‖ ^ 2
  have hFc : Continuous F :=
    ((hu.continuous.pow 2).const_mul ε⁻¹).add
      (((hu.continuous_fderiv one_ne_zero).norm.pow 2).const_mul ε)
  have hFs : HasCompactSupport F :=
    ((hsupp.comp_left (zero_pow two_ne_zero)).mul_left).add
      (((hsupp.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero)).mul_left)
  have hF_int : Integrable F volume := hFc.integrable_of_hasCompactSupport hFs
  have hF_prod : Integrable (fun p : ℝ × E ↦ F (WithLp.toLp 2 p)) (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E).integrable_comp hF_int.aestronglyMeasurable |>.mpr hF_int
  have hF_prodR : Integrable (fun p : ℝ × E ↦ F (WithLp.toLp 2 p))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hF_prod.integrableOn
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : X)
  let R₀ : ℝ := max R 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hline : ∀ y : E, (u (WithLp.toLp 2 (0, y))) ^ 2 ≤
      ∫ t : ℝ in Ioi (0 : ℝ), F (WithLp.toLp 2 (t, y)) := fun y ↦ by
    let g : ℝ → ℝ := fun t ↦ u (WithLp.toLp 2 (t, y))
    have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    have hg : ContDiff ℝ 1 g := hu.comp hpath
    have hgd : ∀ t : ℝ, HasDerivAt g (fderiv ℝ u (WithLp.toLp 2 (t, y))
        (WithLp.toLp 2 (1, (0 : E)))) t := fun t ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y))
          (WithLp.toLp 2 (1, (0 : E))) t :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp
    have hgR : g R₀ = 0 := by
      change u (WithLp.toLp 2 (R₀, y)) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hlt : ‖WithLp.toLp 2 (R₀, y)‖ < R := by
        simpa [Metric.mem_ball, dist_zero_right] using hR hmem
      have hge : R₀ ≤ ‖WithLp.toLp 2 (R₀, y)‖ := by
        rw [WithLp.prod_norm_eq_of_L2]
        calc R₀ = √(‖R₀‖ ^ 2) := by
              rw [Real.norm_eq_abs, abs_of_pos hR₀_pos, Real.sqrt_sq hR₀_pos.le]
          _ ≤ √(‖(WithLp.toLp 2 (R₀, y)).fst‖ ^ 2 + ‖(WithLp.toLp 2 (R₀, y)).snd‖ ^ 2) :=
              Real.sqrt_le_sqrt (by simp)
      have : R < R₀ := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
      linarith
    have hderiv_sq : ∀ t : ℝ, HasDerivAt (fun s ↦ (g s) ^ 2)
        (2 * g t * fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E)))) t :=
      fun t ↦ by
        have h := (hgd t).fun_pow 2
        simpa [pow_one, mul_assoc] using h
    have hint_d : IntervalIntegrable
        (fun t ↦ 2 * g t * fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))))
        volume 0 R₀ := by
      have hc : Continuous (fun t ↦ 2 * g t *
          fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E)))) :=
        (continuous_const.mul hg.continuous).mul
          (((hu.continuous_fderiv one_ne_zero).comp hpath.continuous).clm_apply continuous_const)
      exact hc.intervalIntegrable 0 R₀
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv_sq t) hint_d
    rw [hgR, zero_pow two_ne_zero, zero_sub] at hftc
    have hg0 : (g 0) ^ 2 = ∫ t in (0 : ℝ)..R₀,
        -(2 * g t * fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E)))) := by
      rw [intervalIntegral.integral_neg, hftc, neg_neg]
    have hpt : ∀ t : ℝ,
        -(2 * g t * fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E)))) ≤
          F (WithLp.toLp 2 (t, y)) := fun t ↦ by
      set a := g t
      set b := fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E)))
      have hb : |b| ≤ ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ := by
        have h1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by
          rw [WithLp.prod_norm_eq_of_L2]; simp
        have h2 := (fderiv ℝ u (WithLp.toLp 2 (t, y))).le_opNorm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
        rw [h1, mul_one, Real.norm_eq_abs] at h2
        exact h2
      have hb2 : b ^ 2 ≤ ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ ^ 2 := by
        rw [← sq_abs b]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hsq : 0 ≤ ε⁻¹ * (a + ε * b) ^ 2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg _)
      have ham : -(2 * a * b) ≤ ε⁻¹ * a ^ 2 + ε * b ^ 2 := by
        have hident : ε⁻¹ * (a + ε * b) ^ 2 = ε⁻¹ * a ^ 2 + 2 * a * b + ε * b ^ 2 := by
          field_simp [hε.ne']; ring
        linarith
      dsimp only [F]
      nlinarith
    have he : IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
    have hFy_int : Integrable (fun t : ℝ ↦ F (WithLp.toLp 2 (t, y))) volume :=
      (hFc.comp he.continuous).integrable_of_hasCompactSupport (hFs.comp_isClosedEmbedding he)
    calc (g 0) ^ 2
        = ∫ t in (0 : ℝ)..R₀,
            -(2 * g t * fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E)))) := hg0
      _ ≤ ∫ t in (0 : ℝ)..R₀, F (WithLp.toLp 2 (t, y)) :=
          intervalIntegral.integral_mono_on hR₀_pos.le hint_d.neg
            ((hFc.comp hpath.continuous).intervalIntegrable 0 R₀) fun t _ ↦ hpt t
      _ = ∫ t in Ioc (0 : ℝ) R₀, F (WithLp.toLp 2 (t, y)) :=
          intervalIntegral.integral_of_le hR₀_pos.le
      _ ≤ ∫ t in Ioi (0 : ℝ), F (WithLp.toLp 2 (t, y)) :=
          setIntegral_mono_set hFy_int.integrableOn
            (Eventually.of_forall fun t ↦ add_nonneg
              (mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg _))
              (mul_nonneg hε.le (sq_nonneg _)))
            (Eventually.of_forall fun _ ht ↦ ht.1)
  have htr : ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v‖ ^ 2 =
      ∫ y : E, (u (WithLp.toLp 2 (0, y))) ^ 2 := by
    rw [W1p.halfSpaceTrace_restrictL, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top 0 φ]
      with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, sq]
  have hfub : (∫ y : E, ∫ t : ℝ in Ioi (0 : ℝ), F (WithLp.toLp 2 (t, y))) =
      ∫ x in (normalHalfSpace (E := E) 0 : Set X), F x := by
    rw [← integral_prod_symm _ hF_prodR]
    have hpre : (WithLp.toLp 2 : ℝ × E → X) ⁻¹' (normalHalfSpace (E := E) 0 : Set X) =
        Ioi (0 : ℝ) ×ˢ (univ : Set E) := by
      ext ⟨t, y⟩; simp [mem_normalHalfSpace]
    have hmp : MeasurePreserving (WithLp.toLp 2 : ℝ × E → X)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume)
        (volume.restrict (normalHalfSpace (E := E) 0 : Set X)) := by
      rw [Measure.restrict_prod_eq_prod_univ, ← hpre]
      exact (WithLp.volume_preserving_toLp ℝ E).restrict_preimage
        (normalHalfSpace (E := E) 0).isOpen.measurableSet
    exact hmp.integral_comp (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding F
  have hv_ae : W1p.value v =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set X)] u := by
    refine (W1p.value_restrictL_ae le_top _).trans ?_
    rw [W1p.value_ofTestFunctionₗ]
    have hφ := testFunctionLp_apply_ae (mu := (volume : Measure X)) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have hg_ae : W1p.gradient v =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set X)] ∇ u := by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    have hφ := gradientTestFunctionLp_apply_ae (mu := (volume : Measure X)) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have hu2_int : Integrable (fun x : X ↦ (u x) ^ 2)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set X)) :=
    ((hu.continuous.pow 2).integrable_of_hasCompactSupport
      (hsupp.comp_left (zero_pow two_ne_zero))).integrableOn
  have hdu2_int : Integrable (fun x : X ↦ ‖fderiv ℝ u x‖ ^ 2)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set X)) :=
    (((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      ((hsupp.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero))).integrableOn
  have hval_norm : ‖W1p.value v‖ ^ 2 =
      ∫ x in (normalHalfSpace (E := E) 0 : Set X), (u x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hgrad_norm : ‖W1p.gradient v‖ ^ 2 =
      ∫ x in (normalHalfSpace (E := E) 0 : Set X), ‖fderiv ℝ u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, _root_.gradient, LinearIsometryEquiv.norm_map]
  calc ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v‖ ^ 2
      = ∫ y : E, (u (WithLp.toLp 2 (0, y))) ^ 2 := htr
    _ ≤ ∫ y : E, ∫ t : ℝ in Ioi (0 : ℝ), F (WithLp.toLp 2 (t, y)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hF_prodR.integral_prod_right (Eventually.of_forall hline)
    _ = ∫ x in (normalHalfSpace (E := E) 0 : Set X), F x := hfub
    _ = ε⁻¹ * (∫ x in (normalHalfSpace (E := E) 0 : Set X), (u x) ^ 2) +
          ε * (∫ x in (normalHalfSpace (E := E) 0 : Set X), ‖fderiv ℝ u x‖ ^ 2) := by
        dsimp only [F]
        rw [integral_add (hu2_int.const_mul _) (hdu2_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = ε⁻¹ * ‖W1p.value v‖ ^ 2 + ε * ‖W1p.gradient v‖ ^ 2 := by rw [hval_norm, hgrad_norm]

/-- Multiplicative `H¹` trace inequality on `normalHalfSpace 0`:
`‖Tr w‖² ≤ 2 ‖w‖_{L²} ‖∇ w‖_{L²}`. -/
theorem norm_halfSpaceTrace_sq_le_mul
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w‖ ^ 2 ≤
      2 * ‖W1p.value w‖ * ‖W1p.gradient w‖ := by
  have heps : ∀ ε : ℝ, 0 < ε →
      ‖W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w‖ ^ 2 ≤
        ε⁻¹ * ‖W1p.valueL w‖ ^ 2 + ε * ‖W1p.gradientL w‖ ^ 2 := fun ε hε ↦ by
    refine denseRange_restrictL_ofTestFunctionₗ_halfSpace.induction_on w
      (isClosed_le
        (((W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous.norm).fun_pow 2)
        ((continuous_const.mul ((W1p.valueL.continuous.norm).fun_pow 2)).add
          (continuous_const.mul ((W1p.gradientL.continuous.norm).fun_pow 2))))
      (fun φ ↦ by
        simpa only [W1p.valueL_apply, W1p.gradientL_apply] using
          testFun_halfSpace_trace_eps_bound hε φ)
  set a := ‖W1p.value w‖
  set b := ‖W1p.gradient w‖
  set t := ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w‖ ^ 2
  have heps' : ∀ ε : ℝ, 0 < ε → t ≤ ε⁻¹ * a ^ 2 + ε * b ^ 2 := fun ε hε ↦ by
    simpa only [a, b, t, W1p.valueL_apply, W1p.gradientL_apply] using heps ε hε
  by_cases ha : a = 0
  · have ht0 : t ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let ε := t / (2 * (b ^ 2 + 1))
      have hε : 0 < ε := div_pos hpos (by positivity)
      have h := heps' ε hε
      rw [ha, zero_pow two_ne_zero, mul_zero, zero_add] at h
      have hlt : ε * b ^ 2 < t := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [sq_nonneg b]
      linarith
    rw [ha, mul_zero, zero_mul]; exact ht0
  · by_cases hb : b = 0
    · have ht0 : t ≤ 0 := by
        by_contra hpos
        push Not at hpos
        let ε := (2 * (a ^ 2 + 1)) / t
        have hε : 0 < ε := div_pos (by positivity) hpos
        have h := heps' ε hε
        rw [hb, zero_pow two_ne_zero, mul_zero, add_zero] at h
        have hlt : ε⁻¹ * a ^ 2 < t := by
          dsimp only [ε]
          rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [sq_nonneg a]
        linarith
      rw [hb, mul_zero]; exact ht0
    · have ha_pos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
      have hb_pos : 0 < b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
      have h := heps' (a / b) (div_pos ha_pos hb_pos)
      have heq : (a / b)⁻¹ * a ^ 2 + (a / b) * b ^ 2 = 2 * a * b := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      linarith

/-- Thin-strip `L²` bound on `normalHalfSpace 0` obtained by reflection extension and
`FractionalShift.setIntegral_strip_sq_le`. -/
theorem setIntegral_halfSpace_strip_sq_le {δ : ℝ} (hδ : 0 < δ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    ∫ z in {z : WithLp 2 (ℝ × E) | 0 < z.fst ∧ z.fst ≤ δ}, (W1p.value w z) ^ 2 ≤
      4 * δ * ‖w‖ ^ 2 := by
  let f := W1p.extendByReflectionL 0 w
  let S : Set (WithLp 2 (ℝ × E)) := {z | 0 < z.fst ∧ z.fst ≤ δ}
  have hS_sub : S ⊆ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    fun z hz ↦ (mem_normalHalfSpace 0 z).2 hz.1
  have hval_ae : W1p.value w =ᵐ[volume.restrict S] W1p.value f := by
    have h1 := W1p.value_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) f
    rw [W1p.restrictL_extendByReflectionL] at h1
    exact h1.filter_mono (ae_mono (Measure.restrict_mono hS_sub le_rfl))
  have hstrip := setIntegral_strip_sq_le (φ := fun _ : E ↦ (0 : ℝ)) continuous_const hδ f
  simp only [zero_add] at hstrip
  have hnorm : ‖f‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
    have h2 := W1p.norm_extendByReflectionL_le 0 w
    have hsq := pow_le_pow_left₀ (norm_nonneg f) h2 2
    linarith [show (2 * ‖w‖) ^ 2 = 4 * ‖w‖ ^ 2 by ring]
  calc ∫ z in S, (W1p.value w z) ^ 2
      = ∫ z in S, (W1p.value f z) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hval_ae] with x hx
        rw [hx]
    _ ≤ δ * ‖f‖ ^ 2 := hstrip
    _ ≤ 4 * δ * ‖w‖ ^ 2 := by nlinarith

/-- Pushing `volume.restrict (normalHalfSpace 0)` forward along a nonnegative vertical shift
`(t, y) ↦ (t + s y, y)` is bounded above by `volume.restrict (normalHalfSpace 0)`. -/
theorem map_graphFlattening_symm_restrict_le {s : E → ℝ} (hs : Continuous s)
    (hs_nn : ∀ y, 0 ≤ s y) :
    Measure.map (graphFlattening s hs).symm
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) ≤
      volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  let H : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  let S := (graphFlattening s hs).symm
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.map_apply S.continuous.measurable hA,
    Measure.restrict_apply (S.continuous.measurable hA), Measure.restrict_apply hA]
  have hmp := measurePreserving_graphFlattening_symm s hs
  have himg : S ⁻¹' (S '' (S ⁻¹' A ∩ H)) = S ⁻¹' A ∩ H :=
    Set.preimage_image_eq _ S.injective
  have hS_eq : volume (S ⁻¹' A ∩ H) = volume (S '' (S ⁻¹' A ∩ H)) := by
    rw [← hmp.measure_preimage ((S.measurableEmbedding.measurableSet_image.2
      ((S.continuous.measurable hA).inter
        (normalHalfSpace (E := E) 0).isOpen.measurableSet)).nullMeasurableSet), himg]
  rw [hS_eq]
  refine measure_mono fun x hx ↦ ?_
  rcases hx with ⟨z, ⟨hzA, hzH⟩, rfl⟩
  refine ⟨hzA, ?_⟩
  rw [SetLike.mem_coe, mem_normalHalfSpace]
  have hz_pos : (0 : ℝ) < z.fst := (mem_normalHalfSpace 0 z).1 hzH
  simp only [S, graphFlattening_symm_apply, WithLp.toLp_fst]
  linarith [hz_pos, hs_nn z.snd]

/-- Pullback of `L²(normalHalfSpace 0)` along a nonnegative vertical shift
`(t, y) ↦ (t + s y, y)`. -/
def halfSpaceShiftL {s : E → ℝ} (hs : Continuous s) (hs_nn : ∀ y, 0 ≤ s y) :
    Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  ((Lp.compMeasurePreservingₗᵢ ℝ (graphFlattening s hs).symm
      ((graphFlattening s hs).symm.continuous.measurable.measurePreserving
        _)).toContinuousLinearMap).comp
    (Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) ENNReal.one_ne_top
      (by simpa only [one_smul] using map_graphFlattening_symm_restrict_le hs hs_nn))

/-- Pointwise a.e. formula for `halfSpaceShiftL`. -/
theorem halfSpaceShiftL_ae {s : E → ℝ} (hs : Continuous s) (hs_nn : ∀ y, 0 ≤ s y)
    (f : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    (halfSpaceShiftL hs hs_nn f : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun z ↦ f ((graphFlattening s hs).symm z) := by
  let S := (graphFlattening s hs).symm
  have hmap_le : Measure.map S
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) ≤
      (1 : ℝ≥0∞) • volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    simpa only [one_smul] using map_graphFlattening_symm_restrict_le hs hs_nn
  let g' := Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) ENNReal.one_ne_top hmap_le f
  have hcomp : halfSpaceShiftL hs hs_nn f =
      Lp.compMeasurePreserving S (S.continuous.measurable.measurePreserving _) g' := rfl
  rw [hcomp]
  filter_upwards [Lp.coeFn_compMeasurePreserving g' (S.continuous.measurable.measurePreserving _),
    ae_of_ae_map S.continuous.measurable.aemeasurable
      (Lp.coeFn_LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) ENNReal.one_ne_top hmap_le f)]
    with z hz1 hz2
  exact hz1.trans hz2

/-- Quantitative varying-shift `L²` bound on `normalHalfSpace 0`: for continuous `0 ≤ s ≤ c`,
`∫_H (V(t + s y, y) - V(t, y))² ≤ c² ‖∇ V‖²`. -/
theorem integral_halfSpace_varyingShift_sq_le
    {s : E → ℝ} (hs : Continuous s) {c : ℝ} (hc : 0 ≤ c)
    (hs_bd : ∀ y, 0 ≤ s y ∧ s y ≤ c)
    (V : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    ∫ z in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      (W1p.value V ((graphFlattening s hs).symm z) - W1p.value V z) ^ 2 ≤
      c ^ 2 * ‖W1p.gradient V‖ ^ 2 := by
  let H : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  let hs_nn : ∀ y, 0 ≤ s y := fun y ↦ (hs_bd y).1
  let P := halfSpaceShiftL hs hs_nn
  have hnorm_eq : ∀ W : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2,
      ‖P (W1p.valueL W) - W1p.valueL W‖ ^ 2 =
        ∫ z in H, (W1p.value W ((graphFlattening s hs).symm z) - W1p.value W z) ^ 2 := fun W ↦ by
    simp only [W1p.valueL_apply]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (P (W1p.value W)) (W1p.value W),
      halfSpaceShiftL_ae hs hs_nn (W1p.value W)] with z h1 h2
    rw [h1, Pi.sub_apply, h2, RCLike.inner_apply, conj_trivial, sq]
  rw [← hnorm_eq V, ← W1p.gradientL_apply]
  refine denseRange_restrictL_ofTestFunctionₗ_halfSpace.induction_on V
    (isClosed_le
      (((P.continuous.comp W1p.valueL.continuous).sub W1p.valueL.continuous).norm.fun_pow 2)
      (continuous_const.mul ((W1p.gradientL.continuous.norm).fun_pow 2))) fun φ ↦ ?_
  let v := W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  rw [hnorm_eq v, W1p.gradientL_apply]
  let X := WithLp 2 (ℝ × E)
  let u : X → ℝ := φ
  have hu : ContDiff ℝ 1 u := φ.contDiff.of_le (by simp)
  have hsupp : HasCompactSupport u := φ.hasCompactSupport
  have hv_ae : W1p.value v =ᵐ[volume.restrict H] u := by
    refine (W1p.value_restrictL_ae le_top _).trans ?_
    rw [W1p.value_ofTestFunctionₗ]
    have hφ := testFunctionLp_apply_ae (mu := (volume : Measure X)) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have hv_shift_ae : (fun z ↦ W1p.value v ((graphFlattening s hs).symm z))
      =ᵐ[volume.restrict H] fun z ↦ u ((graphFlattening s hs).symm z) :=
    ae_of_ae_map (graphFlattening s hs).symm.continuous.measurable.aemeasurable
      (hv_ae.filter_mono (ae_mono (map_graphFlattening_symm_restrict_le hs hs_nn)))
  have hg_ae : W1p.gradient v =ᵐ[volume.restrict H] ∇ u := by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    have hφ := gradientTestFunctionLp_apply_ae (mu := (volume : Measure X)) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have hgrad_norm : ‖W1p.gradient v‖ ^ 2 = ∫ x in H, ‖fderiv ℝ u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, _root_.gradient, LinearIsometryEquiv.norm_map]
  have hdu2_int : Integrable (fun x : X ↦ ‖fderiv ℝ u x‖ ^ 2) volume :=
    ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      ((hsupp.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero))
  have hdu2_prod : Integrable (fun p : ℝ × E ↦ ‖fderiv ℝ u (WithLp.toLp 2 p)‖ ^ 2)
      (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E).integrable_comp hdu2_int.aestronglyMeasurable
      |>.mpr hdu2_int
  have hdu2_prodR : Integrable (fun p : ℝ × E ↦ ‖fderiv ℝ u (WithLp.toLp 2 p)‖ ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hdu2_prod.integrableOn
  have hdiff_int : Integrable (fun z : X ↦ (u ((graphFlattening s hs).symm z) - u z) ^ 2)
      (volume.restrict H) := by
    have hmem : MemLp (fun z : X ↦ u ((graphFlattening s hs).symm z) - u z) 2
        (volume.restrict H) := by
      refine (Lp.memLp (P (W1p.value v) - W1p.value v)).ae_eq ?_
      filter_upwards [Lp.coeFn_sub (P (W1p.value v)) (W1p.value v),
        halfSpaceShiftL_ae hs hs_nn (W1p.value v), hv_shift_ae, hv_ae] with z h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    exact hmem.integrable_sq
  have hpre : (WithLp.toLp 2 : ℝ × E → X) ⁻¹' H = Ioi (0 : ℝ) ×ˢ (univ : Set E) := by
    ext ⟨t, y⟩; simp [H, mem_normalHalfSpace]
  have hmp : MeasurePreserving (WithLp.toLp 2 : ℝ × E → X)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) (volume.restrict H) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← hpre]
    exact (WithLp.volume_preserving_toLp ℝ E).restrict_preimage
      (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hdiff_prod : Integrable (fun p : ℝ × E ↦
        (u (WithLp.toLp 2 (p.1 + s p.2, p.2)) - u (WithLp.toLp 2 p)) ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (hmp.integrable_comp_of_integrable hdiff_int).congr (Eventually.of_forall fun p ↦ by
      simp only [Function.comp_apply, graphFlattening_symm_apply, WithLp.toLp_fst,
        WithLp.toLp_snd])
  have hslice : ∀ y : E,
      ∫ t : ℝ in Ioi (0 : ℝ), (u (WithLp.toLp 2 (t + s y, y)) - u (WithLp.toLp 2 (t, y))) ^ 2 ≤
        c ^ 2 * ∫ t : ℝ in Ioi (0 : ℝ), ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ ^ 2 := fun y ↦ by
    have hpath : ContDiff ℝ 1 (fun r : ℝ ↦ WithLp.toLp 2 (r, y)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    let g : ℝ → ℝ := fun r ↦ u (WithLp.toLp 2 (r, y))
    let g' : ℝ → ℝ := fun r ↦ fderiv ℝ u (WithLp.toLp 2 (r, y)) (WithLp.toLp 2 (1, (0 : E)))
    have hg'_cont : Continuous g' :=
      ((hu.continuous_fderiv one_ne_zero).comp hpath.continuous).clm_apply continuous_const
    have hgd : ∀ r : ℝ, HasDerivAt g (g' r) r := fun r ↦ by
      have hp : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (τ, y))
          (WithLp.toLp 2 (1, (0 : E))) r :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt r
          ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))
      exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hp
    have he : IsClosedEmbedding (fun r : ℝ ↦ WithLp.toLp 2 (r, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
    let D : ℝ → ℝ := fun r ↦ ‖fderiv ℝ u (WithLp.toLp 2 (r, y))‖ ^ 2
    have hD_cont : Continuous D :=
      ((hu.continuous_fderiv one_ne_zero).comp hpath.continuous).norm.pow 2
    have hD_supp : HasCompactSupport D :=
      ((hsupp.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero)).comp_isClosedEmbedding he
    have hD_int : Integrable D volume := hD_cont.integrable_of_hasCompactSupport hD_supp
    have hpt_t : ∀ t : ℝ, (g (t + s y) - g t) ^ 2 ≤ c * ∫ τ in Ioc (0 : ℝ) c, D (t + τ) :=
      fun t ↦ by
        have hsy0 : 0 ≤ s y := (hs_bd y).1
        have hsyc : s y ≤ c := (hs_bd y).2
        have hftc : g (t + s y) - g t = ∫ r in t..(t + s y), g' r :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hgd r)
            (hg'_cont.intervalIntegrable t (t + s y))).symm
        rw [hftc]
        have hcs := sq_intervalIntegral_le hg'_cont (by linarith : t ≤ t + s y)
        rw [add_sub_cancel_left] at hcs
        have hg'2_le : ∀ r : ℝ, (g' r) ^ 2 ≤ D r := fun r ↦ by
          have h1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by
            rw [WithLp.prod_norm_eq_of_L2]; simp
          have hb := (fderiv ℝ u (WithLp.toLp 2 (r, y))).le_opNorm
            (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
          rw [h1, mul_one, Real.norm_eq_abs] at hb
          dsimp only [g', D]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        have hmono : ∫ r in t..(t + s y), (g' r) ^ 2 ≤ ∫ r in t..(t + s y), D r :=
          intervalIntegral.integral_mono_on (by linarith)
            ((hg'_cont.pow 2).intervalIntegrable t (t + s y))
            (hD_cont.intervalIntegrable t (t + s y)) fun r _ ↦ hg'2_le r
        have hshift : ∫ r in t..(t + s y), D r = ∫ τ in (0 : ℝ)..(s y), D (t + τ) := by
          have := intervalIntegral.integral_comp_add_left D t (a := (0 : ℝ)) (b := s y)
          rw [add_zero] at this
          exact this.symm
        have hle_c : ∫ τ in (0 : ℝ)..(s y), D (t + τ) ≤ ∫ τ in Ioc (0 : ℝ) c, D (t + τ) := by
          rw [intervalIntegral.integral_of_le hsy0]
          exact setIntegral_mono_set
            ((hD_cont.comp (continuous_const.add continuous_id)).integrableOn_Ioc)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hsyc⟩)
        calc (∫ r in t..(t + s y), g' r) ^ 2
            ≤ s y * ∫ r in t..(t + s y), (g' r) ^ 2 := hcs
          _ ≤ s y * ∫ r in t..(t + s y), D r := mul_le_mul_of_nonneg_left hmono hsy0
          _ = s y * ∫ τ in (0 : ℝ)..(s y), D (t + τ) := by rw [hshift]
          _ ≤ c * ∫ τ in Ioc (0 : ℝ) c, D (t + τ) :=
              mul_le_mul hsyc hle_c
                (intervalIntegral.integral_nonneg hsy0 fun _ _ ↦ sq_nonneg _) hc
    have hprod_D : Integrable (fun p : ℝ × ℝ ↦ D (p.1 + p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) c))) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ D (p.1 + p.2))
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) c))) :=
        (hD_cont.comp continuous_add).aestronglyMeasurable
      refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun τ ↦ ?_, ?_⟩
      · exact (hD_int.comp_add_right τ).integrableOn
      · have hbd : ∀ τ : ℝ, ‖∫ t in Ioi (0 : ℝ), ‖D (t + τ)‖‖ ≤ ∫ r : ℝ, D r := fun τ ↦ by
          have hnorm_eq : (fun t ↦ ‖D (t + τ)‖) = fun t ↦ D (t + τ) :=
            funext fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)
          rw [hnorm_eq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          calc ∫ t in Ioi (0 : ℝ), D (t + τ)
              ≤ ∫ t : ℝ, D (t + τ) :=
                setIntegral_le_integral (hD_int.comp_add_right τ)
                  (Eventually.of_forall fun _ ↦ sq_nonneg _)
            _ = ∫ r : ℝ, D r := integral_add_right_eq_self D τ
        exact (integrable_const (∫ r : ℝ, D r)).mono'
          ((hD_cont.comp continuous_add).norm.stronglyMeasurable.integral_prod_left
            |>.aestronglyMeasurable)
          (Eventually.of_forall hbd)
    have hswap : (∫ t in Ioi (0 : ℝ), ∫ τ in Ioc (0 : ℝ) c, D (t + τ)) =
        ∫ τ in Ioc (0 : ℝ) c, ∫ t in Ioi (0 : ℝ), D (t + τ) :=
      integral_integral_swap hprod_D
    have htau_le : ∀ τ ∈ Ioc (0 : ℝ) c,
        ∫ t in Ioi (0 : ℝ), D (t + τ) ≤ ∫ r in Ioi (0 : ℝ), D r := fun τ hτ ↦ by
      have hchg : ∫ t in Ioi (0 : ℝ), D (t + τ) = ∫ r in Ioi τ, D r := by
        have h1 := integral_add_right_eq_self (μ := volume) (fun r ↦ (Ioi τ).indicator D r) τ
        have h2 : (fun t ↦ (Ioi τ).indicator D (t + τ)) =
            (Ioi (0 : ℝ)).indicator (fun t ↦ D (t + τ)) := by
          ext t
          by_cases ht : 0 < t
          · rw [indicator_of_mem (show τ < t + τ by linarith), indicator_of_mem ht]
          · rw [indicator_of_notMem (show ¬ τ < t + τ by linarith), indicator_of_notMem ht]
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← h2, h1]
      rw [hchg]
      exact setIntegral_mono_set hD_int.integrableOn
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hr ↦ lt_trans hτ.1 hr)
    have hint_c : ∫ τ in Ioc (0 : ℝ) c, ∫ t in Ioi (0 : ℝ), D (t + τ) ≤
        c * ∫ r in Ioi (0 : ℝ), D r := by
      calc ∫ τ in Ioc (0 : ℝ) c, ∫ t in Ioi (0 : ℝ), D (t + τ)
          ≤ ∫ _ in Ioc (0 : ℝ) c, ∫ r in Ioi (0 : ℝ), D r :=
            setIntegral_mono_on hprod_D.integral_prod_right
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc htau_le
        _ = c * ∫ r in Ioi (0 : ℝ), D r := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hc, sub_zero]
    calc ∫ t in Ioi (0 : ℝ), (g (t + s y) - g t) ^ 2
        ≤ ∫ t in Ioi (0 : ℝ), c * ∫ τ in Ioc (0 : ℝ) c, D (t + τ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (hprod_D.integral_prod_left.const_mul c) (Eventually.of_forall hpt_t)
      _ = c * ∫ t in Ioi (0 : ℝ), ∫ τ in Ioc (0 : ℝ) c, D (t + τ) := integral_const_mul _ _
      _ = c * ∫ τ in Ioc (0 : ℝ) c, ∫ t in Ioi (0 : ℝ), D (t + τ) := by rw [hswap]
      _ ≤ c * (c * ∫ r in Ioi (0 : ℝ), D r) := mul_le_mul_of_nonneg_left hint_c hc
      _ = c ^ 2 * ∫ r in Ioi (0 : ℝ), D r := by ring
  have hL_fub : ∫ z in H, (W1p.value v ((graphFlattening s hs).symm z) - W1p.value v z) ^ 2 =
      ∫ y : E, ∫ t : ℝ in Ioi (0 : ℝ),
        (u (WithLp.toLp 2 (t + s y, y)) - u (WithLp.toLp 2 (t, y))) ^ 2 := by
    have h1 : ∫ z in H, (W1p.value v ((graphFlattening s hs).symm z) - W1p.value v z) ^ 2 =
        ∫ z in H, (u ((graphFlattening s hs).symm z) - u z) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hv_shift_ae, hv_ae] with z h1 h2; rw [h1, h2]
    rw [h1, ← hmp.integral_comp (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
      (fun z ↦ (u ((graphFlattening s hs).symm z) - u z) ^ 2)]
    have h2 : (∫ p : ℝ × E,
          (u ((graphFlattening s hs).symm (WithLp.toLp 2 p)) - u (WithLp.toLp 2 p)) ^ 2
          ∂(volume.restrict (Ioi (0 : ℝ))).prod volume) =
        ∫ p : ℝ × E, (u (WithLp.toLp 2 (p.1 + s p.2, p.2)) - u (WithLp.toLp 2 p)) ^ 2
          ∂(volume.restrict (Ioi (0 : ℝ))).prod volume :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by
        simp only [graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd])
    rw [h2, integral_prod_symm _ hdiff_prod]
  have hR_fub : ∫ y : E, ∫ t : ℝ in Ioi (0 : ℝ), ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ ^ 2 =
      ‖W1p.gradient v‖ ^ 2 := by
    rw [← integral_prod_symm _ hdu2_prodR,
      hmp.integral_comp (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
        (fun x ↦ ‖fderiv ℝ u x‖ ^ 2), ← hgrad_norm]
  rw [hL_fub, ← hR_fub, ← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (hdu2_prodR.integral_prod_right.const_mul (c ^ 2)) (Eventually.of_forall hslice)

end HalfSpaceEstimates

end TauCeti
