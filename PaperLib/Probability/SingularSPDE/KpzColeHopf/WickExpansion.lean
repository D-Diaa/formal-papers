module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WienerChaos

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Iterated Walsh Integrals and Wick Exponential Chaos Expansion

Connects the ordered multiple Wiener–Itô integrals `orderedWienerIntegral` to the Walsh stochastic
integral on $(0, T]^{n+1}$ and establishes the Cameron–Martin $L^2(\mu)$ chaos expansion of the
Wick exponential $\exp(W(\varphi) - \frac{1}{2}\|\varphi\|_{L^2}^2)$.

## Main declarations

* `walsh_eq_orderedWienerIntegral_succ`.
* `wickExpFun`, `integral_exp_mul_whiteNoise`, `memLp_two_wickExpFun`,
  `integral_wickExpFun_mul_orderedRectOutFun`, `wickExp_hasSum_orderedWienerIntegral`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section IteratedWalsh

private lemma walsh_inner_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J)
    {H₁ H₂ : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ}
    (h₁ : IsTorusPredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsTorusPredictableWalshIntegrand μ ℱ T H₂) :
    ∫ om, J H₁ om * J H₂ om ∂μ =
      ∫ p, H₁ p.1 p.2 * H₂ p.1 p.2 ∂((torusSpaceTimeMeasure 1).prod μ) := by
  have hsub := isTorusPredictableWalshIntegrand_sub h₁ h₂
  have hJ1 := (hJ.isometry H₁ h₁).1
  have hJ2 := (hJ.isometry H₂ h₂).1
  have hI1 := (hJ.isometry H₁ h₁).2.2
  have hI2 := (hJ.isometry H₂ h₂).2.2
  have hIs := (hJ.isometry (H₁ - H₂) hsub).2.2
  have hae_sub : (fun om ↦ (J (H₁ - H₂) om) ^ 2) =ᵐ[μ] fun om ↦ (J H₁ om - J H₂ om) ^ 2 := by
    filter_upwards [walsh_map_sub hJ h₁ h₂] with om hom
    rw [hom, Pi.sub_apply]
  have hL : ∫ om, (J H₁ om - J H₂ om) ^ 2 ∂μ =
      ∫ om, (J H₁ om) ^ 2 ∂μ - 2 * ∫ om, J H₁ om * J H₂ om ∂μ + ∫ om, (J H₂ om) ^ 2 ∂μ := by
    have h1 : (fun om ↦ (J H₁ om - J H₂ om) ^ 2) =
        fun om ↦ ((J H₁ om) ^ 2 - 2 * (J H₁ om * J H₂ om)) + (J H₂ om) ^ 2 := by ext om; ring
    have h12 : Integrable (fun om ↦ J H₁ om * J H₂ om) μ := hJ1.integrable_mul hJ2
    have hsub1 : Integrable (fun om ↦ (J H₁ om) ^ 2 - 2 * (J H₁ om * J H₂ om)) μ :=
      hJ1.integrable_sq.sub (h12.const_mul 2)
    rw [h1, integral_add hsub1 hJ2.integrable_sq, integral_sub hJ1.integrable_sq (h12.const_mul 2),
      integral_const_mul]
  have hR : ∫ p, (H₁ p.1 p.2 - H₂ p.1 p.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ) =
      ∫ p, (H₁ p.1 p.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ) -
        2 * ∫ p, H₁ p.1 p.2 * H₂ p.1 p.2 ∂((torusSpaceTimeMeasure 1).prod μ) +
        ∫ p, (H₂ p.1 p.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ) := by
    have h1 : (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ (H₁ p.1 p.2 - H₂ p.1 p.2) ^ 2) =
        fun p ↦ ((H₁ p.1 p.2) ^ 2 - 2 * (H₁ p.1 p.2 * H₂ p.1 p.2)) + (H₂ p.1 p.2) ^ 2 := by
      ext p; ring
    have hM1 : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ H₁ p.1 p.2) 2
        ((torusSpaceTimeMeasure 1).prod μ) := h₁.choose
    have hM2 : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ H₂ p.1 p.2) 2
        ((torusSpaceTimeMeasure 1).prod μ) := h₂.choose
    have hM12 : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ H₁ p.1 p.2 * H₂ p.1 p.2)
        ((torusSpaceTimeMeasure 1).prod μ) := hM1.integrable_mul hM2
    have hsubM : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
        (H₁ p.1 p.2) ^ 2 - 2 * (H₁ p.1 p.2 * H₂ p.1 p.2))
        ((torusSpaceTimeMeasure 1).prod μ) := hM1.integrable_sq.sub (hM12.const_mul 2)
    rw [h1, integral_add hsubM hM2.integrable_sq,
      integral_sub hM1.integrable_sq (hM12.const_mul 2), integral_const_mul]
  rw [integral_congr_ae hae_sub, hL] at hIs
  change _ = ∫ p, (H₁ p.1 p.2 - H₂ p.1 p.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ) at hIs
  rw [hR, hI1, hI2] at hIs
  linarith

private def clampOrderedRect (T : ℝ) {n : ℕ} (r : OrderedRect n) : OrderedRect n where
  a k := max 0 (min T (r.a k))
  b k := max 0 (min T (r.b k))
  φ := r.φ
  hab k := max_le_max_left 0 (min_le_min_left T (r.hab k))
  hord i j hij := max_le_max_left 0 (min_le_min_left T (r.hord i j hij))
  hφ := r.hφ

private lemma clampOrderedRect_fun {T : ℝ} {n : ℕ} (r : OrderedRect n)
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    orderedRectFun (clampOrderedRect T r) z =
      (if ∀ k : Fin n, 0 < (z k).1 ∧ (z k).1 ≤ T then 1 else 0) * orderedRectFun r z := by
  have h1d : ∀ a b t : ℝ, (max 0 (min T a) < t ∧ t ≤ max 0 (min T b)) ↔
      (0 < t ∧ t ≤ T) ∧ (a < t ∧ t ≤ b) := fun a b t ↦ by
    constructor
    · rintro ⟨h1, h2⟩
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) h1
      have hminb : t ≤ min T b := by
        rcases max_cases (0 : ℝ) (min T b) with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith [heq ▸ h2]
        · exact heq ▸ h2
      have hmina : min T a < t := lt_of_le_of_lt (le_max_right _ _) h1
      have ha : a < t := by
        rcases min_cases T a with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith [heq ▸ hmina, hminb.trans (min_le_left T b)]
        · exact heq ▸ hmina
      exact ⟨⟨ht0, hminb.trans (min_le_left T b)⟩, ⟨ha, hminb.trans (min_le_right T b)⟩⟩
    · rintro ⟨⟨ht0, htT⟩, ⟨ha, hb⟩⟩
      exact ⟨max_lt ht0 ((min_le_right T a).trans_lt ha),
        le_max_of_le_right (le_min htT hb)⟩
  split_ifs with hz
  · rw [one_mul, orderedRectFun_apply, orderedRectFun_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [clampOrderedRect, rectKernel_apply, h1d, hz k, true_and]
  · rw [zero_mul, orderedRectFun_apply]
    push Not at hz
    obtain ⟨k₀, hk₀⟩ := hz
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    have hnot : ¬ (max 0 (min T (r.a k₀)) < (z k₀).1 ∧ (z k₀).1 ≤ max 0 (min T (r.b k₀))) := by
      rw [h1d]; rintro ⟨⟨h1, h2⟩, _⟩; exact not_le.mpr (hk₀ h1) h2
    simp only [clampOrderedRect, rectKernel_apply, hnot, ↓reduceIte]

/-- Iterated Walsh integral identity: if $H$ is predictable and its slice $H(u, \cdot)$ agrees a.e.
with $I_n^{\mathrm{ord}}(f(\cdot, u))$ for a.e. $u$, then the Walsh integral $J(H)$ agrees a.e. with
$I_{n+1}^{\mathrm{ord}}(f)$. -/
theorem walsh_eq_orderedWienerIntegral_succ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 ≤ T)
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J) (n : ℕ)
    {f : (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ}
    (hf : MemLp f 2 (orderedSimplexMeasure (n + 1)))
    (hf_supp : ∀ z, (∃ k : Fin (n + 1), ¬ (0 < (z k).1 ∧ (z k).1 ≤ T)) → f z = 0)
    {H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ}
    (hH_pred : IsTorusPredictableWalshIntegrand μ ℱ T H)
    (hH_slice : ∀ᵐ u ∂torusSpaceTimeMeasure 1,
      ∃ hfu : MemLp (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
          if ∀ k : Fin n, (w k).1 < u.1 then f (Fin.snoc w u) else 0) 2 (orderedSimplexMeasure n),
        H u =ᵐ[μ] orderedWienerIntegral hJ.whiteNoise n (hfu.toLp _)) :
    J H =ᵐ[μ] orderedWienerIntegral hJ.whiteNoise (n + 1) (hf.toLp f) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let X : Lp ℝ 2 μ := (hJ.isometry H hH_pred).1.toLp (J H)
  let Y : Lp ℝ 2 μ := orderedWienerIntegral hJ.whiteNoise (n + 1) (hf.toLp f)
  have hnorm_eq : ‖X‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [norm_sq_toLp_eq_integral_sq (hJ.isometry H hH_pred).1, (hJ.isometry H hH_pred).2.2]
    rw [LinearIsometry.norm_map, norm_sq_toLp_eq_integral_sq hf,
      integral_orderedSimplex_succ n hf.integrable_sq]
    have hprod_int : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ (H p.1 p.2) ^ 2)
        ((torusSpaceTimeMeasure 1).prod μ) := hH_pred.choose.integrable_sq
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae ?_
    filter_upwards [hH_slice] with u ⟨hfu, hHu⟩
    have hsq1 : ∫ om, (H u om) ^ 2 ∂μ =
        ‖orderedWienerIntegral hJ.whiteNoise n (hfu.toLp _)‖ ^ 2 := by
      have hae : (fun om ↦ (H u om) ^ 2) =ᵐ[μ]
          fun om ↦ (orderedWienerIntegral hJ.whiteNoise n (hfu.toLp _) om) ^ 2 := by
        filter_upwards [hHu] with om hom; rw [hom]
      rw [integral_congr_ae hae]
      have hlp := Lp.memLp (orderedWienerIntegral hJ.whiteNoise n (hfu.toLp _))
      have heq : hlp.toLp _ = orderedWienerIntegral hJ.whiteNoise n (hfu.toLp _) :=
        Lp.ext hlp.coeFn_toLp
      conv_rhs => rw [← heq]
      rw [norm_sq_toLp_eq_integral_sq hlp]
    rw [hsq1, LinearIsometry.norm_map, norm_sq_toLp_eq_integral_sq hfu]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; split_ifs <;> simp
  have hinner_clamp : ∀ r : OrderedRect (n + 1),
      ⟪X, orderedRectOutLp hJ.whiteNoise (n + 1) (clampOrderedRect T r)⟫ =
        ⟪Y, orderedRectOutLp hJ.whiteNoise (n + 1) (clampOrderedRect T r)⟫ := fun r ↦ by
    let rc := clampOrderedRect T r
    have ha_nn : 0 ≤ rc.a (Fin.last n) := le_max_left _ _
    have hb_le : rc.b (Fin.last n) ≤ T := max_le hT (min_le_left _ _)
    have hinit_causal : ∀ k : Fin n, ∃ Z : Ω → ℝ, Measurable[ℱ (rc.a (Fin.last n))] Z ∧
        W (rectKernel (rc.a k.castSucc) (rc.b k.castSucc) (rc.φ k.castSucc)) =ᵐ[μ] Z := fun k ↦ by
      refine hJ.causal_past (rc.a (Fin.last n)) ha_nn _
        (memLp_rectKernel _ _ (rc.hφ k.castSucc)) fun z hz ↦ ?_
      have hbk : rc.b k.castSucc ≤ rc.a (Fin.last n) :=
        rc.hord k.castSucc (Fin.last n) k.castSucc_lt_last
      simp [rectKernel_apply, not_le.mpr (lt_of_le_of_lt hbk hz)]
    choose Z hZm hZae using hinit_causal
    let Yinit : Ω → ℝ := fun om ↦ ∏ k : Fin n, Z k om
    have hYinit_m : Measurable[ℱ (rc.a (Fin.last n))] Yinit :=
      Finset.measurable_prod _ fun k _ ↦ hZm k
    have hYinit_ae : Yinit =ᵐ[μ] orderedRectOutFun W (orderedRectInit rc) := by
      filter_upwards [ae_all_iff.mpr hZae] with om hom
      simp only [Yinit, orderedRectOutFun_apply, orderedRectInit_a, orderedRectInit_b,
        orderedRectInit_φ]
      exact Finset.prod_congr rfl fun k _ ↦ (hom k).symm
    have hYinit_lp : MemLp Yinit 2 μ :=
      (memLp_orderedRectOutFun hJ.whiteNoise (orderedRectInit rc)).ae_eq hYinit_ae.symm
    let G : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ := fun u om ↦
      if rc.a (Fin.last n) < u.1 ∧ u.1 ≤ rc.b (Fin.last n) then
        rc.φ (Fin.last n) u.2 * Yinit om
      else 0
    have hG_pred : IsTorusPredictableWalshIntegrand μ ℱ T G :=
      isTorusPredictableWalshIntegrand_rect_memLp_two ha_nn (rc.hab (Fin.last n)) hb_le
        (rc.hφ (Fin.last n)) hYinit_m hYinit_lp
    have hJG : J G =ᵐ[μ] orderedRectOutFun W rc := by
      filter_upwards [walsh_rect_eq_memLp_two hJ ha_nn (rc.hab (Fin.last n)) hb_le
        (rc.hφ (Fin.last n)) hYinit_m hYinit_lp, hYinit_ae] with om h1 h2
      rw [h1, h2]
      simp only [orderedRectOutFun_apply, Fin.prod_univ_castSucc, orderedRectInit_a,
        orderedRectInit_b, orderedRectInit_φ]
    have hX_inner : ⟪X, orderedRectOutLp hJ.whiteNoise (n + 1) rc⟫ =
        ∫ u, rectKernel (rc.a (Fin.last n)) (rc.b (Fin.last n)) (rc.φ (Fin.last n)) u *
          (∫ om, H u om * orderedRectOutFun W (orderedRectInit rc) om ∂μ)
          ∂torusSpaceTimeMeasure 1 := by
      rw [L2.inner_def]
      have h1 : ∫ om, ⟪X om, orderedRectOutLp hJ.whiteNoise (n + 1) rc om⟫ ∂μ =
          ∫ om, J H om * J G om ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hJ.isometry H hH_pred).1.coeFn_toLp,
          orderedRectOutLp_coeFn hJ.whiteNoise (n + 1) rc, hJG] with om ho1 ho2 ho3
        simp only [X, ho1, ho2, ho3, Real.inner_apply]
      have hHG_int : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ H p.1 p.2 * G p.1 p.2)
          ((torusSpaceTimeMeasure 1).prod μ) := hH_pred.choose.integrable_mul hG_pred.choose
      rw [h1, walsh_inner_eq hJ hH_pred hG_pred, integral_prod _ hHG_int]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have hGu : (fun om ↦ H u om * G u om) =ᵐ[μ]
          fun om ↦ rectKernel (rc.a (Fin.last n)) (rc.b (Fin.last n)) (rc.φ (Fin.last n)) u *
            (H u om * orderedRectOutFun W (orderedRectInit rc) om) := by
        filter_upwards [hYinit_ae] with om hom
        dsimp only [G]; rw [rectKernel_apply]
        by_cases hu : rc.a (Fin.last n) < u.1 ∧ u.1 ≤ rc.b (Fin.last n)
        · simp only [hu, and_self, ↓reduceIte]; rw [hom]; ring
        · simp [hu]
      dsimp only
      rw [integral_congr_ae hGu, integral_const_mul]
    rw [hX_inner]
    have hY_inner : ⟪Y, orderedRectOutLp hJ.whiteNoise (n + 1) rc⟫ =
        ∫ z, f z * orderedRectFun rc z ∂orderedSimplexMeasure (n + 1) := by
      rw [← orderedWienerIntegral_orderedRectLp hJ.whiteNoise (n + 1) rc,
        LinearIsometry.inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, orderedRectLp_coeFn (n + 1) rc] with z hz1 hz2
      simp only [hz1, hz2, Real.inner_apply]
    have hf_rect_int : Integrable (fun z ↦ f z * orderedRectFun rc z)
        (orderedSimplexMeasure (n + 1)) := hf.integrable_mul (memLp_orderedRectFun rc)
    rw [hY_inner, integral_orderedSimplex_succ n hf_rect_int]
    refine integral_congr_ae ?_
    filter_upwards [hH_slice] with u ⟨hfu, hHu⟩
    have hinner_u : ∫ om, H u om * orderedRectOutFun W (orderedRectInit rc) om ∂μ =
        ∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then f (Fin.snoc w u) else 0) *
          orderedRectFun (orderedRectInit rc) w ∂orderedSimplexMeasure n := by
      have h1 : ∫ om, H u om * orderedRectOutFun W (orderedRectInit rc) om ∂μ =
          ⟪orderedWienerIntegral hJ.whiteNoise n (hfu.toLp _),
            orderedWienerIntegral hJ.whiteNoise n (orderedRectLp n (orderedRectInit rc))⟫ := by
        rw [orderedWienerIntegral_orderedRectLp, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hHu,
          orderedRectOutLp_coeFn hJ.whiteNoise n (orderedRectInit rc)] with om h1 h2
        simp only [h1, h2, Real.inner_apply]
      rw [h1, LinearIsometry.inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfu.coeFn_toLp,
        orderedRectLp_coeFn n (orderedRectInit rc)] with w h1 h2
      simp only [h1, h2, Real.inner_apply]
    rw [hinner_u, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hsnoc_rect : orderedRectFun rc (Fin.snoc w u) =
        orderedRectFun (orderedRectInit rc) w *
          rectKernel (rc.a (Fin.last n)) (rc.b (Fin.last n)) (rc.φ (Fin.last n)) u := by
      simp only [orderedRectFun_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        orderedRectInit_a, orderedRectInit_b, orderedRectInit_φ]
    dsimp only; split_ifs <;> [rw [hsnoc_rect]; simp]
    ring
  have hinner_XY : ⟪X, Y⟫ = ‖Y‖ ^ 2 := by
    have happrox : ∀ ε > 0, ∃ c : OrderedRect (n + 1) →₀ ℝ,
        ‖Finsupp.linearCombination ℝ (orderedRectLp (n + 1)) c - hf.toLp f‖ < ε := fun ε hε ↦ by
      have hmem := denseRange_orderedRectSpan (n + 1) (hf.toLp f)
      obtain ⟨_, ⟨c, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
      exact ⟨c, by rwa [dist_comm, dist_eq_norm] at hdist⟩
    have hclamp_le : ∀ c : OrderedRect (n + 1) →₀ ℝ,
        ‖Finsupp.linearCombination ℝ (fun r ↦ orderedRectLp (n + 1) (clampOrderedRect T r)) c -
          hf.toLp f‖ ≤
          ‖Finsupp.linearCombination ℝ (orderedRectLp (n + 1)) c - hf.toLp f‖ := fun c ↦ by
      let u₁ := Finsupp.linearCombination ℝ (fun r ↦ orderedRectLp (n + 1) (clampOrderedRect T r)) c
      let u₂ := Finsupp.linearCombination ℝ (orderedRectLp (n + 1)) c
      have hsq : ‖u₁ - hf.toLp f‖ ^ 2 ≤ ‖u₂ - hf.toLp f‖ ^ 2 := by
        have h1 : ‖u₁ - hf.toLp f‖ ^ 2 =
            ∫ z, ((u₁ - hf.toLp f : Lp ℝ 2 (orderedSimplexMeasure (n + 1))) z) ^ 2
              ∂orderedSimplexMeasure (n + 1) := by
          have hlp := Lp.memLp (u₁ - hf.toLp f)
          have heq : hlp.toLp _ = u₁ - hf.toLp f := Lp.ext hlp.coeFn_toLp
          conv_lhs => rw [← heq]
          rw [norm_sq_toLp_eq_integral_sq hlp]
        have h2 : ‖u₂ - hf.toLp f‖ ^ 2 =
            ∫ z, ((u₂ - hf.toLp f : Lp ℝ 2 (orderedSimplexMeasure (n + 1))) z) ^ 2
              ∂orderedSimplexMeasure (n + 1) := by
          have hlp := Lp.memLp (u₂ - hf.toLp f)
          have heq : hlp.toLp _ = u₂ - hf.toLp f := Lp.ext hlp.coeFn_toLp
          conv_lhs => rw [← heq]
          rw [norm_sq_toLp_eq_integral_sq hlp]
        rw [h1, h2]
        refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
        have hu1 : (u₁ : (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ) =ᵐ[
            orderedSimplexMeasure (n + 1)]
            fun z ↦ ∑ r ∈ c.support, c r * orderedRectFun (clampOrderedRect T r) z := by
          have hs := Lp.coeFn_finsetSum c.support
            (fun r ↦ c r • orderedRectLp (n + 1) (clampOrderedRect T r))
          have hsm : ∀ r ∈ c.support, (c r • orderedRectLp (n + 1) (clampOrderedRect T r) :
              Lp ℝ 2 (orderedSimplexMeasure (n + 1))) =ᵐ[orderedSimplexMeasure (n + 1)]
              fun z ↦ c r * orderedRectFun (clampOrderedRect T r) z := fun r _ ↦ by
            filter_upwards [Lp.coeFn_smul (c r) (orderedRectLp (n + 1) (clampOrderedRect T r)),
              orderedRectLp_coeFn (n + 1) (clampOrderedRect T r)] with z hz1 hz2
            simp [hz1, hz2]
          filter_upwards [hs, (ae_ball_iff c.support.countable_toSet).mpr hsm] with z hz1 hz2
          dsimp only [u₁, Finsupp.linearCombination_apply, Finsupp.sum]
          rw [hz1, Finset.sum_apply]
          exact Finset.sum_congr rfl fun r hr ↦ hz2 r hr
        have hu2 : (u₂ : (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ) =ᵐ[
            orderedSimplexMeasure (n + 1)]
            fun z ↦ ∑ r ∈ c.support, c r * orderedRectFun r z := by
          have hs := Lp.coeFn_finsetSum c.support (fun r ↦ c r • orderedRectLp (n + 1) r)
          have hsm : ∀ r ∈ c.support, (c r • orderedRectLp (n + 1) r :
              Lp ℝ 2 (orderedSimplexMeasure (n + 1))) =ᵐ[orderedSimplexMeasure (n + 1)]
              fun z ↦ c r * orderedRectFun r z := fun r _ ↦ by
            filter_upwards [Lp.coeFn_smul (c r) (orderedRectLp (n + 1) r),
              orderedRectLp_coeFn (n + 1) r] with z hz1 hz2
            simp [hz1, hz2]
          filter_upwards [hs, (ae_ball_iff c.support.countable_toSet).mpr hsm] with z hz1 hz2
          dsimp only [u₂, Finsupp.linearCombination_apply, Finsupp.sum]
          rw [hz1, Finset.sum_apply]
          exact Finset.sum_congr rfl fun r hr ↦ hz2 r hr
        filter_upwards [Lp.coeFn_sub u₁ (hf.toLp f), Lp.coeFn_sub u₂ (hf.toLp f),
          hu1, hu2, hf.coeFn_toLp] with z hs1 hs2 hz1 hz2 hfz
        rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, hz1, hz2, hfz]
        by_cases hbox : ∀ k : Fin (n + 1), 0 < (z k).1 ∧ (z k).1 ≤ T
        · have heq : (∑ r ∈ c.support, c r * orderedRectFun (clampOrderedRect T r) z) =
              ∑ r ∈ c.support, c r * orderedRectFun r z :=
            Finset.sum_congr rfl fun r _ ↦ by
              simp only [clampOrderedRect_fun, hbox, and_self, implies_true, ↓reduceIte, one_mul]
          rw [heq]
        · push Not at hbox
          obtain ⟨k₀, hk₀⟩ := hbox
          have hf0 : f z = 0 := hf_supp z ⟨k₀, fun h ↦ not_le.mpr (hk₀ h.1) h.2⟩
          have h0 : (∑ r ∈ c.support, c r * orderedRectFun (clampOrderedRect T r) z) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              have hnot : ¬ (∀ k : Fin (n + 1), 0 < (z k).1 ∧ (z k).1 ≤ T) :=
                fun h ↦ not_le.mpr (hk₀ (h k₀).1) (h k₀).2
              simp only [clampOrderedRect_fun, hnot, ↓reduceIte, zero_mul, mul_zero]
          rw [h0, hf0, sub_self, zero_pow two_ne_zero]
          exact sq_nonneg _
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
    have hdiff_le : ∀ ε > 0, |⟪X, Y⟫ - ‖Y‖ ^ 2| ≤ (‖X‖ + ‖Y‖) * ε := fun ε hε ↦ by
      obtain ⟨c, hc⟩ := happrox ε hε
      let u := Finsupp.linearCombination ℝ (fun r ↦ orderedRectLp (n + 1) (clampOrderedRect T r)) c
      let Z := orderedWienerIntegral hJ.whiteNoise (n + 1) u
      have hXZ : ⟪X, Z⟫ = ⟪Y, Z⟫ := by
        simp only [Z, u, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          inner_sum, real_inner_smul_right, orderedWienerIntegral_orderedRectLp, hinner_clamp]
      have hZY : ‖Y - Z‖ < ε := by
        have h1 : Y - Z = orderedWienerIntegral hJ.whiteNoise (n + 1) (hf.toLp f - u) := by
          rw [map_sub]
        rw [h1, LinearIsometry.norm_map, norm_sub_rev]
        exact (hclamp_le c).trans_lt hc
      have hrew : ⟪X, Y⟫ - ‖Y‖ ^ 2 = ⟪X - Y, Y - Z⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, hXZ]
        ring
      rw [hrew]
      calc |⟪X - Y, Y - Z⟫| ≤ ‖X - Y‖ * ‖Y - Z‖ := abs_real_inner_le_norm (X - Y) (Y - Z)
        _ ≤ (‖X‖ + ‖Y‖) * ε := mul_le_mul (norm_sub_le X Y) hZY.le (norm_nonneg _) (by positivity)
    have h0 : |⟪X, Y⟫ - ‖Y‖ ^ 2| = 0 := by
      by_contra hne
      have hpos : 0 < |⟪X, Y⟫ - ‖Y‖ ^ 2| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have hlt := hdiff_le (|⟪X, Y⟫ - ‖Y‖ ^ 2| / (2 * (‖X‖ + ‖Y‖ + 1))) (by positivity)
      have hbd : (‖X‖ + ‖Y‖) * (|⟪X, Y⟫ - ‖Y‖ ^ 2| / (2 * (‖X‖ + ‖Y‖ + 1))) <
          |⟪X, Y⟫ - ‖Y‖ ^ 2| := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg X, norm_nonneg Y]
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  have hXY_eq : X = Y := by
    have hsq : ‖X - Y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm_eq, hinner_XY]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  filter_upwards [(hJ.isometry H hH_pred).1.coeFn_toLp] with om hom
  rw [← hom]
  exact congrArg (fun g : Lp ℝ 2 μ ↦ (g : Ω → ℝ) om) hXY_eq

end IteratedWalsh

section WickExponential

/-- Wick exponential $\mathcal{E}(\varphi) = \exp(W(\varphi) - \frac{1}{2} \|\varphi\|_{L^2}^2)$. -/
noncomputable def wickExpFun {Ω : Type*} (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ)
    (φ : ℝ × UnitAddTorus (Fin 1) → ℝ) (om : Ω) : ℝ :=
  Real.exp (W φ om - (∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1) / 2)

@[simp] lemma wickExpFun_apply {Ω : Type*} (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ)
    (φ : ℝ × UnitAddTorus (Fin 1) → ℝ) (om : Ω) :
    wickExpFun W φ om = Real.exp (W φ om - (∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1) / 2) := rfl

/-- Every white-noise evaluation $W(\varphi)$ has centered Gaussian law
$\mathcal{N}(0, \|\varphi\|_{L^2}^2)$. -/
lemma hasLaw_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1)) :
    HasLaw (W φ) (gaussianReal 0 (∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1).toNNReal) μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hgl := hW.isGaussianProcess.hasGaussianLaw_eval φ
  have hmap := hgl.map_eq_gaussianReal
  have hmean : ∫ om, W φ om ∂μ = 0 := hW.integral_eq_zero φ hφ
  have hvar : Var[W φ; μ] = ∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1 := by
    rw [variance_eq_integral (hW.memLp_two φ).aemeasurable, hmean]
    simp_rw [sub_zero, sq]
    exact hW.integral_mul_eq φ φ hφ hφ
  rw [hmean, hvar] at hmap
  exact ⟨hgl.aemeasurable, hmap⟩

lemma integral_exp_mul_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1)) (t : ℝ) :
    ∫ om, Real.exp (t * W φ om) ∂μ =
      Real.exp ((∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1) * t ^ 2 / 2) := by
  have hlaw := hasLaw_whiteNoise hW hφ
  have hmgf := mgf_gaussianReal hlaw t
  have hnn : 0 ≤ ∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1 := integral_nonneg fun _ ↦ sq_nonneg _
  simpa [mgf, Real.coe_toNNReal _ hnn] using hmgf

lemma integrable_exp_mul_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1)) (t : ℝ) :
    Integrable (fun om ↦ Real.exp (t * W φ om)) μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  rw [← mgf_pos_iff]
  change 0 < ∫ om, Real.exp (t * W φ om) ∂μ
  rw [integral_exp_mul_whiteNoise hW hφ t]
  exact Real.exp_pos _

lemma memLp_two_wickExpFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1)) :
    MemLp (wickExpFun W φ) 2 μ := by
  have hasm : AEStronglyMeasurable (wickExpFun W φ) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((hW.memLp_two φ).aestronglyMeasurable.sub aestronglyMeasurable_const)
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  have heq : (fun om ↦ (wickExpFun W φ om) ^ 2) = fun om ↦
      Real.exp (-(∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1)) * Real.exp (2 * W φ om) := by
    ext om
    simp only [wickExpFun_apply, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact (integrable_exp_mul_whiteNoise hW hφ 2).const_mul _

lemma integral_wickExpFun_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1)) :
    ∫ om, (wickExpFun W φ om) ^ 2 ∂μ =
      Real.exp (∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1) := by
  have heq : (fun om ↦ (wickExpFun W φ om) ^ 2) = fun om ↦
      Real.exp (-(∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1)) * Real.exp (2 * W φ om) := by
    ext om
    simp only [wickExpFun_apply, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [heq, integral_const_mul, integral_exp_mul_whiteNoise hW hφ 2, ← Real.exp_add]
  congr 1; ring

private lemma integral_exp_shift_mul_gaussianReal (c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, Real.exp (c * x - c ^ 2 * (v : ℝ) / 2) * x ∂(gaussianReal 0 v) = c * (v : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hshift : (fun x : ℝ ↦ gaussianPDFReal 0 v x • (Real.exp (c * x - c ^ 2 * (v : ℝ) / 2) * x)) =
      fun x : ℝ ↦ gaussianPDFReal (c * (v : ℝ)) v x • x := by
    ext x
    simp only [smul_eq_mul, gaussianPDFReal]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) *
        Real.exp (c * x - c ^ 2 * (v : ℝ) / 2) =
        Real.exp (-(x - c * (v : ℝ)) ^ 2 / (2 * (v : ℝ))) := by
      rw [← Real.exp_add]; congr 1; field_simp [hvpos.ne']; ring
    linear_combination (√(2 * Real.pi * (v : ℝ)))⁻¹ * x * hexp
  rw [hshift, ← integral_gaussianReal_eq_integral_smul hv]
  exact integral_id_gaussianReal

/-- Cameron–Martin inner product of a Wick exponential against any ordered white-noise rectangle. -/
theorem integral_wickExpFun_mul_orderedRectOutFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1))
    {n : ℕ} (r : OrderedRect n) :
    ∫ om, wickExpFun W φ om * orderedRectOutFun W r om ∂μ =
      ∏ k : Fin n, ∫ u, φ u * rectKernel (r.a k) (r.b k) (r.φ k) u ∂torusSpaceTimeMeasure 1 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let R : Fin n → ℝ × UnitAddTorus (Fin 1) → ℝ := fun k ↦ rectKernel (r.a k) (r.b k) (r.φ k)
  have hR_lp : ∀ k, MemLp (R k) 2 (torusSpaceTimeMeasure 1) :=
    fun k ↦ memLp_rectKernel (r.a k) (r.b k) (r.hφ k)
  have hR_orth : ∀ i j : Fin n, i ≠ j →
      ∫ u, R i u * R j u ∂torusSpaceTimeMeasure 1 = 0 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact rectKernel_disjoint_integral (r.hord i j hlt) (r.φ i) (r.φ j)
    · simp_rw [mul_comm (R i _)]
      exact rectKernel_disjoint_integral (r.hord j i hgt) (r.φ j) (r.φ i)
  let v : Fin n → ℝ := fun k ↦ ∫ u, (R k u) ^ 2 ∂torusSpaceTimeMeasure 1
  by_cases hv0 : ∃ k : Fin n, v k = 0
  · obtain ⟨k₀, hk₀⟩ := hv0
    have hR0 : R k₀ =ᵐ[torusSpaceTimeMeasure 1] 0 := by
      have h := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hR_lp k₀).integrable_sq).mp hk₀
      filter_upwards [h] with u hu
      exact sq_eq_zero_iff.mp hu
    have hWR0 : W (R k₀) =ᵐ[μ] 0 := by
      have hsq : ∫ om, (W (R k₀) om) ^ 2 ∂μ = 0 := by
        simp_rw [sq]
        have hk0' : ∫ u, R k₀ u * R k₀ u ∂torusSpaceTimeMeasure 1 = 0 := by
          simpa only [v, sq] using hk₀
        exact (hW.integral_mul_eq (R k₀) (R k₀) (hR_lp k₀) (hR_lp k₀)).trans hk0'
      have h := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hW.memLp_two (R k₀)).integrable_sq).mp hsq
      filter_upwards [h] with om hom
      exact sq_eq_zero_iff.mp hom
    have hlhs : ∫ om, wickExpFun W φ om * orderedRectOutFun W r om ∂μ = 0 := by
      have hae : (fun om ↦ wickExpFun W φ om * orderedRectOutFun W r om) =ᵐ[μ] 0 := by
        filter_upwards [hWR0] with om hom
        simp only [Pi.zero_apply, orderedRectOutFun_apply]
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hom, mul_zero]
      rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero]
    have hrhs : ∫ u, φ u * R k₀ u ∂torusSpaceTimeMeasure 1 = 0 := by
      have hae : (fun u ↦ φ u * R k₀ u) =ᵐ[torusSpaceTimeMeasure 1] 0 := by
        filter_upwards [hR0] with u hu; simp [hu]
      rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero]
    rw [hlhs, Finset.prod_eq_zero (Finset.mem_univ k₀) hrhs]
  · push Not at hv0
    let a : Fin n → ℝ := fun k ↦ ∫ u, φ u * R k u ∂torusSpaceTimeMeasure 1
    let c : Fin n → ℝ := fun k ↦ a k / v k
    let ψ : ℝ × UnitAddTorus (Fin 1) → ℝ := fun u ↦ φ u - ∑ k : Fin n, c k * R k u
    have hsum_lp : MemLp (fun u ↦ ∑ k : Fin n, c k * R k u) 2 (torusSpaceTimeMeasure 1) :=
      memLp_finsetSum _ fun k _ ↦ (hR_lp k).const_mul (c k)
    have hψ_lp : MemLp ψ 2 (torusSpaceTimeMeasure 1) := hφ.sub hsum_lp
    have hψ_orth : ∀ k : Fin n, ∫ u, ψ u * R k u ∂torusSpaceTimeMeasure 1 = 0 := fun k ↦ by
      have heq : (fun u ↦ ψ u * R k u) =
          fun u ↦ φ u * R k u - ∑ j : Fin n, c j * (R j u * R k u) := by
        ext u; dsimp only [ψ]; rw [sub_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hφR : Integrable (fun u ↦ φ u * R k u) (torusSpaceTimeMeasure 1) :=
        hφ.integrable_mul (hR_lp k)
      have hRR : ∀ j, Integrable (fun u ↦ c j * (R j u * R k u)) (torusSpaceTimeMeasure 1) :=
        fun j ↦ ((hR_lp j).integrable_mul (hR_lp k)).const_mul (c j)
      rw [heq, integral_sub hφR (integrable_finsetSum _ fun j _ ↦ hRR j),
        integral_finsetSum _ fun j _ ↦ hRR j]
      have hsum_eq : ∑ j : Fin n, ∫ u, c j * (R j u * R k u) ∂torusSpaceTimeMeasure 1 = a k := by
        rw [Finset.sum_eq_single k]
        · rw [integral_const_mul]
          have hsq : ∫ u, R k u * R k u ∂torusSpaceTimeMeasure 1 = v k := by simp_rw [← sq]; rfl
          rw [hsq]; dsimp only [c]; exact div_mul_cancel₀ (a k) (hv0 k)
        · intro j _ hjk
          rw [integral_const_mul, hR_orth j k hjk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hsum_eq, sub_self]
    have hnorm_split : ∫ u, (φ u) ^ 2 ∂torusSpaceTimeMeasure 1 =
        (∫ u, (ψ u) ^ 2 ∂torusSpaceTimeMeasure 1) + ∑ k : Fin n, (c k) ^ 2 * v k := by
      have hφ_eq : φ = fun u ↦ ψ u + ∑ k : Fin n, c k * R k u := by ext u; dsimp only [ψ]; ring
      have hsq_eq : (fun u ↦ (φ u) ^ 2) = fun u ↦ (ψ u) ^ 2 +
          2 * (∑ k : Fin n, c k * (ψ u * R k u)) +
          ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (R i u * R j u) := by
        ext u; rw [hφ_eq]; dsimp only
        rw [add_sq]
        have hmid : 2 * ψ u * ∑ k : Fin n, c k * R k u =
            2 * ∑ k : Fin n, c k * (ψ u * R k u) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hlast : (∑ k : Fin n, c k * R k u) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, c i * c j * (R i u * R j u) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hmid, hlast]
      have hψ_sq : Integrable (fun u ↦ (ψ u) ^ 2) (torusSpaceTimeMeasure 1) :=
        hψ_lp.integrable_sq
      have hcross_term : ∀ k, Integrable (fun u ↦ c k * (ψ u * R k u))
          (torusSpaceTimeMeasure 1) := fun k ↦ (hψ_lp.integrable_mul (hR_lp k)).const_mul (c k)
      have hcross_int : Integrable (fun u ↦ 2 * ∑ k : Fin n, c k * (ψ u * R k u))
          (torusSpaceTimeMeasure 1) :=
        (integrable_finsetSum _ fun k _ ↦ hcross_term k).const_mul 2
      have h12 : Integrable (fun u ↦ (ψ u) ^ 2 + 2 * ∑ k : Fin n, c k * (ψ u * R k u))
          (torusSpaceTimeMeasure 1) := hψ_sq.add hcross_int
      have hdiag_term : ∀ i j, Integrable (fun u ↦ c i * c j * (R i u * R j u))
          (torusSpaceTimeMeasure 1) :=
        fun i j ↦ ((hR_lp i).integrable_mul (hR_lp j)).const_mul (c i * c j)
      have hdiag_row : ∀ i, Integrable (fun u ↦ ∑ j : Fin n, c i * c j * (R i u * R j u))
          (torusSpaceTimeMeasure 1) :=
        fun i ↦ integrable_finsetSum _ fun j _ ↦ hdiag_term i j
      have hdiag_int : Integrable (fun u ↦ ∑ i : Fin n, ∑ j : Fin n, c i * c j * (R i u * R j u))
          (torusSpaceTimeMeasure 1) :=
        integrable_finsetSum _ fun i _ ↦ hdiag_row i
      rw [hsq_eq, integral_add h12 hdiag_int, integral_add hψ_sq hcross_int,
        integral_const_mul, integral_finsetSum _ fun k _ ↦ hcross_term k]
      have hcross : ∑ k : Fin n, ∫ u, c k * (ψ u * R k u) ∂torusSpaceTimeMeasure 1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hψ_orth k, mul_zero]
      rw [hcross, mul_zero, add_zero, integral_finsetSum _ fun i _ ↦ hdiag_row i]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hdiag_term i j, Finset.sum_eq_single i]
      · rw [integral_const_mul]
        have hsq : ∫ u, R i u * R i u ∂torusSpaceTimeMeasure 1 = v i := by simp_rw [← sq]; rfl
        rw [hsq, sq]
      · intro j _ hji; rw [integral_const_mul, hR_orth i j hji.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hW_lin : W φ =ᵐ[μ] fun om ↦ W ψ om + ∑ k : Fin n, c k * W (R k) om := by
      have hsum_ae : ∀ s : Finset (Fin n),
          W (fun u ↦ ∑ k ∈ s, c k * R k u) =ᵐ[μ] fun om ↦ ∑ k ∈ s, c k * W (R k) om := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          have hz : (fun _ : ℝ × UnitAddTorus (Fin 1) ↦ (0 : ℝ)) = 0 := rfl
          filter_upwards [hW.map_zero] with om hom
          simpa only [Finset.sum_empty, hz, Pi.zero_apply] using hom
        | cons k s hks ih =>
          have h1 : (fun u ↦ ∑ j ∈ Finset.cons k s hks, c j * R j u) =
              (c k • R k) + (fun u ↦ ∑ j ∈ s, c j * R j u) := by
            ext u; simp only [Finset.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1]
          filter_upwards [hW.map_add (c k • R k) _ ((hR_lp k).const_smul (c k))
            (memLp_finsetSum s fun j _ ↦ (hR_lp j).const_mul (c j)),
            hW.map_smul (c k) (R k) (hR_lp k), ih] with om hadd hsm hs
          simp only [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hs, Finset.sum_cons]
      have hφ_eq : φ = ψ + fun u ↦ ∑ k : Fin n, c k * R k u := by
        ext u; simp only [ψ, Pi.add_apply]; ring
      rw [hφ_eq]
      filter_upwards [hW.map_add ψ _ hψ_lp hsum_lp, hsum_ae Finset.univ] with om h1 h2
      rw [h1, Pi.add_apply, h2]
    let fam : Option (Fin n) → ℝ × UnitAddTorus (Fin 1) → ℝ := fun o ↦
      match o with
      | none => ψ
      | some k => R k
    have hfam_lp : ∀ o, MemLp (fam o) 2 (torusSpaceTimeMeasure 1) := fun o ↦ by
      cases o with
      | none => exact hψ_lp
      | some k => exact hR_lp k
    have hfam_orth : ∀ o₁ o₂ : Option (Fin n), o₁ ≠ o₂ →
        ∫ u, fam o₁ u * fam o₂ u ∂torusSpaceTimeMeasure 1 = 0 := fun o₁ o₂ hne ↦ by
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact absurd rfl hne
        | some k => exact hψ_orth k
      | some k₁ =>
        cases o₂ with
        | none =>
          dsimp only [fam]; simp_rw [mul_comm (R k₁ _)]; exact hψ_orth k₁
        | some k₂ => exact hR_orth k₁ k₂ (fun h ↦ hne (congrArg some h))
    have hind_all := iIndepFun_whiteNoise hW fam hfam_lp hfam_orth
    let G : Option (Fin n) → ℝ → ℝ := fun o x ↦
      match o with
      | none => Real.exp (x - (∫ u, (ψ u) ^ 2 ∂torusSpaceTimeMeasure 1) / 2)
      | some k => Real.exp (c k * x - (c k) ^ 2 * v k / 2) * x
    have hG_m : ∀ o, Measurable (G o) := by
      intro o
      cases o with
      | none => exact (measurable_id.sub measurable_const).exp
      | some k =>
        exact (((measurable_const.mul measurable_id).sub measurable_const).exp).mul measurable_id
    have hind_G : iIndepFun (fun o om ↦ G o (W (fam o) om)) μ := hind_all.comp G hG_m
    have hprod_ae : (fun om ↦ wickExpFun W φ om * orderedRectOutFun W r om) =ᵐ[μ]
        fun om ↦ ∏ o : Option (Fin n), G o (W (fam o) om) := by
      filter_upwards [hW_lin] with om hom
      rw [Fintype.prod_option]
      simp only [wickExpFun_apply, orderedRectOutFun_apply, hom, hnorm_split, G, fam]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      have harg : (W ψ om + ∑ k : Fin n, c k * W (R k) om) -
            ((∫ u, (ψ u) ^ 2 ∂torusSpaceTimeMeasure 1) + ∑ k : Fin n, (c k) ^ 2 * v k) / 2 =
          (W ψ om - (∫ u, (ψ u) ^ 2 ∂torusSpaceTimeMeasure 1) / 2) +
            ∑ k : Fin n, (c k * W (R k) om - (c k) ^ 2 * v k / 2) := by
        rw [add_div, Finset.sum_div, Finset.sum_sub_distrib]; ring
      rw [harg, Real.exp_add]; ring
    rw [integral_congr_ae hprod_ae,
      hind_G.integral_fun_prod_eq_prod_integral (fun o ↦
        ((hG_m o).comp_aemeasurable
          (hW.isGaussianProcess.aemeasurable (fam o))).aestronglyMeasurable),
      Fintype.prod_option]
    have hnone : ∫ om, G none (W (fam none) om) ∂μ = 1 := by
      have heq : (fun om ↦ G none (W (fam none) om)) = fun om ↦
          Real.exp (-((∫ u, (ψ u) ^ 2 ∂torusSpaceTimeMeasure 1) / 2)) * Real.exp (1 * W ψ om) := by
        ext om; dsimp only [G, fam]; rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul, integral_exp_mul_whiteNoise hW hψ_lp 1, ← Real.exp_add]
      have h0 : -((∫ u, (ψ u) ^ 2 ∂torusSpaceTimeMeasure 1) / 2) +
          (∫ u, (ψ u) ^ 2 ∂torusSpaceTimeMeasure 1) * 1 ^ 2 / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hnone, one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hvk_pos : 0 < v k := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm (hv0 k))
    have hlaw := hasLaw_whiteNoise hW (hR_lp k)
    have hcomp : ∫ om, Real.exp (c k * W (R k) om - (c k) ^ 2 * v k / 2) * W (R k) om ∂μ =
        ∫ x, Real.exp (c k * x - (c k) ^ 2 * v k / 2) * x ∂gaussianReal 0 (v k).toNNReal := by
      simpa only [Function.comp_apply] using hlaw.integral_comp
        (f := fun x : ℝ ↦ Real.exp (c k * x - (c k) ^ 2 * v k / 2) * x) (by fun_prop)
    have hnn : ((v k).toNNReal : ℝ) = v k := Real.coe_toNNReal _ hvk_pos.le
    have hne0 : (v k).toNNReal ≠ 0 := by
      intro h0; exact hvk_pos.ne' (by simpa [h0] using hnn.symm)
    dsimp only [G, fam]
    rw [hcomp]
    have hshift := integral_exp_shift_mul_gaussianReal (c k) hne0
    rw [hnn] at hshift
    rw [hshift]; dsimp only [c]; exact div_mul_cancel₀ (a k) (hv0 k)

/-- Cameron–Martin ordered Wiener chaos expansion of the Wick exponential in $L^2(\mu)$:
$\exp(W(\varphi) - \frac{1}{2} \|\varphi\|_{L^2}^2) = \sum_{n=0}^\infty I_n^{\mathrm{ord}}
(\varphi^{\otimes n} \mathbf{1}_{\Delta_n})$. -/
theorem wickExp_hasSum_orderedWienerIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1)) :
    HasSum (fun n : ℕ ↦ orderedWienerIntegral hW n
      ((memLp_two_orderedSimplex_prod n hφ).toLp (fun z ↦ ∏ k : Fin n, φ (z k))))
      ((memLp_two_wickExpFun hW hφ).toLp (wickExpFun W φ)) := by
  let E : Lp ℝ 2 μ := (memLp_two_wickExpFun hW hφ).toLp (wickExpFun W φ)
  let u : ℕ → Lp ℝ 2 μ := fun n ↦ orderedWienerIntegral hW n
    ((memLp_two_orderedSimplex_prod n hφ).toLp (fun z ↦ ∏ k : Fin n, φ (z k)))
  have hinner_u : ∀ n, ⟪E, u n⟫ = ‖u n‖ ^ 2 := fun n ↦ by
    have hrect : ∀ r : OrderedRect n,
        ⟪E, orderedWienerIntegral hW n (orderedRectLp n r)⟫ =
          ⟪u n, orderedWienerIntegral hW n (orderedRectLp n r)⟫ := fun r ↦ by
      rw [orderedWienerIntegral_orderedRectLp]
      have h1 : ⟪E, orderedRectOutLp hW n r⟫ =
          ∏ k : Fin n, ∫ w, φ w * rectKernel (r.a k) (r.b k) (r.φ k) w
            ∂torusSpaceTimeMeasure 1 := by
        rw [L2.inner_def, ← integral_wickExpFun_mul_orderedRectOutFun hW hφ r]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_two_wickExpFun hW hφ).coeFn_toLp,
          orderedRectOutLp_coeFn hW n r] with om h1 h2
        simp only [E, h1, h2, Real.inner_apply]
      have h2 : ⟪u n, orderedRectOutLp hW n r⟫ =
          ∏ k : Fin n, ∫ w, φ w * rectKernel (r.a k) (r.b k) (r.φ k) w
            ∂torusSpaceTimeMeasure 1 := by
        rw [← orderedWienerIntegral_orderedRectLp hW n r,
          LinearIsometry.inner_map_map, L2.inner_def]
        have hcongr : ∫ z, ⟪((memLp_two_orderedSimplex_prod n hφ).toLp
              (fun z ↦ ∏ k : Fin n, φ (z k)) : Lp ℝ 2 (orderedSimplexMeasure n)) z,
              orderedRectLp n r z⟫ ∂orderedSimplexMeasure n =
            ∫ z, (∏ k : Fin n, φ (z k)) * orderedRectFun r z ∂orderedSimplexMeasure n := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_two_orderedSimplex_prod n hφ).coeFn_toLp,
            orderedRectLp_coeFn n r] with z hz1 hz2
          simp only [hz1, hz2, Real.inner_apply]
        rw [hcongr, integral_orderedSimplexMeasure_eq_pi (fun z hz ↦ by
          rw [orderedRectFun_eq_zero_of_notMem r hz, mul_zero])]
        have hprod : (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            (∏ k : Fin n, φ (z k)) * orderedRectFun r z) =
            fun z ↦ ∏ k : Fin n, φ (z k) * rectKernel (r.a k) (r.b k) (r.φ k) (z k) := by
          ext z; simp only [orderedRectFun_apply, Finset.prod_mul_distrib]
        rw [hprod]
        exact integral_fin_nat_prod_eq_prod (f := fun k w ↦
          φ w * rectKernel (r.a k) (r.b k) (r.φ k) w)
      rw [h1, h2]
    have hall : ∀ f : Lp ℝ 2 (orderedSimplexMeasure n),
        ⟪E, orderedWienerIntegral hW n f⟫ = ⟪u n, orderedWienerIntegral hW n f⟫ := by
      intro f
      refine (denseRange_orderedRectSpan n).induction_on f
        (isClosed_eq (continuous_const.inner (orderedWienerIntegral hW n).continuous)
          (continuous_const.inner (orderedWienerIntegral hW n).continuous)) fun c ↦ ?_
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, inner_sum,
        real_inner_smul_right, hrect]
    simpa [u, real_inner_self_eq_norm_sq] using hall ((memLp_two_orderedSimplex_prod n hφ).toLp _)
  have hnorm_u : ∀ n, ‖u n‖ ^ 2 =
      (∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1) ^ n / (Nat.factorial n : ℝ) := fun n ↦ by
    dsimp only [u]
    rw [LinearIsometry.norm_map, norm_sq_toLp_eq_integral_sq (memLp_two_orderedSimplex_prod n hφ),
      integral_orderedSimplex_prod_sq n hφ]
  have hnorm_E : ‖E‖ ^ 2 = Real.exp (∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1) := by
    rw [norm_sq_toLp_eq_integral_sq (memLp_two_wickExpFun hW hφ), integral_wickExpFun_sq hW hφ]
  have hsum_sq : HasSum (fun n : ℕ ↦ ‖u n‖ ^ 2) (‖E‖ ^ 2) := by
    simp_rw [hnorm_u, hnorm_E]
    simpa [Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1)
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hdiff_sq : ∀ s : Finset ℕ, ‖(∑ n ∈ s, u n) - E‖ ^ 2 = ‖E‖ ^ 2 - ∑ n ∈ s, ‖u n‖ ^ 2 := by
    intro s
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ n ∈ s, u n), sum_inner, sum_inner]
    have hdiag : ∑ i ∈ s, ⟪u i, ∑ j ∈ s, u j⟫ = ∑ i ∈ s, ‖u i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · exact real_inner_self_eq_norm_sq (u i)
      · intro j _ hji; exact orderedWienerIntegral_inner_eq_zero_of_ne hW hji.symm _ _
      · intro h; exact absurd hi h
    have hcross : ∑ i ∈ s, ⟪u i, E⟫ = ∑ i ∈ s, ‖u i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, hinner_u i]
    rw [hdiag, hcross]; ring
  have hsq_tend : Tendsto (fun s : Finset ℕ ↦ ‖E‖ ^ 2 - ∑ n ∈ s, ‖u n‖ ^ 2)
      (SummationFilter.unconditional ℕ).filter (𝓝 0) := by
    rw [← sub_self (‖E‖ ^ 2)]
    exact (tendsto_const_nhds (x := ‖E‖ ^ 2)).sub hsum_sq
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa only [Real.sqrt_zero] using hsqrt.congr fun s ↦ by
    dsimp only [Function.comp_apply]
    rw [← hdiff_sq s, Real.sqrt_sq (norm_nonneg _)]

end WickExponential

end ProbabilityTheory.KpzColeHopf
