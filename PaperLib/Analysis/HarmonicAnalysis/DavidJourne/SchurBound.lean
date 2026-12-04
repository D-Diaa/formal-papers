module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Reproducing

import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.DistIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Double Schur's Test on Truncated Calderón Reproducing Expansions

Under standard Lean axioms, almost-orthogonality machinery for the reduced David–Journé $T(1)$
theorem:

1. **Schur kernel `lintegral` bounds** (`lintegral_spatial_schur`, `lintegral_scale_schur`) in
   `ℝ≥0∞` for the spatial kernel `m^δ / (m + dist x y)^(n + δ)` and scale kernel
   `(min s t / max s t)^δ / t`.
2. **Truncated Calderón reproducing formula** (`MeasureTheory.truncCalderonTest`,
   `distribution_truncCalderonTest`) commuting any distribution `Λ : 𝓓'(⊤, ℂ)` with the
   double wavelet integral for `Θ_ε * φ - Θ_M * φ`.
3. **Double Schur's test** (`MeasureTheory.norm_truncCalderonTest_le`) via AM–GM and Tonelli in
   `ℝ≥0∞`, giving a uniform `L²` bilinear estimate independent of `ε₁, ε₂, M`.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section SchurBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-! ### 1. Schur Kernel Integral Bounds -/

private lemma lintegral_spatial_schur {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (x : V) :
    ∫⁻ y : V, ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((finrank ℝ V : ℝ) + δ)) ≤
      ENNReal.ofReal ((volume (ball (0 : V) 1)).toReal * (1 + (finrank ℝ V : ℝ) / δ)) := by
  set n : ℕ := finrank ℝ V
  set vol1 : ℝ := (volume (ball (0 : V) 1)).toReal
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := m))]
  have hball : ∫⁻ y in ball x m,
      ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ)) ≤ ENNReal.ofReal vol1 := by
    have hpt : ∀ y : V, ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ)) ≤
        ENNReal.ofReal ((m ^ n)⁻¹) := fun y ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hden : m ^ ((n : ℝ) + δ) ≤ (m + dist x y) ^ ((n : ℝ) + δ) :=
        Real.rpow_le_rpow hm.le (by linarith [dist_nonneg (x := x) (y := y)]) (by positivity)
      calc m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ)
          ≤ m ^ δ / m ^ ((n : ℝ) + δ) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hm.le _) (Real.rpow_pos_of_pos hm _) hden
        _ = (m ^ n)⁻¹ := by
            rw [Real.rpow_add hm, Real.rpow_natCast, div_eq_mul_inv, mul_inv,
              mul_comm ((m ^ n)⁻¹), ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm _).ne',
              one_mul]
    calc ∫⁻ y in ball x m, ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ))
        ≤ ∫⁻ _ in ball x m, ENNReal.ofReal ((m ^ n)⁻¹) := lintegral_mono hpt
      _ = ENNReal.ofReal ((m ^ n)⁻¹) * volume (ball x m) := setLIntegral_const _ _
      _ = ENNReal.ofReal vol1 := by
          rw [Measure.addHaar_ball volume x hm.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hm _).le),
            inv_mul_cancel₀ (pow_pos hm _).ne', ENNReal.ofReal_one, one_mul,
            ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]
  have hcompl : ∫⁻ y in (ball x m)ᶜ,
      ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ)) ≤
      ENNReal.ofReal (vol1 * ((n : ℝ) / δ)) := by
    have hi := (integrableOn_dist_rpow_neg_compl_ball x hm hδ).const_mul (m ^ δ)
    have hmono : ∫⁻ y in (ball x m)ᶜ,
        ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ)) ≤
        ∫⁻ y in (ball x m)ᶜ, ENNReal.ofReal (m ^ δ * dist y x ^ (-((n : ℝ) + δ))) := by
      refine setLIntegral_mono_ae' measurableSet_ball.compl (.of_forall fun y hy ↦ ?_)
      have hm_le : m ≤ dist x y := not_lt.mp (by simpa [mem_ball, dist_comm] using hy)
      have hd_pos : 0 < dist x y := lt_of_lt_of_le hm hm_le
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_comm y x, Real.rpow_neg hd_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hm.le _) (Real.rpow_pos_of_pos hd_pos _)
        (Real.rpow_le_rpow hd_pos.le (by linarith) (by positivity))
    refine hmono.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y ↦
          mul_nonneg (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg dist_nonneg _)),
      integral_const_mul, integral_dist_rpow_neg_compl_ball x hm hδ]
    refine ENNReal.ofReal_le_ofReal <| le_of_eq ?_
    rw [Real.rpow_neg hm.le]
    have hne : m ^ δ ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    dsimp only [vol1, n]
    field_simp [hne, hδ.ne']
  calc (∫⁻ y in ball x m, ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ))) +
        ∫⁻ y in (ball x m)ᶜ, ENNReal.ofReal (m ^ δ / (m + dist x y) ^ ((n : ℝ) + δ))
      ≤ ENNReal.ofReal vol1 + ENNReal.ofReal (vol1 * ((n : ℝ) / δ)) := add_le_add hball hcompl
    _ = ENNReal.ofReal (vol1 * (1 + (n : ℝ) / δ)) := by
        rw [← ENNReal.ofReal_add hvol1_nn (by positivity)]
        congr 1; ring

private lemma lintegral_scale_schur {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((min s t / max s t) ^ δ / t) ≤
      ENNReal.ofReal (2 / δ) := by
  rw [← Ioc_union_Ioi_eq_Ioi hs.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hleft : ∫⁻ t in Ioc (0 : ℝ) s, ENNReal.ofReal ((min s t / max s t) ^ δ / t) ≤
      ENNReal.ofReal (1 / δ) := by
    have hcongr : ∫⁻ t in Ioc (0 : ℝ) s, ENNReal.ofReal ((min s t / max s t) ^ δ / t) =
        ∫⁻ t in Ioc (0 : ℝ) s, ENNReal.ofReal (s ^ (-δ) * t ^ (δ - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht_pos : 0 < t := ht.1
      rw [min_eq_right ht.2, max_eq_left ht.2, Real.div_rpow ht_pos.le hs.le,
        Real.rpow_neg hs.le, Real.rpow_sub ht_pos, Real.rpow_one]
      congr 1; ring
    have hi_pow : IntegrableOn (fun t : ℝ ↦ t ^ (δ - 1)) (Ioc 0 s) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < δ - 1)).1
    have hi : IntegrableOn (fun t : ℝ ↦ s ^ (-δ) * t ^ (δ - 1)) (Ioc 0 s) volume :=
      hi_pow.const_mul (s ^ (-δ))
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg ht.1.le _)),
      integral_const_mul, ← intervalIntegral.integral_of_le hs.le,
      integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ (δ - 1 + 1) = 0 := by
      rw [sub_add_cancel]; exact Real.zero_rpow hδ.ne'
    rw [h0, sub_zero, sub_add_cancel, Real.rpow_neg hs.le]
    refine ENNReal.ofReal_le_ofReal <| le_of_eq ?_
    have hne : s ^ δ ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp [hne, hδ.ne']
  have hright : ∫⁻ t in Ioi s, ENNReal.ofReal ((min s t / max s t) ^ δ / t) ≤
      ENNReal.ofReal (1 / δ) := by
    have hcongr : ∫⁻ t in Ioi s, ENNReal.ofReal ((min s t / max s t) ^ δ / t) =
        ∫⁻ t in Ioi s, ENNReal.ofReal (s ^ δ * t ^ (-(δ + 1))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans hs ht
      rw [min_eq_left ht.le, max_eq_right ht.le, Real.div_rpow hs.le ht_pos.le,
        Real.rpow_neg ht_pos.le, Real.rpow_add ht_pos, Real.rpow_one]
      congr 1; field_simp [(Real.rpow_pos_of_pos ht_pos _).ne', ht_pos.ne']
    have hi : IntegrableOn (fun t : ℝ ↦ s ^ δ * t ^ (-(δ + 1))) (Ioi s) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hs).const_mul (s ^ δ)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (lt_trans hs ht).le _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs]
    refine ENNReal.ofReal_le_ofReal <| le_of_eq ?_
    have hadd : -(δ + 1) + 1 = -δ := by ring
    rw [hadd, Real.rpow_neg hs.le]
    have hne : s ^ δ ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp [hne, hδ.ne']
  calc (∫⁻ t in Ioc (0 : ℝ) s, ENNReal.ofReal ((min s t / max s t) ^ δ / t)) +
        ∫⁻ t in Ioi s, ENNReal.ofReal ((min s t / max s t) ^ δ / t)
      ≤ ENNReal.ofReal (1 / δ) + ENNReal.ofReal (1 / δ) := add_le_add hleft hright
    _ = ENNReal.ofReal (2 / δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### 2. Real Wavelet Transform and Truncated Calderón Reproducing Expansion -/

omit [Nontrivial V] in
private lemma contDiff_calderonPsiT (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (calderonPsiT (V := V) t) := by
  have heq : calderonPsiT (V := V) t = fun x ↦ (t ^ finrank ℝ V)⁻¹ * calderonPsi (t⁻¹ • x) := by
    ext x; exact calderonPsiT_apply t x
  rw [heq]
  exact contDiff_const.mul (contDiff_calderonPsi.comp (contDiff_const.smul contDiff_id))

private noncomputable def calderonQReal (t : ℝ) (φ : 𝓓((⊤ : Opens V), ℝ)) (y : V) : ℝ :=
  ∫ u : V, calderonPsiT t (y - u) * φ u

omit [Nontrivial V] in
private lemma calderonQFun_testFunctionToLpComplex (t : ℝ) (φ : 𝓓((⊤ : Opens V), ℝ)) (y : V) :
    calderonQFun t (testFunctionToLpComplex φ) y = (calderonQReal t φ y : ℂ) := by
  rw [calderonQFun_apply, calderonQReal]
  have hae : (fun u : V ↦ (calderonPsiT t (y - u) : ℂ) * (testFunctionToLpComplex φ : V → ℂ) u) =ᵐ[
      volume] fun u : V ↦ ((calderonPsiT t (y - u) * φ u : ℝ) : ℂ) := by
    filter_upwards [coeFn_testFunctionToLpComplex φ] with u hu
    rw [hu, Complex.ofReal_mul]
  rw [integral_congr_ae hae]
  have hcont_psi : Continuous (calderonPsiT (V := V) t) := (contDiff_calderonPsiT t).continuous
  have hint : Integrable (fun u : V ↦ calderonPsiT t (y - u) * φ u) volume :=
    ((hcont_psi.comp (continuous_const.sub continuous_id)).mul
      φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint

omit [Nontrivial V] in
private lemma calderonQReal_eq_zero_of_notMem {t M : ℝ} (ht : 0 < t) (htM : t ≤ M)
    (φ : 𝓓((⊤ : Opens V), ℝ)) {y : V}
    (hy : y ∉ closedBall (0 : V) (M / 2) + tsupport (φ : V → ℝ)) :
    calderonQReal t φ y = 0 := by
  have hzero : (fun u : V ↦ calderonPsiT t (y - u) * φ u) = fun _ ↦ 0 := by
    ext u
    by_cases hu : u ∈ tsupport (φ : V → ℝ)
    · have hnot : y - u ∉ closedBall (0 : V) (t / 2) := fun hmem ↦ hy <|
        ⟨y - u, closedBall_subset_closedBall (by linarith) hmem, u, hu, sub_add_cancel y u⟩
      have hpsi : calderonPsiT t (y - u) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_calderonPsiT_subset ht hm)
      rw [hpsi, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  rw [calderonQReal, hzero, integral_zero]

omit [Nontrivial V] in
private lemma contDiffOn_calderonPsiT_prod :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ calderonPsiT q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  have hfst : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ q.1) (Ioi (0 : ℝ) ×ˢ univ) := contDiffOn_fst
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ (q.1 ^ finrank ℝ V)⁻¹)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (hfst.pow (finrank ℝ V)).inv fun q hq ↦ (pow_pos hq.1 _).ne'
  have hsmul : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ q.1⁻¹ • q.2) (Ioi (0 : ℝ) ×ˢ univ) :=
    (hfst.inv fun q hq ↦ hq.1.ne').smul contDiffOn_snd
  refine (hinv.mul (contDiff_calderonPsi.comp_contDiffOn hsmul)).congr fun q _ ↦ ?_
  simp only [calderonPsiT_apply, Function.comp_apply]

omit [Nontrivial V] in
private lemma contDiffOn_calderonQReal (φ : 𝓓((⊤ : Opens V), ℝ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ calderonQReal q.1 φ q.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  set K : Set V := tsupport (φ : V → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  have heq : ∀ q : ℝ × V, calderonQReal q.1 φ q.2 =
      ∫ u in K, calderonPsiT q.1 (q.2 - u) * φ u := fun q ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
      rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]).symm
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set V)) := isOpen_Ioi.prod isOpen_univ
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (q : ℝ × V) (u : V) ↦ calderonPsiT q.1 (q.2 - u) * φ u)
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ K) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × V) × V ↦ (p.1.1, p.1.2 - p.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)
    have hmaps : MapsTo (fun p : (ℝ × V) × V ↦ (p.1.1, p.1.2 - p.2))
        ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ K) (Ioi (0 : ℝ) ×ˢ univ) :=
      fun p hp ↦ ⟨hp.1.1, mem_univ _⟩
    exact (contDiffOn_calderonPsiT_prod.comp hmap.contDiffOn hmaps).mul
      (φ.contDiff.comp contDiff_snd).contDiffOn
  exact (hsm.parametric_integral hopen hK Subset.rfl hK.measure_lt_top.ne).congr
    fun q _ ↦ heq q

omit [Nontrivial V] in
private lemma continuousOn_calderonQReal (φ : 𝓓((⊤ : Opens V), ℝ)) :
    ContinuousOn (fun q : ℝ × V ↦ calderonQReal q.1 φ q.2) (Ioi (0 : ℝ) ×ˢ univ) :=
  (contDiffOn_calderonQReal φ).continuousOn

omit [Nontrivial V] in
private lemma measurable_indicator_calderonQReal_sq (φ : 𝓓((⊤ : Opens V), ℝ)) :
    Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set V)).indicator
      (fun q : ℝ × V ↦ |calderonQReal q.1 φ q.2| ^ 2)) := by
  set S : Set (ℝ × V) := Ioi (0 : ℝ) ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  have hcont : ContinuousOn (fun q : ℝ × V ↦ |calderonQReal q.1 φ q.2| ^ 2) S :=
    ((continuousOn_calderonQReal φ).abs).pow 2
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · have heq : S.domRestrict (S.indicator (fun q : ℝ × V ↦ |calderonQReal q.1 φ q.2| ^ 2)) =
        S.domRestrict (fun q : ℝ × V ↦ |calderonQReal q.1 φ q.2| ^ 2) := by
      ext ⟨q, hq⟩; exact indicator_of_mem hq _
    rw [heq]
    exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  · have heq : Sᶜ.domRestrict (S.indicator (fun q : ℝ × V ↦ |calderonQReal q.1 φ q.2| ^ 2)) =
        fun _ ↦ (0 : ℝ) := by
      ext ⟨q, hq⟩; exact indicator_of_notMem hq _
    rw [heq]
    exact measurable_const

private lemma lintegral_calderonQReal_sq_div (φ : 𝓓((⊤ : Opens V), ℝ)) :
    ∫⁻ t in Ioi (0 : ℝ), (∫⁻ y : V, ENNReal.ofReal (|calderonQReal t φ y| ^ 2)) /
        ENNReal.ofReal t =
      ENNReal.ofReal (calderonConst V * ‖testFunctionToLpComplex φ‖ ^ 2) := by
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ y : V, ENNReal.ofReal (|calderonQReal t φ y| ^ 2)) / ENNReal.ofReal t =
        ENNReal.ofReal (‖calderonQ t (testFunctionToLpComplex φ)‖ ^ 2 / t) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hnorm : ‖calderonQ t (testFunctionToLpComplex φ)‖ ^ 2 =
        ∫ y : V, |calderonQReal t φ y| ^ 2 := by
      have hsq : ‖calderonQ t (testFunctionToLpComplex φ)‖ ^ 2 =
          ∫ y : V, ‖(calderonQ t (testFunctionToLpComplex φ) : V → ℂ) y‖ ^ 2 := by
        have h1 := L2.inner_def (𝕜 := ℂ) (calderonQ t (testFunctionToLpComplex φ))
          (calderonQ t (testFunctionToLpComplex φ))
        have hre := congrArg Complex.re h1
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re] at hre
        rw [hre]
        change (Complex.reCLM : ℂ →L[ℝ] ℝ) _ = _
        rw [← Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) (calderonQ t (testFunctionToLpComplex φ))
            (calderonQ t (testFunctionToLpComplex φ)))]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hsq]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_calderonQ t (testFunctionToLpComplex φ)] with y hy
      rw [hy, calderonQFun_testFunctionToLpComplex, Complex.norm_real, Real.norm_eq_abs]
    have hint : Integrable (fun y : V ↦ |calderonQReal t φ y| ^ 2) volume := by
      refine ((Lp.memLp (calderonQ t (testFunctionToLpComplex φ))).norm.integrable_sq).congr ?_
      filter_upwards [coeFn_calderonQ t (testFunctionToLpComplex φ)] with y hy
      rw [hy, calderonQFun_testFunctionToLpComplex, Complex.norm_real, Real.norm_eq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), ← hnorm,
      ENNReal.ofReal_div_of_pos ht0]
  have hQ := integrableOn_norm_calderonQ_sq_and_eq (testFunctionToLpComplex φ)
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice,
    ← ofReal_integral_eq_lintegral_ofReal hQ.1
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ div_nonneg (sq_nonneg _) ht.le),
    hQ.2]

/-- Truncated Calderón reproducing approximation `Θ_ε * φ - Θ_M * φ` of a real test function `φ`. -/
noncomputable def truncCalderonTest (ε M : ℝ) (φ : 𝓓((⊤ : Opens V), ℝ)) :
    𝓓((⊤ : Opens V), ℝ) :=
  calderonThetaConvTest ε φ - calderonThetaConvTest M φ

@[simp]
theorem truncCalderonTest_def (ε M : ℝ) (φ : 𝓓((⊤ : Opens V), ℝ)) :
    truncCalderonTest ε M φ = calderonThetaConvTest ε φ - calderonThetaConvTest M φ := by
  rfl

private lemma distribution_truncCalderonTest {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (φ : 𝓓((⊤ : Opens V), ℝ)) (Λ : 𝓓'((⊤ : Opens V), ℂ)) :
    Λ (truncCalderonTest ε M φ) =
      (calderonConst V : ℂ)⁻¹ *
        ∫ t in Ioc ε M,
          (∫ y : V, (calderonQReal t φ y : ℂ) * Λ (calderonPsiTest t y)) / (t : ℂ) := by
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  set U : Set ℝ := Ioo (ε / 2) (2 * M)
  have hU_open : IsOpen U := isOpen_Ioo
  have hIcc_U : Icc ε M ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hU_pos : ∀ t ∈ U, 0 < t := fun t ht ↦ by linarith [ht.1]
  have hU_le : ∀ t ∈ U, t ≤ 2 * M := fun t ht ↦ ht.2.le
  set Mset : Set V := closedBall (0 : V) M + tsupport (φ : V → ℝ)
  set Kset : Set V := closedBall (0 : V) (2 * M) + tsupport (φ : V → ℝ)
  have hMset_comp : IsCompact Mset :=
    (isCompact_closedBall (0 : V) M).add φ.hasCompactSupport.isCompact
  have hKset_comp : IsCompact Kset :=
    (isCompact_closedBall (0 : V) (2 * M)).add φ.hasCompactSupport.isCompact
  have hstepV : ∀ t : ℝ, ∃ Ψt : 𝓓((⊤ : Opens V), ℝ),
      (t ∈ U → ∀ x : V, Ψt x = ∫ y : V, calderonQReal t φ y * calderonPsiTest t y x) ∧
      (t ∈ U → tsupport (Ψt : V → ℝ) ⊆ Kset) ∧
      (t ∈ U → ∀ μ : 𝓓'((⊤ : Opens V), ℂ),
        μ Ψt = ∫ y : V, (calderonQReal t φ y : ℂ) * μ (calderonPsiTest t y)) := fun t ↦ by
    by_cases htU : t ∈ U
    · have ht0 : 0 < t := hU_pos t htU
      have ht2M : t ≤ 2 * M := hU_le t htU
      let Φt : V → 𝓓((⊤ : Opens V), ℝ) := fun y ↦ calderonQReal t φ y • calderonPsiTest t y
      have hM_supp : ∀ y ∉ Mset, Φt y = 0 := fun y hy ↦ by
        have hq0 : calderonQReal t φ y = 0 :=
          calderonQReal_eq_zero_of_notMem ht0 ht2M φ (by simpa [Mset] using hy)
        simp [Φt, hq0]
      have hK_supp : ∀ y : V, tsupport (Φt y : V → ℝ) ⊆ Kset := fun y ↦ by
        by_cases hy : y ∈ Mset
        · rcases hy with ⟨z, hz, u, hu, rfl⟩
          have hsm : tsupport (Φt (z + u) : V → ℝ) ⊆ tsupport (calderonPsiTest t (z + u) : V → ℝ) :=
            tsupport_smul_subset_right (fun _ : V ↦ calderonQReal t φ (z + u))
              (calderonPsiTest t (z + u) : V → ℝ)
          refine hsm.trans ((tsupport_calderonPsiTest_subset ht0 (z + u)).trans fun x hx ↦ ?_)
          refine ⟨x - u, ?_, u, hu, sub_add_cancel x u⟩
          rw [mem_closedBall_zero_iff]
          have h1 : ‖x - (z + u)‖ ≤ t / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
          have h2 : ‖z‖ ≤ M := mem_closedBall_zero_iff.mp hz
          calc ‖x - u‖ = ‖(x - (z + u)) + z‖ := by congr 1; abel
            _ ≤ ‖x - (z + u)‖ + ‖z‖ := norm_add_le _ _
            _ ≤ t / 2 + M := add_le_add h1 h2
            _ ≤ 2 * M := by linarith
        · rw [hM_supp y hy]
          simp
      have hdiff_t : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V ↦ Φt p.1 p.2) := by
        have hq : ContDiff ℝ (⊤ : ℕ∞) (fun y : V ↦ calderonQReal t φ y) := by
          have hpair : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : V ↦ (t, y)) univ :=
            (contDiff_const.prodMk contDiff_id).contDiffOn
          exact contDiffOn_univ.mp
            ((contDiffOn_calderonQReal φ).comp hpair fun y _ ↦ ⟨ht0, mem_univ y⟩)
        have hpsi : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V ↦ calderonPsiT t (p.1 - p.2)) :=
          (contDiff_calderonPsiT t).comp (contDiff_fst.sub contDiff_snd)
        have hfn : (fun p : V × V ↦ Φt p.1 p.2) =
            fun p : V × V ↦ calderonQReal t φ p.1 * calderonPsiT t (p.1 - p.2) := by
          ext p; simp [Φt, calderonPsiTest_apply]
        rw [hfn]
        exact (hq.comp contDiff_fst).mul hpsi
      obtain ⟨Ψt, hval, hsupp, _, hcomm⟩ :=
        distribution_integral_V hMset_comp hKset_comp hM_supp hK_supp hdiff_t
      refine ⟨Ψt, fun _ ↦ hval, fun _ ↦ hsupp, fun _ μ ↦ ?_⟩
      rw [hcomm μ]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [Φt, Complex.real_smul]
    · exact ⟨0, fun h ↦ absurd h htU, fun h ↦ absurd h htU, fun h ↦ absurd h htU⟩
  choose Ψt hΨt_val hΨt_supp hΨt_comm using hstepV
  let ΦI : ℝ → 𝓓((⊤ : Opens V), ℝ) := fun t ↦ ((calderonConst V)⁻¹ * t⁻¹) • Ψt t
  have hΦI_supp : ∀ t ∈ Icc ε M, tsupport (ΦI t : V → ℝ) ⊆ Kset := fun t ht ↦
    (tsupport_smul_subset_right (fun _ : V ↦ (calderonConst V)⁻¹ * t⁻¹) (Ψt t : V → ℝ)).trans
      (hΨt_supp t (hIcc_U ht))
  have hΦI_diff : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ ΦI q.1 q.2) (U ×ˢ univ) := by
    have hcoeff : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ (calderonConst V)⁻¹ * q.1⁻¹)
        (U ×ˢ univ) :=
      contDiffOn_const.mul (ContDiffOn.inv contDiffOn_fst fun q hq ↦ (hU_pos q.1 hq.1).ne')
    have hbase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × V ↦ ∫ y in Mset, calderonQReal q.1 φ y * calderonPsiT q.1 (y - q.2))
        (U ×ˢ univ) := by
      have hopen : IsOpen (U ×ˢ (univ : Set V)) := hU_open.prod isOpen_univ
      have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
          (Function.uncurry fun (q : ℝ × V) (y : V) ↦
            calderonQReal q.1 φ y * calderonPsiT q.1 (y - q.2))
          ((U ×ˢ univ) ×ˢ Mset) := by
        have hm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × V) × V ↦ (p.1.1, p.2)) :=
          (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
        have hq1 : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : (ℝ × V) × V ↦ calderonQReal p.1.1 φ p.2) ((U ×ˢ univ) ×ˢ Mset) :=
          (contDiffOn_calderonQReal φ).comp hm1.contDiffOn
            (fun p hp ↦ ⟨hU_pos p.1.1 hp.1.1, mem_univ _⟩)
        have hm2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × V) × V ↦ (p.1.1, p.2 - p.1.2)) :=
          (contDiff_fst.comp contDiff_fst).prodMk
            (contDiff_snd.sub (contDiff_snd.comp contDiff_fst))
        have hq2 : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : (ℝ × V) × V ↦ calderonPsiT p.1.1 (p.2 - p.1.2)) ((U ×ˢ univ) ×ˢ Mset) :=
          contDiffOn_calderonPsiT_prod.comp hm2.contDiffOn
            (fun p hp ↦ ⟨hU_pos p.1.1 hp.1.1, mem_univ _⟩)
        exact hq1.mul hq2
      exact hsm.parametric_integral hopen hMset_comp Subset.rfl hMset_comp.measure_lt_top.ne
    refine (hcoeff.mul hbase).congr fun q hq ↦ ?_
    change ((calderonConst V)⁻¹ * q.1⁻¹) * Ψt q.1 q.2 = _
    rw [hΨt_val q.1 hq.1 q.2]
    congr 1
    simp_rw [calderonPsiTest_apply]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have hq0 : calderonQReal q.1 φ y = 0 :=
      calderonQReal_eq_zero_of_notMem (hU_pos q.1 hq.1) (hU_le q.1 hq.1) φ
        (by simpa [Mset] using hy)
    rw [hq0, zero_mul]
  obtain ⟨Ψ, hΨ_val, _, _, hΨ_comm⟩ :=
    distribution_integral_Ioc hεM hU_open hIcc_U hKset_comp hΦI_supp hΦI_diff
  have hΨ_eq : Ψ = truncCalderonTest ε M φ := by
    ext x
    rw [hΨ_val x]
    have hinner : ∀ t ∈ Ioc ε M,
        ΦI t x = (calderonConst V)⁻¹ * t⁻¹ *
          ∫ u : V, calderonDilate calderonG t (x - u) * φ u := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hε ht.1
      have htU : t ∈ U := hIcc_U ⟨ht.1.le, ht.2⟩
      change ((calderonConst V)⁻¹ * t⁻¹) * Ψt t x = _
      rw [hΨt_val t htU x]
      congr 1
      have hcont_psi : Continuous (calderonPsiT (V := V) t) := (contDiff_calderonPsiT t).continuous
      have hint_yu : Integrable (Function.uncurry fun y u : V ↦
          calderonPsiT t (y - u) * φ u * calderonPsiT t (y - x)) (volume.prod volume) := by
        have hcont : Continuous (fun p : V × V ↦
            calderonPsiT t (p.1 - p.2) * φ p.2 * calderonPsiT t (p.1 - x)) :=
          ((hcont_psi.comp (continuous_fst.sub continuous_snd)).mul
            (φ.continuous.comp continuous_snd)).mul
            (hcont_psi.comp (continuous_fst.sub continuous_const))
        have hcs : HasCompactSupport (fun p : V × V ↦
            calderonPsiT t (p.1 - p.2) * φ p.2 * calderonPsiT t (p.1 - x)) := by
          refine HasCompactSupport.of_support_subset_isCompact
            ((isCompact_closedBall x (t / 2)).prod φ.hasCompactSupport.isCompact) fun p hp ↦ ?_
          simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
          refine ⟨?_, subset_tsupport _ hp.1.2⟩
          have hsub : p.1 - x ∈ closedBall (0 : V) (t / 2) :=
            tsupport_calderonPsiT_subset ht0 (subset_tsupport _ hp.2)
          simpa [mem_closedBall, dist_eq_norm] using hsub
        exact hcont.integrable_of_hasCompactSupport hcs
      calc ∫ y : V, calderonQReal t φ y * calderonPsiTest t y x
          = ∫ y : V, ∫ u : V, calderonPsiT t (y - u) * φ u * calderonPsiT t (y - x) := by
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only
              rw [calderonQReal, calderonPsiTest_apply, ← integral_mul_const]
        _ = ∫ u : V, ∫ y : V, calderonPsiT t (y - u) * φ u * calderonPsiT t (y - x) :=
              integral_integral_swap hint_yu
        _ = ∫ u : V, calderonDilate calderonG t (x - u) * φ u := by
              refine integral_congr_ae (.of_forall fun u ↦ ?_)
              dsimp only
              have hrearr : (fun y : V ↦ calderonPsiT t (y - u) * φ u * calderonPsiT t (y - x)) =
                  fun y : V ↦ (calderonPsiT t (x - y) * calderonPsiT t (y - u)) * φ u := by
                ext y
                rw [show calderonPsiT t (y - x) = calderonPsiT t (x - y) by
                  rw [← calderonPsiT_neg, neg_sub]]
                ring
              rw [hrearr, integral_mul_const]
              congr 1
              have hshift := integral_sub_right_eq_self
                (fun y : V ↦ calderonPsiT t ((x - u) - y) * calderonPsiT t y) u (μ := volume)
              have hconv := convolution_calderonPsiT ht0 (x - u)
              rw [← hconv, ← hshift]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only
              have : x - u - (y - u) = x - y := by abel
              rw [this]
    have hint_tu : Integrable (Function.uncurry fun (t : ℝ) (u : V) ↦
        (calderonConst V)⁻¹ * t⁻¹ * (calderonDilate calderonG t (x - u) * φ u))
        ((volume.restrict (Ioc ε M)).prod volume) := by
      have hcont : ContinuousOn (fun p : ℝ × V ↦
          (calderonConst V)⁻¹ * p.1⁻¹ * (calderonDilate calderonG p.1 (x - p.2) * φ p.2))
          (Icc ε M ×ˢ tsupport (φ : V → ℝ)) := by
        have hfst : ContinuousOn (fun p : ℝ × V ↦ p.1) (Icc ε M ×ˢ tsupport (φ : V → ℝ)) :=
          continuousOn_fst
        have hG : ContinuousOn (fun p : ℝ × V ↦ calderonDilate calderonG p.1 (x - p.2))
            (Icc ε M ×ˢ tsupport (φ : V → ℝ)) := by
          have h1 : ContinuousOn (fun p : ℝ × V ↦ (p.1 ^ finrank ℝ V)⁻¹ *
              calderonG (p.1⁻¹ • (x - p.2))) (Icc ε M ×ˢ tsupport (φ : V → ℝ)) :=
            ((hfst.pow _).inv₀ fun p hp ↦
              (pow_pos (lt_of_lt_of_le hε hp.1.1) _).ne').mul
              (contDiff_calderonG.continuous.comp_continuousOn
                ((hfst.inv₀ fun p hp ↦ (lt_of_lt_of_le hε hp.1.1).ne').smul
                  (continuousOn_const.sub continuousOn_snd)))
          exact h1.congr fun p _ ↦ calderonDilate_apply calderonG p.1 (x - p.2)
        exact (continuousOn_const.mul (hfst.inv₀ fun p hp ↦
          (lt_of_lt_of_le hε hp.1.1).ne')).mul
          (hG.mul (φ.continuous.comp_continuousOn continuousOn_snd))
      have hcomp := (isCompact_Icc (a := ε) (b := M)).prod φ.hasCompactSupport.isCompact
      have hi1 := hcont.integrableOn_compact (μ := volume) hcomp
      have hsub : (volume.restrict (Ioc ε M)).prod volume =
          (volume : Measure (ℝ × V)).restrict (Ioc ε M ×ˢ univ) := by
        rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      rw [hsub]
      set F : ℝ × V → ℝ := fun p ↦
        (calderonConst V)⁻¹ * p.1⁻¹ * (calderonDilate calderonG p.1 (x - p.2) * φ p.2)
      have hi_ind : Integrable ((Icc ε M ×ˢ tsupport (φ : V → ℝ)).indicator F) volume :=
        (integrable_indicator_iff hcomp.measurableSet).mpr hi1
      refine hi_ind.integrableOn.congr_fun (fun p hp ↦ ?_)
        (measurableSet_Ioc.prod MeasurableSet.univ)
      by_cases hu : p.2 ∈ tsupport (φ : V → ℝ)
      · have hmem : p ∈ Icc ε M ×ˢ tsupport (φ : V → ℝ) := ⟨Ioc_subset_Icc_self hp.1, hu⟩
        rw [indicator_of_mem hmem]; rfl
      · have hnmem : p ∉ Icc ε M ×ˢ tsupport (φ : V → ℝ) := fun hm ↦ hu hm.2
        rw [indicator_of_notMem hnmem]
        simp only [Function.uncurry, image_eq_zero_of_notMem_tsupport hu, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap hint_tu]
    have hrep_u : ∀ u : V, (∫ t in Ioc ε M,
        (calderonConst V)⁻¹ * t⁻¹ * (calderonDilate calderonG t (x - u) * φ u)) =
        (calderonDilate calderonTheta ε (x - u) - calderonDilate calderonTheta M (x - u)) *
          φ u := fun u ↦ by
      have hre : (fun t : ℝ ↦
          (calderonConst V)⁻¹ * t⁻¹ * (calderonDilate calderonG t (x - u) * φ u)) =
          fun t : ℝ ↦ ((calderonConst V)⁻¹ * φ u) * (calderonDilate calderonG t (x - u) / t) := by
        ext t; ring
      rw [hre, integral_const_mul, ← integral_calderonDilate_calderonG_Ioc hε hεM (x - u)]
      ring
    simp_rw [hrep_u]
    have hint_th : ∀ t : ℝ, Integrable (fun u : V ↦ calderonDilate calderonTheta t (x - u) * φ u)
        volume := fun t ↦
      (((contDiff_calderonDilate contDiff_calderonTheta t).continuous.comp
        (continuous_const.sub continuous_id)).mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    have hsub_u : (fun u : V ↦
        (calderonDilate calderonTheta ε (x - u) - calderonDilate calderonTheta M (x - u)) * φ u) =
        fun u : V ↦ calderonDilate calderonTheta ε (x - u) * φ u -
          calderonDilate calderonTheta M (x - u) * φ u := funext fun u ↦ sub_mul _ _ _
    rw [hsub_u, integral_sub (hint_th ε) (hint_th M)]
    have hconv_eq : ∀ t : ℝ, ∫ u : V, calderonDilate calderonTheta t (x - u) * φ u =
        calderonThetaConvTest t φ x := fun t ↦ by
      rw [calderonThetaConvTest_apply, ← integral_sub_left_eq_self
        (fun y : V ↦ calderonDilate calderonTheta t y * φ (x - y)) volume x]
      refine integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [sub_sub_cancel])
    rw [hconv_eq ε, hconv_eq M]
    rfl
  rw [← hΨ_eq, hΨ_comm Λ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have htU : t ∈ U := hIcc_U ⟨ht.1.le, ht.2⟩
  simp only [ΦI, map_smul, Complex.real_smul, hΨt_comm t htU Λ]
  push_cast
  ring

/-! ### 3. Double Schur's Test on Truncated Reproducing Expansions -/

private lemma le_mul_of_forall_amgm {x C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ α : ℝ, 0 < α → x ≤ (1 / 2) * C * (α * b ^ 2 + α⁻¹ * a ^ 2)) :
    x ≤ C * a * b := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [mul_zero, zero_mul]
    by_contra hpos
    push Not at hpos
    have hα : 0 < x / (C * b ^ 2 + 1) := div_pos hpos (by positivity)
    have hle := h _ hα
    have h1 : (1 / 2) * C * (x / (C * b ^ 2 + 1) * b ^ 2 + (x / (C * b ^ 2 + 1))⁻¹ * 0 ^ 2) =
        (1 / 2) * x * (C * b ^ 2 / (C * b ^ 2 + 1)) := by ring
    rw [h1] at hle
    have hfrac : C * b ^ 2 / (C * b ^ 2 + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have : (1 / 2) * x * (C * b ^ 2 / (C * b ^ 2 + 1)) ≤ (1 / 2) * x * 1 :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    linarith
  · by_cases hb0 : b = 0
    · subst hb0
      rw [mul_zero]
      by_contra hpos
      push Not at hpos
      have hα : 0 < (C * a ^ 2 + 1) / x := div_pos (by positivity) hpos
      have hle := h _ hα
      have h1 : (1 / 2) * C * ((C * a ^ 2 + 1) / x * 0 ^ 2 + ((C * a ^ 2 + 1) / x)⁻¹ * a ^ 2) =
          (1 / 2) * x * (C * a ^ 2 / (C * a ^ 2 + 1)) := by
        rw [inv_div]; ring
      rw [h1] at hle
      have hfrac : C * a ^ 2 / (C * a ^ 2 + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have : (1 / 2) * x * (C * a ^ 2 / (C * a ^ 2 + 1)) ≤ (1 / 2) * x * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hle := h (a / b) (div_pos ha_pos hb_pos)
      calc x ≤ (1 / 2) * C * (a / b * b ^ 2 + (a / b)⁻¹ * a ^ 2) := hle
        _ = C * a * b := by field_simp [ha_pos.ne', hb_pos.ne']; ring

/-- **Double Schur's test** on truncated Calderón reproducing approximations: if the wavelet matrix
elements of `T₀` satisfy off-diagonal and scale decay of exponent `δ > 0`, then
`‖T₀ (Θ_{ε₁} * φ - Θ_M * φ) (Θ_{ε₂} * ψ - Θ_M * ψ)‖ ≤ C_op * ‖φ‖_2 * ‖ψ‖_2` uniformly in
`0 < ε₁, ε₂ ≤ M`. -/
theorem norm_truncCalderonTest_le
    (T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hdec : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y : V,
      ‖T₀ (calderonPsiTest t y) (calderonPsiTest s x)‖ ≤
        A * (min s t / max s t) ^ δ *
          ((max s t) ^ δ / (max s t + dist x y) ^ ((finrank ℝ V : ℝ) + δ)))
    {ε₁ ε₂ M : ℝ} (hε₁ : 0 < ε₁) (hε₁M : ε₁ ≤ M) (hε₂ : 0 < ε₂) (hε₂M : ε₂ ≤ M)
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    ‖T₀ (truncCalderonTest ε₁ M φ) (truncCalderonTest ε₂ M ψ)‖ ≤
      ((calderonConst V)⁻¹ * A *
        ((volume (ball (0 : V) 1)).toReal * (1 + (finrank ℝ V : ℝ) / δ)) * (2 / δ)) *
        ‖testFunctionToLpComplex φ‖ * ‖testFunctionToLpComplex ψ‖ := by
  set n : ℕ := finrank ℝ V
  set C_V : ℝ := (volume (ball (0 : V) 1)).toReal * (1 + (n : ℝ) / δ)
  have hCV_nn : 0 ≤ C_V := by positivity
  set C_op : ℝ := (calderonConst V)⁻¹ * A * C_V * (2 / δ)
  have hCop_nn : 0 ≤ C_op := mul_nonneg (mul_nonneg (mul_nonneg
    (inv_nonneg.mpr calderonConst_pos.le) hA) hCV_nn) (by positivity)
  set Kst : ℝ → ℝ → ℝ := fun s t ↦ (min s t / max s t) ^ δ
  set Kxy : ℝ → ℝ → V → V → ℝ := fun s t x y ↦
    (max s t) ^ δ / (max s t + dist x y) ^ ((n : ℝ) + δ)
  have hstep1 :
      ‖T₀ (truncCalderonTest ε₁ M φ) (truncCalderonTest ε₂ M ψ)‖ₑ ≤
        ENNReal.ofReal ((calderonConst V)⁻¹ ^ 2 * A) *
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : V, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
            ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
              ENNReal.ofReal (|calderonQReal s ψ x| * |calderonQReal t φ y| / t) := by
    have houter := distribution_truncCalderonTest hε₂ hε₂M ψ (T₀ (truncCalderonTest ε₁ M φ))
    have hinner : ∀ (s : ℝ) (x : V),
        T₀ (truncCalderonTest ε₁ M φ) (calderonPsiTest s x) =
          (calderonConst V : ℂ)⁻¹ *
            ∫ t in Ioc ε₁ M,
              (∫ y : V, (calderonQReal t φ y : ℂ) *
                T₀ (calderonPsiTest t y) (calderonPsiTest s x)) / (t : ℂ) := fun s x ↦ by
      let Λsx : 𝓓'((⊤ : Opens V), ℂ) :=
        { toFun f := T₀ f (calderonPsiTest s x)
          map_add' f₁ f₂ := by rw [map_add, add_apply]
          map_smul' r f := by rw [map_smul, smul_apply]; rfl
          cont := (continuous_eval_const (calderonPsiTest s x)).comp T₀.continuous }
      exact distribution_truncCalderonTest hε₁ hε₁M φ Λsx
    have h1 : ‖T₀ (truncCalderonTest ε₁ M φ) (truncCalderonTest ε₂ M ψ)‖ₑ ≤
        ENNReal.ofReal (calderonConst V)⁻¹ *
          ∫⁻ s in Ioc ε₂ M,
            (∫⁻ x : V, ENNReal.ofReal |calderonQReal s ψ x| *
              ‖T₀ (truncCalderonTest ε₁ M φ) (calderonPsiTest s x)‖ₑ) / ENNReal.ofReal s := by
      rw [houter, eNorm_mul, ← ofReal_norm, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg calderonConst_pos.le]
      gcongr
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs ↦ ?_)
      have hs0 : 0 < s := lt_trans hε₂ hs.1
      rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le,
        ENNReal.ofReal_div_of_pos hs0, ofReal_norm]
      refine ENNReal.div_le_div_right ((eNorm_integral_le_lintegral_eNorm _).trans ?_) _
      refine lintegral_mono fun x ↦ ?_
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ∀ s ∈ Ioc ε₂ M, ∀ x : V,
        ‖T₀ (truncCalderonTest ε₁ M φ) (calderonPsiTest s x)‖ₑ ≤
          ENNReal.ofReal ((calderonConst V)⁻¹ * A) *
            ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
              ENNReal.ofReal (Kst s t) * ENNReal.ofReal (Kxy s t x y) *
                ENNReal.ofReal (|calderonQReal t φ y| / t) := fun s hs x ↦ by
      have hs0 : 0 < s := lt_trans hε₂ hs.1
      rw [hinner s x, eNorm_mul, ← ofReal_norm, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg calderonConst_pos.le,
        ENNReal.ofReal_mul (inv_nonneg.mpr calderonConst_pos.le), mul_assoc]
      gcongr
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht ↦ ?_)).trans
        (lintegral_mono_set fun t ht ↦ lt_trans hε₁ ht.1)
      have ht0 : 0 < t := lt_trans hε₁ ht.1
      rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        ENNReal.ofReal_div_of_pos ht0, ofReal_norm,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (ENNReal.div_le_div_right (eNorm_integral_le_lintegral_eNorm _) _).trans ?_
      rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht0).ne')]
      refine lintegral_mono fun y ↦ ?_
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ofReal_norm]
      have hbd' : ENNReal.ofReal ‖T₀ (calderonPsiTest t y) (calderonPsiTest s x)‖ ≤
          ENNReal.ofReal (A * Kst s t * Kxy s t x y) := ENNReal.ofReal_le_ofReal (hdec hs0 ht0 x y)
      have hKst_nn : 0 ≤ Kst s t :=
        Real.rpow_nonneg (div_nonneg (le_min hs0.le ht0.le) (le_max_of_le_left hs0.le)) _
      calc (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal |calderonQReal t φ y| *
              ENNReal.ofReal ‖T₀ (calderonPsiTest t y) (calderonPsiTest s x)‖)
          ≤ (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal |calderonQReal t φ y| *
              ENNReal.ofReal (A * Kst s t * Kxy s t x y)) := by gcongr
        _ = ENNReal.ofReal A * (ENNReal.ofReal (Kst s t) * ENNReal.ofReal (Kxy s t x y) *
              ENNReal.ofReal (|calderonQReal t φ y| / t)) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hA hKst_nn), ENNReal.ofReal_mul hA,
              ENNReal.ofReal_div_of_pos ht0, ENNReal.div_eq_inv_mul]
            ring
    refine h1.trans ?_
    rw [show (calderonConst V)⁻¹ ^ 2 * A = (calderonConst V)⁻¹ * ((calderonConst V)⁻¹ * A) by ring,
      ENNReal.ofReal_mul (inv_nonneg.mpr calderonConst_pos.le), mul_assoc]
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs ↦ ?_)).trans
      (lintegral_mono_set fun s hs ↦ lt_trans hε₂ hs.1)
    have hs0 : 0 < s := lt_trans hε₂ hs.1
    rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs0).ne'),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have h2x := h2 s hs x
    have hmul : (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal |calderonQReal s ψ x| *
        ‖T₀ (truncCalderonTest ε₁ M φ) (calderonPsiTest s x)‖ₑ) ≤
        ENNReal.ofReal ((calderonConst V)⁻¹ * A) *
          ((ENNReal.ofReal s)⁻¹ * ENNReal.ofReal |calderonQReal s ψ x| *
            ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
              ENNReal.ofReal (Kst s t) * ENNReal.ofReal (Kxy s t x y) *
                ENNReal.ofReal (|calderonQReal t φ y| / t)) := by
      calc (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal |calderonQReal s ψ x| *
              ‖T₀ (truncCalderonTest ε₁ M φ) (calderonPsiTest s x)‖ₑ)
          ≤ (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal |calderonQReal s ψ x| *
              (ENNReal.ofReal ((calderonConst V)⁻¹ * A) *
                ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
                  ENNReal.ofReal (Kst s t) * ENNReal.ofReal (Kxy s t x y) *
                    ENNReal.ofReal (|calderonQReal t φ y| / t))) := by gcongr
        _ = _ := by ring
    refine hmul.trans ?_
    gcongr
    have hc_ntop : (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal |calderonQReal s ψ x| ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs0).ne')
        ENNReal.ofReal_ne_top
    rw [← lintegral_const_mul' _ _ hc_ntop]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    rw [← lintegral_const_mul' _ _ hc_ntop]
    refine lintegral_mono fun y ↦ le_of_eq ?_
    rw [ENNReal.ofReal_div_of_pos hs0, ENNReal.div_eq_inv_mul,
      ENNReal.ofReal_div_of_pos ht0, ENNReal.ofReal_div_of_pos ht0,
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  refine le_mul_of_forall_amgm hCop_nn (norm_nonneg _) (norm_nonneg _) fun α hα ↦ ?_
  have hRHS_nn : 0 ≤ (1 / 2) * C_op *
      (α * ‖testFunctionToLpComplex ψ‖ ^ 2 + α⁻¹ * ‖testFunctionToLpComplex φ‖ ^ 2) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn, ofReal_norm]
  refine hstep1.trans ?_
  set S : Set (ℝ × V) := Ioi (0 : ℝ) ×ˢ univ
  set qSq : 𝓓((⊤ : Opens V), ℝ) → ℝ × V → ℝ := fun g ↦
    S.indicator (fun q : ℝ × V ↦ |calderonQReal q.1 g q.2| ^ 2)
  set μ : Measure (ℝ × V) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  set F1 : (ℝ × V) × (ℝ × V) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Kst p.1.1 p.2.1 / p.1.1) * ENNReal.ofReal (Kxy p.1.1 p.2.1 p.1.2 p.2.2) *
      ENNReal.ofReal ((1 / 2) * α * qSq ψ p.1 / p.2.1)
  set F2 : (ℝ × V) × (ℝ × V) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Kst p.1.1 p.2.1 / p.1.1) * ENNReal.ofReal (Kxy p.1.1 p.2.1 p.1.2 p.2.2) *
      ENNReal.ofReal ((1 / 2) * α⁻¹ * qSq φ p.2 / p.2.1)
  have hmeas_Kst : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦
      ENNReal.ofReal (Kst p.1.1 p.2.1 / p.1.1)) := by
    have h1 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.1.1) := measurable_fst.comp measurable_fst
    have h2 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.2.1) := measurable_fst.comp measurable_snd
    exact ((((h1.min h2).div (h1.max h2)).pow_const δ).div h1).ennreal_ofReal
  have hmeas_Kxy : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦
      ENNReal.ofReal (Kxy p.1.1 p.2.1 p.1.2 p.2.2)) := by
    have h1 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.1.1) := measurable_fst.comp measurable_fst
    have h2 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.2.1) := measurable_fst.comp measurable_snd
    have hx : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.1.2) := measurable_snd.comp measurable_fst
    have hy : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.2.2) := measurable_snd.comp measurable_snd
    have hd : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ dist p.1.2 p.2.2) :=
      continuous_dist.measurable.comp (hx.prodMk hy)
    exact (((h1.max h2).pow_const δ).div
      (((h1.max h2).add hd).pow_const ((n : ℝ) + δ))).ennreal_ofReal
  have hmeas_F1 : Measurable F1 := by
    refine (hmeas_Kst.mul hmeas_Kxy).mul ?_
    have hq1 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ qSq ψ p.1) :=
      (measurable_indicator_calderonQReal_sq ψ).comp measurable_fst
    have ht2 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.2.1) := measurable_fst.comp measurable_snd
    exact ((hq1.const_mul ((1 / 2) * α)).div ht2).ennreal_ofReal
  have hmeas_F2 : Measurable F2 := by
    refine (hmeas_Kst.mul hmeas_Kxy).mul ?_
    have hq2 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ qSq φ p.2) :=
      (measurable_indicator_calderonQReal_sq φ).comp measurable_snd
    have ht2 : Measurable (fun p : (ℝ × V) × (ℝ × V) ↦ p.2.1) := measurable_fst.comp measurable_snd
    exact ((hq2.const_mul ((1 / 2) * α⁻¹)).div ht2).ennreal_ofReal
  have hamgm : ∀ (s t : ℝ) (x y : V), 0 < t →
      ENNReal.ofReal (|calderonQReal s ψ x| * |calderonQReal t φ y| / t) ≤
        ENNReal.ofReal ((1 / 2) * α * |calderonQReal s ψ x| ^ 2 / t) +
          ENNReal.ofReal ((1 / 2) * α⁻¹ * |calderonQReal t φ y| ^ 2 / t) := fun s t x y ht0 ↦ by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ ht0.le
    have hsq : 0 ≤ (α * |calderonQReal s ψ x| - |calderonQReal t φ y|) ^ 2 := sq_nonneg _
    have hmul : 2 * α * (|calderonQReal s ψ x| * |calderonQReal t φ y|) ≤
        α ^ 2 * |calderonQReal s ψ x| ^ 2 + |calderonQReal t φ y| ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * α)
    have hL : 2 * α * (|calderonQReal s ψ x| * |calderonQReal t φ y|) / (2 * α) =
        |calderonQReal s ψ x| * |calderonQReal t φ y| := by field_simp [hα.ne']
    have hR : (α ^ 2 * |calderonQReal s ψ x| ^ 2 + |calderonQReal t φ y| ^ 2) / (2 * α) =
        (1 / 2) * α * |calderonQReal s ψ x| ^ 2 + (1 / 2) * α⁻¹ * |calderonQReal t φ y| ^ 2 := by
      field_simp [hα.ne']
    linarith
  have hsplit_int :
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : V, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
        ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
          ENNReal.ofReal (|calderonQReal s ψ x| * |calderonQReal t φ y| / t)) ≤
        (∫⁻ p, F1 p ∂(μ.prod μ)) + ∫⁻ p, F2 p ∂(μ.prod μ) := by
    have hsum : (∫⁻ p, F1 p ∂(μ.prod μ)) + ∫⁻ p, F2 p ∂(μ.prod μ) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : V, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
          (F1 ((s, x), (t, y)) + F2 ((s, x), (t, y))) := by
      have hmeas_sum : Measurable (fun p ↦ F1 p + F2 p) := hmeas_F1.add hmeas_F2
      rw [← lintegral_add_left hmeas_F1,
        lintegral_prod (fun p ↦ F1 p + F2 p) hmeas_sum.aemeasurable,
        lintegral_prod (fun q : ℝ × V ↦ ∫⁻ r : ℝ × V, F1 (q, r) + F2 (q, r) ∂μ)
          hmeas_sum.lintegral_prod_right'.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ lintegral_congr fun x ↦ ?_
      exact lintegral_prod (fun r : ℝ × V ↦ F1 ((s, x), r) + F2 ((s, x), r))
        (hmeas_sum.comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [hsum]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun s hs ↦ lintegral_mono fun x ↦
      setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ lintegral_mono fun y ↦ ?_))
    dsimp only [F1, F2, qSq]
    rw [indicator_of_mem (⟨hs, mem_univ x⟩ : (s, x) ∈ S),
      indicator_of_mem (⟨ht, mem_univ y⟩ : (t, y) ∈ S), ← mul_add]
    gcongr
    exact hamgm s t x y ht
  have hterm_bound : ∀ (g : 𝓓((⊤ : Opens V), ℝ)) {β : ℝ}, 0 < β →
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : V, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
        ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
          ENNReal.ofReal ((1 / 2) * β * |calderonQReal s g x| ^ 2 / t)) ≤
        ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * β *
          calderonConst V * ‖testFunctionToLpComplex g‖ ^ 2) := fun g {β} hβ ↦ by
    have hinner_s : ∀ s ∈ Ioi (0 : ℝ), ∀ x : V,
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
          ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
            ENNReal.ofReal ((1 / 2) * β * |calderonQReal s g x| ^ 2 / t)) ≤
          ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * β) *
            (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) := fun s hs x ↦ by
      have hs0 : 0 < s := hs
      have hrewrite : ∀ t ∈ Ioi (0 : ℝ),
          (∫⁻ y : V, ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
            ENNReal.ofReal ((1 / 2) * β * |calderonQReal s g x| ^ 2 / t)) ≤
            ENNReal.ofReal ((1 / 2) * β) *
              (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) *
              ENNReal.ofReal C_V * ENNReal.ofReal (Kst s t / t) := fun t ht ↦ by
        have ht0 : 0 < t := ht
        have hm0 : 0 < max s t := lt_max_of_lt_left hs0
        have hconst : ∀ y : V,
            ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
              ENNReal.ofReal ((1 / 2) * β * |calderonQReal s g x| ^ 2 / t) =
              (ENNReal.ofReal ((1 / 2) * β) *
                (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) *
                ENNReal.ofReal (Kst s t / t)) * ENNReal.ofReal (Kxy s t x y) := fun y ↦ by
          rw [ENNReal.ofReal_div_of_pos hs0, ENNReal.ofReal_div_of_pos ht0,
            ENNReal.ofReal_div_of_pos ht0, ENNReal.ofReal_mul (by positivity)]
          simp_rw [ENNReal.div_eq_inv_mul]
          ring
        simp_rw [hconst]
        have hc_ntop : ENNReal.ofReal ((1 / 2) * β) *
            (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) *
            ENNReal.ofReal (Kst s t / t) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hs0).ne'))
            ENNReal.ofReal_ne_top
        rw [lintegral_const_mul' _ _ hc_ntop]
        calc _ ≤ (ENNReal.ofReal ((1 / 2) * β) *
                (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) *
                ENNReal.ofReal (Kst s t / t)) * ENNReal.ofReal C_V := by
              gcongr; exact lintegral_spatial_schur hm0 hδ x
          _ = ENNReal.ofReal ((1 / 2) * β) *
                (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) *
                ENNReal.ofReal C_V * ENNReal.ofReal (Kst s t / t) := by ring
      refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hrewrite)).trans ?_
      have hc2_ntop : ENNReal.ofReal ((1 / 2) * β) *
          (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) *
          ENNReal.ofReal C_V ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hs0).ne'))
          ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' _ _ hc2_ntop]
      calc _ ≤ (ENNReal.ofReal ((1 / 2) * β) *
              (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) *
              ENNReal.ofReal C_V) * ENNReal.ofReal (2 / δ) := by
            gcongr; exact lintegral_scale_schur hs0 hδ
        _ = (ENNReal.ofReal ((1 / 2) * β) * ENNReal.ofReal C_V * ENNReal.ofReal (2 / δ)) *
              (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) := by ring
        _ = ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * β) *
              (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s) := by
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun s hs ↦
      lintegral_mono (hinner_s s hs))).trans ?_
    have hmul_out : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ x : V, ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * β) *
          (ENNReal.ofReal (|calderonQReal s g x| ^ 2) / ENNReal.ofReal s)) =
        ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * β) *
          ((∫⁻ x : V, ENNReal.ofReal (|calderonQReal s g x| ^ 2)) / ENNReal.ofReal s) := by
      intro s hs
      have hs0 : 0 < s := hs
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      simp_rw [ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs0).ne')]
    rw [setLIntegral_congr_fun measurableSet_Ioi hmul_out,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_calderonQReal_sq_div g,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal <| le_of_eq ?_
    ring
  have hF1_le : ∫⁻ p, F1 p ∂(μ.prod μ) ≤
      ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * α *
        calderonConst V * ‖testFunctionToLpComplex ψ‖ ^ 2) := by
    rw [lintegral_prod _ hmeas_F1.aemeasurable,
      lintegral_prod (fun q : ℝ × V ↦ ∫⁻ r : ℝ × V, F1 (q, r) ∂μ)
        hmeas_F1.lintegral_prod_right'.aemeasurable]
    have hinner_eq : ∀ s ∈ Ioi (0 : ℝ), ∀ x : V,
        (∫⁻ q, F1 ((s, x), q) ∂μ) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
            ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
              ENNReal.ofReal ((1 / 2) * α * |calderonQReal s ψ x| ^ 2 / t) := fun s hs x ↦ by
      rw [lintegral_prod (fun q : ℝ × V ↦ F1 ((s, x), q))
        (hmeas_F1.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ lintegral_congr fun y ↦ ?_
      dsimp only [F1, qSq]
      rw [indicator_of_mem (⟨hs, mem_univ x⟩ : (s, x) ∈ S)]
    refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun s hs ↦
      lintegral_mono fun x ↦ le_of_eq (hinner_eq s hs x))).trans ?_
    exact hterm_bound ψ hα
  have hF2_le : ∫⁻ p, F2 p ∂(μ.prod μ) ≤
      ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * α⁻¹ *
        calderonConst V * ‖testFunctionToLpComplex φ‖ ^ 2) := by
    rw [lintegral_prod_symm' _ hmeas_F2,
      lintegral_prod (fun q : ℝ × V ↦ ∫⁻ p : ℝ × V, F2 (p, q) ∂μ)
        (hmeas_F2.comp measurable_swap).lintegral_prod_right'.aemeasurable]
    have hinner_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ y : V,
        (∫⁻ q, F2 (q, (t, y)) ∂μ) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : V,
            ENNReal.ofReal (Kst t s / t) * ENNReal.ofReal (Kxy t s y x) *
              ENNReal.ofReal ((1 / 2) * α⁻¹ * |calderonQReal t φ y| ^ 2 / s) := fun t ht y ↦ by
      have ht0 : 0 < t := ht
      rw [lintegral_prod (fun q : ℝ × V ↦ F2 (q, (t, y)))
        (hmeas_F2.comp (measurable_id.prodMk measurable_const)).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hs
      refine lintegral_congr fun x ↦ ?_
      dsimp only [F2, qSq]
      rw [indicator_of_mem (⟨ht, mem_univ y⟩ : (t, y) ∈ S)]
      have hKst_symm : Kst s t = Kst t s := by dsimp only [Kst]; rw [min_comm, max_comm]
      have hKxy_symm : Kxy s t x y = Kxy t s y x := by
        dsimp only [Kxy]; rw [max_comm, dist_comm]
      rw [hKst_symm, hKxy_symm, ENNReal.ofReal_div_of_pos hs0, ENNReal.ofReal_div_of_pos ht0,
        ENNReal.ofReal_div_of_pos ht0, ENNReal.ofReal_div_of_pos hs0]
      simp_rw [ENNReal.div_eq_inv_mul]
      ring
    refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦
      lintegral_mono fun y ↦ le_of_eq (hinner_eq t ht y))).trans ?_
    exact hterm_bound φ (inv_pos.mpr hα)
  have hcomb : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : V, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
        ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
          ENNReal.ofReal (|calderonQReal s ψ x| * |calderonQReal t φ y| / t)) ≤
      ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * α *
          calderonConst V * ‖testFunctionToLpComplex ψ‖ ^ 2) +
        ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * α⁻¹ *
          calderonConst V * ‖testFunctionToLpComplex φ‖ ^ 2) :=
    hsplit_int.trans (add_le_add hF1_le hF2_le)
  have hc_nn : 0 ≤ calderonConst V := calderonConst_pos.le
  calc ENNReal.ofReal ((calderonConst V)⁻¹ ^ 2 * A) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : V, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : V,
          ENNReal.ofReal (Kst s t / s) * ENNReal.ofReal (Kxy s t x y) *
            ENNReal.ofReal (|calderonQReal s ψ x| * |calderonQReal t φ y| / t)
      ≤ ENNReal.ofReal ((calderonConst V)⁻¹ ^ 2 * A) *
          (ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * α *
              calderonConst V * ‖testFunctionToLpComplex ψ‖ ^ 2) +
            ENNReal.ofReal ((1 / 2) * C_V * (2 / δ) * α⁻¹ *
              calderonConst V * ‖testFunctionToLpComplex φ‖ ^ 2)) := by gcongr
    _ = ENNReal.ofReal ((1 / 2) * C_op *
          (α * ‖testFunctionToLpComplex ψ‖ ^ 2 + α⁻¹ * ‖testFunctionToLpComplex φ‖ ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [C_op]
        have hc_ne : calderonConst V ≠ 0 := calderonConst_pos.ne'
        field_simp [hc_ne]

end SchurBounds

end MeasureTheory

end
