module

public import PaperLib.Probability.StochasticProcess.FractionalVolterraMartingale
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Underlying Brownian Motion and Filtered Martingale Structure of Fractional Brownian Motion

Building on `PaperLib.Probability.StochasticProcess.FractionalVolterraMartingale`, this module
establishes joint Gaussianity of `(W, M, B)`, computes all covariances and increment orthogonality
relations of the Norros--Valkeila--Virtamo underlying Brownian motion `fbmUnderlyingBrownian H W`,
and proves that it is a standard Brownian motion adapted and with independent increments with
respect to the natural filtration of `W` (and its ambient null augmentation).

## Main results

* `ProbabilityTheory.isGaussianProcess_fbm_martingale_brownian`: joint Gaussianity, square
  integrability, and zero mean of `(W, M, B)` via `L²(P)` Riemann-sum and truncation approximation.
* `ProbabilityTheory.covariance_fbmUnderlyingBrownian_sub_fbm_eq_zero`,
  `ProbabilityTheory.covariance_fbmUnderlyingBrownian_martingale`,
  `ProbabilityTheory.covariance_fbmUnderlyingBrownian_self`,
  `ProbabilityTheory.covariance_fbmUnderlyingBrownian`: increment orthogonality
  `cov[B_t - B_s, W_v] = 0` (`v ≤ s ≤ t`), cross-covariance `cov[B_t, M_u]`, and Brownian
  covariance `cov[B_s, B_t] = min s t`.
* `ProbabilityTheory.isBrownianReal_fbmUnderlyingBrownian`,
  `ProbabilityTheory.adapted_fbmFundamentalMartingale`,
  `ProbabilityTheory.adapted_fbmUnderlyingBrownian`,
  `ProbabilityTheory.isFilteredPreBrownianReal_fbmUnderlyingBrownian`,
  `ProbabilityTheory.isFilteredPreBrownianReal_fbmUnderlyingBrownian_ambientNullAugmentation`:
  `fbmUnderlyingBrownian H W` is a standard Brownian motion adapted and with independent increments
  in the natural filtration of `W` and its ambient null augmentation.
-/

open MeasureTheory Set Filter Topology NNReal ENNReal
open scoped Real ProbabilityTheory

public section

namespace ProbabilityTheory

variable {Ω : Type*}

/-! ### Private `L²(P)` and integral helpers -/

section PrivateHelpers

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrableOn_Ioo_rpow_of_gt_neg_one {α a : ℝ} (hα : -1 < α) (_ha : 0 ≤ a) :
    IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 a) :=
  (intervalIntegral.intervalIntegrable_rpow' hα (a := 0) (b := a)).1.mono_set Ioo_subset_Ioc_self

private lemma setIntegral_Ioo_split {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b)) :
    ∫ s in Ioo a b, f s = (∫ s in Ioo a m, f s) + ∫ s in Ioo m b, f s := by
  have h1 : IntegrableOn f (Ioc a m) :=
    (hf.mono_set (Ioo_subset_Ioo_right hmb)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have h2 : IntegrableOn f (Ioc m b) :=
    (hf.mono_set (Ioo_subset_Ioo_left ham)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hdisj : Disjoint (Ioc a m) (Ioc m b) :=
    disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← setIntegral_union hdisj measurableSet_Ioc h1 h2,
    Ioc_union_Ioc_eq_Ioc ham hmb]

private lemma tendsto_setIntegral_Ioo_of_tendsto {a b : ℕ → ℝ} {c d : ℝ} {f : ℝ → ℝ}
    (ha_ge : ∀ n, c ≤ a n) (hb_le : ∀ n, b n ≤ d)
    (ha_lim : Tendsto a atTop (𝓝 c)) (hb_lim : Tendsto b atTop (𝓝 d))
    (hf : IntegrableOn f (Ioo c d)) :
    Tendsto (fun n ↦ ∫ s in Ioo (a n) (b n), f s) atTop (𝓝 (∫ s in Ioo c d, f s)) := by
  have heq : ∀ n, ∫ s in Ioo (a n) (b n), f s =
      ∫ s in Ioo c d, Set.indicator (Ioo (a n) (b n)) f s := fun n ↦ by
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo (ha_ge n) (hb_le n))]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖f s‖)
    (fun n ↦ hf.1.indicator measurableSet_Ioo) hf.norm
    (fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hev : ∀ᶠ n in atTop, s ∈ Ioo (a n) (b n) := by
    filter_upwards [ha_lim.eventually (gt_mem_nhds hs.1),
      hb_lim.eventually (lt_mem_nhds hs.2)] with n h1 h2 using ⟨h1, h2⟩
  exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn f).symm)

private lemma eLpNorm_two_eq_lintegral {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) ^ (2⁻¹ : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div]

private lemma abs_integral_mul_le_of_L2 {X Y : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P)
    (hXa : ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal a ^ (2 : ℝ))
    (hYb : ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal b ^ (2 : ℝ)) :
    |∫ ω, X ω * Y ω ∂P| ≤ a * b := by
  have hle : ‖∫ ω, X ω * Y ω ∂P‖ₑ ≤ ENNReal.ofReal (a * b) := by
    calc ‖∫ ω, X ω * Y ω ∂P‖ₑ
        ≤ ∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P :=
          (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun _ ↦ eNorm_mul _ _)
      _ ≤ (∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hXm.eNorm hYm.eNorm
      _ = ENNReal.ofReal (a * b) := by
          rw [hXa, hYb, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num [ENNReal.ofReal_mul ha]
  rw [Real.eNorm_eq_ofReal_abs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hb)).mp hle

private lemma lintegral_enorm_mul_ofReal_lt_top {S : Set ℝ} (hS : MeasurableSet S)
    {φ ψ : ℝ → ℝ} (hψ : ∀ s ∈ S, 0 ≤ ψ s)
    (hint : IntegrableOn (fun s ↦ |φ s| * ψ s) S) :
    ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s) < ⊤ := by
  rw [show ∫⁻ s in S, ‖φ s‖ₑ * ENNReal.ofReal (ψ s) = ∫⁻ s in S, ‖|φ s| * ψ s‖ₑ from
    setLIntegral_congr_fun hS fun s hs ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs,
        abs_of_nonneg (hψ s hs), ENNReal.ofReal_mul (abs_nonneg _)]]
  exact hint.2

private lemma covariance_eq_integral_mul_of_mean_zero [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    cov[X, Y; P] = ∫ ω, X ω * Y ω ∂P := by
  rw [ProbabilityTheory.covariance_eq_sub hX hY, hX0, hY0]; simp [Pi.mul_apply]

private lemma lintegral_enorm_sq_eq_ofReal_integral_sq
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, (X ω) ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma lintegral_enorm_sq_fbm {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hW : IsFractionalBrownianMotion H W P) (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ ω, ‖W s.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (s ^ H) ^ (2 : ℝ) := by
  have hint_sq : ∫ ω, (W s.toNNReal ω) ^ 2 ∂P = s ^ (2 * H) := by
    have h := hW.integral_sub_sq hH0.ne' 0 s.toNNReal
    have hcongr : (fun ω ↦ (W s.toNNReal ω - W 0 ω) ^ 2) =ᵐ[P] fun ω ↦ (W s.toNNReal ω) ^ 2 :=
      (hW.eval_zero_ae_eq_zero hH0).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr] at h
    simpa [Real.coe_toNNReal s hs, abs_of_nonneg hs] using h
  rw [lintegral_enorm_sq_eq_ofReal_integral_sq
    (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,
    hint_sq, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hs _), ← Real.rpow_natCast, ← Real.rpow_mul hs]
  congr 2; ring

private lemma lintegral_enorm_sq_fbm_sub {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hW : IsFractionalBrownianMotion H W P) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ ω, ‖W s.toNNReal ω - W t.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P =
      ENNReal.ofReal ((t - s) ^ H) ^ (2 : ℝ) := by
  have hint_sq : ∫ ω, (W s.toNNReal ω - W t.toNNReal ω) ^ 2 ∂P = (t - s) ^ (2 * H) := by
    have h := hW.integral_sub_sq hH0.ne' s.toNNReal t.toNNReal
    rw [show (fun ω ↦ (W t.toNNReal ω - W s.toNNReal ω) ^ 2) =
        fun ω ↦ (W s.toNNReal ω - W t.toNNReal ω) ^ 2 from funext fun ω ↦ by ring] at h
    simpa [Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst),
      abs_of_nonneg (sub_nonneg.mpr hst)] using h
  have hlin := lintegral_enorm_sq_eq_ofReal_integral_sq
    ((hW.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two.sub
      (hW.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two)
  simp only [Pi.sub_apply] at hlin
  rw [hlin, hint_sq, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg (sub_nonneg.mpr hst) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hst)]
  congr 2; ring

end PrivateHelpers

/-! ### Joint Gaussianity of `(W, M, B)` and `L²(P)` Fubini for `fbmUnderlyingBrownian` -/

section JointGaussianity

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private def IsL2LinearApprox {T : Type*} (P : Measure Ω) (X : T → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (idx : Fin m → T) (c : Fin m → ℝ),
    eLpNorm ((fun ω ↦ ∑ k : Fin m, c k * X (idx k) ω) - Z) 2 P ≤ ENNReal.ofReal ε

private lemma isGaussianProcess_sum_elim_of_approx {T S : Type*}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    {Z : S → Ω → ℝ} (hZ : ∀ s, AEMeasurable (Z s) P)
    (happrox : ∀ s, IsL2LinearApprox P X (Z s)) :
    IsGaussianProcess (Sum.elim X Z) P := by
  classical
  have hex : ∀ (s : S) (n : ℕ), ∃ (m : ℕ) (idx : Fin m → T) (c : Fin m → ℝ),
      eLpNorm ((fun ω ↦ ∑ k : Fin m, c k * X (idx k) ω) - Z s) 2 P ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun s n ↦ happrox s _ (by positivity)
  choose m idx c hbd using hex
  let Y : ℕ → T ⊕ S → Ω → ℝ := fun n ↦
    Sum.elim X (fun s ω ↦ ∑ k : Fin (m s n), c s n k * X (idx s n k) ω)
  have hY_gp : ∀ n, IsGaussianProcess (Y n) P := fun n ↦ hX.of_isGaussianProcess fun u ↦ by
    cases u with
    | inl t =>
      refine ⟨{t}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({t} : Finset T) ↦ ℝ)
        ⟨t, Finset.mem_singleton_self t⟩, fun _ ↦ rfl⟩
    | inr s =>
      let I : Finset T := Finset.univ.image (idx s n)
      refine ⟨I, ∑ k : Fin (m s n), c s n k • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : I ↦ ℝ) ⟨idx s n k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩,
        fun ω ↦ ?_⟩
      simp [Y, smul_eq_mul, Finset.restrict]
  refine (IsGaussianProcess.of_tendsto_eLpNorm_two (Y := Y) (l := atTop) (fun u ↦ ?_) hY_gp
    (fun u ↦ ?_)).1
  · cases u with
    | inl t => exact (hX.hasGaussianLaw_eval t).aemeasurable
    | inr s => exact hZ s
  · cases u with
    | inl t => simp [Y, sub_self]
    | inr s =>
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ zero_le) (fun n ↦ hbd s n)

private lemma IsL2LinearApprox.eval {T : Type*} {X : T → Ω → ℝ} (t : T) :
    IsL2LinearApprox P X (X t) := fun _ _ ↦ ⟨1, fun _ ↦ t, fun _ ↦ 1, by simp [sub_self]⟩

private lemma IsL2LinearApprox.const_mul {T : Type*} {X : T → Ω → ℝ} {Z : Ω → ℝ}
    (h : IsL2LinearApprox P X Z) (a : ℝ) : IsL2LinearApprox P X (fun ω ↦ a * Z ω) := by
  intro ε hε
  obtain ⟨m, idx, c, hbd⟩ := h (ε / (|a| + 1)) (by positivity)
  refine ⟨m, idx, fun k ↦ a * c k, ?_⟩
  rw [show (fun ω ↦ ∑ k : Fin m, (a * c k) * X (idx k) ω) - (fun ω ↦ a * Z ω) =
      a • ((fun ω ↦ ∑ k : Fin m, c k * X (idx k) ω) - Z) from
    funext fun ω ↦ by simp [Pi.sub_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_sub],
    eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  calc ENNReal.ofReal |a| * eLpNorm ((fun ω ↦ ∑ k : Fin m, c k * X (idx k) ω) - Z) 2 P
      ≤ ENNReal.ofReal |a| * ENNReal.ofReal (ε / (|a| + 1)) := by gcongr
    _ = ENNReal.ofReal (|a| * (ε / (|a| + 1))) := (ENNReal.ofReal_mul (abs_nonneg a)).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg a])

private lemma IsL2LinearApprox.sub {T : Type*} {X : T → Ω → ℝ} {Z₁ Z₂ : Ω → ℝ}
    (h₁ : IsL2LinearApprox P X Z₁) (h₂ : IsL2LinearApprox P X Z₂) :
    IsL2LinearApprox P X (Z₁ - Z₂) := by
  intro ε hε
  obtain ⟨m₁, idx₁, c₁, hbd₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨m₂, idx₂, c₂, hbd₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨m₁ + m₂, Fin.addCases idx₁ idx₂, Fin.addCases c₁ (fun k ↦ -c₂ k), ?_⟩
  rw [show (fun ω ↦ ∑ k : Fin (m₁ + m₂),
        Fin.addCases c₁ (fun k ↦ -c₂ k) k * X (Fin.addCases idx₁ idx₂ k) ω) - (Z₁ - Z₂) =
      ((fun ω ↦ ∑ k : Fin m₁, c₁ k * X (idx₁ k) ω) - Z₁) +
      (-((fun ω ↦ ∑ k : Fin m₂, c₂ k * X (idx₂ k) ω) - Z₂)) from funext fun ω ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib]; ring]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_neg]
  exact (add_le_add hbd₁ hbd₂).trans_eq (by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf)

private lemma lintegral_enorm_sq_martingale [IsProbabilityMeasure P] {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ ω, ‖fbmFundamentalMartingale H W s.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P =
      ENNReal.ofReal (fbmConstC2 H * s ^ (1 - H)) ^ (2 : ℝ) := by
  obtain ⟨hM_mem, hM_mean, _, hcov_MM⟩ :=
    covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  have hint_sq : ∫ ω, (fbmFundamentalMartingale H W s.toNNReal ω) ^ 2 ∂P =
      (fbmConstC2 H * s ^ (1 - H)) ^ 2 := by
    have h := hcov_MM s.toNNReal s.toNNReal
    rw [covariance_eq_integral_mul_of_mean_zero (hM_mem _) (hM_mem _) (hM_mean _) (hM_mean _),
      min_self, Real.coe_toNNReal s hs] at h
    rw [show ∫ ω, (fbmFundamentalMartingale H W s.toNNReal ω) ^ 2 ∂P =
        ∫ ω, fbmFundamentalMartingale H W s.toNNReal ω *
          fbmFundamentalMartingale H W s.toNNReal ω ∂P by simp_rw [sq],
      h, mul_pow, ← Real.rpow_natCast (s ^ (1 - H)), ← Real.rpow_mul hs]
    congr 2; ring
  rw [lintegral_enorm_sq_eq_ofReal_integral_sq (hM_mem _), hint_sq,
    show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (mul_nonneg (fbmConstC2_pos hH0 hH1).le (Real.rpow_nonneg hs _))]

private lemma eLpNorm_two_martingale_sub [IsProbabilityMeasure P] {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    eLpNorm (fbmFundamentalMartingale H W s.toNNReal - fbmFundamentalMartingale H W u.toNNReal)
        2 P =
      ENNReal.ofReal (fbmConstC2 H * |s ^ (2 - 2 * H) - u ^ (2 - 2 * H)| ^ (1 / 2 : ℝ)) := by
  obtain ⟨hM_mem, hM_mean, _, hcov_MM⟩ :=
    covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  have hdiff_mem := (hM_mem s.toNNReal).sub (hM_mem u.toNNReal)
  have hsq : ∫ ω, (fbmFundamentalMartingale H W s.toNNReal ω -
        fbmFundamentalMartingale H W u.toNNReal ω) ^ 2 ∂P =
      (fbmConstC2 H) ^ 2 * |s ^ (2 - 2 * H) - u ^ (2 - 2 * H)| := by
    have ha : Integrable (fun ω ↦ (fbmFundamentalMartingale H W s.toNNReal ω) ^ 2) P :=
      (hM_mem s.toNNReal).integrable_sq
    have hb : Integrable (fun ω ↦ (fbmFundamentalMartingale H W u.toNNReal ω) ^ 2) P :=
      (hM_mem u.toNNReal).integrable_sq
    have hab : Integrable (fun ω ↦ fbmFundamentalMartingale H W s.toNNReal ω *
        fbmFundamentalMartingale H W u.toNNReal ω) P :=
      (hM_mem s.toNNReal).integrable_mul (hM_mem u.toNNReal)
    have h2ab : Integrable (fun ω ↦ 2 * (fbmFundamentalMartingale H W s.toNNReal ω *
        fbmFundamentalMartingale H W u.toNNReal ω)) P := hab.const_mul 2
    have hsub : Integrable (fun ω ↦ (fbmFundamentalMartingale H W s.toNNReal ω) ^ 2 -
        2 * (fbmFundamentalMartingale H W s.toNNReal ω *
          fbmFundamentalMartingale H W u.toNNReal ω)) P := ha.sub h2ab
    rw [show (fun ω ↦ (fbmFundamentalMartingale H W s.toNNReal ω -
          fbmFundamentalMartingale H W u.toNNReal ω) ^ 2) =
        fun ω ↦ (fbmFundamentalMartingale H W s.toNNReal ω) ^ 2 -
          2 * (fbmFundamentalMartingale H W s.toNNReal ω *
            fbmFundamentalMartingale H W u.toNNReal ω) +
          (fbmFundamentalMartingale H W u.toNNReal ω) ^ 2 from funext fun ω ↦ by ring,
      integral_add hsub hb, integral_sub ha h2ab, integral_const_mul]
    have hcov : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
        ∫ ω, fbmFundamentalMartingale H W a.toNNReal ω *
          fbmFundamentalMartingale H W b.toNNReal ω ∂P =
        (fbmConstC2 H) ^ 2 * (min a b) ^ (2 - 2 * H) := fun ha0 hb0 ↦ by
      rw [← covariance_eq_integral_mul_of_mean_zero (hM_mem _) (hM_mem _) (hM_mean _) (hM_mean _),
        hcov_MM, Real.coe_toNNReal _ ha0, Real.coe_toNNReal _ hb0]
    simp_rw [sq]; rw [hcov hs hs, hcov hu hu, hcov hs hu, min_self, min_self]
    rcases le_total s u with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr
        (Real.rpow_le_rpow hs hle (by linarith)))]; ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow hu hle (by linarith)))]; ring
  rw [eLpNorm_two_eq_lintegral hdiff_mem.aestronglyMeasurable,
    lintegral_enorm_sq_eq_ofReal_integral_sq hdiff_mem]
  simp only [Pi.sub_apply]
  rw [hsq, ← one_div, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow (sq_nonneg _) (abs_nonneg _),
    show ((fbmConstC2 H) ^ 2) ^ (1 / 2 : ℝ) = fbmConstC2 H by
      rw [← Real.rpow_natCast (fbmConstC2 H) 2, ← Real.rpow_mul (fbmConstC2_pos hH0 hH1).le]
      norm_num]

private lemma integrableOn_rpow_mul_martingale_bound {H t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ |s ^ (H - 3 / 2)| * (fbmConstC2 H * s ^ (1 - H))) (Ioo 0 t) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ fbmConstC2 H * s ^ (-1 / 2 : ℝ)) (Ioo 0 t) :=
    (integrableOn_Ioo_rpow_of_gt_neg_one (α := -1 / 2) (by norm_num) ht).const_mul (fbmConstC2 H)
  exact hbase.congr_fun (fun s hs ↦ by
    dsimp only
    rw [abs_of_pos (Real.rpow_pos_of_pos hs.1 _), ← mul_assoc, mul_comm _ (fbmConstC2 H),
      mul_assoc, ← Real.rpow_add hs.1]; congr 2; ring) measurableSet_Ioo

private lemma fbmUnderlyingBrownian_memLp_and_fubini {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) (t : ℝ≥0) :
    MemLp (fbmUnderlyingBrownian H W t) 2 P ∧
      (∫ ω, fbmUnderlyingBrownian H W t ω ∂P = 0) ∧
      ∀ {U : Ω → ℝ}, MemLp U 2 P →
        ∫ ω, fbmUnderlyingBrownian H W t ω * U ω ∂P =
          fbmPathBFromM H (fun s ↦ ∫ ω, fbmFundamentalMartingale H W s.toNNReal ω * U ω ∂P)
            (t : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hM_mem, hM_mean, _, _⟩ :=
    covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    exact ⟨by rw [show fbmUnderlyingBrownian H W 0 = 0 by ext ω; simp]; exact MemLp.zero,
      by simp, fun _ ↦ by simp⟩
  have h1 := memLp_two_setIntegral_mul_eq (P := P) measurableSet_Ioo
    (φ := fun s : ℝ ↦ s ^ (H - 3 / 2)) (by fun_prop)
    (aemeasurable_toNNReal_of_ae_continuous (fun u ↦ (hM_mem u).aestronglyMeasurable.aemeasurable)
      (ae_continuous_fbmFundamentalMartingale hH0 hH1 hW))
    (ψ := fun s : ℝ ↦ fbmConstC2 H * s ^ (1 - H)) (by fun_prop)
    (fun s hs ↦ mul_pos (fbmConstC2_pos hH0 hH1) (Real.rpow_pos_of_pos hs.1 _))
    (fun s hs ↦ (lintegral_enorm_sq_martingale hH0 hH1 hW s hs.1.le).le)
    (lintegral_enorm_mul_ofReal_lt_top measurableSet_Ioo
      (fun s hs ↦ mul_nonneg (fbmConstC2_pos hH0 hH1).le (Real.rpow_nonneg hs.1.le _))
      (integrableOn_rpow_mul_martingale_bound t.coe_nonneg))
  have hdecomp : fbmUnderlyingBrownian H W t =
      fun ω ↦ (2 * H / fbmConstCH H) * ((t : ℝ) ^ (H - 1 / 2) * fbmFundamentalMartingale H W t ω -
        (H - 1 / 2) * ∫ s in Ioo 0 (t : ℝ),
          s ^ (H - 3 / 2) * fbmFundamentalMartingale H W s.toNNReal ω) := by
    ext ω
    rw [fbmUnderlyingBrownian_eq_fbmPathBFromM, fbmPathBFromM_apply_of_pos ht_pos,
      Real.toNNReal_coe]
  have hfub : ∀ {U : Ω → ℝ}, MemLp U 2 P →
      ∫ ω, fbmUnderlyingBrownian H W t ω * U ω ∂P =
        fbmPathBFromM H (fun s ↦ ∫ ω, fbmFundamentalMartingale H W s.toNNReal ω * U ω ∂P)
          (t : ℝ) := fun {U} hU ↦ by
    have hm1 : Integrable (fun ω ↦
        (t : ℝ) ^ (H - 1 / 2) * fbmFundamentalMartingale H W t ω * U ω) P :=
      ((hM_mem t).const_mul ((t : ℝ) ^ (H - 1 / 2))).integrable_mul hU
    have hm2 : Integrable (fun ω ↦ (H - 1 / 2) * (∫ s in Ioo 0 (t : ℝ),
        s ^ (H - 3 / 2) * fbmFundamentalMartingale H W s.toNNReal ω) * U ω) P :=
      (h1.1.const_mul (H - 1 / 2)).integrable_mul hU
    rw [hdecomp, fbmPathBFromM_apply_of_pos ht_pos]
    simp_rw [mul_assoc, integral_const_mul]
    congr 1
    rw [show (fun ω ↦ ((t : ℝ) ^ (H - 1 / 2) * fbmFundamentalMartingale H W t ω -
          (H - 1 / 2) * ∫ s in Ioo 0 (t : ℝ),
            s ^ (H - 3 / 2) * fbmFundamentalMartingale H W s.toNNReal ω) * U ω) =
        fun ω ↦ (t : ℝ) ^ (H - 1 / 2) * fbmFundamentalMartingale H W t ω * U ω -
          (H - 1 / 2) * (∫ s in Ioo 0 (t : ℝ),
            s ^ (H - 3 / 2) * fbmFundamentalMartingale H W s.toNNReal ω) * U ω from
      funext fun ω ↦ sub_mul _ _ _, integral_sub hm1 hm2,
      show ∫ ω, (t : ℝ) ^ (H - 1 / 2) * fbmFundamentalMartingale H W t ω * U ω ∂P =
        (t : ℝ) ^ (H - 1 / 2) * ∫ ω, fbmFundamentalMartingale H W (t : ℝ).toNNReal ω * U ω ∂P by
        simp_rw [mul_assoc, Real.toNNReal_coe]; exact integral_const_mul _ _,
      show ∫ ω, (H - 1 / 2) * (∫ s in Ioo 0 (t : ℝ), s ^ (H - 3 / 2) *
          fbmFundamentalMartingale H W s.toNNReal ω) * U ω ∂P =
        (H - 1 / 2) * ∫ ω, (∫ s in Ioo 0 (t : ℝ), s ^ (H - 3 / 2) *
          fbmFundamentalMartingale H W s.toNNReal ω) * U ω ∂P by
        simp_rw [mul_assoc]; exact integral_const_mul _ _, h1.2 hU]
  refine ⟨by rw [hdecomp]; exact (((hM_mem t).const_mul _).sub (h1.1.const_mul _)).const_mul _,
    ?_, hfub⟩
  have h0 := hfub (U := fun _ ↦ (1 : ℝ)) (memLp_const 1)
  simp only [mul_one, hM_mean] at h0
  rw [h0, fbmPathBFromM_apply_of_pos ht_pos]; simp

private lemma eLpNorm_two_add3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a b c : Ω → ℝ) :
    eLpNorm ((a + b) + c) 2 P ≤ eLpNorm a 2 P + eLpNorm b 2 P + eLpNorm c 2 P :=
  (eLpNorm_add_le (p := 2) (f := a + b) (g := c) (by norm_num)).trans
    (add_le_add (eLpNorm_add_le (p := 2) (f := a) (g := b) (by norm_num)) le_rfl)

private lemma isL2LinearApprox_setIntegral_Ioo {T : Type*} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {c d : ℝ} (hcd : c < d) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {Z : ℝ → Ω → ℝ}
    (hZ_meas : AEMeasurable (Function.uncurry Z) ((volume.restrict (Ioo c d)).prod P))
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_pos : ∀ s ∈ Ioo c d, 0 < ψ s)
    (hZ_L2 : ∀ s ∈ Ioo c d, ∫⁻ ω, ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (ψ s) ^ (2 : ℝ))
    (hint : IntegrableOn (fun s ↦ |φ s| * ψ s) (Ioo c d))
    (hinner : ∀ {a b : ℝ}, c < a → a < b → b < d →
      IsL2LinearApprox P X (fun ω ↦ ∫ s in Ioo a b, φ s * Z s ω)) :
    IsL2LinearApprox P X (fun ω ↦ ∫ s in Ioo c d, φ s * Z s ω) := by
  have hae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ φ s * Z s ω) (Ioo c d) := by
    have hF := integrable_prod_mul_of_L2_bound (P := P) measurableSet_Ioo hφ hZ_meas hZ_L2
      (lintegral_enorm_mul_ofReal_lt_top measurableSet_Ioo (fun s hs ↦ (hψ_pos s hs).le) hint)
      (U := fun _ ↦ (1 : ℝ)) (memLp_const 1)
    exact (Integrable.swap hF).prod_right_ae.mono fun ω hω ↦
      hω.congr (ae_of_all _ fun s ↦ mul_one _)
  intro ε hε
  have hdc : 0 < d - c := sub_pos.mpr hcd
  let step : ℕ → ℝ := fun n ↦ (d - c) / (3 * ((n : ℝ) + 2))
  let a : ℕ → ℝ := fun n ↦ c + step n
  let b : ℕ → ℝ := fun n ↦ d - step n
  have hstep : ∀ n, 0 < step n := fun n ↦ div_pos hdc (by positivity)
  have hab : ∀ n, c < a n ∧ a n < b n ∧ b n < d := fun n ↦ by
    have h1 : step n < (d - c) / 3 := by
      dsimp [step]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact ⟨by dsimp [a]; linarith [hstep n], by dsimp [a, b]; linarith,
      by dsimp [b]; linarith [hstep n]⟩
  have hδ_lim : Tendsto step atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have hl_lim : Tendsto (fun n ↦ ∫ s in Ioo c (a n), |φ s| * ψ s) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ s in Ioo c d, |φ s| * ψ s)).sub
      (tendsto_setIntegral_Ioo_of_tendsto (a := a) (b := fun _ ↦ d)
        (fun n ↦ (hab n).1.le) (fun _ ↦ le_rfl)
        (by simpa [a] using (tendsto_const_nhds (x := c)).add hδ_lim) tendsto_const_nhds hint)
    rw [sub_self] at h
    exact h.congr fun n ↦ by
      linarith [setIntegral_Ioo_split (hab n).1.le ((hab n).2.1.trans (hab n).2.2).le hint]
  have hr_lim : Tendsto (fun n ↦ ∫ s in Ioo (b n) d, |φ s| * ψ s) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ s in Ioo c d, |φ s| * ψ s)).sub
      (tendsto_setIntegral_Ioo_of_tendsto (a := fun _ ↦ c) (b := b)
        (fun _ ↦ le_rfl) (fun n ↦ (hab n).2.2.le) tendsto_const_nhds
        (by simpa [b] using (tendsto_const_nhds (x := d)).sub hδ_lim) hint)
    rw [sub_self] at h
    exact h.congr fun n ↦ by
      linarith [setIntegral_Ioo_split ((hab n).1.trans (hab n).2.1).le (hab n).2.2.le hint]
  obtain ⟨n, hnl, hnr⟩ := ((hl_lim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).and
    (hr_lim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  obtain ⟨m, idx, coeff, hriem⟩ :=
    hinner (hab n).1 (hab n).2.1 (hab n).2.2 (ε / 3) (by positivity)
  refine ⟨m, idx, coeff, ?_⟩
  have hsplit_ae : (fun ω ↦ ∑ k : Fin m, coeff k * X (idx k) ω) -
      (fun ω ↦ ∫ s in Ioo c d, φ s * Z s ω) =ᵐ[P]
      ((fun ω ↦ ∑ k : Fin m, coeff k * X (idx k) ω) -
        (fun ω ↦ ∫ s in Ioo (a n) (b n), φ s * Z s ω)) +
      (-(fun ω ↦ ∫ s in Ioo c (a n), φ s * Z s ω)) +
      (-(fun ω ↦ ∫ s in Ioo (b n) d, φ s * Z s ω)) := by
    filter_upwards [hae_int] with ω hω
    have h1 := setIntegral_Ioo_split (hab n).1.le ((hab n).2.1.trans (hab n).2.2).le hω
    have h2 := setIntegral_Ioo_split (hab n).2.1.le (hab n).2.2.le
      (hω.mono_set (Ioo_subset_Ioo_left (hab n).1.le))
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; linarith
  have htail : ∀ {u v : ℝ}, c ≤ u → v ≤ d →
      eLpNorm (fun ω ↦ ∫ s in Ioo u v, φ s * Z s ω) 2 P ≤
        ENNReal.ofReal (∫ s in Ioo u v, |φ s| * ψ s) := fun {u v} hcu hvd ↦ by
    have hsub : Ioo u v ⊆ Ioo c d := Ioo_subset_Ioo hcu hvd
    refine (eLpNorm_two_setIntegral_le measurableSet_Ioo hφ
      (hZ_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl))
      hψ_meas (fun s hs ↦ hψ_pos s (hsub hs)) (fun s hs ↦ hZ_L2 s (hsub hs))).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        mul_nonneg (abs_nonneg _) (hψ_pos s (hsub hs)).le)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [eLpNorm_congr_ae hsplit_ae]
  refine (eLpNorm_two_add3_le _ _ _).trans ?_
  rw [eLpNorm_neg, eLpNorm_neg]
  refine (add_le_add (add_le_add hriem ((htail le_rfl ((hab n).2.1.trans (hab n).2.2).le).trans
    (ENNReal.ofReal_le_ofReal hnl.le)))
    ((htail ((hab n).1.trans (hab n).2.1).le le_rfl).trans
      (ENNReal.ofReal_le_ofReal hnr.le))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma isGaussianProcess_fbm_martingale {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) :
    IsGaussianProcess (Sum.elim W (fbmFundamentalMartingale H W)) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hM_mem, _, _, _⟩ := covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  refine isGaussianProcess_sum_elim_of_approx hW.isGaussianProcess
    (fun t ↦ (hM_mem t).aestronglyMeasurable.aemeasurable) fun t ↦ ?_
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    refine fun _ _ ↦ ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    rw [show (fun _ : Ω ↦ ∑ k : Fin 0, Fin.elim0 k * W (Fin.elim0 k) _) -
      fbmFundamentalMartingale H W 0 = 0 by ext ω; simp]; simp
  have hW_mem : ∀ u : ℝ≥0, MemLp (W u) 2 P :=
    fun u ↦ (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hW_eLp : ∀ s : ℝ, 0 ≤ s → eLpNorm (W s.toNNReal) 2 P = ENNReal.ofReal (s ^ H) :=
    fun s hs ↦ by
      rw [eLpNorm_two_eq_lintegral (hW_mem _).aestronglyMeasurable,
        lintegral_enorm_sq_fbm hH0 hW s hs, ← ENNReal.rpow_mul]; norm_num
  have hW_sub_eLp : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u →
      eLpNorm (W s.toNNReal - W u.toNNReal) 2 P = ENNReal.ofReal (|s - u| ^ H) :=
    fun s u hs hu ↦ by
      rcases le_total s u with hle | hle
      · rw [eLpNorm_two_eq_lintegral ((hW_mem _).sub (hW_mem _)).aestronglyMeasurable]
        simp only [Pi.sub_apply]
        rw [lintegral_enorm_sq_fbm_sub hH0 hW s u hs hle, ← ENNReal.rpow_mul,
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; norm_num
      · rw [show W s.toNNReal - W u.toNNReal = -(W u.toNNReal - W s.toNNReal) by ext ω; simp,
          eLpNorm_neg, eLpNorm_two_eq_lintegral ((hW_mem _).sub (hW_mem _)).aestronglyMeasurable]
        simp only [Pi.sub_apply]
        rw [lintegral_enorm_sq_fbm_sub hH0 hW u s hu hle, ← ENNReal.rpow_mul,
          abs_of_nonneg (sub_nonneg.mpr hle)]; norm_num
  have hW_uc : ∀ {a b : ℝ}, 0 ≤ a → ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      |s - u| ≤ δ → eLpNorm (W s.toNNReal - W u.toNNReal) 2 P ≤ ENNReal.ofReal ε :=
    fun ha ε hε ↦ ⟨ε ^ (1 / H), Real.rpow_pos_of_pos hε _, fun s hs u hu hsu ↦ by
      rw [hW_sub_eLp s u (ha.trans hs.1) (ha.trans hu.1)]
      exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _) hsu hH0.le).trans_eq
        (by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hH0.ne', Real.rpow_one]))⟩
  have hφ_meas : Measurable (fbmPartialWeightDeriv H (t : ℝ)) := by
    change Measurable fun s ↦ fbmPartialWeightDeriv H (t : ℝ) s
    simp only [fbmPartialWeightDeriv_def]; fun_prop
  rw [show fbmFundamentalMartingale H W t =
      (fun ω ↦ fbmWeightKernel H (t : ℝ) ((t : ℝ) / 2) * W t ω) -
      (fun ω ↦ ∫ s in Ioo 0 ((t : ℝ) / 2), fbmPartialWeightDeriv H (t : ℝ) s * W s.toNNReal ω) -
      (fun ω ↦ ∫ s in Ioo ((t : ℝ) / 2) (t : ℝ),
        fbmPartialWeightDeriv H (t : ℝ) s * (W s.toNNReal ω - W t ω)) from funext fun ω ↦ by
    simp only [Pi.sub_apply, fbmFundamentalMartingale_apply, fbmPathM_apply_of_pos ht_pos,
      Real.toNNReal_coe]]
  refine ((IsL2LinearApprox.eval t).const_mul _).sub ?_ |>.sub ?_
  · refine isL2LinearApprox_setIntegral_Ioo (half_pos ht_pos) hφ_meas
      (aemeasurable_toNNReal_of_ae_continuous hW.aemeasurable hW.ae_continuous)
      (ψ := fun s : ℝ ↦ s ^ H) (by fun_prop) (fun s hs ↦ Real.rpow_pos_of_pos hs.1 H)
      (fun s hs ↦ (lintegral_enorm_sq_fbm hH0 hW s hs.1.le).le)
      (integrableOn_fbmPartialWeightDeriv_mul_rpow_left hH0 hH1 ht_pos)
      fun {a b} ha hab hbt ε hε ↦ ?_
    obtain ⟨m, s, c, _, hbd⟩ := exists_riemannSum_eLpNorm_two_le (P := P) hab
      (continuousOn_fbmPartialWeightDeriv ha (hbt.trans (half_lt_self ht_pos)))
      (Z := fun s ω ↦ W s.toNNReal ω)
      (aemeasurable_toNNReal_of_ae_continuous hW.aemeasurable hW.ae_continuous)
      (fun u _ ↦ (hW_mem u.toNNReal).aestronglyMeasurable)
      (hW.ae_continuous.mono fun ω hω ↦ (hω.comp continuous_real_toNNReal).continuousOn)
      (M := b ^ H) (Real.rpow_pos_of_pos (ha.trans hab) _)
      (fun u hu ↦ by
        rw [hW_eLp u (ha.le.trans hu.1)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (ha.le.trans hu.1) hu.2 hH0.le))
      (hW_uc ha.le) hε
    exact ⟨m, fun k ↦ (s k).toNNReal, c, hbd⟩
  · refine isL2LinearApprox_setIntegral_Ioo (half_lt_self ht_pos) hφ_meas
      (Z := fun s ω ↦ W s.toNNReal ω - W t ω)
      ((aemeasurable_toNNReal_of_ae_continuous hW.aemeasurable hW.ae_continuous).sub
        ((hW.aemeasurable t).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (ψ := fun s : ℝ ↦ ((t : ℝ) - s) ^ H) (by fun_prop)
      (fun s hs ↦ Real.rpow_pos_of_pos (sub_pos.mpr hs.2) H)
      (fun s hs ↦ by simpa only [Real.toNNReal_coe] using
        (lintegral_enorm_sq_fbm_sub hH0 hW s (t : ℝ)
          (by linarith [hs.1, half_pos ht_pos]) hs.2.le).le)
      (integrableOn_fbmPartialWeightDeriv_mul_rpow_right hH0 hH1 ht_pos)
      fun {a b} ha hab hbt ε hε ↦ ?_
    have ha0 : 0 < a := (half_pos ht_pos).trans ha
    obtain ⟨m, s, c, _, hbd⟩ := exists_riemannSum_eLpNorm_two_le (P := P) hab
      (continuousOn_fbmPartialWeightDeriv ha0 hbt) (Z := fun s ω ↦ W s.toNNReal ω - W t ω)
      ((aemeasurable_toNNReal_of_ae_continuous hW.aemeasurable hW.ae_continuous).sub
        ((hW.aemeasurable t).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (fun u _ ↦ ((hW_mem u.toNNReal).sub (hW_mem t)).aestronglyMeasurable)
      (hW.ae_continuous.mono fun ω hω ↦
        ((hω.comp continuous_real_toNNReal).sub continuous_const).continuousOn)
      (M := ((t : ℝ) - a) ^ H) (Real.rpow_pos_of_pos (sub_pos.mpr (hab.trans hbt)) _)
      (fun u hu ↦ by
        rw [show (fun ω ↦ W u.toNNReal ω - W t ω) =
              W u.toNNReal - W (t : ℝ).toNNReal by ext ω; simp,
          hW_sub_eLp u (t : ℝ) (ha0.le.trans hu.1) t.coe_nonneg,
          abs_of_nonpos (sub_nonpos.mpr (hu.2.trans hbt.le)), neg_sub]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sub_nonneg.mpr (hu.2.trans hbt.le))
          (by linarith [hu.1]) hH0.le))
      (fun ε' hε' ↦ by
        obtain ⟨δ, hδ, h⟩ := hW_uc (b := b) ha0.le ε' hε'
        exact ⟨δ, hδ, fun s hs u hu hsu ↦ by
          simpa [show (fun ω ↦ W s.toNNReal ω - W t ω) - (fun ω ↦ W u.toNNReal ω - W t ω) =
            W s.toNNReal - W u.toNNReal by ext ω; simp] using h s hs u hu hsu⟩) hε
    refine ⟨m + 1, Fin.addCases (fun k ↦ (s k).toNNReal) (fun _ ↦ t),
      Fin.addCases c (fun _ ↦ -(∑ k : Fin m, c k)), ?_⟩
    convert hbd using 2; ext ω
    simp only [Pi.sub_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Fin.sum_univ_one, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul]; ring

/-- **Joint Gaussianity of `(W, M, B)`**: for any fractional Brownian motion `W` of Hurst parameter
`H ∈ (0, 1)`, the combined process
`Sum.elim (Sum.elim W (fbmFundamentalMartingale H W)) (fbmUnderlyingBrownian H W)` is a centered,
square-integrable Gaussian process under `P`. -/
theorem isGaussianProcess_fbm_martingale_brownian {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) :
    IsGaussianProcess (Sum.elim (Sum.elim W (fbmFundamentalMartingale H W))
      (fbmUnderlyingBrownian H W)) P ∧
    (∀ u, MemLp (Sum.elim (Sum.elim W (fbmFundamentalMartingale H W))
      (fbmUnderlyingBrownian H W) u) 2 P) ∧
    (∀ u, ∫ ω, Sum.elim (Sum.elim W (fbmFundamentalMartingale H W))
      (fbmUnderlyingBrownian H W) u ω ∂P = 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hM_mem, hM_mean, _, _⟩ := covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  have hB_mem : ∀ t : ℝ≥0, MemLp (fbmUnderlyingBrownian H W t) 2 P :=
    fun t ↦ (fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW t).1
  have hB_mean : ∀ t : ℝ≥0, ∫ ω, fbmUnderlyingBrownian H W t ω ∂P = 0 :=
    fun t ↦ (fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW t).2.1
  have hGP : IsGaussianProcess (Sum.elim (Sum.elim W (fbmFundamentalMartingale H W))
      (fbmUnderlyingBrownian H W)) P := by
    refine isGaussianProcess_sum_elim_of_approx (isGaussianProcess_fbm_martingale hH0 hH1 hW)
      (fun t ↦ (hB_mem t).aestronglyMeasurable.aemeasurable) fun t ↦ ?_
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
    · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
      refine fun _ _ ↦ ⟨0, Fin.elim0, Fin.elim0, ?_⟩
      rw [show (fun _ : Ω ↦ ∑ k : Fin 0,
        Fin.elim0 k * Sum.elim W (fbmFundamentalMartingale H W) (Fin.elim0 k) _) -
        fbmUnderlyingBrownian H W 0 = 0 by ext ω; simp]; simp
    rw [show fbmUnderlyingBrownian H W t = fun ω ↦ (2 * H / fbmConstCH H) *
        ((t : ℝ) ^ (H - 1 / 2) * Sum.elim W (fbmFundamentalMartingale H W) (Sum.inr t) ω -
          (H - 1 / 2) * ∫ s in Ioo 0 (t : ℝ),
            s ^ (H - 3 / 2) * fbmFundamentalMartingale H W s.toNNReal ω) from funext fun ω ↦ by
      rw [fbmUnderlyingBrownian_eq_fbmPathBFromM, fbmPathBFromM_apply_of_pos ht_pos,
        Real.toNNReal_coe]; rfl]
    refine (((IsL2LinearApprox.eval (Sum.inr t)).const_mul _).sub
      ((?_ : IsL2LinearApprox P (Sum.elim W (fbmFundamentalMartingale H W))
        (fun ω ↦ ∫ s in Ioo 0 (t : ℝ),
          s ^ (H - 3 / 2) * fbmFundamentalMartingale H W s.toNNReal ω)).const_mul _)).const_mul _
    refine isL2LinearApprox_setIntegral_Ioo ht_pos (φ := fun s : ℝ ↦ s ^ (H - 3 / 2)) (by fun_prop)
      (aemeasurable_toNNReal_of_ae_continuous
        (fun u ↦ (hM_mem u).aestronglyMeasurable.aemeasurable)
        (ae_continuous_fbmFundamentalMartingale hH0 hH1 hW))
      (ψ := fun s : ℝ ↦ fbmConstC2 H * s ^ (1 - H)) (by fun_prop)
      (fun s hs ↦ mul_pos (fbmConstC2_pos hH0 hH1) (Real.rpow_pos_of_pos hs.1 _))
      (fun s hs ↦ (lintegral_enorm_sq_martingale hH0 hH1 hW s hs.1.le).le)
      (integrableOn_rpow_mul_martingale_bound t.coe_nonneg)
      fun {a b} ha hab _ ε hε ↦ ?_
    have hc2 : 0 < fbmConstC2 H := fbmConstC2_pos hH0 hH1
    have hpow_uc := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous
        (continuousOn_id.rpow_const (p := 2 - 2 * H) fun _ _ ↦ Or.inr (by linarith)))
    obtain ⟨m, s, c, _, hbd⟩ := exists_riemannSum_eLpNorm_two_le (P := P) hab
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ha.trans_le hu.1).ne')
      (Z := fun s ω ↦ fbmFundamentalMartingale H W s.toNNReal ω)
      (aemeasurable_toNNReal_of_ae_continuous
        (fun u ↦ (hM_mem u).aestronglyMeasurable.aemeasurable)
        (ae_continuous_fbmFundamentalMartingale hH0 hH1 hW))
      (fun u _ ↦ (hM_mem u.toNNReal).aestronglyMeasurable)
      ((ae_continuous_fbmFundamentalMartingale hH0 hH1 hW).mono fun ω hω ↦
        (hω.comp continuous_real_toNNReal).continuousOn)
      (M := fbmConstC2 H * b ^ (1 - H)) (mul_pos hc2 (Real.rpow_pos_of_pos (ha.trans hab) _))
      (fun u hu ↦ by
        rw [eLpNorm_two_eq_lintegral (hM_mem _).aestronglyMeasurable,
          lintegral_enorm_sq_martingale hH0 hH1 hW u (ha.le.trans hu.1), ← ENNReal.rpow_mul]
        norm_num
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (ha.le.trans hu.1) hu.2 (by linarith)) hc2.le))
      (fun ε' hε' ↦ by
        obtain ⟨δ, hδ, h⟩ := hpow_uc ((ε' / fbmConstC2 H) ^ 2) (by positivity)
        refine ⟨δ / 2, half_pos hδ, fun s hs u hu hsu ↦ ?_⟩
        rw [eLpNorm_two_martingale_sub hH0 hH1 hW (ha.le.trans hs.1) (ha.le.trans hu.1)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlt : |s ^ (2 - 2 * H) - u ^ (2 - 2 * H)| < (ε' / fbmConstC2 H) ^ 2 := by
          simpa only [id_eq, Real.dist_eq] using
            h s hs u hu (lt_of_le_of_lt (by rwa [Real.dist_eq]) (half_lt_self hδ))
        calc fbmConstC2 H * |s ^ (2 - 2 * H) - u ^ (2 - 2 * H)| ^ (1 / 2 : ℝ)
            ≤ fbmConstC2 H * ((ε' / fbmConstC2 H) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
          _ = ε' := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
              exact mul_div_cancel₀ ε' hc2.ne') hε
    exact ⟨m, fun k ↦ Sum.inr (s k).toNNReal, c, hbd⟩
  refine ⟨hGP, fun u ↦ ?_, fun u ↦ ?_⟩
  · rcases u with (t | t) | t
    · exact (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    · exact hM_mem t
    · exact hB_mem t
  · rcases u with (t | t) | t
    · exact hW.integral_eval t
    · exact hM_mean t
    · exact hB_mean t

end JointGaussianity

/-! ### Covariance and increment orthogonality of `fbmUnderlyingBrownian` -/

section BrownianCovariance

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma mul_integral_Ioo_rpow_sub_three_halves {H a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (H - 1 / 2) * ∫ s in Ioo a b, s ^ (H - 3 / 2) = b ^ (H - 1 / 2) - a ^ (H - 1 / 2) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (H - 1 / 2)) (Icc a b) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (ha.trans_le hs.1).ne'
  have hderiv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (H - 1 / 2)) ((H - 1 / 2) * s ^ (H - 3 / 2)) s := fun s hs ↦ by
    simpa only [show H - 1 / 2 - 1 = H - 3 / 2 by ring] using
      Real.hasDerivAt_rpow_const (p := H - 1 / 2) (Or.inl (ha.trans hs.1).ne')
  have hcr : ContinuousOn (fun s : ℝ ↦ (H - 1 / 2) * s ^ (H - 3 / 2)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ Or.inl (ha.trans_le hs.1).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (hcr.intervalIntegrable_of_Icc hab)
  rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_const_mul] at hftc

private lemma integral_Ioo_rpow_of_gt_neg_one {α a : ℝ} (hα : -1 < α) (ha : 0 ≤ a) :
    ∫ s in Ioo 0 a, s ^ α = a ^ (α + 1) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (α + 1) / (α + 1)) (Icc 0 a) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα1.le).div_const _
  have hderiv : ∀ s ∈ Ioo 0 a,
      HasDerivAt (fun x : ℝ ↦ x ^ (α + 1) / (α + 1)) (s ^ α) s := fun s hs ↦ by
    simpa [mul_div_cancel_left₀ _ hα1.ne', add_sub_cancel_right] using
      (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hs.1.ne')).div_const (α + 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hcont hderiv
    (intervalIntegral.intervalIntegrable_rpow' hα)
  rwa [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    Real.zero_rpow hα1.ne', zero_div, sub_zero] at hftc

/-- **Increment orthogonality**: for `v ≤ s ≤ t`, the Brownian increment `B t - B s` is
uncorrelated with `W v`. -/
theorem covariance_fbmUnderlyingBrownian_sub_fbm_eq_zero {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P)
    {v s t : ℝ≥0} (hvs : v ≤ s) (hst : s ≤ t) :
    cov[fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s, W v; P] = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hM_mem, hM_mean, hcov_MW, _⟩ :=
    covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  have hW_mem : MemLp (W v) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
  obtain ⟨hBt_mem, hBt_mean, hBt_fub⟩ := fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW t
  obtain ⟨hBs_mem, hBs_mean, hBs_fub⟩ := fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW s
  have hsub_mean : ∫ ω, (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) ω ∂P = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hBt_mem.integrable one_le_two) (hBs_mem.integrable one_le_two),
      hBt_mean, hBs_mean, sub_self]
  rw [covariance_eq_integral_mul_of_mean_zero (hBt_mem.sub hBs_mem) hW_mem hsub_mean
    (hW.integral_eval v)]
  simp only [Pi.sub_apply, sub_mul]
  have hm1 : Integrable (fun ω ↦ fbmUnderlyingBrownian H W t ω * W v ω) P :=
    hBt_mem.integrable_mul hW_mem
  have hm2 : Integrable (fun ω ↦ fbmUnderlyingBrownian H W s ω * W v ω) P :=
    hBs_mem.integrable_mul hW_mem
  rw [integral_sub hm1 hm2]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (s : ℝ) from s.coe_nonneg) with hs0 | hs_pos
  · obtain rfl : s = 0 := NNReal.coe_eq_zero.mp hs0.symm
    obtain rfl : v = 0 := le_antisymm hvs zero_le
    have h0 : ∀ X : Ω → ℝ, ∫ ω, X ω * W 0 ω ∂P = 0 := fun X ↦ by
      have hcongr : (fun ω ↦ X ω * W 0 ω) =ᵐ[P] 0 :=
        (hW.eval_zero_ae_eq_zero hH0).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hcongr]; simp
    rw [h0, h0, sub_self]
  have ht_pos : 0 < (t : ℝ) := hs_pos.trans_le (by exact_mod_cast hst)
  rw [hBt_fub hW_mem, hBs_fub hW_mem, fbmPathBFromM_apply_of_pos ht_pos,
    fbmPathBFromM_apply_of_pos hs_pos]
  have hval : ∀ u : ℝ, (s : ℝ) ≤ u →
      ∫ ω, fbmFundamentalMartingale H W u.toNNReal ω * W v ω ∂P = (v : ℝ) := fun u hsu ↦ by
    rw [← covariance_eq_integral_mul_of_mean_zero (hM_mem _) hW_mem (hM_mean _)
      (hW.integral_eval v)]
    exact hcov_MW u.toNNReal v
      (hvs.trans ((Real.le_toNNReal_iff_coe_le (hs_pos.le.trans hsu)).mpr hsu))
  have hint_t : IntegrableOn (fun u : ℝ ↦ u ^ (H - 3 / 2) *
      ∫ ω, fbmFundamentalMartingale H W u.toNNReal ω * W v ω ∂P) (Ioo 0 (t : ℝ)) := by
    have hprod : AEStronglyMeasurable (fun p : ℝ × Ω ↦
        fbmFundamentalMartingale H W p.1.toNNReal p.2 * W v p.2)
        ((volume.restrict (Ioo 0 (t : ℝ))).prod P) :=
      (aemeasurable_toNNReal_of_ae_continuous
        (fun u ↦ (hM_mem u).aestronglyMeasurable.aemeasurable)
        (ae_continuous_fbmFundamentalMartingale hH0 hH1 hW)).aestronglyMeasurable.mul
        (hW_mem.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    refine ((integrableOn_rpow_mul_martingale_bound (H := H) t.coe_nonneg).mul_const
        ((v : ℝ) ^ H)).mono'
      ((by fun_prop : Measurable fun u : ℝ ↦ u ^ (H - 3 / 2)).aestronglyMeasurable.mul
        hprod.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_integral_mul_le_of_L2
      (mul_nonneg (fbmConstC2_pos hH0 hH1).le (Real.rpow_nonneg hu.1.le _))
      (Real.rpow_nonneg v.coe_nonneg _) (hM_mem _).aestronglyMeasurable.aemeasurable
      (hW.aemeasurable v) (lintegral_enorm_sq_martingale hH0 hH1 hW u hu.1.le)
      (by simpa only [Real.toNNReal_coe] using lintegral_enorm_sq_fbm hH0 hW (v : ℝ) v.coe_nonneg))
      (abs_nonneg _)
  rw [setIntegral_Ioo_split hs_pos.le (by exact_mod_cast hst) hint_t,
    hval (t : ℝ) (by exact_mod_cast hst), hval (s : ℝ) le_rfl]
  have hst_int : ∫ u in Ioo (s : ℝ) (t : ℝ), u ^ (H - 3 / 2) *
      ∫ ω, fbmFundamentalMartingale H W u.toNNReal ω * W v ω ∂P =
      (v : ℝ) * ∫ u in Ioo (s : ℝ) (t : ℝ), u ^ (H - 3 / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hval u hu.1.le, mul_comm],
      integral_const_mul]
  rw [hst_int]
  have hftc : (H - 1 / 2) * ∫ u in Ioo (s : ℝ) (t : ℝ), u ^ (H - 3 / 2) =
      (t : ℝ) ^ (H - 1 / 2) - (s : ℝ) ^ (H - 1 / 2) :=
    mul_integral_Ioo_rpow_sub_three_halves hs_pos (by exact_mod_cast hst)
  calc _ = (2 * H / fbmConstCH H) * ((v : ℝ) * ((t : ℝ) ^ (H - 1 / 2) - (s : ℝ) ^ (H - 1 / 2) -
          (H - 1 / 2) * ∫ u in Ioo (s : ℝ) (t : ℝ), u ^ (H - 3 / 2))) := by ring
    _ = 0 := by rw [hftc]; ring

/-- **Cross-covariance between `B` and `M`**: for `u ≤ t`,
`cov[B t, M u; P] = (2 * H * c₂(H)² / c_H) * ((2 - 2 * H) / (3 / 2 - H)) * u ^ (3 / 2 - H)`. -/
theorem covariance_fbmUnderlyingBrownian_martingale {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P)
    {u t : ℝ≥0} (hut : u ≤ t) :
    cov[fbmUnderlyingBrownian H W t, fbmFundamentalMartingale H W u; P] =
      (2 * H * (fbmConstC2 H) ^ 2 / fbmConstCH H) * ((2 - 2 * H) / (3 / 2 - H)) *
        (u : ℝ) ^ (3 / 2 - H) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hM_mem, hM_mean, _, hcov_MM⟩ :=
    covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  obtain ⟨hBt_mem, hBt_mean, hBt_fub⟩ := fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW t
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (u : ℝ) from u.coe_nonneg) with hu0 | hu_pos
  · obtain rfl : u = 0 := NNReal.coe_eq_zero.mp hu0.symm
    rw [NNReal.coe_zero, Real.zero_rpow (by linarith), mul_zero,
      show fbmFundamentalMartingale H W 0 = fun _ ↦ 0 by ext ω; simp, covariance_const_right]
  have ht_pos : 0 < (t : ℝ) := hu_pos.trans_le (by exact_mod_cast hut)
  rw [covariance_eq_integral_mul_of_mean_zero hBt_mem (hM_mem u) hBt_mean (hM_mean u),
    hBt_fub (hM_mem u), fbmPathBFromM_apply_of_pos ht_pos]
  have hval : ∀ s : ℝ, 0 ≤ s → ∫ ω, fbmFundamentalMartingale H W s.toNNReal ω *
      fbmFundamentalMartingale H W u ω ∂P = (fbmConstC2 H) ^ 2 * (min s (u : ℝ)) ^ (2 - 2 * H) :=
    fun s hs ↦ by
      rw [← covariance_eq_integral_mul_of_mean_zero (hM_mem _) (hM_mem u) (hM_mean _) (hM_mean u),
        hcov_MM, Real.coe_toNNReal s hs]
  have hint_t : IntegrableOn (fun s : ℝ ↦ s ^ (H - 3 / 2) *
      ((fbmConstC2 H) ^ 2 * (min s (u : ℝ)) ^ (2 - 2 * H))) (Ioo 0 (t : ℝ)) := by
    refine ((integrableOn_Ioo_rpow_of_gt_neg_one (α := 1 / 2 - H) (by linarith)
      t.coe_nonneg).const_mul ((fbmConstC2 H) ^ 2)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hle := Real.rpow_le_rpow (le_min hs.1.le hu_pos.le) (min_le_left s (u : ℝ))
      (by linarith : 0 ≤ 2 - 2 * H)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_min hs.1.le hu_pos.le) _)))]
    calc s ^ (H - 3 / 2) * ((fbmConstC2 H) ^ 2 * (min s (u : ℝ)) ^ (2 - 2 * H))
        ≤ s ^ (H - 3 / 2) * ((fbmConstC2 H) ^ 2 * s ^ (2 - 2 * H)) := by
          gcongr; exact Real.rpow_nonneg hs.1.le _
      _ = (fbmConstC2 H) ^ 2 * (s ^ (H - 3 / 2) * s ^ (2 - 2 * H)) := by ring
      _ = (fbmConstC2 H) ^ 2 * s ^ (1 / 2 - H) := by rw [← Real.rpow_add hs.1]; congr 2; ring
  rw [hval (t : ℝ) ht_pos.le, min_eq_right (by exact_mod_cast hut),
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hval s hs.1.le],
    setIntegral_Ioo_split hu_pos.le (by exact_mod_cast hut) hint_t]
  have hleft : ∫ s in Ioo 0 (u : ℝ), s ^ (H - 3 / 2) *
      ((fbmConstC2 H) ^ 2 * (min s (u : ℝ)) ^ (2 - 2 * H)) =
      (fbmConstC2 H) ^ 2 * ((u : ℝ) ^ (3 / 2 - H) / (3 / 2 - H)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [min_eq_left hs.2.le, show s ^ (H - 3 / 2) * ((fbmConstC2 H) ^ 2 * s ^ (2 - 2 * H)) =
        (fbmConstC2 H) ^ 2 * (s ^ (H - 3 / 2) * s ^ (2 - 2 * H)) by ring,
        ← Real.rpow_add hs.1, show H - 3 / 2 + (2 - 2 * H) = 1 / 2 - H by ring],
      integral_const_mul, integral_Ioo_rpow_of_gt_neg_one (by linarith) hu_pos.le,
      show 1 / 2 - H + 1 = 3 / 2 - H by ring]
  have hright : (H - 1 / 2) * ∫ s in Ioo (u : ℝ) (t : ℝ), s ^ (H - 3 / 2) *
      ((fbmConstC2 H) ^ 2 * (min s (u : ℝ)) ^ (2 - 2 * H)) =
      (fbmConstC2 H) ^ 2 * (u : ℝ) ^ (2 - 2 * H) *
        ((t : ℝ) ^ (H - 1 / 2) - (u : ℝ) ^ (H - 1 / 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [min_eq_right hs.1.le, mul_comm (s ^ (H - 3 / 2))], integral_const_mul,
      show (H - 1 / 2) * ((fbmConstC2 H) ^ 2 * (u : ℝ) ^ (2 - 2 * H) *
        ∫ s in Ioo (u : ℝ) (t : ℝ), s ^ (H - 3 / 2)) =
        (fbmConstC2 H) ^ 2 * (u : ℝ) ^ (2 - 2 * H) *
          ((H - 1 / 2) * ∫ s in Ioo (u : ℝ) (t : ℝ), s ^ (H - 3 / 2)) by ring,
      mul_integral_Ioo_rpow_sub_three_halves hu_pos (by exact_mod_cast hut)]
  have hpow : (u : ℝ) ^ (2 - 2 * H) * (u : ℝ) ^ (H - 1 / 2) = (u : ℝ) ^ (3 / 2 - H) := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  have hne : (3 / 2 : ℝ) - H ≠ 0 := by linarith
  have hcoeff : (1 : ℝ) - (H - 1 / 2) / (3 / 2 - H) = (2 - 2 * H) / (3 / 2 - H) := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hne]; ring
  rw [mul_add, hleft, hright]
  calc _ = (2 * H / fbmConstCH H) * ((fbmConstC2 H) ^ 2 *
        ((u : ℝ) ^ (2 - 2 * H) * (u : ℝ) ^ (H - 1 / 2)) -
        (H - 1 / 2) * ((fbmConstC2 H) ^ 2 * ((u : ℝ) ^ (3 / 2 - H) / (3 / 2 - H)))) := by ring
    _ = (2 * H * (fbmConstC2 H) ^ 2 / fbmConstCH H) * (1 - (H - 1 / 2) / (3 / 2 - H)) *
        (u : ℝ) ^ (3 / 2 - H) := by rw [hpow]; ring
    _ = (2 * H * (fbmConstC2 H) ^ 2 / fbmConstCH H) * ((2 - 2 * H) / (3 / 2 - H)) *
        (u : ℝ) ^ (3 / 2 - H) := by rw [hcoeff]

/-- **Variance of `fbmUnderlyingBrownian`**: `cov[B t, B t; P] = t` for all `t : ℝ≥0`. -/
theorem covariance_fbmUnderlyingBrownian_self {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) (t : ℝ≥0) :
    cov[fbmUnderlyingBrownian H W t, fbmUnderlyingBrownian H W t; P] = (t : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hM_mem, hM_mean, _, _⟩ :=
    covariance_fbmFundamentalMartingale_self_and_fbm hH0 hH1 hW
  obtain ⟨hBt_mem, hBt_mean, hBt_fub⟩ := fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW t
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    rw [show fbmUnderlyingBrownian H W 0 = fun _ ↦ 0 by ext ω; simp,
      covariance_const_left, NNReal.coe_zero]
  set A : ℝ := (2 * H * (fbmConstC2 H) ^ 2 / fbmConstCH H) * ((2 - 2 * H) / (3 / 2 - H))
  have hval : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      ∫ ω, fbmFundamentalMartingale H W s.toNNReal ω * fbmUnderlyingBrownian H W t ω ∂P =
        A * s ^ (3 / 2 - H) := fun s hs ↦ by
    rw [← covariance_eq_integral_mul_of_mean_zero (hM_mem _) hBt_mem (hM_mean _) hBt_mean,
      covariance_comm,
      covariance_fbmUnderlyingBrownian_martingale hH0 hH1 hW
        (Real.toNNReal_le_iff_le_coe.mpr hs.2),
      Real.coe_toNNReal s hs.1]
  rw [covariance_eq_integral_mul_of_mean_zero hBt_mem hBt_mem hBt_mean hBt_mean,
    hBt_fub hBt_mem, fbmPathBFromM_apply_of_pos ht_pos, hval (t : ℝ) ⟨ht_pos.le, le_rfl⟩,
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [hval s ⟨hs.1.le, hs.2.le⟩, show s ^ (H - 3 / 2) * (A * s ^ (3 / 2 - H)) =
        A * (s ^ (H - 3 / 2) * s ^ (3 / 2 - H)) by ring, ← Real.rpow_add hs.1,
        show H - 3 / 2 + (3 / 2 - H) = 0 by ring, Real.rpow_zero, mul_one],
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal ht_pos.le]
  have hpow : (t : ℝ) ^ (H - 1 / 2) * (t : ℝ) ^ (3 / 2 - H) = (t : ℝ) := by
    rw [← Real.rpow_add ht_pos, show H - 1 / 2 + (3 / 2 - H) = 1 by ring, Real.rpow_one]
  have hcoeff : ((2 - 2 * H) / (3 / 2 - H)) * (1 - (H - 1 / 2)) = 2 - 2 * H := by
    rw [show (1 : ℝ) - (H - 1 / 2) = 3 / 2 - H by ring, div_mul_cancel₀ _ (by linarith)]
  calc (2 * H / fbmConstCH H) * ((t : ℝ) ^ (H - 1 / 2) * (A * (t : ℝ) ^ (3 / 2 - H)) -
          (H - 1 / 2) * ((t : ℝ) * A))
      = (2 * H / fbmConstCH H) * (A * ((t : ℝ) ^ (H - 1 / 2) * (t : ℝ) ^ (3 / 2 - H)) -
          (H - 1 / 2) * ((t : ℝ) * A)) := by ring
    _ = (2 * H / fbmConstCH H) * (2 * H * (fbmConstC2 H) ^ 2 / fbmConstCH H) *
          (((2 - 2 * H) / (3 / 2 - H)) * (1 - (H - 1 / 2))) * (t : ℝ) := by
        rw [hpow]; dsimp only [A]; ring
    _ = (4 * H ^ 2 * (2 - 2 * H) * (fbmConstC2 H) ^ 2 / (fbmConstCH H) ^ 2) * (t : ℝ) := by
        rw [hcoeff]; ring
    _ = (t : ℝ) := by
        rw [four_mul_sq_fbmConstC2 hH0 hH1, div_self (pow_ne_zero 2 (fbmConstCH_pos hH0 hH1).ne'),
          one_mul]

/-- **Brownian covariance**: `cov[B s, B t; P] = min s t` for all `s, t : ℝ≥0`. -/
theorem covariance_fbmUnderlyingBrownian {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) (s t : ℝ≥0) :
    cov[fbmUnderlyingBrownian H W s, fbmUnderlyingBrownian H W t; P] = min (s : ℝ) (t : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hle_case : ∀ {s t : ℝ≥0}, s ≤ t →
      cov[fbmUnderlyingBrownian H W s, fbmUnderlyingBrownian H W t; P] = (s : ℝ) := by
    intro s t hst
    obtain ⟨hBs_mem, hBs_mean, hBs_fub⟩ := fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW s
    obtain ⟨hBt_mem, hBt_mean, _⟩ := fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW t
    have hsub_mem := hBt_mem.sub hBs_mem
    have hsub_mean : ∫ ω, (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) ω ∂P = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub (hBt_mem.integrable one_le_two) (hBs_mem.integrable one_le_two),
        hBt_mean, hBs_mean, sub_self]
    have horth_M : ∀ u : ℝ≥0, u ≤ s →
        ∫ ω, fbmFundamentalMartingale H W u ω *
          (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) ω ∂P = 0 := fun u hus ↦ by
      rw [(fbmFundamentalMartingale_memLp_and_fubini hH0 hH1 hW u).2 hsub_mem]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (u : ℝ) from u.coe_nonneg) with hu0 | hu_pos
      · rw [← hu0, fbmPathM_of_le le_rfl]
      · have h0 : ∀ v ∈ Icc (0 : ℝ) (u : ℝ),
            ∫ ω, W v.toNNReal ω *
              (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) ω ∂P = 0 := fun v hv ↦ by
          rw [← covariance_eq_integral_mul_of_mean_zero
            (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two hsub_mem
            (hW.integral_eval _) hsub_mean, covariance_comm]
          exact covariance_fbmUnderlyingBrownian_sub_fbm_eq_zero hH0 hH1 hW
            ((Real.toNNReal_le_iff_le_coe.mpr hv.2).trans hus) hst
        have hi1 : ∫ v in Ioo 0 ((u : ℝ) / 2), fbmPartialWeightDeriv H (u : ℝ) v *
            ∫ ω, W v.toNNReal ω *
              (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) ω ∂P = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
            rw [h0 v ⟨hv.1.le, (hv.2.trans (half_lt_self hu_pos)).le⟩, mul_zero]
        have hi2 : ∫ v in Ioo ((u : ℝ) / 2) (u : ℝ), fbmPartialWeightDeriv H (u : ℝ) v *
            ((∫ ω, W v.toNNReal ω *
              (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) ω ∂P) -
            (∫ ω, W (u : ℝ).toNNReal ω *
              (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) ω ∂P)) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
            rw [h0 v ⟨(half_pos hu_pos).le.trans hv.1.le, hv.2.le⟩,
              h0 (u : ℝ) ⟨hu_pos.le, le_rfl⟩, sub_self, mul_zero]
        rw [fbmPathM_apply_of_pos hu_pos, hi1, hi2, h0 (u : ℝ) ⟨hu_pos.le, le_rfl⟩]
        simp
    have horth_B : cov[fbmUnderlyingBrownian H W s,
        fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s; P] = 0 := by
      rw [covariance_eq_integral_mul_of_mean_zero hBs_mem hsub_mem hBs_mean hsub_mean,
        hBs_fub hsub_mem]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (s : ℝ) from s.coe_nonneg) with hs0 | hs_pos
      · rw [← hs0, fbmPathBFromM_of_le le_rfl]
      · rw [fbmPathBFromM_apply_of_pos hs_pos, horth_M (s : ℝ).toNNReal (by simp),
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            rw [horth_M u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2.le), mul_zero]]
        simp
    rw [show fbmUnderlyingBrownian H W t = fbmUnderlyingBrownian H W s +
        (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s) by ext ω; simp,
      covariance_add_right hBs_mem hBs_mem hsub_mem, horth_B, add_zero,
      covariance_fbmUnderlyingBrownian_self hH0 hH1 hW s]
  rcases le_total s t with hst | hts
  · rw [min_eq_left (by exact_mod_cast hst), hle_case hst]
  · rw [min_eq_right (by exact_mod_cast hts), covariance_comm, hle_case hts]

end BrownianCovariance

/-! ### Standard Brownian motion and filtered pre-Brownian motion theorems -/

section FilteredBrownian

private lemma stronglyMeasurable_uncurry_min_martingale_aux [MeasurableSpace Ω] (H : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hW_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ W (min t p.1.toNNReal) p.2)) :
    StronglyMeasurable (fun p : ℝ × Ω ↦ fbmFundamentalMartingale H W (min t p.1.toNNReal) p.2) := by
  let r : ℝ → ℝ := fun s ↦ (min t s.toNNReal : ℝ)
  have hr_meas : Measurable r :=
    NNReal.continuous_coe.measurable.comp (continuous_const.min continuous_real_toNNReal).measurable
  have hW_u : StronglyMeasurable (fun q : ℝ × (ℝ × Ω) ↦ W (min t q.1.toNNReal) q.2.2) :=
    hW_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hW_s : StronglyMeasurable (fun q : ℝ × (ℝ × Ω) ↦ W (min t q.2.1.toNNReal) q.2.2) :=
    hW_sm.comp_measurable measurable_snd
  have hderiv_sm :
      StronglyMeasurable (fun q : ℝ × (ℝ × Ω) ↦ fbmPartialWeightDeriv H (r q.2.1) q.1) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ fbmPartialWeightDeriv H (r p.2) p.1) := by
      simp only [fbmPartialWeightDeriv_def]; fun_prop
    exact (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).stronglyMeasurable
  have hS1 : MeasurableSet {q : ℝ × (ℝ × Ω) | 0 < q.1 ∧ q.1 < r q.2.1 / 2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst
        ((hr_meas.comp (measurable_fst.comp measurable_snd)).div_const 2))
  have hS2 : MeasurableSet {q : ℝ × (ℝ × Ω) | r q.2.1 / 2 < q.1 ∧ q.1 < r q.2.1} :=
    (measurableSet_lt ((hr_meas.comp (measurable_fst.comp measurable_snd)).div_const 2)
      measurable_fst).inter
      (measurableSet_lt measurable_fst (hr_meas.comp (measurable_fst.comp measurable_snd)))
  have hI1 : StronglyMeasurable (fun p : ℝ × Ω ↦ ∫ u in Ioo 0 (r p.1 / 2),
      fbmPartialWeightDeriv H (r p.1) u * W (min t u.toNNReal) p.2) := by
    have h := StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ))
      (f := fun (u : ℝ) (p : ℝ × Ω) ↦
        Set.indicator {q : ℝ × (ℝ × Ω) | 0 < q.1 ∧ q.1 < r q.2.1 / 2}
          (fun q ↦ fbmPartialWeightDeriv H (r q.2.1) q.1 * W (min t q.1.toNNReal) q.2.2) (u, p))
      ((hderiv_sm.mul hW_u).indicator hS1)
    have heq : (fun p : ℝ × Ω ↦ ∫ u in Ioo 0 (r p.1 / 2),
        fbmPartialWeightDeriv H (r p.1) u * W (min t u.toNNReal) p.2) =
        fun p : ℝ × Ω ↦ ∫ u : ℝ,
          Set.indicator {q : ℝ × (ℝ × Ω) | 0 < q.1 ∧ q.1 < r q.2.1 / 2}
            (fun q ↦ fbmPartialWeightDeriv H (r q.2.1) q.1 * W (min t q.1.toNNReal) q.2.2)
            (u, p) := by
      ext p; rw [← MeasureTheory.integral_indicator measurableSet_Ioo]; congr 1
    rw [heq]; exact h
  have hI2 : StronglyMeasurable (fun p : ℝ × Ω ↦ ∫ u in Ioo (r p.1 / 2) (r p.1),
      fbmPartialWeightDeriv H (r p.1) u *
        (W (min t u.toNNReal) p.2 - W (min t p.1.toNNReal) p.2)) := by
    have h := StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ))
      (f := fun (u : ℝ) (p : ℝ × Ω) ↦
        Set.indicator {q : ℝ × (ℝ × Ω) | r q.2.1 / 2 < q.1 ∧ q.1 < r q.2.1}
          (fun q ↦ fbmPartialWeightDeriv H (r q.2.1) q.1 *
            (W (min t q.1.toNNReal) q.2.2 - W (min t q.2.1.toNNReal) q.2.2)) (u, p))
      ((hderiv_sm.mul (hW_u.sub hW_s)).indicator hS2)
    have heq : (fun p : ℝ × Ω ↦ ∫ u in Ioo (r p.1 / 2) (r p.1),
        fbmPartialWeightDeriv H (r p.1) u *
          (W (min t u.toNNReal) p.2 - W (min t p.1.toNNReal) p.2)) =
        fun p : ℝ × Ω ↦ ∫ u : ℝ,
          Set.indicator {q : ℝ × (ℝ × Ω) | r q.2.1 / 2 < q.1 ∧ q.1 < r q.2.1}
            (fun q ↦ fbmPartialWeightDeriv H (r q.2.1) q.1 *
              (W (min t q.1.toNNReal) q.2.2 - W (min t q.2.1.toNNReal) q.2.2)) (u, p) := by
      ext p; rw [← MeasureTheory.integral_indicator measurableSet_Ioo]; congr 1
    rw [heq]; exact h
  have hw_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ fbmWeightKernel H (r p.1) (r p.1 / 2)) := by
    have hm : Measurable (fun s : ℝ ↦ fbmWeightKernel H (r s) (r s / 2)) := by
      simp only [fbmWeightKernel_def]
      exact Measurable.ite ((measurableSet_lt measurable_const (hr_meas.div_const 2)).inter
        (measurableSet_lt (hr_meas.div_const 2) hr_meas)) (by fun_prop) measurable_const
    exact (hm.comp measurable_fst).stronglyMeasurable
  have hcomb : StronglyMeasurable (fun p : ℝ × Ω ↦ if 0 < r p.1 then
      fbmWeightKernel H (r p.1) (r p.1 / 2) * W (min t p.1.toNNReal) p.2 -
        (∫ u in Ioo 0 (r p.1 / 2),
          fbmPartialWeightDeriv H (r p.1) u * W (min t u.toNNReal) p.2) -
        (∫ u in Ioo (r p.1 / 2) (r p.1), fbmPartialWeightDeriv H (r p.1) u *
          (W (min t u.toNNReal) p.2 - W (min t p.1.toNNReal) p.2)) else 0) :=
    StronglyMeasurable.ite
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (hr_meas.comp measurable_fst))
      (((hw_sm.mul hW_sm).sub hI1).sub hI2) (stronglyMeasurable_const (b := (0 : ℝ)))
  have heq_comb : (fun p : ℝ × Ω ↦ fbmFundamentalMartingale H W (min t p.1.toNNReal) p.2) =
      fun p : ℝ × Ω ↦ if 0 < r p.1 then
        fbmWeightKernel H (r p.1) (r p.1 / 2) * W (min t p.1.toNNReal) p.2 -
          (∫ u in Ioo 0 (r p.1 / 2),
            fbmPartialWeightDeriv H (r p.1) u * W (min t u.toNNReal) p.2) -
          (∫ u in Ioo (r p.1 / 2) (r p.1), fbmPartialWeightDeriv H (r p.1) u *
            (W (min t u.toNNReal) p.2 - W (min t p.1.toNNReal) p.2)) else 0 := by
    ext p
    rw [fbmFundamentalMartingale_apply]
    split_ifs with hp
    · have hp' : 0 < ((min t p.1.toNNReal : ℝ≥0) : ℝ) := hp
      rw [fbmPathM_apply_of_pos hp', Real.toNNReal_coe]
      simp only [r, ← NNReal.coe_min]
      congr 1
      · congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hle : u ≤ (t : ℝ) := hu.2.le.trans ((half_lt_self hp').le.trans
          (NNReal.coe_le_coe.mpr (min_le_left _ _)))
        rw [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hle)]
      · refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hle : u ≤ (t : ℝ) := hu.2.le.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))
        rw [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hle)]
    · exact fbmPathM_of_le (not_lt.mp hp)
  rw [heq_comb]
  exact hcomb

private lemma measurable_martingale_and_brownian_of_progress [MeasurableSpace Ω] (H : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hW_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ W (min t p.1.toNNReal) p.2)) :
    Measurable (fbmFundamentalMartingale H W t) ∧ Measurable (fbmUnderlyingBrownian H W t) := by
  have hM_prod := stronglyMeasurable_uncurry_min_martingale_aux H hW_sm
  have hMt_sm : StronglyMeasurable (fbmFundamentalMartingale H W t) := by
    have h := hM_prod.comp_measurable (measurable_const.prodMk measurable_id :
      Measurable fun ω : Ω ↦ ((t : ℝ), ω))
    have heq : fbmFundamentalMartingale H W t =
        (fun p : ℝ × Ω ↦ fbmFundamentalMartingale H W (min t p.1.toNNReal) p.2) ∘
          fun ω : Ω ↦ ((t : ℝ), ω) := by
      ext ω; simp
    rw [heq]; exact h
  refine ⟨hMt_sm.measurable, ?_⟩
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    rw [show fbmUnderlyingBrownian H W 0 = fun _ ↦ 0 by ext ω; simp]
    exact measurable_const
  have hI_sm : StronglyMeasurable (fun ω ↦ ∫ s in Ioo 0 (t : ℝ),
      s ^ (H - 3 / 2) * fbmFundamentalMartingale H W (min t s.toNNReal) ω) :=
    StronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioo 0 (t : ℝ)))
      (f := fun s ω ↦ s ^ (H - 3 / 2) * fbmFundamentalMartingale H W (min t s.toNNReal) ω)
      ((((by fun_prop : Measurable fun s : ℝ ↦ s ^ (H - 3 / 2)).comp
        measurable_fst).stronglyMeasurable).mul hM_prod)
  have hB_sm : StronglyMeasurable (fbmUnderlyingBrownian H W t) := by
    have h := ((hMt_sm.const_mul ((t : ℝ) ^ (H - 1 / 2))).sub
      (hI_sm.const_mul (H - 1 / 2))).const_mul (2 * H / fbmConstCH H)
    have heq : fbmUnderlyingBrownian H W t =
        fun ω ↦ (2 * H / fbmConstCH H) * ((t : ℝ) ^ (H - 1 / 2) * fbmFundamentalMartingale H W t ω -
          (H - 1 / 2) * ∫ s in Ioo 0 (t : ℝ),
            s ^ (H - 3 / 2) * fbmFundamentalMartingale H W (min t s.toNNReal) ω) := by
      ext ω
      rw [fbmUnderlyingBrownian_eq_fbmPathBFromM, fbmPathBFromM_apply_of_pos ht_pos,
        Real.toNNReal_coe]
      congr 3
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)]
    rw [heq]; exact h
  exact hB_sm.measurable

private lemma measurable_prod_min_aux [MeasurableSpace Ω] (t : ℝ≥0) :
    Measurable
      (fun p : ℝ × Ω ↦ (⟨min t p.1.toNNReal, min_le_left _ _⟩, p.2) : ℝ × Ω → Iic t × Ω) :=
  (((continuous_const.min continuous_real_toNNReal).measurable.comp
    measurable_fst).subtype_mk).prodMk measurable_snd

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Underlying Brownian motion**: for any fractional Brownian motion `W` with Hurst parameter
`H ∈ (0, 1)`, `fbmUnderlyingBrownian H W` is a standard real Brownian motion under `P`. -/
theorem isBrownianReal_fbmUnderlyingBrownian {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) :
    IsBrownianReal (fbmUnderlyingBrownian H W) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [isBrownianReal_iff_isFractionalBrownianMotion_half]
  refine ⟨?_, fun t ↦ (fbmUnderlyingBrownian_memLp_and_fubini hH0 hH1 hW t).2.1,
    fun s t ↦ ?_, ae_continuous_fbmUnderlyingBrownian hH0 hH1 hW⟩
  · exact (isGaussianProcess_fbm_martingale_brownian hH0 hH1 hW).1.of_isGaussianProcess fun t ↦
      ⟨{Sum.inr t}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({Sum.inr t} : Finset _) ↦ ℝ)
        ⟨Sum.inr t, Finset.mem_singleton_self _⟩, fun _ ↦ rfl⟩
  · rw [covariance_fbmUnderlyingBrownian hH0 hH1 hW, fbmCov_apply,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [min_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst)]; ring
    · rw [min_eq_right hts, abs_of_nonpos (sub_nonpos.mpr hts)]; ring

/-- **Adaptedness of `fbmFundamentalMartingale`**: if `W` is `ℱ`-adapted with continuous sample
paths, then `fbmFundamentalMartingale H W` is `ℱ`-adapted. -/
theorem adapted_fbmFundamentalMartingale (H : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    Adapted ℱ (fbmFundamentalMartingale H W) := fun t ↦
  (@measurable_martingale_and_brownian_of_progress Ω (ℱ t) H W t
    (((hW.stronglyAdapted.isStronglyProgressive_of_continuous hW_cont) t).comp_measurable
      (@measurable_prod_min_aux Ω (ℱ t) t))).1

/-- **Adaptedness of `fbmUnderlyingBrownian`**: if `W` is `ℱ`-adapted with continuous sample
paths, then `fbmUnderlyingBrownian H W` is `ℱ`-adapted. -/
theorem adapted_fbmUnderlyingBrownian (H : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    Adapted ℱ (fbmUnderlyingBrownian H W) := fun t ↦
  (@measurable_martingale_and_brownian_of_progress Ω (ℱ t) H W t
    (((hW.stronglyAdapted.isStronglyProgressive_of_continuous hW_cont) t).comp_measurable
      (@measurable_prod_min_aux Ω (ℱ t) t))).2

private lemma indep_comap_sub_natural {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P)
    (hW_sm : ∀ t, StronglyMeasurable (W t)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fbmUnderlyingBrownian H W t - fbmUnderlyingBrownian H W s)
      inferInstance) (Filtration.natural W hW_sm s) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Y : ℝ≥0 × ℝ≥0 → Ω → ℝ := fun p ↦ fbmUnderlyingBrownian H W p.2 - fbmUnderlyingBrownian H W p.1
  have hYW : IsGaussianProcess (Sum.elim Y W) P :=
    (isGaussianProcess_fbm_martingale_brownian hH0 hH1 hW).1.of_isGaussianProcess fun u ↦ by
      cases u with
      | inl p =>
        let I : Finset ((ℝ≥0 ⊕ ℝ≥0) ⊕ ℝ≥0) := {Sum.inr p.2, Sum.inr p.1}
        refine ⟨I, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
          ⟨Sum.inr p.2, by simp [I]⟩ - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
          ⟨Sum.inr p.1, by simp [I]⟩, fun _ ↦ rfl⟩
      | inr v =>
        refine ⟨{Sum.inl (Sum.inl v)}, ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({Sum.inl (Sum.inl v)} : Finset _) ↦ ℝ)
          ⟨Sum.inl (Sum.inl v), Finset.mem_singleton_self _⟩, fun _ ↦ rfl⟩
  exact hYW.indep_comap_natural_of_covariance_eq_zero hW_sm (r := (s, t)) (s := s) fun v hvs ↦
    covariance_fbmUnderlyingBrownian_sub_fbm_eq_zero hH0 hH1 hW hvs hst

/-- **Filtered Brownian motion in the natural filtration**: for a fractional Brownian motion `W`
with Hurst parameter `H ∈ (0, 1)`, strongly measurable marginals, and continuous sample paths,
`fbmUnderlyingBrownian H W` is a filtered pre-Brownian motion with respect to
`Filtration.natural W hW_sm`. -/
theorem isFilteredPreBrownianReal_fbmUnderlyingBrownian {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P)
    (hW_sm : ∀ t, StronglyMeasurable (W t))
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    TauCeti.Probability.IsFilteredPreBrownianReal (Filtration.natural W hW_sm)
      (fbmUnderlyingBrownian H W) P :=
  (adapted_fbmUnderlyingBrownian H (Filtration.natural W hW_sm)
    (Filtration.stronglyAdapted_natural hW_sm).adapted hW_cont).isFilteredPreBrownianReal
    (ae_of_all _ (fbmUnderlyingBrownian_zero H W))
    (fun _ _ hst ↦
      (isBrownianReal_fbmUnderlyingBrownian hH0 hH1 hW).toIsPreBrownianReal.hasLaw_sub_of_le hst)
    (fun _ _ hst ↦ indep_comap_sub_natural hH0 hH1 hW hW_sm hst)

/-- **Filtered Brownian motion in the ambient null augmentation**: without assuming everywhere
sample-path continuity of `W` (using only `hW.ae_continuous`), if `fbmUnderlyingBrownian H W` has
strongly measurable marginals, then it is a filtered pre-Brownian motion with respect to the
ambient null augmentation `(Filtration.natural W hW_sm).ambientNullAugmentation P`. -/
theorem isFilteredPreBrownianReal_fbmUnderlyingBrownian_ambientNullAugmentation
    {H : ℝ} {W : ℝ≥0 → Ω → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hW : IsFractionalBrownianMotion H W P)
    (hW_sm : ∀ t, StronglyMeasurable (W t))
    (hB_sm : ∀ t, StronglyMeasurable (fbmUnderlyingBrownian H W t)) :
    TauCeti.Probability.IsFilteredPreBrownianReal
      ((Filtration.natural W hW_sm).ambientNullAugmentation P)
      (fbmUnderlyingBrownian H W) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let ℱ := Filtration.natural W hW_sm
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hW.ae_continuous)
  let E : Set Ω := Nᶜ
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff]; simpa [E] using hN_zero
  let W' : ℝ≥0 → Ω → ℝ := fun t ↦ E.indicator (W t)
  have hW'_cont : ∀ ω, Continuous (fun t ↦ W' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · have hc : Continuous (fun t ↦ W t ω) := by by_contra hnc; exact hω (hN_sub hnc)
      simpa [W', Set.indicator_of_mem hω] using hc
    · simpa [W', Set.indicator_of_notMem hω] using continuous_const
  have hW'_ad : Adapted 𝒢 W' :=
    (Filtration.stronglyAdapted_natural hW_sm).adapted.ambientNullAugmentation_of_ae_eq
      (fun t ↦ (hW_sm t).measurable.indicator hN_meas.compl)
      (fun t ↦ hE_ae.mono fun ω hω ↦ (Set.indicator_of_mem hω _).symm)
  have hB_ad : Adapted 𝒢 (fbmUnderlyingBrownian H W) := by
    have h := (adapted_fbmUnderlyingBrownian H 𝒢 hW'_ad hW'_cont).ambientNullAugmentation_of_ae_eq
      (fun t ↦ (hB_sm t).measurable) fun t ↦ hE_ae.mono fun ω hω ↦ by
        simp only [fbmUnderlyingBrownian_apply]; congr 1; ext s; exact Set.indicator_of_mem hω _
    rwa [Filtration.ambientNullAugmentation_idem] at h
  refine hB_ad.isFilteredPreBrownianReal (ae_of_all _ (fbmUnderlyingBrownian_zero H W))
    (fun _ _ hst ↦
      (isBrownianReal_fbmUnderlyingBrownian hH0 hH1 hW).toIsPreBrownianReal.hasLaw_sub_of_le hst)
    fun s t hst ↦ ?_
  rw [Indep_iff]; intro A C hA hC
  obtain ⟨_, C', hC', hCC'⟩ := (Filtration.measurableSet_ambientNullAugmentation_iff ℱ P s C).mp hC
  have hind := (Indep_iff _ _ P).mp (indep_comap_sub_natural hH0 hH1 hW hW_sm hst) A C' hA hC'
  have hAC : (A ∩ C : Set Ω) =ᵐ[P] (A ∩ C' : Set Ω) :=
    hCC'.mono fun ω hω ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hω.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hω.mpr h2⟩⟩
  rw [measure_congr hAC, hind, measure_congr hCC']

end FilteredBrownian

end ProbabilityTheory
