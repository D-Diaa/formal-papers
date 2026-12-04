module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.GagliardoExtension
public import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceRegularity
public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceHalfTrace

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Flat-Interface Piecewise-$H^2$ Elliptic Transmission Shift

This module establishes the flat-interface piecewise-$H^2$ elliptic shift across the hyperplane
$\{y_2 = 0\} \subset \mathbb{R}^3$ for uniformly elliptic piecewise-Lipschitz coefficients
$(a_+, a_-)$ on $\mathbb{R}^3_\pm$ and interface flux jump $\eta \in H^{1/2}(\mathbb{R}^2)$:

* **Half-space tangential difference-quotient bounds and discrete integration by parts**:
  `norm_value_differenceQuotient_upperHalfSpace3_le`,
  `norm_value_differenceQuotient_lowerHalfSpace3_le`, and
  `setIntegral_differenceQuotient_neg_mul_eq_neg`.
* **Global flat-interface shift**: `exists_flatInterface_global_wkp_two_shift` applies tangential
  Nirenberg difference quotients simultaneously across `nsUpperHalf3` and `nsLowerHalf3`
  together with `exists_wkp_two_of_tangential_bounds` on each half-space.
* **Localized flat-interface shift**: `exists_flatInterface_local_wkp_two_shift` combines
  coefficient extension (`TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter`),
  Gagliardo $H^{1/2}(\mathbb{R}^2) \to H^1(\mathbb{R}^3_+)$ lifting
  (`exists_gagliardo_halfSpace_extension`), smooth cutoff localization without boundary-jump
  commutators, and the global shift to obtain piecewise $W^{2,2}$ regularity on
  $V \cap \mathbb{R}^3_\pm$ with a uniform quantitative estimate.

## Main declarations

* `MeasureTheory.exists_flatInterface_global_wkp_two_shift`
* `MeasureTheory.exists_flatInterface_local_wkp_two_shift`
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

section HalfSpaceDifferenceQuotients

private lemma coord_two_eq_zero_of_inner_e2Vec_eq_zero {τ : Euclid3}
    (hτ : ⟪τ, e2V⟫_ℝ = 0) :
    τ 2 = 0 := by
  have h : ⟪τ, e2V⟫_ℝ = τ 2 := by
    rw [e2Vec_def, EuclideanSpace.inner_single_right]
    simp
  exact h.symm.trans hτ

private lemma mapsTo_add_smul_upperHalfSpace3 {τ : Euclid3}
    (hτ : ⟪τ, e2V⟫_ℝ = 0) (t : ℝ) :
    MapsTo (· + t • τ) (nsUpperHalf3 : Set Euclid3) (nsUpperHalf3 : Set Euclid3) := by
  intro y hy
  have hτ2 : τ 2 = 0 := coord_two_eq_zero_of_inner_e2Vec_eq_zero hτ
  have hy0 : 0 < y 2 := mem_uHalfSpace3_ns.mp hy
  refine mem_uHalfSpace3_ns.mpr ?_
  change 0 < y 2 + t * τ 2
  rw [hτ2, mul_zero, add_zero]
  exact hy0

private lemma mapsTo_add_smul_lowerHalfSpace3 {τ : Euclid3}
    (hτ : ⟪τ, e2V⟫_ℝ = 0) (t : ℝ) :
    MapsTo (· + t • τ) (nsLowerHalf3 : Set Euclid3) (nsLowerHalf3 : Set Euclid3) := by
  intro y hy
  have hτ2 : τ 2 = 0 := coord_two_eq_zero_of_inner_e2Vec_eq_zero hτ
  have hy0 : y 2 < 0 := mem_lHalfSpace3_ns.mp hy
  refine mem_lHalfSpace3_ns.mpr ?_
  change y 2 + t * τ 2 < 0
  rw [hτ2, mul_zero, add_zero]
  exact hy0

private lemma norm_value_differenceQuotient_le_of_exhaustion {H : Opens Euclid3} {τ : Euclid3}
    (hH : ∀ s : ℝ, MapsTo (· + s • τ) H H) (K : ℕ → Set Euclid3) (hK_mono : Monotone K)
    (hK_cpt : ∀ n, IsCompact (K n)) (hK_union : (⋃ n, K n) = (H : Set Euclid3))
    (G : TauCeti.W1p (volume : Measure Euclid3) H 2) (t : ℝ) :
    ‖TauCeti.W1p.value (TauCeti.W1p.differenceQuotient le_rfl τ t (hH t) G)‖ ≤
      ‖τ‖ * ‖TauCeti.W1p.gradient G‖ := by
  let q := TauCeti.W1p.differenceQuotient le_rfl τ t (hH t) G
  let dq : Euclid3 → ℝ :=
    fun x ↦ t⁻¹ * (TauCeti.W1p.value G (x + t • τ) - TauCeti.W1p.value G x)
  have hq_ae : TauCeti.W1p.value q =ᵐ[volume.restrict (H : Set Euclid3)] dq :=
    TauCeti.W1p.value_differenceQuotient_ae le_rfl τ t (hH t) G
  have hinner : eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
        (volume.restrict (H : Set Euclid3)) ≤
      ‖τ‖ₑ * eLpNorm (TauCeti.W1p.gradient G : Euclid3 → Euclid3) 2
        (volume.restrict (H : Set Euclid3)) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ)
        (volume.restrict (H : Set Euclid3)) :=
      aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable _)
    calc eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
          (volume.restrict (H : Set Euclid3))
        ≤ eLpNorm (‖τ‖ • (TauCeti.W1p.gradient G : Euclid3 → Euclid3)) 2
            (volume.restrict (H : Set Euclid3)) :=
          eLpNorm_mono_ae hmeas (Eventually.of_forall fun x ↦ by
            rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
            exact abs_real_inner_le_norm τ _)
      _ = ‖τ‖ₑ * eLpNorm (TauCeti.W1p.gradient G : Euclid3 → Euclid3) 2
            (volume.restrict (H : Set Euclid3)) := by
          rw [eLpNorm_const_smul, eNorm_norm]
  have hKn_sub : ∀ n, K n ⊆ (H : Set Euclid3) := fun n ↦ hK_union ▸ subset_iUnion K n
  have hKn_le : ∀ n, ∫⁻ x in K n, ‖TauCeti.W1p.value q x‖ₑ ^ 2 ≤
      (eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
        (volume.restrict (H : Set Euclid3))) ^ 2 := fun n ↦ by
    have h1 : eLpNorm dq 2 (volume.restrict (K n)) ≤
        eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
          (volume.restrict (H : Set Euclid3)) :=
      TauCeti.W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le ENNReal.ofNat_ne_top G τ t
        (hK_cpt n) subset_rfl fun x hx s _ ↦ by
          rw [smul_smul]
          exact hH (s * t) (hKn_sub n hx)
    have hq_kn : eLpNorm (TauCeti.W1p.value q) 2 (volume.restrict (K n)) =
        eLpNorm dq 2 (volume.restrict (K n)) :=
      eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (hKn_sub n) hq_ae)
    have h2 : eLpNorm (TauCeti.W1p.value q) 2 (volume.restrict (K n)) ≤
        eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
          (volume.restrict (H : Set Euclid3)) := hq_kn.le.trans h1
    have hsq_eq : (eLpNorm (TauCeti.W1p.value q) 2 (volume.restrict (K n))) ^ 2 =
        ∫⁻ x in K n, ‖TauCeti.W1p.value q x‖ₑ ^ 2 := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
          ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono (hKn_sub n) le_rfl)),
        eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [← hsq_eq]
    exact pow_le_pow_left' h2 2
  have hH_sq : ∫⁻ x in (H : Set Euclid3), ‖TauCeti.W1p.value q x‖ₑ ^ 2 ≤
      (eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
        (volume.restrict (H : Set Euclid3))) ^ 2 := by
    let g : Euclid3 → ℝ≥0∞ :=
      (H : Set Euclid3).indicator fun x ↦ ‖TauCeti.W1p.value q x‖ₑ ^ 2
    have hmeas_g : AEMeasurable g volume := by
      have hm := (Lp.aestronglyMeasurable (TauCeti.W1p.value q)).eNorm.pow_const (2 : ℝ)
      have hm' : AEMeasurable (fun x ↦ ‖TauCeti.W1p.value q x‖ₑ ^ 2)
          (volume.restrict (H : Set Euclid3)) := by
        simpa only [ENNReal.rpow_two] using hm
      exact (aemeasurable_indicator_iff H.isOpen.measurableSet).mpr hm'
    let g0 : Euclid3 → ℝ≥0∞ := hmeas_g.mk g
    have hg0_ae : g =ᵐ[volume] g0 := hmeas_g.ae_eq_mk
    have hg0_m : Measurable g0 := hmeas_g.measurable_mk
    have h_iSup : (fun x ↦ (H : Set Euclid3).indicator g0 x) =
        fun x ↦ ⨆ n, (K n).indicator g0 x := by
      funext x
      by_cases hx : x ∈ (H : Set Euclid3)
      · rw [indicator_of_mem hx]
        rw [← hK_union, mem_iUnion] at hx
        obtain ⟨n₀, hn₀⟩ := hx
        refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self (K n) g0 x)
        calc g0 x = (K n₀).indicator g0 x := (indicator_of_mem hn₀ g0).symm
          _ ≤ ⨆ n, (K n).indicator g0 x := le_iSup (fun n ↦ (K n).indicator g0 x) n₀
      · rw [indicator_of_notMem hx]
        refine (iSup_eq_bot.2 fun n ↦ ?_).symm
        have hnot : x ∉ K n := fun h ↦ hx (hKn_sub n h)
        simp [indicator_of_notMem hnot]
    have h_mono : Monotone fun n x ↦ (K n).indicator g0 x := fun m n hmn x ↦ by
      dsimp only
      by_cases hx : x ∈ K m
      · rw [indicator_of_mem hx, indicator_of_mem (hK_mono hmn hx)]
      · rw [indicator_of_notMem hx]; exact bot_le
    calc ∫⁻ x in (H : Set Euclid3), ‖TauCeti.W1p.value q x‖ₑ ^ 2
        = ∫⁻ x, g x := (lintegral_indicator H.isOpen.measurableSet _).symm
      _ = ∫⁻ x, (H : Set Euclid3).indicator g x := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ (H : Set Euclid3) <;> simp [g, hx]
      _ = ∫⁻ x, (H : Set Euclid3).indicator g0 x := by
          refine lintegral_congr_ae ?_
          filter_upwards [hg0_ae] with x hx
          by_cases hxH : x ∈ (H : Set Euclid3) <;> simp [hxH, hx]
      _ = ∫⁻ x, ⨆ n, (K n).indicator g0 x := by rw [h_iSup]
      _ = ⨆ n, ∫⁻ x, (K n).indicator g0 x :=
          lintegral_iSup (fun n ↦ hg0_m.indicator (hK_cpt n).isClosed.measurableSet) h_mono
      _ ≤ (eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
            (volume.restrict (H : Set Euclid3))) ^ 2 := by
          refine iSup_le fun n ↦ ?_
          have hkn_eq : ∫⁻ x, (K n).indicator g0 x =
              ∫⁻ x in K n, ‖TauCeti.W1p.value q x‖ₑ ^ 2 := by
            rw [← lintegral_indicator (hK_cpt n).isClosed.measurableSet]
            refine lintegral_congr_ae ?_
            filter_upwards [hg0_ae] with x hx
            by_cases hxK : x ∈ K n
            · rw [indicator_of_mem hxK, indicator_of_mem hxK, ← hx]
              simp [g, hKn_sub n hxK]
            · simp [indicator_of_notMem hxK]
          rw [hkn_eq]
          exact hKn_le n
  have hq_eLp : eLpNorm (TauCeti.W1p.value q) 2 (volume.restrict (H : Set Euclid3)) ≤
      ‖τ‖ₑ * eLpNorm (TauCeti.W1p.gradient G : Euclid3 → Euclid3) 2
        (volume.restrict (H : Set Euclid3)) := by
    have hq_le_in : eLpNorm (TauCeti.W1p.value q) 2 (volume.restrict (H : Set Euclid3)) ≤
        eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
          (volume.restrict (H : Set Euclid3)) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _),
        eLpNorm'_eq_lintegral_eNorm]
      have hpow : (∫⁻ x in (H : Set Euclid3), ‖TauCeti.W1p.value q x‖ₑ ^ (2 : ℝ)) ^
            (1 / (2 : ℝ)) ≤
          ((eLpNorm (fun x ↦ ⟪τ, TauCeti.W1p.gradient G x⟫_ℝ) 2
            (volume.restrict (H : Set Euclid3))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        simpa only [ENNReal.rpow_two] using hH_sq
      simpa only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hpow
    exact hq_le_in.trans hinner
  have hfin : ‖τ‖ₑ * eLpNorm (TauCeti.W1p.gradient G : Euclid3 → Euclid3) 2
      (volume.restrict (H : Set Euclid3)) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top _)
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (TauCeti.W1p.value q) 2 (volume.restrict (H : Set Euclid3))).toReal
      ≤ (‖τ‖ₑ * eLpNorm (TauCeti.W1p.gradient G : Euclid3 → Euclid3) 2
          (volume.restrict (H : Set Euclid3))).toReal := ENNReal.toReal_mono hfin hq_eLp
    _ = ‖τ‖ * (eLpNorm (TauCeti.W1p.gradient G : Euclid3 → Euclid3) 2
          (volume.restrict (H : Set Euclid3))).toReal := by
        rw [ENNReal.toReal_mul, toReal_eNorm]

private lemma norm_value_differenceQuotient_upperHalfSpace3_le {τ : Euclid3}
    (hτ : ⟪τ, e2V⟫_ℝ = 0) (G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (t : ℝ) :
    ‖TauCeti.W1p.value (TauCeti.W1p.differenceQuotient le_rfl τ t
        (mapsTo_add_smul_upperHalfSpace3 hτ t) G)‖ ≤
      ‖τ‖ * ‖TauCeti.W1p.gradient G‖ := by
  let K : ℕ → Set Euclid3 := fun n ↦
    {y : Euclid3 |
      1 / ((n : ℝ) + 1) ≤ y 2 ∧ y 2 ≤ (n : ℝ) + 1 ∧ ‖y‖ ≤ (n : ℝ) + 1}
  have hK_mono : Monotone K := fun m n hmn y hy ↦ by
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    refine ⟨le_trans ?_ hy.1, hy.2.1.trans hmn', hy.2.2.trans hmn'⟩
    exact one_div_le_one_div_of_le (by positivity) hmn'
  have hK_cpt : ∀ n, IsCompact (K n) := fun n ↦ by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euclid3) ((n : ℝ) + 1)) ?_
      fun y hy ↦ by simpa [mem_closedBall, dist_zero_right] using hy.2.2
    have h1 : IsClosed {y : Euclid3 | 1 / ((n : ℝ) + 1) ≤ y 2} :=
      isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    have h2 : IsClosed {y : Euclid3 | y 2 ≤ (n : ℝ) + 1} :=
      isClosed_le (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
    have h3 : IsClosed {y : Euclid3 | ‖y‖ ≤ (n : ℝ) + 1} :=
      isClosed_le continuous_norm continuous_const
    exact h1.inter (h2.inter h3)
  have hK_union : (⋃ n, K n) = (nsUpperHalf3 : Set Euclid3) := by
    ext y
    simp only [mem_iUnion, SetLike.mem_coe, mem_uHalfSpace3_ns]
    constructor
    · rintro ⟨n, hy⟩
      exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hy.1
    · intro hy0
      obtain ⟨n, hn⟩ := exists_nat_gt (max (y 2)⁻¹ (max (y 2) ‖y‖))
      have hn1 : (y 2)⁻¹ < (n : ℝ) + 1 := by
        linarith [le_max_left (y 2)⁻¹ (max (y 2) ‖y‖)]
      have hn2 : y 2 < (n : ℝ) + 1 := by
        linarith [le_trans (le_max_left (y 2) ‖y‖) (le_max_right (y 2)⁻¹ _)]
      have hn3 : ‖y‖ < (n : ℝ) + 1 := by
        linarith [le_trans (le_max_right (y 2) ‖y‖) (le_max_right (y 2)⁻¹ _)]
      refine ⟨n, ?_, hn2.le, hn3.le⟩
      rw [one_div, inv_le_comm₀ (by positivity) hy0]
      exact hn1.le
  exact norm_value_differenceQuotient_le_of_exhaustion
    (mapsTo_add_smul_upperHalfSpace3 hτ) K hK_mono hK_cpt hK_union G t

private lemma norm_value_differenceQuotient_lowerHalfSpace3_le {τ : Euclid3}
    (hτ : ⟪τ, e2V⟫_ℝ = 0) (G : TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2)
    (t : ℝ) :
    ‖TauCeti.W1p.value (TauCeti.W1p.differenceQuotient le_rfl τ t
        (mapsTo_add_smul_lowerHalfSpace3 hτ t) G)‖ ≤
      ‖τ‖ * ‖TauCeti.W1p.gradient G‖ := by
  let K : ℕ → Set Euclid3 := fun n ↦
    {y : Euclid3 |
      -((n : ℝ) + 1) ≤ y 2 ∧ y 2 ≤ -(1 / ((n : ℝ) + 1)) ∧ ‖y‖ ≤ (n : ℝ) + 1}
  have hK_mono : Monotone K := fun m n hmn y hy ↦ by
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    refine ⟨by linarith [hy.1], hy.2.1.trans ?_, hy.2.2.trans hmn'⟩
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) hmn')
  have hK_cpt : ∀ n, IsCompact (K n) := fun n ↦ by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euclid3) ((n : ℝ) + 1)) ?_
      fun y hy ↦ by simpa [mem_closedBall, dist_zero_right] using hy.2.2
    have h1 : IsClosed {y : Euclid3 | -((n : ℝ) + 1) ≤ y 2} :=
      isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    have h2 : IsClosed {y : Euclid3 | y 2 ≤ -(1 / ((n : ℝ) + 1))} :=
      isClosed_le (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
    have h3 : IsClosed {y : Euclid3 | ‖y‖ ≤ (n : ℝ) + 1} :=
      isClosed_le continuous_norm continuous_const
    exact h1.inter (h2.inter h3)
  have hK_union : (⋃ n, K n) = (nsLowerHalf3 : Set Euclid3) := by
    ext y
    simp only [mem_iUnion, SetLike.mem_coe, mem_lHalfSpace3_ns]
    constructor
    · rintro ⟨n, hy⟩
      exact lt_of_le_of_lt hy.2.1 (neg_lt_zero.mpr (by positivity))
    · intro hy0
      have hpos : 0 < -y 2 := neg_pos.mpr hy0
      obtain ⟨n, hn⟩ := exists_nat_gt (max (-y 2)⁻¹ (max (-y 2) ‖y‖))
      have hn1 : (-y 2)⁻¹ < (n : ℝ) + 1 := by
        linarith [le_max_left (-y 2)⁻¹ (max (-y 2) ‖y‖)]
      have hn2 : -y 2 < (n : ℝ) + 1 := by
        linarith [le_trans (le_max_left (-y 2) ‖y‖) (le_max_right (-y 2)⁻¹ _)]
      have hn3 : ‖y‖ < (n : ℝ) + 1 := by
        linarith [le_trans (le_max_right (-y 2) ‖y‖) (le_max_right (-y 2)⁻¹ _)]
      refine ⟨n, by linarith, ?_, hn3.le⟩
      have hinv : 1 / ((n : ℝ) + 1) ≤ -y 2 := by
        rw [one_div, inv_le_comm₀ (by positivity) hpos]
        exact hn1.le
      linarith
  exact norm_value_differenceQuotient_le_of_exhaustion
    (mapsTo_add_smul_lowerHalfSpace3 hτ) K hK_mono hK_cpt hK_union G t

private lemma setIntegral_differenceQuotient_neg_mul_eq_neg {H : Opens Euclid3} {τ : Euclid3}
    (hH : ∀ s : ℝ, MapsTo (· + s • τ) H H) (t : ℝ)
    (w F : TauCeti.W1p (volume : Measure Euclid3) H 2) (k : Fin 3) :
    ∫ y in (H : Set Euclid3),
        ⟪EuclideanSpace.single k 1,
          TauCeti.W1p.gradient
            (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t)) w) y⟫_ℝ *
          TauCeti.W1p.value F y =
      -(∫ y in (H : Set Euclid3),
        ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient w y⟫_ℝ *
          TauCeti.W1p.value
            (TauCeti.W1p.differenceQuotient le_rfl τ t (hH t) F) y) := by
  let ek : Euclid3 := EuclideanSpace.single k 1
  have hpre : ∀ s : ℝ, (· + s • τ) ⁻¹' (H : Set Euclid3) = (H : Set Euclid3) :=
    fun s ↦ by
      ext x
      constructor
      · intro hx
        simpa [neg_smul, add_assoc] using hH (-s) hx
      · exact fun hx ↦ hH s hx
  have hmp : ∀ s : ℝ, MeasurePreserving (· + s • τ)
      ((volume : Measure Euclid3).restrict H)
      ((volume : Measure Euclid3).restrict H) := fun s ↦ by
    simpa only [hpre s] using
      (measurePreserving_add_right (volume : Measure Euclid3) (s • τ)).restrict_preimage
        H.isOpen.measurableSet
  let g : Euclid3 → ℝ := fun y ↦ ⟪ek, TauCeti.W1p.gradient w y⟫_ℝ
  have hg_lp : MemLp g 2 ((volume : Measure Euclid3).restrict H) :=
    (innerSL ℝ ek).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient w))
  have hF_lp : MemLp (TauCeti.W1p.value F) 2 ((volume : Measure Euclid3).restrict H) :=
    Lp.memLp (TauCeti.W1p.value F)
  have hg_shift_lp : MemLp (fun y ↦ g (y + (-t) • τ)) 2
      ((volume : Measure Euclid3).restrict H) :=
    hg_lp.comp_measurePreserving (hmp (-t))
  have hF_shift_lp : MemLp (fun y ↦ TauCeti.W1p.value F (y + t • τ)) 2
      ((volume : Measure Euclid3).restrict H) :=
    hF_lp.comp_measurePreserving (hmp t)
  have hLHS :
      ∫ y in (H : Set Euclid3),
          ⟪ek, TauCeti.W1p.gradient
            (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t)) w) y⟫_ℝ *
            TauCeti.W1p.value F y =
        (-t)⁻¹ * ((∫ y in (H : Set Euclid3), g (y + (-t) • τ) * TauCeti.W1p.value F y) -
          ∫ y in (H : Set Euclid3), g y * TauCeti.W1p.value F y) := by
    have hae := TauCeti.W1p.gradient_differenceQuotient_ae le_rfl τ (-t) (hH (-t)) w
    calc ∫ y in (H : Set Euclid3),
            ⟪ek, TauCeti.W1p.gradient
              (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t)) w) y⟫_ℝ *
              TauCeti.W1p.value F y
        = ∫ y in (H : Set Euclid3),
            (-t)⁻¹ * (g (y + (-t) • τ) * TauCeti.W1p.value F y -
              g y * TauCeti.W1p.value F y) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with y hy
          rw [hy, real_inner_smul_right, inner_sub_right]
          simp only [g]
          ring
      _ = (-t)⁻¹ * ∫ y in (H : Set Euclid3),
            (g (y + (-t) • τ) * TauCeti.W1p.value F y - g y * TauCeti.W1p.value F y) :=
          integral_const_mul _ _
      _ = (-t)⁻¹ * ((∫ y in (H : Set Euclid3), g (y + (-t) • τ) * TauCeti.W1p.value F y) -
            ∫ y in (H : Set Euclid3), g y * TauCeti.W1p.value F y) := by
          have h1 : Integrable (fun y ↦ g (y + (-t) • τ) * TauCeti.W1p.value F y)
              ((volume : Measure Euclid3).restrict H) := hg_shift_lp.integrable_mul hF_lp
          have h2 : Integrable (fun y ↦ g y * TauCeti.W1p.value F y)
              ((volume : Measure Euclid3).restrict H) := hg_lp.integrable_mul hF_lp
          rw [integral_sub h1 h2]
  have hRHS :
      ∫ y in (H : Set Euclid3),
          g y * TauCeti.W1p.value
            (TauCeti.W1p.differenceQuotient le_rfl τ t (hH t) F) y =
        t⁻¹ * ((∫ y in (H : Set Euclid3), g y * TauCeti.W1p.value F (y + t • τ)) -
          ∫ y in (H : Set Euclid3), g y * TauCeti.W1p.value F y) := by
    have hae := TauCeti.W1p.value_differenceQuotient_ae le_rfl τ t (hH t) F
    calc ∫ y in (H : Set Euclid3),
            g y * TauCeti.W1p.value
              (TauCeti.W1p.differenceQuotient le_rfl τ t (hH t) F) y
        = ∫ y in (H : Set Euclid3),
            t⁻¹ * (g y * TauCeti.W1p.value F (y + t • τ) - g y * TauCeti.W1p.value F y) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with y hy
          rw [hy]
          ring
      _ = t⁻¹ * ∫ y in (H : Set Euclid3),
            (g y * TauCeti.W1p.value F (y + t • τ) - g y * TauCeti.W1p.value F y) :=
          integral_const_mul _ _
      _ = t⁻¹ * ((∫ y in (H : Set Euclid3), g y * TauCeti.W1p.value F (y + t • τ)) -
            ∫ y in (H : Set Euclid3), g y * TauCeti.W1p.value F y) := by
          have h1 : Integrable (fun y ↦ g y * TauCeti.W1p.value F (y + t • τ))
              ((volume : Measure Euclid3).restrict H) := hg_lp.integrable_mul hF_shift_lp
          have h2 : Integrable (fun y ↦ g y * TauCeti.W1p.value F y)
              ((volume : Measure Euclid3).restrict H) := hg_lp.integrable_mul hF_lp
          rw [integral_sub h1 h2]
  have hshift :
      ∫ y in (H : Set Euclid3), g (y + (-t) • τ) * TauCeti.W1p.value F y =
        ∫ y in (H : Set Euclid3), g y * TauCeti.W1p.value F (y + t • τ) := by
    have hcomp := (hmp t).integral_comp (Homeomorph.addRight (t • τ)).measurableEmbedding
      (fun z ↦ g (z + (-t) • τ) * TauCeti.W1p.value F z)
    have hsimp :
        (fun y : Euclid3 ↦
            g ((y + t • τ) + (-t) • τ) * TauCeti.W1p.value F (y + t • τ)) =
        fun y : Euclid3 ↦ g y * TauCeti.W1p.value F (y + t • τ) := by
      funext y
      simp [neg_smul, add_assoc]
    rw [← hcomp, hsimp]
  rw [hLHS, hRHS, hshift, inv_neg]
  ring

lemma volume_coord_two_eq_zero :
    (volume : Measure Euclid3) {y : Euclid3 | y 2 = 0} = 0 := by
  let e_inv : ℝ × NsEuc2 → Euclid3 :=
    fun p ↦ nsSplit3Equiv.symm (WithLp.toLp 2 p)
  have hpre : {y : Euclid3 | y 2 = 0} =
      e_inv '' ({(0 : ℝ)} ×ˢ (univ : Set NsEuc2)) := by
    ext y
    constructor
    · intro hy
      refine ⟨(0, tangentialCoord y), ⟨rfl, trivial⟩, ?_⟩
      have hsym := nsSplit3Equiv.symm_apply_apply y
      rw [euclid3SplitEquiv_apply, hy] at hsym
      exact hsym
    · rintro ⟨⟨t, y'⟩, ⟨ht, _⟩, rfl⟩
      change (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y'))) 2 = 0
      have h2 := euclid3SplitEquiv_symm_coord_two (WithLp.toLp 2 (t, y'))
      simpa only [WithLp.toLp_fst] using h2.trans ht
  rw [hpre]
  have hmp : MeasurePreserving e_inv (volume.prod volume) volume :=
    nsSplit3Equiv.symm.measurePreserving.comp
      (WithLp.volume_preserving_toLp ℝ NsEuc2)
  have he_emb : MeasurableEmbedding e_inv :=
    nsSplit3Equiv.symm.toHomeomorph.measurableEmbedding.comp
      (WithLp.homeomorphProd 2 ℝ NsEuc2).symm.measurableEmbedding
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable
    (he_emb.measurableSet_image.mpr
      ((measurableSet_singleton 0).prod MeasurableSet.univ)),
    preimage_image_eq _ he_emb.injective,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma norm_gradient_sq_eq_upper_add_lower
    (w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    ‖TauCeti.W1p.gradient w‖ ^ 2 =
      ‖TauCeti.W1p.gradient
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w)‖ ^ 2 +
        ‖TauCeti.W1p.gradient
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w)‖ ^ 2 := by
  have hnsq : ∀ {Ω : Opens Euclid3} (f : Lp Euclid3 2 ((volume : Measure Euclid3).restrict Ω)),
      ‖f‖ ^ 2 = ∫ y in (Ω : Set Euclid3), ‖f y‖ ^ 2 := fun f ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hnsq, hnsq, hnsq]
  have hup :
      ∫ y in (nsUpperHalf3 : Set Euclid3),
          ‖TauCeti.W1p.gradient
            (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w) y‖ ^ 2 =
        ∫ y in (nsUpperHalf3 : Set Euclid3), ‖TauCeti.W1p.gradient w y‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : nsUpperHalf3 ≤ ⊤) w]
      with y hy
    rw [hy]
  have hlo :
      ∫ y in (nsLowerHalf3 : Set Euclid3),
          ‖TauCeti.W1p.gradient
            (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w) y‖ ^ 2 =
        ∫ y in (nsLowerHalf3 : Set Euclid3), ‖TauCeti.W1p.gradient w y‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : nsLowerHalf3 ≤ ⊤) w]
      with y hy
    rw [hy]
  rw [hup, hlo]
  have hint :
      Integrable (fun y ↦ ‖TauCeti.W1p.gradient w y‖ ^ 2) (volume : Measure Euclid3) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq
  have hdisj : Disjoint (nsUpperHalf3 : Set Euclid3) (nsLowerHalf3 : Set Euclid3) :=
    Set.disjoint_left.2 fun y h1 h2 ↦
      lt_asymm (mem_uHalfSpace3_ns.mp h1) (mem_lHalfSpace3_ns.mp h2)
  have hunion :
      ((nsUpperHalf3 : Set Euclid3) ∪ (nsLowerHalf3 : Set Euclid3)) =ᵐ[volume]
        (univ : Set Euclid3) := by
    have hdiff : ((univ : Set Euclid3) \
        ((nsUpperHalf3 : Set Euclid3) ∪ (nsLowerHalf3 : Set Euclid3))) =
        {y : Euclid3 | y 2 = 0} := by
      ext y
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, SetLike.mem_coe,
        mem_uHalfSpace3_ns, mem_lHalfSpace3_ns, not_or, not_lt, Set.mem_ofPred_eq]
      constructor
      · intro ⟨h1, h2⟩; exact le_antisymm h1 h2
      · intro h; rw [h]; exact ⟨le_rfl, le_rfl⟩
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · simp
    · rw [hdiff]; exact volume_coord_two_eq_zero
  have htop : ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), ‖TauCeti.W1p.gradient w y‖ ^ 2 =
      ∫ y in (univ : Set Euclid3), ‖TauCeti.W1p.gradient w y‖ ^ 2 := rfl
  rw [htop, ← setIntegral_congr_set hunion,
    setIntegral_union hdisj nsLowerHalf3.isOpen.measurableSet
      hint.integrableOn hint.integrableOn]

private lemma restrictL_differenceQuotient_eq {H : Opens Euclid3} {τ : Euclid3}
    (hH : ∀ s : ℝ, MapsTo (· + s • τ) H H) (t : ℝ)
    (u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    TauCeti.W1p.restrictL (le_top : H ≤ ⊤)
        (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) u) =
      TauCeti.W1p.differenceQuotient le_rfl τ t (hH t)
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) u) := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hpre : (· + t • τ) ⁻¹' (H : Set Euclid3) = (H : Set Euclid3) := by
    ext x
    exact ⟨fun hx ↦ by simpa [neg_smul, add_assoc] using hH (-t) hx, fun hx ↦ hH t hx⟩
  have hmp : MeasurePreserving (· + t • τ)
      ((volume : Measure Euclid3).restrict H) ((volume : Measure Euclid3).restrict H) := by
    simpa only [hpre] using
      (measurePreserving_add_right (volume : Measure Euclid3) (t • τ)).restrict_preimage
        H.isOpen.measurableSet
  have hshift_ae :
      (fun x ↦ TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) u)
          (x + t • τ)) =ᵐ[(volume : Measure Euclid3).restrict H]
      fun x ↦ TauCeti.W1p.value u (x + t • τ) :=
    hmp.quasiMeasurePreserving.ae (TauCeti.W1p.value_restrictL_ae (le_top : H ≤ ⊤) u)
  filter_upwards [
    TauCeti.W1p.value_restrictL_ae (le_top : H ≤ ⊤)
      (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) u),
    ae_restrict_of_ae_restrict_of_subset (subset_univ (H : Set Euclid3))
      (TauCeti.W1p.value_differenceQuotient_ae le_rfl τ t (mapsTo_univ _ _) u),
    TauCeti.W1p.value_differenceQuotient_ae le_rfl τ t (hH t)
      (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) u),
    TauCeti.W1p.value_restrictL_ae (le_top : H ≤ ⊤) u,
    hshift_ae] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

lemma memLp_energyIntegrand_of_elliptic_lipschitz {H : Opens Euclid3}
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : TauCeti.PDE.UniformlyEllipticOn (H : Set Euclid3) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) H) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      ((volume : Measure Euclid3).restrict H) := by
  let _ : PseudoMetrizableSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  have hmeas : AEStronglyMeasurable a ((volume : Measure Euclid3).restrict H) :=
    (TauCeti.PDE.continuousOn_of_continuousOn_matrixBilinearForm
      hK.continuousOn).aestronglyMeasurable H.isOpen.measurableSet
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
    ha.upper_nonneg hmeas aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx ↦ ha.upper_bound hx) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma mul_norm_gradient_sq_le_energyFormH1_halfSpace {H : Opens Euclid3}
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : TauCeti.PDE.UniformlyEllipticOn (H : Set Euclid3) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) H)
    (w : TauCeti.W1p (volume : Measure Euclid3) H 2) :
    lam * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 a 0 0 w w := by
  let _ : PseudoMetrizableSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  have hmeas : AEStronglyMeasurable a ((volume : Measure Euclid3).restrict H) :=
    (TauCeti.PDE.continuousOn_of_continuousOn_matrixBilinearForm
      hK.continuousOn).aestronglyMeasurable H.isOpen.measurableSet
  exact ha.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0)
    hmeas aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) w

end HalfSpaceDifferenceQuotients

section GlobalFlatInterfaceShift

private lemma exists_halfSpace_div_rhs {H : Opens Euclid3}
    (g : Lp ℝ 2 ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (F : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) H 2) :
    ∃ gH : Lp ℝ 2 ((volume : Measure Euclid3).restrict H),
      ‖gH‖ ≤ ‖g‖ + ∑ k : Fin 3, ‖F k‖ ∧
      ∀ φ : 𝓓(H, ℝ),
        (∫ y in (H : Set Euclid3), g y * φ y) +
          (∑ k : Fin 3, ∫ y in (H : Set Euclid3),
            ⟪EuclideanSpace.single k 1,
              TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume H 2 φ) y⟫_ℝ *
              TauCeti.W1p.value (F k) y) =
          ∫ y in (H : Set Euclid3), gH y * φ y := by
  have hle_m : (volume : Measure Euclid3).restrict (H : Set Euclid3) ≤
      (volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hgH_lp : MemLp g 2 ((volume : Measure Euclid3).restrict H) :=
    (Lp.memLp g).mono_measure hle_m
  let g_res : Lp ℝ 2 ((volume : Measure Euclid3).restrict H) := hgH_lp.toLp g
  have hg_res_norm : ‖g_res‖ ≤ ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgH_lp.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_measure _ hle_m)
  let dF : Fin 3 → Lp ℝ 2 ((volume : Measure Euclid3).restrict H) := fun k ↦
    (innerSL ℝ (EuclideanSpace.single k 1)).compLp (TauCeti.W1p.gradient (F k))
  have hdF_norm : ∀ k : Fin 3, ‖dF k‖ ≤ ‖F k‖ := fun k ↦ by
    have hek : ‖(EuclideanSpace.single k 1 : Euclid3)‖ = 1 := by simp [PiLp.norm_single]
    calc ‖dF k‖
        ≤ ‖innerSL ℝ (EuclideanSpace.single k 1)‖ * ‖TauCeti.W1p.gradient (F k)‖ :=
          ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ 1 * ‖TauCeti.W1p.gradient (F k)‖ := by
          gcongr
          rw [innerSL_apply_norm, hek]
      _ = ‖TauCeti.W1p.gradient (F k)‖ := one_mul _
      _ ≤ ‖F k‖ := TauCeti.W1p.norm_gradient_le (F k)
  let gH : Lp ℝ 2 ((volume : Measure Euclid3).restrict H) := g_res - ∑ k : Fin 3, dF k
  have hgH_norm : ‖gH‖ ≤ ‖g‖ + ∑ k : Fin 3, ‖F k‖ := by
    calc ‖gH‖ ≤ ‖g_res‖ + ‖∑ k : Fin 3, dF k‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ∑ k : Fin 3, ‖dF k‖ := add_le_add hg_res_norm (norm_sum_le _ _)
      _ ≤ ‖g‖ + ∑ k : Fin 3, ‖F k‖ :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hdF_norm k)
  refine ⟨gH, hgH_norm, fun φ ↦ ?_⟩
  have hφ_lp : MemLp (φ : Euclid3 → ℝ) 2 ((volume : Measure Euclid3).restrict H) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hterm : ∀ k : Fin 3,
      ∫ y in (H : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume H 2 φ) y⟫_ℝ *
            TauCeti.W1p.value (F k) y =
        -(∫ y in (H : Set Euclid3), dF k y * φ y) := fun k ↦ by
    let ek : Euclid3 := EuclideanSpace.single k 1
    have hwd : TauCeti.HasWeakLineDerivOn (volume : Measure Euclid3) H
        (TauCeti.W1p.value (F k)) (dF k) ek := by
      refine ((TauCeti.W1p.hasWeakFDerivOn (F k)).hasWeakLineDerivOn ek).congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ ek).coeFn_compLp (TauCeti.W1p.gradient (F k))] with y hy
      rw [hy, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    have hibp := hwd.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hL :
        ∫ y in (H : Set Euclid3),
            ⟪ek, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume H 2 φ) y⟫_ℝ *
              TauCeti.W1p.value (F k) y =
          ∫ y, lineDeriv ℝ (φ : Euclid3 → ℝ) y ek • TauCeti.W1p.value (F k) y := by
      have hzero : ∀ y ∉ (H : Set Euclid3),
          lineDeriv ℝ (φ : Euclid3 → ℝ) y ek • TauCeti.W1p.value (F k) y = 0 :=
        fun y hy ↦ by
          have hnot : y ∉ tsupport (φ : Euclid3 → ℝ) := fun h ↦ hy (φ.tsupport_subset h)
          have hloc : (φ : Euclid3 → ℝ) =ᶠ[𝓝 y] (0 : Euclid3 → ℝ) :=
            notMem_tsupport_iff_eventuallyEq.mp hnot
          have hfd : fderiv ℝ (φ : Euclid3 → ℝ) y = 0 := by
            rw [hloc.fderiv_eq]
            exact fderiv_const_apply 0
          rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hfd,
            zero_apply, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with y hy
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hy,
        (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv,
        real_inner_comm, inner_gradient_left, smul_eq_mul]
    have hR :
        ∫ y, (φ : Euclid3 → ℝ) y • dF k y =
          ∫ y in (H : Set Euclid3), dF k y * φ y := by
      have hzero : ∀ y ∉ (H : Set Euclid3), (φ : Euclid3 → ℝ) y • dF k y = 0 :=
        fun y hy ↦ by
        have hnot : y ∉ tsupport (φ : Euclid3 → ℝ) := fun h ↦ hy (φ.tsupport_subset h)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [hL, hibp, hR]
  have hsum_int :
      (∑ k : Fin 3, ∫ y in (H : Set Euclid3), dF k y * φ y) =
        ∫ y in (H : Set Euclid3), (∑ k : Fin 3, dF k) y * φ y := by
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun y ↦ dF k y * φ y) ((volume : Measure Euclid3).restrict H) := fun k _ ↦
      (Lp.memLp (dF k)).integrable_mul hφ_lp
    rw [← integral_finsetSum Finset.univ hint_k]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ dF] with y hy
    rw [hy, Finset.sum_mul]
  have hg_int :
      ∫ y in (H : Set Euclid3), g y * φ y =
        ∫ y in (H : Set Euclid3), g_res y * φ y := by
    refine integral_congr_ae ?_
    filter_upwards [hgH_lp.coeFn_toLp] with y hy
    rw [hy]
  have hgH_int :
      ∫ y in (H : Set Euclid3), gH y * φ y =
        (∫ y in (H : Set Euclid3), g_res y * φ y) -
          ∫ y in (H : Set Euclid3), (∑ k : Fin 3, dF k) y * φ y := by
    have h1 : Integrable (fun y ↦ g_res y * φ y) ((volume : Measure Euclid3).restrict H) :=
      (Lp.memLp g_res).integrable_mul hφ_lp
    have h2 : Integrable (fun y ↦ (∑ k : Fin 3, dF k) y * φ y)
        ((volume : Measure Euclid3).restrict H) :=
      (Lp.memLp (∑ k : Fin 3, dF k)).integrable_mul hφ_lp
    rw [← integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g_res (∑ k : Fin 3, dF k)] with y hy
    simp only [gH, Pi.sub_apply] at hy ⊢
    rw [hy, sub_mul]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, hsum_int, hg_int, hgH_int]
  ring

private lemma abs_sum_div_term_dq_le {H : Opens Euclid3} {τ : Euclid3}
    (hH : ∀ s : ℝ, MapsTo (· + s • τ) H H) (t : ℝ)
    (w : TauCeti.W1p (volume : Measure Euclid3) H 2)
    (F : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) H 2)
    {M_grad : ℝ} (hgrad : ‖TauCeti.W1p.gradient w‖ ≤ M_grad)
    (hdqF : ∀ k : Fin 3,
      ‖TauCeti.W1p.value (TauCeti.W1p.differenceQuotient le_rfl τ t (hH t) (F k))‖ ≤
        ‖τ‖ * ‖TauCeti.W1p.gradient (F k)‖) :
    |∑ k : Fin 3, ∫ y in (H : Set Euclid3),
        ⟪EuclideanSpace.single k 1,
          TauCeti.W1p.gradient
            (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t)) w) y⟫_ℝ *
          TauCeti.W1p.value (F k) y| ≤
      (∑ k : Fin 3, ‖F k‖) * ‖τ‖ * M_grad := by
  have hM_nn : 0 ≤ M_grad := (norm_nonneg _).trans hgrad
  calc |∑ k : Fin 3, ∫ y in (H : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient
              (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t)) w) y⟫_ℝ *
            TauCeti.W1p.value (F k) y|
      ≤ ∑ k : Fin 3, |∫ y in (H : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient
              (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t)) w) y⟫_ℝ *
            TauCeti.W1p.value (F k) y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 3, ‖F k‖ * ‖τ‖ * M_grad := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [setIntegral_differenceQuotient_neg_mul_eq_neg hH t w (F k) k, abs_neg]
        let g_k : Lp ℝ 2 ((volume : Measure Euclid3).restrict H) :=
          (innerSL ℝ (EuclideanSpace.single k 1)).compLp (TauCeti.W1p.gradient w)
        let q_k := TauCeti.W1p.differenceQuotient le_rfl τ t (hH t) (F k)
        have heq :
            ∫ y in (H : Set Euclid3),
                ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient w y⟫_ℝ *
                  TauCeti.W1p.value q_k y =
              ∫ y in (H : Set Euclid3), g_k y * TauCeti.W1p.value q_k y := by
          refine integral_congr_ae ?_
          filter_upwards [(innerSL ℝ (EuclideanSpace.single k 1)).coeFn_compLp
            (TauCeti.W1p.gradient w)] with y hy
          rw [hy, innerSL_apply_apply]
        rw [heq]
        have hcs : |∫ y in (H : Set Euclid3), g_k y * TauCeti.W1p.value q_k y| ≤
            ‖g_k‖ * ‖TauCeti.W1p.value q_k‖ := by
          have hin : ∫ y in (H : Set Euclid3), g_k y * TauCeti.W1p.value q_k y =
              ⟪TauCeti.W1p.value q_k, g_k⟫_ℝ := by
            rw [L2.inner_def]
            rfl
          rw [hin, mul_comm]
          exact abs_real_inner_le_norm (TauCeti.W1p.value q_k) g_k
        have hgk_le : ‖g_k‖ ≤ M_grad := by
          have hek : ‖(EuclideanSpace.single k 1 : Euclid3)‖ = 1 := by simp [PiLp.norm_single]
          calc ‖g_k‖
              ≤ ‖innerSL ℝ (EuclideanSpace.single k 1)‖ * ‖TauCeti.W1p.gradient w‖ :=
                ContinuousLinearMap.norm_compLp_le _ _
            _ ≤ 1 * M_grad := by
                gcongr
                rw [innerSL_apply_norm, hek]
            _ = M_grad := one_mul _
        have hqk_le : ‖TauCeti.W1p.value q_k‖ ≤ ‖τ‖ * ‖F k‖ :=
          (hdqF k).trans
            (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le (F k)) (norm_nonneg τ))
        calc |∫ y in (H : Set Euclid3), g_k y * TauCeti.W1p.value q_k y|
            ≤ ‖g_k‖ * ‖TauCeti.W1p.value q_k‖ := hcs
          _ ≤ M_grad * (‖τ‖ * ‖F k‖) :=
              mul_le_mul hgk_le hqk_le (norm_nonneg _) hM_nn
          _ = ‖F k‖ * ‖τ‖ * M_grad := by ring
    _ = (∑ k : Fin 3, ‖F k‖) * ‖τ‖ * M_grad := by simp_rw [← Finset.sum_mul]

private lemma abs_energyFormH1_restrictL_dq_add_le {H : Opens Euclid3} {τ : Euclid3}
    (hH : ∀ s : ℝ, MapsTo (· + s • τ) H H)
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ≥0}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      ((volume : Measure Euclid3).restrict H))
    (hK : LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) H)
    (t : ℝ) (U : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    |TauCeti.PDE.energyFormH1 a 0 0
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤)
          (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U))
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤)
          (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U)) +
      TauCeti.PDE.energyFormH1 a 0 0
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U)
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤)
          (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (mapsTo_univ _ _)
            (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U)))| ≤
      (K : ℝ) * ‖τ‖ * ‖U‖ *
        ‖TauCeti.W1p.gradient
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤)
            (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U))‖ := by
  let w := TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U
  let v := TauCeti.W1p.differenceQuotient le_rfl τ (-t) (mapsTo_univ _ _) w
  have hRw : TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w =
      TauCeti.W1p.differenceQuotient le_rfl τ t (hH t)
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U) :=
    restrictL_differenceQuotient_eq hH t U
  have hRv : TauCeti.W1p.restrictL (le_top : H ≤ ⊤) v =
      TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t))
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w) :=
    restrictL_differenceQuotient_eq hH (-t) w
  have h1 := TauCeti.PDE.abs_energyFormH1_differenceQuotient_add_le hH hcoeff hK t
    (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U)
    (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w)
  have heq :
      TauCeti.PDE.energyFormH1 a 0 0
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w)
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w) +
        TauCeti.PDE.energyFormH1 a 0 0
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) v) =
      TauCeti.PDE.energyFormH1 a 0 0
          (TauCeti.W1p.differenceQuotient le_rfl τ t (hH t)
            (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U))
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w) +
        TauCeti.PDE.energyFormH1 a 0 0
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U)
          (TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hH (-t))
            (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w)) := by
    congr 1
    · exact congrArg (fun x ↦ TauCeti.PDE.energyFormH1 a 0 0 x _) hRw
    · exact congrArg (fun x ↦ TauCeti.PDE.energyFormH1 a 0 0 _ x) hRv
  have hgrad_U :
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U)‖ ≤ ‖U‖ :=
    (TauCeti.W1p.norm_gradient_le _).trans (TauCeti.W1p.norm_restrictL_le _ U)
  calc |TauCeti.PDE.energyFormH1 a 0 0
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w)
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w) +
        TauCeti.PDE.energyFormH1 a 0 0
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) v)|
      ≤ (K : ℝ) * ‖τ‖ *
          ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U)‖ *
          ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w)‖ := heq ▸ h1
    _ ≤ (K : ℝ) * ‖τ‖ * ‖U‖ *
          ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w)‖ := by gcongr

private lemma tangential_dq_bound_global
    {aP aM : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {KP KM : ℝ≥0}
    (haP : TauCeti.PDE.UniformlyEllipticOn (nsUpperHalf3 : Set Euclid3) aP lam Lam)
    (haM : TauCeti.PDE.UniformlyEllipticOn (nsLowerHalf3 : Set Euclid3) aM lam Lam)
    (hKP : LipschitzOnWith KP
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (aP x)) nsUpperHalf3)
    (hKM : LipschitzOnWith KM
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (aM x)) nsLowerHalf3)
    (g : Lp ℝ 2 ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (FP : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (FM : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2)
    (U : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (hU : ∀ v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
      TauCeti.PDE.energyFormH1 aP 0 0
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) +
        TauCeti.PDE.energyFormH1 aM 0 0
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) =
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) +
        (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (FP k) y) +
        (∑ k : Fin 3, ∫ y in (nsLowerHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (FM k) y))
    {τ : Euclid3} (hτ : ⟪τ, e2V⟫_ℝ = 0) (t : ℝ) :
    ‖TauCeti.W1p.gradient
        (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U)‖ ≤
      ((‖g‖ + ((KP : ℝ) + (KM : ℝ)) * ‖U‖ +
        (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)) / lam) * ‖τ‖ := by
  have hlam : 0 < lam := haP.pos
  have hcoeffP := memLp_energyIntegrand_of_elliptic_lipschitz haP hKP
  have hcoeffM := memLp_energyIntegrand_of_elliptic_lipschitz haM hKM
  let hHP := mapsTo_add_smul_upperHalfSpace3 hτ
  let hHM := mapsTo_add_smul_lowerHalfSpace3 hτ
  let w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U
  let v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    TauCeti.W1p.differenceQuotient le_rfl τ (-t) (mapsTo_univ _ _) w
  have hRPv : TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v =
      TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hHP (-t))
        (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w) :=
    restrictL_differenceQuotient_eq hHP (-t) w
  have hRMv : TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v =
      TauCeti.W1p.differenceQuotient le_rfl τ (-t) (hHM (-t))
        (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w) :=
    restrictL_differenceQuotient_eq hHM (-t) w
  have hlow : lam * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 aP 0 0
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w)
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w) +
        TauCeti.PDE.energyFormH1 aM 0 0
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w)
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w) := by
    rw [norm_gradient_sq_eq_upper_add_lower w, mul_add]
    exact add_le_add (mul_norm_gradient_sq_le_energyFormH1_halfSpace haP hKP _)
      (mul_norm_gradient_sq_le_energyFormH1_halfSpace haM hKM _)
  have hgrad_wP :
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w)‖ ≤
        ‖TauCeti.W1p.gradient w‖ := by
    have hsq := norm_gradient_sq_eq_upper_add_lower w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      have := sq_nonneg
        ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w)‖
      linarith)
  have hgrad_wM :
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w)‖ ≤
        ‖TauCeti.W1p.gradient w‖ := by
    have hsq := norm_gradient_sq_eq_upper_add_lower w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      have := sq_nonneg
        ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w)‖
      linarith)
  have hcommP :
      TauCeti.PDE.energyFormH1 aP 0 0
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w)
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w) +
        TauCeti.PDE.energyFormH1 aP 0 0
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) ≤
      (KP : ℝ) * ‖τ‖ * ‖U‖ * ‖TauCeti.W1p.gradient w‖ :=
    (le_abs_self _).trans
      ((abs_energyFormH1_restrictL_dq_add_le hHP hcoeffP hKP t U).trans (by gcongr))
  have hcommM :
      TauCeti.PDE.energyFormH1 aM 0 0
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w)
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w) +
        TauCeti.PDE.energyFormH1 aM 0 0
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) ≤
      (KM : ℝ) * ‖τ‖ * ‖U‖ * ‖TauCeti.W1p.gradient w‖ :=
    (le_abs_self _).trans
      ((abs_energyFormH1_restrictL_dq_add_le hHM hcoeffM hKM t U).trans (by gcongr))
  have hg_bd :
      |∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y| ≤
        ‖g‖ * ‖τ‖ * ‖TauCeti.W1p.gradient w‖ := by
    have hcs : |∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y| ≤
        ‖g‖ * ‖TauCeti.W1p.value v‖ := by
      have hin : ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y =
          ⟪TauCeti.W1p.value v, g⟫_ℝ := by
        rw [L2.inner_def]
        rfl
      rw [hin, mul_comm]
      exact abs_real_inner_le_norm (TauCeti.W1p.value v) g
    have hv_bd : ‖TauCeti.W1p.value v‖ ≤ ‖τ‖ * ‖TauCeti.W1p.gradient w‖ :=
      TauCeti.W1p.norm_value_differenceQuotient_le (mu := volume)
        ENNReal.ofNat_ne_top τ (-t) w
    calc |∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y|
        ≤ ‖g‖ * ‖TauCeti.W1p.value v‖ := hcs
      _ ≤ ‖g‖ * (‖τ‖ * ‖TauCeti.W1p.gradient w‖) :=
          mul_le_mul_of_nonneg_left hv_bd (norm_nonneg g)
      _ = ‖g‖ * ‖τ‖ * ‖TauCeti.W1p.gradient w‖ := by ring
  have hFP_bd :
      |∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (FP k) y| ≤
        (∑ k : Fin 3, ‖FP k‖) * ‖τ‖ * ‖TauCeti.W1p.gradient w‖ := by
    rw [hRPv]
    exact abs_sum_div_term_dq_le hHP t
      (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) w) FP hgrad_wP
      (fun k ↦ norm_value_differenceQuotient_upperHalfSpace3_le hτ (FP k) t)
  have hFM_bd :
      |∑ k : Fin 3, ∫ y in (nsLowerHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (FM k) y| ≤
        (∑ k : Fin 3, ‖FM k‖) * ‖τ‖ * ‖TauCeti.W1p.gradient w‖ := by
    rw [hRMv]
    exact abs_sum_div_term_dq_le hHM t
      (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w) FM hgrad_wM
      (fun k ↦ norm_value_differenceQuotient_lowerHalfSpace3_le hτ (FM k) t)
  have hneg_sol :
      -(TauCeti.PDE.energyFormH1 aP 0 0
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) +
        TauCeti.PDE.energyFormH1 aM 0 0
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v)) ≤
      (‖g‖ + (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)) * ‖τ‖ *
        ‖TauCeti.W1p.gradient w‖ := by
    rw [hU v]
    have h1 := neg_le_abs
      (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y)
    have h2 := neg_le_abs (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
      ⟪EuclideanSpace.single k 1,
        TauCeti.W1p.gradient
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) y⟫_ℝ *
        TauCeti.W1p.value (FP k) y)
    have h3 := neg_le_abs (∑ k : Fin 3, ∫ y in (nsLowerHalf3 : Set Euclid3),
      ⟪EuclideanSpace.single k 1,
        TauCeti.W1p.gradient
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) y⟫_ℝ *
        TauCeti.W1p.value (FM k) y)
    linarith only [h1, h2, h3, hg_bd, hFP_bd, hFM_bd]
  let B_tan : ℝ :=
    (‖g‖ + ((KP : ℝ) + (KM : ℝ)) * ‖U‖ +
      (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)) / lam
  have hB_nn : 0 ≤ B_tan := by
    have hs1 : 0 ≤ ∑ k : Fin 3, ‖FP k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hs2 : 0 ≤ ∑ k : Fin 3, ‖FM k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hK_nn : 0 ≤ ((KP : ℝ) + (KM : ℝ)) * ‖U‖ := by positivity
    exact div_nonneg (by linarith only [norm_nonneg g, hs1, hs2, hK_nn]) hlam.le
  have hquad : lam * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤
      (lam * (B_tan * ‖τ‖)) * ‖TauCeti.W1p.gradient w‖ := by
    have hB_mul : lam * (B_tan * ‖τ‖) =
        (‖g‖ + ((KP : ℝ) + (KM : ℝ)) * ‖U‖ +
          (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)) * ‖τ‖ := by
      simp only [B_tan]
      field_simp [hlam.ne']
    rw [hB_mul]
    linarith only [hlow, hcommP, hcommM, hneg_sol]
  rcases eq_or_lt_of_le (norm_nonneg (TauCeti.W1p.gradient w)) with hw0 | hwpos
  · rw [← hw0]; exact mul_nonneg hB_nn (norm_nonneg τ)
  · have hquad' : (lam * ‖TauCeti.W1p.gradient w‖) * ‖TauCeti.W1p.gradient w‖ ≤
        (lam * (B_tan * ‖τ‖)) * ‖TauCeti.W1p.gradient w‖ := by
      rw [mul_assoc, ← sq]
      exact hquad
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hquad' hwpos) hlam

private lemma tangential_weakLineDeriv_of_dq_bound {H : Opens Euclid3}
    (hH_inv : ∀ τ : Euclid3, ⟪τ, e2V⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H)
    (U : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    {B_tan : ℝ} (hB_nn : 0 ≤ B_tan)
    (hdq : ∀ τ : Euclid3, ⟪τ, e2V⟫_ℝ = 0 → ∀ t : ℝ,
      ‖TauCeti.W1p.gradient
          (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U)‖ ≤
        B_tan * ‖τ‖)
    (y τ : Euclid3) (hτ : ⟪τ, e2V⟫_ℝ = 0) :
    ∃ G : Lp ℝ 2 ((volume : Measure Euclid3).restrict H),
      TauCeti.HasWeakLineDerivOn volume H
        (fun x ↦ ⟪TauCeti.W1p.gradient
          (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U) x, y⟫_ℝ) G τ ∧
      ‖G‖ ≤ B_tan * ‖y‖ * ‖τ‖ := by
  let UH := TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U
  have hmem_in : MemLp (fun x ↦ ⟪TauCeti.W1p.gradient UH x, y⟫_ℝ) 2
      ((volume : Measure Euclid3).restrict H) :=
    ((innerSL ℝ y).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient UH))).ae_eq
      (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hloc : LocallyIntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient UH x, y⟫_ℝ) H volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (MemLp.locallyIntegrable hmem_in (by norm_num))
  obtain ⟨G, hGn, hGwd⟩ :=
    TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      hloc τ (by positivity : 0 ≤ B_tan * ‖y‖ * ‖τ‖) fun K hKH _ ↦ by
    refine Filter.Eventually.frequently (Eventually.of_forall fun t ↦ ?_)
    let w := TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U
    have hRw : TauCeti.W1p.restrictL (le_top : H ≤ ⊤) w =
        TauCeti.W1p.differenceQuotient le_rfl τ t (hH_inv τ hτ t) UH :=
      restrictL_differenceQuotient_eq (hH_inv τ hτ) t U
    have hcongr :
        (fun x ↦ t⁻¹ * (⟪TauCeti.W1p.gradient UH (x + t • τ), y⟫_ℝ -
            ⟪TauCeti.W1p.gradient UH x, y⟫_ℝ)) =ᵐ[volume.restrict K]
          fun x ↦ ⟪TauCeti.W1p.gradient w x, y⟫_ℝ := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hKH
        (TauCeti.W1p.gradient_differenceQuotient_ae le_rfl τ t (hH_inv τ hτ t) UH)
      have h2 := ae_restrict_of_ae_restrict_of_subset hKH
        (TauCeti.W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) w)
      filter_upwards [h1, h2] with x hx1 hx2
      rw [← hx2, hRw, hx1, real_inner_smul_left, inner_sub_left]
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪TauCeti.W1p.gradient w x, y⟫_ℝ)
        (volume.restrict K) :=
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).mono_measure
        (Measure.restrict_mono (subset_univ K) le_rfl)).inner aestronglyMeasurable_const
    calc eLpNorm (fun x ↦ t⁻¹ * (⟪TauCeti.W1p.gradient UH (x + t • τ), y⟫_ℝ -
            ⟪TauCeti.W1p.gradient UH x, y⟫_ℝ)) 2 (volume.restrict K)
        = eLpNorm (fun x ↦ ⟪TauCeti.W1p.gradient w x, y⟫_ℝ) 2 (volume.restrict K) :=
          eLpNorm_congr_ae hcongr
      _ ≤ eLpNorm (‖y‖ • (TauCeti.W1p.gradient w : Euclid3 → Euclid3)) 2
            (volume.restrict K) := by
          refine eLpNorm_mono_ae hmeas (Eventually.of_forall fun x ↦ ?_)
          change ‖⟪TauCeti.W1p.gradient w x, y⟫_ℝ‖ ≤
            ‖‖y‖ • TauCeti.W1p.gradient w x‖
          rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y),
            mul_comm]
          exact abs_real_inner_le_norm _ _
      _ = ENNReal.ofReal ‖y‖ *
            eLpNorm (TauCeti.W1p.gradient w : Euclid3 → Euclid3) 2 (volume.restrict K) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg y)]
      _ ≤ ENNReal.ofReal ‖y‖ * eLpNorm (TauCeti.W1p.gradient w : Euclid3 → Euclid3) 2
            (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
          gcongr
          exact subset_univ K
      _ = ENNReal.ofReal (‖y‖ * ‖TauCeti.W1p.gradient w‖) := by
          rw [Lp.norm_def, ENNReal.ofReal_mul (norm_nonneg y),
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ENNReal.ofReal (B_tan * ‖y‖ * ‖τ‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (hdq τ hτ t) (norm_nonneg y)
          linarith
  exact ⟨G, hGwd, hGn⟩

private lemma restrictL_extendByZeroL_top_self {H₁ : Opens Euclid3}
    (v0 : TauCeti.W1p0 (volume : Measure Euclid3) H₁ 2) :
    TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤)
        (TauCeti.W1p0.extendByZeroL (le_top : H₁ ≤ ⊤) v0 :
          TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) =
      (v0 : TauCeti.W1p (volume : Measure Euclid3) H₁ 2) := by
  let v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : H₁ ≤ ⊤) v0 :
      TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
  have hmem := TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem ℝ H₁.isOpen.measurableSet.nullMeasurableSet
    (subset_univ _) (TauCeti.W1p.value (v0 : TauCeti.W1p volume H₁ 2))
  have hv_ext : TauCeti.W1p.value v =
      TauCeti.extendByZeroLpₗᵢ ℝ volume H₁.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (TauCeti.W1p.value (v0 : TauCeti.W1p volume H₁ 2)) :=
    TauCeti.W1p0.value_extendByZeroL (le_top : H₁ ≤ ⊤) v0
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : H₁ ≤ ⊤) v,
    ae_restrict_of_ae_restrict_of_subset (subset_univ (H₁ : Set Euclid3)) hmem,
    ae_restrict_mem H₁.isOpen.measurableSet] with y h1 h2 hy
  rw [h1, hv_ext]
  exact h2 hy

private lemma restrictL_extendByZeroL_top_disjoint {H₁ H₂ : Opens Euclid3}
    (hdisj : Disjoint (H₁ : Set Euclid3) (H₂ : Set Euclid3))
    (v0 : TauCeti.W1p0 (volume : Measure Euclid3) H₁ 2) :
    TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤)
        (TauCeti.W1p0.extendByZeroL (le_top : H₁ ≤ ⊤) v0 :
          TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) = 0 := by
  let v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : H₁ ≤ ⊤) v0 :
      TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
  have hnot := TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ
    H₁.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
    (TauCeti.W1p.value (v0 : TauCeti.W1p volume H₁ 2))
  have hv_ext : TauCeti.W1p.value v =
      TauCeti.extendByZeroLpₗᵢ ℝ volume H₁.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (TauCeti.W1p.value (v0 : TauCeti.W1p volume H₁ 2)) :=
    TauCeti.W1p0.value_extendByZeroL (le_top : H₁ ≤ ⊤) v0
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure Euclid3) H₂ 2) = 0 :=
    (TauCeti.W1p.valueL_apply (0 : TauCeti.W1p (volume : Measure Euclid3) H₂ 2)).symm.trans
      (map_zero _)
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : H₂ ≤ ⊤) v,
    ae_restrict_of_ae_restrict_of_subset (subset_univ (H₂ : Set Euclid3)) hnot,
    ae_restrict_mem H₂.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 ((volume : Measure Euclid3).restrict H₂)] with y h1 h2 hy2 h0
  rw [h1, hv_ext, hv0, h0, Pi.zero_apply]
  exact h2 (Set.disjoint_right.mp hdisj hy2)

private lemma setIntegral_top_mul_extendByZeroL_ofTestFunctionₗ {H₁ : Opens Euclid3}
    (g : Lp ℝ 2 ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (φ : 𝓓(H₁, ℝ)) :
    ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3),
        g y * TauCeti.W1p.value
          (TauCeti.W1p0.extendByZeroL (le_top : H₁ ≤ ⊤)
            ⟨TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ,
              TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
            TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) y =
      ∫ y in (H₁ : Set Euclid3), g y * φ y := by
  let v0 : TauCeti.W1p0 (volume : Measure Euclid3) H₁ 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : H₁ ≤ ⊤) v0 :
      TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
  have hv_ext : TauCeti.W1p.value v =
      TauCeti.extendByZeroLpₗᵢ ℝ volume H₁.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (TauCeti.W1p.value (v0 : TauCeti.W1p volume H₁ 2)) :=
    TauCeti.W1p0.value_extendByZeroL (le_top : H₁ ≤ ⊤) v0
  have hnot := (ae_restrict_iff' MeasurableSet.univ).1
    (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ H₁.isOpen.measurableSet.nullMeasurableSet
      (subset_univ _) (TauCeti.W1p.value (v0 : TauCeti.W1p volume H₁ 2)))
  have htop : ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y =
      ∫ y, g y * TauCeti.W1p.value v y := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  rw [htop, ← integral_indicator H₁.isOpen.measurableSet]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂volume.restrict (H₁ : Set Euclid3),
      TauCeti.W1p.value v y = φ y := by
    filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : H₁ ≤ ⊤) v,
      TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ] with y hy1 hy2
    rw [← hy1, restrictL_extendByZeroL_top_self v0, TauCeti.W1p.value_ofTestFunctionₗ, hy2]
  filter_upwards [(ae_restrict_iff' H₁.isOpen.measurableSet).1 h1, hnot] with y hy1 hy2
  by_cases hy : y ∈ (H₁ : Set Euclid3)
  · rw [indicator_of_mem hy, hy1 hy]
  · rw [indicator_of_notMem hy, hv_ext, hy2 (mem_univ y) hy, mul_zero]

private lemma energyFormH1_ofTestFunctionₗ_of_global_transmission
    {H₁ H₂ : Opens Euclid3} (hdisj : Disjoint (H₁ : Set Euclid3) (H₂ : Set Euclid3))
    {a₁ a₂ : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (g : Lp ℝ 2 ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (F₁ : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) H₁ 2)
    (F₂ : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) H₂ 2)
    (U : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (hU : ∀ v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
      TauCeti.PDE.energyFormH1 a₁ 0 0
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) v) +
        TauCeti.PDE.energyFormH1 a₂ 0 0
          (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) v) =
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) +
        (∑ k : Fin 3, ∫ y in (H₁ : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (F₁ k) y) +
        (∑ k : Fin 3, ∫ y in (H₂ : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (F₂ k) y))
    {g₁ : Lp ℝ 2 ((volume : Measure Euclid3).restrict H₁)}
    (hg₁ : ∀ φ : 𝓓(H₁, ℝ),
      (∫ y in (H₁ : Set Euclid3), g y * φ y) +
        (∑ k : Fin 3, ∫ y in (H₁ : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ) y⟫_ℝ *
            TauCeti.W1p.value (F₁ k) y) =
        ∫ y in (H₁ : Set Euclid3), g₁ y * φ y)
    (φ : 𝓓(H₁, ℝ)) :
    TauCeti.PDE.energyFormH1 a₁ 0 0
        (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) U)
        (TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ) =
      ∫ y in (H₁ : Set Euclid3), g₁ y * φ y := by
  let v0 : TauCeti.W1p0 (volume : Measure Euclid3) H₁ 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : H₁ ≤ ⊤) v0 :
      TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
  have hRv₁ : TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) v =
      TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ :=
    restrictL_extendByZeroL_top_self v0
  have hRv₂ : TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) v = 0 :=
    restrictL_extendByZeroL_top_disjoint hdisj v0
  have hv_top :
      ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y =
        ∫ y in (H₁ : Set Euclid3), g y * φ y :=
    setIntegral_top_mul_extendByZeroL_ofTestFunctionₗ g φ
  have hE1 :
      TauCeti.PDE.energyFormH1 a₁ 0 0
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) v) =
        TauCeti.PDE.energyFormH1 a₁ 0 0
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) U)
          (TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ) :=
    congrArg (TauCeti.PDE.energyFormH1 a₁ 0 0
      (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) U)) hRv₁
  have hE2 :
      TauCeti.PDE.energyFormH1 a₂ 0 0
          (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) v) = 0 :=
    (congrArg (TauCeti.PDE.energyFormH1 a₂ 0 0
        (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) U)) hRv₂).trans
      (TauCeti.PDE.energyFormH1_zero_right _ _ _ _)
  have hS1 :
      (∑ k : Fin 3, ∫ y in (H₁ : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (F₁ k) y) =
        ∑ k : Fin 3, ∫ y in (H₁ : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ) y⟫_ℝ *
            TauCeti.W1p.value (F₁ k) y :=
    congrArg (fun w ↦ ∑ k : Fin 3, ∫ y in (H₁ : Set Euclid3),
      ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient w y⟫_ℝ *
        TauCeti.W1p.value (F₁ k) y) hRv₁
  have hS2 :
      (∑ k : Fin 3, ∫ y in (H₂ : Set Euclid3),
          ⟪EuclideanSpace.single k 1,
            TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (F₂ k) y) = 0 := by
    have hEq := congrArg (fun w ↦ ∑ k : Fin 3, ∫ y in (H₂ : Set Euclid3),
      ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient w y⟫_ℝ *
        TauCeti.W1p.value (F₂ k) y) hRv₂
    refine hEq.trans (Finset.sum_eq_zero fun k _ ↦ integral_eq_zero_of_ae ?_)
    filter_upwards [Lp.coeFn_zero Euclid3 2 (volume.restrict (H₂ : Set Euclid3))] with y hy
    simp only [Pi.zero_apply, ← TauCeti.W1p.gradientL_apply, map_zero, hy,
      inner_zero_right, zero_mul]
  calc TauCeti.PDE.energyFormH1 a₁ 0 0
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) U)
          (TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ)
      = TauCeti.PDE.energyFormH1 a₁ 0 0
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) v) +
        TauCeti.PDE.energyFormH1 a₂ 0 0
          (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) v) := by
        linarith only [hE1, hE2]
    _ = (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) +
          (∑ k : Fin 3, ∫ y in (H₁ : Set Euclid3),
            ⟪EuclideanSpace.single k 1,
              TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H₁ ≤ ⊤) v) y⟫_ℝ *
              TauCeti.W1p.value (F₁ k) y) +
          (∑ k : Fin 3, ∫ y in (H₂ : Set Euclid3),
            ⟪EuclideanSpace.single k 1,
              TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H₂ ≤ ⊤) v) y⟫_ℝ *
              TauCeti.W1p.value (F₂ k) y) := hU v
    _ = (∫ y in (H₁ : Set Euclid3), g y * φ y) +
          (∑ k : Fin 3, ∫ y in (H₁ : Set Euclid3),
            ⟪EuclideanSpace.single k 1,
              TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume H₁ 2 φ) y⟫_ℝ *
              TauCeti.W1p.value (F₁ k) y) := by
        linarith only [hv_top, hS1, hS2]
    _ = ∫ y in (H₁ : Set Euclid3), g₁ y * φ y := hg₁ φ

/-- **Global flat-interface piecewise-$H^2$ elliptic shift.** For uniformly elliptic,
Lipschitz coefficient fields `aP` on `nsUpperHalf3` and `aM` on `nsLowerHalf3`, there
exists `C ≥ 0` independent of `(g, FP, FM, U)` such that every weak transmission solution
`U ∈ H¹(ℝ³)` of
$$E_+(U, v) + E_-(U, v) = \int_{\mathbb{R}^3} g v + \sum_k \int_{\mathbb{R}^3_+}
  \partial_k v\,F_{+,k} + \sum_k \int_{\mathbb{R}^3_-} \partial_k v\,F_{-,k}$$
admits `WP ∈ W^{2,2}(ℝ³_+)` and `WM ∈ W^{2,2}(ℝ³_-)` restricting `U` with
`‖WP‖ + ‖WM‖ ≤ C * (‖g‖ + ‖U‖ + ∑ k, ‖FP k‖ + ∑ k, ‖FM k‖)`. -/
theorem exists_flatInterface_global_wkp_two_shift
    {aP aM : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {KP KM : ℝ≥0}
    (haP : TauCeti.PDE.UniformlyEllipticOn (nsUpperHalf3 : Set Euclid3) aP lam Lam)
    (haM : TauCeti.PDE.UniformlyEllipticOn (nsLowerHalf3 : Set Euclid3) aM lam Lam)
    (hKP : LipschitzOnWith KP
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (aP x)) nsUpperHalf3)
    (hKM : LipschitzOnWith KM
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (aM x)) nsLowerHalf3) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : Lp ℝ 2 ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
        (FP : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
        (FM : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2)
        (U : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2),
        (∀ v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
          TauCeti.PDE.energyFormH1 aP 0 0
              (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U)
              (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) +
            TauCeti.PDE.energyFormH1 aM 0 0
              (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U)
              (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) =
            (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) +
            (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
              ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
                  (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) y⟫_ℝ *
                TauCeti.W1p.value (FP k) y) +
            (∑ k : Fin 3, ∫ y in (nsLowerHalf3 : Set Euclid3),
              ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
                  (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) y⟫_ℝ *
                TauCeti.W1p.value (FM k) y)) →
        ∃ (WP : TauCeti.Wkp (volume : Measure Euclid3) nsUpperHalf3 2 2)
          (WM : TauCeti.Wkp (volume : Measure Euclid3) nsLowerHalf3 2 2),
          TauCeti.Wkp.lowerOrder 1 WP =
            TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U ∧
          TauCeti.Wkp.lowerOrder 1 WM =
            TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U ∧
          ‖WP‖ + ‖WM‖ ≤
            C * (‖g‖ + ‖U‖ +
              (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)) := by
  have hlam : 0 < lam := haP.pos
  have he2_ne : e2V ≠ 0 := by
    intro h
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp at h2
  choose CP hCP hassemP using exists_wkp_two_of_tangential_bounds he2_ne haP hKP
  choose CM hCM hassemM using exists_wkp_two_of_tangential_bounds he2_ne haM hKM
  let K_tot : ℝ := 1 + ((KP : ℝ) + (KM : ℝ) + 1) / lam
  let C_tot : ℝ := (CP + CM) * K_tot
  refine ⟨C_tot, by positivity, fun g FP FM U hU ↦ ?_⟩
  let M_data : ℝ := ‖g‖ + ‖U‖ + (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)
  let B_tan : ℝ :=
    (‖g‖ + ((KP : ℝ) + (KM : ℝ)) * ‖U‖ +
      (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)) / lam
  have hB_nn : 0 ≤ B_tan := by
    have hs1 : 0 ≤ ∑ k : Fin 3, ‖FP k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hs2 : 0 ≤ ∑ k : Fin 3, ‖FM k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hK_nn : 0 ≤ ((KP : ℝ) + (KM : ℝ)) * ‖U‖ := by positivity
    exact div_nonneg (by linarith [norm_nonneg g]) hlam.le
  have hdq : ∀ τ : Euclid3, ⟪τ, e2V⟫_ℝ = 0 → ∀ t : ℝ,
      ‖TauCeti.W1p.gradient
          (TauCeti.W1p.differenceQuotient le_rfl τ t (mapsTo_univ _ _) U)‖ ≤
        B_tan * ‖τ‖ := fun τ hτ t ↦
    tangential_dq_bound_global haP haM hKP hKM g FP FM U hU hτ t
  obtain ⟨gP, hgP_norm, hgP_eq⟩ := exists_halfSpace_div_rhs g FP
  obtain ⟨gM, hgM_norm, hgM_eq⟩ := exists_halfSpace_div_rhs g FM
  have hdisj : Disjoint (nsUpperHalf3 : Set Euclid3) (nsLowerHalf3 : Set Euclid3) :=
    Set.disjoint_left.2 fun y h1 h2 ↦
      lt_asymm (mem_uHalfSpace3_ns.mp h1) (mem_lHalfSpace3_ns.mp h2)
  have hU_swap : ∀ v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
      TauCeti.PDE.energyFormH1 aM 0 0
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) +
        TauCeti.PDE.energyFormH1 aP 0 0
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) =
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) +
        (∑ k : Fin 3, ∫ y in (nsLowerHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (FM k) y) +
        (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (FP k) y) := fun v ↦ by
    have := hU v
    linarith
  choose WP hWP_lo hWP_norm using
    hassemP gP (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U) B_tan hB_nn
      (fun φ ↦ energyFormH1_ofTestFunctionₗ_of_global_transmission
        hdisj g FP FM U hU hgP_eq φ)
      (fun y τ hτ ↦ tangential_weakLineDeriv_of_dq_bound
        (fun τ hτ ↦ mapsTo_add_smul_upperHalfSpace3 hτ) U hB_nn hdq y τ hτ)
  choose WM hWM_lo hWM_norm using
    hassemM gM (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U) B_tan hB_nn
      (fun φ ↦ energyFormH1_ofTestFunctionₗ_of_global_transmission
        hdisj.symm g FM FP U hU_swap hgM_eq φ)
      (fun y τ hτ ↦ tangential_weakLineDeriv_of_dq_bound
        (fun τ hτ ↦ mapsTo_add_smul_lowerHalfSpace3 hτ) U hB_nn hdq y τ hτ)
  have hB_le : B_tan ≤ (((KP : ℝ) + (KM : ℝ) + 1) / lam) * M_data := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    have hs1 : 0 ≤ ∑ k : Fin 3, ‖FP k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hs2 : 0 ≤ ∑ k : Fin 3, ‖FM k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hK_nn : 0 ≤ (KP : ℝ) + (KM : ℝ) := by positivity
    nlinarith [norm_nonneg g, norm_nonneg U]
  have hRUP_le :
      ‖TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U‖ ≤ ‖U‖ :=
    TauCeti.W1p.norm_restrictL_le _ U
  have hRUM_le :
      ‖TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U‖ ≤ ‖U‖ :=
    TauCeti.W1p.norm_restrictL_le _ U
  have hSP : ‖gP‖ + ‖TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U‖ + B_tan ≤
      K_tot * M_data := by
    have hs2 : 0 ≤ ∑ k : Fin 3, ‖FM k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h1 :
        ‖gP‖ + ‖TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U‖ ≤ M_data := by
      linarith
    simp only [K_tot]
    linarith
  have hSM : ‖gM‖ + ‖TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U‖ + B_tan ≤
      K_tot * M_data := by
    have hs1 : 0 ≤ ∑ k : Fin 3, ‖FP k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h1 :
        ‖gM‖ + ‖TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U‖ ≤ M_data := by
      linarith
    simp only [K_tot]
    linarith
  refine ⟨WP, WM, hWP_lo, hWM_lo, ?_⟩
  have h1 := hWP_norm.trans (mul_le_mul_of_nonneg_left hSP hCP)
  have h2 := hWM_norm.trans (mul_le_mul_of_nonneg_left hSM hCM)
  calc ‖WP‖ + ‖WM‖
      ≤ CP * (K_tot * M_data) + CM * (K_tot * M_data) := add_le_add h1 h2
    _ = C_tot * M_data := by simp only [C_tot]; ring

end GlobalFlatInterfaceShift

end MeasureTheory
