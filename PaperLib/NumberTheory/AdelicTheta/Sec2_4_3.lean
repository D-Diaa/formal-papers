/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.ThetaFunction

/-!
# Growth of the `S`-Local Adelic Theta Function as `|g|_{K, S} → 0⁺`

Building on `PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.ThetaFunction` (and its publicly
exported `LocalRing`, `ClassGroup`, `SchwartzBruhat`, `LatticeBound`, and `MellinBounds`
submodules), this module establishes the main growth estimates for the `S`-local adelic theta
function $\Phi_{K, S}(f)$ and its character-twisted averages $\Phi_{K, S, \omega}(f)$ on the
`S`-local idele group $\mathbb{A}_{K, S}^\times$, together with the continuous weighted-tail
operator into $L^1(J_{K, S}, \mu_{K, S})$ and the radial multiplicative
fundamental-theorem-of-calculus inequality (under standard Lean axioms). The companion pure
`S`-unit theta series and sharpness witnesses reside separately in `UnitTheta` and
`UnitThetaAnalysis`.

## Main declarations

- **Weighted tail operator in `L¹(J_{K, S}, μ_{K, S})` and Montel uniformity**:
  `thetaWeightedTail`, `exists_level_integral_Ioi_bound`,
  `integrableOn_sLocalAdelicTheta_Ioi_of_level`, `exists_level_integral_Ioi_ge_bound`,
  `memLp_one_thetaWeightedTail`, `thetaTailL1CLM`, `norm_thetaTailL1CLM_eq`,
  `bddAbove_thetaTailL1CLM_of_isVonNBounded`.
- **Ray decay, Mellin FTC inequality, and compact-orbit bound**:
  `tendsto_rpow_smul_sLocalAdelicTheta_section_zero`,
  `norm_sLocalAdelicTheta_mul_rpow_le_integral_Ioi`,
  `exists_sLocalAdelicTheta_mul_rpow_le_of_compact_orbit`.
- **Main growth bounds as `|g|_{K, S} → 0⁺` and uniformity on bounded families**:
  `sLocalAdelicTheta_mul_rpow_le`, `sLocalAdelicTheta_mul_rpow_isBigO`,
  `sLocalAdelicThetaChar_mul_rpow_le`, `sLocalAdelicThetaChar_mul_rpow_isBigO`,
  `exists_uniform_bound_sLocalAdelicTheta_of_isVonNBounded`,
  `exists_threshold_bound_sLocalAdelicTheta_of_isVonNBounded`,
  `exists_uniform_bound_sLocalAdelicTheta_lt_one_of_isVonNBounded`.
- **Concrete non-vacuity on `ℚ` with `S = ∅`**:
  `rat_empty_sec2_4_3_nonvacuity`.
-/

public section
noncomputable section

open Asymptotics Filter IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NNReal

namespace NumberField.AdelicTheta.Sec243

/-! ### Section 1: `L¹(J_{K, S}, μ_{K, S})` tail operator, continuity, and Montel uniformity -/

section TailOperator

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The weighted tail function `c ↦ |c|_{K, S}^ε • Φ_{K, S}(f)(c)` supported on the region
`{c ∈ J_{K, S} | T ≤ |c|_{K, S}}`. -/
def thetaWeightedTail (T ε : ℝ) (f : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) : ℂ :=
  if T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) then
    ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε • sLocalAdelicThetaClass K S f c
  else 0

variable {K S}

private lemma continuous_sLocalIdeleClassNorm_real :
    Continuous fun c : SLocalIdeleClassGroup K S ↦ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) :=
  NNReal.continuous_coe.comp <| Units.continuous_val.comp (continuous_sLocalIdeleClassNorm K S)

private lemma measurableSet_classNorm_ge (T : ℝ) :
    MeasurableSet {c : SLocalIdeleClassGroup K S |
      T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)} :=
  (isClosed_le continuous_const continuous_sLocalIdeleClassNorm_real).measurableSet

private lemma measurableSet_classNorm_lt (T : ℝ) :
    MeasurableSet {c : SLocalIdeleClassGroup K S |
      ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) < T} :=
  (isOpen_lt continuous_sLocalIdeleClassNorm_real continuous_const).measurableSet

private lemma measurable_thetaWeightedTail (T ε : ℝ) (f : SLocalSchwartz K S) :
    Measurable (thetaWeightedTail K S T ε f) := by
  have hcont : Continuous fun c : SLocalIdeleClassGroup K S ↦
      ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε • sLocalAdelicThetaClass K S f c :=
    ((continuous_sLocalIdeleClassNorm_real (K := K) (S := S)).rpow_const fun c ↦
      Or.inl (sLocalIdeleClassNorm_pos c).ne').smul (continuous_sLocalAdelicThetaClass f)
  exact Measurable.ite (measurableSet_classNorm_ge T) hcont.measurable measurable_const

private lemma sLocalIdeleClassNorm_incl_mul_section_pos (c₁ : SLocalNormOneClassGroup K S)
    {x : ℝ} (hx : 0 < x) :
    ((sLocalIdeleClassNorm K S
      (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) : ℝ≥0) : ℝ) =
      x := by
  rw [map_mul, sLocalIdeleClassNorm_sLocalNormOneInclusion,
    sLocalIdeleClassNorm_sLocalClassNormSection, one_mul, coe_posRealOfPos hx]

private lemma sLocalAdelicThetaClass_incl_mk_mul_section (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) (t : ℝ≥0ˣ) :
    sLocalAdelicThetaClass K S f
        (sLocalNormOneInclusion K S (QuotientGroup.mk g₁) * sLocalClassNormSection K S t) =
      sLocalAdelicTheta K S f (sLocalNormSection K S t * g₁.1) := by
  rw [sLocalNormOneInclusion_mk, sLocalClassNormSection_apply]
  change sLocalAdelicThetaClass K S f
      (QuotientGroup.mk' (sUnitSubgroup K S) g₁.1 *
        QuotientGroup.mk' (sUnitSubgroup K S) (sLocalNormSection K S t)) = _
  rw [← map_mul, mul_comm]
  exact sLocalAdelicThetaClass_mk K S f _

private lemma inv_smul_thetaWeightedTail_eq {T ε x : ℝ} (hT : 0 < T) (hx : T < x)
    (f : SLocalSchwartz K S) (c₁ : SLocalNormOneClassGroup K S) :
    x⁻¹ • thetaWeightedTail K S T ε f
        (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) =
      (x ^ (ε - 1) : ℝ) • sLocalAdelicThetaClass K S f
        (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) := by
  have hx0 : 0 < x := hT.trans hx
  rw [thetaWeightedTail, sLocalIdeleClassNorm_incl_mul_section_pos c₁ hx0, ite_eq_left hx.le,
    smul_smul]
  congr 1
  rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]
  ring_nf

private lemma norm_thetaWeightedTail_mul_inv_eq {T ε x : ℝ} (hT : 0 < T) (hx : T < x)
    (f : SLocalSchwartz K S) (c₁ : SLocalNormOneClassGroup K S) :
    ‖thetaWeightedTail K S T ε f
        (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖ * x⁻¹ =
      ‖sLocalAdelicThetaClass K S f
        (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖ *
        x ^ (ε - 1) := by
  have hx0 : 0 < x := hT.trans hx
  rw [thetaWeightedTail, sLocalIdeleClassNorm_incl_mul_section_pos c₁ hx0, ite_eq_left hx.le,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc
    x ^ ε * ‖sLocalAdelicThetaClass K S f _‖ * x⁻¹
      = ‖sLocalAdelicThetaClass K S f _‖ * (x ^ ε * x ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
    _ = ‖sLocalAdelicThetaClass K S f _‖ * x ^ (ε - 1) := by
          rw [← Real.rpow_add hx0, sub_eq_add_neg]

private lemma aestronglyMeasurable_sLocalAdelicTheta_section (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) :
    AEStronglyMeasurable
      (fun x : ℝ ↦ sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos x) * g₁.1))
      (volume.restrict (Set.Ioi 0)) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos x) * g₁.1))
      (Set.Ioi 0) :=
    (continuous_sLocalAdelicTheta f).comp_continuousOn <|
      ((sLocalNormSection K S).continuous.comp_continuousOn continuousOn_posRealOfPos).mul
        continuousOn_const
  exact hcont.aestronglyMeasurable measurableSet_Ioi

variable (K S) in
/-- Uniform Mellin `L¹`-integrability and level-seminorm bound on `(0, ∞)` for the `S`-local
adelic theta function along every ray `s(x) g₁` (`g₁ ∈ (𝔸_{K, S}ˣ)¹`). -/
theorem exists_level_integral_Ioi_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S),
      IntegrableOn
        (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) •
          sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1))
        (Set.Ioi 0) volume ∧
      ∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
          x ^ (ε - 1) ≤
        C * (levelSchwartzSeminorm K S n 0 f +
          levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f +
          levelSchwartzSeminorm K S n
            ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f) := by
  set N : ℕ := Nat.floor ε + 1
  have hN : ε < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ε
  have hN_sub : 0 < (N : ℝ) - ε := sub_pos.mpr hN
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_sLocalAdelicTheta_level_small_t_bound K S n
  obtain ⟨C₂, hC₂, hlarge⟩ := exists_sLocalAdelicTheta_level_large_t_bound K S n N
  refine ⟨max (C₁ / ε) (C₂ / ((N : ℝ) - ε)),
    le_max_of_le_left (div_nonneg hC₁ hε.le), fun f g₁ ↦ ?_⟩
  have hmeas := aestronglyMeasurable_sLocalAdelicTheta_section f.1 g₁
  have hsm : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ ≤
        C₁ * (levelSchwartzSeminorm K S n 0 f +
          levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f) :=
    fun x hx ↦ hsmall f g₁ x hx.1 hx.2
  have hlg : ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ ≤
        (C₂ * levelSchwartzSeminorm K S n
          ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f) * x ^ (-(N : ℝ)) :=
    fun x hx ↦ hlarge f g₁ x (mem_Ioi.mp hx).le
  refine ⟨integrableOn_Ioi_rpow_sub_one_of_bounds one_pos hε hN hmeas hsm hlg, ?_⟩
  have hint_le := setIntegral_Ioi_norm_mul_rpow_sub_one_le_of_bounds one_pos hε hN hmeas hsm hlg
  rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hint_le
  have hN1 : N + 1 = Nat.floor ε + 2 := by omega
  rw [hN1] at hint_le
  set pA : ℝ :=
    levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f
  set pB : ℝ :=
    levelSchwartzSeminorm K S n
      ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f
  have hpA : 0 ≤ pA :=
    add_nonneg (levelSchwartzSeminorm_nonneg n 0 f)
      (levelSchwartzSeminorm_nonneg n (Module.finrank ℚ K + 1) f)
  have hpB : 0 ≤ pB := levelSchwartzSeminorm_nonneg n _ f
  calc
    ∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
          x ^ (ε - 1)
      ≤ C₁ * pA / ε + C₂ * pB / ((N : ℝ) - ε) := hint_le
    _ = (C₁ / ε) * pA + (C₂ / ((N : ℝ) - ε)) * pB := by ring
    _ ≤ max (C₁ / ε) (C₂ / ((N : ℝ) - ε)) * pA + max (C₁ / ε) (C₂ / ((N : ℝ) - ε)) * pB :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hpA)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hpB)
    _ = max (C₁ / ε) (C₂ / ((N : ℝ) - ε)) * (pA + pB) := by ring

/-- For every level `n`, `ε > 0`, `f : SLocalSchwartzLevel K S n`, and
`g₁ : sLocalIdeleNormOne K S`, the weighted ray function
`x ↦ x ^ (ε - 1) • Φ_{K, S}(f)(s(x) g₁)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sLocalAdelicTheta_Ioi_of_level {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S) :
    IntegrableOn
      (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) •
        sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1))
      (Set.Ioi 0) volume := by
  obtain ⟨_, _, h⟩ := exists_level_integral_Ioi_bound K S n hε
  exact (h f g₁).1

variable (K S) in
/-- Uniform tail Mellin `L¹`-integrability and level-seminorm bound on `(T, ∞)` (`T > 0`) for the
`S`-local adelic theta function along every ray `s(x) g₁`. -/
theorem exists_level_integral_Ioi_ge_bound (n : ℕ) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ (f : SLocalSchwartzLevel K S n) (g₁ : sLocalIdeleNormOne K S),
      IntegrableOn
        (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) •
          sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1))
        (Set.Ioi T) volume ∧
      ∫ x in Set.Ioi T,
        ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
          x ^ (ε - 1) ≤
        C * (levelSchwartzSeminorm K S n 0 f +
          levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f +
          levelSchwartzSeminorm K S n
            ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f) := by
  obtain ⟨C, hC, hbound⟩ := exists_level_integral_Ioi_bound K S n hε
  have hsub : Set.Ioi T ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hT.le
  refine ⟨C, hC, fun f g₁ ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hbound f g₁
  have hint_norm : IntegrableOn
      (fun x : ℝ ↦ ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
        x ^ (ε - 1))
      (Set.Ioi 0) volume := by
    refine IntegrableOn.congr_fun hint.norm (fun x hx ↦ ?_) measurableSet_Ioi
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _), mul_comm]
  have hmono :
      ∫ x in Set.Ioi T,
          ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
            x ^ (ε - 1) ≤
        ∫ x in Set.Ioi (0 : ℝ),
          ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
            x ^ (ε - 1) := by
    refine setIntegral_mono_set hint_norm ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mem_Ioi.mp hx).le _)
  exact ⟨hint.mono_set hsub, hmono.trans hle⟩

private lemma integrable_thetaWeightedTail {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (f : SLocalSchwartz K S) :
    Integrable (thetaWeightedTail K S T ε f) (sLocalClassMeasure K S) := by
  obtain ⟨n, hn⟩ := f.exists_level
  let fL : SLocalSchwartzLevel K S n := ⟨f, hn⟩
  obtain ⟨C, _, hbound⟩ := exists_level_integral_Ioi_ge_bound K S n hT hε
  refine integrable_sLocalClassMeasure_of_norm_lt_and_ge (T := T) ?_ ?_
  · refine (integrableOn_zero (μ := sLocalClassMeasure K S)).congr_fun (fun c hc ↦ ?_)
      (measurableSet_classNorm_lt T)
    exact (ite_eq_right (not_le.mpr hc)).symm
  · rw [integrableOn_sLocalClassMeasure_norm_ge_iff hT
      (measurable_thetaWeightedTail T ε f).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun c₁ ↦ ?_, ?_⟩
    · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
      refine ((hbound fL g₁).1).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      rw [inv_smul_thetaWeightedTail_eq hT hx f, sLocalAdelicThetaClass_incl_mk_mul_section]
    · have hmeas_exp : Measurable fun p : SLocalNormOneClassGroup K S × ℝ ↦
          ‖sLocalAdelicThetaClass K S f
            (sLocalNormOneInclusion K S p.1 *
              sLocalClassNormSection K S (posRealExpHomeomorph (Real.log p.2)))‖ *
            p.2 ^ (ε - 1) := by
        have hpos : Measurable fun x : ℝ ↦ posRealExpHomeomorph (Real.log x) :=
          posRealExpHomeomorph.continuous.measurable.comp Real.measurable_log
        have hmul : Measurable fun p : SLocalNormOneClassGroup K S × ℝ ↦
            sLocalNormOneInclusion K S p.1 *
              sLocalClassNormSection K S (posRealExpHomeomorph (Real.log p.2)) :=
          ((sLocalNormOneInclusion K S).continuous.measurable.comp measurable_fst).mul
            ((sLocalClassNormSection K S).continuous.measurable.comp (hpos.comp measurable_snd))
        exact ((continuous_sLocalAdelicThetaClass f).measurable.comp hmul).norm.mul
          (measurable_snd.pow_const (ε - 1))
      have hsm_exp : StronglyMeasurable fun c₁ : SLocalNormOneClassGroup K S ↦
          ∫ x in Set.Ioi T,
            ‖sLocalAdelicThetaClass K S f
              (sLocalNormOneInclusion K S c₁ *
                sLocalClassNormSection K S (posRealExpHomeomorph (Real.log x)))‖ *
              x ^ (ε - 1) :=
        hmeas_exp.stronglyMeasurable.integral_prod_right'
      have hfun_eq : (fun c₁ : SLocalNormOneClassGroup K S ↦
          ∫ x in Set.Ioi T,
            ‖thetaWeightedTail K S T ε f
              (sLocalNormOneInclusion K S c₁ *
                sLocalClassNormSection K S (posRealOfPos x))‖ * x⁻¹) =
          fun c₁ : SLocalNormOneClassGroup K S ↦
            ∫ x in Set.Ioi T,
              ‖sLocalAdelicThetaClass K S f
                (sLocalNormOneInclusion K S c₁ *
                  sLocalClassNormSection K S (posRealExpHomeomorph (Real.log x)))‖ *
                x ^ (ε - 1) := by
        funext c₁
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := hT.trans hx
        rw [norm_thetaWeightedTail_mul_inv_eq hT hx f, ← Real.exp_log hx0, posRealOfPos_exp,
          Real.exp_log hx0]
      let M : ℝ := C * (levelSchwartzSeminorm K S n 0 fL +
        levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL +
        levelSchwartzSeminorm K S n
          ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) fL)
      refine Integrable.of_bound (hfun_eq ▸ hsm_exp.aestronglyMeasurable) M
        (Filter.Eventually.of_forall fun c₁ ↦ ?_)
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
      have hcongr :
          ∫ x in Set.Ioi T,
              ‖thetaWeightedTail K S T ε f
                (sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
                  sLocalClassNormSection K S (posRealOfPos x))‖ * x⁻¹ =
            ∫ x in Set.Ioi T,
              ‖sLocalAdelicTheta K S fL.1
                (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        rw [norm_thetaWeightedTail_mul_inv_eq hT hx f, sLocalAdelicThetaClass_incl_mk_mul_section]
      rw [hcongr, Real.norm_of_nonneg]
      · exact (hbound fL g₁).2
      · exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦
          mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hT.trans hx).le _)

/-- For `T > 0`, `ε > 0`, and any `f : SLocalSchwartz K S`, the weighted tail function
`thetaWeightedTail K S T ε f` belongs to `L¹(J_{K, S}, μ_{K, S})`. -/
theorem memLp_one_thetaWeightedTail {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (f : SLocalSchwartz K S) :
    MemLp (thetaWeightedTail K S T ε f) 1 (sLocalClassMeasure K S) :=
  memLp_one_iff_integrable.mpr (integrable_thetaWeightedTail hT hε f)

private lemma integral_norm_thetaWeightedTail_eq {T ε : ℝ} (f : SLocalSchwartz K S) :
    ∫ c, ‖thetaWeightedTail K S T ε f c‖ ∂(sLocalClassMeasure K S) =
      ∫ c in {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)},
        ‖sLocalAdelicThetaClass K S f c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε
        ∂(sLocalClassMeasure K S) := by
  have hind : (fun c : SLocalIdeleClassGroup K S ↦ ‖thetaWeightedTail K S T ε f c‖) =
      Set.indicator {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)}
        (fun c ↦ ‖sLocalAdelicThetaClass K S f c‖ *
          ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε) := by
    funext c
    by_cases hc : T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)
    · rw [Set.indicator_of_mem hc, thetaWeightedTail, ite_eq_left hc, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleClassNorm_pos c).le _), mul_comm]
    · rw [Set.indicator_of_notMem hc, thetaWeightedTail, ite_eq_right hc, norm_zero]
  rw [hind, integral_indicator (measurableSet_classNorm_ge T)]

private lemma integral_norm_thetaWeightedTail_level_le {n : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ f : SLocalSchwartzLevel K S n,
      ∫ c, ‖thetaWeightedTail K S T ε f.1 c‖ ∂(sLocalClassMeasure K S) ≤
        C * (levelSchwartzSeminorm K S n 0 f +
          levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f +
          levelSchwartzSeminorm K S n
            ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f) := by
  obtain ⟨C, hC, hbound⟩ := exists_level_integral_Ioi_ge_bound K S n hT hε
  refine ⟨C, hC, fun f ↦ ?_⟩
  rw [integral_norm_thetaWeightedTail_eq]
  have hint_norm : IntegrableOn
      (fun c : SLocalIdeleClassGroup K S ↦
        ‖sLocalAdelicThetaClass K S f.1 c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε)
      {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)} (sLocalClassMeasure K S) := by
    refine (integrable_thetaWeightedTail hT hε f.1).norm.integrableOn.congr_fun
      (fun c hc ↦ ?_) (measurableSet_classNorm_ge T)
    change ‖thetaWeightedTail K S T ε f.1 c‖ = _
    rw [thetaWeightedTail, ite_eq_left (Set.mem_ofPred.mp hc), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleClassNorm_pos c).le _), mul_comm]
  rw [setIntegral_sLocalClassMeasure_norm_ge hT hint_norm]
  let M : ℝ := C * (levelSchwartzSeminorm K S n 0 f +
    levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f +
    levelSchwartzSeminorm K S n
      ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f)
  have hle_pt : ∀ c₁ : SLocalNormOneClassGroup K S,
      (∫ x in Set.Ioi T, x⁻¹ •
        (‖sLocalAdelicThetaClass K S f.1
            (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖ *
          ((sLocalIdeleClassNorm K S
            (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) :
            ℝ≥0) : ℝ) ^ ε)) ≤ M := by
    intro c₁
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
    have heq :
        ∫ x in Set.Ioi T, x⁻¹ •
            (‖sLocalAdelicThetaClass K S f.1
                (sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
                  sLocalClassNormSection K S (posRealOfPos x))‖ *
              ((sLocalIdeleClassNorm K S
                (sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
                  sLocalClassNormSection K S (posRealOfPos x)) : ℝ≥0) : ℝ) ^ ε) =
          ∫ x in Set.Ioi T,
            ‖sLocalAdelicTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
              x ^ (ε - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hT.trans hx
      rw [sLocalIdeleClassNorm_incl_mul_section_pos _ hx0,
        sLocalAdelicThetaClass_incl_mk_mul_section, smul_eq_mul]
      calc
        x⁻¹ * (‖sLocalAdelicTheta K S f.1 _‖ * x ^ ε)
          = ‖sLocalAdelicTheta K S f.1 _‖ * (x ^ (-1 : ℝ) * x ^ ε) := by
              rw [Real.rpow_neg_one]; ring
        _ = ‖sLocalAdelicTheta K S f.1 _‖ * x ^ (ε - 1) := by
              rw [← Real.rpow_add hx0]; ring_nf
    rw [heq]
    exact (hbound f g₁).2
  have hint_outer : Integrable
      (fun c₁ : SLocalNormOneClassGroup K S ↦
        ∫ x in Set.Ioi T, x⁻¹ •
          (‖sLocalAdelicThetaClass K S f.1
              (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖ *
            ((sLocalIdeleClassNorm K S
              (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) :
              ℝ≥0) : ℝ) ^ ε))
      (sLocalNormOneHaar K S) := by
    have hcongr_int : (fun c₁ : SLocalNormOneClassGroup K S ↦
        ∫ x in Set.Ioi T,
          ‖thetaWeightedTail K S T ε f.1
            (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖ *
            x⁻¹) =
        fun c₁ : SLocalNormOneClassGroup K S ↦
          ∫ x in Set.Ioi T, x⁻¹ •
            (‖sLocalAdelicThetaClass K S f.1
                (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖ *
              ((sLocalIdeleClassNorm K S
                (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) :
                ℝ≥0) : ℝ) ^ ε) := by
      funext c₁
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hT.trans hx
      rw [thetaWeightedTail, sLocalIdeleClassNorm_incl_mul_section_pos c₁ hx0, ite_eq_left hx.le,
        norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), smul_eq_mul]
      ring
    rw [← hcongr_int]
    exact ((integrableOn_sLocalClassMeasure_norm_ge_iff hT
      (measurable_thetaWeightedTail T ε f.1).aestronglyMeasurable).mp
      (integrable_thetaWeightedTail hT hε f.1).integrableOn).2
  calc
    ∫ c₁, (∫ x in Set.Ioi T, x⁻¹ •
        (‖sLocalAdelicThetaClass K S f.1
            (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖ *
          ((sLocalIdeleClassNorm K S
            (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) :
            ℝ≥0) : ℝ) ^ ε)) ∂(sLocalNormOneHaar K S)
      ≤ ∫ _c₁ : SLocalNormOneClassGroup K S, M ∂(sLocalNormOneHaar K S) :=
        integral_mono hint_outer (integrable_const M) hle_pt
    _ = M := by rw [integral_const, probReal_univ, one_smul]

private def thetaTailL1LM {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    SLocalSchwartz K S →ₗ[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) where
  toFun f := (memLp_one_thetaWeightedTail hT hε f).toLp (thetaWeightedTail K S T ε f)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_one_thetaWeightedTail hT hε (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_one_thetaWeightedTail hT hε f₁).toLp _)
        ((memLp_one_thetaWeightedTail hT hε f₂).toLp _),
      (memLp_one_thetaWeightedTail hT hε f₁).coeFn_toLp,
      (memLp_one_thetaWeightedTail hT hε f₂).coeFn_toLp] with c hc12 hadd hc1 hc2
    rw [hc12, hadd, Pi.add_apply, hc1, hc2]
    simp only [thetaWeightedTail]
    split_ifs
    · rw [sLocalAdelicThetaClass_add, smul_add]
    · simp
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_one_thetaWeightedTail hT hε (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_one_thetaWeightedTail hT hε f).toLp _),
      (memLp_one_thetaWeightedTail hT hε f).coeFn_toLp] with c hca hsm hc
    rw [hca, RingHom.id_apply, hsm, Pi.smul_apply, hc]
    simp only [thetaWeightedTail]
    split_ifs
    · rw [sLocalAdelicThetaClass_smul, smul_eq_mul, Complex.real_smul, Complex.real_smul]
      ring
    · simp

private lemma norm_thetaTailL1LM_eq {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (f : SLocalSchwartz K S) :
    ‖thetaTailL1LM hT hε f‖ =
      ∫ c in {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)},
        ‖sLocalAdelicThetaClass K S f c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε
        ∂(sLocalClassMeasure K S) := by
  rw [← integral_norm_thetaWeightedTail_eq, thetaTailL1LM, LinearMap.coe_mk, AddHom.coe_mk,
    L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one_thetaWeightedTail hT hε f).coeFn_toLp] with c hc
  rw [hc]

variable (K S) in
/-- The continuous `ℂ`-linear weighted tail operator
`f ↦ (c ↦ 1_{|c| ≥ T} |c|_{K, S}^ε Φ_{K, S}(f)(c))` from the strict LF-space
`SLocalSchwartz K S` into `L¹(J_{K, S}, μ_{K, S})`. -/
def thetaTailL1CLM {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    SLocalSchwartz K S →L[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) where
  toLinearMap := thetaTailL1LM hT hε
  cont := by
    have htop := topologicalSpace_eq_finalLocallyConvexTopology_level K S
    change @Continuous (SLocalSchwartz K S) (Lp ℂ 1 (sLocalClassMeasure K S))
      (instUniformSpaceSLocalSchwartz K S).toTopologicalSpace inferInstance (thetaTailL1LM hT hε)
    rw [htop, TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro n
    let L : SLocalSchwartzLevel K S n →ₗ[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) :=
      (thetaTailL1LM hT hε).comp (SLocalSchwartzLevel K S n).subtype
    change Continuous L
    refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    obtain ⟨C, _, hC⟩ := integral_norm_thetaWeightedTail_level_le (K := K) (S := S) (n := n) hT hε
    let p : SLocalSchwartzLevel K S n → ℝ := fun g ↦
      C * (levelSchwartzSeminorm K S n 0 g +
        levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) g +
        levelSchwartzSeminorm K S n
          ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) g)
    have hp_cont : Continuous p :=
      continuous_const.mul <|
        ((continuous_levelSchwartzSeminorm n 0).add
          (continuous_levelSchwartzSeminorm n (Module.finrank ℚ K + 1))).add
          (continuous_levelSchwartzSeminorm n _)
    have hp0 : p 0 = 0 := by
      dsimp only [p]
      rw [levelSchwartzSeminorm_zero, levelSchwartzSeminorm_zero, levelSchwartzSeminorm_zero]
      ring
    refine squeeze_zero_norm (fun g ↦ ?_) (hp0 ▸ hp_cont.tendsto 0)
    change ‖thetaTailL1LM hT hε g.1‖ ≤ p g
    rw [norm_thetaTailL1LM_eq, ← integral_norm_thetaWeightedTail_eq]
    exact hC g

/-- Exact `L¹`-norm formula for `thetaTailL1CLM K S hT hε f`. -/
theorem norm_thetaTailL1CLM_eq {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (f : SLocalSchwartz K S) :
    ‖thetaTailL1CLM K S hT hε f‖ =
      ∫ c in {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)},
        ‖sLocalAdelicThetaClass K S f c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε
        ∂(sLocalClassMeasure K S) :=
  norm_thetaTailL1LM_eq hT hε f

/-- Uniform `L¹`-norm boundedness of `thetaTailL1CLM` on every von Neumann bounded family
`B ⊆ SLocalSchwartz K S`. -/
theorem bddAbove_thetaTailL1CLM_of_isVonNBounded {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C ≥ 0, ∀ f ∈ B, ‖thetaTailL1CLM K S hT hε f‖ ≤ C :=
  bddAbove_norm_image_of_isVonNBounded_clm (thetaTailL1CLM K S hT hε) hB

end TailOperator

/-! ### Section 2: Ray decay, Mellin FTC inequality, and compact-orbit bound -/

section RayFTC

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- Rapid decay at `∞` along every ray `s(x) g₁`: for every `f : SLocalSchwartz K S`,
`g₁ : sLocalIdeleNormOne K S`, and `ε : ℝ`, `x ^ ε • Φ_{K, S}(f)(s(x) g₁) → 0` as `x → ∞`. -/
theorem tendsto_rpow_smul_sLocalAdelicTheta_section_zero (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) (ε : ℝ) :
    Tendsto
      (fun x : ℝ ↦ (x ^ ε : ℝ) •
        sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos x) * g₁.1))
      atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := f.exists_level
  refine tendsto_rpow_smul_zero_of_rapid_decay fun N ↦ ?_
  obtain ⟨C, _, hC⟩ := exists_sLocalAdelicTheta_level_large_t_bound K S n N
  exact ⟨C * levelSchwartzSeminorm K S n
    ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) ⟨f, hn⟩,
    fun x hx ↦ hC ⟨f, hn⟩ g₁ x hx⟩

/-- Radial multiplicative FTC inequality for the `S`-local adelic theta function: for every
`f : SLocalSchwartz K S`, `g₁ : sLocalIdeleNormOne K S`, `ε > 0`, and `t > 0`,
`‖Φ_{K, S}(f)(s(t) g₁)‖ * t ^ ε` is bounded by the `(0, ∞)` Mellin `L¹`-integrals of
`Φ_{K, S}(sLocalEulerDeriv f)` and `Φ_{K, S}(f)`. -/
theorem norm_sLocalAdelicTheta_mul_rpow_le_integral_Ioi (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ‖sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ * t ^ ε ≤
      (∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalAdelicTheta K S (sLocalEulerDeriv K S f)
          (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1)) +
      ε * ∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalAdelicTheta K S f
          (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1) := by
  obtain ⟨n, hn⟩ := f.exists_level
  exact norm_mul_rpow_le_integral_Ioi_of_hasDerivAt hε
    (fun x hx ↦ hasDerivAt_sLocalAdelicTheta_section f g₁ hx)
    (tendsto_rpow_smul_sLocalAdelicTheta_section_zero f g₁ ε)
    (integrableOn_sLocalAdelicTheta_Ioi_of_level hε
      ⟨sLocalEulerDeriv K S f, sLocalEulerDeriv_mem_level hn⟩ g₁)
    (integrableOn_sLocalAdelicTheta_Ioi_of_level hε ⟨f, hn⟩ g₁) ht

private lemma idele_eq_section_posRealOfPos_mul (g : SLocalIdeleGroup K S) :
    g = sLocalNormSection K S (posRealOfPos ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)) *
      (sLocalNormOneProdEquiv K S g).1.1 := by
  rw [posRealOfPos_coe, coe_sLocalNormOneProdEquiv_fst, mul_comm, inv_mul_cancel_right]

/-- Global `|g|_{K, S}^ε`-weighted bound on `Φ_{K, S}(f)` deduced from the radial Mellin FTC
inequality over the compact `S`-unit fundamental cover of `(𝔸_{K, S}ˣ)¹`. -/
theorem exists_sLocalAdelicTheta_mul_rpow_le_of_compact_orbit (f : SLocalSchwartz K S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ g : SLocalIdeleGroup K S,
      ‖sLocalAdelicTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
  obtain ⟨n, hn⟩ := f.exists_level
  let fL : SLocalSchwartzLevel K S n := ⟨f, hn⟩
  let DfL : SLocalSchwartzLevel K S n := ⟨sLocalEulerDeriv K S f, sLocalEulerDeriv_mem_level hn⟩
  obtain ⟨E, _, _, _, hEcover⟩ := exists_isCompact_sLocalIdeleNormOne_sUnit_cover K S
  obtain ⟨C₀, _, hC₀⟩ := exists_level_integral_Ioi_bound K S n hε
  have horbit : ∀ g₁ : sLocalIdeleNormOne K S, ∃ g₁' ∈ E, ∀ t > 0,
      ‖sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ =
        ‖sLocalAdelicTheta K S f (sLocalNormSection K S (posRealOfPos t) * g₁'.1)‖ := by
    intro g₁
    obtain ⟨u, huE⟩ := hEcover g₁
    refine ⟨sUnitNormOneEmbedding K S u * g₁, huE, fun t _ ↦ ?_⟩
    rw [← sLocalAdelicTheta_sUnitEmbedding_mul K S f u]
    congr 2
    rw [Subgroup.coe_mul, coe_sUnitNormOneEmbedding, ← mul_assoc,
      mul_comm (sUnitEmbedding K S u), mul_assoc]
  have hbdd_D : BddAbove ((fun g₁ : sLocalIdeleNormOne K S ↦
      ∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalAdelicTheta K S (sLocalEulerDeriv K S f)
          (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1)) '' E) := by
    refine ⟨C₀ * (levelSchwartzSeminorm K S n 0 DfL +
      levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) DfL +
      levelSchwartzSeminorm K S n
        ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) DfL), ?_⟩
    rintro _ ⟨g₁, _, rfl⟩
    exact (hC₀ DfL g₁).2
  have hbdd_ϕ : BddAbove ((fun g₁ : sLocalIdeleNormOne K S ↦
      ∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalAdelicTheta K S f
          (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1)) '' E) := by
    refine ⟨C₀ * (levelSchwartzSeminorm K S n 0 fL +
      levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL +
      levelSchwartzSeminorm K S n
        ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) fL), ?_⟩
    rintro _ ⟨g₁, _, rfl⟩
    exact (hC₀ fL g₁).2
  obtain ⟨C, hC, hbound⟩ := exists_uniform_rpow_bound_of_bddAbove_orbit hε horbit
    (fun g₁ _ x hx ↦ hasDerivAt_sLocalAdelicTheta_section f g₁ hx)
    (fun g₁ _ ↦ tendsto_rpow_smul_sLocalAdelicTheta_section_zero f g₁ ε)
    (fun g₁ _ ↦ (hC₀ DfL g₁).1)
    (fun g₁ _ ↦ (hC₀ fL g₁).1) hbdd_D hbdd_ϕ
  refine ⟨C, hC, fun g ↦ ?_⟩
  have h1 := hbound ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) (sLocalIdeleNorm_pos g)
    (sLocalNormOneProdEquiv K S g).1
  rwa [← idele_eq_section_posRealOfPos_mul g] at h1

end RayFTC

/-! ### Section 3: Main growth theorems as `|g|_{K, S} → 0⁺` and non-vacuity -/

section MainGrowthTheorems

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma norm_sLocalAdelicThetaChar_mul_rpow_le_of_forall
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) (f : SLocalSchwartz K S) {ε C : ℝ}
    (hbound : ∀ g : SLocalIdeleGroup K S,
      ‖sLocalAdelicTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C)
    (g : SLocalIdeleGroup K S) :
    ‖sLocalAdelicThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
  set t : ℝ≥0ˣ := sLocalIdeleNorm K S g
  have hpow_pos : 0 < ((t : ℝ≥0) : ℝ) ^ ε := Real.rpow_pos_of_pos (sLocalIdeleNorm_pos g) ε
  have hchar : ‖sLocalAdelicThetaChar K S ω f g‖ ≤ C / ((t : ℝ≥0) : ℝ) ^ ε := by
    refine norm_sLocalAdelicThetaChar_le_of_forall_le K S ω f (t := t) (fun g₁ ↦ ?_) rfl
    rw [le_div_iff₀ hpow_pos]
    have hnorm : sLocalIdeleNorm K S (sLocalNormSection K S t * g₁.1) = t := by
      rw [map_mul, sLocalIdeleNorm_sLocalNormSection, mem_sLocalIdeleNormOne_iff.mp g₁.2, mul_one]
    simpa only [hnorm] using hbound (sLocalNormSection K S t * g₁.1)
  exact (le_div_iff₀ hpow_pos).mp hchar

/-- For every `f : SLocalSchwartz K S` and every `ε > 0`, the function
`g ↦ ‖Φ_{K, S}(f)(g)‖ * |g|_{K, S}^ε` is globally bounded on `𝔸_{K, S}ˣ`. -/
theorem sLocalAdelicTheta_mul_rpow_le (f : SLocalSchwartz K S) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ g : SLocalIdeleGroup K S,
      ‖sLocalAdelicTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C :=
  exists_sLocalAdelicTheta_mul_rpow_le_of_compact_orbit f hε

/-- Asymptotic growth estimate as `|g|_{K, S} → 0⁺`: for every `f : SLocalSchwartz K S` and every
`ε > 0`, `Φ_{K, S}(f)(g) * |g|_{K, S}^ε = O(1)` along `|g|_{K, S} → 0⁺`. -/
theorem sLocalAdelicTheta_mul_rpow_isBigO (f : SLocalSchwartz K S) {ε : ℝ} (hε : 0 < ε) :
    (fun g : SLocalIdeleGroup K S ↦
      sLocalAdelicTheta K S f g * ((((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ))
      =O[Filter.comap (fun g ↦ ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)) (𝓝[>] 0)]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := sLocalAdelicTheta_mul_rpow_le f hε
  refine isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun g ↦ ?_⟩
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleNorm_pos g).le _), norm_one, mul_one]
  exact hC g

/-- For every `f : SLocalSchwartz K S`, every continuous character
`ω : J_{K, S}¹ →ₜ* ℂˣ`, and every `ε > 0`, the function
`g ↦ ‖Φ_{K, S, ω}(f)(g)‖ * |g|_{K, S}^ε` is globally bounded on `𝔸_{K, S}ˣ`. -/
theorem sLocalAdelicThetaChar_mul_rpow_le (f : SLocalSchwartz K S)
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ g : SLocalIdeleGroup K S,
      ‖sLocalAdelicThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
  obtain ⟨C, hC, hbound⟩ := sLocalAdelicTheta_mul_rpow_le f hε
  exact ⟨C, hC, fun g ↦ norm_sLocalAdelicThetaChar_mul_rpow_le_of_forall ω f hbound g⟩

/-- Asymptotic growth estimate for character-twisted theta functions as `|g|_{K, S} → 0⁺`: for
every `f : SLocalSchwartz K S`, continuous character `ω : J_{K, S}¹ →ₜ* ℂˣ`, and `ε > 0`,
`Φ_{K, S, ω}(f)(g) * |g|_{K, S}^ε = O(1)` along `|g|_{K, S} → 0⁺`. -/
theorem sLocalAdelicThetaChar_mul_rpow_isBigO (f : SLocalSchwartz K S)
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    (fun g : SLocalIdeleGroup K S ↦
      sLocalAdelicThetaChar K S ω f g * ((((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ))
      =O[Filter.comap (fun g ↦ ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)) (𝓝[>] 0)]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := sLocalAdelicThetaChar_mul_rpow_le f ω hε
  refine isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun g ↦ ?_⟩
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleNorm_pos g).le _), norm_one, mul_one]
  exact hC g

/-- Global uniform growth bound over any von Neumann bounded subset `B ⊆ SLocalSchwartz K S`:
for every `ε > 0`, there exists a single constant `C ≥ 0` bounding both
`‖Φ_{K, S}(f)(g)‖ * |g|_{K, S}^ε` and `‖Φ_{K, S, ω}(f)(g)‖ * |g|_{K, S}^ε` uniformly over all
`f ∈ B`, all `g ∈ 𝔸_{K, S}ˣ`, and all continuous characters `ω : J_{K, S}¹ →ₜ* ℂˣ`. -/
theorem exists_uniform_bound_sLocalAdelicTheta_of_isVonNBounded
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ),
      (∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ‖sLocalAdelicTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) ∧
      (∀ (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ), ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ‖sLocalAdelicThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) := by
  obtain ⟨n, B₀, hB₀, hsub⟩ := isVonNBounded_iff_exists_level.mp hB
  set N : ℕ := Nat.floor ε + 1
  have hN : ε < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ε
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_sLocalAdelicTheta_level_small_t_bound K S n
  obtain ⟨C₂, hC₂, hlarge⟩ := exists_sLocalAdelicTheta_level_large_t_bound K S n N
  obtain ⟨M₀, hM₀, hB₀_0⟩ := bddAbove_levelSchwartzSeminorm_of_isVonNBounded 0 hB₀
  obtain ⟨M₁, hM₁, hB₀_1⟩ :=
    bddAbove_levelSchwartzSeminorm_of_isVonNBounded (Module.finrank ℚ K + 1) hB₀
  obtain ⟨M₂, hM₂, hB₀_2⟩ := bddAbove_levelSchwartzSeminorm_of_isVonNBounded
    ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) hB₀
  let C : ℝ := max (C₁ * (M₀ + M₁)) (C₂ * M₂)
  have hC : 0 ≤ C := le_max_of_le_left (mul_nonneg hC₁ (add_nonneg hM₀ hM₁))
  have htheta : ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
      ‖sLocalAdelicTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C := by
    intro f hfB g
    obtain ⟨f₀, hf₀, rfl⟩ := hsub hfB
    set t : ℝ := ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ)
    have ht0 : 0 < t := sLocalIdeleNorm_pos g
    let g₁ : sLocalIdeleNormOne K S := (sLocalNormOneProdEquiv K S g).1
    have hg_eq : g = sLocalNormSection K S (posRealOfPos t) * g₁.1 :=
      idele_eq_section_posRealOfPos_mul g
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 := hsmall f₀ g₁ t ht0 ht1
      have hpow : t ^ ε ≤ 1 := Real.rpow_le_one ht0.le ht1 hε.le
      have hsem : levelSchwartzSeminorm K S n 0 f₀ +
          levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) f₀ ≤ M₀ + M₁ :=
        add_le_add (hB₀_0 f₀ hf₀) (hB₀_1 f₀ hf₀)
      calc
        ‖sLocalAdelicTheta K S f₀.1 g‖ * t ^ ε
          ≤ ‖sLocalAdelicTheta K S f₀.1 g‖ * 1 :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = ‖sLocalAdelicTheta K S f₀.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ := by
            rw [mul_one, hg_eq]
        _ ≤ C₁ * (M₀ + M₁) := h1.trans (mul_le_mul_of_nonneg_left hsem hC₁)
        _ ≤ C := le_max_left _ _
    · have h1 := hlarge f₀ g₁ t ht1.le
      have hpow : t ^ (-(N : ℝ)) * t ^ ε ≤ 1 := by
        rw [← Real.rpow_add ht0]
        exact Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
      have hsem : C₂ * levelSchwartzSeminorm K S n
          ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f₀ ≤ C₂ * M₂ :=
        mul_le_mul_of_nonneg_left (hB₀_2 f₀ hf₀) hC₂
      calc
        ‖sLocalAdelicTheta K S f₀.1 g‖ * t ^ ε
          = ‖sLocalAdelicTheta K S f₀.1 (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ * t ^ ε :=
            by rw [hg_eq]
        _ ≤ (C₂ * levelSchwartzSeminorm K S n
              ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f₀ * t ^ (-(N : ℝ))) *
              t ^ ε :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
        _ = (C₂ * levelSchwartzSeminorm K S n
              ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f₀) *
              (t ^ (-(N : ℝ)) * t ^ ε) := by ring
        _ ≤ (C₂ * M₂) * 1 :=
            mul_le_mul hsem hpow (mul_nonneg (Real.rpow_nonneg ht0.le _)
              (Real.rpow_nonneg ht0.le _)) (mul_nonneg hC₂ hM₂)
        _ = C₂ * M₂ := mul_one _
        _ ≤ C := le_max_right _ _
  refine ⟨C, hC, htheta, fun ω f hfB g ↦
    norm_sLocalAdelicThetaChar_mul_rpow_le_of_forall ω f (htheta f hfB) g⟩

/-- Threshold-uniform growth bound on a von Neumann bounded subset `B ⊆ SLocalSchwartz K S`:
for every `ε > 0`, there exist `T > 0` and `C ≥ 0` bounding both
`‖Φ_{K, S}(f)(g)‖ * |g|_{K, S}^ε` and `‖Φ_{K, S, ω}(f)(g)‖ * |g|_{K, S}^ε` uniformly over
`f ∈ B`, `|g|_{K, S} < T`, and all continuous characters `ω : J_{K, S}¹ →ₜ* ℂˣ`. -/
theorem exists_threshold_bound_sLocalAdelicTheta_of_isVonNBounded
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ f ∈ B, ∀ g : SLocalIdeleGroup K S, ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < T →
        ‖sLocalAdelicTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) ∧
      (∀ (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ), ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < T →
        ‖sLocalAdelicThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) := by
  obtain ⟨C, hC, h1, h2⟩ := exists_uniform_bound_sLocalAdelicTheta_of_isVonNBounded hB hε
  exact ⟨1, one_pos, C, hC, fun f hf g _ ↦ h1 f hf g, fun ω f hf g _ ↦ h2 ω f hf g⟩

/-- Unit-threshold uniform growth bound (`|g|_{K, S} < 1`) on any von Neumann bounded subset
`B ⊆ SLocalSchwartz K S`: for every `ε > 0`, there exists `C ≥ 0` bounding both
`‖Φ_{K, S}(f)(g)‖ * |g|_{K, S}^ε` and `‖Φ_{K, S, ω}(f)(g)‖ * |g|_{K, S}^ε` uniformly over
`f ∈ B`, `|g|_{K, S} < 1`, and all continuous characters `ω : J_{K, S}¹ →ₜ* ℂˣ`. -/
theorem exists_uniform_bound_sLocalAdelicTheta_lt_one_of_isVonNBounded
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ),
      (∀ f ∈ B, ∀ g : SLocalIdeleGroup K S, ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < 1 →
        ‖sLocalAdelicTheta K S f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) ∧
      (∀ (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ), ∀ f ∈ B, ∀ g : SLocalIdeleGroup K S,
        ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) < 1 →
        ‖sLocalAdelicThetaChar K S ω f g‖ * ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) ^ ε ≤ C) := by
  obtain ⟨C, hC, h1, h2⟩ := exists_uniform_bound_sLocalAdelicTheta_of_isVonNBounded hB hε
  exact ⟨C, hC, fun f hf g _ ↦ h1 f hf g, fun ω f hf g _ ↦ h2 ω f hf g⟩

/-- Concrete non-vacuity witness on `K = ℚ` with `S = ∅`, the Gaussian singleton family
`B = {gaussianSLocalSchwartz ℚ ∅}`, trivial character `ω = 1`, and `ε = 1 / 2`: the family is von
Neumann bounded, both untwisted and character-twisted theta values are nonzero at `g = 1`, the
weighted `L¹` tail operator at `(T, ε) = (1 / 2, 1 / 2)` is nonzero on the Gaussian, and the
uniform growth bound holds with a strictly positive constant `C > 0`. -/
theorem rat_empty_sec2_4_3_nonvacuity :
    let B : Set (SLocalSchwartz ℚ ∅) := {gaussianSLocalSchwartz ℚ ∅}
    Bornology.IsVonNBounded ℂ B ∧
      0 < (sLocalAdelicTheta ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) 1).re ∧
      sLocalAdelicThetaChar ℚ ∅ 1 (gaussianSLocalSchwartz ℚ ∅) 1 ≠ 0 ∧
      0 < ‖thetaTailL1CLM ℚ ∅ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (gaussianSLocalSchwartz ℚ ∅)‖ ∧
      ∃ C > (0 : ℝ),
        (∀ f ∈ B, ∀ g : SLocalIdeleGroup ℚ ∅,
          ‖sLocalAdelicTheta ℚ ∅ f g‖ * ((sLocalIdeleNorm ℚ ∅ g : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) ≤ C) ∧
        (∀ (ω : SLocalNormOneClassGroup ℚ ∅ →ₜ* ℂˣ), ∀ f ∈ B, ∀ g : SLocalIdeleGroup ℚ ∅,
          ‖sLocalAdelicThetaChar ℚ ∅ ω f g‖ *
            ((sLocalIdeleNorm ℚ ∅ g : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) ≤ C) := by
  dsimp only
  have hB : Bornology.IsVonNBounded ℂ ({gaussianSLocalSchwartz ℚ ∅} : Set (SLocalSchwartz ℚ ∅)) :=
    Bornology.isVonNBounded_singleton (gaussianSLocalSchwartz ℚ ∅)
  have hpos := sLocalAdelicTheta_rat_gaussian_pos
  have hchar := sLocalAdelicThetaChar_rat_gaussian_ne_zero
  have hT : (0 : ℝ) < 1 / 2 := by norm_num
  have htail_pos : 0 < ‖thetaTailL1CLM ℚ ∅ hT hT (gaussianSLocalSchwartz ℚ ∅)‖ := by
    rw [norm_thetaTailL1CLM_eq, ← integral_norm_thetaWeightedTail_eq]
    have hint : Integrable
        (fun c : SLocalIdeleClassGroup ℚ ∅ ↦
          ‖thetaWeightedTail ℚ ∅ (1 / 2) (1 / 2) (gaussianSLocalSchwartz ℚ ∅) c‖)
        (sLocalClassMeasure ℚ ∅) :=
      (integrable_thetaWeightedTail hT hT (gaussianSLocalSchwartz ℚ ∅)).norm
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hint]
    let U : Set (SLocalIdeleClassGroup ℚ ∅) :=
      {c | (1 / 2 : ℝ) < ((sLocalIdeleClassNorm ℚ ∅ c : ℝ≥0) : ℝ)} ∩
      {c | 0 < ‖sLocalAdelicThetaClass ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) c‖}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const continuous_sLocalIdeleClassNorm_real).inter
        (isOpen_lt continuous_const
          (continuous_norm.comp (continuous_sLocalAdelicThetaClass _)))
    have h1U : (1 : SLocalIdeleClassGroup ℚ ∅) ∈ U := by
      refine ⟨?_, ?_⟩
      · change (1 / 2 : ℝ) < ((sLocalIdeleClassNorm ℚ ∅ 1 : ℝ≥0) : ℝ)
        rw [map_one, Units.val_one, NNReal.coe_one]
        norm_num
      · change 0 < ‖sLocalAdelicThetaClass ℚ ∅ (gaussianSLocalSchwartz ℚ ∅) (QuotientGroup.mk 1)‖
        rw [sLocalAdelicThetaClass_mk]
        exact norm_pos_iff.mpr hpos.2
    have hUsub : U ⊆ Function.support
        (fun c : SLocalIdeleClassGroup ℚ ∅ ↦
          ‖thetaWeightedTail ℚ ∅ (1 / 2) (1 / 2) (gaussianSLocalSchwartz ℚ ∅) c‖) := by
      intro c hc
      rw [Function.mem_support, ne_eq, norm_eq_zero]
      rw [thetaWeightedTail, ite_eq_left hc.1.le]
      exact smul_ne_zero (Real.rpow_pos_of_pos (sLocalIdeleClassNorm_pos c) _).ne'
        (norm_pos_iff.mp hc.2)
    exact (hUopen.measure_pos (sLocalClassMeasure ℚ ∅) ⟨1, h1U⟩).trans_le
      (measure_mono hUsub)
  obtain ⟨C, _, h1, h2⟩ := exists_uniform_bound_sLocalAdelicTheta_of_isVonNBounded hB hT
  have hCpos : 0 < C := by
    have hval := h1 (gaussianSLocalSchwartz ℚ ∅) rfl 1
    rw [map_one, Units.val_one, NNReal.coe_one, Real.one_rpow, mul_one] at hval
    exact (norm_pos_iff.mpr hpos.2).trans_le hval
  exact ⟨hB, hpos.1, hchar, htail_pos, C, hCpos, h1, h2⟩

end MainGrowthTheorems

end NumberField.AdelicTheta.Sec243
