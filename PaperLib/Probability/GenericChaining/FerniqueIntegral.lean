/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Basic
public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Fernique–Talagrand Integral Functional and $\gamma_2$ Equivalence

Develops the measure-theoretic Fernique–Talagrand majorizing measure integral
$\int_0^{\mathrm{diam}(T)} \sqrt{\log_2(1 / \mu(\overline{B}(t, \varepsilon)))}\,d\varepsilon$,
Bednorz's averaged functional, two-sided equivalence with Talagrand's $\gamma_2$ functional on
finite metric spaces, and Fernique's majorizing measure upper bound for sub-Gaussian processes.

## Main declarations

* **Fernique & Bednorz functionals**: `ferniqueIntegrand`, `ferniqueIntegral`,
  `ferniqueIntegralReal`, `bednorzFunctional`, `ferniqueIntegrand_anti`,
  `measurable_ferniqueIntegrand`, `ferniqueIntegral_Ioo_eq`, `ferniqueIntegral_Icc_eq`,
  `bednorzFunctional_dirac`, `iSup_ferniqueIntegral_eq_iSup_bednorzFunctional`.
* **Equivalence with $\gamma_2$ & Fernique upper bound**:
  `ofReal_diam_le_three_mul_iSup_ferniqueIntegral`, `ennrealGamma_two_le_three_mul_ennrealGamma2`,
  `ferniqueGammaUpperConst`, `ennrealGamma2_le_const_mul_iSup_ferniqueIntegral`,
  `ennrealGamma_two_le_const_mul_iSup_ferniqueIntegral`,
  `gammaFunctional_two_le_const_mul_iSup_ferniqueIntegral`, `ferniqueGammaLowerConst`,
  `iInf_iSup_ferniqueIntegral_le_const_mul_ennrealGamma2`, `ferniqueSubgaussianConst`,
  `integral_sup'_abs_sub_le_const_mul_iSup_ferniqueIntegral`,
  `integral_sup'_le_const_mul_iInf_iSup_ferniqueIntegral`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Fernique–Talagrand Integral Functional and Bednorz Functional -/

section FerniqueFunctional
variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- Extended-real integrand `√(log₂(1 / μ(B̄(t, ε))))`, guarded to `⊤` on zero-measure balls. -/
def ferniqueIntegrand (μ : Measure T) (t : T) (ε : ℝ) : ℝ≥0∞ :=
  if μ (Metric.closedBall t ε) = 0 then ⊤
  else ENNReal.ofReal √(Real.logb 2 (1 / μ.real (Metric.closedBall t ε)))

lemma ferniqueIntegrand_def (μ : Measure T) (t : T) (ε : ℝ) :
    ferniqueIntegrand μ t ε = if μ (Metric.closedBall t ε) = 0 then ⊤
      else ENNReal.ofReal √(Real.logb 2 (1 / μ.real (Metric.closedBall t ε))) := rfl

@[simp] theorem ferniqueIntegrand_of_measure_eq_zero {μ : Measure T} {t : T} {ε : ℝ}
    (h : μ (Metric.closedBall t ε) = 0) : ferniqueIntegrand μ t ε = ⊤ := by
  simp [ferniqueIntegrand_def, h]

@[simp] theorem ferniqueIntegrand_of_measure_ne_zero {μ : Measure T} {t : T} {ε : ℝ}
    (h : μ (Metric.closedBall t ε) ≠ 0) : ferniqueIntegrand μ t ε =
      ENNReal.ofReal √(Real.logb 2 (1 / μ.real (Metric.closedBall t ε))) := by
  simp [ferniqueIntegrand_def, h]

/-- Radius antitonicity of `ferniqueIntegrand μ t` for any measure `μ`. -/
theorem ferniqueIntegrand_anti (μ : Measure T) (t : T) : Antitone (ferniqueIntegrand μ t) := by
  intro ε₁ ε₂ hε
  have hsub := Metric.closedBall_subset_closedBall (x := t) hε
  by_cases h1 : μ (Metric.closedBall t ε₁) = 0; · simp [h1]
  have h2 : μ (Metric.closedBall t ε₂) ≠ 0 :=
    ((pos_iff_ne_zero.mpr h1).trans_le (measure_mono hsub)).ne'
  rw [ferniqueIntegrand_of_measure_ne_zero h1, ferniqueIntegrand_of_measure_ne_zero h2]
  by_cases htop2 : μ (Metric.closedBall t ε₂) = ⊤; · simp [Measure.real, htop2]
  have hr1 : 0 < μ.real (Metric.closedBall t ε₁) :=
    ENNReal.toReal_pos h1 ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr htop2)).ne
  have hr_le : μ.real (Metric.closedBall t ε₁) ≤ μ.real (Metric.closedBall t ε₂) :=
    ENNReal.toReal_mono htop2 (measure_mono hsub)
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    (Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (hr1.trans_le hr_le))
      (one_div_le_one_div_of_le hr1 hr_le)))

/-- Borel measurability of `ε ↦ ferniqueIntegrand μ t ε`. -/
theorem measurable_ferniqueIntegrand (μ : Measure T) (t : T) :
    Measurable (ferniqueIntegrand μ t) := (ferniqueIntegrand_anti μ t).measurable

/-- Extended-real Fernique–Talagrand integral
`∫⁻ ε in Ioc 0 (diam univ), ferniqueIntegrand μ t ε`. -/
def ferniqueIntegral (μ : Measure T) (t : T) : ℝ≥0∞ :=
  ∫⁻ ε in Set.Ioc 0 (Metric.diam (Set.univ : Set T)), ferniqueIntegrand μ t ε

lemma ferniqueIntegral_def (μ : Measure T) (t : T) : ferniqueIntegral μ t =
    ∫⁻ ε in Set.Ioc 0 (Metric.diam (Set.univ : Set T)), ferniqueIntegrand μ t ε := rfl

/-- Real-valued Fernique–Talagrand integral `(ferniqueIntegral μ t).toReal`. -/
def ferniqueIntegralReal (μ : Measure T) (t : T) : ℝ := (ferniqueIntegral μ t).toReal

lemma ferniqueIntegralReal_def (μ : Measure T) (t : T) :
    ferniqueIntegralReal μ t = (ferniqueIntegral μ t).toReal := rfl

/-- Integrating `ferniqueIntegrand` over `Set.Ioo 0 (diam univ)` coincides with `ferniqueIntegral`.
-/
theorem ferniqueIntegral_Ioo_eq (μ : Measure T) (t : T) :
    (∫⁻ ε in Set.Ioo 0 (Metric.diam (Set.univ : Set T)), ferniqueIntegrand μ t ε) =
      ferniqueIntegral μ t := setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc

/-- Integrating `ferniqueIntegrand` over `Set.Icc 0 (diam univ)` coincides with `ferniqueIntegral`.
-/
theorem ferniqueIntegral_Icc_eq (μ : Measure T) (t : T) :
    (∫⁻ ε in Set.Icc 0 (Metric.diam (Set.univ : Set T)), ferniqueIntegrand μ t ε) =
      ferniqueIntegral μ t := setLIntegral_congr MeasureTheory.Ioc_ae_eq_Icc.symm

@[simp] theorem ferniqueIntegral_of_diam_eq_zero {μ : Measure T} {t : T}
    (hD : Metric.diam (Set.univ : Set T) = 0) : ferniqueIntegral μ t = 0 := by
  simp [ferniqueIntegral_def, hD]

@[simp] theorem ferniqueIntegral_subsingleton [Subsingleton T] (μ : Measure T) (t : T) :
    ferniqueIntegral μ t = 0 :=
  ferniqueIntegral_of_diam_eq_zero (Metric.diam_subsingleton Set.subsingleton_of_subsingleton)

/-- Bednorz's averaged majorizing measure functional `∫⁻ t, ferniqueIntegral μ t ∂ν`. -/
def bednorzFunctional (μ ν : Measure T) : ℝ≥0∞ := ∫⁻ t, ferniqueIntegral μ t ∂ν

lemma bednorzFunctional_def (μ ν : Measure T) :
    bednorzFunctional μ ν = ∫⁻ t, ferniqueIntegral μ t ∂ν := rfl

@[simp] theorem bednorzFunctional_dirac [MeasurableSingletonClass T] (μ : Measure T) (t : T) :
    bednorzFunctional μ (Measure.dirac t) = ferniqueIntegral μ t := by
  rw [bednorzFunctional_def, lintegral_dirac]

/-- Duality between `⨆ t, ferniqueIntegral μ t` and `⨆ ν, bednorzFunctional μ ν` over probability
measures `ν`. -/
theorem iSup_ferniqueIntegral_eq_iSup_bednorzFunctional [MeasurableSingletonClass T]
    (μ : Measure T) : (⨆ t : T, ferniqueIntegral μ t) =
      ⨆ (ν : Measure T) (_ : IsProbabilityMeasure ν), bednorzFunctional μ ν :=
  le_antisymm
    (iSup_le fun t ↦ bednorzFunctional_dirac μ t ▸
      le_iSup₂_of_le (Measure.dirac t) inferInstance le_rfl)
    (iSup₂_le fun ν _ ↦ (lintegral_mono fun t ↦ le_iSup (ferniqueIntegral μ) t).trans_eq (by simp))

end FerniqueFunctional

/-! ### 2. Equivalence with Talagrand's $\gamma_2$ and Fernique's Sub-Gaussian Upper Bound -/

section GammaEquivalence

private lemma two_mul_pow_two_le_local (n : ℕ) : 2 ^ (2 ^ n) + 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ (n + 1)) := by
  rw [← two_mul, ← pow_succ']; refine Nat.pow_le_pow_right (by decide) ?_
  have := Nat.one_le_pow n 2 (by decide); rw [pow_succ, mul_two]; omega

private lemma nat_add_one_le_two_pow_local (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ k _ => have := @Nat.one_le_two_pow k; rw [pow_succ]; omega

/-- Net-versus-partition inequality: Talagrand's `ennrealGamma 2` is bounded by
`3 * ennrealGamma2` on any subset `U` for any real distance function `d`. -/
theorem ennrealGamma_two_le_three_mul_ennrealGamma2 {X : Type*} (U : Set X) (d : X → X → ℝ) :
    ennrealGamma 2 U (fun x y ↦ ENNReal.ofReal (d x y)) ≤ 3 * ennrealGamma2 U d := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  conv_rhs => rw [ennrealGamma2_def, ENNReal.mul_iInf (by simp)]
  refine le_iInf fun A ↦ ?_
  by_cases hA : IsAdmissiblePartitionSeq U A
  · simp only [hA, iInf_pos]
    let rep : Set X → X := fun S ↦ if hS : S.Nonempty then hS.some else x₀
    let F : ℕ → Finset X := fun h ↦ ((A h).filter Set.Nonempty).image rep
    let S : ℕ → Finset X := fun n ↦ Nat.rec {x₀} (fun k R ↦ R ∪ F k) n
    have hS : IsAdmissibleSeq U S := by
      rw [isAdmissibleSeq_def]
      refine ⟨fun n ↦ ?_, fun _ ↦ Finset.subset_union_left, Finset.card_singleton x₀, fun n ↦ ?_⟩
      · induction n with
        | zero => simp [S, hx₀]
        | succ k ih =>
          rw [Finset.coe_union]; refine Set.union_subset ih fun y hy ↦ ?_
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          obtain ⟨hCA, hCne⟩ := Finset.mem_filter.mp hC
          simp only [rep, dite_eq_left hCne]; exact hA.subset_self k C hCA hCne.some_mem
      · induction n with
        | zero => simp [S]
        | succ k ih =>
          have hFk : (F k).card ≤ 2 ^ (2 ^ k) := Finset.card_image_le.trans <|
            ((Finset.card_filter_le _ _).trans (hA.card_le k)).trans
              (admissibleCard_le_two_pow_two_pow k)
          exact (Finset.card_union_le _ _).trans
            ((Nat.add_le_add ih hFk).trans (two_mul_pow_two_le_local k))
    refine (ennrealGamma_le_of_isAdmissibleSeq hS).trans (iSup₂_le fun t ht ↦ ?_)
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2)) *
          (⨅ s ∈ S 0, ENNReal.ofReal (d t s)) ≤ ennrealCellCost d A t := by
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      have hle := le_tsum
        (fun h : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h t)) 0
      exact ((iInf₂_le x₀ (Finset.mem_singleton_self x₀)).trans
        (ofReal_le_quasiEDiam (hA.mem_cellOf_self 0 ht) (by rwa [hA.cellOf_zero ht]))).trans
        (by simpa [ennrealCellCost_def] using hle)
    have htail : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          (⨅ s ∈ S (n + 1), ENNReal.ofReal (d t s)) ≤ 2 * ennrealCellCost d A t := by
      rw [ennrealCellCost_def, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun n ↦ ?_
      let C := cellOf A n t; have hCne : C.Nonempty := ⟨t, hA.mem_cellOf_self n ht⟩
      have hrep_S : rep C ∈ S (n + 1) := Finset.mem_union_right _ <|
        Finset.mem_image_of_mem rep (Finset.mem_filter.mpr ⟨hA.cellOf_mem n ht, hCne⟩)
      have hrep_C : rep C ∈ C := by simp only [rep, dite_eq_left hCne]; exact hCne.some_mem
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hw : ENNReal.ofReal ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ≤
          2 * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) := by
        rw [show ((n + 1 : ℕ) : ℝ) / 2 = 1 / 2 + (n : ℝ) / 2 by push_cast; ring,
          Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow,
          ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ← ENNReal.ofReal_ofNat]
        exact mul_le_mul (ENNReal.ofReal_le_ofReal hsq2) le_rfl bot_le bot_le
      rw [← mul_assoc]
      exact mul_le_mul hw ((iInf₂_le _ hrep_S).trans
        (ofReal_le_quasiEDiam (hA.mem_cellOf_self n ht) hrep_C)) bot_le bot_le
    calc _ ≤ 1 * ennrealCellCost d A t + 2 * ennrealCellCost d A t := by
          rw [one_mul]; exact add_le_add h0 htail
      _ = 3 * ennrealCellCost d A t := by rw [← add_mul]; norm_num
      _ ≤ 3 * ⨆ x ∈ U, ennrealCellCost d A x := by gcongr; exact le_iSup₂_of_le t ht le_rfl
  · simp only [hA, iInf_false, ENNReal.mul_top (by norm_num : (3 : ℝ≥0∞) ≠ 0)]; exact le_top

private lemma ofReal_diam_eq_quasiEDiam {X : Type*} [Finite X] [PseudoMetricSpace X] (C : Set X) :
    ENNReal.ofReal (Metric.diam C) = quasiEDiam dist C := by
  rw [quasiEDiam_dist_eq, Metric.diam,
    ENNReal.ofReal_toReal (quasiEDiam_dist_eq C ▸ (quasiEDiam_lt_top_of_finite C.toFinite).ne)]

section FiniteMetricEquivalence
variable {T : Type*} [Finite T] [Nonempty T] [MetricSpace T] [MeasurableSpace T] [BorelSpace T]

/-- Diameter lower bound: `diam(T) ≤ 3 · sup_{t ∈ T} ferniqueIntegral μ t`. -/
theorem ofReal_diam_le_three_mul_iSup_ferniqueIntegral (μ : Measure T) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (Metric.diam (Set.univ : Set T)) ≤ 3 * ⨆ t : T, ferniqueIntegral μ t := by
  let _ : Fintype T := Fintype.ofFinite T; classical
  set D : ℝ := Metric.diam (Set.univ : Set T)
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := (Set.univ : Set T))) with hD0 | hDpos
  · dsimp only [D]; rw [← hD0]; simp
  obtain ⟨⟨s, t⟩, _, hmax⟩ := (Finset.univ ×ˢ Finset.univ).exists_max_image
    (fun p : T × T ↦ dist p.1 p.2) (Finset.univ_nonempty.product Finset.univ_nonempty)
  have hst_D : dist s t = D := le_antisymm
    (Metric.dist_le_diam_of_mem Set.finite_univ.isBounded trivial trivial)
    (Metric.diam_le_of_forall_dist_le dist_nonneg fun x _ y _ ↦
      hmax (x, y) (Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_univ y⟩))
  have hdisj : Disjoint (Metric.closedBall s (D / 3)) (Metric.closedBall t (D / 3)) :=
    Set.disjoint_left.mpr fun z hzs hzt ↦ by
      have h1 := Metric.mem_closedBall.mp hzs; have h2 := Metric.mem_closedBall.mp hzt
      linarith [dist_triangle_left s t z]
  have hsum_le : μ.real (Metric.closedBall s (D / 3)) + μ.real (Metric.closedBall t (D / 3)) ≤ 1 :=
    (measureReal_union hdisj Metric.isClosed_closedBall.measurableSet).symm.le.trans
      measureReal_le_one
  obtain ⟨u, hu⟩ : ∃ u : T, μ.real (Metric.closedBall u (D / 3)) ≤ 1 / 2 :=
    if hs : μ.real (Metric.closedBall s (D / 3)) ≤ 1 / 2 then ⟨s, hs⟩ else ⟨t, by linarith⟩
  have hint : ENNReal.ofReal (D / 3) ≤ ferniqueIntegral μ u :=
    calc ENNReal.ofReal (D / 3)
        = ∫⁻ _ε in Set.Ioc (0 : ℝ) (D / 3), (1 : ℝ≥0∞) := by simp [Real.volume_Ioc]
      _ ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (D / 3), ferniqueIntegrand μ u ε :=
          setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ by
            by_cases h0 : μ (Metric.closedBall u ε) = 0; · simp [h0]
            rw [ferniqueIntegrand_of_measure_ne_zero h0, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_); rw [one_pow]
            have hp : 0 < μ.real (Metric.closedBall u ε) :=
              ENNReal.toReal_pos h0 (measure_ne_top μ _)
            exact (Real.le_logb_iff_rpow_le one_lt_two (one_div_pos.mpr hp)).mpr (by
              simpa using (le_one_div zero_lt_two hp).mpr
                ((measureReal_mono (Metric.closedBall_subset_closedBall hε.2)).trans hu))
      _ ≤ ferniqueIntegral μ u := lintegral_mono_set (Set.Ioc_subset_Ioc_right (by linarith))
  calc ENNReal.ofReal D = 3 * ENNReal.ofReal (D / 3) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    _ ≤ 3 * ⨆ x : T, ferniqueIntegral μ x := by gcongr; exact hint.trans (le_iSup _ u)

/-- Universal constant `60450` in the upper bound of `ennrealGamma 2` by `ferniqueIntegral`. -/
def ferniqueGammaUpperConst : ℝ := 60450

lemma ferniqueGammaUpperConst_def : ferniqueGammaUpperConst = 60450 := rfl

lemma ferniqueGammaUpperConst_pos : 0 < ferniqueGammaUpperConst := by
  unfold ferniqueGammaUpperConst; norm_num

/-- Upper bound of `ennrealGamma2` by the uniform Fernique–Talagrand integral. -/
theorem ennrealGamma2_le_const_mul_iSup_ferniqueIntegral
    (μ : Measure T) [IsProbabilityMeasure μ] :
    ennrealGamma2 (Set.univ : Set T) dist ≤
      ENNReal.ofReal 20150 * ⨆ t : T, ferniqueIntegral μ t := by
  let _ : Fintype T := Fintype.ofFinite T; classical
  by_cases htop : ∃ t : T, ferniqueIntegral μ t = ⊤
  · obtain ⟨t, ht⟩ := htop
    have hs : (⨆ s : T, ferniqueIntegral μ s) = ⊤ := eq_top_iff.mpr (ht ▸ le_iSup _ t)
    rw [hs, ENNReal.mul_top (by simp)]; exact le_top
  push Not at htop
  set F_sup : ℝ≥0∞ := ⨆ t : T, ferniqueIntegral μ t
  have hF_ne_top : F_sup ≠ ⊤ := by
    rw [show F_sup = Finset.univ.sup (ferniqueIntegral μ) by simp [F_sup, Finset.sup_univ_eq_iSup]]
    exact ((Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).mpr fun t _ ↦
      lt_top_iff_ne_top.mpr (htop t)).ne
  let G_enn : Set T → ℝ≥0∞ := fun S ↦
    ⨆ t ∈ S, ∫⁻ ε in Set.Ioc 0 (Metric.diam S), ferniqueIntegrand μ t ε
  have hG_le : ∀ S : Set T, G_enn S ≤ F_sup := fun S ↦ iSup₂_le fun t _ ↦
    (lintegral_mono_set (Set.Ioc_subset_Ioc_right
      (Metric.diam_mono (Set.subset_univ S) Set.finite_univ.isBounded))).trans
      (le_iSup (ferniqueIntegral μ) t)
  have hG_fin : ∀ S : Set T, G_enn S ≠ ⊤ :=
    fun S ↦ ((hG_le S).trans_lt (lt_top_iff_ne_top.mpr hF_ne_top)).ne
  have hgrowth : SatisfiesGrowthCondition (dist : T → T → ℝ) Set.univ 10 (1 / 10)
      (fun _ S ↦ (G_enn S).toReal) := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ _ ↦ ENNReal.toReal_nonneg,
      fun _ S₁ S₂ _ h12 _ ↦ ENNReal.toReal_mono (hG_fin S₂) (iSup₂_le fun t ht ↦
        (lintegral_mono_set (Set.Ioc_subset_Ioc_right
          (Metric.diam_mono h12 S₂.toFinite.isBounded))).trans (le_iSup₂_of_le t (h12 ht) le_rfl)),
      fun _ _ _ _ ↦ le_rfl, fun h a ha H hHne ⟨x, _, hdist, hball⟩ ↦ ?_⟩
    let m := admissibleCard (h + 1); have hm_eq : m = 2 ^ (2 ^ (h + 1)) := admissibleCard_succ h
    have hm_ge4 : 4 ≤ m := hm_eq ▸ (show 4 = 2 ^ (2 ^ 1) by decide) ▸
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 h))
    let B : Fin m → Set T := fun i ↦ Metric.closedBall (x i) (2 * a / 5)
    have hB_disj : Pairwise fun i j : Fin m ↦ Disjoint (B i) (B j) := fun i j hij ↦
      Set.disjoint_left.mpr fun z hzi hzj ↦ by
        linarith [Metric.mem_closedBall.mp hzi, Metric.mem_closedBall.mp hzj,
          hdist i j hij, dist_triangle_left (x i) (x j) z]
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.univ.exists_min_image (fun i : Fin m ↦ μ.real (B i))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    have hBi₀_le : μ.real (B i₀) ≤ (m : ℝ)⁻¹ := by
      rw [← one_div]; refine (le_div_iff₀' (by exact_mod_cast (by omega : 0 < m))).mpr ?_
      calc (m : ℝ) * μ.real (B i₀) = ∑ _i : Fin m, μ.real (B i₀) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin m, μ.real (B i) := Finset.sum_le_sum fun i hi ↦ hi₀_min i hi
        _ ≤ 1 := (measureReal_biUnion_finset (fun _ _ _ _ h ↦ hB_disj h)
            (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)).symm.le.trans measureReal_le_one
    obtain ⟨t₀, ht₀_fin, ht₀_max⟩ := (Finset.univ.filter (· ∈ H i₀)).exists_max_image
      (fun t ↦ ∫⁻ ε in Set.Ioc 0 (Metric.diam (H i₀)), ferniqueIntegrand μ t ε)
      (let ⟨u, hu⟩ := hHne i₀; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)
    have ht₀ : t₀ ∈ H i₀ := (Finset.mem_filter.mp ht₀_fin).2
    have hGi₀_eq : G_enn (H i₀) =
        ∫⁻ ε in Set.Ioc 0 (Metric.diam (H i₀)), ferniqueIntegrand μ t₀ ε :=
      le_antisymm (iSup₂_le fun t ht ↦ ht₀_max t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩))
        (le_iSup₂_of_le t₀ ht₀ le_rfl)
    have hdiam_lo : Metric.diam (H i₀) ≤ a / 5 :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ by
        linarith [(hball i₀ hu).2, (hball i₀ hv).2, dist_triangle_left u v (x i₀)]
    have hdiam_hi : 3 * a / 10 ≤ Metric.diam (⋃ j, H j) := by
      let j₀ : Fin m := ⟨0, by omega⟩; let j₁ : Fin m := ⟨1, by omega⟩
      obtain ⟨u₀, hu₀⟩ := hHne j₀; obtain ⟨u₁, hu₁⟩ := hHne j₁
      have hsep01 : a ≤ dist (x j₀) (x j₁) := hdist j₀ j₁ fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [j₀, j₁] at this; omega
      have htri2 := dist_triangle u₀ u₁ (x j₁); rw [dist_comm u₁ (x j₁)] at htri2
      exact (by linarith [(hball j₀ hu₀).2, (hball j₁ hu₁).2, dist_triangle (x j₀) u₀ (x j₁)] :
        3 * a / 10 ≤ dist u₀ u₁).trans (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
          (Set.mem_iUnion.mpr ⟨j₀, hu₀⟩) (Set.mem_iUnion.mpr ⟨j₁, hu₁⟩))
    have hI₂_ge : ENNReal.ofReal ((1 / 10 : ℝ) * a * (2 : ℝ) ^ ((h : ℝ) / 2)) ≤
        ∫⁻ ε in Set.Ioc (a / 5) (3 * a / 10), ferniqueIntegrand μ t₀ ε :=
      calc ENNReal.ofReal ((1 / 10 : ℝ) * a * (2 : ℝ) ^ ((h : ℝ) / 2))
          = ∫⁻ _ε in Set.Ioc (a / 5) (3 * a / 10), ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) := by
            rw [setLIntegral_const, Real.volume_Ioc, show 3 * a / 10 - a / 5 = (1 / 10) * a by ring,
              ENNReal.ofReal_mul (by positivity), mul_comm]
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ by
            by_cases h0 : μ (Metric.closedBall t₀ ε) = 0; · simp [h0]
            rw [ferniqueIntegrand_of_measure_ne_zero h0]
            refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
            have hsub_B : Metric.closedBall t₀ ε ⊆ B i₀ := fun z hz ↦
              Metric.mem_closedBall.mpr <| by
                have h2 : dist t₀ (x i₀) ≤ a / 10 := dist_comm t₀ (x i₀) ▸ (hball i₀ ht₀).2
                linarith [Metric.mem_closedBall.mp hz, dist_triangle z t₀ (x i₀), hε.2]
            have hpos : 0 < μ.real (Metric.closedBall t₀ ε) :=
              ENNReal.toReal_pos h0 (measure_ne_top μ _)
            have hdiv_ge : (m : ℝ) ≤ 1 / μ.real (Metric.closedBall t₀ ε) := by
              rw [one_div]; exact (le_inv_comm₀ (by exact_mod_cast (by omega : 0 < m)) hpos).mpr
                ((measureReal_mono hsub_B).trans hBi₀_le)
            have hsq : ((2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 = ((2 ^ h : ℕ) : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
                show (h : ℝ) / 2 * (2 : ℕ) = (h : ℝ) by push_cast; ring, Real.rpow_natCast]
              push_cast; rfl
            rw [hsq, Real.le_logb_iff_rpow_le one_lt_two (one_div_pos.mpr hpos), Real.rpow_natCast]
            refine le_trans ?_ hdiv_ge; rw [hm_eq]; push_cast
            exact pow_le_pow_right₀ one_le_two
              (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ h))
    have henn : G_enn (H i₀) + ENNReal.ofReal ((1 / 10 : ℝ) * a * (2 : ℝ) ^ ((h : ℝ) / 2)) ≤
        G_enn (⋃ j, H j) := by
      rw [hGi₀_eq]; refine (add_le_add le_rfl hI₂_ge).trans ?_
      have hdisj_I : Disjoint (Set.Ioc 0 (Metric.diam (H i₀)))
          (Set.Ioc (a / 5) (3 * a / 10)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (h1.2.trans hdiam_lo) h2.1
      refine (lintegral_union measurableSet_Ioc hdisj_I).symm.le.trans ?_
      exact (lintegral_mono_set (Set.union_subset
        (Set.Ioc_subset_Ioc_right (hdiam_lo.trans (by linarith)))
        (Set.Ioc_subset_Ioc (by positivity) hdiam_hi))).trans
        (le_iSup₂_of_le t₀ (Set.mem_iUnion.mpr ⟨i₀, ht₀⟩) le_rfl)
    refine ⟨i₀, ?_⟩
    have hto := ENNReal.toReal_mono (hG_fin (⋃ j, H j)) henn
    rwa [ENNReal.toReal_add (hG_fin (H i₀)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hto
  have hmain := isPseudoQuasiMetric_dist.ennrealGamma2_le_of_growth hgrowth
  have hG_univ : (G_enn Set.univ).toReal ≤ F_sup.toReal := ENNReal.toReal_mono hF_ne_top (hG_le _)
  calc ennrealGamma2 (Set.univ : Set T) dist
      ≤ ENNReal.ofReal (200 * (1 ^ 2 * 10 / (1 / 10)) * (G_enn Set.univ).toReal) +
          ENNReal.ofReal (50 * 1) * quasiEDiam dist Set.univ := hmain
    _ ≤ ENNReal.ofReal (20000 * F_sup.toReal) + ENNReal.ofReal 50 * (3 * F_sup) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal (by nlinarith)) ?_
        rw [show (50 * 1 : ℝ) = 50 by ring, ← ofReal_diam_eq_quasiEDiam]
        gcongr; exact ofReal_diam_le_three_mul_iSup_ferniqueIntegral μ
    _ = ENNReal.ofReal 20150 * F_sup := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hF_ne_top, ← mul_assoc,
          ← add_mul, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 2; norm_num

/-- Upper bound of Talagrand's `ennrealGamma 2` by the uniform Fernique–Talagrand integral. -/
theorem ennrealGamma_two_le_const_mul_iSup_ferniqueIntegral
    (μ : Measure T) [IsProbabilityMeasure μ] :
    ennrealGamma 2 (Set.univ : Set T) (fun s t ↦ ENNReal.ofReal (dist s t)) ≤
      ENNReal.ofReal ferniqueGammaUpperConst * ⨆ t : T, ferniqueIntegral μ t := by
  calc ennrealGamma 2 (Set.univ : Set T) (fun s t ↦ ENNReal.ofReal (dist s t))
      ≤ 3 * ennrealGamma2 (Set.univ : Set T) dist :=
        ennrealGamma_two_le_three_mul_ennrealGamma2 Set.univ dist
    _ ≤ 3 * (ENNReal.ofReal 20150 * ⨆ t : T, ferniqueIntegral μ t) := by
        gcongr; exact ennrealGamma2_le_const_mul_iSup_ferniqueIntegral μ
    _ = ENNReal.ofReal ferniqueGammaUpperConst * ⨆ t : T, ferniqueIntegral μ t := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
        unfold ferniqueGammaUpperConst; norm_num

/-- Real-valued `gammaFunctional 2` upper bound by the uniform Fernique–Talagrand integral. -/
theorem gammaFunctional_two_le_const_mul_iSup_ferniqueIntegral
    (μ : Measure T) [IsProbabilityMeasure μ] (hfin : ∀ t : T, ferniqueIntegral μ t ≠ ⊤) :
    gammaFunctional 2 (Set.univ : Set T) dist ≤
      ferniqueGammaUpperConst * (⨆ t : T, ferniqueIntegral μ t).toReal := by
  let _ : Fintype T := Fintype.ofFinite T
  have hF_ne_top : (⨆ t : T, ferniqueIntegral μ t) ≠ ⊤ := by
    rw [← Finset.sup_univ_eq_iSup]
    exact ((Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).mpr fun t _ ↦
      lt_top_iff_ne_top.mpr (hfin t)).ne
  rw [gammaFunctional_def]
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_ne_top)
    (ennrealGamma_two_le_const_mul_iSup_ferniqueIntegral μ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ferniqueGammaUpperConst_pos.le] at hle

/-- Universal constant `2` in `⨅ μ, ⨆ t, ferniqueIntegral μ t ≤ 2 * ennrealGamma2`. -/
def ferniqueGammaLowerConst : ℝ := 2

lemma ferniqueGammaLowerConst_def : ferniqueGammaLowerConst = 2 := rfl

lemma ferniqueGammaLowerConst_pos : 0 < ferniqueGammaLowerConst := by
  unfold ferniqueGammaLowerConst; norm_num

/-- Upper bound of the optimal Fernique–Talagrand integral by `ennrealGamma2` via a geometric
mixture of uniform Dirac measures on partition representatives. -/
theorem iInf_iSup_ferniqueIntegral_le_const_mul_ennrealGamma2 :
    (⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t : T, ferniqueIntegral μ t) ≤
      ENNReal.ofReal ferniqueGammaLowerConst * ennrealGamma2 (Set.univ : Set T) dist := by
  let _ : Fintype T := Fintype.ofFinite T; classical
  have hCpos : 0 < ferniqueGammaLowerConst := ferniqueGammaLowerConst_pos
  conv_rhs => rw [ennrealGamma2_def, ENNReal.mul_iInf fun ht ↦ (ENNReal.ofReal_ne_top ht).elim]
  refine le_iInf fun A ↦ ?_
  by_cases hA : IsAdmissiblePartitionSeq (Set.univ : Set T) A
  · simp only [hA, iInf_pos]
    by_cases hcost_top : ∃ t : T, ennrealCellCost dist A t = ⊤
    · obtain ⟨t, ht⟩ := hcost_top
      have hsup_top : (⨆ x ∈ (Set.univ : Set T), ennrealCellCost dist A x) = ⊤ :=
        eq_top_iff.mpr (ht ▸ le_iSup₂_of_le t (Set.mem_univ t) le_rfl)
      rw [hsup_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact le_top
    push Not at hcost_top
    let t₀ : T := Classical.arbitrary T
    let rep : Set T → T := fun S ↦ if hS : S.Nonempty then hS.some else t₀
    have hA_ne : ∀ h, (A h).Nonempty := fun h ↦ ⟨cellOf A h t₀, hA.cellOf_mem h trivial⟩
    let μ_level : ℕ → Measure T := fun h ↦
      ((A h).card : ℝ≥0∞)⁻¹ • Measure.sum fun S : A h ↦ Measure.dirac (rep S.1)
    have hμ_level_prob : ∀ h, IsProbabilityMeasure (μ_level h) := fun h ↦ ⟨by
      simp only [μ_level, smul_apply, Measure.sum_apply_of_countable, measure_univ, tsum_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel
        (Nat.cast_ne_zero.mpr (hA_ne h).card_pos.ne') (ENNReal.natCast_ne_top _)⟩
    let w : ℕ → ℝ≥0∞ := fun h ↦ ((2 : ℝ≥0∞) ^ (h + 1))⁻¹
    let μ : Measure T := Measure.sum fun h ↦ w h • μ_level h
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      rw [Measure.sum_apply_of_countable]
      simp_rw [smul_apply, (hμ_level_prob _).measure_univ, smul_eq_mul, mul_one]
      have hw : ∀ h : ℕ, w h = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ h := fun h ↦ by
        dsimp only [w]
        rw [pow_succ', ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ENNReal.inv_pow]
      simp_rw [hw]; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
    refine iInf₂_le_of_le μ hμ_prob (iSup_le fun t ↦ ?_)
    let d : ℕ → ℝ := fun h ↦ Metric.diam (cellOf A h t)
    have hd_anti : Antitone d := fun _ _ hij ↦
      Metric.diam_mono (hA.cellOf_anti trivial hij) (Set.toFinite _).isBounded
    have hcov : Set.Ioc 0 (Metric.diam (Set.univ : Set T)) ⊆
        ⋃ h : ℕ, Set.Ioc (d (h + 1)) (d h) := by
      have hd_cov : ∀ n : ℕ, Set.Ioc (d n) (d 0) ⊆ ⋃ h : ℕ, Set.Ioc (d (h + 1)) (d h) := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih =>
          intro ε hε; by_cases hle : d k < ε; · exact ih ⟨hle, hε.2⟩
          exact Set.mem_iUnion.mpr ⟨k, hε.1, not_lt.mp hle⟩
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt ((ennrealCellCost dist A t).toReal / ε)
      have hd2K : d (2 * K) < ε := by
        have hterm : ENNReal.ofReal ((2 : ℝ) ^ (((2 * K : ℕ) : ℝ) / 2) * d (2 * K)) ≤
            ennrealCellCost dist A t := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_diam_eq_quasiEDiam]
          exact le_tsum (fun h : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) *
            quasiEDiam dist (cellOf A h t)) (2 * K)
        have hreal := ENNReal.toReal_mono (hcost_top t) hterm
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) Metric.diam_nonneg),
          show ((2 * K : ℕ) : ℝ) / 2 = (K : ℝ) by push_cast; ring, Real.rpow_natCast] at hreal
        have hK_pow : (K : ℝ) < (2 : ℝ) ^ K := by
          exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (nat_add_one_le_two_pow_local K)
        have h1 := (div_lt_iff₀ hε.1).mp hK
        nlinarith [ (Metric.diam_nonneg : 0 ≤ d (2 * K)) ]
      exact hd_cov (2 * K) ⟨hd2K, by dsimp only [d]; rw [hA.cellOf_zero trivial]; exact hε.2⟩
    have hint_bound : ∀ h : ℕ, ∀ ε : ℝ, d (h + 1) ≤ ε →
        ferniqueIntegrand μ t ε ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ ((h : ℝ) / 2)) := by
      intro h ε hε
      let C := cellOf A (h + 1) t; have hC_ne : C.Nonempty := ⟨t, hA.mem_cellOf_self _ trivial⟩
      have hrep_in : rep C ∈ C := by simp only [rep, dite_eq_left hC_ne]; exact hC_ne.some_mem
      have hr_ball : rep C ∈ Metric.closedBall t ε := Metric.mem_closedBall.mpr <|
        (Metric.dist_le_diam_of_mem (Set.toFinite C).isBounded hrep_in
          (hA.mem_cellOf_self _ trivial)).trans hε
      have hmeas_ge : ((2 : ℝ≥0∞) ^ (h + 2))⁻¹ * ((A (h + 1)).card : ℝ≥0∞)⁻¹ ≤
          μ (Metric.closedBall t ε) := by
        rw [Measure.sum_apply_of_countable]
        refine le_trans ?_ (le_tsum (fun k ↦ (w k • μ_level k) (Metric.closedBall t ε)) (h + 1))
        simp only [smul_apply, smul_eq_mul, w, μ_level, Measure.sum_apply_of_countable]
        have h1 : (1 : ℝ≥0∞) ≤ ∑' S : A (h + 1), Measure.dirac (rep S.1) (Metric.closedBall t ε) :=
          le_trans (by simp [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
            hr_ball]) (le_tsum (fun S : A (h + 1) ↦ Measure.dirac (rep S.1)
              (Metric.closedBall t ε)) ⟨C, hA.cellOf_mem (h + 1) trivial⟩)
        simpa using mul_le_mul_right (mul_le_mul_right h1 ((A (h + 1)).card : ℝ≥0∞)⁻¹)
          (((2 : ℝ≥0∞) ^ (h + 2))⁻¹)
      have hlb_pos : 0 < ((2 : ℝ≥0∞) ^ (h + 2))⁻¹ * ((A (h + 1)).card : ℝ≥0∞)⁻¹ :=
        ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by simp)))
          (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      have hμ_ne0 : μ (Metric.closedBall t ε) ≠ 0 := (hlb_pos.trans_le hmeas_ge).ne'
      rw [ferniqueIntegrand_of_measure_ne_zero hμ_ne0]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      have hreal_ge : (((2 : ℝ) ^ (h + 2)) * ((A (h + 1)).card : ℝ))⁻¹ ≤
          μ.real (Metric.closedBall t ε) := by
        have hto := ENNReal.toReal_mono (measure_ne_top μ _) hmeas_ge
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hto; rwa [mul_inv]
      have hden_le : (2 : ℝ) ^ (h + 2) * ((A (h + 1)).card : ℝ) ≤ (2 : ℝ) ^ (4 * 2 ^ h) := by
        have hc : ((A (h + 1)).card : ℝ) ≤ (2 : ℝ) ^ (2 ^ (h + 1)) := by
          have := hA.card_le (h + 1); rw [admissibleCard_succ] at this; exact_mod_cast this
        calc (2 : ℝ) ^ (h + 2) * ((A (h + 1)).card : ℝ)
            ≤ (2 : ℝ) ^ (h + 2) * (2 : ℝ) ^ (2 ^ (h + 1)) := by gcongr
          _ = (2 : ℝ) ^ ((h + 2) + 2 ^ (h + 1)) := (pow_add 2 _ _).symm
          _ ≤ (2 : ℝ) ^ (4 * 2 ^ h) := pow_le_pow_right₀ one_le_two <| by
              have h1 := nat_add_one_le_two_pow_local (h + 1)
              have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
              omega
      have hpos_m : 0 < μ.real (Metric.closedBall t ε) :=
        ENNReal.toReal_pos hμ_ne0 (measure_ne_top μ _)
      have hsq_rhs : (2 * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 = ((4 * 2 ^ h : ℕ) : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((h : ℝ) / 2)) 2,
          ← Real.rpow_mul zero_le_two,
          show (h : ℝ) / 2 * (2 : ℕ) = (h : ℝ) by push_cast; ring, Real.rpow_natCast]
        push_cast; ring
      rw [hsq_rhs, Real.logb_le_iff_le_rpow one_lt_two (one_div_pos.mpr hpos_m), Real.rpow_natCast]
      exact ((one_div_le hpos_m (by positivity)).mpr
        (by simpa [one_div] using hreal_ge)).trans hden_le
    calc ferniqueIntegral μ t
        ≤ ∫⁻ ε in ⋃ h : ℕ, Set.Ioc (d (h + 1)) (d h), ferniqueIntegrand μ t ε :=
          lintegral_mono_set hcov
      _ ≤ ∑' h : ℕ, ∫⁻ ε in Set.Ioc (d (h + 1)) (d h), ferniqueIntegrand μ t ε :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' h : ℕ, ENNReal.ofReal ferniqueGammaLowerConst *
            (ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam dist (cellOf A h t)) := by
          refine tsum_le_tsum fun h ↦ ?_
          calc ∫⁻ ε in Set.Ioc (d (h + 1)) (d h), ferniqueIntegrand μ t ε
              ≤ ∫⁻ _ε in Set.Ioc (d (h + 1)) (d h),
                  ENNReal.ofReal (2 * (2 : ℝ) ^ ((h : ℝ) / 2)) :=
                setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ hint_bound h ε hε.1.le
            _ = ENNReal.ofReal ((d h - d (h + 1)) * (2 * (2 : ℝ) ^ ((h : ℝ) / 2))) := by
                rw [setLIntegral_const, Real.volume_Ioc,
                  ENNReal.ofReal_mul (sub_nonneg.mpr (hd_anti (Nat.le_succ h))), mul_comm]
            _ ≤ ENNReal.ofReal (ferniqueGammaLowerConst * ((2 : ℝ) ^ ((h : ℝ) / 2) * d h)) := by
                refine ENNReal.ofReal_le_ofReal ?_; unfold ferniqueGammaLowerConst
                have : 0 ≤ d (h + 1) := Metric.diam_nonneg
                nlinarith [Real.rpow_pos_of_pos zero_lt_two ((h : ℝ) / 2)]
            _ = _ := by
                rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_mul (by positivity),
                  ofReal_diam_eq_quasiEDiam]
      _ = ENNReal.ofReal ferniqueGammaLowerConst * ennrealCellCost dist A t :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ferniqueGammaLowerConst *
            ⨆ x ∈ (Set.univ : Set T), ennrealCellCost dist A x := by
          gcongr; exact le_iSup₂_of_le t (Set.mem_univ t) le_rfl
  · simp only [hA, iInf_false, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact le_top

end FiniteMetricEquivalence

section FerniqueSubgaussian

/-- Universal constant `6 * 20150 = 120900` in Fernique's sub-Gaussian supremum bound. -/
def ferniqueSubgaussianConst : ℝ := 6 * 20150

lemma ferniqueSubgaussianConst_def : ferniqueSubgaussianConst = 6 * 20150 := rfl

lemma ferniqueSubgaussianConst_pos : 0 < ferniqueSubgaussianConst := by
  unfold ferniqueSubgaussianConst; norm_num

variable {T Ω : Type*} [Fintype T] [Nonempty T] [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace Ω]

/-- **Fernique's majorizing measure upper bound (base-point form)**. -/
theorem integral_sup'_abs_sub_le_const_mul_iSup_ferniqueIntegral
    (P : Measure Ω) [IsProbabilityMeasure P] {X : T → Ω → ℝ}
    (hInt : ∀ t : T, Integrable (X t) P)
    (htail : ∀ s t : T, ∀ u : ℝ, 0 < u →
      P.real {ω | u * dist s t < |X s ω - X t ω|} ≤ 2 * Real.exp (-u ^ 2))
    (t₀ : T) (μ : Measure T) [IsProbabilityMeasure μ]
    (hfin : ∀ t : T, ferniqueIntegral μ t ≠ ⊤) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |X t ω - X t₀ ω|) ∂P ≤
      ferniqueSubgaussianConst * (⨆ t : T, ferniqueIntegral μ t).toReal := by
  have hsg : HasSubgaussianTailOn P X ((Finset.univ : Finset T) : Set T) dist 2 :=
    fun s _ t _ u hu ↦ (htail s t u hu).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) zero_le_two
  have hF_ne_top : (⨆ t : T, ferniqueIntegral μ t) ≠ ⊤ := by
    rw [← Finset.sup_univ_eq_iSup]
    exact ((Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).mpr fun t _ ↦
      lt_top_iff_ne_top.mpr (hfin t)).ne
  have hsup := integral_sup'_abs_sub_le_six_mul_gamma2 Finset.univ_nonempty (Finset.mem_univ t₀)
    (fun t _ ↦ (hInt t).aemeasurable) hsg
    (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite Finset.univ.finite_toSet).ne
  have hgam_le : gamma2 ((Finset.univ : Finset T) : Set T) dist ≤
      20150 * (⨆ t : T, ferniqueIntegral μ t).toReal := by
    rw [gamma2_def, Finset.coe_univ]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_ne_top)
      (ennrealGamma2_le_const_mul_iSup_ferniqueIntegral μ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  unfold ferniqueSubgaussianConst; linarith

/-- **Fernique's majorizing measure upper bound (centered supremum form)**. -/
theorem integral_sup'_le_const_mul_iInf_iSup_ferniqueIntegral
    (P : Measure Ω) [IsProbabilityMeasure P] {X : T → Ω → ℝ}
    (hInt : ∀ t : T, Integrable (X t) P)
    (htail : ∀ s t : T, ∀ u : ℝ, 0 < u →
      P.real {ω | u * dist s t < |X s ω - X t ω|} ≤ 2 * Real.exp (-u ^ 2))
    (hmean : ∀ t : T, ∫ ω, X t ω ∂P = 0) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun t ↦ X t ω) ∂P ≤
      ferniqueSubgaussianConst *
        (⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t : T, ferniqueIntegral μ t).toReal := by
  let t₀ : T := Classical.arbitrary T
  have hsg : HasSubgaussianTailOn P X ((Finset.univ : Finset T) : Set T) dist 2 :=
    fun s _ t _ u hu ↦ (htail s t u hu).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) zero_le_two
  have hcentered := integral_sup'_le_six_mul_gamma2_of_centered Finset.univ_nonempty
    (Finset.mem_univ t₀) (fun t _ ↦ (hInt t).aemeasurable) (hInt t₀) (hmean t₀) hsg
    (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite Finset.univ.finite_toSet).ne
  set I_enn : ℝ≥0∞ := ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t : T, ferniqueIntegral μ t
  have hI_fin : I_enn ≠ ⊤ :=
    ((iInf_iSup_ferniqueIntegral_le_const_mul_ennrealGamma2 (T := T)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite Set.finite_univ))).ne
  have h6gam_enn : ENNReal.ofReal (6 * gamma2 ((Finset.univ : Finset T) : Set T) dist) ≤
      ENNReal.ofReal ferniqueSubgaussianConst * I_enn := by
    rw [Finset.coe_univ, ENNReal.ofReal_mul (by norm_num), gamma2_def,
      ENNReal.ofReal_toReal
        (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite Set.finite_univ).ne]
    conv_rhs => rw [ENNReal.mul_iInf fun ht ↦ (ENNReal.ofReal_ne_top ht).elim]
    refine le_iInf fun μ ↦ ?_
    by_cases hμ : IsProbabilityMeasure μ
    · simp only [hμ, iInf_pos]
      calc ENNReal.ofReal 6 * ennrealGamma2 (Set.univ : Set T) dist
          ≤ ENNReal.ofReal 6 * (ENNReal.ofReal 20150 * ⨆ t : T, ferniqueIntegral μ t) := by
            gcongr; exact ennrealGamma2_le_const_mul_iSup_ferniqueIntegral μ
        _ = ENNReal.ofReal ferniqueSubgaussianConst * ⨆ t : T, ferniqueIntegral μ t := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            unfold ferniqueSubgaussianConst; ring_nf
    · simp only [hμ, iInf_false,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr ferniqueSubgaussianConst_pos).ne']; exact le_top
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_fin) h6gam_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (gamma2_nonneg _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ferniqueSubgaussianConst_pos.le] at h1
  exact hcentered.trans h1

end FerniqueSubgaussian

end GammaEquivalence

end ProbabilityTheory
