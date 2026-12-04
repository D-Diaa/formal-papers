module

public import PaperLib.Analysis.Coagulation.SpatialSubseq

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Maximal Classical Solution and Blow-Up at Gelation for Spatial Coagulation

This module proves `thm:coag-maximal-sol-blowup`
(`Coagulation.spatialCoag_maximal_existence`): for any countable nonempty site space $S$, bounded
nonnegative interaction kernel $0 \le G(x, y) \le B$, and nonnegative initial datum
$\lambda_0$ with $0 < M_2(0)$ and $M_4(0) < \infty$, there exists a maximal classical solution
$\lambda : \mathbb{R} \times \mathbb{N}_+ \times S \to \mathbb{R}$ on $[0, t_{\mathrm{gel}})$
satisfying:

1. $\lambda_0$ preservation and lower bound $t_{\mathrm{gel}} \ge (B M_2(0))^{-1}$
   ($t_{\mathrm{gel}} = \infty$ if $B = 0$);
2. classical solution regularity together with `HasUniformFirstMomentControl`,
   `HasUniformSecondMomentControl`, `HasSizeSeriesUniformControl`, and $M_4(t) < \infty$ on
   every $[0, T)$ with $T < t_{\mathrm{gel}}$;
3. uniqueness on $[0, t_{\mathrm{gel}})$ among all solutions satisfying
   `HasUniformFirstMomentControl`, and maximality (non-extendability past $t_{\mathrm{gel}}$)
   among all solutions satisfying `HasUniformFirstMomentControl` and
   `HasUniformSecondMomentControl`;
4. blow-up of the global second moment $\lim_{t \to t_{\mathrm{gel}}^-} M_2(t) = +\infty$ whenever
   $t_{\mathrm{gel}} < \infty$.

## Main declarations

* `Coagulation.spatialCoag_maximal_existence`: existence, uniqueness, maximality, and
  gelation-time blow-up of the classical spatial coagulation solution
  (`thm:coag-maximal-sol-blowup`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section MaximalExistence

variable {S : Type*}

private def GoodSol (G : S → S → ℝ) (lam0 : ℕ+ → S → ℝ) (T : ℝ)
    (μ : ℝ → ℕ+ → S → ℝ) : Prop :=
  0 < T ∧ μ 0 = lam0 ∧ IsSpatialCoagSol G μ T ∧
    HasUniformFirstMomentControl G μ T ∧ HasUniformSecondMomentControl G μ T ∧
    HasSizeSeriesUniformControl G μ T ∧ ∀ t ∈ Ico 0 T, globalMomentENN μ 4 t < ⊤

private lemma isSpatialCoagSol_mono {G : S → S → ℝ} {T₁ T₂ : ℝ} {μ : ℝ → ℕ+ → S → ℝ}
    (hsol : IsSpatialCoagSol G μ T₂) (hT : T₁ ≤ T₂) : IsSpatialCoagSol G μ T₁ := by
  have hsub : Ico 0 T₁ ⊆ Ico 0 T₂ := Ico_subset_Ico_right hT
  exact ⟨fun t ht ↦ hsol.1 t (hsub ht), fun t ht ↦ hsol.2.1 t (hsub ht),
    fun t ht ↦ hsol.2.2.1 t (hsub ht), fun t ht ↦ hsol.2.2.2.1 t (hsub ht),
    fun t ht i x ↦ (hsol.2.2.2.2 t (hsub ht) i x).mono hsub⟩

private lemma hasUniformFirstMomentControl_mono {G : S → S → ℝ} {T₁ T₂ : ℝ} {μ : ℝ → ℕ+ → S → ℝ}
    (hA1 : HasUniformFirstMomentControl G μ T₂) (hT : T₁ ≤ T₂) :
    HasUniformFirstMomentControl G μ T₁ := by
  have hsub : Ico 0 T₁ ⊆ Ico 0 T₂ := Ico_subset_Ico_right hT
  exact ⟨fun t ht ↦ hA1.1 t (hsub ht), fun x T hT_mem ↦ hA1.2.1 x T (hsub hT_mem),
    fun x ↦ (hA1.2.2 x).mono hsub⟩

private lemma goodSol_mono {G : S → S → ℝ} {lam0 : ℕ+ → S → ℝ} {T₁ T₂ : ℝ}
    {μ : ℝ → ℕ+ → S → ℝ} (h : GoodSol G lam0 T₂ μ) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    GoodSol G lam0 T₁ μ := by
  obtain ⟨_, h0, hsol, hA1, hA2, hSz, hM4⟩ := h
  have hsub : Ico 0 T₁ ⊆ Ico 0 T₂ := Ico_subset_Ico_right hT
  refine ⟨hT₁, h0, isSpatialCoagSol_mono hsol hT, hasUniformFirstMomentControl_mono hA1 hT,
    ⟨fun t ht ↦ hA2.1 t (hsub ht), fun T hT_mem ↦ hA2.2.1 T (hsub hT_mem),
      fun x ↦ (hA2.2.2 x).mono hsub⟩, ?_, fun t ht ↦ hM4 t (hsub ht)⟩
  rw [hasSizeSeriesUniformControl_def] at hSz ⊢
  exact ⟨fun t ht ↦ hSz.1 t (hsub ht), fun T hT_mem ↦ hSz.2.1 T (hsub hT_mem),
    fun T hT_mem ↦ hSz.2.2.1 T (hsub hT_mem), fun T hT_mem ↦ hSz.2.2.2.1 T (hsub hT_mem),
    fun T hT_mem ↦ hSz.2.2.2.2.1 T (hsub hT_mem), fun T hT_mem ↦ hSz.2.2.2.2.2 T (hsub hT_mem)⟩

private lemma goodSol_eqOn {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (hIC1 : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤)
    {T₁ T₂ : ℝ} {μ₁ μ₂ : ℝ → ℕ+ → S → ℝ}
    (h₁ : GoodSol G lam0 T₁ μ₁) (h₂ : GoodSol G lam0 T₂ μ₂) :
    ∀ t ∈ Ico 0 (min T₁ T₂), ∀ i x, μ₁ t i x = μ₂ t i x := by
  have hTmin : 0 < min T₁ T₂ := lt_min h₁.1 h₂.1
  have h₁' := goodSol_mono h₁ hTmin (min_le_left T₁ T₂)
  have h₂' := goodSol_mono h₂ hTmin (min_le_right T₁ T₂)
  have hIC1_μ₁ : globalMomentENN μ₁ 1 0 < ⊤ := by
    simpa only [globalMomentENN_def, localMomentENN_def, h₁'.2.1] using hIC1
  exact eqOn_of_isSpatialCoagSol_eqOn_zero h₁'.2.2.1 h₂'.2.2.1 hG hIC1_μ₁
    h₁'.2.2.2.1 h₂'.2.2.2.1 (fun i x ↦ by rw [h₁'.2.1, h₂'.2.1])

private lemma goodSol_m2_fin {G : S → S → ℝ} {lam0 : ℕ+ → S → ℝ} {T : ℝ}
    {μ : ℝ → ℕ+ → S → ℝ} (h : GoodSol G lam0 T μ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    globalMomentENN μ 2 t < ⊤ :=
  (globalMomentENN_mono_degree (by omega : 2 ≤ 4) (fun i x ↦ h.2.2.1.1 t ht i x)).trans_lt
    (h.2.2.2.2.2.2 t ht)

private lemma spatialCoagRHS_abs_le {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam : ℝ → ℕ+ → S → ℝ} {T : ℝ} (hsol : IsSpatialCoagSol G lam T)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) {s : ℝ} (hs : s ∈ Ico 0 T) (i : ℕ+) (x : S) :
    |spatialCoagRHS G lam s i x| ≤
      ((i : ℕ) + 1) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
  have hT : 0 < T := hs.1.trans_lt hs.2
  have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
  have hnn0 : ∀ j y, 0 ≤ lam 0 j y := fun j y ↦ hsol.1 0 ⟨le_rfl, hT⟩ j y
  have hIC1_loc : ∀ y, localMomentENN lam 1 y 0 < ⊤ :=
    fun y ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne y
  have hIC1_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff hnn0).1 hIC1).2
  have hm1_t (y : S) := localMoment_one_le_init hsol hG.1 hIC1_loc hs y
  have hnn_s := fun j y ↦ hsol.1 s hs j y
  have hm1_sum (y : S) : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam s j y := by
    simpa only [pow_one] using (localMomentENN_lt_top_iff fun j ↦ hnn_s j y).1 (hm1_t y).1
  have hgain_nn : 0 ≤ spatialCoagGain G lam s i x := by
    rw [spatialCoagGain_def]
    exact tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
        (hnn_s j x)) (hnn_s (i - j) y)
  have hloss_nn : 0 ≤ spatialCoagLoss G lam s i x := by
    rw [spatialCoagLoss_def]
    exact mul_nonneg (mul_nonneg (by positivity) (hnn_s i x))
      (tsum_nonneg fun y ↦ tsum_nonneg fun j ↦
        mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn_s j y))
  have hgain_le : spatialCoagGain G lam s i x ≤
      B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
    rw [spatialCoagGain_def]
    have hpt (y : S) : (∑ j ∈ Finset.Ico (1 : ℕ+) i,
        (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam s j x * lam s (i - j) y) ≤
        B * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
      calc _ ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
              B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) :=
              Nat.cast_le.2 (Finset.mem_Ico.1 hj).2.le
            have hji : ((j : ℕ) : ℝ) / ((i : ℕ) : ℝ) ≤ 1 :=
              (div_le_one (by positivity)).2 hj_lt
            have hkj_le : (((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y ≤
                localMoment lam 1 y 0 := by
              have h1 : (((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y ≤
                  localMoment lam 1 y s := by
                rw [localMoment_def]
                simpa only [pow_one] using (hm1_sum y).le_tsum (i - j)
                  fun k _ ↦ mul_nonneg (by positivity) (hnn_s k y)
              exact h1.trans (hm1_t y).2
            have := hG.nonneg x y; have := hG.le x y
            have := hnn_s j x; have := hnn_s (i - j) y
            calc (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) *
                  (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                  G x y * lam s j x * lam s (i - j) y
                ≤ 1 * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                    B * lam s j x * lam s (i - j) y := by gcongr
              _ = B * (((j : ℕ) : ℝ) * lam s j x) *
                    ((((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y) := by ring
              _ ≤ B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by gcongr
        _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x) *
              localMoment lam 1 y 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ B * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
            have hsub : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x ≤
                localMoment lam 1 x 0 := by
              have h1 : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x ≤
                  localMoment lam 1 x s := by
                rw [localMoment_def]
                simpa only [pow_one] using (hm1_sum x).sum_le_tsum (Finset.Ico (1 : ℕ+) i)
                  fun j _ ↦ mul_nonneg (by positivity) (hnn_s j x)
              exact h1.trans (hm1_t x).2
            have hmy0 : 0 ≤ localMoment lam 1 y 0 := localMoment_nonneg fun k ↦ hnn0 k y
            gcongr
    have hsum_y : Summable fun y : S ↦ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
        (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam s j x * lam s (i - j) y :=
      (hIC1_sum.mul_left (B * localMoment lam 1 x 0)).of_nonneg_of_le
        (fun y ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
            (hnn_s j x)) (hnn_s (i - j) y)) hpt
    calc _ ≤ ∑' y : S, B * localMoment lam 1 x 0 * localMoment lam 1 y 0 :=
          hsum_y.tsum_le_tsum hpt (hIC1_sum.mul_left _)
      _ = B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
          rw [globalMoment_def, hIC1_sum.tsum_mul_left]
  have hloss_le : spatialCoagLoss G lam s i x ≤
      ((i : ℕ) : ℝ) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
    rw [spatialCoagLoss_def]
    have hix_le : ((i : ℕ) : ℝ) * lam s i x ≤ localMoment lam 1 x 0 := by
      have h1 : ((i : ℕ) : ℝ) * lam s i x ≤ localMoment lam 1 x s := by
        rw [localMoment_def]
        simpa only [pow_one] using (hm1_sum x).le_tsum i
          fun k _ ↦ mul_nonneg (by positivity) (hnn_s k x)
      exact h1.trans (hm1_t x).2
    have hpt_y (y : S) : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) ≤
        B * localMoment lam 1 y 0 := by
      have hrew : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) =
          G x y * localMoment lam 1 y s := by
        rw [localMoment_def]; simp_rw [pow_one, ← (hm1_sum y).tsum_mul_left (G x y)]
        exact tsum_congr fun j ↦ by ring
      rw [hrew]
      exact mul_le_mul (hG.le x y) (hm1_t y).2 (localMoment_nonneg fun j ↦ hnn_s j y) hB0
    have hsum_y : Summable fun y : S ↦ ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y :=
      (hIC1_sum.mul_left B).of_nonneg_of_le
        (fun y ↦ tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
          (hnn_s j y)) hpt_y
    have hdouble_le : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) ≤
        B * globalMoment lam 1 0 := by
      calc _ ≤ ∑' y : S, B * localMoment lam 1 y 0 :=
            hsum_y.tsum_le_tsum hpt_y (hIC1_sum.mul_left B)
        _ = B * globalMoment lam 1 0 := by rw [globalMoment_def, hIC1_sum.tsum_mul_left]
    have hdouble_nn : 0 ≤ ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y :=
      tsum_nonneg fun y ↦ tsum_nonneg fun j ↦
        mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn_s j y)
    calc ((i : ℕ) : ℝ) * lam s i x * _
        ≤ localMoment lam 1 x 0 * (B * globalMoment lam 1 0) :=
          mul_le_mul hix_le hdouble_le hdouble_nn (localMoment_nonneg fun j ↦ hnn0 j x)
      _ ≤ ((i : ℕ) : ℝ) * (localMoment lam 1 x 0 * (B * globalMoment lam 1 0)) := by
          have hi1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
          have hnn_rhs : 0 ≤ localMoment lam 1 x 0 * (B * globalMoment lam 1 0) :=
            mul_nonneg (localMoment_nonneg fun j ↦ hnn0 j x)
              (mul_nonneg hB0 (globalMoment_nonneg hnn0))
          exact le_mul_of_one_le_left hnn_rhs hi1
      _ = ((i : ℕ) : ℝ) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by ring
  rw [spatialCoagRHS_def]
  calc |spatialCoagGain G lam s i x - spatialCoagLoss G lam s i x|
      ≤ |spatialCoagGain G lam s i x| + |spatialCoagLoss G lam s i x| := abs_sub _ _
    _ = spatialCoagGain G lam s i x + spatialCoagLoss G lam s i x := by
        rw [abs_of_nonneg hgain_nn, abs_of_nonneg hloss_nn]
    _ ≤ B * localMoment lam 1 x 0 * globalMoment lam 1 0 +
          ((i : ℕ) : ℝ) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 :=
        add_le_add hgain_le hloss_le
    _ = ((i : ℕ) + 1) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by ring

private lemma exists_goodSol_extension_of_bddAbove [Countable S] [Nonempty S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_pos : 0 < globalMoment (fun _ ↦ lam0) 2 0)
    (hM4_glob : globalMomentENN (fun _ ↦ lam0) 4 0 < ⊤)
    {T_end : ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    (hgood : GoodSol G lam0 T_end lam)
    (hM2_bdd : ∃ C : ℝ, ∀ t ∈ Ico 0 T_end, globalMoment lam 2 t ≤ C) :
    ∃ (δ : ℝ) (lam_ext : ℝ → ℕ+ → S → ℝ),
      0 < δ ∧ GoodSol G lam0 (T_end + δ) lam_ext ∧
        ∀ t ∈ Ico 0 T_end, ∀ i x, lam_ext t i x = lam t i x := by
  obtain ⟨hTend_pos, hlam0, hsol, hA1, hA2, hSz, hM4_fin⟩ := hgood
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hIC1 : globalMomentENN lam 1 0 < ⊤ := by
    have h1 := (globalMomentENN_mono_degree (by omega : 1 ≤ 4) h0).trans_lt hM4_glob
    simpa only [globalMomentENN_def, localMomentENN_def, hlam0] using h1
  have hIC4 : globalMomentENN lam 4 0 < ⊤ := by
    simpa only [globalMomentENN_def, localMomentENN_def, hlam0] using hM4_glob
  have hIC1_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne x
  have hIC1_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff fun i y ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ i y).1 hIC1).2
  obtain ⟨C₀, hC₀⟩ := hM2_bdd
  let C : ℝ := max 0 C₀
  have hC_nn : 0 ≤ C := le_max_left 0 C₀
  have hM2_le : ∀ t ∈ Ico 0 T_end, globalMoment lam 2 t ≤ C :=
    fun t ht ↦ (hC₀ t ht).trans (le_max_right 0 C₀)
  have hM2_fin : ∀ t ∈ Ico 0 T_end, globalMomentENN lam 2 t < ⊤ :=
    fun t ht ↦ goodSol_m2_fin ⟨hTend_pos, hlam0, hsol, hA1, hA2, hSz, hM4_fin⟩ ht
  have hM2_bdd_icc : ∀ T ∈ Ico 0 T_end, BddAbove (globalMoment lam 2 '' Icc 0 T) :=
    fun T hT ↦ ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hM2_le s ⟨hs.1, hs.2.trans_lt hT.2⟩⟩
  have hM2_cont : ContinuousOn (globalMoment lam 2) (Ico 0 T_end) :=
    continuousOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSz
  let C₄ : ℝ := globalMoment lam 4 0 * Real.exp (7 * B * T_end * C)
  have hM4_le : ∀ t ∈ Ico 0 T_end, globalMoment lam 4 t ≤ C₄ := by
    intro t ht
    refine (globalMoment_four_le hsol hG hIC1 hIC4 hM2_fin hM2_bdd_icc ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (globalMoment_nonneg fun k y ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ k y)
    have hint : (∫ s in (0 : ℝ)..t, globalMoment lam 2 s) ≤ t * C := by
      have hi := intervalIntegral.integral_mono_on ht.1
        ((hM2_cont.mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (intervalIntegrable_const (μ := volume))
        fun s hs ↦ hM2_le s ⟨hs.1, hs.2.trans_lt ht.2⟩
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
    calc 7 * B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s
        ≤ 7 * B * (t * C) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ ≤ 7 * B * (T_end * C) := by gcongr; exact ht.2.le
      _ = 7 * B * T_end * C := by ring
  have hm2_le : ∀ t ∈ Ico 0 T_end, ∀ x : S,
      localMoment lam 2 x t ≤ localMoment lam 2 x 0 * Real.exp (B * T_end * C) := by
    intro t ht x
    refine (spatialCoag_local_m2_gronwall (C₀ := C) hG ht.1 ht.2 hsol
      (fun s hs y ↦ (localMoment_one_le_init hsol hG.1 hIC1_loc
        ⟨hs.1, hs.2.trans_lt ht.2⟩ y).2)
      hIC1_sum
      (fun s hs ↦ hM2_fin s ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s hs ↦ hM2_le s ⟨hs.1, hs.2.trans_lt ht.2⟩)
      hB0 x (right_mem_Icc.2 ht.1)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (localMoment_nonneg fun k ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ k x)
    have hint : (∫ s in (0 : ℝ)..t, globalMoment lam 2 s) ≤ t * C := by
      have hi := intervalIntegral.integral_mono_on ht.1
        ((hM2_cont.mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (intervalIntegrable_const (μ := volume))
        fun s hs ↦ hM2_le s ⟨hs.1, hs.2.trans_lt ht.2⟩
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
    calc B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s
        ≤ B * (t * C) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ ≤ B * (T_end * C) := by gcongr; exact ht.2.le
      _ = B * T_end * C := by ring
  have hlip : ∀ (i : ℕ+) (x : S) {t₁ t₂ : ℝ}, t₁ ∈ Ico 0 T_end → t₂ ∈ Ico 0 T_end →
      |lam t₁ i x - lam t₂ i x| ≤
        (((i : ℕ) + 1) * B * localMoment lam 1 x 0 * globalMoment lam 1 0) * |t₁ - t₂| := by
    intro i x t₁ t₂ ht₁ ht₂
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine (convex_Ico 0 T_end).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ hsol.2.2.2.2 s hs i x) (fun s hs ↦ ?_) ht₂ ht₁
    rw [Real.norm_eq_abs]
    exact spatialCoagRHS_abs_le hG hsol hIC1 hs i x
  let seq_t : ℕ → ℝ := fun n ↦ T_end - T_end / ((n : ℝ) + 2)
  have hseq_mem (n : ℕ) : seq_t n ∈ Ico 0 T_end := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < T_end / ((n : ℝ) + 2) := by positivity
    have hdiv_le : T_end / ((n : ℝ) + 2) ≤ T_end :=
      div_le_self hTend_pos.le (by linarith)
    exact ⟨by dsimp [seq_t]; linarith, by dsimp [seq_t]; linarith⟩
  have hseq_tendsto : Tendsto seq_t atTop (𝓝[<] T_end) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hseq_mem n).2⟩
    have hdiv0 : Tendsto (fun n : ℕ ↦ T_end / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq_t] using tendsto_const_nhds.sub hdiv0
  have hex_lim : ∀ (i : ℕ+) (x : S),
      ∃ l : ℝ, Tendsto (fun t ↦ lam t i x) (𝓝[<] T_end) (𝓝 l) := by
    intro i x
    let L : ℝ := ((i : ℕ) + 1) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 + 1
    have hL : 0 < L := by
      have : 0 ≤ ((i : ℕ) + 1) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
        have := localMoment_nonneg (k := 1) fun k ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ k x
        have := globalMoment_nonneg (k := 1) fun k y ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ k y
        positivity
      dsimp [L]; linarith
    have hL_ge : ((i : ℕ) + 1) * B * localMoment lam 1 x 0 * globalMoment lam 1 0 ≤ L := by
      dsimp [L]; linarith
    have hpair_lt : ∀ {η : ℝ}, 0 < η → ∀ {t₁ t₂ : ℝ},
        t₁ ∈ Ioo (T_end - min T_end (η / (2 * L))) T_end →
        t₂ ∈ Ioo (T_end - min T_end (η / (2 * L))) T_end →
        |lam t₁ i x - lam t₂ i x| < η := by
      intro η hη t₁ t₂ ht₁ ht₂
      have ht₁_ico : t₁ ∈ Ico 0 T_end :=
        ⟨by linarith [ht₁.1, min_le_left T_end (η / (2 * L))], ht₁.2⟩
      have ht₂_ico : t₂ ∈ Ico 0 T_end :=
        ⟨by linarith [ht₂.1, min_le_left T_end (η / (2 * L))], ht₂.2⟩
      have hd1 : |t₁ - T_end| < η / (2 * L) := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht₁.2)]
        linarith [ht₁.1, min_le_right T_end (η / (2 * L))]
      have hd2 : |t₂ - T_end| < η / (2 * L) := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht₂.2)]
        linarith [ht₂.1, min_le_right T_end (η / (2 * L))]
      have hdist : |t₁ - t₂| < η / L := by
        calc |t₁ - t₂| = |(t₁ - T_end) - (t₂ - T_end)| := by ring_nf
          _ ≤ |t₁ - T_end| + |t₂ - T_end| := abs_sub _ _
          _ < η / (2 * L) + η / (2 * L) := add_lt_add hd1 hd2
          _ = η / L := by field_simp; norm_num
      calc |lam t₁ i x - lam t₂ i x|
          ≤ (((i : ℕ) + 1) * B * localMoment lam 1 x 0 * globalMoment lam 1 0) * |t₁ - t₂| :=
            hlip i x ht₁_ico ht₂_ico
        _ ≤ L * |t₁ - t₂| := mul_le_mul_of_nonneg_right hL_ge (abs_nonneg _)
        _ < L * (η / L) := mul_lt_mul_of_pos_left hdist hL
        _ = η := mul_div_cancel₀ η hL.ne'
    have hseq_c : CauchySeq (fun n ↦ lam (seq_t n) i x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let δ₀ : ℝ := min T_end (ε / (2 * L))
      have hδ₀ : 0 < δ₀ := lt_min hTend_pos (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hseq_tendsto.eventually (Ioo_mem_nhdsLT (by linarith : T_end - δ₀ < T_end)))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact hpair_lt hε (hN m hm) (hN n hn)
    refine ⟨limUnder atTop (fun n ↦ lam (seq_t n) i x), ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ₀ : ℝ := min T_end ((ε / 2) / (2 * L))
    have hδ₀ : 0 < δ₀ := lt_min hTend_pos (by positivity)
    have hev_seq := (Metric.tendsto_nhds.1 hseq_c.tendsto_limUnder (ε / 2) (half_pos hε)).and
      (hseq_tendsto.eventually (Ioo_mem_nhdsLT (by linarith : T_end - δ₀ < T_end)))
    obtain ⟨n, hn_lim, hn_ioo⟩ := hev_seq.exists
    filter_upwards [Ioo_mem_nhdsLT (by linarith : T_end - δ₀ < T_end)] with t ht
    rw [Real.dist_eq] at hn_lim ⊢
    calc |lam t i x - limUnder atTop (fun m ↦ lam (seq_t m) i x)|
        ≤ |lam t i x - lam (seq_t n) i x| +
            |lam (seq_t n) i x - limUnder atTop (fun m ↦ lam (seq_t m) i x)| :=
          abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hpair_lt (half_pos hε) ht hn_ioo) hn_lim
      _ = ε := add_halves ε
  choose lam_end hlim_end using hex_lim
  have hmem_ico_nhdsLT : Ico 0 T_end ∈ 𝓝[<] T_end := by
    filter_upwards [Ioo_mem_nhdsLT hTend_pos] with t ht
    exact ⟨ht.1.le, ht.2⟩
  have hlam_end_nn : ∀ i x, 0 ≤ lam_end i x := by
    intro i x
    refine ge_of_tendsto (hlim_end i x) ?_
    filter_upwards [hmem_ico_nhdsLT] with t ht
    exact hsol.1 t ht i x
  have hend_M4 : globalMomentENN (fun _ ↦ lam_end) 4 0 < ⊤ := by
    refine (fatou_globalMoment_le (lam_seq := fun n _ k y ↦ lam (seq_t n) k y)
      (lam := fun _ ↦ lam_end)
      (fun n k y ↦ hsol.1 (seq_t n) (hseq_mem n) k y)
      (fun k y ↦ (hlim_end k y).comp hseq_tendsto)
      (fun n ↦ hM4_fin (seq_t n) (hseq_mem n))
      (fun n ↦ hM4_le (seq_t n) (hseq_mem n))).1
  have hend_M1 : globalMomentENN (fun _ ↦ lam_end) 1 0 < ⊤ :=
    (globalMomentENN_mono_degree (by omega : 1 ≤ 4) hlam_end_nn).trans_lt hend_M4
  have hend_M2 : globalMomentENN (fun _ ↦ lam_end) 2 0 < ⊤ :=
    (globalMomentENN_mono_degree (by omega : 2 ≤ 4) hlam_end_nn).trans_lt hend_M4
  have hm1_end_eq (x : S) : localMoment (fun _ ↦ lam_end) 1 x 0 = localMoment lam 1 x 0 := by
    have hle1 : localMoment (fun _ ↦ lam_end) 1 x 0 ≤ localMoment lam 1 x 0 := by
      have hfat := fatou_localMoment_le (lam_seq := fun n _ k y ↦ lam (seq_t n) k y)
        (lam := fun _ ↦ lam_end) (x := x) (t := 0)
        (fun n k ↦ hsol.1 (seq_t n) (hseq_mem n) k x)
        (fun k ↦ (hlim_end k x).comp hseq_tendsto)
        (fun n ↦ ENNReal.lt_top_of_tsum_ne_top
          ((globalMomentENN_mono_degree (by omega : 1 ≤ 4)
            (fun k y ↦ hsol.1 (seq_t n) (hseq_mem n) k y)).trans_lt
            (hM4_fin (seq_t n) (hseq_mem n))).ne x)
        (fun n ↦ (localMoment_one_le_init hsol hG.1 hIC1_loc (hseq_mem n) x).2)
      exact hfat.2
    refine le_antisymm hle1 ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
    let K_pos : ℕ+ := ⟨max K 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)⟩
    have hK_pos_cast : C / ε < ((K_pos : ℕ) : ℝ) :=
      hK.trans_le (Nat.cast_le.2 (le_max_left K 1))
    have hK_pos_gt : (0 : ℝ) < ((K_pos : ℕ) : ℝ) := by exact_mod_cast K_pos.pos
    have htail_le : localMoment lam 1 x 0 -
        ∑ k ∈ Finset.Icc (1 : ℕ+) K_pos, ((k : ℕ) : ℝ) * lam_end k x ≤ ε := by
      have hlim_fin : Tendsto
          (fun t ↦ localMoment lam 1 x 0 -
            ∑ k ∈ Finset.Icc (1 : ℕ+) K_pos, ((k : ℕ) : ℝ) * lam t k x)
          (𝓝[<] T_end)
          (𝓝 (localMoment lam 1 x 0 -
            ∑ k ∈ Finset.Icc (1 : ℕ+) K_pos, ((k : ℕ) : ℝ) * lam_end k x)) :=
        tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ ↦
          tendsto_const_nhds.mul (hlim_end k x))
      refine le_of_tendsto hlim_fin ?_
      filter_upwards [hmem_ico_nhdsLT] with t ht
      rw [← localMoment_one_eq_init hsol hG hIC1 hA1 ht x]
      have hm1_sum := (localMomentENN_lt_top_iff fun k ↦ hsol.1 t ht k x).1
        (localMoment_one_le_init hsol hG.1 hIC1_loc ht x).1
      simp_rw [pow_one] at hm1_sum
      have hm2_loc_fin : localMomentENN lam 2 x t < ⊤ :=
        ENNReal.lt_top_of_tsum_ne_top (hM2_fin t ht).ne x
      have hm2_sum := (localMomentENN_lt_top_iff fun k ↦ hsol.1 t ht k x).1 hm2_loc_fin
      have hsplit : localMoment lam 1 x t -
          ∑ k ∈ Finset.Icc (1 : ℕ+) K_pos, ((k : ℕ) : ℝ) * lam t k x =
          ∑' k : ℕ+, if K_pos < k then ((k : ℕ) : ℝ) * lam t k x else 0 := by
        rw [localMoment_def]
        simp_rw [pow_one]
        exact tsum_sub_sum_Icc_eq_tsum_ite hm1_sum K_pos
      rw [hsplit]
      have hcompl_le : (∑' k : ℕ+, if K_pos < k then ((k : ℕ) : ℝ) * lam t k x else 0) ≤
          ((K_pos : ℕ) : ℝ)⁻¹ * localMoment lam 2 x t := by
        rw [localMoment_def, ← (hm2_sum.tsum_mul_left (((K_pos : ℕ) : ℝ)⁻¹))]
        have hite_sum : Summable fun k : ℕ+ ↦
            if K_pos < k then ((k : ℕ) : ℝ) * lam t k x else 0 := by
          refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hm1_sum
          · split_ifs
            · exact mul_nonneg (by positivity) (hsol.1 t ht k x)
            · exact le_rfl
          · split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (hsol.1 t ht k x)
        refine hite_sum.tsum_le_tsum (fun k ↦ ?_) (hm2_sum.mul_left (((K_pos : ℕ) : ℝ)⁻¹))
        split_ifs with hk_gt
        · have hk_ge : ((K_pos : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_le.2 hk_gt.le
          have hnn := hsol.1 t ht k x
          calc ((k : ℕ) : ℝ) * lam t k x
              = ((K_pos : ℕ) : ℝ)⁻¹ * (((K_pos : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam t k x)) := by
                  field_simp
            _ ≤ ((K_pos : ℕ) : ℝ)⁻¹ * (((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam t k x)) := by gcongr
            _ = ((K_pos : ℕ) : ℝ)⁻¹ * (((k : ℕ) : ℝ) ^ 2 * lam t k x) := by ring
        · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hsol.1 t ht k x))
      have hm2_le_C : localMoment lam 2 x t ≤ C := by
        have hloc_le : localMoment lam 2 x t ≤ globalMoment lam 2 t := by
          rw [globalMoment_def]
          exact ((globalMomentENN_lt_top_iff fun k y ↦ hsol.1 t ht k y).1 (hM2_fin t ht)).2.le_tsum
            x fun y _ ↦ localMoment_nonneg fun k ↦ hsol.1 t ht k y
        exact hloc_le.trans (hM2_le t ht)
      calc (∑' k : ℕ+, if K_pos < k then ((k : ℕ) : ℝ) * lam t k x else 0)
          ≤ ((K_pos : ℕ) : ℝ)⁻¹ * localMoment lam 2 x t := hcompl_le
        _ ≤ ((K_pos : ℕ) : ℝ)⁻¹ * C := mul_le_mul_of_nonneg_left hm2_le_C (by positivity)
        _ = C / ((K_pos : ℕ) : ℝ) := by ring
        _ ≤ ε := by
            rw [div_le_iff₀ hK_pos_gt]
            have : C < ε * ((K_pos : ℕ) : ℝ) := by
              have := (div_lt_iff₀ hε).1 hK_pos_cast
              linarith
            exact this.le
    have hend_sum1 := (localMomentENN_lt_top_iff fun k ↦ hlam_end_nn k x).1
      (ENNReal.lt_top_of_tsum_ne_top hend_M1.ne x)
    have hsum_le_end : ∑ k ∈ Finset.Icc (1 : ℕ+) K_pos, ((k : ℕ) : ℝ) * lam_end k x ≤
        localMoment (fun _ ↦ lam_end) 1 x 0 := by
      rw [localMoment_def]
      simpa only [pow_one] using hend_sum1.sum_le_tsum (Finset.Icc (1 : ℕ+) K_pos)
        fun k _ ↦ mul_nonneg (by positivity) (hlam_end_nn k x)
    linarith
  have hend_M2_pos : 0 < globalMoment (fun _ ↦ lam_end) 2 0 := by
    have hM1_0_pos : 0 < globalMoment lam 1 0 := by
      by_contra hle
      push Not at hle
      have hM1_0_eq : globalMoment lam 1 0 = 0 :=
        le_antisymm hle (globalMoment_nonneg fun k y ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ k y)
      have hlam0_zero : ∀ k y, lam0 k y = 0 := by
        intro k y
        have hloc_zero : localMoment lam 1 y 0 = 0 := by
          have hle_glob : localMoment lam 1 y 0 ≤ globalMoment lam 1 0 := by
            rw [globalMoment_def]
            exact hIC1_sum.le_tsum y fun z _ ↦
              localMoment_nonneg fun j ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ j z
          exact le_antisymm (hle_glob.trans_eq hM1_0_eq)
            (localMoment_nonneg fun j ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ j y)
        have hsum_y := (localMomentENN_lt_top_iff fun j ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ j y).1
          (hIC1_loc y)
        have hterm_zero : ((k : ℕ) : ℝ) * lam 0 k y = 0 := by
          have hle_loc : ((k : ℕ) : ℝ) * lam 0 k y ≤ localMoment lam 1 y 0 := by
            rw [localMoment_def]
            simpa only [pow_one] using hsum_y.le_tsum k fun j _ ↦
              mul_nonneg (by positivity) (hsol.1 0 ⟨le_rfl, hTend_pos⟩ j y)
          exact le_antisymm (hle_loc.trans_eq hloc_zero)
            (mul_nonneg (by positivity) (hsol.1 0 ⟨le_rfl, hTend_pos⟩ k y))
        have hk_ne : ((k : ℕ) : ℝ) ≠ 0 := by positivity
        have hlam_zero : lam 0 k y = 0 := (mul_eq_zero.1 hterm_zero).resolve_left hk_ne
        simpa [hlam0] using hlam_zero
      have hM2_0_zero : globalMoment (fun _ ↦ lam0) 2 0 = 0 := by
        simp [globalMoment_def, localMoment_def, hlam0_zero]
      linarith
    have hend_M1_eq : globalMoment (fun _ ↦ lam_end) 1 0 = globalMoment lam 1 0 := by
      simp only [globalMoment_def, hm1_end_eq]
    exact lt_of_lt_of_le (hend_M1_eq ▸ hM1_0_pos)
      (globalMoment_mono_degree (by omega : 1 ≤ 2) hlam_end_nn hend_M2)
  have hRHS_lim (i : ℕ+) (x : S) :
      Tendsto (fun s ↦ spatialCoagRHS G lam s i x) (𝓝[<] T_end)
        (𝓝 (spatialCoagRHS G (fun _ ↦ lam_end) 0 i x)) := by
    have hgain_lim : Tendsto (fun s ↦ spatialCoagGain G lam s i x) (𝓝[<] T_end)
        (𝓝 (spatialCoagGain G (fun _ ↦ lam_end) 0 i x)) := by
      simp only [spatialCoagGain_def]
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun y : S ↦ B * localMoment lam 1 x 0 * localMoment lam 1 y 0)
        (hIC1_sum.mul_left _) (fun y ↦ tendsto_finsetSum _ fun j _ ↦ ?_) ?_
      · exact ((tendsto_const_nhds.mul (hlim_end j x)).mul (hlim_end (i - j) y))
      · filter_upwards [hmem_ico_nhdsLT] with s hs y
        have hnn_s := fun k z ↦ hsol.1 s hs k z
        have hm1_t (z : S) := localMoment_one_le_init hsol hG.1 hIC1_loc hs z
        have hm1_sum (z : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) * lam s k z := by
          simpa only [pow_one] using (localMomentENN_lt_top_iff fun k ↦ hnn_s k z).1 (hm1_t z).1
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
            (hnn_s j x)) (hnn_s (i - j) y))]
        calc _ ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
                B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) :=
                Nat.cast_le.2 (Finset.mem_Ico.1 hj).2.le
              have hji : ((j : ℕ) : ℝ) / ((i : ℕ) : ℝ) ≤ 1 :=
                (div_le_one (by positivity)).2 hj_lt
              have hkj_le : (((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y ≤
                  localMoment lam 1 y 0 := by
                have h1 : (((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y ≤
                    localMoment lam 1 y s := by
                  rw [localMoment_def]
                  simpa only [pow_one] using (hm1_sum y).le_tsum (i - j)
                    fun k _ ↦ mul_nonneg (by positivity) (hnn_s k y)
                exact h1.trans (hm1_t y).2
              have := hG.nonneg x y; have := hG.le x y
              have := hnn_s j x; have := hnn_s (i - j) y
              calc (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) *
                    (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                    G x y * lam s j x * lam s (i - j) y
                  ≤ 1 * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                      B * lam s j x * lam s (i - j) y := by gcongr
                _ = B * (((j : ℕ) : ℝ) * lam s j x) *
                      ((((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y) := by ring
                _ ≤ B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by gcongr
          _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x) *
                localMoment lam 1 y 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ B * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
              have hsub : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x ≤
                  localMoment lam 1 x 0 := by
                have h1 : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x ≤
                    localMoment lam 1 x s := by
                  rw [localMoment_def]
                  simpa only [pow_one] using (hm1_sum x).sum_le_tsum (Finset.Ico (1 : ℕ+) i)
                    fun j _ ↦ mul_nonneg (by positivity) (hnn_s j x)
                exact h1.trans (hm1_t x).2
              have hmy0 : 0 ≤ localMoment lam 1 y 0 :=
                localMoment_nonneg fun k ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ k y
              gcongr
    have hloss_end_eq : spatialCoagLoss G (fun _ ↦ lam_end) 0 i x =
        ((i : ℕ) : ℝ) * lam_end i x * localDepletionRate G lam x := by
      rw [spatialCoagLoss_def, localDepletionRate_def]
      congr 1
      refine tsum_congr fun y ↦ ?_
      have hm1_sum := (localMomentENN_lt_top_iff fun j ↦ hlam_end_nn j y).1
        (ENNReal.lt_top_of_tsum_ne_top hend_M1.ne y)
      simp_rw [pow_one] at hm1_sum
      rw [← hm1_end_eq y, localMoment_def]
      simp_rw [pow_one]
      have hring : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam_end j y) =
          ∑' j : ℕ+, G x y * (((j : ℕ) : ℝ) * lam_end j y) := tsum_congr fun j ↦ by ring
      rw [hring, ← hm1_sum.tsum_mul_left (G x y)]
    have hloss_lim : Tendsto (fun s ↦ spatialCoagLoss G lam s i x) (𝓝[<] T_end)
        (𝓝 (spatialCoagLoss G (fun _ ↦ lam_end) 0 i x)) := by
      rw [hloss_end_eq]
      have hev : (fun s ↦ spatialCoagLoss G lam s i x) =ᶠ[𝓝[<] T_end]
          (fun s ↦ ((i : ℕ) : ℝ) * lam s i x * localDepletionRate G lam x) := by
        filter_upwards [hmem_ico_nhdsLT] with s hs
        rw [spatialCoagLoss_def, localDepletionRate_def]
        congr 1
        refine tsum_congr fun y ↦ ?_
        have hm1_sum := (localMomentENN_lt_top_iff fun j ↦ hsol.1 s hs j y).1
          (localMoment_one_le_init hsol hG.1 hIC1_loc hs y).1
        simp_rw [pow_one] at hm1_sum
        rw [← localMoment_one_eq_init hsol hG hIC1 hA1 hs y, localMoment_def]
        simp_rw [pow_one]
        have hring : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) =
            ∑' j : ℕ+, G x y * (((j : ℕ) : ℝ) * lam s j y) := tsum_congr fun j ↦ by ring
        rw [hring, ← hm1_sum.tsum_mul_left (G x y)]
      exact ((tendsto_const_nhds.mul (hlim_end i x)).mul_const _).congr' hev.symm
    simpa only [spatialCoagRHS_def] using hgain_lim.sub hloss_lim
  obtain ⟨_, lam_tail, _, htail_0, htail_nn, _, htail_sol, _, htail_M4⟩ :=
    spatialCoag_subseq_existence hG hlam_end_nn hend_M2_pos hend_M2
  let M2_end : ℝ := globalMoment (fun _ ↦ lam_end) 2 0
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < preGelThreshold B M2_end := by
    by_cases hB_eq : B = 0
    · exact ⟨1, zero_lt_one, by simp [preGelThreshold_def, hB_eq]⟩
    · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
      have hpos : 0 < (B * M2_end)⁻¹ := inv_pos.2 (mul_pos hB_pos hend_M2_pos)
      refine ⟨(B * M2_end)⁻¹ / 2, by positivity, ?_⟩
      simpa [preGelThreshold_def, hB_eq] using
        (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
  obtain ⟨htail_M34, htail_ctrl⟩ := htail_M4 hend_M4
  obtain ⟨htail_A1, htail_A2, htail_Sz⟩ := htail_ctrl δ hδ_pos hδ_lt
  have htail_sol_δ : IsSpatialCoagSol G lam_tail δ := htail_sol δ hδ_pos hδ_lt.le
  let lam_ext : ℝ → ℕ+ → S → ℝ :=
    fun t i x ↦ if t < T_end then lam t i x else lam_tail (t - T_end) i x
  have hext_lt {t : ℝ} (ht : t < T_end) : lam_ext t = lam t := by
    ext i x; simp [lam_ext, ht]
  have hext_ge {t : ℝ} (ht : T_end ≤ t) : lam_ext t = lam_tail (t - T_end) := by
    ext i x; simp [lam_ext, not_lt.2 ht]
  have hext_Tend : lam_ext T_end = lam_end := by
    rw [hext_ge le_rfl, sub_self, htail_0]
  have hRHS_ext_lt {t : ℝ} (ht : t < T_end) (i : ℕ+) (x : S) :
      spatialCoagRHS G lam_ext t i x = spatialCoagRHS G lam t i x := by
    simp [spatialCoagRHS_def, spatialCoagGain_def, spatialCoagLoss_def, hext_lt ht]
  have hRHS_ext_ge {t : ℝ} (ht : T_end ≤ t) (i : ℕ+) (x : S) :
      spatialCoagRHS G lam_ext t i x = spatialCoagRHS G lam_tail (t - T_end) i x := by
    simp [spatialCoagRHS_def, spatialCoagGain_def, spatialCoagLoss_def, hext_ge ht]
  have hext_0 : lam_ext 0 = lam0 := by
    rw [hext_lt hTend_pos, hlam0]
  have hext_sol : IsSpatialCoagSol G lam_ext (T_end + δ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht i x
      by_cases hlt : t < T_end
      · rw [hext_lt hlt]; exact hsol.1 t ⟨ht.1, hlt⟩ i x
      · push Not at hlt
        rw [hext_ge hlt]
        exact htail_sol_δ.1 (t - T_end) ⟨by linarith, by linarith [ht.2]⟩ i x
    · intro t ht i x
      by_cases hlt : t < T_end
      · rw [hext_lt hlt]; exact hsol.2.1 t ⟨ht.1, hlt⟩ i x
      · push Not at hlt
        rw [hext_ge hlt]
        exact htail_sol_δ.2.1 (t - T_end) ⟨by linarith, by linarith [ht.2]⟩ i x
    · intro t ht x y
      by_cases hlt : t < T_end
      · rw [hext_lt hlt]; exact hsol.2.2.1 t ⟨ht.1, hlt⟩ x y
      · push Not at hlt
        rw [hext_ge hlt]
        exact htail_sol_δ.2.2.1 (t - T_end) ⟨by linarith, by linarith [ht.2]⟩ x y
    · intro t ht x
      by_cases hlt : t < T_end
      · rw [hext_lt hlt]; exact hsol.2.2.2.1 t ⟨ht.1, hlt⟩ x
      · push Not at hlt
        rw [hext_ge hlt]
        exact htail_sol_δ.2.2.2.1 (t - T_end) ⟨by linarith, by linarith [ht.2]⟩ x
    · intro t ht i x
      rcases lt_trichotomy t T_end with hlt | rfl | hgt
      · have hnhds : Ico 0 T_end ∈ 𝓝[Ico 0 (T_end + δ)] t :=
          Filter.mem_of_superset (inter_mem_nhdsWithin (Ico 0 (T_end + δ)) (Iio_mem_nhds hlt))
            fun u hu ↦ ⟨hu.1.1, hu.2⟩
        have hd := (hsol.2.2.2.2 t ⟨ht.1, hlt⟩ i x).mono_of_mem_nhdsWithin hnhds
        rw [hRHS_ext_lt hlt]
        refine hd.congr_of_eventuallyEq ?_ (by rw [hext_lt hlt])
        filter_upwards [hnhds] with u hu
        rw [hext_lt hu.2]
      · have hleft : HasDerivWithinAt (fun u ↦ lam_ext u i x)
            (spatialCoagRHS G lam_ext t i x) (Iic t) t := by
          rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1
            (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (hRHS_lim i x) ε hε))
          let δ₁ : ℝ := min t ε₁
          have hδ₁ : 0 < δ₁ := lt_min hTend_pos hε₁
          filter_upwards [Ioo_mem_nhdsLT (by linarith : t - δ₁ < t)] with u hu
          have hu_pos : 0 < u := by linarith [hu.1, min_le_left t ε₁]
          let g : ℝ → ℝ := fun r ↦ if r < t then lam r i x else lam_end i x
          have hg_cont : ContinuousOn g (Icc u t) := by
            intro r hr
            rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
            · have hev_g : g =ᶠ[𝓝 r] fun s ↦ lam s i x := by
                filter_upwards [Ioo_mem_nhds (hu_pos.trans_le hr.1) hr_lt] with s hs
                simp [g, hs.2]
              have hc_lam : ContinuousAt (fun s ↦ lam s i x) r :=
                (hsol.2.2.2.2 r ⟨hu_pos.le.trans hr.1, hr_lt⟩ i x).continuousWithinAt.continuousAt
                  (Ico_mem_nhds (hu_pos.trans_le hr.1) hr_lt)
              exact (hc_lam.congr hev_g.symm).continuousWithinAt
            · rw [ContinuousWithinAt]
              have hgTend : g r = lam_end i x := by simp [g]
              rw [hgTend, Metric.tendsto_nhds]
              intro η hη
              obtain ⟨η₀, hη₀, hη_ball⟩ := Metric.mem_nhds_iff.1
                (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (hlim_end i x) η hη))
              filter_upwards [inter_mem_nhdsWithin (Icc u r) (Metric.ball_mem_nhds r hη₀)]
                with s hs
              rcases lt_or_eq_of_le hs.1.2 with hs_lt | rfl
              · simp only [g, hs_lt, ↓reduceIte]
                exact hη_ball hs.2 hs_lt
              · simp [g, hη]
          have hg_der : ∀ r ∈ Ioo u t, HasDerivAt g (spatialCoagRHS G lam r i x) r := by
            intro r hr
            have hev_g : g =ᶠ[𝓝 r] fun s ↦ lam s i x := by
              filter_upwards [Ioo_mem_nhds (hu_pos.trans hr.1) hr.2] with s hs
              simp [g, hs.2]
            have hd_lam : HasDerivAt (fun s ↦ lam s i x) (spatialCoagRHS G lam r i x) r :=
              (hsol.2.2.2.2 r ⟨(hu_pos.trans hr.1).le, hr.2⟩ i x).hasDerivAt
                (Ico_mem_nhds (hu_pos.trans hr.1) hr.2)
            exact hd_lam.congr_of_eventuallyEq hev_g
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
            (fun r ↦ spatialCoagRHS G lam r i x) hu.2 hg_cont hg_der
          have hslope_eq : (u - t)⁻¹ • (lam_ext u i x - lam_ext t i x) =
              spatialCoagRHS G lam c i x := by
            rw [smul_eq_mul, hext_lt hu.2, hext_Tend]
            have hgu : g u = lam u i x := by simp [g, hu.2]
            have hgT : g t = lam_end i x := by simp [g]
            rw [hgu, hgT] at hc_eq
            rw [hc_eq]
            have hne : u - t ≠ 0 := sub_ne_zero.2 hu.2.ne
            have hne' : t - u ≠ 0 := sub_ne_zero.2 hu.2.ne'
            field_simp [hne, hne']
            ring
          rw [slope_def_field, div_eq_inv_mul, ← smul_eq_mul, hslope_eq]
          have hc_ball : c ∈ Metric.ball t ε₁ ∧ c ∈ Iio t := by
            refine ⟨?_, hc_mem.2⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hc_mem.2)]
            linarith [hc_mem.1, hu.1, min_le_right t ε₁]
          have hRHS_Tend : spatialCoagRHS G lam_ext t i x =
              spatialCoagRHS G (fun _ ↦ lam_end) 0 i x := by
            simp [spatialCoagRHS_def, spatialCoagGain_def, spatialCoagLoss_def, hext_Tend]
          rw [hRHS_Tend]
          exact hball hc_ball.1 hc_ball.2
        have hright : HasDerivWithinAt (fun u ↦ lam_ext u i x)
            (spatialCoagRHS G lam_ext t i x) (Ici t) t := by
          have hd0 : HasDerivWithinAt (fun s ↦ lam_tail s i x)
              (spatialCoagRHS G lam_tail (t - t) i x) (Ico 0 δ) (t - t) := by
            simpa [sub_self] using htail_sol_δ.2.2.2.2 0 ⟨le_rfl, hδ_pos⟩ i x
          have hsub_der : HasDerivWithinAt (fun u : ℝ ↦ u - t) 1 (Ico t (t + δ)) t :=
            ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
          have hmaps : MapsTo (fun u : ℝ ↦ u - t) (Ico t (t + δ)) (Ico 0 δ) :=
            fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hcomp := hd0.comp (h := fun u : ℝ ↦ u - t) t hsub_der hmaps
          rw [sub_self, mul_one] at hcomp
          have hnhds : Ico t (t + δ) ∈ 𝓝[Ici t] t :=
            Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds (by linarith)))
              fun u hu ↦ ⟨hu.1, hu.2⟩
          have hcomp' := hcomp.mono_of_mem_nhdsWithin hnhds
          rw [hRHS_ext_ge le_rfl, sub_self]
          refine hcomp'.congr_of_eventuallyEq ?_ (by simp [hext_ge le_rfl])
          filter_upwards [hnhds] with u hu
          simp [hext_ge hu.1]
        have hunion := hleft.union hright
        rw [Iic_union_Ici] at hunion
        exact (hasDerivWithinAt_univ.1 hunion).hasDerivWithinAt
      · have hd_tail :=
          (htail_sol_δ.2.2.2.2 (t - T_end) ⟨by linarith, by linarith [ht.2]⟩ i x).hasDerivAt
            (Ico_mem_nhds (by linarith) (by linarith [ht.2]))
        have hcomp := hd_tail.comp t ((hasDerivAt_id t).sub_const T_end)
        rw [mul_one] at hcomp
        have hev : (fun u ↦ lam_ext u i x) =ᶠ[𝓝 t] fun u ↦ lam_tail (u - T_end) i x := by
          filter_upwards [Ioi_mem_nhds hgt] with u hu
          rw [hext_ge hu.le]
        rw [hRHS_ext_ge hgt.le]
        exact (hcomp.congr_of_eventuallyEq hev).hasDerivWithinAt
  obtain ⟨C2_tail, hC2_tail⟩ := htail_A2.2.1 (δ / 2) ⟨by positivity, half_lt_self hδ_pos⟩
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_lt_δ : δ' < δ := half_lt_self hδ_pos
  have hext_sol' : IsSpatialCoagSol G lam_ext (T_end + δ') :=
    isSpatialCoagSol_mono hext_sol (by linarith)
  let C2_tail' : ℝ := max 0 C2_tail
  have hM2_tail_le : ∀ s ∈ Ico 0 δ', globalMoment lam_tail 2 s ≤ C2_tail' := by
    intro s hs
    exact (hC2_tail ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩).trans (le_max_right 0 C2_tail)
  let C4_tail : ℝ := globalMoment (fun _ ↦ lam_end) 4 0 * Real.exp (7 * B * δ' * C2_tail')
  let C4_ext : ℝ := max C₄ C4_tail
  have hM4_ext : ∀ t ∈ Ico 0 (T_end + δ'),
      globalMomentENN lam_ext 4 t < ⊤ ∧ globalMoment lam_ext 4 t ≤ C4_ext := by
    intro t ht
    rcases lt_or_ge t T_end with hlt | hge
    · have heq4 : globalMomentENN lam_ext 4 t = globalMomentENN lam 4 t := by
        simp [globalMomentENN_def, localMomentENN_def, hext_lt hlt]
      have heq4r : globalMoment lam_ext 4 t = globalMoment lam 4 t := by
        simp [globalMoment_def, localMoment_def, hext_lt hlt]
      refine ⟨heq4 ▸ hM4_fin t ⟨ht.1, hlt⟩, ?_⟩
      rw [heq4r]
      exact (hM4_le t ⟨ht.1, hlt⟩).trans (le_max_left _ _)
    · have hsub_t : t - T_end ∈ Ico 0 δ' := ⟨by linarith, by linarith [ht.2]⟩
      have hsub_bar : ENNReal.ofReal (t - T_end) < preGelThreshold B M2_end :=
        ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 (hsub_t.2.trans hδ'_lt_δ)).trans hδ_lt
      have h4_tail := (htail_M34 (t - T_end) hsub_t.1 hsub_bar).2
      have heq4 : globalMomentENN lam_ext 4 t = globalMomentENN lam_tail 4 (t - T_end) := by
        simp [globalMomentENN_def, localMomentENN_def, hext_ge hge]
      have heq4r : globalMoment lam_ext 4 t = globalMoment lam_tail 4 (t - T_end) := by
        simp [globalMoment_def, localMoment_def, hext_ge hge]
      refine ⟨heq4 ▸ h4_tail.1, ?_⟩
      rw [heq4r]
      refine h4_tail.2.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (globalMoment_nonneg fun k y ↦ hlam_end_nn k y)).trans (le_max_right _ _))
      have hM2_cont_tail : ContinuousOn (globalMoment lam_tail 2) (Ico 0 δ) :=
        continuousOn_globalMoment_two htail_sol_δ hG
          (by simpa only [globalMomentENN_def, localMomentENN_def, htail_0] using hend_M1)
          htail_A1 htail_A2 htail_Sz
      have hint : (∫ s in (0 : ℝ)..(t - T_end), globalMoment lam_tail 2 s) ≤
          (t - T_end) * C2_tail' := by
        have hi := intervalIntegral.integral_mono_on hsub_t.1
          ((hM2_cont_tail.mono
            (Icc_subset_Ico_right (hsub_t.2.trans hδ'_lt_δ))).intervalIntegrable_of_Icc
            hsub_t.1)
          (intervalIntegrable_const (μ := volume))
          fun s hs ↦ hM2_tail_le s ⟨hs.1, hs.2.trans_lt hsub_t.2⟩
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
      have hC2_nn : 0 ≤ C2_tail' := le_max_left 0 C2_tail
      calc 7 * B * ∫ s in (0 : ℝ)..(t - T_end), globalMoment lam_tail 2 s
          ≤ 7 * B * ((t - T_end) * C2_tail') := mul_le_mul_of_nonneg_left hint (by positivity)
        _ ≤ 7 * B * (δ' * C2_tail') := by gcongr; exact hsub_t.2.le
        _ = 7 * B * δ' * C2_tail' := by ring
  have hmaj_ext : ∃ u : S → ℝ, Summable u ∧
      ∀ t ∈ Ico 0 (T_end + δ'), ∀ x : S, localMoment lam_ext 2 x t ≤ u x := by
    let fac : ℝ := max (Real.exp (B * T_end * C))
      (Real.exp (B * T_end * C) * Real.exp (B * δ' * C2_tail'))
    refine ⟨fun x ↦ localMoment lam_ext 2 x 0 * fac, ?_, fun t ht x ↦ ?_⟩
    · have hsum0 : Summable fun x : S ↦ localMoment lam_ext 2 x 0 := by
        have hM2_0_fin : globalMomentENN lam_ext 2 0 < ⊤ := by
          simpa only [globalMomentENN_def, localMomentENN_def, hext_0] using
            (globalMomentENN_mono_degree (by omega : 2 ≤ 4) h0).trans_lt hM4_glob
        exact ((globalMomentENN_lt_top_iff fun k y ↦ hext_sol'.1 0 ⟨le_rfl, by linarith⟩ k y).1
          hM2_0_fin).2
      exact hsum0.mul_right fac
    · rcases lt_or_ge t T_end with hlt | hge
      · dsimp only
        have heq2 : localMoment lam_ext 2 x t = localMoment lam 2 x t := by
          simp [localMoment_def, hext_lt hlt]
        have heq20 : localMoment lam_ext 2 x 0 = localMoment lam 2 x 0 := by
          simp [localMoment_def, hext_lt hTend_pos]
        rw [heq2, heq20]
        exact (hm2_le t ⟨ht.1, hlt⟩ x).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _)
            (localMoment_nonneg fun k ↦ hsol.1 0 ⟨le_rfl, hTend_pos⟩ k x))
      · dsimp only
        have hsub_t : t - T_end ∈ Ico 0 δ' := ⟨by linarith, by linarith [ht.2]⟩
        have heq2 : localMoment lam_ext 2 x t = localMoment lam_tail 2 x (t - T_end) := by
          simp [localMoment_def, hext_ge hge]
        have hm2_tail_gr : localMoment lam_tail 2 x (t - T_end) ≤
            localMoment (fun _ ↦ lam_end) 2 x 0 * Real.exp (B * δ' * C2_tail') := by
          have hsol_δ' : IsSpatialCoagSol G lam_tail δ' := htail_sol δ' hδ'_pos
            (((ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hδ'_lt_δ).trans hδ_lt).le
          have hgr := spatialCoag_local_m2_gronwall (C₀ := C2_tail') hG hsub_t.1 hsub_t.2 hsol_δ'
            (fun s hs y ↦ (localMoment_one_le_init hsol_δ' hG.1
              (fun z ↦ by
                simpa only [globalMomentENN_def, localMomentENN_def, htail_0] using
                  ENNReal.lt_top_of_tsum_ne_top hend_M1.ne z)
              ⟨hs.1, hs.2.trans_lt hsub_t.2⟩ y).2)
            ((globalMomentENN_lt_top_iff fun k y ↦ hsol_δ'.1 0 ⟨le_rfl, hδ'_pos⟩ k y).1
              (by simpa only [globalMomentENN_def, localMomentENN_def, htail_0] using hend_M1)).2
            (fun s hs ↦ by
              have hs' : s ∈ Ico 0 δ := ⟨hs.1, (hs.2.trans_lt hsub_t.2).trans hδ'_lt_δ⟩
              have h4s := (htail_M34 s hs'.1
                (((ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hs'.2).trans hδ_lt)).2.1
              exact (globalMomentENN_mono_degree (by omega : 2 ≤ 4)
                (fun k y ↦ htail_sol_δ.1 s hs' k y)).trans_lt h4s)
            (fun s hs ↦ hM2_tail_le s ⟨hs.1, hs.2.trans_lt hsub_t.2⟩)
            hB0 x (right_mem_Icc.2 hsub_t.1)
          have h0_eq : localMoment lam_tail 2 x 0 = localMoment (fun _ ↦ lam_end) 2 x 0 := by
            simp [localMoment_def, htail_0]
          rw [h0_eq] at hgr
          refine hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            (localMoment_nonneg fun k ↦ hlam_end_nn k x))
          have hM2_cont_tail : ContinuousOn (globalMoment lam_tail 2) (Ico 0 δ) :=
            continuousOn_globalMoment_two htail_sol_δ hG
              (by simpa only [globalMomentENN_def, localMomentENN_def, htail_0] using hend_M1)
              htail_A1 htail_A2 htail_Sz
          have hint : (∫ s in (0 : ℝ)..(t - T_end), globalMoment lam_tail 2 s) ≤
              (t - T_end) * C2_tail' := by
            have hi := intervalIntegral.integral_mono_on hsub_t.1
              ((hM2_cont_tail.mono
                (Icc_subset_Ico_right (hsub_t.2.trans hδ'_lt_δ))).intervalIntegrable_of_Icc
                hsub_t.1)
              (intervalIntegrable_const (μ := volume))
              fun s hs ↦ hM2_tail_le s ⟨hs.1, hs.2.trans_lt hsub_t.2⟩
            simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
          have hC2_nn : 0 ≤ C2_tail' := le_max_left 0 C2_tail
          calc B * ∫ s in (0 : ℝ)..(t - T_end), globalMoment lam_tail 2 s
              ≤ B * ((t - T_end) * C2_tail') := mul_le_mul_of_nonneg_left hint (by positivity)
            _ ≤ B * (δ' * C2_tail') := by gcongr; exact hsub_t.2.le
            _ = B * δ' * C2_tail' := by ring
        have hm2_end_le : localMoment (fun _ ↦ lam_end) 2 x 0 ≤
            localMoment lam_ext 2 x 0 * Real.exp (B * T_end * C) := by
          have hfat := fatou_localMoment_le (lam_seq := fun n _ k y ↦ lam (seq_t n) k y)
            (lam := fun _ ↦ lam_end) (x := x) (t := 0)
            (fun n k ↦ hsol.1 (seq_t n) (hseq_mem n) k x)
            (fun k ↦ (hlim_end k x).comp hseq_tendsto)
            (fun n ↦ ENNReal.lt_top_of_tsum_ne_top (hM2_fin (seq_t n) (hseq_mem n)).ne x)
            (fun n ↦ hm2_le (seq_t n) (hseq_mem n) x)
          have heq20 : localMoment lam_ext 2 x 0 = localMoment lam 2 x 0 := by
            simp [localMoment_def, hext_lt hTend_pos]
          rw [heq20]
          exact hfat.2
        rw [heq2]
        calc localMoment lam_tail 2 x (t - T_end)
            ≤ localMoment (fun _ ↦ lam_end) 2 x 0 * Real.exp (B * δ' * C2_tail') := hm2_tail_gr
          _ ≤ (localMoment lam_ext 2 x 0 * Real.exp (B * T_end * C)) *
                Real.exp (B * δ' * C2_tail') :=
              mul_le_mul_of_nonneg_right hm2_end_le (Real.exp_pos _).le
          _ = localMoment lam_ext 2 x 0 *
                (Real.exp (B * T_end * C) * Real.exp (B * δ' * C2_tail')) := by ring
          _ ≤ localMoment lam_ext 2 x 0 * fac :=
              mul_le_mul_of_nonneg_left (le_max_right _ _)
                (localMoment_nonneg fun k ↦ hext_sol'.1 0 ⟨le_rfl, by linarith⟩ k x)
  have hIC1_ext : globalMomentENN lam_ext 1 0 < ⊤ := by
    simpa only [globalMomentENN_def, localMomentENN_def, hext_0] using
      (globalMomentENN_mono_degree (by omega : 1 ≤ 4) h0).trans_lt hM4_glob
  have h4_bdd_ext : BddAbove (globalMoment lam_ext 4 '' Ico 0 (T_end + δ')) :=
    ⟨C4_ext, by rintro _ ⟨t, ht, rfl⟩; exact (hM4_ext t ht).2⟩
  refine ⟨δ', lam_ext, hδ'_pos,
    ⟨by linarith, hext_0, hext_sol',
      hasUniformFirstMomentControl_of_momentFour hext_sol' hG hIC1_ext
        (fun t ht ↦ (hM4_ext t ht).1) h4_bdd_ext,
      hasUniformSecondMomentControl_of_momentFour hext_sol' hG
        (fun t ht ↦ (hM4_ext t ht).1) h4_bdd_ext hmaj_ext,
      hasSizeSeriesUniformControl_of_momentFour hext_sol' hG
        (fun t ht ↦ (hM4_ext t ht).1)
        (fun T₀ hT₀ ↦ h4_bdd_ext.mono (Set.image_mono (Icc_subset_Ico_right hT₀.2)))
        (fun T₀ hT₀ ↦ ⟨hmaj_ext.choose, hmaj_ext.choose_spec.1,
          fun t ht x ↦ hmaj_ext.choose_spec.2 t ⟨ht.1, ht.2.trans_lt hT₀.2⟩ x⟩),
      fun t ht ↦ (hM4_ext t ht).1⟩,
    fun t ht i x ↦ congrFun (congrFun (hext_lt ht.2) i) x⟩

/-- **Maximal classical solution and gelation-time blow-up** (`thm:coag-maximal-sol-blowup`):
for any countable nonempty site space $S$, bounded nonnegative kernel
$0 \le G(x, y) \le B$, and nonnegative initial datum $\lambda_0$ with $0 < M_2(0)$ and
$M_4(0) < \infty$, there exists a unique maximal classical solution $\lambda$ on
$[0, t_{\mathrm{gel}})$ with
$t_{\mathrm{gel}} \ge (B M_2(0))^{-1}$ ($t_{\mathrm{gel}} = \infty$ if $B = 0$), satisfying (A1),
(A2), `HasSizeSeriesUniformControl`, and $M_4(t) < \infty$ on every $[0, T) \subset
[0, t_{\mathrm{gel}})$, uniquely determined under (A1), non-extendable past $t_{\mathrm{gel}}$
under (A1) + (A2), and blowing up as $\lim_{t \to t_{\mathrm{gel}}^-} M_2(t) = +\infty$ whenever
$t_{\mathrm{gel}} < \infty$. -/
theorem spatialCoag_maximal_existence [Countable S] [Nonempty S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_pos : 0 < globalMoment (fun _ ↦ lam0) 2 0)
    (hM4_glob : globalMomentENN (fun _ ↦ lam0) 4 0 < ⊤) :
    let M20 : ℝ := globalMoment (fun _ ↦ lam0) 2 0
    ∃ lam : ℝ → ℕ+ → S → ℝ,
      lam 0 = lam0 ∧
      preGelThreshold B M20 ≤ gelationTime lam ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < gelationTime lam →
        IsSpatialCoagSol G lam T ∧
          HasUniformFirstMomentControl G lam T ∧
          HasUniformSecondMomentControl G lam T ∧
          HasSizeSeriesUniformControl G lam T ∧
          ∀ t ∈ Ico 0 T, globalMomentENN lam 4 t < ⊤) ∧
      (∀ (T₁ : ℝ) (μ : ℝ → ℕ+ → S → ℝ),
        0 < T₁ → μ 0 = lam0 → IsSpatialCoagSol G μ T₁ →
        HasUniformFirstMomentControl G μ T₁ →
        ∀ t ∈ Ico 0 T₁, ENNReal.ofReal t < gelationTime lam →
          ∀ i x, μ t i x = lam t i x) ∧
      (∀ (T₁ : ℝ) (μ : ℝ → ℕ+ → S → ℝ),
        0 < T₁ → μ 0 = lam0 → IsSpatialCoagSol G μ T₁ →
        HasUniformFirstMomentControl G μ T₁ →
        HasUniformSecondMomentControl G μ T₁ →
        ENNReal.ofReal T₁ ≤ gelationTime lam ∧
          ∀ t ∈ Ico 0 T₁, ∀ i x, μ t i x = lam t i x) ∧
      (gelationTime lam ≠ ⊤ →
        Tendsto (fun t ↦ globalMoment lam 2 t) (𝓝[<] (gelationTime lam).toReal) atTop) := by
  intro M20
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤ :=
    (globalMomentENN_mono_degree (by omega : 2 ≤ 4) h0).trans_lt hM4_glob
  have hIC1 : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ :=
    (globalMomentENN_mono_degree (by omega : 1 ≤ 4) h0).trans_lt hM4_glob
  have hTstar_pos : 0 < preGelThreshold B M20 := preGelThreshold_pos hB0 hM2_pos
  obtain ⟨_, lam_loc, _, hloc_0, _, _, hloc_sol, _, hloc_M4⟩ :=
    spatialCoag_subseq_existence hG h0 hM2_pos hM2_glob
  obtain ⟨hloc_M34, hloc_ctrl⟩ := hloc_M4 hM4_glob
  have hgood_subseq : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < preGelThreshold B M20 →
      GoodSol G lam0 T lam_loc := by
    intro T hT_pos hT_lt
    obtain ⟨hA1, hA2, hSz⟩ := hloc_ctrl T hT_pos hT_lt
    refine ⟨hT_pos, hloc_0, hloc_sol T hT_pos hT_lt.le, hA1, hA2, hSz, fun t ht ↦ ?_⟩
    exact (hloc_M34 t ht.1 (((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht.2).trans hT_lt)).2.1
  let goodSet : Set ℝ≥0∞ :=
    {τ : ℝ≥0∞ | ∃ (T : ℝ) (μ : ℝ → ℕ+ → S → ℝ), GoodSol G lam0 T μ ∧ τ = ENNReal.ofReal T}
  let T_max : ℝ≥0∞ := sSup goodSet
  have hTstar_le_Tmax : preGelThreshold B M20 ≤ T_max := by
    by_cases hB_eq : B = 0
    · simp only [preGelThreshold_def, hB_eq, ↓reduceIte]
      refine le_of_forall_lt fun c hc ↦ ?_
      have hc_ne : c ≠ ⊤ := (hc.trans_le le_top).ne
      let T : ℝ := c.toReal + 1
      have hT_pos : 0 < T := by dsimp [T]; positivity
      have hT_mem : ENNReal.ofReal T ∈ goodSet :=
        ⟨T, lam_loc, hgood_subseq T hT_pos (by simp [preGelThreshold_def, hB_eq]), rfl⟩
      calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ne).symm
        _ < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT_pos).2 (by dsimp [T]; linarith)
        _ ≤ T_max := le_sSup hT_mem
    · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
      have hpos : 0 < (B * M20)⁻¹ := inv_pos.2 (mul_pos hB_pos hM2_pos)
      simp only [preGelThreshold_def, hB_eq, ↓reduceIte]
      refine le_of_forall_lt fun c hc ↦ ?_
      have hc_ne : c ≠ ⊤ := (hc.trans_le le_top).ne
      have hc_lt : c.toReal < (B * M20)⁻¹ :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).1
          ((ENNReal.ofReal_toReal hc_ne).symm ▸ hc)
      let T : ℝ := (c.toReal + (B * M20)⁻¹) / 2
      have hT_pos : 0 < T := by dsimp [T]; linarith [ENNReal.toReal_nonneg (a := c)]
      have hT_lt : ENNReal.ofReal T < preGelThreshold B M20 := by
        simp only [preGelThreshold_def, hB_eq, ↓reduceIte]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by dsimp [T]; linarith)
      have hT_mem : ENNReal.ofReal T ∈ goodSet :=
        ⟨T, lam_loc, hgood_subseq T hT_pos hT_lt, rfl⟩
      calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ne).symm
        _ < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT_pos).2 (by dsimp [T]; linarith)
        _ ≤ T_max := le_sSup hT_mem
  classical
  let blowupProfile : ℕ+ → S → ℝ :=
    fun i x ↦ if x = Classical.arbitrary S then ((i : ℕ) : ℝ)⁻¹ ^ 2 else 0
  let lam : ℝ → ℕ+ → S → ℝ := fun t i x ↦
    if h : ∃ (T : ℝ) (μ : ℝ → ℕ+ → S → ℝ), GoodSol G lam0 T μ ∧ t ∈ Ico 0 T then
      (Classical.choose (Classical.choose_spec h)) t i x
    else blowupProfile i x
  have hlam_eq_good {T : ℝ} {μ : ℝ → ℕ+ → S → ℝ} (hgood : GoodSol G lam0 T μ)
      {t : ℝ} (ht : t ∈ Ico 0 T) : lam t = μ t := by
    have hex : ∃ (T' : ℝ) (μ' : ℝ → ℕ+ → S → ℝ), GoodSol G lam0 T' μ' ∧ t ∈ Ico 0 T' :=
      ⟨T, μ, hgood, ht⟩
    ext i x
    simp only [lam, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    exact goodSol_eqOn hG hIC1 hspec.1 hgood t ⟨ht.1, lt_min hspec.2.2 ht.2⟩ i x
  have hex_good_of_lt_Tmax {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : ENNReal.ofReal t < T_max) :
      ∃ (T : ℝ) (μ : ℝ → ℕ+ → S → ℝ), GoodSol G lam0 T μ ∧ t ∈ Ico 0 T := by
    obtain ⟨τ, ⟨T, μ, hgood, rfl⟩, hlt⟩ := (lt_sSup_iff).1 ht_lt
    have hT_lt : t < T := (ENNReal.ofReal_lt_ofReal_iff hgood.1).1 hlt
    exact ⟨T, μ, hgood, ⟨ht0, hT_lt⟩⟩
  have hlam_0 : lam 0 = lam0 := by
    obtain ⟨T, μ, hgood, ht0⟩ :=
      hex_good_of_lt_Tmax le_rfl (by simpa using hTstar_pos.trans_le hTstar_le_Tmax)
    rw [hlam_eq_good hgood ht0, hgood.2.1]
  have hgood_lam_of_lt_Tmax : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_max → GoodSol G lam0 T lam := by
    intro T hT_pos hT_lt
    obtain ⟨T', μ', hgood', hT_in⟩ := hex_good_of_lt_Tmax hT_pos.le hT_lt
    have hsub : Ico 0 T ⊆ Ico 0 T' := Ico_subset_Ico_right hT_in.2.le
    have hmono := goodSol_mono hgood' hT_pos hT_in.2.le
    have heq_on : ∀ t ∈ Ico 0 T, lam t = μ' t := fun t ht ↦ hlam_eq_good hgood' (hsub ht)
    obtain ⟨_, h0', hsol', hA1', hA2', hSz', hM4'⟩ := hmono
    refine ⟨hT_pos, hlam_0, ?_, ?_, ?_, ?_, fun t ht ↦ ?_⟩
    · refine ⟨fun t ht i x ↦ by rw [heq_on t ht]; exact hsol'.1 t ht i x,
        fun t ht i x ↦ by simp only [heq_on t ht]; exact hsol'.2.1 t ht i x,
        fun t ht x y ↦ by simp only [heq_on t ht]; exact hsol'.2.2.1 t ht x y,
        fun t ht x ↦ by simp only [heq_on t ht]; exact hsol'.2.2.2.1 t ht x,
        fun t ht i x ↦ ?_⟩
      have hRHS_eq : spatialCoagRHS G lam t i x = spatialCoagRHS G μ' t i x := by
        simp [spatialCoagRHS_def, spatialCoagGain_def, spatialCoagLoss_def, heq_on t ht]
      rw [hRHS_eq]
      refine ((hsol'.2.2.2.2 t ht i x).congr_of_eventuallyEq ?_ (by rw [heq_on t ht]))
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [heq_on s hs]
    · refine ⟨fun t ht ↦ by simp only [localMomentENN_def, heq_on t ht]; exact hA1'.1 t ht,
        fun x T₀ hT₀ ↦ ?_, fun x ↦ ?_⟩
      · have himg : localMoment lam 2 x '' Icc 0 T₀ = localMoment μ' 2 x '' Icc 0 T₀ := by
          ext r; constructor <;> rintro ⟨s, hs, rfl⟩ <;>
            exact ⟨s, hs, by simp [localMoment_def, heq_on s ⟨hs.1, hs.2.trans_lt hT₀.2⟩]⟩
        rw [himg]; exact hA1'.2.1 x T₀ hT₀
      · refine ((hA1'.2.2 x).congr (Eventually.of_forall fun F t ht ↦
          Finset.sum_congr rfl fun y _ ↦ by simp [localMoment_def, heq_on t ht])).congr_right
          fun t ht ↦ tsum_congr fun y ↦ by simp [localMoment_def, heq_on t ht]
    · refine ⟨fun t ht ↦ by
        simp only [globalMomentENN_def, localMomentENN_def, heq_on t ht]; exact hA2'.1 t ht,
        fun T₀ hT₀ ↦ ?_, fun x ↦ ?_⟩
      · have himg : globalMoment lam 2 '' Icc 0 T₀ = globalMoment μ' 2 '' Icc 0 T₀ := by
          ext r; constructor <;> rintro ⟨s, hs, rfl⟩ <;>
            exact ⟨s, hs, by simp [globalMoment_def, localMoment_def,
              heq_on s ⟨hs.1, hs.2.trans_lt hT₀.2⟩]⟩
        rw [himg]; exact hA2'.2.1 T₀ hT₀
      · refine ((hA2'.2.2 x).congr (Eventually.of_forall fun F t ht ↦
          Finset.sum_congr rfl fun y _ ↦ by simp [localMoment_def, heq_on t ht])).congr_right
          fun t ht ↦ tsum_congr fun y ↦ by simp [localMoment_def, heq_on t ht]
    · rw [hasSizeSeriesUniformControl_def] at hSz' ⊢
      refine ⟨fun t ht x ↦ by simp only [localMomentENN_def, heq_on t ht]; exact hSz'.1 t ht x,
        fun T₀ hT₀ x ↦ ?_, fun T₀ hT₀ y ↦ ?_, fun T₀ hT₀ x ↦ ?_, fun T₀ hT₀ x ↦ ?_,
        fun T₀ hT₀ ↦ ?_⟩
      · have himg : localMoment lam 3 x '' Icc 0 T₀ = localMoment μ' 3 x '' Icc 0 T₀ := by
          ext r; constructor <;> rintro ⟨s, hs, rfl⟩ <;>
            exact ⟨s, hs, by simp [localMoment_def, heq_on s ⟨hs.1, hs.2.trans_lt hT₀.2⟩]⟩
        rw [himg]; exact hSz'.2.1 T₀ hT₀ x
      · refine ((hSz'.2.2.1 T₀ hT₀ y).congr (Eventually.of_forall fun F t ht ↦
          Finset.sum_congr rfl fun k _ ↦
            by simp [heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩])).congr_right
          fun t ht ↦ by simp [localMoment_def, heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩]
      · refine ((hSz'.2.2.2.1 T₀ hT₀ x).congr (Eventually.of_forall fun F t ht ↦
          Finset.sum_congr rfl fun k _ ↦
            by simp [heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩])).congr_right
          fun t ht ↦ by simp [localMoment_def, heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩]
      · refine ((hSz'.2.2.2.2.1 T₀ hT₀ x).congr (Eventually.of_forall fun F t ht ↦
          Finset.sum_congr rfl fun y _ ↦ by
            simp [localMoment_def, heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩])).congr_right
          fun t ht ↦ tsum_congr fun y ↦ by
            simp [localMoment_def, heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩]
      · refine ((hSz'.2.2.2.2.2 T₀ hT₀).congr (Eventually.of_forall fun F t ht ↦
          Finset.sum_congr rfl fun y _ ↦ by
            simp [localMoment_def, heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩])).congr_right
          fun t ht ↦ by
            simp [globalMoment_def, localMoment_def, heq_on t ⟨ht.1, ht.2.trans_lt hT₀.2⟩]
    · simp only [globalMomentENN_def, localMomentENN_def, heq_on t ht]
      exact hM4' t ht
  have hblowup_M2 : globalMomentENN (fun _ ↦ blowupProfile) 2 0 = ⊤ := by
    rw [eq_top_iff]
    have hnot : ¬ (globalMomentENN (fun _ ↦ blowupProfile) 2 0 < ⊤) := by
      intro hlt
      have hloc : localMomentENN (fun _ ↦ blowupProfile) 2 (Classical.arbitrary S) 0 < ⊤ :=
        ENNReal.lt_top_of_tsum_ne_top hlt.ne (Classical.arbitrary S)
      have hsum := (localMomentENN_lt_top_iff fun i ↦ by
        dsimp [blowupProfile]; split_ifs <;> positivity).1 hloc
      have hconst : (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ 2 * blowupProfile i (Classical.arbitrary S)) =
          fun _ ↦ (1 : ℝ) := by
        ext i
        simp only [blowupProfile, ↓reduceIte]
        have hi : ((i : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hi]
      rw [hconst] at hsum
      have hzero := (summable_const_iff (1 : ℝ)).1 hsum
      norm_num at hzero
    exact not_lt.1 hnot
  have hgel_eq_Tmax : gelationTime lam = T_max := by
    apply le_antisymm
    · refine gelationTime_le_of_forall fun t ht_pos hfin ↦ ?_
      by_contra hnot_le
      push Not at hnot_le
      have hno_good : ¬ ∃ (T : ℝ) (μ : ℝ → ℕ+ → S → ℝ), GoodSol G lam0 T μ ∧ t ∈ Ico 0 T := by
        rintro ⟨T, μ, hgood, ht_in⟩
        have hle1 : ENNReal.ofReal t ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal ht_in.2.le
        have hle2 : ENNReal.ofReal T ≤ T_max := le_sSup ⟨T, μ, hgood, rfl⟩
        exact not_lt.2 (hle1.trans hle2) hnot_le
      have hlam_t : lam t = blowupProfile := by
        ext i x; simp only [lam, hno_good, ↓reduceDIte]
      have htop : globalMomentENN lam 2 t = ⊤ := by
        simpa only [globalMomentENN_def, localMomentENN_def, hlam_t] using hblowup_M2
      exact hfin.ne htop
    · refine sSup_le ?_
      rintro _ ⟨T, μ, hgood, rfl⟩
      refine le_of_forall_lt fun c hc ↦ ?_
      have hc_ne : c ≠ ⊤ := (hc.trans_le le_top).ne
      have hc_lt : c.toReal < T :=
        (ENNReal.ofReal_lt_ofReal_iff hgood.1).1 ((ENNReal.ofReal_toReal hc_ne).symm ▸ hc)
      have hc_lt' : max 0 c.toReal < T := max_lt hgood.1 hc_lt
      let t : ℝ := (max 0 c.toReal + T) / 2
      have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_left 0 c.toReal, hgood.1]
      have ht_in : t ∈ Ico 0 T := ⟨ht_pos.le, by dsimp [t]; linarith⟩
      have hfin_t : globalMomentENN lam 2 t < ⊤ := by
        simpa only [globalMomentENN_def, localMomentENN_def, hlam_eq_good hgood ht_in] using
          goodSol_m2_fin hgood ht_in
      calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ne).symm
        _ < ENNReal.ofReal t :=
            (ENNReal.ofReal_lt_ofReal_iff ht_pos).2
              (by dsimp [t]; linarith [le_max_right 0 c.toReal])
        _ ≤ gelationTime lam := ofReal_le_gelationTime ht_pos hfin_t
  have hgood_lam : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < gelationTime lam → GoodSol G lam0 T lam :=
    fun T hT hlt ↦ hgood_lam_of_lt_Tmax T hT (hgel_eq_Tmax ▸ hlt)
  have huniq_A1 : ∀ (T₁ : ℝ) (μ : ℝ → ℕ+ → S → ℝ),
      0 < T₁ → μ 0 = lam0 → IsSpatialCoagSol G μ T₁ →
      HasUniformFirstMomentControl G μ T₁ →
      ∀ t ∈ Ico 0 T₁, ENNReal.ofReal t < gelationTime lam →
        ∀ i x, μ t i x = lam t i x := by
    intro T₁ μ hT₁ hμ0 hsol_μ hA1_μ t ht ht_gel i x
    obtain ⟨T₃, μ₃, hgood₃, ht_in₃⟩ := hex_good_of_lt_Tmax ht.1 (hgel_eq_Tmax ▸ ht_gel)
    let T₂ : ℝ := min ((t + T₁) / 2) ((t + T₃) / 2)
    have hT₂_pos : 0 < T₂ := lt_min (by linarith [ht.1]) (by linarith [ht.1, ht_in₃.2])
    have ht_lt_T₂ : t < T₂ := lt_min (by linarith [ht.2]) (by linarith [ht_in₃.2])
    have hT₂_le_T₁ : T₂ ≤ T₁ := (min_le_left _ _).trans (by linarith [ht.2])
    have hT₂_lt_T₃ : T₂ < T₃ := (min_le_right _ _).trans_lt (by linarith [ht_in₃.2])
    have hT₂_gel : ENNReal.ofReal T₂ < gelationTime lam :=
      ((ENNReal.ofReal_lt_ofReal_iff hgood₃.1).2 hT₂_lt_T₃).trans_le
        (hgel_eq_Tmax ▸ le_sSup ⟨T₃, μ₃, hgood₃, rfl⟩)
    exact eqOn_of_isSpatialCoagSol_eqOn_zero (isSpatialCoagSol_mono hsol_μ hT₂_le_T₁)
      (hgood_lam T₂ hT₂_pos hT₂_gel).2.2.1 hG
      (by simpa only [globalMomentENN_def, localMomentENN_def, hμ0] using hIC1)
      (hasUniformFirstMomentControl_mono hA1_μ hT₂_le_T₁)
      (hgood_lam T₂ hT₂_pos hT₂_gel).2.2.2.1
      (fun k y ↦ by rw [hμ0, hlam_0]) t ⟨ht.1, ht_lt_T₂⟩ i x
  have hblowup_gel : gelationTime lam ≠ ⊤ →
      Tendsto (fun t ↦ globalMoment lam 2 t) (𝓝[<] (gelationTime lam).toReal) atTop := by
    intro hfin_gel
    let T_end : ℝ := (gelationTime lam).toReal
    have hTend_ofReal : ENNReal.ofReal T_end = gelationTime lam := ENNReal.ofReal_toReal hfin_gel
    have hTend_pos : 0 < T_end := by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal T_end :=
        hTend_ofReal.symm ▸ (hTstar_pos.trans_le (hTstar_le_Tmax.trans_eq hgel_eq_Tmax.symm))
      exact ENNReal.ofReal_pos.1 hpos
    have hlt_all : ∀ T : ℝ, 0 < T → T < T_end → GoodSol G lam0 T lam := fun T hT hT_lt ↦
      hgood_lam T hT (hTend_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff hTend_pos).2 hT_lt)
    have hsol_Tend : IsSpatialCoagSol G lam T_end := by
      refine ⟨fun t ht ↦
          (hlt_all ((t + T_end) / 2) (by linarith [ht.1]) (by linarith [ht.2])).2.2.1.1 t
            ⟨ht.1, by linarith [ht.2]⟩,
        fun t ht ↦
          (hlt_all ((t + T_end) / 2) (by linarith [ht.1]) (by linarith [ht.2])).2.2.1.2.1 t
            ⟨ht.1, by linarith [ht.2]⟩,
        fun t ht ↦
          (hlt_all ((t + T_end) / 2) (by linarith [ht.1]) (by linarith [ht.2])).2.2.1.2.2.1 t
            ⟨ht.1, by linarith [ht.2]⟩,
        fun t ht ↦
          (hlt_all ((t + T_end) / 2) (by linarith [ht.1]) (by linarith [ht.2])).2.2.1.2.2.2.1 t
            ⟨ht.1, by linarith [ht.2]⟩,
        fun t ht i x ↦ ?_⟩
      let T' := (t + T_end) / 2
      have hT'_pos : 0 < T' := by dsimp [T']; linarith [ht.1]
      have hT'_lt : T' < T_end := by dsimp [T']; linarith [ht.2]
      have hnhds : Ico 0 T' ∈ 𝓝[Ico 0 T_end] t :=
        Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ico 0 T_end) (Iio_mem_nhds (by dsimp [T']; linarith [ht.2])))
          fun u hu ↦ ⟨hu.1.1, hu.2⟩
      exact ((hlt_all T' hT'_pos hT'_lt).2.2.1.2.2.2.2 t
        ⟨ht.1, by dsimp [T']; linarith [ht.2]⟩ i x).mono_of_mem_nhdsWithin hnhds
    have hM2_mono : MonotoneOn (globalMoment lam 2) (Ico 0 T_end) := by
      intro t₁ ht₁ t₂ ht₂ hle
      let T' := (t₂ + T_end) / 2
      have hT'_pos : 0 < T' := by dsimp [T']; linarith [ht₂.1]
      have hT'_lt : T' < T_end := by dsimp [T']; linarith [ht₂.2]
      have hg := hlt_all T' hT'_pos hT'_lt
      exact monotoneOn_globalMoment_two hg.2.2.1 hG
        (by simpa only [globalMomentENN_def, localMomentENN_def, hlam_0] using hIC1)
        hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2.1
        ⟨ht₁.1, hle.trans_lt (by dsimp [T']; linarith [ht₂.2])⟩
        ⟨ht₂.1, by dsimp [T']; linarith [ht₂.2]⟩ hle
    have hnot_bdd : ¬ ∃ C : ℝ, ∀ t ∈ Ico 0 T_end, globalMoment lam 2 t ≤ C := by
      rintro ⟨C₀, hC₀⟩
      let C : ℝ := max 0 C₀
      have hC_nn : 0 ≤ C := le_max_left 0 C₀
      have hM2_le : ∀ t ∈ Ico 0 T_end, globalMoment lam 2 t ≤ C :=
        fun t ht ↦ (hC₀ t ht).trans (le_max_right 0 C₀)
      have hM2_fin : ∀ t ∈ Ico 0 T_end, globalMomentENN lam 2 t < ⊤ := fun t ht ↦
        goodSol_m2_fin (hlt_all ((t + T_end) / 2) (by linarith [ht.1]) (by linarith [ht.2]))
          ⟨ht.1, by linarith [ht.2]⟩
      have hM2_bdd_icc : ∀ T ∈ Ico 0 T_end, BddAbove (globalMoment lam 2 '' Icc 0 T) :=
        fun T hT ↦ ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hM2_le s ⟨hs.1, hs.2.trans_lt hT.2⟩⟩
      have hIC1_lam : globalMomentENN lam 1 0 < ⊤ := by
        simpa only [globalMomentENN_def, localMomentENN_def, hlam_0] using hIC1
      have hIC4_lam : globalMomentENN lam 4 0 < ⊤ := by
        simpa only [globalMomentENN_def, localMomentENN_def, hlam_0] using hM4_glob
      have hM2_cont : ContinuousOn (globalMoment lam 2) (Ico 0 T_end) := by
        intro t ht
        let T' := (t + T_end) / 2
        have hT'_pos : 0 < T' := by dsimp [T']; linarith [ht.1]
        have hT'_lt : T' < T_end := by dsimp [T']; linarith [ht.2]
        have hg := hlt_all T' hT'_pos hT'_lt
        have hnhds : Ico 0 T' ∈ 𝓝[Ico 0 T_end] t :=
          Filter.mem_of_superset
            (inter_mem_nhdsWithin (Ico 0 T_end) (Iio_mem_nhds (by dsimp [T']; linarith [ht.2])))
            fun u hu ↦ ⟨hu.1.1, hu.2⟩
        exact (continuousOn_globalMoment_two hg.2.2.1 hG hIC1_lam hg.2.2.2.1 hg.2.2.2.2.1
          hg.2.2.2.2.2.1 t ⟨ht.1, by dsimp [T']; linarith [ht.2]⟩).mono_of_mem_nhdsWithin hnhds
      let C₄ : ℝ := globalMoment lam 4 0 * Real.exp (7 * B * T_end * C)
      have hM4_fin_Tend : ∀ t ∈ Ico 0 T_end, globalMomentENN lam 4 t < ⊤ := fun t ht ↦
        (globalMomentENN_four_le hsol_Tend hG hIC1_lam hIC4_lam hM2_fin hM2_bdd_icc ht).1
      have hM4_bdd_Tend : BddAbove (globalMoment lam 4 '' Ico 0 T_end) := by
        refine ⟨C₄, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        refine (globalMoment_four_le hsol_Tend hG hIC1_lam hIC4_lam hM2_fin hM2_bdd_icc ht).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (globalMoment_nonneg fun k y ↦ hsol_Tend.1 0 ⟨le_rfl, hTend_pos⟩ k y)
        have hint : (∫ s in (0 : ℝ)..t, globalMoment lam 2 s) ≤ t * C := by
          have hi := intervalIntegral.integral_mono_on ht.1
            ((hM2_cont.mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht.1)
            (intervalIntegrable_const (μ := volume))
            fun s hs ↦ hM2_le s ⟨hs.1, hs.2.trans_lt ht.2⟩
          simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
        calc 7 * B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s
            ≤ 7 * B * (t * C) := mul_le_mul_of_nonneg_left hint (by positivity)
          _ ≤ 7 * B * (T_end * C) := by gcongr; exact ht.2.le
          _ = 7 * B * T_end * C := by ring
      have hmaj_Tend : ∃ u : S → ℝ, Summable u ∧
          ∀ t ∈ Ico 0 T_end, ∀ x : S, localMoment lam 2 x t ≤ u x := by
        refine ⟨fun x ↦ localMoment lam 2 x 0 * Real.exp (B * T_end * C), ?_, fun t ht x ↦ ?_⟩
        · have hM2_0_fin : globalMomentENN lam 2 0 < ⊤ := by
            simpa only [globalMomentENN_def, localMomentENN_def, hlam_0] using hM2_glob
          exact (((globalMomentENN_lt_top_iff fun k y ↦ hsol_Tend.1 0 ⟨le_rfl, hTend_pos⟩ k y).1
            hM2_0_fin).2).mul_right _
        · refine (spatialCoag_local_m2_gronwall (C₀ := C) hG ht.1 ht.2 hsol_Tend
            (fun s hs y ↦ (localMoment_one_le_init hsol_Tend hG.1
              (fun z ↦ ENNReal.lt_top_of_tsum_ne_top hIC1_lam.ne z)
              ⟨hs.1, hs.2.trans_lt ht.2⟩ y).2)
            (((globalMomentENN_lt_top_iff fun k y ↦ hsol_Tend.1 0 ⟨le_rfl, hTend_pos⟩ k y).1
              hIC1_lam).2)
            (fun s hs ↦ hM2_fin s ⟨hs.1, hs.2.trans_lt ht.2⟩)
            (fun s hs ↦ hM2_le s ⟨hs.1, hs.2.trans_lt ht.2⟩)
            hB0 x (right_mem_Icc.2 ht.1)).trans ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            (localMoment_nonneg fun k ↦ hsol_Tend.1 0 ⟨le_rfl, hTend_pos⟩ k x)
          have hint : (∫ s in (0 : ℝ)..t, globalMoment lam 2 s) ≤ t * C := by
            have hi := intervalIntegral.integral_mono_on ht.1
              ((hM2_cont.mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht.1)
              (intervalIntegrable_const (μ := volume))
              fun s hs ↦ hM2_le s ⟨hs.1, hs.2.trans_lt ht.2⟩
            simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
          calc B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s
              ≤ B * (t * C) := mul_le_mul_of_nonneg_left hint hB0
            _ ≤ B * (T_end * C) := by gcongr; exact ht.2.le
            _ = B * T_end * C := by ring
      have hgood_Tend : GoodSol G lam0 T_end lam :=
        ⟨hTend_pos, hlam_0, hsol_Tend,
          hasUniformFirstMomentControl_of_momentFour hsol_Tend hG hIC1_lam
            hM4_fin_Tend hM4_bdd_Tend,
          hasUniformSecondMomentControl_of_momentFour hsol_Tend hG
            hM4_fin_Tend hM4_bdd_Tend hmaj_Tend,
          hasSizeSeriesUniformControl_of_momentFour hsol_Tend hG hM4_fin_Tend
            (fun T₀ hT₀ ↦ hM4_bdd_Tend.mono (Set.image_mono (Icc_subset_Ico_right hT₀.2)))
            (fun T₀ hT₀ ↦ ⟨hmaj_Tend.choose, hmaj_Tend.choose_spec.1,
              fun t ht x ↦ hmaj_Tend.choose_spec.2 t ⟨ht.1, ht.2.trans_lt hT₀.2⟩ x⟩),
          hM4_fin_Tend⟩
      obtain ⟨δ, lam_ext, hδ_pos, hgood_ext, _⟩ :=
        exists_goodSol_extension_of_bddAbove hG h0 hM2_pos hM4_glob hgood_Tend ⟨C, hM2_le⟩
      have hle_Tmax : ENNReal.ofReal (T_end + δ) ≤ T_max :=
        le_sSup ⟨T_end + δ, lam_ext, hgood_ext, rfl⟩
      have hlt_Tmax : T_max < ENNReal.ofReal (T_end + δ) := by
        rw [← hgel_eq_Tmax, ← hTend_ofReal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      exact not_lt.2 hle_Tmax hlt_Tmax
    rw [tendsto_atTop]
    intro M
    have hex_gt : ∃ t₀ ∈ Ico 0 T_end, M < globalMoment lam 2 t₀ := by
      by_contra h
      push Not at h
      exact hnot_bdd ⟨M, h⟩
    obtain ⟨t₀, ht₀, hM_lt⟩ := hex_gt
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    have ht_in : t ∈ Ico 0 T_end := ⟨ht₀.1.trans ht.1.le, ht.2⟩
    exact hM_lt.le.trans (hM2_mono ht₀ ht_in ht.1.le)
  have hmax_A1A2 : ∀ (T₁ : ℝ) (μ : ℝ → ℕ+ → S → ℝ),
      0 < T₁ → μ 0 = lam0 → IsSpatialCoagSol G μ T₁ →
      HasUniformFirstMomentControl G μ T₁ →
      HasUniformSecondMomentControl G μ T₁ →
      ENNReal.ofReal T₁ ≤ gelationTime lam ∧
        ∀ t ∈ Ico 0 T₁, ∀ i x, μ t i x = lam t i x := by
    intro T₁ μ hT₁ hμ0 hsol_μ hA1_μ hA2_μ
    have hle_gel : ENNReal.ofReal T₁ ≤ gelationTime lam := by
      by_contra hnot_le
      push Not at hnot_le
      have hfin_gel : gelationTime lam ≠ ⊤ := ne_top_of_lt (hnot_le.trans_le le_top)
      let T_end : ℝ := (gelationTime lam).toReal
      have hTend_ofReal : ENNReal.ofReal T_end = gelationTime lam := ENNReal.ofReal_toReal hfin_gel
      have hTend_pos : 0 < T_end := by
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal T_end :=
          hTend_ofReal.symm ▸ (hTstar_pos.trans_le (hTstar_le_Tmax.trans_eq hgel_eq_Tmax.symm))
        exact ENNReal.ofReal_pos.1 hpos
      have hTend_lt_T₁ : T_end < T₁ :=
        (ENNReal.ofReal_lt_ofReal_iff hT₁).1 (hTend_ofReal.symm ▸ hnot_le)
      obtain ⟨C, hC⟩ := hA2_μ.2.1 T_end ⟨hTend_pos.le, hTend_lt_T₁⟩
      have hlim := tendsto_atTop.1 (hblowup_gel hfin_gel) (C + 1)
      obtain ⟨t, ht_ge, ht_in⟩ := (hlim.and (Ioo_mem_nhdsLT hTend_pos)).exists
      have ht_ico : t ∈ Ico 0 T₁ := ⟨ht_in.1.le, ht_in.2.trans hTend_lt_T₁⟩
      have ht_gel : ENNReal.ofReal t < gelationTime lam :=
        hTend_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff hTend_pos).2 ht_in.2
      have heq_t : μ t = lam t := by
        ext i x
        exact huniq_A1 T₁ μ hT₁ hμ0 hsol_μ hA1_μ t ht_ico ht_gel i x
      have hM2_eq : globalMoment lam 2 t = globalMoment μ 2 t := by
        simp [globalMoment_def, localMoment_def, heq_t]
      have hle_C : globalMoment μ 2 t ≤ C := hC ⟨t, ⟨ht_in.1.le, ht_in.2.le⟩, rfl⟩
      linarith [ht_ge, hM2_eq, hle_C]
    refine ⟨hle_gel, fun t ht i x ↦ ?_⟩
    have ht_gel : ENNReal.ofReal t < gelationTime lam :=
      ((ENNReal.ofReal_lt_ofReal_iff hT₁).2 ht.2).trans_le hle_gel
    exact huniq_A1 T₁ μ hT₁ hμ0 hsol_μ hA1_μ t ht ht_gel i x
  refine ⟨lam, hlam_0, hgel_eq_Tmax ▸ hTstar_le_Tmax, fun T hT hT_lt ↦ ?_, huniq_A1, hmax_A1A2,
    hblowup_gel⟩
  obtain ⟨_, _, hsol_T, hA1_T, hA2_T, hSz_T, hM4_T⟩ := hgood_lam T hT hT_lt
  exact ⟨hsol_T, hA1_T, hA2_T, hSz_T, hM4_T⟩

end MaximalExistence

end Coagulation
