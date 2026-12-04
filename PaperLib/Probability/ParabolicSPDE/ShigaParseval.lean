/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ParabolicSPDE.ShigaSurrogate

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Parseval Identity, Environmental `ℓ²` Bounds, and Limit Bracket Integrability

This module proves (under standard Lean axioms) the Hilbert-basis Parseval identity for
`shigaLimPhi1`, uniform environmental `ℓ²` summability bounds for `shigaBoxModeH` and
`shigaLimPhi2`, `shigaFiltration`-adaptedness of `shigaBoxBracketH`, and pathwise and `L^p(P)`
integrability of the limit martingale, cylindrical integrands, and quadratic brackets for general
box-moment exponent `q : ℕ` and noise exponent `γ > 0`.

## Main results

* `PaperLib.Probability.ParabolicSPDE.hasSum_sq_integral_rpow_mul_basis`,
  `PaperLib.Probability.ParabolicSPDE.summable_sq_shigaLimPhi1`,
  `PaperLib.Probability.ParabolicSPDE.tsum_sq_shigaLimPhi1_eq_shigaLimQuad`:
  Hilbert-basis Parseval identity and `ℓ²` summability for `shigaLimPhi1`.
* `PaperLib.Probability.ParabolicSPDE.shigaBoxVal_le_boxDom`,
  `PaperLib.Probability.ParabolicSPDE.sum_sq_shigaBoxModeH_le`,
  `PaperLib.Probability.ParabolicSPDE.summable_sq_shigaBoxModeH`,
  `PaperLib.Probability.ParabolicSPDE.tendsto_sum_setIntegral_sq_shigaBoxModeH`,
  `PaperLib.Probability.ParabolicSPDE.stronglyMeasurable_shigaBoxBracketH`,
  `PaperLib.Probability.ParabolicSPDE.shigaBoxBracketH_of_mem_globalGood`,
  `PaperLib.Probability.ParabolicSPDE.summable_sq_shigaLimPhi2_of_mem_globalGood`:
  uniform environmental `ℓ²` bounds and `shigaFiltration`-adaptedness of `shigaBoxBracketH`.
* `PaperLib.Probability.ParabolicSPDE.continuous_shigaLimPhi1_of_mem_globalGood`,
  `PaperLib.Probability.ParabolicSPDE.continuous_shigaLimPhi2_of_mem_globalGood`,
  `PaperLib.Probability.ParabolicSPDE.continuous_shigaLimQuad_of_mem_globalGood`,
  `PaperLib.Probability.ParabolicSPDE.integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood`:
  pathwise time-continuity and local bracket integrability on `shigaGlobalGood u₀`.
* `PaperLib.Probability.ParabolicSPDE.memLp_shigaLimMart`,
  `PaperLib.Probability.ParabolicSPDE.memLp_shigaBoxDom_sq`,
  `PaperLib.Probability.ParabolicSPDE.memLp_cylindricalBracket_shigaLimPhi1`,
  `PaperLib.Probability.ParabolicSPDE.memLp_cylindricalBracket_shigaLimPhi2`,
  `PaperLib.Probability.ParabolicSPDE.memLp_setIntegral_shigaLimPhi1`,
  `PaperLib.Probability.ParabolicSPDE.memLp_setIntegral_shigaLimPhi2`:
  `L^p(P)` integrability bounds for general box-moment exponent `q : ℕ`.

## References

* N. Konno and T. Shiga, "Stochastic partial differential equations for some measure-valued
  diffusions", *Probab. Theory Relat. Fields* **79** (1988), no. 2, 201–225,
  DOI `10.1007/BF00320919`.
* T. Shiga, "Two contrasting properties of solutions for one-dimensional stochastic partial
  differential equations", *Canad. J. Math.* **46** (1994), no. 2, 415–437,
  DOI `10.4153/CJM-1994-022-8`.
* G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.,
  Cambridge University Press, 2014, DOI `10.1017/CBO9781107295513`.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, ISBN `978-3-540-34513-8`,
  DOI `10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory ProbabilityTheory.Shiga Real Set Topology
open scoped ENNReal NNReal Topology

namespace PaperLib.Probability.ParabolicSPDE

/-! ### 1. Hilbert-Basis Parseval Identity and Environmental `ℓ²` Bounds -/

section ParsevalAndIntegrability

/-- Hilbert-basis Parseval identity for `x ↦ (u x) ^ γ * φ x` in `L²(ℝ)`. -/
lemma hasSum_sq_integral_rpow_mul_basis {γ : ℝ} (hγ0 : 0 < γ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {u φ : ℝ → ℝ} (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x)
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    HasSum (fun k : ℕ ↦ (∫ x : ℝ, (u x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 2)
      (∫ x : ℝ, (u x) ^ (2 * γ) * (φ x) ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ (u x) ^ γ * φ x
  have hf_cont : Continuous f := (hu_cont.rpow_const fun _ ↦ Or.inr hγ0.le).mul hφ
  have hf_lp : MemLp f 2 volume := hf_cont.memLp_of_hasCompactSupport hsupp.mul_left
  let F : Lp ℝ 2 (volume : Measure ℝ) := hf_lp.toLp f
  have hpars := b.hasSum_inner_mul_inner F F
  have hterm : ∀ k : ℕ, inner ℝ F (b k) * inner ℝ (b k) F =
      (∫ x : ℝ, (u x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 2 := fun k ↦ by
    rw [real_inner_comm (b k) F, ← sq]
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with x hfx
    rw [RCLike.inner_apply, conj_trivial, hfx]
    dsimp only [f]
    ring
  have hself : inner ℝ F F = ∫ x : ℝ, (u x) ^ (2 * γ) * (φ x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with x hfx
    rw [RCLike.inner_apply, conj_trivial, hfx]
    dsimp only [f]
    have hpow : (u x) ^ γ * (u x) ^ γ = (u x) ^ (2 * γ) := by
      rw [← sq, ← rpow_natCast ((u x) ^ γ) 2, ← rpow_mul (hu_nn x), mul_comm]
      norm_cast
    calc (u x) ^ γ * φ x * ((u x) ^ γ * φ x)
        = ((u x) ^ γ * (u x) ^ γ) * (φ x) ^ 2 := by ring
      _ = (u x) ^ (2 * γ) * (φ x) ^ 2 := by rw [hpow]
  simpa only [hterm, hself] using hpars

/-- Square-summability of the first-channel Hilbert-basis modes `shigaLimPhi1`. -/
lemma summable_sq_shigaLimPhi1 {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (r : ℝ≥0) (z : ShigaPathSpace) :
    Summable (fun k : ℕ ↦ (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) :=
  (hasSum_sq_integral_rpow_mul_basis hγ0 b
    (continuous_shigaLimU_space hu₀_cont hu₀_tem r z)
    (shigaLimU_nonneg hu₀_nn r z) hφ hsupp).summable

/-- Parseval identity equating `∑' k, (shigaLimPhi1 γ u₀ b φ r z k)^2` with
`shigaLimQuad γ u₀ φ r z`. -/
lemma tsum_sq_shigaLimPhi1_eq_shigaLimQuad {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (r : ℝ≥0) (z : ShigaPathSpace) :
    ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 = shigaLimQuad γ u₀ φ r z :=
  (hasSum_sq_integral_rpow_mul_basis hγ0 b
    (continuous_shigaLimU_space hu₀_cont hu₀_tem r z)
    (shigaLimU_nonneg hu₀_nn r z) hφ hsupp).tsum_eq

/-- Uniform heat-flow domination of `shigaBoxVal` on `[0, T + 1] × [-R, R]`. -/
lemma shigaBoxVal_le_boxDom {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (z : ShigaPathSpace) {r : ℝ≥0}, (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) →
        ∀ k ∈ Finset.Ico (-(R : ℤ)) (R : ℤ), ∀ y ∈ Set.Icc (0 : ℝ) 1,
          shigaBoxVal T u₀ k r z y ≤ M + shigaBoxDom T R z := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  let K : Set (ℝ≥0 × ℝ) :=
    Set.Icc (0 : ℝ≥0) ⟨((T + 1 : ℕ) : ℝ), by positivity⟩ ×ˢ
      Set.Icc (-(R : ℝ)) (R : ℝ)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := K)
    (continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun z {r} hr k hk y hy ↦ ?_⟩
  rw [Finset.mem_Ico] at hk
  have hxy : -(R : ℝ) ≤ (k : ℝ) + y ∧ (k : ℝ) + y ≤ (R : ℝ) := by
    have h1 : -(R : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have h2 : (k : ℝ) + 1 ≤ (R : ℝ) := by
      have : k + 1 ≤ (R : ℤ) := by omega
      exact_mod_cast this
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmemK : (r, (k : ℝ) + y) ∈ K := ⟨⟨r.2, by exact_mod_cast hr⟩, hxy⟩
  have hheat_le : shigaHeatFlow (r : ℝ) u₀ ((k : ℝ) + y) ≤ max M₀ 0 :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ (r, (k : ℝ) + y) hmemK)).trans
      (le_max_left _ _)
  have hk_icc : k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := Finset.mem_Icc.2 ⟨hk.1, hk.2.le⟩
  have hZ_le : z.1 (T, k) (shigaTimeCoord T r, Set.projIcc 0 1 zero_le_one y) ≤
      shigaBoxDom T R z :=
    calc z.1 (T, k) (shigaTimeCoord T r, Set.projIcc 0 1 zero_le_one y)
        ≤ ‖z.1 (T, k)‖ :=
          (le_abs_self _).trans
            (by simpa [Real.norm_eq_abs] using (z.1 (T, k)).norm_coe_le_norm _)
      _ ≤ shigaBoxDom T R z :=
          Finset.single_le_sum (f := fun j : ℤ ↦ ‖z.1 (T, j)‖)
            (fun _ _ ↦ norm_nonneg _) hk_icc
  exact max_le (add_nonneg (le_max_right _ _) (shigaBoxDom_nonneg T R z))
    (add_le_add hheat_le hZ_le)

/-- Uniform `ℓ²` partial-sum bound for `shigaBoxModeH` everywhere on `ShigaPathSpace`. -/
lemma sum_sq_shigaBoxModeH_le {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {R : ℕ} (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0) (T : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (z : ShigaPathSpace) {r : ℝ≥0}, (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) → ∀ K : ℕ,
        ∑ m ∈ Finset.range K, (shigaBoxModeH T R u₀ h φ m r z) ^ 2 ≤
          max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * (M + shigaBoxDom T R z) ^ 2 := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨M, hM0, hM⟩ := shigaBoxVal_le_boxDom hu₀_cont hu₀_tem T R
  refine ⟨M, hM0, fun z {r} hr K ↦ ?_⟩
  set B : ℝ := M + shigaBoxDom T R z
  have hB0 : 0 ≤ B := add_nonneg hM0 (shigaBoxDom_nonneg T R z)
  have hφ_abs_int : Integrable (fun x : ℝ ↦ |φ x|) volume :=
    hφ.abs.integrable_of_hasCompactSupport hsupp.abs
  have hmode_le : ∀ m : ℕ, |shigaBoxModeH T R u₀ h φ m r z| ≤
      B * ∫ x : ℝ, |h m x| * |φ x| := fun m ↦ by
    have hG_int := integrable_env_mul_test hh_meas hh_bdd hφ hsupp m
    have hGR : ∀ x, (R : ℝ) < |x| → |h m x * φ x| = 0 :=
      fun x hx ↦ by rw [hφR x hx, mul_zero, abs_zero]
    have hbox_le : |shigaBoxModeH T R u₀ h φ m r z| ≤
        B * ∑ k ∈ Finset.Ico (-(R : ℤ)) (R : ℤ),
          ∫ y in (0 : ℝ)..1, |h m ((k : ℝ) + y) * φ ((k : ℝ) + y)| := by
      rw [shigaBoxModeH_def, shigaBoxSum_def, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [shigaBoxCell_def, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      have hG_shift : IntegrableOn (fun y : ℝ ↦ |h m ((k : ℝ) + y) * φ ((k : ℝ) + y)|)
          (Set.Ioc (0 : ℝ) 1) volume := (hG_int.comp_add_left (k : ℝ)).abs.integrableOn
      have hcell_int : IntegrableOn (fun y : ℝ ↦
          |(shigaBoxVal T u₀ k r z y) ^ (1 : ℝ) * (h m ((k : ℝ) + y) * φ ((k : ℝ) + y))|)
          (Set.Ioc (0 : ℝ) 1) volume := by
        have hcont : Continuous (fun y : ℝ ↦ shigaBoxVal T u₀ k r z y) :=
          (continuous_shigaBoxVal hu₀_cont hu₀_tem T k).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        refine (hG_shift.const_mul B).mono'
          (continuous_abs.comp_aestronglyMeasurable
            ((hcont.rpow_const fun _ ↦ Or.inr zero_le_one).aestronglyMeasurable.mul
              (hG_int.comp_add_left (k : ℝ)).aestronglyMeasurable.restrict)) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs, abs_mul, rpow_one,
          abs_of_nonneg (shigaBoxVal_nonneg ..)]
        exact mul_le_mul_of_nonneg_right (hM z hr k hk y ⟨hy.1.le, hy.2⟩) (abs_nonneg _)
      calc |∫ y in Set.Ioc (0 : ℝ) 1,
              (shigaBoxVal T u₀ k r z y) ^ (1 : ℝ) * (h m ((k : ℝ) + y) * φ ((k : ℝ) + y))|
          ≤ ∫ y in Set.Ioc (0 : ℝ) 1,
              |(shigaBoxVal T u₀ k r z y) ^ (1 : ℝ) *
                (h m ((k : ℝ) + y) * φ ((k : ℝ) + y))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y in Set.Ioc (0 : ℝ) 1, B * |h m ((k : ℝ) + y) * φ ((k : ℝ) + y)| := by
            refine setIntegral_mono_on hcell_int (hG_shift.const_mul B)
              measurableSet_Ioc fun y hy ↦ ?_
            rw [abs_mul, rpow_one, abs_of_nonneg (shigaBoxVal_nonneg ..)]
            exact mul_le_mul_of_nonneg_right (hM z hr k hk y ⟨hy.1.le, hy.2⟩) (abs_nonneg _)
    have hsum_eq := integral_eq_sum_box_intervalIntegral hG_int.abs hGR
    rw [← hsum_eq] at hbox_le
    simpa only [abs_mul] using hbox_le
  have hcs : ∀ m : ℕ, (∫ x : ℝ, |h m x| * |φ x|) ^ 2 ≤
      (∫ x : ℝ, (h m x) ^ 2 * |φ x|) * (∫ x : ℝ, |φ x|) := fun m ↦ by
    let f1 : ℝ → ℝ := fun x ↦ |h m x| * √|φ x|
    let f2 : ℝ → ℝ := fun x ↦ √|φ x|
    have hf2 : MemLp f2 2 volume := by
      have hc : Continuous f2 := Real.continuous_sqrt.comp hφ.abs
      have hs : HasCompactSupport f2 := hsupp.abs.comp_left Real.sqrt_zero
      exact hc.memLp_of_hasCompactSupport hs
    have hf1 : MemLp f1 2 volume := by
      refine (hf2.const_mul (√(max M_h 0))).mono'
        (((continuous_abs.measurable.comp (hh_meas m)).aestronglyMeasurable).mul
          hf2.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hh_bdd m x) (Real.sqrt_nonneg _)
    have h1 := sq_integral_mul_le_sq hf1 hf2
    have heq1 : (fun x ↦ f1 x * f2 x) = fun x ↦ |h m x| * |φ x| := by
      ext x; dsimp only [f1, f2]; rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have heq2 : (fun x ↦ (f1 x) ^ 2) = fun x ↦ (h m x) ^ 2 * |φ x| := by
      ext x; dsimp only [f1]; rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
    have heq3 : (fun x ↦ (f2 x) ^ 2) = fun x ↦ |φ x| := by
      ext x; dsimp only [f2]; rw [Real.sq_sqrt (abs_nonneg _)]
    rw [heq1, heq2, heq3] at h1
    exact h1
  have hsq_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ (h m x) ^ 2 * |φ x|) volume := fun m ↦
    hφ_abs_int.bdd_mul ((hh_meas m).pow_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hh_bdd m x) 2).trans
          (le_of_eq (Real.sq_sqrt (le_max_right _ _))))
  calc ∑ m ∈ Finset.range K, (shigaBoxModeH T R u₀ h φ m r z) ^ 2
      ≤ ∑ m ∈ Finset.range K,
          (B ^ 2 * (∫ x : ℝ, |φ x|)) * ∫ x : ℝ, (h m x) ^ 2 * |φ x| := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have h1 : (shigaBoxModeH T R u₀ h φ m r z) ^ 2 ≤
            (B * ∫ x : ℝ, |h m x| * |φ x|) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hmode_le m) 2
        rw [mul_pow] at h1
        calc (shigaBoxModeH T R u₀ h φ m r z) ^ 2
            ≤ B ^ 2 * (∫ x : ℝ, |h m x| * |φ x|) ^ 2 := h1
          _ ≤ B ^ 2 * ((∫ x : ℝ, (h m x) ^ 2 * |φ x|) * ∫ x : ℝ, |φ x|) :=
              mul_le_mul_of_nonneg_left (hcs m) (sq_nonneg B)
          _ = (B ^ 2 * ∫ x : ℝ, |φ x|) * ∫ x : ℝ, (h m x) ^ 2 * |φ x| := by ring
    _ = (B ^ 2 * ∫ x : ℝ, |φ x|) *
          ∫ x : ℝ, (∑ m ∈ Finset.range K, (h m x) ^ 2) * |φ x| := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun m _ ↦ hsq_int m]
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ (Finset.sum_mul ..).symm)
    _ ≤ (B ^ 2 * ∫ x : ℝ, |φ x|) * ∫ x : ℝ, max M_h 0 * |φ x| := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (sq_nonneg B) (integral_nonneg fun _ ↦ abs_nonneg _))
        have hsum_int : Integrable (fun x : ℝ ↦
            (∑ m ∈ Finset.range K, (h m x) ^ 2) * |φ x|) volume := by
          have heq : (fun x : ℝ ↦ (∑ m ∈ Finset.range K, (h m x) ^ 2) * |φ x|) =
              fun x ↦ ∑ m ∈ Finset.range K, (h m x) ^ 2 * |φ x| := by
            ext x; exact Finset.sum_mul ..
          rw [heq]
          exact integrable_finsetSum _ fun m _ ↦ hsq_int m
        refine integral_mono hsum_int (hφ_abs_int.const_mul _) fun x ↦ ?_
        have hle : ∑ m ∈ Finset.range K, (h m x) ^ 2 ≤ max M_h 0 :=
          (((hh_summ x).sum_le_tsum (Finset.range K) fun _ _ ↦ sq_nonneg _).trans
            (hh_sum x)).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * B ^ 2 := by
        rw [integral_const_mul]; ring

/-- Pointwise `ℓ²`-summability of `shigaBoxModeH` on `[0, T + 1]`. -/
lemma summable_sq_shigaBoxModeH {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {R : ℕ} (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {T : ℕ} {r : ℝ≥0} (hr : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (z : ShigaPathSpace) :
    Summable (fun m : ℕ ↦ (shigaBoxModeH T R u₀ h φ m r z) ^ 2) := by
  obtain ⟨M, _, hM⟩ := sum_sq_shigaBoxModeH_le hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR T
  exact summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun K ↦ hM z hr K

/-- Monotone / dominated convergence of partial time-integral mode sums for `shigaBoxModeH`. -/
lemma tendsto_sum_setIntegral_sq_shigaBoxModeH {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {R : ℕ} (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {T : ℕ} {s t : ℝ≥0} (ht : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (z : ShigaPathSpace) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range K,
        ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ m r z) ^ 2 ∂TauCeti.nnvolume)
      atTop (𝓝 (∫ r in Set.Ioc s t,
        (∑' m : ℕ, (shigaBoxModeH T R u₀ h φ m r z) ^ 2) ∂TauCeti.nnvolume)) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨M, hM0, hM⟩ := sum_sq_shigaBoxModeH_le hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR T
  set C : ℝ := max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * (M + shigaBoxDom T R z) ^ 2
  have hmeas_lt : TauCeti.nnvolume (Set.Ioc s t) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hcont_m : ∀ m : ℕ,
      Continuous (fun r : ℝ≥0 ↦ (shigaBoxModeH T R u₀ h φ m r z) ^ 2) :=
    fun m ↦ (continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R zero_lt_one
      (integrable_env_mul_test hh_meas hh_bdd hφ hsupp m) z).pow 2
  have hrew : ∀ K : ℕ, ∑ m ∈ Finset.range K,
      ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ m r z) ^ 2 ∂TauCeti.nnvolume =
      ∫ r in Set.Ioc s t, ∑ m ∈ Finset.range K,
        (shigaBoxModeH T R u₀ h φ m r z) ^ 2 ∂TauCeti.nnvolume := fun K ↦ by
    refine (integral_finsetSum _ fun m _ ↦ ?_).symm
    have hle : ∀ r ∈ Set.Ioc s t, ‖(shigaBoxModeH T R u₀ h φ m r z) ^ 2‖ ≤ C :=
      fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hr_le : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hr.2).trans ht
      exact (Finset.single_le_sum (f := fun j ↦ (shigaBoxModeH T R u₀ h φ j r z) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self m))).trans
        (hM z hr_le (m + 1))
    exact (integrableOn_const (C := C) (hs := hmeas_lt)).mono'
      (hcont_m m).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall hle))
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (bound := fun _ : ℝ≥0 ↦ C) ?_ ?_ ?_ ?_
  · exact fun K ↦ (continuous_finsetSum _ fun m _ ↦ hcont_m m).aestronglyMeasurable
  · exact integrableOn_const (hs := hmeas_lt)
  · intro K
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
    have hr_le : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hr.2).trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hM z hr_le K
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
    have hr_le : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hr.2).trans ht
    exact (summable_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum hφ hsupp hφR
      hr_le z).hasSum.tendsto_sum_nat

/-- `shigaFiltration s`-strong measurability of `shigaBoxBracketH T R u₀ h φ s` for
`s ≤ T + 1`. -/
lemma stronglyMeasurable_shigaBoxBracketH {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {R : ℕ} (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {T : ℕ} {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    StronglyMeasurable[shigaFiltration s] (shigaBoxBracketH T R u₀ h φ s) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun K z ↦ ∑ m ∈ Finset.range K,
      ∫ r in Set.Ioc (0 : ℝ≥0) s,
        (shigaBoxModeH T R u₀ h φ m r z) ^ 2 ∂TauCeti.nnvolume) ?_
    (tendsto_pi_nhds.2 fun z ↦
      tendsto_sum_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
        hφ hsupp hφR hs z)
  intro K
  refine Finset.stronglyMeasurable_fun_sum _ fun m _ ↦ ?_
  refine stronglyMeasurable_setIntegral_Ioc_of_continuous_time
    (fun z ↦ (continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R zero_lt_one
      (integrable_env_mul_test hh_meas hh_bdd hφ hsupp m) z).pow 2)
    (fun r hr ↦ (stronglyMeasurable_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd hφ hsupp m
      ((NNReal.coe_le_coe.2 hr).trans hs)).pow 2)

/-- Agreement of `shigaBoxBracketH` with `cylindricalBracket (shigaLimPhi2 u₀ h φ)` on
`shigaGlobalGood u₀`. -/
lemma shigaBoxBracketH_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaBoxBracketH T R u₀ h φ s z = cylindricalBracket (shigaLimPhi2 u₀ h φ) s z := by
  rw [shigaBoxBracketH_def, cylindricalBracket_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hr_le : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hr.2).trans hs
  refine tsum_congr fun m ↦ ?_
  rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd
    hφ hsupp hφR hr_le m hz]

/-- Pointwise `ℓ²`-summability of `shigaLimPhi2` on `shigaGlobalGood u₀`. -/
lemma summable_sq_shigaLimPhi2_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (r : ℝ≥0) {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    Summable (fun m : ℕ ↦ (shigaLimPhi2 u₀ h φ r z m) ^ 2) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  have hrew : (fun m : ℕ ↦ (shigaLimPhi2 u₀ h φ r z m) ^ 2) =
      fun m : ℕ ↦ (shigaBoxModeH (shigaSliceT r) R u₀ h φ m r z) ^ 2 := by
    ext m
    rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ hsupp hφR
      (le_shigaSliceT_add_one r) m hz]
  rw [hrew]
  exact summable_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum hφ hsupp hφR
    (le_shigaSliceT_add_one r) z

/-- Pathwise time-continuity of `shigaLimPhi1` on `shigaGlobalGood u₀`. -/
lemma continuous_shigaLimPhi1_of_mem_globalGood {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    Continuous (fun r : ℝ≥0 ↦ shigaLimPhi1 γ u₀ b φ r z k) := by
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  have hrew : (fun r : ℝ≥0 ↦ shigaLimPhi1 γ u₀ b φ r z k) =
      fun r : ℝ≥0 ↦
        ∫ x : ℝ, (shigaLimU u₀ r z x) ^ γ * ((b k : ℝ → ℝ) x * φ x) := by
    ext r; rw [shigaLimPhi1_def]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [hrew]
  exact continuous_integral_rpow_mul
    (continuous_shigaLimU_joint_of_mem_globalGood hu₀_cont hu₀_tem hz)
    (fun r x ↦ shigaLimU_nonneg hu₀_nn r z x) hγ0
    (integrable_basis_mul_test b hφ hsupp k)
    (R := (R : ℝ)) (fun x hx ↦ by rw [hφR x hx, mul_zero])

/-- Pathwise time-continuity of `shigaLimPhi2` on `shigaGlobalGood u₀`. -/
lemma continuous_shigaLimPhi2_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    Continuous (fun r : ℝ≥0 ↦ shigaLimPhi2 u₀ h φ r z k) := by
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  have hrew : (fun r : ℝ≥0 ↦ shigaLimPhi2 u₀ h φ r z k) =
      fun r : ℝ≥0 ↦ ∫ x : ℝ, (shigaLimU u₀ r z x) ^ (1 : ℝ) * (h k x * φ x) := by
    ext r; rw [shigaLimPhi2_def]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [rpow_one]; ring)
  rw [hrew]
  exact continuous_integral_rpow_mul
    (continuous_shigaLimU_joint_of_mem_globalGood hu₀_cont hu₀_tem hz)
    (fun r x ↦ shigaLimU_nonneg hu₀_nn r z x) zero_lt_one
    (integrable_env_mul_test hh_meas hh_bdd hφ hsupp k)
    (R := (R : ℝ)) (fun x hx ↦ by rw [hφR x hx, mul_zero])

/-- Pathwise time-continuity of `shigaLimQuad` on `shigaGlobalGood u₀`. -/
lemma continuous_shigaLimQuad_of_mem_globalGood {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    Continuous (fun r : ℝ≥0 ↦ shigaLimQuad γ u₀ φ r z) := by
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  exact continuous_integral_rpow_mul
    (continuous_shigaLimU_joint_of_mem_globalGood hu₀_cont hu₀_tem hz)
    (fun r x ↦ shigaLimU_nonneg hu₀_nn r z x) (by linarith : (0 : ℝ) < 2 * γ)
    ((hφ.pow 2).integrable_of_hasCompactSupport
      (hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))))
    (R := (R : ℝ)) (fun x hx ↦ by rw [hφR x hx, zero_pow (by norm_num)])

/-- Pathwise `IntegrableOn` of `∑' m, (shigaLimPhi2 u₀ h φ r z m) ^ 2` over
`Set.Ioc 0 T` for `z ∈ shigaGlobalGood u₀`. -/
lemma integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (T : ℝ≥0) {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    IntegrableOn (fun r : ℝ≥0 ↦ ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2)
      (Set.Ioc (0 : ℝ≥0) T) TauCeti.nnvolume := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set TN : ℕ := shigaSliceT T
  obtain ⟨M, _, hM⟩ := sum_sq_shigaBoxModeH_le hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR TN
  set C : ℝ := max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2 * (M + shigaBoxDom TN R z) ^ 2
  have hmeas_lt : TauCeti.nnvolume (Set.Ioc (0 : ℝ≥0) T) ≠ ⊤ := measure_Ioc_lt_top.ne
  have haesm : AEStronglyMeasurable
      (fun r : ℝ≥0 ↦ ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2)
      (TauCeti.nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun K r ↦ ∑ m ∈ Finset.range K, (shigaLimPhi2 u₀ h φ r z m) ^ 2)
      (fun K ↦ (continuous_finsetSum _ fun m _ ↦
        (continuous_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem hh_meas hh_bdd
          hφ hsupp m hz).pow 2).aestronglyMeasurable)
      (.of_forall fun r ↦
        (summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ
          hh_sum hφ hsupp r hz).hasSum.tendsto_sum_nat)
  refine (integrableOn_const (C := C) (hs := hmeas_lt)).mono' haesm ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
  have hr_le : (r : ℝ) ≤ ((TN + 1 : ℕ) : ℝ) :=
    (NNReal.coe_le_coe.2 hr.2).trans (le_shigaSliceT_add_one T)
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have htsum_eq : ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2 =
      ∑' m : ℕ, (shigaBoxModeH TN R u₀ h φ m r z) ^ 2 :=
    tsum_congr fun m ↦ by
      rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd
        hφ hsupp hφR hr_le m hz]
  rw [htsum_eq]
  exact (summable_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR hr_le z).tsum_le_of_sum_range_le fun K ↦ hM z hr_le K

end ParsevalAndIntegrability

/-! ### 2. Limit Martingale and Bracket `L^p` Integrability -/

section LimitLpIntegrability

private lemma memLp_shigaBoxDom_of_mom {P : ProbabilityMeasure ShigaPathSpace} {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    (T R : ℕ) {p : ℝ≥0∞} (hp : p ≤ (q : ℝ≥0∞)) :
    MemLp (shigaBoxDom T R) p (P : Measure ShigaPathSpace) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Nat.cast_zero, nonpos_iff_eq_zero] at hp
    subst hp
    exact memLp_zero_iff_aestronglyMeasurable.2 (continuous_shigaBoxDom T R).aestronglyMeasurable
  have hq_ne0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hq0
  have hq_ne_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  obtain ⟨C_box, _, hCbox⟩ := hbox_mom T 1 zero_lt_one
  have hterm : ∀ k : ℤ, MemLp (fun z : ShigaPathSpace ↦ ‖z.1 (T, k)‖) (q : ℝ≥0∞)
      (P : Measure ShigaPathSpace) := fun k ↦ by
    have hcont : Continuous (fun z : ShigaPathSpace ↦ ‖z.1 (T, k)‖) :=
      continuous_norm.comp ((continuous_apply (T, k)).comp continuous_fst)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_ne_top
      hcont.aestronglyMeasurable]
    have hrpow : ∫⁻ z, ‖‖z.1 (T, k)‖‖ₑ ^ (q : ℝ≥0∞).toReal
          ∂(P : Measure ShigaPathSpace) ≤
        ENNReal.ofReal (C_box * exp ((q : ℝ) * 1 * |(k : ℝ)|)) := by
      have hrew : ∀ z : ShigaPathSpace,
          ‖‖z.1 (T, k)‖‖ₑ ^ (q : ℝ≥0∞).toReal =
            (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q := fun z ↦ by
        rw [eNorm_norm, ENNReal.toReal_natCast, ENNReal.rpow_natCast, eNorm_eq_nnNorm]
      simp_rw [hrew]
      exact hCbox k
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hrpow ENNReal.ofReal_lt_top).ne
  have hmemq : MemLp (shigaBoxDom T R) (q : ℝ≥0∞) (P : Measure ShigaPathSpace) := by
    change MemLp (fun z : ShigaPathSpace ↦
      ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖z.1 (T, k)‖) (q : ℝ≥0∞) _
    classical
    induction (Finset.Icc (-(R : ℤ)) (R : ℤ)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hmemq.mono_exponent hp

private lemma memLp_shigaBoxDom_rpow_of_mom {P : ProbabilityMeasure ShigaPathSpace} {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {r : ℝ} (hr : 0 < r) (T R : ℕ) {p : ℝ≥0∞} (hp : ENNReal.ofReal r * p ≤ (q : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦ (shigaBoxDom T R z) ^ r) p
      (P : Measure ShigaPathSpace) := by
  have hcont : Continuous (fun z : ShigaPathSpace ↦ (shigaBoxDom T R z) ^ r) :=
    (continuous_shigaBoxDom T R).rpow_const fun _ ↦ Or.inr hr.le
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hcont.aestronglyMeasurable
  have hptop : p ≠ ⊤ := by
    intro htop
    subst htop
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne'] at hp
    exact ENNReal.natCast_ne_top q (top_le_iff.1 hp)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hrp_pos : 0 < r * p.toReal := mul_pos hr hp_pos
  have hrp_eq : ENNReal.ofReal r * p = ENNReal.ofReal (r * p.toReal) := by
    rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_toReal hptop]
  have hbase := memLp_shigaBoxDom_of_mom hbox_mom T R (hrp_eq ▸ hp)
  have hlt_top : ∫⁻ z, ‖shigaBoxDom T R z‖ₑ ^ (r * p.toReal)
      ∂(P : Measure ShigaPathSpace) < ⊤ := by
    have hmem := hbase.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hrp_pos).ne'
      ENNReal.ofReal_ne_top (continuous_shigaBoxDom T R).aestronglyMeasurable,
      ENNReal.toReal_ofReal hrp_pos.le] at hmem
    have hinv : (0 : ℝ) < 1 / (r * p.toReal) := one_div_pos.2 hrp_pos
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hinv] at hmem
    exact lt_irrefl (⊤ : ℝ≥0∞) hmem
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcont.aestronglyMeasurable]
  have hrew : (fun z : ShigaPathSpace ↦ ‖(shigaBoxDom T R z) ^ r‖ₑ ^ p.toReal) =
      fun z : ShigaPathSpace ↦ ‖shigaBoxDom T R z‖ₑ ^ (r * p.toReal) := by
    ext z
    have hB0 : 0 ≤ shigaBoxDom T R z := shigaBoxDom_nonneg T R z
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hB0 r),
      ← ENNReal.ofReal_rpow_of_nonneg hB0 hr.le, ← ENNReal.rpow_mul,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB0]
  rw [hrew]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt_top.ne

private lemma memLp_integral_shigaLimU_mul_of_mom
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≤ (q : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦ ∫ x : ℝ, shigaLimU u₀ t z x * g x) p
      (P : Measure ShigaPathSpace) := by
  obtain ⟨R, _, hgR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hsupp
  have hMg0 : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0)
  set T : ℕ := shigaSliceT t
  obtain ⟨Mu, hMu0, hMu⟩ := shigaLimU_le_of_mem_globalGood hu₀_cont hu₀_tem T R
  have hdom_mem : MemLp (fun z : ShigaPathSpace ↦
      ((2 * (R : ℝ)) * Mg) * (Mu + shigaBoxDom T R z)) p (P : Measure ShigaPathSpace) :=
    ((memLp_const Mu).add (memLp_shigaBoxDom_of_mom hbox_mom T R hp)).const_mul _
  have hsm : StronglyMeasurable
      (fun z : ShigaPathSpace ↦ ∫ x : ℝ, shigaLimU u₀ t z x * g x) :=
    (stronglyMeasurable_integral_shigaLimU_mul hu₀_cont hu₀_tem hg hsupp t).mono
      (shigaFiltration.le t)
  refine hdom_mem.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hgood] with z hz
  rw [integral_eq_intervalIntegral_of_radius hgR, Real.norm_eq_abs]
  have hle : (-(R : ℝ)) ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x ↦ shigaLimU u₀ t z x * g x) (a := -(R : ℝ)) (b := (R : ℝ))
    (C := (Mu + shigaBoxDom T R z) * Mg) fun x hx ↦ by
      rw [Set.uIoc_of_le hle] at hx
      have hxabs : |x| ≤ (R : ℝ) := abs_le.2 ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shigaLimU_nonneg hu₀_nn t z x)]
      exact mul_le_mul (hMu hz (le_shigaSliceT_add_one t) hxabs)
        (by simpa [Real.norm_eq_abs] using hMg x) (abs_nonneg _)
        (add_nonneg hMu0 (shigaBoxDom_nonneg T R z))
  rw [Real.norm_eq_abs, show |(R : ℝ) - -(R : ℝ)| = 2 * (R : ℝ) by
    rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]] at h1
  calc |∫ x in (-(R : ℝ))..(R : ℝ), shigaLimU u₀ t z x * g x|
      ≤ (Mu + shigaBoxDom T R z) * Mg * (2 * (R : ℝ)) := h1
    _ = ((2 * (R : ℝ)) * Mg) * (Mu + shigaBoxDom T R z) := by ring

private lemma memLp_drift_shigaLimU_of_mom
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≤ (q : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaLimU u₀ s z x * g x) ∂TauCeti.nnvolume)
      p (P : Measure ShigaPathSpace) := by
  obtain ⟨R, _, hgR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hsupp
  have hMg0 : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0)
  set T : ℕ := shigaSliceT t
  obtain ⟨Mu, hMu0, hMu⟩ := shigaLimU_le_of_mem_globalGood hu₀_cont hu₀_tem T R
  let D : ℕ → ShigaPathSpace → ℝ := fun N z ↦
    ∑ i ∈ Finset.range (N + 1),
      ((t : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        ∫ x : ℝ, shigaLimU u₀
          (Real.toNNReal ((i : ℝ) * ((t : ℝ) / ((N + 1 : ℕ) : ℝ)))) z x * g x
  have hD_aesm : ∀ N : ℕ,
      AEStronglyMeasurable (D N) (P : Measure ShigaPathSpace) := fun N ↦ by
    refine (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_).aestronglyMeasurable
    exact (((stronglyMeasurable_integral_shigaLimU_mul hu₀_cont hu₀_tem hg hsupp _).mono
      (shigaFiltration.le _)).const_mul _)
  have hD_lim : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      Tendsto (fun N ↦ D N z) atTop
        (𝓝 (∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaLimU u₀ s z x * g x) ∂TauCeti.nnvolume)) := by
    filter_upwards [hgood] with z hz
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t)]
    have hcont_s : Continuous
        (fun s : ℝ≥0 ↦ ∫ x : ℝ, shigaLimU u₀ s z x * g x) :=
      continuous_integral_mul_of_hasCompactSupport
        (continuous_shigaLimU_joint_of_mem_globalGood hu₀_cont hu₀_tem hz) hg hsupp
    have hcont_r : Continuous
        (fun r : ℝ ↦ ∫ x : ℝ, shigaLimU u₀ (Real.toNNReal r) z x * g x) :=
      hcont_s.comp continuous_real_toNNReal
    simpa [D] using
      tendsto_riemannSum_intervalIntegral hcont_r (show (0 : ℝ) ≤ (t : ℝ) from t.2)
  have haesm : AEStronglyMeasurable
      (fun z : ShigaPathSpace ↦
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaLimU u₀ s z x * g x) ∂TauCeti.nnvolume)
      (P : Measure ShigaPathSpace) :=
    aestronglyMeasurable_of_tendsto_ae atTop hD_aesm hD_lim
  have hdom_mem : MemLp (fun z : ShigaPathSpace ↦
      ((t : ℝ) * ((2 * (R : ℝ)) * Mg)) * (Mu + shigaBoxDom T R z))
      p (P : Measure ShigaPathSpace) :=
    ((memLp_const Mu).add (memLp_shigaBoxDom_of_mom hbox_mom T R hp)).const_mul _
  refine hdom_mem.mono' haesm ?_
  filter_upwards [hgood] with z hz
  rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t),
    NNReal.coe_zero, Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r : ℝ ↦ ∫ x : ℝ, shigaLimU u₀ (Real.toNNReal r) z x * g x)
    (a := (0 : ℝ)) (b := (t : ℝ))
    (C := ((2 * (R : ℝ)) * Mg) * (Mu + shigaBoxDom T R z)) fun r hr ↦ by
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hr
      have hr_le : ((Real.toNNReal r : ℝ≥0) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        rw [Real.coe_toNNReal _ hr.1.le]
        exact hr.2.trans (le_shigaSliceT_add_one t)
      rw [integral_eq_intervalIntegral_of_radius hgR, Real.norm_eq_abs]
      have hle : (-(R : ℝ)) ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ shigaLimU u₀ (Real.toNNReal r) z x * g x)
        (a := -(R : ℝ)) (b := (R : ℝ))
        (C := (Mu + shigaBoxDom T R z) * Mg) fun x hx ↦ by
          rw [Set.uIoc_of_le hle] at hx
          have hxabs : |x| ≤ (R : ℝ) := abs_le.2 ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shigaLimU_nonneg hu₀_nn _ z x)]
          exact mul_le_mul (hMu hz hr_le hxabs)
            (by simpa [Real.norm_eq_abs] using hMg x) (abs_nonneg _)
            (add_nonneg hMu0 (shigaBoxDom_nonneg T R z))
      rw [Real.norm_eq_abs, show |(R : ℝ) - -(R : ℝ)| = 2 * (R : ℝ) by
        rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]] at h2
      linarith
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at h1
  linarith

/-- `L^p(P)` integrability of `shigaLimMart u₀ φ t` for `p ≤ q` under `q`-th box-moment
bounds and `ContDiff ℝ 2 φ`. -/
lemma memLp_shigaLimMart {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≤ (q : ℝ≥0∞)) :
    MemLp (shigaLimMart u₀ φ t) p (P : Measure ShigaPathSpace) := by
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  exact ((memLp_integral_shigaLimU_mul_of_mom hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom
      hφ.continuous hsupp t hp).sub (memLp_const _)).sub
    (memLp_drift_shigaLimU_of_mom hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom
      hφ''_cont hφ''_supp t hp)

/-- `L^p(P)` integrability of `(shigaBoxDom T R) ^ 2` for `2 * p ≤ q` under `q`-th box-moment
bounds. -/
lemma memLp_shigaBoxDom_sq {P : ProbabilityMeasure ShigaPathSpace} {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    (T R : ℕ) {p : ℝ≥0∞} (hp : 2 * p ≤ (q : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦ (shigaBoxDom T R z) ^ 2) p
      (P : Measure ShigaPathSpace) := by
  have h1 := memLp_shigaBoxDom_of_mom hbox_mom T R hp
  have hmul : (2 * p)⁻¹ + (2 * p)⁻¹ = p⁻¹ := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rcases eq_or_ne p ⊤ with rfl | hptop
      · simp
      · rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h2 : MemLp (fun z : ShigaPathSpace ↦ shigaBoxDom T R z * shigaBoxDom T R z) p
      (P : Measure ShigaPathSpace) :=
    MemLp.fun_mul (hpqr := ⟨hmul⟩) h1 h1
  have heq : (fun z : ShigaPathSpace ↦ shigaBoxDom T R z * shigaBoxDom T R z) =
      fun z ↦ (shigaBoxDom T R z) ^ 2 := by ext z; rw [sq]
  rwa [heq] at h2

/-- `L^p(P)` integrability of `cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t` for any `γ > 0`
and `ENNReal.ofReal (2 * γ) * p ≤ q` under `q`-th box-moment bounds. -/
lemma memLp_cylindricalBracket_shigaLimPhi1 {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : ENNReal.ofReal (2 * γ) * p ≤ (q : ℝ≥0∞)) :
    MemLp (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t) p (P : Measure ShigaPathSpace) := by
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  obtain ⟨Mu, hMu0, hMu⟩ := shigaLimU_le_of_mem_globalGood hu₀_cont hu₀_tem T R
  have hsupp2 : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
    hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))
  have hφ2_int : Integrable (fun x : ℝ ↦ (φ x) ^ 2) volume :=
    (hφ.pow 2).integrable_of_hasCompactSupport hsupp2
  set Iφ2 : ℝ := ∫ x : ℝ, (φ x) ^ 2
  set C_const : ℝ := (2 * Mu) ^ (2 * γ)
  set C_dom : ℝ := (2 : ℝ) ^ (2 * γ)
  have haesm : AEStronglyMeasurable (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t)
      (P : Measure ShigaPathSpace) := by
    have hbox_cont :=
      continuous_setIntegral_shigaBoxQuad hγ0 hu₀_cont hu₀_tem T R hφ hsupp 0 t
    refine hbox_cont.aestronglyMeasurable.congr ?_
    filter_upwards [hgood] with z hz
    rw [cylindricalBracket_apply]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr_le : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) :=
      (NNReal.coe_le_coe.2 hr.2).trans (le_shigaSliceT_add_one t)
    rw [tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp r z,
      shigaBoxQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_tem hφ hsupp hφR hr_le hz]
  have hrpow_mem := memLp_shigaBoxDom_rpow_of_mom hbox_mom (by linarith : (0 : ℝ) < 2 * γ) T R hp
  have hdom : MemLp (fun z : ShigaPathSpace ↦
      (t : ℝ) * Iφ2 * (C_const + C_dom * (shigaBoxDom T R z) ^ (2 * γ)))
      p (P : Measure ShigaPathSpace) :=
    ((memLp_const C_const).add (hrpow_mem.const_mul C_dom)).const_mul _
  refine hdom.mono' haesm ?_
  filter_upwards [hgood] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (cylindricalBracket_nonneg ..), cylindricalBracket_apply,
    setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t), NNReal.coe_zero]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r : ℝ ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ (Real.toNNReal r) z k) ^ 2)
    (a := (0 : ℝ)) (b := (t : ℝ))
    (C := Iφ2 * (C_const + C_dom * (shigaBoxDom T R z) ^ (2 * γ))) fun r hr ↦ by
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hr
      have hr_le : ((Real.toNNReal r : ℝ≥0) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        rw [Real.coe_toNNReal _ hr.1.le]
        exact hr.2.trans (le_shigaSliceT_add_one t)
      rw [tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp _ z,
        Real.norm_eq_abs, abs_of_nonneg (shigaLimQuad_nonneg hu₀_nn φ _ z), shigaLimQuad_def]
      have hq_int : Integrable (fun x : ℝ ↦
          (shigaLimU u₀ (Real.toNNReal r) z x) ^ (2 * γ) * (φ x) ^ 2) volume :=
        (((continuous_shigaLimU_space hu₀_cont hu₀_tem _ z).rpow_const
          fun _ ↦ Or.inr (by linarith)).mul (hφ.pow 2)).integrable_of_hasCompactSupport
          hsupp2.mul_left
      calc ∫ x : ℝ, (shigaLimU u₀ (Real.toNNReal r) z x) ^ (2 * γ) * (φ x) ^ 2
          ≤ ∫ x : ℝ, (C_const + C_dom * (shigaBoxDom T R z) ^ (2 * γ)) * (φ x) ^ 2 := by
            refine integral_mono hq_int (hφ2_int.const_mul _) fun x ↦ ?_
            by_cases hx : |x| ≤ (R : ℝ)
            · have hu_nn := shigaLimU_nonneg hu₀_nn (Real.toNNReal r) z x
              have hu_le := hMu hz hr_le hx
              have hB0 : 0 ≤ shigaBoxDom T R z := shigaBoxDom_nonneg T R z
              have hrp1 : (shigaLimU u₀ (Real.toNNReal r) z x) ^ (2 * γ) ≤
                  (Mu + shigaBoxDom T R z) ^ (2 * γ) :=
                Real.rpow_le_rpow hu_nn hu_le (by linarith)
              have hrp2 : (Mu + shigaBoxDom T R z) ^ (2 * γ) ≤
                  C_const + C_dom * (shigaBoxDom T R z) ^ (2 * γ) := by
                rcases le_total Mu (shigaBoxDom T R z) with hle | hle
                · have h3 : (Mu + shigaBoxDom T R z) ^ (2 * γ) ≤
                      (2 * shigaBoxDom T R z) ^ (2 * γ) :=
                    Real.rpow_le_rpow (add_nonneg hMu0 hB0) (by linarith) (by linarith)
                  rw [Real.mul_rpow (by norm_num) hB0] at h3
                  exact h3.trans (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
                · have h3 : (Mu + shigaBoxDom T R z) ^ (2 * γ) ≤ (2 * Mu) ^ (2 * γ) :=
                    Real.rpow_le_rpow (add_nonneg hMu0 hB0) (by linarith) (by linarith)
                  exact h3.trans (le_add_of_nonneg_right
                    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hB0 _)))
              exact mul_le_mul_of_nonneg_right (hrp1.trans hrp2) (sq_nonneg _)
            · rw [hφR x (lt_of_not_ge hx), zero_pow (by norm_num), mul_zero, mul_zero]
        _ = Iφ2 * (C_const + C_dom * (shigaBoxDom T R z) ^ (2 * γ)) := by
            rw [integral_const_mul]; ring
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at h1
  exact (le_abs_self _).trans (by linarith)

/-- `L^p(P)` integrability of `cylindricalBracket (shigaLimPhi2 u₀ h φ) t` for `2 * p ≤ q`
under `q`-th box-moment bounds. -/
lemma memLp_cylindricalBracket_shigaLimPhi2 {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : 2 * p ≤ (q : ℝ≥0∞)) :
    MemLp (cylindricalBracket (shigaLimPhi2 u₀ h φ) t) p (P : Measure ShigaPathSpace) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  obtain ⟨M, _, hM⟩ := sum_sq_shigaBoxModeH_le hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
    hφ hsupp hφR T
  have haesm : AEStronglyMeasurable (cylindricalBracket (shigaLimPhi2 u₀ h φ) t)
      (P : Measure ShigaPathSpace) := by
    have hsm := (stronglyMeasurable_shigaBoxBracketH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
      hφ hsupp hφR (le_shigaSliceT_add_one t)).mono (shigaFiltration.le t)
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hgood] with z hz
    exact shigaBoxBracketH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd
      hφ hsupp hφR (le_shigaSliceT_add_one t) hz
  set Cφ : ℝ := max M_h 0 * (∫ x : ℝ, |φ x|) ^ 2
  have hdom : MemLp (fun z : ShigaPathSpace ↦
      (t : ℝ) * Cφ * (2 * M ^ 2 + 2 * (shigaBoxDom T R z) ^ 2))
      p (P : Measure ShigaPathSpace) :=
    ((memLp_const _).add ((memLp_shigaBoxDom_sq hbox_mom T R hp).const_mul 2)).const_mul _
  refine hdom.mono' haesm ?_
  filter_upwards [hgood] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (cylindricalBracket_nonneg ..), cylindricalBracket_apply,
    setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t), NNReal.coe_zero]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r : ℝ ↦ ∑' m : ℕ, (shigaLimPhi2 u₀ h φ (Real.toNNReal r) z m) ^ 2)
    (a := (0 : ℝ)) (b := (t : ℝ))
    (C := Cφ * (2 * M ^ 2 + 2 * (shigaBoxDom T R z) ^ 2)) fun r hr ↦ by
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hr
      have hr_le : ((Real.toNNReal r : ℝ≥0) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        rw [Real.coe_toNNReal _ hr.1.le]
        exact hr.2.trans (le_shigaSliceT_add_one t)
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
      have htsum_eq : ∑' m : ℕ, (shigaLimPhi2 u₀ h φ (Real.toNNReal r) z m) ^ 2 =
          ∑' m : ℕ, (shigaBoxModeH T R u₀ h φ m (Real.toNNReal r) z) ^ 2 :=
        tsum_congr fun m ↦ by
          rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd
            hφ hsupp hφR hr_le m hz]
      rw [htsum_eq]
      have hle := (summable_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
        hφ hsupp hφR hr_le z).tsum_le_of_sum_range_le fun K ↦ hM z hr_le K
      have hsq : (M + shigaBoxDom T R z) ^ 2 ≤ 2 * M ^ 2 + 2 * (shigaBoxDom T R z) ^ 2 := by
        nlinarith [sq_nonneg (M - shigaBoxDom T R z)]
      calc ∑' m : ℕ, (shigaBoxModeH T R u₀ h φ m (Real.toNNReal r) z) ^ 2
          ≤ Cφ * (M + shigaBoxDom T R z) ^ 2 := hle
        _ ≤ Cφ * (2 * M ^ 2 + 2 * (shigaBoxDom T R z) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at h1
  exact (le_abs_self _).trans (by linarith)

/-- `L^p(P)` integrability of `∫ r in Ioc 0 t, shigaLimPhi1 γ u₀ b φ r z k ∂TauCeti.nnvolume`
for any `γ > 0` and `ENNReal.ofReal (2 * γ) * p ≤ q` under `q`-th box-moment bounds. -/
lemma memLp_setIntegral_shigaLimPhi1 {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) (t : ℝ≥0) {p : ℝ≥0∞} (hp : ENNReal.ofReal (2 * γ) * p ≤ (q : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂TauCeti.nnvolume) p
      (P : Measure ShigaPathSpace) := by
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  have haesm : AEStronglyMeasurable (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂TauCeti.nnvolume)
      (P : Measure ShigaPathSpace) := by
    refine (continuous_setIntegral_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R hφ hsupp k 0 t
      ).aestronglyMeasurable.congr ?_
    filter_upwards [hgood] with z hz
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ hsupp hφR
      ((NNReal.coe_le_coe.2 hr.2).trans (le_shigaSliceT_add_one t)) k hz
  have hbr := memLp_cylindricalBracket_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b
    hgood hbox_mom hφ hsupp t hp
  have hdom : MemLp (fun z : ShigaPathSpace ↦
      ((t : ℝ) + 1) + cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z) p
      (P : Measure ShigaPathSpace) := (memLp_const _).add hbr
  refine hdom.mono' haesm ?_
  filter_upwards [hgood] with z hz
  rw [Real.norm_eq_abs]
  have h1 : |∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂TauCeti.nnvolume| ≤
      ∫ r in Set.Ioc (0 : ℝ≥0) t, |shigaLimPhi1 γ u₀ b φ r z k| ∂TauCeti.nnvolume :=
    abs_integral_le_integral_abs
  have hcont_k := continuous_shigaLimPhi1_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem b
    hφ hsupp k hz
  have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
    hφ hsupp hz
  have hmeas_lt : TauCeti.nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := measure_Ioc_lt_top.ne
  have h2 : ∫ r in Set.Ioc (0 : ℝ≥0) t, |shigaLimPhi1 γ u₀ b φ r z k| ∂TauCeti.nnvolume ≤
      ∫ r in Set.Ioc (0 : ℝ≥0) t,
        (1 + ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2) ∂TauCeti.nnvolume := by
    have hint_l : IntegrableOn (fun r : ℝ≥0 ↦ |shigaLimPhi1 γ u₀ b φ r z k|)
        (Set.Ioc (0 : ℝ≥0) t) TauCeti.nnvolume :=
      (hcont_k.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hint_q : IntegrableOn
        (fun r : ℝ≥0 ↦ ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2)
        (Set.Ioc (0 : ℝ≥0) t) TauCeti.nnvolume := by
      have heq : (fun r : ℝ≥0 ↦ ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2) =
          fun r ↦ shigaLimQuad γ u₀ φ r z :=
        funext fun r ↦ tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
          hφ hsupp r z
      rw [heq]
      exact hcont_q.continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ioc_subset_Icc_self
    refine setIntegral_mono_on hint_l ((integrableOn_const (hs := hmeas_lt)).add hint_q)
      measurableSet_Ioc fun r _ ↦ ?_
    have hsq_le : (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ≤
        ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2 :=
      (summable_sq_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp r z).le_tsum k
        fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (|shigaLimPhi1 γ u₀ b φ r z k| - 1),
      sq_abs (shigaLimPhi1 γ u₀ b φ r z k)]
  have hint_q : IntegrableOn
      (fun r : ℝ≥0 ↦ ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2)
      (Set.Ioc (0 : ℝ≥0) t) TauCeti.nnvolume := by
    have heq : (fun r : ℝ≥0 ↦ ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2) =
        fun r ↦ shigaLimQuad γ u₀ φ r z :=
      funext fun r ↦ tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
        hφ hsupp r z
    rw [heq]
    exact hcont_q.continuousOn.integrableOn_compact isCompact_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  have h3 : ∫ r in Set.Ioc (0 : ℝ≥0) t,
      (1 + ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2) ∂TauCeti.nnvolume =
      (t : ℝ) + cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z := by
    rw [integral_add (integrableOn_const (hs := hmeas_lt)) hint_q,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, NNReal.coe_zero, sub_zero,
      cylindricalBracket_apply]
  linarith

/-- `L^p(P)` integrability of `∫ r in Ioc 0 t, shigaLimPhi2 u₀ h φ r z k ∂TauCeti.nnvolume`
for `2 * p ≤ q` under `q`-th box-moment bounds. -/
lemma memLp_setIntegral_shigaLimPhi2 {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    {q : ℕ}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ q
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp ((q : ℝ) * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) (t : ℝ≥0) {p : ℝ≥0∞} (hp : 2 * p ≤ (q : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂TauCeti.nnvolume) p
      (P : Measure ShigaPathSpace) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  have haesm : AEStronglyMeasurable (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂TauCeti.nnvolume)
      (P : Measure ShigaPathSpace) := by
    refine (continuous_setIntegral_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd
      T R hφ hsupp k 0 t
      ).aestronglyMeasurable.congr ?_
    filter_upwards [hgood] with z hz
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem
      hh_meas hh_bdd hφ hsupp hφR
      ((NNReal.coe_le_coe.2 hr.2).trans (le_shigaSliceT_add_one t)) k hz
  have hbr := memLp_cylindricalBracket_shigaLimPhi2 hu₀_cont hu₀_tem
    hh_meas hh_summ hh_sum
    hgood hbox_mom hφ hsupp t hp
  have hdom : MemLp (fun z : ShigaPathSpace ↦
      ((t : ℝ) + 1) + cylindricalBracket (shigaLimPhi2 u₀ h φ) t z) p
      (P : Measure ShigaPathSpace) := (memLp_const _).add hbr
  refine hdom.mono' haesm ?_
  filter_upwards [hgood] with z hz
  rw [Real.norm_eq_abs]
  have h1 : |∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂TauCeti.nnvolume| ≤
      ∫ r in Set.Ioc (0 : ℝ≥0) t, |shigaLimPhi2 u₀ h φ r z k| ∂TauCeti.nnvolume :=
    abs_integral_le_integral_abs
  have hcont_k := continuous_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem
    hh_meas hh_bdd hφ hsupp k hz
  have hint_q := integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem
    hh_meas hh_summ hh_sum hφ hsupp t hz
  have hmeas_lt : TauCeti.nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := measure_Ioc_lt_top.ne
  have h2 : ∫ r in Set.Ioc (0 : ℝ≥0) t, |shigaLimPhi2 u₀ h φ r z k| ∂TauCeti.nnvolume ≤
      ∫ r in Set.Ioc (0 : ℝ≥0) t,
        (1 + ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2) ∂TauCeti.nnvolume := by
    have hint_l : IntegrableOn (fun r : ℝ≥0 ↦ |shigaLimPhi2 u₀ h φ r z k|)
        (Set.Ioc (0 : ℝ≥0) t) TauCeti.nnvolume :=
      (hcont_k.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    refine setIntegral_mono_on hint_l ((integrableOn_const (hs := hmeas_lt)).add hint_q)
      measurableSet_Ioc fun r _ ↦ ?_
    have hsq_le : (shigaLimPhi2 u₀ h φ r z k) ^ 2 ≤
        ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2 :=
      (summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ
        hh_sum hφ hsupp r hz).le_tsum k fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (|shigaLimPhi2 u₀ h φ r z k| - 1),
      sq_abs (shigaLimPhi2 u₀ h φ r z k)]
  have hint_q2 := hint_q
  have h3 : ∫ r in Set.Ioc (0 : ℝ≥0) t,
      (1 + ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2) ∂TauCeti.nnvolume =
      (t : ℝ) + cylindricalBracket (shigaLimPhi2 u₀ h φ) t z := by
    rw [integral_add (integrableOn_const (hs := hmeas_lt)) hint_q2,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, NNReal.coe_zero, sub_zero,
      cylindricalBracket_apply]
  linarith

end LimitLpIntegrability

end PaperLib.Probability.ParabolicSPDE
