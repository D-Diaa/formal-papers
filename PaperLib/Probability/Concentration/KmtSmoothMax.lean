module

public import PaperLib.Probability.Concentration.KmtSmoothTail

/-!
# Stage 2 Dyadic Tree Coupling: Prefix-Max Exponential Moment Bound

This module completes the Stage 2 Gaussian-mixture KMT dyadic tree coupling by combining the
conditional-quantile deviation estimate (`stage2CondGaussian_dev_le`) with the truncated quadratic
potential and bad-event estimates from `KmtSmoothTail.lean`:

* `stage2BridgeKernel_good_step_le`: good-event one-step dyadic recursion.
* `stage2BridgeKernel_fixed_r_exp_moment`: direct dyadic induction on `m` yielding a polynomial-in-
  `2 ^ m` fixed-prefix exponential-moment bound.
* `stage2Kernel_exp_moments`: full Stage 2 package delivering a single `lam > 0` with both uniform
  endpoint exponential moment `≤ C₁` and polynomial-in-`2 ^ m` prefix-max exponential moment
  `≤ K₁ * (2 ^ m) ^ A₁` across all `m : ℕ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.Probability Set Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 3: Good-Event Dyadic Recursion and Prefix-Max Exponential Moments -/

section Stage2MaxMoment

private lemma bridgePrefixDev_finCongr {a b : ℕ} (h : a = b) (r : ℕ) (x z : Fin b → ℝ) :
    bridgePrefixDev b r x z =
      bridgePrefixDev a r (x ∘ finCongr h) (z ∘ finCongr h) := by
  have hpref (u : Fin b → ℝ) : prefixSum b r u = prefixSum a r (u ∘ finCongr h) := by
    rw [prefixSum_def, prefixSum_def]
    refine Finset.sum_bij (fun i _ ↦ (finCongr h).symm i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · intro i₁ _ i₂ _ heq
      exact (finCongr h).symm.injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨finCongr h j, by simpa using hj, (finCongr h).symm_apply_apply j⟩
    · intro i _
      simp
  have hsum : ∑ i : Fin b, x i = ∑ i : Fin a, (x ∘ finCongr h) i :=
    (Equiv.sum_comp (finCongr h) x).symm
  have hcast : (b : ℝ) = (a : ℝ) := by exact_mod_cast h.symm
  rw [bridgePrefixDev_def, bridgePrefixDev_def, hpref x, hpref z, hsum, hcast]

private lemma bridgePrefixDev_dyadicCombine_le_left {m r : ℕ} (hr : r ≤ 2 ^ m)
    (z : Fin (2 ^ (m + 1)) → ℝ × Bool) (bL bR : Fin (2 ^ m) → ℝ) (v : ℝ) :
    |bridgePrefixDev (2 ^ (m + 1)) r (fun i ↦ (z i).1) (dyadicCombine m ((bL, bR), v))| ≤
      |bridgePrefixDev (2 ^ m) r (fun j ↦ (dyadicLeft m z j).1) bL| +
        |(sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z)) - v| := by
  have h2 : 2 * 2 ^ m = 2 ^ (m + 1) := (pow_succ' 2 m).symm
  rw [bridgePrefixDev_finCongr h2]
  have hcomb :
      (dyadicCombine m ((bL, bR), v)) ∘ finCongr h2 = combineEven (2 ^ m) ((bL, bR), v) := by
    ext i
    simp [dyadicCombine_apply]
  have hL : leftVec (2 ^ m) ((fun i ↦ (z i).1) ∘ finCongr h2) =
      fun j ↦ (dyadicLeft m z j).1 := by
    ext j; rfl
  have hR : rightVec (2 ^ m) ((fun i ↦ (z i).1) ∘ finCongr h2) =
      fun j ↦ (dyadicRight m z j).1 := by
    ext j; rfl
  rw [hcomb]
  have hle := bridgePrefixDev_even_le_left (Nat.one_le_two_pow (n := m)) hr
    ((fun i ↦ (z i).1) ∘ finCongr h2) bL bR v
  simpa only [hL, hR, sumFst_def] using hle

private lemma bridgePrefixDev_dyadicCombine_le_right {m r : ℕ}
    (hr1 : 2 ^ m ≤ r) (hr2 : r ≤ 2 ^ (m + 1))
    (z : Fin (2 ^ (m + 1)) → ℝ × Bool) (bL bR : Fin (2 ^ m) → ℝ)
    (hbL : ∑ j : Fin (2 ^ m), bL j = 0) (v : ℝ) :
    |bridgePrefixDev (2 ^ (m + 1)) r (fun i ↦ (z i).1) (dyadicCombine m ((bL, bR), v))| ≤
      |bridgePrefixDev (2 ^ m) (r - 2 ^ m) (fun j ↦ (dyadicRight m z j).1) bR| +
        |(sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z)) - v| := by
  have h2 : 2 * 2 ^ m = 2 ^ (m + 1) := (pow_succ' 2 m).symm
  rw [bridgePrefixDev_finCongr h2]
  have hcomb :
      (dyadicCombine m ((bL, bR), v)) ∘ finCongr h2 = combineEven (2 ^ m) ((bL, bR), v) := by
    ext i
    simp [dyadicCombine_apply]
  have hL : leftVec (2 ^ m) ((fun i ↦ (z i).1) ∘ finCongr h2) =
      fun j ↦ (dyadicLeft m z j).1 := by
    ext j; rfl
  have hR : rightVec (2 ^ m) ((fun i ↦ (z i).1) ∘ finCongr h2) =
      fun j ↦ (dyadicRight m z j).1 := by
    ext j; rfl
  rw [hcomb]
  have hle := bridgePrefixDev_even_le_right (Nat.one_le_two_pow (n := m)) hr1
    (by omega : r ≤ 2 * 2 ^ m) ((fun i ↦ (z i).1) ∘ finCongr h2) bL bR hbL v
  simpa only [hL, hR, sumFst_def] using hle

private lemma good_quad_algebra {k : ℕ} (hk : 1 ≤ k) {c₀' c₁' c Cq lam α sL sR ξ : ℝ}
    (hc₁' : 0 < c₁') (hc_eq : c = (c₀' + c₁') / 2)
    (hCq : 0 < Cq) (hlam : 0 < lam) (hα_eq : α = 8 * lam * Cq * (1 + 2 * c₁'))
    (hs_sum : |sL + sR| ≤ c₀' * (k : ℝ)) (hs_diff : |sL - sR| ≤ c₁' * (k : ℝ))
    (hdev : |ξ - (sL - sR)| ≤ Cq * (1 + |sL + sR| * |sL - sR| / (k : ℝ) +
      |sL - sR| ^ 3 / (k : ℝ) ^ 2)) :
    lam * |(sL - sR) - ξ| + α * truncQuad c (2 * k) (sL + sR) ≤
      lam * Cq + α * truncQuad c k sL + 2 * α * truncQuad c k sR ∧
    lam * |(sL - sR) - ξ| + α * truncQuad c (2 * k) (sL + sR) ≤
      lam * Cq + 2 * α * truncQuad c k sL + α * truncQuad c k sR := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hsL_le : |sL| ≤ c * (k : ℝ) := by
    have h1 : sL = ((sL + sR) + (sL - sR)) / 2 := by ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (sL + sR) (sL - sR)
    rw [hc_eq]; linarith
  have hsR_le : |sR| ≤ c * (k : ℝ) := by
    have h1 : sR = ((sL + sR) - (sL - sR)) / 2 := by ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (sL + sR) (sL - sR)
    rw [hc_eq]; linarith
  have hqL : truncQuad c k sL = sL ^ 2 / (k : ℝ) := truncQuad_eq_sq_div hsL_le
  have hqR : truncQuad c k sR = sR ^ 2 / (k : ℝ) := truncQuad_eq_sq_div hsR_le
  have hq2 : truncQuad c (2 * k) (sL + sR) ≤ (sL + sR) ^ 2 / (2 * (k : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using truncQuad_le_sq_div c (2 * k) (sL + sR)
  have hsd_sq : |sL + sR| * |sL - sR| ≤ sL ^ 2 + sR ^ 2 := by
    have h1 : 0 ≤ (|sL + sR| - |sL - sR|) ^ 2 := sq_nonneg _
    have h2 : |sL + sR| ^ 2 = (sL + sR) ^ 2 := sq_abs _
    have h3 : |sL - sR| ^ 2 = (sL - sR) ^ 2 := sq_abs _
    nlinarith
  have hd_cube : |sL - sR| ^ 3 / (k : ℝ) ^ 2 ≤ 2 * c₁' * (sL ^ 2 + sR ^ 2) / (k : ℝ) := by
    have hsq : |sL - sR| ^ 2 ≤ 2 * (sL ^ 2 + sR ^ 2) := by
      rw [sq_abs]; nlinarith [sq_nonneg (sL + sR)]
    have hpow : |sL - sR| ^ 3 = |sL - sR| * |sL - sR| ^ 2 := by rw [pow_succ']
    rw [hpow]
    calc |sL - sR| * |sL - sR| ^ 2 / (k : ℝ) ^ 2
        ≤ (c₁' * (k : ℝ)) * (2 * (sL ^ 2 + sR ^ 2)) / (k : ℝ) ^ 2 := by
          gcongr
      _ = 2 * c₁' * (sL ^ 2 + sR ^ 2) / (k : ℝ) := by field_simp [hk_pos.ne']
  have hdev_simp : lam * |(sL - sR) - ξ| ≤
      lam * Cq + (α / 8) * (sL ^ 2 + sR ^ 2) / (k : ℝ) := by
    rw [abs_sub_comm]
    have h1 : |ξ - (sL - sR)| ≤ Cq + Cq * (1 + 2 * c₁') * (sL ^ 2 + sR ^ 2) / (k : ℝ) := by
      have hsd_div : |sL + sR| * |sL - sR| / (k : ℝ) ≤ (sL ^ 2 + sR ^ 2) / (k : ℝ) :=
        div_le_div_of_nonneg_right hsd_sq hk_pos.le
      calc |ξ - (sL - sR)|
          ≤ Cq * (1 + |sL + sR| * |sL - sR| / (k : ℝ) + |sL - sR| ^ 3 / (k : ℝ) ^ 2) := hdev
        _ ≤ Cq * (1 + (sL ^ 2 + sR ^ 2) / (k : ℝ) +
            2 * c₁' * (sL ^ 2 + sR ^ 2) / (k : ℝ)) := by gcongr
        _ = Cq + Cq * (1 + 2 * c₁') * (sL ^ 2 + sR ^ 2) / (k : ℝ) := by ring
    calc lam * |ξ - (sL - sR)|
        ≤ lam * (Cq + Cq * (1 + 2 * c₁') * (sL ^ 2 + sR ^ 2) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hlam.le
      _ = lam * Cq + (α / 8) * (sL ^ 2 + sR ^ 2) / (k : ℝ) := by rw [hα_eq]; ring
  rw [hqL, hqR]
  constructor
  · have hleft_sq : (sL + sR) ^ 2 / (2 * (k : ℝ)) ≤
        (3 / 4) * (sL ^ 2 / (k : ℝ)) + (3 / 2) * (sR ^ 2 / (k : ℝ)) := by
      rw [show (3 / 4) * (sL ^ 2 / (k : ℝ)) + (3 / 2) * (sR ^ 2 / (k : ℝ)) =
          ((3 / 2) * sL ^ 2 + 3 * sR ^ 2) / (2 * (k : ℝ)) by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (sL - 2 * sR)]
    have hq2' : α * truncQuad c (2 * k) (sL + sR) ≤
        α * ((3 / 4) * (sL ^ 2 / (k : ℝ)) + (3 / 2) * (sR ^ 2 / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (hq2.trans hleft_sq) hα_pos.le
    have hdivL : 0 ≤ sL ^ 2 / (k : ℝ) := by positivity
    have hdivR : 0 ≤ sR ^ 2 / (k : ℝ) := by positivity
    have hadd_div : (α / 8) * (sL ^ 2 + sR ^ 2) / (k : ℝ) =
        (α / 8) * (sL ^ 2 / (k : ℝ)) + (α / 8) * (sR ^ 2 / (k : ℝ)) := by ring
    nlinarith
  · have hright_sq : (sL + sR) ^ 2 / (2 * (k : ℝ)) ≤
        (3 / 2) * (sL ^ 2 / (k : ℝ)) + (3 / 4) * (sR ^ 2 / (k : ℝ)) := by
      rw [show (3 / 2) * (sL ^ 2 / (k : ℝ)) + (3 / 4) * (sR ^ 2 / (k : ℝ)) =
          (3 * sL ^ 2 + (3 / 2) * sR ^ 2) / (2 * (k : ℝ)) by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (2 * sL - sR)]
    have hq2' : α * truncQuad c (2 * k) (sL + sR) ≤
        α * ((3 / 2) * (sL ^ 2 / (k : ℝ)) + (3 / 4) * (sR ^ 2 / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (hq2.trans hright_sq) hα_pos.le
    have hdivL : 0 ≤ sL ^ 2 / (k : ℝ) := by positivity
    have hdivR : 0 ≤ sR ^ 2 / (k : ℝ) := by positivity
    have hadd_div : (α / 8) * (sL ^ 2 + sR ^ 2) / (k : ℝ) =
        (α / 8) * (sL ^ 2 / (k : ℝ)) + (α / 8) * (sR ^ 2 / (k : ℝ)) := by ring
    nlinarith

/-- Good-event 1-step dyadic recursion for `stage2BridgeKernel`. -/
lemma stage2BridgeKernel_good_step_le {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (P : KmtTiltParams M.ν')
    {c₀ c₁ c₀' c₁' c Cq lam α : ℝ} {m r : ℕ}
    (hc₀' : 0 < c₀') (hc₀'_le_c₀ : c₀' ≤ c₀)
    (hc₁' : 0 < c₁') (hc₁'_le_c₁ : c₁' ≤ c₁)
    (hc_eq : c = (c₀' + c₁') / 2) (hc_le : c ≤ 2 * min P.h₁ (3 / P.C₃))
    (hCq : 0 < Cq) (hlam : 0 < lam) (hlam_Cq : lam * Cq ≤ Real.log 2)
    (hα_eq : α = 8 * lam * Cq * (1 + 2 * c₁')) (h2α : 2 * α ≤ 1 / 32)
    (hdev : ∀ s d : ℝ, |s| ≤ c₀ * ((2 ^ m : ℕ) : ℝ) →
      |d| ≤ c₁ * ((2 ^ m : ℕ) : ℝ) →
      |stage2CondGaussian M (2 ^ m) s d - d| ≤
        Cq * (1 + |s| * |d| / ((2 ^ m : ℕ) : ℝ) + |d| ^ 3 / ((2 ^ m : ℕ) : ℝ) ^ 2))
    (hr : r ≤ 2 ^ (m + 1)) :
    ∃ r' : ℕ, r' ≤ 2 ^ m ∧
      ∫⁻ z in stage2GoodEvent c₀' c₁' m,
        (∫⁻ b : Fin (2 ^ (m + 1)) → ℝ,
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 ^ (m + 1)) r (fun i ↦ (z i).1) b| +
            α * truncQuad c (2 ^ (m + 1)) (sumFst (2 ^ (m + 1)) z)))
          ∂(stage2BridgeKernel M (m + 1) z))
        ∂(Measure.pi fun _ : Fin (2 ^ (m + 1)) ↦ M.νPair) ≤
      ENNReal.ofReal (2 * (Real.exp 1 + 2 / (1 - Real.exp (-(1 / 8))) + 2)) *
        ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
          (∫⁻ b : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 ^ m) r' (fun i ↦ (z i).1) b| +
              α * truncQuad c (2 ^ m) (sumFst (2 ^ m) z)))
            ∂(stage2BridgeKernel M m z))
          ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) := by
  set k : ℕ := 2 ^ m
  set n : ℕ := 2 ^ (m + 1)
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hc_pos : 0 < c := by linarith
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  set μk : Measure (Fin k → ℝ × Bool) := Measure.pi fun _ : Fin k ↦ M.νPair
  set μn : Measure (Fin n → ℝ × Bool) := Measure.pi fun _ : Fin n ↦ M.νPair
  set Cq_int : ℝ := Real.exp 1 + 2 / (1 - Real.exp (-(1 / 8))) + 2
  have hCq_int_nn : 0 ≤ Cq_int := by
    have hden : 0 < 1 - Real.exp (-(1 / 8)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  have hq_int : ∫⁻ u : Fin k → ℝ × Bool,
        ENNReal.ofReal (Real.exp (2 * α * truncQuad c k (sumFst k u))) ∂μk ≤
      ENNReal.ofReal Cq_int := by
    have hmg : Measurable (fun x : Fin k → ℝ ↦
        ENNReal.ofReal (Real.exp (2 * α * truncQuad c k (∑ i : Fin k, x i)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_truncQuad c k).comp
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))))
    have hcomp := (measurePreserving_pi_fst M k).lintegral_comp hmg
    simpa only [Function.comp_apply, sumFst_def] using
      hcomp.le.trans (lintegral_exp_truncQuad_le P hc_pos hc_le (by positivity) h2α hk1)
  have hexp2 : Real.exp (lam * Cq) ≤ 2 := by
    calc Real.exp (lam * Cq) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlam_Cq
      _ = 2 := Real.exp_log (by norm_num)
  let qFac (u : Fin k → ℝ × Bool) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (2 * α * truncQuad c k (sumFst k u)))
  have hm_qFac : Measurable qFac :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_truncQuad c k).comp (measurable_sumFst k))))
  let gInner (r' : ℕ) (u : Fin k → ℝ × Bool) : ℝ≥0∞ :=
    ∫⁻ b : Fin k → ℝ,
      ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r' (fun i ↦ (u i).1) b| +
        α * truncQuad c k (sumFst k u)))
      ∂(stage2BridgeKernel M m u)
  have hm_gInner (r' : ℕ) : Measurable (gInner r') := by
    let F : (Fin k → ℝ × Bool) × (Fin k → ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r' (fun i ↦ (p.1 i).1) p.2| +
        α * truncQuad c k (sumFst k p.1)))
    have hF : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul (continuous_abs.measurable.comp
          ((((measurable_prefixSum k r').comp
              (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp
                ((measurable_pi_apply i).comp measurable_fst))).sub
            (measurable_const.mul ((measurable_sumFst k).comp measurable_fst))).sub
            ((measurable_prefixSum k r').comp measurable_snd)))).add
          (measurable_const.mul ((measurable_truncQuad c k).comp
            ((measurable_sumFst k).comp measurable_fst)))))
    exact measurable_lintegral_measure_kernel (measurable_stage2BridgeKernel M m) hF
  have hdiff_eq (z : Fin n → ℝ × Bool) (hz : z ∈ stage2GoodEvent c₀' c₁' m) :
      stage2DiffLaw M m z = Measure.dirac (stage2CondGaussian M k
        (sumFst k (dyadicLeft m z) + sumFst k (dyadicRight m z))
        (sumFst k (dyadicLeft m z) - sumFst k (dyadicRight m z))) :=
    stage2DiffLaw_eq_dirac M m (mem_gaussianComponentEvent_iff.mp hz.1)
      (mem_gaussianComponentEvent_iff.mp hz.2.1)
  have hmp_split : MeasurePreserving (dyadicSplitEquiv m) μn (μk.prod μk) :=
    measurePreserving_dyadicSplitEquiv M.νPair m
  have hm_target (z : Fin n → ℝ × Bool) : Measurable (fun b : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
        α * truncQuad c n (sumFst n z)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (continuous_abs.measurable.comp
        (measurable_bridgePrefixDev_snd n r (fun i ↦ (z i).1)))).add measurable_const))
  have h2k_eq : n = 2 * k := by dsimp only [n, k]; rw [pow_succ']
  by_cases hrl : r ≤ k
  · refine ⟨r, hrl, ?_⟩
    have hinner (z : Fin n → ℝ × Bool) (hz : z ∈ stage2GoodEvent c₀' c₁' m) :
        ∫⁻ b : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
              α * truncQuad c n (sumFst n z)))
            ∂(stage2BridgeKernel M (m + 1) z) ≤
          ENNReal.ofReal 2 * (gInner r (dyadicLeft m z) * qFac (dyadicRight m z)) := by
      set zL := dyadicLeft m z
      set zR := dyadicRight m z
      set sL := sumFst k zL
      set sR := sumFst k zR
      set ξ := stage2CondGaussian M k (sL + sR) (sL - sR)
      have hdev_z : |ξ - (sL - sR)| ≤
          Cq * (1 + |sL + sR| * |sL - sR| / (k : ℝ) + |sL - sR| ^ 3 / (k : ℝ) ^ 2) :=
        hdev (sL + sR) (sL - sR)
          (hz.2.2.1.trans (mul_le_mul_of_nonneg_right hc₀'_le_c₀ (Nat.cast_nonneg k)))
          (hz.2.2.2.trans (mul_le_mul_of_nonneg_right hc₁'_le_c₁ (Nat.cast_nonneg k)))
      have halg := (good_quad_algebra hk1 hc₁' hc_eq hCq hlam hα_eq
        hz.2.2.1 hz.2.2.2 hdev_z).1
      have hdiff_z : stage2DiffLaw M m z = Measure.dirac ξ := hdiff_eq z hz
      rw [stage2BridgeKernel_succ, hdiff_z,
        lintegral_map (hm_target z) (measurable_dyadicCombine m)]
      have hm_prod : Measurable (fun w : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m w)| + α * truncQuad c n (sumFst n z)))) :=
        (hm_target z).comp (measurable_dyadicCombine m)
      rw [lintegral_prod _ hm_prod.aemeasurable]
      have hdir (p : (Fin k → ℝ) × (Fin k → ℝ)) :
          ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m (p, v))| + α * truncQuad c n (sumFst n z)))
              ∂(Measure.dirac ξ) =
            ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m (p, ξ))| + α * truncQuad c n (sumFst n z))) :=
        lintegral_dirac' ξ (hm_prod.comp (measurable_const.prodMk measurable_id))
      simp_rw [hdir]
      have hpt (p : (Fin k → ℝ) × (Fin k → ℝ)) :
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m (p, ξ))| + α * truncQuad c n (sumFst n z))) ≤
            (ENNReal.ofReal 2 * qFac zR) *
              ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r (fun i ↦ (zL i).1) p.1| +
                α * truncQuad c k sL)) := by
        dsimp only [qFac]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbr := bridgePrefixDev_dyadicCombine_le_left hrl z p.1 p.2 ξ
        have hsum_z : sumFst n z = sL + sR := sumFst_succ m z
        have hq_eq : truncQuad c n (sumFst n z) = truncQuad c (2 * k) (sL + sR) := by
          rw [hsum_z, h2k_eq]
        rw [hq_eq]
        have h1 : lam * |bridgePrefixDev n r (fun i ↦ (z i).1) (dyadicCombine m (p, ξ))| +
            α * truncQuad c (2 * k) (sL + sR) ≤
            lam * Cq + 2 * α * truncQuad c k sR +
              (lam * |bridgePrefixDev k r (fun i ↦ (zL i).1) p.1| + α * truncQuad c k sL) := by
          have := mul_le_mul_of_nonneg_left hbr hlam.le
          linarith [halg]
        calc Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) (dyadicCombine m (p, ξ))| +
              α * truncQuad c (2 * k) (sL + sR))
            ≤ Real.exp (lam * Cq + 2 * α * truncQuad c k sR +
                (lam * |bridgePrefixDev k r (fun i ↦ (zL i).1) p.1| + α * truncQuad c k sL)) :=
              Real.exp_le_exp.mpr h1
          _ = Real.exp (lam * Cq) * Real.exp (2 * α * truncQuad c k sR) *
                Real.exp (lam * |bridgePrefixDev k r (fun i ↦ (zL i).1) p.1| +
                  α * truncQuad c k sL) := by rw [Real.exp_add, Real.exp_add]
          _ ≤ 2 * Real.exp (2 * α * truncQuad c k sR) *
                Real.exp (lam * |bridgePrefixDev k r (fun i ↦ (zL i).1) p.1| +
                  α * truncQuad c k sL) := by gcongr
      refine (lintegral_mono hpt).trans ?_
      have hm_bL : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r (fun i ↦ (zL i).1) p.1| +
            α * truncQuad c k sL))) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul (continuous_abs.measurable.comp
            (measurable_bridgePrefixDev_snd k r (fun i ↦ (zL i).1)))).add measurable_const))).comp
          measurable_fst
      rw [lintegral_const_mul _ hm_bL, lintegral_prod _ hm_bL.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      change (ENNReal.ofReal 2 * qFac zR) * gInner r zL ≤
        ENNReal.ofReal 2 * (gInner r zL * qFac zR)
      ring_nf; exact le_rfl
    refine (setLIntegral_mono' (measurableSet_stage2GoodEvent c₀' c₁' m) hinner).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have hm_mul : Measurable (fun p : (Fin k → ℝ × Bool) × (Fin k → ℝ × Bool) ↦
        gInner r p.1 * qFac p.2) :=
      ((hm_gInner r).comp measurable_fst).mul (hm_qFac.comp measurable_snd)
    have hm_pair : Measurable (fun p : (Fin k → ℝ × Bool) × (Fin k → ℝ × Bool) ↦
        ENNReal.ofReal 2 * (gInner r p.1 * qFac p.2)) :=
      measurable_const.mul hm_mul
    have hpull := hmp_split.lintegral_comp hm_pair
    change ∫⁻ z, ENNReal.ofReal 2 *
        (gInner r ((dyadicSplitEquiv m z).1) * qFac ((dyadicSplitEquiv m z).2)) ∂μn ≤ _
    rw [hpull, lintegral_const_mul _ hm_mul,
      lintegral_prod_mul (hm_gInner r).aemeasurable hm_qFac.aemeasurable]
    rw [ENNReal.ofReal_mul (by norm_num)]
    calc ENNReal.ofReal 2 * ((∫⁻ u, gInner r u ∂μk) * (∫⁻ v, qFac v ∂μk))
        ≤ ENNReal.ofReal 2 * ((∫⁻ u, gInner r u ∂μk) * ENNReal.ofReal Cq_int) := by
          gcongr
      _ = ENNReal.ofReal 2 * ENNReal.ofReal Cq_int * ∫⁻ u, gInner r u ∂μk := by ring
  · have hr1 : k ≤ r := le_of_not_ge hrl
    have hr_sub : r - k ≤ k := by dsimp only [k, n] at *; rw [pow_succ'] at hr; omega
    refine ⟨r - k, hr_sub, ?_⟩
    have hinner (z : Fin n → ℝ × Bool) (hz : z ∈ stage2GoodEvent c₀' c₁' m) :
        ∫⁻ b : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
              α * truncQuad c n (sumFst n z)))
            ∂(stage2BridgeKernel M (m + 1) z) ≤
          ENNReal.ofReal 2 * (qFac (dyadicLeft m z) * gInner (r - k) (dyadicRight m z)) := by
      set zL := dyadicLeft m z
      set zR := dyadicRight m z
      set sL := sumFst k zL
      set sR := sumFst k zR
      set ξ := stage2CondGaussian M k (sL + sR) (sL - sR)
      have hdev_z : |ξ - (sL - sR)| ≤
          Cq * (1 + |sL + sR| * |sL - sR| / (k : ℝ) + |sL - sR| ^ 3 / (k : ℝ) ^ 2) :=
        hdev (sL + sR) (sL - sR)
          (hz.2.2.1.trans (mul_le_mul_of_nonneg_right hc₀'_le_c₀ (Nat.cast_nonneg k)))
          (hz.2.2.2.trans (mul_le_mul_of_nonneg_right hc₁'_le_c₁ (Nat.cast_nonneg k)))
      have halg := (good_quad_algebra hk1 hc₁' hc_eq hCq hlam hα_eq
        hz.2.2.1 hz.2.2.2 hdev_z).2
      have hdiff_z : stage2DiffLaw M m z = Measure.dirac ξ := hdiff_eq z hz
      rw [stage2BridgeKernel_succ, hdiff_z,
        lintegral_map (hm_target z) (measurable_dyadicCombine m)]
      have hm_prod : Measurable (fun w : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m w)| + α * truncQuad c n (sumFst n z)))) :=
        (hm_target z).comp (measurable_dyadicCombine m)
      rw [lintegral_prod _ hm_prod.aemeasurable]
      have hdir (p : (Fin k → ℝ) × (Fin k → ℝ)) :
          ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m (p, v))| + α * truncQuad c n (sumFst n z)))
              ∂(Measure.dirac ξ) =
            ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m (p, ξ))| + α * truncQuad c n (sumFst n z))) :=
        lintegral_dirac' ξ (hm_prod.comp (measurable_const.prodMk measurable_id))
      simp_rw [hdir]
      have hae : ∀ᵐ p : (Fin k → ℝ) × (Fin k → ℝ)
          ∂((stage2BridgeKernel M m zL).prod (stage2BridgeKernel M m zR)),
          ∑ j : Fin k, p.1 j = 0 := by
        have hm0 : MeasurableSet {p : (Fin k → ℝ) × (Fin k → ℝ) | ∑ j, p.1 j = 0} :=
          measurableSet_eq_fun
            (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
            measurable_const
        exact (Measure.ae_prod_iff_ae_ae hm0).mpr
          (by filter_upwards [stage2BridgeKernel_sum_zero_ae M m zL] with bL hbL
              exact ae_of_all _ fun _ ↦ hbL)
      have hpt : ∀ᵐ p : (Fin k → ℝ) × (Fin k → ℝ)
          ∂((stage2BridgeKernel M m zL).prod (stage2BridgeKernel M m zR)),
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1)
              (dyadicCombine m (p, ξ))| + α * truncQuad c n (sumFst n z))) ≤
            (ENNReal.ofReal 2 * qFac zL) *
              ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k (r - k) (fun i ↦ (zR i).1) p.2| +
                α * truncQuad c k sR)) := by
        filter_upwards [hae] with p hp
        dsimp only [qFac]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbr := bridgePrefixDev_dyadicCombine_le_right hr1 hr z p.1 p.2 hp ξ
        have hsum_z : sumFst n z = sL + sR := sumFst_succ m z
        have hq_eq : truncQuad c n (sumFst n z) = truncQuad c (2 * k) (sL + sR) := by
          rw [hsum_z, h2k_eq]
        rw [hq_eq]
        have h1 : lam * |bridgePrefixDev n r (fun i ↦ (z i).1) (dyadicCombine m (p, ξ))| +
            α * truncQuad c (2 * k) (sL + sR) ≤
            lam * Cq + 2 * α * truncQuad c k sL +
              (lam * |bridgePrefixDev k (r - k) (fun i ↦ (zR i).1) p.2| +
                α * truncQuad c k sR) := by
          have := mul_le_mul_of_nonneg_left hbr hlam.le
          linarith [halg]
        calc Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) (dyadicCombine m (p, ξ))| +
              α * truncQuad c (2 * k) (sL + sR))
            ≤ Real.exp (lam * Cq + 2 * α * truncQuad c k sL +
                (lam * |bridgePrefixDev k (r - k) (fun i ↦ (zR i).1) p.2| +
                  α * truncQuad c k sR)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (lam * Cq) * Real.exp (2 * α * truncQuad c k sL) *
                Real.exp (lam * |bridgePrefixDev k (r - k) (fun i ↦ (zR i).1) p.2| +
                  α * truncQuad c k sR) := by rw [Real.exp_add, Real.exp_add]
          _ ≤ 2 * Real.exp (2 * α * truncQuad c k sL) *
                Real.exp (lam * |bridgePrefixDev k (r - k) (fun i ↦ (zR i).1) p.2| +
                  α * truncQuad c k sR) := by gcongr
      refine (lintegral_mono_ae hpt).trans ?_
      have hm_bR : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k (r - k) (fun i ↦ (zR i).1) p.2| +
            α * truncQuad c k sR))) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul (continuous_abs.measurable.comp
            (measurable_bridgePrefixDev_snd k (r - k) (fun i ↦ (zR i).1)))).add
            measurable_const))).comp measurable_snd
      rw [lintegral_const_mul _ hm_bR, lintegral_prod _ hm_bR.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      change (ENNReal.ofReal 2 * qFac zL) * gInner (r - k) zR ≤
        ENNReal.ofReal 2 * (qFac zL * gInner (r - k) zR)
      ring_nf; exact le_rfl
    refine (setLIntegral_mono' (measurableSet_stage2GoodEvent c₀' c₁' m) hinner).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have hm_mul : Measurable (fun p : (Fin k → ℝ × Bool) × (Fin k → ℝ × Bool) ↦
        qFac p.1 * gInner (r - k) p.2) :=
      (hm_qFac.comp measurable_fst).mul ((hm_gInner (r - k)).comp measurable_snd)
    have hm_pair : Measurable (fun p : (Fin k → ℝ × Bool) × (Fin k → ℝ × Bool) ↦
        ENNReal.ofReal 2 * (qFac p.1 * gInner (r - k) p.2)) :=
      measurable_const.mul hm_mul
    have hpull := hmp_split.lintegral_comp hm_pair
    change ∫⁻ z, ENNReal.ofReal 2 *
        (qFac ((dyadicSplitEquiv m z).1) * gInner (r - k) ((dyadicSplitEquiv m z).2)) ∂μn ≤ _
    rw [hpull, lintegral_const_mul _ hm_mul,
      lintegral_prod_mul hm_qFac.aemeasurable (hm_gInner (r - k)).aemeasurable]
    rw [ENNReal.ofReal_mul (by norm_num)]
    calc ENNReal.ofReal 2 * ((∫⁻ u, qFac u ∂μk) * (∫⁻ v, gInner (r - k) v ∂μk))
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal Cq_int * (∫⁻ v, gInner (r - k) v ∂μk)) := by
          gcongr
      _ = ENNReal.ofReal 2 * ENNReal.ofReal Cq_int * ∫⁻ v, gInner (r - k) v ∂μk := by ring

/-- Polynomial-in-`2 ^ m` fixed-prefix exponential moment bound for `stage2BridgeKernel M m`. -/
theorem stage2BridgeKernel_fixed_r_exp_moment {ν : Measure ℝ}
    {t₀ : ℝ} (M : GaussianMixtureTruncation ν t₀) (hpS : 3 / 4 ≤ M.pS) (ht₀ : 0 < t₀)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (lam B₀ : ℝ) (A₀ : ℕ), 0 < lam ∧ 1 ≤ B₀ ∧
      ∀ (m r : ℕ), r ≤ 2 ^ m →
        ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
          (∫⁻ b : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) b|))
            ∂(stage2BridgeKernel M m z))
          ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤
          ENNReal.ofReal (B₀ * ((2 ^ m : ℕ) : ℝ) ^ A₀) := by
  obtain ⟨P⟩ := exists_kmtTiltParams
    (M.ν'_mean hmean) (M.ν'_var hvar) ht₀ M.ν'_exp
  set h₂ : ℝ := min P.h₁ (3 / P.C₃)
  have hC3_pos : 0 < P.C₃ := lt_of_lt_of_le zero_lt_one P.C₃_ge_one
  have hh₂ : 0 < h₂ := lt_min P.h₁_pos (by positivity)
  obtain ⟨c₀, c₁, Cq, n₁, hc₀, hc₁, hCq, _hn₁, hdev_all⟩ :=
    stage2CondGaussian_dev_le M (by linarith : 1 / 2 < M.pS) ht₀ hmean hvar
  set c₀' : ℝ := min c₀ h₂
  set c₁' : ℝ := min c₁ h₂
  have hc₀' : 0 < c₀' := lt_min hc₀ hh₂
  have hc₁' : 0 < c₁' := lt_min hc₁ hh₂
  have hc₀'_le_c₀ : c₀' ≤ c₀ := min_le_left _ _
  have hc₁'_le_c₁ : c₁' ≤ c₁ := min_le_left _ _
  have hc₀'_le_h₂ : c₀' ≤ h₂ := min_le_right _ _
  have hc₁'_le_h₂ : c₁' ≤ h₂ := min_le_right _ _
  set c : ℝ := (c₀' + c₁') / 2
  have hc_pos : 0 < c := by positivity
  have hc_le_2h₂ : c ≤ 2 * h₂ := by dsimp only [c]; linarith
  have hc₀'_le_2h₂ : c₀' ≤ 2 * h₂ := by linarith
  have hc₁'_le_2h₂ : c₁' ≤ 2 * h₂ := by linarith
  set γ : ℝ := min (Real.log 4 / 2) (min (c₀' ^ 2 / 16) (c₁' ^ 2 / 32))
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set Mexp : ℝ := ∫ x, Real.exp (t₀ * |x|) ∂M.ν'
  have hMexp_ge1 : 1 ≤ Mexp := by
    have h1 : ∫ _x, (1 : ℝ) ∂M.ν' ≤ ∫ x, Real.exp (t₀ * |x|) ∂M.ν' :=
      integral_mono (integrable_const 1) M.ν'_exp fun x ↦
        Real.one_le_exp (mul_nonneg ht₀.le (abs_nonneg x))
    simpa [integral_const, probReal_univ] using h1
  have hMexp_pos : 0 < Mexp := lt_of_lt_of_le zero_lt_one hMexp_ge1
  set D : ℝ := 8 * Cq * (1 + 2 * c₁')
  have hD : 0 < D := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set lam : ℝ := min (Real.log 2 / Cq)
    (min (1 / (64 * D))
      (min (t₀ / 6)
        (min (1 / 6)
          (min (γ * t₀ / (12 * Mexp)) (γ / (2 * (18 + 3 * D * c ^ 2)))))))
  have hlam : 0 < lam :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  set α : ℝ := D * lam
  have hα_eq : α = 8 * lam * Cq * (1 + 2 * c₁') := by dsimp only [α, D]; ring
  have hα_nn : 0 ≤ α := by positivity
  have hlam_Cq : lam * Cq ≤ Real.log 2 := by
    have h1 : lam ≤ Real.log 2 / Cq := min_le_left _ _
    exact (le_div_iff₀ hCq).mp h1
  have h2α : 2 * α ≤ 1 / 32 := by
    have h1 : lam ≤ 1 / (64 * D) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : lam * (64 * D) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    dsimp only [α]; linarith
  have h6lam : 6 * lam ≤ t₀ := by
    have h1 : lam ≤ t₀ / 6 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h4lam : 4 * lam ≤ t₀ := by linarith
  have h3lam : 3 * lam ≤ 1 / 2 := by
    have h1 : lam ≤ 1 / 6 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have h2lam : 2 * lam ≤ 1 / 2 := by linarith
  have hγ_x : (6 * lam / t₀) * Mexp ≤ γ / 2 := by
    have h1 : lam ≤ γ * t₀ / (12 * Mexp) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : lam * (12 * Mexp) ≤ γ * t₀ := (le_div_iff₀ (by positivity)).mp h1
    rw [div_mul_eq_mul_div, div_le_div_iff₀ ht₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hγ_b : 18 * lam + 3 * α * c ^ 2 ≤ γ / 2 := by
    have h1 : lam ≤ γ / (2 * (18 + 3 * D * c ^ 2)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 : lam * (2 * (18 + 3 * D * c ^ 2)) ≤ γ := (le_div_iff₀ (by positivity)).mp h1
    dsimp only [α]; linarith
  set Cq_int : ℝ := Real.exp 1 + 2 / (1 - Real.exp (-(1 / 8))) + 2
  have hCq_int_nn : 0 ≤ Cq_int := by
    have hden : 0 < 1 - Real.exp (-(1 / 8)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℕ, 2 * Cq_int + 1 ≤ (2 : ℝ) ^ A₀ := by
    obtain ⟨a, ha⟩ := exists_nat_gt (2 * Cq_int + 1)
    refine ⟨a, le_trans ha.le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
  set m₀ : ℕ := n₁
  set C_base : ℝ :=
    Real.exp (((2 ^ m₀ : ℕ) : ℝ) * (4 * lam / t₀) * Mexp) +
      Real.exp ((12 * lam + 2 * α * c ^ 2) * ((2 ^ m₀ : ℕ) : ℝ))
  set B₀ : ℝ := max C_base 10
  have hB₀_ge10 : 10 ≤ B₀ := le_max_right _ _
  have hB₀_ge_base : C_base ≤ B₀ := le_max_left _ _
  have hB₀_ge1 : 1 ≤ B₀ := by linarith
  have hbase_step (m r : ℕ) (hm : m ≤ m₀) (hr : r ≤ 2 ^ m) :
      ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
        (∫⁻ b : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) b| +
            α * truncQuad c (2 ^ m) (sumFst (2 ^ m) z)))
          ∂(stage2BridgeKernel M m z))
        ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤
        ENNReal.ofReal (B₀ * ((2 ^ m : ℕ) : ℝ) ^ A₀) := by
    refine (stage2BridgeKernel_base_le M ht₀ hlam hα_nn h4lam h2lam hr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hpow_le : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm
    have hle_base : Real.exp (((2 ^ m : ℕ) : ℝ) * (4 * lam / t₀) *
          (∫ x, Real.exp (t₀ * |x|) ∂M.ν')) +
        Real.exp ((12 * lam + 2 * α * c ^ 2) * ((2 ^ m : ℕ) : ℝ)) ≤ C_base := by
      change Real.exp (((2 ^ m : ℕ) : ℝ) * (4 * lam / t₀) * Mexp) +
        Real.exp ((12 * lam + 2 * α * c ^ 2) * ((2 ^ m : ℕ) : ℝ)) ≤ C_base
      dsimp only [C_base]
      refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
      · gcongr
      · gcongr
    have hpow_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ A₀ :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_two_pow)
    nlinarith
  have hind : ∀ (m r : ℕ), r ≤ 2 ^ m →
      ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
        (∫⁻ b : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) b| +
            α * truncQuad c (2 ^ m) (sumFst (2 ^ m) z)))
          ∂(stage2BridgeKernel M m z))
        ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤
        ENNReal.ofReal (B₀ * ((2 ^ m : ℕ) : ℝ) ^ A₀) := by
    intro m
    induction m with
    | zero => exact fun r hr ↦ hbase_step 0 r (Nat.zero_le m₀) hr
    | succ m ih =>
        intro r hr
        by_cases hsmall : m + 1 ≤ m₀
        · exact hbase_step (m + 1) r hsmall hr
        · have hm_ge : m₀ ≤ m := by omega
          have h2m_ge : n₁ ≤ 2 ^ m :=
            (Nat.lt_two_pow_self (n := n₁)).le.trans (Nat.pow_le_pow_right (by norm_num) hm_ge)
          have hG_meas := measurableSet_stage2GoodEvent c₀' c₁' m
          set μn := Measure.pi fun _ : Fin (2 ^ (m + 1)) ↦ M.νPair
          let f (z : Fin (2 ^ (m + 1)) → ℝ × Bool) : ℝ≥0∞ :=
            ∫⁻ b : Fin (2 ^ (m + 1)) → ℝ,
              ENNReal.ofReal (Real.exp
                (lam * |bridgePrefixDev (2 ^ (m + 1)) r (fun i ↦ (z i).1) b| +
                  α * truncQuad c (2 ^ (m + 1)) (sumFst (2 ^ (m + 1)) z)))
              ∂(stage2BridgeKernel M (m + 1) z)
          have hsplit : ∫⁻ z, f z ∂μn =
              (∫⁻ z in stage2GoodEvent c₀' c₁' m, f z ∂μn) +
                ∫⁻ z in (stage2GoodEvent c₀' c₁' m)ᶜ, f z ∂μn := by
            rw [← lintegral_add_measure, Measure.restrict_add_restrict_compl hG_meas]
          obtain ⟨r', hr', hgood⟩ := stage2BridgeKernel_good_step_le M P hc₀' hc₀'_le_c₀
            hc₁' hc₁'_le_c₁ rfl hc_le_2h₂ hCq hlam hlam_Cq hα_eq h2α
            (hdev_all (2 ^ m) h2m_ge) hr
          have hbad := stage2BridgeKernel_bad_step_le M hpS ht₀ P hc₀' hc₀'_le_2h₂ hc₁'
            hc₁'_le_2h₂ hlam hα_nn h6lam h3lam hγ_x hγ_b hr
          have hih := ih r' hr'
          have hgood' : ∫⁻ z in stage2GoodEvent c₀' c₁' m, f z ∂μn ≤
              ENNReal.ofReal (2 * Cq_int) *
                ENNReal.ofReal (B₀ * ((2 ^ m : ℕ) : ℝ) ^ A₀) :=
            hgood.trans (mul_le_mul_right hih _)
          change ∫⁻ z, f z ∂μn ≤ _
          rw [hsplit]
          refine (add_le_add hgood' hbad).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ A₀ :=
            one_le_pow₀ (by exact_mod_cast Nat.one_le_two_pow)
          have h10_le : (10 : ℝ) ≤ B₀ * ((2 ^ m : ℕ) : ℝ) ^ A₀ := by nlinarith
          have hpow_succ : ((2 ^ (m + 1) : ℕ) : ℝ) ^ A₀ =
              (2 : ℝ) ^ A₀ * ((2 ^ m : ℕ) : ℝ) ^ A₀ := by
            rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_pow]
          rw [hpow_succ]
          nlinarith
  refine ⟨lam, B₀, A₀, hlam, hB₀_ge1, fun m r hr ↦ ?_⟩
  refine (lintegral_mono fun z ↦ lintegral_mono fun b ↦ ?_).trans (hind m r hr)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hq_nn : 0 ≤ α * truncQuad c (2 ^ m) (sumFst (2 ^ m) z) :=
    mul_nonneg hα_nn (truncQuad_nonneg _ _ _)
  linarith

private lemma stage2Kernel_max_inner_le {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) {lam lam_b lam₀ : ℝ}
    (hlam : 0 < lam) (h2b : 2 * lam ≤ lam_b) (h20 : 2 * lam ≤ lam₀)
    (m : ℕ) (z : Fin (2 ^ m) → ℝ × Bool) :
    ∫⁻ w : Fin (2 ^ m) → ℝ,
        ENNReal.ofReal (Real.exp (lam *
          Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|)))
        ∂(stage2Kernel M m z) ≤
      (∑ r ∈ Finset.range (2 ^ m + 1),
        ∫⁻ b : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) b|))
          ∂(stage2BridgeKernel M m z)) +
      ∫⁻ w : Fin (2 ^ m) → ℝ,
        ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))
        ∂(stage2Kernel M m z) := by
  have hn : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hn_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hadd_m : Measurable (addRootVec (2 ^ m)) := (addRootVecCLM (2 ^ m)).continuous.measurable
  have hf_w : Measurable (fun w : Fin (2 ^ m) → ℝ ↦
      ENNReal.ofReal (Real.exp (lam *
        Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
          (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_finset_sup' _ _ fun r _ ↦
        continuous_abs.measurable.comp (measurable_const.sub (measurable_prefixSum (2 ^ m) r)))))
  rw [stage2Kernel_def, lintegral_map hf_w hadd_m]
  have hpt_p (p : (Fin (2 ^ m) → ℝ) × ℝ) :
      ENNReal.ofReal (Real.exp (lam *
          Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) -
              prefixSum (2 ^ m) r (addRootVec (2 ^ m) p)|))) ≤
        (∑ r ∈ Finset.range (2 ^ m + 1),
          ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|))) +
        ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - p.2|)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsup_le : Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
          (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) -
            prefixSum (2 ^ m) r (addRootVec (2 ^ m) p)|) ≤
        Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
          (fun r ↦ |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|) +
        |sumFst (2 ^ m) z - p.2| := by
      refine Finset.sup'_le _ _ fun r hr ↦ ?_
      have hrn : r ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have htri := abs_prefixSum_sub_addRootVec_le hn hrn (fun i ↦ (z i).1) p.1 p.2
      exact htri.trans (add_le_add
        (Finset.le_sup' (fun r' ↦
          |bridgePrefixDev (2 ^ m) r' (fun i ↦ (z i).1) p.1|) hr) le_rfl)
    have hsum_exp : Real.exp (2 * lam * Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
          (fun r ↦ |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|)) ≤
        ∑ r ∈ Finset.range (2 ^ m + 1),
          Real.exp (lam_b * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|) := by
      obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_mem_eq_sup'
        (s := Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
        (fun r ↦ |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|)
      rw [hmax]
      refine le_trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h2b (abs_nonneg _))) ?_
      exact Finset.single_le_sum (f := fun r ↦ Real.exp (lam_b *
        |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|))
        (fun _ _ ↦ (Real.exp_pos _).le) hr₀
    calc Real.exp (lam * Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) -
              prefixSum (2 ^ m) r (addRootVec (2 ^ m) p)|))
        ≤ Real.exp (lam * Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|) +
            lam * |sumFst (2 ^ m) z - p.2|) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left hsup_le hlam.le
          linarith
      _ ≤ Real.exp (2 * (lam * Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|))) +
          Real.exp (2 * (lam * |sumFst (2 ^ m) z - p.2|)) := exp_add_le_two_mul_add
      _ ≤ (∑ r ∈ Finset.range (2 ^ m + 1),
            Real.exp (lam_b * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|)) +
          Real.exp (lam₀ * |sumFst (2 ^ m) z - p.2|) := by
          refine add_le_add (by simpa [mul_assoc] using hsum_exp) ?_
          refine Real.exp_le_exp.mpr ?_
          have : 2 * (lam * |sumFst (2 ^ m) z - p.2|) =
              (2 * lam) * |sumFst (2 ^ m) z - p.2| := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h20 (abs_nonneg _)
  have hroot_eq :
      ∫⁻ p : (Fin (2 ^ m) → ℝ) × ℝ,
          ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - p.2|))
          ∂((stage2BridgeKernel M m z).prod
            (rootQuantileLaw M.ν' (2 ^ m) (fun i ↦ (z i).1))) =
        ∫⁻ w : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))
          ∂(stage2Kernel M m z) := by
    have hf_end : Measurable (fun w : Fin (2 ^ m) → ℝ ↦
        ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp
          (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))))
    rw [stage2Kernel_def, lintegral_map hf_end hadd_m]
    have hae : ∀ᵐ p : (Fin (2 ^ m) → ℝ) × ℝ
        ∂((stage2BridgeKernel M m z).prod
          (rootQuantileLaw M.ν' (2 ^ m) (fun i ↦ (z i).1))),
        ∑ i : Fin (2 ^ m), p.1 i = 0 := by
      have hm0 : MeasurableSet {p : (Fin (2 ^ m) → ℝ) × ℝ | ∑ i, p.1 i = 0} :=
        measurableSet_eq_fun
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
          measurable_const
      exact (Measure.ae_prod_iff_ae_ae hm0).mpr
        (by filter_upwards [stage2BridgeKernel_sum_zero_ae M m z] with b hb
            exact ae_of_all _ fun _ ↦ hb)
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with p hp
    have hsum_add : ∑ i : Fin (2 ^ m), addRootVec (2 ^ m) p i = p.2 := by
      simp only [addRootVec_apply, Finset.sum_add_distrib, hp, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hsum_add]
  have hm_r (r : ℕ) : Measurable (fun b : Fin (2 ^ m) → ℝ ↦
      ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) b|))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp
        (measurable_bridgePrefixDev_snd (2 ^ m) r (fun i ↦ (z i).1)))))
  have hm_sum_p : Measurable (fun p : (Fin (2 ^ m) → ℝ) × ℝ ↦
      ∑ r ∈ Finset.range (2 ^ m + 1),
        ENNReal.ofReal
          (Real.exp (lam_b * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) p.1|))) :=
    Finset.measurable_sum _ fun r _ ↦ (hm_r r).comp measurable_fst
  refine (lintegral_mono hpt_p).trans ?_
  rw [lintegral_add_left hm_sum_p, hroot_eq]
  refine add_le_add ?_ le_rfl
  rw [lintegral_prod _ hm_sum_p.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  exact le_of_eq (lintegral_finsetSum _ fun r _ ↦ hm_r r)

/-- **Combined Stage 2 exponential-moment package**: single `lam > 0` yielding BOTH uniform
endpoint exponential moment `≤ C₁` and polynomial-in-`2 ^ m` prefix-max exponential moment
`≤ K₁ * (2 ^ m) ^ A₁` across all dyadic scales `m : ℕ`. -/
theorem stage2Kernel_exp_moments {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (hpS : 3 / 4 ≤ M.pS) (ht₀ : 0 < t₀)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (lam C₁ K₁ : ℝ) (A₁ : ℕ), 0 < lam ∧ 1 ≤ C₁ ∧ 1 ≤ K₁ ∧
      (∀ m : ℕ,
        ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
          (∫⁻ w : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))
            ∂(stage2Kernel M m z))
          ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤ ENNReal.ofReal C₁) ∧
      (∀ m : ℕ,
        ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
          (∫⁻ w : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam *
              Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|)))
            ∂(stage2Kernel M m z))
          ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤
          ENNReal.ofReal (K₁ * ((2 ^ m : ℕ) : ℝ) ^ A₁)) := by
  obtain ⟨lam₀, C₁, hlam₀, hC₁, hend⟩ := stage2Kernel_end_exp_moment M ht₀ hmean hvar
  obtain ⟨lam_b, B₀, A₀, hlam_b, hB₀, hbridge⟩ :=
    stage2BridgeKernel_fixed_r_exp_moment M hpS ht₀ hmean hvar
  set lam : ℝ := min (lam_b / 2) (lam₀ / 2)
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have h2b : 2 * lam ≤ lam_b := by linarith [min_le_left (lam_b / 2) (lam₀ / 2)]
  have h20 : 2 * lam ≤ lam₀ := by linarith [min_le_right (lam_b / 2) (lam₀ / 2)]
  have hlam_le0 : lam ≤ lam₀ := by linarith
  set K₁ : ℝ := 2 * B₀ + C₁
  set A₁ : ℕ := A₀ + 1
  refine ⟨lam, C₁, K₁, A₁, hlam, hC₁, by linarith, fun m ↦ ?_, fun m ↦ ?_⟩
  · refine (lintegral_mono fun z ↦ lintegral_mono fun w ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hlam_le0 (abs_nonneg _)))).trans (hend m)
  · set n : ℕ := 2 ^ m
    have hn : 1 ≤ n := Nat.one_le_two_pow
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm_bridge_r (r : ℕ) : Measurable (fun z : Fin n → ℝ × Bool ↦
        ∫⁻ b : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r (fun i ↦ (z i).1) b|))
          ∂(stage2BridgeKernel M m z)) := by
      let F : (Fin n → ℝ × Bool) × (Fin n → ℝ) → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r (fun i ↦ (p.1 i).1) p.2|))
      have hF : Measurable F :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            ((((measurable_prefixSum n r).comp
                (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp
                  ((measurable_pi_apply i).comp measurable_fst))).sub
              (measurable_const.mul ((measurable_sumFst n).comp measurable_fst))).sub
              ((measurable_prefixSum n r).comp measurable_snd)))))
      exact measurable_lintegral_measure_kernel (measurable_stage2BridgeKernel M m) hF
    refine (lintegral_mono fun z ↦
      stage2Kernel_max_inner_le M hlam h2b h20 m z).trans ?_
    rw [lintegral_add_left (Finset.measurable_sum _ fun r _ ↦ hm_bridge_r r),
      lintegral_finsetSum _ fun r _ ↦ hm_bridge_r r]
    calc (∑ r ∈ Finset.range (n + 1),
            ∫⁻ z : Fin n → ℝ × Bool,
              (∫⁻ b : Fin n → ℝ,
                ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r (fun i ↦ (z i).1) b|))
                ∂(stage2BridgeKernel M m z))
              ∂(Measure.pi fun _ : Fin n ↦ M.νPair)) +
          (∫⁻ z : Fin n → ℝ × Bool,
            (∫⁻ w : Fin n → ℝ,
              ENNReal.ofReal (Real.exp (lam₀ * |sumFst n z - ∑ i : Fin n, w i|))
              ∂(stage2Kernel M m z))
            ∂(Measure.pi fun _ : Fin n ↦ M.νPair))
        ≤ (∑ _r ∈ Finset.range (n + 1), ENNReal.ofReal (B₀ * (n : ℝ) ^ A₀)) +
            ENNReal.ofReal C₁ := by
          refine add_le_add (Finset.sum_le_sum fun r hr ↦ ?_) (hend m)
          exact hbridge m r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      _ ≤ ENNReal.ofReal (K₁ * (n : ℝ) ^ A₁) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnp1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
          have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ A₁ := one_le_pow₀ hn_ge1
          have hterm1 :
              ((n + 1 : ℕ) : ℝ) * (B₀ * (n : ℝ) ^ A₀) ≤
                2 * B₀ * (n : ℝ) ^ A₁ := by
            calc ((n + 1 : ℕ) : ℝ) * (B₀ * (n : ℝ) ^ A₀)
                ≤ (2 * (n : ℝ)) * (B₀ * (n : ℝ) ^ A₀) := by gcongr
              _ = 2 * B₀ * (n : ℝ) ^ A₁ := by simp only [A₁, pow_succ]; ring
          have hterm2 : C₁ ≤ C₁ * (n : ℝ) ^ A₁ := by nlinarith
          dsimp only [K₁]
          linarith

end Stage2MaxMoment

end ProbabilityTheory
