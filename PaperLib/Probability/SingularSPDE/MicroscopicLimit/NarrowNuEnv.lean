module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowEnvelope

/-!
# Limit-Law Positive-Exponential Spatial Envelopes

Transfers the microscopic exponential $L^2$ and uniform-in-$r$ exponential $L^1$ envelopes from
`NarrowEnvelope` (`narrowWedge_exp_L2_envelope`, `narrowWedge_exp_L1_envelope`) to any
subsequential weak limit `ν` of `patchedNarrowTimeInterp` on $C((0, T], C(\mathbb{R}))$ via
compact-interval continuity, Fatou's lemma (`integral_le_liminf_of_tendsto_nonneg`), monotone
convergence (`lintegral_iSup`), and Tonelli's theorem.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section NuExponentialEnvelopes

private lemma integral_Icc_exp_spatialLinearInterp_le
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (n : ℕ) (u : ℤ → ℝ) :
    ∫ y in (-(n : ℝ))..(n : ℝ),
      Real.exp (γ * |y|) * |spatialLinearInterp N u y| ^ p ≤
      2 * Real.exp γ * (N : ℝ)⁻¹ *
        ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
          Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u x| ^ p := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let M : ℕ := n * N
  let f : ℝ → ℝ := fun y ↦ Real.exp (γ * |y|) * |spatialLinearInterp N u y| ^ p
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (((spatialLinearInterp N u).continuous.abs).pow p)
  let pts : ℕ → ℝ := fun k ↦ ((-((M : ℤ)) + (k : ℤ) : ℤ) : ℝ) / (N : ℝ)
  have hpts0 : pts 0 = -(n : ℝ) := by
    dsimp only [pts, M]; simp [div_eq_iff hN_ne, mul_comm]
  have hpts2M : pts (2 * M) = (n : ℝ) := by
    dsimp only [pts, M]; rw [div_eq_iff hN_ne]; push_cast; ring
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := pts) (n := 2 * M) (f := f) fun k _ ↦ hf_cont.intervalIntegrable (pts k) (pts (k + 1))
  rw [hpts0, hpts2M] at hsum_adj
  have hcell_bd : ∀ k : ℕ, k < 2 * M →
      let x : ℤ := -(M : ℤ) + (k : ℤ)
      ∫ y in pts k..pts (k + 1), f y ≤
        (N : ℝ)⁻¹ * Real.exp γ *
          (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u x| ^ p +
            Real.exp (γ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) * |u (x + 1)| ^ p) := by
    intro k _ x
    have hpts_k : pts k = (x : ℝ) / (N : ℝ) := by dsimp only [pts, x]
    have hpts_kp1 : pts (k + 1) = ((x + 1 : ℤ) : ℝ) / (N : ℝ) := by
      dsimp only [pts, x]; push_cast; ring
    rw [hpts_k, hpts_kp1]
    have hle : (x : ℝ) / (N : ℝ) ≤ ((x + 1 : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    let Ck : ℝ := Real.exp γ *
      (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u x| ^ p +
        Real.exp (γ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) * |u (x + 1)| ^ p)
    have hpt_ae : ∀ᵐ y ∂volume.restrict
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))), f y ≤ Ck := by
      have hne_end : volume ({((x + 1 : ℤ) : ℝ) / (N : ℝ)} : Set ℝ) = 0 :=
        Real.volume_singleton
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hne_end)] with y hy hy_ne
      have hy_lt : y < ((x + 1 : ℤ) : ℝ) / (N : ℝ) :=
        lt_of_le_of_ne hy.2 fun h ↦ hy_ne (by simpa using h)
      have hNy1 : (x : ℝ) < (N : ℝ) * y := (div_lt_iff₀' hN_pos).mp hy.1
      have hNy2 : (N : ℝ) * y < (x : ℝ) + 1 := by
        have := (lt_div_iff₀' hN_pos).mp hy_lt
        push_cast at this; linarith
      have hfl : ⌊(N : ℝ) * y⌋ = x := Int.floor_eq_iff.mpr ⟨hNy1.le, hNy2⟩
      have hθ0 : 0 ≤ Int.fract ((N : ℝ) * y) := Int.fract_nonneg _
      have hθ1 : Int.fract ((N : ℝ) * y) ≤ 1 := (Int.fract_lt_one _).le
      have hI : |spatialLinearInterp N u y| ^ p ≤ |u x| ^ p + |u (x + 1)| ^ p := by
        rw [spatialLinearInterp_apply_of_ne_zero (by omega), hfl]
        have hcv := abs_convex_pow_le hp hθ0 hθ1 (u x) (u (x + 1))
        exact hcv.trans (add_le_add
          (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) (by linarith))
          (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) hθ1))
      have hy_bd1 : |y| ≤ |(x : ℝ)| / (N : ℝ) + 1 := by
        have hsub : |y - (x : ℝ) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
          have : ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (x : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
            push_cast; field_simp [hN_ne]; ring
          linarith [hy.2]
        have htri : |y| ≤ |(x : ℝ) / (N : ℝ)| + |y - (x : ℝ) / (N : ℝ)| := by
          simpa [add_sub_cancel] using
            abs_add_le ((x : ℝ) / (N : ℝ)) (y - (x : ℝ) / (N : ℝ))
        have hinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
        rw [abs_div, abs_of_pos hN_pos] at htri
        linarith
      have hy_bd2 : |y| ≤ |((x + 1 : ℤ) : ℝ)| / (N : ℝ) + 1 := by
        have hsub : |((x + 1 : ℤ) : ℝ) / (N : ℝ) - y| ≤ (N : ℝ)⁻¹ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
          have : ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (x : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
            push_cast; field_simp [hN_ne]; ring
          linarith [hy.1]
        have htri : |y| ≤ |((x + 1 : ℤ) : ℝ) / (N : ℝ)| +
            |((x + 1 : ℤ) : ℝ) / (N : ℝ) - y| := by
          have := abs_add_le (((x + 1 : ℤ) : ℝ) / (N : ℝ))
            (y - ((x + 1 : ℤ) : ℝ) / (N : ℝ))
          rwa [add_sub_cancel, abs_sub_comm y _] at this
        have hinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
        rw [abs_div, abs_of_pos hN_pos] at htri
        linarith
      have hexp1 : Real.exp (γ * |y|) ≤
          Real.exp γ * Real.exp (γ * |(x : ℝ)| / (N : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by rw [mul_div_assoc]; nlinarith)
      have hexp2 : Real.exp (γ * |y|) ≤
          Real.exp γ * Real.exp (γ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by rw [mul_div_assoc]; nlinarith)
      dsimp only [f, Ck]
      calc Real.exp (γ * |y|) * |spatialLinearInterp N u y| ^ p
          ≤ Real.exp (γ * |y|) * (|u x| ^ p + |u (x + 1)| ^ p) :=
            mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
        _ = Real.exp (γ * |y|) * |u x| ^ p + Real.exp (γ * |y|) * |u (x + 1)| ^ p := by ring
        _ ≤ (Real.exp γ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * |u x| ^ p +
              (Real.exp γ * Real.exp (γ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ))) *
                |u (x + 1)| ^ p :=
            add_le_add (mul_le_mul_of_nonneg_right hexp1 (pow_nonneg (abs_nonneg _) _))
              (mul_le_mul_of_nonneg_right hexp2 (pow_nonneg (abs_nonneg _) _))
        _ = _ := by ring
    rw [intervalIntegral.integral_of_le hle]
    have hi_f : IntegrableOn f (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))) :=
      (hf_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hi_C : IntegrableOn (fun _ : ℝ ↦ Ck)
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine (setIntegral_mono_ae_restrict hi_f hi_C hpt_ae).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle]
    have hlen : ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (x : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
      push_cast; field_simp [hN_ne]; ring
    rw [hlen]; dsimp only [Ck]; ring
  let g : ℤ → ℝ := fun x ↦ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u x| ^ p
  have hg_nn : ∀ x : ℤ, 0 ≤ g x := fun x ↦
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) _)
  have hS1 : ∑ k ∈ Finset.range (2 * M), g (-(M : ℤ) + (k : ℤ)) ≤
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x := by
    by_cases hM0 : M = 0
    · simp [hM0, hg_nn 0]
    · have h_bij : ∑ k ∈ Finset.range (2 * M), g (-(M : ℤ) + (k : ℤ)) =
          ∑ x ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1), g x :=
        Finset.sum_bij (fun k _ ↦ -(M : ℤ) + (k : ℤ))
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun x hx ↦ ⟨(x + (M : ℤ)).toNat, Finset.mem_range.mpr (by
            simp only [Finset.mem_Icc] at hx; omega), by
            simp only [Finset.mem_Icc] at hx; omega⟩)
          (fun _ _ ↦ rfl)
      rw [h_bij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega) (fun x _ _ ↦ hg_nn x)
  have hS2 : ∑ k ∈ Finset.range (2 * M), g ((-(M : ℤ) + (k : ℤ)) + 1) ≤
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x := by
    by_cases hM0 : M = 0
    · simp [hM0, hg_nn 0]
    · have h_bij : ∑ k ∈ Finset.range (2 * M), g ((-(M : ℤ) + (k : ℤ)) + 1) =
          ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), g x :=
        Finset.sum_bij (fun k _ ↦ (-(M : ℤ) + (k : ℤ)) + 1)
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun x hx ↦ ⟨(x - 1 + (M : ℤ)).toNat, Finset.mem_range.mpr (by
            simp only [Finset.mem_Icc] at hx; omega), by
            simp only [Finset.mem_Icc] at hx; omega⟩)
          (fun _ _ ↦ rfl)
      rw [h_bij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega) (fun x _ _ ↦ hg_nn x)
  calc ∫ y in (-(n : ℝ))..(n : ℝ), f y
      = ∑ k ∈ Finset.range (2 * M), ∫ y in pts k..pts (k + 1), f y := hsum_adj.symm
    _ ≤ ∑ k ∈ Finset.range (2 * M), (N : ℝ)⁻¹ * Real.exp γ *
          (g (-(M : ℤ) + (k : ℤ)) + g ((-(M : ℤ) + (k : ℤ)) + 1)) :=
        Finset.sum_le_sum fun k hk ↦ hcell_bd k (Finset.mem_range.mp hk)
    _ = (N : ℝ)⁻¹ * Real.exp γ *
          ((∑ k ∈ Finset.range (2 * M), g (-(M : ℤ) + (k : ℤ))) +
            ∑ k ∈ Finset.range (2 * M), g ((-(M : ℤ) + (k : ℤ)) + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (N : ℝ)⁻¹ * Real.exp γ *
          ((∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x) +
            ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x) :=
        mul_le_mul_of_nonneg_left (add_le_add hS1 hS2) (by positivity)
    _ = 2 * Real.exp γ * (N : ℝ)⁻¹ *
          ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x := by ring

private lemma continuous_Icc_exp_eval {T : ℝ} (r : Ioc (0 : ℝ) T)
    {γ : ℝ} (hγ : 0 ≤ γ) {p : ℕ} (hp : p = 1 ∨ p = 2) (n : ℕ) :
    Continuous (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      ∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p) := by
  let K : ℝ := n
  have hK : 0 ≤ K := Nat.cast_nonneg n
  let restr : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → C(Icc (-K) K, ℝ) := fun f ↦
    (f r).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hrestr_c : Continuous restr :=
    (ContinuousMap.continuous_precomp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (-K) K, ℝ))).comp
      (continuous_eval_const r)
  let Φ : C(Icc (-K) K, ℝ) → ℝ := fun g ↦
    ∫ y in (-K)..K,
      (if hy : y ∈ Icc (-K) K then Real.exp (γ * |y|) * |g ⟨y, hy⟩| ^ p else 0)
  have heq : (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        ∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p) = Φ ∘ restr := by
    ext f
    dsimp only [Function.comp_apply, Φ, restr, K]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    rw [dite_eq_left hy]; rfl
  rw [heq]
  refine Continuous.comp ?_ hrestr_c
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hle : -K ≤ K := by linarith
  have hi : ∀ g : C(Icc (-K) K, ℝ), IntervalIntegrable
      (fun y ↦ if hy : y ∈ Icc (-K) K then Real.exp (γ * |y|) * |g ⟨y, hy⟩| ^ p else 0)
      volume (-K) K := fun g ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    have hcont_on : ContinuousOn
        (fun y ↦ if hy : y ∈ Icc (-K) K then Real.exp (γ * |y|) * |g ⟨y, hy⟩| ^ p else 0)
        (Icc (-K) K) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hdom : (Icc (-K) K).domRestrict
          (fun y ↦ if hy : y ∈ Icc (-K) K then
            Real.exp (γ * |y|) * |g ⟨y, hy⟩| ^ p else 0) =
          fun y : Icc (-K) K ↦ Real.exp (γ * |y.1|) * |g y| ^ p := by
        ext y; simp only [Set.domRestrict_apply, dite_eq_left y.2]
      rw [hdom]
      exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_abs.comp continuous_subtype_val))).mul
        ((g.continuous.abs).pow p)
    exact (hcont_on.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let B₀ : ℝ := (2 * K + 1) * Real.exp (γ * K) * (1 + 2 * ‖g₀‖)
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨min 1 (ε / B₀), lt_min zero_lt_one (div_pos hε hB₀), fun {g} hg ↦ ?_⟩
  have hg1 : dist g g₀ < 1 := hg.trans_le (min_le_left _ _)
  have hg2 : dist g g₀ < ε / B₀ := hg.trans_le (min_le_right _ _)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hi g) (hi g₀), ← Real.norm_eq_abs]
  have hpt : ∀ y ∈ Set.uIoc (-K) K,
      ‖(if hy : y ∈ Icc (-K) K then Real.exp (γ * |y|) * |g ⟨y, hy⟩| ^ p else 0) -
        (if hy : y ∈ Icc (-K) K then Real.exp (γ * |y|) * |g₀ ⟨y, hy⟩| ^ p else 0)‖ ≤
        Real.exp (γ * K) * (dist g g₀ * (1 + 2 * ‖g₀‖)) := fun y hy ↦ by
    rw [Set.uIoc_of_le hle] at hy
    have hyIcc : y ∈ Icc (-K) K := Ioc_subset_Icc_self hy
    rw [dite_eq_left hyIcc, dite_eq_left hyIcc, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (γ * |y|) ≤ Real.exp (γ * K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hyIcc) hγ)
    have hdiff : |g ⟨y, hyIcc⟩ - g₀ ⟨y, hyIcc⟩| ≤ dist g g₀ :=
      (Real.dist_eq _ _).symm.trans_le
        ((ContinuousMap.dist_le (f := g) (g := g₀) dist_nonneg).mp le_rfl ⟨y, hyIcc⟩)
    have hg₀y : |g₀ ⟨y, hyIcc⟩| ≤ ‖g₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g₀ ⟨y, hyIcc⟩
    have hpow : abs (|g ⟨y, hyIcc⟩| ^ p - |g₀ ⟨y, hyIcc⟩| ^ p) ≤
        dist g g₀ * (1 + 2 * ‖g₀‖) := by
      rcases hp with rfl | rfl
      · simp only [pow_one]
        have h1 : abs (|g ⟨y, hyIcc⟩| - |g₀ ⟨y, hyIcc⟩|) ≤
            |g ⟨y, hyIcc⟩ - g₀ ⟨y, hyIcc⟩| :=
          abs_abs_sub_abs_le_abs_sub _ _
        have h2 : |g ⟨y, hyIcc⟩ - g₀ ⟨y, hyIcc⟩| * 1 ≤
            dist g g₀ * (1 + 2 * ‖g₀‖) :=
          mul_le_mul hdiff (by linarith [norm_nonneg g₀]) zero_le_one dist_nonneg
        linarith
      · rw [sq_abs, sq_abs]
        have hfac : g ⟨y, hyIcc⟩ ^ 2 - g₀ ⟨y, hyIcc⟩ ^ 2 =
            (g ⟨y, hyIcc⟩ - g₀ ⟨y, hyIcc⟩) *
              (g ⟨y, hyIcc⟩ + g₀ ⟨y, hyIcc⟩) := by ring
        rw [hfac, abs_mul]
        have hsum : |g ⟨y, hyIcc⟩ + g₀ ⟨y, hyIcc⟩| ≤ 1 + 2 * ‖g₀‖ := by
          have htri : |g ⟨y, hyIcc⟩ + g₀ ⟨y, hyIcc⟩| ≤
              |g ⟨y, hyIcc⟩ - g₀ ⟨y, hyIcc⟩| + 2 * |g₀ ⟨y, hyIcc⟩| := by
            have := abs_add_le (g ⟨y, hyIcc⟩ - g₀ ⟨y, hyIcc⟩) (2 * g₀ ⟨y, hyIcc⟩)
            have heq2 : g ⟨y, hyIcc⟩ - g₀ ⟨y, hyIcc⟩ + 2 * g₀ ⟨y, hyIcc⟩ =
                g ⟨y, hyIcc⟩ + g₀ ⟨y, hyIcc⟩ := by ring
            rw [heq2, show |2 * g₀ ⟨y, hyIcc⟩| = 2 * |g₀ ⟨y, hyIcc⟩| by
              rw [abs_mul, abs_of_pos zero_lt_two]] at this
            exact this
          linarith [hdiff.trans hg1.le]
        exact mul_le_mul hdiff hsum (abs_nonneg _) dist_nonneg
    exact mul_le_mul hexp hpow (abs_nonneg _) (Real.exp_pos _).le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_lt ?_
  rw [show |K - -K| = 2 * K by rw [abs_of_nonneg (by linarith)]; ring]
  calc Real.exp (γ * K) * (dist g g₀ * (1 + 2 * ‖g₀‖)) * (2 * K)
      ≤ Real.exp (γ * K) * (dist g g₀ * (1 + 2 * ‖g₀‖)) * (2 * K + 1) := by
        gcongr; linarith
    _ = dist g g₀ * B₀ := by dsimp only [B₀]; ring
    _ < (ε / B₀) * B₀ := by gcongr
    _ = ε := div_mul_cancel₀ ε hB₀.ne'

private lemma narrowWedge_nu_exp_envelope
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hZ_am : ∀ N, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) =
      Measure.map (patchedNarrowTimeInterp hT Z N₀ N) (P N))
    {ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν))
    {γ B : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B) {p : ℕ} (hp : p = 1 ∨ p = 2)
    (r : Ioc (0 : ℝ) T)
    (hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∀ s ∈ Ioc (0 : ℝ) T, r.1 / 2 ≤ s →
        (∀ x : ℤ, Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ p) (P N)) ∧
        Summable (fun x : ℤ ↦ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ p ∂P N) ∧
        (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ p ∂P N ≤ B) :
    (∀ y : ℝ, Integrable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ |f r y| ^ p)
      (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))) ∧
    Integrable (fun y : ℝ ↦ Real.exp (γ * |y|) *
      ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), |f r y| ^ p
        ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))) ∧
    ∫ y : ℝ, Real.exp (γ * |y|) *
      ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), |f r y| ^ p
        ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ 2 * Real.exp γ * B := by
  obtain ⟨_, _, _, _, hν_L2⟩ :=
    narrowWedge_nu_weighted_L2_bound hT hMom hZ_am hμN_eq hsub hlim
  have hν_pt_int : ∀ y : ℝ,
      Integrable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ |f r y| ^ p)
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) := fun y ↦ by
    have h2 : Integrable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f r y ^ 2)
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) := (hν_L2 r y).1
    rcases hp with rfl | rfl
    · have hm : AEStronglyMeasurable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f r y)
          (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :=
        ((continuous_eval_const y).comp (continuous_eval_const r)).aestronglyMeasurable
      have hmlp : MemLp (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f r y) 2
          (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :=
        (memLp_two_iff_integrable_sq hm).mpr h2
      simpa only [pow_one] using (hmlp.integrable one_le_two).abs
    · simpa only [sq_abs] using h2
  let ε : ℝ := r.1 / 2
  have hε : 0 < ε := half_pos r.2.1
  let N_thr : ℕ := max N₀ (max 1 (Nat.ceil (2 * T / ε)))
  have hbound_n : ∀ n : ℕ,
      Integrable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        ∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p)
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ∧
      ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
        (∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p)
          ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ 2 * Real.exp γ * B := fun n ↦ by
    let Gn : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ := fun f ↦
      ∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p
    have hGc : Continuous Gn := continuous_Icc_exp_eval r hγ hp n
    have hGn_nn : ∀ f, 0 ≤ Gn f := fun f ↦
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
        mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) _)
    have hev_N : ∀ᶠ N : ℕ in atTop,
        Integrable (fun om ↦ Gn (patchedNarrowTimeInterp hT Z N₀ N om)) (P N) ∧
        ∫ om, Gn (patchedNarrowTimeInterp hT Z N₀ N om) ∂P N ≤ 2 * Real.exp γ * B := by
      filter_upwards [hN_ev, eventually_ge_atTop N_thr] with N hN_env hN
      rcases hN_env with ⟨_, hN_bd⟩
      have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
      have hN1 : 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
      have hN_ceil : 2 * T / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      let aN : ℝ := posStartTime T N
      have haN_pos : 0 < aN := posStartTime_pos hT N
      have haN_lt : aN < T := posStartTime_lt hT N
      have haN_half : aN ≤ ε / 2 := posStartTime_le_half hT hε hN_ceil
      have hstep_half : (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2 :=
        posTimeStep_le_half hT hε hN_ceil
      have ht_ge_aN : aN ≤ r.1 := haN_half.trans (by dsimp only [ε]; linarith [r.2.1])
      let Mg : ℕ := N ^ 3 + 1
      have hMg : 1 ≤ Mg := by omega
      obtain ⟨j, hj, hr_cell⟩ := exists_timeGridPt_mem_Icc haN_lt hMg ⟨ht_ge_aN, r.2.2⟩
      let hstep : ℝ := (T - aN) / (Mg : ℝ)
      have hh_pos : 0 < hstep := div_pos (sub_pos.mpr haN_lt) (by positivity)
      let θ : ℝ := (r.1 - timeGridPt aN T Mg j) / hstep
      have ht_gap : timeGridPt aN T Mg (j + 1) - timeGridPt aN T Mg j = hstep := by
        rw [timeGridPt_sub_timeGridPt]; push_cast; ring
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr_cell.1) hh_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [hr_cell.2, ht_gap])
      let t0 : ℝ := timeGridPt aN T Mg j
      let t1 : ℝ := timeGridPt aN T Mg (j + 1)
      have ht0_Ioc : t0 ∈ Ioc (0 : ℝ) T :=
        ⟨lt_of_lt_of_le haN_pos (timeGridPt_mem_Icc haN_lt.le hMg (by omega)).1,
         (timeGridPt_mem_Icc haN_lt.le hMg (by omega)).2⟩
      have ht1_Ioc : t1 ∈ Ioc (0 : ℝ) T :=
        ⟨lt_of_lt_of_le haN_pos (timeGridPt_mem_Icc haN_lt.le hMg (by omega)).1,
         (timeGridPt_mem_Icc haN_lt.le hMg (by omega)).2⟩
      have ht0_ge' : r.1 / 2 ≤ t0 := by
        dsimp only [ε, t0] at *; linarith [hr_cell.2, ht_gap, hstep_half]
      have ht1_ge' : r.1 / 2 ≤ t1 := by
        dsimp only [t1]; linarith [ht0_ge', hr_cell.1, hr_cell.2]
      rcases hN_bd t0 ht0_Ioc ht0_ge' with ⟨h0_int, h0_sum, h0_bd⟩
      rcases hN_bd t1 ht1_Ioc ht1_ge' with ⟨h1_int, h1_sum, h1_bd⟩
      have hpt_interp : ∀ om : Ω N, Gn (patchedNarrowTimeInterp hT Z N₀ N om) ≤
          2 * Real.exp γ * (N : ℝ)⁻¹ *
            ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
              Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                ((1 - θ) * |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p +
                  θ * |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p) := fun om ↦ by
        let u0 : ℤ → ℝ := fun z ↦ Z N ((N : ℝ) ^ 2 * t0) z om
        let u1 : ℤ → ℝ := fun z ↦ Z N ((N : ℝ) ^ 2 * t1) z om
        have heq_y : ∀ y : ℝ, patchedNarrowTimeInterp hT Z N₀ N om r y =
            (1 - θ) * spatialLinearInterp N u0 y +
              θ * spatialLinearInterp N u1 y := fun y ↦ by
          rw [patchedNarrowTimeInterp_of_le hT Z hN₀ om]
          change (piecewiseTimeInterpPos haN_pos haN_lt Mg
            (fun k ↦ spatialLinearInterp N
              (fun z ↦ Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg k.1) z om)) r) y = _
          rw [piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt Mg _ ht_ge_aN]
          exact piecewiseTimeInterp_apply_of_mem_Icc haN_lt hMg _ hj hr_cell y
        have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> omega
        have hi_lhs : IntervalIntegrable
            (fun y ↦ Real.exp (γ * |y|) * |patchedNarrowTimeInterp hT Z N₀ N om r y| ^ p)
            volume (-(n : ℝ)) (n : ℝ) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
            (((patchedNarrowTimeInterp hT Z N₀ N om r).continuous.abs).pow p)).intervalIntegrable
            _ _
        have hi_u0 : IntervalIntegrable
            (fun y ↦ Real.exp (γ * |y|) * |spatialLinearInterp N u0 y| ^ p)
            volume (-(n : ℝ)) (n : ℝ) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
            (((spatialLinearInterp N u0).continuous.abs).pow p)).intervalIntegrable _ _
        have hi_u1 : IntervalIntegrable
            (fun y ↦ Real.exp (γ * |y|) * |spatialLinearInterp N u1 y| ^ p)
            volume (-(n : ℝ)) (n : ℝ) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
            (((spatialLinearInterp N u1).continuous.abs).pow p)).intervalIntegrable _ _
        have hcv_int : Gn (patchedNarrowTimeInterp hT Z N₀ N om) ≤
            (1 - θ) * (∫ y in (-(n : ℝ))..(n : ℝ),
              Real.exp (γ * |y|) * |spatialLinearInterp N u0 y| ^ p) +
            θ * (∫ y in (-(n : ℝ))..(n : ℝ),
              Real.exp (γ * |y|) * |spatialLinearInterp N u1 y| ^ p) := by
          have hle_pt : ∀ y ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
              Real.exp (γ * |y|) * |patchedNarrowTimeInterp hT Z N₀ N om r y| ^ p ≤
              (1 - θ) * (Real.exp (γ * |y|) * |spatialLinearInterp N u0 y| ^ p) +
              θ * (Real.exp (γ * |y|) * |spatialLinearInterp N u1 y| ^ p) := fun y _ ↦ by
            rw [heq_y y]
            calc Real.exp (γ * |y|) *
                  |(1 - θ) * spatialLinearInterp N u0 y +
                    θ * spatialLinearInterp N u1 y| ^ p
                ≤ Real.exp (γ * |y|) * ((1 - θ) * |spatialLinearInterp N u0 y| ^ p +
                    θ * |spatialLinearInterp N u1 y| ^ p) :=
                  mul_le_mul_of_nonneg_left
                    (abs_convex_pow_le hp1 hθ0 hθ1 _ _) (Real.exp_pos _).le
              _ = _ := by ring
          have hmn : (-(n : ℝ)) ≤ (n : ℝ) := by linarith
          dsimp only [Gn]
          calc ∫ y in (-(n : ℝ))..(n : ℝ),
                  Real.exp (γ * |y|) * |patchedNarrowTimeInterp hT Z N₀ N om r y| ^ p
              ≤ ∫ y in (-(n : ℝ))..(n : ℝ),
                  ((1 - θ) * (Real.exp (γ * |y|) * |spatialLinearInterp N u0 y| ^ p) +
                    θ * (Real.exp (γ * |y|) * |spatialLinearInterp N u1 y| ^ p)) :=
                intervalIntegral.integral_mono_on hmn hi_lhs
                  ((hi_u0.const_mul _).add (hi_u1.const_mul _)) hle_pt
            _ = (1 - θ) * (∫ y in (-(n : ℝ))..(n : ℝ),
                    Real.exp (γ * |y|) * |spatialLinearInterp N u0 y| ^ p) +
                  θ * (∫ y in (-(n : ℝ))..(n : ℝ),
                    Real.exp (γ * |y|) * |spatialLinearInterp N u1 y| ^ p) := by
                rw [intervalIntegral.integral_add (hi_u0.const_mul _) (hi_u1.const_mul _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hb0 := integral_Icc_exp_spatialLinearInterp_le hN1 hγ hp1 n u0
        have hb1 := integral_Icc_exp_spatialLinearInterp_le hN1 hγ hp1 n u1
        have hlin : (1 - θ) * (2 * Real.exp γ * (N : ℝ)⁻¹ *
              ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u0 x| ^ p) +
            θ * (2 * Real.exp γ * (N : ℝ)⁻¹ *
              ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u1 x| ^ p) =
            2 * Real.exp γ * (N : ℝ)⁻¹ *
              ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                  ((1 - θ) * |u0 x| ^ p + θ * |u1 x| ^ p) := by
          simp only [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        calc Gn (patchedNarrowTimeInterp hT Z N₀ N om)
            ≤ (1 - θ) * (∫ y in (-(n : ℝ))..(n : ℝ),
                  Real.exp (γ * |y|) * |spatialLinearInterp N u0 y| ^ p) +
                θ * (∫ y in (-(n : ℝ))..(n : ℝ),
                  Real.exp (γ * |y|) * |spatialLinearInterp N u1 y| ^ p) := hcv_int
          _ ≤ (1 - θ) * (2 * Real.exp γ * (N : ℝ)⁻¹ *
                  ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                    Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u0 x| ^ p) +
                θ * (2 * Real.exp γ * (N : ℝ)⁻¹ *
                  ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                    Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |u1 x| ^ p) :=
              add_le_add (mul_le_mul_of_nonneg_left hb0 (sub_nonneg.mpr hθ1))
                (mul_le_mul_of_nonneg_left hb1 hθ0)
          _ = _ := hlin
      let Maj : Ω N → ℝ := fun om ↦ 2 * Real.exp γ * (N : ℝ)⁻¹ *
        ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
          Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
            ((1 - θ) * |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p +
              θ * |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p)
      have hMaj_int : Integrable Maj (P N) :=
        (integrable_finsetSum _ fun x _ ↦
          (((h0_int x).const_mul _).add ((h1_int x).const_mul _)).const_mul _).const_mul _
      have hGn_am : AEMeasurable (fun om ↦ Gn (patchedNarrowTimeInterp hT Z N₀ N om)) (P N) :=
        hGc.measurable.comp_aemeasurable (aemeasurable_patchedNarrowTimeInterp hT hZ_am N)
      have hGn_int : Integrable (fun om ↦ Gn (patchedNarrowTimeInterp hT Z N₀ N om)) (P N) :=
        hMaj_int.mono' hGn_am.aestronglyMeasurable (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (hGn_nn _)]; exact hpt_interp om)
      refine ⟨hGn_int, ?_⟩
      have hMaj_val : ∫ om, Maj om ∂P N =
          (1 - θ) * (2 * Real.exp γ * (N : ℝ)⁻¹ *
            ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
              Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                ∫ om, |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p ∂P N) +
          θ * (2 * Real.exp γ * (N : ℝ)⁻¹ *
            ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
              Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                ∫ om, |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p ∂P N) := by
        dsimp only [Maj]
        have hsum_i :
            ∫ om, ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                  ((1 - θ) * |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p +
                    θ * |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p) ∂P N =
              ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                ∫ om, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                  ((1 - θ) * |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p +
                    θ * |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p) ∂P N :=
          integral_finsetSum _ fun x _ ↦
            (((h0_int x).const_mul _).add ((h1_int x).const_mul _)).const_mul _
        rw [integral_const_mul, hsum_i]
        have hterm_int : ∀ x : ℤ,
            ∫ om, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                ((1 - θ) * |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p +
                  θ * |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p) ∂P N =
              (1 - θ) * (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                ∫ om, |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p ∂P N) +
              θ * (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                ∫ om, |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p ∂P N) := fun x ↦ by
          rw [integral_const_mul,
            integral_add ((h0_int x).const_mul _) ((h1_int x).const_mul _),
            integral_const_mul, integral_const_mul]
          ring
        simp_rw [hterm_int, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      have hs0 : (N : ℝ)⁻¹ *
          ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
          Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
            ∫ om, |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p ∂P N ≤ B := by
        calc _ ≤ (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              ∫ om, |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p ∂P N :=
            mul_le_mul_of_nonneg_left (h0_sum.sum_le_tsum _ fun x _ ↦
              mul_nonneg (Real.exp_pos _).le
                (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _))
              (inv_nonneg.mpr hN_pos.le)
          _ ≤ B := h0_bd
      have hs1 : (N : ℝ)⁻¹ *
          ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
          Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
            ∫ om, |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p ∂P N ≤ B := by
        calc _ ≤ (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              ∫ om, |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p ∂P N :=
            mul_le_mul_of_nonneg_left (h1_sum.sum_le_tsum _ fun x _ ↦
              mul_nonneg (Real.exp_pos _).le
                (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _))
              (inv_nonneg.mpr hN_pos.le)
          _ ≤ B := h1_bd
      calc ∫ om, Gn (patchedNarrowTimeInterp hT Z N₀ N om) ∂P N
          ≤ ∫ om, Maj om ∂P N := integral_mono hGn_int hMaj_int hpt_interp
        _ = (1 - θ) * (2 * Real.exp γ * ((N : ℝ)⁻¹ *
              ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                  ∫ om, |Z N ((N : ℝ) ^ 2 * t0) x om| ^ p ∂P N)) +
            θ * (2 * Real.exp γ * ((N : ℝ)⁻¹ *
              ∑ x ∈ Finset.Icc (-((n * N : ℕ) : ℤ)) ((n * N : ℕ) : ℤ),
                Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                  ∫ om, |Z N ((N : ℝ) ^ 2 * t1) x om| ^ p ∂P N)) := by
            rw [hMaj_val]; ring
        _ ≤ (1 - θ) * (2 * Real.exp γ * B) + θ * (2 * Real.exp γ * B) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs0 (by positivity))
                (sub_nonneg.mpr hθ1))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs1 (by positivity)) hθ0)
        _ = 2 * Real.exp γ * B := by ring
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_N
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.tendsto_atTop.eventually_ge_atTop N₁)
    have hlim_shift : Tendsto (fun k ↦ μN (subseq (k + k₀))) atTop (𝓝 ν) :=
      hlim.comp (tendsto_add_atTop_nat k₀)
    have h_mu_bd : ∀ k : ℕ,
        Integrable Gn (μN (subseq (k + k₀)) : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ∧
        ∫ f, Gn f ∂(μN (subseq (k + k₀)) : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤
          2 * Real.exp γ * B := fun k ↦ by
      have hk := hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k))
      have h_am := aemeasurable_patchedNarrowTimeInterp hT hZ_am (subseq (k + k₀))
      rw [hμN_eq, integrable_map_measure hGc.aestronglyMeasurable h_am,
        integral_map h_am hGc.aestronglyMeasurable]
      exact hk
    exact integral_le_liminf_of_tendsto_nonneg hlim_shift hGc hGn_nn (by positivity)
      (fun k ↦ (h_mu_bd k).1) (fun k ↦ (h_mu_bd k).2)
  let νM : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
    (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
  have hjoint_m : Measurable (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × ℝ ↦
      ENNReal.ofReal (Real.exp (γ * |q.2|) * |q.1 r q.2| ^ p)) := by
    have h_ev : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × ℝ ↦ q.1 r q.2) :=
      (continuous_eval (X := ℝ) (Y := ℝ)).comp
        (((continuous_eval_const r).comp continuous_fst).prodMk continuous_snd)
    exact (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp continuous_snd))).mul
      ((h_ev.abs).pow p)).measurable).ennreal_ofReal
  have hinner_m : Measurable (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × ℝ ↦
      ENNReal.ofReal (|q.1 r q.2| ^ p)) := by
    have h_ev : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × ℝ ↦ q.1 r q.2) :=
      (continuous_eval (X := ℝ) (Y := ℝ)).comp
        (((continuous_eval_const r).comp continuous_fst).prodMk continuous_snd)
    exact (((h_ev.abs).pow p).measurable).ennreal_ofReal
  have hinner_y_m : ∀ y : ℝ, Measurable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      ENNReal.ofReal (|f r y| ^ p)) := fun y ↦
    hinner_m.comp (measurable_id.prodMk measurable_const)
  have hlint_n : ∀ n : ℕ,
      ∫⁻ y : ℝ, (Ioc (-(n : ℝ)) (n : ℝ)).indicator
          (fun y ↦ ENNReal.ofReal (Real.exp (γ * |y|)) *
            ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM) y ≤
        ENNReal.ofReal (2 * Real.exp γ * B) := fun n ↦ by
    obtain ⟨hGn_int, hGn_bd⟩ := hbound_n n
    have hGn_nn : ∀ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
        0 ≤ ∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p := fun f ↦
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
        mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) _)
    have h_enn : ∫⁻ f, ENNReal.ofReal
          (∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p) ∂νM ≤
        ENNReal.ofReal (2 * Real.exp γ * B) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hGn_int (.of_forall hGn_nn)]
      exact ENNReal.ofReal_le_ofReal hGn_bd
    have h_rw_f : ∀ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
        ENNReal.ofReal (∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p) =
        ∫⁻ y in Ioc (-(n : ℝ)) (n : ℝ),
          ENNReal.ofReal (Real.exp (γ * |y|) * |f r y| ^ p) := fun f ↦ by
      have hle : (-(n : ℝ)) ≤ (n : ℝ) := by linarith
      have hc : Continuous (fun y : ℝ ↦ Real.exp (γ * |y|) * |f r y| ^ p) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
          (((f r).continuous.abs).pow p)
      rw [intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal
        ((hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) _))]
    have h_swap : ∫⁻ f, ENNReal.ofReal
          (∫ y in (-(n : ℝ))..(n : ℝ), Real.exp (γ * |y|) * |f r y| ^ p) ∂νM =
        ∫⁻ y in Ioc (-(n : ℝ)) (n : ℝ),
          ∫⁻ f, ENNReal.ofReal (Real.exp (γ * |y|) * |f r y| ^ p) ∂νM := by
      simp_rw [h_rw_f]
      exact lintegral_lintegral_swap hjoint_m.aemeasurable
    have h_split : ∫⁻ y in Ioc (-(n : ℝ)) (n : ℝ),
          ∫⁻ f, ENNReal.ofReal (Real.exp (γ * |y|) * |f r y| ^ p) ∂νM =
        ∫⁻ y : ℝ, (Ioc (-(n : ℝ)) (n : ℝ)).indicator
          (fun y ↦ ENNReal.ofReal (Real.exp (γ * |y|)) *
            ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM) y := by
      rw [← lintegral_indicator measurableSet_Ioc]
      congr 1; ext y
      by_cases hy : y ∈ Ioc (-(n : ℝ)) (n : ℝ)
      · simp_rw [indicator_of_mem hy]
        have heq : (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
            ENNReal.ofReal (Real.exp (γ * |y|) * |f r y| ^ p)) =
            fun f ↦ ENNReal.ofReal (Real.exp (γ * |y|)) * ENNReal.ofReal (|f r y| ^ p) := by
          ext f; exact ENNReal.ofReal_mul (Real.exp_pos _).le
        rw [heq, lintegral_const_mul _ (hinner_y_m y)]
      · simp [indicator_of_notMem hy]
    rwa [h_swap, h_split] at h_enn
  let Fn : ℕ → ℝ → ℝ≥0∞ := fun n y ↦
    (Ioc (-(n : ℝ)) (n : ℝ)).indicator
      (fun y ↦ ENNReal.ofReal (Real.exp (γ * |y|)) *
        ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM) y
  have h_mono : Monotone Fn := fun m n hmn y ↦ by
    dsimp only [Fn]
    by_cases hm : y ∈ Ioc (-(m : ℝ)) (m : ℝ)
    · have hn : y ∈ Ioc (-(n : ℝ)) (n : ℝ) := by
        have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        exact ⟨by linarith [hm.1], hm.2.trans hmn'⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · simp [indicator_of_notMem hm]
  have h_iSup : (fun y : ℝ ↦ ⨆ n : ℕ, Fn n y) =
      fun y ↦ ENNReal.ofReal (Real.exp (γ * |y|)) *
        ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM := by
    ext y; refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · dsimp only [Fn]
      by_cases hy : y ∈ Ioc (-(n : ℝ)) (n : ℝ)
      · rw [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    · obtain ⟨N, hN⟩ := exists_nat_gt |y|
      have hyn : y ∈ Ioc (-(N : ℝ)) (N : ℝ) := by
        rcases abs_lt.mp hN with ⟨h1, h2⟩; exact ⟨h1, h2.le⟩
      refine le_iSup_of_le N ?_
      dsimp only [Fn]; rw [indicator_of_mem hyn]
  have h_meas_n : ∀ n : ℕ, Measurable (Fn n) := fun n ↦
    Measurable.indicator
      (((Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)).measurable.ennreal_ofReal).mul
        (hinner_m.lintegral_prod_left'))
      measurableSet_Ioc
  have h_sup : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (γ * |y|)) *
        ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM ≤ ENNReal.ofReal (2 * Real.exp γ * B) := by
    rw [← h_iSup, lintegral_iSup h_meas_n h_mono]
    exact iSup_le hlint_n
  have h_eq_y : ∀ y : ℝ,
      ENNReal.ofReal (Real.exp (γ * |y|)) * ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM =
      ENNReal.ofReal (Real.exp (γ * |y|) * ∫ f, |f r y| ^ p ∂νM) := fun y ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hν_pt_int y)
      (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h_lint_real : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (γ * |y|) *
        ∫ f, |f r y| ^ p ∂νM) ≤ ENNReal.ofReal (2 * Real.exp γ * B) := by
    simpa only [h_eq_y] using h_sup
  have h_m_y : Measurable (fun y : ℝ ↦ Real.exp (γ * |y|) * ∫ f, |f r y| ^ p ∂νM) := by
    have h_enn_m : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (γ * |y|)) *
        ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_abs)).measurable.ennreal_ofReal).mul
        (hinner_m.lintegral_prod_left')
    have heq : (fun y : ℝ ↦ Real.exp (γ * |y|) * ∫ f, |f r y| ^ p ∂νM) =
        fun y ↦ (ENNReal.ofReal (Real.exp (γ * |y|)) *
          ∫⁻ f, ENNReal.ofReal (|f r y| ^ p) ∂νM).toReal := by
      ext y; rw [h_eq_y y, ENNReal.toReal_ofReal
        (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _))]
    rw [heq]; exact h_enn_m.ennreal_toReal
  have h_int_y : Integrable (fun y : ℝ ↦ Real.exp (γ * |y|) * ∫ f, |f r y| ^ p ∂νM) := by
    refine ⟨h_m_y.aestronglyMeasurable, ?_⟩
    rw [← hasFiniteIntegral_norm_iff,
      hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)]
    have heq :
        (fun y : ℝ ↦ ENNReal.ofReal ‖Real.exp (γ * |y|) * ∫ f, |f r y| ^ p ∂νM‖) =
        fun y ↦ ENNReal.ofReal (Real.exp (γ * |y|) * ∫ f, |f r y| ^ p ∂νM) := by
      ext y; rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _))]
    rw [heq]
    exact h_lint_real.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hν_pt_int, h_int_y, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal h_int_y
      (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _))]
  exact h_lint_real

/-- Transfers the microscopic exponential $L^2$ spatial envelope to any subsequential weak
limit `ν` of `patchedNarrowTimeInterp`: for every $\gamma \ge 0$, there exists $M_2 \ge 0$ such
that for every $r \in (0, T]$, $\int_{\mathbb{R}} e^{\gamma |y|}\,\mathbb{E}_\nu[f(r,y)^2]\,dy
\le M_2 / \sqrt{r}$. -/
theorem narrowWedge_nu_exp_L2_envelope
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {N₀ : ℕ}
    (hZ_am : ∀ N, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) =
      Measure.map (patchedNarrowTimeInterp hT Z N₀ N) (P N))
    {ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ M₂ ≥ (0 : ℝ), ∀ (r : Ioc (0 : ℝ) T),
      (∀ y : ℝ, Integrable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f r y ^ 2)
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))) ∧
      Integrable (fun y : ℝ ↦ Real.exp (γ * |y|) *
        ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), f r y ^ 2
          ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))) ∧
      ∫ y : ℝ, Real.exp (γ * |y|) *
        ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), f r y ^ 2
          ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ M₂ / √r.1 := by
  obtain ⟨M_Q, hMQ, hEv⟩ := narrowWedge_exp_L2_envelope hα hT hSemi hMom hInit hγ
  let M₂ : ℝ := 2 * Real.sqrt 2 * Real.exp γ * M_Q
  refine ⟨M₂, by dsimp only [M₂]; positivity, fun r ↦ ?_⟩
  let B : ℝ := Real.sqrt 2 * M_Q / √r.1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∀ s ∈ Ioc (0 : ℝ) T, r.1 / 2 ≤ s →
        (∀ x : ℤ, Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2) (P N)) ∧
        Summable (fun x : ℤ ↦ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N) ∧
        (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N ≤ B := by
    filter_upwards [hEv] with N ⟨⟨hN1, hInt⟩, hBd⟩
    refine ⟨hN1, fun s hs hs_ge ↦ ⟨(hInt s hs).1, ?_, ?_⟩⟩
    · simpa only [sq_abs] using (hInt s hs).2
    · have hbd_s := hBd s hs
      have hsq_pos : 0 < √s := Real.sqrt_pos.mpr hs.1
      have hr_pos : 0 < √r.1 := Real.sqrt_pos.mpr r.2.1
      have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      have htsum_le : (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N ≤ M_Q / √s := by
        simp_rw [sq_abs]
        exact (le_div_iff₀' hsq_pos).mpr hbd_s
      have hinv : M_Q / √s ≤ B := by
        have hsq_ge : √(r.1 / 2) ≤ √s := Real.sqrt_le_sqrt hs_ge
        have hsqrt_div : √r.1 / Real.sqrt 2 = √(r.1 / 2) := (Real.sqrt_div r.2.1.le 2).symm
        calc M_Q / √s ≤ M_Q / √(r.1 / 2) :=
              div_le_div_of_nonneg_left hMQ (Real.sqrt_pos.mpr (half_pos r.2.1)) hsq_ge
          _ = M_Q / (√r.1 / Real.sqrt 2) := by rw [hsqrt_div]
          _ = B := by dsimp only [B]; field_simp [hr_pos.ne', hsqrt2]
      exact htsum_le.trans hinv
  have hres := narrowWedge_nu_exp_envelope hT hMom hZ_am hμN_eq hsub hlim hγ hB
    (Or.inr rfl) r hN_ev
  refine ⟨fun y ↦ by simpa only [sq_abs] using hres.1 y, ?_, ?_⟩
  · simpa only [sq_abs] using hres.2.1
  · have h_eq : 2 * Real.exp γ * B = M₂ / √r.1 := by dsimp only [M₂, B]; ring
    simpa only [sq_abs, h_eq] using hres.2.2

/-- Transfers the uniform-in-$r$ microscopic exponential $L^1$ spatial envelope to any subsequential
weak limit `ν` of `patchedNarrowTimeInterp`: for every $\gamma \ge 0$, there exists $M_1 \ge 0$
such that for every $r \in (0, T]$, $\int_{\mathbb{R}} e^{\gamma |y|}\,\mathbb{E}_\nu[|f(r,y)|]\,dy
\le M_1$. -/
theorem narrowWedge_nu_exp_L1_envelope
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {N₀ : ℕ}
    (hZ_am : ∀ N, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) =
      Measure.map (patchedNarrowTimeInterp hT Z N₀ N) (P N))
    {ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ M₁ ≥ (0 : ℝ), ∀ (r : Ioc (0 : ℝ) T),
      (∀ y : ℝ, Integrable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f r y)
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))) ∧
      Integrable (fun y : ℝ ↦ Real.exp (γ * |y|) *
        ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), |f r y|
          ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))) ∧
      ∫ y : ℝ, Real.exp (γ * |y|) *
        ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), |f r y|
          ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ M₁ := by
  obtain ⟨M_1, hM1, hEv⟩ := narrowWedge_exp_L1_envelope hα hT hSemi hMom hInit hγ
  refine ⟨2 * Real.exp γ * M_1, by positivity, fun r ↦ ?_⟩
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∀ s ∈ Ioc (0 : ℝ) T, r.1 / 2 ≤ s →
        (∀ x : ℤ, Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 1) (P N)) ∧
        Summable (fun x : ℤ ↦ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 1 ∂P N) ∧
        (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 1 ∂P N ≤ M_1 := by
    filter_upwards [hEv] with N ⟨hN1, hBd⟩
    refine ⟨hN1, fun s hs _ ↦ ?_⟩
    rcases hBd s hs with ⟨hInt, hSum, hLe⟩
    refine ⟨fun x ↦ by simpa only [pow_one] using (hInt x).abs, ?_, ?_⟩
    · simpa only [pow_one] using hSum
    · simpa only [pow_one] using hLe
  have hres := narrowWedge_nu_exp_envelope hT hMom hZ_am hμN_eq hsub hlim hγ hM1
    (Or.inl rfl) r hN_ev
  refine ⟨fun y ↦ ?_, ?_, ?_⟩
  · have h_abs := hres.1 y
    simp only [pow_one] at h_abs
    have hm : AEStronglyMeasurable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f r y)
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :=
      ((continuous_eval_const y).comp (continuous_eval_const r)).aestronglyMeasurable
    exact (integrable_norm_iff hm).mp (by simpa only [Real.norm_eq_abs] using h_abs)
  · simpa only [pow_one] using hres.2.1
  · simpa only [pow_one] using hres.2.2

end NuExponentialEnvelopes

/-- `microscopicCovErrorPairing` vanishes when the test function $\varphi = 0$. -/
@[simp] lemma microscopicCovErrorPairing_zero_test (N : ℕ) (e : ℤ → ℤ → ℝ) :
    microscopicCovErrorPairing N 0 e = 0 := by
  simp [microscopicCovErrorPairing_def]

end ProbabilityTheory.MicroscopicLimit
