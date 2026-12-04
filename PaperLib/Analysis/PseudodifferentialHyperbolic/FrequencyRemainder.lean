module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.FrequencyPartition

/-!
# Littlewood–Paley Spatial-Convolution Remainder Bounds

This file proves the uniform-in-`N` `S⁰₀,₀` bounds for the Littlewood–Paley spatial-convolution
remainders `lpConvRem a j` used to reduce the Fefferman–Phong lower bound to localized
dyadic shells.

## Main results

- `lpConvRem`: spatial-convolution localization remainder for the `j`-th Littlewood–Paley shell.
- `lpConvRem_eq_fourierConvSymbol_sub`: exact algebraic identity linking `lpConvRem` to
  `fourierConvSymbol` of the cut-off shell symbol.
- `exists_lp_conv_remainder_S00`: uniform-in-`N` `S⁰₀,₀` derivative bounds on
  `∑_{j < N} lpConvRem a j`.
-/

open MeasureTheory Complex Real Filter Metric Topology SchwartzMap
open scoped FourierTransform InnerProductSpace RealInnerProductSpace ContDiff

@[expose] public section

namespace TauCeti.Symbol

open PaperLib (freqWignerKernel freqWignerKernel_eq_fourier integral_freqWignerKernel
  freqWignerKernel_neg_left freqWignerKernel_dilate fourierConvSymbol fourierConvSymbol_apply)

section ConvolutionRemainder

/-- Frequency-Wigner integrand `G φ t ζ = φ (ζ + t/2) * conj (φ (ζ - t/2))`. -/
private noncomputable def freqWigIntegrand {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (t ζ : CoordinateSpace n) : ℂ :=
  φ (ζ + (1 / 2 : ℝ) • t) * starRingEnd ℂ (φ (ζ - (1 / 2 : ℝ) • t))

private lemma freqWigIntegrand_supp {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    {R : ℝ} (hsupp : ∀ ξ, R < ‖ξ‖ → φ ξ = 0) (t ζ : CoordinateSpace n)
    (h : 2 * R < ‖t‖ ∨ R < ‖ζ‖) : freqWigIntegrand φ t ζ = 0 := by
  rcases h with ht | hζ
  · have htri : ‖t‖ ≤ ‖ζ + (1 / 2 : ℝ) • t‖ + ‖ζ - (1 / 2 : ℝ) • t‖ := by
      have heq : t = (ζ + (1 / 2 : ℝ) • t) - (ζ - (1 / 2 : ℝ) • t) := by module
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    by_cases h1 : R < ‖ζ + (1 / 2 : ℝ) • t‖
    · rw [freqWigIntegrand, hsupp _ h1, zero_mul]
    · have h2 : R < ‖ζ - (1 / 2 : ℝ) • t‖ := by linarith
      rw [freqWigIntegrand, hsupp _ h2, map_zero, mul_zero]
  · have htri : 2 * ‖ζ‖ ≤ ‖ζ + (1 / 2 : ℝ) • t‖ + ‖ζ - (1 / 2 : ℝ) • t‖ := by
      have heq : (2 : ℝ) • ζ = (ζ + (1 / 2 : ℝ) • t) + (ζ - (1 / 2 : ℝ) • t) := by module
      calc 2 * ‖ζ‖ = ‖(2 : ℝ) • ζ‖ := by rw [norm_smul, Real.norm_of_nonneg two_pos.le]
        _ ≤ ‖ζ + (1 / 2 : ℝ) • t‖ + ‖ζ - (1 / 2 : ℝ) • t‖ := by
          rw [heq]; exact norm_add_le _ _
    by_cases h1 : R < ‖ζ + (1 / 2 : ℝ) • t‖
    · rw [freqWigIntegrand, hsupp _ h1, zero_mul]
    · have h2 : R < ‖ζ - (1 / 2 : ℝ) • t‖ := by linarith
      rw [freqWigIntegrand, hsupp _ h2, map_zero, mul_zero]

private lemma freqWigIntegrand_joint_contDiff {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ)) :
    ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      freqWigIntegrand φ p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      φ (p.2 + (1 / 2 : ℝ) • p.1)) :=
    φ.smooth'.comp (contDiff_snd.add (contDiff_fst.const_smul (1 / 2 : ℝ)))
  have h2 : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      starRingEnd ℂ (φ (p.2 - (1 / 2 : ℝ) • p.1))) :=
    Complex.conjCLE.contDiff.comp
      (φ.smooth'.comp (contDiff_snd.sub (contDiff_fst.const_smul (1 / 2 : ℝ))))
  exact h1.mul h2

/-- Smoothness and differentiation under the integral sign in the frequency variable for
`freqWignerKernel φ w ζ`. -/
private lemma freqWignerKernel_contDiff_snd_and_fd {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    {R : ℝ} (hsupp : ∀ ξ, R < ‖ξ‖ → φ ξ = 0) (K : ℕ) (w : CoordinateSpace n) :
    ContDiff ℝ K (fun ζ ↦ freqWignerKernel φ w ζ) ∧
    ∀ k ≤ K, ∀ ζ, iteratedFDeriv ℝ k (fun η ↦ freqWignerKernel φ w η) ζ =
      ∫ t : CoordinateSpace n,
        (𝐞 (⟪t, w⟫) : ℂ) • iteratedFDeriv ℝ k (freqWigIntegrand φ t) ζ := by
  have hG_joint := freqWigIntegrand_joint_contDiff φ
  have hG_cd : ∀ t, ContDiff ℝ ∞ (freqWigIntegrand φ t) :=
    fun t ↦ contDiff_snd_of_joint hG_joint t
  let H : CoordinateSpace n → CoordinateSpace n → ℂ := fun t ζ ↦
    (𝐞 (⟪t, w⟫) : ℂ) • freqWigIntegrand φ t ζ
  have hF_eq : (fun ζ ↦ freqWignerKernel φ w ζ) = fun ζ ↦ ∫ t : CoordinateSpace n, H t ζ :=
    funext fun ζ ↦ freqWignerKernel_eq_fourier φ w ζ
  have hcomp_joint : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ H p.1 p.2) := by
    have hph : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (𝐞 (⟪p.1, w⟫) : ℂ)) := by
      have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 (⟪p.1, w⟫) : ℂ)) =
          fun p ↦ Complex.exp (((2 * π : ℂ) * Complex.I) * (⟪p.1, w⟫ : ℂ)) := by
        funext p; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
      rw [heq]
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_fst.inner ℝ contDiff_const))).cexp
    exact hph.mul hG_joint
  have hdom_bd : ∀ k ≤ K, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ closedBall (0 : CoordinateSpace n) (2 * R),
      ∀ ζ ∈ closedBall (0 : CoordinateSpace n) R,
        ‖iteratedFDeriv ℝ k (freqWigIntegrand φ t) ζ‖ ≤ B := fun k _ ↦ by
    have hH_cont := continuous_iteratedFDeriv_snd_of_joint (m := ∞) (k := k)
      (mod_cast le_top) hG_joint
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : CoordinateSpace n) (2 * R)).prod
      (isCompact_closedBall (0 : CoordinateSpace n) R)).exists_bound_of_continuousOn
        hH_cont.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun t ht ζ hζ ↦
      (hB (t, ζ) ⟨ht, hζ⟩).trans (le_max_left _ _)⟩
  choose BG hBG0 hBG using hdom_bd
  let bnd : ℕ → CoordinateSpace n → ℝ := fun k t ↦
    (closedBall (0 : CoordinateSpace n) (2 * R)).indicator
      (fun _ ↦ if h : k ≤ K then BG k h else 0) t
  have hbnd_int : ∀ k ≤ K, Integrable (bnd k) volume := fun k _ ↦
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hcd_all : ∀ᵐ t ∂(volume : Measure (CoordinateSpace n)), ContDiff ℝ K (H t) :=
    .of_forall fun t ↦ contDiff_const.mul ((hG_cd t).of_le (by simp))
  have hdom : ∀ k ≤ K, ∀ᵐ t, ∀ ζ, ‖iteratedFDeriv ℝ k (H t) ζ‖ ≤ bnd k t :=
    fun k hk ↦ .of_forall fun t ζ ↦ by
      rw [iteratedFDeriv_const_smul_apply' ((hG_cd t).contDiffAt.of_le (by simp)),
        norm_smul, Circle.norm_coe, one_mul]
      by_cases ht : t ∈ closedBall (0 : CoordinateSpace n) (2 * R)
      · by_cases hζ : ζ ∈ closedBall (0 : CoordinateSpace n) R
        · simp only [bnd, Set.indicator_of_mem ht, hk, ↓reduceDIte]
          exact hBG k hk t ht ζ hζ
        · have hzero : freqWigIntegrand φ t =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
            have hlt : R < ‖ζ‖ := by simpa [mem_closedBall_zero_iff] using hζ
            refine Filter.eventually_of_mem
              ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt) fun η hη ↦
              freqWigIntegrand_supp φ hsupp t η (Or.inr hη)
          rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
          simp [bnd, Set.indicator_of_mem ht, hk, hBG0 k hk]
      · have hzero : freqWigIntegrand φ t = fun _ ↦ 0 := funext fun η ↦
          freqWigIntegrand_supp φ hsupp t η (Or.inl (by simpa [mem_closedBall_zero_iff] using ht))
        rw [hzero]
        simp [bnd, Set.indicator_of_notMem ht]
  have hmeas : ∀ k ≤ K, ∀ ζ, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (H t) ζ) volume :=
    fun k _ ζ ↦
      ((continuous_iteratedFDeriv_snd_of_joint (f := H) (m := ∞) (k := k) (by simp)
        hcomp_joint).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  rw [hF_eq]
  refine ⟨contDiff_integral (N := K) hcd_all hmeas (bound := bnd) hbnd_int hdom, fun k hk ζ ↦ ?_⟩
  rw [congrFun (iteratedFDeriv_integral (N := K) hcd_all hmeas (bound := bnd) hbnd_int hdom hk) ζ]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  exact iteratedFDeriv_const_smul_apply' ((hG_cd t).contDiffAt.of_le (by simp))

/-- Rapid spatial decay of all frequency derivatives of `freqWignerKernel φ` for a compactly
supported smooth Schwartz function `φ`. -/
private lemma exists_freqWignerKernel_deriv_decay {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ ξ, R < ‖ξ‖ → φ ξ = 0) (K M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ w, ContDiff ℝ K (fun ζ ↦ freqWignerKernel φ w ζ)) ∧
      ∀ k ≤ K, ∀ (w ζ : CoordinateSpace n),
        (1 + ‖w‖) ^ M * ‖iteratedFDeriv ℝ k (fun η ↦ freqWignerKernel φ w η) ζ‖ ≤ C := by
  have hG_joint := freqWigIntegrand_joint_contDiff φ
  have hG_cd : ∀ t, ContDiff ℝ ∞ (freqWigIntegrand φ t) :=
    fun t ↦ contDiff_snd_of_joint hG_joint t
  have hker_cd := freqWignerKernel_contDiff_snd_and_fd φ hsupp K
  obtain ⟨K_dec, C_dec, hCdec0, hCdec⟩ :=
    exists_fourier_deriv_decay_of_support_subset (E := CoordinateSpace n) (by linarith : 0 < 2 * R)
      M 0
  have hword_bd : ∀ (k : ℕ) (_hk : k ≤ K) (r : Fin k → Fin n),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (w ζ : CoordinateSpace n),
        (1 + ‖w‖) ^ M *
          ‖coordinateDeriv (List.ofFn r) (fun η ↦ freqWignerKernel φ w η) ζ‖ ≤ C := by
    intro k hk r
    let h_rt : CoordinateSpace n → CoordinateSpace n → ℂ := fun ζ t ↦
      coordinateDeriv (List.ofFn r) (freqWigIntegrand φ t) ζ
    have hh_joint : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
        h_rt p.1 p.2) := by
      have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ h_rt p.1 p.2) =
          fun p ↦ iteratedFDeriv ℝ k (freqWigIntegrand φ p.2) p.1
            (fun i ↦ EuclideanSpace.single (r i) 1) := funext fun p ↦
        coordinateDeriv_ofFn_eq_iteratedFDeriv r ((hG_cd p.2).of_le (mod_cast le_top)) p.1
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ CoordinateSpace n) ℂ
        (fun i ↦ EuclideanSpace.single (r i) 1)).contDiff.comp
        ((contDiff_iteratedFDeriv_snd_of_joint (k := k) hG_joint).comp
          (contDiff_snd.prodMk contDiff_fst))
    have hh_supp : ∀ ζ t, 2 * R < ‖t‖ ∨ R < ‖ζ‖ → h_rt ζ t = 0 := fun ζ t h ↦ by
      rcases h with ht | hζ
      · have h0 : freqWigIntegrand φ t = fun _ ↦ 0 :=
          funext fun η ↦ freqWigIntegrand_supp φ hsupp t η (Or.inl ht)
        dsimp only [h_rt]
        rw [coordinateDeriv_ofFn_eq_iteratedFDeriv r ((hG_cd t).of_le (mod_cast le_top)) ζ, h0]
        simp
      · have h0 : freqWigIntegrand φ t =ᶠ[𝓝 ζ] fun _ ↦ 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hζ)
            fun η hη ↦ freqWigIntegrand_supp φ hsupp t η (Or.inr hη)
        dsimp only [h_rt]
        rw [coordinateDeriv_ofFn_eq_iteratedFDeriv r ((hG_cd t).of_le (mod_cast le_top)) ζ,
          (h0.iteratedFDeriv ℝ k).eq_of_nhds]
        simp
    have hB_t : ∀ m ≤ K_dec, ∃ Bm : ℝ, 0 ≤ Bm ∧
        ∀ ζ ∈ closedBall (0 : CoordinateSpace n) R,
        ∀ t ∈ closedBall (0 : CoordinateSpace n) (2 * R),
          ‖iteratedFDeriv ℝ m (h_rt ζ) t‖ ≤ Bm := fun m _ ↦ by
      have hcont := continuous_iteratedFDeriv_snd_of_joint (m := ∞) (k := m)
        (mod_cast le_top) hh_joint
      obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : CoordinateSpace n) R).prod
        (isCompact_closedBall (0 : CoordinateSpace n) (2 * R))).exists_bound_of_continuousOn
          hcont.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun ζ hζ t ht ↦
        (hB (ζ, t) ⟨hζ, ht⟩).trans (le_max_left _ _)⟩
    choose Bm hBm0 hBm using hB_t
    let Bg : ℝ := ∑ m ∈ Finset.range (K_dec + 1), if h : m ≤ K_dec then Bm m h else 0
    have hBg0 : 0 ≤ Bg := Finset.sum_nonneg fun m _ ↦ by
      split_ifs with h
      · exact hBm0 m h
      · exact le_rfl
    refine ⟨C_dec * Bg, mul_nonneg hCdec0 hBg0, fun w ζ ↦ ?_⟩
    let g : 𝓢(CoordinateSpace n, ℂ) := compactSupportToSchwartz (h_rt ζ)
      (contDiff_snd_of_joint hh_joint ζ)
      (HasCompactSupport.intro (isCompact_closedBall (0 : CoordinateSpace n) (2 * R)) fun t ht ↦
        hh_supp ζ t (Or.inl (by simpa [mem_closedBall_zero_iff] using ht)))
    have hg_eq : ∀ t, g t = h_rt ζ t := fun t ↦ compactSupportToSchwartz_apply _ _ _ t
    have hval : coordinateDeriv (List.ofFn r) (fun η ↦ freqWignerKernel φ w η) ζ =
        (𝓕 g) (-w) := by
      rw [coordinateDeriv_ofFn_eq_iteratedFDeriv r
          ((hker_cd w).1.of_le (by exact_mod_cast hk)) ζ,
        (hker_cd w).2 k hk ζ]
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ CoordinateSpace n) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ CoordinateSpace n) ℂ
          (fun i ↦ EuclideanSpace.single (r i) 1)
      have hint_ker : Integrable (fun t : CoordinateSpace n ↦
          (𝐞 (⟪t, w⟫) : ℂ) • iteratedFDeriv ℝ k (freqWigIntegrand φ t) ζ) volume := by
        have hsupp_int : ∀ t ∉ closedBall (0 : CoordinateSpace n) (2 * R),
            (𝐞 (⟪t, w⟫) : ℂ) • iteratedFDeriv ℝ k (freqWigIntegrand φ t) ζ = 0 := fun t ht ↦ by
          have h0 : freqWigIntegrand φ t = fun _ ↦ 0 := funext fun η ↦
            freqWigIntegrand_supp φ hsupp t η (Or.inl (by simpa [mem_closedBall_zero_iff] using ht))
          rw [h0]; simp
        have h1 : Continuous (fun t : CoordinateSpace n ↦ (𝐞 (⟪t, w⟫) : ℂ)) := by
          have heq : (fun t : CoordinateSpace n ↦ (𝐞 (⟪t, w⟫) : ℂ)) =
              fun t ↦ Complex.exp (((2 * π : ℂ) * Complex.I) * (⟪t, w⟫ : ℂ)) := by
            funext t; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
          rw [heq]; fun_prop
        have h2 : Continuous (fun t : CoordinateSpace n ↦
            iteratedFDeriv ℝ k (freqWigIntegrand φ t) ζ) :=
          (continuous_iteratedFDeriv_snd_of_joint (m := ∞) (k := k) (mod_cast le_top)
            hG_joint).comp (continuous_id.prodMk continuous_const)
        exact (h1.smul h2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall (0 : CoordinateSpace n) (2 * R)) hsupp_int)
      have hev := ev.integral_comp_comm hint_ker
      change ev (∫ t : CoordinateSpace n,
        (𝐞 (⟪t, w⟫) : ℂ) • iteratedFDeriv ℝ k (freqWigIntegrand φ t) ζ) = _
      rw [← hev, SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [ev]
      rw [ContinuousMultilinearMap.apply_apply, smul_apply,
        smul_eq_mul, Circle.smul_def, smul_eq_mul, inner_neg_right, neg_neg, hg_eq]
      congr 1
      exact (coordinateDeriv_ofFn_eq_iteratedFDeriv r
        ((hG_cd t).of_le (mod_cast le_top)) ζ).symm
    rw [hval]
    have hdec := hCdec g Bg hBg0 (fun t ht ↦ (hg_eq t).trans (hh_supp ζ t (Or.inl ht)))
      (fun m hm t ↦ by
        rw [show (g : CoordinateSpace n → ℂ) = h_rt ζ from funext hg_eq]
        by_cases hζ : ζ ∈ closedBall (0 : CoordinateSpace n) R
        · by_cases ht : t ∈ closedBall (0 : CoordinateSpace n) (2 * R)
          · refine (hBm m hm ζ hζ t ht).trans ?_
            have hle := Finset.single_le_sum
              (f := fun i ↦ if h : i ≤ K_dec then Bm i h else 0)
              (fun i _ ↦ by
                split_ifs with h
                · exact hBm0 i h
                · exact le_rfl)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
            simpa [hm] using hle
          · have h0 : h_rt ζ =ᶠ[𝓝 t] fun _ ↦ 0 :=
              Filter.eventually_of_mem
                ((isOpen_lt continuous_const continuous_norm).mem_nhds
                  (by simpa [mem_closedBall_zero_iff] using ht))
                fun s hs ↦ hh_supp ζ s (Or.inl hs)
            rw [(h0.iteratedFDeriv ℝ m).eq_of_nhds]; simp [hBg0]
        · have h0 : h_rt ζ = fun _ ↦ 0 := funext fun s ↦
            hh_supp ζ s (Or.inr (by simpa [mem_closedBall_zero_iff] using hζ))
          rw [h0]; simp [hBg0]) (-w)
    simpa [norm_iteratedFDeriv_zero, norm_neg] using hdec
  choose Cw hCw0 hCw using hword_bd
  let C : ℝ := ∑ k ∈ Finset.range (K + 1),
    if h : k ≤ K then ∑ r : Fin k → Fin n, Cw k h r else 0
  refine ⟨C, Finset.sum_nonneg fun k _ ↦ by
      split_ifs with h
      · exact Finset.sum_nonneg fun r _ ↦ hCw0 k h r
      · exact le_rfl,
    fun w ↦ (hker_cd w).1, fun k hk w ζ ↦ ?_⟩
  calc (1 + ‖w‖) ^ M * ‖iteratedFDeriv ℝ k (fun η ↦ freqWignerKernel φ w η) ζ‖
      ≤ (1 + ‖w‖) ^ M * ∑ r : Fin k → Fin n,
          ‖coordinateDeriv (List.ofFn r) (fun η ↦ freqWignerKernel φ w η) ζ‖ :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_le_sum_coordinateDeriv
            ((hker_cd w).1.of_le (by exact_mod_cast hk)) ζ)
          (by positivity)
    _ = ∑ r : Fin k → Fin n, (1 + ‖w‖) ^ M *
          ‖coordinateDeriv (List.ofFn r) (fun η ↦ freqWignerKernel φ w η) ζ‖ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ r : Fin k → Fin n, Cw k hk r := Finset.sum_le_sum fun r _ ↦ hCw k hk r w ζ
    _ ≤ C := by
        have hle := Finset.single_le_sum
          (f := fun m ↦ if h : m ≤ K then ∑ r : Fin m → Fin n, Cw m h r else 0)
          (fun m _ ↦ by
            split_ifs with h
            · exact Finset.sum_nonneg fun r _ ↦ hCw0 m h r
            · exact le_rfl)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
        simpa [hk] using hle

/-- Joint `C^K` regularity of `(w, ζ) ↦ freqWignerKernel φ w ζ` when `φ` has compact support. -/
private lemma contDiff_freqWignerKernel_pair {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    {R : ℝ} (hsupp : ∀ ξ, R < ‖ξ‖ → φ ξ = 0) (K : ℕ) :
    ContDiff ℝ K (fun u : CoordinateSpace n × CoordinateSpace n ↦
      freqWignerKernel φ u.1 u.2) := by
  let G : CoordinateSpace n → (CoordinateSpace n × CoordinateSpace n) → ℂ := fun τ u ↦
    (𝐞 (⟪τ, u.1⟫) : ℂ) * freqWigIntegrand φ τ u.2
  have heq : (fun u : CoordinateSpace n × CoordinateSpace n ↦ freqWignerKernel φ u.1 u.2) =
      fun u ↦ ∫ τ : CoordinateSpace n, G τ u :=
    funext fun u ↦ freqWignerKernel_eq_fourier φ u.1 u.2
  rw [heq]
  have hG_joint : ContDiff ℝ ∞ (fun p : CoordinateSpace n ×
      (CoordinateSpace n × CoordinateSpace n) ↦ G p.1 p.2) := by
    have hph : ContDiff ℝ ∞ (fun p : CoordinateSpace n ×
        (CoordinateSpace n × CoordinateSpace n) ↦ (𝐞 (⟪p.1, p.2.1⟫) : ℂ)) := by
      have h1 : (fun p : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
          (𝐞 (⟪p.1, p.2.1⟫) : ℂ)) = fun p ↦
          Complex.exp (((2 * π : ℂ) * Complex.I) * (⟪p.1, p.2.1⟫ : ℂ)) := by
        funext p; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
      rw [h1]
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_fst.inner ℝ contDiff_snd.fst))).cexp
    have hwig : ContDiff ℝ ∞ (fun p : CoordinateSpace n ×
        (CoordinateSpace n × CoordinateSpace n) ↦ freqWigIntegrand φ p.1 p.2.2) :=
      (freqWigIntegrand_joint_contDiff φ).comp (contDiff_fst.prodMk contDiff_snd.snd)
    exact hph.mul hwig
  have hG_cd : ∀ᵐ τ ∂(volume : Measure (CoordinateSpace n)), ContDiff ℝ K (G τ) :=
    .of_forall fun τ ↦ (contDiff_snd_of_joint hG_joint τ).of_le (mod_cast le_top)
  have hG_zero : ∀ τ, 2 * R < ‖τ‖ → ∀ u, G τ u = 0 := fun τ hτ u ↦ by
    simp [G, freqWigIntegrand_supp φ hsupp τ u.2 (Or.inl hτ)]
  rw [contDiff_iff_contDiffAt]
  intro u₀
  have hball_bd : ∀ m ≤ K, ∃ B : ℝ, 0 ≤ B ∧
      ∀ τ ∈ closedBall (0 : CoordinateSpace n) (2 * R),
      ∀ u ∈ closedBall u₀ 1, ‖iteratedFDeriv ℝ m (G τ) u‖ ≤ B := fun m _ ↦ by
    have hcont := continuous_iteratedFDeriv_snd_of_joint (m := ∞) (k := m)
      (mod_cast le_top) hG_joint
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : CoordinateSpace n) (2 * R)).prod
      (isCompact_closedBall u₀ 1)).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun τ hτ u hu ↦
      (hB (τ, u) ⟨hτ, hu⟩).trans (le_max_left _ _)⟩
  choose BG hBG0 hBG using hball_bd
  let bndG : ℕ → CoordinateSpace n → ℝ := fun m τ ↦
    (closedBall (0 : CoordinateSpace n) (2 * R)).indicator
      (fun _ ↦ if h : m ≤ K then BG m h else 0) τ
  have hcdOn : ContDiffOn ℝ K (fun u ↦ ∫ τ : CoordinateSpace n, G τ u) (ball u₀ 1) :=
    contDiffOn_integral_ball (N := K) hG_cd
      (fun m _ u _ ↦
        ((continuous_iteratedFDeriv_snd_of_joint (m := ∞) (k := m) (mod_cast le_top)
          hG_joint).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (bound := bndG)
      (fun m _ ↦ (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (fun m hm ↦ .of_forall fun τ u hu ↦ by
        by_cases hτ : τ ∈ closedBall (0 : CoordinateSpace n) (2 * R)
        · simp only [bndG, Set.indicator_of_mem hτ, hm, ↓reduceDIte]
          exact hBG m hm τ hτ u (ball_subset_closedBall hu)
        · have h0 : G τ = fun _ ↦ 0 := funext fun v ↦
            hG_zero τ (by simpa [mem_closedBall_zero_iff] using hτ) v
          rw [h0]; simp [bndG, Set.indicator_of_notMem hτ])
  exact hcdOn.contDiffAt (Metric.ball_mem_nhds u₀ zero_lt_one)

/-- Spatial-convolution localization remainder for the `j`-th Littlewood–Paley shell. -/
noncomputable def lpConvRem {n : ℕ} (a : Symbol n ℂ ℂ 2) (j : ℕ)
    (z : CoordinateSpace (n + n)) : ℂ :=
  (lpEnlarged n j (phaseSnd z) : ℂ) *
    (fourierConvSymbol (lpRootSchwartz n j) (fun w ↦ (symbolRealPhase a w : ℂ)) z -
      (lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (symbolRealPhase a z : ℂ))

@[simp]
theorem lpConvRem_apply {n : ℕ} (a : Symbol n ℂ ℂ 2) (j : ℕ) (z : CoordinateSpace (n + n)) :
    lpConvRem a j z =
      (lpEnlarged n j (phaseSnd z) : ℂ) *
        (fourierConvSymbol (lpRootSchwartz n j) (fun w ↦ (symbolRealPhase a w : ℂ)) z -
          (lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (symbolRealPhase a z : ℂ)) := by rfl

/-- Exact algebraic relation between `lpConvRem a j` and `fourierConvSymbol` of the cut-off
shell symbol `χ_j(ζ) f(x, ζ)`. -/
theorem lpConvRem_eq_fourierConvSymbol_sub {n : ℕ} (a : Symbol n ℂ ℂ 2) (j : ℕ)
    (z : CoordinateSpace (n + n)) :
    fourierConvSymbol (lpRootSchwartz n j)
        (fun w ↦ ((lpEnlarged n j (phaseSnd w) * symbolRealPhase a w : ℝ) : ℂ)) z -
      (lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (symbolRealPhase a z : ℂ) =
      lpConvRem a j z := by
  have hconv : fourierConvSymbol (lpRootSchwartz n j)
      (fun w ↦ ((lpEnlarged n j (phaseSnd w) * symbolRealPhase a w : ℝ) : ℂ)) z =
      (lpEnlarged n j (phaseSnd z) : ℂ) *
        fourierConvSymbol (lpRootSchwartz n j) (fun w ↦ (symbolRealPhase a w : ℂ)) z := by
    simp only [fourierConvSymbol_apply, phaseSnd_phaseJoin, Complex.ofReal_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ by ring)
  rw [hconv, lpConvRem_apply, mul_sub]
  congr 1
  have hmul := lpEnlarged_mul_lpRoot_sq n j (phaseSnd z)
  have hmulC : ((lpEnlarged n j (phaseSnd z) * lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) =
      ((lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) := by rw [hmul]
  push_cast at hmulC ⊢
  rw [← mul_assoc, hmulC]

/-- Spatial embedding `w ↦ phaseJoin n (w, 0)`. -/
private noncomputable def phaseInlCLM (n : ℕ) :
    CoordinateSpace n →L[ℝ] CoordinateSpace (n + n) :=
  (phaseJoin n).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (CoordinateSpace n) (CoordinateSpace n))

private lemma phaseInlCLM_apply {n : ℕ} (w : CoordinateSpace n) :
    phaseInlCLM n w = phaseJoin n (w, 0) := by rfl

private lemma norm_phaseInlCLM {n : ℕ} (w : CoordinateSpace n) :
    ‖phaseInlCLM n w‖ = ‖w‖ := by
  have hsq : ‖phaseInlCLM n w‖ ^ 2 = ‖w‖ ^ 2 := by
    simp [phaseInlCLM_apply, phaseJoin_norm_sq, phaseFst_phaseJoin, phaseSnd_phaseJoin]
  nlinarith [norm_nonneg (phaseInlCLM n w), norm_nonneg w]

private lemma phaseSnd_phaseInlCLM {n : ℕ} (w : CoordinateSpace n) :
    phaseSnd (phaseInlCLM n w) = 0 := by
  rw [phaseInlCLM_apply, phaseSnd_phaseJoin]

/-- Second-order Taylor integrand for the dilated spatial-convolution remainder. -/
private noncomputable def convRemKernel {n : ℕ} (a : Symbol n ℂ ℂ 2)
    (φ_ref : 𝓢(CoordinateSpace n, ℂ)) (s : ℝ) (p : CoordinateSpace n × ℝ)
    (z : CoordinateSpace (n + n)) : ℂ :=
  if p.2 ∈ Set.Icc (0 : ℝ) 1 then
    (((1 - p.2) * s⁻¹ ^ 2 : ℝ) : ℂ) *
      freqWignerKernel φ_ref p.1 (s⁻¹ • phaseSnd z) *
      ((iteratedFDeriv ℝ 2 (symbolRealPhase a)
        (z + (p.2 * s⁻¹) • phaseInlCLM n p.1)
        ![phaseInlCLM n p.1, phaseInlCLM n p.1] : ℝ) : ℂ)
  else 0

/-- Second-order Taylor + dilation + Fubini representation of the spatial-convolution remainder. -/
private lemma convRem_eq_integral_taylor {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (φ_ref : 𝓢(CoordinateSpace n, ℂ)) {R : ℝ} (hR : 0 < R)
    (hreal_ref : ∀ ξ, starRingEnd ℂ (φ_ref ξ) = φ_ref ξ)
    (hsupp_ref : ∀ ξ, R < ‖ξ‖ → φ_ref ξ = 0)
    {s : ℝ} (hs : 1 ≤ s) (φ_s : 𝓢(CoordinateSpace n, ℂ))
    (hφ_s : ∀ ξ, φ_s ξ = φ_ref (s⁻¹ • ξ)) (z : CoordinateSpace (n + n)) :
    fourierConvSymbol φ_s (fun w ↦ (symbolRealPhase a w : ℂ)) z -
      (φ_s (phaseSnd z) * starRingEnd ℂ (φ_s (phaseSnd z))) * (symbolRealPhase a z : ℂ) =
      ∫ p : CoordinateSpace n × ℝ, convRemKernel a φ_ref s p z := by
  have hs_pos : 0 < s := by linarith
  let f := symbolRealPhase a
  have hf_cd : ContDiff ℝ ∞ f := contDiff_symbolRealPhase a
  let ι₁ := phaseInlCLM n
  obtain ⟨Ck, hCk0, _, hCk⟩ := exists_freqWignerKernel_deriv_decay φ_ref hR hsupp_ref 0 (n + 3)
  obtain ⟨Ca0, hCa0, hCa⟩ := exists_norm_iteratedFDeriv_symbolRealPhase_le a ha 2
  have hint_y : Integrable (fun y : CoordinateSpace n ↦ (1 + ‖y‖) ^ (-(n + 1 : ℝ))) volume := by
    have hgt : (Module.finrank ℝ (CoordinateSpace n) : ℝ) < (n + 1 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_cast; omega
    exact integrable_one_add_norm hgt
  have hreal_s : ∀ ξ, starRingEnd ℂ (φ_s ξ) = φ_s ξ := fun ξ ↦ by rw [hφ_s, hreal_ref]
  have hshift : ∀ w : CoordinateSpace n,
      phaseJoin n (phaseFst z + w, phaseSnd z) = z + ι₁ w := fun w ↦ by
    rw [show ι₁ w = phaseJoin n (w, 0) from rfl]
    have heq : z = phaseJoin n (phaseFst z, phaseSnd z) := (phaseJoin_phaseFst_phaseSnd z).symm
    conv_rhs => rw [heq]
    rw [← map_add (phaseJoin n), Prod.mk_add_mk, add_zero]
  have hsupp_s : ∀ ξ, s * R < ‖ξ‖ → φ_s ξ = 0 := fun ξ hξ ↦ by
    rw [hφ_s]
    refine hsupp_ref _ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
      lt_div_iff₀ hs_pos, mul_comm]
    exact hξ
  obtain ⟨Ckw, hCkw0, _, hCkw⟩ :=
    exists_freqWignerKernel_deriv_decay φ_s (by positivity : 0 < s * R) hsupp_s 0 (n + 3)
  have hker_s_dec : ∀ w, ‖freqWignerKernel φ_s w (phaseSnd z)‖ ≤
      Ckw * (1 + ‖w‖) ^ (-(n + 3 : ℝ)) := fun w ↦ by
    have h := hCkw 0 le_rfl w (phaseSnd z)
    rw [norm_iteratedFDeriv_zero] at h
    rw [Real.rpow_neg (by positivity),
      show (n : ℝ) + 3 = ((n + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hker_s_cont : Continuous (fun w : CoordinateSpace n ↦
      freqWignerKernel φ_s w (phaseSnd z)) :=
    (contDiff_freqWignerKernel_pair φ_s hsupp_s 0).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hker_int : Integrable (fun w ↦ freqWignerKernel φ_s w (phaseSnd z)) volume := by
    refine (hint_y.const_mul Ckw).mono' hker_s_cont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    refine (hker_s_dec w).trans (mul_le_mul_of_nonneg_left ?_ hCkw0)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) (by linarith)
  have hlin_int : Integrable (fun w ↦
      freqWignerKernel φ_s w (phaseSnd z) * ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ)) volume := by
    refine (hint_y.const_mul (Ckw * ‖fderiv ℝ f z‖)).mono'
      (hker_s_cont.mul (Complex.continuous_ofReal.comp
        ((fderiv ℝ f z).continuous.comp ι₁.continuous))).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hfd : |fderiv ℝ f z (ι₁ w)| ≤ ‖fderiv ℝ f z‖ * ‖w‖ := by
      simpa [ι₁, norm_phaseInlCLM w] using (fderiv ℝ f z).le_opNorm (ι₁ w)
    have hw1 : ‖w‖ ≤ 1 + ‖w‖ := by linarith
    calc ‖freqWignerKernel φ_s w (phaseSnd z)‖ * |fderiv ℝ f z (ι₁ w)|
        ≤ (Ckw * (1 + ‖w‖) ^ (-(n + 3 : ℝ))) * (‖fderiv ℝ f z‖ * (1 + ‖w‖)) :=
          mul_le_mul (hker_s_dec w)
            (hfd.trans (mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)))
            (abs_nonneg _) (by positivity)
      _ = Ckw * ‖fderiv ℝ f z‖ * ((1 + ‖w‖) ^ (-(n + 3 : ℝ)) * (1 + ‖w‖) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = Ckw * ‖fderiv ℝ f z‖ * (1 + ‖w‖) ^ (-(n + 2 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
      _ ≤ Ckw * ‖fderiv ℝ f z‖ * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) (by linarith))
            (by positivity)
  have hrem_w : ∀ w : CoordinateSpace n,
      (f (z + ι₁ w) : ℂ) = (f z : ℂ) + ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ) +
        ∫ t in Set.Icc (0 : ℝ) 1,
          (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ) := by
    intro w
    have htay := taylor_order_two_integral_rem (hf_cd.of_le (by simp)) z (ι₁ w)
    have hint_eq : ∫ t in (0 : ℝ)..1,
        (1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] =
        ∫ t in Set.Icc (0 : ℝ) 1,
          (1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    rw [hint_eq] at htay
    have hreal : f (z + ι₁ w) = f z + fderiv ℝ f z (ι₁ w) +
        ∫ t in Set.Icc (0 : ℝ) 1,
          (1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] := by linarith
    have hof' : ∫ t in Set.Icc (0 : ℝ) 1,
        (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ) =
        ((∫ t in Set.Icc (0 : ℝ) 1,
          (1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ) :=
      integral_ofReal
    rw [hreal, Complex.ofReal_add, Complex.ofReal_add, ← hof']
  have h2_bd : ∀ (w : CoordinateSpace n) (t : ℝ),
      ‖iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w]‖ ≤
        Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * ‖w‖ ^ 2 := fun w t ↦ by
    have hsnd_eq : phaseSnd (z + t • ι₁ w) = phaseSnd z := by
      rw [phaseSnd_add, phaseSnd_smul, phaseSnd_phaseInlCLM, smul_zero, add_zero]
    calc ‖iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w]‖
        ≤ ‖iteratedFDeriv ℝ 2 f (z + t • ι₁ w)‖ *
            ∏ i : Fin 2, ‖(![ι₁ w, ι₁ w] : Fin 2 → _) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 f (z + t • ι₁ w)‖ * ‖w‖ ^ 2 := by
          simp [Fin.prod_univ_two, ι₁, norm_phaseInlCLM, sq]
      _ ≤ (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2)) * ‖w‖ ^ 2 := by
          gcongr; simpa [hsnd_eq] using hCa (z + t • ι₁ w)
  have hrem_int : Integrable (fun w : CoordinateSpace n ↦
      freqWignerKernel φ_s w (phaseSnd z) *
        ∫ t in Set.Icc (0 : ℝ) 1,
          (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)) volume := by
    have hcont_rem : Continuous (fun w : CoordinateSpace n ↦
        ∫ t in Set.Icc (0 : ℝ) 1,
          (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)) := by
      have h_joint : Continuous (fun p : CoordinateSpace n × ℝ ↦
          (((1 - p.2) * iteratedFDeriv ℝ 2 f (z + p.2 • ι₁ p.1)
            ![ι₁ p.1, ι₁ p.1] : ℝ) : ℂ)) := by
        have harg : Continuous (fun p : CoordinateSpace n × ℝ ↦ z + p.2 • ι₁ p.1) :=
          continuous_const.add (continuous_snd.smul (ι₁.continuous.comp continuous_fst))
        have hfv : Continuous (fun p : CoordinateSpace n × ℝ ↦
            fderiv ℝ (fderiv ℝ f) (z + p.2 • ι₁ p.1) (ι₁ p.1) (ι₁ p.1)) :=
          ((((hf_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
            (by simp)).continuous.comp harg).clm_apply
            (ι₁.continuous.comp continuous_fst)).clm_apply (ι₁.continuous.comp continuous_fst)
        have heq_f : (fun p : CoordinateSpace n × ℝ ↦
            (((1 - p.2) * iteratedFDeriv ℝ 2 f (z + p.2 • ι₁ p.1)
              ![ι₁ p.1, ι₁ p.1] : ℝ) : ℂ)) =
            fun p ↦ (((1 - p.2) *
              fderiv ℝ (fderiv ℝ f) (z + p.2 • ι₁ p.1) (ι₁ p.1) (ι₁ p.1) : ℝ) : ℂ) := by
          funext p; congr 2; rw [iteratedFDeriv_two_apply]; rfl
        rw [heq_f]
        exact Complex.continuous_ofReal.comp ((continuous_const.sub continuous_snd).mul hfv)
      refine continuous_iff_continuousAt.2 fun w₀ ↦ ?_
      have hdom_w : ∀ᶠ w in 𝓝 w₀, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          ‖(((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)‖ ≤
            Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * (‖w₀‖ + 1) ^ 2 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ zero_lt_one) fun w hw ↦ ?_
        refine (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2])]
        have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
          have hd : ‖w - w₀‖ < 1 := by simpa [dist_eq_norm] using hw
          have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (w - w₀) w₀
          linarith
        calc (1 - t) * |iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w]|
            ≤ 1 * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * ‖w‖ ^ 2) := by
              gcongr
              · linarith [ht.1]
              · exact h2_bd w t
          _ ≤ Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * (‖w₀‖ + 1) ^ 2 := by
              rw [one_mul]; gcongr
      exact MeasureTheory.continuousAt_of_dominated
        (Filter.Eventually.of_forall fun w ↦
          (h_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        hdom_w (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (.of_forall fun t ↦ (h_joint.comp (continuous_id.prodMk continuous_const)).continuousAt)
    refine (hint_y.const_mul (Ckw * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2)))).mono'
      (hker_s_cont.mul hcont_rem).aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [norm_mul]
    have hint_bd : ‖∫ t in Set.Icc (0 : ℝ) 1,
        (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)‖ ≤
        Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * ‖w‖ ^ 2 := by
      calc ‖∫ t in Set.Icc (0 : ℝ) 1,
              (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)‖
          ≤ ∫ t in Set.Icc (0 : ℝ) 1,
              ‖(((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _t in Set.Icc (0 : ℝ) 1, Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * ‖w‖ ^ 2 := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
            refine (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_
            dsimp only
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2])]
            calc (1 - t) * |iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w]|
                ≤ 1 * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * ‖w‖ ^ 2) := by
                  gcongr
                  · linarith [ht.1]
                  · exact h2_bd w t
              _ = _ := one_mul _
        _ = Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * ‖w‖ ^ 2 := by
            simp only [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
              sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    calc ‖freqWignerKernel φ_s w (phaseSnd z)‖ *
          ‖∫ t in Set.Icc (0 : ℝ) 1,
            (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)‖
        ≤ (Ckw * (1 + ‖w‖) ^ (-(n + 3 : ℝ))) *
            (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * (1 + ‖w‖) ^ 2) := by
          refine mul_le_mul (hker_s_dec w)
            (hint_bd.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg w) (by linarith) 2) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = Ckw * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2)) *
            ((1 + ‖w‖) ^ (-(n + 3 : ℝ)) * (1 + ‖w‖) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = Ckw * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2)) * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
  have hlin_zero : ∫ w : CoordinateSpace n,
      freqWignerKernel φ_s w (phaseSnd z) * ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ) = 0 := by
    have hneg := integral_neg_eq_self (μ := (volume : Measure (CoordinateSpace n)))
      (fun w ↦ freqWignerKernel φ_s w (phaseSnd z) * ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ))
    have heq : (fun w ↦ freqWignerKernel φ_s (-w) (phaseSnd z) *
        ((fderiv ℝ f z (ι₁ (-w)) : ℝ) : ℂ)) =
        fun w ↦ -(freqWignerKernel φ_s w (phaseSnd z) * ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ)) := by
      funext w
      rw [freqWignerKernel_neg_left φ_s hreal_s, map_neg, map_neg, Complex.ofReal_neg, mul_neg]
    rw [heq, integral_neg] at hneg
    have h2 : (2 : ℂ) * (∫ w : CoordinateSpace n,
        freqWignerKernel φ_s w (phaseSnd z) * ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ)) = 0 := by
      linear_combination -hneg
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hsplit : fourierConvSymbol φ_s (fun w ↦ (f w : ℂ)) z -
      (φ_s (phaseSnd z) * starRingEnd ℂ (φ_s (phaseSnd z))) * (f z : ℂ) =
      ∫ w : CoordinateSpace n, freqWignerKernel φ_s w (phaseSnd z) *
        ∫ t in Set.Icc (0 : ℝ) 1,
          (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ) := by
    rw [fourierConvSymbol_apply]
    have hrew : (fun w : CoordinateSpace n ↦ freqWignerKernel φ_s w (phaseSnd z) *
        (f (phaseJoin n (phaseFst z + w, phaseSnd z)) : ℂ)) =
        fun w ↦ (freqWignerKernel φ_s w (phaseSnd z) * (f z : ℂ) +
          freqWignerKernel φ_s w (phaseSnd z) * ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ)) +
          freqWignerKernel φ_s w (phaseSnd z) *
            ∫ t in Set.Icc (0 : ℝ) 1,
              (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ) := by
      funext w; rw [hshift w, hrem_w w]; ring
    have h12_int : Integrable (fun w : CoordinateSpace n ↦
        freqWignerKernel φ_s w (phaseSnd z) * (f z : ℂ) +
        freqWignerKernel φ_s w (phaseSnd z) * ((fderiv ℝ f z (ι₁ w) : ℝ) : ℂ)) volume :=
      (hker_int.mul_const _).add hlin_int
    rw [hrew, integral_add h12_int hrem_int,
      integral_add (hker_int.mul_const _) hlin_int, integral_mul_const,
      integral_freqWignerKernel, hlin_zero, add_zero, add_sub_cancel_left]
  rw [hsplit]
  have hchg := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (CoordinateSpace n)))
    (fun w : CoordinateSpace n ↦ freqWignerKernel φ_s w (phaseSnd z) *
      ∫ t in Set.Icc (0 : ℝ) 1,
        (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ))
    s⁻¹ (hR := by positivity)
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv] at hchg
  have hscale_eq : ∫ w : CoordinateSpace n, freqWignerKernel φ_s w (phaseSnd z) *
      ∫ t in Set.Icc (0 : ℝ) 1,
        (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ) =
      ∫ y : CoordinateSpace n, ∫ t : ℝ, convRemKernel a φ_ref s (y, t) z := by
    have hmul := congrArg (fun c : ℂ ↦ ((s ^ n : ℝ)⁻¹ : ℂ) * c) hchg
    have hlhs : ((s ^ n : ℝ)⁻¹ : ℂ) * ((s ^ n : ℝ) • ∫ w : CoordinateSpace n,
        freqWignerKernel φ_s w (phaseSnd z) * ∫ t in Set.Icc (0 : ℝ) 1,
          (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ)) =
        ∫ w : CoordinateSpace n, freqWignerKernel φ_s w (phaseSnd z) *
          ∫ t in Set.Icc (0 : ℝ) 1,
            (((1 - t) * iteratedFDeriv ℝ 2 f (z + t • ι₁ w) ![ι₁ w, ι₁ w] : ℝ) : ℂ) := by
      rw [Complex.real_smul, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (pow_pos hs_pos n).ne'), one_mul]
    rw [← hlhs, ← hmul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [freqWignerKernel_dilate φ_ref φ_s hs_pos hφ_s (s⁻¹ • y) (phaseSnd z),
      smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, Complex.real_smul,
      ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (pow_pos hs_pos n).ne'), one_mul,
      ← integral_const_mul, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · dsimp only [convRemKernel]
      simp only [Set.indicator_of_mem ht, ht, ↓reduceIte]
      have hvec : (![ι₁ (s⁻¹ • y), ι₁ (s⁻¹ • y)] : Fin 2 → CoordinateSpace (n + n)) =
          fun i ↦ s⁻¹ • (![ι₁ y, ι₁ y] : Fin 2 → CoordinateSpace (n + n)) i := by
        ext i; fin_cases i <;> simp [map_smul]
      rw [hvec, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, map_smul, smul_smul]
      push_cast; ring
    · dsimp only [convRemKernel]; simp [ht]
  rw [hscale_eq]
  have hH_int : Integrable (fun p : CoordinateSpace n × ℝ ↦ convRemKernel a φ_ref s p z)
      ((volume : Measure (CoordinateSpace n)).prod (volume : Measure ℝ)) := by
    have hdom_prod : Integrable (fun p : CoordinateSpace n × ℝ ↦
        (Ck * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * s⁻¹ ^ 2)) *
          ((1 + ‖p.1‖) ^ (-(n + 1 : ℝ)) * (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.2))
        ((volume : Measure (CoordinateSpace n)).prod (volume : Measure ℝ)) :=
      (hint_y.mul_prod ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc)).const_mul _
    have hmeas_H : AEStronglyMeasurable
        (fun p : CoordinateSpace n × ℝ ↦ convRemKernel a φ_ref s p z) (volume.prod volume) := by
      have hcont_inner : Continuous (fun p : CoordinateSpace n × ℝ ↦
          (((1 - p.2) * s⁻¹ ^ 2 : ℝ) : ℂ) *
            freqWignerKernel φ_ref p.1 (s⁻¹ • phaseSnd z) *
            ((iteratedFDeriv ℝ 2 f (z + (p.2 * s⁻¹) • ι₁ p.1) ![ι₁ p.1, ι₁ p.1] : ℝ) : ℂ)) := by
        have h1 : Continuous (fun p : CoordinateSpace n × ℝ ↦
            freqWignerKernel φ_ref p.1 (s⁻¹ • phaseSnd z)) :=
          (contDiff_freqWignerKernel_pair φ_ref hsupp_ref 0).continuous.comp
            (continuous_fst.prodMk continuous_const)
        have harg : Continuous (fun p : CoordinateSpace n × ℝ ↦ z + (p.2 * s⁻¹) • ι₁ p.1) :=
          continuous_const.add ((continuous_snd.mul continuous_const).smul
            (ι₁.continuous.comp continuous_fst))
        have h2 : Continuous (fun p : CoordinateSpace n × ℝ ↦
            iteratedFDeriv ℝ 2 f (z + (p.2 * s⁻¹) • ι₁ p.1) ![ι₁ p.1, ι₁ p.1]) := by
          have heq_f : (fun p : CoordinateSpace n × ℝ ↦
              iteratedFDeriv ℝ 2 f (z + (p.2 * s⁻¹) • ι₁ p.1) ![ι₁ p.1, ι₁ p.1]) =
              fun p ↦ fderiv ℝ (fderiv ℝ f) (z + (p.2 * s⁻¹) • ι₁ p.1)
                (ι₁ p.1) (ι₁ p.1) := by
            funext p; rw [iteratedFDeriv_two_apply]; rfl
          rw [heq_f]
          exact ((((hf_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
            (by simp)).continuous.comp harg).clm_apply
            (ι₁.continuous.comp continuous_fst)).clm_apply (ι₁.continuous.comp continuous_fst)
        exact ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_snd).mul
          continuous_const)).mul h1).mul (Complex.continuous_ofReal.comp h2)
      have hind : (fun p : CoordinateSpace n × ℝ ↦ convRemKernel a φ_ref s p z) =
          (Set.univ ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun p ↦
            (((1 - p.2) * s⁻¹ ^ 2 : ℝ) : ℂ) *
              freqWignerKernel φ_ref p.1 (s⁻¹ • phaseSnd z) *
              ((iteratedFDeriv ℝ 2 f (z + (p.2 * s⁻¹) • ι₁ p.1)
                ![ι₁ p.1, ι₁ p.1] : ℝ) : ℂ)) := by
        funext p; by_cases ht : p.2 ∈ Set.Icc (0 : ℝ) 1 <;> simp [convRemKernel, ht, f, ι₁]
      rw [hind]
      exact hcont_inner.aestronglyMeasurable.indicator (MeasurableSet.univ.prod measurableSet_Icc)
    refine hdom_prod.mono' hmeas_H (.of_forall fun ⟨y, t⟩ ↦ ?_)
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · dsimp only [convRemKernel]
      simp only [ht, ↓reduceIte, Set.indicator_of_mem ht, mul_one]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2]),
        abs_of_nonneg (by positivity)]
      have hk0 : ‖freqWignerKernel φ_ref y (s⁻¹ • phaseSnd z)‖ ≤
          Ck * (1 + ‖y‖) ^ (-(n + 3 : ℝ)) := by
        have h := hCk 0 le_rfl y (s⁻¹ • phaseSnd z)
        rw [norm_iteratedFDeriv_zero] at h
        rw [Real.rpow_neg (by positivity),
          show (n : ℝ) + 3 = ((n + 3 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact h
      have hf2 : |iteratedFDeriv ℝ 2 f (z + (t * s⁻¹) • ι₁ y) ![ι₁ y, ι₁ y]| ≤
          Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * (1 + ‖y‖) ^ 2 :=
        (h2_bd y (t * s⁻¹)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg y) (by linarith) 2) (by positivity))
      calc (1 - t) * s⁻¹ ^ 2 * ‖freqWignerKernel φ_ref y (s⁻¹ • phaseSnd z)‖ *
            |iteratedFDeriv ℝ 2 f (z + (t * s⁻¹) • ι₁ y) ![ι₁ y, ι₁ y]|
          ≤ 1 * s⁻¹ ^ 2 * (Ck * (1 + ‖y‖) ^ (-(n + 3 : ℝ))) *
              (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * (1 + ‖y‖) ^ 2) := by
            gcongr; linarith [ht.1]
        _ = Ck * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * s⁻¹ ^ 2) *
              ((1 + ‖y‖) ^ (-(n + 3 : ℝ)) * (1 + ‖y‖) ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring
        _ = Ck * (Ca0 * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) * s⁻¹ ^ 2) *
              (1 + ‖y‖) ^ (-(n + 1 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; congr 2; ring
    · dsimp only [convRemKernel]; simp [ht]
  exact (MeasureTheory.integral_prod
    (fun p : CoordinateSpace n × ℝ ↦ convRemKernel a φ_ref s p z) hH_int).symm

/-- Pointwise `C^K` derivative bound for the localized convolution-remainder integrand
`P p z = (χ (phaseSnd z) : ℂ) * convRemKernel a φ_ref s p z`. -/
private lemma convRem_integrand_deriv_bound {n : ℕ} (a : Symbol n ℂ ℂ 2) (K : ℕ)
    (φ_ref : 𝓢(CoordinateSpace n, ℂ)) {Ck CaMax B_χ C_s s : ℝ}
    (hCk0 : 0 ≤ Ck) (hCaMax0 : 0 ≤ CaMax) (hBχ0 : 0 ≤ B_χ) (hCs0 : 0 ≤ C_s) (hs : 1 ≤ s)
    (hker_cd : ∀ w, ContDiff ℝ K (fun ζ ↦ freqWignerKernel φ_ref w ζ))
    (hCk : ∀ k ≤ K, ∀ (w ζ : CoordinateSpace n),
      (1 + ‖w‖) ^ (n + 3) * ‖iteratedFDeriv ℝ k (fun η ↦ freqWignerKernel φ_ref w η) ζ‖ ≤ Ck)
    (hCa_le : ∀ k ≤ K, ∀ z,
      ‖iteratedFDeriv ℝ (k + 2) (symbolRealPhase a) z‖ ≤
        CaMax * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2))
    (χ : CoordinateSpace n → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_deriv : ∀ k ≤ K, ∀ ζ, ‖iteratedFDeriv ℝ k χ ζ‖ ≤ B_χ)
    (hχ_supp : ∀ ζ ∈ tsupport χ, 1 + ‖(2 * π) • ζ‖ ^ 2 ≤ C_s * s ^ 2) :
    let P : (CoordinateSpace n × ℝ) → CoordinateSpace (n + n) → ℂ := fun p z ↦
      (χ (phaseSnd z) : ℂ) * convRemKernel a φ_ref s p z
    (∀ p, ContDiff ℝ K (P p)) ∧
    ∀ k ≤ K, ∀ (p : CoordinateSpace n × ℝ) (z : CoordinateSpace (n + n)),
      ‖iteratedFDeriv ℝ k (P p) z‖ ≤
        ((2 : ℝ) ^ K * B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s)) *
          ((1 + ‖p.1‖) ^ (-(n + 1 : ℝ)) *
            (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.2) := by
  have hs_pos : 0 < s := by linarith
  let f := symbolRealPhase a
  have hf_cd : ContDiff ℝ ∞ f := contDiff_symbolRealPhase a
  let ι₁ := phaseInlCLM n
  let P : (CoordinateSpace n × ℝ) → CoordinateSpace (n + n) → ℂ := fun p z ↦
    (χ (phaseSnd z) : ℂ) * convRemKernel a φ_ref s p z
  have hP_cd : ∀ p, ContDiff ℝ K (P p) := fun ⟨y, t⟩ ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have heq : P (y, t) = fun z ↦ (χ (phaseSnd z) : ℂ) * ((((1 - t) * s⁻¹ ^ 2 : ℝ) : ℂ) *
          freqWignerKernel φ_ref y (s⁻¹ • phaseSnd z) *
          ((iteratedFDeriv ℝ 2 f (z + (t * s⁻¹) • ι₁ y) ![ι₁ y, ι₁ y] : ℝ) : ℂ)) := by
        funext z; dsimp only [P, convRemKernel, f, ι₁]; simp [ht]
      rw [heq]
      have hχz : ContDiff ℝ K (fun z : CoordinateSpace (n + n) ↦ (χ (phaseSnd z) : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp (hχ_cd.comp contDiff_phaseSnd)).of_le (by simp)
      have hkz : ContDiff ℝ K (fun z : CoordinateSpace (n + n) ↦
          freqWignerKernel φ_ref y (s⁻¹ • phaseSnd z)) :=
        (hker_cd y).comp (contDiff_phaseSnd.const_smul s⁻¹)
      have hfz : ContDiff ℝ K (fun z : CoordinateSpace (n + n) ↦
          ((iteratedFDeriv ℝ 2 f (z + (t * s⁻¹) • ι₁ y) ![ι₁ y, ι₁ y] : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace (n + n)) ℝ
            ![ι₁ y, ι₁ y]).contDiff.comp
            (hf_cd.iteratedFDeriv_right (m := ∞) (by simp))).comp
            (contDiff_id.add contDiff_const))).of_le (by simp)
      exact hχz.mul ((contDiff_const.mul hkz).mul hfz)
    · have heq : P (y, t) = fun _ ↦ 0 := by
        funext z; dsimp only [P, convRemKernel]; simp [ht]
      rw [heq]; exact contDiff_const
  refine ⟨hP_cd, fun k hk ⟨y, t⟩ z ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht, mul_one]
    by_cases hζ : phaseSnd z ∈ tsupport χ
    · have hχ_supp_z : 1 + ‖(2 * π) • phaseSnd z‖ ^ 2 ≤ C_s * s ^ 2 := hχ_supp _ hζ
      let gχ : CoordinateSpace (n + n) → ℂ := fun w ↦ (χ (phaseSnd w) : ℂ)
      let gk : CoordinateSpace (n + n) → ℂ := fun w ↦ freqWignerKernel φ_ref y (s⁻¹ • phaseSnd w)
      let gf : CoordinateSpace (n + n) → ℂ := fun w ↦
        ((iteratedFDeriv ℝ 2 f (w + (t * s⁻¹) • ι₁ y) ![ι₁ y, ι₁ y] : ℝ) : ℂ)
      have hPeq : P (y, t) = fun w ↦
          (((1 - t) * s⁻¹ ^ 2 : ℝ) : ℂ) • (gχ w * (gk w * gf w)) := by
        funext w
        dsimp only [P, convRemKernel, gχ, gk, gf, f, ι₁]
        simp only [ht, ↓reduceIte, smul_eq_mul]; ring
      have hgχ_cd : ContDiff ℝ K gχ :=
        (Complex.ofRealCLM.contDiff.comp (hχ_cd.comp contDiff_phaseSnd)).of_le (by simp)
      have hgk_cd : ContDiff ℝ K gk :=
        (hker_cd y).comp (contDiff_phaseSnd.const_smul s⁻¹)
      have hgf_cd : ContDiff ℝ K gf :=
        (Complex.ofRealCLM.contDiff.comp
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace (n + n)) ℝ
            ![ι₁ y, ι₁ y]).contDiff.comp
            (hf_cd.iteratedFDeriv_right (m := ∞) (by simp))).comp
            (contDiff_id.add contDiff_const))).of_le (by simp)
      have hgχ_bd : ∀ i ≤ K, ‖iteratedFDeriv ℝ i gχ z‖ ≤ B_χ := fun i hi ↦ by
        have hc1 : gχ = Complex.ofRealLI ∘ (χ ∘ phaseSndCLM n) := by
          funext w; simp [gχ, phaseSndCLM_apply]
        rw [hc1, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (hχ_cd.comp (phaseSndCLM n).contDiff).contDiffAt (by simp),
          (phaseSndCLM n).iteratedFDeriv_comp_right (hχ_cd.of_le (by simp)) z le_rfl,
          phaseSndCLM_apply]
        calc ‖(iteratedFDeriv ℝ i χ (phaseSnd z)).compContinuousLinearMap
                (fun _ ↦ phaseSndCLM n)‖
            ≤ ‖iteratedFDeriv ℝ i χ (phaseSnd z)‖ * ∏ _j : Fin i, ‖phaseSndCLM n‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ B_χ * 1 := by
              refine mul_le_mul (hχ_deriv i hi (phaseSnd z)) ?_ (by positivity) hBχ0
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_one₀ (norm_nonneg _) (opNorm_phaseSndCLM_le n)
          _ = B_χ := mul_one _
      have hgk_bd : ∀ j ≤ K, ‖iteratedFDeriv ℝ j gk z‖ ≤ Ck * (1 + ‖y‖) ^ (-(n + 3 : ℝ)) :=
        fun j hj ↦ by
          let L : CoordinateSpace (n + n) →L[ℝ] CoordinateSpace n := s⁻¹ • phaseSndCLM n
          have hL_le : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
            simp only [L, smul_apply, phaseSndCLM_apply, norm_smul,
              Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹), one_mul]
            have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
            calc s⁻¹ * ‖phaseSnd w‖ ≤ 1 * ‖w‖ :=
                  mul_le_mul hinv (norm_phaseSnd_le w) (norm_nonneg _) zero_le_one
              _ = ‖w‖ := one_mul _
          have hgk_eq : gk = (fun η ↦ freqWignerKernel φ_ref y η) ∘ L := by
            funext w; simp [gk, L, phaseSndCLM_apply]
          rw [hgk_eq, L.iteratedFDeriv_comp_right (hker_cd y) z (by exact_mod_cast hj)]
          calc ‖(iteratedFDeriv ℝ j (fun η ↦ freqWignerKernel φ_ref y η)
                  (L z)).compContinuousLinearMap (fun _ ↦ L)‖
              ≤ ‖iteratedFDeriv ℝ j (fun η ↦ freqWignerKernel φ_ref y η) (L z)‖ *
                  ∏ _i : Fin j, ‖L‖ :=
                ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
            _ ≤ (Ck * (1 + ‖y‖) ^ (-(n + 3 : ℝ))) * 1 := by
                refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                · have h := hCk j hj y (L z)
                  rw [Real.rpow_neg (by positivity),
                    show (n : ℝ) + 3 = ((n + 3 : ℕ) : ℝ) by push_cast; ring,
                    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
                  exact h
                · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                  exact pow_le_one₀ (norm_nonneg _) hL_le
            _ = Ck * (1 + ‖y‖) ^ (-(n + 3 : ℝ)) := mul_one _
      have hgf_bd : ∀ j ≤ K, ‖iteratedFDeriv ℝ j gf z‖ ≤
          CaMax * (C_s * s ^ 2) * (1 + ‖y‖) ^ 2 := fun j hj ↦ by
        have hvec : (![ι₁ y, ι₁ y] : Fin 2 → CoordinateSpace (n + n)) = fun _ ↦ ι₁ y := by
          funext i; fin_cases i <;> rfl
        have hc1 : gf = Complex.ofRealLI ∘
            (fun w ↦ iteratedFDeriv ℝ 2 f (w + (t * s⁻¹) • ι₁ y) (fun _ ↦ ι₁ y)) := by
          funext w; dsimp only [gf, Function.comp_apply]; rw [hvec]; rfl
        have hgf_real_cd : ContDiff ℝ ∞ (fun w : CoordinateSpace (n + n) ↦
            iteratedFDeriv ℝ 2 f (w + (t * s⁻¹) • ι₁ y) (fun _ ↦ ι₁ y)) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace (n + n)) ℝ
            (fun _ ↦ ι₁ y)).contDiff.comp
            (hf_cd.iteratedFDeriv_right (m := ∞) (by simp))).comp
            (contDiff_id.add contDiff_const)
        rw [hc1, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hgf_real_cd.contDiffAt (by simp)]
        have hsnd_eq : phaseSnd (z + (t * s⁻¹) • ι₁ y) = phaseSnd z := by
          rw [phaseSnd_add, phaseSnd_smul, phaseSnd_phaseInlCLM, smul_zero, add_zero]
        have hnorm_ev := norm_iteratedFDeriv_apply_const_le (f := f) (m := 2) (j := j)
          (hf_cd.of_le (by simp)) (ι₁ y) ((t * s⁻¹) • ι₁ y) z
        calc ‖iteratedFDeriv ℝ j
                (fun w ↦ iteratedFDeriv ℝ 2 f (w + (t * s⁻¹) • ι₁ y) (fun _ ↦ ι₁ y)) z‖
            ≤ ‖ι₁ y‖ ^ 2 * ‖iteratedFDeriv ℝ (j + 2) f (z + (t * s⁻¹) • ι₁ y)‖ := hnorm_ev
          _ = ‖iteratedFDeriv ℝ (j + 2) f (z + (t * s⁻¹) • ι₁ y)‖ * ‖y‖ ^ 2 := by
              rw [mul_comm, show ‖ι₁ y‖ = ‖y‖ from norm_phaseInlCLM y]
          _ ≤ (CaMax * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2)) * (1 + ‖y‖) ^ 2 := by
              gcongr
              · simpa [hsnd_eq] using hCa_le j hj (z + (t * s⁻¹) • ι₁ y)
              · linarith
          _ ≤ (CaMax * (C_s * s ^ 2)) * (1 + ‖y‖) ^ 2 := by gcongr
      have hkgf_bd : ∀ m ≤ K, ‖iteratedFDeriv ℝ m (fun w ↦ gk w * gf w) z‖ ≤
          (2 : ℝ) ^ K * Ck * CaMax * C_s * s ^ 2 * (1 + ‖y‖) ^ (-(n + 1 : ℝ)) := fun m hm ↦ by
        refine (norm_iteratedFDeriv_mul_le hgk_cd hgf_cd z (by exact_mod_cast hm)).trans ?_
        calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i gk z‖ * ‖iteratedFDeriv ℝ (m - i) gf z‖
            ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                (Ck * (1 + ‖y‖) ^ (-(n + 3 : ℝ))) *
                (CaMax * (C_s * s ^ 2) * (1 + ‖y‖) ^ 2) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              gcongr
              · exact hgk_bd i (by omega)
              · exact hgf_bd (m - i) (by omega)
          _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
                (Ck * CaMax * C_s * s ^ 2 *
                  ((1 + ‖y‖) ^ (-(n + 3 : ℝ)) * (1 + ‖y‖) ^ (2 : ℝ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_two]; ring
          _ = (2 : ℝ) ^ m * (Ck * CaMax * C_s * s ^ 2 * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) := by
              rw [← Nat.cast_sum, Nat.sum_range_choose, ← Real.rpow_add (by positivity)]
              have hexp : (-(n + 3 : ℝ)) + 2 = -(n + 1 : ℝ) := by ring
              rw [hexp]; push_cast; rfl
          _ ≤ (2 : ℝ) ^ K * (Ck * CaMax * C_s * s ^ 2 * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) := by
              gcongr; exact one_le_two
          _ = (2 : ℝ) ^ K * Ck * CaMax * C_s * s ^ 2 * (1 + ‖y‖) ^ (-(n + 1 : ℝ)) := by ring
      change ‖iteratedFDeriv ℝ k (P (y, t)) z‖ ≤ _
      rw [hPeq, iteratedFDeriv_const_smul_apply'
        ((hgχ_cd.mul (hgk_cd.mul hgf_cd)).contDiffAt.of_le (by exact_mod_cast hk)),
        norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg (by positivity)]
      have hmul_bd : ‖iteratedFDeriv ℝ k (fun w ↦ gχ w * (gk w * gf w)) z‖ ≤
          (2 : ℝ) ^ K * B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s * s ^ 2 *
            (1 + ‖y‖) ^ (-(n + 1 : ℝ))) := by
        refine (norm_iteratedFDeriv_mul_le hgχ_cd (hgk_cd.mul hgf_cd) z
          (by exact_mod_cast hk)).trans ?_
        calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i gχ z‖ *
                ‖iteratedFDeriv ℝ (k - i) (fun w ↦ gk w * gf w) z‖
            ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_χ *
                ((2 : ℝ) ^ K * Ck * CaMax * C_s * s ^ 2 * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              gcongr
              · exact hgχ_bd i (by omega)
              · exact hkgf_bd (k - i) (by omega)
          _ = (2 : ℝ) ^ k * (B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s * s ^ 2 *
                (1 + ‖y‖) ^ (-(n + 1 : ℝ)))) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
              push_cast; ring
          _ ≤ (2 : ℝ) ^ K * (B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s * s ^ 2 *
                (1 + ‖y‖) ^ (-(n + 1 : ℝ)))) := by gcongr; exact one_le_two
          _ = _ := by ring
      calc (1 - t) * s⁻¹ ^ 2 * ‖iteratedFDeriv ℝ k (fun w ↦ gχ w * (gk w * gf w)) z‖
          ≤ 1 * s⁻¹ ^ 2 * ((2 : ℝ) ^ K * B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s * s ^ 2 *
              (1 + ‖y‖) ^ (-(n + 1 : ℝ)))) := by gcongr; linarith [ht.1]
        _ = ((2 : ℝ) ^ K * B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s)) *
              (1 + ‖y‖) ^ (-(n + 1 : ℝ)) := by
            have hs2 : s⁻¹ ^ 2 * s ^ 2 = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow]
            linear_combination ((2 : ℝ) ^ K * B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s) *
              (1 + ‖y‖) ^ (-(n + 1 : ℝ))) * hs2
    · have hzero : P (y, t) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have hopen : IsOpen ((tsupport χ)ᶜ) := (isClosed_tsupport χ).isOpen_compl
        have hpre : IsOpen ((phaseSnd (n := n)) ⁻¹' (tsupport χ)ᶜ) :=
          hopen.preimage continuous_phaseSnd
        refine Filter.eventually_of_mem (hpre.mem_nhds hζ) fun w hw ↦ ?_
        have hχ0 : χ (phaseSnd w) = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [P, hχ0]
      change ‖iteratedFDeriv ℝ k (P (y, t)) z‖ ≤ _
      rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
      simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      positivity
  · have hzero : P (y, t) = fun _ ↦ 0 := by
      funext w; dsimp only [P, convRemKernel]; simp [ht]
    change ‖iteratedFDeriv ℝ k (P (y, t)) z‖ ≤ _
    rw [hzero]
    simp [ht]

/-- Uniform `C^K` bound for a dilated convolution remainder `(χ(ζ)) * (conv_{φ_s} f - φ_s² f)`
where `φ_s(ξ) = φ_ref(s⁻¹ • ξ)` with `s ≥ 1` and `1 + ‖(2π) ζ‖² ≤ C_s * s²` on `tsupport χ`. -/
private lemma convRem_deriv_bound_of_dilate {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (K : ℕ) (φ_ref : 𝓢(CoordinateSpace n, ℂ)) {R : ℝ} (hR : 0 < R)
    (hreal_ref : ∀ ξ, starRingEnd ℂ (φ_ref ξ) = φ_ref ξ)
    (hsupp_ref : ∀ ξ, R < ‖ξ‖ → φ_ref ξ = 0)
    (B_χ C_s : ℝ) (hBχ0 : 0 ≤ B_χ) (hCs0 : 0 ≤ C_s) :
    ∃ C_tot : ℝ, 0 ≤ C_tot ∧
      ∀ (s : ℝ) (_hs : 1 ≤ s) (φ_s : 𝓢(CoordinateSpace n, ℂ))
        (_hφ_s : ∀ ξ, φ_s ξ = φ_ref (s⁻¹ • ξ))
        (χ : CoordinateSpace n → ℝ) (_hχ_cd : ContDiff ℝ ∞ χ)
        (_hχ_deriv : ∀ k ≤ K, ∀ ζ, ‖iteratedFDeriv ℝ k χ ζ‖ ≤ B_χ)
        (_hχ_supp : ∀ ζ ∈ tsupport χ, 1 + ‖(2 * π) • ζ‖ ^ 2 ≤ C_s * s ^ 2),
        let rem : CoordinateSpace (n + n) → ℂ := fun z ↦
          (χ (phaseSnd z) : ℂ) *
            (fourierConvSymbol φ_s (fun w ↦ (symbolRealPhase a w : ℂ)) z -
              (φ_s (phaseSnd z) * starRingEnd ℂ (φ_s (phaseSnd z))) *
                (symbolRealPhase a z : ℂ))
        ContDiff ℝ K rem ∧ ∀ k ≤ K, ∀ z, ‖iteratedFDeriv ℝ k rem z‖ ≤ C_tot := by
  obtain ⟨Ck, hCk0, hker_cd, hCk⟩ :=
    exists_freqWignerKernel_deriv_decay φ_ref hR hsupp_ref K (n + 3)
  choose Ca hCa0 hCa using fun k : ℕ ↦
    exists_norm_iteratedFDeriv_symbolRealPhase_le a ha (k + 2)
  let CaMax : ℝ := ∑ k ∈ Finset.range (K + 1), Ca k
  have hCaMax0 : 0 ≤ CaMax := Finset.sum_nonneg fun k _ ↦ hCa0 k
  have hCa_le : ∀ k ≤ K, ∀ z,
      ‖iteratedFDeriv ℝ (k + 2) (symbolRealPhase a) z‖ ≤
        CaMax * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) := fun k hk z ↦
    (hCa k z).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ hCa0 i) (Finset.mem_range.2 (by omega))) (by positivity))
  have hint_y : Integrable (fun y : CoordinateSpace n ↦ (1 + ‖y‖) ^ (-(n + 1 : ℝ))) volume := by
    have hgt : (Module.finrank ℝ (CoordinateSpace n) : ℝ) < (n + 1 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_cast; omega
    exact integrable_one_add_norm hgt
  let Iy : ℝ := ∫ y : CoordinateSpace n, (1 + ‖y‖) ^ (-(n + 1 : ℝ))
  have hIy0 : 0 ≤ Iy := integral_nonneg fun _ ↦ by positivity
  let C_inner : ℝ := (2 : ℝ) ^ K * Ck * CaMax * C_s * Iy
  let C_tot : ℝ := (2 : ℝ) ^ K * B_χ * C_inner
  refine ⟨C_tot, by positivity, fun s hs φ_s hφ_s χ hχ_cd hχ_deriv hχ_supp ↦ ?_⟩
  let f := symbolRealPhase a
  have hf_cd : ContDiff ℝ ∞ f := contDiff_symbolRealPhase a
  let ι₁ := phaseInlCLM n
  let P : (CoordinateSpace n × ℝ) → CoordinateSpace (n + n) → ℂ := fun p z ↦
    (χ (phaseSnd z) : ℂ) * convRemKernel a φ_ref s p z
  have hrem_eq : (fun z ↦ (χ (phaseSnd z) : ℂ) *
      (fourierConvSymbol φ_s (fun w ↦ (f w : ℂ)) z -
        (φ_s (phaseSnd z) * starRingEnd ℂ (φ_s (phaseSnd z))) * (f z : ℂ))) =
      fun z ↦ ∫ p : CoordinateSpace n × ℝ, P p z := by
    funext z
    rw [convRem_eq_integral_taylor a ha φ_ref hR hreal_ref hsupp_ref hs φ_s hφ_s z,
      ← integral_const_mul]
  obtain ⟨hP_cd, hP_bd⟩ := convRem_integrand_deriv_bound a K φ_ref hCk0 hCaMax0 hBχ0 hCs0 hs
    hker_cd hCk hCa_le χ hχ_cd hχ_deriv hχ_supp
  let bndP : ℕ → CoordinateSpace n × ℝ → ℝ := fun _ p ↦
    ((2 : ℝ) ^ K * B_χ * ((2 : ℝ) ^ K * Ck * CaMax * C_s)) *
      ((1 + ‖p.1‖) ^ (-(n + 1 : ℝ)) * (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.2)
  have hbndP_int : ∀ k ≤ K, Integrable (bndP k) volume := fun _ _ ↦
    (hint_y.mul_prod ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc)).const_mul _
  have hP_meas : ∀ k ≤ K, ∀ z, AEStronglyMeasurable
      (fun p : CoordinateSpace n × ℝ ↦ iteratedFDeriv ℝ k (P p) z) volume := by
    intro k hk z
    let Q : (CoordinateSpace n × ℝ) → CoordinateSpace (n + n) → ℂ := fun p w ↦
      (χ (phaseSnd w) : ℂ) * ((((1 - p.2) * s⁻¹ ^ 2 : ℝ) : ℂ) *
        freqWignerKernel φ_ref p.1 (s⁻¹ • phaseSnd w) *
        ((iteratedFDeriv ℝ 2 f (w + (p.2 * s⁻¹) • ι₁ p.1) ![ι₁ p.1, ι₁ p.1] : ℝ) : ℂ))
    have hind : (fun p : CoordinateSpace n × ℝ ↦ iteratedFDeriv ℝ k (P p) z) =
        (Set.univ ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun p ↦ iteratedFDeriv ℝ k (Q p) z) := by
      funext ⟨y, t⟩
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · have hmem : (y, t) ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := ⟨trivial, ht⟩
        rw [Set.indicator_of_mem hmem]
        have heq : P (y, t) = Q (y, t) := by
          funext w; dsimp only [P, Q, convRemKernel, f, ι₁]; simp [ht]
        rw [heq]
      · have hnmem : (y, t) ∉ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := fun h ↦ ht h.2
        rw [Set.indicator_of_notMem hnmem]
        have heq : P (y, t) = fun _ ↦ 0 := by
          funext w; dsimp only [P, convRemKernel]; simp [ht]
        rw [heq]; simp
    rw [hind]
    refine Continuous.aestronglyMeasurable ?_ |>.indicator
      (MeasurableSet.univ.prod measurableSet_Icc)
    have hQ_joint : ContDiff ℝ K (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
        Q q.1 q.2) := by
      have hχq : ContDiff ℝ K (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
          (χ (phaseSnd q.2) : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp
          (hχ_cd.comp (contDiff_phaseSnd.comp contDiff_snd))).of_le (by simp)
      have hcq : ContDiff ℝ K (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
          (((1 - q.1.2) * s⁻¹ ^ 2 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          ((contDiff_const.sub contDiff_fst.snd).mul contDiff_const)
      have hkq : ContDiff ℝ K (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
          freqWignerKernel φ_ref q.1.1 (s⁻¹ • phaseSnd q.2)) :=
        (contDiff_freqWignerKernel_pair φ_ref hsupp_ref K).comp
          (contDiff_fst.fst.prodMk ((contDiff_phaseSnd.comp contDiff_snd).const_smul s⁻¹))
      have hfq : ContDiff ℝ K (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
          ((iteratedFDeriv ℝ 2 f (q.2 + (q.1.2 * s⁻¹) • ι₁ q.1.1)
            ![ι₁ q.1.1, ι₁ q.1.1] : ℝ) : ℂ)) := by
        have harg : ContDiff ℝ ∞ (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
            q.2 + (q.1.2 * s⁻¹) • ι₁ q.1.1) :=
          contDiff_snd.add ((contDiff_fst.snd.mul contDiff_const).smul
            (ι₁.contDiff.comp contDiff_fst.fst))
        have hfv : ContDiff ℝ ∞ (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
            fderiv ℝ (fderiv ℝ f) (q.2 + (q.1.2 * s⁻¹) • ι₁ q.1.1)
              (ι₁ q.1.1) (ι₁ q.1.1)) :=
          (((hf_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp harg
            |>.clm_apply (ι₁.contDiff.comp contDiff_fst.fst)).clm_apply
            (ι₁.contDiff.comp contDiff_fst.fst)
        have heq : (fun q : (CoordinateSpace n × ℝ) × CoordinateSpace (n + n) ↦
            ((iteratedFDeriv ℝ 2 f (q.2 + (q.1.2 * s⁻¹) • ι₁ q.1.1)
              ![ι₁ q.1.1, ι₁ q.1.1] : ℝ) : ℂ)) =
            fun q ↦ ((fderiv ℝ (fderiv ℝ f) (q.2 + (q.1.2 * s⁻¹) • ι₁ q.1.1)
              (ι₁ q.1.1) (ι₁ q.1.1) : ℝ) : ℂ) := by
          funext q; congr 1; rw [iteratedFDeriv_two_apply]; rfl
        rw [heq]
        exact (Complex.ofRealCLM.contDiff.comp hfv).of_le (by simp)
      exact hχq.mul ((hcq.mul hkq).mul hfq)
    exact (continuous_iteratedFDeriv_snd_of_joint (m := K) (k := k) (by exact_mod_cast hk)
      hQ_joint).comp (continuous_id.prodMk continuous_const)
  rw [hrem_eq]
  refine ⟨contDiff_integral (N := K) (.of_forall hP_cd) hP_meas (bound := bndP) hbndP_int
      (fun k hk ↦ .of_forall (hP_bd k hk)), fun k hk z ↦ ?_⟩
  rw [congrFun (iteratedFDeriv_integral (N := K) (.of_forall hP_cd) hP_meas (bound := bndP)
    hbndP_int (fun k hk ↦ .of_forall (hP_bd k hk)) hk) z]
  calc ‖∫ p : CoordinateSpace n × ℝ, iteratedFDeriv ℝ k (P p) z‖
      ≤ ∫ p : CoordinateSpace n × ℝ, ‖iteratedFDeriv ℝ k (P p) z‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : CoordinateSpace n × ℝ, bndP k p :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hbndP_int k hk)
          (.of_forall fun p ↦ hP_bd k hk p z)
    _ = C_tot := by
        dsimp only [bndP, C_tot, C_inner, Iy]
        rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
          (f := fun y : CoordinateSpace n ↦ (1 + ‖y‖) ^ (-(n + 1 : ℝ)))
          (g := fun t : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t),
          integral_indicator_const _ measurableSet_Icc]
        simp only [Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
          smul_eq_mul, mul_one]
        ring

/-- **Uniform-in-`N` `S⁰₀,₀` bound on the summed Littlewood–Paley spatial-convolution remainders**:
there exists `B ≥ 0` independent of `N` such that `∑_{j < N} lpConvRem a j` is `C^K` and has all
derivatives up to order `K` uniformly bounded by `B`. -/
theorem exists_lp_conv_remainder_S00 {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform) (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
      ContDiff ℝ K (fun z ↦ ∑ j ∈ Finset.range N, lpConvRem a j z) ∧
      ∀ k ≤ K, ∀ z : CoordinateSpace (n + n),
        ‖iteratedFDeriv ℝ k (fun w ↦ ∑ j ∈ Finset.range N, lpConvRem a j w) z‖ ≤ B := by
  choose Bχi hBχi0 hBχi using fun i : ℕ ↦ exists_norm_iteratedFDeriv_lpEnlarged_le n i
  let B_χ : ℝ := ∑ i ∈ Finset.range (K + 1), Bχi i
  have hBχ0 : 0 ≤ B_χ := Finset.sum_nonneg fun i _ ↦ hBχi0 i
  have hBχ_le : ∀ j : ℕ, ∀ k ≤ K, ∀ ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (lpEnlarged n j) ζ‖ ≤ B_χ := fun j k hk ζ ↦ by
    have h1 := hBχi k j ζ
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ k :=
      one_le_pow₀ (one_le_pow₀ one_le_two)
    have hdiv : Bχi k / ((2 : ℝ) ^ j) ^ k ≤ Bχi k :=
      div_le_self (hBχi0 k) h2
    exact (h1.trans hdiv).trans
      (Finset.single_le_sum (fun i _ ↦ hBχi0 i) (Finset.mem_range.2 (by omega)))
  let C_s : ℝ := 1 + (2 * π * 32) ^ 2
  have hCs0 : 0 ≤ C_s := by positivity
  have hsupp_bound : ∀ j : ℕ, ∀ ζ ∈ tsupport (lpEnlarged n j),
      1 + ‖(2 * π) • ζ‖ ^ 2 ≤ C_s * ((2 : ℝ) ^ (j - 2)) ^ 2 := fun j ζ hζ ↦ by
    have hle : ‖ζ‖ ≤ 8 * (2 : ℝ) ^ j := by
      have hm := mem_closedBall_zero_iff.1 (tsupport_lpEnlarged_subset_closedBall n j hζ)
      rw [pow_add] at hm
      linarith
    have hpow : (2 : ℝ) ^ j ≤ 4 * (2 : ℝ) ^ (j - 2) := by
      by_cases hj : j < 2
      · interval_cases j <;> norm_num
      · have heq : j = (j - 2) + 2 := by omega
        conv_lhs => rw [heq]
        rw [pow_add]; norm_num; linarith
    have hζ_le : ‖ζ‖ ≤ 32 * (2 : ℝ) ^ (j - 2) := by linarith
    have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (j - 2)) ^ 2 :=
      one_le_pow₀ (one_le_pow₀ one_le_two)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 1 + (2 * π * ‖ζ‖) ^ 2
        ≤ ((2 : ℝ) ^ (j - 2)) ^ 2 + (2 * π * (32 * (2 : ℝ) ^ (j - 2))) ^ 2 := by gcongr
      _ = C_s * ((2 : ℝ) ^ (j - 2)) ^ 2 := by dsimp only [C_s]; ring
  have hreal_root : ∀ j ξ, starRingEnd ℂ (lpRootSchwartz n j ξ) = lpRootSchwartz n j ξ :=
    fun j ξ ↦ by simp [lpRootSchwartz_apply]
  obtain ⟨C0, hC00, hC0⟩ := convRem_deriv_bound_of_dilate a ha K (lpRootSchwartz n 0)
    (by norm_num : (0 : ℝ) < 2) (hreal_root 0)
    (fun ξ hξ ↦ by
      rw [lpRootSchwartz_apply]
      have h0 : lpRoot n 0 ξ = 0 := lpRoot_eq_zero_of_le_norm (by norm_num; linarith)
      rw [h0, Complex.ofReal_zero]) B_χ C_s hBχ0 hCs0
  obtain ⟨C1, hC10, hC1⟩ := convRem_deriv_bound_of_dilate a ha K (lpRootSchwartz n 1)
    (by norm_num : (0 : ℝ) < 4) (hreal_root 1)
    (fun ξ hξ ↦ by
      rw [lpRootSchwartz_apply]
      have h0 : lpRoot n 1 ξ = 0 := lpRoot_eq_zero_of_le_norm (by norm_num; linarith)
      rw [h0, Complex.ofReal_zero]) B_χ C_s hBχ0 hCs0
  obtain ⟨C2, hC20, hC2⟩ := convRem_deriv_bound_of_dilate a ha K (lpRootSchwartz n 2)
    (by norm_num : (0 : ℝ) < 8) (hreal_root 2)
    (fun ξ hξ ↦ by
      rw [lpRootSchwartz_apply]
      have h0 : lpRoot n 2 ξ = 0 := lpRoot_eq_zero_of_le_norm (by norm_num; linarith)
      rw [h0, Complex.ofReal_zero]) B_χ C_s hBχ0 hCs0
  let Cmax : ℝ := max C0 (max C1 C2)
  have hCmax0 : 0 ≤ Cmax := le_trans hC00 (le_max_left _ _)
  have hj_bound : ∀ j : ℕ, ContDiff ℝ K (lpConvRem a j) ∧
      ∀ k ≤ K, ∀ z, ‖iteratedFDeriv ℝ k (lpConvRem a j) z‖ ≤ Cmax := fun j ↦ by
    have hrem_eq : lpConvRem a j = fun z ↦
        (lpEnlarged n j (phaseSnd z) : ℂ) *
          (fourierConvSymbol (lpRootSchwartz n j) (fun w ↦ (symbolRealPhase a w : ℂ)) z -
            (lpRootSchwartz n j (phaseSnd z) *
              starRingEnd ℂ (lpRootSchwartz n j (phaseSnd z))) *
              (symbolRealPhase a z : ℂ)) := by
      funext z; simp [lpConvRem_apply, lpRootSchwartz_apply, sq]
    rw [hrem_eq]
    match j with
    | 0 =>
      obtain ⟨hcd, hbd⟩ := hC0 1 le_rfl (lpRootSchwartz n 0) (fun ξ ↦ by simp)
        (lpEnlarged n 0) (contDiff_lpEnlarged n 0) (hBχ_le 0)
        (by simpa using hsupp_bound 0)
      exact ⟨hcd, fun k hk z ↦ (hbd k hk z).trans (le_max_left _ _)⟩
    | 1 =>
      obtain ⟨hcd, hbd⟩ := hC1 1 le_rfl (lpRootSchwartz n 1) (fun ξ ↦ by simp)
        (lpEnlarged n 1) (contDiff_lpEnlarged n 1) (hBχ_le 1)
        (by simpa using hsupp_bound 1)
      exact ⟨hcd, fun k hk z ↦
        (hbd k hk z).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    | m + 2 =>
      have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      have hφ_m : ∀ ξ, lpRootSchwartz n (m + 2) ξ =
          lpRootSchwartz n 2 (((2 : ℝ) ^ m)⁻¹ • ξ) := fun ξ ↦ by
        rw [lpRootSchwartz_apply, lpRootSchwartz_apply, lpRoot_add_two n m ξ]
      obtain ⟨hcd, hbd⟩ := hC2 ((2 : ℝ) ^ m) hs1 (lpRootSchwartz n (m + 2)) hφ_m
        (lpEnlarged n (m + 2)) (contDiff_lpEnlarged n (m + 2)) (hBχ_le (m + 2))
        (by simpa using hsupp_bound (m + 2))
      exact ⟨hcd, fun k hk z ↦
        (hbd k hk z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨6 * Cmax, by positivity, fun N ↦ ?_⟩
  refine ⟨ContDiff.sum fun j _ ↦ (hj_bound j).1, fun k hk z ↦ ?_⟩
  have hsum_eq : ∑ j ∈ Finset.range N, iteratedFDeriv ℝ k (lpConvRem a j) z =
      iteratedFDeriv ℝ k (fun w ↦ ∑ j ∈ Finset.range N, lpConvRem a j w) z := by
    rw [congrFun (iteratedFDeriv_sum (u := Finset.range N) (f := fun j ↦ lpConvRem a j)
      (fun j _ ↦ (hj_bound j).1.of_le (by exact_mod_cast hk))) z, Finset.sum_apply]
  rw [← hsum_eq]
  classical
  let S := (Finset.range N).filter (fun j ↦ phaseSnd z ∈ tsupport (lpEnlarged n j))
  have hzero_out : ∀ j ∈ Finset.range N, j ∉ S →
      iteratedFDeriv ℝ k (lpConvRem a j) z = 0 := fun j hj hnot ↦ by
    have hnot_mem : phaseSnd z ∉ tsupport (lpEnlarged n j) := fun h ↦
      hnot (Finset.mem_filter.2 ⟨hj, h⟩)
    have hpre : IsOpen ((phaseSnd (n := n)) ⁻¹' (tsupport (lpEnlarged n j))ᶜ) :=
      (isClosed_tsupport _).isOpen_compl.preimage continuous_phaseSnd
    have hzero : lpConvRem a j =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hpre.mem_nhds hnot_mem) fun w hw ↦ by
        rw [lpConvRem_apply, image_eq_zero_of_notMem_tsupport hw, Complex.ofReal_zero, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]; simp
  have hsum_filt : ∑ j ∈ Finset.range N, iteratedFDeriv ℝ k (lpConvRem a j) z =
      ∑ j ∈ S, iteratedFDeriv ℝ k (lpConvRem a j) z :=
    (Finset.sum_subset (Finset.filter_subset _ _) hzero_out).symm
  rw [hsum_filt]
  calc ‖∑ j ∈ S, iteratedFDeriv ℝ k (lpConvRem a j) z‖
      ≤ ∑ j ∈ S, ‖iteratedFDeriv ℝ k (lpConvRem a j) z‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S, Cmax := Finset.sum_le_sum fun j _ ↦ (hj_bound j).2 k hk z
    _ = (S.card : ℝ) * Cmax := by simp
    _ ≤ 6 * Cmax := by
        gcongr
        exact_mod_cast card_filter_mem_tsupport_lpEnlarged_le n N (phaseSnd z)

end ConvolutionRemainder

end TauCeti.Symbol
