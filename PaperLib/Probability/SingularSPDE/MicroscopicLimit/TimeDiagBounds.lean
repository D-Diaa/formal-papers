module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.DuhamelRep

/-!
# Time-Diagonal $L^2$ Orthogonality and Rosenthal Moment Bounds

This module proves the $L^2$ (`r = 0`) kernel-integral orthogonality bound without jump terms
(together with its lattice-box exhaustion limit) and extends `DiscreteHeatRosenthal` to general
$2^r$-level continuous-time Rosenthal moment bounds under time-diagonal dominance.

## Main results

- `ProbabilityTheory.MicroscopicLimit.integral_pathwiseKernelIntegral_sq_le_of_timeDiag`:
  $L^2$ kernel-integral orthogonality bound without jump terms under time-diagonal dominance.
- `ProbabilityTheory.MicroscopicLimit.integral_limit_latticeBox_sq`:
  lattice-box exhaustion (`L → ∞`) for the $L^2$ orthogonality bound.
- `ProbabilityTheory.MicroscopicLimit.integral_pathwiseKernelIntegral_rosenthal_of_timeDiag`:
  unstopped continuous-time càdlàg martingale Rosenthal moment bound under time-diagonal dominance.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section L2KernelOrthogonality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **$L^2$ (`r = 0`) kernel-integral orthogonality bound without jump terms** under
time-diagonal covariation dominance $\sum_{x, y \in S} K(u, x) K(u, y) \gamma(u, x, y) \le V(u)$. -/
theorem integral_pathwiseKernelIntegral_sq_le_of_timeDiag [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ)
    (M : ℝ → ℤ → Ω → ℝ) (γ : ℝ → ℤ → ℤ → Ω → ℝ) (V W : ℝ → Ω → ℝ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hM_sm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (M t y) μ)
    (hM_lp2 : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (M t y) 2 μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S, μ[M t y | ℱ s] =ᵐ[μ] M s y)
    (hM_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hγ_int_ω : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, IntervalIntegrable (fun u ↦ γ u x y ω) volume a b)
    (hγ_int_t : ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ S,
      Integrable (fun ω ↦ ∫ u in a..t, γ u x y ω) μ)
    (hbr_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
      μ[fun ω ↦ M t x ω * M t y ω - ∫ u in a..t, γ u x y ω | ℱ s] =ᵐ[μ]
        fun ω ↦ M s x ω * M s y ω - ∫ u in a..s, γ u x y ω)
    (hV_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume a b)
    (hV_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ V u ω)
    (hV_int : Integrable (fun ω ↦ ∫ u in a..b, V u ω) μ)
    (hW_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ W u ω) volume a b)
    (hW_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ W u ω)
    (hW_int : Integrable (fun ω ↦ ∫ u in a..b, W u ω) μ)
    (hdom_diag : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b,
      ∑ x ∈ S, ∑ y ∈ S, K u x * K u y * γ u x y ω ≤ V u ω)
    (hγ_abs_le : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b,
      ∑ x ∈ S, ∑ y ∈ S, |γ u x y ω| ≤ W u ω) :
    Integrable (fun ω ↦
        |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ 2) μ ∧
      ∫ ω, |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ 2 ∂μ ≤
        ∫ ω, (∫ u in a..b, V u ω) ∂μ := by
  have hK_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b) := fun y hy u hu ↦
    (hK y hy u hu).continuousWithinAt
  let Xn : ℕ → Ω → ℝ := fun n ω ↦
    DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ M t y ω) (2 ^ n)
  have hXn_meas : ∀ n, AEStronglyMeasurable (Xn n) μ := fun n ↦ by
    rw [show Xn n = fun ω ↦ ∑ j ∈ Finset.range (2 ^ n), ∑ y ∈ S,
        K (DiscreteHeat.dyadicGridPoint a b n j) y *
          (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
            M (DiscreteHeat.dyadicGridPoint a b n j) y ω) by
      ext ω; simp [Xn, DiscreteHeat.dyadicKernelSum_def]]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦
      Finset.aestronglyMeasurable_fun_sum S fun y hy ↦ AEStronglyMeasurable.const_mul
        (((hM_sm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) y hy).mono (ℱ.le _)).sub
          ((hM_sm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab (Finset.mem_range.mp hj).le)
            y hy).mono (ℱ.le _))) _
  have hY_asm : AEStronglyMeasurable
      (fun ω ↦ DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hXn_meas (.of_forall fun ω ↦
      DiscreteHeat.tendsto_dyadicKernelSum_pathwiseKernelIntegral hab S hK hK' (hM_cad ω))
  have hinc_int : ∀ {s t : ℝ}, s ≤ t → s ∈ Icc a b → t ∈ Icc a b → ∀ x ∈ S, ∀ y ∈ S,
      ∫ ω, (M t x ω - M s x ω) * (M t y ω - M s y ω) ∂μ =
        ∫ ω, (∫ u in s..t, γ u x y ω) ∂μ := fun {s t} hst hs ht x hx y hy ↦ by
    have hxy := (hM_lp2 t ht x hx).integrable_mul (hM_lp2 t ht y hy)
    have hsx := (hM_lp2 s hs x hx).integrable_mul (hM_lp2 t ht y hy)
    have htx := (hM_lp2 t ht x hx).integrable_mul (hM_lp2 s hs y hy)
    have hss := (hM_lp2 s hs x hx).integrable_mul (hM_lp2 s hs y hy)
    have hpull1 : ∫ ω, M s x ω * M t y ω ∂μ = ∫ ω, M s x ω * M s y ω ∂μ := by
      rw [← integral_condExp (ℱ.le s)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_aestronglyMeasurable_left (hM_sm s hs x hx) hsx
        ((hM_lp2 t ht y hy).integrable one_le_two), hM_mg s hs t ht hst y hy] with ω h1 h2
      have h1' : (μ[M s x * M t y | ℱ s]) ω = M s x ω * (μ[M t y | ℱ s]) ω := h1
      change (μ[M s x * M t y | ℱ s]) ω = M s x ω * M s y ω
      rw [h1', h2]
    have hpull2 : ∫ ω, M t x ω * M s y ω ∂μ = ∫ ω, M s x ω * M s y ω ∂μ := by
      rw [← integral_condExp (ℱ.le s)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_aestronglyMeasurable_right (hM_sm s hs y hy) htx
        ((hM_lp2 t ht x hx).integrable one_le_two), hM_mg s hs t ht hst x hx] with ω h1 h2
      have h1' : (μ[M t x * M s y | ℱ s]) ω = (μ[M t x | ℱ s]) ω * M s y ω := h1
      change (μ[M t x * M s y | ℱ s]) ω = M s x ω * M s y ω
      rw [h1', h2]
    have hbr_eq : ∫ ω, (M t x ω * M t y ω - ∫ u in a..t, γ u x y ω) ∂μ =
        ∫ ω, (M s x ω * M s y ω - ∫ u in a..s, γ u x y ω) ∂μ := by
      have h1 := integral_condExp (m := ℱ s) (μ := μ)
        (f := fun ω ↦ M t x ω * M t y ω - ∫ u in a..t, γ u x y ω) (ℱ.le s)
      rw [integral_congr_ae (hbr_mg s hs t ht hst x hx y hy)] at h1
      exact h1.symm
    change ∫ ω, ((M t x * M t y) ω - ∫ u in a..t, γ u x y ω) ∂μ =
        ∫ ω, ((M s x * M s y) ω - ∫ u in a..s, γ u x y ω) ∂μ at hbr_eq
    rw [integral_sub hxy (hγ_int_t t ht x hx y hy),
      integral_sub hss (hγ_int_t s hs x hx y hy)] at hbr_eq
    have hγ_sub : (fun ω ↦ ∫ u in s..t, γ u x y ω) =ᵐ[μ]
        fun ω ↦ (∫ u in a..t, γ u x y ω) - ∫ u in a..s, γ u x y ω :=
      hγ_int_ω.mono fun ω hω ↦ by
        have h_as : IntervalIntegrable (fun u ↦ γ u x y ω) volume a s := (hω x hx y hy).mono_set
          (by rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2)
        have h_st : IntervalIntegrable (fun u ↦ γ u x y ω) volume s t := (hω x hx y hy).mono_set
          (by rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
        exact (intervalIntegral.integral_interval_sub_left (h_as.trans h_st) h_as).symm
    rw [integral_congr_ae hγ_sub,
      integral_sub (hγ_int_t t ht x hx y hy) (hγ_int_t s hs x hx y hy)]
    have hexp : (fun ω ↦ (M t x ω - M s x ω) * (M t y ω - M s y ω)) =
        fun ω ↦ M t x ω * M t y ω - M s x ω * M t y ω -
          (M t x ω * M s y ω - M s x ω * M s y ω) := by ext; ring
    have hxy' : Integrable (fun ω ↦ M t x ω * M t y ω) μ := hxy
    have hsx' : Integrable (fun ω ↦ M s x ω * M t y ω) μ := hsx
    have htx' : Integrable (fun ω ↦ M t x ω * M s y ω) μ := htx
    have hss' : Integrable (fun ω ↦ M s x ω * M s y ω) μ := hss
    rw [hexp, integral_sub (f := fun ω ↦ M t x ω * M t y ω - M s x ω * M t y ω)
        (g := fun ω ↦ M t x ω * M s y ω - M s x ω * M s y ω) (hxy'.sub hsx') (htx'.sub hss'),
      integral_sub (f := fun ω ↦ M t x ω * M t y ω) (g := fun ω ↦ M s x ω * M t y ω) hxy' hsx',
      integral_sub (f := fun ω ↦ M t x ω * M s y ω) (g := fun ω ↦ M s x ω * M s y ω) htx' hss',
      hpull1, hpull2]
    change (∫ ω, M t x ω * M t y ω ∂μ) - (∫ ω, (∫ u in a..t, γ u x y ω) ∂μ) =
      (∫ ω, M s x ω * M s y ω ∂μ) - (∫ ω, (∫ u in a..s, γ u x y ω) ∂μ) at hbr_eq
    linarith
  have hε_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∫ ω, |Xn n ω| ^ 2 ∂μ ≤
        (∫ ω, (∫ u in a..b, V u ω) ∂μ) + ε * ∫ ω, (∫ u in a..b, W u ω) ∂μ := fun ε hε ↦ by
    have h_uc : ∀ p ∈ S ×ˢ S, UniformContinuousOn (fun u ↦ K u p.1 * K u p.2) (Icc a b) :=
      fun p hp ↦ IsCompact.uniformContinuousOn_of_continuous isCompact_Icc
        ((hK_cont p.1 (Finset.mem_product.mp hp).1).mul
          (hK_cont p.2 (Finset.mem_product.mp hp).2))
    have h_delta : ∀ᶠ n in atTop, ∀ j < 2 ^ n, ∀ u ∈ Icc (DiscreteHeat.dyadicGridPoint a b n j)
        (DiscreteHeat.dyadicGridPoint a b n (j + 1)), ∀ x ∈ S, ∀ y ∈ S,
        |K (DiscreteHeat.dyadicGridPoint a b n j) x * K (DiscreteHeat.dyadicGridPoint a b n j) y -
          K u x * K u y| ≤ ε := by
      have h_pair : ∀ p ∈ S ×ˢ S, ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
          |u - v| < δ → |K u p.1 * K u p.2 - K v p.1 * K v p.2| ≤ ε := fun p hp ↦ by
        obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp (h_uc p hp) ε hε
        exact ⟨δ, hδ, fun u hu v hv huv ↦ (h u hu v hv (by simpa [Real.dist_eq] using huv)).le⟩
      choose δ hδ_pos hδ_bd using h_pair
      let δ₀ : ℝ := if hne : (S ×ˢ S).Nonempty then
        (S ×ˢ S).inf' hne (fun p ↦ if hp : p ∈ S ×ˢ S then δ p hp else 1) else 1
      have hδ₀_pos : 0 < δ₀ := by
        dsimp only [δ₀]; split_ifs with hne
        · rw [Finset.lt_inf'_iff]; intro p hp; simp only [hp, ↓reduceDIte]; exact hδ_pos p hp
        · exact zero_lt_one
      have hmesh : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      filter_upwards [(tendsto_order.1 hmesh).2 δ₀ hδ₀_pos] with n hn j hj u hu x hx y hy
      have hj_mem := DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le
      have hj1_mem := DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)
      have hu_ab : u ∈ Icc a b := Icc_subset_Icc hj_mem.1 hj1_mem.2 hu
      have hdist : |DiscreteHeat.dyadicGridPoint a b n j - u| < δ₀ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hu.1), neg_sub]
        refine (sub_le_sub_right hu.2 _).trans_lt ?_
        rw [DiscreteHeat.dyadicGridPoint_sub_prev a b n j]
        exact hn
      have hp : (x, y) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hx, hy⟩
      have hδ_le : δ₀ ≤ δ (x, y) hp := by
        dsimp only [δ₀]
        have hne : (S ×ˢ S).Nonempty := ⟨(x, y), hp⟩
        simp only [hne, ↓reduceDIte]
        have hle := Finset.inf'_le (f := fun p ↦ if hp' : p ∈ S ×ˢ S then δ p hp' else 1) hp
        simpa only [hp, ↓reduceDIte] using hle
      exact hδ_bd (x, y) hp _ hj_mem u hu_ab (hdist.trans_le hδ_le)
    filter_upwards [h_delta] with n hn
    let d : ℕ → Ω → ℝ := fun j ω ↦ ∑ y ∈ S,
      K (DiscreteHeat.dyadicGridPoint a b n j) y *
        (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
          M (DiscreteHeat.dyadicGridPoint a b n j) y ω)
    have hd_lp2 : ∀ j < 2 ^ n, MemLp (d j) 2 μ := fun j hj ↦
      memLp_finsetSum S fun y hy ↦ MemLp.const_mul
        ((hM_lp2 _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)) y hy).sub
          (hM_lp2 _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le) y hy)) _
    have hd_asm : ∀ j < 2 ^ n,
        AEStronglyMeasurable[ℱ (DiscreteHeat.dyadicGridPoint a b n (j + 1))] (d j) μ :=
      fun j hj ↦ by
        rw [show d j = ∑ y ∈ S, fun ω ↦ K (DiscreteHeat.dyadicGridPoint a b n j) y *
            (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
              M (DiscreteHeat.dyadicGridPoint a b n j) y ω) by ext ω; simp [d]]
        exact Finset.sum_induction _ (fun g ↦
            AEStronglyMeasurable[ℱ (DiscreteHeat.dyadicGridPoint a b n (j + 1))] g μ)
          (fun _ _ hg1 hg2 ↦ hg1.add hg2) aestronglyMeasurable_zero fun y hy ↦
          ((hM_sm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)) y hy).sub
            ((hM_sm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le) y hy).mono
              (ℱ.mono (DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j))))).const_mul
            (K (DiscreteHeat.dyadicGridPoint a b n j) y)
    have hd_ce : ∀ j < 2 ^ n, μ[d j | ℱ (DiscreteHeat.dyadicGridPoint a b n j)] =ᵐ[μ] 0 :=
      fun j hj ↦ by
        let s := DiscreteHeat.dyadicGridPoint a b n j
        let t := DiscreteHeat.dyadicGridPoint a b n (j + 1)
        have hst := DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j)
        have hs := DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le
        have ht := DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)
        have hsum_eq : d j = ∑ y ∈ S, K s y • (M t y - M s y) := by
          ext ω; simp [d, s, t, smul_eq_mul]
        rw [hsum_eq]
        refine (condExp_finsetSum (fun y hy ↦ ((hM_lp2 t ht y hy).integrable one_le_two |>.sub
          ((hM_lp2 s hs y hy).integrable one_le_two)).smul (K s y)) (ℱ s)).trans ?_
        have hterm : ∀ y ∈ S, μ[K s y • (M t y - M s y) | ℱ s] =ᵐ[μ] 0 := fun y hy ↦ by
          refine (condExp_smul (K s y) (M t y - M s y) (ℱ s)).trans ?_
          have hsub := condExp_sub ((hM_lp2 t ht y hy).integrable one_le_two)
            ((hM_lp2 s hs y hy).integrable one_le_two) (ℱ s)
          have hself := condExp_of_aestronglyMeasurable' (ℱ.le s) (hM_sm s hs y hy)
            ((hM_lp2 s hs y hy).integrable one_le_two)
          filter_upwards [hsub, hM_mg s hs t ht hst y hy, hself] with ω h1 h2 h3
          have h1' : μ[M t y - M s y | ℱ s] ω = μ[M t y | ℱ s] ω - μ[M s y | ℱ s] ω := h1
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h1', h2, h3, sub_self, mul_zero]
        have h_ae_all := (ae_ball_iff (Finset.countable_toSet S)).mpr hterm
        filter_upwards [h_ae_all] with ω hω
        simp only [Finset.sum_apply, Pi.zero_apply] at hω ⊢
        exact Finset.sum_eq_zero fun y hy ↦ hω y hy
    have h_orth : ∀ i j, i < j → j < 2 ^ n → ∫ ω, d i ω * d j ω ∂μ = 0 := fun i j hij hj ↦ by
      have hi : i < 2 ^ n := hij.trans hj
      let tj := DiscreteHeat.dyadicGridPoint a b n j
      have h_le : DiscreteHeat.dyadicGridPoint a b n (i + 1) ≤ tj :=
        DiscreteHeat.monotone_dyadicGridPoint hab n hij
      have hdi_asm : AEStronglyMeasurable[ℱ tj] (d i) μ := (hd_asm i hi).mono (ℱ.mono h_le)
      have hprod_int : Integrable (fun ω ↦ d i ω * d j ω) μ :=
        (hd_lp2 i hi).integrable_mul (hd_lp2 j hj)
      rw [← integral_condExp (ℱ.le tj)]
      have hce_zero : μ[fun ω ↦ d i ω * d j ω | ℱ tj] =ᵐ[μ] 0 := by
        filter_upwards [condExp_mul_of_aestronglyMeasurable_left hdi_asm hprod_int
          ((hd_lp2 j hj).integrable one_le_two), hd_ce j hj] with ω h1 h2
        have h1' : (μ[d i * d j | ℱ tj]) ω = d i ω * (μ[d j | ℱ tj]) ω := h1
        change (μ[d i * d j | ℱ tj]) ω = 0
        rw [h1', h2, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hce_zero]; simp
    have hXn_sq : ∫ ω, |Xn n ω| ^ 2 ∂μ = ∑ j ∈ Finset.range (2 ^ n), ∫ ω, d j ω ^ 2 ∂μ := by
      have hXn_eq : ∀ ω, |Xn n ω| ^ 2 =
          ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n), d j ω * d k ω := fun ω ↦ by
        rw [sq_abs]
        have hdx : Xn n ω = ∑ j ∈ Finset.range (2 ^ n), d j ω := by
          simp [Xn, d, DiscreteHeat.dyadicKernelSum_def]
        rw [hdx, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      simp_rw [hXn_eq]
      rw [integral_finsetSum _ (f := fun j ω ↦ ∑ k ∈ Finset.range (2 ^ n), d j ω * d k ω)
        fun j hj ↦ integrable_finsetSum _ fun k hk ↦
          (hd_lp2 j (Finset.mem_range.mp hj)).integrable_mul
            (hd_lp2 k (Finset.mem_range.mp hk))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_finsetSum _ (f := fun k ω ↦ d j ω * d k ω) fun k hk ↦
        (hd_lp2 j (Finset.mem_range.mp hj)).integrable_mul (hd_lp2 k (Finset.mem_range.mp hk)),
        ← Finset.add_sum_erase _ _ hj]
      have hzero : ∑ k ∈ (Finset.range (2 ^ n)).erase j, ∫ ω, d j ω * d k ω ∂μ = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_ne := Finset.ne_of_mem_erase hk
          have hk_lt := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
          have hj_lt := Finset.mem_range.mp hj
          rcases lt_or_gt_of_ne hk_ne with hkj | hjk
          · simp_rw [mul_comm (d j _) (d k _)]
            exact h_orth k j hkj hj_lt
          · exact h_orth j k hjk hk_lt
      rw [hzero, add_zero]; simp_rw [sq]
    let B_j : ℕ → Ω → ℝ := fun j ω ↦ ∑ x ∈ S, ∑ y ∈ S,
      K (DiscreteHeat.dyadicGridPoint a b n j) x * K (DiscreteHeat.dyadicGridPoint a b n j) y *
        ∫ u in DiscreteHeat.dyadicGridPoint a b n j..
          DiscreteHeat.dyadicGridPoint a b n (j + 1), γ u x y ω
    have hdj_eq : ∀ j < 2 ^ n, ∫ ω, d j ω ^ 2 ∂μ = ∫ ω, B_j j ω ∂μ := fun j hj ↦ by
      let s := DiscreteHeat.dyadicGridPoint a b n j
      let t := DiscreteHeat.dyadicGridPoint a b n (j + 1)
      have hst := DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j)
      have hs := DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le
      have ht := DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)
      have hd_sq_eq : ∀ ω, d j ω ^ 2 =
          ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ((M t x ω - M s x ω) * (M t y ω - M s y ω)) :=
        fun ω ↦ by
          dsimp only [d, s, t]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hd_sq_eq]
      rw [integral_finsetSum S
        (f := fun x ω ↦ ∑ y ∈ S, K s x * K s y * ((M t x ω - M s x ω) * (M t y ω - M s y ω)))
        fun x hx ↦ integrable_finsetSum S fun y hy ↦
          (((hM_lp2 t ht x hx).sub (hM_lp2 s hs x hx)).integrable_mul
            ((hM_lp2 t ht y hy).sub (hM_lp2 s hs y hy))).const_mul _]
      have hterm_eq : ∀ x ∈ S, ∀ y ∈ S,
          ∫ ω, K s x * K s y * ((M t x ω - M s x ω) * (M t y ω - M s y ω)) ∂μ =
            ∫ ω, K s x * K s y * (∫ u in s..t, γ u x y ω) ∂μ := fun x hx y hy ↦ by
        rw [integral_const_mul, integral_const_mul, hinc_int hst hs ht x hx y hy]
      have hγ_st_int : ∀ x ∈ S, ∀ y ∈ S,
          Integrable (fun ω ↦ K s x * K s y * (∫ u in s..t, γ u x y ω)) μ := fun x hx y hy ↦
        (((hγ_int_t t ht x hx y hy).sub (hγ_int_t s hs x hx y hy)).congr
          (hγ_int_ω.mono fun ω hω ↦ by
            have h_as : IntervalIntegrable (fun u ↦ γ u x y ω) volume a s :=
              (hω x hx y hy).mono_set (by
                rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2)
            have h_st : IntervalIntegrable (fun u ↦ γ u x y ω) volume s t :=
              (hω x hx y hy).mono_set (by
                rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
            exact intervalIntegral.integral_interval_sub_left (h_as.trans h_st) h_as)).const_mul _
      have hsum_y : ∀ x ∈ S,
          (∑ y ∈ S, ∫ ω, K s x * K s y * ((M t x ω - M s x ω) * (M t y ω - M s y ω)) ∂μ) =
            ∫ ω, ∑ y ∈ S, K s x * K s y * (∫ u in s..t, γ u x y ω) ∂μ := fun x hx ↦ by
        rw [integral_finsetSum S (f := fun y ω ↦ K s x * K s y * (∫ u in s..t, γ u x y ω))
          fun y hy ↦ hγ_st_int x hx y hy]
        exact Finset.sum_congr rfl fun y hy ↦ hterm_eq x hx y hy
      rw [Finset.sum_congr rfl fun x hx ↦ integral_finsetSum S
          (f := fun y ω ↦ K s x * K s y * ((M t x ω - M s x ω) * (M t y ω - M s y ω)))
          fun y hy ↦ (((hM_lp2 t ht x hx).sub (hM_lp2 s hs x hx)).integrable_mul
            ((hM_lp2 t ht y hy).sub (hM_lp2 s hs y hy))).const_mul _,
        Finset.sum_congr rfl hsum_y,
        ← integral_finsetSum S (f := fun x ω ↦ ∑ y ∈ S, K s x * K s y * (∫ u in s..t, γ u x y ω))
          fun x hx ↦ integrable_finsetSum S fun y hy ↦ hγ_st_int x hx y hy]
    have hB_int : ∀ j ∈ Finset.range (2 ^ n), Integrable (B_j j) μ := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      let s := DiscreteHeat.dyadicGridPoint a b n j
      let t := DiscreteHeat.dyadicGridPoint a b n (j + 1)
      have hst := DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j)
      have hs := DiscreteHeat.dyadicGridPoint_mem_Icc hab hj'.le
      have ht := DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj')
      refine integrable_finsetSum S fun x hx ↦ integrable_finsetSum S fun y hy ↦ ?_
      exact (((hγ_int_t t ht x hx y hy).sub (hγ_int_t s hs x hx y hy)).congr
        (hγ_int_ω.mono fun ω hω ↦ by
          have h_as : IntervalIntegrable (fun u ↦ γ u x y ω) volume a s :=
            (hω x hx y hy).mono_set (by
              rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2)
          have h_st : IntervalIntegrable (fun u ↦ γ u x y ω) volume s t :=
            (hω x hx y hy).mono_set (by
              rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
          exact intervalIntegral.integral_interval_sub_left (h_as.trans h_st) h_as)).const_mul _
    rw [hXn_sq, Finset.sum_congr rfl fun j hj ↦ hdj_eq j (Finset.mem_range.mp hj),
      ← integral_finsetSum _ (f := B_j) hB_int]
    have hVW_int : Integrable (fun ω ↦ ∫ u in a..b, (V u ω + ε * W u ω)) μ := by
      refine (hV_int.add (hW_int.const_mul ε)).congr ?_
      filter_upwards [hV_int_path, hW_int_path] with ω hVω hWω
      change (∫ u in a..b, V u ω) + ε * (∫ u in a..b, W u ω) = _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hVω
        (hWω.const_mul ε)]
    have hae_le : (fun ω ↦ ∑ j ∈ Finset.range (2 ^ n), B_j j ω) ≤ᵐ[μ]
        fun ω ↦ ∫ u in a..b, (V u ω + ε * W u ω) := by
      filter_upwards [hγ_int_ω, hV_int_path, hW_int_path, hdom_diag, hγ_abs_le] with
        ω hγω hVω hWω hdomω hγabsω
      have h_step : ∀ j < 2 ^ n, B_j j ω ≤
          ∫ u in DiscreteHeat.dyadicGridPoint a b n j..
            DiscreteHeat.dyadicGridPoint a b n (j + 1), (V u ω + ε * W u ω) := fun j hj ↦ by
        let s := DiscreteHeat.dyadicGridPoint a b n j
        let t := DiscreteHeat.dyadicGridPoint a b n (j + 1)
        have hst := DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j)
        have hs := DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le
        have ht := DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)
        have hi : ∀ x ∈ S, ∀ y ∈ S,
            IntervalIntegrable (fun u ↦ K s x * K s y * γ u x y ω) volume s t := fun x hx y hy ↦
          ((hγω x hx y hy).mono_set (by
            rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)).const_mul _
        have hsum_int : B_j j ω =
            ∫ u in s..t, ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω := by
          dsimp only [B_j, s, t]
          symm
          rw [intervalIntegral.integral_finsetSum fun x hx ↦ by
            rw [show (fun u ↦ ∑ y ∈ S, K s x * K s y * γ u x y ω) =
                ∑ y ∈ S, fun u ↦ K s x * K s y * γ u x y ω by ext; simp]
            exact IntervalIntegrable.sum S fun y hy ↦ hi x hx y hy]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [intervalIntegral.integral_finsetSum fun y hy ↦ hi x hx y hy]
          exact Finset.sum_congr rfl fun y hy ↦ intervalIntegral.integral_const_mul _ _
        have hVW_st : IntervalIntegrable (fun u ↦ V u ω + ε * W u ω) volume s t :=
          (hVω.add (hWω.const_mul ε)).mono_set (by
            rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
        have h_lhs_st : IntervalIntegrable
            (fun u ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω) volume s t := by
          rw [show (fun u ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω) =
              ∑ x ∈ S, ∑ y ∈ S, fun u ↦ K s x * K s y * γ u x y ω by ext; simp]
          exact IntervalIntegrable.sum S fun x hx ↦ IntervalIntegrable.sum S fun y hy ↦
            hi x hx y hy
        rw [hsum_int]
        refine intervalIntegral.integral_mono_on hst h_lhs_st hVW_st fun u hu ↦ ?_
        have hu_ab : u ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 hu
        calc ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω
            = (∑ x ∈ S, ∑ y ∈ S, K u x * K u y * γ u x y ω) +
                ∑ x ∈ S, ∑ y ∈ S, (K s x * K s y - K u x * K u y) * γ u x y ω := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
          _ ≤ V u ω + ∑ x ∈ S, ∑ y ∈ S, ε * |γ u x y ω| := by
              refine add_le_add (hdomω u hu_ab) (Finset.sum_le_sum fun x hx ↦
                Finset.sum_le_sum fun y hy ↦ ?_)
              calc (K s x * K s y - K u x * K u y) * γ u x y ω
                  ≤ |(K s x * K s y - K u x * K u y) * γ u x y ω| := le_abs_self _
                _ = |K s x * K s y - K u x * K u y| * |γ u x y ω| := abs_mul _ _
                _ ≤ ε * |γ u x y ω| := mul_le_mul_of_nonneg_right (hn j hj u hu x hx y hy)
                    (abs_nonneg _)
          _ ≤ V u ω + ε * W u ω := by
              refine add_le_add le_rfl ?_
              simp_rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hγabsω u hu_ab) hε.le
      calc ∑ j ∈ Finset.range (2 ^ n), B_j j ω
          ≤ ∑ j ∈ Finset.range (2 ^ n),
              ∫ u in DiscreteHeat.dyadicGridPoint a b n j..
                DiscreteHeat.dyadicGridPoint a b n (j + 1), (V u ω + ε * W u ω) :=
            Finset.sum_le_sum fun j hj ↦ h_step j (Finset.mem_range.mp hj)
        _ = ∫ u in a..b, (V u ω + ε * W u ω) := by
            have h_adj := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ n)
              (f := fun u ↦ V u ω + ε * W u ω)
              (a := fun k ↦ DiscreteHeat.dyadicGridPoint a b n k)
              fun j hj ↦ (hVω.add (hWω.const_mul ε)).mono_set (by
                rw [uIcc_of_le (DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j)),
                  uIcc_of_le hab]
                exact Icc_subset_Icc (DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le).1
                  (DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)).2)
            rwa [DiscreteHeat.dyadicGridPoint_zero, DiscreteHeat.dyadicGridPoint_two_pow] at h_adj
    refine (integral_mono_ae (integrable_finsetSum _ hB_int) hVW_int hae_le).trans_eq ?_
    have h_eq : (fun ω ↦ ∫ u in a..b, (V u ω + ε * W u ω)) =ᵐ[μ]
        fun ω ↦ (∫ u in a..b, V u ω) + ε * ∫ u in a..b, W u ω := by
      filter_upwards [hV_int_path, hW_int_path] with ω hVω hWω
      rw [intervalIntegral.integral_add hVω (hWω.const_mul ε), intervalIntegral.integral_const_mul]
    rw [integral_congr_ae h_eq, integral_add hV_int (hW_int.const_mul ε), integral_const_mul]
  have h_fatou : ∫⁻ ω, ENNReal.ofReal
      (|DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ 2) ∂μ ≤
      ENNReal.ofReal (∫ ω, (∫ u in a..b, V u ω) ∂μ) := by
    have hV_int_nn : 0 ≤ ∫ ω, (∫ u in a..b, V u ω) ∂μ :=
      integral_nonneg_of_ae (hV_nn_path.mono fun ω hω ↦ intervalIntegral.integral_nonneg hab hω)
    have hW_int_nn : 0 ≤ ∫ ω, (∫ u in a..b, W u ω) ∂μ :=
      integral_nonneg_of_ae (hW_nn_path.mono fun ω hω ↦ intervalIntegral.integral_nonneg hab hω)
    have hlin_le : ∫⁻ ω, ENNReal.ofReal
        (|DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ 2) ∂μ ≤
        atTop.liminf fun n ↦ ∫⁻ ω, ENNReal.ofReal (|Xn n ω| ^ 2) ∂μ :=
      (lintegral_mono fun ω ↦
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((DiscreteHeat.tendsto_dyadicKernelSum_pathwiseKernelIntegral
            hab S hK hK' (hM_cad ω)).abs.pow 2)).liminf_eq.ge).trans
        (lintegral_liminf_le' fun n ↦
          (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
            ((continuous_abs.comp_aestronglyMeasurable (hXn_meas n)).pow 2)).aemeasurable)
    refine hlin_le.trans (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_)
    let Cw : ℝ := (∫ ω, (∫ u in a..b, W u ω) ∂μ) + 1
    have hCw_pos : 0 < Cw := by positivity
    refine (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (Filter.limsup_le_of_le (by isBoundedDefault) ?_)
    filter_upwards [hε_bound ((δ : ℝ) / Cw) (div_pos hδ hCw_pos)] with n hn
    have hXn_int2 : Integrable (fun ω ↦ |Xn n ω| ^ 2) μ := by
      have hsum_lp : MemLp (Xn n) 2 μ := by
        rw [show Xn n = fun ω ↦ ∑ j ∈ Finset.range (2 ^ n), ∑ y ∈ S,
          K (DiscreteHeat.dyadicGridPoint a b n j) y *
            (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
              M (DiscreteHeat.dyadicGridPoint a b n j) y ω) by
          ext ω; simp [Xn, DiscreteHeat.dyadicKernelSum_def]]
        exact memLp_finsetSum _ fun j hj ↦ memLp_finsetSum S fun y hy ↦ MemLp.const_mul
          ((hM_lp2 _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
              (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) y hy).sub
            (hM_lp2 _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
              (Finset.mem_range.mp hj).le) y hy)) _
      simpa [Real.norm_eq_abs] using hsum_lp.integrable_norm_pow (by norm_num : 2 ≠ 0)
    rw [← ofReal_integral_eq_lintegral_ofReal hXn_int2
      (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 2)]
    have hmul_le : ((δ : ℝ) / Cw) * ∫ ω, (∫ u in a..b, W u ω) ∂μ ≤ (δ : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hCw_pos]
      dsimp only [Cw]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) δ.coe_nonneg
    exact (ENNReal.ofReal_le_ofReal (hn.trans (add_le_add le_rfl hmul_le))).trans
      (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (by simp)))
  have hint : Integrable
      (fun ω ↦ |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ 2) μ := by
    refine ⟨(continuous_abs.comp_aestronglyMeasurable hY_asm).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 2)]
    exact h_fatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hV_int_nn : 0 ≤ ∫ ω, (∫ u in a..b, V u ω) ∂μ :=
    integral_nonneg_of_ae (hV_nn_path.mono fun ω hω ↦ intervalIntegral.integral_nonneg hab hω)
  rw [← ENNReal.ofReal_le_ofReal_iff hV_int_nn,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 2)]
  exact h_fatou

/-- Lattice-box exhaustion (`L → ∞`) for the $L^2$ orthogonality bound without jump terms. -/
theorem integral_limit_latticeBox_sq
    {a b : ℝ} (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → Ω → ℝ)
    (Y : Ω → ℝ) (V_lim : ℝ) (hV_nn : 0 ≤ V_lim)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hBox_meas : ∀ L : ℕ, AEStronglyMeasurable
      (fun ω ↦ DiscreteHeat.pathwiseKernelIntegral a b
        (DiscreteHeat.latticeBox L) K K' (fun t y ↦ M t y ω)) μ)
    (hBox_tend : TendstoInMeasure μ
      (fun L ω ↦ DiscreteHeat.pathwiseKernelIntegral a b
        (DiscreteHeat.latticeBox L) K K' (fun t y ↦ M t y ω)) atTop Y)
    (hBox_bound : ∀ L : ℕ,
      ∫ ω, |DiscreteHeat.pathwiseKernelIntegral a b
        (DiscreteHeat.latticeBox L) K K' (fun t y ↦ M t y ω)| ^ 2 ∂μ ≤ V_lim)
    (hBox_int : ∀ L : ℕ, Integrable
      (fun ω ↦ |DiscreteHeat.pathwiseKernelIntegral a b
        (DiscreteHeat.latticeBox L) K K' (fun t y ↦ M t y ω)| ^ 2) μ) :
    Integrable (fun ω ↦ |Y ω| ^ 2) μ ∧ ∫ ω, |Y ω| ^ 2 ∂μ ≤ V_lim := by
  obtain ⟨ns, _, hns_ae⟩ := hBox_tend.exists_seq_tendsto_ae
  have hlin : ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ 2) ∂μ ≤ ENNReal.ofReal V_lim :=
    ((lintegral_mono_ae (hns_ae.mono fun _ hω ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.abs.pow 2)).liminf_eq.ge)).trans
      (lintegral_liminf_le' fun k ↦
        (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
          ((continuous_abs.comp_aestronglyMeasurable
            (hBox_meas (ns k))).pow 2)).aemeasurable)).trans
      ((Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun k ↦ by
          change ∫⁻ ω, ENNReal.ofReal (|DiscreteHeat.pathwiseKernelIntegral a b
            (DiscreteHeat.latticeBox (ns k)) K K' (fun t y ↦ M t y ω)| ^ 2) ∂μ ≤ _
          rw [← ofReal_integral_eq_lintegral_ofReal (hBox_int (ns k))
            (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 2)]
          exact ENNReal.ofReal_le_ofReal (hBox_bound (ns k)))))
  have hint : Integrable (fun ω ↦ |Y ω| ^ 2) μ :=
    ⟨(continuous_abs.comp_aestronglyMeasurable hY_meas).pow 2, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 2)]
      exact hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hV_nn,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 2)]
  exact hlin

end L2KernelOrthogonality

section RosenthalTimeDiag

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma continuousWithinAt_Ici_of_isCadlag_loc {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousWithinAt f (Ici t ∩ Icc a b) t := fun V hV ↦ by
  obtain ⟨U, hU_open, h_t, hU_sub⟩ := mem_nhdsWithin.mp
    ((continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous ⟨t, ht⟩)) hV)
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  exact mem_nhdsWithin.mpr ⟨W, hW_open, h_t,
    fun u ⟨huW, htu, huIcc⟩ ↦ hU_sub (a := ⟨u, huIcc⟩) ⟨huW, htu⟩⟩

private lemma continuousWithinAt_Ioi_of_isCadlag_loc {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousWithinAt f (Ioi t ∩ Icc a b) t :=
  (continuousWithinAt_Ici_of_isCadlag_loc hf ht).mono
    (inter_subset_inter_left _ Ioi_subset_Ici_self)

private lemma measurable_stoppingTime_of_mem_Icc {ℱ : Filtration ℝ mΩ} {σ : Ω → ℝ}
    (hσ_st : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ))) : Measurable σ := by
  refine measurable_of_Iic fun q ↦ ?_
  have heq : σ ⁻¹' Iic q = {ω | (σ ω : WithTop ℝ) ≤ (q : WithTop ℝ)} := by
    ext ω; simp [WithTop.coe_le_coe]
  rw [heq]
  exact ℱ.le q _ (hσ_st.measurableSet_le q)

private lemma measurable_intervalIntegral_ite_le {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {f : ℝ → Ω → ℝ} {σ : Ω → ℝ}
    (hf_jm : Measurable (fun p : Icc a b × Ω ↦ f p.1.1 p.2))
    (hσ_m : Measurable σ) :
    Measurable (fun ω ↦ ∫ u in s..t, (if u ≤ σ ω then f u ω else 0)) := by
  let clamp : ℝ × Ω → Icc a b × Ω := fun p ↦
    (⟨min b (max a p.1), le_min hab (le_max_left a p.1), min_le_left b _⟩, p.2)
  have hclamp : Measurable clamp := by
    have hg : Continuous (fun x : ℝ ↦ (⟨min b (max a x),
        le_min hab (le_max_left a x), min_le_left b _⟩ : Icc a b)) :=
      ((continuous_const (y := b)).min ((continuous_const (y := a)).max continuous_id)).subtype_mk
        _
    exact (hg.measurable.comp measurable_fst).prodMk measurable_snd
  have hf_ext : Measurable (fun p : ℝ × Ω ↦ if p.1 ≤ σ p.2 then f (clamp p).1.1 p.2 else 0) :=
    Measurable.ite (measurableSet_le measurable_fst (hσ_m.comp measurable_snd))
      (hf_jm.comp hclamp) measurable_const
  have hprod_m : Measurable (fun p : ℝ × Ω ↦
      (Ioc s t).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        if p.1 ≤ σ p.2 then f (clamp p).1.1 p.2 else 0) :=
    ((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul hf_ext
  have heq : (fun ω ↦ ∫ u in s..t, (if u ≤ σ ω then f u ω else 0)) =
      fun ω ↦ ∫ u in Ioc s t, (if u ≤ σ ω then f (clamp (u, ω)).1.1 ω else 0) := by
    ext ω; rw [intervalIntegral.integral_of_le hst]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu_ab : u ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 (Ioc_subset_Icc_self hu)
    simp only [clamp, max_eq_right hu_ab.1, min_eq_right hu_ab.2]
  rw [heq]
  have hmeas_prod : Measurable (Function.uncurry fun ω u ↦
      (Ioc s t).indicator (fun x ↦ if x ≤ σ ω then f (clamp (x, ω)).1.1 ω else 0) u) := by
    have heq2 : (Function.uncurry fun ω u ↦
        (Ioc s t).indicator (fun x ↦ if x ≤ σ ω then f (clamp (x, ω)).1.1 ω else 0) u) =
        fun p : Ω × ℝ ↦ (Ioc s t).indicator (fun _ ↦ (1 : ℝ)) p.2 *
          if p.2 ≤ σ p.1 then f (clamp (p.2, p.1)).1.1 p.1 else 0 := by
      ext ⟨ω, u⟩
      simp only [Function.uncurry_apply_pair]
      by_cases hu : u ∈ Ioc s t
      · simp only [Set.indicator_of_mem hu, one_mul]
      · simp only [Set.indicator_of_notMem hu, zero_mul]
    rw [heq2]
    exact hprod_m.comp measurable_swap
  have h_int_eq : (fun ω ↦ ∫ u in Ioc s t, (if u ≤ σ ω then f (clamp (u, ω)).1.1 ω else 0)) =
      fun ω ↦ ∫ u, Function.uncurry (fun ω u ↦
        (Ioc s t).indicator (fun x ↦ if x ≤ σ ω then f (clamp (x, ω)).1.1 ω else 0) u)
          (ω, u) := by
    ext ω; rw [← integral_indicator measurableSet_Ioc]; rfl
  rw [h_int_eq]
  exact (hmeas_prod.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private lemma eventually_integral_dyadicSup_pow_le_loc
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} {M : ℝ → ℤ → Ω → ℝ}
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ) (J G : Ω → ℝ) (m : ℕ)
    (hK_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b))
    (hM_cad : ∀ᵐ ω ∂μ, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hM_asm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (M t y) μ)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun ω ↦ J ω ^ m) μ)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω)
    (hG_int : Integrable (fun ω ↦ G ω ^ m) μ)
    (hG_dom : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
          (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
            M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ≤ G ω) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ ω, (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
          (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
            M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ m ∂μ ≤
      ∫ ω, J ω ^ m ∂μ + ε := by
  let Δn : ℕ → Ω → ℝ := fun n ω ↦
    (((Finset.range (2 ^ n)).sup fun j ↦
      ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
        (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
          M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ)
  have hstep_asm : ∀ n, ∀ j < 2 ^ n, AEStronglyMeasurable (fun ω ↦
      ∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
        (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
          M (DiscreteHeat.dyadicGridPoint a b n j) y ω)) μ :=
    fun n j hj ↦ Finset.aestronglyMeasurable_fun_sum S fun y hy ↦ AEStronglyMeasurable.const_mul
      (((hM_asm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)) y hy).mono
          (ℱ.le _)).sub
        ((hM_asm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le) y hy).mono (ℱ.le _))) _
  have hΔn_meas : ∀ n, AEStronglyMeasurable (Δn n) μ := fun n ↦ by
    have hne : (Finset.range (2 ^ n)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos n)⟩
    rw [show Δn n = (Finset.range (2 ^ n)).sup' hne (fun j ω ↦
        ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
          (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
            M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖) by
      ext ω; simp only [Δn, Finset.sup'_apply]
      refine le_antisymm ?_ (Finset.sup'_le hne _ fun j hj ↦ ?_)
      · let c : ℝ := (Finset.range (2 ^ n)).sup' hne fun j ↦
          ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
            (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
              M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖
        have hc : 0 ≤ c := (norm_nonneg _).trans
          (Finset.le_sup' (f := fun j ↦ ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
            (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
              M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖)
            (Finset.mem_range.mpr (Nat.two_pow_pos n)))
        change _ ≤ c
        rw [← Real.coe_toNNReal c hc]
        refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j hj ↦ ?_)
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal c hc]
        exact Finset.le_sup' (f := fun j ↦ ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
          (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
            M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖) hj
      · rw [← coe_nnNorm]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖∑ y ∈ S,
          K (DiscreteHeat.dyadicGridPoint a b n j) y *
            (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
              M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖₊) hj)]
    exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ AEStronglyMeasurable g μ)
      (fun _ hf _ hg ↦ hf.sup hg) fun j hj ↦ (hstep_asm n j (Finset.mem_range.mp hj)).norm
  have hΔn_diff_tend : Tendsto (fun n ↦ ∫ ω, max (Δn n ω ^ m - J ω ^ m) 0 ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ G ω ^ m)
      (F := fun n ω ↦ max (Δn n ω ^ m - J ω ^ m) 0) (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (((hΔn_meas n).pow m).sub (hJ_meas.pow m)).sup aestronglyMeasurable_const) hG_int
      (fun n ↦ by
        filter_upwards [hG_dom n, hJ_nn] with ω hGω hJnn
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (pow_nonneg ((NNReal.coe_nonneg _).trans hGω) m)
        linarith [pow_le_pow_left₀ (NNReal.coe_nonneg _) hGω m, pow_nonneg hJnn m])
      (by
        filter_upwards [hM_cad, hJ_nn, hJ_jump] with ω hcad hJnn hJω
        refine tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun _ ↦ hε.trans_le (le_max_right _ _),
          fun δ hδ ↦ ?_⟩
        filter_upwards [DiscreteHeat.eventually_sup_dyadic_increment_pow_le_of_isCadlag
          hab hJnn (half_pos hδ) m S hK_cont hcad hJω] with n hn
        change max (Δn n ω ^ m - J ω ^ m) 0 < δ
        have hsub : Δn n ω ^ m - J ω ^ m < δ := by
          have hn' : Δn n ω ^ m ≤ J ω ^ m + δ / 2 := hn
          linarith
        exact max_lt hsub hδ)
  intro ε hε
  filter_upwards [(tendsto_order.1 hΔn_diff_tend).2 ε hε] with n hn
  have hΔn_int : Integrable (fun ω ↦ Δn n ω ^ m) μ :=
    hG_int.mono ((hΔn_meas n).pow m) ((hG_dom n).mono fun ω hGω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) m),
        Real.norm_of_nonneg (pow_nonneg ((NNReal.coe_nonneg _).trans hGω) m)]
      exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hGω m)
  have hle := integral_mono (f := fun ω ↦ Δn n ω ^ m - J ω ^ m)
    (g := fun ω ↦ max (Δn n ω ^ m - J ω ^ m) 0)
    (hΔn_int.sub hJ_int) ((hΔn_int.sub hJ_int).sup (integrable_zero _ _ μ))
    fun ω ↦ le_max_left _ _
  rw [integral_sub hΔn_int hJ_int] at hle; linarith

private lemma exists_uniform_bound_on_finset_Icc_loc {a b : ℝ} (S : Finset ℤ) {K : ℝ → ℤ → ℝ}
    (hK : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b)) :
    ∃ CK ≥ (0 : ℝ), ∀ y ∈ S, ∀ u ∈ Icc a b, |K u y| ≤ CK := by
  classical
  choose CKy hCKy using fun y (hy : y ∈ S) ↦
    isCompact_Icc.exists_bound_of_continuousOn (hK y hy)
  refine ⟨∑ y ∈ S.attach, max (CKy y.1 y.2) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun y hy u hu ↦ ((Real.norm_eq_abs _ ▸ hCKy y hy u hu).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun v : {v // v ∈ S} ↦ max (CKy v.1 v.2) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_attach S ⟨y, hy⟩))⟩

private lemma stopped_abs_le_of_latticeExitTime_loc {a b C_jump Ca : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C_jump) (S : Finset ℤ) {M z : ℝ → ℤ → Ω → ℝ} (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b)
    {y : ℤ} (hy : y ∈ S) {ω : Ω} (hCa : |M a y ω| ≤ Ca)
    (hM_cad : IsCadlag (fun u : Icc a b ↦ M u.1 y ω))
    (hz_cad : IsCadlag (fun u : Icc a b ↦ z u.1 y ω))
    (hjump_z : ∀ τ ∈ Ioc a b, ∀ mLeft zLeft : ℝ,
      Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 mLeft) →
      Tendsto (fun u ↦ z u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 zLeft) →
      |M τ y ω - mLeft| ≤ C_jump * |zLeft|) :
    |M (min t (DiscreteHeat.latticeExitTime a b S (k : ℝ)
      (fun τ y ω ↦ max |z τ y ω| |M τ y ω - M a y ω|) ω)) y ω| ≤
      Ca + (1 + C_jump) * (k : ℝ) := by
  let w : ℝ → ℤ → Ω → ℝ := fun τ y ω ↦ max |z τ y ω| |M τ y ω - M a y ω|
  let σ := DiscreteHeat.latticeExitTime a b S (k : ℝ) w ω
  have hσ_mem := DiscreteHeat.latticeExitTime_mem_Icc hab S (k : ℝ) w ω
  let τ : ℝ := min t σ
  have hτ_Icc : τ ∈ Icc a b := ⟨le_min ht.1 hσ_mem.1, (min_le_left _ _).trans ht.2⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  rcases eq_or_lt_of_le (min_le_right t σ) with _ | hτ_lt
  · rcases eq_or_lt_of_le hτ_Icc.1 with hτa | haτ
    · change |M τ y ω| ≤ _; rw [← hτa]; nlinarith
    · obtain ⟨mLeft, hmLeft⟩ :=
        DiscreteHeat.tendsto_subseq_Iio_leftLim ⟨haτ, hτ_Icc.2⟩ (f := fun u ↦ M u y ω) hM_cad
      obtain ⟨zLeft, hzLeft⟩ :=
        DiscreteHeat.tendsto_subseq_Iio_leftLim ⟨haτ, hτ_Icc.2⟩ (f := fun u ↦ z u y ω) hz_cad
      have h_w : ∀ u ∈ Iio τ ∩ Icc a b,
          |z u y ω| ≤ (k : ℝ) ∧ |M u y ω - M a y ω| ≤ (k : ℝ) := fun u hu ↦ by
        have hle := (le_abs_self _).trans (DiscreteHeat.abs_le_of_lt_latticeExitTime hu.2.1
          (hu.1.trans_le (min_le_right t σ)) hy (z := w) (K_lvl := (k : ℝ)))
        exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
      have hne := DiscreteHeat.nhdsWithin_Iio_inter_Icc_neBot ⟨haτ, hτ_Icc.2⟩
      have hm_bd : |mLeft - M a y ω| ≤ (k : ℝ) := le_of_tendsto (hmLeft.sub tendsto_const_nhds).abs
        (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (h_w u hu).2)
      have hz_bd : |zLeft| ≤ (k : ℝ) := le_of_tendsto hzLeft.abs
        (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (h_w u hu).1)
      have hjb := (hjump_z τ ⟨haτ, hτ_Icc.2⟩ mLeft zLeft hmLeft hzLeft).trans
        (mul_le_mul_of_nonneg_left hz_bd hC)
      have htri : |M τ y ω| ≤ |M τ y ω - mLeft| + |mLeft - M a y ω| + |M a y ω| := by
        calc |M τ y ω| = |(M τ y ω - mLeft) + (mLeft - M a y ω) + M a y ω| := by ring_nf
          _ ≤ |(M τ y ω - mLeft) + (mLeft - M a y ω)| + |M a y ω| := abs_add_le _ _
          _ ≤ (|M τ y ω - mLeft| + |mLeft - M a y ω|) + |M a y ω| :=
            add_le_add_left (abs_add_le _ _) _
      change |M τ y ω| ≤ _; linarith
  · have hle : |M τ y ω - M a y ω| ≤ (k : ℝ) := (le_max_right _ _).trans ((le_abs_self _).trans
      (DiscreteHeat.abs_le_of_lt_latticeExitTime hτ_Icc.1 hτ_lt hy (z := w) (K_lvl := (k : ℝ))))
    change |M τ y ω| ≤ _; nlinarith [abs_sub_abs_le_abs_sub (M τ y ω) (M a y ω)]

private lemma stopped_jump_le_loc {a b : ℝ} (S : Finset ℤ)
    (K : ℝ → ℤ → ℝ) {M : ℝ → ℤ → Ω → ℝ} {J : Ω → ℝ} (σ : Ω → ℝ)
    (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω) :
    ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mStopLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M (min u (σ ω)) y ω) (𝓝[Iio τ ∩ Icc a b] τ)
        (𝓝 (mStopLeft y))) →
      |∑ y ∈ S, K τ y * (M (min τ (σ ω)) y ω - mStopLeft y)| ≤ J ω := by
  filter_upwards [hJ_jump, hJ_nn] with ω hJω hJnn τ hτ mStopLeft hmStopLeft
  have hne := DiscreteHeat.nhdsWithin_Iio_inter_Icc_neBot hτ
  rcases lt_or_ge (σ ω) τ with hgt | hle
  · rw [Finset.sum_eq_zero fun y hy ↦ by
      have hev : (fun u ↦ M (min u (σ ω)) y ω) =ᶠ[𝓝[Iio τ ∩ Icc a b] τ]
          fun _ ↦ M (σ ω) y ω := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u (hu : σ ω < u)
        exact congrArg (fun v ↦ M v y ω) (min_eq_right hu.le)
      rw [min_eq_right hgt.le, tendsto_nhds_unique (hmStopLeft y hy)
        (tendsto_const_nhds.congr' hev.symm), sub_self, mul_zero], abs_zero]
    exact hJnn
  · rw [show ∑ y ∈ S, K τ y * (M (min τ (σ ω)) y ω - mStopLeft y) =
        ∑ y ∈ S, K τ y * (M τ y ω - mStopLeft y) from
      Finset.sum_congr rfl fun y _ ↦ by rw [min_eq_left hle]]
    exact hJω τ hτ mStopLeft fun y hy ↦ (hmStopLeft y hy).congr' (by
      filter_upwards [self_mem_nhdsWithin] with u ⟨hult, _⟩
      exact congrArg (fun v ↦ M v y ω) (min_eq_left (hult.le.trans hle)))

private lemma memLp_partialSups_loc {a b : ℝ} (hab : a ≤ b) {M : ℝ → ℤ → Ω → ℝ}
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ) (n : ℕ) {p : ℝ≥0∞}
    (hM_lp : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (M t y) p μ) :
    MemLp (fun ω ↦ partialSups
      (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|)
      (2 ^ n) ω) p μ := by
  rw [show (fun ω ↦ partialSups (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K
        (fun t y ↦ M t y ω') k|) (2 ^ n) ω) =
      (Finset.Iic (2 ^ n)).sup' Finset.nonempty_Iic
        (fun k ω ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ M t y ω) k|) by
    exact le_antisymm
      (partialSups_le _ _ _ fun k hk ω ↦ by
        rw [Finset.sup'_apply]
        exact Finset.le_sup'
          (f := fun k ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ M t y ω) k|)
          (Finset.mem_Iic.mpr hk))
      (Finset.sup'_le _ _ fun k hk ω ↦ le_partialSups_of_le
        (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|)
        (Finset.mem_Iic.mp hk) ω)]
  refine Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ MemLp g p μ)
    (fun _ hf _ hg ↦ hf.sup hg) fun k hk ↦ ?_
  rw [show (fun ω ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ M t y ω) k|) =
      fun ω ↦ ‖∑ j ∈ Finset.range k, ∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
        (M (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
          M (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖ by
    ext; rw [Real.norm_eq_abs, DiscreteHeat.dyadicKernelSum_def]]
  refine MemLp.norm (memLp_finsetSum _ fun j hj ↦ memLp_finsetSum S fun y hy ↦ MemLp.const_mul
    ((hM_lp _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt
        ((Finset.mem_range.mp hj).trans_le (Finset.mem_Iic.mp hk)))) y hy).sub
      (hM_lp _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
        ((Finset.mem_range.mp hj).trans_le (Finset.mem_Iic.mp hk)).le) y hy)) _)

private lemma intervalIntegrable_ite_le_loc {a b σ : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun u ↦ if u ≤ σ then f u else 0) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hf ⊢
  exact (hf.indicator (measurableSet_Iic (a := σ))).congr
    (.of_forall fun u ↦ by by_cases h : u ≤ σ <;> simp [h])

private lemma intervalIntegral_ite_le_eq_min_loc {a b σ t : ℝ} (hab : a ≤ b)
    (hσ : σ ∈ Icc a b) (ht : t ∈ Icc a b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ u in a..t, (if u ≤ σ then f u else 0) = ∫ u in a..min t σ, f u := by
  rcases le_or_gt t σ with hts | hst
  · rw [min_eq_left hts]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    exact .of_forall fun u hu ↦ ite_eq_left (hu.2.trans hts)
  · rw [min_eq_right hst.le]
    have h1 := intervalIntegrable_ite_le_loc hσ.1 (σ := σ) (hf.mono_set (by
      rw [uIcc_of_le hσ.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hσ.2))
    have h2 := intervalIntegrable_ite_le_loc hst.le (σ := σ) (hf.mono_set (by
      rw [uIcc_of_le hst.le, uIcc_of_le hab]; exact Icc_subset_Icc hσ.1 ht.2))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hi1 : ∫ u in a..σ, (if u ≤ σ then f u else 0) = ∫ u in a..σ, f u :=
      intervalIntegral.integral_congr_ae (by
        rw [uIoc_of_le hσ.1]; exact .of_forall fun u hu ↦ ite_eq_left hu.2)
    have hi2 : ∫ u in σ..t, (if u ≤ σ then f u else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hst.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ite_eq_right hu.1.not_ge
    rw [hi1, hi2, add_zero]

private lemma lintegral_stopped_timeDiag_rosenthal_le [IsFiniteMeasure μ]
    {a b C_jump Ca CK : ℝ} (hab : a ≤ b) (hCK0 : 0 ≤ CK) {ℱ : Filtration ℝ mΩ}
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → Ω → ℝ) (γ : ℝ → ℤ → ℤ → Ω → ℝ)
    (V W : ℝ → Ω → ℝ) (J : Ω → ℝ) (r : ℕ) (σ : Ω → ℝ) (k : ℕ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hCK : ∀ y ∈ S, ∀ u ∈ Icc a b, |K u y| ≤ CK)
    (hM_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hσ_mem : ∀ ω, σ ω ∈ Icc a b)
    (hσ_st : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ)))
    (hMK_abs_le : ∀ t ∈ Icc a b, ∀ y ∈ S, ∀ ω,
      |M (min t (σ ω)) y ω| ≤ Ca + (1 + C_jump) * (k : ℝ))
    (hMK_asm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (fun ω ↦ M (min t (σ ω)) y ω) μ)
    (hMK_lp : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (fun ω ↦ M (min t (σ ω)) y ω) (2 * 2 ^ r) μ)
    (hMK_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S,
      μ[fun ω ↦ M (min t (σ ω)) y ω | ℱ s] =ᵐ[μ] fun ω ↦ M (min s (σ ω)) y ω)
    (hMK_lp2 : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (fun ω ↦ M (min t (σ ω)) y ω) 2 μ)
    (h_stopped_br : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
      μ[fun ω ↦ M (min t (σ ω)) x ω * M (min t (σ ω)) y ω -
        ∫ u in a..min t (σ ω), γ u x y ω | ℱ s] =ᵐ[μ]
      fun ω ↦ M (min s (σ ω)) x ω * M (min s (σ ω)) y ω -
        ∫ u in a..min s (σ ω), γ u x y ω)
    (hγ_int : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, IntervalIntegrable (fun u ↦ γ u x y ω) volume a b)
    (hγ_stop_int : ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ S,
      Integrable (fun ω ↦ ∫ u in a..min t (σ ω), γ u x y ω) μ)
    (hV_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume a b)
    (hV_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ V u ω)
    (hV_jm : Measurable (fun p : Icc a b × Ω ↦ V p.1.1 p.2))
    (hV_int_r : Integrable (fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r)) μ)
    (hW_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ W u ω) volume a b)
    (hW_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ W u ω)
    (hW_jm : Measurable (fun p : Icc a b × Ω ↦ W p.1.1 p.2))
    (hW_int_r : Integrable (fun ω ↦ (∫ u in a..b, W u ω) ^ (2 ^ r)) μ)
    (hdom_diag : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b,
      ∑ x ∈ S, ∑ y ∈ S, K u x * K u y * γ u x y ω ≤ V u ω)
    (hγ_abs_le : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, ∑ x ∈ S, ∑ y ∈ S, |γ u x y ω| ≤ W u ω)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun ω ↦ J ω ^ (2 * 2 ^ r)) μ)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω)
    (hCa_nn : 0 ≤ Ca) (hC : 0 ≤ C_jump) :
    ∫⁻ ω, ENNReal.ofReal (|DiscreteHeat.pathwiseKernelIntegral a b S K K'
        (fun t y ↦ M (min t (σ ω)) y ω)| ^ (2 * 2 ^ r)) ∂μ ≤
      ENNReal.ofReal (DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        DiscreteHeat.discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ) := by
  let m : ℕ := 2 * 2 ^ r
  have hK_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b) := fun y hy u hu ↦
    (hK y hy u hu).continuousWithinAt
  have hσ_m : Measurable σ := measurable_stoppingTime_of_mem_Icc hσ_st
  let MK : ℝ → ℤ → Ω → ℝ := fun t y ω ↦ M (min t (σ ω)) y ω
  have hMK_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ MK t.1 y ω) := fun ω y hy ↦
    DiscreteHeat.isCadlag_stopped_Icc (f := fun u ↦ M u y ω) (hσ_mem ω) (hM_cad ω y hy)
  let Xn : ℕ → Ω → ℝ := fun n ω ↦
    DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK t y ω) (2 ^ n)
  have hXn_meas : ∀ n, AEStronglyMeasurable (Xn n) μ := fun n ↦ by
    rw [show Xn n = ∑ j ∈ Finset.range (2 ^ n), ∑ y ∈ S, fun ω ↦
        K (DiscreteHeat.dyadicGridPoint a b n j) y *
          (MK (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
            MK (DiscreteHeat.dyadicGridPoint a b n j) y ω) by
      ext; simp [Xn, DiscreteHeat.dyadicKernelSum_def]]
    exact Finset.aestronglyMeasurable_sum _ fun j hj ↦ Finset.aestronglyMeasurable_sum S
      fun y hy ↦ AEStronglyMeasurable.const_mul
        (((hMK_asm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) y hy).mono (ℱ.le _)).sub
          ((hMK_asm _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
            (Finset.mem_range.mp hj).le) y hy).mono (ℱ.le _))) _
  let Gk : ℝ := ∑ _y ∈ S, CK * (2 * (Ca + (1 + C_jump) * (k : ℝ)))
  have hGk_nn : 0 ≤ Gk := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hGk_dom : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
          (MK (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
            MK (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ≤ Gk :=
    fun n ↦ .of_forall fun ω ↦ by
      rw [← Real.coe_toNNReal Gk hGk_nn]
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j hj ↦ ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal Gk hGk_nn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
      rw [abs_mul]
      have hj' := Finset.mem_range.mp hj
      exact mul_le_mul (hCK y hy _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab hj'.le))
        ((abs_sub _ _).trans (by
          linarith [hMK_abs_le _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
            (Nat.succ_le_of_lt hj')) y hy ω,
            hMK_abs_le _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab hj'.le) y hy ω]))
        (abs_nonneg _) hCK0
  have hΔn_lim := eventually_integral_dyadicSup_pow_le_loc hab S K J (fun _ ↦ Gk) m hK_cont
    (.of_forall hMK_cad) hMK_asm hJ_meas hJ_nn hJ_int
    (stopped_jump_le_loc S K σ hJ_nn hJ_jump) (integrable_const _) hGk_dom
  have hfatou :
      ∫⁻ ω, ENNReal.ofReal (|DiscreteHeat.pathwiseKernelIntegral a b S K K'
          (fun t y ↦ MK t y ω)| ^ m) ∂μ ≤
        atTop.liminf fun n ↦ ∫⁻ ω, ENNReal.ofReal (|Xn n ω| ^ m) ∂μ :=
    (lintegral_mono_ae (.of_forall fun ω ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((DiscreteHeat.tendsto_dyadicKernelSum_pathwiseKernelIntegral hab S hK hK'
          (hMK_cad ω)).abs.pow m)).liminf_eq.ge)).trans
      (lintegral_liminf_le' fun n ↦
        (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
          ((continuous_abs.comp_aestronglyMeasurable (hXn_meas n)).pow m)).aemeasurable)
  have h_eps_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (|DiscreteHeat.pathwiseKernelIntegral a b S K K'
          (fun t y ↦ MK t y ω)| ^ m) ∂μ ≤
        ENNReal.ofReal (DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            ∫ ω, (∫ u in a..b, (V u ω + ε * W u ω)) ^ (2 ^ r) ∂μ +
          DiscreteHeat.discreteRosenthalConst r * ∫ ω, J ω ^ m ∂μ) := fun ε hε hε1 ↦ by
    let Vε : ℝ → Ω → ℝ := fun u ω ↦ V u ω + ε * W u ω
    let Vk : ℝ → Ω → ℝ := fun u ω ↦ if u ≤ σ ω then Vε u ω else 0
    have hVε_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ Vε u ω) volume a b := by
      filter_upwards [hV_int_path, hW_int_path] with ω hVω hWω
      exact hVω.add (hWω.const_mul ε)
    have hVk_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ Vk u ω) volume a b :=
      hVε_int_path.mono fun ω hVω ↦ intervalIntegrable_ite_le_loc hab hVω
    have hVε_nn : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ Vε u ω := by
      filter_upwards [hV_nn_path, hW_nn_path] with ω hVω hWω u hu
      exact add_nonneg (hVω u hu) (mul_nonneg hε.le (hWω u hu))
    have hVk_nn : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ Vk u ω := hVε_nn.mono fun ω hω u hu ↦ by
      dsimp only [Vk]; split_ifs
      · exact hω u hu
      · exact le_rfl
    have hVε_jm : Measurable (fun p : Icc a b × Ω ↦ Vε p.1.1 p.2) :=
      hV_jm.add (measurable_const.mul hW_jm)
    have hVk_step_meas : ∀ n : ℕ, ∀ j < 2 ^ n, AEStronglyMeasurable
        (fun ω ↦ ∫ u in DiscreteHeat.dyadicGridPoint a b n j..
          DiscreteHeat.dyadicGridPoint a b n (j + 1), Vk u ω) μ := fun n j hj ↦
      (measurable_intervalIntegral_ite_le hab
        (DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j))
        (DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le)
        (DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj))
        hVε_jm hσ_m).aestronglyMeasurable
    have hVε_sum_int : Integrable (fun ω ↦ (∫ u in a..b, Vε u ω) ^ (2 ^ r)) μ := by
      have hmeas_Vε : AEStronglyMeasurable (fun ω ↦ ∫ u in a..b, Vε u ω) μ := by
        have hm := measurable_intervalIntegral_ite_le hab hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
          hVε_jm (measurable_const (a := b))
        refine hm.aestronglyMeasurable.congr (.of_forall fun ω ↦ ?_)
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hab]
        exact .of_forall fun u hu ↦ ite_eq_left hu.2
      refine ((hV_int_r.add hW_int_r).const_mul ((2 : ℝ) ^ (2 ^ r))).mono
        (hmeas_Vε.pow (2 ^ r)) ?_
      filter_upwards [hV_int_path, hW_int_path, hV_nn_path, hW_nn_path] with
        ω hVω hWω hVnn hWnn
      have hIV_nn : 0 ≤ ∫ u in a..b, V u ω := intervalIntegral.integral_nonneg hab hVnn
      have hIW_nn : 0 ≤ ∫ u in a..b, W u ω := intervalIntegral.integral_nonneg hab hWnn
      have hVε_eq : ∫ u in a..b, Vε u ω = (∫ u in a..b, V u ω) + ε * ∫ u in a..b, W u ω := by
        dsimp only [Vε]
        rw [intervalIntegral.integral_add hVω (hWω.const_mul ε),
          intervalIntegral.integral_const_mul]
      have hle_sum : ∫ u in a..b, Vε u ω ≤
          2 * max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω) := by
        rw [hVε_eq]
        have h1 : (∫ u in a..b, V u ω) ≤ max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω) :=
          le_max_left _ _
        have h2 : ε * ∫ u in a..b, W u ω ≤ ∫ u in a..b, W u ω :=
          mul_le_of_le_one_left hIW_nn hε1
        linarith [le_max_right (∫ u in a..b, V u ω) (∫ u in a..b, W u ω)]
      have hVε_nn_i : 0 ≤ ∫ u in a..b, Vε u ω := by
        rw [hVε_eq]; exact add_nonneg hIV_nn (mul_nonneg hε.le hIW_nn)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (pow_nonneg hVε_nn_i _),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
          (add_nonneg (pow_nonneg hIV_nn _) (pow_nonneg hIW_nn _)))]
      calc (∫ u in a..b, Vε u ω) ^ (2 ^ r)
          ≤ (2 * max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω)) ^ (2 ^ r) :=
            pow_le_pow_left₀ hVε_nn_i hle_sum _
        _ = (2 : ℝ) ^ (2 ^ r) * (max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω)) ^ (2 ^ r) := by
            rw [mul_pow]
        _ ≤ (2 : ℝ) ^ (2 ^ r) *
              ((∫ u in a..b, V u ω) ^ (2 ^ r) + (∫ u in a..b, W u ω) ^ (2 ^ r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (∫ u in a..b, V u ω) (∫ u in a..b, W u ω) with hvw | hwv
            · rw [max_eq_right hvw]; exact le_add_of_nonneg_left (pow_nonneg hIV_nn _)
            · rw [max_eq_left hwv]; exact le_add_of_nonneg_right (pow_nonneg hIW_nn _)
    have hVk_ae_le : (fun ω ↦ (∫ u in a..b, Vk u ω) ^ (2 ^ r)) ≤ᵐ[μ]
        fun ω ↦ (∫ u in a..b, Vε u ω) ^ (2 ^ r) := by
      filter_upwards [hVε_int_path, hVε_nn, hVk_int_path, hVk_nn] with ω hVω hVnn hVkω hVknn
      refine pow_le_pow_left₀ (intervalIntegral.integral_nonneg hab hVknn)
        (intervalIntegral.integral_mono_on hab hVkω hVω fun u hu ↦ ?_) (2 ^ r)
      dsimp only [Vk]; split_ifs
      · exact le_rfl
      · exact hVnn u hu
    have hmeas_ab : AEStronglyMeasurable (fun ω ↦ ∫ u in a..b, Vk u ω) μ := by
      have h0 := hVk_step_meas 0 0 (by norm_num)
      rw [DiscreteHeat.dyadicGridPoint_zero, show (0 : ℕ) + 1 = 2 ^ 0 from rfl,
        DiscreteHeat.dyadicGridPoint_two_pow] at h0
      exact h0
    have hVk_sum_int : Integrable (fun ω ↦ (∫ u in a..b, Vk u ω) ^ (2 ^ r)) μ :=
      hVε_sum_int.mono (hmeas_ab.pow _) (by
        filter_upwards [hVk_ae_le, hVε_nn, hVk_nn] with ω hle hVnn hVknn
        rw [Real.norm_of_nonneg (pow_nonneg (intervalIntegral.integral_nonneg hab hVknn) _),
          Real.norm_of_nonneg (pow_nonneg (intervalIntegral.integral_nonneg hab hVnn) _)]
        exact hle)
    have hVk_int_ab : Integrable (fun ω ↦ ∫ u in a..b, Vk u ω) μ := by
      have hmem : MemLp (fun ω ↦ ∫ u in a..b, Vk u ω) (2 ^ r : ℕ) μ := by
        refine (integrable_norm_rpow_iff hmeas_ab (Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne')
          (ENNReal.natCast_ne_top _)).mp ?_
        rw [ENNReal.toReal_natCast]
        refine hVk_sum_int.congr (hVk_nn.mono fun ω hω ↦ ?_)
        change (∫ u in a..b, Vk u ω) ^ (2 ^ r) = ‖∫ u in a..b, Vk u ω‖ ^ ((2 ^ r : ℕ) : ℝ)
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab hω), Real.rpow_natCast]
      exact hmem.integrable (by exact_mod_cast Nat.one_le_pow r 2 (by norm_num))
    have h_uc : ∀ p ∈ S ×ˢ S, UniformContinuousOn (fun u ↦ K u p.1 * K u p.2) (Icc a b) :=
      fun p hp ↦ IsCompact.uniformContinuousOn_of_continuous isCompact_Icc
        ((hK_cont p.1 (Finset.mem_product.mp hp).1).mul
          (hK_cont p.2 (Finset.mem_product.mp hp).2))
    have h_delta : ∀ᶠ n in atTop, ∀ j < 2 ^ n,
        ∀ u ∈ Icc (DiscreteHeat.dyadicGridPoint a b n j)
          (DiscreteHeat.dyadicGridPoint a b n (j + 1)), ∀ x ∈ S, ∀ y ∈ S,
        |K (DiscreteHeat.dyadicGridPoint a b n j) x * K (DiscreteHeat.dyadicGridPoint a b n j) y -
          K u x * K u y| ≤ ε := by
      have h_pair : ∀ p ∈ S ×ˢ S, ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
          |u - v| < δ → |K u p.1 * K u p.2 - K v p.1 * K v p.2| ≤ ε := fun p hp ↦ by
        obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp (h_uc p hp) ε hε
        exact ⟨δ, hδ, fun u hu v hv huv ↦ (h u hu v hv (by simpa [Real.dist_eq] using huv)).le⟩
      choose δ hδ_pos hδ_bd using h_pair
      let δ₀ : ℝ := if hne : (S ×ˢ S).Nonempty then
        (S ×ˢ S).inf' hne (fun p ↦ if hp : p ∈ S ×ˢ S then δ p hp else 1) else 1
      have hδ₀_pos : 0 < δ₀ := by
        dsimp only [δ₀]; split_ifs with hne
        · rw [Finset.lt_inf'_iff]; intro p hp; simp only [hp, ↓reduceDIte]; exact hδ_pos p hp
        · exact zero_lt_one
      have hmesh : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      filter_upwards [(tendsto_order.1 hmesh).2 δ₀ hδ₀_pos] with n hn j hj u hu x hx y hy
      have hj_mem := DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le
      have hj1_mem := DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)
      have hu_ab : u ∈ Icc a b := Icc_subset_Icc hj_mem.1 hj1_mem.2 hu
      have hdist : |DiscreteHeat.dyadicGridPoint a b n j - u| < δ₀ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hu.1), neg_sub]
        refine (sub_le_sub_right hu.2 _).trans_lt ?_
        rw [DiscreteHeat.dyadicGridPoint_sub_prev a b n j]
        exact hn
      have hp : (x, y) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hx, hy⟩
      have hδ_le : δ₀ ≤ δ (x, y) hp := by
        dsimp only [δ₀]
        have hne : (S ×ˢ S).Nonempty := ⟨(x, y), hp⟩
        simp only [hne, ↓reduceDIte]
        have hle := Finset.inf'_le (f := fun p ↦ if hp' : p ∈ S ×ˢ S then δ p hp' else 1) hp
        simpa only [hp, ↓reduceDIte] using hle
      exact hδ_bd (x, y) hp _ hj_mem u hu_ab (hdist.trans_le hδ_le)
    let γk : ℝ → ℤ → ℤ → Ω → ℝ := fun u x y ω ↦ if u ≤ σ ω then γ u x y ω else 0
    have hbound_ev : ∀ᶠ n : ℕ in atTop,
        ∫⁻ ω, ENNReal.ofReal (|Xn n ω| ^ m) ∂μ ≤
          ENNReal.ofReal (DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
              ∫ ω, (∫ u in a..b, Vk u ω) ^ (2 ^ r) ∂μ +
            DiscreteHeat.discreteRosenthalConst r *
              ∫ ω, (((Finset.range (2 ^ n)).sup fun j ↦
                ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
                  (MK (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
                    MK (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ m ∂μ) := by
      filter_upwards [h_delta] with n hn
      have hVk_dom : ∀ j < 2 ^ n,
          μ[fun ω ↦ (∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
            (MK (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
              MK (DiscreteHeat.dyadicGridPoint a b n j) y ω)) ^ 2 |
            ℱ (DiscreteHeat.dyadicGridPoint a b n j)] ≤ᵐ[μ]
          μ[fun ω ↦ ∫ u in DiscreteHeat.dyadicGridPoint a b n j..
            DiscreteHeat.dyadicGridPoint a b n (j + 1), Vk u ω |
            ℱ (DiscreteHeat.dyadicGridPoint a b n j)] := fun j hj ↦ by
        let s := DiscreteHeat.dyadicGridPoint a b n j
        let t := DiscreteHeat.dyadicGridPoint a b n (j + 1)
        have hst := DiscreteHeat.monotone_dyadicGridPoint hab n (Nat.le_succ j)
        have hs := DiscreteHeat.dyadicGridPoint_mem_Icc hab hj.le
        have ht := DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)
        refine DiscreteHeat.condExp_sq_dyadic_increment_le_of_bracket
          (M := fun u y ω ↦ MK u y ω) (γ := γk) (V := Vk) S K hst hs ht
          (hMK_asm s hs) hMK_lp2 (hMK_mg s hs t ht hst)
          (fun x hx y hy ↦ (hγ_stop_int t ht x hx y hy).congr (hγ_int.mono fun ω hω ↦
            (intervalIntegral_ite_le_eq_min_loc hab (hσ_mem ω) ht (hω x hx y hy)).symm))
          (fun x hx y hy ↦ (hγ_stop_int s hs x hx y hy).congr (hγ_int.mono fun ω hω ↦
            (intervalIntegral_ite_le_eq_min_loc hab (hσ_mem ω) hs (hω x hx y hy)).symm))
          (hVk_int_path.mono fun ω hω ↦ hω.mono_set (by
            rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2))
          (hVk_int_ab.mono (hVk_step_meas n j hj) (by
            filter_upwards [hVk_int_path, hVk_nn] with ω hVω hVnnω
            rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hst fun u hu ↦
                  hVnnω u (Icc_subset_Icc hs.1 ht.2 hu)),
              Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab hVnnω)]
            exact intervalIntegral.integral_mono_interval hs.1 hst ht.2
              (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
                hVnnω u (Ioc_subset_Icc_self hu)) hVω))
          (hγ_int.mono fun ω hω x hx y hy ↦ intervalIntegrable_ite_le_loc hab (hω x hx y hy))
          (fun x hx y hy ↦ (condExp_congr_ae (hγ_int.mono fun ω hω ↦ by
            dsimp only [γk]
            rw [intervalIntegral_ite_le_eq_min_loc hab (hσ_mem ω) ht (hω x hx y hy)])).trans
            ((h_stopped_br s hs t ht hst x hx y hy).trans (hγ_int.mono fun ω hω ↦ by
              dsimp only [γk]
              rw [intervalIntegral_ite_le_eq_min_loc hab (hσ_mem ω) hs (hω x hx y hy)])))
          ?_
        filter_upwards [hγ_int, hdom_diag, hγ_abs_le] with ω hγω hdomω hγabsω u hu
        have hu_ab : u ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 hu
        dsimp only [γk, Vk]; split_ifs
        · calc ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω
              = (∑ x ∈ S, ∑ y ∈ S, K u x * K u y * γ u x y ω) +
                  ∑ x ∈ S, ∑ y ∈ S, (K s x * K s y - K u x * K u y) * γ u x y ω := by
                simp_rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
            _ ≤ V u ω + ∑ x ∈ S, ∑ y ∈ S, ε * |γ u x y ω| := by
                refine add_le_add (hdomω u hu_ab) (Finset.sum_le_sum fun x hx ↦
                  Finset.sum_le_sum fun y hy ↦ ?_)
                calc (K s x * K s y - K u x * K u y) * γ u x y ω
                    ≤ |(K s x * K s y - K u x * K u y) * γ u x y ω| := le_abs_self _
                  _ = |K s x * K s y - K u x * K u y| * |γ u x y ω| := abs_mul _ _
                  _ ≤ ε * |γ u x y ω| := mul_le_mul_of_nonneg_right
                      (hn j hj u hu x hx y hy) (abs_nonneg _)
            _ ≤ V u ω + ε * W u ω := by
                refine add_le_add le_rfl ?_
                simp_rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (hγabsω u hu_ab) hε.le
        · simp only [mul_zero, Finset.sum_const_zero, le_refl]
      have hros_n := DiscreteHeat.integral_partialSups_dyadicKernelSum_dyadic_pow_le
        hab S K Vk r n hMK_asm hMK_lp hMK_mg hVk_int_path hVk_nn (hVk_step_meas n) hVk_sum_int
        hVk_dom
      have hXn_le : ∀ ω, |Xn n ω| ^ m ≤ partialSups
          (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK t y ω') k|)
          (2 ^ n) ω ^ m := fun ω ↦ pow_le_pow_left₀ (abs_nonneg _)
        (le_partialSups_of_le
          (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK t y ω') k|)
          le_rfl ω) m
      have hsup_lp : MemLp (fun ω ↦ partialSups
          (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK t y ω') k|)
          (2 ^ n) ω) (m : ℝ≥0∞) μ :=
        memLp_partialSups_loc hab S K n fun t ht y hy ↦ by
          dsimp only [m]; push_cast; exact hMK_lp t ht y hy
      have hsup_nn : ∀ ω, 0 ≤ partialSups
          (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK t y ω') k|)
          (2 ^ n) ω := fun ω ↦ (abs_nonneg _).trans
        (le_partialSups_of_le
          (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK t y ω') k|)
          (Nat.zero_le _) ω)
      have hsup_int : Integrable (fun ω ↦ partialSups
          (fun k ω' ↦ |DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK t y ω') k|)
          (2 ^ n) ω ^ m) μ :=
        (hsup_lp.integrable_norm_pow (Nat.mul_ne_zero (by norm_num) (Nat.two_pow_pos r).ne')).congr
          (.of_forall fun ω ↦ congrArg (· ^ m) (Real.norm_of_nonneg (hsup_nn ω)))
      have hXn_int : Integrable (fun ω ↦ |Xn n ω| ^ m) μ :=
        hsup_int.mono ((continuous_abs.comp_aestronglyMeasurable (hXn_meas n)).pow m)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m),
              Real.norm_of_nonneg (pow_nonneg (hsup_nn ω) m)]
            exact hXn_le ω)
      rw [← ofReal_integral_eq_lintegral_ofReal hXn_int
        (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) m)]
      exact ENNReal.ofReal_le_ofReal ((integral_mono hXn_int hsup_int hXn_le).trans hros_n)
    have hVk_le_Vε : ∫ ω, (∫ u in a..b, Vk u ω) ^ (2 ^ r) ∂μ ≤
        ∫ ω, (∫ u in a..b, Vε u ω) ^ (2 ^ r) ∂μ :=
      integral_mono_ae hVk_sum_int hVε_sum_int hVk_ae_le
    refine hfatou.trans (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_)
    refine (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (Filter.limsup_le_of_le (by isBoundedDefault) ?_)
    filter_upwards [hbound_ev, hΔn_lim ((δ : ℝ) / DiscreteHeat.discreteRosenthalConst r)
      (div_pos hδ (DiscreteHeat.discreteRosenthalConst_pos r))] with n hbn hjn
    have hmul := mul_le_mul_of_nonneg_left hjn (DiscreteHeat.discreteRosenthalConst_pos r).le
    rw [mul_add, mul_div_cancel₀ _ (DiscreteHeat.discreteRosenthalConst_pos r).ne'] at hmul
    have hV_nn_int : 0 ≤ ∫ ω, (∫ u in a..b, Vε u ω) ^ (2 ^ r) ∂μ :=
      integral_nonneg_of_ae (hVε_nn.mono fun ω hω ↦
        pow_nonneg (intervalIntegral.integral_nonneg hab hω) _)
    have hJ_nn_int : 0 ≤ ∫ ω, J ω ^ m ∂μ :=
      integral_nonneg_of_ae (hJ_nn.mono fun ω hω ↦ pow_nonneg hω _)
    have hR_nn : 0 ≤ DiscreteHeat.discreteRosenthalConst r :=
      (DiscreteHeat.discreteRosenthalConst_pos r).le
    have hreal_le : DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, Vk u ω) ^ (2 ^ r) ∂μ +
        DiscreteHeat.discreteRosenthalConst r * ∫ ω, (((Finset.range (2 ^ n)).sup fun j ↦
          ‖∑ y ∈ S, K (DiscreteHeat.dyadicGridPoint a b n j) y *
            (MK (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
              MK (DiscreteHeat.dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ m ∂μ ≤
        DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, Vε u ω) ^ (2 ^ r) ∂μ +
        DiscreteHeat.discreteRosenthalConst r * ∫ ω, J ω ^ m ∂μ + (δ : ℝ) := by
      have h1 : DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            ∫ ω, (∫ u in a..b, Vk u ω) ^ (2 ^ r) ∂μ ≤
          DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            ∫ ω, (∫ u in a..b, Vε u ω) ^ (2 ^ r) ∂μ :=
        mul_le_mul_of_nonneg_left hVk_le_Vε (by positivity)
      linarith
    refine hbn.trans ((ENNReal.ofReal_le_ofReal hreal_le).trans
      (ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq (by dsimp only [m, Vε])) ?_)))
    rw [ENNReal.ofReal_coe_nnreal]
  have hmeas_V : AEStronglyMeasurable (fun ω ↦ ∫ u in a..b, V u ω) μ := by
    have hm := measurable_intervalIntegral_ite_le hab hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      hV_jm (measurable_const (a := b))
    refine hm.aestronglyMeasurable.congr (.of_forall fun ω ↦ ?_)
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]; exact .of_forall fun u hu ↦ ite_eq_left hu.2
  have hmeas_W : AEStronglyMeasurable (fun ω ↦ ∫ u in a..b, W u ω) μ := by
    have hm := measurable_intervalIntegral_ite_le hab hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      hW_jm (measurable_const (a := b))
    refine hm.aestronglyMeasurable.congr (.of_forall fun ω ↦ ?_)
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]; exact .of_forall fun u hu ↦ ite_eq_left hu.2
  have htend_int : Tendsto (fun k : ℕ ↦
        ∫ ω, (∫ u in a..b, (V u ω + ((k : ℝ) + 1)⁻¹ * W u ω)) ^ (2 ^ r) ∂μ)
      atTop (𝓝 (∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (2 : ℝ) ^ (2 ^ r) *
        ((∫ u in a..b, V u ω) ^ (2 ^ r) + (∫ u in a..b, W u ω) ^ (2 ^ r)))
      (fun k ↦ ((hmeas_V.add (hmeas_W.const_mul (((k : ℝ) + 1)⁻¹))).pow (2 ^ r)).congr (by
        filter_upwards [hV_int_path, hW_int_path] with ω hVω hWω
        simp only [Pi.pow_apply, Pi.add_apply]
        rw [intervalIntegral.integral_add hVω (hWω.const_mul _),
          intervalIntegral.integral_const_mul]))
      ((hV_int_r.add hW_int_r).const_mul ((2 : ℝ) ^ (2 ^ r)))
      (fun k ↦ by
        filter_upwards [hV_int_path, hW_int_path, hV_nn_path, hW_nn_path] with
          ω hVω hWω hVnn hWnn
        have hIV_nn : 0 ≤ ∫ u in a..b, V u ω := intervalIntegral.integral_nonneg hab hVnn
        have hIW_nn : 0 ≤ ∫ u in a..b, W u ω := intervalIntegral.integral_nonneg hab hWnn
        have h_eq : ∫ u in a..b, (V u ω + ((k : ℝ) + 1)⁻¹ * W u ω) =
            (∫ u in a..b, V u ω) + ((k : ℝ) + 1)⁻¹ * ∫ u in a..b, W u ω := by
          rw [intervalIntegral.integral_add hVω (hWω.const_mul _),
            intervalIntegral.integral_const_mul]
        have hk_nn : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        have hk_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hsum_nn : 0 ≤ ∫ u in a..b, (V u ω + ((k : ℝ) + 1)⁻¹ * W u ω) := by
          rw [h_eq]; exact add_nonneg hIV_nn (mul_nonneg hk_nn hIW_nn)
        rw [Real.norm_of_nonneg (pow_nonneg hsum_nn _)]
        have hle_sum : ∫ u in a..b, (V u ω + ((k : ℝ) + 1)⁻¹ * W u ω) ≤
            2 * max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω) := by
          rw [h_eq]
          have h1 : (∫ u in a..b, V u ω) ≤ max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω) :=
            le_max_left _ _
          have h2 : ((k : ℝ) + 1)⁻¹ * ∫ u in a..b, W u ω ≤ ∫ u in a..b, W u ω :=
            mul_le_of_le_one_left hIW_nn hk_le
          linarith [le_max_right (∫ u in a..b, V u ω) (∫ u in a..b, W u ω)]
        calc (∫ u in a..b, (V u ω + ((k : ℝ) + 1)⁻¹ * W u ω)) ^ (2 ^ r)
            ≤ (2 * max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω)) ^ (2 ^ r) :=
              pow_le_pow_left₀ hsum_nn hle_sum _
          _ = (2 : ℝ) ^ (2 ^ r) * (max (∫ u in a..b, V u ω) (∫ u in a..b, W u ω)) ^ (2 ^ r) := by
              rw [mul_pow]
          _ ≤ (2 : ℝ) ^ (2 ^ r) *
                ((∫ u in a..b, V u ω) ^ (2 ^ r) + (∫ u in a..b, W u ω) ^ (2 ^ r)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total (∫ u in a..b, V u ω) (∫ u in a..b, W u ω) with hvw | hwv
              · rw [max_eq_right hvw]; exact le_add_of_nonneg_left (pow_nonneg hIV_nn _)
              · rw [max_eq_left hwv]; exact le_add_of_nonneg_right (pow_nonneg hIW_nn _))
      (by
        filter_upwards [hV_int_path, hW_int_path] with ω hVω hWω
        have h_eq : ∀ k : ℕ, ∫ u in a..b, (V u ω + ((k : ℝ) + 1)⁻¹ * W u ω) =
            (∫ u in a..b, V u ω) + ((k : ℝ) + 1)⁻¹ * ∫ u in a..b, W u ω := fun k ↦ by
          rw [intervalIntegral.integral_add hVω (hWω.const_mul _),
            intervalIntegral.integral_const_mul]
        simp_rw [h_eq]
        have h_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h_base : Tendsto (fun k : ℕ ↦ (∫ u in a..b, V u ω) +
            ((k : ℝ) + 1)⁻¹ * ∫ u in a..b, W u ω) atTop (𝓝 (∫ u in a..b, V u ω)) := by
          simpa using tendsto_const_nhds.add (h_inv.mul tendsto_const_nhds)
        exact h_base.pow (2 ^ r))
  have htend_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      (DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, (V u ω + ((k : ℝ) + 1)⁻¹ * W u ω)) ^ (2 ^ r) ∂μ +
        DiscreteHeat.discreteRosenthalConst r * ∫ ω, J ω ^ m ∂μ))
      atTop (𝓝 (ENNReal.ofReal
        (DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
          DiscreteHeat.discreteRosenthalConst r * ∫ ω, J ω ^ m ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul htend_int).add tendsto_const_nhds)
  exact ge_of_tendsto htend_rhs (.of_forall fun k ↦
    h_eps_bound ((k : ℝ) + 1)⁻¹ (by positivity) (inv_le_one_of_one_le₀ (by linarith)))

/-- **Unstopped continuous-time càdlàg martingale Rosenthal inequality under time-diagonal
dominance** (`∑_{x,y ∈ S} K(u, x) K(u, y) γ(u, x, y) ≤ V(u)` and
`∑_{x,y ∈ S} |γ(u, x, y)| ≤ W(u)`): proves `L^{2·2^r}` integrability and the continuous-time
Rosenthal moment bound without requiring off-diagonal time dominance `K(s, x) K(s, y) γ(u, x, y)`.
-/
theorem integral_pathwiseKernelIntegral_rosenthal_of_timeDiag [IsFiniteMeasure μ]
    {a b C_jump : ℝ} (hab : a ≤ b) (hC : 0 ≤ C_jump) {ℱ : Filtration ℝ mΩ} [ℱ.IsRightContinuous]
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ) (M z : ℝ → ℤ → Ω → ℝ)
    (γ : ℝ → ℤ → ℤ → Ω → ℝ) (V W : ℝ → Ω → ℝ) (J : Ω → ℝ) (r : ℕ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hM_sm : ∀ t ∈ Icc a b, ∀ y ∈ S, StronglyMeasurable[ℱ t] (M t y))
    (hz_sm : ∀ t ∈ Icc a b, ∀ y ∈ S, Measurable[ℱ t] (z t y))
    (hM_lp2 : ∀ y ∈ S, MemLp (M b y) 2 μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S, μ[M t y | ℱ s] =ᵐ[μ] M s y)
    (hM_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hz_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ z t.1 y ω))
    (h_stopped_br : ∀ (σ : Ω → ℝ), (∀ ω, σ ω ∈ Icc a b) →
      IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ)) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
        μ[fun ω ↦ M (min t (σ ω)) x ω * M (min t (σ ω)) y ω -
          ∫ u in a..min t (σ ω), γ u x y ω | ℱ s] =ᵐ[μ]
        fun ω ↦ M (min s (σ ω)) x ω * M (min s (σ ω)) y ω -
          ∫ u in a..min s (σ ω), γ u x y ω)
    (hγ_int : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, IntervalIntegrable (fun u ↦ γ u x y ω) volume a b)
    (hV_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume a b)
    (hV_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ V u ω)
    (hV_jm : Measurable (fun p : Icc a b × Ω ↦ V p.1.1 p.2))
    (hV_int_r : Integrable (fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r)) μ)
    (hW_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ W u ω) volume a b)
    (hW_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ W u ω)
    (hW_jm : Measurable (fun p : Icc a b × Ω ↦ W p.1.1 p.2))
    (hW_int_r : Integrable (fun ω ↦ (∫ u in a..b, W u ω) ^ (2 ^ r)) μ)
    (hγ_stop_int : ∀ (σ : Ω → ℝ) (t : ℝ), (∀ ω, σ ω ∈ Icc a b) →
      IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ)) → t ∈ Icc a b →
      ∀ x ∈ S, ∀ y ∈ S, Integrable (fun ω ↦ ∫ u in a..min t (σ ω), γ u x y ω) μ)
    (hdom_diag : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b,
      ∑ x ∈ S, ∑ y ∈ S, K u x * K u y * γ u x y ω ≤ V u ω)
    (hγ_abs_le : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, ∑ x ∈ S, ∑ y ∈ S, |γ u x y ω| ≤ W u ω)
    (hjump_z : ∀ ω, ∀ y ∈ S, ∀ τ ∈ Ioc a b, ∀ mLeft zLeft : ℝ,
      Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 mLeft) →
      Tendsto (fun u ↦ z u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 zLeft) →
      |M τ y ω - mLeft| ≤ C_jump * |zLeft|)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun ω ↦ J ω ^ (2 * 2 ^ r)) μ)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω)
    (hMa_bdd : ∃ Ca ≥ (0 : ℝ), ∀ ω, ∀ y ∈ S, |M a y ω| ≤ Ca) :
    Integrable (fun ω ↦ |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r)) μ ∧
      ∫ ω, |DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r) ∂μ ≤
        DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        DiscreteHeat.discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ := by
  let w : ℝ → ℤ → Ω → ℝ := fun τ y ω ↦ max |z τ y ω| |M τ y ω - M a y ω|
  let σ : ℕ → Ω → ℝ := fun k ω ↦ DiscreteHeat.latticeExitTime a b S (k : ℝ) w ω
  let MK : ℕ → ℝ → ℤ → Ω → ℝ := fun k t y ω ↦ M (min t (σ k ω)) y ω
  have hσ_mem : ∀ k ω, σ k ω ∈ Icc a b :=
    fun k ω ↦ DiscreteHeat.latticeExitTime_mem_Icc hab S (k : ℝ) w ω
  have hw_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ w t.1 y ω) := fun ω y hy ↦
    ((hz_cad ω y hy).continuous_comp continuous_abs).continuous_comp₂
      (((hM_cad ω y hy).continuous_comp (continuous_id.sub continuous_const)).continuous_comp
        continuous_abs) (continuous_fst.max continuous_snd)
  have hσ_st : ∀ k, IsStoppingTime ℱ (fun ω ↦ (σ k ω : WithTop ℝ)) := fun k ↦
    DiscreteHeat.isStoppingTime_latticeExitTime hab S (k : ℝ)
      (fun t ht y hy ↦ (continuous_abs.measurable.comp (hz_sm t ht y hy)).max
        (continuous_abs.measurable.comp ((hM_sm t ht y hy).measurable.sub
          ((hM_sm a ⟨le_rfl, hab⟩ y hy).measurable.mono (ℱ.mono ht.1) le_rfl))))
      (fun ω y hy _ ht ↦ continuousWithinAt_Ioi_of_isCadlag_loc (hw_cad ω y hy) ht)
  obtain ⟨Ca, hCa_nn, hCa⟩ := hMa_bdd
  have hMK_abs_le : ∀ k, ∀ t ∈ Icc a b, ∀ y ∈ S, ∀ ω,
      |MK k t y ω| ≤ Ca + (1 + C_jump) * (k : ℝ) := fun k t ht y hy ω ↦
    stopped_abs_le_of_latticeExitTime_loc hab hC S k ht hy (hCa ω y hy)
      (hM_cad ω y hy) (hz_cad ω y hy) (hjump_z ω y hy)
  have hMK_stop : ∀ k, ∀ y ∈ S,
      (∀ t ∈ Icc a b, AEStronglyMeasurable[ℱ t] (MK k t y) μ) ∧
      (∀ t ∈ Icc a b, MemLp (MK k t y) (2 * 2 ^ r) μ) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[MK k t y | ℱ s] =ᵐ[μ] MK k s y) ∧
      (∀ t ∈ Icc a b, MemLp (MK k t y) 2 μ) := fun k y hy ↦ by
    obtain ⟨hasm, hlp2, hmg, _⟩ := DiscreteHeat.martingaleOn_stopped_of_rightContinuous_memLp
      hab one_le_two (fun t ht ↦ hM_sm t ht y hy) (hM_lp2 y hy)
      (fun s hs t ht hst ↦ hM_mg s hs t ht hst y hy)
      (.of_forall fun ω _ ht ↦ continuousWithinAt_Ici_of_isCadlag_loc (hM_cad ω y hy) ht)
      (hσ_mem k) (hσ_st k)
    exact ⟨hasm, fun t ht ↦ MemLp.of_bound ((hasm t ht).mono (ℱ.le t))
      (Ca + (1 + C_jump) * (k : ℝ))
      (.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hMK_abs_le k t ht y hy ω), hmg, hlp2⟩
  obtain ⟨CK, hCK0, hCK⟩ := exists_uniform_bound_on_finset_Icc_loc S
    fun y hy u hu ↦ (hK y hy u hu).continuousWithinAt
  have hMK_asm : ∀ k, AEStronglyMeasurable (fun ω ↦
      DiscreteHeat.pathwiseKernelIntegral a b S K K' (fun t y ↦ MK k t y ω)) μ := fun k ↦
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ by
      rw [show (fun ω ↦ DiscreteHeat.dyadicKernelSum a b n S K (fun t y ↦ MK k t y ω) (2 ^ n)) =
          ∑ j ∈ Finset.range (2 ^ n), ∑ y ∈ S, fun ω ↦
            K (DiscreteHeat.dyadicGridPoint a b n j) y *
              (MK k (DiscreteHeat.dyadicGridPoint a b n (j + 1)) y ω -
                MK k (DiscreteHeat.dyadicGridPoint a b n j) y ω) by
        ext; simp [DiscreteHeat.dyadicKernelSum_def]]
      exact Finset.aestronglyMeasurable_sum _ fun j hj ↦ Finset.aestronglyMeasurable_sum S
        fun y hy ↦ AEStronglyMeasurable.const_mul
          ((((hMK_stop k y hy).1 _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
              (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))).mono (ℱ.le _)).sub
            (((hMK_stop k y hy).1 _ (DiscreteHeat.dyadicGridPoint_mem_Icc hab
              (Finset.mem_range.mp hj).le)).mono (ℱ.le _))) _)
      (.of_forall fun ω ↦ DiscreteHeat.tendsto_dyadicKernelSum_pathwiseKernelIntegral hab S hK hK'
        fun y hy ↦ DiscreteHeat.isCadlag_stopped_Icc (f := fun u ↦ M u y ω) (hσ_mem k ω)
          (hM_cad ω y hy))
  refine DiscreteHeat.integral_pathwiseKernelIntegral_of_stopped_seq_rosenthal hab S K K' M MK V J r
    (.of_forall fun ω ↦ by
      obtain ⟨K₀, _, hK₀⟩ := DiscreteHeat.eventually_latticeExitTime_eq_right_of_isCadlag S
        (hw_cad ω)
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge K₀
      exact ⟨k₀, fun k hk t ht y _ ↦ by
        change M (min t (σ k ω)) y ω = M t y ω
        have hσ_eq : σ k ω = b := hK₀ (k : ℝ) (hk₀.trans (Nat.cast_le.mpr hk))
        rw [hσ_eq, min_eq_left ht.2]⟩)
    hMK_asm
    (fun k ↦ lintegral_stopped_timeDiag_rosenthal_le hab hCK0 S K K' M γ V W J r (σ k) k
      hK hK' hCK hM_cad (hσ_mem k) (hσ_st k) (hMK_abs_le k)
      (fun t ht y hy ↦ (hMK_stop k y hy).1 t ht) (fun t ht y hy ↦ (hMK_stop k y hy).2.1 t ht)
      (fun s hs t ht hst y hy ↦ (hMK_stop k y hy).2.2.1 s hs t ht hst)
      (fun t ht y hy ↦ (hMK_stop k y hy).2.2.2 t ht) (h_stopped_br (σ k) (hσ_mem k) (hσ_st k))
      hγ_int (fun t ht x hx y hy ↦ hγ_stop_int (σ k) t (hσ_mem k) (hσ_st k) ht x hx y hy)
      hV_int_path hV_nn_path hV_jm hV_int_r hW_int_path hW_nn_path hW_jm hW_int_r
      hdom_diag hγ_abs_le hJ_meas hJ_nn hJ_int hJ_jump hCa_nn hC)
    (hV_nn_path.mono fun ω hVnn ↦ pow_nonneg (intervalIntegral.integral_nonneg hab hVnn) _)
    (hJ_nn.mono fun ω hJnn ↦ pow_nonneg hJnn _)

end RosenthalTimeDiag

/-- `microscopicBracketMartingale` vanishes at initial microscopic time $\tau = 0$. -/
@[simp] lemma microscopicBracketMartingale_zero_time {Ω : Type*} (α lam : ℝ) (N : ℕ)
    (Z D : ℝ → ℤ → Ω → ℝ) (E : ℝ → ℤ → ℤ → Ω → ℝ) (x y : ℤ) (om : Ω) :
    microscopicBracketMartingale α lam N Z D E x y 0 om = 0 := by
  simp [microscopicBracketMartingale_def, microscopicHeatMartingale_def]

end ProbabilityTheory.MicroscopicLimit
