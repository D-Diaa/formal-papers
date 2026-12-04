module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.GalerkinCompactness

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Space-Time Limit Construction and Strong $L^2_{\mathrm{loc}}$ Compactness

This module completes the compactness pipeline for the three-dimensional Navier–Stokes Galerkin
approximations:

1. **Jointly measurable space-time limit** (`exists_joint_measurable_series_limit`): assembles the
   uniformly convergent Galerkin modes `c_lim k t` into a jointly measurable velocity field
   `u : Spacetime3 → Vec3` whose time slices `u (·, t)` agree a.e. with the orthonormal $L^2$
   series at **every** $t \in [0, T]$ and satisfy $u(\cdot, 0) = u_0$ a.e.
2. **Strong $L^2_{\mathrm{loc}}$ convergence via spatial mollification**
   (`tendsto_l2_ball_of_mollifier`): combines `exists_mollifier_l2_error_bound`, uniform
   weak $L^2(\mathbb{R}^3)$ slice convergence, and dominated convergence on $B_R \times (0, T)$ to
   show $\iint_{B_R \times (0, T)} \|u_{\varphi(r)} - u\|^2 \to 0$ for every $R > 0$.
3. **Full Galerkin limit theorem** (`exists_galerkin_limit`): packages the diagonal subsequence
   `φ`, velocity limit `u`, and weak gradient limit `G` for `LerayExistence`.

## Main declarations

* `IncompressibleNavierStokes.exists_galerkin_limit`
-/

@[expose] public section

open MeasureTheory Set Filter Topology EuclideanSpace
open scoped ContDiff RealInnerProductSpace Gradient ENNReal Pointwise

namespace IncompressibleNavierStokes

/-! ### 1. Jointly measurable space-time series limit -/

/-- Pointwise inner product of two $L^2$-integrable `Vec3`-valued functions is integrable. -/
theorem integrable_inner_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec3} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫) μ :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr <| by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]

/-- Assemble continuous bounded modes `c_lim k t` into a jointly measurable velocity field
`u : Spacetime3 → Vec3` whose spatial slices equal the orthonormal $L^2$ series at every
`t ∈ [0, T]` and satisfy `u (·, 0) =ᵐ[volume] u₀`. -/
private lemma exists_joint_measurable_series_limit {T : ℝ} (hT : 0 < T) {u₀ : Vec3 → Vec3}
    (hu₀_lp : MemLp u₀ 2 volume) (hu₀_div : IsDistributionalDivFreeOn Set.univ u₀)
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    (he_comp : ∀ u : Vec3 → Vec3, MemLp u 2 volume → IsDistributionalDivFreeOn Set.univ u →
      (∀ k, ∫ x, ⟪u x, e k x⟫ = 0) → u =ᵐ[volume] 0)
    {c_lim : ℕ → ℝ → ℝ}
    (hc_cont : ∀ k, ContinuousOn (c_lim k) (Set.Icc 0 T))
    (hc_init : ∀ k, c_lim k 0 = ∫ x, ⟪u₀ x, e k x⟫)
    (hc_bdd : ∀ t ∈ Set.Icc 0 T, ∀ N,
      ∑ k ∈ Finset.range N, c_lim k t ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2) :
    let eLp : ℕ → Lp Vec3 2 volume := fun k ↦
      ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1).toLp (e k)
    ∃ (u : Spacetime3 → Vec3) (u_slice : ℝ → Lp Vec3 2 volume),
      AEStronglyMeasurable u (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)) ∧
      MemLp u 2 (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] u_slice t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖u_slice t‖ ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k, ⟪u_slice t, eLp k⟫ = c_lim k t) ∧
      (∀ t ∈ Set.Icc 0 T,
        u_slice t ∈ (Submodule.span ℝ (Set.range eLp)).topologicalClosure) ∧
      ((fun x ↦ u (x, 0)) =ᵐ[volume] u₀) := by
  intro eLp
  classical
  let E₀ : ℝ := ∫ x, ‖u₀ x‖ ^ 2
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let μQ : Measure Spacetime3 := volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)
  have hμQ_prod : μQ = volume.prod (volume.restrict (Set.Ioo 0 T)) := by
    have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
    dsimp only [μQ]
    rw [hvol, ← Measure.prod_restrict, Measure.restrict_univ]
  have he_lp : ∀ k, MemLp (e k) 2 volume := fun k ↦
    (he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1
  -- Step 1: Time-slice `L²(ℝ³)` limit at every `t ∈ [0, T]`.
  have hslice_ex : ∀ t : ℝ, ∃ v : Lp Vec3 2 volume,
      t ∈ Set.Icc 0 T →
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c_lim k t • eLp k) atTop (𝓝 v) ∧
        ‖v‖ ^ 2 ≤ E₀ ∧ (∀ k, ⟪v, eLp k⟫ = c_lim k t) ∧
        v ∈ (Submodule.span ℝ (Set.range eLp)).topologicalClosure := fun t ↦ by
    by_cases ht : t ∈ Set.Icc 0 T
    · obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_l2_series_limit he_prop he_orth (hc_bdd t ht)
      exact ⟨v, fun _ ↦ ⟨hv1, hv2, hv3, hv4⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose u_slice hu_slice using hslice_ex
  -- Step 2: Joint space-time `L²(ℝ³ × (0, T))` limit of partial sums.
  let c0 : ℕ → ℝ → ℝ := fun k ↦ (Set.Icc 0 T).indicator (c_lim k)
  have hc0_meas : ∀ k, Measurable (c0 k) := fun k ↦ by
    intro s hs
    have hpre : c0 k ⁻¹' s =
        (Subtype.val '' (((Set.Icc 0 T).domRestrict (c_lim k)) ⁻¹' s)) ∪
          (if (0 : ℝ) ∈ s then (Set.Icc 0 T)ᶜ else ∅) := by
      ext t
      by_cases ht : t ∈ Set.Icc 0 T
      · simp only [Set.mem_preimage, c0, Set.indicator_of_mem ht, Set.mem_union, Set.mem_image,
          Set.domRestrict]
        constructor
        · intro h; exact Or.inl ⟨⟨t, ht⟩, h, rfl⟩
        · rintro (⟨⟨_, _⟩, h, rfl⟩ | h2)
          · exact h
          · by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0, ht] at h2
      · simp only [Set.mem_preimage, c0, Set.indicator_of_notMem ht, Set.mem_union, Set.mem_image,
          Set.domRestrict]
        constructor
        · intro h0; exact Or.inr (by simp [h0, ht])
        · rintro (⟨⟨x, hx⟩, _, rfl⟩ | h2)
          · exact (ht hx).elim
          · by_cases h0 : (0 : ℝ) ∈ s
            · exact h0
            · simp [h0] at h2
    rw [hpre]
    have h1 : MeasurableSet
        (Subtype.val '' (((Set.Icc 0 T).domRestrict (c_lim k)) ⁻¹' s)) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
        ((continuousOn_iff_continuous_domRestrict.mp (hc_cont k)).measurable hs)
    refine h1.union ?_
    split_ifs <;> simp [measurableSet_Icc]
  let term : ℕ → Spacetime3 → Vec3 := fun k z ↦ c0 k z.2 • e k z.1
  have hterm_meas : ∀ k, Measurable (term k) := fun k ↦
    ((hc0_meas k).comp measurable_snd).smul
      ((he_prop k).1.continuous.measurable.comp measurable_fst)
  have hterm_lp : ∀ k, MemLp (term k) 2 μQ := fun k ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hterm_meas k).aestronglyMeasurable).mpr ?_
    rw [hμQ_prod]
    have h1 : Integrable (fun x : Vec3 ↦ ‖e k x‖ ^ 2) volume :=
      (he_lp k).norm.integrable_sq
    have h2 : Integrable (fun t : ℝ ↦ c0 k t ^ 2) (volume.restrict (Set.Ioo 0 T)) := by
      have hcont_sq : ContinuousOn (fun t ↦ c_lim k t ^ 2) (Set.Icc 0 T) := (hc_cont k).pow 2
      refine (hcont_sq.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_
        measurableSet_Ioo
      intro t ht
      simp [c0, Ioo_subset_Icc_self ht]
    have hprod := h1.mul_prod h2
    refine hprod.congr (.of_forall fun z ↦ ?_)
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  let termLp : ℕ → Lp Vec3 2 μQ := fun k ↦ (hterm_lp k).toLp (term k)
  have htermLp_orth : ∀ i j,
      ⟪termLp i, termLp j⟫ =
        if i = j then ∫ t in Set.Ioo 0 T, c_lim i t ^ 2 else 0 := by
    intro i j
    rw [L2.inner_def]
    have hcongr : ∫ z, ⟪termLp i z, termLp j z⟫ ∂μQ =
        ∫ z, (c0 i z.2 * c0 j z.2) * ⟪e i z.1, e j z.1⟫ ∂μQ := by
      refine integral_congr_ae ?_
      filter_upwards [(hterm_lp i).coeFn_toLp, (hterm_lp j).coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2]
      dsimp only [term]
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    rw [hcongr, hμQ_prod]
    have hprod_eq : ∫ z, (c0 i z.2 * c0 j z.2) * ⟪e i z.1, e j z.1⟫
          ∂(volume.prod (volume.restrict (Set.Ioo 0 T))) =
        (∫ x, ⟪e i x, e j x⟫) * ∫ t in Set.Ioo 0 T, c0 i t * c0 j t := by
      have hcomm : (fun z : Spacetime3 ↦ (c0 i z.2 * c0 j z.2) * ⟪e i z.1, e j z.1⟫) =
          fun z ↦ ⟪e i z.1, e j z.1⟫ * (c0 i z.2 * c0 j z.2) := by
        ext z; ring
      rw [hcomm]
      exact integral_prod_mul (fun x ↦ ⟪e i x, e j x⟫) (fun t ↦ c0 i t * c0 j t)
    rw [hprod_eq, he_orth i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [c0, Ioo_subset_Icc_self ht, sq]
    · simp only [hij, ↓reduceIte, zero_mul]
  let S_joint : ℕ → Lp Vec3 2 μQ := fun N ↦ ∑ k ∈ Finset.range N, termLp k
  let a_int : ℕ → ℝ := fun k ↦ ∫ t in Set.Ioo 0 T, c_lim k t ^ 2
  have ha_int_nn : ∀ k, 0 ≤ a_int k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have ha_int_sum_bdd : ∀ N, ∑ k ∈ Finset.range N, a_int k ≤ T * E₀ := fun N ↦ by
    have hint_k : ∀ k, IntegrableOn (fun t ↦ c_lim k t ^ 2) (Set.Ioo 0 T) volume := fun k ↦
      ((hc_cont k).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsum_eq : ∑ k ∈ Finset.range N, a_int k =
        ∫ t in Set.Ioo 0 T, ∑ k ∈ Finset.range N, c_lim k t ^ 2 :=
      (integral_finsetSum (Finset.range N) fun k _ ↦ hint_k k).symm
    rw [hsum_eq]
    calc ∫ t in Set.Ioo 0 T, ∑ k ∈ Finset.range N, c_lim k t ^ 2
        ≤ ∫ _ in Set.Ioo 0 T, E₀ :=
          setIntegral_mono_on (integrable_finsetSum _ fun k _ ↦ hint_k k)
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
            fun t ht ↦ hc_bdd t (Ioo_subset_Icc_self ht) N
      _ = T * E₀ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le, sub_zero]
  have hS_joint_diff : ∀ {N M : ℕ}, N ≤ M →
      ‖S_joint M - S_joint N‖ ^ 2 =
        (∑ k ∈ Finset.range M, a_int k) - ∑ k ∈ Finset.range N, a_int k := by
    intro N M hNM
    have hsub : S_joint M - S_joint N = ∑ k ∈ Finset.Ico N M, termLp k := by
      dsimp only [S_joint]
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hsub, ← real_inner_self_eq_norm_sq, sum_inner]
    have hsum_ico : ∑ k ∈ Finset.Ico N M, ⟪termLp k, ∑ j ∈ Finset.Ico N M, termLp j⟫ =
        ∑ k ∈ Finset.Ico N M, a_int k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · simp only [htermLp_orth k k, ↓reduceIte, a_int]
      · intro j _ hjk
        simp only [htermLp_orth k j, Ne.symm hjk, ↓reduceIte]
      · intro hnot; exact absurd hk hnot
    rw [hsum_ico, ← Finset.sum_range_add_sum_Ico a_int hNM, add_sub_cancel_left]
  have hmono : Monotone (fun N ↦ ∑ k ∈ Finset.range N, a_int k) :=
    fun M N hMN ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
      fun k _ _ ↦ ha_int_nn k
  obtain ⟨L_int, hL_int⟩ :
      ∃ L, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a_int k) atTop (𝓝 L) :=
    ⟨⨆ N, ∑ k ∈ Finset.range N, a_int k,
      tendsto_atTop_ciSup hmono ⟨T * E₀, by rintro _ ⟨N, rfl⟩; exact ha_int_sum_bdd N⟩⟩
  have hS_joint_cauchy : CauchySeq S_joint := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hL_int.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖S_joint m - S_joint n‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev, hS_joint_diff hmn]
        have := hN₀ n hn m hm; rw [Real.dist_eq] at this
        exact (le_abs_self _).trans_lt this
      · rw [hS_joint_diff hnm]
        have := hN₀ m hm n hn; rw [Real.dist_eq] at this
        exact (le_abs_self _).trans_lt this
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at this
  obtain ⟨u_joint, hu_joint⟩ := cauchySeq_tendsto_of_complete hS_joint_cauchy
  -- Step 3: Compare a measurable representative `u_rep` of `u_joint` with `u_slice t` for a.e. `t`.
  let u_rep : Spacetime3 → Vec3 :=
    (Lp.aestronglyMeasurable u_joint).mk (u_joint : Spacetime3 → Vec3)
  have hu_rep_meas : Measurable u_rep :=
    (Lp.aestronglyMeasurable u_joint).stronglyMeasurable_mk.measurable
  have hu_rep_ae : (u_joint : Spacetime3 → Vec3) =ᵐ[μQ] u_rep :=
    (Lp.aestronglyMeasurable u_joint).ae_eq_mk
  let S_fun : ℕ → Spacetime3 → Vec3 := fun N z ↦ ∑ k ∈ Finset.range N, term k z
  have hS_fun_meas : ∀ N, Measurable (S_fun N) := fun N ↦
    Finset.measurable_sum _ fun k _ ↦ hterm_meas k
  have hS_fun_ae : ∀ N, (S_joint N : Spacetime3 → Vec3) =ᵐ[μQ] S_fun N := fun N ↦ by
    have h1 := lp_coeFn_finsetSum (Finset.range N) termLp
    have h2 : ∀ᵐ z ∂μQ, ∀ k ∈ Finset.range N, (termLp k : Spacetime3 → Vec3) z = term k z :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ (hterm_lp k).coeFn_toLp
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1]
    exact Finset.sum_congr rfl fun k hk ↦ hz2 k hk
  -- Extract a fast-converging subsequence `ψ` with `‖S_joint (ψ j) - u_joint‖ < (1 / 2) ^ j`.
  have hfast : ∀ j : ℕ, ∃ N : ℕ, j ≤ N ∧ ‖S_joint N - u_joint‖ < (1 / 2 : ℝ) ^ j := fun j ↦ by
    have h1 := Metric.tendsto_atTop.mp hu_joint ((1 / 2 : ℝ) ^ j) (by positivity)
    obtain ⟨M, hM⟩ := h1
    refine ⟨max j M, le_max_left _ _, ?_⟩
    simpa [dist_eq_norm] using hM (max j M) (le_max_right _ _)
  choose ψ hψ_ge hψ_norm using hfast
  have hψ_top : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono hψ_ge tendsto_id
  -- By Tonelli, `∑' j, ∫⁻ x, ENNReal.ofReal (‖S_fun (ψ j) (x, t) - u_rep (x, t)‖ ^ 2) < ⊤` a.e.
  let g : ℕ → Spacetime3 → ℝ≥0∞ := fun j z ↦
    ENNReal.ofReal (‖S_fun (ψ j) z - u_rep z‖ ^ 2)
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    ENNReal.measurable_ofReal.comp ((((hS_fun_meas (ψ j)).sub hu_rep_meas).norm).pow_const 2)
  have hg_lint : ∀ j, ∫⁻ z, g j z ∂μQ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := fun j ↦ by
    have hdiff_ae : ((S_joint (ψ j) - u_joint : Lp Vec3 2 μQ) : Spacetime3 → Vec3) =ᵐ[μQ]
        fun z ↦ S_fun (ψ j) z - u_rep z := by
      filter_upwards [Lp.coeFn_sub (S_joint (ψ j)) u_joint, hS_fun_ae (ψ j), hu_rep_ae]
        with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hint_sq : Integrable (fun z ↦ ‖S_fun (ψ j) z - u_rep z‖ ^ 2) μQ := by
      refine ((Lp.memLp (S_joint (ψ j) - u_joint)).norm.integrable_sq).congr ?_
      filter_upwards [hdiff_ae] with z hz; rw [hz]
    have hboch : ∫ z, ‖S_fun (ψ j) z - u_rep z‖ ^ 2 ∂μQ = ‖S_joint (ψ j) - u_joint‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with z hz; rw [hz]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _), hboch]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ‖S_joint (ψ j) - u_joint‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hψ_norm j).le 2
    have hpow : ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  have htsum_lt :
      ∫⁻ t in Set.Ioo 0 T, ∑' j, ∫⁻ x, g j (x, t) < ⊤ := by
    have h1 : (∫⁻ t in Set.Ioo 0 T, ∑' j, ∫⁻ x, g j (x, t)) =
        ∑' j, ∫⁻ z, g j z ∂μQ := by
      rw [lintegral_tsum fun j ↦ ((hg_meas j).lintegral_prod_left).aemeasurable]
      refine tsum_congr fun j ↦ ?_
      rw [hμQ_prod, lintegral_prod_symm (g j) (hg_meas j).aemeasurable]
    rw [h1]
    have hgeom : Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ∑' j, ∫⁻ z, g j z ∂μQ
        ≤ ∑' j, ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := tsum_le_tsum hg_lint
      _ = ENNReal.ofReal (∑' j, (1 / 4 : ℝ) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hgood_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (∑' j, ∫⁻ x, g j (x, t)) < ⊤ :=
    ae_lt_top (Measurable.tsum fun j ↦ (hg_meas j).lintegral_prod_left) htsum_lt.ne
  -- Step 4: On `Good`, `u_rep (·, t) =ᵐ[volume] u_slice t`.
  let Good : Set ℝ := {t ∈ Set.Ioo 0 T | (∑' j, ∫⁻ x, g j (x, t)) < ⊤}
  have hgood_eq : ∀ t ∈ Good, (fun x ↦ u_rep (x, t)) =ᵐ[volume] u_slice t := by
    intro t ht
    have htIcc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht.1
    have ht_spec := hu_slice t htIcc
    let a : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ x, g j (x, t)
    have ha_tend : Tendsto a atTop (𝓝 0) := by
      have ha_fin : ∀ j, a j ≠ ⊤ := fun j ↦
        ((le_tsum a j).trans_lt ht.2).ne
      have hsum_real : Summable (fun j ↦ (a j).toReal) :=
        ENNReal.summable_toReal ht.2.ne
      have h0 : Tendsto (fun j ↦ ENNReal.ofReal (a j).toReal) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.tendsto 0 |>.comp hsum_real.tendsto_atTop_zero
      rw [ENNReal.ofReal_zero] at h0
      exact h0.congr fun j ↦ ENNReal.ofReal_toReal (ha_fin j)
    let b : ℕ → ℝ≥0∞ := fun j ↦
      ∫⁻ x, ENNReal.ofReal (‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2)
    have hb_tend : Tendsto b atTop (𝓝 0) := by
      let S_sl : ℕ → Lp Vec3 2 volume := fun N ↦ ∑ k ∈ Finset.range N, c_lim k t • eLp k
      have hS_sl_ae : ∀ N, (S_sl N : Vec3 → Vec3) =ᵐ[volume] fun x ↦ S_fun N (x, t) := fun N ↦ by
        have h1 := lp_coeFn_finsetSum (Finset.range N) (fun k ↦ c_lim k t • eLp k)
        have h2 : ∀ k, ((c_lim k t • eLp k : Lp Vec3 2 volume) : Vec3 → Vec3) =ᵐ[volume]
            fun x ↦ c_lim k t • e k x := fun k ↦ by
          filter_upwards [Lp.coeFn_smul (c_lim k t) (eLp k), (he_lp k).coeFn_toLp] with x h1 h2
          rw [h1, Pi.smul_apply, h2]
        have h3 : ∀ᵐ x ∂volume, ∀ k ∈ Finset.range N,
            ((c_lim k t • eLp k : Lp Vec3 2 volume) : Vec3 → Vec3) x = c_lim k t • e k x :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h2 k
        filter_upwards [h1, h3] with x hx1 hx3
        rw [hx1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hx3 k hk]
        simp [term, c0, htIcc]
      have hb_eq : ∀ j, b j = ENNReal.ofReal (‖S_sl (ψ j) - u_slice t‖ ^ 2) := fun j ↦ by
        have hdiff_ae : ((S_sl (ψ j) - u_slice t : Lp Vec3 2 volume) : Vec3 → Vec3) =ᵐ[volume]
            fun x ↦ S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x := by
          filter_upwards [Lp.coeFn_sub (S_sl (ψ j)) (u_slice t), hS_sl_ae (ψ j)] with x h1 h2
          rw [h1, Pi.sub_apply, h2]
        have hint_sq : Integrable
            (fun x ↦ ‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2) volume := by
          refine ((Lp.memLp (S_sl (ψ j) - u_slice t)).norm.integrable_sq).congr ?_
          filter_upwards [hdiff_ae] with x hx; rw [hx]
        have hboch : ∫ x, ‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2 =
            ‖S_sl (ψ j) - u_slice t‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          simp_rw [real_inner_self_eq_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [hdiff_ae] with x hx; rw [hx]
        dsimp only [b]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _), hboch]
      have hb_eq' : b = fun j ↦ ENNReal.ofReal (‖S_sl (ψ j) - u_slice t‖ ^ 2) := funext hb_eq
      rw [hb_eq']
      have hnorm0 : Tendsto (fun j ↦ ‖S_sl (ψ j) - u_slice t‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ S_sl (ψ j) - u_slice t) atTop (𝓝 (u_slice t - u_slice t)) :=
          (ht_spec.1.comp hψ_top).sub tendsto_const_nhds
        rw [sub_self] at h1
        simpa using h1.norm.pow 2
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm0
      rwa [ENNReal.ofReal_zero] at h
    have hlint_le : ∀ j,
        ∫⁻ x, ENNReal.ofReal (‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2) ≤
          2 * a j + 2 * b j := fun j ↦ by
      have hpt : ∀ x, ENNReal.ofReal (‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2) ≤
          2 * g j (x, t) +
            2 * ENNReal.ofReal (‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2) := by
        intro x
        have htri : ‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2 ≤
            2 * ‖S_fun (ψ j) (x, t) - u_rep (x, t)‖ ^ 2 +
              2 * ‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2 := by
          have h1 : ‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ≤
              ‖S_fun (ψ j) (x, t) - u_rep (x, t)‖ +
                ‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ := by
            have := norm_sub_le (S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x)
              (S_fun (ψ j) (x, t) - u_rep (x, t))
            rw [sub_sub_sub_cancel_left] at this
            linarith
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖S_fun (ψ j) (x, t) - u_rep (x, t)‖ -
            ‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖)]
        calc ENNReal.ofReal (‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2)
            ≤ ENNReal.ofReal (2 * ‖S_fun (ψ j) (x, t) - u_rep (x, t)‖ ^ 2 +
                2 * ‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal htri
          _ = 2 * g j (x, t) +
                2 * ENNReal.ofReal (‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
              simp [g]
      calc ∫⁻ x, ENNReal.ofReal (‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2)
          ≤ ∫⁻ x, (2 * g j (x, t) +
              2 * ENNReal.ofReal (‖S_fun (ψ j) (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2)) :=
            lintegral_mono hpt
        _ = 2 * a j + 2 * b j := by
            have hm1 : Measurable (fun x : Vec3 ↦ g j (x, t)) :=
              (hg_meas j).comp measurable_prodMk_right
            rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul 2 hm1,
              lintegral_const_mul' 2 _ (by simp)]
    have hzero : ∫⁻ x, ENNReal.ofReal (‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2) = 0 := by
      have hlim : Tendsto (fun j ↦ 2 * a j + 2 * b j) atTop (𝓝 0) := by
        simpa using (ENNReal.Tendsto.const_mul ha_tend (Or.inr (by simp))).add
          (ENNReal.Tendsto.const_mul hb_tend (Or.inr (by simp)))
      exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hlint_le)) bot_le
    have hmeas_diff : AEMeasurable
        (fun x ↦ ENNReal.ofReal (‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hu_rep_meas.comp measurable_prodMk_right).aemeasurable.sub
          (Lp.aestronglyMeasurable (u_slice t)).aemeasurable).norm).pow_const 2)
    have hae0 := (lintegral_eq_zero_iff' hmeas_diff).mp hzero
    filter_upwards [hae0] with x hx
    have hle0 : ‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ ^ 2 ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hx
    have hnorm0 : ‖u_rep (x, t) - (u_slice t : Vec3 → Vec3) x‖ = 0 := by
      nlinarith [norm_nonneg (u_rep (x, t) - (u_slice t : Vec3 → Vec3) x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  -- Step 5: Patch the null set `Bad` of times outside `Good` to define `u`.
  let Bad : Set ℝ := toMeasurable volume (Set.Ioo 0 T \ Good)
  have hBad_meas : MeasurableSet Bad := measurableSet_toMeasurable volume _
  have hBad_vol : volume Bad = 0 := by
    rw [measure_toMeasurable]
    have h1 : (volume.restrict (Set.Ioo 0 T)) (Set.Ioo 0 T \ Good) = 0 := by
      rw [ae_iff] at hgood_ae
      refine measure_mono_null ?_ hgood_ae
      intro t ht
      exact fun hlt ↦ ht.2 ⟨ht.1, hlt⟩
    rwa [Measure.restrict_apply' measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.sdiff_subset] at h1
  let u : Spacetime3 → Vec3 := fun z ↦
    if z.2 ∈ Set.Ioo 0 T \ Bad then u_rep z else (u_slice z.2 : Vec3 → Vec3) z.1
  have hu_ae_rep : u =ᵐ[μQ] u_rep := by
    have hnull : μQ (Set.univ ×ˢ Bad) = 0 := by
      rw [hμQ_prod, Measure.prod_prod]
      have hrb : (volume.restrict (Set.Ioo 0 T)) Bad = 0 := by
        rw [Measure.restrict_apply hBad_meas]
        exact measure_mono_null Set.inter_subset_left hBad_vol
      rw [hrb, mul_zero]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo),
      compl_mem_ae_iff.mpr hnull] with z hzQ hzNotBad
    have htNotBad : z.2 ∉ Bad := fun hm ↦ hzNotBad ⟨Set.mem_univ _, hm⟩
    have hmem : z.2 ∈ Set.Ioo 0 T \ Bad := ⟨hzQ.2, htNotBad⟩
    dsimp only [u]
    simp only [hmem, ↓reduceIte]
  have hu_ae_joint : u =ᵐ[μQ] u_joint := hu_ae_rep.trans hu_rep_ae.symm
  have hu_meas : AEStronglyMeasurable u μQ :=
    (Lp.aestronglyMeasurable u_joint).congr hu_ae_joint.symm
  have hu_lpQ : MemLp u 2 μQ := (Lp.memLp u_joint).ae_eq hu_ae_joint.symm
  have hu_slice_eq : ∀ t ∈ Set.Icc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] u_slice t := by
    intro t ht
    by_cases hgood : t ∈ Set.Ioo 0 T \ Bad
    · have htG : t ∈ Good := by
        by_contra hnot
        exact hgood.2 (subset_toMeasurable volume (Set.Ioo 0 T \ Good) ⟨hgood.1, hnot⟩)
      have heq : (fun x ↦ u (x, t)) = fun x ↦ u_rep (x, t) :=
        funext fun x ↦ by dsimp only [u]; simp only [hgood, ↓reduceIte]
      rw [heq]
      exact hgood_eq t htG
    · have heq : (fun x ↦ u (x, t)) = (u_slice t : Vec3 → Vec3) :=
        funext fun x ↦ by dsimp only [u]; simp only [hgood, ↓reduceIte]
      rw [heq]
  -- Step 6: Initial condition `(fun x ↦ u (x, 0)) =ᵐ[volume] u₀` via `he_comp`.
  have hu0_ae : (fun x ↦ u (x, 0)) =ᵐ[volume] u₀ := by
    have h0Icc : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have h0spec := hu_slice 0 h0Icc
    have hu0_sl : (fun x ↦ u (x, 0)) =ᵐ[volume] u_slice 0 := hu_slice_eq 0 h0Icc
    let w : Vec3 → Vec3 := fun x ↦ (u_slice 0 : Vec3 → Vec3) x - u₀ x
    have hw_lp : MemLp w 2 volume := (Lp.memLp (u_slice 0)).sub hu₀_lp
    have hw_div : IsDistributionalDivFreeOn Set.univ w := by
      rw [isDistributionalDivFreeOn_def]
      refine ⟨hw_lp.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _,
        fun φ hφ_cd hφ_cs _ ↦ ?_⟩
      rw [Measure.restrict_univ]
      have hgrad_lp : MemLp (∇ φ) 2 volume :=
        (hφ_cd.gradient_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ by
            by_contra hnot
            exact hx (TauCeti.gradient_of_notMem_tsupport hnot))
      have h1 : ∫ x, ⟪(u_slice 0 : Vec3 → Vec3) x, ∇ φ x⟫ = 0 := by
        let gLp : Lp Vec3 2 volume := hgrad_lp.toLp (∇ φ)
        have hinner_eq : ∫ x, ⟪(u_slice 0 : Vec3 → Vec3) x, ∇ φ x⟫ = ⟪u_slice 0, gLp⟫ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hgrad_lp.coeFn_toLp] with x hx; rw [hx]
        rw [hinner_eq]
        have htend : Tendsto (fun N ↦ ⟪∑ k ∈ Finset.range N, c_lim k 0 • eLp k, gLp⟫)
            atTop (𝓝 ⟪u_slice 0, gLp⟫) := h0spec.1.inner tendsto_const_nhds
        have hzero_N : ∀ N, ⟪∑ k ∈ Finset.range N, c_lim k 0 • eLp k, gLp⟫ = 0 := fun N ↦ by
          rw [sum_inner]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [real_inner_smul_left, L2.inner_def]
          have hcongr : ∫ x, ⟪(eLp k : Vec3 → Vec3) x, (gLp : Vec3 → Vec3) x⟫ =
              ∫ x, ⟪e k x, ∇ φ x⟫ := by
            refine integral_congr_ae ?_
            filter_upwards [(he_lp k).coeFn_toLp, hgrad_lp.coeFn_toLp] with x h1 h2
            rw [h1, h2]
          rw [hcongr]
          have hdiv_k := isDistributionalDivFreeOn_of_spatialDiv_eq_zero
            (he_prop k).1 (he_prop k).2.2
          rw [isDistributionalDivFreeOn_def] at hdiv_k
          have h0k := hdiv_k.2 φ hφ_cd hφ_cs (Set.subset_univ _)
          rw [Measure.restrict_univ] at h0k
          rw [h0k, mul_zero]
        exact tendsto_nhds_unique htend (by simp_rw [hzero_N]; exact tendsto_const_nhds)
      have h2 : ∫ x, ⟪u₀ x, ∇ φ x⟫ = 0 := by
        rw [isDistributionalDivFreeOn_def] at hu₀_div
        have := hu₀_div.2 φ hφ_cd hφ_cs (Set.subset_univ _)
        rwa [Measure.restrict_univ] at this
      have hsub : ∫ x, ⟪w x, ∇ φ x⟫ =
          (∫ x, ⟪(u_slice 0 : Vec3 → Vec3) x, ∇ φ x⟫) - ∫ x, ⟪u₀ x, ∇ φ x⟫ := by
        simp_rw [w, inner_sub_left]
        exact integral_sub (integrable_inner_of_memLp_two (Lp.memLp (u_slice 0)) hgrad_lp)
          (integrable_inner_of_memLp_two hu₀_lp hgrad_lp)
      rw [hsub, h1, h2, sub_self]
    have hw_orth : ∀ k, ∫ x, ⟪w x, e k x⟫ = 0 := fun k ↦ by
      have hsub : ∫ x, ⟪w x, e k x⟫ =
          (∫ x, ⟪(u_slice 0 : Vec3 → Vec3) x, e k x⟫) - ∫ x, ⟪u₀ x, e k x⟫ := by
        simp_rw [w, inner_sub_left]
        exact integral_sub (integrable_inner_of_memLp_two (Lp.memLp (u_slice 0)) (he_lp k))
          (integrable_inner_of_memLp_two hu₀_lp (he_lp k))
      have h1 : ∫ x, ⟪(u_slice 0 : Vec3 → Vec3) x, e k x⟫ = c_lim k 0 := by
        rw [← h0spec.2.2.1 k, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(he_lp k).coeFn_toLp] with x hx; rw [hx]
      rw [hsub, h1, hc_init k, sub_self]
    have hw0 : w =ᵐ[volume] 0 := he_comp w hw_lp hw_div hw_orth
    filter_upwards [hu0_sl, hw0] with x hx1 hx2
    have hsub0 : (u_slice 0 : Vec3 → Vec3) x - u₀ x = 0 := hx2
    rw [hx1, sub_eq_zero.mp hsub0]
  exact ⟨u, u_slice, hu_meas, hu_lpQ, hu_slice_eq,
    fun t ht ↦ (hu_slice t ht).2.1, fun t ht ↦ (hu_slice t ht).2.2.1,
    fun t ht ↦ (hu_slice t ht).2.2.2, hu0_ae⟩

/-! ### 2. Strong $L^2_{\mathrm{loc}}$ convergence via spatial mollification -/

/-- Strong $L^2(B_R \times (0, T))$ convergence of a Galerkin subsequence to its weak space-time
limit, proved directly from the spatial mollifier $L^2$ error bound, uniform energy/Dirichlet
bounds, and dominated convergence on $B_R \times (0, T)$. -/
private lemma tendsto_l2_ball_of_mollifier {T E₀ R : ℝ} (hT : 0 < T) (hE₀ : 0 ≤ E₀)
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    {c : ℕ → ℕ → ℝ → ℝ} {φ : ℕ → ℕ}
    (hc_cont : ∀ m k, Continuous (c m k))
    (hc_norm : ∀ m t, ∑ k ∈ Finset.range m, c m k t ^ 2 =
      ∫ x, ‖∑ k ∈ Finset.range m, c m k t • e k x‖ ^ 2)
    (hc_bdd : ∀ m t, 0 ≤ t → ∑ k ∈ Finset.range m, c m k t ^ 2 ≤ E₀)
    (hc_energy : ∀ m, ∀ t ∈ Set.Icc 0 T,
      (∑ k ∈ Finset.range m, c m k t ^ 2) +
        2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 t,
          velGradNormSq (spatialVelGrad
            (fun w ↦ ∑ k ∈ Finset.range m, c m k w.2 • e k w.1) z) =
      ∑ k ∈ Finset.range m, c m k 0 ^ 2)
    (hc_grad : ∀ m z i j,
      spatialVelGrad (fun w ↦ ∑ k ∈ Finset.range m, c m k w.2 • e k w.1) z i j =
        ∑ k ∈ Finset.range m, c m k z.2 * ∇ (fun y ↦ e k y i) z.1 j)
    {u : Spacetime3 → Vec3}
    (hu_lpQ : MemLp u 2 (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)))
    (hu_weak : ∀ v : Vec3 → Vec3, MemLp v 2 volume →
      TendstoUniformlyOn
        (fun r t ↦ ∫ x, ⟪∑ k ∈ Finset.range (φ r), c (φ r) k t • e k x, v x⟫)
        (fun t ↦ ∫ x, ⟪u (x, t), v x⟫) atTop (Set.Icc 0 T)) :
    let u_gal : ℕ → Spacetime3 → Vec3 := fun m z ↦
      ∑ k ∈ Finset.range m, c m k z.2 • e k z.1
    Tendsto (fun r ↦ ∫ z in Metric.ball (0 : Vec3) R ×ˢ Set.Ioo 0 T,
      ‖u_gal (φ r) z - u z‖ ^ 2) atTop (𝓝 0) := by
  intro u_gal
  let BR : Set Spacetime3 := Metric.ball (0 : Vec3) R ×ˢ Set.Ioo 0 T
  let μR : Measure Spacetime3 := volume.restrict BR
  have hBR_meas : MeasurableSet BR :=
    Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  have hμR_prod : μR = (volume.restrict (Metric.ball (0 : Vec3) R)).prod
      (volume.restrict (Set.Ioo 0 T)) := by
    have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
    dsimp only [μR, BR]
    rw [hvol, ← Measure.prod_restrict]
  have hBR_fin : volume BR < ⊤ := by
    have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
    dsimp only [BR]
    rw [hvol, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top
  have hμQ_prod : (volume : Measure Spacetime3).restrict ((Set.univ : Set Vec3) ×ˢ Set.Ioo 0 T) =
      (volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T)) := by
    have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
    rw [hvol, ← Measure.prod_restrict, Measure.restrict_univ]
  let u_r : ℕ → Spacetime3 → Vec3 := fun r ↦ u_gal (φ r)
  have hu_r_cont : ∀ r, Continuous (u_r r) := fun r ↦
    continuous_finsetSum _ fun k _ ↦
      ((hc_cont (φ r) k).comp continuous_snd).smul
        ((he_prop k).1.continuous.comp continuous_fst)
  have hu_r_lpR : ∀ r, MemLp (u_r r) 2 μR := fun r ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hu_r_cont r).aestronglyMeasurable).mpr ?_
    exact (((hu_r_cont r).norm.pow 2).continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : Vec3) R).prod isCompact_Icc)).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
  have hu_lpR : MemLp u 2 μR :=
    hu_lpQ.mono_measure
      (Measure.restrict_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl) le_rfl)
  let u_r_Lp : ℕ → Lp Vec3 2 μR := fun r ↦ (hu_r_lpR r).toLp (u_r r)
  let u_LpR : Lp Vec3 2 μR := hu_lpR.toLp u
  -- Step 1: Show `{u_r_Lp r}` is Cauchy in complete `Lp Vec3 2 μR`.
  have hdir_bdd : ∀ r, ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
      velGradNormSq (spatialVelGrad (u_r r) z) ≤ E₀ / 2 := fun r ↦ by
    have heT := hc_energy (φ r) T ⟨hT.le, le_rfl⟩
    have h0le := hc_bdd (φ r) 0 le_rfl
    have hTnn : 0 ≤ ∑ k ∈ Finset.range (φ r), c (φ r) k T ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hu_r_cauchy : CauchySeq u_r_Lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := Real.sqrt (ε ^ 2 / (8 * (E₀ + 1)))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) (by positivity))
    have hδ_bound : 4 * δ ^ 2 * E₀ < ε ^ 2 / 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hE1 : E₀ + 1 ≠ 0 := by linarith
      have h1 : 4 * (ε ^ 2 / (8 * (E₀ + 1))) * E₀ = (ε ^ 2 / 2) * (E₀ / (E₀ + 1)) := by
        field_simp [hE1]; ring
      rw [h1]
      have hfrac : E₀ / (E₀ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [sq_pos_of_pos hε]
    obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_one, hρ_zero, hρ_err⟩ :=
      exists_mollifier_l2_error_bound hδ
    have hρ_lp : MemLp ρ 2 volume :=
      hρ_cd.continuous.memLp_of_hasCompactSupport hρ_cs
    let Cρ : ℝ := Real.sqrt (∫ y, ρ y ^ 2)
    have hCρ_nn : 0 ≤ Cρ := Real.sqrt_nonneg _
    -- Spatial mollification of each basis mode `e k (·) i`.
    let m_e : ℕ → Fin 3 → Vec3 → ℝ := fun k i x ↦ ∫ y, ρ (x - y) * e k y i
    have hm_e_cont : ∀ k i, Continuous (m_e k i) := fun k i ↦ by
      have hrew : m_e k i = fun x ↦ ∫ y, ρ y * e k (x - y) i := by
        ext x
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self (fun z ↦ ρ z * e k (x - z) i) volume x
      rw [hrew]
      obtain ⟨M, hM⟩ := (he_prop k).2.1.exists_bound_of_continuous (he_prop k).1.continuous
      refine continuous_of_dominated
        (bound := fun y ↦ ρ y * max M 0)
        (fun x ↦ (hρ_cd.continuous.mul (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
          ((he_prop k).1.continuous.comp
            (continuous_const.sub continuous_id))))).aestronglyMeasurable)
        (fun x ↦ Eventually.of_forall fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hρ_nn y), Real.norm_eq_abs]
          have hcoord : |e k (x - y) i| ≤ ‖e k (x - y)‖ := by
            have := PiLp.norm_apply_le (e k (x - y)) i
            simpa [Real.norm_eq_abs] using this
          exact mul_le_mul_of_nonneg_left
            (hcoord.trans ((hM _).trans (le_max_left _ _))) (hρ_nn y))
        ((hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs).mul_const _)
        (Eventually.of_forall fun y ↦ continuous_const.mul
          (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
            ((he_prop k).1.continuous.comp (continuous_id.sub continuous_const)))))
    have hm_e_cs : ∀ k i, HasCompactSupport (m_e k i) := fun k i ↦ by
      refine HasCompactSupport.of_support_subset_isCompact
        (IsCompact.add (he_prop k).2.1 (isCompact_closedBall (0 : Vec3) δ)) fun x hx ↦ ?_
      by_contra hnot
      have h0 : m_e k i x = 0 := by
        refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ tsupport (e k)
        · have hgt : δ < ‖x - y‖ := by
            by_contra hle; push Not at hle
            exact hnot ⟨y, hy, x - y,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hle, add_sub_cancel y x⟩
          dsimp only
          rw [hρ_zero (x - y) hgt, zero_mul]
          rfl
        · have hy0 : e k y = 0 := image_eq_zero_of_notMem_tsupport hy
          dsimp only
          rw [hy0]; simp
      exact hx h0
    let M_r : ℕ → Fin 3 → Spacetime3 → ℝ := fun r i z ↦
      ∫ y, ρ (z.1 - y) * u_r r (y, z.2) i
    let M_u : Fin 3 → Spacetime3 → ℝ := fun i z ↦
      ∫ y, ρ (z.1 - y) * u (y, z.2) i
    have hM_r_eq : ∀ r i z,
        M_r r i z = ∑ k ∈ Finset.range (φ r), c (φ r) k z.2 * m_e k i z.1 := by
      intro r i z
      dsimp only [M_r, m_e, u_r, u_gal]
      have hsum_pt :
          (fun y ↦ ρ (z.1 - y) * (∑ k ∈ Finset.range (φ r), c (φ r) k z.2 • e k y) i) =
            fun y ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k z.2 * (ρ (z.1 - y) * e k y i) := by
        ext y
        change ρ (z.1 - y) * (proj i : Vec3 →L[ℝ] ℝ)
          (∑ k ∈ Finset.range (φ r), c (φ r) k z.2 • e k y) = _
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul]
        change ρ (z.1 - y) * (c (φ r) k z.2 * e k y i) = _
        ring
      rw [hsum_pt, integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      · intro k _
        refine ((continuous_const.mul ((hρ_cd.continuous.comp
          (continuous_const.sub continuous_id)).mul
          ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
            (he_prop k).1.continuous))).integrable_of_hasCompactSupport ?_)
        exact HasCompactSupport.of_support_subset_isCompact (he_prop k).2.1 fun y hy ↦ by
          by_contra hnot
          have hy0 : e k y = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hy (by simp [hy0])
    have hM_r_cont : ∀ r i, Continuous (M_r r i) := fun r i ↦ by
      have heq : M_r r i = fun z ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k z.2 * m_e k i z.1 :=
        funext fun z ↦ hM_r_eq r i z
      rw [heq]
      exact continuous_finsetSum _ fun k _ ↦
        ((hc_cont (φ r) k).comp continuous_snd).mul ((hm_e_cont k i).comp continuous_fst)
    -- Step 1a: Pointwise convergence, uniform bounds, measurability, and `L²(BR)` convergence.
    have hv_lp : ∀ (i : Fin 3) (x : Vec3),
        MemLp (fun y ↦ ρ (x - y) • single i (1 : ℝ)) 2 volume := fun i x ↦ by
      have hcont : Continuous (fun y ↦ ρ (x - y) • single i (1 : ℝ)) :=
        (hρ_cd.continuous.comp (continuous_const.sub continuous_id)).smul continuous_const
      have hcs : HasCompactSupport (fun y ↦ ρ (x - y) • single i (1 : ℝ)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall x δ) fun y hy ↦ ?_
        by_contra hnot
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hnot
        exact hy (by dsimp only; rw [hρ_zero (x - y) hnot, zero_smul])
      exact hcont.memLp_of_hasCompactSupport hcs
    have hv_norm_sq : ∀ (i : Fin 3) (x : Vec3),
        ∫ y, ‖ρ (x - y) • single i (1 : ℝ)‖ ^ 2 = ∫ y, ρ y ^ 2 := fun i x ↦ by
      have hs1 : ‖(single i (1 : ℝ) : Vec3)‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]; simp
      have hpt : (fun y ↦ ‖ρ (x - y) • single i (1 : ℝ)‖ ^ 2) = fun y ↦ ρ (x - y) ^ 2 := by
        ext y
        rw [norm_smul, Real.norm_eq_abs, hs1, mul_one, sq_abs]
      rw [hpt]
      exact integral_sub_left_eq_self (fun y ↦ ρ y ^ 2) volume x
    have hpt_tend : ∀ (i : Fin 3), ∀ z ∈ BR,
        Tendsto (fun r ↦ M_r r i z) atTop (𝓝 (M_u i z)) := fun i z hz ↦ by
      have hrew_r : ∀ r, M_r r i z =
          ∫ y, ⟪u_r r (y, z.2), ρ (z.1 - y) • single i (1 : ℝ)⟫ := fun r ↦ by
        dsimp only [M_r]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
      have hrew_u : M_u i z =
          ∫ y, ⟪u (y, z.2), ρ (z.1 - y) • single i (1 : ℝ)⟫ := by
        dsimp only [M_u]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
      simp_rw [hrew_r, hrew_u]
      exact (hu_weak _ (hv_lp i z.1)).tendsto_at (Ioo_subset_Icc_self hz.2)
    have hM_r_bdd : ∀ (i : Fin 3) (r : ℕ), ∀ z ∈ BR,
        |M_r r i z| ≤ Real.sqrt E₀ * Cρ := fun i r z hz ↦ by
      have hrew : M_r r i z = ∫ y, ⟪u_r r (y, z.2), ρ (z.1 - y) • single i (1 : ℝ)⟫ := by
        dsimp only [M_r]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
      rw [hrew]
      have hu_sl : MemLp (fun y ↦ u_r r (y, z.2)) 2 volume := by
        refine ((hu_r_cont r).comp
          (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact
          ((Finset.range (φ r)).isCompact_biUnion fun k _ ↦ (he_prop k).2.1) fun y hy ↦ ?_
        by_contra hnot
        have h0 : u_r r (y, z.2) = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hyk : y ∉ tsupport (e k) := fun hm ↦ hnot (Set.mem_biUnion hk hm)
          rw [image_eq_zero_of_notMem_tsupport hyk, smul_zero]
        exact hy h0
      have hcs := abs_real_inner_le_norm (hu_sl.toLp _) ((hv_lp i z.1).toLp _)
      have h1 : ⟪hu_sl.toLp _, (hv_lp i z.1).toLp _⟫ =
          ∫ y, ⟪u_r r (y, z.2), ρ (z.1 - y) • single i (1 : ℝ)⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu_sl.coeFn_toLp, (hv_lp i z.1).coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]
      have h2 : ‖hu_sl.toLp _‖ ≤ Real.sqrt E₀ := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
        have hcongr : ∫ y, ‖hu_sl.toLp _ y‖ ^ 2 = ∫ y, ‖u_r r (y, z.2)‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hu_sl.coeFn_toLp] with y hy; rw [hy]
        rw [hcongr, ← hc_norm (φ r) z.2]
        exact hc_bdd (φ r) z.2 (Ioo_subset_Icc_self hz.2).1
      have h3 : ‖(hv_lp i z.1).toLp _‖ = Cρ := by
        have hsq : ‖(hv_lp i z.1).toLp _‖ ^ 2 = ∫ y, ρ y ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          simp_rw [real_inner_self_eq_norm_sq]
          have hcongr : ∫ y, ‖(hv_lp i z.1).toLp _ y‖ ^ 2 =
              ∫ y, ‖ρ (z.1 - y) • single i (1 : ℝ)‖ ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(hv_lp i z.1).coeFn_toLp] with y hy; rw [hy]
          rw [hcongr, hv_norm_sq i z.1]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [h1, h3] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right h2 hCρ_nn)
    have hM_u_bdd : ∀ (i : Fin 3), ∀ z ∈ BR, |M_u i z| ≤ Real.sqrt E₀ * Cρ := fun i z hz ↦
      le_of_tendsto (hpt_tend i z hz).abs (Eventually.of_forall fun r ↦ hM_r_bdd i r z hz)
    have hM_u_meas : ∀ i : Fin 3, AEStronglyMeasurable (M_u i) μR := fun i ↦
      aestronglyMeasurable_of_tendsto_ae atTop (fun r ↦ (hM_r_cont r i).aestronglyMeasurable)
        ((ae_restrict_mem hBR_meas).mono fun z hz ↦ hpt_tend i z hz)
    have hM_conv : ∀ i : Fin 3,
        Tendsto (fun r ↦ ∫ z in BR, (M_r r i z - M_u i z) ^ 2) atTop (𝓝 0) := fun i ↦ by
      have hdct := tendsto_integral_of_dominated_convergence
        (F := fun r z ↦ (M_r r i z - M_u i z) ^ 2) (f := fun _ ↦ (0 : ℝ))
        (bound := fun _ ↦ (2 * Real.sqrt E₀ * Cρ) ^ 2)
        (fun r ↦ ((hM_r_cont r i).aestronglyMeasurable.sub (hM_u_meas i)).pow 2)
        (integrableOn_const (hs := hBR_fin.ne))
        (fun r ↦ (ae_restrict_mem hBR_meas).mono fun z hz ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have habs : |M_r r i z - M_u i z| ≤ 2 * Real.sqrt E₀ * Cρ := by
            have := abs_sub (M_r r i z) (M_u i z)
            linarith [hM_r_bdd i r z hz, hM_u_bdd i z hz]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq)
        ((ae_restrict_mem hBR_meas).mono fun z hz ↦ by
          have hsub := ((hpt_tend i z hz).sub (tendsto_const_nhds (x := M_u i z))).pow 2
          simpa using hsub)
      simpa using hdct
    -- Step 1b: Uniform mollifier approximation error on `BR` for `d = u_r r - u_r s`.
    have hmoll_err : ∀ r s : ℕ,
        ∑ i : Fin 3, ∫ z in BR,
          ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2 ≤
            2 * δ ^ 2 * E₀ := by
      intro r s
      let d : Spacetime3 → Vec3 := fun z ↦ u_r r z - u_r s z
      have hcd_sl : ∀ m t (i : Fin 3), ContDiff ℝ ∞ (fun x ↦ u_gal m (x, t) i) := fun m t i ↦ by
        change ContDiff ℝ ∞ (fun x ↦ (proj i : Vec3 →L[ℝ] ℝ)
          (∑ k ∈ Finset.range m, c m k t • e k x))
        exact (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (ContDiff.sum fun k _ ↦
          (he_prop k).1.const_smul (c m k t))
      have hd_slice_cd : ∀ t (i : Fin 3), ContDiff ℝ ∞ (fun x ↦ d (x, t) i) := fun t i ↦
        (hcd_sl (φ r) t i).sub (hcd_sl (φ s) t i)
      have hd_slice_cs : ∀ t (i : Fin 3), HasCompactSupport (fun x ↦ d (x, t) i) := fun t i ↦ by
        let Krs : Set Vec3 := (⋃ k ∈ Finset.range (φ r), tsupport (e k)) ∪
          (⋃ k ∈ Finset.range (φ s), tsupport (e k))
        have hKrs : IsCompact Krs :=
          ((Finset.range (φ r)).isCompact_biUnion fun k _ ↦ (he_prop k).2.1).union
            ((Finset.range (φ s)).isCompact_biUnion fun k _ ↦ (he_prop k).2.1)
        refine HasCompactSupport.of_support_subset_isCompact hKrs fun x hx ↦ ?_
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have h1 : u_r r (x, t) = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hxk : x ∉ tsupport (e k) := fun hm ↦ hnot.1 (Set.mem_biUnion hk hm)
          rw [image_eq_zero_of_notMem_tsupport hxk, smul_zero]
        have h2 : u_r s (x, t) = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hxk : x ∉ tsupport (e k) := fun hm ↦ hnot.2 (Set.mem_biUnion hk hm)
          rw [image_eq_zero_of_notMem_tsupport hxk, smul_zero]
        exact hx (by simp [d, h1, h2])
      -- Compact spatial support of `d z i - (M_r r i z - M_r s i z)` uniformly in `t`.
      let Kbase : Set Vec3 :=
        (⋃ k ∈ Finset.range (φ r), tsupport (e k)) ∪
          (⋃ k ∈ Finset.range (φ s), tsupport (e k))
      let Ksupp : Set Vec3 := Kbase ∪ (Kbase + Metric.closedBall (0 : Vec3) δ)
      have hKsupp : IsCompact Ksupp := by
        have hbase : IsCompact Kbase :=
          ((Finset.range (φ r)).isCompact_biUnion fun k _ ↦ (he_prop k).2.1).union
            ((Finset.range (φ s)).isCompact_biUnion fun k _ ↦ (he_prop k).2.1)
        exact hbase.union (hbase.add (isCompact_closedBall 0 δ))
      have hKsupp_zero : ∀ (i : Fin 3) (x : Vec3) (t : ℝ), x ∉ Ksupp →
          ((u_r r (x, t) i - u_r s (x, t) i) - (M_r r i (x, t) - M_r s i (x, t))) ^ 2 = 0 := by
        intro i x t hnot
        have hnot_base : x ∉ Kbase := fun hm ↦ hnot (Or.inl hm)
        rw [Set.mem_union, not_or] at hnot_base
        have h1x : u_r r (x, t) = 0 := Finset.sum_eq_zero fun k hk ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_base.1 (Set.mem_biUnion hk hm),
            smul_zero]
        have h2x : u_r s (x, t) = 0 := Finset.sum_eq_zero fun k hk ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_base.2 (Set.mem_biUnion hk hm),
            smul_zero]
        have hm0 : ∀ (m : ℕ), (∀ k ∈ Finset.range m, ∀ y ∈ tsupport (e k), y ∈ Kbase) →
            ∀ k ∈ Finset.range m, m_e k i x = 0 := fun m hsub k hk ↦
          integral_eq_zero_of_ae (.of_forall fun y ↦ by
            by_cases hy : y ∈ tsupport (e k)
            · have hgt : δ < ‖x - y‖ := by
                by_contra hle; push Not at hle
                exact hnot (Or.inr ⟨y, hsub k hk y hy, x - y,
                  by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
                  add_sub_cancel y x⟩)
              dsimp only; rw [hρ_zero (x - y) hgt, zero_mul]; rfl
            · dsimp only; rw [image_eq_zero_of_notMem_tsupport hy]; simp)
        have hMr0 : M_r r i (x, t) = 0 := by
          rw [hM_r_eq]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [hm0 (φ r) (fun k' hk' y hy ↦ Or.inl (Set.mem_biUnion hk' hy)) k hk, mul_zero]
        have hMs0 : M_r s i (x, t) = 0 := by
          rw [hM_r_eq]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [hm0 (φ s) (fun k' hk' y hy ↦ Or.inr (Set.mem_biUnion hk' hy)) k hk, mul_zero]
        simp [h1x, h2x, hMr0, hMs0]
      have hint_err : ∀ i : Fin 3, IntegrableOn
          (fun z ↦ ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2)
          (Set.univ ×ˢ Set.Ioo 0 T) volume := fun i ↦ by
        have hcont : Continuous
            (fun z ↦ ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2) :=
          ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont r)).sub
            ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont s))).sub
            ((hM_r_cont r i).sub (hM_r_cont s i))).pow 2
        have h1 : IntegrableOn
            (fun z ↦ ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2)
            (Ksupp ×ˢ Set.Ioo 0 T) volume :=
          (hcont.continuousOn.integrableOn_compact (hKsupp.prod isCompact_Icc)).mono_set
            (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
        have h2 : IntegrableOn
            (fun z ↦ ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2)
            (Ksuppᶜ ×ˢ Set.Ioo 0 T) volume := by
          refine (integrableOn_zero (μ := volume) (s := Ksuppᶜ ×ˢ Set.Ioo 0 T)).congr_fun ?_
            (hKsupp.isClosed.isOpen_compl.measurableSet.prod measurableSet_Ioo)
          intro z hz
          exact (hKsupp_zero i z.1 z.2 hz.1).symm
        have hunion : (Set.univ : Set Vec3) ×ˢ Set.Ioo 0 T =
            (Ksupp ×ˢ Set.Ioo 0 T) ∪ (Ksuppᶜ ×ˢ Set.Ioo 0 T) := by
          ext ⟨x, t⟩
          simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_compl_iff]
          tauto
        rw [hunion]
        exact h1.union h2
      -- Integrability of `velGradNormSq` of `u_r r`, `u_r s`, and `d`.
      have hgrad_d_eq : ∀ z i j,
          ∇ (fun x ↦ d (x, z.2) i) z.1 j =
            spatialVelGrad (u_r r) z i j - spatialVelGrad (u_r s) z i j := by
        intro z i j
        have h1 : DifferentiableAt ℝ (fun x ↦ u_r r (x, z.2) i) z.1 :=
          (hcd_sl (φ r) z.2 i).differentiable (by simp) z.1
        have h2 : DifferentiableAt ℝ (fun x ↦ u_r s (x, z.2) i) z.1 :=
          (hcd_sl (φ s) z.2 i).differentiable (by simp) z.1
        have heval : ∀ (f : Vec3 → ℝ), ∇ f z.1 j = fderiv ℝ f z.1 (single j 1) := fun f ↦ by
          have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
            (y := fderiv ℝ f z.1) (x := single j 1)
          rw [show ((InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f z.1)) =
            ∇ f z.1 from rfl] at h
          rw [← h, EuclideanSpace.inner_single_right]; simp
        rw [spatialVelGrad_apply, spatialVelGrad_apply, heval, heval, heval]
        have hsub : (fun x ↦ d (x, z.2) i) =
            (fun x ↦ u_r r (x, z.2) i) - (fun x ↦ u_r s (x, z.2) i) := rfl
        rw [hsub, fderiv_sub h1 h2, sub_apply]
      have hgrad_sq_int : ∀ m,
          IntegrableOn (fun z ↦ velGradNormSq (spatialVelGrad (u_gal m) z))
            (Set.univ ×ˢ Set.Ioo 0 T) volume := fun m ↦ by
        have hlp := integrable_velGradNormSq_galerkin_subseq (T := T) he_prop (hc_cont m) m
        refine hlp.norm.integrable_sq.congr (.of_forall fun z ↦ ?_)
        dsimp only
        rw [PiLp.norm_sq_eq_of_L2, velGradNormSq_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖spatialVelGrad (u_gal m) z i j‖ ^ 2 = spatialVelGrad (u_gal m) z i j ^ 2
        rw [Real.norm_eq_abs, sq_abs]
      have hgrad_d_int : IntegrableOn
          (fun z ↦ ∑ i : Fin 3, ‖∇ (fun x ↦ d (x, z.2) i) z.1‖ ^ 2)
          (Set.univ ×ˢ Set.Ioo 0 T) volume := by
        have hmeas : AEStronglyMeasurable
            (fun z : Spacetime3 ↦ ∑ i : Fin 3, ‖∇ (fun x ↦ d (x, z.2) i) z.1‖ ^ 2)
            (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)) := by
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
          have hrew : (fun z : Spacetime3 ↦ ‖∇ (fun x ↦ d (x, z.2) i) z.1‖ ^ 2) =
              fun z ↦ ∑ j : Fin 3,
                (spatialVelGrad (u_r r) z i j - spatialVelGrad (u_r s) z i j) ^ 2 := by
            funext z
            rw [PiLp.norm_sq_eq_of_L2]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, hgrad_d_eq z i j]
          rw [hrew]
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
          have hcr : Continuous (fun z : Spacetime3 ↦ spatialVelGrad (u_r r) z i j) := by
            have heq : (fun z : Spacetime3 ↦ spatialVelGrad (u_r r) z i j) =
                fun z ↦ ∑ k ∈ Finset.range (φ r),
                  c (φ r) k z.2 * ∇ (fun y ↦ e k y i) z.1 j :=
              funext fun z ↦ hc_grad (φ r) z i j
            rw [heq]
            exact continuous_finsetSum _ fun k _ ↦
              ((hc_cont (φ r) k).comp continuous_snd).mul
                ((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
                  (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
                    (he_prop k).1).gradient_right (m := ∞) (by simp))).continuous).comp
                  continuous_fst)
          have hcs : Continuous (fun z : Spacetime3 ↦ spatialVelGrad (u_r s) z i j) := by
            have heq : (fun z : Spacetime3 ↦ spatialVelGrad (u_r s) z i j) =
                fun z ↦ ∑ k ∈ Finset.range (φ s),
                  c (φ s) k z.2 * ∇ (fun y ↦ e k y i) z.1 j :=
              funext fun z ↦ hc_grad (φ s) z i j
            rw [heq]
            exact continuous_finsetSum _ fun k _ ↦
              ((hc_cont (φ s) k).comp continuous_snd).mul
                ((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
                  (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
                    (he_prop k).1).gradient_right (m := ∞) (by simp))).continuous).comp
                  continuous_fst)
          exact ((hcr.sub hcs).pow 2).aestronglyMeasurable
        refine (((hgrad_sq_int (φ r)).const_mul 2).add ((hgrad_sq_int (φ s)).const_mul 2)).mono'
          hmeas (.of_forall fun z ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          velGradNormSq_apply, velGradNormSq_apply, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, hgrad_d_eq z i j]
        nlinarith [sq_nonneg (spatialVelGrad (u_r r) z i j + spatialVelGrad (u_r s) z i j)]
      -- Now pass `BR ⊆ univ ×ˢ Ioo 0 T` and apply `hρ_err` slicewise.
      calc ∑ i : Fin 3, ∫ z in BR,
              ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2
          ≤ ∑ i : Fin 3, ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
              ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ setIntegral_mono_set (hint_err i)
              (.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (Set.prod_mono (Set.subset_univ _) Subset.rfl))
        _ = ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
              ∑ i : Fin 3, ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2 :=
            (integral_finsetSum Finset.univ fun i _ ↦ hint_err i).symm
        _ = ∫ t in Set.Ioo 0 T,
              ∫ x, ∑ i : Fin 3,
                ((u_r r (x, t) i - u_r s (x, t) i) - (M_r r i (x, t) - M_r s i (x, t))) ^ 2 := by
            have hsum_int : Integrable
                (fun z : Spacetime3 ↦ ∑ i : Fin 3,
                  ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2)
                (volume.prod (volume.restrict (Set.Ioo 0 T))) := by
              rw [← hμQ_prod]
              exact integrable_finsetSum Finset.univ fun i _ ↦ hint_err i
            rw [hμQ_prod, integral_prod_symm _ hsum_int]
        _ ≤ ∫ t in Set.Ioo 0 T,
              δ ^ 2 * ∫ x, ∑ i : Fin 3, ‖∇ (fun x ↦ d (x, t) i) x‖ ^ 2 := by
            have hlhs_t : IntegrableOn (fun t ↦ ∫ x, ∑ i : Fin 3,
                ((u_r r (x, t) i - u_r s (x, t) i) - (M_r r i (x, t) - M_r s i (x, t))) ^ 2)
                (Set.Ioo 0 T) volume := by
              have hsum_int : Integrable
                  (fun z : Spacetime3 ↦ ∑ i : Fin 3,
                    ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2)
                  (volume.prod (volume.restrict (Set.Ioo 0 T))) := by
                rw [← hμQ_prod]
                exact integrable_finsetSum Finset.univ fun i _ ↦ hint_err i
              exact hsum_int.integral_prod_right
            have hrhs_t : IntegrableOn
                (fun t ↦ δ ^ 2 * ∫ x, ∑ i : Fin 3, ‖∇ (fun x ↦ d (x, t) i) x‖ ^ 2)
                (Set.Ioo 0 T) volume := by
              have hp : Integrable (fun z : Spacetime3 ↦
                  ∑ i : Fin 3, ‖∇ (fun x ↦ d (x, z.2) i) z.1‖ ^ 2)
                  (volume.prod (volume.restrict (Set.Ioo 0 T))) := by
                rwa [← hμQ_prod]
              exact hp.integral_prod_right.const_mul (δ ^ 2)
            refine setIntegral_mono_on hlhs_t hrhs_t measurableSet_Ioo fun t _ ↦ ?_
            have hint_x_err : ∀ i : Fin 3, Integrable (fun x ↦
                ((u_r r (x, t) i - u_r s (x, t) i) -
                  (M_r r i (x, t) - M_r s i (x, t))) ^ 2) volume := fun i ↦ by
              have hcont : Continuous (fun x ↦ ((u_r r (x, t) i - u_r s (x, t) i) -
                  (M_r r i (x, t) - M_r s i (x, t))) ^ 2) :=
                ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
                    ((hu_r_cont r).comp (continuous_id.prodMk continuous_const))).sub
                  ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
                    ((hu_r_cont s).comp (continuous_id.prodMk continuous_const)))).sub
                  (((hM_r_cont r i).comp (continuous_id.prodMk continuous_const)).sub
                    ((hM_r_cont s i).comp (continuous_id.prodMk continuous_const)))).pow 2
              refine hcont.integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact hKsupp fun x hx ↦ ?_)
              by_contra hnot
              exact hx (hKsupp_zero i x t hnot)
            have hint_x_grad : ∀ i : Fin 3,
                Integrable (fun x ↦ ‖∇ (fun y ↦ d (y, t) i) x‖ ^ 2) volume := fun i ↦ by
              have hcont : Continuous (fun x ↦ ‖∇ (fun y ↦ d (y, t) i) x‖ ^ 2) :=
                (((hd_slice_cd t i).gradient_right (m := ∞) (by simp)).continuous.norm).pow 2
              refine hcont.integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact (hd_slice_cs t i) fun x hx ↦ ?_)
              by_contra hnot
              exact hx (by dsimp only; rw [TauCeti.gradient_of_notMem_tsupport hnot]; simp)
            rw [integral_finsetSum Finset.univ fun i _ ↦ hint_x_err i,
              integral_finsetSum Finset.univ fun i _ ↦ hint_x_grad i, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hconv_sub : ∀ x, M_r r i (x, t) - M_r s i (x, t) =
                ∫ y, ρ (x - y) * d (y, t) i := fun x ↦ by
              dsimp only [M_r, d]
              have hint_m : ∀ k, Integrable (fun y ↦ ρ (x - y) * u_r k (y, t) i) volume :=
                fun k ↦ by
                  have hc : Continuous (fun y ↦ ρ (x - y) * u_r k (y, t) i) :=
                    (hρ_cd.continuous.comp (continuous_const.sub continuous_id)).mul
                      ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
                        ((hu_r_cont k).comp (continuous_id.prodMk continuous_const)))
                  refine hc.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ)
                      fun y hy ↦ ?_)
                  by_contra hnot
                  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hnot
                  exact hy (by dsimp only; rw [hρ_zero (x - y) hnot, zero_mul])
              rw [← integral_sub (hint_m r) (hint_m s)]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              simp [mul_sub]
            simp_rw [hconv_sub]
            exact hρ_err (fun x ↦ d (x, t) i) (hd_slice_cd t i) (hd_slice_cs t i)
        _ = δ ^ 2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
              ∑ i : Fin 3, ‖∇ (fun x ↦ d (x, z.2) i) z.1‖ ^ 2 := by
            rw [integral_const_mul]
            congr 1
            have hp : Integrable (fun z : Spacetime3 ↦
                ∑ i : Fin 3, ‖∇ (fun x ↦ d (x, z.2) i) z.1‖ ^ 2)
                (volume.prod (volume.restrict (Set.Ioo 0 T))) := by
              rwa [← hμQ_prod]
            rw [hμQ_prod, integral_prod_symm _ hp]
        _ ≤ δ ^ 2 * ((2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
                velGradNormSq (spatialVelGrad (u_r r) z)) +
              (2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
                velGradNormSq (spatialVelGrad (u_r s) z))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
            rw [← integral_const_mul, ← integral_const_mul,
              ← integral_add ((hgrad_sq_int (φ r)).const_mul 2)
                ((hgrad_sq_int (φ s)).const_mul 2)]
            refine setIntegral_mono_on hgrad_d_int
              (((hgrad_sq_int (φ r)).const_mul 2).add ((hgrad_sq_int (φ s)).const_mul 2))
              (MeasurableSet.univ.prod measurableSet_Ioo) fun z _ ↦ ?_
            dsimp only [Pi.add_apply]
            rw [velGradNormSq_apply, velGradNormSq_apply, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, hgrad_d_eq z i j]
            nlinarith [sq_nonneg (spatialVelGrad (u_r r) z i j + spatialVelGrad (u_r s) z i j)]
        _ ≤ 2 * δ ^ 2 * E₀ := by
            have hr_b := hdir_bdd r
            have hs_b := hdir_bdd s
            nlinarith [sq_nonneg δ]
    -- Step 1c: Combine Steps 1a and 1b to close `CauchySeq u_r_Lp`.
    have hM_ev : ∀ i : Fin 3, ∀ᶠ r in atTop,
        ∫ z in BR, (M_r r i z - M_u i z) ^ 2 < ε ^ 2 / 48 := fun i ↦ by
      have h := Metric.tendsto_atTop.mp (hM_conv i) (ε ^ 2 / 48) (by positivity)
      obtain ⟨N, hN⟩ := h
      filter_upwards [eventually_ge_atTop N] with r hr
      have h1 := hN r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact h1
    have hall : ∀ᶠ r in atTop, ∀ i : Fin 3,
        ∫ z in BR, (M_r r i z - M_u i z) ^ 2 < ε ^ 2 / 48 :=
      eventually_all.mpr hM_ev
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    refine ⟨N, fun r hr s hs ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm_sq : ‖u_r_Lp r - u_r_Lp s‖ ^ 2 = ∫ z in BR, ‖u_r r z - u_r s z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u_r_Lp r) (u_r_Lp s), (hu_r_lpR r).coeFn_toLp,
        (hu_r_lpR s).coeFn_toLp] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hsq_lt : ‖u_r_Lp r - u_r_Lp s‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_sq]
      have hint_d : ∀ i : Fin 3, IntegrableOn (fun z ↦ (u_r r z i - u_r s z i) ^ 2) BR volume :=
        fun i ↦
          ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont r)).sub
            ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp
              (hu_r_cont s))).pow 2).continuousOn.integrableOn_compact
            ((isCompact_closedBall (0 : Vec3) R).prod isCompact_Icc) |>.mono_set
            (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      have hint_e : ∀ i : Fin 3, IntegrableOn
          (fun z ↦ ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2) BR volume :=
        fun i ↦
          ((((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont r)).sub
            ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont s))).sub
            ((hM_r_cont r i).sub (hM_r_cont s i))).pow 2).continuousOn.integrableOn_compact
            ((isCompact_closedBall (0 : Vec3) R).prod isCompact_Icc)).mono_set
            (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      have hint_m : ∀ i : Fin 3,
          IntegrableOn (fun z ↦ (M_r r i z - M_r s i z) ^ 2) BR volume := fun i ↦
        ((((hM_r_cont r i).sub (hM_r_cont s i)).pow 2).continuousOn.integrableOn_compact
          ((isCompact_closedBall (0 : Vec3) R).prod isCompact_Icc)).mono_set
          (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      have hcoord_split : ∫ z in BR, ‖u_r r z - u_r s z‖ ^ 2 =
          ∑ i : Fin 3, ∫ z in BR, (u_r r z i - u_r s z i) ^ 2 := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_d i]
        refine setIntegral_congr_fun hBR_meas fun z _ ↦ ?_
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ by simp
      have hm_diff_le : ∀ i : Fin 3,
          ∫ z in BR, (M_r r i z - M_r s i z) ^ 2 < ε ^ 2 / 12 := fun i ↦ by
        have hint_mu : ∀ k, IntegrableOn (fun z ↦ (M_r k i z - M_u i z) ^ 2) BR volume :=
          fun k ↦ by
            have hrm : IntegrableOn (fun z ↦ (M_r k i z) ^ 2) BR volume :=
              (((hM_r_cont k i).pow 2).continuousOn.integrableOn_compact
                ((isCompact_closedBall (0 : Vec3) R).prod isCompact_Icc)).mono_set
                (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
            have hum : IntegrableOn (fun z ↦ (M_u i z) ^ 2) BR volume := by
              refine (integrableOn_const (C := (Real.sqrt E₀ * Cρ) ^ 2)
                (hs := hBR_fin.ne)).mono' ((hM_u_meas i).pow 2) ?_
              filter_upwards [ae_restrict_mem hBR_meas] with z hz
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have := pow_le_pow_left₀ (abs_nonneg _) (hM_u_bdd i z hz) 2
              rwa [sq_abs] at this
            refine ((hrm.const_mul 2).add (hum.const_mul 2)).mono'
              (((hM_r_cont k i).aestronglyMeasurable.sub (hM_u_meas i)).pow 2)
              (.of_forall fun z ↦ ?_)
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg (M_r k i z + M_u i z)]
        have hle : ∫ z in BR, (M_r r i z - M_r s i z) ^ 2 ≤
            (2 * ∫ z in BR, (M_r r i z - M_u i z) ^ 2) +
              (2 * ∫ z in BR, (M_r s i z - M_u i z) ^ 2) := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add ((hint_mu r).const_mul 2) ((hint_mu s).const_mul 2)]
          refine setIntegral_mono_on (hint_m i)
            (((hint_mu r).const_mul 2).add ((hint_mu s).const_mul 2)) hBR_meas fun z _ ↦ ?_
          nlinarith [sq_nonneg ((M_r r i z - M_u i z) + (M_r s i z - M_u i z))]
        linarith [hN r hr i, hN s hs i]
      rw [hcoord_split]
      have hterm_le : ∀ i : Fin 3, ∫ z in BR, (u_r r z i - u_r s z i) ^ 2 ≤
          (2 * ∫ z in BR, ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2) +
            (2 * ∫ z in BR, (M_r r i z - M_r s i z) ^ 2) := fun i ↦ by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hint_e i).const_mul 2) ((hint_m i).const_mul 2)]
        refine setIntegral_mono_on (hint_d i)
          (((hint_e i).const_mul 2).add ((hint_m i).const_mul 2)) hBR_meas fun z _ ↦ ?_
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) -
          (M_r r i z - M_r s i z))]
      have hsum_le : ∑ i : Fin 3, ∫ z in BR, (u_r r z i - u_r s z i) ^ 2 ≤
          2 * (∑ i : Fin 3, ∫ z in BR,
              ((u_r r z i - u_r s z i) - (M_r r i z - M_r s i z)) ^ 2) +
            2 * (∑ i : Fin 3, ∫ z in BR, (M_r r i z - M_r s i z) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hterm_le i
      have hm_sum_lt : ∑ i : Fin 3, ∫ z in BR, (M_r r i z - M_r s i z) ^ 2 <
          3 * (ε ^ 2 / 12) := by
        have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 3))
          (fun i _ ↦ hm_diff_le i)
        simpa using this
      linarith [hmoll_err r s, hδ_bound]
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at this
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hu_r_cauchy
  -- Step 2: Identify `v = u_LpR` by testing against `w = v - u_LpR`.
  let w : Lp Vec3 2 μR := v - u_LpR
  have h1 : Tendsto (fun r ↦ ⟪u_r_Lp r, w⟫) atTop (𝓝 ⟪v, w⟫) :=
    hv.inner tendsto_const_nhds
  have h2 : Tendsto (fun r ↦ ⟪u_r_Lp r, w⟫) atTop (𝓝 ⟪u_LpR, w⟫) := by
    let wfn : Spacetime3 → Vec3 := (w : Spacetime3 → Vec3)
    have hw_sq : Integrable (fun z ↦ ‖wfn z‖ ^ 2)
        ((volume.restrict (Metric.ball (0 : Vec3) R)).prod (volume.restrict (Set.Ioo 0 T))) := by
      rw [← hμR_prod]
      exact (Lp.memLp w).norm.integrable_sq
    have hw_slice_sq : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        Integrable (fun x ↦ ‖wfn (x, t)‖ ^ 2) (volume.restrict (Metric.ball (0 : Vec3) R)) :=
      hw_sq.prod_left_ae
    have hw_slice_meas : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        AEStronglyMeasurable (fun x ↦ wfn (x, t)) (volume.restrict (Metric.ball (0 : Vec3) R)) := by
      have : IsFiniteMeasure μR := ⟨by simp [μR, hBR_fin]⟩
      have hw_int : Integrable wfn
          ((volume.restrict (Metric.ball (0 : Vec3) R)).prod (volume.restrict (Set.Ioo 0 T))) := by
        rw [← hμR_prod]
        exact (Lp.memLp w).integrable one_le_two
      exact hw_int.prod_left_ae.mono fun _ ht ↦ ht.aestronglyMeasurable
    have hinner_r_eq : ∀ r, ⟪u_r_Lp r, w⟫ =
        ∫ t in Set.Ioo 0 T, ∫ x in Metric.ball (0 : Vec3) R, ⟪u_r r (x, t), wfn (x, t)⟫ := by
      intro r
      rw [L2.inner_def]
      have hcongr : ∫ z, ⟪u_r_Lp r z, wfn z⟫ ∂μR = ∫ z, ⟪u_r r z, wfn z⟫ ∂μR := by
        refine integral_congr_ae ?_
        filter_upwards [(hu_r_lpR r).coeFn_toLp] with z hz; rw [hz]
      rw [hcongr, hμR_prod]
      have hint : Integrable (fun z ↦ ⟪u_r r z, wfn z⟫)
          ((volume.restrict (Metric.ball (0 : Vec3) R)).prod (volume.restrict (Set.Ioo 0 T))) := by
        rw [← hμR_prod]
        exact integrable_inner_of_memLp_two (hu_r_lpR r) (Lp.memLp w)
      exact integral_prod_symm _ hint
    have hinner_u_eq : ⟪u_LpR, w⟫ =
        ∫ t in Set.Ioo 0 T, ∫ x in Metric.ball (0 : Vec3) R, ⟪u (x, t), wfn (x, t)⟫ := by
      rw [L2.inner_def]
      have hcongr : ∫ z, ⟪u_LpR z, wfn z⟫ ∂μR = ∫ z, ⟪u z, wfn z⟫ ∂μR := by
        refine integral_congr_ae ?_
        filter_upwards [hu_lpR.coeFn_toLp] with z hz; rw [hz]
      rw [hcongr, hμR_prod]
      have hint : Integrable (fun z ↦ ⟪u z, wfn z⟫)
          ((volume.restrict (Metric.ball (0 : Vec3) R)).prod (volume.restrict (Set.Ioo 0 T))) := by
        rw [← hμR_prod]
        exact integrable_inner_of_memLp_two hu_lpR (Lp.memLp w)
      exact integral_prod_symm _ hint
    simp_rw [hinner_r_eq, hinner_u_eq]
    have hdom_int : Integrable (fun t ↦ Real.sqrt E₀ *
        (1 + ∫ x in Metric.ball (0 : Vec3) R, ‖wfn (x, t)‖ ^ 2))
        (volume.restrict (Set.Ioo 0 T)) :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hw_sq.integral_prod_right).const_mul _
    refine tendsto_integral_of_dominated_convergence
      (bound := fun t ↦ Real.sqrt E₀ * (1 + ∫ x in Metric.ball (0 : Vec3) R, ‖wfn (x, t)‖ ^ 2))
      (fun r ↦ ?_) hdom_int (fun r ↦ ?_) ?_
    · have hint : Integrable (fun z ↦ ⟪u_r r z, wfn z⟫)
          ((volume.restrict (Metric.ball (0 : Vec3) R)).prod (volume.restrict (Set.Ioo 0 T))) := by
        rw [← hμR_prod]
        exact integrable_inner_of_memLp_two (hu_r_lpR r) (Lp.memLp w)
      exact hint.integral_prod_right.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_slice_sq, hw_slice_meas]
        with t ht hsq hmeas
      rw [Real.norm_eq_abs]
      have hwt_lp : MemLp ((Metric.ball (0 : Vec3) R).indicator fun x ↦ wfn (x, t)) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm
          ((aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hmeas)).mpr ?_
        have hrew : (fun x ↦ ‖(Metric.ball (0 : Vec3) R).indicator (fun x ↦ wfn (x, t)) x‖ ^ 2) =
            (Metric.ball (0 : Vec3) R).indicator (fun x ↦ ‖wfn (x, t)‖ ^ 2) := by
          ext x
          by_cases hx : x ∈ Metric.ball (0 : Vec3) R <;> simp [hx]
        rw [hrew]
        exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hsq
      have hu_sl : MemLp (fun x ↦ u_r r (x, t)) 2 volume := by
        refine ((hu_r_cont r).comp
          (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact
          ((Finset.range (φ r)).isCompact_biUnion fun k _ ↦ (he_prop k).2.1) fun x hx ↦ ?_
        by_contra hnot
        have h0 : u_r r (x, t) = 0 := Finset.sum_eq_zero fun k hk ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Set.mem_biUnion hk hm), smul_zero]
        exact hx h0
      have hcs := abs_real_inner_le_norm (hu_sl.toLp _) (hwt_lp.toLp _)
      have h1 : ⟪hu_sl.toLp _, hwt_lp.toLp _⟫ =
          ∫ x in Metric.ball (0 : Vec3) R, ⟪u_r r (x, t), wfn (x, t)⟫ := by
        rw [L2.inner_def, ← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [hu_sl.coeFn_toLp, hwt_lp.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
        by_cases hx : x ∈ Metric.ball (0 : Vec3) R <;> simp [hx]
      have h2 : ‖hu_sl.toLp _‖ ≤ Real.sqrt E₀ := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
        have hcongr : ∫ x, ‖hu_sl.toLp _ x‖ ^ 2 = ∫ x, ‖u_r r (x, t)‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hu_sl.coeFn_toLp] with x hx; rw [hx]
        rw [hcongr, ← hc_norm (φ r) t]
        exact hc_bdd (φ r) t (Ioo_subset_Icc_self ht).1
      have h3 : ‖hwt_lp.toLp _‖ ≤ 1 + ∫ x in Metric.ball (0 : Vec3) R, ‖wfn (x, t)‖ ^ 2 := by
        have hsqw : ‖hwt_lp.toLp _‖ ^ 2 = ∫ x in Metric.ball (0 : Vec3) R, ‖wfn (x, t)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def,
            ← integral_indicator Metric.isOpen_ball.measurableSet]
          simp_rw [real_inner_self_eq_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [hwt_lp.coeFn_toLp] with x hx
          rw [hx]
          by_cases hxb : x ∈ Metric.ball (0 : Vec3) R <;> simp [hxb]
        nlinarith [sq_nonneg (‖hwt_lp.toLp _‖ - 1)]
      rw [h1] at hcs
      exact hcs.trans (mul_le_mul h2 h3 (norm_nonneg _) (Real.sqrt_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_slice_sq, hw_slice_meas]
        with t ht hsq hmeas
      let wt : Vec3 → Vec3 := (Metric.ball (0 : Vec3) R).indicator fun x ↦ wfn (x, t)
      have hwt_lp : MemLp wt 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm
          ((aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hmeas)).mpr ?_
        have hrew : (fun x ↦ ‖wt x‖ ^ 2) =
            (Metric.ball (0 : Vec3) R).indicator (fun x ↦ ‖wfn (x, t)‖ ^ 2) := by
          ext x
          by_cases hx : x ∈ Metric.ball (0 : Vec3) R <;> simp [wt, hx]
        rw [hrew]
        exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hsq
      have hrew_r : ∀ r, ∫ x in Metric.ball (0 : Vec3) R, ⟪u_r r (x, t), wfn (x, t)⟫ =
          ∫ x, ⟪u_r r (x, t), wt x⟫ := fun r ↦ by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Metric.ball (0 : Vec3) R <;> simp [wt, hx]
      have hrew_u : ∫ x in Metric.ball (0 : Vec3) R, ⟪u (x, t), wfn (x, t)⟫ =
          ∫ x, ⟪u (x, t), wt x⟫ := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Metric.ball (0 : Vec3) R <;> simp [wt, hx]
      simp_rw [hrew_r, hrew_u]
      exact (hu_weak wt hwt_lp).tendsto_at (Ioo_subset_Icc_self ht)
  have hv_eq : v = u_LpR := by
    have hinner_eq : ⟪v, w⟫ = ⟪u_LpR, w⟫ := tendsto_nhds_unique h1 h2
    have h0 : ⟪w, w⟫ = 0 := by
      dsimp only [w]
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  rw [hv_eq] at hv
  have hnorm_tend : Tendsto (fun r ↦ ‖u_r_Lp r - u_LpR‖ ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun r ↦ u_r_Lp r - u_LpR) atTop (𝓝 (u_LpR - u_LpR)) :=
      hv.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa using hsub.norm.pow 2
  refine hnorm_tend.congr fun r ↦ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (u_r_Lp r) u_LpR, (hu_r_lpR r).coeFn_toLp, hu_lpR.coeFn_toLp]
    with z h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-! ### 3. Main Galerkin limit theorem -/

/-- Complete compactness and limit extraction for 3D incompressible Navier–Stokes Galerkin
approximations on $\mathbb{R}^3 \times (0, T)$. -/
theorem exists_galerkin_limit {T : ℝ} (hT : 0 < T) {u₀ : Vec3 → Vec3}
    (hu₀_lp : MemLp u₀ 2 volume) (hu₀_div : IsDistributionalDivFreeOn Set.univ u₀)
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    (he_comp : ∀ u : Vec3 → Vec3, MemLp u 2 volume → IsDistributionalDivFreeOn Set.univ u →
      (∀ k, ∫ x, ⟪u x, e k x⟫ = 0) → u =ᵐ[volume] 0)
    {c : ℕ → ℕ → ℝ → ℝ}
    (hc_zero : ∀ m k t, m ≤ k → c m k t = 0)
    (hc_cont : ∀ m k, Continuous (c m k))
    (hc_init : ∀ m k, k < m → c m k 0 = ∫ x, ⟪u₀ x, e k x⟫)
    (hc_norm : ∀ m t, ∑ k ∈ Finset.range m, c m k t ^ 2 =
      ∫ x, ‖∑ k ∈ Finset.range m, c m k t • e k x‖ ^ 2)
    (hc_bdd : ∀ m t, 0 ≤ t →
      ∑ k ∈ Finset.range m, c m k t ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2)
    (hc_energy : ∀ m, ∀ t ∈ Set.Icc 0 T,
      (∑ k ∈ Finset.range m, c m k t ^ 2) +
        2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 t,
          velGradNormSq (spatialVelGrad
            (fun w ↦ ∑ k ∈ Finset.range m, c m k w.2 • e k w.1) z) =
      ∑ k ∈ Finset.range m, c m k 0 ^ 2)
    (hc_grad : ∀ m z i j,
      spatialVelGrad (fun w ↦ ∑ k ∈ Finset.range m, c m k w.2 • e k w.1) z i j =
        ∑ k ∈ Finset.range m, c m k z.2 * ∇ (fun y ↦ e k y i) z.1 j)
    (hc_equi : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ m : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        |c m k t - c m k s| ≤ C * (Real.sqrt |t - s| + |t - s|)) :
    let u_gal : ℕ → Spacetime3 → Vec3 := fun m z ↦
      ∑ k ∈ Finset.range m, c m k z.2 • e k z.1
    ∃ (φ : ℕ → ℕ) (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3),
      StrictMono φ ∧
      AEStronglyMeasurable u (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (fun x ↦ u (x, t)) 2 volume ∧
        (∫ x, ‖u (x, t)‖ ^ 2) ≤ ∫ x, ‖u₀ x‖ ^ 2) ∧
      ((fun x ↦ u (x, 0)) =ᵐ[volume] u₀) ∧
      (∀ v : Vec3 → Vec3, MemLp v 2 volume →
        TendstoUniformlyOn (fun r t ↦ ∫ x, ⟪u_gal (φ r) (x, t), v x⟫)
          (fun t ↦ ∫ x, ⟪u (x, t), v x⟫) atTop (Set.Icc 0 T)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (G z)) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
      (∀ i j, AEStronglyMeasurable (fun z ↦ G z i j)
        (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) ∧
      (∀ H : Spacetime3 → VelGrad3,
        (∀ i j, AEStronglyMeasurable (fun z ↦ H z i j)
          (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) →
        IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Set.Ioo 0 T) volume →
        Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
            velGradPairing (spatialVelGrad (u_gal (φ r)) z) (H z))
          atTop (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (H z)))) ∧
      (∀ R : ℝ, 0 < R →
        Tendsto (fun r ↦ ∫ z in Metric.ball (0 : Vec3) R ×ˢ Set.Ioo 0 T,
          ‖u_gal (φ r) z - u z‖ ^ 2) atTop (𝓝 0)) := by
  intro u_gal
  let E₀ : ℝ := ∫ x, ‖u₀ x‖ ^ 2
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨φ, c_lim, G, hφ_mono, hc_unif, hc_lim_cont, hc_lim_init, hc_lim_bdd,
      hG_int, hG_meas, hG_weak⟩ :=
    exists_galerkin_subseq hT he_prop hc_zero hc_cont hc_init hc_bdd hc_energy hc_equi
  obtain ⟨u, u_slice, hu_meas, hu_lpQ, hu_slice_ae, hu_norm, hu_inner, hu_mem, hu0_ae⟩ :=
    exists_joint_measurable_series_limit hT hu₀_lp hu₀_div he_prop he_orth he_comp
      hc_lim_cont hc_lim_init hc_lim_bdd
  have hu_slice_lp : ∀ t ∈ Set.Icc 0 T,
      MemLp (fun x ↦ u (x, t)) 2 volume ∧ (∫ x, ‖u (x, t)‖ ^ 2) ≤ E₀ := fun t ht ↦ by
    refine ⟨(Lp.memLp (u_slice t)).ae_eq (hu_slice_ae t ht).symm, ?_⟩
    have hcongr : ∫ x, ‖u (x, t)‖ ^ 2 = ‖u_slice t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hu_slice_ae t ht] with x hx; rw [hx]
    rw [hcongr]
    exact hu_norm t ht
  have hu_weak : ∀ v : Vec3 → Vec3, MemLp v 2 volume →
      TendstoUniformlyOn (fun r t ↦ ∫ x, ⟪u_gal (φ r) (x, t), v x⟫)
        (fun t ↦ ∫ x, ⟪u (x, t), v x⟫) atTop (Set.Icc 0 T) := fun v hv ↦ by
    have h1 := tendstoUniformlyOn_inner_of_modes he_prop he_orth
      (c_seq := fun r ↦ c (φ r)) (m_seq := φ) hφ_mono.tendsto_atTop
      hc_unif (fun r t ht ↦ hc_bdd (φ r) t ht.1) hu_norm hu_inner hu_mem hv
    refine h1.congr_right fun t ht ↦ ?_
    refine integral_congr_ae ?_
    filter_upwards [hu_slice_ae t ht] with x hx; rw [hx]
  have hstrong : ∀ R : ℝ, 0 < R →
      Tendsto (fun r ↦ ∫ z in Metric.ball (0 : Vec3) R ×ˢ Set.Ioo 0 T,
        ‖u_gal (φ r) z - u z‖ ^ 2) atTop (𝓝 0) := fun R hR ↦
    tendsto_l2_ball_of_mollifier hT hE₀ he_prop hc_cont hc_norm hc_bdd hc_energy hc_grad
      hu_lpQ hu_weak
  exact ⟨φ, u, G, hφ_mono, hu_meas, hu_slice_lp, hu0_ae, hu_weak,
    hG_int, hG_meas, hG_weak, hstrong⟩

end IncompressibleNavierStokes

end
