module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyBasis

/-!
# Unconditional Wavelet Basis Expansion of `PolydiscHardy p d` over `ℂ`, `ℝ`, and General `𝕜`

This module derives the normalized quasi-normed unconditional wavelet basis of `PolydiscHardy p d`
for `0 < p ≤ 1` and `1 ≤ d` from the $d$-dimensional square-function equivalence in
`PolydiscHardyBasis`:

1. **Quasi-normed space bridge & boundary integral formula** (`polydiscHardy_isQuasiNormedSpace`,
   `norm_sum_polyWavVec_rpow_eq_integral`, `exists_polyWavSqFun_equiv`,
   `exists_norm_polyWavVec_equiv`).
2. **Uniform unconditional multiplier bound** (`exists_polyWav_multiplier_bound`) lifted from
   wavelet polynomials to all of `PolydiscHardy p d` via Taylor approximation of radial dilations.
3. **Unconditional wavelet series expansion** (`hasSum_polyWavVec`) via monotone/dominated
   convergence and completeness of `PolydiscHardy p d`.
4. **Normalized unconditional basis over `ℂ`, `ℝ`, and general `RCLike 𝕜`** (`polyWavBasisComplex`,
   `polyWavBasisK`, `isNormalizedQuasiUnconditionalBasis_polyWavBasisK`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore PolydiscHardyWavelet PolydiscHardyLower PolydiscHardyUpper PolydiscHardyBasis

namespace PolydiscHardyExpansion

/-! ### Section 3: Unconditional Wavelet Basis over `ℂ`, `ℝ`, and General `𝕜` -/

section UnconditionalBasis

private lemma isBounded_iff_norm_le_aux {p : ℝ} {d : ℕ} [Fact (0 < p)] {K : ℝ} (hK : 0 ≤ K)
    (hadd : ∀ f g : PolydiscHardy p d, ‖f + g‖ ≤ K * (‖f‖ + ‖g‖))
    (s : Set (PolydiscHardy p d)) :
    Bornology.IsBounded s ↔ ∃ R : ℝ, ∀ f ∈ s, ‖f‖ ≤ R := by
  rw [PolydiscHardy.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
    · exact ⟨0, by simp⟩
    · refine ⟨K * (C + ‖f₀‖), fun f hf ↦ ?_⟩
      have hEq : f = (f - f₀) + f₀ := by abel
      calc
        ‖f‖ = ‖(f - f₀) + f₀‖ := by rw [← hEq]
        _ ≤ K * (‖f - f₀‖ + ‖f₀‖) := hadd (f - f₀) f₀
        _ ≤ K * (C + ‖f₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hC f hf f₀ hf₀) le_rfl) hK
  · rintro ⟨R, hR⟩
    refine ⟨K * (R + R), fun f hf g hg ↦ ?_⟩
    have hEq : f - g = f + (-g) := by abel
    calc
      ‖f - g‖ = ‖f + (-g)‖ := by rw [hEq]
      _ ≤ K * (‖f‖ + ‖-g‖) := hadd f (-g)
      _ = K * (‖f‖ + ‖g‖) := by rw [PolydiscHardy.norm_neg]
      _ ≤ K * (R + R) := mul_le_mul_of_nonneg_left (add_le_add (hR f hf) (hR g hg)) hK

/-- For `0 < p ≤ 1` and `𝕜 ∈ {ℝ, ℂ}` acting via `NormedAlgebra 𝕜 ℂ`, `PolydiscHardy p d` is a
`2 ^ (1 / p - 1)`-quasi-normed space over `𝕜`. -/
theorem polydiscHardy_isQuasiNormedSpace (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)]
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (hp1 : p ≤ 1) :
    NormedSpace.IsQuasiNormedSpace 𝕜 (PolydiscHardy p d) ((2 : ℝ) ^ (1 / p - 1)) := by
  have hp : 0 < p := Fact.out
  have hK1 : 1 ≤ (2 : ℝ) ^ (1 / p - 1) :=
    Real.one_le_rpow one_le_two (sub_nonneg.mpr ((one_le_div hp).mpr hp1))
  exact (NormedSpace.isQuasiNormedSpace_iff _ _ _).mpr
    ⟨hK1, PolydiscHardy.norm_nonneg, fun _ ↦ PolydiscHardy.norm_eq_zero,
      PolydiscHardy.norm_algebraMap_smul, PolydiscHardy.norm_add_le hp1,
      PolydiscHardy.uniformity_hasBasis,
      isBounded_iff_norm_le_aux (zero_le_one.trans hK1) (PolydiscHardy.norm_add_le hp1)⟩

/-- Exact boundary integral formula for the $p$-th power norm of any finite wavelet sum in
`PolydiscHardy p d`. -/
theorem norm_sum_polyWavVec_rpow_eq_integral {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → ℂ) :
    ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p =
      ∫ θ, ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p ∂(polydiscTorusMeasure d) := by
  have hp : 0 < p := Fact.out
  let g : PolydiscHardy p d := ∑ e ∈ S, c e • polyWavVec p d e
  have hg_apply : ∀ z ∈ unitPolydisc d, g z = polyWavSum S c z := by
    intro z hz
    have hgen : ∀ T : Finset (PolyWavIdx d),
        (∑ e ∈ T, c e • polyWavVec p d e) z = polyWavSum T c z := fun T ↦ by
      classical
      induction T using Finset.induction_on with
      | empty => simp [polyWavSum_def]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, PolydiscHardy.add_apply, PolydiscHardy.smul_apply,
          polyWavVec_apply_of_mem a hz, ih, polyWavSum_def, polyWavSum_def, Finset.sum_insert ha,
          smul_eq_mul, mul_comm]
    exact hgen S
  have hlim1 : Tendsto (fun r : ℝ ↦ polydiscRadialMean p g (fun _ ↦ r))
      (𝓝[<] (1 : ℝ)) (𝓝 (‖g‖ ^ p)) :=
    PolydiscHardy.tendsto_polydiscRadialMean_diag g
  have hcompact : IsCompact (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn
    ((continuous_polyWavSum S c).norm.rpow_const fun _ ↦ Or.inr hp.le).continuousOn
  set M : ℝ := max B 0
  have hB_le : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖polyWavSum S c z‖ ^ p ≤ M := fun z hz ↦ by
    have hmem : z ∈ Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) 1 := fun i _ ↦ by
      simpa [Metric.mem_closedBall] using hz i
    have h1 := hB z hmem
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] at h1
    exact h1.trans (le_max_left B 0)
  have hlim2 : Tendsto (fun r : ℝ ↦ polydiscRadialMean p g (fun _ ↦ r))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, ‖polyWavSum S c (fun i ↦ circleChar (θ i))‖ ^ p ∂(polydiscTorusMeasure d))) := by
    have hev : (fun r : ℝ ↦ polydiscRadialMean p g (fun _ ↦ r)) =ᶠ[𝓝[<] (1 : ℝ)]
        (fun r : ℝ ↦ ∫ θ, ‖polyWavSum S c (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ p
          ∂(polydiscTorusMeasure d)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [hg_apply _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr.1.le, hr.2⟩) θ)]
    refine Filter.Tendsto.congr' hev.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrable_const M) (Eventually.of_forall fun θ ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
      exact (((continuous_polyWavSum S c).comp
        (continuous_polydiscRadialPoint (fun _ ↦ r))).norm.rpow_const fun _ ↦
          Or.inr hp.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine hB_le _ fun i ↦ ?_
      rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hr.1.le]
      exact hr.2.le
    · have harg : Tendsto (fun r : ℝ ↦ polydiscRadialPoint (fun _ ↦ r) θ)
          (𝓝[<] (1 : ℝ)) (𝓝 (fun i ↦ circleChar (θ i))) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar (θ i)) (𝓝 (1 : ℝ))
            (𝓝 ((1 : ℂ) * circleChar (θ i))) :=
          (Complex.continuous_ofReal.mul continuous_const).tendsto 1
        simpa only [polydiscRadialPoint_apply, circleChar_def, one_mul] using
          h1.mono_left nhdsWithin_le_nhds
      exact (((continuous_polyWavSum S c).norm.rpow_const fun _ ↦ Or.inr hp.le).tendsto _).comp
        harg
  exact tendsto_nhds_unique hlim1 hlim2

/-- Two-sided $L^p$ square-function norm equivalence on finite wavelet sums in `PolydiscHardy p d`
for `0 < p ≤ 1`. -/
theorem exists_polyWavSqFun_equiv {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p ≤ 1) :
    ∃ (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ (S : Finset (PolyWavIdx d)) (c : PolyWavIdx d → ℂ),
        A * (∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure d)) ≤
          ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p ∧
        ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p ≤
          B * (∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure d)) := by
  have hp0 : 0 < p := Fact.out
  have hp2 : p < 2 := hp1.trans_lt (by norm_num)
  obtain ⟨C, hC_pos, hC⟩ := exists_integral_polyWavSqFun_rpow_le hp0 hp2 d
  refine ⟨C⁻¹, wavLowerConst p ^ d, inv_pos.mpr hC_pos,
    pow_pos (wavLowerConst_pos hp0) d, fun S c ↦ ?_⟩
  rw [norm_sum_polyWavVec_rpow_eq_integral S c]
  constructor
  · rw [inv_mul_le_iff₀ hC_pos]
    exact hC S c
  · exact integral_norm_polyWavSum_rpow_le hp0 hp1 d S c

/-- Exact $p$-th power square-function integral of a single wavelet. -/
theorem integral_polyWavSqFun_singleton {p : ℝ} {d : ℕ} (hp0 : 0 < p) (e : PolyWavIdx d) :
    ∫ t, polyWavSqFun {e} (fun _ ↦ (1 : ℂ)) t ^ p ∂(cubeMeasure d) =
      (polyWavScaleLen e : ℝ) ^ (p / 2 - 1) := by
  have hpt : ∀ t : Fin d → ℝ,
      polyWavSqFun {e} (fun _ ↦ (1 : ℂ)) t ^ p =
        (polyWavBox e).indicator (fun _ ↦ (polyWavScaleLen e : ℝ) ^ (p / 2)) t := fun t ↦ by
    rw [polyWavSqFun_def, polyWavSqFunSq_def]
    by_cases ht : t ∈ polyWavBox e
    · simp only [Finset.sum_singleton, Set.indicator_of_mem ht, norm_one, one_pow, mul_one]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (polyWavScaleLen_cast_pos e).le]
      congr 1; ring
    · simp only [Finset.sum_singleton, Set.indicator_of_notMem ht, Real.sqrt_zero,
        Real.zero_rpow hp0.ne']
  simp_rw [hpt]
  rw [integral_indicator_const _ (measurableSet_polyWavBox e), smul_eq_mul,
    Measure.real, cubeMeasure_polyWavBox_toReal e, one_div,
    ← Real.rpow_neg_one (polyWavScaleLen e : ℝ),
    ← Real.rpow_add (polyWavScaleLen_cast_pos e)]
  congr 1; ring

/-- Two-sided norm equivalence `‖polyWavVec p d e‖ ≍ (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p)`. -/
theorem exists_norm_polyWavVec_equiv {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p ≤ 1) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ e : PolyWavIdx d,
      c₁ * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p) ≤ ‖polyWavVec p d e‖ ∧
      ‖polyWavVec p d e‖ ≤ c₂ * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨A, B, hA_pos, hB_pos, hAB⟩ := exists_polyWavSqFun_equiv (p := p) d hp1
  refine ⟨A ^ (1 / p), B ^ (1 / p), Real.rpow_pos_of_pos hA_pos _,
    Real.rpow_pos_of_pos hB_pos _, fun e ↦ ?_⟩
  have h1 := hAB {e} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, one_smul, integral_polyWavSqFun_singleton hp0 e] at h1
  have hexp : (p / 2 - 1) * (1 / p) = 1 / 2 - 1 / p := by field_simp [hp0.ne']
  have hpow : ∀ x : ℝ, 0 < x →
      (x * (polyWavScaleLen e : ℝ) ^ (p / 2 - 1)) ^ (1 / p) =
        x ^ (1 / p) * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p) := fun x hx ↦ by
    rw [Real.mul_rpow hx.le (Real.rpow_nonneg (polyWavScaleLen_cast_pos e).le _),
      ← Real.rpow_mul (polyWavScaleLen_cast_pos e).le, hexp]
  have hnorm_id : (‖polyWavVec p d e‖ ^ p) ^ (1 / p) = ‖polyWavVec p d e‖ := by
    rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  constructor
  · rw [← hpow A hA_pos, ← hnorm_id]
    exact Real.rpow_le_rpow
      (mul_nonneg hA_pos.le (Real.rpow_nonneg (polyWavScaleLen_cast_pos e).le _))
      h1.1 (by positivity)
  · rw [← hpow B hB_pos, ← hnorm_id]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) h1.2 (by positivity)

theorem norm_polyWavVec_pos {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp1 : p ≤ 1) (e : PolyWavIdx d) :
    0 < ‖polyWavVec p d e‖ := by
  obtain ⟨c₁, _, hc₁, _, h⟩ := exists_norm_polyWavVec_equiv (p := p) d hp1
  exact lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (polyWavScaleLen_cast_pos e) _)) (h e).1

/-- Every radial dilation `radDil hr0 hr1 f` can be approximated arbitrarily closely in
`PolydiscHardy p d` by a finite linear combination of analytic wavelets `polyWavVec p d e`. -/
private lemma exists_polyWavSum_approx_dilate {p : ℝ} {d : ℕ} [Fact (0 < p)] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (f : PolydiscHardy p d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (PolyWavIdx d)) (a : PolyWavIdx d → ℂ),
      ‖PolydiscHardy.radDil hr0 hr1 f - ∑ e ∈ T, a e • polyWavVec p d e‖ < ε := by
  classical
  have hp0 : 0 < p := Fact.out
  set ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  set q : ℝ := r / ρ
  have hq0 : 0 ≤ q := div_nonneg hr0 hρ0.le
  have hq1 : q < 1 := (div_lt_one hρ0).mpr hrρ
  set M : ℝ := (((1 + ρ) / (1 - ρ)) ^ d) ^ (1 / p) * ‖f‖
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (Real.rpow_nonneg (pow_nonneg
      (div_nonneg (by linarith) (sub_pos.mpr hρ1).le) d) _) (PolydiscHardy.norm_nonneg f)
  have hsub_ρ : (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) ρ) ⊆ unitPolydisc d :=
    fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ ρ).trans_lt hρ1
  have hbd_sphere : ∀ ζ ∈ Set.univ.pi (fun _ : Fin d ↦ Metric.sphere (0 : ℂ) ρ), ‖f ζ‖ ≤ M :=
    fun ζ hζ ↦ PolydiscHardy.norm_eval_le_of_le f hρ0.le hρ1 fun i ↦ by
      have hi := hζ i trivial
      rw [mem_sphere_zero_iff_norm] at hi
      exact hi.le
  have hcauchy : ∀ α : Fin d → ℕ,
      ‖PolydiscHardy.taylorCoeffCLM p d α (PolydiscHardy.radDil hr0 hr1 f)‖ ≤
        M * ∏ j : Fin d, q ^ α j := fun α ↦ by
    rw [PolydiscHardy.taylorCoeffCLM_dilate hr0 hr1 f α, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    have hc := Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc d) f.differentiableOn
      (c := (0 : Fin d → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub_ρ hbd_sphere α
    rw [← PolydiscHardy.taylorCoeffCLM_apply p d α f] at hc
    calc
      r ^ (∑ j : Fin d, α j) * ‖PolydiscHardy.taylorCoeffCLM p d α f‖
          ≤ r ^ (∑ j : Fin d, α j) * (M * ∏ j : Fin d, (ρ⁻¹) ^ α j) :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg hr0 _)
      _ = M * (∏ j : Fin d, r ^ α j * (ρ⁻¹) ^ α j) := by
            rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]; ring
      _ = M * ∏ j : Fin d, q ^ α j := by
            congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp only [q]; rw [← mul_pow, div_eq_mul_inv]
  have hsumm_q : Summable (fun α : Fin d → ℕ ↦ ∏ j : Fin d, q ^ α j) := by
    refine summable_of_sum_le (c := ((1 - q)⁻¹) ^ d)
      (fun α ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg hq0 _) fun S ↦ ?_
    let N : ℕ := 1 + S.sup fun α ↦ Finset.univ.sup α
    have hSsub : S ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N) := fun α hα ↦ by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      have h1 : α j ≤ Finset.univ.sup α := Finset.le_sup (f := α) (Finset.mem_univ j)
      have h2 : Finset.univ.sup α ≤ S.sup fun β ↦ Finset.univ.sup β :=
        Finset.le_sup (f := fun β : Fin d → ℕ ↦ Finset.univ.sup β) hα
      omega
    calc
      ∑ α ∈ S, ∏ j : Fin d, q ^ α j
          ≤ ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N), ∏ j : Fin d, q ^ α j :=
            Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ ↦
              Finset.prod_nonneg fun j _ ↦ pow_nonneg hq0 _
      _ = ∏ _j : Fin d, ∑ n ∈ Finset.range N, q ^ n := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _j : Fin d, (1 - q)⁻¹ := Finset.prod_le_prod₀
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _)
            (fun _ _ ↦ (hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum (Finset.range N)
              (fun _ _ ↦ pow_nonneg hq0 _) |>.trans_eq
                (hasSum_geometric_of_lt_one hq0 hq1).tsum_eq)
      _ = ((1 - q)⁻¹) ^ d := by simp
  have hsumm_M : Summable (fun α : Fin d → ℕ ↦ M * ∏ j : Fin d, q ^ α j) := hsumm_q.mul_left M
  set Tsum : ℝ := ∑' α : Fin d → ℕ, M * ∏ j : Fin d, q ^ α j
  have htend := hsumm_M.hasSum
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Metric.ball_mem_nhds Tsum (half_pos hε)))
  have htail : Tsum - ∑ α ∈ S, M * ∏ j : Fin d, q ^ α j < ε / 2 := by
    have h1 := Metric.mem_ball.mp (hS S le_rfl)
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  let P : PolydiscHardy p d :=
    ∑ α ∈ S, PolydiscHardy.taylorCoeffCLM p d α (PolydiscHardy.radDil hr0 hr1 f) •
      PolydiscHardy.monomial p d α
  have hP_diff : ∀ z ∈ unitPolydisc d, ‖(PolydiscHardy.radDil hr0 hr1 f - P) z‖ ≤ ε / 2 := by
    intro z hz
    have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
    let w : Fin d → ℂ := fun i ↦ (r : ℂ) * z i
    have hw_ball : w ∈ Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) ρ := fun i _ ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (hzi i).le).trans_lt hrρ
    have hhas := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc d) f.differentiableOn
      (c := (0 : Fin d → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub_ρ hw_ball
    let g_z : (Fin d → ℕ) → ℂ := fun α ↦
      PolydiscHardy.taylorCoeffCLM p d α (PolydiscHardy.radDil hr0 hr1 f) * ∏ j : Fin d, z j ^ α j
    have hhas_g : HasSum g_z (PolydiscHardy.radDil hr0 hr1 f z) := by
      rw [PolydiscHardy.radDil_apply_of_mem hr0 hr1 f hz]
      refine hhas.congr_fun fun α ↦ ?_
      dsimp only [g_z, w]
      rw [PolydiscHardy.taylorCoeffCLM_dilate hr0 hr1 f α, PolydiscHardy.taylorCoeffCLM_apply]
      simp only [Pi.zero_apply, sub_zero, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      ring
    have hPz : P z = ∑ α ∈ S, g_z α := by
      have hgen : ∀ U : Finset (Fin d → ℕ),
          (∑ α ∈ U, PolydiscHardy.taylorCoeffCLM p d α (PolydiscHardy.radDil hr0 hr1 f) •
            PolydiscHardy.monomial p d α) z = ∑ α ∈ U, g_z α := fun U ↦ by
        induction U using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PolydiscHardy.add_apply,
            PolydiscHardy.smul_apply, PolydiscHardy.monomial_apply_of_mem a hz, ih]
      exact hgen S
    have hlim_norm : Tendsto (fun U : Finset (Fin d → ℕ) ↦ ‖(∑ α ∈ U, g_z α) - P z‖)
        atTop (𝓝 ‖(PolydiscHardy.radDil hr0 hr1 f - P) z‖) := by
      rw [PolydiscHardy.sub_apply]
      exact (Filter.Tendsto.sub hhas_g tendsto_const_nhds).norm
    refine le_of_tendsto hlim_norm (Filter.eventually_atTop.mpr ⟨S, fun U hSU ↦ ?_⟩)
    rw [hPz, ← Finset.sum_sdiff hSU, add_sub_cancel_right]
    calc
      ‖∑ α ∈ U \ S, g_z α‖ ≤ ∑ α ∈ U \ S, ‖g_z α‖ := norm_sum_le _ _
      _ ≤ ∑ α ∈ U \ S, M * ∏ j : Fin d, q ^ α j := Finset.sum_le_sum fun α _ ↦ by
            dsimp only [g_z]
            rw [norm_mul, norm_prod]
            calc
              ‖PolydiscHardy.taylorCoeffCLM p d α (PolydiscHardy.radDil hr0 hr1 f)‖ *
                  ∏ j : Fin d, ‖z j ^ α j‖
                  ≤ ‖PolydiscHardy.taylorCoeffCLM p d α (PolydiscHardy.radDil hr0 hr1 f)‖ * 1 :=
                    mul_le_mul_of_nonneg_left
                      (Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _)
                        fun j _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hzi j).le)
                      (norm_nonneg _)
              _ ≤ M * ∏ j : Fin d, q ^ α j := by rw [mul_one]; exact hcauchy α
      _ = (∑ α ∈ U, M * ∏ j : Fin d, q ^ α j) - ∑ α ∈ S, M * ∏ j : Fin d, q ^ α j := by
            rw [← Finset.sum_sdiff hSU, add_sub_cancel_right]
      _ ≤ Tsum - ∑ α ∈ S, M * ∏ j : Fin d, q ^ α j := by
            refine sub_le_sub_right (hsumm_M.sum_le_tsum U fun α _ ↦
              mul_nonneg hM0 (Finset.prod_nonneg fun j _ ↦ pow_nonneg hq0 _)) _
      _ ≤ ε / 2 := htail.le
  have hnorm_le : ‖PolydiscHardy.radDil hr0 hr1 f - P‖ ≤ ε / 2 := by
    have hrpow : ‖PolydiscHardy.radDil hr0 hr1 f - P‖ ^ p ≤ (ε / 2) ^ p := by
      rw [PolydiscHardy.norm_rpow_eq_iSup]
      have : Nonempty {s : Fin d → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
        ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
      refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
      rw [polydiscRadialMean_def]
      calc
        ∫ θ, ‖(PolydiscHardy.radDil hr0 hr1 f - P) (polydiscRadialPoint s θ)‖ ^ p
            ∂(polydiscTorusMeasure d)
            ≤ ∫ _θ, (ε / 2) ^ p ∂(polydiscTorusMeasure d) := by
              refine integral_mono ?_ (integrable_const _) fun θ ↦
                Real.rpow_le_rpow (norm_nonneg _)
                  (hP_diff _ (polydiscRadialPoint_mem_unitPolydisc hs θ)) hp0.le
              exact (((PolydiscHardy.radDil hr0 hr1 f - P).continuousOn.comp_continuous
                (continuous_polydiscRadialPoint s)
                (polydiscRadialPoint_mem_unitPolydisc hs)).norm.rpow_const fun _ ↦
                  Or.inr hp0.le).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
        _ = (ε / 2) ^ p := by simp
    calc
      ‖PolydiscHardy.radDil hr0 hr1 f - P‖
          = (‖PolydiscHardy.radDil hr0 hr1 f - P‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne',
              Real.rpow_one]
      _ ≤ ((ε / 2) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) hrpow
              (by positivity)
      _ = ε / 2 := by
            rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  let T : Finset (PolyWavIdx d) := S.biUnion polyWavIdxOfMode
  let a : PolyWavIdx d → ℂ := fun e ↦
    ∑ α ∈ S, PolydiscHardy.taylorCoeffCLM p d α (PolydiscHardy.radDil hr0 hr1 f) *
      (polyWavCoeff e α : ℂ)
  have hP_eq : P = ∑ e ∈ T, a e • polyWavVec p d e := by
    dsimp only [P, a]
    simp_rw [monomial_eq_sum_polyWavVec p d, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    exact Finset.sum_subset (Finset.subset_biUnion_of_mem polyWavIdxOfMode hα)
      fun e _ he ↦ by rw [polyWavCoeff_eq_zero_of_notMem_mode he]; simp
  refine ⟨T, a, ?_⟩
  rw [← hP_eq]
  linarith

/-- Uniform complex unconditional multiplier bound for `polyWavVec` on all of `PolydiscHardy p d`
for `0 < p ≤ 1`. -/
theorem exists_polyWav_multiplier_bound {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (f : PolydiscHardy p d) (σ : Finset (PolyWavIdx d))
      (β : PolyWavIdx d → ℂ), (∀ e ∈ σ, ‖β e‖ ≤ 1) →
      ‖∑ e ∈ σ, (β e * polyWavDual p d e f) • polyWavVec p d e‖ ≤ K * ‖f‖ := by
  classical
  have hp0 : 0 < p := Fact.out
  obtain ⟨A, B, hA_pos, hB_pos, hAB⟩ := exists_polyWavSqFun_equiv (p := p) d hp1
  set C_rpow : ℝ := B / A
  have hCr_pos : 0 < C_rpow := div_pos hB_pos hA_pos
  -- Step 1: exact multiplier bound on finite wavelet sums
  have hpoly : ∀ (T : Finset (PolyWavIdx d)) (a : PolyWavIdx d → ℂ)
      (σ : Finset (PolyWavIdx d)) (β : PolyWavIdx d → ℂ), (∀ e ∈ σ, ‖β e‖ ≤ 1) →
      ‖∑ e ∈ σ, (β e * polyWavDual p d e (∑ e' ∈ T, a e' • polyWavVec p d e')) •
        polyWavVec p d e‖ ^ p ≤ C_rpow * ‖∑ e' ∈ T, a e' • polyWavVec p d e'‖ ^ p := by
    intro T a σ β hβ
    have hdual : ∀ e : PolyWavIdx d,
        polyWavDual p d e (∑ e' ∈ T, a e' • polyWavVec p d e') = if e ∈ T then a e else 0 :=
      fun e ↦ by
        rw [map_sum]
        simp_rw [map_smul, polyWavDual_polyWavVec, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases he : e ∈ T
        · rw [Finset.sum_ite_eq, ite_eq_left he]
        · rw [Finset.sum_ite_eq, ite_eq_right he]
    have hrew : (∑ e ∈ σ, (β e * polyWavDual p d e (∑ e' ∈ T, a e' • polyWavVec p d e')) •
        polyWavVec p d e) = ∑ e ∈ σ ∩ T, (β e * a e) • polyWavVec p d e := by
      simp_rw [hdual, mul_ite, mul_zero, ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      congr 1
    rw [hrew]
    have hsq_le : ∀ t : Fin d → ℝ,
        polyWavSqFun (σ ∩ T) (fun e ↦ β e * a e) t ^ p ≤ polyWavSqFun T a t ^ p := fun t ↦ by
      refine Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _) (Real.sqrt_le_sqrt ?_) hp0.le
      rw [polyWavSqFunSq_def]
      calc
        ∑ e ∈ σ ∩ T, (polyWavBox e).indicator
            (fun _ ↦ (polyWavScaleLen e : ℝ) * ‖β e * a e‖ ^ 2) t
            ≤ ∑ e ∈ σ ∩ T, (polyWavBox e).indicator
                (fun _ ↦ (polyWavScaleLen e : ℝ) * ‖a e‖ ^ 2) t := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              by_cases ht : t ∈ polyWavBox e
              · simp only [Set.indicator_of_mem ht, norm_mul, mul_pow]
                have h1 : ‖β e‖ ^ 2 ≤ 1 := by
                  nlinarith [norm_nonneg (β e), hβ e (Finset.mem_inter.mp he).1]
                calc
                  (polyWavScaleLen e : ℝ) * (‖β e‖ ^ 2 * ‖a e‖ ^ 2)
                      ≤ (polyWavScaleLen e : ℝ) * (1 * ‖a e‖ ^ 2) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
                          (polyWavScaleLen_cast_pos e).le
                  _ = (polyWavScaleLen e : ℝ) * ‖a e‖ ^ 2 := by ring
              · simp [ht]
        _ ≤ ∑ e ∈ T, (polyWavBox e).indicator
              (fun _ ↦ (polyWavScaleLen e : ℝ) * ‖a e‖ ^ 2) t :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun e _ _ ↦ by
              by_cases ht : t ∈ polyWavBox e
              · simp only [Set.indicator_of_mem ht]; positivity
              · simp [ht]
    calc
      ‖∑ e ∈ σ ∩ T, (β e * a e) • polyWavVec p d e‖ ^ p
          ≤ B * ∫ t, polyWavSqFun (σ ∩ T) (fun e ↦ β e * a e) t ^ p ∂(cubeMeasure d) :=
            (hAB (σ ∩ T) (fun e ↦ β e * a e)).2
      _ ≤ B * ∫ t, polyWavSqFun T a t ^ p ∂(cubeMeasure d) :=
            mul_le_mul_of_nonneg_left
              (integral_mono (integrable_polyWavSqFun_rpow _ _ hp0)
                (integrable_polyWavSqFun_rpow _ _ hp0) hsq_le) hB_pos.le
      _ = C_rpow * (A * ∫ t, polyWavSqFun T a t ^ p ∂(cubeMeasure d)) := by
            dsimp [C_rpow]; field_simp [hA_pos.ne']
      _ ≤ C_rpow * ‖∑ e' ∈ T, a e' • polyWavVec p d e'‖ ^ p :=
            mul_le_mul_of_nonneg_left (hAB T a).1 hCr_pos.le
  -- Step 2: lift to all f ∈ PolydiscHardy p d via dilation + p-subadditivity
  have hQ := polydiscHardy_isQuasiNormedSpace ℂ d hp1
  have hfull_rpow : ∀ (f : PolydiscHardy p d) (σ : Finset (PolyWavIdx d))
      (β : PolyWavIdx d → ℂ), (∀ e ∈ σ, ‖β e‖ ≤ 1) →
      ‖∑ e ∈ σ, (β e * polyWavDual p d e f) • polyWavVec p d e‖ ^ p ≤ C_rpow * ‖f‖ ^ p := by
    intro f σ β hβ
    let M : PolydiscHardy p d →L[ℂ] PolydiscHardy p d :=
      ∑ e ∈ σ, (polyWavDual p d e).smulRight (β e • polyWavVec p d e)
    have hM_apply : ∀ g : PolydiscHardy p d,
        M g = ∑ e ∈ σ, (β e * polyWavDual p d e g) • polyWavVec p d e := fun g ↦ by
      dsimp only [M]
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm]
    obtain ⟨CM, hCM_pos, hCM_op⟩ := hQ.exists_pos_hasQuasiOpBound hQ M
    have hCM : ∀ g : PolydiscHardy p d, ‖M g‖ ≤ CM * ‖g‖ :=
      ((NormedSpace.hasQuasiOpBound_iff M CM).mp hCM_op).2
    -- First prove on radDil hr0 hr1 f
    have hdil : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
        ‖M (PolydiscHardy.radDil hr0 hr1 f)‖ ^ p ≤ C_rpow * ‖f‖ ^ p := by
      intro r hr0 hr1
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set D : ℝ := C_rpow + CM ^ p
      have hD_pos : 0 < D := by positivity
      set ε : ℝ := (δ / D) ^ (1 / p)
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos hδ hD_pos) _
      obtain ⟨T, a, happrox⟩ := exists_polyWavSum_approx_dilate hr0 hr1 f hε_pos
      let P : PolydiscHardy p d := ∑ e ∈ T, a e • polyWavVec p d e
      have hdiff_rpow : ‖PolydiscHardy.radDil hr0 hr1 f - P‖ ^ p ≤ δ / D := by
        calc
          ‖PolydiscHardy.radDil hr0 hr1 f - P‖ ^ p ≤ ε ^ p :=
            Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) happrox.le hp0.le
          _ = δ / D := by
            dsimp [ε]
            rw [← Real.rpow_mul (div_pos hδ hD_pos).le, one_div_mul_cancel hp0.ne',
              Real.rpow_one]
      have h1 : ‖M (PolydiscHardy.radDil hr0 hr1 f)‖ ^ p ≤
          ‖M P‖ ^ p + ‖M (PolydiscHardy.radDil hr0 hr1 f - P)‖ ^ p := by
        have hEq : M (PolydiscHardy.radDil hr0 hr1 f) =
            M P + M (PolydiscHardy.radDil hr0 hr1 f - P) := by rw [← map_add]; simp
        rw [hEq]
        exact PolydiscHardy.norm_add_rpow_le hp1 _ _
      have h2 : ‖M P‖ ^ p ≤ C_rpow * ‖P‖ ^ p := by
        rw [hM_apply P]; exact hpoly T a σ β hβ
      have h3 : ‖P‖ ^ p ≤ ‖PolydiscHardy.radDil hr0 hr1 f‖ ^ p +
          ‖PolydiscHardy.radDil hr0 hr1 f - P‖ ^ p := by
        have hEq : P =
            PolydiscHardy.radDil hr0 hr1 f + (-(PolydiscHardy.radDil hr0 hr1 f - P)) := by
          abel
        conv_lhs => rw [hEq]
        exact (PolydiscHardy.norm_add_rpow_le hp1 _ _).trans_eq (by rw [PolydiscHardy.norm_neg])
      have h4 : ‖M (PolydiscHardy.radDil hr0 hr1 f - P)‖ ^ p ≤
          CM ^ p * ‖PolydiscHardy.radDil hr0 hr1 f - P‖ ^ p := by
        calc
          ‖M (PolydiscHardy.radDil hr0 hr1 f - P)‖ ^ p
              ≤ (CM * ‖PolydiscHardy.radDil hr0 hr1 f - P‖) ^ p :=
                Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) (hCM _) hp0.le
          _ = CM ^ p * ‖PolydiscHardy.radDil hr0 hr1 f - P‖ ^ p :=
                Real.mul_rpow hCM_pos.le (PolydiscHardy.norm_nonneg _)
      have h5 : ‖PolydiscHardy.radDil hr0 hr1 f‖ ^ p ≤ ‖f‖ ^ p :=
        Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) (PolydiscHardy.norm_radDil_le hr0 hr1 f)
          hp0.le
      have hD_cancel : D * (δ / D) = δ := mul_div_cancel₀ δ hD_pos.ne'
      nlinarith
    -- Pass r → 1⁻ on fixed finite σ
    have hcoeff_tendsto : ∀ e : PolyWavIdx d,
        Tendsto (fun r : ℝ ↦ ∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) *
          ((r : ℂ) ^ (∑ i : Fin d, α i) * PolydiscHardy.taylorCoeffCLM p d α f))
          (𝓝[<] (1 : ℝ)) (𝓝 (polyWavDual p d e f)) := fun e ↦ by
      rw [polyWavDual_apply]
      refine tendsto_finsetSum _ fun α _ ↦ ?_
      have h1 : Tendsto (fun r : ℝ ↦ (polyWavCoeff e α : ℂ) *
          ((r : ℂ) ^ (∑ i : Fin d, α i) * PolydiscHardy.taylorCoeffCLM p d α f))
          (𝓝 (1 : ℝ)) (𝓝 ((polyWavCoeff e α : ℂ) *
            ((1 : ℂ) ^ (∑ i : Fin d, α i) * PolydiscHardy.taylorCoeffCLM p d α f))) :=
        (continuous_const.mul ((Complex.continuous_ofReal.pow _).mul continuous_const)).tendsto 1
      simpa only [one_pow, one_mul] using h1.mono_left nhdsWithin_le_nhds
    have hM_tendsto : Tendsto (fun r : ℝ ↦
        ∑ e ∈ σ, (β e * ∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) *
          ((r : ℂ) ^ (∑ i : Fin d, α i) * PolydiscHardy.taylorCoeffCLM p d α f)) •
            polyWavVec p d e) (𝓝[<] (1 : ℝ)) (𝓝 (M f)) := by
      rw [hM_apply f]
      refine tendsto_finsetSum _ fun e _ ↦ ?_
      exact (tendsto_const_nhds.mul (hcoeff_tendsto e)).smul_const (polyWavVec p d e)
    rw [← hM_apply f]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hnhds : {g : PolydiscHardy p d | ‖M f - g‖ < δ ^ (1 / p)} ∈ 𝓝 (M f) := by
      rw [Filter.HasBasis.mem_iff (PolydiscHardy.nhds_hasBasis (M f))]
      refine ⟨δ ^ (1 / p), Real.rpow_pos_of_pos hδ _, fun g hg ↦ hg⟩
    have hev := (hM_tendsto.eventually hnhds).and (Ioo_mem_nhdsLT zero_lt_one)
    obtain ⟨r, hclose, hr⟩ := hev.exists
    have hMeq : ∑ e ∈ σ, (β e * ∑ α ∈ polyWavSupp e, (polyWavCoeff e α : ℂ) *
        ((r : ℂ) ^ (∑ i : Fin d, α i) * PolydiscHardy.taylorCoeffCLM p d α f)) •
          polyWavVec p d e = M (PolydiscHardy.radDil hr.1.le hr.2 f) := by
      rw [hM_apply]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [polyWavDual_apply]
      congr 2
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [PolydiscHardy.taylorCoeffCLM_dilate hr.1.le hr.2 f α]
    rw [hMeq] at hclose
    have hsplit : ‖M f‖ ^ p ≤ ‖M (PolydiscHardy.radDil hr.1.le hr.2 f)‖ ^ p +
        ‖M f - M (PolydiscHardy.radDil hr.1.le hr.2 f)‖ ^ p := by
      have hEq : M f = M (PolydiscHardy.radDil hr.1.le hr.2 f) +
          (M f - M (PolydiscHardy.radDil hr.1.le hr.2 f)) := by abel
      conv_lhs => rw [hEq]
      exact PolydiscHardy.norm_add_rpow_le hp1 _ _
    have hclose_p : ‖M f - M (PolydiscHardy.radDil hr.1.le hr.2 f)‖ ^ p ≤ δ := by
      calc
        ‖M f - M (PolydiscHardy.radDil hr.1.le hr.2 f)‖ ^ p ≤ (δ ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) hclose.le hp0.le
        _ = δ := by rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    linarith [hdil hr.1.le hr.2]
  refine ⟨max 1 (C_rpow ^ (1 / p)), le_max_left _ _, fun f σ β hβ ↦ ?_⟩
  have h1 := hfull_rpow f σ β hβ
  have h2 : ‖∑ e ∈ σ, (β e * polyWavDual p d e f) • polyWavVec p d e‖ ≤
      C_rpow ^ (1 / p) * ‖f‖ := by
    calc
      ‖∑ e ∈ σ, (β e * polyWavDual p d e f) • polyWavVec p d e‖
          = (‖∑ e ∈ σ, (β e * polyWavDual p d e f) • polyWavVec p d e‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne',
              Real.rpow_one]
      _ ≤ (C_rpow * ‖f‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) h1 (by positivity)
      _ = C_rpow ^ (1 / p) * ‖f‖ := by
            rw [Real.mul_rpow hCr_pos.le (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p),
              ← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne',
              Real.rpow_one]
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (PolydiscHardy.norm_nonneg f))

/-- Unconditional wavelet series expansion in `PolydiscHardy p d` for `0 < p ≤ 1` and `1 ≤ d`. -/
theorem hasSum_polyWavVec {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp1 : p ≤ 1) (hd : 1 ≤ d)
    (f : PolydiscHardy p d) :
    HasSum (fun e : PolyWavIdx d ↦ polyWavDual p d e f • polyWavVec p d e) f := by
  classical
  have hp0 : 0 < p := Fact.out
  obtain ⟨A, B, hA_pos, hB_pos, hAB⟩ := exists_polyWavSqFun_equiv (p := p) d hp1
  obtain ⟨K, hK1, hK⟩ := exists_polyWav_multiplier_bound (p := p) d hp1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let eOf : ℕ → PolyWavIdx d := (polyWavIdxEquivNat d hd).symm
  let G : ℕ → Finset (PolyWavIdx d) := fun N ↦ (Finset.range N).image eOf
  let a : PolyWavIdx d → ℂ := fun e ↦ polyWavDual p d e f
  let u : ℕ → (Fin d → ℝ) → ℝ := fun n t ↦
    (polyWavBox (eOf n)).indicator
      (fun _ ↦ (polyWavScaleLen (eOf n) : ℝ) * ‖a (eOf n)‖ ^ 2) t
  have hu_nn : ∀ n t, 0 ≤ u n t := fun n t ↦ by
    by_cases ht : t ∈ polyWavBox (eOf n)
    · simp only [u, Set.indicator_of_mem ht]; positivity
    · simp [u, ht]
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦
    measurable_const.indicator (measurableSet_polyWavBox (eOf n))
  have hGN_sq : ∀ N t, polyWavSqFunSq (G N) a t = ∑ n ∈ Finset.range N, u n t := fun N t ↦ by
    dsimp only [G]; rw [polyWavSqFunSq_def]
    rw [Finset.sum_image fun x _ y _ h ↦ (polyWavIdxEquivNat d hd).symm.injective h]
  have hGN_rpow : ∀ N t,
      polyWavSqFun (G N) a t ^ p = (∑ n ∈ Finset.range N, u n t) ^ (p / 2) := fun N t ↦ by
    rw [polyWavSqFun_def, hGN_sq N t, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun n _ ↦ hu_nn n t)]
    congr 1; ring
  let F : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun N t ↦ ENNReal.ofReal (polyWavSqFun (G N) a t ^ p)
  have hF_meas : ∀ N, Measurable (F N) := fun N ↦
    ((measurable_polyWavSqFun (G N) a).pow_const p).ennreal_ofReal
  have hF_mono : Monotone F := fun N₁ N₂ hN t ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hGN_rpow N₁ t, hGN_rpow N₂ t]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ hu_nn n t)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun n _ _ ↦ hu_nn n t)
      (by positivity)
  set M_int : ℝ := A⁻¹ * (K * ‖f‖) ^ p
  have hF_lint_le : ∀ N, ∫⁻ t, F N t ∂(cubeMeasure d) ≤ ENNReal.ofReal M_int := fun N ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_polyWavSqFun_rpow (G N) a hp0)
      (Eventually.of_forall fun t ↦ Real.rpow_nonneg (polyWavSqFun_nonneg _ _ t) p)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hAB (G N) a).1
    have h2 : ‖∑ e ∈ G N, a e • polyWavVec p d e‖ ^ p ≤ (K * ‖f‖) ^ p := by
      have hmul := hK f (G N) (fun _ ↦ 1) (fun _ _ ↦ by simp)
      simp only [one_mul] at hmul
      exact Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) hmul hp0.le
    have h3 : A * ∫ t, polyWavSqFun (G N) a t ^ p ∂(cubeMeasure d) ≤ (K * ‖f‖) ^ p := h1.trans h2
    rw [show M_int = A⁻¹ * (K * ‖f‖) ^ p from rfl, le_inv_mul_iff₀ hA_pos]
    exact h3
  let Φ : (Fin d → ℝ) → ℝ≥0∞ := fun t ↦ ⨆ N : ℕ, F N t
  have hΦ_lint : ∫⁻ t, Φ t ∂(cubeMeasure d) ≤ ENNReal.ofReal M_int := by
    calc
      ∫⁻ t, Φ t ∂(cubeMeasure d) = ⨆ N, ∫⁻ t, F N t ∂(cubeMeasure d) :=
        lintegral_iSup hF_meas hF_mono
      _ ≤ ENNReal.ofReal M_int := iSup_le hF_lint_le
  have hΦ_ne_top : ∫⁻ t, Φ t ∂(cubeMeasure d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΦ_lint
  have hΦ_ae_fin : ∀ᵐ t ∂(cubeMeasure d), Φ t ≠ ⊤ :=
    (ae_lt_top (Measurable.iSup hF_meas) hΦ_ne_top).mono fun _ h ↦ h.ne
  have hΦ_int : Integrable (fun t ↦ (Φ t).toReal) (cubeMeasure d) :=
    integrable_toReal_of_lintegral_ne_top (Measurable.iSup hF_meas).aemeasurable hΦ_ne_top
  let L : (Fin d → ℝ) → ℝ := fun t ↦ (⨆ N : ℕ, ENNReal.ofReal (∑ n ∈ Finset.range N, u n t)).toReal
  have hL_meas : Measurable L :=
    (Measurable.iSup fun N ↦
      (Finset.measurable_sum _ fun n _ ↦ hu_meas n).ennreal_ofReal).ennreal_toReal
  let R : ℕ → (Fin d → ℝ) → ℝ := fun N t ↦
    max 0 (L t - ∑ n ∈ Finset.range N, u n t) ^ (p / 2)
  have hR_meas : ∀ N, Measurable (R N) := fun N ↦
    (measurable_const.max (hL_meas.sub (Finset.measurable_sum _ fun n _ ↦ hu_meas n))).pow_const _
  have hR_props : ∀ t, Φ t ≠ ⊤ →
      (∀ N, ∑ n ∈ Finset.range N, u n t ≤ L t) ∧
      (∀ N, R N t ≤ (Φ t).toReal) ∧
      Tendsto (fun N ↦ R N t) atTop (𝓝 0) := by
    intro t hΦt
    have hbd_sum : ∀ N, ∑ n ∈ Finset.range N, u n t ≤ (Φ t).toReal ^ (2 / p) := fun N ↦ by
      have h1 : F N t ≤ Φ t := le_iSup (fun m ↦ F m t) N
      have h2 : (∑ n ∈ Finset.range N, u n t) ^ (p / 2) ≤ (Φ t).toReal := by
        rw [← hGN_rpow N t]
        exact (ENNReal.toReal_ofReal (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)).symm.le.trans
          (ENNReal.toReal_mono hΦt h1)
      calc
        ∑ n ∈ Finset.range N, u n t
            = ((∑ n ∈ Finset.range N, u n t) ^ (p / 2)) ^ (2 / p) := by
              rw [← Real.rpow_mul (Finset.sum_nonneg fun n _ ↦ hu_nn n t),
                show (p / 2) * (2 / p) = 1 by field_simp [hp0.ne'], Real.rpow_one]
        _ ≤ (Φ t).toReal ^ (2 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ hu_nn n t) _)
                h2 (by positivity)
    have hsup_ne : (⨆ N : ℕ, ENNReal.ofReal (∑ n ∈ Finset.range N, u n t)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hbd_sum N))
    have hle_L : ∀ N, ∑ n ∈ Finset.range N, u n t ≤ L t := fun N ↦ by
      dsimp only [L]
      rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hu_nn n t)]
      exact ENNReal.toReal_mono hsup_ne
        (le_iSup (fun m ↦ ENNReal.ofReal (∑ n ∈ Finset.range m, u n t)) N)
    have hL_le : L t ≤ (Φ t).toReal ^ (2 / p) := by
      dsimp only [L]
      have h1 : (⨆ N : ℕ, ENNReal.ofReal (∑ n ∈ Finset.range N, u n t)) ≤
          ENNReal.ofReal ((Φ t).toReal ^ (2 / p)) :=
        iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hbd_sum N)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    refine ⟨hle_L, fun N ↦ ?_, ?_⟩
    · have hsub_nn : 0 ≤ L t - ∑ n ∈ Finset.range N, u n t := sub_nonneg.mpr (hle_L N)
      have hsub_le : L t - ∑ n ∈ Finset.range N, u n t ≤ (Φ t).toReal ^ (2 / p) :=
        (sub_le_self _ (Finset.sum_nonneg fun n _ ↦ hu_nn n t)).trans hL_le
      calc
        R N t = (L t - ∑ n ∈ Finset.range N, u n t) ^ (p / 2) := by
          dsimp only [R]; rw [max_eq_right hsub_nn]
        _ ≤ ((Φ t).toReal ^ (2 / p)) ^ (p / 2) :=
          Real.rpow_le_rpow hsub_nn hsub_le (by positivity)
        _ = (Φ t).toReal := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg,
            show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one]
    · have hsumm : Summable (fun n ↦ u n t) :=
        summable_of_sum_range_le (fun n ↦ hu_nn n t) hbd_sum
      have hL_eq : L t = ∑' n, u n t := by
        dsimp only [L]
        apply le_antisymm
        · have h1 : (⨆ N : ℕ, ENNReal.ofReal (∑ n ∈ Finset.range N, u n t)) ≤
              ENNReal.ofReal (∑' n, u n t) :=
            iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
              (hsumm.sum_le_tsum (Finset.range N) fun n _ ↦ hu_nn n t)
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
            (ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hu_nn n t))
        · exact le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hle_L)
      have hsub_tend : Tendsto (fun N ↦ max 0 (L t - ∑ n ∈ Finset.range N, u n t))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N ↦ L t - ∑ n ∈ Finset.range N, u n t) atTop (𝓝 (L t - L t)) :=
          tendsto_const_nhds.sub (hL_eq ▸ hsumm.hasSum.tendsto_sum_nat)
        rw [sub_self] at h1
        simpa only [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max h1
      have hrp : Tendsto (fun x : ℝ ↦ x ^ (p / 2)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (p / 2))) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).tendsto 0
      rw [Real.zero_rpow (by positivity)] at hrp
      exact hrp.comp hsub_tend
  have hR_int_tendsto : Tendsto (fun N ↦ ∫ t, R N t ∂(cubeMeasure d)) atTop (𝓝 0) := by
    have h0 : (∫ _t, (0 : ℝ) ∂(cubeMeasure d)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ (Φ t).toReal)
      (fun N ↦ (hR_meas N).aestronglyMeasurable) hΦ_int ?_ ?_
    · intro N
      filter_upwards [hΦ_ae_fin] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _)]
      exact (hR_props t ht).2.1 N
    · filter_upwards [hΦ_ae_fin] with t ht
      exact (hR_props t ht).2.2
  -- Show Cauchyness of finite partial sums
  have hdisj_bound : ∀ (N : ℕ) (σ : Finset (PolyWavIdx d)), Disjoint σ (G N) →
      ‖∑ e ∈ σ, a e • polyWavVec p d e‖ ^ p ≤ B * ∫ t, R N t ∂(cubeMeasure d) := by
    intro N σ hdisj
    refine (hAB σ a).2.trans (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
    refine integral_mono_ae (integrable_polyWavSqFun_rpow σ a hp0) ?_ ?_
    · refine Integrable.mono' hΦ_int (hR_meas N).aestronglyMeasurable ?_
      filter_upwards [hΦ_ae_fin] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _)]
      exact (hR_props t ht).2.1 N
    · filter_upwards [hΦ_ae_fin] with t ht
      let M : ℕ := N + (σ.image (polyWavIdxEquivNat d hd)).sup id + 1
      have hσ_sub : σ ⊆ G M \ G N := fun e he ↦ by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_image.mpr ⟨polyWavIdxEquivNat d hd e, Finset.mem_range.mpr ?_,
          (polyWavIdxEquivNat d hd).symm_apply_apply e⟩,
          Finset.disjoint_left.mp hdisj he⟩
        have h1 : polyWavIdxEquivNat d hd e ≤ (σ.image (polyWavIdxEquivNat d hd)).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ he)
        omega
      have hGN_sub : G N ⊆ G M := Finset.image_subset_image (Finset.range_mono (by omega))
      have hsq_le : polyWavSqFunSq σ a t ≤ L t - ∑ n ∈ Finset.range N, u n t := by
        have h1 : polyWavSqFunSq σ a t ≤ polyWavSqFunSq (G M \ G N) a t := by
          rw [polyWavSqFunSq_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hσ_sub fun e _ _ ↦ by
            by_cases hte : t ∈ polyWavBox e
            · simp only [Set.indicator_of_mem hte]; positivity
            · simp [hte]
        have h2 : polyWavSqFunSq (G M \ G N) a t =
            polyWavSqFunSq (G M) a t - polyWavSqFunSq (G N) a t := by
          rw [polyWavSqFunSq_def, polyWavSqFunSq_def, polyWavSqFunSq_def,
            ← Finset.sum_sdiff hGN_sub, add_sub_cancel_right]
        rw [h2, hGN_sq M t, hGN_sq N t] at h1
        exact h1.trans (sub_le_sub_right ((hR_props t ht).1 M) _)
      rw [polyWavSqFun_def, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (polyWavSqFunSq_nonneg σ a t),
        show (1 / 2 : ℝ) * p = p / 2 by ring]
      exact Real.rpow_le_rpow (polyWavSqFunSq_nonneg σ a t)
        (hsq_le.trans (le_max_right _ _)) (by positivity)
  have hcauchy : Cauchy (Filter.map
      (fun σ : Finset (PolyWavIdx d) ↦ ∑ e ∈ σ, a e • polyWavVec p d e) atTop) := by
    rw [cauchy_iff]
    refine ⟨Filter.map_neBot, fun U hU ↦ ?_⟩
    rw [Filter.HasBasis.mem_iff PolydiscHardy.uniformity_hasBasis] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    have hδ_pos : 0 < ε ^ p / (2 * B) := div_pos (Real.rpow_pos_of_pos hε p) (by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hR_int_tendsto.eventually (Iio_mem_nhds hδ_pos))
    refine ⟨(fun σ : Finset (PolyWavIdx d) ↦ ∑ e ∈ σ, a e • polyWavVec p d e) ''
        {σ | G N ⊆ σ}, ?_, ?_⟩
    · exact Filter.image_mem_map (Filter.mem_atTop (G N))
    · rintro ⟨x, y⟩ ⟨⟨σ₁, hσ₁, rfl⟩, ⟨σ₂, hσ₂, rfl⟩⟩
      refine hεU ?_
      change ‖(∑ e ∈ σ₁, a e • polyWavVec p d e) - (∑ e ∈ σ₂, a e • polyWavVec p d e)‖ < ε
      have hdiff_eq : (∑ e ∈ σ₁, a e • polyWavVec p d e) -
          (∑ e ∈ σ₂, a e • polyWavVec p d e) =
          (∑ e ∈ σ₁ \ σ₂, a e • polyWavVec p d e) +
            (-(∑ e ∈ σ₂ \ σ₁, a e • polyWavVec p d e)) := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := σ₁) (s₂ := σ₂)),
          ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := σ₁) (s₂ := σ₂)),
          Finset.sdiff_inter_self_right, Finset.sdiff_inter_self_left]
        abel
      have hd₁ : Disjoint (σ₁ \ σ₂) (G N) := Finset.disjoint_left.mpr fun e he hGN ↦
        (Finset.mem_sdiff.mp he).2 (hσ₂ hGN)
      have hd₂ : Disjoint (σ₂ \ σ₁) (G N) := Finset.disjoint_left.mpr fun e he hGN ↦
        (Finset.mem_sdiff.mp he).2 (hσ₁ hGN)
      have hrpow_lt : ‖(∑ e ∈ σ₁, a e • polyWavVec p d e) -
          (∑ e ∈ σ₂, a e • polyWavVec p d e)‖ ^ p < ε ^ p := by
        calc
          ‖(∑ e ∈ σ₁, a e • polyWavVec p d e) - (∑ e ∈ σ₂, a e • polyWavVec p d e)‖ ^ p
              ≤ ‖∑ e ∈ σ₁ \ σ₂, a e • polyWavVec p d e‖ ^ p +
                  ‖-(∑ e ∈ σ₂ \ σ₁, a e • polyWavVec p d e)‖ ^ p := by
                rw [hdiff_eq]; exact PolydiscHardy.norm_add_rpow_le hp1 _ _
          _ = ‖∑ e ∈ σ₁ \ σ₂, a e • polyWavVec p d e‖ ^ p +
                ‖∑ e ∈ σ₂ \ σ₁, a e • polyWavVec p d e‖ ^ p := by
                rw [PolydiscHardy.norm_neg]
          _ ≤ B * ∫ t, R N t ∂(cubeMeasure d) + B * ∫ t, R N t ∂(cubeMeasure d) :=
                add_le_add (hdisj_bound N _ hd₁) (hdisj_bound N _ hd₂)
          _ = 2 * B * ∫ t, R N t ∂(cubeMeasure d) := by ring
          _ < 2 * B * (ε ^ p / (2 * B)) :=
                mul_lt_mul_of_pos_left (hN N le_rfl) (by positivity)
          _ = ε ^ p := mul_div_cancel₀ _ (by positivity)
      calc
        ‖(∑ e ∈ σ₁, a e • polyWavVec p d e) - (∑ e ∈ σ₂, a e • polyWavVec p d e)‖
            = (‖(∑ e ∈ σ₁, a e • polyWavVec p d e) -
                (∑ e ∈ σ₂, a e • polyWavVec p d e)‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne',
                Real.rpow_one]
        _ < (ε ^ p) ^ (1 / p) :=
              Real.rpow_lt_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) hrpow_lt
                (by positivity)
        _ = ε := by
              rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  obtain ⟨g, hg⟩ := CompleteSpace.complete hcauchy
  have hhas_g : HasSum (fun e : PolyWavIdx d ↦ a e • polyWavVec p d e) g := hg
  have hgf : g = f := by
    apply PolydiscHardy.ext_of_taylorCoeffCLM_eq
    intro α
    have h1 := hhas_g.mapL (PolydiscHardy.taylorCoeffCLM p d α)
    have h2 : HasSum (fun e : PolyWavIdx d ↦
        a e * (polyWavCoeff e α : ℂ)) (PolydiscHardy.taylorCoeffCLM p d α g) := by
      refine h1.congr_fun fun e ↦ ?_
      rw [map_smul, taylorCoeffCLM_polyWavVec, smul_eq_mul]
    have hfin : HasSum (fun e : PolyWavIdx d ↦ a e * (polyWavCoeff e α : ℂ))
        (∑ e ∈ polyWavIdxOfMode α, a e * (polyWavCoeff e α : ℂ)) :=
      hasSum_sum_of_ne_finset_zero fun e he ↦ by
        rw [polyWavCoeff_eq_zero_of_notMem_mode he]; simp
    exact (h2.unique hfin).trans (sum_polyWavDual_mul_polyWavCoeff α f)
  rwa [hgf] at hhas_g

/-- Raw `ℕ`-indexed complex wavelet basis of `PolydiscHardy p d` (prior to normalization). -/
noncomputable def polyWavRawBasis (p : ℝ) (d : ℕ) [Fact (0 < p)] (hd : 1 ≤ d) (n : ℕ) :
    PolydiscHardy p d :=
  polyWavVec p d ((polyWavIdxEquivNat d hd).symm n)

/-- Raw `ℕ`-indexed complex wavelet dual functionals of `PolydiscHardy p d`. -/
noncomputable def polyWavRawDual (p : ℝ) (d : ℕ) [Fact (0 < p)] (hd : 1 ≤ d) (n : ℕ) :
    PolydiscHardy p d →L[ℂ] ℂ :=
  polyWavDual p d ((polyWavIdxEquivNat d hd).symm n)

/-- The raw `ℕ`-indexed complex wavelet system is a quasi-normed unconditional basis of
`PolydiscHardy p d` for `0 < p ≤ 1`, `1 ≤ d`. -/
theorem isQuasiUnconditionalBasis_polyWavRaw {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp1 : p ≤ 1)
    (hd : 1 ≤ d) :
    NormedSpace.IsQuasiUnconditionalBasis (polyWavRawBasis p d hd) (polyWavRawDual p d hd) := by
  obtain ⟨K, hK1, hK⟩ := exists_polyWav_multiplier_bound (p := p) d hp1
  rw [NormedSpace.isQuasiUnconditionalBasis_iff]
  refine ⟨fun i j ↦ ?_, fun f ↦ ?_, K, hK1, fun f σ β hβ ↦ ?_⟩
  · dsimp only [polyWavRawBasis, polyWavRawDual]
    rw [polyWavDual_polyWavVec]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (polyWavIdxEquivNat d hd).symm i ≠ (polyWavIdxEquivNat d hd).symm j :=
        fun h ↦ hij ((polyWavIdxEquivNat d hd).symm.injective h)
      rw [ite_eq_right hne, ite_eq_right hij]
  · exact (polyWavIdxEquivNat d hd).symm.hasSum_iff.mpr (hasSum_polyWavVec hp1 hd f)
  · let σ' : Finset (PolyWavIdx d) := σ.image (polyWavIdxEquivNat d hd).symm
    let β' : PolyWavIdx d → ℂ := fun e ↦ β (polyWavIdxEquivNat d hd e)
    have hβ' : ∀ e ∈ σ', ‖β' e‖ ≤ 1 := fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨n, hn, rfl⟩
      simpa only [β', Equiv.apply_symm_apply] using hβ n hn
    have hrew : (∑ n ∈ σ, (β n * polyWavRawDual p d hd n f) • polyWavRawBasis p d hd n) =
        ∑ e ∈ σ', (β' e * polyWavDual p d e f) • polyWavVec p d e := by
      dsimp only [σ', β', polyWavRawBasis, polyWavRawDual]
      rw [Finset.sum_image fun x _ y _ h ↦ (polyWavIdxEquivNat d hd).symm.injective h]
      refine Finset.sum_congr rfl fun n _ ↦ by rw [Equiv.apply_symm_apply]
    rw [hrew]
    exact hK f σ' β' hβ'

/-- Normalized complex wavelet unconditional basis of `PolydiscHardy p d`. -/
noncomputable def polyWavBasisComplex (p : ℝ) (d : ℕ) [Fact (0 < p)] (hd : 1 ≤ d) :
    ℕ → PolydiscHardy p d :=
  NormedSpace.quasiNormalizedBasis ℂ (polyWavRawBasis p d hd)

/-- Biorthogonal functionals for `polyWavBasisComplex`. -/
noncomputable def polyWavDualComplex (p : ℝ) (d : ℕ) [Fact (0 < p)] (hd : 1 ≤ d) :
    ℕ → (PolydiscHardy p d →L[ℂ] ℂ) :=
  NormedSpace.quasiNormalizedDual (polyWavRawBasis p d hd) (polyWavRawDual p d hd)

theorem polyWavBasisComplex_apply {p : ℝ} {d : ℕ} [Fact (0 < p)] (hd : 1 ≤ d) (n : ℕ) :
    polyWavBasisComplex p d hd n =
      ((‖polyWavVec p d ((polyWavIdxEquivNat d hd).symm n)‖ : ℂ))⁻¹ •
        polyWavVec p d ((polyWavIdxEquivNat d hd).symm n) :=
  NormedSpace.quasiNormalizedBasis_apply (𝕜 := ℂ) (polyWavRawBasis p d hd) n

/-- `polyWavBasisComplex` is a normalized complex quasi-normed unconditional basis of
`PolydiscHardy p d` for all `0 < p ≤ 1`, `1 ≤ d`. -/
theorem isNormalizedQuasiUnconditionalBasis_polyWavBasisComplex {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (hp1 : p ≤ 1) (hd : 1 ≤ d) :
    NormedSpace.IsNormalizedQuasiUnconditionalBasis
      (polyWavBasisComplex p d hd) (polyWavDualComplex p d hd) :=
  (isQuasiUnconditionalBasis_polyWavRaw hp1 hd).isNormalizedQuasiUnconditionalBasis_normalize
    (polydiscHardy_isQuasiNormedSpace ℂ d hp1)

/-- For any `RCLike 𝕜` with `[NormedAlgebra 𝕜 ℂ]`, the algebra map `𝕜 → ℂ` agrees with
`Complex.ofReal` on real scalars. -/
theorem algebraMap_rclike_ofReal_eq (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] (r : ℝ) :
    algebraMap 𝕜 ℂ (r : 𝕜) = (r : ℂ) := by
  have hcont1 : Continuous (fun x : ℝ ↦ algebraMap 𝕜 ℂ (x : 𝕜)) :=
    (continuous_algebraMap 𝕜 ℂ).comp RCLike.continuous_ofReal
  have hcont2 : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have hrat : ∀ q : ℚ, algebraMap 𝕜 ℂ ((q : ℝ) : 𝕜) = ((q : ℝ) : ℂ) := fun q ↦ by
    rw [RCLike.ofReal_ratCast, map_ratCast, Complex.ofReal_ratCast]
  exact congrFun (hcont1.ext_on Rat.denseRange_cast hcont2 fun _ ⟨q, hq⟩ ↦ hq ▸ hrat q) r

/-- For any `RCLike 𝕜` with `[NormedAlgebra 𝕜 ℂ]`, `algebraMap 𝕜 ℂ` is isometric. -/
theorem norm_algebraMap_rclike_complex (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] (c : 𝕜) :
    ‖algebraMap 𝕜 ℂ c‖ = ‖c‖ := by
  have hsq : algebraMap 𝕜 ℂ (RCLike.I : 𝕜) * algebraMap 𝕜 ℂ (RCLike.I : 𝕜) =
      algebraMap 𝕜 ℂ ((RCLike.I : 𝕜) * RCLike.I) := (map_mul _ _ _).symm
  rcases RCLike.I_mul_I (K := 𝕜) with hI0 | hI2
  · have hc : c = (RCLike.re c : 𝕜) := by
      have h := RCLike.re_add_im c
      rw [hI0, mul_zero, add_zero] at h
      exact h.symm
    rw [hc, algebraMap_rclike_ofReal_eq 𝕜, Complex.norm_real, RCLike.norm_ofReal,
      Real.norm_eq_abs]
  · rw [hI2, map_neg, map_one] at hsq
    have hj : algebraMap 𝕜 ℂ (RCLike.I : 𝕜) = Complex.I ∨
        algebraMap 𝕜 ℂ (RCLike.I : 𝕜) = -Complex.I := by
      have hfac : (algebraMap 𝕜 ℂ (RCLike.I : 𝕜) - Complex.I) *
          (algebraMap 𝕜 ℂ (RCLike.I : 𝕜) + Complex.I) = 0 := by
        linear_combination hsq - Complex.I_mul_I
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hdec : algebraMap 𝕜 ℂ c = (RCLike.re c : ℂ) +
        (RCLike.im c : ℂ) * algebraMap 𝕜 ℂ (RCLike.I : 𝕜) := by
      conv_lhs => rw [← RCLike.re_add_im c]
      rw [map_add, map_mul, algebraMap_rclike_ofReal_eq, algebraMap_rclike_ofReal_eq]
    have hnsq_c : ‖c‖ ^ 2 = RCLike.re c ^ 2 + RCLike.im c ^ 2 := by
      rw [RCLike.norm_sq_eq_def, sq, sq]
    have hnsq_map : ‖algebraMap 𝕜 ℂ c‖ ^ 2 = RCLike.re c ^ 2 + RCLike.im c ^ 2 := by
      rw [hdec]
      rcases hj with h1 | h2
      · rw [h1, Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      · rw [h2, Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
    nlinarith [norm_nonneg (algebraMap 𝕜 ℂ c), norm_nonneg c]

/-- Explicit ring inverse `ℂ → 𝕜` when `RCLike.I ≠ 0` in `𝕜` and `[NormedAlgebra 𝕜 ℂ]`. -/
noncomputable def complexToRCLike (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    (_hI : (RCLike.I : 𝕜) ≠ 0) (z : ℂ) : 𝕜 :=
  (z.re : 𝕜) + (if algebraMap 𝕜 ℂ (RCLike.I : 𝕜) = Complex.I then (z.im : 𝕜) else -(z.im : 𝕜)) *
    (RCLike.I : 𝕜)

private lemma complexToRCLike_props (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    (hI : (RCLike.I : 𝕜) ≠ 0) :
    (∀ z, algebraMap 𝕜 ℂ (complexToRCLike 𝕜 hI z) = z) ∧
    (∀ c, complexToRCLike 𝕜 hI (algebraMap 𝕜 ℂ c) = c) ∧
    (∀ z w, complexToRCLike 𝕜 hI (z + w) =
      complexToRCLike 𝕜 hI z + complexToRCLike 𝕜 hI w) ∧
    (∀ c z, complexToRCLike 𝕜 hI (algebraMap 𝕜 ℂ c * z) = c * complexToRCLike 𝕜 hI z) ∧
    (∀ z, ‖complexToRCLike 𝕜 hI z‖ = ‖z‖) := by
  have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := (RCLike.I_mul_I (K := 𝕜)).resolve_left hI
  have hsq : algebraMap 𝕜 ℂ (RCLike.I : 𝕜) * algebraMap 𝕜 ℂ (RCLike.I : 𝕜) = -1 := by
    rw [← map_mul, hI2, map_neg, map_one]
  have hj : algebraMap 𝕜 ℂ (RCLike.I : 𝕜) = Complex.I ∨
      algebraMap 𝕜 ℂ (RCLike.I : 𝕜) = -Complex.I := by
    have hfac : (algebraMap 𝕜 ℂ (RCLike.I : 𝕜) - Complex.I) *
        (algebraMap 𝕜 ℂ (RCLike.I : 𝕜) + Complex.I) = 0 := by
      linear_combination hsq - Complex.I_mul_I
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hright : ∀ z, algebraMap 𝕜 ℂ (complexToRCLike 𝕜 hI z) = z := fun z ↦ by
    unfold complexToRCLike
    rcases hj with h1 | h2
    · rw [ite_eq_left h1, map_add, map_mul, algebraMap_rclike_ofReal_eq,
        algebraMap_rclike_ofReal_eq, h1, Complex.re_add_im]
    · have hne : algebraMap 𝕜 ℂ (RCLike.I : 𝕜) ≠ Complex.I := by
        rw [h2]; intro h
        have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
        exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)
      rw [ite_eq_right hne, map_add, map_mul, map_neg, algebraMap_rclike_ofReal_eq,
        algebraMap_rclike_ofReal_eq, h2, neg_mul_neg, Complex.re_add_im]
  have hinj : Function.Injective (algebraMap 𝕜 ℂ) := (algebraMap 𝕜 ℂ).injective
  have hleft : ∀ c, complexToRCLike 𝕜 hI (algebraMap 𝕜 ℂ c) = c := fun c ↦
    hinj (hright (algebraMap 𝕜 ℂ c))
  refine ⟨hright, hleft, fun z w ↦ hinj ?_, fun c z ↦ hinj ?_, fun z ↦ ?_⟩
  · rw [map_add, hright, hright, hright]
  · rw [map_mul, hright, hright]
  · rw [← norm_algebraMap_rclike_complex 𝕜, hright]

/-- Normalized unconditional wavelet basis of `PolydiscHardy p d` over any `𝕜 ∈ {ℝ, ℂ}` acting via
`NormedAlgebra 𝕜 ℂ`. -/
noncomputable def polyWavBasisK (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)]
    (hd : 1 ≤ d) : ℕ → PolydiscHardy p d :=
  if (RCLike.I : 𝕜) = 0 then
    NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd)
  else
    polyWavBasisComplex p d hd

/-- Biorthogonal `𝕜`-linear functionals for `polyWavBasisK`. -/
noncomputable def polyWavDualK (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)]
    (hd : 1 ≤ d) [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)]
    [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] (n : ℕ) : PolydiscHardy p d →L[𝕜] 𝕜 :=
  if hI : (RCLike.I : 𝕜) = 0 then
    ContinuousLinearMap.mk
      { toFun := fun f ↦ (NormedSpace.quasiRealDual (polyWavDualComplex p d hd) n f : 𝕜)
        map_add' := fun f g ↦ by rw [map_add, RCLike.ofReal_add]
        map_smul' := fun c f ↦ by
          have hc : c = (RCLike.re c : 𝕜) := by
            have h := RCLike.re_add_im c; rw [hI, mul_zero, add_zero] at h; exact h.symm
          have hsmul : c • f = (RCLike.re c : ℝ) • f := by
            rw [← algebraMap_smul ℂ c f, hc, algebraMap_rclike_ofReal_eq 𝕜,
              RCLike.ofReal_re, Complex.coe_smul]
          rw [hsmul, map_smul, smul_eq_mul, RCLike.ofReal_mul, ← hc]; rfl }
      (RCLike.continuous_ofReal.comp
        (NormedSpace.quasiRealDual (polyWavDualComplex p d hd) n).continuous)
  else
    ContinuousLinearMap.mk
      { toFun := fun f ↦ complexToRCLike 𝕜 hI (polyWavDualComplex p d hd n f)
        map_add' := fun f g ↦ by
          rw [map_add, (complexToRCLike_props 𝕜 hI).2.2.1]
        map_smul' := fun c f ↦ by
          rw [← algebraMap_smul ℂ c f, map_smul, smul_eq_mul,
            (complexToRCLike_props 𝕜 hI).2.2.2.1]; rfl }
      (by
        have hcont_inv : Continuous (complexToRCLike 𝕜 hI) := by
          unfold complexToRCLike
          refine (RCLike.continuous_ofReal.comp Complex.continuous_re).add ?_
          split_ifs
          · exact (RCLike.continuous_ofReal.comp Complex.continuous_im).mul continuous_const
          · exact (RCLike.continuous_ofReal.comp Complex.continuous_im).neg.mul continuous_const
        exact hcont_inv.comp (polyWavDualComplex p d hd n).continuous)

@[simp]
theorem polyWavBasisK_of_I_eq_zero (𝕜 : Type) [RCLike 𝕜] {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (hd : 1 ≤ d) (hI : (RCLike.I : 𝕜) = 0) :
    polyWavBasisK 𝕜 p d hd = NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd) :=
  ite_eq_left hI

@[simp]
theorem polyWavBasisK_of_I_ne_zero (𝕜 : Type) [RCLike 𝕜] {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (hd : 1 ≤ d) (hI : (RCLike.I : 𝕜) ≠ 0) :
    polyWavBasisK 𝕜 p d hd = polyWavBasisComplex p d hd :=
  ite_eq_right hI

/-- `polyWavBasisK` is a normalized quasi-normed unconditional basis of `PolydiscHardy p d` over
every `𝕜 ∈ {ℝ, ℂ}` acting via `NormedAlgebra 𝕜 ℂ`, for all `0 < p ≤ 1` and `1 ≤ d`. -/
theorem isNormalizedQuasiUnconditionalBasis_polyWavBasisK (𝕜 : Type) [RCLike 𝕜]
    {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp1 : p ≤ 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.IsNormalizedQuasiUnconditionalBasis
      (polyWavBasisK 𝕜 p d hd) (polyWavDualK 𝕜 p d hd) := by
  have hC := isNormalizedQuasiUnconditionalBasis_polyWavBasisComplex (p := p) hp1 hd
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hR := hC.real_of_complex (polydiscHardy_isQuasiNormedSpace ℂ d hp1)
    obtain ⟨hRub, hRnorm⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff _ _).mp hR
    obtain ⟨hRbio, hRsum, K, hK1, hK⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff _ _).mp hRub
    have hsmul_K : ∀ (c : 𝕜) (f : PolydiscHardy p d), c • f = (RCLike.re c : ℝ) • f := by
      intro c f
      have hc : c = (RCLike.re c : 𝕜) := by
        have h := RCLike.re_add_im c; rw [hI, mul_zero, add_zero] at h; exact h.symm
      rw [← algebraMap_smul ℂ c f, hc, algebraMap_rclike_ofReal_eq 𝕜, RCLike.ofReal_re,
        Complex.coe_smul]
    have hbasis_eq : polyWavBasisK 𝕜 p d hd =
        NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd) :=
      polyWavBasisK_of_I_eq_zero 𝕜 hd hI
    have hdual_eq : ∀ n f, polyWavDualK 𝕜 p d hd n f =
        (NormedSpace.quasiRealDual (polyWavDualComplex p d hd) n f : 𝕜) := fun n f ↦ by
      unfold polyWavDualK; rw [dite_eq_left hI]; rfl
    rw [NormedSpace.isNormalizedQuasiUnconditionalBasis_iff,
      NormedSpace.isQuasiUnconditionalBasis_iff]
    refine ⟨⟨fun i j ↦ ?_, fun f ↦ ?_, K, hK1, fun f σ β hβ ↦ ?_⟩, fun n ↦ ?_⟩
    · rw [hbasis_eq, hdual_eq, hRbio i j]; split_ifs <;> simp
    · simp_rw [hbasis_eq, hdual_eq, hsmul_K, RCLike.ofReal_re]
      exact hRsum f
    · simp_rw [hbasis_eq, hdual_eq, hsmul_K, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
        mul_zero, sub_zero]
      exact hK f σ (fun n ↦ RCLike.re (β n)) fun n hn ↦ by
        rw [Real.norm_eq_abs]
        exact (RCLike.abs_re_le_norm (β n)).trans (hβ n hn)
    · rw [hbasis_eq]; exact hRnorm n
  · obtain ⟨hCub, hCnorm⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff _ _).mp hC
    obtain ⟨hCbio, hCsum, K, hK1, hK⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff _ _).mp hCub
    obtain ⟨hright, hleft, _, _, hnorm_inv⟩ := complexToRCLike_props 𝕜 hI
    have hbasis_eq : polyWavBasisK 𝕜 p d hd = polyWavBasisComplex p d hd :=
      polyWavBasisK_of_I_ne_zero 𝕜 hd hI
    have hdual_eq : ∀ n f, polyWavDualK 𝕜 p d hd n f =
        complexToRCLike 𝕜 hI (polyWavDualComplex p d hd n f) := fun n f ↦ by
      unfold polyWavDualK; rw [dite_eq_right hI]; rfl
    rw [NormedSpace.isNormalizedQuasiUnconditionalBasis_iff,
      NormedSpace.isQuasiUnconditionalBasis_iff]
    refine ⟨⟨fun i j ↦ ?_, fun f ↦ ?_, K, hK1, fun f σ β hβ ↦ ?_⟩, fun n ↦ ?_⟩
    · rw [hbasis_eq, hdual_eq, hCbio i j]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij, ← map_one (algebraMap 𝕜 ℂ), hleft]
      · rw [ite_eq_right hij, ite_eq_right hij, ← map_zero (algebraMap 𝕜 ℂ), hleft]
    · have hsmul_C : ∀ (c : 𝕜) (g : PolydiscHardy p d),
          c • g = (algebraMap 𝕜 ℂ c) • g := fun c g ↦ (algebraMap_smul ℂ c g).symm
      simp_rw [hbasis_eq, hdual_eq, hsmul_C, hright]
      exact hCsum f
    · have hsmul_C : ∀ (c : 𝕜) (g : PolydiscHardy p d),
          c • g = (algebraMap 𝕜 ℂ c) • g := fun c g ↦ (algebraMap_smul ℂ c g).symm
      simp_rw [hbasis_eq, hdual_eq, hsmul_C, map_mul, hright]
      exact hK f σ (fun n ↦ algebraMap 𝕜 ℂ (β n)) fun n hn ↦ by
        rw [norm_algebraMap_rclike_complex 𝕜]; exact hβ n hn
    · rw [hbasis_eq]; exact hCnorm n

end UnconditionalBasis

end PolydiscHardyExpansion
