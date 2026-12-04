module

public import PaperLib.Probability.RandomMatrixUniversality.BulkGapUniversality
public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCountingCLT
public import PaperLib.Probability.RandomMatrixUniversality.GueBulkCounting
public import PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
public import PaperLib.Probability.RandomMatrixUniversality.HermiteSineLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Costin--Lebowitz GUE Counting CLT and Unconditional Gustavsson Bulk Eigenvalue CLT

Pure-proofs under standard Lean axioms of:
1. **Costin--Lebowitz / Soshnikov GUE half-line counting CLT** (`gue_counting_clt_cdf` and
   `gue_counting_clt_tail`): for any bulk point `u ∈ (-2, 2)` and sequence `t_n → u`, the number
   of eigenvalues of `gaussianEnsemble 2 (n + 1)` in `[t_n, ∞)`, centered by
   `(n + 1) (1 - F_sc(t_n))` and normalized by `√(log (n + 1) / (2 π²))`, converges in CDF and
   upper tail to `gaussianReal 0 1`.
2. **Unconditional Gustavsson GUE bulk eigenvalue CLT** (`gustavsson_gue_bulk_clt`): for any
   `u ∈ (-2, 2)` and any sequence of indices `idx : ∀ n, Fin (n + 1)` whose semicircle quantiles
   `γ_n = semicircleQuantile (((idx n).1 + 1) / (n + 1))` converge to `u`, the rescaled
   fluctuation
   `((n + 1) λ_{idx n}(W_{n+1}) - (n + 1) γ_n) / (√(log (n + 1) / (2 π²)) / ρ_sc(u))`
   converges in distribution (CDF at every `x : ℝ`) to `gaussianReal 0 1`.

## Main declarations

* `ProbabilityTheory.gramKernel_hermiteFunction_eq_hermiteKernel`: bridges `gramKernel` of the
  first `N` Hermite functions with `hermiteKernel N`.
* `ProbabilityTheory.measureReal_gue_rescaled_eigenvalues_eq_detProbMeasure`: identifies the GUE
  probability of any measurable permutation-invariant rescaled-eigenvalue event with
  `(detProbMeasure (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)).real`.
* `ProbabilityTheory.semicircleQuantile_one`: `semicircleQuantile 1 = 2`.
* `ProbabilityTheory.gue_counting_clt_cdf`, `ProbabilityTheory.gue_counting_clt_tail`:
  Costin--Lebowitz / Soshnikov half-line counting CLTs for the complex GUE.
* `ProbabilityTheory.gustavsson_gue_bulk_clt`: unconditional Gustavsson bulk eigenvalue CLT for
  the complex GUE.
-/

public section
noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Hermite determinantal bridge and hyperplane nullity -/

/-- `gramKernel` of the first `N` Hermite functions equals `hermiteKernel N`. -/
theorem gramKernel_hermiteFunction_eq_hermiteKernel (N : ℕ) (x y : ℝ) :
    gramKernel (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x y = hermiteKernel N x y := by
  rw [gramKernel_apply, hermiteKernel_def, Fin.sum_univ_eq_sum_range
    (fun j ↦ TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j y) N]

private lemma memLp_hermiteFin (N : ℕ) (j : Fin N) :
    MemLp (TauCeti.hermiteFunction j.val) 2 volume :=
  TauCeti.memLp_two_hermiteFunction j.val

private lemma ortho_hermiteFin (N : ℕ) (j k : Fin N) :
    ∫ x, TauCeti.hermiteFunction j.val x * TauCeti.hermiteFunction k.val x =
      if j = k then 1 else 0 := by
  rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction]
  by_cases h : j = k
  · subst h; simp
  · have hval : j.val ≠ k.val := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

instance instIsProbabilityMeasureDetProbHermite (N : ℕ) :
    IsProbabilityMeasure (detProbMeasure (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)) :=
  isProbabilityMeasure_detProbMeasure (memLp_hermiteFin N) (ortho_hermiteFin N)

/-- Real-valued probability of any measurable permutation-invariant GUE rescaled-eigenvalue event
equals its probability under `detProbMeasure (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)`. -/
theorem measureReal_gue_rescaled_eigenvalues_eq_detProbMeasure (N : ℕ) (hN : 1 ≤ N)
    {E : Set (Fin N → ℝ)} (hE_meas : MeasurableSet E)
    (hE_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), x ∘ σ ∈ E ↔ x ∈ E) :
    (gaussianMatrixMeasure N).real {g | (fun i : Fin N ↦
        Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) ∈ E} =
      (detProbMeasure (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)).real E := by
  rw [Measure.real, measure_gue_rescaled_eigenvalues_eq_detDensity N hN hE_meas hE_symm,
    Measure.real, detProbMeasure_def, MeasureTheory.withDensity_apply _ hE_meas]

private lemma detPointCount_comp_perm {N : ℕ} (I : Set ℝ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) :
    detPointCount I (x ∘ σ) = detPointCount I x := by
  rw [detPointCount_def, detPointCount_def]
  have himg : σ '' {r : Fin N | (x ∘ σ) r ∈ I} = {r : Fin N | x r ∈ I} := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨s, hs, hsr⟩ ↦ hsr ▸ hs,
      fun hr ↦ ⟨σ.symm r, by simpa using hr, σ.apply_symm_apply r⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ σ.injective]

/-- Every coordinate hyperplane `{x : Fin N → ℝ | x r = T}` has Lebesgue measure zero. -/
private lemma volume_coord_eq_const_zero {N : ℕ} (r : Fin N) (T : ℝ) :
    (volume : Measure (Fin N → ℝ)) {x | x r = T} = 0 := by
  have hpre : {x : Fin N → ℝ | x r = T} =
      Set.univ.pi (fun i : Fin N ↦ if i = r then ({T} : Set ℝ) else Set.univ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx i ↦ by split_ifs with h <;> simp [h, hx],
      fun hx ↦ by simpa using hx r⟩
  rw [hpre, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)

/-- `detPointCount (Ioi T)` and `detPointCount (Ici T)` agree almost everywhere under
`detProbMeasure φ`. -/
private lemma detPointCount_Ioi_ae_eq_Ici {N : ℕ} (φ : Fin N → ℝ → ℝ) (T : ℝ) :
    (fun x : Fin N → ℝ ↦ detPointCount (Ioi T) x) =ᵐ[detProbMeasure φ]
      fun x ↦ detPointCount (Ici T) x := by
  have hsub : {x : Fin N → ℝ | detPointCount (Ioi T) x ≠ detPointCount (Ici T) x} ⊆
      ⋃ r : Fin N, {x : Fin N → ℝ | x r = T} := fun x hx ↦ by
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    have hset : {r : Fin N | x r ∈ Ioi T} = {r : Fin N | x r ∈ Ici T} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ici]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (Ne.symm (hnot r))⟩
    exact hx (by simp only [detPointCount_def, hset])
  have hvol_zero : (volume : Measure (Fin N → ℝ))
      {x | detPointCount (Ioi T) x ≠ detPointCount (Ici T) x} = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun r ↦ volume_coord_eq_const_zero r T)
  rw [Filter.EventuallyEq, ae_iff, detProbMeasure_def]
  exact withDensity_absolutelyContinuous _ _ hvol_zero

private lemma measureReal_detProbMeasure_Ioi_eq_Ici {N : ℕ} (φ : Fin N → ℝ → ℝ) (T : ℝ)
    (S : Set ℝ) :
    (detProbMeasure φ).real {x | (detPointCount (Ioi T) x : ℝ) ∈ S} =
      (detProbMeasure φ).real {x | (detPointCount (Ici T) x : ℝ) ∈ S} := by
  rw [Measure.real, Measure.real]
  congr 1
  refine measure_congr ?_
  filter_upwards [detPointCount_Ioi_ae_eq_Ici φ T] with x hx
  simp only [hx]

/-! ### Order-statistic duality and `semicircleQuantile 1 = 2` -/

/-- Order-statistic / point-count duality for a nondecreasing tuple `μ : Fin N → ℝ`:
`μ i ≤ t` iff at most `N - 1 - i.1` coordinates strictly exceed `t`. -/
private lemma monotone_le_iff_ncard_gt_le {N : ℕ} {μ : Fin N → ℝ} (hmono : Monotone μ)
    (i : Fin N) (t : ℝ) :
    μ i ≤ t ↔ {j : Fin N | t < μ j}.ncard ≤ N - 1 - i.1 := by
  constructor
  · intro hle
    have hsub : {j : Fin N | t < μ j} ⊆ {j : Fin N | i < j} := fun j hj ↦ by
      by_contra hji
      have hij : j ≤ i := not_lt.mp hji
      exact not_lt.mpr ((hmono hij).trans hle) hj
    calc {j : Fin N | t < μ j}.ncard ≤ {j : Fin N | i < j}.ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = N - 1 - i.1 := by
          rw [Set.ncard_eq_toFinset_card']
          have hfin : ({j : Fin N | i < j} : Set (Fin N)).toFinset = Finset.Ioi i := by
            ext j; simp
          rw [hfin, Fin.card_Ioi]
  · intro hcard
    by_contra hgt
    push Not at hgt
    have hsub : {j : Fin N | i ≤ j} ⊆ {j : Fin N | t < μ j} := fun j hij ↦
      lt_of_lt_of_le hgt (hmono hij)
    have hge : N - i.1 ≤ {j : Fin N | t < μ j}.ncard := by
      calc N - i.1 = (Finset.Ici i).card := (Fin.card_Ici i).symm
        _ = {j : Fin N | i ≤ j}.ncard := by
            rw [Set.ncard_eq_toFinset_card']
            congr 1; ext j; simp
        _ ≤ {j : Fin N | t < μ j}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

/-- Counting eigenvalues of `gaussianEnsemble 2 N g` strictly above `t` equals `detPointCount` on
`Ioi (√(N / 2) * t)` of the rescaled decreasing eigenvalues. -/
private lemma ncard_gt_increasingEigenvalue_eq_detPointCount {N : ℕ} (hN : 1 ≤ N)
    (g : Fin N × Fin N → ℝ) (t : ℝ) :
    {j : Fin N | t < increasingEigenvalue (gaussianEnsemble 2 N g)
      (isHermitian_gaussianEnsemble 2 N g) j}.ncard =
      detPointCount (Ioi (Real.sqrt ((N : ℝ) / 2) * t))
        (fun k : Fin N ↦ Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm k)) := by
  have hs_pos : 0 < Real.sqrt ((N : ℝ) / 2) := by positivity
  rw [detPointCount_def]
  have himg : Fin.revPerm '' {j : Fin N | t < increasingEigenvalue (gaussianEnsemble 2 N g)
      (isHermitian_gaussianEnsemble 2 N g) j} =
      {k : Fin N | Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm k) ∈
            Ioi (Real.sqrt ((N : ℝ) / 2) * t)} := by
    ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ioi,
      mul_lt_mul_iff_right₀ hs_pos, increasingEigenvalue_def]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa [Fin.revPerm_apply, finCongr_apply] using hj
    · intro hk
      refine ⟨Fin.revPerm k, ?_, Fin.revPerm.apply_symm_apply k⟩
      simpa [Fin.revPerm_apply, Fin.rev_rev, finCongr_apply] using hk
  rw [← himg, Set.ncard_image_of_injective _ Fin.revPerm.injective]

/-- Upper endpoint evaluation `semicircleQuantile 1 = 2`. -/
@[simp]
theorem semicircleQuantile_one : semicircleQuantile 1 = 2 := by
  rw [semicircleQuantile_def, Measure.quantile_def]
  have hset : {x : ℝ | (1 : ℝ) ≤ cdf (semicircleReal 0 1) x} = Ici (2 : ℝ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      rcases le_or_gt x (-2) with hle | hgt
      · rw [cdf_semicircleReal_zero_one_of_le_neg_two hle] at hx; linarith
      · have hstrict := strictMonoOn_cdf_semicircleReal_zero_one ⟨hgt.le, hlt.le⟩
          ⟨by norm_num, le_rfl⟩ hlt
        rw [cdf_semicircleReal_zero_one_of_two_le le_rfl] at hstrict
        linarith
    · intro hx
      rw [cdf_semicircleReal_zero_one_of_two_le hx]
  rw [hset, csInf_Ici]

/-! ### Costin--Lebowitz / Soshnikov GUE half-line counting CLT -/

/-- **Costin--Lebowitz / Soshnikov GUE bulk half-line counting CLT (CDF form)**:
for any `u ∈ (-2, 2)`, any sequence `t : ℕ → ℝ` converging to `u`, and every `x : ℝ`, the number
of eigenvalues of `gaussianEnsemble 2 (n + 1)` in `[t n, ∞)` (equivalently `(t n, ∞)`), centered
by `(n + 1) (1 - F_sc(t n))` and normalized by `√(log (n + 1) / (2 π²))`, converges in CDF to
`gaussianReal 0 1`. -/
theorem gue_counting_clt_cdf {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 u)) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (detProbMeasure
        (fun j : Fin (n + 1) ↦ TauCeti.hermiteFunction j.val)).real
        {y | ((detPointCount (Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n)) y : ℝ) -
            ((n + 1 : ℕ) : ℝ) * (1 - cdf (semicircleReal 0 1) (t n))) /
          Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) ≤ x})
      atTop (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  let φ : ∀ n : ℕ, Fin (n + 1) → ℝ → ℝ := fun n j ↦ TauCeti.hermiteFunction j.val
  let I : ℕ → Set ℝ := fun n ↦ Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n)
  let μ : ℕ → ℝ := fun n ↦ ∫ s in I n, gramKernel (φ n) s s
  let v : ℕ → ℝ := fun n ↦ ∫ s in I n, ∫ w in (I n)ᶜ, gramKernel (φ n) s w ^ 2
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (v n)
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * (1 - cdf (semicircleReal 0 1) (t n))
  let b : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2))
  have hv_eq : ∀ n : ℕ, v n =
      ∫ X in Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n),
        ∫ Y in (Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n))ᶜ,
          hermiteKernel (n + 1) X Y ^ 2 := fun n ↦ by
    simp only [v, I, φ, gramKernel_hermiteFunction_eq_hermiteKernel]
  have hμ_eq : ∀ n : ℕ, μ n =
      ∫ X in Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n),
        hermiteKernel (n + 1) X X := fun n ↦ by
    simp only [μ, I, φ, gramKernel_hermiteFunction_eq_hermiteKernel]
  have hrat : Tendsto (fun n : ℕ ↦ v n / (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)))
      atTop (𝓝 1) := by
    simpa only [hv_eq] using tendsto_variance_hermiteKernel_Ici_div_log hu ht
  have hlog_top :
      Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).atTop_div_const (by positivity)
  have hb_top : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp hlog_top
  have hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    exact Real.sqrt_pos.mpr (div_pos (Real.log_pos hgt1) (by positivity))
  have hv_top : Tendsto v atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) ≤ v n := by
      filter_upwards [hrat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        eventually_ge_atTop 1] with n hlt hn
      have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
      have hden : 0 < Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2) :=
        div_pos (Real.log_pos hgt1) (by positivity)
      exact ((lt_div_iff₀ hden).mp hlt).le
    exact tendsto_atTop_mono' atTop hev (hlog_top.const_mul_atTop (by norm_num))
  have hcdf_base := fun s : ℝ ↦ tendsto_cdf_detPointCount_gaussianReal
    (φ := φ) (fun n ↦ memLp_hermiteFin (n + 1)) (fun n ↦ ortho_hermiteFin (n + 1))
    (fun _ ↦ measurableSet_Ici) hv_top s
  have hscale : Tendsto (fun n : ℕ ↦ σ n / b n) atTop (𝓝 1) := by
    have hsq : ∀ᶠ n : ℕ in atTop, σ n / b n =
        Real.sqrt (v n / (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2))) := by
      filter_upwards [eventually_ge_atTop 1, hv_top.eventually_gt_atTop 0] with n hn hvn
      simp only [σ, b]
      rw [Real.sqrt_div hvn.le]
    simpa only [Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hrat).congr'
        (Filter.EventuallyEq.symm hsq)
  set δ : ℝ := min ((u + 2) / 2) ((2 - u) / 2)
  have hδ0 : 0 < δ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hδ2 : δ < 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hu.2])
  obtain ⟨Cm, hCm, Nm, _, hmean⟩ := exists_abs_integral_hermiteKernel_Ici_sub_le hδ0 hδ2
  have ht_ev : ∀ᶠ n in atTop, t n ∈ Icc (-2 + δ) (2 - δ) :=
    ht.eventually (Icc_mem_nhds
      (by simp only [δ]; linarith [min_le_left ((u + 2) / 2) ((2 - u) / 2), hu.1])
      (by simp only [δ]; linarith [min_le_right ((u + 2) / 2) ((2 - u) / 2), hu.2]))
  have hshift : Tendsto (fun n : ℕ ↦ (μ n - a n) / b n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := Cm)).div_atTop hb_top)
    filter_upwards [ht_ev, eventually_ge_atTop Nm, hb_pos] with n htn hn hbn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hbn, hμ_eq]
    exact div_le_div_of_nonneg_right (hmean (n + 1) (by omega) (t n) htn) hbn.le
  exact tendsto_cdf_of_tendsto_gaussian_affine_perturb hcdf_base hb_pos hshift hscale x

/-- **Costin--Lebowitz / Soshnikov GUE bulk half-line counting CLT (upper-tail form)**. -/
theorem gue_counting_clt_tail {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 u)) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real
        {g | x ≤ (({j : Fin (n + 1) | t n ≤
            increasingEigenvalue (gaussianEnsemble 2 (n + 1) g)
              (isHermitian_gaussianEnsemble 2 (n + 1) g) j}.ncard : ℝ) -
            ((n + 1 : ℕ) : ℝ) * (1 - cdf (semicircleReal 0 1) (t n))) /
          Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2))})
      atTop (𝓝 ((gaussianReal 0 1).real (Ici x))) := by
  let φ : ∀ n : ℕ, Fin (n + 1) → ℝ → ℝ := fun n j ↦ TauCeti.hermiteFunction j.val
  let I : ℕ → Set ℝ := fun n ↦ Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n)
  let μ : ℕ → ℝ := fun n ↦ ∫ s in I n, gramKernel (φ n) s s
  let v : ℕ → ℝ := fun n ↦ ∫ s in I n, ∫ w in (I n)ᶜ, gramKernel (φ n) s w ^ 2
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (v n)
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * (1 - cdf (semicircleReal 0 1) (t n))
  let b : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2))
  have hrat : Tendsto (fun n : ℕ ↦ v n / (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)))
      atTop (𝓝 1) := by
    simpa only [v, I, φ, gramKernel_hermiteFunction_eq_hermiteKernel] using
      tendsto_variance_hermiteKernel_Ici_div_log hu ht
  have hlog_top :
      Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).atTop_div_const (by positivity)
  have hb_top : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp hlog_top
  have hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    exact Real.sqrt_pos.mpr (div_pos (Real.log_pos hgt1) (by positivity))
  have hv_top : Tendsto v atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) ≤ v n := by
      filter_upwards [hrat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        eventually_ge_atTop 1] with n hlt hn
      have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
      have hden : 0 < Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2) :=
        div_pos (Real.log_pos hgt1) (by positivity)
      exact ((lt_div_iff₀ hden).mp hlt).le
    exact tendsto_atTop_mono' atTop hev (hlog_top.const_mul_atTop (by norm_num))
  have htail_base := fun s : ℝ ↦ tendsto_tail_detPointCount_gaussianReal
    (φ := φ) (fun n ↦ memLp_hermiteFin (n + 1)) (fun n ↦ ortho_hermiteFin (n + 1))
    (fun _ ↦ measurableSet_Ici) hv_top s
  have hscale : Tendsto (fun n : ℕ ↦ σ n / b n) atTop (𝓝 1) := by
    have hsq : ∀ᶠ n : ℕ in atTop, σ n / b n =
        Real.sqrt (v n / (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2))) := by
      filter_upwards [eventually_ge_atTop 1, hv_top.eventually_gt_atTop 0] with n hn hvn
      simp only [σ, b]; rw [Real.sqrt_div hvn.le]
    simpa only [Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hrat).congr'
        (Filter.EventuallyEq.symm hsq)
  set δ : ℝ := min ((u + 2) / 2) ((2 - u) / 2)
  have hδ0 : 0 < δ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hδ2 : δ < 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hu.2])
  obtain ⟨Cm, _, Nm, _, hmean⟩ := exists_abs_integral_hermiteKernel_Ici_sub_le hδ0 hδ2
  have ht_ev : ∀ᶠ n in atTop, t n ∈ Icc (-2 + δ) (2 - δ) :=
    ht.eventually (Icc_mem_nhds
      (by simp only [δ]; linarith [min_le_left ((u + 2) / 2) ((2 - u) / 2), hu.1])
      (by simp only [δ]; linarith [min_le_right ((u + 2) / 2) ((2 - u) / 2), hu.2]))
  have hshift : Tendsto (fun n : ℕ ↦ (μ n - a n) / b n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := Cm)).div_atTop hb_top)
    filter_upwards [ht_ev, eventually_ge_atTop Nm, hb_pos] with n htn hn hbn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hbn]
    simpa only [μ, I, φ, gramKernel_hermiteFunction_eq_hermiteKernel] using
      div_le_div_of_nonneg_right (hmean (n + 1) (by omega) (t n) htn) hbn.le
  have hdet_lim := tendsto_tail_of_tendsto_gaussian_affine_perturb htail_base hb_pos hshift hscale x
  refine hdet_lim.congr fun n ↦ ?_
  let E : Set (Fin (n + 1) → ℝ) :=
    {y | x ≤ ((detPointCount (I n) y : ℝ) - a n) / b n}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (((measurable_from_nat.comp (measurable_detPointCount measurableSet_Ici)).sub
        measurable_const).div measurable_const)
  have hE_symm : ∀ (σp : Equiv.Perm (Fin (n + 1))) (y : Fin (n + 1) → ℝ), y ∘ σp ∈ E ↔ y ∈ E :=
    fun σp y ↦ by simp only [E, Set.mem_ofPred_eq, detPointCount_comp_perm]
  rw [← measureReal_gue_rescaled_eigenvalues_eq_detProbMeasure (n + 1) (by omega) hE_meas hE_symm]
  congr 1; ext g
  have hs_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  have hncard : {j : Fin (n + 1) | t n ≤
      increasingEigenvalue (gaussianEnsemble 2 (n + 1) g)
        (isHermitian_gaussianEnsemble 2 (n + 1) g) j}.ncard =
      detPointCount (I n) (fun k : Fin (n + 1) ↦ Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues₀
          (finCongr (Fintype.card_fin (n + 1)).symm k)) := by
    rw [detPointCount_def]
    have himg : Fin.revPerm '' {j : Fin (n + 1) | t n ≤
        increasingEigenvalue (gaussianEnsemble 2 (n + 1) g)
          (isHermitian_gaussianEnsemble 2 (n + 1) g) j} =
        {k : Fin (n + 1) | Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues₀
            (finCongr (Fintype.card_fin (n + 1)).symm k) ∈ I n} := by
      ext k
      simp only [Set.mem_image, Set.mem_ofPred_eq, I, Set.mem_Ici,
        mul_le_mul_iff_right₀ hs_pos, increasingEigenvalue_def]
      constructor
      · rintro ⟨j, hj, rfl⟩
        simpa [Fin.revPerm_apply, finCongr_apply] using hj
      · intro hk
        refine ⟨Fin.revPerm k, ?_, Fin.revPerm.apply_symm_apply k⟩
        simpa [Fin.revPerm_apply, Fin.rev_rev, finCongr_apply] using hk
    rw [← himg, Set.ncard_image_of_injective _ Fin.revPerm.injective]
  simp only [E, a, b, Set.mem_ofPred_eq, hncard]

/-! ### Unconditional Gustavsson GUE bulk eigenvalue CLT -/

/-- **Unconditional Gustavsson GUE bulk eigenvalue Central Limit Theorem (2005)**:
for any bulk point `u ∈ (-2, 2)`, any index sequence `idx : ∀ n, Fin (n + 1)` whose standard
semicircle quantiles `semicircleQuantile (((idx n).1 + 1) / (n + 1))` converge to `u`, and every
`x : ℝ`, the normalized eigenvalue fluctuation
`((n + 1) λ_{idx n}(W_{n+1}) - (n + 1) γ_n) / (√(log (n + 1) / (2 π²)) / ρ_sc(u))`
converges in CDF to `gaussianReal 0 1`. -/
theorem gustavsson_gue_bulk_clt {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    {idx : ∀ n : ℕ, Fin (n + 1)}
    (hidx : Tendsto
      (fun n : ℕ ↦ semicircleQuantile ((((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 u))
    (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real
        {g | (((n + 1 : ℕ) : ℝ) *
              increasingEigenvalue (gaussianEnsemble 2 (n + 1) g)
                (isHermitian_gaussianEnsemble 2 (n + 1) g) (idx n) -
            ((n + 1 : ℕ) : ℝ) *
              semicircleQuantile ((((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) /
          (Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) /
            stdSemicircleDensity u) ≤ x})
      atTop (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  have hρ_pos : 0 < stdSemicircleDensity u := stdSemicircleDensity_pos_iff.mpr hu
  let q : ℕ → ℝ := fun n ↦ (((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)
  let γ : ℕ → ℝ := fun n ↦ semicircleQuantile (q n)
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2))
  let t : ℕ → ℝ := fun n ↦ γ n + x * σ n / (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u)
  -- `σ n / (n + 1) → 0`, hence `t n → u`.
  have hlog_top :
      Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).atTop_div_const (by positivity)
  have hσ_top : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp hlog_top
  have hσ_pos : ∀ᶠ n : ℕ in atTop, 0 < σ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    exact Real.sqrt_pos.mpr (div_pos (Real.log_pos hgt1) (by positivity))
  have hσ_div_n : Tendsto (fun n : ℕ ↦ σ n / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    filter_upwards [eventually_ge_atTop 1, hσ_pos] with n hn hσn
    have hNp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hσn, abs_of_pos hNp]
    have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hNp]
    have hσ_le : σ n ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      exact (div_le_self (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))) h2pi).trans
        hlog_le
    calc σ n / ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hσ_le hNp.le
      _ = (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          rw [div_eq_div_iff hNp.ne' (Real.sqrt_pos.mpr hNp).ne', one_mul,
            Real.mul_self_sqrt hNp.le]
  have hshift_t : Tendsto (fun n : ℕ ↦ x * σ n / (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ x * σ n / (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u)) =
        fun n ↦ (x / stdSemicircleDensity u) * (σ n / ((n + 1 : ℕ) : ℝ)) := by
      funext n; ring
    rw [heq]; simpa using hσ_div_n.const_mul (x / stdSemicircleDensity u)
  have ht_lim : Tendsto t atTop (𝓝 u) := by
    simpa only [t, γ, q, add_zero] using hidx.add hshift_t
  -- Eventually `q n ∈ Ioo 0 1` (since `γ n → u < 2 = semicircleQuantile 1`).
  have hq_mem : ∀ᶠ n : ℕ in atTop, q n ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hidx.eventually (gt_mem_nhds hu.2)] with n hlt2
    have hNp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hq_pos : 0 < q n := div_pos (by positivity) hNp
    have hq_le1 : q n ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast (idx n).is_lt)
    refine ⟨hq_pos, lt_of_le_of_ne hq_le1 fun heq ↦ ?_⟩
    change γ n < 2 at hlt2
    simp only [γ, heq, semicircleQuantile_one] at hlt2
    exact lt_irrefl 2 hlt2
  -- Mean Value Theorem expansion of `(n + 1) * (1 - F_sc(t n))`.
  let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * (1 - cdf (semicircleReal 0 1) (t n))
  let k_lim : ℕ → ℝ := fun n ↦ (((n + 1 - 1 - (idx n).1 : ℕ) : ℝ) - m n) / σ n
  have hk_lim : Tendsto k_lim atTop (𝓝 x) := by
    -- By MVT between `γ n` and `t n`, `F_sc(t n) - F_sc(γ n) = ρ_sc(ξ_n) * (t n - γ n)`
    -- for some `ξ_n ∈ uIcc (γ n) (t n)`. Since both `γ n → u` and `t n → u`, `ρ_sc(ξ_n) → ρ_sc(u)`.
    have hmvt : ∀ᶠ n : ℕ in atTop, ∃ ξ ∈ Set.uIcc (γ n) (t n),
        k_lim n = x * (stdSemicircleDensity ξ / stdSemicircleDensity u) := by
      filter_upwards [hq_mem, hσ_pos] with n hqn hσn
      have hNp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcdf_γ : cdf (semicircleReal 0 1) (γ n) = q n := cdf_semicircleQuantile hqn
      have hnat_cast : ((n + 1 - 1 - (idx n).1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (1 - q n) := by
        have hlt : (idx n).1 < n + 1 := (idx n).is_lt
        have h1 : n + 1 - 1 - (idx n).1 = n - (idx n).1 := by omega
        have hle : (idx n).1 ≤ n := by omega
        rw [h1, Nat.cast_sub hle]; simp only [q]
        field_simp [hNp.ne']; push_cast; ring
      by_cases hgt : γ n = t n
      · refine ⟨γ n, Set.left_mem_uIcc, ?_⟩
        have hx0 : x = 0 := by
          have hd : x * σ n / (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u) = 0 := by
            dsimp only [t] at hgt; linarith
          rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right (by positivity)) with
            hx0 | hσ0
          · exact hx0
          · exact absurd hσ0 hσn.ne'
        simp only [k_lim, m, ← hgt, hcdf_γ, hnat_cast, sub_self, zero_div, hx0, zero_mul]
      · rcases lt_or_gt_of_ne hgt with hlt | hlt
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (cdf (semicircleReal 0 1))
            stdSemicircleDensity hlt
            (fun z _ ↦ (hasDerivAt_cdf_semicircleReal_zero_one z).continuousAt.continuousWithinAt)
            (fun z _ ↦ hasDerivAt_cdf_semicircleReal_zero_one z)
          refine ⟨ξ, Set.uIcc_of_le hlt.le ▸ ⟨hξ_mem.1.le, hξ_mem.2.le⟩, ?_⟩
          have hdiff_cdf : cdf (semicircleReal 0 1) (t n) - q n =
              stdSemicircleDensity ξ * (t n - γ n) := by
            rw [← hcdf_γ, (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq]
          have hsub_t : t n - γ n = x * σ n / (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u) := by
            simp only [t]; ring
          simp only [k_lim, m, hnat_cast]
          have hnum : ((n + 1 : ℕ) : ℝ) * (1 - q n) -
              ((n + 1 : ℕ) : ℝ) * (1 - cdf (semicircleReal 0 1) (t n)) =
              ((n + 1 : ℕ) : ℝ) * (cdf (semicircleReal 0 1) (t n) - q n) := by ring
          rw [hnum, hdiff_cdf, hsub_t]
          field_simp [hNp.ne', hσn.ne', hρ_pos.ne']
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (cdf (semicircleReal 0 1))
            stdSemicircleDensity hlt
            (fun z _ ↦ (hasDerivAt_cdf_semicircleReal_zero_one z).continuousAt.continuousWithinAt)
            (fun z _ ↦ hasDerivAt_cdf_semicircleReal_zero_one z)
          refine ⟨ξ, Set.uIcc_of_ge hlt.le ▸ ⟨hξ_mem.1.le, hξ_mem.2.le⟩, ?_⟩
          have hdiff_cdf : q n - cdf (semicircleReal 0 1) (t n) =
              stdSemicircleDensity ξ * (γ n - t n) := by
            rw [← hcdf_γ, (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq]
          have hsub_t : γ n - t n = -(x * σ n / (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u)) := by
            simp only [t]; ring
          simp only [k_lim, m, hnat_cast]
          have hnum : ((n + 1 : ℕ) : ℝ) * (1 - q n) -
              ((n + 1 : ℕ) : ℝ) * (1 - cdf (semicircleReal 0 1) (t n)) =
              -((n + 1 : ℕ) : ℝ) * (q n - cdf (semicircleReal 0 1) (t n)) := by ring
          rw [hnum, hdiff_cdf, hsub_t]
          field_simp [hNp.ne', hσn.ne', hρ_pos.ne']
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hmvt
      refine ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨ξ, _, hkn⟩ := hN₀ n hn
      simp [hkn, hε]
    · have hε' : 0 < ε * stdSemicircleDensity u / |x| :=
        div_pos (mul_pos hε hρ_pos) (abs_pos.mpr hx0)
      obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousAt_iff.mp
        continuous_stdSemicircleDensity.continuousAt (ε * stdSemicircleDensity u / |x|) hε'
      have hγ_close := (Metric.tendsto_atTop.mp hidx δu hδu_pos)
      have ht_close := (Metric.tendsto_atTop.mp ht_lim δu hδu_pos)
      obtain ⟨N₁, hN₁⟩ := hγ_close
      obtain ⟨N₂, hN₂⟩ := ht_close
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hmvt
      refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
      have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      obtain ⟨ξ, hξ_mem, hkn⟩ := hN₃ n hn3
      have hξ_dist : dist ξ u < δu := by
        have hd1 := hN₁ n hn1
        have hd2 := hN₂ n hn2
        rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
        rcases le_total (γ n) (t n) with hle | hle
        · rw [Set.uIcc_of_le hle] at hξ_mem
          exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
        · rw [Set.uIcc_of_ge hle] at hξ_mem
          exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
      have hρ_diff := hδu hξ_dist
      rw [Real.dist_eq] at hρ_diff ⊢
      rw [hkn, show x * (stdSemicircleDensity ξ / stdSemicircleDensity u) - x =
          (x / stdSemicircleDensity u) * (stdSemicircleDensity ξ - stdSemicircleDensity u) by
            field_simp [hρ_pos.ne'],
        abs_mul, abs_div, abs_of_pos hρ_pos]
      calc |x| / stdSemicircleDensity u * |stdSemicircleDensity ξ - stdSemicircleDensity u|
          < |x| / stdSemicircleDensity u * (ε * stdSemicircleDensity u / |x|) :=
            mul_lt_mul_of_pos_left hρ_diff (div_pos (abs_pos.mpr hx0) hρ_pos)
        _ = ε := by field_simp [abs_ne_zero.mpr hx0, hρ_pos.ne']
  -- Apply `gue_counting_clt_cdf` + `tendsto_cdf_of_tendsto_gaussian_affine_perturb`!
  have hcdf_count := fun s : ℝ ↦ gue_counting_clt_cdf hu ht_lim s
  let a_pert : ℕ → ℝ := fun n ↦ ((n + 1 - 1 - (idx n).1 : ℕ) : ℝ) - x * σ n
  have hshift_pert : Tendsto (fun n : ℕ ↦ (m n - a_pert n) / σ n) atTop (𝓝 0) := by
    have heq : ∀ᶠ n : ℕ in atTop, (m n - a_pert n) / σ n = x - k_lim n := by
      filter_upwards [hσ_pos] with n hσn
      simp only [a_pert, k_lim]
      field_simp [hσn.ne']; ring
    simpa only [sub_self] using
      (tendsto_const_nhds.sub hk_lim).congr' (Filter.EventuallyEq.symm heq)
  have hscale_pert : Tendsto (fun n : ℕ ↦ σ n / σ n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ_pos] with n hσn
    exact (div_self hσn.ne').symm
  have hpert := tendsto_cdf_of_tendsto_gaussian_affine_perturb
    hcdf_count hσ_pos hshift_pert hscale_pert x
  -- Finally, identify the `n`-th term of `hpert` with the eigenvalue probability!
  refine hpert.congr' ?_
  filter_upwards [hσ_pos] with n hσn
  have hNp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  -- Rewrite `detPointCount (Ici ...)` to `detPointCount (Ioi ...)` via hyperplane nullity.
  let φn : Fin (n + 1) → ℝ → ℝ := fun j ↦ TauCeti.hermiteFunction j.val
  let Tn : ℝ := Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n
  have hIoi_eq :
      (detProbMeasure φn).real
        {y | ((detPointCount (Ici Tn) y : ℝ) - a_pert n) / σ n ≤ x} =
      (detProbMeasure φn).real
        {y | (detPointCount (Ioi Tn) y : ℝ) ≤ ((n + 1 - 1 - (idx n).1 : ℕ) : ℝ)} := by
    have hset : {y : Fin (n + 1) → ℝ | ((detPointCount (Ici Tn) y : ℝ) - a_pert n) / σ n ≤ x} =
        {y | (detPointCount (Ici Tn) y : ℝ) ∈ Iic (((n + 1 - 1 - (idx n).1 : ℕ) : ℝ))} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_Iic, a_pert, div_le_iff₀ hσn]
      constructor <;> intro h <;> linarith
    rw [hset, ← measureReal_detProbMeasure_Ioi_eq_Ici φn Tn]
    rfl
  change (detProbMeasure φn).real
      {y | ((detPointCount (Ici Tn) y : ℝ) - a_pert n) / σ n ≤ x} = _
  rw [hIoi_eq]
  let E : Set (Fin (n + 1) → ℝ) :=
    {y | (detPointCount (Ioi Tn) y : ℝ) ≤ ((n + 1 - 1 - (idx n).1 : ℕ) : ℝ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_from_nat.comp (measurable_detPointCount measurableSet_Ioi))
      measurable_const
  have hE_symm : ∀ (σp : Equiv.Perm (Fin (n + 1))) (y : Fin (n + 1) → ℝ), y ∘ σp ∈ E ↔ y ∈ E :=
    fun σp y ↦ by simp only [E, Set.mem_ofPred_eq, detPointCount_comp_perm]
  rw [← measureReal_gue_rescaled_eigenvalues_eq_detProbMeasure (n + 1) (by omega) hE_meas hE_symm]
  congr 1; ext g
  simp only [E, Set.mem_ofPred_eq]
  rw [← ncard_gt_increasingEigenvalue_eq_detPointCount (by omega) g (t n), Nat.cast_le,
    ← monotone_le_iff_ncard_gt_le
      (monotone_increasingEigenvalue (gaussianEnsemble 2 (n + 1) g)
        (isHermitian_gaussianEnsemble 2 (n + 1) g)) (idx n) (t n)]
  have hscale_pos : 0 < σ n / stdSemicircleDensity u := div_pos hσn hρ_pos
  rw [div_le_iff₀ hscale_pos]
  simp only [t, γ, q, σ]
  constructor
  · intro hle
    have hm := mul_le_mul_of_nonneg_left hle hNp.le
    have h1 : ((n + 1 : ℕ) : ℝ) *
        (semicircleQuantile ((((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) +
          x * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) /
            (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u)) =
        ((n + 1 : ℕ) : ℝ) * semicircleQuantile ((((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) +
          x * (Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) /
            stdSemicircleDensity u) := by
      field_simp [hNp.ne', hρ_pos.ne']
    linarith
  · intro hle
    have h1 : ((n + 1 : ℕ) : ℝ) *
        increasingEigenvalue (gaussianEnsemble 2 (n + 1) g)
          (isHermitian_gaussianEnsemble 2 (n + 1) g) (idx n) ≤
        ((n + 1 : ℕ) : ℝ) *
          (semicircleQuantile ((((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) +
            x * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) /
              (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u)) := by
      have heq : ((n + 1 : ℕ) : ℝ) *
          (semicircleQuantile ((((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) +
            x * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) /
              (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity u)) =
          ((n + 1 : ℕ) : ℝ) * semicircleQuantile ((((idx n).1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) +
            x * (Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) /
              stdSemicircleDensity u) := by
        field_simp [hNp.ne', hρ_pos.ne']
      linarith
    exact le_of_mul_le_mul_left h1 hNp

end ProbabilityTheory

end
