module

public import PaperLib.Analysis.PositiveDefinite.MercerBessel
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef

import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Mercer Countable Eigenfunction Expansions and Strictly Positive-Definite Enumerations

On a compact metric space `X` equipped with a finite open-positive Borel measure `μ`, this module
builds on `PaperLib.Analysis.PositiveDefinite.MercerBessel` and
`PaperLib.Analysis.PositiveDefinite.StrictPosDef` to prove:

1. **Countable continuous eigenfunction expansion (`MeasureTheory.exists_mercerExpansion`)**: for
   every continuous positive-semidefinite kernel `K : C(X × X, ℝ)`, there exist a countable index
   type `ι` with decidable equality, strictly positive summable eigenvalues `lam : ι → ℝ`, and
   continuous `L²(μ)`-orthonormal eigenfunctions `φ : ι → C(X, ℝ)` satisfying the pointwise
   integral equation, trace and Hilbert–Schmidt identities, and pointwise, absolute, and uniform
   convergence on `X × X`.
2. **Strictly positive-definite `ℕ`-indexed expansion
   (`MeasureTheory.exists_nat_mercerExpansion_of_isStrictlyPosDef`)**: when `X` is infinite and `K`
   is strictly positive definite (`Matrix.IsStrictlyPosDef`), the positive spectrum is countably
   infinite and admits a nonincreasing enumeration `(lam k, φ k)_{k : ℕ}` with `0 < lam k` and
   uniform convergence of `Finset.range N` partial sums.

## Main declarations

- `MeasureTheory.exists_mercerExpansion`
- `MeasureTheory.exists_nat_mercerExpansion_of_isStrictlyPosDef`
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

universe u

namespace MeasureTheory

section MercerEigenbasisCompact

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private lemma continuousMap_integrable_eig (f : C(X, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuousMap_eq_zero_of_toLp_eq_zero_eig [μ.IsOpenPosMeasure]
    (f : C(X, ℝ)) (hf : f.toLp 2 μ ℝ = 0) : f = 0 := by
  have hae : (f : X → ℝ) =ᵐ[μ] (0 : X → ℝ) := by
    filter_upwards [f.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
      Lp.coeFn_zero ℝ 2 μ] with z hfz hz0
    have h : (f.toLp 2 μ ℝ : X → ℝ) z = (0 : Lp ℝ 2 μ) z := by rw [hf]
    exact hfz.symm.trans (h.trans hz0)
  exact DFunLike.ext' (μ.eq_of_ae_eq hae f.continuous continuous_zero)

private lemma continuous_integral_kernel_mul_eig (K : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
    Continuous (fun x : X ↦ ∫ y : X, K (x, y) * u y ∂μ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hu_int : Integrable (fun y : X ↦ |u y|) μ := by
    simpa using ((Lp.memLp u).integrable one_le_two).norm
  set I : ℝ := ∫ y : X, |u y| ∂μ
  have hI_pos : 0 < I + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / (I + 1)) (div_pos hε hI_pos)
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  have hint_x (z : X) : Integrable (fun y : X ↦ K (z, y) * u y) μ :=
    memLp_one_iff_integrable.1 (((⟨fun y ↦ K (z, y),
      K.continuous.comp (Continuous.prodMk_right z)⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul
      (Lp.memLp u))
  rw [Real.dist_eq, ← integral_sub (hint_x x') (hint_x x)]
  calc |∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂μ|
      = ‖∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : X, ‖K (x', y) * u y - K (x, y) * u y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : X, (ε / (I + 1)) * |u y| ∂μ := by
        refine integral_mono ((hint_x x').sub (hint_x x)).norm (hu_int.const_mul _) fun y ↦ ?_
        have hp : dist (x', y) (x, y) < δ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt hx' hδ_pos
        have hK : |K (x', y) - K (x, y)| ≤ ε / (I + 1) := (Real.dist_eq _ _ ▸ hδ_uc hp).le
        rw [Real.norm_eq_abs, show K (x', y) * u y - K (x, y) * u y =
          (K (x', y) - K (x, y)) * u y by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    _ = (ε / (I + 1)) * I := integral_const_mul _ _
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hI_pos]; linarith

private lemma inner_lp_continuousMap_eq_integral_eig (v : Lp ℝ 2 μ) (g : C(X, ℝ)) :
    ⟪v, g.toLp 2 μ ℝ⟫_ℝ = ∫ y : X, g y * v y ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
  rw [hy, RCLike.inner_apply, RCLike.conj_to_real]

private lemma integral_mul_continuousMap_eq_inner_eig (φ ψ : C(X, ℝ)) :
    ∫ x : X, φ x * ψ x ∂μ = ⟪φ.toLp 2 μ ℝ, ψ.toLp 2 μ ℝ⟫_ℝ := by
  rw [inner_lp_continuousMap_eq_integral_eig]; exact integral_congr_ae <|
    (φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).mono fun x hx ↦ by dsimp only; rw [hx, mul_comm]

private lemma kernel_integral_eq_of_toLp_eq_eig (K : C(X × X, ℝ)) {ψ : C(X, ℝ)}
    {v : Lp ℝ 2 μ} (hv : ψ.toLp 2 μ ℝ = v) (x : X) :
    ∫ y : X, K (x, y) * ψ y ∂μ = ∫ y : X, K (x, y) * v y ∂μ := by
  have hae : (ψ : X → ℝ) =ᵐ[μ] v :=
    (ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).symm.trans (hv ▸ EventuallyEq.rfl)
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy
  rw [hy]

private lemma tendsto_integral_mul_of_tendstoUniformly_eig {ι : Type*} (F : Finset ι → X → ℝ)
    (f : X → ℝ) (hF_cont : ∀ s, Continuous (F s)) (hf_cont : Continuous f)
    (hF_unif : TendstoUniformly F f atTop) (v : Lp ℝ 2 μ) :
    Tendsto (fun s : Finset ι ↦ ∫ y : X, F s y * v y ∂μ) atTop
      (𝓝 (∫ y : X, f y * v y ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv_int : Integrable (fun y : X ↦ |v y|) μ := by
    simpa using ((Lp.memLp v).integrable one_le_two).norm
  set I : ℝ := ∫ y : X, |v y| ∂μ
  have hI_pos : 0 < I + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  have hint_F (s : Finset ι) : Integrable (fun y : X ↦ F s y * v y) μ :=
    memLp_one_iff_integrable.1
      (((⟨F s, hF_cont s⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul (Lp.memLp v))
  have hint_f : Integrable (fun y : X ↦ f y * v y) μ :=
    memLp_one_iff_integrable.1
      (((⟨f, hf_cont⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul (Lp.memLp v))
  filter_upwards [(Metric.tendstoUniformly_iff.1 hF_unif) (ε / (I + 1)) (div_pos hε hI_pos)]
    with s hs
  rw [Real.dist_eq, ← integral_sub (hint_F s) hint_f]
  calc |∫ y : X, (F s y * v y - f y * v y) ∂μ|
      = ‖∫ y : X, (F s y * v y - f y * v y) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : X, ‖F s y * v y - f y * v y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : X, (ε / (I + 1)) * |v y| ∂μ := by
        refine integral_mono ((hint_F s).sub hint_f).norm (hv_int.const_mul _) fun y ↦ ?_
        have hbd : |F s y - f y| ≤ ε / (I + 1) := by
          simpa only [Real.dist_eq, abs_sub_comm] using (hs y).le
        rw [Real.norm_eq_abs, show F s y * v y - f y * v y = (F s y - f y) * v y by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    _ = (ε / (I + 1)) * I := integral_const_mul _ _
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hI_pos]; linarith

/-- **Mercer eigenfunction expansion on compact metric spaces**: for any continuous
positive-semidefinite kernel `K : C(X × X, ℝ)` on a compact metric space `X` equipped with a
finite open-positive Borel measure `μ`, there exist a countable index type `ι` with decidable
equality, strictly positive summable eigenvalues `lam : ι → ℝ`, and continuous
`L²(μ)`-orthonormal eigenfunctions `φ : ι → C(X, ℝ)` satisfying the pointwise integral equation,
trace and Hilbert–Schmidt identities, and pointwise, absolute, and uniform convergence of the
Mercer series on `X × X`. -/
theorem exists_mercerExpansion [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (ι : Type u) (_ : Countable ι) (_ : DecidableEq ι) (lam : ι → ℝ) (φ : ι → C(X, ℝ)),
      (∀ i, 0 < lam i) ∧
      Summable lam ∧
      (∑' i, lam i = ∫ x, K (x, x) ∂μ) ∧
      (∑' i, lam i ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ) ∧
      (∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0) ∧
      (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = lam i * φ i x) ∧
      (∀ x y, HasSum (fun i ↦ lam i * φ i x * φ i y) (K (x, y))) ∧
      (∀ x y, Summable (fun i ↦ |lam i * φ i x * φ i y|)) ∧
      TendstoUniformly
        (fun f : Finset ι ↦ fun p : X × X ↦ ∑ i ∈ f, lam i * φ i p.1 * φ i p.2) K atTop := by
  classical
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  have hTK_pos : T_K.IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) (K := K) hK_psd
  have hTK_comp : IsCompactOperator T_K := isCompactOperator_hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTK_comp hTK_pos.isSymmetric
  have hTe (i : s) : T_K (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have hpos := hTK_pos.inner_nonneg_right (e i)
    rwa [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
      at hpos
  let ι : Type u := {i : s // 0 < nu i}
  let instDec : DecidableEq ι := inferInstance
  let lam : ι → ℝ := fun r ↦ nu r.1
  let φ : ι → C(X, ℝ) := fun r ↦
    ⟨fun x ↦ (nu r.1)⁻¹ * ∫ y, K (x, y) * (e r.1) y ∂μ,
      continuous_const.mul (continuous_integral_kernel_mul_eig K (e r.1))⟩
  have hlam_pos (r : ι) : 0 < lam r := r.2
  have hφ_toLp (r : ι) : (φ r).toLp 2 μ ℝ = e r.1 := by
    have h1 : (φ r).toLp 2 μ ℝ = (nu r.1)⁻¹ • T_K (e r.1) := by
      refine Lp.ext ?_
      filter_upwards [(φ r).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
        Lp.coeFn_smul (nu r.1)⁻¹ (T_K (e r.1)), coeFn_hilbertSchmidtIntegralCLM K_Lp (e r.1),
        Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
        with x hφx hsmul hTKx hKx
      rw [hφx, hsmul, Pi.smul_apply, hTKx, smul_eq_mul]
      dsimp only [φ, ContinuousMap.coe_mk]
      congr 1; refine integral_congr_ae ?_; filter_upwards [hKx] with y hy; rw [hy]
    rw [h1, hTe r.1, smul_smul, inv_mul_cancel₀ r.2.ne', one_smul]
  have hφ_orth (r₁ r₂ : ι) : ∫ x, φ r₁ x * φ r₂ x ∂μ = if r₁ = r₂ then 1 else 0 := by
    rw [integral_mul_continuousMap_eq_inner_eig (μ := μ), hφ_toLp r₁, hφ_toLp r₂]
    by_cases h12 : r₁ = r₂
    · subst h12; simp [e.orthonormal.1]
    · simp [h12, e.orthonormal.inner_eq_zero (fun h ↦ h12 (Subtype.ext h))]
  have hφ_eig (r : ι) (x : X) : ∫ y, K (x, y) * φ r y ∂μ = lam r * φ r x := by
    rw [kernel_integral_eq_of_toLp_eq_eig K (hφ_toLp r) x]
    dsimp only [lam, φ, ContinuousMap.coe_mk]
    rw [← mul_assoc, mul_inv_cancel₀ r.2.ne', one_mul]
  obtain ⟨hdiag_fin_le, hlam_sum, hdiag_summ, habs_summ, hterm_summ⟩ :=
    mercer_diag_sum_le_and_summable (μ := μ) hK_psd lam φ hlam_pos hφ_orth hφ_eig
  have hnu_sum : Summable nu := by
    have hle : ∀ g : Finset s, (∑ i ∈ g, nu i) ≤ ∫ x, K (x, x) ∂μ := fun g ↦ by
      let f : Finset ι := g.subtype fun i ↦ 0 < nu i
      have hsum_eq : ∑ i ∈ g, nu i = ∑ j ∈ f, nu j.1 := by
        rw [Finset.sum_subtype_eq_sum_filter]; symm
        refine Finset.sum_subset (Finset.filter_subset _ g) fun i hig hnot ↦ ?_
        simp only [Finset.mem_filter, hig, true_and, not_lt] at hnot
        exact le_antisymm hnot (hnu_nn i)
      rw [hsum_eq]
      have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
        continuousMap_integrable_eig
          ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
      have hterm_int (j : ι) : Integrable (fun x : X ↦ lam j * φ j x ^ 2) μ :=
        continuousMap_integrable_eig ⟨_, ((φ j).continuous.pow 2).const_mul _⟩
      have hle_int := integral_mono (integrable_finsetSum f fun j _ ↦ hterm_int j) hdiag_int
        (hdiag_fin_le f)
      rw [integral_finsetSum f fun j _ ↦ hterm_int j] at hle_int
      have heq : ∑ j ∈ f, (∫ x, lam j * φ j x ^ 2 ∂μ) = ∑ j ∈ f, nu j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [integral_const_mul, show (fun x ↦ φ j x ^ 2) = fun x ↦ φ j x * φ j x from
            funext fun x ↦ sq _, hφ_orth j j]
          split_ifs
          · rw [mul_one]
          · contradiction
      exact heq ▸ hle_int
    exact summable_of_sum_le hnu_nn hle
  have hι_count : Countable ι := by
    have hsupp : Countable (Function.support nu) := hnu_sum.countable_support
    have hinj : Function.Injective (fun r : ι ↦ (⟨r.1, r.2.ne'⟩ : Function.support nu)) :=
      fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
    exact hinj.countable
  have hlam_tsum : ∑' r : ι, lam r = ∫ x, K (x, x) ∂μ := by
    have htr := (mercer_nuclearENorm_lt_top_and_operatorTrace_eq (μ := μ) hK_psd).2
    have hTK_mem : T_K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact (mercer_nuclearENorm_lt_top_and_operatorTrace_eq (μ := μ) hK_psd).1
    have htrace_nu : T_K.operatorTrace = ∑' i : s, nu i := by
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTK_mem e]
      exact tsum_congr fun i ↦ by
        rw [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
          one_pow, mul_one]
    have hsub : ∑' r : ι, lam r = ∑' i : s, nu i := by
      change ∑' r : ({i : s | 0 < nu i} : Set s), nu r.1 = ∑' i : s, nu i
      rw [tsum_subtype {i : s | 0 < nu i} nu]
      refine tsum_congr fun i ↦ ?_
      by_cases hi : 0 < nu i
      · simp [hi]
      · simp [le_antisymm (not_lt.1 hi) (hnu_nn i)]
    exact hsub.trans (htrace_nu.symm.trans htr)
  have hhasSum (x y : X) : HasSum (fun r : ι ↦ lam r * φ r x * φ r y) (K (x, y)) := by
    let F : Finset ι → X → ℝ := fun f z ↦ ∑ r ∈ f, lam r * φ r x * φ r z
    have hF_cont (f : Finset ι) : Continuous (F f) :=
      continuous_finsetSum f fun r _ ↦ continuous_const.mul (φ r).continuous
    have hF_unif := tendstoUniformly_mercer_row K lam φ hlam_pos hdiag_fin_le hdiag_summ
      habs_summ hterm_summ x
    let hx_fun : X → ℝ := fun z ↦ ∑' r : ι, lam r * φ r x * φ r z
    have hx_cont : Continuous hx_fun := hF_unif.continuous (Eventually.of_forall hF_cont).frequently
    let diff : C(X, ℝ) := ⟨fun z ↦ K (x, z) - hx_fun z,
      (K.continuous.comp (Continuous.prodMk_right x)).sub hx_cont⟩
    have hdiff_orth (i : s) : ⟪diff.toLp 2 μ ℝ, e i⟫_ℝ = 0 := by
      have hinner : ⟪diff.toLp 2 μ ℝ, e i⟫_ℝ = ∫ z : X, (K (x, z) - hx_fun z) * (e i) z ∂μ := by
        rw [real_inner_comm, inner_lp_continuousMap_eq_integral_eig]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [diff, ContinuousMap.coe_mk]
      have hint1 : Integrable (fun z : X ↦ K (x, z) * (e i) z) μ :=
        memLp_one_iff_integrable.1 (((⟨fun z ↦ K (x, z),
          K.continuous.comp (Continuous.prodMk_right x)⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul
          (Lp.memLp (e i)))
      have hint2 : Integrable (fun z : X ↦ hx_fun z * (e i) z) μ :=
        memLp_one_iff_integrable.1
          (((⟨hx_fun, hx_cont⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul (Lp.memLp (e i)))
      rw [hinner]
      have hsub_int : (∫ z : X, (K (x, z) - hx_fun z) * (e i) z ∂μ) =
          (∫ z : X, K (x, z) * (e i) z ∂μ) - (∫ z : X, hx_fun z * (e i) z ∂μ) := by
        simp_rw [sub_mul]; exact integral_sub hint1 hint2
      rw [hsub_int]
      have hlim_F : Tendsto (fun f : Finset ι ↦ ∫ z : X, F f z * (e i) z ∂μ) atTop
          (𝓝 (∫ z : X, hx_fun z * (e i) z ∂μ)) :=
        tendsto_integral_mul_of_tendstoUniformly_eig F hx_fun hF_cont hx_cont hF_unif (e i)
      have hF_eval (f : Finset ι) : ∫ z : X, F f z * (e i) z ∂μ =
          ∑ r ∈ f, lam r * φ r x * ⟪e r.1, e i⟫_ℝ := by
        have hint_r (r : ι) : Integrable (fun z : X ↦ (lam r * φ r x * φ r z) * (e i) z) μ :=
          memLp_one_iff_integrable.1 (((⟨fun z ↦ lam r * φ r x * φ r z,
            continuous_const.mul (φ r).continuous⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul
            (Lp.memLp (e i)))
        simp_rw [F, Finset.sum_mul, integral_finsetSum f fun r _ ↦ hint_r r]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [mul_assoc]
        rw [integral_const_mul, integral_const_mul,
          ← inner_lp_continuousMap_eq_integral_eig (e i) (φ r), hφ_toLp r, real_inner_comm]
      by_cases hi : 0 < nu i
      · let r₀ : ι := ⟨i, hi⟩
        have h1 : ∫ z : X, K (x, z) * (e i) z ∂μ = lam r₀ * φ r₀ x := by
          change ∫ z : X, K (x, z) * (e r₀.1) z ∂μ = lam r₀ * φ r₀ x
          rw [← kernel_integral_eq_of_toLp_eq_eig K (hφ_toLp r₀) x, hφ_eig r₀ x]
        have h2 : ∫ z : X, hx_fun z * (e i) z ∂μ = lam r₀ * φ r₀ x := by
          have hev_eq :
              ∀ᶠ f : Finset ι in atTop, ∫ z : X, F f z * (e i) z ∂μ = lam r₀ * φ r₀ x := by
            filter_upwards [eventually_ge_atTop ({r₀} : Finset ι)] with f hf
            rw [hF_eval f]
            have hr₀ : r₀ ∈ f := hf (Finset.mem_singleton_self r₀)
            have hterm (r : ι) : lam r * φ r x * ⟪e r.1, e i⟫_ℝ =
                if r = r₀ then lam r₀ * φ r₀ x else 0 := by
              by_cases hrr₀ : r = r₀
              · subst hrr₀
                change lam r₀ * φ r₀ x * ⟪e i, e i⟫_ℝ = _
                rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
                simp
              · have h0 : ⟪e r.1, e i⟫_ℝ = 0 :=
                  e.orthonormal.inner_eq_zero (fun h ↦ hrr₀ (Subtype.ext h))
                simp [hrr₀, h0]
            have hite : (if r₀ ∈ f then lam r₀ * φ r₀ x else 0) = lam r₀ * φ r₀ x := by
              split_ifs; rfl
            simp_rw [hterm, Finset.sum_ite_eq' f r₀, hite]
          exact tendsto_nhds_unique hlim_F
            (tendsto_const_nhds.congr' (hev_eq.mono fun _ hf ↦ hf.symm))
        rw [h1, h2, sub_self]
      · have hnu0 : nu i = 0 := le_antisymm (not_lt.1 hi) (hnu_nn i)
        let gi : C(X, ℝ) := ⟨fun z ↦ ∫ w : X, K (z, w) * (e i) w ∂μ,
          continuous_integral_kernel_mul_eig K (e i)⟩
        have hgi_toLp : gi.toLp 2 μ ℝ = 0 := by
          have h1 : gi.toLp 2 μ ℝ = T_K (e i) := by
            refine Lp.ext ?_
            filter_upwards [gi.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
              coeFn_hilbertSchmidtIntegralCLM K_Lp (e i),
              Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
              with z hgiz hTKz hKz
            rw [hgiz, hTKz]; dsimp only [gi, ContinuousMap.coe_mk]
            refine integral_congr_ae ?_; filter_upwards [hKz] with w hw; rw [hw]
          rw [h1, hTe i, hnu0, zero_smul]
        have hgi_zero : gi = 0 := continuousMap_eq_zero_of_toLp_eq_zero_eig gi hgi_toLp
        have h1 : ∫ z : X, K (x, z) * (e i) z ∂μ = 0 := by
          simpa [gi] using congrArg (fun f : C(X, ℝ) ↦ f x) hgi_zero
        have h2 : ∫ z : X, hx_fun z * (e i) z ∂μ = 0 := by
          have hev_eq : ∀ f : Finset ι, ∫ z : X, F f z * (e i) z ∂μ = 0 := fun f ↦ by
            rw [hF_eval f]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hne : r.1 ≠ i := fun h ↦ absurd (h ▸ r.2) (by rw [hnu0]; exact lt_irrefl 0)
            rw [e.orthonormal.inner_eq_zero hne, mul_zero]
          exact tendsto_nhds_unique hlim_F (tendsto_const_nhds.congr fun f ↦ (hev_eq f).symm)
        rw [h1, h2, sub_self]
    have hdiff_toLp : diff.toLp 2 μ ℝ = 0 := by
      refine e.repr.injective (lp.ext (funext fun i ↦ ?_))
      rw [e.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, real_inner_comm, hdiff_orth i]
    have hdiff_zero : diff = 0 := continuousMap_eq_zero_of_toLp_eq_zero_eig diff hdiff_toLp
    have hy0 := congrArg (fun f : C(X, ℝ) ↦ f y) hdiff_zero
    simp only [diff, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_eq_zero] at hy0
    rw [hy0]
    exact (hterm_summ x y).hasSum
  have hunif : TendstoUniformly
      (fun f : Finset ι ↦ fun p : X × X ↦ ∑ r ∈ f, lam r * φ r p.1 * φ r p.2) K atTop :=
    tendstoUniformly_mercer_of_hasSum K lam φ hlam_pos hdiag_fin_le hdiag_summ habs_summ
      hterm_summ hhasSum
  have hhs_eq : ∑' r : ι, lam r ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ :=
    hilbertSchmidt_tsum_sq_of_mercer_tendstoUniformly K lam φ hφ_orth hunif
  exact ⟨ι, hι_count, instDec, lam, φ, hlam_pos, hlam_sum, hlam_tsum, hhs_eq,
    hφ_orth, hφ_eig, hhasSum, habs_summ, hunif⟩

private lemma exists_nat_antitone_equiv_of_countable_infinite {ι : Type*} [Countable ι]
    [Infinite ι] (lam : ι → ℝ) (hlam_pos : ∀ r, 0 < lam r) (hlam_sum : Summable lam) :
    ∃ e : ℕ ≃ ι, Antitone (lam ∘ e) := by
  classical
  obtain ⟨idx, hidx_inj⟩ := exists_injective_nat ι
  let lt : ι → ι → Prop := fun r₁ r₂ ↦
    lam r₂ < lam r₁ ∨ (lam r₁ = lam r₂ ∧ idx r₁ < idx r₂)
  have hlt_irrefl : ∀ r, ¬ lt r r := fun r h ↦ by
    rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hlt_trans : ∀ {a b c}, lt a b → lt b c → lt a c := by
    rintro a b c (hab | ⟨hab1, hab2⟩) (hbc | ⟨hbc1, hbc2⟩)
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1.symm ▸ hbc)
    · exact Or.inr ⟨hab1.trans hbc1, hab2.trans hbc2⟩
  have hlt_trich : ∀ a b, a = b ∨ lt a b ∨ lt b a := by
    intro a b
    rcases lt_trichotomy (lam b) (lam a) with h1 | h1 | h1
    · exact Or.inr (Or.inl (Or.inl h1))
    · rcases lt_trichotomy (idx a) (idx b) with h2 | h2 | h2
      · exact Or.inr (Or.inl (Or.inr ⟨h1.symm, h2⟩))
      · exact Or.inl (hidx_inj h2)
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h1))
  have hfin (x : ι) : ({y : ι | lt y x}).Finite := by
    have hge := Filter.Tendsto.eventually_lt_const (hlam_pos x) hlam_sum.tendsto_cofinite_zero
    refine hge.subset fun y hy ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rcases hy with hy | ⟨hy, _⟩
    · exact hy.le
    · exact hy.symm.le
  let rank : ι → ℕ := fun x ↦ (hfin x).toFinset.card
  have hrank_strict : ∀ {y x}, lt y x → rank y < rank x := by
    intro y x hyx
    have hsub : (hfin y).toFinset ⊆ (hfin x).toFinset := fun z hz ↦
      (hfin x).mem_toFinset.2 (hlt_trans ((hfin y).mem_toFinset.1 hz) hyx)
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨y, (hfin x).mem_toFinset.2 hyx, fun hy ↦ hlt_irrefl y ((hfin y).mem_toFinset.1 hy)⟩)
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    rcases hlt_trich a b with rfl | h | h
    · rfl
    · exact absurd hab (hrank_strict h).ne
    · exact absurd hab.symm (hrank_strict h).ne
  have hwf : WellFounded lt := by
    rw [WellFounded.wellFounded_iff_has_min]
    intro S ⟨x, hx⟩
    have hex : ∃ n : ℕ, ∃ y ∈ S, rank y = n := ⟨rank x, x, hx, rfl⟩
    obtain ⟨y₀, hy₀S, hy₀_rank⟩ := Nat.find_spec hex
    refine ⟨y₀, hy₀S, fun y hyS hy_lt ↦ ?_⟩
    have hlt_nat : rank y < Nat.find hex := hy₀_rank ▸ hrank_strict hy_lt
    exact Nat.find_min hex hlt_nat ⟨y, hyS, rfl⟩
  have hrank_surj : Function.Surjective rank := by
    intro n
    have hne : ({x : ι | n ≤ rank x}).Nonempty := by
      by_contra hne'
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne'
      simp only [Set.mem_ofPred_eq, not_le] at hne'
      have hinj : Function.Injective (fun x : ι ↦ (⟨rank x, hne' x⟩ : Fin n)) :=
        fun a b h ↦ hrank_inj (Fin.mk.inj h)
      exact (Finite.of_injective _ hinj).false
    let x₀ : ι := hwf.min {x : ι | n ≤ rank x} hne
    have hx₀_ge : n ≤ rank x₀ := hwf.min_mem _ hne
    have hx₀_lt : ∀ y, lt y x₀ → rank y < n := fun y hy ↦ by
      by_contra! hge
      exact hwf.not_lt_min _ hge hy
    let g : (hfin x₀).toFinset → Fin n := fun y ↦
      ⟨rank y.1, hx₀_lt y.1 ((hfin x₀).mem_toFinset.1 y.2)⟩
    have hg_inj : Function.Injective g :=
      fun a b h ↦ Subtype.ext (hrank_inj (Fin.mk.inj h))
    have hx₀_le : rank x₀ ≤ n := by
      have hc := Fintype.card_le_of_injective g hg_inj
      simpa [rank] using hc
    exact ⟨x₀, le_antisymm hx₀_le hx₀_ge⟩
  let e : ℕ ≃ ι := (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).symm
  refine ⟨e, fun a b hab ↦ ?_⟩
  have hrank_le : rank (e a) ≤ rank (e b) := by
    have ha : rank (e a) = a := (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).apply_symm_apply a
    have hb : rank (e b) = b := (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).apply_symm_apply b
    omega
  have hnot : ¬ lt (e b) (e a) := fun h ↦ (hrank_strict h).not_ge hrank_le
  rcases hlt_trich (e b) (e a) with h | h | h
  · dsimp only [Function.comp_apply]; rw [h]
  · exact absurd h hnot
  · rcases h with h1 | ⟨h1, _⟩
    · dsimp only [Function.comp_apply]; exact h1.le
    · dsimp only [Function.comp_apply]; exact h1.symm.le

/-- **Strictly positive-definite `ℕ`-indexed Mercer expansion**: when `X` is an infinite compact
metric space with a finite open-positive Borel measure `μ` and `K : C(X × X, ℝ)` is strictly
positive definite (`Matrix.IsStrictlyPosDef`), the positive spectrum is countably infinite and
admits a nonincreasing enumeration `(lam k, φ k)_{k : ℕ}` with `0 < lam k`, full trace and
Hilbert–Schmidt identities, `L²(μ)`-orthonormality, pointwise and absolute series convergence, and
uniform convergence of `Finset.range N` partial sums on `X × X`. -/
theorem exists_nat_mercerExpansion_of_isStrictlyPosDef [Infinite X] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK_spd : Matrix.IsStrictlyPosDef fun x y ↦ K (x, y)) :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → C(X, ℝ)),
      (∀ k, 0 < lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∑' k, lam k ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ) ∧
      (∀ j k, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0) ∧
      (∀ k x, ∫ y, K (x, y) * φ k y ∂μ = lam k * φ k x) ∧
      (∀ x y, HasSum (fun k ↦ lam k * φ k x * φ k y) (K (x, y))) ∧
      (∀ x y, Summable (fun k ↦ |lam k * φ k x * φ k y|)) ∧
      TendstoUniformly
        (fun N : ℕ ↦ fun p : X × X ↦ ∑ k ∈ Finset.range N, lam k * φ k p.1 * φ k p.2)
        K atTop := by
  have hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef :=
    fun n x ↦ hK_spd.posSemidef.submatrix x
  obtain ⟨ι, hι_count, hι_dec, lam₀, φ₀, hlam₀_pos, hlam₀_sum, hlam₀_tsum, hhs₀, hφ₀_orth,
    hφ₀_eig, hhasSum₀, habs₀, hunif₀⟩ := exists_mercerExpansion (μ := μ) hK_psd
  have hι_inf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype ι := Fintype.ofFinite ι
    let emb := Infinite.natEmbedding X
    let x : Fin (Fintype.card ι + 1) → X := fun a ↦ emb a.1
    have hx_inj : Function.Injective x := fun a b h ↦ Fin.ext (emb.injective h)
    let L : (Fin (Fintype.card ι + 1) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun c r ↦ ∑ a, c a * φ₀ r (x a)
        map_add' := fun c d ↦ funext fun r ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s c ↦ funext fun r ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hfinrank : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (Fin (Fintype.card ι + 1) → ℝ) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
      omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfinrank)
    rw [LinearMap.mem_ker] at hc_mem
    have hpos_quad := (Matrix.isStrictlyPosDef_iff_sum_pos.1 hK_spd).2
      (Fintype.card ι + 1) x hx_inj c hc_ne
    have hquad_zero : (∑ a, ∑ b, (starRingEnd ℝ) (c a) * K (x a, x b) * c b) = 0 := by
      have hterm_eq (a b : Fin (Fintype.card ι + 1)) :
          HasSum (fun r : ι ↦ lam₀ r * (c a * φ₀ r (x a)) * (c b * φ₀ r (x b)))
            ((starRingEnd ℝ) (c a) * K (x a, x b) * c b) := by
        rw [RCLike.conj_to_real]
        have h1 := ((hhasSum₀ (x a) (x b)).mul_left (c a)).mul_right (c b)
        refine h1.congr_fun fun r ↦ ?_
        ring
      have hsum_ab := hasSum_sum (s := Finset.univ) fun a _ ↦
        hasSum_sum (s := Finset.univ) fun b _ ↦ hterm_eq a b
      have hswap : (fun r : ι ↦ ∑ a, ∑ b, lam₀ r * (c a * φ₀ r (x a)) * (c b * φ₀ r (x b))) =
          fun _ ↦ (0 : ℝ) := by
        ext r
        have hzero_r : ∑ a, c a * φ₀ r (x a) = 0 := congrFun hc_mem r
        have hterm (a : Fin (Fintype.card ι + 1)) :
            ∑ b, lam₀ r * (c a * φ₀ r (x a)) * (c b * φ₀ r (x b)) =
              lam₀ r * (c a * φ₀ r (x a)) * ∑ b, c b * φ₀ r (x b) := by
          rw [Finset.mul_sum]
        simp_rw [hterm, hzero_r, mul_zero, Finset.sum_const_zero]
      rw [hswap] at hsum_ab
      exact hsum_ab.unique hasSum_zero
    linarith
  obtain ⟨e, he_anti⟩ := exists_nat_antitone_equiv_of_countable_infinite lam₀ hlam₀_pos hlam₀_sum
  let lam : ℕ → ℝ := lam₀ ∘ e
  let φ : ℕ → C(X, ℝ) := φ₀ ∘ e
  refine ⟨lam, φ, fun k ↦ hlam₀_pos (e k), he_anti, e.summable_iff.2 hlam₀_sum,
    (e.tsum_eq lam₀).trans hlam₀_tsum, ?_, fun j k ↦ ?_,
    fun k x ↦ hφ₀_eig (e k) x, fun x y ↦ (e.hasSum_iff).2 (hhasSum₀ x y),
    fun x y ↦ e.summable_iff.2 (habs₀ x y), ?_⟩
  · change ∑' k : ℕ, lam₀ (e k) ^ 2 = _
    rw [e.tsum_eq (fun r ↦ lam₀ r ^ 2), hhs₀]
  · change ∫ x, φ₀ (e j) x * φ₀ (e k) x ∂μ = _
    rw [hφ₀_orth (e j) (e k)]; simp [e.apply_eq_iff_eq]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨f, hf⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hunif₀) ε hε)
    refine eventually_atTop.2 ⟨(f.map e.symm.toEmbedding).sup id + 1, fun N hN p ↦ ?_⟩
    have hsub : f ⊆ (Finset.range N).map e.toEmbedding := fun r hr ↦ by
      refine Finset.mem_map.2 ⟨e.symm r, Finset.mem_range.2 ?_, by simp⟩
      have hle : e.symm r ≤ (f.map e.symm.toEmbedding).sup id :=
        Finset.le_sup (f := id) (Finset.mem_map.2 ⟨r, hr, rfl⟩)
      omega
    have h1 := hf _ hsub p
    simpa only [lam, φ, Function.comp_apply, Finset.sum_map, Function.Embedding.coeFn_mk] using h1

end MercerEigenbasisCompact

end MeasureTheory

end
