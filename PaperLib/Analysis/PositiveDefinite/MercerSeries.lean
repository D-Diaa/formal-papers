module

public import PaperLib.Analysis.PositiveDefinite.MercerTrace

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Order.Northcott.Enumeration

/-!
# Mercer's Uniform and Absolute Eigenfunction Expansion on Compact Metric Spaces

Building on `PaperLib.Analysis.PositiveDefinite.MercerTrace`, this module proves Mercer's
uniform and absolute eigenfunction expansion theorem for continuous positive-semidefinite kernels
`K : C(X × X, ℝ)` on any compact metric space `X` equipped with a finite open-positive Borel
measure `μ`:

1. **Countable-eigenbasis Mercer expansion** (`MeasureTheory.mercer_eigenbasis_mercer_series`,
   `MeasureTheory.exists_countable_mercer_series`):
   separability of `Lp ℝ 2 μ` forces any eigenbasis `(e_i)_{i : ι}` of the integral operator
   `T_K = hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` to have countable index type `ι`. Each
   positive-eigenvalue mode (`0 < nu i`) admits a continuous representative `φ i : C(X, ℝ)`
   satisfying `∫ y, K (x, y) * φ i y ∂μ = nu i.1 * φ i x` pointwise everywhere on `X`. Finite
   spectral remainders are positive semidefinite, yielding pointwise diagonal convergence, uniform
   diagonal convergence via Dini's theorem (`ContinuousMap.tendsto_of_monotone_of_pointwise`), and
   Cauchy–Schwarz uniform and absolute convergence of `∑' i, nu i.1 * φ i x * φ i y = K (x, y)` in
   `C(X × X, ℝ)`.
2. **`ℕ`-indexed Mercer expansions and injective-kernel characterization**:
   - `MeasureTheory.exists_nat_mercer_series`: unconditionally orders the positive eigenvalues by
     `T_K.singularValue : ℕ → ℝ≥0` (padding zero modes with `φ j = 0`), yielding a uniform and
     absolutely convergent `ℕ`-indexed Mercer expansion on any compact metric space.
   - `MeasureTheory.exists_nat_hilbertBasis_mercer_series_of_ker_eq_bot`: when `Lp ℝ 2 μ` is
     infinite-dimensional and `LinearMap.ker (T_K : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥`, produces an
     antitone strictly positive eigenvalue sequence `lam : ℕ → ℝ` equal to
     `(T_K.singularValue · : ℝ)` and a full Hilbert basis `η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)` of
     continuous eigenfunctions.
   - `MeasureTheory.ker_eq_bot_and_eq_singularValue_of_nat_hilbertBasis`: conversely, any
     `ℕ`-indexed Hilbert eigenbasis with antitone strictly positive eigenvalues forces
     `ker T_K = ⊥` and identifies the eigenvalues with `(T_K.singularValue · : ℝ)`.
3. **Compact-interval `Set.Icc a b` specializations and `[Nontrivial]` `[0, 1]` witnesses**:
   infinite-dimensionality of `Lp ℝ 2` on `Set.Icc a b` (`a < b`), `Set.Icc a b` specializations of
   both `ℕ`-indexed Mercer theorems, the Brownian covariance witness
   `MeasureTheory.brownianKernelIccZeroOne` (`K(s, t) = min s t`, `ker T_K = ⊥`, trace `1 / 2`), and
   the discontinuous spike sharpness witness `MeasureTheory.spikeKernelIccZeroOne`.

## Main declarations

- `MeasureTheory.mercer_eigenbasis_mercer_series`, `MeasureTheory.exists_countable_mercer_series`,
  `MeasureTheory.exists_nat_mercer_series`,
  `MeasureTheory.exists_nat_hilbertBasis_mercer_series_of_ker_eq_bot`,
  `MeasureTheory.ker_eq_bot_and_eq_singularValue_of_nat_hilbertBasis`.
- `MeasureTheory.not_finiteDimensional_Lp_comap_subtype_Icc`,
  `MeasureTheory.exists_nat_mercer_series_Icc`,
  `MeasureTheory.exists_nat_hilbertBasis_mercer_series_Icc`.
- `MeasureTheory.brownianKernelIccZeroOne`, `MeasureTheory.brownianKernelIccZeroOne_def`,
  `MeasureTheory.brownianKernelIccZeroOne_apply`,
  `MeasureTheory.posSemidef_brownianKernelIccZeroOne`,
  `MeasureTheory.ker_hilbertSchmidtIntegralCLM_brownianKernelIccZeroOne_eq_bot`,
  `MeasureTheory.brownianKernelIccZeroOne_mercer_witness`, `MeasureTheory.spikeKernelIccZeroOne`,
  `MeasureTheory.spikeKernelIccZeroOne_def`, `MeasureTheory.spikeKernelIccZeroOne_apply`,
  `MeasureTheory.posSemidef_spikeKernelIccZeroOne`, `MeasureTheory.memLp_spikeKernelIccZeroOne`,
  `MeasureTheory.spikeKernelIccZeroOne_witness`.
-/

public section

noncomputable section

open Filter Finset Function Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace MeasureTheory

/-! ### Countable-eigenbasis Mercer theorem on compact metric spaces -/

section CompactMetricMercer

private theorem countable_of_orthonormal_Lp {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ι : Type*} {v : ι → Lp ℝ 2 μ} (hv : Orthonormal ℝ v) : Countable ι := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hpair : Pairwise (fun i j : ι ↦
      Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2))) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have hsq : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℝ, hv.1 i, hv.1 j, hv.2 hij]
      norm_num
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  exact hpair.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ Metric.nonempty_ball.2 (by positivity))

private theorem continuousMap_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_integral_kernel_mul {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (K : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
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

private theorem hilbertSchmidtIntegralCLM_rankOne_continuousMap {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (φ ψ : C(X, ℝ)) (u : Lp ℝ 2 μ) :
    hilbertSchmidtIntegralCLM
        ((⟨fun p : X × X ↦ φ p.1 * ψ p.2,
          (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩ :
          C(X × X, ℝ)).toLp 2 (μ.prod μ) ℝ) u =
      ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ • φ.toLp 2 μ ℝ := by
  set P : C(X × X, ℝ) := ⟨fun p : X × X ↦ φ p.1 * ψ p.2,
    (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩
  have hinner : ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ = ∫ y : X, ψ y * u y ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (P.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    Lp.coeFn_smul (⟪ψ.toLp 2 μ ℝ, u⟫_ℝ) (φ.toLp 2 μ ℝ),
    φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx hsmul hφ
  have hint : (∫ y : X, (P.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) =
      ∫ y : X, φ x * (ψ y * u y) ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hx] with y hy
    rw [hy]; dsimp only [P, ContinuousMap.coe_mk]; ring
  rw [hint, integral_const_mul, hsmul, Pi.smul_apply, hφ, smul_eq_mul, hinner, mul_comm]

private theorem isSelfAdjoint_hilbertSchmidtIntegralCLM_toLp_of_symm {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)} (hK_symm : ∀ x y, K (x, y) = K (y, x)) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)) := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq (adjointKernelL2_eq_iff.2 ?_)
  filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with p hp hpswap
  change starRingEnd ℝ ((K.toLp 2 (μ.prod μ) ℝ) p.swap) = (K.toLp 2 (μ.prod μ) ℝ) p
  have hpswap' : (K.toLp 2 (μ.prod μ) ℝ) p.swap = K p.swap := hpswap
  rw [hpswap', hp, conj_trivial, Prod.swap, hK_symm]

private theorem continuousEigenfunction_spec {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (K : C(X × X, ℝ)) {u : Lp ℝ 2 μ} {lam : ℝ} (hlam : lam ≠ 0)
    (hTu : hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = lam • u) :
    let φ : C(X, ℝ) := ⟨fun x ↦ lam⁻¹ * ∫ y, K (x, y) * u y ∂μ,
      continuous_const.mul (continuous_integral_kernel_mul K u)⟩
    φ.toLp 2 μ ℝ = u ∧ ∀ x : X, ∫ y, K (x, y) * φ y ∂μ = lam * φ x := by
  intro φ
  have htoLp : φ.toLp 2 μ ℝ = u := by
    have h1 : φ.toLp 2 μ ℝ = lam⁻¹ • hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u := by
      refine Lp.ext ?_
      filter_upwards [φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
        Lp.coeFn_smul lam⁻¹ (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u),
        coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u,
        Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
        with x hφx hsmul hTKx hKx
      rw [hφx, hsmul, Pi.smul_apply, hTKx, smul_eq_mul]; dsimp only [φ, ContinuousMap.coe_mk]
      congr 1; refine integral_congr_ae ?_; filter_upwards [hKx] with y hy; rw [hy]
    rw [h1, hTu, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  refine ⟨htoLp, fun x ↦ ?_⟩
  have hae : (φ : X → ℝ) =ᵐ[μ] (u : X → ℝ) :=
    (φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).symm.trans (htoLp ▸ EventuallyEq.rfl)
  calc ∫ y, K (x, y) * φ y ∂μ
      = ∫ y, K (x, y) * u y ∂μ :=
        integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy])
    _ = lam * φ x := by
        dsimp only [φ, ContinuousMap.coe_mk]; rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul]

private theorem integral_kernel_mul_eq_zero_of_apply_eq_zero {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (K : C(X × X, ℝ)) {u : Lp ℝ 2 μ}
    (hTu : hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) (x : X) :
    ∫ y, K (x, y) * u y ∂μ = 0 := by
  have hae : (fun z : X ↦ ∫ y, K (z, y) * u y ∂μ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u,
      Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
      Lp.coeFn_zero ℝ 2 μ] with z hz hKz hz0
    have hz' : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u) z = 0 := by
      rw [hTu]; exact hz0
    rw [hz'] at hz
    calc ∫ y, K (z, y) * u y ∂μ
        = ∫ y, (K.toLp 2 (μ.prod μ) ℝ) (z, y) * u y ∂μ :=
          integral_congr_ae (hKz.mono fun y hy ↦ by dsimp only; rw [hy])
      _ = 0 := hz.symm
  exact congrFun (((continuous_integral_kernel_mul K u).ae_eq_iff_eq μ continuous_zero).1 hae) x

private theorem cauchySchwarz_finset_sum_abs_mul {κ : Type*} (s : Finset κ) (w a b : κ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |a i * b i|) ^ 2 ≤
      (∑ i ∈ s, w i * (a i) ^ 2) * (∑ i ∈ s, w i * (b i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i) * |a i|) (fun i ↦ Real.sqrt (w i) * |b i|)
  have h1 : ∑ i ∈ s, (Real.sqrt (w i) * |a i|) * (Real.sqrt (w i) * |b i|) =
      ∑ i ∈ s, w i * |a i * b i| := Finset.sum_congr rfl fun i hi ↦ by
    rw [abs_mul, show (Real.sqrt (w i) * |a i|) * (Real.sqrt (w i) * |b i|) =
      (Real.sqrt (w i) * Real.sqrt (w i)) * (|a i| * |b i|) by ring, Real.mul_self_sqrt (hw i hi)]
  have h2 : ∑ i ∈ s, (Real.sqrt (w i) * |a i|) ^ 2 = ∑ i ∈ s, w i * (a i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  have h3 : ∑ i ∈ s, (Real.sqrt (w i) * |b i|) ^ 2 = ∑ i ∈ s, w i * (b i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  rwa [h1, h2, h3] at hcs

private theorem summable_of_finset_disjoint_norm_lt {E ι : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ι → E}
    (hvan : ∀ δ > 0, ∃ F₀ : Finset ι, ∀ r : Finset ι, Disjoint r F₀ → ‖∑ i ∈ r, f i‖ < δ) :
    Summable f := by
  classical
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := hvan (ε / 2) (half_pos hε)
  refine ⟨F₀, fun s hs t ht ↦ ?_⟩
  have hsplit : ∑ i ∈ s, f i - ∑ i ∈ t, f i = ∑ i ∈ s \ t, f i - ∑ i ∈ t \ s, f i :=
    Finset.sum_sdiff_sub_sum_sdiff.symm
  rw [dist_eq_norm, hsplit]
  have h1 := hF₀ (s \ t) (Finset.disjoint_left.2 fun _ hi hF ↦ (Finset.mem_sdiff.1 hi).2 (ht hF))
  have h2 := hF₀ (t \ s) (Finset.disjoint_left.2 fun _ hi hF ↦ (Finset.mem_sdiff.1 hi).2 (hs hF))
  exact (norm_sub_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

private theorem remainder_diag_sum_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    (φ : {i : ι // 0 < nu i} → C(X, ℝ)) (hφ_toLp : ∀ i, (φ i).toLp 2 μ ℝ = e i.1)
    (f : Finset {i : ι // 0 < nu i}) (x : X) :
    ∑ i ∈ f, nu i.1 * (φ i x) ^ 2 ≤ K (x, x) := by
  classical
  have hK_symm : ∀ a b, K (a, b) = K (b, a) := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![a, b]).1 1) 0
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  have hTK_pos : T_K.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  let P_i (i : {i : ι // 0 < nu i}) : C(X × X, ℝ) :=
    ⟨fun p ↦ φ i p.1 * φ i p.2,
      ((φ i).continuous.comp continuous_fst).mul ((φ i).continuous.comp continuous_snd)⟩
  let R_f : C(X × X, ℝ) := K - ∑ i ∈ f, nu i.1 • P_i i
  have hRf_symm (a b : X) : R_f (a, b) = R_f (b, a) := by
    simp only [R_f, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, P_i, ContinuousMap.coe_mk, hK_symm a b]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hTR_apply (u : Lp ℝ 2 μ) :
      hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ) u =
        T_K u - ∑ i ∈ f, (nu i.1 * ⟪e i.1, u⟫_ℝ) • e i.1 := by
    simp only [R_f, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hilbertSchmidtIntegralCLM_rankOne_continuousMap, hφ_toLp i, smul_smul]
  have hTR_pos : (hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ)).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨isSelfAdjoint_hilbertSchmidtIntegralCLM_toLp_of_symm hRf_symm, fun u ↦ ?_⟩
    rw [real_inner_comm, hTR_apply]
    let u_proj : Lp ℝ 2 μ := ∑ i ∈ f, ⟪e i.1, u⟫_ℝ • e i.1
    let u_rem : Lp ℝ 2 μ := u - u_proj
    have hu_rem_orth (i : {i : ι // 0 < nu i}) (hi : i ∈ f) : ⟪e i.1, u_rem⟫_ℝ = 0 := by
      simp only [u_rem, u_proj, inner_sub_right, inner_sum, inner_smul_right]
      have hterm (j : {i : ι // 0 < nu i}) :
          ⟪e j.1, u⟫_ℝ * ⟪e i.1, e j.1⟫_ℝ = if j = i then ⟪e i.1, u⟫_ℝ else 0 := by
        by_cases hji : j = i
        · subst hji; simp [e.orthonormal.1]
        · simp [hji, e.orthonormal.inner_eq_zero fun h ↦ hji (Subtype.ext h.symm)]
      simp_rw [hterm, Finset.sum_ite_eq' f i]; simp [hi]
    have hTK_proj : T_K u_proj = ∑ i ∈ f, (nu i.1 * ⟪e i.1, u⟫_ℝ) • e i.1 := by
      simp only [u_proj, map_sum, map_smul, hTe, smul_smul, mul_comm]
    have hproj_orth_TK : ⟪u_proj, T_K u_rem⟫_ℝ = 0 := by
      refine (hTK_pos.isSymmetric u_proj u_rem).symm.trans ?_
      change ⟪T_K u_proj, u_rem⟫_ℝ = 0; rw [hTK_proj, sum_inner]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [inner_smul_left, conj_trivial, hu_rem_orth i hi, mul_zero]
    rw [← hTK_proj, ← map_sub]; nth_rw 1 [(sub_add_cancel u u_proj).symm]
    rw [inner_add_left, add_comm ⟪u_rem, _⟫_ℝ, hproj_orth_TK, zero_add]
    exact hTK_pos.inner_nonneg_right u_rem
  have hRf_diag_nn : 0 ≤ R_f (x, x) := by
    simpa [dotProduct, Matrix.mulVec] using (posSemidef_of_isPositive_hilbertSchmidtIntegralCLM
      hRf_symm hTR_pos 1 ![x]).dotProduct_mulVec_nonneg ![1]
  have hRf_eval : R_f (x, x) = K (x, x) - ∑ i ∈ f, nu i.1 * (φ i x) ^ 2 := by
    simp [R_f, P_i, sq]
  linarith

private theorem summable_continuousMap_slice {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (φ : ι → C(X, ℝ))
    {M : ℝ} (hM : 0 ≤ M) (hdiag : ∀ F : Finset ι, ∀ y : X, ∑ i ∈ F, w i * (φ i y) ^ 2 ≤ M)
    (x : X) (hx_sum : Summable (fun i : ι ↦ w i * (φ i x) ^ 2)) :
    Summable (fun i : ι ↦
      (⟨fun y ↦ w i * φ i x * φ i y, continuous_const.mul (φ i).continuous⟩ : C(X, ℝ))) := by
  classical
  let f : ι → C(X, ℝ) := fun i ↦
    ⟨fun y ↦ w i * φ i x * φ i y, continuous_const.mul (φ i).continuous⟩
  refine summable_of_finset_disjoint_norm_lt fun δ hδ ↦ ?_
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨F₀, hF₀⟩ := Metric.cauchySeq_iff.1 (summable_iff_cauchySeq_finset.1 hx_sum)
    (δ ^ 2 / (M + 1)) (div_pos (sq_pos_of_pos hδ) hM1)
  refine ⟨F₀, fun r hr ↦ ?_⟩
  have hr_x : ∑ i ∈ r, w i * (φ i x) ^ 2 < δ ^ 2 / (M + 1) := by
    have hsub := hF₀ (F₀ ∪ r) Finset.subset_union_left F₀ le_rfl
    rw [Real.dist_eq, Finset.sum_union hr.symm, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))] at hsub
    exact hsub
  have hnorm_le : ‖∑ i ∈ r, f i‖ ≤ Real.sqrt ((∑ i ∈ r, w i * (φ i x) ^ 2) * M) := by
    rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
    intro y
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, f, ContinuousMap.coe_mk, Real.norm_eq_abs]
    have htri : |∑ i ∈ r, w i * φ i x * φ i y| ≤ ∑ i ∈ r, w i * |φ i x * φ i y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_assoc, abs_mul, abs_of_nonneg (hw i)])
    refine htri.trans (Real.le_sqrt_of_sq_le ?_)
    calc (∑ i ∈ r, w i * |φ i x * φ i y|) ^ 2
        ≤ (∑ i ∈ r, w i * (φ i x) ^ 2) * (∑ i ∈ r, w i * (φ i y) ^ 2) :=
          cauchySchwarz_finset_sum_abs_mul r w (fun i ↦ φ i x) (fun i ↦ φ i y) fun i _ ↦ hw i
      _ ≤ (∑ i ∈ r, w i * (φ i x) ^ 2) * M :=
          mul_le_mul_of_nonneg_left (hdiag r y)
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
  refine hnorm_le.trans_lt ((Real.sqrt_lt' hδ).2 ?_)
  calc (∑ i ∈ r, w i * (φ i x) ^ 2) * M
      ≤ (∑ i ∈ r, w i * (φ i x) ^ 2) * (M + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
    _ < (δ ^ 2 / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hr_x hM1
    _ = δ ^ 2 := div_mul_cancel₀ _ hM1.ne'

private theorem mercer_uniform_prod_of_uniform_diag {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (φ : ι → C(X, ℝ)) (K : C(X × X, ℝ))
    (hdiag_hasSum : HasSum (fun i : ι ↦
      (⟨fun x ↦ w i * (φ i x) ^ 2, continuous_const.mul ((φ i).continuous.pow 2)⟩ : C(X, ℝ)))
      ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩)
    (hpt : ∀ x y : X, HasSum (fun i : ι ↦ w i * φ i x * φ i y) (K (x, y))) :
    HasSum (fun i : ι ↦ w i • ((⟨fun p : X × X ↦ φ i p.1 * φ i p.2,
        ((φ i).continuous.comp continuous_fst).mul ((φ i).continuous.comp continuous_snd)⟩ :
        C(X × X, ℝ)))) K ∧
      TendstoUniformly (fun F : Finset ι ↦ fun p : X × X ↦ ∑ i ∈ F, w i * φ i p.1 * φ i p.2)
        K atTop ∧
      Summable (fun i : ι ↦
        (⟨fun p : X × X ↦ w i * |φ i p.1 * φ i p.2|,
          continuous_const.mul (((φ i).continuous.comp continuous_fst).mul
            ((φ i).continuous.comp continuous_snd)).abs⟩ : C(X × X, ℝ))) := by
  classical
  let K_diag : C(X, ℝ) := ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
  let d : ι → C(X, ℝ) := fun i ↦
    ⟨fun x ↦ w i * (φ i x) ^ 2, continuous_const.mul ((φ i).continuous.pow 2)⟩
  let P : ι → C(X × X, ℝ) := fun i ↦
    ⟨fun p : X × X ↦ φ i p.1 * φ i p.2,
      ((φ i).continuous.comp continuous_fst).mul ((φ i).continuous.comp continuous_snd)⟩
  let A : ι → C(X × X, ℝ) := fun i ↦
    ⟨fun p : X × X ↦ w i * |φ i p.1 * φ i p.2|,
      continuous_const.mul (((φ i).continuous.comp continuous_fst).mul
        ((φ i).continuous.comp continuous_snd)).abs⟩
  have hd_le_K (F : Finset ι) (x : X) : ∑ i ∈ F, d i x ≤ K_diag x := by
    have hmono : Monotone (fun G : Finset ι ↦ ∑ i ∈ G, d i x) := fun G₁ G₂ hG ↦
      Finset.sum_le_sum_of_subset_of_nonneg hG fun i _ _ ↦ mul_nonneg (hw i) (sq_nonneg _)
    exact hmono.ge_of_tendsto ((hdiag_hasSum.map (ContinuousMap.evalCLM ℝ x)
      (ContinuousMap.evalCLM ℝ x).continuous).congr_fun fun _ ↦ rfl) F
  have hnorm_A_disj (δ : ℝ) (hδ : 0 < δ) :
      ∃ F₀ : Finset ι, ∀ r : Finset ι, Disjoint r F₀ → ‖∑ i ∈ r, A i‖ < δ := by
    obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.1 hdiag_hasSum (δ / 2) (half_pos hδ)
    refine ⟨F₀, fun r hr ↦ ?_⟩
    have hF₀_norm : ‖K_diag - ∑ i ∈ F₀, d i‖ < δ / 2 := by
      simpa [dist_comm, dist_eq_norm] using hF₀ F₀ le_rfl
    have hr_x (x : X) : ∑ i ∈ r, w i * (φ i x) ^ 2 ≤ ‖K_diag - ∑ i ∈ F₀, d i‖ := by
      have h1 : (∑ i ∈ F₀, d i x) + ∑ i ∈ r, d i x = ∑ i ∈ F₀ ∪ r, d i x := by
        simpa only [Finset.sum_apply] using (Finset.sum_union hr.symm).symm
      have h2 : ∑ i ∈ F₀ ∪ r, d i x ≤ K_diag x := hd_le_K (F₀ ∪ r) x
      have h3 : K_diag x - ∑ i ∈ F₀, d i x ≤ ‖K_diag - ∑ i ∈ F₀, d i‖ := by
        simpa [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply] using
          (K_diag - ∑ i ∈ F₀, d i).apply_le_norm x
      exact (show ∑ i ∈ r, w i * (φ i x) ^ 2 = ∑ i ∈ r, d i x from rfl).trans_le (by linarith)
    have hnorm_le : ‖∑ i ∈ r, A i‖ ≤ ‖K_diag - ∑ i ∈ F₀, d i‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro p
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, A, ContinuousMap.coe_mk,
        Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _))]
      refine (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _))
        (norm_nonneg _)).1 ?_
      calc (∑ i ∈ r, w i * |φ i p.1 * φ i p.2|) ^ 2
          ≤ (∑ i ∈ r, w i * (φ i p.1) ^ 2) * (∑ i ∈ r, w i * (φ i p.2) ^ 2) :=
            cauchySchwarz_finset_sum_abs_mul r w (fun i ↦ φ i p.1) (fun i ↦ φ i p.2)
              fun i _ ↦ hw i
        _ ≤ ‖K_diag - ∑ i ∈ F₀, d i‖ * ‖K_diag - ∑ i ∈ F₀, d i‖ :=
            mul_le_mul (hr_x p.1) (hr_x p.2)
              (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) (norm_nonneg _)
        _ = ‖K_diag - ∑ i ∈ F₀, d i‖ ^ 2 := (sq _).symm
    exact hnorm_le.trans_lt (hF₀_norm.trans (half_lt_self hδ))
  have hA_summ : Summable A := summable_of_finset_disjoint_norm_lt hnorm_A_disj
  have hP_summ : Summable (fun i : ι ↦ w i • P i) := by
    refine summable_of_finset_disjoint_norm_lt fun δ hδ ↦ ?_
    obtain ⟨F₀, hF₀⟩ := hnorm_A_disj δ hδ
    refine ⟨F₀, fun r hr ↦ lt_of_le_of_lt ?_ (hF₀ r hr)⟩
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro p
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      P, ContinuousMap.coe_mk, Real.norm_eq_abs]
    calc |∑ i ∈ r, w i * (φ i p.1 * φ i p.2)|
        ≤ ∑ i ∈ r, w i * |φ i p.1 * φ i p.2| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw i)])
      _ ≤ ‖∑ i ∈ r, A i‖ := by
          simpa [A, ContinuousMap.coe_sum, Finset.sum_apply] using (∑ i ∈ r, A i).apply_le_norm p
  have hP_hasSum : HasSum (fun i : ι ↦ w i • P i) K := by
    have hS : HasSum (fun i : ι ↦ w i • P i) (∑' i : ι, w i • P i) := hP_summ.hasSum
    have hSK : (∑' i : ι, w i • P i) = K := by
      ext p
      exact ((hS.map (ContinuousMap.evalCLM ℝ p)
        (ContinuousMap.evalCLM ℝ p).continuous).congr_fun fun i ↦ by
          simp [P, smul_eq_mul, mul_assoc]).unique (hpt p.1 p.2)
    rwa [hSK] at hS
  have hUnif : TendstoUniformly
      (fun F : Finset ι ↦ fun p : X × X ↦ ∑ i ∈ F, w i * φ i p.1 * φ i p.2) K atTop := by
    simpa [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      P, mul_assoc] using ContinuousMap.tendsto_iff_tendstoUniformly.1 hP_hasSum
  exact ⟨hP_hasSum, hUnif, hA_summ⟩

private theorem tendstoUniformly_range_prod_of_hasSum {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {w : ℕ → ℝ} {φ : ℕ → C(X, ℝ)} {K : C(X × X, ℝ)}
    (h : HasSum (fun j : ℕ ↦ w j •
      (⟨fun p : X × X ↦ φ j p.1 * φ j p.2,
        ((φ j).continuous.comp continuous_fst).mul
          ((φ j).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K) :
    TendstoUniformly (fun J (p : X × X) ↦ ∑ j ∈ Finset.range J, w j * φ j p.1 * φ j p.2)
      K atTop := by
  simpa [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    mul_assoc] using ContinuousMap.tendsto_iff_tendstoUniformly.1 h.tendsto_sum_nat

private theorem mercer_pointwise_hasSum {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (K : C(X × X, ℝ)) (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hnu_nn : ∀ i, 0 ≤ nu i)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    (φ : {i : ι // 0 < nu i} → C(X, ℝ)) (hφ_toLp : ∀ i, (φ i).toLp 2 μ ℝ = e i.1)
    (hφ_def : ∀ i x, φ i x = (nu i.1)⁻¹ * ∫ y, K (x, y) * (e i.1) y ∂μ)
    (hrem_diag : ∀ F : Finset {i : ι // 0 < nu i}, ∀ x : X,
      ∑ i ∈ F, nu i.1 * (φ i x) ^ 2 ≤ K (x, x))
    (x y : X) :
    HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.1 * φ i x * φ i y) (K (x, y)) := by
  classical
  have hS_summ := summable_continuousMap_slice (fun i ↦ i.2.le) φ (norm_nonneg K)
    (fun F z ↦ (hrem_diag F z).trans (K.apply_le_norm (z, z))) x
    (summable_of_sum_le (fun i ↦ mul_nonneg i.2.le (sq_nonneg _)) fun F ↦ hrem_diag F x)
  let f : {i : ι // 0 < nu i} → C(X, ℝ) := fun i ↦
    ⟨fun z ↦ nu i.1 * φ i x * φ i z, continuous_const.mul (φ i).continuous⟩
  let S_x : C(X, ℝ) := ∑' i, f i
  let K_x : C(X, ℝ) :=
    ⟨fun z ↦ K (x, z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hD_zero : (K_x - S_x).toLp 2 μ ℝ = 0 := by
    refine e.repr.injective (lp.ext (funext fun j ↦ ?_))
    rw [e.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have hLHS : ⟪e j, K_x.toLp 2 μ ℝ⟫_ℝ = ∫ z, K (x, z) * (e j) z ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [K_x.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial]; rfl
    have hL_hasSum : HasSum (fun i : {i : ι // 0 < nu i} ↦ ⟪e j, (f i).toLp 2 μ ℝ⟫_ℝ)
        ⟪e j, S_x.toLp 2 μ ℝ⟫_ℝ :=
      hS_summ.hasSum.map ((innerSL ℝ (e j)).comp (ContinuousMap.toLp 2 μ ℝ))
        ((innerSL ℝ (e j)).comp (ContinuousMap.toLp 2 μ ℝ)).continuous
    have hterm_eq (i : {i : ι // 0 < nu i}) :
        ⟪e j, (f i).toLp 2 μ ℝ⟫_ℝ = if i.1 = j then nu i.1 * φ i x else 0 := by
      have hfi : (f i).toLp 2 μ ℝ = (nu i.1 * φ i x) • (φ i).toLp 2 μ ℝ := by
        refine Lp.ext ?_
        filter_upwards [(f i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
          Lp.coeFn_smul (nu i.1 * φ i x) ((φ i).toLp 2 μ ℝ),
          (φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with z h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; rfl
      rw [hfi, hφ_toLp i, inner_smul_right]
      by_cases hij : i.1 = j
      · have he : ⟪e j, e i.1⟫_ℝ = 1 := by
          rw [hij, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow]
        rw [he, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      · rw [e.orthonormal.inner_eq_zero (Ne.symm hij), mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    rw [map_sub, inner_sub_right, hLHS]
    by_cases hj : 0 < nu j
    · have hS_eval : ⟪e j, S_x.toLp 2 μ ℝ⟫_ℝ = nu j * φ ⟨j, hj⟩ x := by
        let j' : {i : ι // 0 < nu i} := ⟨j, hj⟩
        refine hL_hasSum.unique ((hasSum_ite_eq j' (nu j * φ j' x)).congr_fun fun i ↦ ?_)
        rw [hterm_eq i]
        by_cases hik : i = j'
        · subst hik; simp [j']
        · have hne : i.1 ≠ j := fun h ↦ hik (Subtype.ext h)
          simp [hik, hne]
      have hK_eval : ∫ z, K (x, z) * (e j) z ∂μ = nu j * φ ⟨j, hj⟩ x := by
        rw [hφ_def ⟨j, hj⟩ x, ← mul_assoc, mul_inv_cancel₀ hj.ne', one_mul]
      rw [hS_eval, hK_eval, sub_self]
    · have hnu0 : nu j = 0 := le_antisymm (not_lt.1 hj) (hnu_nn j)
      have hS_eval : ⟪e j, S_x.toLp 2 μ ℝ⟫_ℝ = 0 := by
        refine hL_hasSum.unique (hasSum_zero.congr_fun fun i ↦ ?_)
        have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
        change ⟪e j, (f i).toLp 2 μ ℝ⟫_ℝ = 0
        rw [hterm_eq i, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hK_eval : ∫ z, K (x, z) * (e j) z ∂μ = 0 :=
        integral_kernel_mul_eq_zero_of_apply_eq_zero K (by rw [hTe j, hnu0, zero_smul]) x
      rw [hS_eval, hK_eval, sub_self]
  have hK_eq_S : K_x = S_x := sub_eq_zero.1 ((ContinuousMap.toLp_injective μ) (by
    rw [hD_zero, map_zero]))
  have hval : S_x y = K (x, y) := by rw [← hK_eq_S]; rfl
  have hev := (hS_summ.hasSum.map (ContinuousMap.evalCLM ℝ y)
    (ContinuousMap.evalCLM ℝ y).continuous).congr_fun fun i ↦ by
      change (f i) y = nu i.1 * φ i x * φ i y; rfl
  rwa [ContinuousMap.evalCLM_apply, hval] at hev

/-- **Mercer's uniform and absolute eigenfunction expansion for any eigenbasis** on a compact
metric space `X` equipped with a finite open-positive Borel measure `μ`. -/
theorem mercer_eigenbasis_mercer_series {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i) :
    Countable ι ∧ (∀ i, 0 ≤ nu i) ∧ Summable nu ∧ (∑' i, nu i = ∫ x, K (x, x) ∂μ) ∧
      ∃ φ : {i : ι // 0 < nu i} → C(X, ℝ),
        (∀ i, (φ i).toLp 2 μ ℝ = e i.1) ∧
        (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = nu i.1 * φ i x) ∧
        (∀ x, HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.1 * (φ i x) ^ 2) (K (x, x))) ∧
        HasSum (fun i : {i : ι // 0 < nu i} ↦
            (⟨fun x ↦ nu i.1 * (φ i x) ^ 2,
              continuous_const.mul ((φ i).continuous.pow 2)⟩ : C(X, ℝ)))
          ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩ ∧
        HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.1 •
            (⟨fun p : X × X ↦ φ i p.1 * φ i p.2,
              ((φ i).continuous.comp continuous_fst).mul
                ((φ i).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K ∧
        TendstoUniformly (fun F : Finset {i : ι // 0 < nu i} ↦ fun p : X × X ↦
            ∑ i ∈ F, nu i.1 * φ i p.1 * φ i p.2) K atTop ∧
        Summable (fun i : {i : ι // 0 < nu i} ↦
          (⟨fun p : X × X ↦ nu i.1 * |φ i p.1 * φ i p.2|,
            continuous_const.mul (((φ i).continuous.comp continuous_fst).mul
              ((φ i).continuous.comp continuous_snd)).abs⟩ : C(X × X, ℝ))) := by
  classical
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  have hTK_pos : T_K.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hcount : Countable ι := countable_of_orthonormal_Lp e.orthonormal
  have hnu_nn (i : ι) : 0 ≤ nu i := by
    have hpos := hTK_pos.inner_nonneg_right (e i)
    rwa [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at hpos
  have hmercer := mercer_nuclearENorm_lt_top_and_operatorTrace_eq (μ := μ) hK_psd
  have hTK_mem : T_K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact hmercer.1
  have hnu_summ : Summable nu :=
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hTK_mem e).congr fun i ↦ by
      rw [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (hnu_nn i)]
  have hnu_tsum : ∑' i, nu i = ∫ x, K (x, x) ∂μ := by
    rw [← hmercer.2, ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      hTK_mem e]
    exact tsum_congr fun i ↦ by
      rw [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  let φ (i : {i : ι // 0 < nu i}) : C(X, ℝ) :=
    ⟨fun x ↦ (nu i.1)⁻¹ * ∫ y, K (x, y) * (e i.1) y ∂μ,
      continuous_const.mul (continuous_integral_kernel_mul K (e i.1))⟩
  have hφ_toLp (i : {i : ι // 0 < nu i}) : (φ i).toLp 2 μ ℝ = e i.1 :=
    (continuousEigenfunction_spec K i.2.ne' (hTe i.1)).1
  have hφ_eig (i : {i : ι // 0 < nu i}) (x : X) : ∫ y, K (x, y) * φ i y ∂μ = nu i.1 * φ i x :=
    (continuousEigenfunction_spec K i.2.ne' (hTe i.1)).2 x
  have hrem_diag (F : Finset {i : ι // 0 < nu i}) (x : X) :
      ∑ i ∈ F, nu i.1 * (φ i x) ^ 2 ≤ K (x, x) :=
    remainder_diag_sum_le hK_psd e nu hTe φ hφ_toLp F x
  have hpt (x y : X) :
      HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.1 * φ i x * φ i y) (K (x, y)) :=
    mercer_pointwise_hasSum K e nu hnu_nn hTe φ hφ_toLp (fun _ _ ↦ rfl) hrem_diag x y
  have hdiag_pt (x : X) :
      HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.1 * (φ i x) ^ 2) (K (x, x)) :=
    (hpt x x).congr_fun fun i ↦ by rw [sq, mul_assoc]
  have hdiag_unif : HasSum (fun i : {i : ι // 0 < nu i} ↦
      (⟨fun x ↦ nu i.1 * (φ i x) ^ 2, continuous_const.mul ((φ i).continuous.pow 2)⟩ : C(X, ℝ)))
      ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩ := by
    let d : {i : ι // 0 < nu i} → C(X, ℝ) := fun i ↦
      ⟨fun x ↦ nu i.1 * (φ i x) ^ 2, continuous_const.mul ((φ i).continuous.pow 2)⟩
    let K_diag : C(X, ℝ) :=
      ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
    change Tendsto (fun F : Finset {i : ι // 0 < nu i} ↦ ∑ i ∈ F, d i) atTop (𝓝 K_diag)
    refine ContinuousMap.tendsto_of_monotone_of_pointwise ?_ fun x ↦ ?_
    · intro F₁ F₂ hF x
      change (∑ i ∈ F₁, d i) x ≤ (∑ i ∈ F₂, d i) x
      simp only [ContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg hF fun i _ _ ↦ mul_nonneg i.2.le (sq_nonneg _)
    · have htx : Tendsto (fun F : Finset {i : ι // 0 < nu i} ↦ ∑ i ∈ F, nu i.1 * (φ i x) ^ 2)
          atTop (𝓝 (K (x, x))) := hdiag_pt x
      simpa [d, K_diag, ContinuousMap.coe_sum, Finset.sum_apply] using htx
  obtain ⟨hP_hasSum, hUnif, hA_summ⟩ :=
    mercer_uniform_prod_of_uniform_diag (fun i ↦ i.2.le) φ K hdiag_unif hpt
  exact ⟨hcount, hnu_nn, hnu_summ, hnu_tsum, φ, hφ_toLp, hφ_eig, hdiag_pt, hdiag_unif,
    hP_hasSum, hUnif, hA_summ⟩

universe u

/-- **Existence of a countable Mercer eigenbasis expansion** on any compact metric space `X` with
a finite open-positive Borel measure `μ` for a continuous positive-semidefinite kernel
`K : C(X × X, ℝ)`. -/
theorem exists_countable_mercer_series {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (ι : Type u) (_ : Countable ι) (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
      (φ : {i : ι // 0 < nu i} → C(X, ℝ)),
      (∀ i, 0 ≤ nu i) ∧ Summable nu ∧ (∑' i, nu i = ∫ x, K (x, x) ∂μ) ∧
      (∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i) ∧
      (∀ i, (φ i).toLp 2 μ ℝ = e i.1) ∧
      (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = nu i.1 * φ i x) ∧
      (∀ x, HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.1 * (φ i x) ^ 2) (K (x, x))) ∧
      HasSum (fun i : {i : ι // 0 < nu i} ↦
          (⟨fun x ↦ nu i.1 * (φ i x) ^ 2,
            continuous_const.mul ((φ i).continuous.pow 2)⟩ : C(X, ℝ)))
        ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩ ∧
      HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.1 •
          (⟨fun p : X × X ↦ φ i p.1 * φ i p.2,
            ((φ i).continuous.comp continuous_fst).mul
              ((φ i).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K ∧
      TendstoUniformly (fun F : Finset {i : ι // 0 < nu i} ↦ fun p : X × X ↦
          ∑ i ∈ F, nu i.1 * φ i p.1 * φ i p.2) K atTop ∧
      Summable (fun i : {i : ι // 0 < nu i} ↦
        (⟨fun p : X × X ↦ nu i.1 * |φ i p.1 * φ i p.2|,
          continuous_const.mul (((φ i).continuous.comp continuous_fst).mul
            ((φ i).continuous.comp continuous_snd)).abs⟩ : C(X × X, ℝ))) := by
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (isCompactOperator_hilbertSchmidtIntegralCLM K_Lp)
      (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd).isSymmetric
  have hTe (i : s) : T_K (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  obtain ⟨hcount, hnu_nn, hnu_summ, hnu_tsum, φ, hφ_toLp, hφ_eig, hdiag_pt, hdiag_unif,
    hP_hasSum, hUnif, hA_summ⟩ := mercer_eigenbasis_mercer_series hK_psd e nu hTe
  exact ⟨s, hcount, e, nu, φ, hnu_nn, hnu_summ, hnu_tsum, hTe, hφ_toLp, hφ_eig,
    hdiag_pt, hdiag_unif, hP_hasSum, hUnif, hA_summ⟩

end CompactMetricMercer

/-! ### `ℕ`-indexed Mercer expansions and injective-kernel characterization -/

section NatIndexedMercer

private theorem exists_equiv_nat_antitone_of_pos_of_tendsto_cofinite {ι : Type*} [Infinite ι]
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_null : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, Antitone (r ∘ e) := by
  have hfin (a : ℝ) : {i : ι | (r i)⁻¹ ≤ a}.Finite := by
    rcases le_or_gt a 0 with ha | ha
    · exact Set.finite_empty.subset fun i (hi : (r i)⁻¹ ≤ a) ↦
        absurd (inv_pos.2 (hr_pos i)) (hi.trans ha).not_gt
    · refine (hr_null.eventually_lt_const (inv_pos.2 ha)).subset fun i (hi : (r i)⁻¹ ≤ a) ↦ ?_
      change ¬ r i < a⁻¹
      exact not_lt.2 ((inv_le_comm₀ (hr_pos i) ha).1 hi)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le (fun i ↦ (r i)⁻¹) hfin
  exact ⟨e, fun _ _ hmn ↦ (inv_le_inv₀ (hr_pos _) (hr_pos _)).1 (he hmn)⟩

private theorem decreasingRearrangement_eq_of_antitone_embedding {ι : Type*} {r : ι → ℝ}
    {g : ℕ → ℝ} (hg_anti : Antitone g) (hg0 : ∀ n, 0 ≤ g n) (σ : ℕ ↪ ι)
    (hσ : ∀ n, r (σ n) = g n) (hpos : ∀ i, 0 < r i → i ∈ Set.range σ) :
    TauCeti.decreasingRearrangement r = g := by
  classical
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨g 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases le_or_gt (r i) 0 with hi | hi
    · exact hi.trans (hg0 0)
    · obtain ⟨k, rfl⟩ := hpos i hi
      exact (hσ k).trans_le (hg_anti (Nat.zero_le k))
  ext n
  refine le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (hg0 n) (s := (Finset.range n).map σ) (by simp)
      fun i hi ↦ ?_)
    (TauCeti.le_decreasingRearrangement hbdd (s := (Finset.range (n + 1)).map σ) (by simp)
      fun i hi ↦ ?_)
  · rcases le_or_gt (r i) 0 with hi0 | hi0
    · exact hi0.trans (hg0 n)
    · obtain ⟨k, rfl⟩ := hpos i hi0
      exact (hσ k).trans_le (hg_anti (not_lt.1 fun hlt ↦
        hi (Finset.mem_map.2 ⟨k, Finset.mem_range.2 hlt, rfl⟩)))
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    exact (hg_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans_eq (hσ k).symm

private theorem singularValue_eq_of_antitone_eigenbasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (η : HilbertBasis ℕ ℝ H)
    {lam : ℕ → ℝ} (hanti : Antitone lam) (hnn : ∀ j, 0 ≤ lam j)
    (hTη : ∀ j, T (η j) = lam j • η j) (j : ℕ) :
    lam j = (T.singularValue j : ℝ) := by
  have horth : Pairwise fun a b ↦ ⟪T (η a), T (η b)⟫_ℝ = 0 := fun a b hab ↦ by
    dsimp only; rw [hTη a, hTη b, inner_smul_left, inner_smul_right,
      η.orthonormal.inner_eq_zero hab, mul_zero, mul_zero]
  have hnorm_eq (k : ℕ) : ‖T (η k)‖ = lam k := by
    rw [hTη k, norm_smul, Real.norm_eq_abs, η.orthonormal.1 k, mul_one, abs_of_nonneg (hnn k)]
  rw [η.singularValue_eq_decreasingRearrangement horth j]
  simp_rw [hnorm_eq]
  exact (congrFun (decreasingRearrangement_eq_of_antitone_embedding hanti hnn
    (Function.Embedding.refl ℕ) (fun _ ↦ rfl) (fun i _ ↦ ⟨i, rfl⟩)) j).symm

/-- **`ℕ`-indexed Mercer eigenfunction expansion (unconditional)**: on any compact metric space `X`
with a finite open-positive Borel measure `μ` and any continuous positive-semidefinite kernel
`K : C(X × X, ℝ)`, setting `lam j = (T_K.singularValue j : ℝ)` yields an antitone nonnegative
summable sequence tending to `0` with `∑' j, lam j = ∫ x, K (x, x) ∂μ`, together with continuous
eigenfunctions `φ : ℕ → C(X, ℝ)` (orthonormal in `Lp ℝ 2 μ` on `{j : ℕ // 0 < lam j}`, and `0` on
zero modes). -/
theorem exists_nat_mercer_series {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → C(X, ℝ)),
      (∀ j, lam j = ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).singularValue j : ℝ)) ∧
      Antitone lam ∧ (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ Tendsto lam atTop (𝓝 0) ∧
      (∑' j, lam j = ∫ x, K (x, x) ∂μ) ∧
      Orthonormal ℝ (fun j : {j : ℕ // 0 < lam j} ↦ (φ j.1).toLp 2 μ ℝ) ∧
      (∀ j, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) ((φ j).toLp 2 μ ℝ) =
        lam j • (φ j).toLp 2 μ ℝ) ∧
      (∀ j x, ∫ y, K (x, y) * φ j y ∂μ = lam j * φ j x) ∧
      HasSum (fun j : ℕ ↦ lam j •
          (⟨fun p : X × X ↦ φ j p.1 * φ j p.2,
            ((φ j).continuous.comp continuous_fst).mul
              ((φ j).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K ∧
      TendstoUniformly (fun J (p : X × X) ↦
          ∑ j ∈ Finset.range J, lam j * φ j p.1 * φ j p.2) K atTop ∧
      Summable (fun j : ℕ ↦
        (⟨fun p : X × X ↦ lam j * |φ j p.1 * φ j p.2|,
          continuous_const.mul (((φ j).continuous.comp continuous_fst).mul
            ((φ j).continuous.comp continuous_snd)).abs⟩ : C(X × X, ℝ))) := by
  classical
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨ι, _, e, nu, φ_eig, hnu_nn, hnu_summ, hnu_tsum, hTe, hφ_toLp, hφ_eig,
    _, _, hP_hasSum, _, hA_summ⟩ := exists_countable_mercer_series (μ := μ) hK_psd
  have horth : Pairwise fun i j ↦ ⟪T_K (e i), T_K (e j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only; rw [hTe i, hTe j, inner_smul_left, inner_smul_right,
      e.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm_eq (i : ι) : ‖T_K (e i)‖ = nu i := by
    rw [hTe i, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one, abs_of_nonneg (hnu_nn i)]
  have hnull : Tendsto nu cofinite (𝓝 0) :=
    (e.orthonormal.tendsto_norm_apply_cofinite
      (isCompactOperator_hilbertSchmidtIntegralCLM K_Lp)).congr fun i ↦ hnorm_eq i
  let lam : ℕ → ℝ := fun j ↦ (T_K.singularValue j : ℝ)
  have hlam_eq (j : ℕ) : lam j = TauCeti.decreasingRearrangement nu j := by
    simpa only [lam, hnorm_eq] using e.singularValue_eq_decreasingRearrangement horth j
  have hlam_anti : Antitone lam := fun _ _ h ↦ NNReal.coe_le_coe.2 (T_K.antitone_singularValue h)
  have hlam_nn (j : ℕ) : 0 ≤ lam j := NNReal.coe_nonneg _
  have hlam_summ : Summable lam := by
    rw [show lam = TauCeti.decreasingRearrangement nu from funext hlam_eq]
    exact (TauCeti.summable_decreasingRearrangement_iff hnu_nn hnull).2 hnu_summ
  have hlam_null : Tendsto lam atTop (𝓝 0) := by
    rw [show lam = TauCeti.decreasingRearrangement nu from funext hlam_eq]
    exact TauCeti.tendsto_decreasingRearrangement hnull
  have hlam_tsum : ∑' j, lam j = ∫ x, K (x, x) ∂μ := by
    rw [show lam = TauCeti.decreasingRearrangement nu from funext hlam_eq,
      TauCeti.tsum_decreasingRearrangement hnu_nn hnull, hnu_tsum]
  set S : Set ι := {i : ι | 0 < nu i}
  have hlam_S (j : ℕ) : lam j = TauCeti.decreasingRearrangement (fun i : S ↦ nu i.1) j := by
    rw [hlam_eq]
    exact (TauCeti.decreasingRearrangement_comp_subtypeVal (S := S) (fun _ hi ↦ hi) j).symm
  have hS_pos : ∀ i : S, 0 < nu i.1 := fun i ↦ i.2
  have hS_null : Tendsto (fun i : S ↦ nu i.1) cofinite (𝓝 0) :=
    hnull.comp Subtype.val_injective.tendsto_cofinite
  have hex_bij : ∃ (φ : ℕ → C(X, ℝ)) (β : {j : ℕ // 0 < lam j} ≃ S),
      (∀ j, lam j = 0 → φ j = 0) ∧
      (∀ j : {j : ℕ // 0 < lam j}, lam j.1 = nu (β j).1 ∧ φ j.1 = φ_eig (β j)) := by
    by_cases hfin : Finite S
    · cases nonempty_fintype S
      let k := Fintype.card S
      let e0 : Fin k ≃ S := (Fintype.equivFin S).symm
      let σ : Fin k ≃ S := (Tuple.sortDesc fun m : Fin k ↦ nu (e0 m).1).trans e0
      have hσ_anti : Antitone (fun m : Fin k ↦ nu (σ m).1) :=
        Tuple.antitone_sortDesc fun m : Fin k ↦ nu (e0 m).1
      let g : ℕ → ℝ := fun n ↦ if hn : n < k then nu (σ ⟨n, hn⟩).1 else 0
      have hg_eq (n : ℕ) : lam n = g n := by
        rw [hlam_S n]
        have hbddS : BddAbove (Set.range fun i : S ↦ nu i.1) := hS_null.bddAbove_range_of_cofinite
        by_cases hn : n < k
        · simp only [g, dite_eq_left hn]
          refine le_antisymm ?_ ?_
          · refine TauCeti.decreasingRearrangement_le_of_card_le (hS_pos (σ ⟨n, hn⟩)).le
              (s := (Finset.univ.filter fun m : Fin k ↦ m.1 < n).map σ.toEmbedding)
              (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hn.le])
              fun j hj ↦ ?_
            obtain ⟨m, rfl⟩ := σ.surjective j
            exact hσ_anti (not_lt.1 fun hlt ↦
              hj (Finset.mem_map.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
          · refine TauCeti.le_decreasingRearrangement hbddS
              (s := (Finset.univ.filter fun m : Fin k ↦ m.1 < n + 1).map σ.toEmbedding)
              (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hn])
              fun j hj ↦ ?_
            obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hj
            exact hσ_anti (Nat.lt_succ_iff.1 (Finset.mem_filter.1 hm).2)
        · simp only [g, dite_eq_right hn]
          exact le_antisymm
            (TauCeti.decreasingRearrangement_le_of_card_le le_rfl
              (by simpa [k] using Nat.le_of_not_lt hn) fun j hj ↦ (hj (Finset.mem_univ j)).elim)
            (TauCeti.decreasingRearrangement_nonneg n)
      let φ : ℕ → C(X, ℝ) := fun n ↦ if hn : n < k then φ_eig (σ ⟨n, hn⟩) else 0
      have hpos_lt (n : {j : ℕ // 0 < lam j}) : n.1 < k := by
        by_contra! hle
        exact n.2.ne' (by rw [hg_eq n.1]; simp [g, hle])
      let β : {j : ℕ // 0 < lam j} ≃ S :=
        { toFun := fun n ↦ σ ⟨n.1, hpos_lt n⟩
          invFun := fun i ↦ ⟨(σ.symm i).1, by
            rw [hg_eq]; simp only [g, dite_eq_left (σ.symm i).2]
            exact hS_pos (σ ⟨(σ.symm i).1, (σ.symm i).2⟩)⟩
          left_inv := fun n ↦ Subtype.ext (by
            change (σ.symm (σ ⟨n.1, hpos_lt n⟩)).1 = n.1
            rw [σ.symm_apply_apply])
          right_inv := fun i ↦ by
            change σ ⟨(σ.symm i).1, (σ.symm i).2⟩ = i
            simp }
      refine ⟨φ, β, fun n hn ↦ ?_, fun n ↦ ?_⟩
      · by_cases hlt : n < k
        · exfalso; rw [hg_eq n] at hn; simp only [g, dite_eq_left hlt] at hn
          exact (hS_pos (σ ⟨n, hlt⟩)).ne' hn
        · simp [φ, hlt]
      · exact ⟨by rw [hg_eq n.1]; simp [g, hpos_lt n, β], by simp [φ, hpos_lt n, β]⟩
    · have : Infinite S := not_finite_iff_infinite.1 hfin
      obtain ⟨σ, hσ_anti⟩ := exists_equiv_nat_antitone_of_pos_of_tendsto_cofinite hS_pos hS_null
      have hlam_σ : lam = (fun i : S ↦ nu i.1) ∘ σ := by
        ext n; rw [hlam_S n]
        exact congrFun (decreasingRearrangement_eq_of_antitone_embedding hσ_anti
          (fun m ↦ (hS_pos (σ m)).le) σ.toEmbedding (fun _ ↦ rfl)
          (fun i _ ↦ ⟨σ.symm i, σ.apply_symm_apply i⟩)) n
      let φ : ℕ → C(X, ℝ) := fun n ↦ φ_eig (σ n)
      let β : {j : ℕ // 0 < lam j} ≃ S :=
        { toFun := fun n ↦ σ n.1
          invFun := fun i ↦ ⟨σ.symm i, by
            rw [hlam_σ, Function.comp_apply, σ.apply_symm_apply]; exact hS_pos i⟩
          left_inv := fun n ↦ Subtype.ext (σ.left_inv n.1)
          right_inv := fun i ↦ σ.right_inv i }
      refine ⟨φ, β, fun n hn ↦ ?_, fun n ↦ ⟨congrFun hlam_σ n.1, rfl⟩⟩
      exfalso; exact (show 0 < lam n by rw [hlam_σ]; exact hS_pos (σ n)).ne' hn
  obtain ⟨φ, β, hφ_zero, hβ_eq⟩ := hex_bij
  have hP_pos_hasSum : HasSum (fun j : {j : ℕ // 0 < lam j} ↦ lam j.1 •
      (⟨fun p : X × X ↦ φ j.1 p.1 * φ j.1 p.2,
        ((φ j.1).continuous.comp continuous_fst).mul
          ((φ j.1).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K :=
    ((β.hasSum_iff (f := fun i : S ↦ nu i.1 •
      (⟨fun p : X × X ↦ φ_eig i p.1 * φ_eig i p.2,
        ((φ_eig i).continuous.comp continuous_fst).mul
          ((φ_eig i).continuous.comp continuous_snd)⟩ : C(X × X, ℝ)))).2 hP_hasSum).congr_fun
      fun j ↦ by obtain ⟨hj1, hj2⟩ := hβ_eq j; simp only [Function.comp_apply, hj1, hj2]
  have hP_nat_hasSum : HasSum (fun j : ℕ ↦ lam j •
      (⟨fun p : X × X ↦ φ j p.1 * φ j p.2,
        ((φ j).continuous.comp continuous_fst).mul
          ((φ j).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K := by
    refine (hasSum_subtype_iff_of_support_subset (s := {j : ℕ | 0 < lam j}) ?_).1 hP_pos_hasSum
    intro j hj
    rw [Function.mem_support] at hj
    by_contra hnot
    have hlam0 : lam j = 0 := le_antisymm (not_lt.1 (by simpa using hnot)) (hlam_nn j)
    exact hj (by simp [hlam0])
  have hUnif := tendstoUniformly_range_prod_of_hasSum hP_nat_hasSum
  let A_fn (j : ℕ) : C(X × X, ℝ) :=
    ⟨fun p : X × X ↦ lam j * |φ j p.1 * φ j p.2|,
      continuous_const.mul (((φ j).continuous.comp continuous_fst).mul
        ((φ j).continuous.comp continuous_snd)).abs⟩
  have hA_pos_summ : Summable (fun j : {j : ℕ // 0 < lam j} ↦ A_fn j.1) :=
    ((β.summable_iff (f := fun i : S ↦
      (⟨fun p : X × X ↦ nu i.1 * |φ_eig i p.1 * φ_eig i p.2|,
        continuous_const.mul (((φ_eig i).continuous.comp continuous_fst).mul
          ((φ_eig i).continuous.comp continuous_snd)).abs⟩ : C(X × X, ℝ)))).2 hA_summ).congr
      fun j ↦ by obtain ⟨hj1, hj2⟩ := hβ_eq j; simp only [A_fn, Function.comp_apply, hj1, hj2]
  have hA_nat_summ : Summable A_fn := by
    refine ((summable_subtype_iff_indicator (s := {j : ℕ | 0 < lam j}) (f := A_fn)).1
      hA_pos_summ).congr fun j ↦ ?_
    by_cases hj : 0 < lam j
    · simp [hj]
    · have hlam0 : lam j = 0 := le_antisymm (not_lt.1 hj) (hlam_nn j)
      have hj' : j ∉ {j : ℕ | 0 < lam j} := hj
      rw [Set.indicator_of_notMem hj']; ext p; simp [A_fn, hlam0]
  have horth_φ : Orthonormal ℝ (fun j : {j : ℕ // 0 < lam j} ↦ (φ j.1).toLp 2 μ ℝ) := by
    have hfun : (fun j : {j : ℕ // 0 < lam j} ↦ (φ j.1).toLp 2 μ ℝ) = fun j ↦ e (β j).1 := by
      ext j; rw [(hβ_eq j).2, hφ_toLp (β j)]
    rw [hfun]; exact e.orthonormal.comp (fun j ↦ (β j).1) (Subtype.val_injective.comp β.injective)
  have hTφ (j : ℕ) : T_K ((φ j).toLp 2 μ ℝ) = lam j • (φ j).toLp 2 μ ℝ := by
    by_cases hj : 0 < lam j
    · obtain ⟨hj1, hj2⟩ := hβ_eq ⟨j, hj⟩
      change T_K ((φ (⟨j, hj⟩ : {j : ℕ // 0 < lam j}).1).toLp 2 μ ℝ) =
        lam j • (φ (⟨j, hj⟩ : {j : ℕ // 0 < lam j}).1).toLp 2 μ ℝ
      rw [hj2, hφ_toLp, hTe, hj1]
    · have hlam0 : lam j = 0 := le_antisymm (not_lt.1 hj) (hlam_nn j)
      rw [hφ_zero j hlam0, map_zero, map_zero, hlam0, zero_smul]
  have hpt_eig (j : ℕ) (x : X) : ∫ y, K (x, y) * φ j y ∂μ = lam j * φ j x := by
    by_cases hj : 0 < lam j
    · obtain ⟨hj1, hj2⟩ := hβ_eq ⟨j, hj⟩
      change ∫ y, K (x, y) * φ (⟨j, hj⟩ : {j : ℕ // 0 < lam j}).1 y ∂μ =
        lam j * φ (⟨j, hj⟩ : {j : ℕ // 0 < lam j}).1 x
      rw [hj2, hφ_eig, hj1]
    · have hlam0 : lam j = 0 := le_antisymm (not_lt.1 hj) (hlam_nn j)
      rw [hφ_zero j hlam0]; simp [hlam0]
  exact ⟨lam, φ, fun _ ↦ rfl, hlam_anti, hlam_nn, hlam_summ, hlam_null, hlam_tsum, horth_φ,
    hTφ, hpt_eig, hP_nat_hasSum, hUnif, hA_nat_summ⟩

/-- **`ℕ`-indexed Hilbert-basis Mercer expansion for injective integral operators**: when
`Lp ℝ 2 μ` is infinite-dimensional and `LinearMap.ker (T_K : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥`,
there exist a full `ℕ`-indexed orthonormal eigenbasis `η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)`, an
antitone strictly positive eigenvalue sequence `lam : ℕ → ℝ` equal to
`(T_K.singularValue · : ℝ)` tending to `0` with `∑' j, lam j = ∫ x, K (x, x) ∂μ`, and continuous
eigenfunctions `φ : ℕ → C(X, ℝ)` expanding `K` uniformly and absolutely in `C(X × X, ℝ)`. -/
theorem exists_nat_hilbertBasis_mercer_series_of_ker_eq_bot {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hinf : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ))
    (hker : LinearMap.ker (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) :
      Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥) :
    ∃ (η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (φ : ℕ → C(X, ℝ)),
      (∀ j, 0 < lam j) ∧ Antitone lam ∧
      (∀ j, lam j = ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).singularValue j : ℝ)) ∧
      Summable lam ∧ Tendsto lam atTop (𝓝 0) ∧ (∑' j, lam j = ∫ x, K (x, x) ∂μ) ∧
      (∀ j, (φ j).toLp 2 μ ℝ = η j) ∧
      (∀ j, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (η j) = lam j • η j) ∧
      (∀ j x, ∫ y, K (x, y) * φ j y ∂μ = lam j * φ j x) ∧
      HasSum (fun j : ℕ ↦ lam j •
          (⟨fun p : X × X ↦ φ j p.1 * φ j p.2,
            ((φ j).continuous.comp continuous_fst).mul
              ((φ j).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K ∧
      TendstoUniformly (fun J (p : X × X) ↦
          ∑ j ∈ Finset.range J, lam j * φ j p.1 * φ j p.2) K atTop ∧
      Summable (fun j : ℕ ↦
        (⟨fun p : X × X ↦ lam j * |φ j p.1 * φ j p.2|,
          continuous_const.mul (((φ j).continuous.comp continuous_fst).mul
            ((φ j).continuous.comp continuous_snd)).abs⟩ : C(X × X, ℝ))) := by
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  have hTK_pos : T_K.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hTK_comp : IsCompactOperator T_K := isCompactOperator_hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨s, e, nu, he_coe, hne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      hTK_comp hTK_pos.isSymmetric hker
  have hTe (i : s) : T_K (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_pos (i : s) : 0 < nu i := by
    have hpos := hTK_pos.inner_nonneg_right (e i)
    rw [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at hpos
    exact lt_of_le_of_ne hpos (Ne.symm (hne i))
  have hs_inf : Infinite s := by
    rw [← not_finite_iff_infinite]; intro hfin
    have := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis e.toOrthonormalBasis.toBasis)
  have hnull : Tendsto nu cofinite (𝓝 0) := by
    have hnorm_eq (i : s) : ‖T_K (e i)‖ = nu i := by
      rw [hTe i, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one, abs_of_pos (hnu_pos i)]
    simpa only [hnorm_eq] using e.orthonormal.tendsto_norm_apply_cofinite hTK_comp
  obtain ⟨σ, hσ_anti⟩ := exists_equiv_nat_antitone_of_pos_of_tendsto_cofinite hnu_pos hnull
  let η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) :=
    HilbertBasis.mk (e.orthonormal.comp σ σ.injective)
      (by rw [σ.surjective.range_comp, e.dense_span])
  let lam : ℕ → ℝ := nu ∘ σ
  have hTη (j : ℕ) : T_K (η j) = lam j • η j := by
    have hη_eq : η j = e (σ j) := by simp [η]
    rw [hη_eq]; exact hTe (σ j)
  have hlam_pos (j : ℕ) : 0 < lam j := hnu_pos (σ j)
  have hlam_sing (j : ℕ) : lam j = (T_K.singularValue j : ℝ) :=
    singularValue_eq_of_antitone_eigenbasis η hσ_anti (fun n ↦ (hlam_pos n).le) hTη j
  obtain ⟨_, _, hlam_summ, hlam_tsum, φ_pos, hφ_toLp, hφ_eig, _, _, hP_hasSum, _, hA_summ⟩ :=
    mercer_eigenbasis_mercer_series hK_psd η lam hTη
  let equivPos : ℕ ≃ {j : ℕ // 0 < lam j} :=
    ⟨fun j ↦ ⟨j, hlam_pos j⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let φ : ℕ → C(X, ℝ) := fun j ↦ φ_pos ⟨j, hlam_pos j⟩
  have hP_hasSum_nat : HasSum (fun j : ℕ ↦ lam j •
      (⟨fun p : X × X ↦ φ j p.1 * φ j p.2,
        ((φ j).continuous.comp continuous_fst).mul
          ((φ j).continuous.comp continuous_snd)⟩ : C(X × X, ℝ))) K :=
    (equivPos.hasSum_iff (f := _)).2 hP_hasSum
  have hUnif := tendstoUniformly_range_prod_of_hasSum hP_hasSum_nat
  have hA_summ_nat : Summable (fun j : ℕ ↦
      (⟨fun p : X × X ↦ lam j * |φ j p.1 * φ j p.2|,
        continuous_const.mul (((φ j).continuous.comp continuous_fst).mul
          ((φ j).continuous.comp continuous_snd)).abs⟩ : C(X × X, ℝ))) :=
    (equivPos.summable_iff (f := _)).2 hA_summ
  refine ⟨η, lam, φ, hlam_pos, hσ_anti, hlam_sing, hlam_summ, ?_, hlam_tsum,
    fun j ↦ hφ_toLp ⟨j, hlam_pos j⟩, hTη, fun j x ↦ hφ_eig ⟨j, hlam_pos j⟩ x,
    hP_hasSum_nat, hUnif, hA_summ_nat⟩
  have hnorm_η (j : ℕ) : ‖T_K (η j)‖ = lam j := by
    rw [hTη j, norm_smul, Real.norm_eq_abs, η.orthonormal.1 j, mul_one, abs_of_pos (hlam_pos j)]
  rw [← Nat.cofinite_eq_atTop]
  simpa only [hnorm_η] using η.orthonormal.tendsto_norm_apply_cofinite hTK_comp

/-- **Converse characterization of `ℕ`-indexed positive eigenbases**: for any continuous kernel
`K : C(X × X, ℝ)` whose integral operator `T_K` diagonalizes along a Hilbert basis
`η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)` with antitone strictly positive eigenvalues `lam : ℕ → ℝ`, we have
`LinearMap.ker (T_K : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥` and `lam j = (T_K.singularValue j : ℝ)` for
all `j : ℕ`. -/
theorem ker_eq_bot_and_eq_singularValue_of_nat_hilbertBasis {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)} (η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ)
    (hanti : Antitone lam) (hpos : ∀ j, 0 < lam j)
    (hTη : ∀ j, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (η j) = lam j • η j) :
    LinearMap.ker (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) :
      Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥ ∧
      ∀ j, lam j = ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).singularValue j : ℝ) := by
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  have hker : LinearMap.ker (T_K : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu ↦ ?_
    refine η.repr.injective (lp.ext (funext fun j ↦ ?_))
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
    have hsum := ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul T_K η lam hTη u
    have hinner := hsum.map (innerSL ℝ (η j)) (innerSL ℝ (η j)).continuous
    have hzero : ⟪η j, T_K u⟫_ℝ = 0 := by
      change ⟪η j, (T_K : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) u⟫_ℝ = 0
      rw [hu, inner_zero_right]
    dsimp only at hinner; rw [innerSL_apply_apply, hzero] at hinner
    have heval : HasSum (fun i : ℕ ↦ if i = j then lam j * η.repr u j else 0) 0 := by
      refine hinner.congr_fun fun i ↦ ?_
      simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, η.orthonormal.1 i, one_pow, mul_one,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [η.orthonormal.inner_eq_zero (Ne.symm hij), mul_zero, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact (mul_eq_zero.1 ((hasSum_ite_eq j (lam j * η.repr u j)).unique heval)).resolve_left
      (hpos j).ne'
  exact ⟨hker, singularValue_eq_of_antitone_eigenbasis η hanti (fun n ↦ (hpos n).le) hTη⟩

end NatIndexedMercer

/-! ### Compact-interval `Set.Icc a b` specializations -/

section IccSpecialization

/-- For `a < b`, `Lp ℝ 2 (Measure.comap Subtype.val volume)` on `Set.Icc a b` is
infinite-dimensional. -/
theorem not_finiteDimensional_Lp_comap_subtype_Icc {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℝ
      (Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) := by
  let μ : Measure (Set.Icc a b) := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  have hμ_pos := isOpenPosMeasure_comap_subtype_Icc hab
  let A : ℕ → Set (Set.Icc a b) := fun k ↦
    Subtype.val ⁻¹' Set.Ioo (a + (b - a) / (k + 2)) (a + (b - a) / (k + 1))
  have hA_open (k : ℕ) : IsOpen (A k) := isOpen_Ioo.preimage continuous_subtype_val
  have hA_ne (k : ℕ) : (A k).Nonempty := by
    have hba : 0 < b - a := sub_pos.2 hab
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hlt : (b - a) / (k + 2) < (b - a) / (k + 1) :=
      div_lt_div_of_pos_left hba hk1 (by linarith)
    set c : ℝ := ((b - a) / (k + 2) + (b - a) / (k + 1)) / 2
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have h1 : (b - a) / (k + 1) ≤ b - a := div_le_self hba.le (by linarith)
    refine ⟨⟨a + c, ⟨by linarith, by dsimp only [c]; linarith⟩⟩, ?_⟩
    change a + c ∈ Set.Ioo (a + (b - a) / (k + 2)) (a + (b - a) / (k + 1))
    dsimp only [c]; exact ⟨by linarith, by linarith⟩
  refine L2.not_finiteDimensional_of_pairwise_disjoint (fun k ↦ (hA_open k).measurableSet)
    (fun k ↦ ((hA_open k).measure_pos μ (hA_ne k)).ne') (fun k ↦ measure_ne_top μ (A k)) ?_
  intro j k hjk
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
  refine Set.disjoint_left.2 fun x hxj hxk ↦ ?_
  have hba : 0 < b - a := sub_pos.2 hab
  have hdiv : (b - a) / (k + 1) ≤ (b - a) / (j + 2) := div_le_div_of_nonneg_left hba.le
    (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1)
  exact absurd (hxj.1.trans (hxk.2.trans_le (by linarith))) (lt_irrefl _)

/-- **`ℕ`-indexed Mercer eigenfunction expansion on `Set.Icc a b`** (`a < b`). -/
theorem exists_nat_mercer_series_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    ∃ (lam : ℕ → ℝ) (φ : ℕ → C(Set.Icc a b, ℝ)),
      (∀ j, lam j = ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).singularValue j : ℝ)) ∧
      Antitone lam ∧ (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ Tendsto lam atTop (𝓝 0) ∧
      (∑' j, lam j = ∫ x : Set.Icc a b, K (x, x) ∂μ) ∧
      Orthonormal ℝ (fun j : {j : ℕ // 0 < lam j} ↦ (φ j.1).toLp 2 μ ℝ) ∧
      (∀ j, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) ((φ j).toLp 2 μ ℝ) =
        lam j • (φ j).toLp 2 μ ℝ) ∧
      (∀ j x, ∫ y : Set.Icc a b, K (x, y) * φ j y ∂μ = lam j * φ j x) ∧
      HasSum (fun j : ℕ ↦ lam j •
          (⟨fun p : Set.Icc a b × Set.Icc a b ↦ φ j p.1 * φ j p.2,
            ((φ j).continuous.comp continuous_fst).mul
              ((φ j).continuous.comp continuous_snd)⟩ : C(Set.Icc a b × Set.Icc a b, ℝ))) K ∧
      TendstoUniformly (fun J (p : Set.Icc a b × Set.Icc a b) ↦
          ∑ j ∈ Finset.range J, lam j * φ j p.1 * φ j p.2) K atTop ∧
      Summable (fun j : ℕ ↦
        (⟨fun p : Set.Icc a b × Set.Icc a b ↦ lam j * |φ j p.1 * φ j p.2|,
          continuous_const.mul (((φ j).continuous.comp continuous_fst).mul
            ((φ j).continuous.comp continuous_snd)).abs⟩ : C(Set.Icc a b × Set.Icc a b, ℝ))) := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact exists_nat_mercer_series hK_psd

/-- **`ℕ`-indexed Hilbert-basis Mercer expansion on `Set.Icc a b`** (`a < b`) when
`ker T_K = ⊥`. -/
theorem exists_nat_hilbertBasis_mercer_series_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hker : LinearMap.ker (hilbertSchmidtIntegralCLM
      (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
        (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ) :
      Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) →ₗ[ℝ]
        Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) = ⊥) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    ∃ (η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (φ : ℕ → C(Set.Icc a b, ℝ)),
      (∀ j, 0 < lam j) ∧ Antitone lam ∧
      (∀ j, lam j = ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).singularValue j : ℝ)) ∧
      Summable lam ∧ Tendsto lam atTop (𝓝 0) ∧ (∑' j, lam j = ∫ x : Set.Icc a b, K (x, x) ∂μ) ∧
      (∀ j, (φ j).toLp 2 μ ℝ = η j) ∧
      (∀ j, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (η j) = lam j • η j) ∧
      (∀ j x, ∫ y : Set.Icc a b, K (x, y) * φ j y ∂μ = lam j * φ j x) ∧
      HasSum (fun j : ℕ ↦ lam j •
          (⟨fun p : Set.Icc a b × Set.Icc a b ↦ φ j p.1 * φ j p.2,
            ((φ j).continuous.comp continuous_fst).mul
              ((φ j).continuous.comp continuous_snd)⟩ : C(Set.Icc a b × Set.Icc a b, ℝ))) K ∧
      TendstoUniformly (fun J (p : Set.Icc a b × Set.Icc a b) ↦
          ∑ j ∈ Finset.range J, lam j * φ j p.1 * φ j p.2) K atTop ∧
      Summable (fun j : ℕ ↦
        (⟨fun p : Set.Icc a b × Set.Icc a b ↦ lam j * |φ j p.1 * φ j p.2|,
          continuous_const.mul (((φ j).continuous.comp continuous_fst).mul
            ((φ j).continuous.comp continuous_snd)).abs⟩ : C(Set.Icc a b × Set.Icc a b, ℝ))) := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact exists_nat_hilbertBasis_mercer_series_of_ker_eq_bot hK_psd
    (not_finiteDimensional_Lp_comap_subtype_Icc hab) hker

end IccSpecialization

/-! ### Concrete `[Nontrivial]` positive and sharpness witnesses on `[0, 1]` -/

section UnitIntervalWitnesses

/-- Brownian covariance kernel `K(s, t) = min s t` on `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`. -/
@[expose] def brownianKernelIccZeroOne : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ min (p.1 : ℝ) (p.2 : ℝ),
    (continuous_subtype_val.comp continuous_fst).min (continuous_subtype_val.comp continuous_snd)⟩

/-- Definitional unfolding of `MeasureTheory.brownianKernelIccZeroOne`. -/
theorem brownianKernelIccZeroOne_def :
    (brownianKernelIccZeroOne : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ) =
      fun p ↦ min (p.1 : ℝ) (p.2 : ℝ) := rfl

/-- Pointwise evaluation of `MeasureTheory.brownianKernelIccZeroOne`. -/
@[simp, grind =]
theorem brownianKernelIccZeroOne_apply (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    brownianKernelIccZeroOne p = min (p.1 : ℝ) (p.2 : ℝ) := rfl

private theorem coe_min_Icc (s t : Set.Icc (0 : ℝ) 1) :
    ((min s t : Set.Icc (0 : ℝ) 1) : ℝ) = min (s : ℝ) (t : ℝ) := by
  by_cases h : s ≤ t
  · rw [min_eq_left h, min_eq_left (Subtype.coe_le_coe.2 h)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (Subtype.coe_le_coe.2 (le_of_not_ge h))]

private theorem measure_comap_Icc_apply {s : Set (Set.Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume s = volume (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ measurableSet_Icc.subtype_image ht) volume hs

private theorem measureReal_comap_Icc_Iic (z : Set.Icc (0 : ℝ) 1) :
    (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).real (Set.Iic z) = (z : ℝ) := by
  rw [measureReal_def, measure_comap_Icc_apply measurableSet_Iic]
  have himg : Subtype.val '' Set.Iic z = Set.Icc (0 : ℝ) (z : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Iic, Subtype.exists, Set.mem_Icc]
    exact ⟨fun ⟨_, hw, hwz, rfl⟩ ↦ ⟨hw.1, hwz⟩, fun ⟨h0, hz⟩ ↦ ⟨y, ⟨h0, hz.trans z.2.2⟩, hz, rfl⟩⟩
  rw [himg, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal z.2.1]

private theorem brownianKernelIccZeroOne_eq_integral_indicator (s t : Set.Icc (0 : ℝ) 1) :
    brownianKernelIccZeroOne (s, t) = ∫ r : Set.Icc (0 : ℝ) 1,
      (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) r * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) r
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
  have hind : (fun r : Set.Icc (0 : ℝ) 1 ↦
      (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) r * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) r) =
      (Set.Iic (min s t)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; by_cases hrs : r ≤ s <;> by_cases hrt : r ≤ t <;> simp [hrs, hrt, le_min_iff]
  rw [hind, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_comap_Icc_Iic (min s t), brownianKernelIccZeroOne_apply, coe_min_Icc]

/-- The Brownian covariance kernel `brownianKernelIccZeroOne` is finite-matrix positive semidefinite
on `Set.Icc (0 : ℝ) 1`. -/
theorem posSemidef_brownianKernelIccZeroOne (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun i j ↦ brownianKernelIccZeroOne (x i, x j)).PosSemidef := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  let v (i : Fin n) : Lp ℝ 2 μ :=
    indicatorConstLp 2 measurableSet_Iic (measure_ne_top μ (Set.Iic (x i))) (1 : ℝ)
  have hinner (i j : Fin n) : ⟪v i, v j⟫_ℝ = brownianKernelIccZeroOne (x i, x j) := by
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Iic measurableSet_Iic
      (measure_ne_top μ _) (measure_ne_top μ _),
      Set.Iic_inter_Iic, measureReal_comap_Icc_Iic (x i ⊓ x j), brownianKernelIccZeroOne_apply]
    exact coe_min_Icc (x i) (x j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j; simp [Matrix.conjTranspose_apply, brownianKernelIccZeroOne_apply, min_comm]) fun c ↦ ?_
  have hsq : star c ⬝ᵥ ((Matrix.of fun i j ↦ brownianKernelIccZeroOne (x i, x j)) *ᵥ c) =
      ‖∑ i : Fin n, c i • v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, hinner]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq]; exact sq_nonneg _

/-- The Brownian integral operator on `L²([0, 1])` has trivial kernel (`ker T_K = ⊥`). -/
theorem ker_hilbertSchmidtIntegralCLM_brownianKernelIccZeroOne_eq_bot :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    LinearMap.ker (hilbertSchmidtIntegralCLM (brownianKernelIccZeroOne.toLp 2 (μ.prod μ) ℝ) :
      Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥ := by
  intro μ
  have hμ_pos := isOpenPosMeasure_comap_subtype_Icc zero_lt_one
  refine LinearMap.ker_eq_bot'.2 fun u hu ↦ ?_
  have hinner0 :
      ⟪u, hilbertSchmidtIntegralCLM (brownianKernelIccZeroOne.toLp 2 (μ.prod μ) ℝ) u⟫_ℝ = 0 := by
    change ⟪u, (hilbertSchmidtIntegralCLM (brownianKernelIccZeroOne.toLp 2 (μ.prod μ) ℝ) :
      Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) u⟫_ℝ = 0; rw [hu, inner_zero_right]
  let F : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Set.Icc (0 : ℝ) 1 → ℝ := fun q ↦
    (Set.Ici q.2).indicator u q.1.1 * (Set.Ici q.2).indicator u q.1.2
  have hF_meas : AEStronglyMeasurable F ((μ.prod μ).prod μ) := by
    let S₁ : Set ((Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Set.Icc (0 : ℝ) 1) := {q | q.2 ≤ q.1.1}
    let S₂ : Set ((Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Set.Icc (0 : ℝ) 1) := {q | q.2 ≤ q.1.2}
    have hS₁ : MeasurableSet S₁ :=
      (isClosed_le continuous_snd (continuous_fst.comp continuous_fst)).measurableSet
    have hS₂ : MeasurableSet S₂ :=
      (isClosed_le continuous_snd (continuous_snd.comp continuous_fst)).measurableSet
    have hFu : F = fun q ↦ (S₁.indicator (fun _ ↦ (1 : ℝ)) q * u q.1.1) *
        (S₂.indicator (fun _ ↦ (1 : ℝ)) q * u q.1.2) := by
      ext ⟨⟨p₁, p₂⟩, r⟩; by_cases h1 : r ≤ p₁ <;> by_cases h2 : r ≤ p₂ <;> simp [F, S₁, S₂, h1, h2]
    rw [hFu]
    exact ((measurable_one.indicator hS₁).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).comp_fst).comp_fst).mul
      ((measurable_one.indicator hS₂).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).comp_snd).comp_fst)
  have hu_int : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ |u x|) μ := by
    simpa using ((Lp.memLp u).integrable one_le_two).norm
  have hF_int : Integrable F ((μ.prod μ).prod μ) := by
    have hdom : Integrable (fun q : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Set.Icc (0 : ℝ) 1 ↦
        |u q.1.1| * |u q.1.2| * (1 : ℝ)) ((μ.prod μ).prod μ) :=
      (hu_int.mul_prod hu_int).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hF_meas (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    exact mul_le_mul (by by_cases h1 : q.1.1 ∈ Set.Ici q.2 <;> simp [h1])
      (by by_cases h2 : q.1.2 ∈ Set.Ici q.2 <;> simp [h2]) (abs_nonneg _) (abs_nonneg _)
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun r ↦ ∫ x in Set.Ici r, u x ∂μ
  have hquad_eq : ⟪u, hilbertSchmidtIntegralCLM (brownianKernelIccZeroOne.toLp 2 (μ.prod μ) ℝ)
      u⟫_ℝ = ∫ r : Set.Icc (0 : ℝ) 1, (g r) ^ 2 ∂μ := by
    rw [inner_hilbertSchmidtIntegralCLM_right]; simp_rw [conj_trivial]
    have h1 : (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        u p.1 * (brownianKernelIccZeroOne.toLp 2 (μ.prod μ) ℝ) p * u p.2 ∂(μ.prod μ)) =
        ∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ∫ r : Set.Icc (0 : ℝ) 1, F (p, r) ∂μ
          ∂(μ.prod μ) := by
      refine integral_congr_ae ?_
      filter_upwards [brownianKernelIccZeroOne.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)]
        with p hp
      rw [hp, show p = (p.1, p.2) from rfl, brownianKernelIccZeroOne_eq_integral_indicator p.1 p.2,
        ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      have hi (a : Set.Icc (0 : ℝ) 1) : (Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) r * u a =
          (Set.Ici r).indicator u a := by by_cases hr : r ≤ a <;> simp [hr]
      calc u p.1 * ((Set.Iic p.1).indicator (fun _ ↦ (1 : ℝ)) r *
              (Set.Iic p.2).indicator (fun _ ↦ (1 : ℝ)) r) * u p.2
          = ((Set.Iic p.1).indicator (fun _ ↦ (1 : ℝ)) r * u p.1) *
              ((Set.Iic p.2).indicator (fun _ ↦ (1 : ℝ)) r * u p.2) := by ring
        _ = F (p, r) := by rw [hi p.1, hi p.2]
    rw [h1, integral_integral_swap hF_int]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    have hprod := integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ (Set.Ici r).indicator u x)
      (fun y ↦ (Set.Ici r).indicator u y)
    have hr_g : ∫ x : Set.Icc (0 : ℝ) 1, (Set.Ici r).indicator u x ∂μ = g r := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        Set.indicator_of_notMem hx _]
      exact setIntegral_congr_fun measurableSet_Ici fun x hx ↦ Set.indicator_of_mem hx _
    change (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, F (p, r) ∂(μ.prod μ)) = (g r) ^ 2
    rw [hprod, hr_g, sq]
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro r ε hε
    refine ⟨(ε / (‖u‖ + 1)) ^ 2, sq_pos_of_pos (div_pos hε (by positivity)), fun r' hr' ↦ ?_⟩
    let ind (z : Set.Icc (0 : ℝ) 1) : Lp ℝ 2 μ :=
      indicatorConstLp 2 measurableSet_Ici (measure_ne_top μ (Set.Ici z)) (1 : ℝ)
    have hg_inner (z : Set.Icc (0 : ℝ) 1) : g z = ⟪ind z, u⟫_ℝ :=
      (L2.inner_indicatorConstLp_one measurableSet_Ici (measure_ne_top μ (Set.Ici z)) u).symm
    have hnorm_diff (a b : Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
        ‖ind a - ind b‖ ^ 2 ≤ (b : ℝ) - (a : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x : Set.Icc (0 : ℝ) 1 ↦ ⟪(ind a - ind b) x, (ind a - ind b) x⟫_ℝ) ≤ᵐ[μ]
          (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [Lp.coeFn_sub (ind a) (ind b),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := measurableSet_Ici)
            (hμs := measure_ne_top μ (Set.Ici a)) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := measurableSet_Ici)
            (hμs := measure_ne_top μ (Set.Ici b)) (c := (1 : ℝ))] with x hx ha hb
        rw [hx, Pi.sub_apply, ha, hb, RCLike.inner_apply, conj_trivial]
        by_cases hxa : x ∈ Set.Ici a <;> by_cases hxb : x ∈ Set.Ici b
        · rw [Set.indicator_of_mem hxa, Set.indicator_of_mem hxb, sub_self, mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        · have hmem : x ∈ Set.Icc a b := ⟨hxa, le_of_not_ge hxb⟩
          rw [Set.indicator_of_mem hxa, Set.indicator_of_notMem hxb, Set.indicator_of_mem hmem]
          norm_num
        · exact absurd (hab.trans hxb) hxa
        · rw [Set.indicator_of_notMem hxa, Set.indicator_of_notMem hxb, sub_self, mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hint_le : (∫ x : Set.Icc (0 : ℝ) 1,
          ⟪(ind a - ind b) x, (ind a - ind b) x⟫_ℝ ∂μ) ≤ μ.real (Set.Icc a b) := by
        refine (integral_mono_ae (L2.integrable_inner (ind a - ind b) (ind a - ind b))
          ((integrableOn_const (measure_ne_top _ _)).integrable_indicator measurableSet_Icc)
          hae).trans_eq ?_
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
      have hmeas_Icc : μ.real (Set.Icc a b) = (b : ℝ) - (a : ℝ) := by
        rw [measureReal_def, measure_comap_Icc_apply measurableSet_Icc]
        have himg : Subtype.val '' Set.Icc a b = Set.Icc (a : ℝ) (b : ℝ) := by
          ext y; simp only [Set.mem_image, Set.mem_Icc, Subtype.exists]
          exact ⟨fun ⟨_, _, ⟨h1, h2⟩, h3⟩ ↦ h3 ▸ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨y, ⟨a.2.1.trans h1, h2.trans b.2.2⟩, ⟨h1, h2⟩, rfl⟩⟩
        rw [himg, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
      exact hint_le.trans_eq hmeas_Icc
    have hnorm_symm : ‖ind r' - ind r‖ ^ 2 ≤ dist r' r := by
      rcases le_total r' r with hle | hle
      · refine (hnorm_diff r' r hle).trans_eq ?_
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 hle)),
          neg_sub]
      · rw [norm_sub_rev]; refine (hnorm_diff r r' hle).trans_eq ?_
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hle))]
    have hdist_lt : ‖ind r' - ind r‖ < ε / (‖u‖ + 1) :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 (hnorm_symm.trans_lt hr')
    calc dist (g r') (g r) = |g r' - g r| := Real.dist_eq _ _
      _ = |⟪ind r' - ind r, u⟫_ℝ| := by rw [hg_inner r', hg_inner r, ← inner_sub_left]
      _ ≤ ‖ind r' - ind r‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ind r' - ind r‖ * (‖u‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (ε / (‖u‖ + 1)) * (‖u‖ + 1) := mul_lt_mul_of_pos_right hdist_lt (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hg_zero (r : Set.Icc (0 : ℝ) 1) : g r = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (continuousMap_integrable ⟨fun r ↦ (g r) ^ 2, hg_cont.pow 2⟩)).1 (hquad_eq ▸ hinner0)
    exact sq_eq_zero_iff.1 (congrFun (((hg_cont.pow 2).ae_eq_iff_eq μ continuous_zero).1 hae) r)
  refine Lp.ext ((TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem (μ := μ)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici (Set.Icc (0 : ℝ) 1)))
    isPiSystem_Ici (fun _ : Unit ↦ Set.Ici ⟨0, le_rfl, zero_le_one⟩) (fun _ ↦ ⟨_, rfl⟩)
    (by rw [Set.iUnion_const]; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2.1⟩)
    (fun _ ↦ ((Lp.memLp u).integrable one_le_two).integrableOn) ?_).trans
    (Lp.coeFn_zero ℝ 2 μ).symm)
  rintro _ ⟨r, rfl⟩; exact hg_zero r

/-- **Positive `[Nontrivial]` Brownian kernel Mercer witness on `Set.Icc (0 : ℝ) 1`**:
`brownianKernelIccZeroOne` has `ker T_K = ⊥`, an `ℕ`-indexed orthonormal eigenbasis
`η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)` with strictly positive antitone eigenvalues
`lam j = (T_K.singularValue j : ℝ)` summing to `1 / 2`, and uniform & absolute Mercer expansion in
`C([0, 1] × [0, 1], ℝ)`. -/
theorem brownianKernelIccZeroOne_mercer_witness :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    Nontrivial (Lp ℝ 2 μ) ∧
      ∃ (η : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (φ : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)),
        (∀ j, 0 < lam j) ∧ Antitone lam ∧
        (∀ j, lam j = ((hilbertSchmidtIntegralCLM
          (brownianKernelIccZeroOne.toLp 2 (μ.prod μ) ℝ)).singularValue j : ℝ)) ∧
        (∑' j, lam j = 1 / 2) ∧
        (∀ j, (φ j).toLp 2 μ ℝ = η j) ∧
        (∀ j, hilbertSchmidtIntegralCLM (brownianKernelIccZeroOne.toLp 2 (μ.prod μ) ℝ) (η j) =
          lam j • η j) ∧
        HasSum (fun j : ℕ ↦ lam j •
            (⟨fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ φ j p.1 * φ j p.2,
              ((φ j).continuous.comp continuous_fst).mul
                ((φ j).continuous.comp continuous_snd)⟩ :
              C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))) brownianKernelIccZeroOne ∧
        Summable (fun j : ℕ ↦
          (⟨fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ lam j * |φ j p.1 * φ j p.2|,
            continuous_const.mul (((φ j).continuous.comp continuous_fst).mul
              ((φ j).continuous.comp continuous_snd)).abs⟩ :
            C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))) := by
  intro μ
  obtain ⟨η, lam, φ, hpos, hanti, hsing, _, _, htsum, hφ_toLp, hTη, _, hP_hasSum, _, hA_summ⟩ :=
    exists_nat_hilbertBasis_mercer_series_Icc zero_lt_one posSemidef_brownianKernelIccZeroOne
      ker_hilbertSchmidtIntegralCLM_brownianKernelIccZeroOne_eq_bot
  have hdiag_val : ∫ x : Set.Icc (0 : ℝ) 1, brownianKernelIccZeroOne (x, x) ∂μ = 1 / 2 := by
    rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one (g' := fun x : ℝ ↦ x)
      (fun x ↦ by simp [brownianKernelIccZeroOne_apply]), integral_id]
    norm_num
  exact ⟨instNontrivialLpComapIccZeroOne, η, lam, φ, hpos, hanti, hsing, htsum.trans hdiag_val,
    hφ_toLp, hTη, hP_hasSum, hA_summ⟩

/-- Discontinuous spike kernel `K(x, y) = 1_{x = 0 ∧ y = 0}` on
`Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`, witnessing sharpness of the continuity hypothesis in
Mercer's theorem. -/
@[expose] def spikeKernelIccZeroOne (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : ℝ :=
  if (p.1 : ℝ) = 0 ∧ (p.2 : ℝ) = 0 then 1 else 0

/-- Definitional unfolding of `MeasureTheory.spikeKernelIccZeroOne`. -/
theorem spikeKernelIccZeroOne_def :
    spikeKernelIccZeroOne = fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      if (p.1 : ℝ) = 0 ∧ (p.2 : ℝ) = 0 then (1 : ℝ) else 0 := rfl

/-- Pointwise evaluation of `MeasureTheory.spikeKernelIccZeroOne`. -/
@[simp, grind =]
theorem spikeKernelIccZeroOne_apply (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    spikeKernelIccZeroOne p = if (p.1 : ℝ) = 0 ∧ (p.2 : ℝ) = 0 then 1 else 0 := rfl

/-- The discontinuous spike kernel `spikeKernelIccZeroOne` is finite-matrix positive semidefinite.
-/
theorem posSemidef_spikeKernelIccZeroOne (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun i j ↦ spikeKernelIccZeroOne (x i, x j)).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, spikeKernelIccZeroOne_apply,
      RCLike.star_def, conj_trivial, and_comm]) fun c ↦ ?_
  have hsq : star c ⬝ᵥ ((Matrix.of fun i j ↦ spikeKernelIccZeroOne (x i, x j)) *ᵥ c) =
      (∑ i : Fin n, if (x i : ℝ) = 0 then c i else 0) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      conj_trivial, spikeKernelIccZeroOne_apply, Finset.mul_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : (x i : ℝ) = 0 <;> by_cases hj : (x j : ℝ) = 0 <;> simp [hi, hj, mul_comm]
  rw [hsq]; exact sq_nonneg _

private theorem spikeKernelIccZeroOne_ae_eq_zero :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    spikeKernelIccZeroOne =ᵐ[μ.prod μ] (0 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ) := by
  intro μ
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  refine MeasureTheory.mem_ae_iff.2 ?_
  have hsub : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | ¬ spikeKernelIccZeroOne p = 0} =
      {z} ×ˢ {z} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, spikeKernelIccZeroOne_apply, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, Set.mem_prod, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  have hz0 : μ {z} = 0 := by
    rw [measure_comap_Icc_apply (measurableSet_singleton z), Set.image_singleton,
      Real.volume_singleton]
  change (μ.prod μ) {p | ¬ spikeKernelIccZeroOne p = 0} = 0
  rw [hsub, Measure.prod_prod, hz0, zero_mul]

/-- `spikeKernelIccZeroOne` belongs to `L²(μ ⊗ μ)` on `Set.Icc (0 : ℝ) 1`. -/
theorem memLp_spikeKernelIccZeroOne :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    MemLp spikeKernelIccZeroOne 2 (μ.prod μ) :=
  (MemLp.zero (p := 2)).ae_eq spikeKernelIccZeroOne_ae_eq_zero.symm

/-- **Sharpness witness for continuity of `K`**: `spikeKernelIccZeroOne` is positive semidefinite
and square-integrable, yet represents `0` in `L²(μ ⊗ μ)` (`hilbertSchmidtIntegralCLM = 0`) while
taking the value `1` at `((0, 0))`, so continuity cannot be omitted from Mercer's theorem. -/
theorem spikeKernelIccZeroOne_witness :
    memLp_spikeKernelIccZeroOne.toLp spikeKernelIccZeroOne = 0 ∧
      hilbertSchmidtIntegralCLM (memLp_spikeKernelIccZeroOne.toLp spikeKernelIccZeroOne) = 0 ∧
      spikeKernelIccZeroOne (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) = 1 := by
  have hzero : memLp_spikeKernelIccZeroOne.toLp spikeKernelIccZeroOne = 0 := by
    refine Lp.ext ?_
    filter_upwards [memLp_spikeKernelIccZeroOne.coeFn_toLp,
      Lp.coeFn_zero ℝ 2 _, spikeKernelIccZeroOne_ae_eq_zero] with p hp1 hp2 hp3
    rw [hp1, hp2, hp3, Pi.zero_apply]
  refine ⟨hzero, ?_, by simp [spikeKernelIccZeroOne_apply]⟩
  rw [hzero, map_zero]

end UnitIntervalWitnesses

end MeasureTheory
