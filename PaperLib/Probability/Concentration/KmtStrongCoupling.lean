module

public import PaperLib.Probability.Concentration.KmtSmoothMax
public import PaperLib.Probability.Concentration.KmtBlockGluing

/-!
# Komlós–Major–Tusnády Dyadic Strong Coupling Assembly

This module assembles the complete proof of the Komlós–Major–Tusnády (KMT) dyadic strong coupling
theorem (`komlos_major_tusnady_strong_coupling_aux`) from the Stage 1 bounded/mixture dichotomy
(`KmtStageOne.lean`), the Stage 1 bounded dyadic tree coupling (`KmtBoundedMax.lean`), the Stage 2
Gaussian-mixture dyadic tree coupling (`KmtSmoothMax.lean`), and the infinite-horizon dyadic block
concatenation and Brownian bridge gluing theorem (`KmtBlockGluing.lean`):

* `kmtBlockMeasure`: converts any Markov kernel `K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)`
  into a joint coupling measure on `KmtBlock m`.
* `kmt_of_kernel_exp_moments`: feeds a dyadic family of Markov kernels with Gaussian marginals and
  uniform endpoint + polynomial prefix-max exponential moments into `kmt_of_dyadic_block_lintegral`.
* `stage12Kernel`: Markov composition of `truncatedGaussianMixtureKernel` and `stage2Kernel`, with
  Gaussian marginal (`stage12Kernel_marginal`) and combined exponential moments
  (`stage12Kernel_exp_moments`).
* `komlos_major_tusnady_strong_coupling_aux`: full KMT strong coupling theorem in Lean with standard
  axioms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open PaperLib.Probability
  (GaussianMixtureTruncation exists_bounded_or_gaussianMixtureTruncation
    truncatedGaussianMixtureKernel measurable_truncatedGaussianMixtureKernel
    truncatedGaussianMixtureKernel_marginal truncatedGaussianMixtureKernel_exp_moments)
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Kernel-to-Block-Measure Bridge -/

section KernelToBlock

/-- Joint coupling measure on `KmtBlock m` induced by input law `ν ^ (2 ^ m)` and Markov kernel
`K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)`. -/
noncomputable def kmtBlockMeasure (ν : Measure ℝ) (m : ℕ)
    (K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)) : Measure (KmtBlock m) :=
  (Measure.pi fun _ : Fin (2 ^ m) ↦ ν).bind fun x ↦ (K x).map fun w ↦ (x, w)

lemma kmtBlockMeasure_def (ν : Measure ℝ) (m : ℕ)
    (K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)) :
    kmtBlockMeasure ν m K =
      (Measure.pi fun _ : Fin (2 ^ m) ↦ ν).bind fun x ↦ (K x).map fun w ↦ (x, w) := rfl

private lemma measurable_kmtBlockGraph {m : ℕ}
    {K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)}
    [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) :
    Measurable (fun x : Fin (2 ^ m) → ℝ ↦ (K x).map fun w ↦ (x, w)) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have heq : (fun x : Fin (2 ^ m) → ℝ ↦ ((K x).map fun w ↦ (x, w)) t) =
      fun x ↦ ∫⁻ w : Fin (2 ^ m) → ℝ, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, w) ∂(K x) := by
    ext x
    have hm_pair : Measurable (fun w : Fin (2 ^ m) → ℝ ↦ (x, w)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm_pair ht, ← setLIntegral_one, ← lintegral_indicator (hm_pair ht)]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : (x, w) ∈ t
    · simp [Set.indicator_of_mem, hw]
    · simp [Set.indicator_of_notMem, hw]
  rw [heq]
  exact measurable_lintegral_measure_kernel hK (measurable_const.indicator ht)

lemma isProbabilityMeasure_kmtBlockMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ}
    {K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)}
    [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) :
    IsProbabilityMeasure (kmtBlockMeasure ν m K) := by
  constructor
  rw [kmtBlockMeasure_def, Measure.bind_apply MeasurableSet.univ
    (measurable_kmtBlockGraph hK).aemeasurable]
  have hval (x : Fin (2 ^ m) → ℝ) :
      ((K x).map fun w ↦ (x, w)) Set.univ = 1 := by
    have hm_pair : Measurable (fun w : Fin (2 ^ m) → ℝ ↦ (x, w)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm_pair MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp_rw [hval]
  rw [lintegral_const, measure_univ, one_mul]

lemma lintegral_kmtBlockMeasure {ν : Measure ℝ} {m : ℕ}
    {K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)}
    [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K)
    {f : KmtBlock m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(kmtBlockMeasure ν m K) =
      ∫⁻ x : Fin (2 ^ m) → ℝ, (∫⁻ w : Fin (2 ^ m) → ℝ, f (x, w) ∂(K x))
        ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ ν) := by
  rw [kmtBlockMeasure_def, Measure.lintegral_bind (measurable_kmtBlockGraph hK).aemeasurable
    hf.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hm_pair : Measurable (fun w : Fin (2 ^ m) → ℝ ↦ (x, w)) :=
    measurable_const.prodMk measurable_id
  exact lintegral_map hf hm_pair

lemma map_fst_kmtBlockMeasure {ν : Measure ℝ} {m : ℕ}
    {K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)}
    [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) :
    (kmtBlockMeasure ν m K).map Prod.fst = Measure.pi fun _ : Fin (2 ^ m) ↦ ν := by
  ext t ht
  rw [Measure.map_apply measurable_fst ht, kmtBlockMeasure_def,
    Measure.bind_apply (measurable_fst ht) (measurable_kmtBlockGraph hK).aemeasurable]
  have hval (x : Fin (2 ^ m) → ℝ) :
      ((K x).map fun w ↦ (x, w)) (Prod.fst ⁻¹' t) = t.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    have hm_pair : Measurable (fun w : Fin (2 ^ m) → ℝ ↦ (x, w)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm_pair (measurable_fst ht)]
    by_cases hx : x ∈ t
    · have hpre : (fun w : Fin (2 ^ m) → ℝ ↦ (x, w)) ⁻¹' (Prod.fst ⁻¹' t) = Set.univ := by
        ext w; simp [hx]
      rw [hpre, measure_univ, Set.indicator_of_mem hx]
    · have hpre : (fun w : Fin (2 ^ m) → ℝ ↦ (x, w)) ⁻¹' (Prod.fst ⁻¹' t) = ∅ := by
        ext w; simp [hx]
      rw [hpre, measure_empty, Set.indicator_of_notMem hx]
  simp_rw [hval]
  rw [lintegral_indicator ht, setLIntegral_one]

lemma map_snd_kmtBlockMeasure {ν : Measure ℝ} {m : ℕ}
    {K : (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ)}
    [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) :
    (kmtBlockMeasure ν m K).map Prod.snd = (Measure.pi fun _ : Fin (2 ^ m) ↦ ν).bind K := by
  ext t ht
  rw [Measure.map_apply measurable_snd ht, kmtBlockMeasure_def,
    Measure.bind_apply (measurable_snd ht) (measurable_kmtBlockGraph hK).aemeasurable,
    Measure.bind_apply ht hK.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hm_pair : Measurable (fun w : Fin (2 ^ m) → ℝ ↦ (x, w)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm_pair (measurable_snd ht)]
  rfl

private lemma iIndepFun_and_hasLaw_of_map_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : Ω → Fin n → ℝ} (hg : Measurable g)
    (hmap : P.map g = Measure.pi fun _ : Fin n ↦ μ) :
    iIndepFun (fun i ω ↦ g ω i) P ∧ ∀ i, HasLaw (fun ω ↦ g ω i) μ P := by
  have hmp : MeasurePreserving g P (Measure.pi fun _ : Fin n ↦ μ) := ⟨hg, hmap⟩
  have hmp_i (i : Fin n) : MeasurePreserving (fun ω ↦ g ω i) P μ :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).comp hmp
  refine ⟨?_, fun i ↦ (hmp_i i).hasLaw⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ if i ∈ S then sets i else Set.univ
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun i ↦ by
      by_cases hi : i ∈ S
      · simpa [hi] using hsets i hi
      · simp [hi]
  have hpre : (⋂ i ∈ S, (fun ω ↦ g ω i) ⁻¹' sets i) = g ⁻¹' box := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, box, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simpa [hi] using h i hi
      · simp [hi]
    · intro h i hi
      simpa [hi] using h i
  rw [hpre, hmp.measure_preimage hbox_meas.nullMeasurableSet, Measure.pi_pi]
  have hprod : (∏ i : Fin n, μ (if i ∈ S then sets i else Set.univ)) =
      ∏ i ∈ S, μ (sets i) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    · intro i _ hi
      simp [hi]
  rw [hprod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [(hmp_i i).measure_preimage (hsets i hi).nullMeasurableSet]

/-- Infinite-horizon KMT strong coupling deduced from a dyadic family of Markov kernels with
Gaussian marginals and exponential moment bounds. -/
theorem kmt_of_kernel_exp_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (K : ∀ m : ℕ, (Fin (2 ^ m) → ℝ) → Measure (Fin (2 ^ m) → ℝ))
    [∀ m x, IsProbabilityMeasure (K m x)]
    (hK_meas : ∀ m, Measurable (K m))
    (hK_marg : ∀ m, (Measure.pi fun _ : Fin (2 ^ m) ↦ ν).bind (K m) = stdGaussPi (2 ^ m))
    {lam C₁ K₁ : ℝ} {A₁ : ℕ} (hlam : 0 < lam) (hC₁ : 1 ≤ C₁) (hK₁ : 1 ≤ K₁)
    (hend : ∀ m : ℕ,
      ∫⁻ x : Fin (2 ^ m) → ℝ,
        (∫⁻ w : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam * |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)|))
          ∂(K m x))
        ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ ν) ≤ ENNReal.ofReal C₁)
    (hmax : ∀ m : ℕ,
      ∫⁻ x : Fin (2 ^ m) → ℝ,
        (∫⁻ w : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam *
            Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|)))
          ∂(K m x))
        ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ ν) ≤
        ENNReal.ofReal (K₁ * ((2 ^ m : ℕ) : ℝ) ^ A₁)) :
    ∃ (C K lam' : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam' ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun k ↦ |∑ j ∈ Finset.range k, X j ω - W (k : ℝ≥0) ω|)} ≤
            K * Real.exp (-lam' * x) := by
  let μb : ∀ m : ℕ, Measure (KmtBlock m) := fun m ↦ kmtBlockMeasure ν m (K m)
  have hprob : ∀ m, IsProbabilityMeasure (μb m) :=
    fun m ↦ isProbabilityMeasure_kmtBlockMeasure (hK_meas m)
  have hX (m : ℕ) : iIndepFun (fun i (p : KmtBlock m) ↦ p.1 i) (μb m) ∧
      ∀ i, HasLaw (fun p : KmtBlock m ↦ p.1 i) ν (μb m) :=
    iIndepFun_and_hasLaw_of_map_eq_pi measurable_fst (map_fst_kmtBlockMeasure (hK_meas m))
  have hZ (m : ℕ) : iIndepFun (fun i (p : KmtBlock m) ↦ p.2 i) (μb m) ∧
      ∀ i, HasLaw (fun p : KmtBlock m ↦ p.2 i) (gaussianReal 0 1) (μb m) :=
    iIndepFun_and_hasLaw_of_map_eq_pi measurable_snd
      ((map_snd_kmtBlockMeasure (hK_meas m)).trans (hK_marg m))
  have hend' (m : ℕ) :
      ∫⁻ p, ENNReal.ofReal (Real.exp (lam * kmtBlockEndDev m p)) ∂(μb m) ≤
        ENNReal.ofReal C₁ := by
    have hm_end : Measurable (fun p : KmtBlock m ↦
        ENNReal.ofReal (Real.exp (lam * kmtBlockEndDev m p))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_kmtBlockEndDev m)))
    dsimp only [μb]
    rw [lintegral_kmtBlockMeasure (hK_meas m) hm_end]
    have heq (x w : Fin (2 ^ m) → ℝ) :
        kmtBlockEndDev m (x, w) = |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)| := by
      rw [kmtBlockEndDev_def, Finset.sum_sub_distrib]
    simp_rw [heq]
    exact hend m
  have hmax' (m : ℕ) :
      ∫⁻ p, ENNReal.ofReal (Real.exp (lam * kmtBlockMaxDev m p)) ∂(μb m) ≤
        ENNReal.ofReal (K₁ * (2 : ℝ) ^ ((A₁ : ℝ) * (m : ℝ))) := by
    have hm_max : Measurable (fun p : KmtBlock m ↦
        ENNReal.ofReal (Real.exp (lam * kmtBlockMaxDev m p))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_kmtBlockMaxDev m)))
    dsimp only [μb]
    rw [lintegral_kmtBlockMeasure (hK_meas m) hm_max]
    have heq (x w : Fin (2 ^ m) → ℝ) :
        kmtBlockMaxDev m (x, w) =
          Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|) := by
      rw [kmtBlockMaxDev_def]
      refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun r _ ↦ ?_
      rw [prefixSum_def, prefixSum_def, Finset.sum_sub_distrib]
    simp_rw [heq]
    refine (hmax m).trans (le_of_eq ?_)
    congr 2
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m A₁, ← Real.rpow_natCast, Nat.cast_mul]
  exact @kmt_of_dyadic_block_lintegral ν lam C₁ K₁ (A₁ : ℝ) hlam hC₁ hK₁ (Nat.cast_nonneg A₁)
    μb hprob (fun m ↦ (hX m).1) (fun m ↦ (hX m).2) (fun m ↦ (hZ m).1) (fun m ↦ (hZ m).2)
    hend' hmax'

end KernelToBlock

/-! ### Section 2: Stage 1 + Stage 2 Kernel Composition -/

section Stage12Composition

/-- Two-stage KMT Markov kernel composing `truncatedGaussianMixtureKernel` and `stage2Kernel` at
dyadic scale `2 ^ m`. -/
noncomputable def stage12Kernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) (x : Fin (2 ^ m) → ℝ) :
    Measure (Fin (2 ^ m) → ℝ) :=
  (truncatedGaussianMixtureKernel M (2 ^ m) x).bind (stage2Kernel M m)

lemma stage12Kernel_def {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) (x : Fin (2 ^ m) → ℝ) :
    stage12Kernel M m x =
      (truncatedGaussianMixtureKernel M (2 ^ m) x).bind (stage2Kernel M m) := rfl

instance isProbabilityMeasure_stage12Kernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) (x : Fin (2 ^ m) → ℝ) :
    IsProbabilityMeasure (stage12Kernel M m x) := by
  constructor
  rw [stage12Kernel_def, Measure.bind_apply MeasurableSet.univ
    (measurable_stage2Kernel M m).aemeasurable]
  simp_rw [measure_univ]
  rw [lintegral_const, measure_univ, one_mul]

lemma measurable_stage12Kernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) : Measurable (stage12Kernel M m) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have heq : (fun x : Fin (2 ^ m) → ℝ ↦ stage12Kernel M m x t) =
      fun x ↦ ∫⁻ z : Fin (2 ^ m) → ℝ × Bool, stage2Kernel M m z t
        ∂(truncatedGaussianMixtureKernel M (2 ^ m) x) := by
    ext x
    exact Measure.bind_apply ht (measurable_stage2Kernel M m).aemeasurable
  rw [heq]
  exact measurable_lintegral_measure_kernel (measurable_truncatedGaussianMixtureKernel M (2 ^ m))
    (((Measure.measurable_coe ht).comp (measurable_stage2Kernel M m)).comp measurable_snd)

lemma stage12Kernel_marginal {ν : Measure ℝ} [IsProbabilityMeasure ν] {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    (Measure.pi fun _ : Fin (2 ^ m) ↦ ν).bind (stage12Kernel M m) = stdGaussPi (2 ^ m) := by
  have hbind : (Measure.pi fun _ : Fin (2 ^ m) ↦ ν).bind (stage12Kernel M m) =
      ((Measure.pi fun _ : Fin (2 ^ m) ↦ ν).bind
        (truncatedGaussianMixtureKernel M (2 ^ m))).bind (stage2Kernel M m) := by
    symm
    exact Measure.bind_bind (measurable_truncatedGaussianMixtureKernel M (2 ^ m)).aemeasurable
      (measurable_stage2Kernel M m).aemeasurable
  rw [hbind, truncatedGaussianMixtureKernel_marginal M (2 ^ m),
    stage2Kernel_marginal_eq_stdGaussPi M m]

/-- Combined exponential-moment bounds for the composed two-stage kernel `stage12Kernel M`. -/
theorem stage12Kernel_exp_moments {ν : Measure ℝ} [IsProbabilityMeasure ν] {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (hpS : 3 / 4 ≤ M.pS) (ht₀ : 0 < t₀)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (lam C₁ K₁ : ℝ) (A₁ : ℕ), 0 < lam ∧ 1 ≤ C₁ ∧ 1 ≤ K₁ ∧
      (∀ m : ℕ,
        ∫⁻ x : Fin (2 ^ m) → ℝ,
          (∫⁻ w : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam *
              |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)|))
            ∂(stage12Kernel M m x))
          ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ ν) ≤ ENNReal.ofReal C₁) ∧
      (∀ m : ℕ,
        ∫⁻ x : Fin (2 ^ m) → ℝ,
          (∫⁻ w : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam *
              Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|)))
            ∂(stage12Kernel M m x))
          ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ ν) ≤
          ENNReal.ofReal (K₁ * ((2 ^ m : ℕ) : ℝ) ^ A₁)) := by
  obtain ⟨lam₁, C₁, K₁, A₁, hlam₁, hC₁, hK₁, hend₁, hmax₁⟩ :=
    truncatedGaussianMixtureKernel_exp_moments M
  obtain ⟨lam₂, C₂, K₂, A₂, hlam₂, hC₂, hK₂, hend₂, hmax₂⟩ :=
    stage2Kernel_exp_moments M hpS ht₀ hmean hvar
  set lam : ℝ := min (lam₁ / 2) (lam₂ / 2)
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have h2l1 : 2 * lam ≤ lam₁ := by linarith [min_le_left (lam₁ / 2) (lam₂ / 2)]
  have h2l2 : 2 * lam ≤ lam₂ := by linarith [min_le_right (lam₁ / 2) (lam₂ / 2)]
  refine ⟨lam, C₁ + C₂, K₁ + K₂, max A₁ A₂, hlam, by linarith, by linarith, fun m ↦ ?_,
    fun m ↦ ?_⟩
  · -- Endpoint exponential moment
    have hinner (x : Fin (2 ^ m) → ℝ) :
        ∫⁻ w : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam *
              |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)|))
            ∂(stage12Kernel M m x) ≤
          (∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
            ENNReal.ofReal (Real.exp (lam₁ *
              |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)|))
            ∂(truncatedGaussianMixtureKernel M (2 ^ m) x)) +
          (∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
            (∫⁻ w : Fin (2 ^ m) → ℝ,
              ENNReal.ofReal (Real.exp (lam₂ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))
              ∂(stage2Kernel M m z))
            ∂(truncatedGaussianMixtureKernel M (2 ^ m) x)) := by
      have hf : Measurable (fun w : Fin (2 ^ m) → ℝ ↦
          ENNReal.ofReal (Real.exp (lam *
            |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)|))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))))
      rw [stage12Kernel_def, Measure.lintegral_bind (measurable_stage2Kernel M m).aemeasurable
        hf.aemeasurable]
      have hm_z1 : Measurable (fun z : Fin (2 ^ m) → ℝ × Bool ↦
          ENNReal.ofReal (Real.exp (lam₁ *
            |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)|))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦
              measurable_fst.comp (measurable_pi_apply i))))))
      rw [← lintegral_add_left hm_z1]
      refine lintegral_mono fun z ↦ ?_
      have hpt (w : Fin (2 ^ m) → ℝ) :
          ENNReal.ofReal (Real.exp (lam *
              |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)|)) ≤
            ENNReal.ofReal (Real.exp (lam₁ *
              |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)|)) +
            ENNReal.ofReal (Real.exp (lam₂ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri : |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)| ≤
            |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)| +
              |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i| := by
          rw [sumFst_def]
          exact abs_sub_le _ _ _
        have h1 : Real.exp (lam * |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), w i)|) ≤
            Real.exp (lam * |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)| +
              lam * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left htri hlam.le
          linarith
        refine h1.trans (exp_add_le_two_mul_add.trans (add_le_add ?_ ?_))
        · refine Real.exp_le_exp.mpr ?_
          have : 2 * (lam * |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)|) =
              (2 * lam) * |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)| := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h2l1 (abs_nonneg _)
        · refine Real.exp_le_exp.mpr ?_
          have : 2 * (lam * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|) =
              (2 * lam) * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i| := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h2l2 (abs_nonneg _)
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hm_t1 : Measurable (fun x : Fin (2 ^ m) → ℝ ↦
        ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
          ENNReal.ofReal (Real.exp (lam₁ *
            |(∑ i : Fin (2 ^ m), x i) - (∑ i : Fin (2 ^ m), (z i).1)|))
          ∂(truncatedGaussianMixtureKernel M (2 ^ m) x)) := by
      let F : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ × Bool) → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (Real.exp (lam₁ *
          |(∑ i : Fin (2 ^ m), p.1 i) - (∑ i : Fin (2 ^ m), (p.2 i).1)|))
      have hF : Measurable F :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst).sub
             (Finset.measurable_sum _ fun i _ ↦
               measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))))
      exact measurable_lintegral_measure_kernel
        (measurable_truncatedGaussianMixtureKernel M (2 ^ m)) hF
    have hm_t2 : Measurable (fun z : Fin (2 ^ m) → ℝ × Bool ↦
        ∫⁻ w : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam₂ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))
          ∂(stage2Kernel M m z)) := by
      let F : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ) → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (Real.exp (lam₂ * |sumFst (2 ^ m) p.1 - ∑ i : Fin (2 ^ m), p.2 i|))
      have hF : Measurable F :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            (((measurable_sumFst (2 ^ m)).comp measurable_fst).sub
             (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)))))
      exact measurable_lintegral_measure_kernel (measurable_stage2Kernel M m) hF
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_add_left hm_t1,
      ← Measure.lintegral_bind
        (measurable_truncatedGaussianMixtureKernel M (2 ^ m)).aemeasurable hm_t2.aemeasurable,
      truncatedGaussianMixtureKernel_marginal M (2 ^ m),
      ENNReal.ofReal_add (by linarith) (by linarith)]
    exact add_le_add (hend₁ Nat.one_le_two_pow) (hend₂ m)
  · -- Prefix-max exponential moment
    have hinner (x : Fin (2 ^ m) → ℝ) :
        ∫⁻ w : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam *
              Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|)))
            ∂(stage12Kernel M m x) ≤
          (∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
            ENNReal.ofReal (Real.exp (lam₁ *
              Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r (fun i ↦ (z i).1)|)))
            ∂(truncatedGaussianMixtureKernel M (2 ^ m) x)) +
          (∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
            (∫⁻ w : Fin (2 ^ m) → ℝ,
              ENNReal.ofReal (Real.exp (lam₂ *
                Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                  (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|)))
              ∂(stage2Kernel M m z))
            ∂(truncatedGaussianMixtureKernel M (2 ^ m) x)) := by
      have hf : Measurable (fun w : Fin (2 ^ m) → ℝ ↦
          ENNReal.ofReal (Real.exp (lam *
            Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|)))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_finset_sup' _ _ fun r _ ↦
            continuous_abs.measurable.comp
              (measurable_const.sub (measurable_prefixSum (2 ^ m) r)))))
      rw [stage12Kernel_def, Measure.lintegral_bind (measurable_stage2Kernel M m).aemeasurable
        hf.aemeasurable]
      have hm_z1 : Measurable (fun z : Fin (2 ^ m) → ℝ × Bool ↦
          ENNReal.ofReal (Real.exp (lam₁ *
            Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r (fun i ↦ (z i).1)|)))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_finset_sup' _ _ fun r _ ↦
            continuous_abs.measurable.comp (measurable_const.sub
              ((measurable_prefixSum (2 ^ m) r).comp
                (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)))))))
      rw [← lintegral_add_left hm_z1]
      refine lintegral_mono fun z ↦ ?_
      have hpt (w : Fin (2 ^ m) → ℝ) :
          ENNReal.ofReal (Real.exp (lam *
              Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|))) ≤
            ENNReal.ofReal (Real.exp (lam₁ *
              Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r (fun i ↦ (z i).1)|))) +
            ENNReal.ofReal (Real.exp (lam₂ *
              Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        let d1 : ℝ := Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
          (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r (fun i ↦ (z i).1)|)
        let d2 : ℝ := Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
          (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|)
        have hd1_nn : 0 ≤ d1 := le_trans (abs_nonneg _)
          (Finset.le_sup' (b := 0) (fun r ↦
            |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r (fun i ↦ (z i).1)|) (by simp))
        have hd2_nn : 0 ≤ d2 := le_trans (abs_nonneg _)
          (Finset.le_sup' (b := 0) (fun r ↦
            |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|) (by simp))
        have htri : Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|) ≤ d1 + d2 := by
          refine Finset.sup'_le _ _ fun r hr ↦ ?_
          exact (abs_sub_le _ _ _).trans (add_le_add
            (Finset.le_sup' (fun r' ↦
              |prefixSum (2 ^ m) r' x - prefixSum (2 ^ m) r' (fun i ↦ (z i).1)|) hr)
            (Finset.le_sup' (fun r' ↦
              |prefixSum (2 ^ m) r' (fun i ↦ (z i).1) - prefixSum (2 ^ m) r' w|) hr))
        have h1 : Real.exp (lam * Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r w|)) ≤
            Real.exp (lam * d1 + lam * d2) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left htri hlam.le
          linarith
        refine h1.trans (exp_add_le_two_mul_add.trans (add_le_add ?_ ?_))
        · refine Real.exp_le_exp.mpr ?_
          have : 2 * (lam * d1) = (2 * lam) * d1 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h2l1 hd1_nn
        · refine Real.exp_le_exp.mpr ?_
          have : 2 * (lam * d2) = (2 * lam) * d2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h2l2 hd2_nn
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hm_t1 : Measurable (fun x : Fin (2 ^ m) → ℝ ↦
        ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
          ENNReal.ofReal (Real.exp (lam₁ *
            Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |prefixSum (2 ^ m) r x - prefixSum (2 ^ m) r (fun i ↦ (z i).1)|)))
          ∂(truncatedGaussianMixtureKernel M (2 ^ m) x)) := by
      let F : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ × Bool) → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (Real.exp (lam₁ *
          Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum (2 ^ m) r p.1 - prefixSum (2 ^ m) r (fun i ↦ (p.2 i).1)|)))
      have hF : Measurable F :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_finset_sup' _ _ fun r _ ↦
            continuous_abs.measurable.comp
              (((measurable_prefixSum (2 ^ m) r).comp measurable_fst).sub
               ((measurable_prefixSum (2 ^ m) r).comp
                 (measurable_pi_iff.mpr fun i ↦
                   measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))))))
      exact measurable_lintegral_measure_kernel
        (measurable_truncatedGaussianMixtureKernel M (2 ^ m)) hF
    have hm_t2 : Measurable (fun z : Fin (2 ^ m) → ℝ × Bool ↦
        ∫⁻ w : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam₂ *
            Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
              (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (z i).1) - prefixSum (2 ^ m) r w|)))
          ∂(stage2Kernel M m z)) := by
      let F : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ) → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (Real.exp (lam₂ *
          Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum (2 ^ m) r (fun i ↦ (p.1 i).1) - prefixSum (2 ^ m) r p.2|)))
      have hF : Measurable F :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_finset_sup' _ _ fun r _ ↦
            continuous_abs.measurable.comp
              (((measurable_prefixSum (2 ^ m) r).comp
                  (measurable_pi_iff.mpr fun i ↦
                    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))).sub
               ((measurable_prefixSum (2 ^ m) r).comp measurable_snd)))))
      exact measurable_lintegral_measure_kernel (measurable_stage2Kernel M m) hF
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_add_left hm_t1,
      ← Measure.lintegral_bind
        (measurable_truncatedGaussianMixtureKernel M (2 ^ m)).aemeasurable hm_t2.aemeasurable,
      truncatedGaussianMixtureKernel_marginal M (2 ^ m)]
    refine (add_le_add (hmax₁ Nat.one_le_two_pow) (hmax₂ m)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hpow1 : ((2 ^ m : ℕ) : ℝ) ^ A₁ ≤ ((2 ^ m : ℕ) : ℝ) ^ max A₁ A₂ :=
      pow_le_pow_right₀ hpow_ge1 (le_max_left A₁ A₂)
    have hpow2 : ((2 ^ m : ℕ) : ℝ) ^ A₂ ≤ ((2 ^ m : ℕ) : ℝ) ^ max A₁ A₂ :=
      pow_le_pow_right₀ hpow_ge1 (le_max_right A₁ A₂)
    nlinarith

end Stage12Composition

/-! ### Section 3: Main KMT Strong Coupling Theorem -/

section MainTheorem

/-- Pure-proof under standard Lean axioms of the Komlós–Major–Tusnády (KMT) dyadic strong coupling
theorem for any
mean-zero, unit-variance Borel probability measure `ν` on `ℝ` with a finite exponential moment. -/
theorem komlos_major_tusnady_strong_coupling_aux
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0)
    (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun k ↦ |∑ j ∈ Finset.range k, X j ω - W (k : ℝ≥0) ω|)} ≤
            K * Real.exp (-lam * x) := by
  rcases exists_bounded_or_gaussianMixtureTruncation hmean hvar ht₀ hexp one_pos
      (by norm_num : (3 / 4 : ℝ) < 1) (by norm_num : (1 / 2 : ℝ) < 1) with
    ⟨L, hL, hsupp⟩ | ⟨M, _, hpS, _⟩
  · obtain ⟨lam, C₁, K₁, A₁, hlam, hC₁, hK₁, hend, hmax⟩ :=
      boundedTreeKernel_exp_moments hL hsupp hmean hvar
    exact kmt_of_kernel_exp_moments (fun m ↦ boundedTreeKernel ν (2 ^ m))
      (fun m ↦ measurable_boundedTreeKernel ν (2 ^ m))
      (fun m ↦ boundedTreeKernel_marginal_eq_stdGaussPi Nat.one_le_two_pow)
      hlam hC₁ hK₁ (fun m ↦ hend Nat.one_le_two_pow) (fun m ↦ hmax Nat.one_le_two_pow)
  · obtain ⟨lam, C₁, K₁, A₁, hlam, hC₁, hK₁, hend, hmax⟩ :=
      stage12Kernel_exp_moments M hpS ht₀ hmean hvar
    exact kmt_of_kernel_exp_moments (stage12Kernel M)
      (fun m ↦ measurable_stage12Kernel M m)
      (fun m ↦ stage12Kernel_marginal M m)
      hlam hC₁ hK₁ hend hmax

end MainTheorem

end ProbabilityTheory
