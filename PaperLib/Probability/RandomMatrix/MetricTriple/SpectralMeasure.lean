module

public import PaperLib.Probability.RandomMatrix.MetricTriple.IntegralOperator
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
# Rescaled Empirical Spectral Measures and Point Spectral Measure of a Metric Triple

For a metric triple `τ = (X, μ, ρ)` and an infinite sample sequence `ω : ℕ → X`, the upper-left
`n × n` principal minor of the random distance matrix is
`M_n(ω) = (dist (ω i) (ω j))_{i, j : Fin n}`.

Given a normalizing scale `a : ℝ`, the **rescaled empirical spectral measure** of an `n × n` real
symmetric matrix `A` is
`ν_A^{(a)} = ∑ k : Fin n, Measure.dirac (λ_k(A) / a)`.

Convergence in the space of Borel measures on `ℝ` tested against compactly supported continuous
functions `f : C_c(ℝ, ℝ)` with `0 ∉ tsupport f` (vague convergence away from `0`) is mediated by
extension-by-zero and restriction between `ℝ` and the locally compact open subspace
`{x : ℝ // x ≠ 0}`.

When `dist ∈ L^2(μ ⊗ μ)`, the integral operator `I_τ` on `L^2(μ)` admits a canonical locally
finite point spectral measure `ν_τ` away from `0` (counting nonzero eigenvalues with eigenspace
multiplicity, independent of the choice of orthonormal eigenbasis).

## Main declarations

* `PaperLib.MeasureTheory.MetricTriple.sampleDistanceMatrix`: upper-left `n × n` distance minor
  `M_n(ω)`.
* `PaperLib.MeasureTheory.MetricTriple.rescaledSpectralMeasure`: rescaled empirical spectral
  measure `∑ k : Fin n, Measure.dirac (hA.eigenvalues k / a)`.
* `PaperLib.MeasureTheory.MetricTriple.TendstoVagueAwayFromZero` and
  `PaperLib.MeasureTheory.MetricTriple.IsLimitSpectralMeasure`: vague convergence away from `0`
  (including local finiteness on `ℝ \ {0}`) and limit spectral measure of a metric triple at
  positive normalizing sequence `a : ℕ → ℝ` (`0 < a n` for `1 ≤ n`).
* `PaperLib.MeasureTheory.MetricTriple.zeroExtendCompact` and
  `PaperLib.MeasureTheory.MetricTriple.restrictCompact`: canonical zero-extension and restriction
  maps between `C_c({x : ℝ // x ≠ 0}, ℝ)` and `{f : C_c(ℝ, ℝ) // 0 ∉ tsupport f}`.
* `PaperLib.MeasureTheory.MetricTriple.pointSpectralMeasureOf` and
  `PaperLib.MeasureTheory.MetricTriple.pointSpectralMeasure`: canonical point spectral measure of
  `I_τ` away from `0` for `dist ∈ L^2(μ ⊗ μ)`.

## References

* V. Koltchinskii and E. Giné, *Random Matrix Approximation of Spectra of Integral Operators*,
  Bernoulli **6** (2000), no. 1, 113–167, doi:10.2307/3318636.
* A. M. Vershik, *Random metric spaces and universality*, Russian Math. Surveys **59** (2004),
  no. 2, 259–295, doi:10.1070/rm2004v059n02abeh000718.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal

namespace PaperLib.MeasureTheory.MetricTriple

universe u

/-! ### Upper-left distance minors and rescaled empirical spectral measures -/

/-- The upper-left `n × n` principal minor `M_n(ω) = (dist (ω i) (ω j))_{i, j : Fin n}` of the
infinite random distance matrix associated with `ω : ℕ → τ`. -/
def sampleDistanceMatrix (τ : MetricTriple.{u}) (n : ℕ) (ω : ℕ → τ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ dist (ω i.1) (ω j.1)

/-- Entrywise evaluation of `sampleDistanceMatrix`. -/
@[simp, grind =]
theorem sampleDistanceMatrix_apply (τ : MetricTriple.{u}) (n : ℕ) (ω : ℕ → τ)
    (i j : Fin n) : τ.sampleDistanceMatrix n ω i j = dist (ω i.1) (ω j.1) := by rfl

/-- The upper-left `n × n` distance minor `M_n(ω)` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_sampleDistanceMatrix (τ : MetricTriple.{u}) (n : ℕ) (ω : ℕ → τ) :
    (τ.sampleDistanceMatrix n ω).IsHermitian := by
  ext i j
  simp [dist_comm]

/-- The map `ω ↦ τ.sampleDistanceMatrix n ω` is continuous for the product topology on matrices. -/
@[fun_prop]
theorem continuous_sampleDistanceMatrix (τ : MetricTriple.{u}) (n : ℕ) :
    Continuous (τ.sampleDistanceMatrix n) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_dist.comp
      ((continuous_apply (A := fun _ : ℕ ↦ τ) i.1).prodMk
        (continuous_apply (A := fun _ : ℕ ↦ τ) j.1))

/-- The map `ω ↦ τ.sampleDistanceMatrix n ω` is Borel measurable. -/
@[fun_prop]
theorem measurable_sampleDistanceMatrix (τ : MetricTriple.{u}) (n : ℕ) :
    Measurable (τ.sampleDistanceMatrix n) :=
  (τ.continuous_sampleDistanceMatrix n).measurable

/-- The **rescaled empirical spectral measure** `ν_A^{(a)} = ∑ k, δ_{λ_k(A) / a}` of an `n × n`
real symmetric matrix `A` with scaling factor `a : ℝ`. -/
def rescaledSpectralMeasure {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (a : ℝ) : Measure ℝ :=
  ∑ k : Fin n, Measure.dirac (hA.eigenvalues k / a)

/-- Unfolding identity for `rescaledSpectralMeasure`. -/
theorem rescaledSpectralMeasure_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (a : ℝ) :
    rescaledSpectralMeasure hA a = ∑ k : Fin n, Measure.dirac (hA.eigenvalues k / a) := by rfl

/-- The rescaled empirical spectral measure of an `n × n` real symmetric matrix is finite. -/
instance instIsFiniteMeasureRescaledSpectralMeasure {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (a : ℝ) : IsFiniteMeasure (rescaledSpectralMeasure hA a) := by
  rw [rescaledSpectralMeasure_def]
  infer_instance

/-- Integrating a compactly supported continuous function against `rescaledSpectralMeasure hA a`
sums `f (hA.eigenvalues k / a)` over all `k : Fin n`. -/
@[simp]
theorem integral_rescaledSpectralMeasure {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (a : ℝ) (f : C_c(ℝ, ℝ)) :
    ∫ x, f x ∂(rescaledSpectralMeasure hA a) = ∑ k : Fin n, f (hA.eigenvalues k / a) := by
  rw [rescaledSpectralMeasure_def,
    integral_finsetSum_measure (fun k _ ↦ f.integrable)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_dirac' f (hA.eigenvalues k / a) f.continuous.stronglyMeasurable

/-! ### Vague convergence away from zero and limit spectral measures -/

/-- A sequence (or filter) of Borel measures `νs` on `ℝ` converges **vaguely away from `0`** to
`ν` if `ν` and eventually `νs i` restrict to locally finite measures on `ℝ \ {0}` and
`∫ x, f x ∂(νs i) → ∫ x, f x ∂ν` for every compactly supported continuous function
`f : C_c(ℝ, ℝ)` whose closed support `tsupport f` does not contain `0`. -/
@[expose] def TendstoVagueAwayFromZero {ι : Type*} (νs : ι → Measure ℝ) (l : Filter ι)
    (ν : Measure ℝ) : Prop :=
  IsLocallyFiniteMeasure (ν.comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)) ∧
  (∀ᶠ i in l, IsLocallyFiniteMeasure ((νs i).comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ))) ∧
  ∀ f : C_c(ℝ, ℝ), (0 : ℝ) ∉ tsupport f →
    Tendsto (fun i ↦ ∫ x, f x ∂(νs i)) l (𝓝 (∫ x, f x ∂ν))

/-- Characterization of `TendstoVagueAwayFromZero` in terms of local finiteness on `ℝ \ {0}` and
compactly supported continuous test functions vanishing in a neighborhood of `0`. -/
theorem tendstoVagueAwayFromZero_def {ι : Type*} (νs : ι → Measure ℝ) (l : Filter ι)
    (ν : Measure ℝ) :
    TendstoVagueAwayFromZero νs l ν ↔
      IsLocallyFiniteMeasure (ν.comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)) ∧
      (∀ᶠ i in l, IsLocallyFiniteMeasure ((νs i).comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ))) ∧
      ∀ f : C_c(ℝ, ℝ), (0 : ℝ) ∉ tsupport f →
        Tendsto (fun i ↦ ∫ x, f x ∂(νs i)) l (𝓝 (∫ x, f x ∂ν)) := Iff.rfl

/-- A Borel measure `ν` on `ℝ` is a **limit spectral measure** of a metric triple `τ` at
normalizing sequence `a : ℕ → ℝ` if `a n > 0` for all `n ≥ 1` and, for `τ.sampleMeasure`-almost
every `ω`, the rescaled empirical spectral measures of `τ.sampleDistanceMatrix n ω` at scale `a n`
converge vaguely away from `0` to `ν`. -/
@[expose] def IsLimitSpectralMeasure (τ : MetricTriple.{u}) (a : ℕ → ℝ) (ν : Measure ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
  ∀ᵐ ω ∂τ.sampleMeasure,
    TendstoVagueAwayFromZero
      (fun n ↦ rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (a n))
      atTop ν

/-- Characterization of `IsLimitSpectralMeasure` via positivity of the normalizing sequence for
`n ≥ 1` and almost-sure vague convergence away from `0` under `τ.sampleMeasure`. -/
theorem isLimitSpectralMeasure_def (τ : MetricTriple.{u}) (a : ℕ → ℝ) (ν : Measure ℝ) :
    τ.IsLimitSpectralMeasure a ν ↔
      (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
      ∀ᵐ ω ∂τ.sampleMeasure,
        TendstoVagueAwayFromZero
          (fun n ↦ rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (a n))
          atTop ν := Iff.rfl

/-- Extension by zero of a compactly supported continuous function on `ℝ \ {0}` to a compactly
supported continuous function on `ℝ`. -/
def zeroExtendCompact (g : C_c({x : ℝ // x ≠ 0}, ℝ)) : C_c(ℝ, ℝ) where
  toFun x := if h : x ≠ 0 then g ⟨x, h⟩ else 0
  continuous_toFun := by
    let K : Set ℝ := Subtype.val '' tsupport g
    have hK_comp : IsCompact K := g.hasCompactSupport.isCompact.image continuous_subtype_val
    have hK_closed : IsClosed K := hK_comp.isClosed
    have h0_notMem : (0 : ℝ) ∉ K := by
      rintro ⟨⟨x, hx⟩, _, rfl⟩
      exact hx rfl
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hmem : Kᶜ ∈ 𝓝 (0 : ℝ) := hK_closed.isOpen_compl.mem_nhds h0_notMem
      have hev : (fun y : ℝ ↦ if h : y ≠ 0 then g ⟨y, h⟩ else 0) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [hmem] with y hy
        by_cases hy0 : y = 0
        · simp [hy0]
        · rw [dite_eq_left hy0]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨⟨y, hy0⟩, hm, rfl⟩
      exact continuousAt_const.congr hev.symm
    · have hmem : {y : ℝ | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
      have hcont_on : ContinuousOn (fun y : ℝ ↦ if h : y ≠ 0 then g ⟨y, h⟩ else 0)
          {y : ℝ | y ≠ 0} := by
        have hsub : Continuous (fun y : {z : ℝ // z ≠ 0} ↦
            if h : y.1 ≠ 0 then g ⟨y.1, h⟩ else 0) := by
          refine g.continuous.congr fun y ↦ ?_
          rw [dite_eq_left y.2]
          rfl
        exact continuousOn_iff_continuous_domRestrict.mpr hsub
      exact (hcont_on x hx).continuousAt hmem
  hasCompactSupport' := by
    let K : Set ℝ := Subtype.val '' tsupport g
    have hK_comp : IsCompact K := g.hasCompactSupport.isCompact.image continuous_subtype_val
    refine HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ ?_
    by_cases hx0 : x = 0
    · subst x
      simp at hx
    · rw [Function.mem_support, dite_eq_left hx0] at hx
      exact ⟨⟨x, hx0⟩, subset_tsupport _ hx, rfl⟩

/-- Pointwise evaluation of `zeroExtendCompact g` at any nonzero `x : ℝ`. -/
theorem zeroExtendCompact_apply_ne (g : C_c({x : ℝ // x ≠ 0}, ℝ)) {x : ℝ} (hx : x ≠ 0) :
    zeroExtendCompact g x = g ⟨x, hx⟩ :=
  dite_eq_left hx

/-- Evaluation of `zeroExtendCompact g` at `0 : ℝ`. -/
@[simp]
theorem zeroExtendCompact_apply_zero (g : C_c({x : ℝ // x ≠ 0}, ℝ)) :
    zeroExtendCompact g 0 = 0 :=
  dite_eq_right (not_not.mpr rfl)

/-- The closed support of `zeroExtendCompact g` does not contain `0`. -/
theorem zero_notMem_tsupport_zeroExtendCompact (g : C_c({x : ℝ // x ≠ 0}, ℝ)) :
    (0 : ℝ) ∉ tsupport (zeroExtendCompact g) := by
  let K : Set ℝ := Subtype.val '' tsupport g
  have hK_closed : IsClosed K :=
    (g.hasCompactSupport.isCompact.image continuous_subtype_val).isClosed
  have hsub : tsupport (zeroExtendCompact g) ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK_closed
    by_cases hx0 : x = 0
    · simp [zeroExtendCompact, hx0] at hx
    · rw [Function.mem_support, zeroExtendCompact_apply_ne g hx0] at hx
      exact ⟨⟨x, hx0⟩, subset_tsupport _ hx, rfl⟩
  intro h0
  rcases hsub h0 with ⟨⟨x, hx⟩, _, rfl⟩
  exact hx rfl

/-- Restriction of a compactly supported continuous function `f : C_c(ℝ, ℝ)` with `0 ∉ tsupport f`
to a compactly supported continuous function on `ℝ \ {0}`. -/
def restrictCompact (f : C_c(ℝ, ℝ)) (hf0 : (0 : ℝ) ∉ tsupport f) :
    C_c({x : ℝ // x ≠ 0}, ℝ) where
  toFun x := f x.1
  continuous_toFun := f.continuous.comp continuous_subtype_val
  hasCompactSupport' := by
    let K : Set {x : ℝ // x ≠ 0} := Subtype.val ⁻¹' tsupport f
    have hK_comp : IsCompact K := by
      rw [isOpen_ne.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff]
      have him : (Subtype.val : {x : ℝ // x ≠ 0} → ℝ) '' K = tsupport f := by
        ext x
        simp only [K, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ hf0 (h ▸ hx), hx⟩⟩
      change IsCompact (Subtype.val '' K)
      rw [him]
      exact f.hasCompactSupport.isCompact
    exact HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ subset_tsupport f hx

/-- Pointwise evaluation of `restrictCompact f hf0`. -/
@[simp]
theorem restrictCompact_apply (f : C_c(ℝ, ℝ)) (hf0 : (0 : ℝ) ∉ tsupport f)
    (x : {x : ℝ // x ≠ 0}) :
    restrictCompact f hf0 x = f x.1 := by rfl

/-- Extending `restrictCompact f hf0` by zero recovers `f`. -/
@[simp]
theorem zeroExtendCompact_restrictCompact (f : C_c(ℝ, ℝ)) (hf0 : (0 : ℝ) ∉ tsupport f) :
    zeroExtendCompact (restrictCompact f hf0) = f := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zeroExtendCompact_apply_zero]
    exact (image_eq_zero_of_notMem_tsupport hf0).symm
  · rw [zeroExtendCompact_apply_ne (restrictCompact f hf0) hx, restrictCompact_apply]

/-- Integration against `μ.comap Subtype.val` on `{x : ℝ // x ≠ 0}` agrees with integration of
`zeroExtendCompact g` against `μ` on `ℝ`. -/
theorem integral_comap_subtype_ne_zero (μ : Measure ℝ) (g : C_c({x : ℝ // x ≠ 0}, ℝ)) :
    ∫ y : {x : ℝ // x ≠ 0}, g y ∂(μ.comap Subtype.val) = ∫ x, zeroExtendCompact g x ∂μ := by
  have hemb : MeasurableEmbedding (Subtype.val : {x : ℝ // x ≠ 0} → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_ne.measurableSet
  have hmap : (μ.comap Subtype.val).map (Subtype.val : {x : ℝ // x ≠ 0} → ℝ) =
      μ.restrict {x : ℝ | x ≠ 0} := by
    rw [hemb.map_comap]
    congr 1
    ext x
    simp
  have heq : (fun y : {x : ℝ // x ≠ 0} ↦ g y) = fun y ↦ zeroExtendCompact g y.1 :=
    funext fun y ↦ (zeroExtendCompact_apply_ne g y.2).symm
  rw [heq, ← hemb.integral_map, hmap]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hx0 : x = 0 := not_not.mp hx
  rw [hx0, zeroExtendCompact_apply_zero]

/-- Pulling back a finite Borel measure on `ℝ` along `Subtype.val : {x : ℝ // x ≠ 0} → ℝ` yields
a locally finite measure. -/
theorem isLocallyFiniteMeasure_comap_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsLocallyFiniteMeasure (μ.comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)) := by
  have hemb : MeasurableEmbedding (Subtype.val : {x : ℝ // x ≠ 0} → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_ne.measurableSet
  refine ⟨fun _ ↦ ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
  rw [hemb.comap_apply]
  exact measure_lt_top μ _

/-! ### Canonical point spectral measure of the integral operator -/

/-- A square-summable real family `ν : ι → ℝ` has only finitely many entries with `η ≤ |ν m|`
for any `η > 0`. -/
theorem finite_setOf_le_abs_eigenvalues {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable (fun m ↦ ν m ^ 2)) {η : ℝ} (hη : 0 < η) :
    {m : ι | η ≤ |ν m|}.Finite := by
  classical
  by_contra hinf
  have hinf' : Set.Infinite {m : ι | η ≤ |ν m|} := hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' m, ν m ^ 2) / η ^ 2)
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq N
  have hle : (N : ℝ) * η ^ 2 ≤ ∑' m, ν m ^ 2 := by
    calc (N : ℝ) * η ^ 2
        = ∑ _ ∈ F, η ^ 2 := by simp [hF_card]
      _ ≤ ∑ m ∈ F, ν m ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_le : η ≤ |ν m| := hF_sub hm
          rw [← sq_abs (ν m)]
          exact sq_le_sq' (by linarith) hm_le
      _ ≤ ∑' m, ν m ^ 2 := hsum.sum_le_tsum F fun _ _ ↦ sq_nonneg _
  have hlt : ∑' m, ν m ^ 2 < (N : ℝ) * η ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hN
  linarith

/-- A square-summable real family `ν : ι → ℝ` takes any nonzero value `μ ≠ 0` only finitely many
times. -/
theorem finite_setOf_eigenvalues_eq {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable (fun m ↦ ν m ^ 2)) {μ : ℝ} (hμ : μ ≠ 0) :
    {m : ι | ν m = μ}.Finite :=
  (finite_setOf_le_abs_eigenvalues ν hsum (abs_pos.mpr hμ)).subset
    fun m (hm : ν m = μ) ↦ by simp [hm]

/-- The range of a square-summable real family `ν : ι → ℝ` is countable. -/
theorem countable_range_of_summable_sq {ι : Type*} (ν : ι → ℝ)
    (hsum : Summable (fun m ↦ ν m ^ 2)) :
    (Set.range ν).Countable := by
  have hsub : Set.range ν ⊆
      insert (0 : ℝ) (⋃ k : ℕ, ν '' {m : ι | 1 / ((k : ℝ) + 1) ≤ |ν m|}) := by
    rintro _ ⟨m, rfl⟩
    by_cases hm0 : ν m = 0
    · exact Set.mem_insert_iff.mpr (Or.inl hm0)
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hm0)
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, m, hk.le, rfl⟩)
  refine ((Set.countable_iUnion fun k ↦
    ((finite_setOf_le_abs_eigenvalues ν hsum (by positivity)).image ν).countable).insert
    0).mono hsub

/-- The point spectral measure `∑_{ν m ≠ 0} δ_{ν m}` associated with a real eigenvalue family
`ν : s → ℝ`. -/
def pointSpectralMeasureOf {s : Type*} (ν : s → ℝ) : Measure ℝ :=
  Measure.sum fun m : s ↦ if ν m = 0 then 0 else Measure.dirac (ν m)

/-- Unfolding identity for `pointSpectralMeasureOf`. -/
theorem pointSpectralMeasureOf_def {s : Type*} (ν : s → ℝ) :
    pointSpectralMeasureOf ν =
      Measure.sum fun m : s ↦ if ν m = 0 then 0 else Measure.dirac (ν m) := by rfl

private lemma isLocallyFiniteMeasure_comap_pointSpectralMeasureOf {s : Type*} (ν : s → ℝ)
    (hsum : Summable (fun m ↦ ν m ^ 2)) :
    IsLocallyFiniteMeasure
      ((pointSpectralMeasureOf ν).comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)) := by
  classical
  refine ⟨fun y ↦ ?_⟩
  let η : ℝ := |y.1| / 2
  have hη : 0 < η := half_pos (abs_pos.mpr y.2)
  let U : Set {x : ℝ // x ≠ 0} := {x | η < |x.1|}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp continuous_subtype_val)
  have hyU : y ∈ U := by
    simp only [U, Set.mem_ofPred_eq, η]
    linarith [abs_pos.mpr y.2]
  refine ⟨U, hU_open.mem_nhds hyU, ?_⟩
  have hemb : MeasurableEmbedding (Subtype.val : {x : ℝ // x ≠ 0} → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_ne.measurableSet
  rw [hemb.comap_apply, pointSpectralMeasureOf_def,
    Measure.sum_apply _ (hemb.measurableSet_image.mpr hU_open.measurableSet)]
  have hfin : {m : s | η ≤ |ν m|}.Finite := finite_setOf_le_abs_eigenvalues ν hsum hη
  let F : Finset s := hfin.toFinset
  have htsum_eq :
      (∑' m : s, (if ν m = 0 then (0 : Measure ℝ) else Measure.dirac (ν m))
        ((Subtype.val : {x : ℝ // x ≠ 0} → ℝ) '' U)) =
      ∑ m ∈ F, (if ν m = 0 then (0 : Measure ℝ) else Measure.dirac (ν m))
        ((Subtype.val : {x : ℝ // x ≠ 0} → ℝ) '' U) := by
    refine tsum_eq_sum fun m hm ↦ ?_
    have hm_lt : |ν m| < η := by
      by_contra hle
      push Not at hle
      exact hm (hfin.mem_toFinset.mpr hle)
    split_ifs with h0
    · simp
    · rw [Measure.dirac_apply' _ (hemb.measurableSet_image.mpr hU_open.measurableSet),
        Set.indicator_of_notMem]
      rintro ⟨x, hxU, hxeq⟩
      have hx' : η < |ν m| := hxeq ▸ hxU
      linarith
  rw [htsum_eq]
  refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
  split_ifs
  · simp
  · exact measure_lt_top _ _

private lemma pointSpectralMeasureOf_apply_singleton_ne_zero {s : Type*} (ν : s → ℝ)
    (hsum : Summable (fun m ↦ ν m ^ 2)) {x : ℝ} (hx : x ≠ 0) :
    pointSpectralMeasureOf ν {x} =
      ((finite_setOf_eigenvalues_eq ν hsum hx).toFinset.card : ℝ≥0∞) := by
  classical
  rw [pointSpectralMeasureOf_def, Measure.sum_apply _ (measurableSet_singleton x)]
  let F : Finset s := (finite_setOf_eigenvalues_eq ν hsum hx).toFinset
  have htsum :
      (∑' m : s, (if ν m = 0 then (0 : Measure ℝ) else Measure.dirac (ν m)) {x}) =
      ∑ m ∈ F, (if ν m = 0 then (0 : Measure ℝ) else Measure.dirac (ν m)) {x} := by
    refine tsum_eq_sum fun m hm ↦ ?_
    have hm_ne : ν m ≠ x :=
      fun heq ↦ hm ((finite_setOf_eigenvalues_eq ν hsum hx).mem_toFinset.mpr heq)
    split_ifs with h0
    · simp
    · rw [Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_notMem]
      exact fun hmem ↦ hm_ne (Set.mem_singleton_iff.mp hmem)
  rw [htsum]
  have hterm :
      ∀ m ∈ F, (if ν m = 0 then (0 : Measure ℝ) else Measure.dirac (ν m)) {x} = 1 := by
    intro m hm
    have heq : ν m = x := (finite_setOf_eigenvalues_eq ν hsum hx).mem_toFinset.mp hm
    rw [heq, ite_eq_right hx, Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma pointSpectralMeasureOf_apply_zero {s : Type*} (ν : s → ℝ) :
    pointSpectralMeasureOf ν {0} = 0 := by
  rw [pointSpectralMeasureOf_def, Measure.sum_apply _ (measurableSet_singleton 0),
    tsum_eq_zero_iff]
  intro m
  split_ifs with h0
  · simp
  · rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_notMem]
    exact fun hmem ↦ h0 (Set.mem_singleton_iff.mp hmem)

private lemma card_eigenvalues_eq_finrank_eigenspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E}
    (hTsymm : (T : E →ₗ[ℝ] E).IsSymmetric) {s : Set E} (b : HilbertBasis s ℝ E)
    (ν : s → ℝ) (hb : ⇑b = ((↑) : s → E)) (hev : ∀ m : s, T (m : E) = ν m • (m : E))
    (hsum : Summable (fun m : s ↦ ν m ^ 2)) {μ : ℝ} (hμ : μ ≠ 0) :
    ((finite_setOf_eigenvalues_eq ν hsum hμ).toFinset.card : ℝ≥0∞) =
      (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ E) μ) : ℝ≥0∞) := by
  classical
  let F : Finset s := (finite_setOf_eigenvalues_eq ν hsum hμ).toFinset
  have hmemF : ∀ m : s, m ∈ F ↔ ν m = μ := fun m ↦
    (finite_setOf_eigenvalues_eq ν hsum hμ).mem_toFinset
  let V := Module.End.eigenspace (T : Module.End ℝ E) μ
  have hV_mem : ∀ m ∈ F, (m : E) ∈ V := fun m hm ↦ by
    rw [Module.End.mem_eigenspace_iff]
    exact (hev m).trans (by rw [(hmemF m).mp hm])
  let v : F → V := fun m ↦ ⟨(m.1 : E), hV_mem m.1 m.2⟩
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    change ⟪(m₁.1 : E), (m₂.1 : E)⟫_ℝ = if m₁ = m₂ then 1 else 0
    have h1 : (m₁.1 : E) = b m₁.1 := (congrFun hb m₁.1).symm
    have h2 : (m₂.1 : E) = b m₂.1 := (congrFun hb m₂.1).symm
    rw [h1, h2, orthonormal_iff_ite.mp b.orthonormal m₁.1 m₂.1]
    by_cases heq : m₁ = m₂
    · simp [heq]
    · have hne : m₁.1 ≠ m₂.1 := fun h ↦ heq (Subtype.ext h)
      simp [heq, hne]
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hrepr := b.hasSum_repr (x : E)
    have hcoeff : ∀ m : s, m ∉ F → b.repr (x : E) m = 0 := by
      intro m hmF
      have hne : ν m ≠ μ := fun heq ↦ hmF ((hmemF m).mpr heq)
      rw [b.repr_apply_apply, congrFun hb m]
      have hTx : T (x : E) = μ • (x : E) := Module.End.mem_eigenspace_iff.mp x.2
      have h1 : μ * ⟪(m : E), (x : E)⟫_ℝ = ⟪(m : E), T (x : E)⟫_ℝ := by
        rw [hTx, inner_smul_right]
      have h2 : ⟪(m : E), T (x : E)⟫_ℝ = ν m * ⟪(m : E), (x : E)⟫_ℝ := by
        have hs := hTsymm (m : E) (x : E)
        change ⟪T (m : E), (x : E)⟫_ℝ = ⟪(m : E), T (x : E)⟫_ℝ at hs
        rw [← hs, hev m, inner_smul_left, conj_trivial]
      have hmul : (μ - ν m) * ⟪(m : E), (x : E)⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)
    have hfin_sum : HasSum (fun m : s ↦ b.repr (x : E) m • b m)
        (∑ m ∈ F, b.repr (x : E) m • b m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by simp [hcoeff m hm]
    have hx_eq : (x : E) = ∑ m ∈ F, b.repr (x : E) m • (m : E) := by
      have huniq := hrepr.unique hfin_sum
      refine huniq.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [congrFun hb m]
    have hx_V : x = ∑ m : F, b.repr (x : E) m.1 • v m := by
      ext
      rw [Submodule.coe_sum]
      simp_rw [SetLike.val_smul]
      conv_lhs =>
        rw [hx_eq, ← Finset.sum_attach (s := F) fun m ↦ b.repr (x : E) m • (m : E)]
      rfl
    rw [hx_V]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  let bV : Module.Basis F ℝ V := Module.Basis.mk hv_ortho.linearIndependent (le_of_eq hv_span.symm)
  have hfin : Module.finrank ℝ V = Fintype.card F := Module.finrank_eq_card_basis bV
  rw [hfin, Fintype.card_coe]

private lemma pointSpectralMeasureOf_eq_of_isEigenbasis (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    {s₁ s₂ : Set (Lp ℝ 2 τ.measure)} (b₁ : HilbertBasis s₁ ℝ (Lp ℝ 2 τ.measure))
    (b₂ : HilbertBasis s₂ ℝ (Lp ℝ 2 τ.measure)) (ν₁ : s₁ → ℝ) (ν₂ : s₂ → ℝ)
    (hb₁ : ⇑b₁ = ((↑) : s₁ → Lp ℝ 2 τ.measure)) (hb₂ : ⇑b₂ = ((↑) : s₂ → Lp ℝ 2 τ.measure))
    (hev₁ : ∀ m : s₁, τ.integralOperator hL2 (m : Lp ℝ 2 τ.measure) =
      ν₁ m • (m : Lp ℝ 2 τ.measure))
    (hev₂ : ∀ m : s₂, τ.integralOperator hL2 (m : Lp ℝ 2 τ.measure) =
      ν₂ m • (m : Lp ℝ 2 τ.measure))
    (hsum₁ : Summable (fun m : s₁ ↦ ν₁ m ^ 2))
    (hsum₂ : Summable (fun m : s₂ ↦ ν₂ m ^ 2)) :
    pointSpectralMeasureOf ν₁ = pointSpectralMeasureOf ν₂ := by
  classical
  have hS₁ : {x : ℝ | ∃ m : s₁, ν₁ m = x}.Countable :=
    countable_range_of_summable_sq ν₁ hsum₁
  have hS₂ : {x : ℝ | ∃ m : s₂, ν₂ m = x}.Countable :=
    countable_range_of_summable_sq ν₂ hsum₂
  let C : Set ℝ := {x : ℝ | ∃ m : s₁, ν₁ m = x} ∪ {x : ℝ | ∃ m : s₂, ν₂ m = x}
  have hC_count : C.Countable := hS₁.union hS₂
  have hnull₁ : pointSpectralMeasureOf ν₁ Cᶜ = 0 := by
    rw [pointSpectralMeasureOf_def, Measure.sum_apply _ hC_count.measurableSet.compl,
      tsum_eq_zero_iff]
    intro m
    split_ifs with h0
    · simp
    · rw [Measure.dirac_apply' _ hC_count.measurableSet.compl, Set.indicator_of_notMem]
      intro hmem
      exact hmem (Or.inl ⟨m, rfl⟩)
  have hnull₂ : pointSpectralMeasureOf ν₂ Cᶜ = 0 := by
    rw [pointSpectralMeasureOf_def, Measure.sum_apply _ hC_count.measurableSet.compl,
      tsum_eq_zero_iff]
    intro m
    split_ifs with h0
    · simp
    · rw [Measure.dirac_apply' _ hC_count.measurableSet.compl, Set.indicator_of_notMem]
      intro hmem
      exact hmem (Or.inr ⟨m, rfl⟩)
  have hsing : ∀ x : ℝ, pointSpectralMeasureOf ν₁ {x} = pointSpectralMeasureOf ν₂ {x} := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [pointSpectralMeasureOf_apply_zero, pointSpectralMeasureOf_apply_zero]
    · rw [pointSpectralMeasureOf_apply_singleton_ne_zero ν₁ hsum₁ hx,
        pointSpectralMeasureOf_apply_singleton_ne_zero ν₂ hsum₂ hx,
        card_eigenvalues_eq_finrank_eigenspace (τ.isSymmetric_integralOperator hL2) b₁ ν₁ hb₁
          hev₁ hsum₁ hx,
        card_eigenvalues_eq_finrank_eigenspace (τ.isSymmetric_integralOperator hL2) b₂ ν₂ hb₂
          hev₂ hsum₂ hx]
  ext A hA
  have hdecomp₁ : pointSpectralMeasureOf ν₁ A =
      pointSpectralMeasureOf ν₁ (A ∩ C) + pointSpectralMeasureOf ν₁ (A ∩ Cᶜ) := by
    rw [← measure_inter_add_sdiff A hC_count.measurableSet, Set.sdiff_eq]
  have hdecomp₂ : pointSpectralMeasureOf ν₂ A =
      pointSpectralMeasureOf ν₂ (A ∩ C) + pointSpectralMeasureOf ν₂ (A ∩ Cᶜ) := by
    rw [← measure_inter_add_sdiff A hC_count.measurableSet, Set.sdiff_eq]
  have hAC_null₁ : pointSpectralMeasureOf ν₁ (A ∩ Cᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hnull₁
  have hAC_null₂ : pointSpectralMeasureOf ν₂ (A ∩ Cᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hnull₂
  rw [hdecomp₁, hAC_null₁, add_zero, hdecomp₂, hAC_null₂, add_zero]
  have hAC_count : (A ∩ C).Countable := hC_count.mono Set.inter_subset_right
  have : Countable ↥(A ∩ C) := hAC_count.to_subtype
  have hbi₁ : pointSpectralMeasureOf ν₁ (A ∩ C) =
      ∑' x : ↥(A ∩ C), pointSpectralMeasureOf ν₁ {(x : ℝ)} := by
    have heq : A ∩ C = ⋃ x : ↥(A ∩ C), {(x : ℝ)} := by
      ext y; simp
    conv_lhs => rw [heq]
    exact measure_iUnion (fun x y hxy ↦ Set.disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext h))
      fun x ↦ measurableSet_singleton (x : ℝ)
  have hbi₂ : pointSpectralMeasureOf ν₂ (A ∩ C) =
      ∑' x : ↥(A ∩ C), pointSpectralMeasureOf ν₂ {(x : ℝ)} := by
    have heq : A ∩ C = ⋃ x : ↥(A ∩ C), {(x : ℝ)} := by
      ext y; simp
    conv_lhs => rw [heq]
    exact measure_iUnion (fun x y hxy ↦ Set.disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext h))
      fun x ↦ measurableSet_singleton (x : ℝ)
  rw [hbi₁, hbi₂]
  exact tsum_congr fun x ↦ hsing (x : ℝ)

/-- The canonical **point spectral measure** `ν_τ = ∑_{λ_m ≠ 0} δ_{λ_m}` of the `L^2(μ)` integral
operator `I_τ` for a metric triple with `dist ∈ L^2(μ ⊗ μ)`. -/
def pointSpectralMeasure (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    Measure ℝ :=
  pointSpectralMeasureOf
    (τ.exists_hilbertBasis_integralOperator hL2).choose_spec.choose_spec.choose

/-- For any orthonormal eigenbasis `(b, ν)` of `I_τ`, `τ.pointSpectralMeasure hL2` equals
`Measure.sum fun m ↦ if ν m = 0 then 0 else Measure.dirac (ν m)`. -/
theorem pointSpectralMeasure_eq_sum_dirac (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    {s : Set (Lp ℝ 2 τ.measure)} (b : HilbertBasis s ℝ (Lp ℝ 2 τ.measure)) (ν : s → ℝ)
    (hb : ⇑b = ((↑) : s → Lp ℝ 2 τ.measure))
    (hev : ∀ m : s, τ.integralOperator hL2 (m : Lp ℝ 2 τ.measure) =
      ν m • (m : Lp ℝ 2 τ.measure))
    (hsum : Summable (fun m : s ↦ ν m ^ 2)) :
    τ.pointSpectralMeasure hL2 =
      Measure.sum fun m : s ↦ if ν m = 0 then 0 else Measure.dirac (ν m) := by
  have hspec := (τ.exists_hilbertBasis_integralOperator hL2).choose_spec.choose_spec.choose_spec
  exact (pointSpectralMeasureOf_eq_of_isEigenbasis τ hL2 _ b _ ν hspec.1 hb hspec.2.1 hev
    hspec.2.2 hsum).trans (pointSpectralMeasureOf_def ν)

/-- The restriction of `τ.pointSpectralMeasure hL2` to `ℝ \ {0}` is locally finite. -/
instance instIsLocallyFiniteMeasureComapPointSpectralMeasure (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    IsLocallyFiniteMeasure
      ((τ.pointSpectralMeasure hL2).comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)) := by
  have hspec := (τ.exists_hilbertBasis_integralOperator hL2).choose_spec.choose_spec.choose_spec
  exact isLocallyFiniteMeasure_comap_pointSpectralMeasureOf _ hspec.2.2

private lemma integral_eq_integral_of_restrict_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} {U : Set α}
    (hrest : μ₁.restrict U = μ₂.restrict U) {f : α → ℝ} (hsupp : Function.support f ⊆ U) :
    ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  have hcompl : ∀ x, x ∉ U → f x = 0 := fun x hx ↦ by
    by_contra hx0
    exact hx (hsupp hx0)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ₁) hcompl,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ₂) hcompl]
  change ∫ x, f x ∂(μ₁.restrict U) = ∫ x, f x ∂(μ₂.restrict U)
  rw [hrest]

/-- Evaluating the integral of a compactly supported continuous function `f : C_c(ℝ, ℝ)` vanishing
on `[-δ, δ]` against `τ.pointSpectralMeasure hL2` reduces to a finite sum over `{m | δ ≤ |ν m|}`. -/
theorem integral_pointSpectralMeasure_of_zero_notMem_tsupport (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    {s : Set (Lp ℝ 2 τ.measure)} (b : HilbertBasis s ℝ (Lp ℝ 2 τ.measure)) (ν : s → ℝ)
    (hb : ⇑b = ((↑) : s → Lp ℝ 2 τ.measure))
    (hev : ∀ m : s, τ.integralOperator hL2 (m : Lp ℝ 2 τ.measure) =
      ν m • (m : Lp ℝ 2 τ.measure))
    (hsum : Summable (fun m : s ↦ ν m ^ 2))
    {f : C_c(ℝ, ℝ)} {δ : ℝ} (hδ : 0 < δ) (hf_vanish : ∀ x : ℝ, |x| ≤ δ → f x = 0) :
    ∫ x, f x ∂(τ.pointSpectralMeasure hL2) =
      ∑ m ∈ (finite_setOf_le_abs_eigenvalues ν hsum hδ).toFinset, f (ν m) := by
  classical
  let U : Set ℝ := {x : ℝ | δ < |x|}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_abs
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hsupp_U : Function.support f ⊆ U := by
    intro x hx
    by_contra hxU
    simp only [U, Set.mem_ofPred_eq, not_lt] at hxU
    exact hx (hf_vanish x hxU)
  let F : Finset s := (finite_setOf_le_abs_eigenvalues ν hsum hδ).toFinset
  have hrestrict : (τ.pointSpectralMeasure hL2).restrict U =
      (∑ m ∈ F, Measure.dirac (ν m)).restrict U := by
    rw [τ.pointSpectralMeasure_eq_sum_dirac hL2 b ν hb hev hsum]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      Measure.sum_apply _ (hA.inter hU_meas), FunLike.coe_sum, Finset.sum_apply]
    have htsum :
        (∑' m : s, (if ν m = 0 then (0 : Measure ℝ) else Measure.dirac (ν m)) (A ∩ U)) =
        ∑ m ∈ F, (if ν m = 0 then (0 : Measure ℝ) else Measure.dirac (ν m)) (A ∩ U) := by
      refine tsum_eq_sum fun m hm ↦ ?_
      have hm_lt : |ν m| < δ := by
        by_contra hle
        push Not at hle
        exact hm ((finite_setOf_le_abs_eigenvalues ν hsum hδ).mem_toFinset.mpr hle)
      split_ifs with h0
      · simp
      · rw [Measure.dirac_apply' _ (hA.inter hU_meas), Set.indicator_of_notMem]
        rintro ⟨_, hxU⟩
        have hxU' : δ < |ν m| := hxU
        linarith
    rw [htsum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : δ ≤ |ν m| := (finite_setOf_le_abs_eigenvalues ν hsum hδ).mem_toFinset.mp hm
    have hm_ne : ν m ≠ 0 := abs_pos.mp (hδ.trans_le hm_le)
    rw [ite_eq_right hm_ne]
  rw [integral_eq_integral_of_restrict_eq hrestrict hsupp_U,
    integral_finsetSum_measure fun m _ ↦ f.integrable]
  dsimp only [F]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact integral_dirac' f (ν m) f.continuous.stronglyMeasurable

end PaperLib.MeasureTheory.MetricTriple
