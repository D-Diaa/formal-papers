module

public import PaperLib.Statistics.SurveySampling.FinitePopulationMoments
public import PaperLib.Statistics.SurveySampling.CentralLimit
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Multivariate Finite-Population SRSWOR Central Limit Theorems and WLLN

Convergence-in-probability continuous-mapping algebra, weak laws of large numbers (WLLN) for
simple random sampling without replacement (SRSWOR) subset means and empirical covariances,
general-variance univariate and multivariate SRSWOR central limit theorems (including degenerate
limits), and two-arm completely randomized experiment (CRE) multivariate central limit theorems
under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory Matrix Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace
open scoped Matrix.Norms.Elementwise

namespace ProbabilityTheory

private lemma tendsto_sum_finset {ι α E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {l : Filter ι} {f : α → ι → E} {b : α → E} (s : Finset α)
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (b a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 (∑ a ∈ s, b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma finPopMean_sum {U J : Type*} [Fintype U] [Fintype J] (a : J → ℝ)
    (Y : U → (J → ℝ)) :
    finPopMean (fun i ↦ ∑ j : J, a j * Y i j) = ∑ j : J, a j * finPopVecMean Y j := by
  simp only [finPopMean_apply, finPopVecMean_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]; ring

private lemma subMean_sum {U J : Type*} [Fintype J] (S : Finset U) (a : J → ℝ)
    (Y : U → (J → ℝ)) :
    subMean S (fun i ↦ ∑ j : J, a j * Y i j) = ∑ j : J, a j * subVecMean S Y j := by
  simp only [subMean_apply, subVecMean_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]; ring

/-! ### 1. Convergence in Probability Algebra and SRSWOR Weak Laws -/

section TendstoInProb

/-- A constant random sequence converges in probability to its constant value. -/
theorem tendstoInProb_const {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] (μ : (k : ι) → Measure (Ω k)) (l : Filter ι) (c : E) :
    tendstoInProb μ (fun _ _ ↦ c) l c := tendstoInProb_iff.mpr fun ε hε ↦ by
  have h0 : ∀ k, (μ k).real {ω : Ω k | ε ≤ dist c c} = 0 := fun k ↦ by
    simp [not_le.mpr hε]
  simp_rw [h0]; exact tendsto_const_nhds

/-- A deterministic sequence converging to `c` converges in probability to `c`. -/
theorem tendstoInProb_of_tendsto {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] (μ : (k : ι) → Measure (Ω k)) {a : ι → E} {l : Filter ι} {c : E}
    (ha : Tendsto a l (𝓝 c)) :
    tendstoInProb μ (fun k _ ↦ a k) l c := tendstoInProb_iff.mpr fun ε hε ↦ by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp ha ε hε] with k hk using by simp [not_le.mpr hk]

/-- Convergence in probability is preserved under almost-everywhere equality. -/
theorem tendstoInProb.congr_ae {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] {μ : (k : ι) → Measure (Ω k)}
    {X Y : (k : ι) → Ω k → E} {l : Filter ι} {c : E}
    (hX : tendstoInProb μ X l c) (hXY : ∀ᶠ k in l, X k =ᵐ[μ k] Y k) :
    tendstoInProb μ Y l c := tendstoInProb_iff.mpr fun ε hε ↦
  (tendstoInProb_iff.mp hX ε hε).congr' <| by
    filter_upwards [hXY] with k hk
    refine measureReal_congr ?_
    filter_upwards [hk] with ω hω using by simp [hω]

/-- Continuous mapping theorem for convergence in probability to a constant. -/
theorem tendstoInProb.continuous_comp {ι E F : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X : (k : ι) → Ω k → E} {l : Filter ι} {c : E} {f : E → F}
    (hX : tendstoInProb μ X l c) (hf : ContinuousAt f c) :
    tendstoInProb μ (fun k ω ↦ f (X k ω)) l (f c) := tendstoInProb_iff.mpr fun ε hε ↦ by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendstoInProb_iff.mp hX δ hδ_pos)
  by_contra hlt; exact absurd (hδ (not_le.mp hlt)) (not_lt.mpr hω)

/-- Pairing of two sequences converging in probability converges in probability to the pair. -/
theorem tendstoInProb.prodMk {ι E F : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X : (k : ι) → Ω k → E} {Y : (k : ι) → Ω k → F} {l : Filter ι} {c : E} {d : F}
    (hX : tendstoInProb μ X l c) (hY : tendstoInProb μ Y l d) :
    tendstoInProb μ (fun k ω ↦ (X k ω, Y k ω)) l (c, d) := tendstoInProb_iff.mpr fun ε hε ↦
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦
    have hsub : {ω | ε ≤ dist (X k ω, Y k ω) (c, d)} ⊆
        {ω | ε ≤ dist (X k ω) c} ∪ {ω | ε ≤ dist (Y k ω) d} := fun ω hω ↦ by
      simpa [Prod.dist_eq, le_max_iff] using hω
    (measureReal_mono hsub).trans (measureReal_union_le _ _))
    (by simpa using (tendstoInProb_iff.mp hX ε hε).add (tendstoInProb_iff.mp hY ε hε))

/-- Addition preserves convergence in probability. -/
theorem tendstoInProb.add {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] [Add E] [ContinuousAdd E]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X Y : (k : ι) → Ω k → E} {l : Filter ι} {c d : E}
    (hX : tendstoInProb μ X l c) (hY : tendstoInProb μ Y l d) :
    tendstoInProb μ (fun k ω ↦ X k ω + Y k ω) l (c + d) :=
  (hX.prodMk hY).continuous_comp continuous_add.continuousAt

/-- Subtraction preserves convergence in probability. -/
theorem tendstoInProb.sub {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] [Sub E] [ContinuousSub E]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X Y : (k : ι) → Ω k → E} {l : Filter ι} {c d : E}
    (hX : tendstoInProb μ X l c) (hY : tendstoInProb μ Y l d) :
    tendstoInProb μ (fun k ω ↦ X k ω - Y k ω) l (c - d) :=
  (hX.prodMk hY).continuous_comp continuous_sub.continuousAt

/-- Multiplication preserves convergence in probability. -/
theorem tendstoInProb.mul {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] [Mul E] [ContinuousMul E]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X Y : (k : ι) → Ω k → E} {l : Filter ι} {c d : E}
    (hX : tendstoInProb μ X l c) (hY : tendstoInProb μ Y l d) :
    tendstoInProb μ (fun k ω ↦ X k ω * Y k ω) l (c * d) :=
  (hX.prodMk hY).continuous_comp continuous_mul.continuousAt

/-- Real division preserves convergence in probability when the denominator limit is nonzero. -/
theorem tendstoInProb.div {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X Y : (k : ι) → Ω k → ℝ} {l : Filter ι} {c d : ℝ}
    (hX : tendstoInProb μ X l c) (hY : tendstoInProb μ Y l d) (hd : d ≠ 0) :
    tendstoInProb μ (fun k ω ↦ X k ω / Y k ω) l (c / d) :=
  (hX.prodMk hY).continuous_comp (continuousAt_fst.div continuousAt_snd hd)

/-- Componentwise characterization of convergence in probability in a finite product space. -/
theorem tendstoInProb_pi_iff {ι J E : Type*} [Fintype J] {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] [PseudoMetricSpace E]
    {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X : (k : ι) → Ω k → (J → E)} {l : Filter ι} {c : J → E} :
    tendstoInProb μ X l c ↔ ∀ j : J, tendstoInProb μ (fun k ω ↦ X k ω j) l (c j) := by
  refine ⟨fun hX j ↦ hX.continuous_comp (continuous_apply j).continuousAt,
    fun hcomp ↦ tendstoInProb_iff.mpr fun ε hε ↦ ?_⟩
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    (by simpa using tendsto_sum_finset Finset.univ fun j _ ↦ tendstoInProb_iff.mp (hcomp j) ε hε)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_iUnion_fintype_le _)
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
  exact absurd ((dist_pi_lt_iff hε).mpr hnot) (not_lt.mpr hω)

/-- Entrywise characterization of convergence in probability for real matrices under the
elementwise supremum norm. -/
theorem tendstoInProb_matrix_iff {ι J K : Type*} [Fintype J] [Fintype K] {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {M : (k : ι) → Ω k → Matrix J K ℝ} {l : Filter ι} {A : Matrix J K ℝ} :
    tendstoInProb μ M l A ↔
      ∀ j : J, ∀ m : K, tendstoInProb μ (fun k ω ↦ M k ω j m) l (A j m) := by
  have hdist : ∀ (X Y : Matrix J K ℝ), dist X Y = dist (fun j m ↦ X j m) (fun j m ↦ Y j m) :=
    fun X Y ↦ by rw [dist_eq_norm, dist_eq_norm, Matrix.norm_def]; rfl
  have h1 : tendstoInProb μ M l A ↔
      tendstoInProb μ (fun k ω j m ↦ M k ω j m) l (fun j m ↦ A j m) := by
    simp_rw [tendstoInProb_iff, hdist]
  exact h1.trans <| (tendstoInProb_pi_iff (X := fun k ω j m ↦ M k ω j m)
    (c := fun j m ↦ A j m)).trans (forall_congr' fun _ ↦ tendstoInProb_pi_iff)

/-- Matrix inversion preserves convergence in probability at a positive-definite real matrix. -/
theorem tendstoInProb_inv_of_posDef {ι J : Type*} [Fintype J] [DecidableEq J] {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {M : (k : ι) → Ω k → Matrix J J ℝ} {l : Filter ι} {A : Matrix J J ℝ}
    (hA : A.PosDef) (hM : tendstoInProb μ M l A) :
    tendstoInProb μ (fun k ω ↦ (M k ω)⁻¹) l A⁻¹ :=
  hM.continuous_comp <| continuousAt_matrix_inv A <| by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.det_pos.ne'

/-- **Chebyshev criterion for convergence in probability**: if `∫ X k ∂μ k → c` and
`Var[X k; μ k] → 0`, then `X k →ₚ c`. -/
theorem tendstoInProb_of_variance_tendsto_zero {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : (k : ι) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {X : (k : ι) → Ω k → ℝ} {l : Filter ι} {c : ℝ}
    (hmem : ∀ k, MemLp (X k) 2 (μ k))
    (hmean : Tendsto (fun k ↦ ∫ ω, X k ω ∂(μ k)) l (𝓝 c))
    (hvar : Tendsto (fun k ↦ Var[X k; μ k]) l (𝓝 0)) :
    tendstoInProb μ X l c := tendstoInProb_iff.mpr fun ε hε ↦ by
  have hε2 : 0 < ε / 2 := half_pos hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hvar.div_const ((ε / 2) ^ 2))
  filter_upwards [Metric.tendsto_nhds.mp hmean (ε / 2) hε2] with k hk
  rw [Real.dist_eq] at hk
  have hsub : {ω | ε ≤ dist (X k ω) c} ⊆ {ω | ε / 2 ≤ |X k ω - ∫ ω, X k ω ∂(μ k)|} := by
    intro ω hω
    change ε ≤ |X k ω - c| at hω; change ε / 2 ≤ |X k ω - ∫ ω, X k ω ∂(μ k)|
    linarith [abs_sub_le (X k ω) (∫ ω, X k ω ∂(μ k)) c]
  refine (measureReal_mono hsub).trans ?_
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq (hmem k) hε2)

/-- **SRSWOR Weak Law of Large Numbers for subset means**. -/
theorem tendstoInProb_subMean_uniformSubsetMeasure {ι : Type*} {U : ι → Type*}
    [∀ k, Fintype (U k)] {n : ι → ℕ} {u : (k : ι) → U k → ℝ} {l : Filter ι} {μ_u : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN2 : ∀ᶠ k in l, 2 ≤ Fintype.card (U k))
    (hmean : Tendsto (fun k ↦ finPopMean (u k)) l (𝓝 μ_u))
    (hvar : Tendsto (fun k ↦ finPopVar (u k) / (n k : ℝ)) l (𝓝 0)) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean S (u k)) l μ_u := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  refine tendstoInProb_of_variance_tendsto_zero (fun _ ↦ MemLp.of_discrete)
    (hmean.congr fun k ↦ (integral_subMean_uniformSubsetMeasure (hn1 k) (hnN k) (u k)).symm) ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_ hvar
  filter_upwards [hN2] with k hk
  rw [variance_subMean_uniformSubsetMeasure hk (hn1 k) (hnN k) (u k)]
  exact mul_le_of_le_one_left (div_nonneg (finPopVar_nonneg _) (Nat.cast_nonneg _))
    (sub_le_self 1 (by positivity))

/-- **SRSWOR Weak Law for complement subset means**. -/
theorem tendstoInProb_subMean_compl_uniformSubsetMeasure {ι : Type*} {U : ι → Type*}
    [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ} {u : (k : ι) → U k → ℝ}
    {l : Filter ι} {μ_u : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN2 : ∀ᶠ k in l, 2 ≤ Fintype.card (U k))
    (hmean : Tendsto (fun k ↦ finPopMean (u k)) l (𝓝 μ_u))
    (hvar : Tendsto (fun k ↦ finPopVar (u k) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) l (𝓝 0)) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean Sᶜ (u k)) l μ_u := by
  have hm := tendstoInProb_subMean_uniformSubsetMeasure (U := U)
    (n := fun k ↦ Fintype.card (U k) - n k) (u := u)
    (fun k ↦ by have := hnN k; omega) (fun k ↦ Nat.sub_le _ _) hN2 hmean hvar
  rw [tendstoInProb_iff] at hm ⊢
  intro ε hε
  refine (hm ε hε).congr fun k ↦ ?_
  rw [← map_compl_uniformSubsetMeasure (hnN k).le,
    Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

private lemma finPopVar_le_two_mul_finPopMean_sq {U : Type*} [Fintype U]
    (hU : 2 ≤ Fintype.card U) (w : U → ℝ) :
    finPopVar w ≤ 2 * finPopMean (w * w) := by
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have hratio : (Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hN1_pos]
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have hvar_eq : finPopVar w =
      ((Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1)) *
        (finPopMean (w * w) - (finPopMean w) ^ 2) := by
    rw [finPopVar_apply, sq, ← finPopCov_eq_finPopMean_mul_sub hU w w]
    field_simp [hN_pos.ne', hN1_pos.ne']
  have hdiff_nn : 0 ≤ finPopMean (w * w) - (finPopMean w) ^ 2 :=
    nonneg_of_mul_nonneg_right (hvar_eq ▸ finPopVar_nonneg w) (div_pos hN_pos hN1_pos)
  rw [hvar_eq]
  exact mul_le_mul hratio (by nlinarith [sq_nonneg (finPopMean w)]) hdiff_nn (by norm_num)

private lemma tendsto_div_zero_of_bdd_of_atTop {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (B : ℝ)
    (ha0 : ∀ᶠ k in l, 0 ≤ a k) (haB : ∀ᶠ k in l, a k ≤ B) (hb : Tendsto b l atTop) :
    Tendsto (fun k ↦ a k / b k) l (𝓝 0) := by
  have hb_pos : ∀ᶠ k in l, 0 < b k := hb.eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := B)).div_atTop hb)
  · filter_upwards [ha0, hb_pos] with k hk0 hkb using div_nonneg hk0 hkb.le
  · filter_upwards [haB, hb_pos] with k hkB hkb using div_le_div_of_nonneg_right hkB hkb.le

/-- **SRSWOR Weak Law of Large Numbers for empirical subset covariance**. -/
theorem tendstoInProb_subCov_uniformSubsetMeasure {ι : Type*} {U : ι → Type*}
    [∀ k, Fintype (U k)] {n : ι → ℕ} {u v : (k : ι) → U k → ℝ} {l : Filter ι}
    {μ_u μ_v σ C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hu_mean : Tendsto (fun k ↦ finPopMean (u k)) l (𝓝 μ_u))
    (hv_mean : Tendsto (fun k ↦ finPopMean (v k)) l (𝓝 μ_v))
    (hcov : Tendsto (fun k ↦ finPopCov (u k) (v k)) l (𝓝 σ))
    (hu4 : ∀ k, finPopMean (fun i ↦ u k i ^ 4) ≤ C)
    (hv4 : ∀ k, finPopMean (fun i ↦ v k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subCov S (u k) (v k)) l σ := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  have hN2 : ∀ᶠ k in l, 2 ≤ Fintype.card (U k) := by
    filter_upwards [hN.eventually (eventually_ge_atTop (2 : ℝ))] with k hk using by
      exact_mod_cast hk
  have hvar_bd : ∀ (w : (k : ι) → U k → ℝ), (∀ k, finPopMean (fun i ↦ w k i ^ 4) ≤ C) →
      Tendsto (fun k ↦ finPopVar (w k) / (n k : ℝ)) l (𝓝 0) := fun w hw4 ↦
    tendsto_div_zero_of_bdd_of_atTop (2 * (1 + C)) (Eventually.of_forall fun _ ↦ finPopVar_nonneg _)
      (hN2.mono fun k hk ↦ (finPopVar_le_two_mul_finPopMean_sq hk (w k)).trans <| by
        have : Nonempty (U k) := Fintype.card_pos_iff.mp (by omega)
        have hle : finPopMean (w k * w k) ≤ 1 + finPopMean (fun i ↦ w k i ^ 4) := by
          rw [← finPopMean_const (U := U k) 1, ← finPopMean_add]
          simp only [finPopMean_apply, Pi.add_apply, Pi.mul_apply]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            nlinarith [sq_nonneg (w k i ^ 2 - 1)]) (inv_nonneg.mpr (Nat.cast_nonneg _))
        linarith [hw4 k]) hn_atTop
  have huv_var : Tendsto (fun k ↦ finPopVar (u k * v k) / (n k : ℝ)) l (𝓝 0) :=
    tendsto_div_zero_of_bdd_of_atTop (2 * C) (Eventually.of_forall fun _ ↦ finPopVar_nonneg _)
      (hN2.mono fun k hk ↦ (finPopVar_le_two_mul_finPopMean_sq hk (u k * v k)).trans <| by
        have hle : finPopMean ((u k * v k) * (u k * v k)) ≤
            (finPopMean (fun i ↦ u k i ^ 4) + finPopMean (fun i ↦ v k i ^ 4)) / 2 := by
          simp only [finPopMean_apply, Pi.mul_apply]
          have hsum : ∑ i : U k, u k i * v k i * (u k i * v k i) ≤
              (∑ i : U k, u k i ^ 4 + ∑ i : U k, v k i ^ 4) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (u k i ^ 2 - v k i ^ 2)]
          have hmul := mul_le_mul_of_nonneg_left hsum
            (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (U k))))
          linarith
        linarith [hu4 k, hv4 k]) hn_atTop
  have hratio : Tendsto (fun k ↦ ((Fintype.card (U k) : ℝ) - 1) / (Fintype.card (U k) : ℝ))
      l (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ (1 : ℝ) - 1 / (Fintype.card (U k) : ℝ)) l (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN)
      simpa using h
    refine h1.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk using by
      field_simp [hk.ne']
  have huv_mean : Tendsto (fun k ↦ finPopMean (u k * v k)) l (𝓝 (σ + μ_u * μ_v)) := by
    have hlim : Tendsto (fun k ↦
        (((Fintype.card (U k) : ℝ) - 1) / (Fintype.card (U k) : ℝ)) * finPopCov (u k) (v k) +
          finPopMean (u k) * finPopMean (v k)) l (𝓝 (σ + μ_u * μ_v)) := by
      simpa using (hratio.mul hcov).add (hu_mean.mul hv_mean)
    refine hlim.congr' ?_
    filter_upwards [hN2] with k hk using by
      linarith [finPopCov_eq_finPopMean_mul_sub hk (u k) (v k)]
  have hpu := tendstoInProb_subMean_uniformSubsetMeasure hn1 hnN hN2 hu_mean (hvar_bd u hu4)
  have hpv := tendstoInProb_subMean_uniformSubsetMeasure hn1 hnN hN2 hv_mean (hvar_bd v hv4)
  have hpuv := tendstoInProb_subMean_uniformSubsetMeasure hn1 hnN hN2 huv_mean huv_var
  refine (show tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean S (u k * v k) - subMean S (u k) * subMean S (v k)) l σ by
    simpa [add_sub_cancel_right] using hpuv.sub (hpu.mul hpv)).congr_ae
      (Eventually.of_forall fun k ↦ ?_)
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hS
  exact (subCov_eq_subMean_mul_sub (Finset.card_pos.mp (by rw [hS]; exact hn1 k)) (u k) (v k)).symm

/-- **SRSWOR Weak Law for empirical complement subset covariance**. -/
theorem tendstoInProb_subCov_compl_uniformSubsetMeasure {ι : Type*} {U : ι → Type*}
    [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ} {u v : (k : ι) → U k → ℝ}
    {l : Filter ι} {μ_u μ_v σ C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hu_mean : Tendsto (fun k ↦ finPopMean (u k)) l (𝓝 μ_u))
    (hv_mean : Tendsto (fun k ↦ finPopMean (v k)) l (𝓝 μ_v))
    (hcov : Tendsto (fun k ↦ finPopCov (u k) (v k)) l (𝓝 σ))
    (hu4 : ∀ k, finPopMean (fun i ↦ u k i ^ 4) ≤ C)
    (hv4 : ∀ k, finPopMean (fun i ↦ v k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subCov Sᶜ (u k) (v k)) l σ := by
  have hm := tendstoInProb_subCov_uniformSubsetMeasure (U := U)
    (n := fun k ↦ Fintype.card (U k) - n k) (u := u) (v := v)
    (fun k ↦ by have := hnN k; omega) (fun k ↦ Nat.sub_le _ _)
    hN hNn_atTop hu_mean hv_mean hcov hu4 hv4
  rw [tendstoInProb_iff] at hm ⊢
  intro ε hε
  refine (hm ε hε).congr fun k ↦ ?_
  rw [← map_compl_uniformSubsetMeasure (hnN k).le,
    Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

/-- **SRSWOR Weak Law for empirical subset cross-covariance matrices**. -/
theorem tendstoInProb_subVecCov_uniformSubsetMeasure {ι J K : Type*} [Fintype J] [Fintype K]
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {u : (k : ι) → U k → (J → ℝ)} {v : (k : ι) → U k → (K → ℝ)} {l : Filter ι}
    {μ_u : J → ℝ} {μ_v : K → ℝ} {S_lim : Matrix J K ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hu_mean : ∀ j, Tendsto (fun k ↦ finPopVecMean (u k) j) l (𝓝 (μ_u j)))
    (hv_mean : ∀ m, Tendsto (fun k ↦ finPopVecMean (v k) m) l (𝓝 (μ_v m)))
    (hcov : ∀ j m, Tendsto (fun k ↦ finPopVecCov (u k) (v k) j m) l (𝓝 (S_lim j m)))
    (hu4 : ∀ k j, finPopMean (fun i ↦ u k i j ^ 4) ≤ C)
    (hv4 : ∀ k m, finPopMean (fun i ↦ v k i m ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov S (u k) (v k)) l S_lim := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  rw [tendstoInProb_matrix_iff]
  simp only [finPopVecMean_apply, finPopVecCov_apply] at hu_mean hv_mean hcov
  exact fun j m ↦ by
    simpa only [subVecCov_apply] using tendstoInProb_subCov_uniformSubsetMeasure hn1 hnN hN hn_atTop
      (hu_mean j) (hv_mean m) (hcov j m) (fun k ↦ hu4 k j) (fun k ↦ hv4 k m)

/-- **SRSWOR Weak Law for empirical complement subset cross-covariance matrices**. -/
theorem tendstoInProb_subVecCov_compl_uniformSubsetMeasure {ι J K : Type*} [Fintype J] [Fintype K]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {u : (k : ι) → U k → (J → ℝ)} {v : (k : ι) → U k → (K → ℝ)} {l : Filter ι}
    {μ_u : J → ℝ} {μ_v : K → ℝ} {S_lim : Matrix J K ℝ} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hu_mean : ∀ j, Tendsto (fun k ↦ finPopVecMean (u k) j) l (𝓝 (μ_u j)))
    (hv_mean : ∀ m, Tendsto (fun k ↦ finPopVecMean (v k) m) l (𝓝 (μ_v m)))
    (hcov : ∀ j m, Tendsto (fun k ↦ finPopVecCov (u k) (v k) j m) l (𝓝 (S_lim j m)))
    (hu4 : ∀ k j, finPopMean (fun i ↦ u k i j ^ 4) ≤ C)
    (hv4 : ∀ k m, finPopMean (fun i ↦ v k i m ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov Sᶜ (u k) (v k)) l S_lim := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  rw [tendstoInProb_matrix_iff]
  simp only [finPopVecMean_apply, finPopVecCov_apply] at hu_mean hv_mean hcov
  exact fun j m ↦ by
    simpa only [subVecCov_apply] using tendstoInProb_subCov_compl_uniformSubsetMeasure hnN hN
      hNn_atTop (hu_mean j) (hv_mean m) (hcov j m) (fun k ↦ hu4 k j) (fun k ↦ hv4 k m)

end TendstoInProb

/-! ### 2. General-Variance Univariate, Multivariate, and Two-Arm CRE SRSWOR CLTs -/

section MultivariateSRSWORCLT

/-- Fourth-moment boundedness implies a centered maximum-deviation sequence `M k` with
`M k / √(N k) → 0`. -/
theorem tendsto_max_centered_sq_div_card_of_fourth_moment_bdd {ι : Type*} {U : ι → Type*}
    [∀ k, Fintype (U k)] {u : (k : ι) → U k → ℝ} {l : Filter ι} {C : ℝ}
    (hU : ∀ k, 1 ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hu4 : ∀ k, finPopMean (fun i ↦ u k i ^ 4) ≤ C) :
    ∃ M : ι → ℝ, (∀ k (i : U k), |u k i - finPopMean (u k)| ≤ M k) ∧
      Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0) := by
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  let M : ι → ℝ := fun k ↦ (16 * C' * (Fintype.card (U k) : ℝ)) ^ ((1 : ℝ) / 4)
  refine ⟨M, fun k i ↦ ?_, ?_⟩
  · have hN_pos : (0 : ℝ) < (Fintype.card (U k) : ℝ) := Nat.cast_pos.mpr (hU k)
    have hN1 : (1 : ℝ) ≤ (Fintype.card (U k) : ℝ) := by exact_mod_cast hU k
    have h4C' : finPopMean (fun j ↦ u k j ^ 4) ≤ C' := (hu4 k).trans (le_max_left C 0)
    have hsum4 : ∑ j : U k, u k j ^ 4 ≤ C' * (Fintype.card (U k) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left h4C' hN_pos.le
      simp only [finPopMean_apply] at h
      rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at h; linarith
    have hui4 : u k i ^ 4 ≤ C' * (Fintype.card (U k) : ℝ) :=
      (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hsum4
    have hcs1 : (∑ j : U k, u k j) ^ 2 ≤ (Fintype.card (U k) : ℝ) * ∑ j : U k, u k j ^ 2 := by
      simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := u k)
    have hcs2 : (∑ j : U k, u k j ^ 2) ^ 2 ≤
        (Fintype.card (U k) : ℝ) * ∑ j : U k, (u k j ^ 2) ^ 2 := by
      simpa [Finset.card_univ] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ u k j ^ 2)
    have hmean4 : (finPopMean (u k)) ^ 4 ≤ C' := by
      have h1 : (∑ j : U k, u k j) ^ 4 ≤
          (Fintype.card (U k) : ℝ) ^ 3 * ∑ j : U k, u k j ^ 4 := by
        have hpow : ∑ j : U k, (u k j ^ 2) ^ 2 = ∑ j : U k, u k j ^ 4 :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        calc (∑ j : U k, u k j) ^ 4 = ((∑ j : U k, u k j) ^ 2) ^ 2 := by ring
          _ ≤ ((Fintype.card (U k) : ℝ) * ∑ j : U k, u k j ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = (Fintype.card (U k) : ℝ) ^ 2 * (∑ j : U k, u k j ^ 2) ^ 2 := by ring
          _ ≤ (Fintype.card (U k) : ℝ) ^ 2 *
                ((Fintype.card (U k) : ℝ) * ∑ j : U k, (u k j ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
          _ = (Fintype.card (U k) : ℝ) ^ 3 * ∑ j : U k, u k j ^ 4 := by rw [hpow]; ring
      simp only [finPopMean_apply] at h4C' ⊢
      calc ((Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, u k j) ^ 4
          = ((Fintype.card (U k) : ℝ) ^ 4)⁻¹ * (∑ j : U k, u k j) ^ 4 := by ring
        _ ≤ ((Fintype.card (U k) : ℝ) ^ 4)⁻¹ *
              ((Fintype.card (U k) : ℝ) ^ 3 * ∑ j : U k, u k j ^ 4) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, u k j ^ 4 := by field_simp [hN_pos.ne']
        _ ≤ C' := h4C'
    have hdiff4 : |u k i - finPopMean (u k)| ^ 4 ≤ 16 * C' * (Fintype.card (U k) : ℝ) := by
      have h4eq : |u k i - finPopMean (u k)| ^ 4 = (u k i - finPopMean (u k)) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      rw [h4eq]
      have h8 : (u k i - finPopMean (u k)) ^ 4 ≤ 8 * (u k i ^ 4 + finPopMean (u k) ^ 4) := by
        nlinarith [sq_nonneg (u k i + finPopMean (u k)),
          sq_nonneg (u k i ^ 2 - finPopMean (u k) ^ 2),
          sq_nonneg ((u k i - finPopMean (u k)) ^ 2 - 2 * (u k i ^ 2 + finPopMean (u k) ^ 2))]
      linarith [le_mul_of_one_le_right hC'_nn hN1]
    rw [show |u k i - finPopMean (u k)| = (|u k i - finPopMean (u k)| ^ 4) ^ ((1 : ℝ) / 4) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) hdiff4 (by norm_num)
  · have hlim : Tendsto (fun k ↦ (16 * C') ^ ((1 : ℝ) / 4) *
        (Fintype.card (U k) : ℝ) ^ (-((1 : ℝ) / 4))) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hN)
    refine hlim.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) hk.le, Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hk]
    norm_num

/-- **General-variance univariate SRSWOR Central Limit Theorem**: under `1 ≤ n k < N k`,
`n k / N k → e ∈ (0, 1)`, `finPopVar (u k) → σSq ≥ 0` (including the degenerate case
`σSq = 0`), and max-deviation `M k / √(N k) → 0`, the scaled centered sample mean converges in
distribution to `gaussianReal 0 ⟨((1 - e) / e) * σSq, _⟩`. -/
theorem tendstoInDistribution_sqrt_card_subMean_uniformSubsetMeasure {ι : Type*}
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ} {u : (k : ι) → U k → ℝ}
    {M : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {e σSq : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (he0 : 0 < e) (he1 : e < 1)
    (he : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e))
    (hσ : 0 ≤ σSq) (hvar : Tendsto (fun k ↦ finPopVar (u k)) l (𝓝 σSq))
    (hM : ∀ k (i : U k), |u k i - finPopMean (u k)| ≤ M k)
    (hM_tendsto : Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0)) :
    @TendstoInDistribution ι ℝ ℝ (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) * (subMean S (u k) - finPopMean (u k)))
      l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (gaussianReal 0 ⟨((1 - e) / e) * σSq, mul_nonneg (div_nonneg (by linarith) he0.le) hσ⟩)
      (instIsProbabilityMeasureGaussianReal _ _) := by
  let μ : (k : ι) → Measure (Finset (U k)) := fun k ↦ uniformSubsetMeasure (U k) (n k)
  let _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have hU2 : ∀ k, 2 ≤ Fintype.card (U k) := fun k ↦ by have := hn1 k; have := hnN k; omega
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hzero : (⟨((1 - e) / e) * 0, mul_nonneg (div_nonneg (by linarith) he0.le) le_rfl⟩ : ℝ≥0) =
        0 := by ext; simp
    rw [hzero]
    have hmean : Tendsto (fun k ↦ ∫ S, Real.sqrt (Fintype.card (U k) : ℝ) *
        (subMean S (u k) - finPopMean (u k)) ∂(μ k)) l (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ Eq.symm <| by
        rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
          integral_subMean_uniformSubsetMeasure (hn1 k) (hnN k).le (u k), integral_const,
          probReal_univ, one_smul, sub_self, mul_zero]
    have hvar0 : Tendsto (fun k ↦ Var[fun S ↦ Real.sqrt (Fintype.card (U k) : ℝ) *
        (subMean S (u k) - finPopMean (u k)); μ k]) l (𝓝 0) := by
      have hlim : Tendsto (fun k ↦
          ((1 - (n k : ℝ) / (Fintype.card (U k) : ℝ)) /
            ((n k : ℝ) / (Fintype.card (U k) : ℝ))) * finPopVar (u k)) l (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub he).div he he0.ne').mul hvar
      refine hlim.congr fun k ↦ ?_
      rw [variance_const_mul, variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
        variance_subMean_uniformSubsetMeasure (hU2 k) (hn1 k) (hnN k).le (u k),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1 k; omega)
      have hN_ne : (Fintype.card (U k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hU2 k; omega)
      field_simp [hn_ne, hN_ne]
    have hconst : TendstoInDistribution (fun _ _ ↦ (0 : ℝ)) l (id : ℝ → ℝ) μ (gaussianReal 0 0) :=
      ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, by
        have heq : ∀ k, (⟨(μ k).map (fun _ ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) =
            ⟨(gaussianReal 0 0).map id, inferInstance⟩ := fun k ↦
          ProbabilityMeasure.toMeasure_injective
            (by simp [Measure.map_const, gaussianReal_zero_var])
        simp_rw [heq]; exact tendsto_const_nhds⟩
    exact tendstoInDistribution_of_tendsto_measure_dist_ge (P' := gaussianReal 0 0) hconst
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (tendstoInProb_iff.mp
        (tendstoInProb_of_variance_tendsto_zero (fun _ ↦ MemLp.of_discrete) hmean hvar0))
  · let v_lim : ℝ := ((1 - e) / e) * σSq
    have hv_pos : 0 < v_lim := mul_pos (div_pos (by linarith) he0) hσ_pos
    let c : ℝ := Real.sqrt v_lim
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hv_pos
    let f : (k : ι) → U k → ℝ := fun k i ↦
      (Real.sqrt (Fintype.card (U k) : ℝ) / ((n k : ℝ) * c)) * (u k i - finPopMean (u k))
    let M' : ι → ℝ := fun k ↦
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * c⁻¹ * (M k / Real.sqrt (Fintype.card (U k) : ℝ))
    have hsum_zero : ∀ k, ∑ i : U k, f k i = 0 := fun k ↦ by
      dsimp only [f]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, finPopMean_apply]
      field_simp [Nat.cast_ne_zero.mpr (by have := hU2 k; omega : Fintype.card (U k) ≠ 0)]; ring
    have hM' : ∀ k (i : U k), |f k i| ≤ M' k := fun k i ↦ by
      dsimp only [f, M']; rw [abs_mul, abs_of_nonneg (by positivity)]
      have hN_pos : (0 : ℝ) < (Fintype.card (U k) : ℝ) := Nat.cast_pos.mpr (by have := hU2 k; omega)
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn1 k)
      have hcoef : Real.sqrt (Fintype.card (U k) : ℝ) / ((n k : ℝ) * c) =
          ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * c⁻¹ *
            (1 / Real.sqrt (Fintype.card (U k) : ℝ)) := by
        field_simp [hn_pos.ne', hc_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
        nlinarith [Real.mul_self_sqrt hN_pos.le]
      rw [hcoef]
      calc ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * c⁻¹ *
            (1 / Real.sqrt (Fintype.card (U k) : ℝ)) * |u k i - finPopMean (u k)|
          ≤ ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * c⁻¹ *
            (1 / Real.sqrt (Fintype.card (U k) : ℝ)) * M k :=
            mul_le_mul_of_nonneg_left (hM k i) (by positivity)
        _ = ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * c⁻¹ *
            (M k / Real.sqrt (Fintype.card (U k) : ℝ)) := by ring
    have hM'_tendsto : Tendsto M' l (𝓝 0) := by
      have hinv : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ) / (n k : ℝ)) l (𝓝 e⁻¹) := by
        simpa [inv_div] using he.inv₀ he0.ne'
      simpa using (hinv.mul_const c⁻¹).mul hM_tendsto
    have hvar_one : Tendsto
        (fun k ↦ Var[fun S : Finset (U k) ↦ ∑ i ∈ S, f k i; μ k]) l (𝓝 1) := by
      have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub he).div he he0.ne').mul
        (hvar.div_const v_lim)
      have hv1 : ((1 - e) / e) * (σSq / v_lim) = 1 := by
        dsimp only [v_lim]; field_simp [he0.ne', hσ_pos.ne', (sub_pos.mpr he1).ne']
      rw [hv1] at hlim
      refine hlim.congr fun k ↦ ?_
      rw [variance_sum_uniformSubsetMeasure (hU2 k) (hn1 k) (hnN k).le (f k),
        show (Fintype.card (U k) : ℝ)⁻¹ * ∑ j : U k, f k j = 0 by rw [hsum_zero k, mul_zero]]
      simp only [sub_zero, f, mul_pow, ← Finset.mul_sum, finPopVar_apply, finPopCov_apply,
        Pi.div_apply]
      rw [show ∑ i : U k, (u k i - finPopMean (u k)) * (u k i - finPopMean (u k)) =
            ∑ i : U k, (u k i - finPopMean (u k)) ^ 2 from
          Finset.sum_congr rfl fun _ _ ↦ (sq _).symm,
        div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt hv_pos.le]
      have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1 k; omega)
      have hN_ne : (Fintype.card (U k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hU2 k; omega)
      have hN1_ne : (Fintype.card (U k) : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (Fintype.card (U k) : ℝ) := by exact_mod_cast hU2 k
        linarith
      field_simp [hn_ne, hN_ne, hN1_ne, hv_pos.ne']
    have hscaled := (tendstoInDistribution_sum_uniformSubsetMeasure_of_sum_eq_zero
      hn1 hnN hsum_zero hM' hM'_tendsto hvar_one).continuous_comp (continuous_const_mul c)
    have hmap_gauss : (gaussianReal 0 1).map (fun x : ℝ ↦ c * x) =
        gaussianReal 0 ⟨v_lim, hv_pos.le⟩ := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply Subtype.ext; change (c ^ 2 * (1 : ℝ)) = v_lim
        rw [mul_one, Real.sq_sqrt hv_pos.le]
    let _ : IsProbabilityMeasure (gaussianReal 0 ⟨v_lim, hv_pos.le⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, ?_⟩
    have htarget : (⟨(gaussianReal 0 1).map (fun x : ℝ ↦ c * x), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 ⟨v_lim, hv_pos.le⟩).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simpa using hmap_gauss)
    rw [← htarget]
    refine hscaled.tendsto.congr fun k ↦ ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.coe_mk]
    refine Measure.map_congr ?_
    filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hS
    have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1 k; omega)
    dsimp only [Function.comp_def, f]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul,
      subMean_apply, hS]
    field_simp [hn_ne, hc_pos.ne']

/-- **Multivariate SRSWOR Central Limit Theorem**: under `1 ≤ n k < N k`,
`n k / N k → e ∈ (0, 1)`, entrywise convergence `finPopVecVar (u k) → S_lim` (`S_lim.PosSemidef`),
and coordinatewise max-deviation bounds `M j k / √(N k) → 0`, the scaled centered sample mean
vector converges in distribution to `multivariateGaussian 0 (((1 - e) / e) • S_lim)`. -/
theorem tendstoInDistribution_srswor_multivariateGaussian {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ} {u : (k : ι) → U k → (J → ℝ)}
    {l : Filter ι} [l.IsCountablyGenerated] {e : ℝ} {S_lim : Matrix J J ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (he0 : 0 < e) (he1 : e < 1)
    (he : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e))
    (hS : S_lim.PosSemidef)
    (hvar : ∀ j m, Tendsto (fun k ↦ finPopVecVar (u k) j m) l (𝓝 (S_lim j m)))
    (hM : ∀ j : J, ∃ M : ι → ℝ,
      (∀ k (i : U k), |u k i j - finPopVecMean (u k) j| ≤ M k) ∧
        Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0)) :
    @TendstoInDistribution ι (EuclideanSpace ℝ J) (EuclideanSpace ℝ J)
      (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) •
        WithLp.toLp 2 (subVecMean S (u k) - finPopVecMean (u k)))
      l (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (multivariateGaussian 0 (((1 - e) / e) • S_lim)) inferInstance := by
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have hscale_nn : 0 ≤ (1 - e) / e := div_nonneg (by linarith) he0.le
  have hS_psd : (((1 - e) / e) • S_lim).PosSemidef := hS.smul hscale_nn
  have hZ : HasLaw (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J)
      (multivariateGaussian 0 (((1 - e) / e) • S_lim))
      (multivariateGaussian 0 (((1 - e) / e) • S_lim)) := ⟨aemeasurable_id, Measure.map_id⟩
  rw [tendstoInDistribution_multivariateGaussian_iff hS_psd
    (fun _ ↦ Measurable.of_discrete.aemeasurable) hZ]
  intro t
  choose M hM_bound hM_lim using hM
  let w : (k : ι) → U k → ℝ := fun k i ↦ ∑ j : J, t.ofLp j * u k i j
  have hinner_eq : ∀ k S,
      ⟪Real.sqrt (Fintype.card (U k) : ℝ) •
          WithLp.toLp 2 (subVecMean S (u k) - finPopVecMean (u k)), t⟫ =
        Real.sqrt (Fintype.card (U k) : ℝ) * (subMean S (w k) - finPopMean (w k)) := fun k S ↦ by
    rw [inner_smul_left, conj_trivial, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, WithLp.ofLp_toLp]
    simp only [Pi.sub_apply, w, subMean_sum, finPopMean_sum, ← Finset.sum_sub_distrib, mul_sub]
  have hvar_w : ∀ k, finPopVar (w k) = t.ofLp ⬝ᵥ (finPopVecVar (u k) *ᵥ t.ofLp) := fun k ↦ by
    simp only [finPopVar_apply, finPopCov_apply, dotProduct, Matrix.mulVec,
      finPopVecVar_apply, finPopVecCov_apply, w, finPopMean_sum]
    have hdiff : ∀ i : U k, (∑ j : J, t.ofLp j * u k i j) -
        ∑ j : J, t.ofLp j * finPopVecMean (u k) j =
        ∑ j : J, t.ofLp j * (u k i j - finPopVecMean (u k) j) := fun i ↦ by
      simp only [← Finset.sum_sub_distrib, mul_sub]
    simp_rw [hdiff, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : U k, ∑ j : J, ∑ m : J, ((Fintype.card (U k) : ℝ) - 1)⁻¹ *
            (t.ofLp j * (u k i j - finPopVecMean (u k) j) *
              (t.ofLp m * (u k i m - finPopVecMean (u k) m)))
        = ∑ j : J, ∑ m : J, ∑ i : U k, ((Fintype.card (U k) : ℝ) - 1)⁻¹ *
            (t.ofLp j * (u k i j - finPopVecMean (u k) j) *
              (t.ofLp m * (u k i m - finPopVecMean (u k) m))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul, finPopVecMean_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvar_lim : Tendsto (fun k ↦ finPopVar (w k)) l (𝓝 (t.ofLp ⬝ᵥ (S_lim *ᵥ t.ofLp))) := by
    simp only [hvar_w, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine tendsto_sum_finset Finset.univ fun j _ ↦ tendsto_sum_finset Finset.univ fun m _ ↦ ?_
    simpa [mul_assoc] using (tendsto_const_nhds.mul ((hvar j m).mul_const (t.ofLp m)))
  have hMw : ∀ k (i : U k), |w k i - finPopMean (w k)| ≤ ∑ j : J, |t.ofLp j| * M j k :=
    fun k i ↦ by
      rw [show w k i - finPopMean (w k) = ∑ j : J, t.ofLp j * (u k i j - finPopVecMean (u k) j) by
        simp only [w, finPopMean_sum, ← Finset.sum_sub_distrib, mul_sub]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM_bound j k i) (abs_nonneg _)
  have hMw_lim : Tendsto
      (fun k ↦ (∑ j : J, |t.ofLp j| * M j k) / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0) := by
    refine (show Tendsto (fun k ↦
        ∑ j : J, |t.ofLp j| * (M j k / Real.sqrt (Fintype.card (U k) : ℝ))) l (𝓝 0) by
      simpa using tendsto_sum_finset Finset.univ fun j _ ↦
        tendsto_const_nhds.mul (hM_lim j)).congr fun k ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have huni := tendstoInDistribution_sqrt_card_subMean_uniformSubsetMeasure
    hn1 hnN he0 he1 he (hS.dotProduct_mulVec_nonneg t.ofLp) hvar_lim hMw hMw_lim
  have hgauss_eq :
      gaussianReal 0 ⟨((1 - e) / e) * (star t.ofLp ⬝ᵥ (S_lim *ᵥ t.ofLp)),
          mul_nonneg hscale_nn (hS.dotProduct_mulVec_nonneg t.ofLp)⟩ =
        gaussianReal ⟪(0 : EuclideanSpace ℝ J), t⟫
          ⟨t.ofLp ⬝ᵥ ((((1 - e) / e) • S_lim) *ᵥ t.ofLp),
            hS_psd.dotProduct_mulVec_nonneg t.ofLp⟩ := by
    congr 1; · simp
    · apply Subtype.ext; simp [Matrix.smul_mulVec, dotProduct_smul]
  rcases huni with ⟨_, _, huni_t⟩
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, ?_⟩
  refine (huni_t.congr fun k ↦ ProbabilityMeasure.toMeasure_injective <| by
    simp only [ProbabilityMeasure.coe_mk]
    exact congrArg (Measure.map · (uniformSubsetMeasure (U k) (n k)))
      (funext fun S ↦ (hinner_eq k S).symm)).trans <|
      le_of_eq <| congrArg 𝓝 <| ProbabilityMeasure.toMeasure_injective
        (by simp only [ProbabilityMeasure.coe_mk, Measure.map_id]; exact hgauss_eq)

/-- Algebraic equivalence between the Neyman/Li–Ding finite-population covariance formula and the
scaled contrast covariance formula for two-arm completely randomized experiments. -/
theorem twoArm_cre_cov_eq {J K : Type*} [Fintype J] {e₀ e₁ : ℝ}
    (hsum : e₀ + e₁ = 1) (he₀ : e₀ ≠ 0) (he₁ : e₁ ≠ 0)
    (Γ₀ Γ₁ : Matrix K J ℝ) (S₀₀ S₁₁ S₁₀ : Matrix J J ℝ) :
    e₁⁻¹ • (Γ₁ * S₁₁ * Γ₁ᵀ) + e₀⁻¹ • (Γ₀ * S₀₀ * Γ₀ᵀ) -
        (Γ₁ * S₁₁ * Γ₁ᵀ + Γ₁ * S₁₀ * Γ₀ᵀ + Γ₀ * S₁₀ᵀ * Γ₁ᵀ + Γ₀ * S₀₀ * Γ₀ᵀ) =
      (e₀ * e₁)⁻¹ •
        (e₀ ^ 2 • (Γ₁ * S₁₁ * Γ₁ᵀ) - (e₀ * e₁) • (Γ₁ * S₁₀ * Γ₀ᵀ + Γ₀ * S₁₀ᵀ * Γ₁ᵀ) +
          e₁ ^ 2 • (Γ₀ * S₀₀ * Γ₀ᵀ)) := by
  have he0_eq : e₀ = 1 - e₁ := by linarith
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he0_eq] at he₀ ⊢; field_simp [he₀, he₁]; ring

private lemma finPopVecVar_linear_combo {U J K : Type*} [Fintype U] [Fintype J]
    (Γ₁ Γ₀ : Matrix K J ℝ) (r : ℝ) (Y₁ Y₀ : U → (J → ℝ)) :
    finPopVecVar (fun i ↦ Γ₁ *ᵥ Y₁ i - r • (Γ₀ *ᵥ Y₀ i)) =
      Γ₁ * finPopVecVar Y₁ * Γ₁ᵀ -
        r • (Γ₁ * finPopVecCov Y₁ Y₀ * Γ₀ᵀ + Γ₀ * (finPopVecCov Y₁ Y₀)ᵀ * Γ₁ᵀ) +
        r ^ 2 • (Γ₀ * finPopVecVar Y₀ * Γ₀ᵀ) := by
  ext a b
  let p : Matrix K J ℝ → (U → (J → ℝ)) → K → U → ℝ :=
    fun A X c i ↦ ∑ j : J, A c j * (X i j - finPopVecMean X j)
  have hdiff : ∀ (c : K) (i : U),
      (Γ₁ *ᵥ Y₁ i - r • (Γ₀ *ᵥ Y₀ i)) c -
          finPopMean (fun i' ↦ (Γ₁ *ᵥ Y₁ i' - r • (Γ₀ *ᵥ Y₀ i')) c) =
        p Γ₁ Y₁ c i - r * p Γ₀ Y₀ c i := fun c i ↦ by
    change (Γ₁ *ᵥ Y₁ i - r • (Γ₀ *ᵥ Y₀ i)) c -
      finPopMean ((fun i' ↦ ∑ j : J, Γ₁ c j * Y₁ i' j) -
        r • (fun i' ↦ ∑ j : J, Γ₀ c j * Y₀ i' j)) = _
    rw [finPopMean_sub, finPopMean_smul, finPopMean_sum, finPopMean_sum]
    simp only [p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib]; ring
  have hbilin : ∀ (A B : Matrix K J ℝ) (X Z : U → (J → ℝ)),
      ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, p A X a i * p B Z b i =
        (A * finPopVecCov X Z * Bᵀ) a b := fun A B X Z ↦ by
    simp only [p, Matrix.mul_apply, Matrix.transpose_apply, finPopVecCov_apply, finPopCov_apply,
      finPopVecMean_apply]
    calc ((Fintype.card U : ℝ) - 1)⁻¹ *
          ∑ i : U, (∑ j : J, A a j * (X i j - finPopMean (fun i' ↦ X i' j))) *
            (∑ m : J, B b m * (Z i m - finPopMean (fun i' ↦ Z i' m)))
        = ∑ i : U, ∑ m : J, ∑ j : J, ((Fintype.card U : ℝ) - 1)⁻¹ *
            (A a j * (X i j - finPopMean (fun i' ↦ X i' j)) *
              (B b m * (Z i m - finPopMean (fun i' ↦ Z i' m)))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ m : J, ∑ j : J, ∑ i : U, ((Fintype.card U : ℝ) - 1)⁻¹ *
            (A a j * (X i j - finPopMean (fun i' ↦ X i' j)) *
              (B b m * (Z i m - finPopMean (fun i' ↦ Z i' m)))) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr : (finPopVecCov Y₁ Y₀)ᵀ = finPopVecCov Y₀ Y₁ := by
    ext j m; simp only [Matrix.transpose_apply, finPopVecCov_apply]; exact finPopCov_symm _ _
  simp only [finPopVecVar_apply, finPopVecCov_apply, finPopCov_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [finPopVecVar_def Y₁, finPopVecVar_def Y₀, htr, ← hbilin Γ₁ Γ₁ Y₁ Y₁, ← hbilin Γ₁ Γ₀ Y₁ Y₀,
    ← hbilin Γ₀ Γ₁ Y₀ Y₁, ← hbilin Γ₀ Γ₀ Y₀ Y₀]
  simp_rw [hdiff]
  have hexp : ∑ i : U, (p Γ₁ Y₁ a i - r * p Γ₀ Y₀ a i) * (p Γ₁ Y₁ b i - r * p Γ₀ Y₀ b i) =
      (∑ i : U, p Γ₁ Y₁ a i * p Γ₁ Y₁ b i) -
        r * ((∑ i : U, p Γ₁ Y₁ a i * p Γ₀ Y₀ b i) + (∑ i : U, p Γ₀ Y₀ a i * p Γ₁ Y₁ b i)) +
        r ^ 2 * (∑ i : U, p Γ₀ Y₀ a i * p Γ₀ Y₀ b i) := by
    calc _ = ∑ i : U, (p Γ₁ Y₁ a i * p Γ₁ Y₁ b i -
          r * (p Γ₁ Y₁ a i * p Γ₀ Y₀ b i + p Γ₀ Y₀ a i * p Γ₁ Y₁ b i) +
          r ^ 2 * (p Γ₀ Y₀ a i * p Γ₀ Y₀ b i)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp]; ring

/-- **Two-arm Completely Randomized Experiment (CRE) Multivariate CLT**: for potential outcomes
`Y₀, Y₁ : (k : ι) → U k → (J → ℝ)` and contrast matrices `Γ₀, Γ₁ : Matrix K J ℝ`, under
`1 ≤ n k < N k`, `n k / N k → e₁ ∈ (0, 1)` (`e₀ = 1 - e₁`), converging population
covariances `S₀₀, S₁₁, S₁₀`, and coordinatewise max-deviation bounds `M / √(N k) → 0`,
the scaled treatment-control contrast converges in distribution to `multivariateGaussian 0 V`. -/
theorem tendstoInDistribution_twoArm_cre_multivariateGaussian {ι J K : Type*}
    [Fintype J] [Fintype K] [DecidableEq K]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {Y₀ Y₁ : (k : ι) → U k → (J → ℝ)} {Γ₀ Γ₁ : Matrix K J ℝ}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {e₁ : ℝ} {S₀₀ S₁₁ S₁₀ : Matrix J J ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS₀₀ : ∀ j m, Tendsto (fun k ↦ finPopVecVar (Y₀ k) j m) l (𝓝 (S₀₀ j m)))
    (hS₁₁ : ∀ j m, Tendsto (fun k ↦ finPopVecVar (Y₁ k) j m) l (𝓝 (S₁₁ j m)))
    (hS₁₀ : ∀ j m, Tendsto (fun k ↦ finPopVecCov (Y₁ k) (Y₀ k) j m) l (𝓝 (S₁₀ j m)))
    (hM₀ : ∀ j : J, ∃ M : ι → ℝ,
      (∀ k (i : U k), |Y₀ k i j - finPopVecMean (Y₀ k) j| ≤ M k) ∧
        Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0))
    (hM₁ : ∀ j : J, ∃ M : ι → ℝ,
      (∀ k (i : U k), |Y₁ k i j - finPopVecMean (Y₁ k) j| ≤ M k) ∧
        Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0)) :
    let e₀ : ℝ := 1 - e₁
    let V : Matrix K K ℝ :=
      e₁⁻¹ • (Γ₁ * S₁₁ * Γ₁ᵀ) + e₀⁻¹ • (Γ₀ * S₀₀ * Γ₀ᵀ) -
        (Γ₁ * S₁₁ * Γ₁ᵀ + Γ₁ * S₁₀ * Γ₀ᵀ + Γ₀ * S₁₀ᵀ * Γ₁ᵀ + Γ₀ * S₀₀ * Γ₀ᵀ)
    @TendstoInDistribution ι (EuclideanSpace ℝ K) (EuclideanSpace ℝ K)
      (fun k ↦ Finset (U k)) _ _ _ _ _
      (fun k S ↦ Real.sqrt (Fintype.card (U k) : ℝ) •
        WithLp.toLp 2 (Γ₁ *ᵥ (subVecMean S (Y₁ k) - finPopVecMean (Y₁ k)) +
          Γ₀ *ᵥ (subVecMean Sᶜ (Y₀ k) - finPopVecMean (Y₀ k))))
      l (id : EuclideanSpace ℝ K → EuclideanSpace ℝ K)
      (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
      (multivariateGaussian 0 V) inferInstance := by
  intro e₀ V
  let _ : ∀ k, IsProbabilityMeasure (uniformSubsetMeasure (U k) (n k)) :=
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have he₀_pos : 0 < e₀ := sub_pos.mpr he₁1
  let r : ι → ℝ := fun k ↦ (n k : ℝ) / ((Fintype.card (U k) : ℝ) - (n k : ℝ))
  let W : (k : ι) → U k → (K → ℝ) := fun k i ↦ Γ₁ *ᵥ Y₁ k i - r k • (Γ₀ *ᵥ Y₀ k i)
  have hr_lim : Tendsto r l (𝓝 (e₁ / e₀)) := by
    refine (he₁.div ((tendsto_const_nhds (x := (1 : ℝ))).sub he₁) he₀_pos.ne').congr fun k ↦ ?_
    have hN_ne : (Fintype.card (U k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := hn1 k; have := hnN k; omega)
    have hNn_ne : (Fintype.card (U k) : ℝ) - (n k : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_lt.mpr (hnN k)).ne'
    dsimp only [r, Pi.div_apply]; field_simp [hN_ne, hNn_ne]
  let S_W : Matrix K K ℝ :=
    Γ₁ * S₁₁ * Γ₁ᵀ - (e₁ / e₀) • (Γ₁ * S₁₀ * Γ₀ᵀ + Γ₀ * S₁₀ᵀ * Γ₁ᵀ) +
      (e₁ / e₀) ^ 2 • (Γ₀ * S₀₀ * Γ₀ᵀ)
  have hV_eq : ((1 - e₁) / e₁) • S_W = V := by
    ext a b; simp only [S_W, V, e₀, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul]; field_simp [he₁0.ne', he₀_pos.ne']; ring
  have hmat_lim : ∀ (A B : Matrix K J ℝ) (S_seq : ι → Matrix J J ℝ) (S_l : Matrix J J ℝ),
      (∀ j m, Tendsto (fun k ↦ S_seq k j m) l (𝓝 (S_l j m))) →
      ∀ a b, Tendsto (fun k ↦ (A * S_seq k * Bᵀ) a b) l (𝓝 ((A * S_l * Bᵀ) a b)) :=
    fun A B S_seq S_l hS a b ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact tendsto_sum_finset Finset.univ fun m _ ↦ tendsto_sum_finset Finset.univ fun j _ ↦
        (tendsto_const_nhds.mul (hS j m)).mul tendsto_const_nhds
  have hSW_lim : ∀ a b, Tendsto (fun k ↦ finPopVecVar (W k) a b) l (𝓝 (S_W a b)) := fun a b ↦ by
    have h1 := hmat_lim Γ₁ Γ₁ (fun k ↦ finPopVecVar (Y₁ k)) S₁₁ hS₁₁ a b
    have h2 := hmat_lim Γ₁ Γ₀ (fun k ↦ finPopVecCov (Y₁ k) (Y₀ k)) S₁₀ hS₁₀ a b
    have h3 := hmat_lim Γ₀ Γ₁ (fun k ↦ (finPopVecCov (Y₁ k) (Y₀ k))ᵀ) S₁₀ᵀ
      (fun j m ↦ hS₁₀ m j) a b
    have h4 := hmat_lim Γ₀ Γ₀ (fun k ↦ finPopVecVar (Y₀ k)) S₀₀ hS₀₀ a b
    refine ((h1.sub (hr_lim.mul (h2.add h3))).add ((hr_lim.pow 2).mul h4)).congr fun k ↦ ?_
    rw [finPopVecVar_linear_combo Γ₁ Γ₀ (r k) (Y₁ k) (Y₀ k)]
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSW_psd : S_W.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      ext a b
      simpa [Matrix.conjTranspose_apply] using tendsto_nhds_unique (hSW_lim b a)
        ((hSW_lim a b).congr fun _ ↦ by
          rw [finPopVecVar_apply, finPopVecVar_apply, finPopVecCov_apply, finPopVecCov_apply,
            finPopCov_symm]), fun x ↦ ?_⟩
    have hq : Tendsto (fun k ↦ star x ⬝ᵥ (finPopVecVar (W k) *ᵥ x)) l
        (𝓝 (star x ⬝ᵥ (S_W *ᵥ x))) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine tendsto_sum_finset Finset.univ fun a _ ↦ tendsto_sum_finset Finset.univ fun b _ ↦ ?_
      simpa [mul_assoc] using (tendsto_const_nhds.mul ((hSW_lim a b).mul_const (x b)))
    exact ge_of_tendsto' hq fun k ↦
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (finPopVecVar_posSemidef (W k))).2 x
  choose M₀ hM₀_bd hM₀_lim using hM₀; choose M₁ hM₁_bd hM₁_lim using hM₁
  have hMW : ∀ c : K, ∃ M : ι → ℝ,
      (∀ k (i : U k), |W k i c - finPopVecMean (W k) c| ≤ M k) ∧
        Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (U k) : ℝ)) l (𝓝 0) := fun c ↦ by
    let M : ι → ℝ := fun k ↦
      (∑ j : J, |Γ₁ c j| * M₁ j k) + |r k| * (∑ j : J, |Γ₀ c j| * M₀ j k)
    refine ⟨M, fun k i ↦ ?_, ?_⟩
    · have hdiff : W k i c - finPopVecMean (W k) c =
          (∑ j : J, Γ₁ c j * (Y₁ k i j - finPopVecMean (Y₁ k) j)) -
            r k * (∑ j : J, Γ₀ c j * (Y₀ k i j - finPopVecMean (Y₀ k) j)) := by
        rw [finPopVecMean_apply]
        change (Γ₁ *ᵥ Y₁ k i - r k • (Γ₀ *ᵥ Y₀ k i)) c -
          finPopMean ((fun i' ↦ ∑ j : J, Γ₁ c j * Y₁ k i' j) -
            r k • (fun i' ↦ ∑ j : J, Γ₀ c j * Y₀ k i' j)) = _
        rw [finPopMean_sub, finPopMean_smul, finPopMean_sum, finPopMean_sum]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sub,
          Finset.sum_sub_distrib]; ring
      rw [hdiff]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₁_bd j k i) (abs_nonneg _))
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₀_bd j k i) (abs_nonneg _)))
          (abs_nonneg _)
    · have h1 : Tendsto (fun k ↦
          ∑ j : J, |Γ₁ c j| * (M₁ j k / Real.sqrt (Fintype.card (U k) : ℝ))) l (𝓝 0) := by
        simpa using tendsto_sum_finset Finset.univ fun j _ ↦ tendsto_const_nhds.mul (hM₁_lim j)
      have h0 : Tendsto (fun k ↦
          ∑ j : J, |Γ₀ c j| * (M₀ j k / Real.sqrt (Fintype.card (U k) : ℝ))) l (𝓝 0) := by
        simpa using tendsto_sum_finset Finset.univ fun j _ ↦ tendsto_const_nhds.mul (hM₀_lim j)
      refine (show Tendsto (fun k ↦
          (∑ j : J, |Γ₁ c j| * (M₁ j k / Real.sqrt (Fintype.card (U k) : ℝ))) +
            |r k| * (∑ j : J, |Γ₀ c j| * (M₀ j k / Real.sqrt (Fintype.card (U k) : ℝ))))
          l (𝓝 0) by simpa using h1.add (hr_lim.abs.mul h0)).congr fun k ↦ ?_
      dsimp only [M]; rw [add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hclt := tendstoInDistribution_srswor_multivariateGaussian
    hn1 hnN he₁0 he₁1 he₁ hSW_psd hSW_lim hMW
  rw [hV_eq] at hclt
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id,
    hclt.tendsto.congr fun k ↦ ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.coe_mk]
      refine Measure.map_congr ?_
      filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hS
      congr 1; ext c
      simp only [Pi.sub_apply, Pi.add_apply, subVecMean_apply, finPopVecMean_apply,
        Matrix.mulVec, dotProduct, W, Pi.smul_apply, smul_eq_mul]
      change subMean S ((fun i ↦ ∑ j : J, Γ₁ c j * Y₁ k i j) -
          r k • (fun i ↦ ∑ j : J, Γ₀ c j * Y₀ k i j)) -
        finPopMean ((fun i ↦ ∑ j : J, Γ₁ c j * Y₁ k i j) -
          r k • (fun i ↦ ∑ j : J, Γ₀ c j * Y₀ k i j)) = _
      rw [subMean_sub, subMean_smul, finPopMean_sub, finPopMean_smul,
        subMean_sum, subMean_sum, finPopMean_sum, finPopMean_sum]
      have hcompl : ∀ j : J, subMean Sᶜ (fun i ↦ Y₀ k i j) - finPopMean (fun i ↦ Y₀ k i j) =
          -(r k) * (subMean S (fun i ↦ Y₀ k i j) - finPopMean (fun i ↦ Y₀ k i j)) := fun j ↦
        subMean_compl_sub_finPopMean hS (hn1 k) (hnN k) (fun i ↦ Y₀ k i j)
      simp only [hcompl, subVecMean_apply, finPopVecMean_apply, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j : J, Γ₀ c j * (-(r k) * subMean S (fun i ↦ Y₀ k i j)) =
          -(r k) * ∑ j : J, Γ₀ c j * subMean S (fun i ↦ Y₀ k i j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∑ j : J, Γ₀ c j * (-(r k) * finPopMean (fun i ↦ Y₀ k i j)) =
          -(r k) * ∑ j : J, Γ₀ c j * finPopMean (fun i ↦ Y₀ k i j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [h1, h2]; ring⟩

end MultivariateSRSWORCLT

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `tendstoInDistribution_srswor_multivariateGaussian` on
`U k = Fin (2 * (k + 2))`, `n k = k + 2`, and `J = Fin 2` with non-degenerate rank-1 covariance
limit `S_lim = Matrix.of ![![1, -1], ![-1, 1]]`. -/
theorem exists_srswor_multivariate_clt_witness :
    ∃ (u : (k : ℕ) → Fin (2 * (k + 2)) → (Fin 2 → ℝ)) (S_lim : Matrix (Fin 2) (Fin 2) ℝ)
      (hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (2 * (k + 2)))),
      S_lim ≠ 0 ∧ S_lim.PosSemidef ∧ (∀ k, finPopVecMean (u k) = 0) ∧
      (∀ j m, Tendsto (fun k ↦ finPopVecVar (u k) j m) atTop (𝓝 (S_lim j m))) ∧
      @TendstoInDistribution ℕ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (fun k ↦ Finset (Fin (2 * (k + 2)))) _ _ _ _ _
        (fun k S ↦ Real.sqrt (Fintype.card (Fin (2 * (k + 2))) : ℝ) •
          WithLp.toLp 2 (subVecMean S (u k) - finPopVecMean (u k)))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun k ↦ uniformSubsetMeasure (Fin (2 * (k + 2))) (k + 2))
        (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le)
        (multivariateGaussian 0 (((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) • S_lim)) inferInstance := by
  let sgn : (k : ℕ) → Fin (2 * (k + 2)) → ℝ := fun k i ↦ if (i : ℕ) < k + 2 then 1 else -1
  let u : (k : ℕ) → Fin (2 * (k + 2)) → (Fin 2 → ℝ) :=
    fun k i j ↦ if j = 0 then sgn k i else -sgn k i
  let S_lim : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  have hn1 : ∀ k : ℕ, 1 ≤ k + 2 := fun _ ↦ by omega
  have hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (2 * (k + 2))) := fun k ↦ by
    rw [Fintype.card_fin]; omega
  have hsgn_sum : ∀ k : ℕ, ∑ i : Fin (2 * (k + 2)), sgn k i = 0 := fun k ↦ by
    dsimp only [sgn]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m < k + 2 then (1 : ℝ) else -1) (2 * (k + 2)),
      Nat.two_mul, Finset.sum_range_add,
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hx) h,
      Finset.sum_congr rfl fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp [Finset.sum_const]
  have hsgn_sq : ∀ k (i : Fin (2 * (k + 2))), sgn k i * sgn k i = 1 := fun k i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hmean0 : ∀ k, finPopVecMean (u k) = 0 := fun k ↦ by
    ext j; fin_cases j <;> simp [u, Finset.sum_neg_distrib, hsgn_sum k]
  have hN_atTop : Tendsto (fun k : ℕ ↦ (Fintype.card (Fin (2 * (k + 2))) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  have he_lim : Tendsto (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) / (Fintype.card (Fin (2 * (k + 2))) : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ Eq.symm <| by
      rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [Nat.cast_ne_zero.mpr (by omega : k + 2 ≠ 0)]
  have hratio_lim : Tendsto (fun k : ℕ ↦ ((Fintype.card (Fin (2 * (k + 2))) : ℝ) - 1)⁻¹ *
      (Fintype.card (Fin (2 * (k + 2))) : ℝ)) atTop (𝓝 1) := by
    refine (show Tendsto (fun k : ℕ ↦ (1 - 1 / (Fintype.card (Fin (2 * (k + 2))) : ℝ))⁻¹)
        atTop (𝓝 1) by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN_atTop)).inv₀ (by norm_num)).congr
      fun k ↦ ?_
    have hN_ne : (Fintype.card (Fin (2 * (k + 2))) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [Fintype.card_fin]; omega)
    have hN1_ne : (Fintype.card (Fin (2 * (k + 2))) : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (Fintype.card (Fin (2 * (k + 2))) : ℝ) := by
        rw [Fintype.card_fin]; norm_cast; omega
      linarith
    field_simp [hN_ne, hN1_ne]
  have hvar_lim : ∀ j m, Tendsto (fun k ↦ finPopVecVar (u k) j m) atTop (𝓝 (S_lim j m)) := by
    intro j m
    have hfin0 : ∀ k (c : Fin 2), finPopMean (fun i ↦ u k i c) = 0 := fun k c ↦ by
      simpa [finPopVecMean_apply] using congr_fun (hmean0 k) c
    fin_cases j <;> fin_cases m
    · refine hratio_lim.congr fun k ↦ ?_
      rw [finPopVecVar_apply, finPopVecCov_apply, finPopCov_apply, hfin0]
      simp [u, hsgn_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · refine hratio_lim.neg.congr fun k ↦ ?_
      rw [finPopVecVar_apply, finPopVecCov_apply, finPopCov_apply, hfin0, hfin0]
      simp [u, mul_neg, hsgn_sq, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    · refine hratio_lim.neg.congr fun k ↦ ?_
      rw [finPopVecVar_apply, finPopVecCov_apply, finPopCov_apply, hfin0, hfin0]
      simp [u, neg_mul, hsgn_sq, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    · refine hratio_lim.congr fun k ↦ ?_
      rw [finPopVecVar_apply, finPopVecCov_apply, finPopCov_apply, hfin0]
      simp [u, neg_mul, mul_neg, neg_neg, hsgn_sq, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
  have hS_psd : S_lim.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [S_lim], fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S_lim,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1)]
  have hS_ne : S_lim ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [S_lim] at h00
  have hM : ∀ j : Fin 2, ∃ M : ℕ → ℝ,
      (∀ k (i : Fin (2 * (k + 2))), |u k i j - finPopVecMean (u k) j| ≤ M k) ∧
        Tendsto (fun k ↦ M k / Real.sqrt (Fintype.card (Fin (2 * (k + 2))) : ℝ))
          atTop (𝓝 0) := fun j ↦
    ⟨fun _ ↦ 1, fun k i ↦ by
      rw [hmean0 k, Pi.zero_apply, sub_zero]
      fin_cases j <;> (dsimp only [u, sgn]; split_ifs <;> norm_num),
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hN_atTop)⟩
  exact ⟨u, S_lim, hnN, hS_ne, hS_psd, hmean0, hvar_lim,
    tendstoInDistribution_srswor_multivariateGaussian
      hn1 hnN (by norm_num) (by norm_num) he_lim hS_psd hvar_lim hM⟩

end ProbabilityTheory
