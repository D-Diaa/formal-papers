module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.SkorokhodSpace.Convergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.SkorokhodSpace.TimeReversal
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Grid Step Approximation, Weak Convergence, and Quasi-Processes on $D([0, \infty), \mathbb{R})$

Dyadic step approximations on `SkorokhodSpace ℝ`, uniform-to-$J_1$ control and Borel measurability
on `SkorokhodSpace ℝ`, Billingsley double-approximation weak-convergence transfer, finite-grid
transfer via `stepApprox`, and the canonical i.i.d.-increment quasi-process for Lévy processes.

## Main declarations & source correspondence

Corresponds 1-to-1:

- **Uniform-to-$J_1$ & `supNormAt` (`\label{prop:skorokhod_sup_norm_j1_bridge}`)**:
  `skorokhodCostAt_refl_eq_supNormAt`, `mem_nhds_of_supNormAt_lt`, `tendsto_of_tendsto_supNormAt`,
  `tendsto_iff_tendsto_supNormAt_of_continuous`, `skorokhodCostAt_symm_lt`,
  `skorokhodCostAt_comp_lt`, `measurable_add_skorokhodSpace`, `measurable_neg_skorokhodSpace`,
  `measurable_sub_skorokhodSpace`, `measurable_supNormAt_sub`.
- **Dyadic step approximation (`\label{thm:skorokhod_step_approx}`)**: `stepApprox`,
  `stepApproxLinearMap`, `measurable_stepApprox`, `continuousAt_stepApprox_of_forall_continuousAt`,
  `exists_not_continuousAt_stepApprox`, `tendsto_stepApprox`.
- **Double-approximation weak convergence (`\label{thm:billingsley_double_approx}`)**:
  `MeasureTheory.tendstoInDistribution_of_approx`,
  `MeasureTheory.tendstoInDistribution_of_approx_limsup`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_levyProkhorovDist_approx`,
  `tendstoInDistribution_of_skorokhodCostAt_approx`, `tendstoInDistribution_of_uniform_approx`,
  `tendstoInDistribution_of_supNormAt_approx`.
- **Finite-grid transfer (`\label{thm:skorokhod_step_approx_weak_conv}`)**:
  `tendstoInDistribution_stepApprox_limit`, `tendstoInDistribution_of_stepApprox`,
  `tendstoInDistribution_of_stepApprox_j1`, `stepFinMap`, `continuous_stepFinMap`,
  `tendstoInDistribution_stepApprox_of_fidi`, `tendstoInDistribution_of_fidi_of_stepApprox`,
  `MeasureTheory.TendstoInDistribution.stepApprox_of_ae_continuousAt`.
- **Quasi-process & Lévy bridge (`\label{thm:levy_quasi_process}`)**: `quasiProcess`,
  `quasiProcessPath`, `quasiProcess_hasIndepIncrements`, `quasiProcess_map_sub_add_grid`,
  `quasiProcess_map_sub_grid`, `quasiProcess_identDistrib_sub_grid`, `levyPath`,
  `map_quasiProcessPath_eq_map_stepApprox`, `identDistrib_quasiProcessPath_stepApprox`,
  `tendstoInDistribution_quasiProcessPath`, `tendsto_map_quasiProcessPath`,
  `exists_quasiProcessPath_unitPoissonProcess`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity unitInterval

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 1. Uniform-to-$J_1$ Control, `supNormAt` Algebra, and Borel Measurability -/

section SupNormAndCostBridge

private lemma measurable_to_skorokhodSpace {α : Type*} [MeasurableSpace α]
    {f : α → SkorokhodSpace ℝ} (hf : ∀ t : ℝ≥0, Measurable fun a ↦ f a t) : Measurable f := by
  rw [measurable_iff_comap_le, show (instMeasurableSpace : MeasurableSpace (SkorokhodSpace ℝ)) =
    cylindricalMeasurableSpace from instMeasurableSpace_eq_cylindricalMeasurableSpace,
    cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hf t

lemma skorokhodCostAt_refl_eq_distSupAt {E : Type*} [PseudoMetricSpace E]
    (x y : SkorokhodSpace E) (T : ℝ≥0) :
    skorokhodCostAt x y T (OrderIso.refl ℝ≥0) = distSupAt x y (OrderIso.refl ℝ≥0) T := by
  have htd : timeDistortion (OrderIso.refl ℝ≥0) T = 0 :=
    le_antisymm (ciSup_le fun t ↦ by simp) (by simp [timeDistortion_def])
  rw [skorokhodCostAt_def, htd, max_eq_right (distSupAt_nonneg x y (OrderIso.refl ℝ≥0) T)]

lemma distSupAt_refl_eq_supNormAt {E : Type*} [SeminormedAddCommGroup E]
    (x y : SkorokhodSpace E) (T : ℝ≥0) :
    distSupAt x y (OrderIso.refl ℝ≥0) T = supNormAt T (x - y) := by
  simp only [distSupAt_def, supNormAt_def, OrderIso.refl_apply, sub_apply, dist_eq_norm]

@[simp] theorem skorokhodCostAt_refl_eq_supNormAt {E : Type*} [SeminormedAddCommGroup E]
    (x y : SkorokhodSpace E) (T : ℝ≥0) :
    skorokhodCostAt x y T (OrderIso.refl ℝ≥0) = supNormAt T (x - y) :=
  (skorokhodCostAt_refl_eq_distSupAt x y T).trans (distSupAt_refl_eq_supNormAt x y T)

lemma skorokhodCostAt_refl_le_of_forall {E : Type*} [PseudoMetricSpace E]
    {x y : SkorokhodSpace E} {T : ℝ≥0} {ε : ℝ} (h : ∀ t ≤ T, dist (x t) (y t) ≤ ε) :
    skorokhodCostAt x y T (OrderIso.refl ℝ≥0) ≤ ε := by
  rw [skorokhodCostAt_refl_eq_distSupAt]
  exact distSupAt_le fun t ht ↦ by simpa using h t ht

lemma skorokhodCostAt_refl_lt_of_forall {E : Type*} [PseudoMetricSpace E]
    {x y : SkorokhodSpace E} {T : ℝ≥0} {ε δ : ℝ} (hδε : δ < ε)
    (h : ∀ t ≤ T, dist (x t) (y t) ≤ δ) : skorokhodCostAt x y T (OrderIso.refl ℝ≥0) < ε :=
  (skorokhodCostAt_refl_le_of_forall h).trans_lt hδε

lemma mem_skorokhodEntourage_of_supNormAt_lt {E : Type*} [SeminormedAddCommGroup E]
    {x y : SkorokhodSpace E} {T : ℝ≥0} {ε : ℝ} (h : supNormAt T (x - y) < ε) :
    (x, y) ∈ skorokhodEntourage T ε :=
  ⟨OrderIso.refl ℝ≥0, by simpa only [skorokhodCostAt_refl_eq_supNormAt] using h⟩

/-- Every $J_1$-neighborhood of `x : SkorokhodSpace E` contains a `supNormAt`-ball
`{y | supNormAt T (x - y) < ε}`. -/
theorem mem_nhds_of_supNormAt_lt {E : Type*} [SeminormedAddCommGroup E]
    {x : SkorokhodSpace E} {U : Set (SkorokhodSpace E)} (hU : U ∈ 𝓝 x) :
    ∃ (T : ℝ≥0) (ε : ℝ), 0 < ε ∧ {y : SkorokhodSpace E | supNormAt T (x - y) < ε} ⊆ U := by
  obtain ⟨⟨T, ε⟩, hε, hsub⟩ := (nhds_hasBasis x).mem_iff.mp hU
  exact ⟨T, ε, hε, fun y hy ↦ hsub (mem_skorokhodEntourage_of_supNormAt_lt hy)⟩

/-- Convergence in `supNormAt T` for every horizon `T` implies $J_1$-convergence in
`SkorokhodSpace E`. -/
theorem tendsto_of_tendsto_supNormAt {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    {u : α → SkorokhodSpace E} {x : SkorokhodSpace E}
    (h : ∀ T : ℝ≥0, Tendsto (fun a ↦ supNormAt T (u a - x)) l (𝓝 0)) :
    Tendsto u l (𝓝 x) := by
  refine tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
  filter_upwards [(h T).eventually (gt_mem_nhds hε)] with a ha t ht
  rw [dist_eq_norm, ← sub_apply]
  exact (norm_le_supNormAt ht (u a - x)).trans_lt ha

/-- At a continuous path `x : SkorokhodSpace E`, $J_1$-convergence is equivalent to
`supNormAt T (u a - x) → 0` for every horizon `T`. -/
theorem tendsto_iff_tendsto_supNormAt_of_continuous {α E : Type*} [SeminormedAddCommGroup E]
    {l : Filter α} {u : α → SkorokhodSpace E} {x : SkorokhodSpace E} (hx : Continuous x) :
    Tendsto u l (𝓝 x) ↔ ∀ T : ℝ≥0, Tendsto (fun a ↦ supNormAt T (u a - x)) l (𝓝 0) := by
  refine ⟨fun hu T ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, tendsto_of_tendsto_supNormAt⟩
  filter_upwards [(tendsto_iff_forall_Iic_of_continuous hx).mp hu T (ε / 2) (half_pos hε)]
    with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNormAt_nonneg T (u a - x))]
  refine (supNormAt_le fun t ht ↦ ?_).trans_lt (half_lt_self hε)
  simpa [dist_eq_norm] using (ha t ht).le

private lemma supNormAt_neg {E : Type*} [SeminormedAddCommGroup E] (T : ℝ≥0)
    (x : SkorokhodSpace E) :
    supNormAt T (-x) = supNormAt T x := by simp [supNormAt_def]

lemma supNormAt_sub_comm {E : Type*} [SeminormedAddCommGroup E] (T : ℝ≥0)
    (x y : SkorokhodSpace E) : supNormAt T (x - y) = supNormAt T (y - x) := by
  rw [← supNormAt_neg, neg_sub]

private lemma supNormAt_add_le {E : Type*} [SeminormedAddCommGroup E] (T : ℝ≥0)
    (x y : SkorokhodSpace E) : supNormAt T (x + y) ≤ supNormAt T x + supNormAt T y :=
  supNormAt_le fun t ht ↦
    (norm_add_le (x t) (y t)).trans (add_le_add (norm_le_supNormAt ht x) (norm_le_supNormAt ht y))

private lemma supNormAt_sub_le {E : Type*} [SeminormedAddCommGroup E] (T : ℝ≥0)
    (x y z : SkorokhodSpace E) :
    supNormAt T (x - z) ≤ supNormAt T (x - y) + supNormAt T (y - z) := by
  simpa [sub_add_sub_cancel] using supNormAt_add_le T (x - y) (y - z)

private lemma supNormAt_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ≥0) (c : ℝ) (x : SkorokhodSpace E) : supNormAt T (c • x) = |c| * supNormAt T x := by
  refine le_antisymm (supNormAt_le fun t ht ↦ ?_) ?_
  · rw [smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_supNormAt ht x) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      refine supNormAt_le fun t ht ↦ ?_
      rw [le_div_iff₀' hpos, ← Real.norm_eq_abs, ← norm_smul]
      exact norm_le_supNormAt ht (c • x)

@[simp]
lemma supNormAt_const {E : Type*} [SeminormedAddCommGroup E] (T : ℝ≥0) (v : E) :
    supNormAt T (const v) = ‖v‖ :=
  le_antisymm (supNormAt_le fun _ _ ↦ le_rfl)
    (norm_le_supNormAt (zero_le : (0 : ℝ≥0) ≤ T) (const v))

lemma supNormAt_mono {E : Type*} [SeminormedAddCommGroup E] {T₁ T₂ : ℝ≥0}
    (hT : T₁ ≤ T₂) (x : SkorokhodSpace E) : supNormAt T₁ x ≤ supNormAt T₂ x :=
  supNormAt_le fun _ ht ↦ norm_le_supNormAt (ht.trans hT) x

/-- Symmetry bound for `skorokhodCostAt` with horizon margin `Real.toNNReal ε`. -/
theorem skorokhodCostAt_symm_lt {E : Type*} [PseudoMetricSpace E]
    {x y : SkorokhodSpace E} {T : ℝ≥0} {ε : ℝ} {γ : TimeChange} (hε : 0 < ε)
    (h : skorokhodCostAt x y (T + Real.toNNReal ε) γ < ε) : skorokhodCostAt y x T γ.symm < ε := by
  have htd : timeDistortion γ (T + Real.toNNReal ε) < ε := (le_max_left _ _).trans_lt h
  have hmem : ∀ {t : ℝ≥0}, t ∈ Iic T → γ.symm t ∈ Iic (T + Real.toNNReal ε) := fun {t} ht ↦ by
    rw [mem_Iic]; by_contra! hlt
    have h1 : (γ (T + Real.toNNReal ε) : ℝ) < (T : ℝ) :=
      NNReal.coe_lt_coe.mpr ((by simpa using γ.strictMono hlt :
        γ (T + Real.toNNReal ε) < t).trans_le ht)
    have h2 := (abs_coe_sub_le_timeDistortion γ (T := T + Real.toNNReal ε) le_rfl).trans_lt htd
    rw [NNReal.coe_add, Real.coe_toNNReal ε hε.le] at h2; linarith [(abs_lt.mp h2).1]
  refine (max_le (le_trans (ciSup_le fun t ↦ ?_) (le_max_left _ _))
    (le_trans (ciSup_le fun t ↦ ?_) (le_max_right _ _))).trans_lt h
  · simpa [abs_sub_comm] using abs_coe_sub_le_timeDistortion γ (hmem t.2)
  · simpa [dist_comm] using dist_le_distSupAt x y γ (hmem t.2)

/-- Triangle composition bound for `skorokhodCostAt` along `γ₂.trans γ₁`. -/
theorem skorokhodCostAt_comp_lt {E : Type*} [PseudoMetricSpace E]
    {x y z : SkorokhodSpace E} {T : ℝ≥0} {δ₁ δ₂ : ℝ} {γ₁ γ₂ : TimeChange} (hδ₂ : 0 ≤ δ₂)
    (h₁ : skorokhodCostAt x y (T + Real.toNNReal δ₂) γ₁ < δ₁)
    (h₂ : skorokhodCostAt y z T γ₂ < δ₂) : skorokhodCostAt x z T (γ₂.trans γ₁) < δ₁ + δ₂ := by
  have htd₂ : timeDistortion γ₂ T ≤ δ₂ := (le_max_left _ _).trans h₂.le
  have hmem : ∀ {t : ℝ≥0}, t ∈ Iic T → γ₂ t ∈ Iic (T + Real.toNNReal δ₂) := fun {t} ht ↦ by
    have h1 := (le_abs_self _).trans ((abs_coe_sub_le_timeDistortion γ₂ ht).trans htd₂)
    have h2 : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    rw [mem_Iic, ← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal δ₂ hδ₂]; linarith
  refine (max_le (ciSup_le fun t ↦ ?_) (ciSup_le fun t ↦ ?_)).trans_lt (add_lt_add h₁ h₂)
  · exact (abs_sub_le _ (γ₂ t.1 : ℝ) _).trans ((add_le_add
      (abs_coe_sub_le_timeDistortion γ₁ (hmem t.2)) (abs_coe_sub_le_timeDistortion γ₂ t.2)).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
  · exact (dist_triangle _ (y (γ₂ t.1)) _).trans ((add_le_add
      (dist_le_distSupAt x y γ₁ (hmem t.2)) (dist_le_distSupAt y z γ₂ t.2)).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))

@[fun_prop] theorem measurable_add_skorokhodSpace :
    Measurable (fun p : SkorokhodSpace ℝ × SkorokhodSpace ℝ ↦ p.1 + p.2) :=
  measurable_to_skorokhodSpace fun t ↦
    ((measurable_eval t).comp measurable_fst).add ((measurable_eval t).comp measurable_snd)

@[fun_prop] theorem measurable_neg_skorokhodSpace : Measurable (fun x : SkorokhodSpace ℝ ↦ -x) :=
  measurable_to_skorokhodSpace fun t ↦ (measurable_eval t).neg

@[fun_prop] theorem measurable_sub_skorokhodSpace :
    Measurable (fun p : SkorokhodSpace ℝ × SkorokhodSpace ℝ ↦ p.1 - p.2) :=
  measurable_to_skorokhodSpace fun t ↦
    ((measurable_eval t).comp measurable_fst).sub ((measurable_eval t).comp measurable_snd)

@[fun_prop] theorem measurable_supNormAt_sub (T : ℝ≥0) :
    Measurable (fun p : SkorokhodSpace ℝ × SkorokhodSpace ℝ ↦ supNormAt T (p.1 - p.2)) :=
  (measurable_supNormAt T).comp measurable_sub_skorokhodSpace

end SupNormAndCostBridge

end ProbabilityTheory.SkorokhodSpace

namespace MeasureTheory

open ProbabilityTheory.SkorokhodSpace

theorem AEMeasurable.supNormAt_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (T : ℝ≥0) :
    AEMeasurable (fun ω ↦ supNormAt T (X ω - Y ω)) P :=
  (measurable_supNormAt_sub T).comp_aemeasurable (hX.prodMk hY)

end MeasureTheory

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 2. Dyadic Step Approximation `stepApprox` on $D([0, \infty), \mathbb{R})$ -/

section StepApproxDef

/-- Dyadic step-function approximation on `SkorokhodSpace ℝ` at mesh $2^{-N}$, given by
$(\mathrm{stepApprox}_N(x))(t) = x(\lfloor 2^N t \rfloor / 2^N)$. -/
noncomputable def stepApprox (N : ℕ) (x : SkorokhodSpace ℝ) : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ x ((⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ N),
    isCadlag_floor_mul (fun k : ℕ ↦ x ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) (by positivity)⟩

lemma stepApprox_def (N : ℕ) (x : SkorokhodSpace ℝ) :
    stepApprox N x =
      ⟨fun t : ℝ≥0 ↦ x ((⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ N),
        isCadlag_floor_mul (fun k : ℕ ↦ x ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) (by positivity)⟩ := rfl

@[simp, grind =] lemma stepApprox_apply (N : ℕ) (x : SkorokhodSpace ℝ) (t : ℝ≥0) :
    stepApprox N x t = x ((⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ N) := rfl

lemma stepApprox_zero (N : ℕ) (x : SkorokhodSpace ℝ) : stepApprox N x 0 = x 0 := by simp

@[simp] lemma stepApprox_const (N : ℕ) (c : ℝ) : stepApprox N (const c) = const c := by ext t; simp

@[simp] lemma stepApprox_zero_path (N : ℕ) : stepApprox N (0 : SkorokhodSpace ℝ) = 0 :=
  stepApprox_const N 0

lemma stepApprox_grid (N k : ℕ) (x : SkorokhodSpace ℝ) :
    stepApprox N x ((k : ℝ≥0) / (2 : ℝ≥0) ^ N) = x ((k : ℝ≥0) / (2 : ℝ≥0) ^ N) := by
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [stepApprox_apply, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_div_cancel₀ _ h2, Nat.floor_natCast]

lemma stepApprox_add (N : ℕ) (x y : SkorokhodSpace ℝ) :
    stepApprox N (x + y) = stepApprox N x + stepApprox N y := by ext t; simp

lemma stepApprox_neg (N : ℕ) (x : SkorokhodSpace ℝ) : stepApprox N (-x) = -stepApprox N x := by
  ext t; simp

lemma stepApprox_sub (N : ℕ) (x y : SkorokhodSpace ℝ) :
    stepApprox N (x - y) = stepApprox N x - stepApprox N y := by ext t; simp

lemma stepApprox_smul (N : ℕ) (c : ℝ) (x : SkorokhodSpace ℝ) :
    stepApprox N (c • x) = c • stepApprox N x := by ext t; simp

/-- `stepApprox N` viewed as an $\mathbb{R}$-linear map on `SkorokhodSpace ℝ`. -/
noncomputable def stepApproxLinearMap (N : ℕ) : SkorokhodSpace ℝ →ₗ[ℝ] SkorokhodSpace ℝ where
  toFun := stepApprox N
  map_add' := stepApprox_add N
  map_smul' := stepApprox_smul N

@[simp] lemma stepApproxLinearMap_apply (N : ℕ) (x : SkorokhodSpace ℝ) :
    stepApproxLinearMap N x = stepApprox N x := rfl

@[simp] lemma stepApprox_idempotent (N : ℕ) (x : SkorokhodSpace ℝ) :
    stepApprox N (stepApprox N x) = stepApprox N x := by ext t; exact stepApprox_grid N _ x

/-- For every dyadic scale `N : ℕ`, `stepApprox N` is Borel measurable. -/
@[fun_prop] theorem measurable_stepApprox (N : ℕ) : Measurable (stepApprox N) :=
  measurable_to_skorokhodSpace fun t ↦
    measurable_eval ((⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ N)

theorem aemeasurable_stepApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → SkorokhodSpace ℝ} (N : ℕ) (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ stepApprox N (X ω)) P :=
  (measurable_stepApprox N).comp_aemeasurable hX

/-- `stepApprox N` is $J_1$-continuous at any path `x` that is continuous at all dyadic grid points
`k / 2^N` (`k : ℕ`). -/
theorem continuousAt_stepApprox_of_forall_continuousAt {N : ℕ} {x : SkorokhodSpace ℝ}
    (hx : ∀ k : ℕ, ContinuousAt x ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) : ContinuousAt (stepApprox N) x := by
  rw [ContinuousAt, tendsto_iff_forall_skorokhodCostAt]; intro T ε hε
  let K : ℕ := ⌊(2 : ℝ) ^ N * (T : ℝ)⌋₊
  have hev : ∀ᶠ y in 𝓝 x, ∀ k ∈ (Finset.range (K + 1) : Set ℕ),
      |y ((k : ℝ≥0) / (2 : ℝ≥0) ^ N) - x ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)| < ε / 2 :=
    (eventually_all_finite (Finset.range (K + 1)).finite_toSet).mpr fun k _ ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp
        (continuousAt_eval_of_continuousAt (hx k)).tendsto (ε / 2) (half_pos hε)
  filter_upwards [hev] with y hy
  refine ⟨OrderIso.refl ℝ≥0, skorokhodCostAt_refl_lt_of_forall (half_lt_self hε) fun t ht ↦ ?_⟩
  have hk_lt : ⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ ∈ (Finset.range (K + 1) : Set ℕ) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity))))
  simpa [Real.dist_eq, abs_sub_comm] using (hy _ hk_lt).le

end StepApproxDef

section PathwiseConvergence

private noncomputable def pwLinearNNReal (k : ℕ) (t s : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin (k + 1), (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
    (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc)) + max 0 (x - t (Fin.last (k + 1)))

private lemma fin_sum_succ_sub_castSucc' {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

private lemma monotone_pwLinearNNReal (k : ℕ) {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) : Monotone (pwLinearNNReal k t s) := fun _ _ hxy ↦
  add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl hxy)) _)
    (div_nonneg (sub_nonneg.mpr (hs.monotone (Fin.castSucc_le_succ j)))
      (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ j)))))
    (max_le_max le_rfl (sub_le_sub_right hxy _))

private lemma pwLinearNNReal_eq_on_Icc {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : t m.castSucc ≤ x) (hx_le : x ≤ t m.succ) :
    pwLinearNNReal k t s x = s m.castSucc +
      (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc) := by
  let val : ℝ :=
    s m.castSucc + (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc)
  let F : Fin (k + 2) → ℝ := fun i ↦ if i ≤ m.castSucc then s i else val
  have hterms : ∀ j : Fin (k + 1), (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
      (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc) = F j.succ - F j.castSucc := fun j ↦ by
    dsimp only [F]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · have hj_succ : j.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      simp only [hj_succ, (Fin.castSucc_le_succ j).trans hj_succ, ↓reduceIte,
        min_eq_left ((ht.monotone hj_succ).trans hx_ge),
        max_eq_right (ht.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
    · simp only [not_le.mpr j.castSucc_lt_succ, le_rfl, ↓reduceIte, min_eq_right hx_le,
        max_eq_right hx_ge, val]; ring
    · have hx_cs : x ≤ t j.castSucc := hx_le.trans (ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
      simp only [not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr hgt),
        not_le.mpr ((Fin.castSucc_lt_castSucc_iff.mpr hgt).trans j.castSucc_lt_succ), ↓reduceIte,
        min_eq_right (hx_cs.trans (ht.monotone (Fin.castSucc_le_succ j))),
        max_eq_left hx_cs, sub_self, mul_zero]
  rw [pwLinearNNReal, max_eq_left (sub_nonpos.mpr (hx_le.trans (ht.monotone (Fin.le_last m.succ)))),
    add_zero, Finset.sum_congr rfl fun j _ ↦ hterms j, fin_sum_succ_sub_castSucc' F]
  simp [F, hs0, not_le.mpr (Fin.castSucc_lt_last m), val]

private lemma pwLinearNNReal_eq_of_ge {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) {x : ℝ} (hx : t (Fin.last (k + 1)) ≤ x) :
    pwLinearNNReal k t s x = s (Fin.last (k + 1)) + (x - t (Fin.last (k + 1))) := by
  have hterms : ∀ j : Fin (k + 1), (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
      (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc) = s j.succ - s j.castSucc := fun j ↦ by
    simp [min_eq_left ((ht.monotone (Fin.le_last j.succ)).trans hx),
      max_eq_right (ht.monotone (Fin.castSucc_le_succ j)),
      div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
  rw [pwLinearNNReal, Finset.sum_congr rfl fun j _ ↦ hterms j, fin_sum_succ_sub_castSucc' s,
    hs0, sub_zero, max_eq_right (sub_nonneg.mpr hx)]

private lemma pwLinearNNReal_apply_node {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) (i : Fin (k + 2)) : pwLinearNNReal k t s (t i) = s i := by
  refine Fin.lastCases (by simpa using pwLinearNNReal_eq_of_ge ht hs0 (le_refl _)) (fun j ↦ ?_) i
  rw [pwLinearNNReal_eq_on_Icc ht hs0 j le_rfl (ht.monotone (Fin.castSucc_le_succ j)),
    sub_self, mul_zero, add_zero]

private lemma exists_mem_Ico_of_strictMono {k : ℕ} {t : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) {x : ℝ} (hx0 : 0 ≤ x) (hx_lt : x < t (Fin.last (k + 1))) :
    ∃ m : Fin (k + 1), t m.castSucc ≤ x ∧ x < t m.succ := by
  classical
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ x < t i
  have hS : S.Nonempty := ⟨Fin.last (k + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩⟩
  let i₀ : Fin (k + 2) := S.min' hS
  have hi₀_lt : x < t i₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hi₀_ne : i₀ ≠ 0 := fun h0 ↦ not_lt_of_ge hx0 (by simpa [h0, ht0] using hi₀_lt)
  obtain ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero hi₀_ne
  refine ⟨m, le_of_not_gt fun hlt ↦ absurd (S.min'_le m.castSucc
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      (not_le.mpr (hm ▸ Fin.castSucc_lt_succ : m.castSucc < i₀)), hm ▸ hi₀_lt⟩

private lemma pwLinearNNReal_maps_Ico {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) (hs0 : s 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : t m.castSucc ≤ x) (hx_lt : x < t m.succ) :
    s m.castSucc ≤ pwLinearNNReal k t s x ∧ pwLinearNNReal k t s x < s m.succ := by
  refine ⟨(pwLinearNNReal_apply_node ht hs0 m.castSucc).symm.trans_le
    (monotone_pwLinearNNReal k ht hs hx_ge), ?_⟩
  rw [pwLinearNNReal_eq_on_Icc ht hs0 m hx_ge hx_lt.le]
  have hden : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hx_lt (t m.castSucc))
    (div_pos (sub_pos.mpr (hs m.castSucc_lt_succ)) hden)
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

private lemma pwLinearNNReal_left_inv {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s)
    {x : ℝ} (hx0 : 0 ≤ x) : pwLinearNNReal k s t (pwLinearNNReal k t s x) = x := by
  by_cases hx_lt : x < t (Fin.last (k + 1))
  · rcases exists_mem_Ico_of_strictMono ht0 hx0 hx_lt with ⟨m, hm_ge, hm_lt⟩
    have hm_maps := pwLinearNNReal_maps_Ico ht hs hs0 m hm_ge hm_lt
    rw [pwLinearNNReal_eq_on_Icc hs ht0 m hm_maps.1 hm_maps.2.le,
      pwLinearNNReal_eq_on_Icc ht hs0 m hm_ge hm_lt.le]
    have ht_ne : t m.succ - t m.castSucc ≠ 0 := sub_ne_zero.mpr (ht m.castSucc_lt_succ).ne'
    have hs_ne : s m.succ - s m.castSucc ≠ 0 := sub_ne_zero.mpr (hs m.castSucc_lt_succ).ne'
    field_simp [ht_ne, hs_ne]; ring
  · rw [pwLinearNNReal_eq_of_ge ht hs0 (le_of_not_gt hx_lt),
      pwLinearNNReal_eq_of_ge hs ht0 (by linarith [le_of_not_gt hx_lt] : s (Fin.last (k + 1)) ≤ _)]
    ring

private lemma pwLinearNNReal_sub_self_abs_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) {ε : ℝ}
    (h_close : ∀ i : Fin (k + 2), |s i - t i| ≤ ε) {x : ℝ} (hx0 : 0 ≤ x) :
    |pwLinearNNReal k t s x - x| ≤ ε := by
  by_cases hx_lt : x < t (Fin.last (k + 1))
  · rcases exists_mem_Ico_of_strictMono ht0 hx0 hx_lt with ⟨m, hm_ge, hm_lt⟩
    rw [pwLinearNNReal_eq_on_Icc ht hs0 m hm_ge hm_lt.le]
    let α : ℝ := (x - t m.castSucc) / (t m.succ - t m.castSucc)
    have hden : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hm_ge) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hm_lt.le _)
    have hid : s m.castSucc +
        (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc) - x =
        (1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ) := by
      dsimp only [α]; have hne := hden.ne'; field_simp [hne]; ring
    rw [hid]
    calc |(1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ)|
      _ ≤ (1 - α) * |s m.castSucc - t m.castSucc| + α * |s m.succ - t m.succ| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
      _ ≤ (1 - α) * ε + α * ε := add_le_add
        (mul_le_mul_of_nonneg_left (h_close m.castSucc) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (h_close m.succ) hα0)
      _ = ε := by ring
  · rw [pwLinearNNReal_eq_of_ge ht hs0 (le_of_not_gt hx_lt)]
    simpa [sub_eq_add_neg, add_assoc] using h_close (Fin.last (k + 1))

private noncomputable def pwLinearTimeChange {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) : TimeChange :=
  let fwd : ℝ≥0 → ℝ≥0 := fun u ↦ Real.toNNReal (pwLinearNNReal k t s u)
  let bwd : ℝ≥0 → ℝ≥0 := fun v ↦ Real.toNNReal (pwLinearNNReal k s t v)
  have hfwd_nn : ∀ u : ℝ≥0, 0 ≤ pwLinearNNReal k t s u := fun u ↦
    (by simpa [ht0, hs0] using pwLinearNNReal_apply_node ht hs0 0 :
      pwLinearNNReal k t s 0 = 0) ▸ monotone_pwLinearNNReal k ht hs u.2
  have hbwd_nn : ∀ v : ℝ≥0, 0 ≤ pwLinearNNReal k s t v := fun v ↦
    (by simpa [hs0, ht0] using pwLinearNNReal_apply_node hs ht0 0 :
      pwLinearNNReal k s t 0 = 0) ▸ monotone_pwLinearNNReal k hs ht v.2
  have hinv1 : ∀ u : ℝ≥0, bwd (fwd u) = u := fun u ↦ NNReal.coe_injective (by
    change (Real.toNNReal (pwLinearNNReal k s t (Real.toNNReal (pwLinearNNReal k t s u))) : ℝ) = u
    rw [Real.coe_toNNReal _ (hbwd_nn _), Real.coe_toNNReal _ (hfwd_nn u)]
    exact pwLinearNNReal_left_inv ht0 ht hs0 hs u.2)
  have hinv2 : ∀ v : ℝ≥0, fwd (bwd v) = v := fun v ↦ NNReal.coe_injective (by
    change (Real.toNNReal (pwLinearNNReal k t s (Real.toNNReal (pwLinearNNReal k s t v))) : ℝ) = v
    rw [Real.coe_toNNReal _ (hfwd_nn _), Real.coe_toNNReal _ (hbwd_nn v)]
    exact pwLinearNNReal_left_inv hs0 hs ht0 ht v.2)
  { toFun := fwd, invFun := bwd, left_inv := hinv1, right_inv := hinv2
    map_rel_iff' := fun {u v} ↦
      ⟨fun h ↦ by
        have h1 := Real.toNNReal_mono (monotone_pwLinearNNReal k hs ht (NNReal.coe_le_coe.mpr h))
        simpa [bwd, hinv1 u, hinv1 v] using h1,
      fun h ↦ Real.toNNReal_mono (monotone_pwLinearNNReal k ht hs (NNReal.coe_le_coe.mpr h))⟩ }

private lemma pwLinearTimeChange_coe {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) (u : ℝ≥0) :
    (pwLinearTimeChange ht0 ht hs0 hs u : ℝ) = pwLinearNNReal k t s u := by
  dsimp only [pwLinearTimeChange]
  exact Real.coe_toNNReal _ ((by simpa [ht0, hs0] using pwLinearNNReal_apply_node ht hs0 0 :
    pwLinearNNReal k t s 0 = 0) ▸ monotone_pwLinearNNReal k ht hs u.2)

/-- Sharpness counterexample: for every dyadic scale `N : ℕ`, `stepApprox N` fails to be
$J_1$-continuous at the jump path $\mathbf{1}_{[1, \infty)}$. -/
theorem exists_not_continuousAt_stepApprox (N : ℕ) :
    ¬ ContinuousAt (stepApprox N)
      ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, isCadlag_indicator_Ici_one⟩ := by
  let x₀ : SkorokhodSpace ℝ :=
    ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, isCadlag_indicator_Ici_one⟩
  intro hc
  let δ : ℕ → ℝ≥0 := fun n ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 2)
  have h_cad : ∀ n : ℕ, IsCadlag (fun t : ℝ≥0 ↦ if 1 + δ n ≤ t then (1 : ℝ) else 0) := fun n ↦ by
    have hpos : (0 : ℝ≥0) < 1 + δ n := by positivity
    rw [show (fun t : ℝ≥0 ↦ if 1 + δ n ≤ t then (1 : ℝ) else 0) =
        (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then (1 : ℝ) else 0) ∘ (· / (1 + δ n)) from
      funext fun t ↦ by simp [one_le_div hpos]]
    exact isCadlag_comp_continuous_strictMono isCadlag_indicator_Ici_one
      (continuous_id.div_const _) (fun _ _ hst ↦ div_lt_div_of_pos_right hst hpos)
  let x : ℕ → SkorokhodSpace ℝ := fun n ↦ ⟨_, h_cad n⟩
  have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
    rw [tendsto_iff_forall_skorokhodCostAt]; intro T ε hε
    rcases exists_nat_one_div_lt hε with ⟨M, hM⟩
    filter_upwards [eventually_ge_atTop M] with n hn
    let s : Fin 3 → ℝ := ![0, 1, 2]
    let t : Fin 3 → ℝ := ![0, 1 + (δ n : ℝ), 2 + (δ n : ℝ)]
    have hs0 : s 0 = 0 := by simp [s]
    have ht0 : t 0 = 0 := by simp [t]
    have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      fin_cases j <;> simp [s]
    have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      fin_cases j <;> simp [t]
      linarith [NNReal.coe_nonneg (δ n)]
    let γ : TimeChange := pwLinearTimeChange ht0 ht_mono hs0 hs_mono
    have hγ_coe : ∀ u : ℝ≥0, (γ u : ℝ) = pwLinearNNReal 1 t s u :=
      pwLinearTimeChange_coe ht0 ht_mono hs0 hs_mono
    have hγ_at1 : γ (1 + δ n) = 1 := NNReal.coe_injective (by
      have h1 := pwLinearNNReal_apply_node ht_mono hs0 (1 : Fin 3)
      simp only [t, s, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [hγ_coe, NNReal.coe_add, NNReal.coe_one, h1])
    have htd : timeDistortion γ T ≤ (δ n : ℝ) := timeDistortion_le fun u _ ↦ by
      rw [hγ_coe]; exact pwLinearNNReal_sub_self_abs_le ht0 ht_mono hs0
        (fun i ↦ by fin_cases i <;> simp [t, s]) u.2
    have hds : distSupAt x₀ (x n) γ T ≤ 0 := distSupAt_le fun u _ ↦ by
      have hiff : 1 ≤ γ u ↔ 1 + δ n ≤ u := Iff.trans (by rw [hγ_at1]) γ.le_iff_le
      simp [x₀, x, hiff]
    have hδ_lt : (δ n : ℝ) < ε := by
      rw [show (δ n : ℝ) = 1 / ((n : ℝ) + 2) by push_cast [δ]; rfl]
      exact (one_div_le_one_div_of_le (by positivity)
        (by have : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)).trans_lt hM
    exact ⟨γ, (max_le htd (hds.trans (δ n).2)).trans_lt hδ_lt⟩
  have hstep_x0 : stepApprox N x₀ = x₀ := by
    ext t
    have hiff : (1 : ℝ≥0) ≤ (⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ N ↔ (1 : ℝ≥0) ≤ t := by
      rw [one_le_div (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ N), ← NNReal.coe_le_coe,
        NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
        show ((2 : ℝ) ^ N : ℝ) = ((2 ^ N : ℕ) : ℝ) by norm_cast, Nat.cast_le,
        Nat.le_floor_iff (by positivity)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      rw [← NNReal.coe_le_coe, NNReal.coe_one]
      exact ⟨fun h ↦ le_of_mul_le_mul_left (by simpa using h) h2pos,
        fun h ↦ by simpa using mul_le_mul_of_nonneg_left h h2pos.le⟩
    simp [stepApprox_apply, x₀, hiff]
  let r : ℝ := 1 / (2 : ℝ) ^ (N + 1)
  let t₀ : ℝ≥0 := 1 + 1 / (2 : ℝ≥0) ^ (N + 1)
  have ht₀_coe : (t₀ : ℝ) = 1 + r := by dsimp only [t₀, r]; push_cast; rfl
  have ht₀_floor : ⌊(2 : ℝ) ^ N * (t₀ : ℝ)⌋₊ = 2 ^ N :=
    Nat.floor_eq_iff (by positivity) |>.mpr (by
      have h1 : (2 : ℝ) ^ N * (t₀ : ℝ) = ((2 ^ N : ℕ) : ℝ) + 1 / 2 := by
        rw [ht₀_coe]; dsimp only [r]; rw [pow_succ]; push_cast; field_simp
      constructor <;> linarith)
  have h_conv := hc.tendsto.comp hx_tendsto
  rw [hstep_x0, tendsto_iff_forall_skorokhodCostAt] at h_conv
  obtain ⟨n, γ, hγ⟩ := (h_conv t₀ r (by positivity)).exists
  have hval : stepApprox N (x n) t₀ = 0 := by
    rw [stepApprox_apply, ht₀_floor, show ((2 ^ N : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ N = 1 from by
      rw [div_eq_one_iff_eq (by positivity)]; norm_cast]
    simp [x, not_le.mpr (lt_add_of_pos_right (1 : ℝ≥0) (by positivity : 0 < δ n))]
  by_cases hγ_ge : 1 ≤ γ t₀
  · have hdist := (dist_le_distSupAt x₀ (stepApprox N (x n)) γ le_rfl).trans_lt
      ((distSupAt_le_skorokhodCostAt x₀ (stepApprox N (x n)) t₀ γ).trans_lt hγ)
    rw [hval, show x₀ (γ t₀) = 1 by simp [x₀, hγ_ge], Real.dist_eq, sub_zero, abs_one] at hdist
    have hr_le : r ≤ 1 / 2 := by
      dsimp only [r]; rw [div_le_div_iff₀ (by positivity) two_pos]; norm_cast
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 1 N)
    linarith
  · have htd := (abs_coe_sub_le_timeDistortion γ (T := t₀) le_rfl).trans_lt
      ((timeDistortion_le_skorokhodCostAt x₀ (stepApprox N (x n)) t₀ γ).trans_lt hγ)
    have hγ_lt : (γ t₀ : ℝ) < 1 := NNReal.coe_lt_coe.mpr (not_le.mp hγ_ge)
    linarith [(abs_lt.mp htd).1, ht₀_coe]

private lemma exists_osc_partition_Iic (x : SkorokhodSpace ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (s : Fin (k + 2) → ℝ),
      s 0 = 0 ∧ s (Fin.last (k + 1)) = (T : ℝ) + 1 ∧ StrictMono s ∧
      ∀ j : Fin (k + 1), ∀ a b : ℝ≥0, s j.castSucc ≤ (a : ℝ) → (a : ℝ) < s j.succ →
        s j.castSucc ≤ (b : ℝ) → (b : ℝ) < s j.succ → |x a - x b| < ε := by
  let S : ℝ≥0 := T + 1
  have hS : 0 < S := by positivity
  let f : SkorokhodD01 := x.toSkorokhodD01 S hS
  obtain ⟨k, u, hu0, hu1, hu_mono, hosc⟩ := SkorokhodD01.exists_osc_partition f hε
  refine ⟨k, fun i ↦ (u i : ℝ) * (S : ℝ), by simp [hu0], by
    simp [hu1, S, NNReal.coe_add, NNReal.coe_one],
    fun _ _ h ↦ mul_lt_mul_of_pos_right (hu_mono h) hS, fun j a b ha1 ha2 hb1 hb2 ↦ ?_⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := hS
  let ua : I := ⟨(a : ℝ) / (S : ℝ), div_nonneg a.2 hS_pos.le,
    (div_le_one hS_pos).mpr (ha2.le.trans (mul_le_of_le_one_left hS_pos.le (u j.succ).2.2))⟩
  let ub : I := ⟨(b : ℝ) / (S : ℝ), div_nonneg b.2 hS_pos.le,
    (div_le_one hS_pos).mpr (hb2.le.trans (mul_le_of_le_one_left hS_pos.le (u j.succ).2.2))⟩
  have hfa : f ua = x a := congrArg x (NNReal.coe_injective (by
    rw [Real.coe_toNNReal _ (mul_nonneg ua.2.1 hS_pos.le)]; exact div_mul_cancel₀ _ hS_pos.ne'))
  have hfb : f ub = x b := congrArg x (NNReal.coe_injective (by
    rw [Real.coe_toNNReal _ (mul_nonneg ub.2.1 hS_pos.le)]; exact div_mul_cancel₀ _ hS_pos.ne'))
  rw [← hfa, ← hfb]
  exact hosc j ua ub (Subtype.coe_le_coe.mp ((le_div_iff₀ hS_pos).mpr ha1))
    (Subtype.coe_lt_coe.mp ((div_lt_iff₀ hS_pos).mpr ha2))
    (Subtype.coe_le_coe.mp ((le_div_iff₀ hS_pos).mpr hb1))
    (Subtype.coe_lt_coe.mp ((div_lt_iff₀ hS_pos).mpr hb2))

/-- **Pathwise $J_1$ convergence of dyadic step approximations**: for every càdlàg path
`x : SkorokhodSpace ℝ`, `stepApprox N x → x` in the Skorokhod $J_1$ topology as `N → ∞`. -/
theorem tendsto_stepApprox (x : SkorokhodSpace ℝ) :
    Tendsto (fun N ↦ stepApprox N x) atTop (𝓝 x) := by
  rw [tendsto_iff_forall_skorokhodCostAt]; intro T ε hε
  obtain ⟨k, s, hs0, hs_last, hs_mono, hosc⟩ := exists_osc_partition_Iic x T (half_pos hε)
  have hs_nn : ∀ i : Fin (k + 2), 0 ≤ s i := fun i ↦ hs0 ▸ hs_mono.monotone (Fin.zero_le i)
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦ s j.succ - s j.castSucc
  have hgap_pos : 0 < gap :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hs_mono j.castSucc_lt_succ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (lt_min (half_pos hε) hgap_pos)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  let n : ℝ := (2 : ℝ) ^ N
  have hn_pos : 0 < n := by positivity
  have hn_inv : 1 / n < min (ε / 2) gap := by
    have h1 : N₀ + 1 ≤ 2 ^ N := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hN Nat.lt_two_pow_self)
    have hpow : (N₀ : ℝ) + 1 ≤ n := by dsimp only [n]; exact_mod_cast h1
    exact (one_div_le_one_div_of_le (by positivity) hpow).trans_lt hN₀
  let t : Fin (k + 2) → ℝ := fun i ↦ (Nat.ceil (n * s i) : ℝ) / n
  have ht0 : t 0 = 0 := by simp [t, hs0]
  have hs_le_t : ∀ i : Fin (k + 2), s i ≤ t i := fun i ↦
    (le_div_iff₀ hn_pos).mpr (by rw [mul_comm]; exact Nat.le_ceil (n * s i))
  have ht_lt_s : ∀ i : Fin (k + 2), t i < s i + 1 / n := fun i ↦ by
    dsimp only [t]; rw [div_lt_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne', mul_comm (s i)]
    exact Nat.ceil_lt_add_one (mul_nonneg hn_pos.le (hs_nn i))
  have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    have hgap_j : gap ≤ s j.succ - s j.castSucc := Finset.inf'_le _ (Finset.mem_univ j)
    linarith [ht_lt_s j.castSucc, hs_le_t j.succ, hn_inv.trans_le (min_le_right _ _)]
  have ht_close : ∀ i : Fin (k + 2), |s i - t i| ≤ 1 / n := fun i ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs_le_t i))]; linarith [ht_lt_s i]
  let γ : TimeChange := pwLinearTimeChange ht0 ht_mono hs0 hs_mono
  have hγ_coe : ∀ u : ℝ≥0, (γ u : ℝ) = pwLinearNNReal k t s u :=
    pwLinearTimeChange_coe ht0 ht_mono hs0 hs_mono
  have htd : timeDistortion γ T ≤ 1 / n := timeDistortion_le fun u _ ↦ by
    rw [hγ_coe u]; exact pwLinearNNReal_sub_self_abs_le ht0 ht_mono hs0 ht_close u.2
  have hds : distSupAt x (stepApprox N x) γ T ≤ ε / 2 := distSupAt_le fun r hr ↦ by
    have hr_lt : (r : ℝ) < t (Fin.last (k + 1)) := by
      linarith [NNReal.coe_le_coe.mpr hr, hs_last, hs_le_t (Fin.last (k + 1))]
    rcases exists_mem_Ico_of_strictMono ht0 r.2 hr_lt with ⟨j, hj1, hj2⟩
    have hmaps : s j.castSucc ≤ (γ r : ℝ) ∧ (γ r : ℝ) < s j.succ := by
      rw [hγ_coe r]; exact pwLinearNNReal_maps_Ico ht_mono hs_mono hs0 j hj1 hj2
    let g : ℝ≥0 := (⌊n * (r : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ N
    have hg_coe : (g : ℝ) = (⌊n * (r : ℝ)⌋₊ : ℝ) / n := by
      dsimp only [g, n]; rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    have hg_ge : s j.castSucc ≤ (g : ℝ) := by
      rw [hg_coe, le_div_iff₀' hn_pos]
      have h1 : n * s j.castSucc ≤ (Nat.ceil (n * s j.castSucc) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (n * s j.castSucc) : ℝ) ≤ (⌊n * (r : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast Nat.le_floor ((div_le_iff₀' hn_pos).mp hj1)
      linarith
    have hg_lt : (g : ℝ) < s j.succ := by
      rw [hg_coe, div_lt_iff₀' hn_pos]
      have hfl_nat : ⌊n * (r : ℝ)⌋₊ + 1 ≤ Nat.ceil (n * s j.succ) := by
        exact_mod_cast (Nat.floor_le (mul_nonneg hn_pos.le r.2)).trans_lt
          ((lt_div_iff₀' hn_pos).mp hj2)
      have hceil_lt : (Nat.ceil (n * s j.succ) : ℝ) < n * s j.succ + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hn_pos.le (hs0 ▸ hs_mono j.succ_pos).le)
      have hle_cast : (⌊n * (r : ℝ)⌋₊ : ℝ) + 1 ≤ (Nat.ceil (n * s j.succ) : ℝ) := by
        exact_mod_cast hfl_nat
      linarith
    exact (hosc j (γ r) g hmaps.1 hmaps.2 hg_ge hg_lt).le
  exact ⟨γ, (max_le (htd.trans (hn_inv.trans_le (min_le_left _ _)).le) hds).trans_lt
    (half_lt_self hε)⟩

end PathwiseConvergence

end ProbabilityTheory.SkorokhodSpace

/-! ### 3. Billingsley Double-Approximation and Finite-Grid Weak Convergence Transfer -/

namespace MeasureTheory

section BillingsleyDoubleApprox

/-- Pure `ProbabilityMeasure` formulation of double-approximation weak convergence via the
Lévy–Prokhorov distance on a separable pseudometric space. -/
theorem ProbabilityMeasure.tendsto_of_levyProkhorovDist_approx
    {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → ProbabilityMeasure E} {μs : ℕ → ℕ → ProbabilityMeasure E}
    {νs : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμs : ∀ m, Tendsto (μs m) atTop (𝓝 (νs m))) (hν : Tendsto νs atTop (𝓝 ν))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ m₀, ∀ m ≥ m₀, ∀ᶠ n in atTop,
      levyProkhorovDist (μs m n : Measure E) (μ n : Measure E) < ε) :
    Tendsto μ atTop (𝓝 ν) := by
  refine (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto
    (LevyProkhorov.ofMeasure ν)).comp ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto ν).comp hν))
      (ε / 3) (by positivity))
  obtain ⟨m₀, hm₀⟩ := happrox (ε / 3) (by positivity)
  let m : ℕ := max m₀ m₁
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto (νs m)).comp (hμs m)))
      (ε / 3) (by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hm₀ m (le_max_left m₀ m₁))
  refine ⟨max n₀ n₁, fun n hn ↦ ?_⟩
  have h1 : dist (LevyProkhorov.ofMeasure (μ n)) (LevyProkhorov.ofMeasure (μs m n)) < ε / 3 := by
    rw [dist_comm, LevyProkhorov.dist_probabilityMeasure_def]
    exact hn₀ n ((le_max_left n₀ n₁).trans hn)
  have h2 : dist (LevyProkhorov.ofMeasure (μs m n)) (LevyProkhorov.ofMeasure (νs m)) < ε / 3 :=
    hn₁ n ((le_max_right n₀ n₁).trans hn)
  calc dist (LevyProkhorov.ofMeasure (μ n)) (LevyProkhorov.ofMeasure ν)
    _ ≤ dist (LevyProkhorov.ofMeasure (μ n)) (LevyProkhorov.ofMeasure (μs m n)) +
          dist (LevyProkhorov.ofMeasure (μs m n)) (LevyProkhorov.ofMeasure (νs m)) +
          dist (LevyProkhorov.ofMeasure (νs m)) (LevyProkhorov.ofMeasure ν) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle _ _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) (hm₁ m (le_max_right m₀ m₁))
    _ = ε := by ring

/-- **Billingsley's double-approximation theorem** for `TendstoInDistribution` on a
second-countable pseudometric space `E`. -/
theorem tendstoInDistribution_of_approx
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (n : ℕ) → Ω n → E} {Y : ℕ → (n : ℕ) → Ω n → E} {Zseq : ℕ → Ω' → E} {Z : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Zseq m) P P')
    (hZ : TendstoInDistribution Zseq atTop Z (fun _ ↦ P') P')
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ m₀, ∀ m ≥ m₀, ∀ᶠ n in atTop,
      (P n).real {ω | ε ≤ dist (X n ω) (Y m n ω)} < δ) :
    TendstoInDistribution X atTop Z P P' := by
  refine ⟨hX, hZ.aemeasurable_limit, ProbabilityMeasure.tendsto_of_levyProkhorovDist_approx
    (fun m ↦ (hY m).tendsto) hZ.tendsto fun ε hε ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := happrox (ε / 2) (half_pos hε) (ε / 2) (half_pos hε)
  refine ⟨m₀, fun m hm ↦ (hm₀ m hm).mono fun n hn ↦ ?_⟩
  have hX_prob : IsProbabilityMeasure ((P n).map (X n)) :=
    (Measure.isProbabilityMeasure_map_iff (hX n)).mpr inferInstance
  have hY_prob : IsProbabilityMeasure ((P n).map (Y m n)) :=
    (Measure.isProbabilityMeasure_map_iff ((hY m).forall_aemeasurable n)).mpr inferInstance
  simp only [ProbabilityMeasure.coe_mk]
  refine lt_of_le_of_lt (levyProkhorovDist_le_of_forall_le ((P n).map (Y m n)) ((P n).map (X n))
    (half_pos hε).le fun δ B hδ hB ↦ ?_) (half_lt_self hε)
  rw [Measure.map_apply_of_aemeasurable ((hY m).forall_aemeasurable n) hB,
    Measure.map_apply_of_aemeasurable (hX n) Metric.isOpen_thickening.measurableSet]
  have hsub : Y m n ⁻¹' B ⊆ X n ⁻¹' Metric.thickening δ B ∪
      {ω | ε / 2 ≤ dist (X n ω) (Y m n ω)} := fun ω hω ↦ by
    by_cases hlt : dist (X n ω) (Y m n ω) < ε / 2
    · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨Y m n ω, hω, hlt.trans hδ⟩)
    · exact Or.inr (not_lt.mp hlt)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (P n) _)
    (by linarith)).mpr (hn.le.trans hδ.le)

/-- `limsup` formulation of Billingsley's double-approximation theorem
`tendstoInDistribution_of_approx`. -/
theorem tendstoInDistribution_of_approx_limsup
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (n : ℕ) → Ω n → E} {Y : ℕ → (n : ℕ) → Ω n → E} {Zseq : ℕ → Ω' → E} {Z : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Zseq m) P P')
    (hZ : TendstoInDistribution Zseq atTop Z (fun _ ↦ P') P')
    (happrox : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ limsup (fun n ↦ (P n).real {ω | ε ≤ dist (X n ω) (Y m n ω)}) atTop)
        atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z P P' := by
  refine tendstoInDistribution_of_approx hX hY hZ fun ε hε δ hδ ↦ ?_
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((happrox ε hε).eventually (gt_mem_nhds hδ))
  exact ⟨m₀, fun m hm ↦ eventually_lt_of_limsup_lt (hm₀ m hm)
    (isBoundedUnder_of ⟨1, fun _ ↦ measureReal_le_one⟩)⟩

end BillingsleyDoubleApprox

end MeasureTheory

namespace ProbabilityTheory.SkorokhodSpace

section SkorokhodDoubleApprox

private noncomputable def j1Thickening {E : Type*} [PseudoMetricSpace E]
    (F : Set (SkorokhodSpace E)) (k : ℕ) : Set (SkorokhodSpace E) :=
  closure {w : SkorokhodSpace E | ∃ y ∈ F, ∃ γ : TimeChange,
    skorokhodCostAt w y (k : ℝ≥0) γ < 1 / ((k : ℝ) + 1)}

private lemma antitone_j1Thickening {E : Type*} [PseudoMetricSpace E]
    (F : Set (SkorokhodSpace E)) : Antitone (j1Thickening F) := fun _ _ hk ↦
  closure_mono fun w ⟨y, hyF, γ, hγ⟩ ↦ ⟨y, hyF, γ,
    (skorokhodCostAt_mono (by exact_mod_cast hk) w y γ).trans_lt
      (hγ.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr)))⟩

private lemma iInter_j1Thickening_eq {E : Type*} [PseudoMetricSpace E]
    {F : Set (SkorokhodSpace E)} (hF : IsClosed F) : (⋂ k : ℕ, j1Thickening F k) = F := by
  refine Subset.antisymm (fun z hz ↦ ?_) (subset_iInter fun k y hyF ↦ subset_closure
    ⟨y, hyF, OrderIso.refl ℝ≥0, by simpa using one_div_pos.mpr (by positivity : (0 : ℝ) < k + 1)⟩)
  rw [← hF.closure_eq, mem_closure_iff_nhds_basis (nhds_hasBasis z)]
  rintro ⟨T, ε⟩ hε
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge T
  obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (half_pos hε)
  let k : ℕ := max k₁ k₂
  have hzk : z ∈ j1Thickening F k := mem_iInter.mp hz k
  rw [j1Thickening, mem_closure_iff_nhds_basis (nhds_hasBasis z)] at hzk
  obtain ⟨w, ⟨y, hyF, γ₂, hγ₂⟩, ⟨γ₁, hγ₁⟩⟩ :=
    hzk (T + Real.toNNReal (ε / 2), ε / 2) (half_pos hε)
  have hkε : 1 / ((k : ℝ) + 1) < ε / 2 :=
    (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right k₁ k₂)).trans_lt hk₂
  refine ⟨y, hyF, ⟨γ₂.trans γ₁, ?_⟩⟩
  simpa only [add_halves] using skorokhodCostAt_comp_lt (half_pos hε).le hγ₁
    (((skorokhodCostAt_mono (hk₁.trans (Nat.cast_le.mpr (le_max_left k₁ k₂))) w y γ₂).trans_lt
      hγ₂).trans hkε)

private lemma limsup_add_coe_ennreal (f : ℕ → ℝ≥0∞) (c : ℝ≥0) :
    limsup (fun n ↦ f n + (c : ℝ≥0∞)) atTop = limsup f atTop + (c : ℝ≥0∞) :=
  (Monotone.map_limsup_of_continuousAt (F := atTop) (fun _ _ h ↦ add_le_add h le_rfl) f
    (continuous_id.add continuous_const).continuousAt).symm

/-- **Double-approximation weak-convergence transfer on `SkorokhodSpace E` in the $J_1$
topology** (without requiring continuous-path approximations). -/
theorem tendstoInDistribution_of_skorokhodCostAt_approx
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {E : Type*} [PseudoMetricSpace E]
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : ℕ → (n : ℕ) → Ω n → SkorokhodSpace E}
    {Zseq : ℕ → Ω' → SkorokhodSpace E} {Z : Ω' → SkorokhodSpace E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Zseq m) P P')
    (hZ : TendstoInDistribution Zseq atTop Z (fun _ ↦ P') P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η → ∃ m₀, ∀ m ≥ m₀, ∀ᶠ n in atTop,
      P n {ω | ∀ γ : TimeChange, ε ≤ skorokhodCostAt (Y m n ω) (X n ω) T γ} < η) :
    TendstoInDistribution X atTop Z P P' := by
  refine ⟨hX, hZ.aemeasurable_limit, tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_⟩
  have hAk_closed : ∀ k, IsClosed (j1Thickening F k) := fun _ ↦ isClosed_closure
  have hAk_tendsto : Tendsto (fun k ↦ (P'.map Z) (j1Thickening F k))
      atTop (𝓝 ((P'.map Z) F)) := by
    simpa only [iInter_j1Thickening_eq hF, Function.comp_def] using
      tendsto_measure_iInter_atTop (fun k ↦ (hAk_closed k).measurableSet.nullMeasurableSet)
        (antitone_j1Thickening F) ⟨0, measure_ne_top (P'.map Z) _⟩
  refine ge_of_tendsto hAk_tendsto (Eventually.of_forall fun k ↦
    ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_)
  obtain ⟨m₀, hm₀⟩ := happrox (k : ℝ≥0) (1 / ((k : ℝ) + 1)) (by positivity) (δ : ℝ≥0∞)
    (ENNReal.coe_pos.mpr hδ)
  have h_ev_m : ∀ m ≥ m₀, limsup (fun n ↦ ((P n).map (X n)) F) atTop ≤
      (P'.map (Zseq m)) (j1Thickening F k) + (δ : ℝ≥0∞) := fun m hm ↦ by
    have h_ev_n : ∀ᶠ n in atTop, ((P n).map (X n)) F ≤
        ((P n).map (Y m n)) (j1Thickening F k) + (δ : ℝ≥0∞) := (hm₀ m hm).mono fun n hn ↦ by
      rw [Measure.map_apply_of_aemeasurable (hX n) hF.measurableSet,
        Measure.map_apply_of_aemeasurable ((hY m).forall_aemeasurable n)
          (hAk_closed k).measurableSet]
      have hsub : X n ⁻¹' F ⊆ (Y m n) ⁻¹' j1Thickening F k ∪
          {ω | ∀ γ : TimeChange, 1 / ((k : ℝ) + 1) ≤ skorokhodCostAt (Y m n ω) (X n ω) k γ} :=
        fun ω hω ↦ by
          by_cases hbad : ∀ γ : TimeChange,
              1 / ((k : ℝ) + 1) ≤ skorokhodCostAt (Y m n ω) (X n ω) k γ
          · exact Or.inr hbad
          · push Not at hbad; obtain ⟨γ, hγ⟩ := hbad
            exact Or.inl (subset_closure ⟨X n ω, hω, γ, hγ⟩)
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))
    exact (limsup_le_limsup h_ev_n).trans ((limsup_add_coe_ennreal _ δ).trans_le (by
      gcongr; exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hY m).tendsto
        (hAk_closed k)))
  calc limsup (fun n ↦ ((P n).map (X n)) F) atTop
    _ = limsup (fun _ : ℕ ↦ limsup (fun n ↦ ((P n).map (X n)) F) atTop) atTop :=
      (limsup_const (f := atTop) _).symm
    _ ≤ limsup (fun m ↦ (P'.map (Zseq m)) (j1Thickening F k)) atTop + (δ : ℝ≥0∞) :=
      (limsup_le_limsup (eventually_atTop.mpr ⟨m₀, h_ev_m⟩)).trans_eq (limsup_add_coe_ennreal _ δ)
    _ ≤ (P'.map Z) (j1Thickening F k) + (δ : ℝ≥0∞) := by
      gcongr; exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hZ.tendsto
        (hAk_closed k)

/-- **Uniform-on-compacts double-approximation weak-convergence transfer on
`SkorokhodSpace E`**, generalizing `tendstoInDistribution_skorokhod_of_cutoff_approx` to
discontinuous `SkorokhodSpace E`-valued approximations and varying sample spaces. -/
theorem tendstoInDistribution_of_uniform_approx
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {E : Type*} [PseudoMetricSpace E]
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : ℕ → (n : ℕ) → Ω n → SkorokhodSpace E}
    {Zseq : ℕ → Ω' → SkorokhodSpace E} {Z : Ω' → SkorokhodSpace E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Zseq m) P P')
    (hZ : TendstoInDistribution Zseq atTop Z (fun _ ↦ P') P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η →
      ∃ m₀, ∀ m ≥ m₀, ∀ᶠ n in atTop, P n {ω | ∃ t ≤ T, ε ≤ dist (X n ω t) (Y m n ω t)} < η) :
    TendstoInDistribution X atTop Z P P' := by
  refine tendstoInDistribution_of_skorokhodCostAt_approx hX hY hZ fun T ε hε η hη ↦ ?_
  obtain ⟨m₀, hm₀⟩ := happrox T (ε / 2) (half_pos hε) η hη
  refine ⟨m₀, fun m hm ↦ (hm₀ m hm).mono fun n hn ↦ lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_) hn⟩
  by_contra hnot; simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hnot
  exact not_lt_of_ge (hω (OrderIso.refl ℝ≥0)) (skorokhodCostAt_refl_lt_of_forall (half_lt_self hε)
    fun t ht ↦ by rw [dist_comm]; exact (hnot t ht).le)

/-- **Horizon supremum-norm double-approximation transfer on `SkorokhodSpace E`** for a
seminormed group `E`. -/
theorem tendstoInDistribution_of_supNormAt_approx
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [SeminormedAddCommGroup E]
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : ℕ → (n : ℕ) → Ω n → SkorokhodSpace E}
    {Zseq : ℕ → Ω' → SkorokhodSpace E} {Z : Ω' → SkorokhodSpace E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Zseq m) P P')
    (hZ : TendstoInDistribution Zseq atTop Z (fun _ ↦ P') P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η →
      ∃ m₀, ∀ m ≥ m₀, ∀ᶠ n in atTop, P n {ω | ε ≤ supNormAt T (X n ω - Y m n ω)} < η) :
    TendstoInDistribution X atTop Z P P' := by
  refine tendstoInDistribution_of_uniform_approx hX hY hZ fun T ε hε η hη ↦ ?_
  obtain ⟨m₀, hm₀⟩ := happrox T ε hε η hη
  refine ⟨m₀, fun m hm ↦ (hm₀ m hm).mono fun n hn ↦ lt_of_le_of_lt (measure_mono ?_) hn⟩
  rintro ω ⟨t, ht, hdist⟩; rw [dist_eq_norm, ← sub_apply] at hdist
  exact hdist.trans (norm_le_supNormAt ht (X n ω - Y m n ω))

end SkorokhodDoubleApprox

section StepApproxTransfer

/-- Any `SkorokhodSpace ℝ`-valued random element `Z` is approximated in distribution by its dyadic
step approximations `stepApprox N ∘ Z` as `N → ∞`. -/
theorem tendstoInDistribution_stepApprox_limit
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → SkorokhodSpace ℝ} (hZ : AEMeasurable Z P') :
    TendstoInDistribution (fun N ↦ stepApprox N ∘ Z) atTop Z (fun _ ↦ P') P' :=
  tendstoInDistribution_of_ae_tendsto (fun N ↦ aemeasurable_stepApprox N hZ) hZ
    (ae_of_all _ fun ω' ↦ tendsto_stepApprox (Z ω'))

/-- **Step-approximation weak-convergence transfer on `SkorokhodSpace ℝ` (`supNormAt` form)**:
if `stepApprox N ∘ X_n → stepApprox N ∘ Z` in distribution for every dyadic scale `N`, and
`supNormAt T (X_n - stepApprox N ∘ X_n)` vanishes in probability uniformly in `n` as `N → ∞`,
then `X_n → Z` in distribution in `SkorokhodSpace ℝ`. -/
theorem tendstoInDistribution_of_stepApprox
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} {Z : Ω' → SkorokhodSpace ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (hstep : ∀ N : ℕ, TendstoInDistribution (fun n ↦ stepApprox N ∘ X n) atTop
      (stepApprox N ∘ Z) P P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η → ∃ N₀, ∀ N ≥ N₀, ∀ᶠ n in atTop,
      P n {ω | ε ≤ supNormAt T (X n ω - stepApprox N (X n ω))} < η) :
    TendstoInDistribution X atTop Z P P' :=
  tendstoInDistribution_of_supNormAt_approx hX hstep (tendstoInDistribution_stepApprox_limit hZ)
    happrox

/-- **Step-approximation weak-convergence transfer on `SkorokhodSpace ℝ` ($J_1$ cost form)**:
same conclusion as `tendstoInDistribution_of_stepApprox`, under a uniform $J_1$-neighborhood
approximation hypothesis. -/
theorem tendstoInDistribution_of_stepApprox_j1
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} {Z : Ω' → SkorokhodSpace ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (hstep : ∀ N : ℕ, TendstoInDistribution (fun n ↦ stepApprox N ∘ X n) atTop
      (stepApprox N ∘ Z) P P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η → ∃ N₀, ∀ N ≥ N₀, ∀ᶠ n in atTop,
      P n {ω | ∀ γ : TimeChange, ε ≤ skorokhodCostAt (stepApprox N (X n ω)) (X n ω) T γ} < η) :
    TendstoInDistribution X atTop Z P P' :=
  tendstoInDistribution_of_skorokhodCostAt_approx hX hstep
    (tendstoInDistribution_stepApprox_limit hZ) happrox

/-- Continuous finite-horizon dyadic step embedding `(Fin (K + 1) → ℝ) → SkorokhodSpace ℝ`,
clamped at time `K / 2^N`. -/
noncomputable def stepFinMap (N K : ℕ) (v : Fin (K + 1) → ℝ) : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ v ⟨min ⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    isCadlag_floor_mul
      (fun k ↦ v ⟨min k K, Nat.lt_succ_of_le (min_le_right _ _)⟩) (by positivity)⟩

lemma stepFinMap_def (N K : ℕ) (v : Fin (K + 1) → ℝ) :
    stepFinMap N K v =
      ⟨fun t : ℝ≥0 ↦ v ⟨min ⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
        isCadlag_floor_mul
          (fun k ↦ v ⟨min k K, Nat.lt_succ_of_le (min_le_right _ _)⟩) (by positivity)⟩ := rfl

@[simp, grind =] lemma stepFinMap_apply (N K : ℕ) (v : Fin (K + 1) → ℝ) (t : ℝ≥0) :
    stepFinMap N K v t = v ⟨min ⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
  rfl

@[continuity, fun_prop] theorem continuous_stepFinMap (N K : ℕ) : Continuous (stepFinMap N K) := by
  rw [continuous_iff_continuousAt]; intro v
  rw [ContinuousAt, tendsto_iff_forall_skorokhodCostAt]; intro T ε hε
  filter_upwards [Metric.ball_mem_nhds v hε] with w hw
  have hdist : dist v w < ε := by simpa [Metric.mem_ball, dist_comm] using hw
  exact ⟨OrderIso.refl ℝ≥0, skorokhodCostAt_refl_lt_of_forall hdist fun _ _ ↦ dist_le_pi_dist v w _⟩

/-- Finite-dimensional convergence at the dyadic grid `{k / 2^N : k : ℕ}` implies weak
convergence `stepApprox N ∘ X_n → stepApprox N ∘ Z` in `SkorokhodSpace ℝ`. -/
theorem tendstoInDistribution_stepApprox_of_fidi
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} {Z : Ω' → SkorokhodSpace ℝ} (N : ℕ)
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (hfidi : ∀ K : ℕ, TendstoInDistribution
      (fun n ω (k : Fin (K + 1)) ↦ X n ω ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) atTop
      (fun ω' (k : Fin (K + 1)) ↦ Z ω' ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) P P') :
    TendstoInDistribution (fun n ↦ stepApprox N ∘ X n) atTop (stepApprox N ∘ Z) P P' := by
  let Y (K : ℕ) (n : ℕ) (ω : Ω n) : SkorokhodSpace ℝ :=
    stepFinMap N K (fun k : Fin (K + 1) ↦ X n ω ((k : ℝ≥0) / (2 : ℝ≥0) ^ N))
  let Zseq (K : ℕ) (ω' : Ω') : SkorokhodSpace ℝ :=
    stepFinMap N K (fun k : Fin (K + 1) ↦ Z ω' ((k : ℝ≥0) / (2 : ℝ≥0) ^ N))
  have hY : ∀ K : ℕ, TendstoInDistribution (Y K) atTop (Zseq K) P P' := fun K ↦
    (hfidi K).continuous_comp (continuous_stepFinMap N K)
  have hZ_lim : TendstoInDistribution Zseq atTop (stepApprox N ∘ Z) (fun _ ↦ P') P' := by
    refine tendstoInDistribution_of_ae_tendsto (fun K ↦ (hY K).aemeasurable_limit)
      (aemeasurable_stepApprox N hZ) (ae_of_all _ fun ω' ↦ tendsto_of_tendsto_supNormAt fun T ↦ ?_)
    refine tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨⌊(2 : ℝ) ^ N * (T : ℝ)⌋₊, fun K hK ↦ ?_⟩)
    symm; refine le_antisymm (supNormAt_le fun t ht ↦ ?_) (supNormAt_nonneg T _)
    have hfl : ⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ ≤ K := (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity))).trans hK
    simp [Zseq, stepFinMap_apply, stepApprox_apply, min_eq_left hfl]
  refine tendstoInDistribution_of_uniform_approx (fun n ↦ aemeasurable_stepApprox N (hX n))
    hY hZ_lim fun T ε hε η hη ↦ ⟨⌊(2 : ℝ) ^ N * (T : ℝ)⌋₊, fun K hK ↦ Eventually.of_forall fun n ↦
      ?_⟩
  simp only [Function.comp_apply]
  rw [show {ω : Ω n | ∃ t ≤ T, ε ≤ dist (stepApprox N (X n ω) t) (Y K n ω t)} = ∅ by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
    intro t ht
    have hfl : ⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ ≤ K := (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity))).trans hK
    simp [Y, stepFinMap_apply, stepApprox_apply, min_eq_left hfl, hε]]
  simpa using hη

/-- **Finite-dimensional + grid-modulus convergence theorem on `SkorokhodSpace ℝ`**:
if all dyadic finite-dimensional marginals of `X_n` converge in distribution to those of `Z` and
`supNormAt T (X_n - stepApprox N ∘ X_n)` vanishes in probability uniformly in `n` as `N → ∞`, then
`X_n → Z` in distribution in `SkorokhodSpace ℝ`. -/
theorem tendstoInDistribution_of_fidi_of_stepApprox
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} {Z : Ω' → SkorokhodSpace ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (hfidi : ∀ N K : ℕ, TendstoInDistribution
      (fun n ω (k : Fin (K + 1)) ↦ X n ω ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) atTop
      (fun ω' (k : Fin (K + 1)) ↦ Z ω' ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) P P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η → ∃ N₀, ∀ N ≥ N₀, ∀ᶠ n in atTop,
      P n {ω | ε ≤ supNormAt T (X n ω - stepApprox N (X n ω))} < η) :
    TendstoInDistribution X atTop Z P P' :=
  tendstoInDistribution_of_stepApprox hX hZ
    (fun N ↦ tendstoInDistribution_stepApprox_of_fidi N hX hZ (hfidi N)) happrox

end StepApproxTransfer

end ProbabilityTheory.SkorokhodSpace

namespace MeasureTheory.TendstoInDistribution

open ProbabilityTheory.SkorokhodSpace

private lemma measurableSet_continuousAt_skorokhod (t : ℝ≥0) :
    MeasurableSet {x : SkorokhodSpace ℝ | ContinuousAt x t} := by
  by_cases ht : t = 0
  · subst ht
    have huniv : {x : SkorokhodSpace ℝ | ContinuousAt x 0} = Set.univ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
      have h0 : 𝓝 (0 : ℝ≥0) = pure 0 ⊔ 𝓝[>] (0 : ℝ≥0) := by
        rw [← nhdsWithin_univ, show (Set.univ : Set ℝ≥0) = insert 0 (Set.Ioi 0) by ext s; simp,
          nhdsWithin_insert]
      rw [ContinuousAt, h0, tendsto_sup]
      exact ⟨tendsto_pure_nhds _ _, x.isCadlag.isRightContinuous 0⟩
    rw [huniv]; exact MeasurableSet.univ
  · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    let u : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal ((t : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)))
    have hu_lt : ∀ n : ℕ, u n < t := fun n ↦ by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
      exact mul_lt_of_lt_one_right ht_pos (by rw [div_lt_one (by positivity)]; linarith)
    have hu_tendsto : Tendsto u atTop (𝓝[<] t) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall hu_lt⟩
      rw [← NNReal.tendsto_coe, show (fun n : ℕ ↦ (u n : ℝ)) =
        fun n : ℕ ↦ (t : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) from
          funext fun n ↦ Real.coe_toNNReal _ (by positivity)]
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by field_simp; ring
      simpa using (tendsto_const_nhds (x := (t : ℝ))).mul hdiv
    have heq : {x : SkorokhodSpace ℝ | ContinuousAt x t} =
        ⋂ m : ℕ, ⋃ K : ℕ, ⋂ n ≥ K,
          {x : SkorokhodSpace ℝ | |x (u n) - x t| ≤ 1 / ((m : ℝ) + 1)} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine ⟨fun hx m ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
          (hx.tendsto.comp (hu_tendsto.mono_right nhdsWithin_le_nhds))
            (1 / ((m : ℝ) + 1)) (by positivity))
        exact ⟨K, fun n hn ↦ by simpa [Real.dist_eq] using (hK n hn).le⟩
      · have hx_lim : Tendsto (fun n ↦ x (u n)) atTop (𝓝 (x t)) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨K, hK⟩ := h m
          exact eventually_atTop.mpr ⟨K, fun n hn ↦
            by simpa [Real.dist_eq] using (hK n hn).trans_lt hm⟩
        obtain ⟨L, hL⟩ := x.isCadlag.tendsto_nhdsLT t
        have hL_eq : L = x t := tendsto_nhds_unique (hL.comp hu_tendsto) hx_lim
        rw [continuousAt_iff_continuous_left'_right']
        exact ⟨by simpa [ContinuousWithinAt, hL_eq] using hL, x.isCadlag.isRightContinuous t⟩
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_le (((measurable_eval (u n)).sub (measurable_eval t)).norm) measurable_const

/-- If `X_n → Z` in distribution in `SkorokhodSpace ℝ` and `Z` has almost surely no jumps at
dyadic times `k / 2^N` (`k : ℕ`), then `stepApprox N ∘ X_n → stepApprox N ∘ Z` in distribution. -/
theorem stepApprox_of_ae_continuousAt
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → SkorokhodSpace ℝ} {Z : Ω' → SkorokhodSpace ℝ} (N : ℕ)
    (hXZ : TendstoInDistribution X atTop Z P P')
    (hcont : ∀ k : ℕ, ∀ᵐ ω' ∂P', ContinuousAt (Z ω') ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)) :
    TendstoInDistribution (fun n ↦ stepApprox N ∘ X n) atTop (stepApprox N ∘ Z) P P' := by
  let S : Set (SkorokhodSpace ℝ) :=
    ⋂ k : ℕ, {x : SkorokhodSpace ℝ | ContinuousAt x ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)}
  have hS_meas : MeasurableSet S := MeasurableSet.iInter fun k : ℕ ↦
    measurableSet_continuousAt_skorokhod ((k : ℝ≥0) / (2 : ℝ≥0) ^ N)
  have hS_cont : ∀ᵐ x ∂(P'.map Z), x ∈ S := (ae_map_iff hXZ.aemeasurable_limit hS_meas).mpr
    ((ae_all_iff.mpr hcont).mono fun ω' hω' ↦ mem_iInter.mpr hω')
  refine hXZ.comp_seq_of_ae_continuous (fun _ ↦ measurable_stepApprox N)
    (measurable_stepApprox N) ?_
  filter_upwards [hS_cont] with x hx u hu
  exact (continuousAt_stepApprox_of_forall_continuousAt (mem_iInter.mp hx)).tendsto.comp hu

end MeasureTheory.TendstoInDistribution

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 4. Canonical I.I.D.-Increment Quasi-Process and Lévy Process Grid Approximation -/

section QuasiProcess

/-- Canonical dyadic piecewise-constant step process evaluated at scale $2^{-N}$ from an
increment sequence $\xi : \mathbb{N} \to \mathbb{R}$, taking value
$\sum_{j=0}^{\lfloor 2^N t \rfloor - 1} \xi_j$ for $t \ge 0$ and $0$ for $t < 0$. -/
noncomputable def quasiProcess (N : ℕ) (t : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌊(2 : ℝ) ^ N * max t 0⌋₊, ξ j

lemma quasiProcess_def (N : ℕ) (t : ℝ) (ξ : ℕ → ℝ) :
    quasiProcess N t ξ = ∑ j ∈ Finset.range ⌊(2 : ℝ) ^ N * max t 0⌋₊, ξ j := rfl

lemma quasiProcess_of_nonpos (N : ℕ) {t : ℝ} (ht : t ≤ 0) (ξ : ℕ → ℝ) :
    quasiProcess N t ξ = 0 := by simp [quasiProcess_def, max_eq_right ht]

@[simp, grind =] lemma quasiProcess_zero (N : ℕ) (ξ : ℕ → ℝ) : quasiProcess N 0 ξ = 0 :=
  quasiProcess_of_nonpos N le_rfl ξ

lemma quasiProcess_grid (N k : ℕ) (ξ : ℕ → ℝ) :
    quasiProcess N ((k : ℝ) / (2 : ℝ) ^ N) ξ = ∑ j ∈ Finset.range k, ξ j := by
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [quasiProcess_def, max_eq_left (by positivity), mul_div_cancel₀ _ h2, Nat.floor_natCast]

lemma quasiProcess_isCadlag (N : ℕ) (ξ : ℕ → ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ quasiProcess N (t : ℝ) ξ) := by
  simpa only [quasiProcess_def, max_eq_left (NNReal.coe_nonneg _)] using
    isCadlag_floor_mul (fun k : ℕ ↦ ∑ j ∈ Finset.range k, ξ j) (by positivity)

/-- Canonical `SkorokhodSpace ℝ`-valued sample path of the dyadic quasi-process at scale $2^{-N}$.
-/
noncomputable def quasiProcessPath (N : ℕ) (ξ : ℕ → ℝ) : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ quasiProcess N (t : ℝ) ξ, quasiProcess_isCadlag N ξ⟩

lemma quasiProcessPath_def (N : ℕ) (ξ : ℕ → ℝ) :
    quasiProcessPath N ξ =
      ⟨fun t : ℝ≥0 ↦ quasiProcess N (t : ℝ) ξ, quasiProcess_isCadlag N ξ⟩ := rfl

@[simp, grind =] lemma quasiProcessPath_apply (N : ℕ) (ξ : ℕ → ℝ) (t : ℝ≥0) :
    quasiProcessPath N ξ t = quasiProcess N (t : ℝ) ξ := rfl

lemma quasiProcessPath_zero (N : ℕ) (ξ : ℕ → ℝ) : quasiProcessPath N ξ 0 = 0 := by simp

@[simp]
lemma stepApprox_quasiProcessPath (N : ℕ) (ξ : ℕ → ℝ) :
    stepApprox N (quasiProcessPath N ξ) = quasiProcessPath N ξ := by
  ext t
  simp only [stepApprox_apply, quasiProcessPath_apply, quasiProcess_def,
    max_eq_left (NNReal.coe_nonneg _)]
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]

@[fun_prop] theorem measurable_quasiProcess (N : ℕ) (t : ℝ) : Measurable (quasiProcess N t) :=
  Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j

@[fun_prop] theorem measurable_quasiProcessPath (N : ℕ) : Measurable (quasiProcessPath N) :=
  measurable_to_skorokhodSpace fun t ↦ measurable_quasiProcess N (t : ℝ)

private lemma iIndepFun_finset_sum_of_pairwise_disjoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hξm : ∀ r, Measurable (ξ r))
    {n : ℕ} (B : Fin n → Finset ℕ) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    iIndepFun (fun (i : Fin n) (ω : Ω) ↦ ∑ r ∈ B i, ξ r ω) P := by
  classical
  let Y (i : Fin n) (ω : Ω) : ℝ := ∑ r ∈ B i, ξ r ω
  have hYm (i : Fin n) : Measurable[TauCeti.Probability.blockSigma ξ (B i : Set ℕ)] (Y i) :=
    Finset.measurable_sum _ fun r hr ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_coe.mpr hr)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    have hdisj_i : Disjoint (B i : Set ℕ) (⋃ j ∈ S, (B j : Set ℕ)) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        Finset.disjoint_coe.mpr (hdisj (fun h ↦ hi (h ▸ hj)))
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hξ hξm hdisj_i
    have hs1 : MeasurableSet[TauCeti.Probability.blockSigma ξ (B i : Set ℕ)] (Y i ⁻¹' sets i) :=
      (hYm i) (hsets i (Finset.mem_insert_self i S))
    have hs2 : MeasurableSet[TauCeti.Probability.blockSigma ξ (⋃ j ∈ S, (B j : Set ℕ))]
        (⋂ j ∈ S, Y j ⁻¹' sets j) :=
      Finset.measurableSet_biInter S fun j hj ↦
        (TauCeti.Probability.blockSigma_mono
          (Set.subset_biUnion_of_mem (u := fun k ↦ (B k : Set ℕ)) hj)) (Y j ⁻¹' sets j)
          (hYm j (hsets j (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hi,
      (Indep.indepSet_of_measurableSet hind hs1 hs2).measure_inter_eq_mul,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

/-- Under the i.i.d. product law `Measure.infinitePi (fun _ : ℕ ↦ ν)`, the dyadic quasi-process
`quasiProcess N` has independent increments at all real times `t : ℝ≥0`. -/
theorem quasiProcess_hasIndepIncrements (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasIndepIncrements (fun t : ℝ≥0 ↦ quasiProcess N (t : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  intro n t ht
  let k (j : Fin (n + 1)) : ℕ := ⌊(2 : ℝ) ^ N * (t j : ℝ)⌋₊
  have hk_mono : Monotone k := fun _ _ hij ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ht hij)) (by positivity))
  let B (i : Fin n) : Finset ℕ := Finset.Ico (k i.castSucc) (k i.succ)
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact not_le_of_gt (lt_of_lt_of_le (Finset.mem_Ico.mp h1).2
          (hk_mono (Fin.succ_le_castSucc_iff.mpr hlt))) (Finset.mem_Ico.mp h2).1
      · exact not_le_of_gt (lt_of_lt_of_le (Finset.mem_Ico.mp h2).2
          (hk_mono (Fin.succ_le_castSucc_iff.mpr hgt))) (Finset.mem_Ico.mp h1).1
  refine (iIndepFun_finset_sum_of_pairwise_disjoint
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)) measurable_pi_apply
    B hB_disj).congr fun i ↦ Eventually.of_forall fun ξ ↦ ?_
  dsimp only [B, k]; simp only [quasiProcess_def, max_eq_left (NNReal.coe_nonneg _)]
  linarith [Finset.sum_range_add_sum_Ico ξ (hk_mono (Fin.castSucc_le_succ i))]

private lemma hasLaw_fin_shift_infinitePi (ν : Measure ℝ) [IsProbabilityMeasure ν] (a k : ℕ) :
    HasLaw (fun (ξ : ℕ → ℝ) (j : Fin k) ↦ ξ (a + j.1)) (Measure.pi fun _ : Fin k ↦ ν)
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  iIndepFun.hasLaw_pi (fun j ↦ ⟨(measurable_pi_apply (a + j.1)).aemeasurable,
    Measure.infinitePi_map_eval _ _⟩)
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).precomp
      fun _ _ h ↦ by ext; exact add_left_cancel h)

/-- Increment stationarity of `quasiProcess N` for arbitrary start time `s ≥ 0` and grid step
`k / 2^N` (`k : ℕ`). -/
theorem quasiProcess_map_sub_add_grid (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (s : ℝ≥0) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map
        (fun ξ ↦ quasiProcess N ((s : ℝ) + (k : ℝ) / (2 : ℝ) ^ N) ξ - quasiProcess N (s : ℝ) ξ) =
      (Measure.infinitePi fun _ : ℕ ↦ ν).map (quasiProcess N ((k : ℝ) / (2 : ℝ) ^ N)) := by
  let a : ℕ := ⌊(2 : ℝ) ^ N * (s : ℝ)⌋₊
  let S : (Fin k → ℝ) → ℝ := fun v ↦ ∑ j : Fin k, v j
  have hS : Measurable S := Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j
  have hlhs_eq : (fun ξ ↦ quasiProcess N ((s : ℝ) + (k : ℝ) / (2 : ℝ) ^ N) ξ -
      quasiProcess N (s : ℝ) ξ) = S ∘ (fun ξ (j : Fin k) ↦ ξ (a + j.1)) := by
    ext ξ
    have hfl : ⌊(2 : ℝ) ^ N * ((s : ℝ) + (k : ℝ) / (2 : ℝ) ^ N)⌋₊ = a + k := by
      rw [mul_add, mul_div_cancel₀ _ (by positivity)]; exact Nat.floor_add_natCast (by positivity) k
    simp only [quasiProcess_def, max_eq_left (by positivity : 0 ≤ (s : ℝ) + (k : ℝ) / (2 : ℝ) ^ N),
      max_eq_left (NNReal.coe_nonneg s), hfl]
    rw [← Finset.sum_range_add_sum_Ico ξ (Nat.le_add_right a k), add_sub_cancel_left]
    change ∑ r ∈ Finset.Ico a (a + k), ξ r = ∑ j : Fin k, ξ (a + j.1)
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
    exact (Fin.sum_univ_eq_sum_range (fun r ↦ ξ (a + r)) k).symm
  have hrhs_eq : quasiProcess N ((k : ℝ) / (2 : ℝ) ^ N) =
      S ∘ (fun ξ (j : Fin k) ↦ ξ (0 + j.1)) := by
    ext ξ; rw [quasiProcess_grid, Function.comp_apply]
    simpa [S] using (Fin.sum_univ_eq_sum_range ξ k).symm
  rw [hlhs_eq, hrhs_eq,
    ← Measure.map_map hS (Measurable.of_eval fun j ↦ measurable_pi_apply (a + j.1)),
    ← Measure.map_map hS (Measurable.of_eval fun j ↦ measurable_pi_apply (0 + j.1)),
    (hasLaw_fin_shift_infinitePi ν a k).map_eq, (hasLaw_fin_shift_infinitePi ν 0 k).map_eq]

/-- Grid-time stationary increments of `quasiProcess N`: for all `a ≤ b` in `ℕ`, the increment over
`[a / 2^N, b / 2^N]` has the same distribution as `quasiProcess N ((b - a) / 2^N)`. -/
theorem quasiProcess_map_sub_grid (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a b : ℕ} (hab : a ≤ b) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map
        (fun ξ ↦ quasiProcess N ((b : ℝ) / (2 : ℝ) ^ N) ξ -
          quasiProcess N ((a : ℝ) / (2 : ℝ) ^ N) ξ) =
      (Measure.infinitePi fun _ : ℕ ↦ ν).map
        (quasiProcess N ((b : ℝ) / (2 : ℝ) ^ N - (a : ℝ) / (2 : ℝ) ^ N)) := by
  have heq : (b : ℝ) / (2 : ℝ) ^ N =
      ((a : ℝ≥0) / (2 : ℝ≥0) ^ N : ℝ≥0) + ((b - a : ℕ) : ℝ) / (2 : ℝ) ^ N := by
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_sub hab]
    ring
  rw [show (b : ℝ) / (2 : ℝ) ^ N - (a : ℝ) / (2 : ℝ) ^ N = ((b - a : ℕ) : ℝ) / (2 : ℝ) ^ N by
    rw [Nat.cast_sub hab]; ring]
  simpa [heq] using quasiProcess_map_sub_add_grid N ν ((a : ℝ≥0) / (2 : ℝ≥0) ^ N) (b - a)

theorem quasiProcess_identDistrib_sub_grid (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a b : ℕ} (hab : a ≤ b) :
    IdentDistrib
      (fun ξ ↦ quasiProcess N ((b : ℝ) / (2 : ℝ) ^ N) ξ -
        quasiProcess N ((a : ℝ) / (2 : ℝ) ^ N) ξ)
      (quasiProcess N ((b : ℝ) / (2 : ℝ) ^ N - (a : ℝ) / (2 : ℝ) ^ N))
      (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  ⟨((measurable_quasiProcess N _).sub (measurable_quasiProcess N _)).aemeasurable,
    (measurable_quasiProcess N _).aemeasurable, quasiProcess_map_sub_grid N ν hab⟩

section LevyQuasiBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}

/-- The `SkorokhodSpace ℝ`-valued sample path associated to a real càdlàg Lévy process `X`. -/
def levyPath (hX : IsLevyProcess P X) (ω : Ω) : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ X (t : ℝ) ω, hX.isCadlag ω⟩

lemma levyPath_def (hX : IsLevyProcess P X) (ω : Ω) :
    levyPath hX ω = ⟨fun t : ℝ≥0 ↦ X (t : ℝ) ω, hX.isCadlag ω⟩ := rfl

@[simp, grind =] lemma levyPath_apply (hX : IsLevyProcess P X) (ω : Ω) (t : ℝ≥0) :
    levyPath hX ω t = X (t : ℝ) ω := rfl

lemma levyPath_zero (hX : IsLevyProcess P X) (ω : Ω) : levyPath hX ω 0 = 0 :=
  hX.zero_apply ω

@[fun_prop] theorem measurable_levyPath (hX : IsLevyProcess P X) : Measurable (levyPath hX) :=
  measurable_to_skorokhodSpace fun t ↦ hX.measurable_eval t.2

/-- **Exact law equality** between the canonical i.i.d.-increment quasi-process `quasiProcessPath N`
under `Measure.infinitePi (fun _ ↦ P.map (X (1 / 2^N)))` and the dyadic step approximation
`stepApprox N ∘ levyPath hX` of a real càdlàg Lévy process `X` under `P`. -/
theorem map_quasiProcessPath_eq_map_stepApprox (hX : IsLevyProcess P X) (N : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ P.map (X (1 / (2 : ℝ) ^ N))).map (quasiProcessPath N) =
      P.map (fun ω ↦ stepApprox N (levyPath hX ω)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let ν : Measure ℝ := P.map (X (1 / (2 : ℝ) ^ N))
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable_eval (by positivity)).aemeasurable).mpr
      inferInstance
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  refine measure_eq_of_map_eval fun m t ↦ ?_
  have hev : Measurable (fun (f : SkorokhodSpace ℝ) (i : Fin m) ↦ f (t i)) :=
    Measurable.of_eval fun i ↦ measurable_eval (t i)
  rw [← Function.comp_def (stepApprox N),
    Measure.map_map hev (measurable_quasiProcessPath N),
    Measure.map_map hev ((measurable_stepApprox N).comp (measurable_levyPath hX))]
  let k (i : Fin m) : ℕ := ⌊(2 : ℝ) ^ N * (t i : ℝ)⌋₊
  let K : ℕ := Finset.univ.sup k
  have hk_le : ∀ i : Fin m, k i ≤ K := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let Φ (v : Fin K → ℝ) (i : Fin m) : ℝ := ∑ j : Fin (k i), v ⟨j.1, j.2.trans_le (hk_le i)⟩
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ Finset.measurable_fun_sum _ fun _ _ ↦
    measurable_pi_apply _
  let incrQ (ξ : ℕ → ℝ) (j : Fin K) : ℝ := ξ j.1
  let τ : Fin (K + 1) → ℝ≥0 := fun j ↦ (j : ℝ≥0) / (2 : ℝ≥0) ^ N
  have hτ_mono : Monotone τ := fun _ _ hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  let incrP (ω : Ω) (j : Fin K) : ℝ := X (τ j.succ : ℝ) ω - X (τ j.castSucc : ℝ) ω
  have hlawQ : HasLaw incrQ (Measure.pi fun _ : Fin K ↦ ν) Q := by
    simpa [incrQ] using hasLaw_fin_shift_infinitePi ν 0 K
  have hlawP : HasLaw incrP (Measure.pi fun _ : Fin K ↦ ν) P := by
    refine iIndepFun.hasLaw_pi (fun j ↦ ?_) (hX.hasIndepIncrements K τ hτ_mono)
    refine ⟨((hX.measurable_eval (τ j.succ).2).sub (hX.measurable_eval (τ j.castSucc).2)
      ).aemeasurable, ?_⟩
    have hdiff : (τ j.succ : ℝ) - (τ j.castSucc : ℝ) = 1 / (2 : ℝ) ^ N := by
      dsimp only [τ]; rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
        NNReal.coe_pow, NNReal.coe_ofNat, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
        Nat.cast_one]; ring
    simpa [ν, hdiff, one_div] using
      hX.map_sub_eq (τ j.castSucc).2 (hτ_mono (Fin.castSucc_le_succ j))
  have hQ_eq : (fun ξ (i : Fin m) ↦ quasiProcessPath N ξ (t i)) = Φ ∘ incrQ := by
    ext ξ i
    simp only [Function.comp_apply, quasiProcessPath_apply, quasiProcess_def,
      max_eq_left (NNReal.coe_nonneg (t i))]
    exact (Fin.sum_univ_eq_sum_range ξ (k i)).symm
  have hP_eq : (fun ω (i : Fin m) ↦ (stepApprox N ∘ levyPath hX) ω (t i)) = Φ ∘ incrP := by
    ext ω i
    rw [Function.comp_apply, Function.comp_apply, stepApprox_apply, levyPath_apply]
    have hsum : ∑ r ∈ Finset.range (k i),
        (X (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω - X ((r : ℝ) / (2 : ℝ) ^ N) ω) =
        X ((k i : ℝ) / (2 : ℝ) ^ N) ω := by
      simpa [hX.zero_apply ω] using
        Finset.sum_range_sub (fun r ↦ X ((r : ℝ) / (2 : ℝ) ^ N) ω) (k i)
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, ← hsum,
      ← Fin.sum_univ_eq_sum_range (f := fun r ↦
        X (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω - X ((r : ℝ) / (2 : ℝ) ^ N) ω) (k i)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [incrP, τ, Fin.val_succ, Fin.val_castSucc]
  change Q.map (fun ξ i ↦ quasiProcessPath N ξ (t i)) =
    P.map (fun ω i ↦ (stepApprox N ∘ levyPath hX) ω (t i))
  rw [hQ_eq, hP_eq, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hlawQ.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hlawP.aemeasurable,
    hlawQ.map_eq, hlawP.map_eq]

/-- Exact `IdentDistrib` between the canonical dyadic quasi-process path `quasiProcessPath N` and
`stepApprox N ∘ levyPath hX`. -/
theorem identDistrib_quasiProcessPath_stepApprox (hX : IsLevyProcess P X) (N : ℕ) :
    IdentDistrib (quasiProcessPath N) (fun ω ↦ stepApprox N (levyPath hX ω))
      (Measure.infinitePi fun _ : ℕ ↦ P.map (X (1 / (2 : ℝ) ^ N))) P :=
  ⟨(measurable_quasiProcessPath N).aemeasurable,
    ((measurable_stepApprox N).comp (measurable_levyPath hX)).aemeasurable,
    map_quasiProcessPath_eq_map_stepApprox hX N⟩

/-- **Weak convergence (`TendstoInDistribution` form) of the dyadic i.i.d.-increment
quasi-process to any real càdlàg Lévy process `X`**. -/
theorem tendstoInDistribution_quasiProcessPath [IsProbabilityMeasure P] (hX : IsLevyProcess P X)
    {ν : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (ν N)]
    (hν : ∀ N, ν N = P.map (X (1 / (2 : ℝ) ^ N))) :
    TendstoInDistribution (fun N ↦ quasiProcessPath N) atTop (levyPath hX)
      (fun N ↦ Measure.infinitePi fun _ : ℕ ↦ ν N) P := by
  have hstep :=
    (tendstoInDistribution_stepApprox_limit (P' := P)
      (measurable_levyPath hX).aemeasurable).tendsto
  refine ⟨fun N ↦ (measurable_quasiProcessPath N).aemeasurable,
    (measurable_levyPath hX).aemeasurable, hstep.congr fun N ↦ ?_⟩
  refine ProbabilityMeasure.toMeasure_injective ?_
  simp only [ProbabilityMeasure.coe_mk, hν N, Function.comp_def]
  exact (map_quasiProcessPath_eq_map_stepApprox hX N).symm

/-- **Weak convergence (`ProbabilityMeasure` form) of the dyadic i.i.d.-increment quasi-process
to any real càdlàg Lévy process `X`** in `(SkorokhodSpace ℝ, J_1)`. -/
theorem tendsto_map_quasiProcessPath (hX : IsLevyProcess P X)
    (hprob : ∀ N, IsProbabilityMeasure
      ((Measure.infinitePi fun _ : ℕ ↦ P.map (X (1 / (2 : ℝ) ^ N))).map
        (quasiProcessPath N)) := fun N ↦
      have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
      have _ : IsProbabilityMeasure (P.map (X (1 / (2 : ℝ) ^ N))) :=
        (Measure.isProbabilityMeasure_map_iff (hX.measurable_eval (by positivity)).aemeasurable).mpr
          inferInstance
      (Measure.isProbabilityMeasure_map_iff (measurable_quasiProcessPath N).aemeasurable).mpr
        inferInstance)
    (hlevy : IsProbabilityMeasure (P.map (levyPath hX)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_levyPath hX).aemeasurable).mpr
        hX.isProbabilityMeasure) :
    Tendsto
      (fun N ↦ @Measure.toProbabilityMeasure _ _
        ((Measure.infinitePi fun _ : ℕ ↦ P.map (X (1 / (2 : ℝ) ^ N))).map (quasiProcessPath N))
        (hprob N))
      atTop (𝓝 (@Measure.toProbabilityMeasure _ _ (P.map (levyPath hX)) hlevy)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine ((tendstoInDistribution_stepApprox_limit (P' := P)
    (measurable_levyPath hX).aemeasurable).tendsto).congr fun N ↦
    ProbabilityMeasure.toMeasure_injective ?_
  simpa only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk, Function.comp_def] using
    (map_quasiProcessPath_eq_map_stepApprox hX N).symm

end LevyQuasiBridge

section Witness

/-- Non-vacuity witness: applying the canonical quasi-process construction to `unitPoissonProcess`
yields a nontrivial jump process (positive mass at value `1` at time `1 / 2`) whose canonical
dyadic law matches `stepApprox N` and converges in distribution in `SkorokhodSpace ℝ` to
`unitPoissonProcess`. -/
theorem exists_quasiProcessPath_unitPoissonProcess :
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
    let hX : IsLevyProcess P unitPoissonProcess :=
      (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).isLevyProcess
    let Q (N : ℕ) :=
      Measure.infinitePi fun _ : ℕ ↦ P.map (unitPoissonProcess (1 / (2 : ℝ) ^ N))
    0 < Q 1 {ξ | quasiProcessPath 1 ξ (1 / 2 : ℝ≥0) = 1} ∧
      (∀ N : ℕ, (Q N).map (quasiProcessPath N) = P.map (fun ω ↦ stepApprox N (levyPath hX ω))) ∧
      ((∀ N, IsProbabilityMeasure (P.map (unitPoissonProcess (1 / (2 : ℝ) ^ N)))) →
        IsProbabilityMeasure P →
        TendstoInDistribution (fun N ↦ quasiProcessPath N) atTop (levyPath hX) Q P) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  let hX : IsLevyProcess P unitPoissonProcess :=
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).isLevyProcess
  let Q (N : ℕ) := Measure.infinitePi fun _ : ℕ ↦ P.map (unitPoissonProcess (1 / (2 : ℝ) ^ N))
  have h1 : Q 1 {ξ | quasiProcessPath 1 ξ (1 / 2 : ℝ≥0) = 1} =
      P {ω | unitPoissonProcess (1 / 2) ω = 1} := by
    have hmap := congrArg (fun μ : Measure (SkorokhodSpace ℝ) ↦ μ {f | f (1 / 2 : ℝ≥0) = 1})
      (map_quasiProcessPath_eq_map_stepApprox hX 1)
    have hsm : MeasurableSet {f : SkorokhodSpace ℝ | f (1 / 2 : ℝ≥0) = 1} :=
      (measurable_eval (1 / 2 : ℝ≥0)) (measurableSet_singleton 1)
    rw [Measure.map_apply (measurable_quasiProcessPath 1) hsm,
      Measure.map_apply (by fun_prop : Measurable (fun ω ↦ stepApprox 1 (levyPath hX ω))) hsm]
      at hmap
    have h_step_half : ∀ ω : Measure (ℝ × ℝ),
        stepApprox 1 (levyPath hX ω) (1 / 2 : ℝ≥0) = unitPoissonProcess (1 / 2) ω := fun ω ↦ by
      have heq : ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 1 = (1 / 2 : ℝ≥0) := by norm_num
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [← hhalf, ← levyPath_apply hX ω (1 / 2 : ℝ≥0), ← heq, stepApprox_grid]
    dsimp only [Q]
    simpa only [Set.preimage, mem_ofPred_eq, h_step_half] using hmap
  exact ⟨h1 ▸ unitPoissonLaw_half_eq_one_pos,
    fun N ↦ map_quasiProcessPath_eq_map_stepApprox hX N,
    fun _ hP ↦ by
      have _ : IsProbabilityMeasure P := hP
      exact tendstoInDistribution_quasiProcessPath hX (fun _ ↦ rfl)⟩

end Witness

end QuasiProcess

end ProbabilityTheory.SkorokhodSpace
