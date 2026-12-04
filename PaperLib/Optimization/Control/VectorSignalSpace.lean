module

public import PaperLib.Optimization.Control.IntegralQuadratic.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Vector $\mathcal{L}_2$ and Extended $\mathcal{L}_{2e}$ Signal Spaces

Canonical Hilbert space $\mathcal{L}_2([0, \infty), \mathbb{R}^\iota)$ realized via
`MeasureTheory.Lp`, truncation operators $P_T$, the extended vector signal space
$\mathcal{L}_{2e}([0, \infty), \mathbb{R}^\iota)$ with its bounded-truncation $\mathcal{L}_2$
characterization, causal operators and unique causal extensions with preserved incremental and
non-incremental gains, and closed coordinate subspaces $\mathcal{L}_2([0, \infty), \mathbb{R}^q)
\hookrightarrow \mathcal{L}_2([0, \infty), \mathbb{R}^p)$ via isometric coordinate embeddings
and projections.

## Main declarations

- **Canonical Hilbert space & truncation**: `Dynamics.halfLineMeasure`, `Dynamics.VectorL2`,
  `Dynamics.isVecL2Signal_coeFn`, `Dynamics.norm_eq_vecL2Norm`, `Dynamics.truncL2`,
  `Dynamics.norm_truncL2_le`, `Dynamics.truncL2_truncL2`, `Dynamics.tendsto_truncL2_atTop`.
- **Extended space & $\mathcal{L}_2$ characterization**: `Dynamics.IsExtendedVecL2`,
  `Dynamics.extendedVectorL2Submodule`, `Dynamics.ExtendedVectorL2`, `Dynamics.toExtended`,
  `Dynamics.toExtended_injective`, `Dynamics.truncExt`, `Dynamics.truncExt_toExtended`,
  `Dynamics.eq_of_forall_truncExt_eq`, `Dynamics.mem_range_toExtended_iff_bdd`.
- **Causality, causal extensions & gains**: `Dynamics.IsCausalOnL2`, `Dynamics.IsCausalOnExt`,
  `Dynamics.causalExt`, `Dynamics.truncExt_causalExt`, `Dynamics.causalExt_toExtended`,
  `Dynamics.isCausalOnExt_causalExt`, `Dynamics.causalExt_unique`, `Dynamics.incGain`,
  `Dynamics.nonIncGain`, `Dynamics.extIncGain`, `Dynamics.extNonIncGain`,
  `Dynamics.incGain_causalExt_eq`, `Dynamics.nonIncGain_causalExt_eq`.
- **Coordinate subspaces & isometric embeddings**: `Dynamics.coordSubspace`,
  `Dynamics.isClosed_coordSubspace`, `Dynamics.vecInject`, `Dynamics.vecProject`,
  `Dynamics.vecInjectEquiv`, `Dynamics.vecProjectEquiv`, `Dynamics.vecProject_comp_vecInject`,
  `Dynamics.range_vecInject`, `Dynamics.truncL2_vecInject`, `Dynamics.truncL2_vecProject`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### 1. Canonical Hilbert space `VectorL2`, `IsVecL2Signal` bridge, and `truncL2` -/

section VectorL2Space

/-- Half-line Lebesgue measure $\lambda|_{[0, \infty)}$ on $\mathbb{R}$. -/
abbrev halfLineMeasure : Measure ℝ := MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))

theorem halfLineMeasure_def :
    halfLineMeasure = MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)) := by rfl

/-- Canonical Hilbert space $\mathcal{L}_2([0, \infty), \mathbb{R}^\iota)$ of square-integrable
$\mathbb{R}^\iota$-valued signals on $[0, \infty)$. -/
abbrev VectorL2 (ι : Type*) [Fintype ι] : Type _ :=
  MeasureTheory.Lp (EuclideanSpace ℝ ι) 2 halfLineMeasure

private lemma indicator_Iic_nonpos_ae_zero {E : Type*} [Zero E] {T : ℝ} (hT : T ≤ 0)
    (f : ℝ → E) : (Set.Iic T).indicator f =ᵐ[halfLineMeasure] 0 := by
  have hzero : halfLineMeasure {0} = 0 := by
    rw [halfLineMeasure, Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h_ae : ∀ᵐ t ∂halfLineMeasure, t ≠ 0 := ae_iff.mpr (by simp [hzero])
  filter_upwards [ae_restrict_mem measurableSet_Ici, h_ae] with t ht0 htne
  have hnot : t ∉ Set.Iic T := fun hle ↦ htne (le_antisymm (hle.trans hT) ht0)
  simp [Set.indicator_of_notMem hnot]

section Bridge

private lemma aestronglyMeasurable_euclideanSpace_iff {ι : Type*}
    {f : ℝ → EuclideanSpace ℝ ι} :
    AEStronglyMeasurable f halfLineMeasure ↔
      AEStronglyMeasurable (fun t i ↦ f t i) halfLineMeasure := by
  constructor
  · exact fun hf ↦ (EuclideanSpace.equiv ι ℝ).continuous.comp_aestronglyMeasurable hf
  · intro hf
    have hcomp : f = (EuclideanSpace.equiv ι ℝ).symm ∘ (fun t i ↦ f t i) := by ext t i; rfl
    rw [hcomp]
    exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp_aestronglyMeasurable hf

variable {ι : Type*} [Fintype ι]

private lemma eLpNorm_two_eq_vecL2EnergySq_rpow {f : ℝ → EuclideanSpace ℝ ι}
    (hf : AEStronglyMeasurable f halfLineMeasure) :
    eLpNorm f 2 halfLineMeasure =
      (vecL2EnergySq (fun t i ↦ f t i)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  congr 1
  simp only [ENNReal.toReal_ofNat, vecL2EnergySq_def]
  refine lintegral_congr fun t ↦ ?_
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
    EuclideanSpace.norm_sq_eq]
  simp [vecNormSq_def, Real.norm_eq_abs, sq_abs]

/-- A signal `f : ℝ → EuclideanSpace ℝ ι` belongs to `MemLp f 2 halfLineMeasure` if and only if
its coordinate representation `fun t i ↦ f t i` satisfies `IsVecL2Signal`. -/
theorem memLp_iff_isVecL2Signal {f : ℝ → EuclideanSpace ℝ ι} :
    MemLp f 2 halfLineMeasure ↔ IsVecL2Signal (fun t i ↦ f t i) := by
  rw [isVecL2Signal_iff]
  constructor
  · intro h
    refine ⟨aestronglyMeasurable_euclideanSpace_iff.mp h.aestronglyMeasurable, ?_⟩
    have h2 := h.eLpNorm_lt_top
    rw [eLpNorm_two_eq_vecL2EnergySq_rpow h.aestronglyMeasurable] at h2
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h2
  · rintro ⟨hf_meas, hf_fin⟩
    have hf_meas' : AEStronglyMeasurable f halfLineMeasure :=
      aestronglyMeasurable_euclideanSpace_iff.mpr hf_meas
    rw [MemLp, eLpNorm_two_eq_vecL2EnergySq_rpow hf_meas']
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf_fin.ne

/-- Every element `u : VectorL2 ι` has coordinate representative satisfying `IsVecL2Signal`. -/
theorem isVecL2Signal_coeFn (u : VectorL2 ι) : IsVecL2Signal (fun t i ↦ u t i) :=
  memLp_iff_isVecL2Signal.mp (Lp.memLp u)

/-- The canonical `Lp` norm on `VectorL2 ι` agrees with `vecL2Norm` of its representative. -/
theorem norm_eq_vecL2Norm (u : VectorL2 ι) :
    ‖u‖ = vecL2Norm (fun t i ↦ u t i) := by
  rw [Lp.norm_def, eLpNorm_two_eq_vecL2EnergySq_rpow (Lp.aestronglyMeasurable u),
    ← ENNReal.toReal_rpow, vecL2Norm_def, Real.sqrt_eq_rpow]

/-- The squared `Lp` norm on `VectorL2 ι` equals the real part of `vecL2EnergySq`. -/
theorem sq_norm_eq_vecL2EnergySq (u : VectorL2 ι) :
    ‖u‖ ^ 2 = (vecL2EnergySq (fun t i ↦ u t i)).toReal := by
  rw [norm_eq_vecL2Norm, sq_vecL2Norm]

end Bridge

section TruncL2

variable {ι : Type*} [Fintype ι]

private lemma truncL2_fun_memLp (T : ℝ) (u : VectorL2 ι) :
    MemLp ((Set.Iic T).indicator u) 2 halfLineMeasure :=
  (Lp.memLp u).indicator (measurableSet_Iic (a := T)).nullMeasurableSet

private noncomputable def truncL2Fun (T : ℝ) (u : VectorL2 ι) : VectorL2 ι :=
  MemLp.toLp ((Set.Iic T).indicator u) (truncL2_fun_memLp T u)

private lemma truncL2Fun_coeFn_ae (T : ℝ) (u : VectorL2 ι) :
    (truncL2Fun T u : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure] (Set.Iic T).indicator u :=
  MemLp.coeFn_toLp (truncL2_fun_memLp T u)

private lemma truncL2Fun_add (T : ℝ) (u v : VectorL2 ι) :
    truncL2Fun T (u + v) = truncL2Fun T u + truncL2Fun T v := by
  refine Lp.ext ?_
  have h1 := truncL2Fun_coeFn_ae T (u + v)
  have h2 : (⇑(truncL2Fun T u + truncL2Fun T v) : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure]
      (Set.Iic T).indicator u + (Set.Iic T).indicator v :=
    (Lp.coeFn_add _ _).trans ((truncL2Fun_coeFn_ae T u).add (truncL2Fun_coeFn_ae T v))
  have h3 : (Set.Iic T).indicator ⇑(u + v) =ᵐ[halfLineMeasure]
      (Set.Iic T).indicator u + (Set.Iic T).indicator v := by
    filter_upwards [Lp.coeFn_add u v] with t ht
    simp only [Set.indicator_apply, Pi.add_apply]
    split_ifs
    · exact ht
    · simp
  exact h1.trans (h3.trans h2.symm)

private lemma truncL2Fun_smul (T : ℝ) (c : ℝ) (u : VectorL2 ι) :
    truncL2Fun T (c • u) = c • truncL2Fun T u := by
  refine Lp.ext ?_
  have h1 := truncL2Fun_coeFn_ae T (c • u)
  have h2 : (⇑(c • truncL2Fun T u) : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure]
      c • (Set.Iic T).indicator u :=
    (Lp.coeFn_smul c (truncL2Fun T u)).trans ((truncL2Fun_coeFn_ae T u).const_smul c)
  have h3 : (Set.Iic T).indicator ⇑(c • u) =ᵐ[halfLineMeasure]
      c • (Set.Iic T).indicator u := by
    filter_upwards [Lp.coeFn_smul c u] with t ht
    simp only [Set.indicator_apply, Pi.smul_apply]
    split_ifs
    · exact ht
    · simp
  exact h1.trans (h3.trans h2.symm)

private lemma norm_truncL2Fun_le (T : ℝ) (u : VectorL2 ι) :
    ‖truncL2Fun T u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne ?_
  rw [eLpNorm_congr_ae (truncL2Fun_coeFn_ae T u)]
  exact eLpNorm_indicator_le _ (measurableSet_Iic (a := T)).nullMeasurableSet

/-- Finite-horizon truncation operator $P_T : \mathcal{L}_2([0, \infty), \mathbb{R}^\iota) \to
\mathcal{L}_2([0, \infty), \mathbb{R}^\iota)$ restricting a signal to $(-\infty, T]$. -/
def truncL2 (T : ℝ) : VectorL2 ι →L[ℝ] VectorL2 ι :=
  LinearMap.mkContinuous
    { toFun := truncL2Fun T
      map_add' := truncL2Fun_add T
      map_smul' := truncL2Fun_smul T }
    1
    (fun u ↦ by simpa using norm_truncL2Fun_le T u)

theorem truncL2_def (T : ℝ) (u : VectorL2 ι) :
    truncL2 T u =
      MemLp.toLp ((Set.Iic T).indicator u)
        ((Lp.memLp u).indicator (measurableSet_Iic (a := T)).nullMeasurableSet) := by rfl

/-- Almost-everywhere representative of `truncL2 T u` on `[0, ∞)`. -/
theorem truncL2_coeFn_ae (T : ℝ) (u : VectorL2 ι) :
    (truncL2 T u : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure] (Set.Iic T).indicator u :=
  truncL2Fun_coeFn_ae T u

/-- Truncation is contractive: `‖truncL2 T u‖ ≤ ‖u‖`. -/
theorem norm_truncL2_le (T : ℝ) (u : VectorL2 ι) : ‖truncL2 T u‖ ≤ ‖u‖ :=
  norm_truncL2Fun_le T u

/-- Operator norm bound `‖truncL2 T‖ ≤ 1`. -/
theorem opNorm_truncL2_le (T : ℝ) :
    ‖(truncL2 T : VectorL2 ι →L[ℝ] VectorL2 ι)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For `T ≤ 0`, `truncL2 T u = 0` because `[0, ∞) ∩ (-∞, T]` has measure zero. -/
theorem truncL2_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) (u : VectorL2 ι) :
    truncL2 T u = 0 :=
  Lp.ext ((truncL2_coeFn_ae T u).trans
    ((indicator_Iic_nonpos_ae_zero hT u).trans (Lp.coeFn_zero _ _ _).symm))

@[simp, grind =]
theorem truncL2_zero_right (u : VectorL2 ι) : truncL2 0 u = 0 :=
  truncL2_eq_zero_of_nonpos le_rfl u

/-- Semigroup composition property $P_T \circ P_S = P_{\min(T, S)}$. -/
@[simp, grind =]
theorem truncL2_truncL2 (T S : ℝ) (u : VectorL2 ι) :
    truncL2 T (truncL2 S u) = truncL2 (min T S) u := by
  refine Lp.ext ?_
  have h1 : (truncL2 T (truncL2 S u) : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure]
      (Set.Iic T).indicator ((Set.Iic S).indicator u) := by
    refine (truncL2_coeFn_ae T _).trans ?_
    filter_upwards [truncL2_coeFn_ae S u] with t ht
    simp only [Set.indicator_apply]
    split_ifs <;> simp_all
  rw [Set.indicator_indicator, Set.Iic_inter_Iic] at h1
  exact h1.trans (truncL2_coeFn_ae (min T S) u).symm

/-- Composition identity `truncL2 T ∘L truncL2 S = truncL2 (min T S)` as bounded operators. -/
theorem truncL2_comp_truncL2 (T S : ℝ) :
    (truncL2 T : VectorL2 ι →L[ℝ] VectorL2 ι).comp (truncL2 S) = truncL2 (min T S) :=
  ContinuousLinearMap.ext (truncL2_truncL2 T S)

/-- Specialization of `truncL2_truncL2` for `T ≤ S`. -/
theorem truncL2_truncL2_of_le {T S : ℝ} (hTS : T ≤ S) (u : VectorL2 ι) :
    truncL2 T (truncL2 S u) = truncL2 T u := by
  rw [truncL2_truncL2, min_eq_left hTS]

/-- Truncation norms increase monotonically with horizon:
`T ≤ S → ‖truncL2 T u‖ ≤ ‖truncL2 S u‖`. -/
theorem norm_truncL2_mono {T S : ℝ} (hTS : T ≤ S) (u : VectorL2 ι) :
    ‖truncL2 T u‖ ≤ ‖truncL2 S u‖ := by
  rw [← truncL2_truncL2_of_le hTS u]
  exact norm_truncL2_le T (truncL2 S u)

/-- Every `VectorL2 ι` signal is the `L2` limit of its truncations as `T → ∞`. -/
theorem tendsto_truncL2_atTop (u : VectorL2 ι) :
    Tendsto (fun T : ℝ ↦ truncL2 T u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let F : ℝ → ℝ≥0∞ := fun T ↦
    ∫⁻ t, (Set.Ioi T).indicator (fun s ↦ ‖u s‖ₑ ^ (2 : ℝ)) t ∂halfLineMeasure
  have h_diff_eLp : ∀ T : ℝ,
      eLpNorm (⇑(truncL2 T u - u)) 2 halfLineMeasure ^ (2 : ℝ) = F T := by
    intro T
    have h_ae : (⇑(truncL2 T u - u)) =ᵐ[halfLineMeasure]
        (Set.Ioi T).indicator (fun s ↦ -(u s)) := by
      refine (Lp.coeFn_sub (truncL2 T u) u).trans ?_
      filter_upwards [truncL2_coeFn_ae T u] with t ht
      simp only [Pi.sub_apply, ht]
      by_cases hle : t ≤ T <;> simp [hle, not_lt.mpr, not_le.mp]
    rw [eLpNorm_congr_ae h_ae]
    have hmeas : AEStronglyMeasurable ((Set.Ioi T).indicator (fun s ↦ -(u s))) halfLineMeasure :=
      ((Lp.aestronglyMeasurable u).neg).indicator measurableSet_Ioi
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Ioi]
    split_ifs <;> simp
  have hF_anti : Antitone F := fun T S hTS ↦ lintegral_mono fun t ↦
    Set.indicator_le_indicator_of_subset (Set.Ioi_subset_Ioi hTS) (fun _ ↦ bot_le) t
  have hbound_fin : ∫⁻ t, ‖u t‖ₑ ^ (2 : ℝ) ∂halfLineMeasure ≠ ⊤ := by
    have h_eLp : eLpNorm u 2 halfLineMeasure ^ (2 : ℝ) =
        ∫⁻ t, ‖u t‖ₑ ^ (2 : ℝ) ∂halfLineMeasure := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable u)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    rw [← h_eLp]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_lt_top u).ne).ne
  have hF_nat : Tendsto (fun n : ℕ ↦ F n) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂halfLineMeasure by simp]
    refine tendsto_lintegral_of_dominated_convergence' (fun t ↦ ‖u t‖ₑ ^ (2 : ℝ))
      (fun n ↦ ((Lp.aestronglyMeasurable u).eNorm.pow_const 2).indicator measurableSet_Ioi)
      (fun n ↦ Eventually.of_forall fun t ↦ Set.indicator_le_self _ _ t)
      hbound_fin (Eventually.of_forall fun t ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt t
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hnot : t ∉ Set.Ioi (n : ℝ) := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hn))
    exact Set.indicator_of_notMem hnot _
  have hF_real : Tendsto F atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hF_nat) ε hε
    exact ⟨N, fun T hT ↦ (hF_anti hT).trans (hN N le_rfl)⟩
  have hnorm_sq : Tendsto (fun T : ℝ ↦ ‖truncL2 T u - u‖ ^ 2) atTop (𝓝 0) := by
    have h_eq : (fun T : ℝ ↦ ‖truncL2 T u - u‖ ^ 2) = ENNReal.toReal ∘ F := by
      ext T; simp only [Function.comp_apply]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, ← ENNReal.rpow_two, h_diff_eLp T]
    rw [h_eq]
    simpa using (ENNReal.tendsto_toReal (by simp)).comp hF_real
  have h_eq : (fun T : ℝ ↦ ‖truncL2 T u - u‖) = (fun x : ℝ ↦ Real.sqrt x) ∘
      (fun T : ℝ ↦ ‖truncL2 T u - u‖ ^ 2) := by
    ext T; exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h_eq]
  simpa using (Real.continuous_sqrt.tendsto 0).comp hnorm_sq

/-- Truncation norms converge to `‖u‖` as `T → ∞`. -/
theorem tendsto_norm_truncL2_atTop (u : VectorL2 ι) :
    Tendsto (fun T : ℝ ↦ ‖truncL2 T u‖) atTop (𝓝 ‖u‖) :=
  (continuous_norm.tendsto u).comp (tendsto_truncL2_atTop u)

end TruncL2

end VectorL2Space

/-! ### 2. Extended space `ExtendedVectorL2`, truncations, and bounded-truncation theorem -/

section ExtendedVectorL2Space

section ExtendedDef

variable {ι : Type*} [Fintype ι]

/-- Membership predicate for the extended signal space $\mathcal{L}_{2e}([0, \infty),
\mathbb{R}^\iota)$: every finite-horizon truncation $(-\infty, T]$ ($T \ge 0$) belongs to
$\mathcal{L}_2$. -/
def IsExtendedVecL2 (u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) : Prop :=
  ∀ T : ℝ, 0 ≤ T → MemLp ((Set.Iic T).indicator u) 2 halfLineMeasure

theorem isExtendedVecL2_def (u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) :
    IsExtendedVecL2 u ↔ ∀ T : ℝ, 0 ≤ T → MemLp ((Set.Iic T).indicator u) 2 halfLineMeasure :=
  Iff.rfl

@[simp, grind =]
theorem isExtendedVecL2_iff (u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) :
    IsExtendedVecL2 u ↔ ∀ T : ℝ, 0 ≤ T → MemLp ((Set.Iic T).indicator u) 2 halfLineMeasure :=
  Iff.rfl

theorem isExtendedVecL2_zero :
    IsExtendedVecL2 (0 : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) := by
  intro T _
  refine (MemLp.zero (α := ℝ) (ε := EuclideanSpace ℝ ι) (p := 2)
    (μ := halfLineMeasure)).ae_eq ?_
  filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := EuclideanSpace ℝ ι)
    (μ := halfLineMeasure)] with t ht
  simp only [Set.indicator_apply, Pi.zero_apply]
  split_ifs
  · exact ht.symm
  · rfl

theorem IsExtendedVecL2.add {u v : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι}
    (hu : IsExtendedVecL2 u) (hv : IsExtendedVecL2 v) : IsExtendedVecL2 (u + v) := by
  intro T hT
  refine ((hu T hT).add (hv T hT)).ae_eq ?_
  filter_upwards [AEEqFun.coeFn_add u v] with t ht
  simp only [Set.indicator_apply, Pi.add_apply]
  split_ifs <;> simp [ht]

theorem IsExtendedVecL2.smul {u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι}
    (hu : IsExtendedVecL2 u) (c : ℝ) : IsExtendedVecL2 (c • u) := by
  intro T hT
  refine ((hu T hT).const_smul c).ae_eq ?_
  filter_upwards [AEEqFun.coeFn_smul c u] with t ht
  simp only [Set.indicator_apply, Pi.smul_apply]
  split_ifs <;> simp [ht]

theorem IsExtendedVecL2.neg {u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι}
    (hu : IsExtendedVecL2 u) : IsExtendedVecL2 (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

theorem IsExtendedVecL2.sub {u v : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι}
    (hu : IsExtendedVecL2 u) (hv : IsExtendedVecL2 v) : IsExtendedVecL2 (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

variable (ι) in
/-- $\mathbb{R}$-submodule $\mathcal{L}_{2e}([0, \infty), \mathbb{R}^\iota) \le
(\mathbb{R} \to_m \mathbb{R}^\iota)$ of extended locally square-integrable signals. -/
def extendedVectorL2Submodule :
    Submodule ℝ (ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) where
  carrier := {u | IsExtendedVecL2 u}
  add_mem' ha hb := ha.add hb
  zero_mem' := isExtendedVecL2_zero
  smul_mem' c _ hu := hu.smul c

@[simp, grind =]
theorem mem_extendedVectorL2Submodule_iff
    (u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) :
    u ∈ extendedVectorL2Submodule ι ↔ IsExtendedVecL2 u := by rfl

end ExtendedDef

/-- Canonical extended signal space $\mathcal{L}_{2e}([0, \infty), \mathbb{R}^\iota)$. -/
abbrev ExtendedVectorL2 (ι : Type*) [Fintype ι] : Type _ :=
  ↥(extendedVectorL2Submodule ι)

section ExtendedOps

variable {ι : Type*} [Fintype ι]

/-- Extensionality for `ExtendedVectorL2 ι` via almost-everywhere equality on `[0, ∞)`. -/
theorem ExtendedVectorL2.eq_of_ae_eq {u v : ExtendedVectorL2 ι}
    (h : (u.1 : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure] v.1) : u = v :=
  Subtype.ext (AEEqFun.ext h)

/-- Characterization of equality in `ExtendedVectorL2 ι` via almost-everywhere equality. -/
theorem ExtendedVectorL2.ae_eq_iff {u v : ExtendedVectorL2 ι} :
    u = v ↔ (u.1 : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure] v.1 :=
  ⟨fun h ↦ h ▸ EventuallyEq.rfl, ExtendedVectorL2.eq_of_ae_eq⟩

/-- Construct an element of `ExtendedVectorL2 ι` from a strongly measurable representative
whose truncations on `[0, T]` are square-integrable. -/
def ExtendedVectorL2.ofFun (f : ℝ → EuclideanSpace ℝ ι)
    (hf_meas : AEStronglyMeasurable f halfLineMeasure)
    (hf_loc : ∀ T : ℝ, 0 ≤ T → MemLp ((Set.Iic T).indicator f) 2 halfLineMeasure) :
    ExtendedVectorL2 ι :=
  ⟨AEEqFun.mk f hf_meas, fun T hT ↦ by
    refine (hf_loc T hT).ae_eq ?_
    filter_upwards [AEEqFun.coeFn_mk f hf_meas] with t ht
    simp only [Set.indicator_apply]
    split_ifs <;> simp [ht]⟩

theorem ExtendedVectorL2.ofFun_coeFn_ae (f : ℝ → EuclideanSpace ℝ ι)
    (hf_meas : AEStronglyMeasurable f halfLineMeasure)
    (hf_loc : ∀ T : ℝ, 0 ≤ T → MemLp ((Set.Iic T).indicator f) 2 halfLineMeasure) :
    ((ExtendedVectorL2.ofFun f hf_meas hf_loc).1 : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure] f :=
  AEEqFun.coeFn_mk f hf_meas

/-- Every extended signal `u : ExtendedVectorL2 ι` has `MemLp` truncation on `Set.Iic T` for
every `T : ℝ` (trivial on `T < 0`). -/
theorem ExtendedVectorL2.memLp_indicator (u : ExtendedVectorL2 ι) (T : ℝ) :
    MemLp ((Set.Iic T).indicator u.1) 2 halfLineMeasure := by
  rcases le_or_gt 0 T with hT | hT
  · exact u.2 T hT
  · exact (MemLp.zero (α := ℝ) (ε := EuclideanSpace ℝ ι) (p := 2)
      (μ := halfLineMeasure)).ae_eq (indicator_Iic_nonpos_ae_zero hT.le u.1).symm

/-- Canonical linear embedding $\mathcal{L}_2([0, \infty), \mathbb{R}^\iota) \hookrightarrow
\mathcal{L}_{2e}([0, \infty), \mathbb{R}^\iota)$. -/
def toExtended : VectorL2 ι →ₗ[ℝ] ExtendedVectorL2 ι where
  toFun u := ⟨(u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι), fun T _ ↦
    (Lp.memLp u).indicator (measurableSet_Iic (a := T)).nullMeasurableSet⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toExtended_def (u : VectorL2 ι) :
    (toExtended u).1 = (u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) := by rfl

@[simp, grind =]
theorem toExtended_coe (u : VectorL2 ι) :
    (toExtended u).1 = (u : ℝ →ₘ[halfLineMeasure] EuclideanSpace ℝ ι) := by rfl

/-- `toExtended` is injective. -/
theorem toExtended_injective : Function.Injective (toExtended (ι := ι)) :=
  fun _ _ huv ↦ Subtype.ext (congrArg (fun z : ExtendedVectorL2 ι ↦ z.1) huv)

@[simp, grind =]
theorem toExtended_inj {u v : VectorL2 ι} : toExtended u = toExtended v ↔ u = v :=
  toExtended_injective.eq_iff

/-- Finite-horizon truncation $P_T : \mathcal{L}_{2e}([0, \infty), \mathbb{R}^\iota) \to
\mathcal{L}_2([0, \infty), \mathbb{R}^\iota)$. -/
def truncExt (T : ℝ) : ExtendedVectorL2 ι →ₗ[ℝ] VectorL2 ι where
  toFun u := MemLp.toLp ((Set.Iic T).indicator u.1) (u.memLp_indicator T)
  map_add' u v := by
    refine Lp.ext ?_
    refine (MemLp.coeFn_toLp (ExtendedVectorL2.memLp_indicator (u + v) T)).trans ?_
    have hsum : ((Set.Iic T).indicator (u + v).1 : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure]
        (Set.Iic T).indicator u.1 + (Set.Iic T).indicator v.1 := by
      filter_upwards [AEEqFun.coeFn_add u.1 v.1] with t ht
      simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp [ht]
    exact hsum.trans (((MemLp.coeFn_toLp (u.memLp_indicator T)).symm.add
      (MemLp.coeFn_toLp (v.memLp_indicator T)).symm).trans (Lp.coeFn_add _ _).symm)
  map_smul' c u := by
    refine Lp.ext ?_
    refine (MemLp.coeFn_toLp (ExtendedVectorL2.memLp_indicator (c • u) T)).trans ?_
    have hsm : ((Set.Iic T).indicator (c • u).1 : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure]
        c • (Set.Iic T).indicator u.1 := by
      filter_upwards [AEEqFun.coeFn_smul c u.1] with t ht
      simp only [Set.indicator_apply, Pi.smul_apply]; split_ifs <;> simp [ht]
    exact hsm.trans (((MemLp.coeFn_toLp (u.memLp_indicator T)).symm.const_smul c).trans
      (Lp.coeFn_smul _ _).symm)

theorem truncExt_def (T : ℝ) (u : ExtendedVectorL2 ι) :
    truncExt T u = MemLp.toLp ((Set.Iic T).indicator u.1) (u.memLp_indicator T) := by rfl

/-- Almost-everywhere representative of `truncExt T u` on `[0, ∞)`. -/
theorem truncExt_coeFn_ae (T : ℝ) (u : ExtendedVectorL2 ι) :
    (truncExt T u : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure] (Set.Iic T).indicator u.1 := by
  rw [truncExt_def]; exact MemLp.coeFn_toLp (u.memLp_indicator T)

/-- For `T ≤ 0`, `truncExt T u = 0`. -/
theorem truncExt_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) (u : ExtendedVectorL2 ι) :
    truncExt T u = 0 :=
  Lp.ext ((truncExt_coeFn_ae T u).trans
    ((indicator_Iic_nonpos_ae_zero hT u.1).trans (Lp.coeFn_zero _ _ _).symm))

@[simp, grind =]
theorem truncExt_zero_right (u : ExtendedVectorL2 ι) : truncExt 0 u = 0 :=
  truncExt_eq_zero_of_nonpos le_rfl u

@[simp, grind =]
theorem truncExt_toExtended (T : ℝ) (u : VectorL2 ι) :
    truncExt T (toExtended u) = truncL2 T u := by
  refine Lp.ext ?_
  refine (truncExt_coeFn_ae T _).trans ?_
  have h1 : (Set.Iic T).indicator (toExtended u).1 = (Set.Iic T).indicator u := by
    rw [toExtended_coe]
  rw [h1]
  exact (truncL2_coeFn_ae T u).symm

@[simp, grind =]
theorem truncL2_truncExt (T S : ℝ) (u : ExtendedVectorL2 ι) :
    truncL2 T (truncExt S u) = truncExt (min T S) u := by
  refine Lp.ext ?_
  have h1 : (truncL2 T (truncExt S u) : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure]
      (Set.Iic T).indicator ((Set.Iic S).indicator u.1) := by
    refine (truncL2_coeFn_ae T _).trans ?_
    filter_upwards [truncExt_coeFn_ae S u] with t ht
    simp only [Set.indicator_apply]; split_ifs <;> simp_all
  rw [Set.indicator_indicator, Set.Iic_inter_Iic] at h1
  exact h1.trans (truncExt_coeFn_ae (min T S) u).symm

theorem truncL2_truncExt_of_le {T S : ℝ} (hTS : T ≤ S) (u : ExtendedVectorL2 ι) :
    truncL2 T (truncExt S u) = truncExt T u := by
  rw [truncL2_truncExt, min_eq_left hTS]

/-- Truncation norms on `ExtendedVectorL2 ι` increase monotonically with horizon. -/
theorem norm_truncExt_mono {T S : ℝ} (hTS : T ≤ S) (u : ExtendedVectorL2 ι) :
    ‖truncExt T u‖ ≤ ‖truncExt S u‖ := by
  rw [← truncL2_truncExt_of_le hTS u]
  exact norm_truncL2_le T (truncExt S u)

/-- Two extended signals whose finite-horizon truncations agree for all `T ≥ 0` are equal. -/
theorem eq_of_forall_truncExt_eq {u v : ExtendedVectorL2 ι}
    (h : ∀ T : ℝ, 0 ≤ T → truncExt T u = truncExt T v) : u = v := by
  refine ExtendedVectorL2.eq_of_ae_eq ?_
  have hn : ∀ n : ℕ, ∀ᵐ t ∂halfLineMeasure, t ≤ (n : ℝ) → u.1 t = v.1 t := by
    intro n
    have h_ae : (truncExt (n : ℝ) u : ℝ → EuclideanSpace ℝ ι) =ᵐ[halfLineMeasure]
        truncExt (n : ℝ) v := by rw [h n (Nat.cast_nonneg n)]
    filter_upwards [truncExt_coeFn_ae n u, h_ae, truncExt_coeFn_ae n v] with t htu hmid htv ht
    rw [Set.indicator_of_mem ht] at htu htv
    exact htu.symm.trans (hmid.trans htv)
  filter_upwards [ae_all_iff.mpr hn] with t ht
  obtain ⟨n, hn'⟩ := exists_nat_ge t
  exact ht n hn'

/-- **Bounded-truncation $\mathcal{L}_2$ characterization**: an extended signal $u \in
\mathcal{L}_{2e}$ belongs to $\mathcal{L}_2$ (i.e. lies in the range of `toExtended`) if and
only if its truncated norms $\|P_T u\|_2$ are uniformly bounded over all $T \ge 0$. -/
theorem mem_range_toExtended_iff_bdd {u : ExtendedVectorL2 ι} :
    u ∈ Set.range (toExtended (ι := ι)) ↔
      ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T → ‖truncExt T u‖ ≤ C := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨‖x‖, fun T _ ↦ by rw [truncExt_toExtended]; exact norm_truncL2_le T x⟩
  · rintro ⟨C, hC⟩
    let g : ℝ → ℝ≥0∞ := fun t ↦ ‖u.1 t‖ₑ ^ 2
    obtain ⟨g₀, hg₀_meas, hg_ae⟩ := (u.1.aestronglyMeasurable.eNorm).pow_const 2
    let f : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ (Set.Iic (n : ℝ)).indicator g₀ t
    have hf_meas : ∀ n : ℕ, Measurable (f n) :=
      fun n ↦ hg₀_meas.indicator measurableSet_Iic
    have hf_mono : Monotone f := fun m n hmn t ↦
      Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
        (fun _ ↦ bot_le) t
    have hf_sup : ∀ t, g₀ t = ⨆ n : ℕ, f n t := fun t ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact le_antisymm (le_iSup_of_le n (by simp [f, Set.mem_Iic.mpr hn]))
        (iSup_le fun k ↦ Set.indicator_le_self _ _ t)
    have h_each : ∀ n : ℕ, ∫⁻ t, f n t ∂halfLineMeasure ≤ ENNReal.ofReal (C ^ 2) := by
      intro n
      have h_ae_ind : (Set.Iic (n : ℝ)).indicator g =ᵐ[halfLineMeasure] f n := by
        filter_upwards [hg_ae] with t ht
        simp only [f, Set.indicator_apply]
        split_ifs
        · exact ht
        · rfl
      have h_eLp_sq : eLpNorm (truncExt (n : ℝ) u) 2 halfLineMeasure ^ (2 : ℝ) =
          ∫⁻ t, (Set.Iic (n : ℝ)).indicator g t ∂halfLineMeasure := by
        rw [eLpNorm_congr_ae (truncExt_coeFn_ae (n : ℝ) u)]
        have hm : AEStronglyMeasurable ((Set.Iic (n : ℝ)).indicator u.1) halfLineMeasure :=
          u.1.aestronglyMeasurable.indicator measurableSet_Iic
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
        refine lintegral_congr fun t ↦ ?_
        simp only [g, Set.indicator_apply, Set.mem_Iic]; split_ifs <;> simp
      rw [← lintegral_congr_ae h_ae_ind, ← h_eLp_sq]
      have h_ofReal : eLpNorm (truncExt (n : ℝ) u) 2 halfLineMeasure =
          ENNReal.ofReal ‖truncExt (n : ℝ) u‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
      rw [h_ofReal, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq'
        (by linarith [norm_nonneg (truncExt (n : ℝ) u), hC n (Nat.cast_nonneg n)])
        (hC n (Nat.cast_nonneg n)))
    have h_int_bdd : ∫⁻ t, g t ∂halfLineMeasure ≤ ENNReal.ofReal (C ^ 2) := by
      calc ∫⁻ t, g t ∂halfLineMeasure
          = ∫⁻ t, g₀ t ∂halfLineMeasure := lintegral_congr_ae hg_ae
        _ = ∫⁻ t, (⨆ n : ℕ, f n t) ∂halfLineMeasure := lintegral_congr hf_sup
        _ = ⨆ n : ℕ, ∫⁻ t, f n t ∂halfLineMeasure := lintegral_iSup hf_meas hf_mono
        _ ≤ ENNReal.ofReal (C ^ 2) := iSup_le h_each
    have h_eLp_u : eLpNorm u.1 2 halfLineMeasure < ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        u.1.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
      have h_fin : (∫⁻ t, ‖u.1 t‖ₑ ^ 2 ∂halfLineMeasure) < ⊤ :=
        lt_of_le_of_lt h_int_bdd ENNReal.ofReal_lt_top
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h_fin.ne
    have h_mem : u.1 ∈ Lp (EuclideanSpace ℝ ι) 2 halfLineMeasure :=
      Lp.mem_Lp_iff_eLpNorm_lt_top.mpr h_eLp_u
    exact ⟨⟨u.1, h_mem⟩, Subtype.ext (by rw [toExtended_coe, Lp.coe_mk h_eLp_u])⟩

end ExtendedOps

end ExtendedVectorL2Space

/-! ### 3. Causality, causal extensions, and induced incremental/non-incremental gains -/

section CausalityAndGains

section Causality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Causality on $\mathcal{L}_2$: an operator $R : \mathcal{L}_2 \to \mathcal{L}_2$ is causal if
$P_T R(u) = P_T R(P_T u)$ for all $T \ge 0$ and all $u \in \mathcal{L}_2$. -/
def IsCausalOnL2 (R : VectorL2 ι → VectorL2 κ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ u : VectorL2 ι, truncL2 T (R u) = truncL2 T (R (truncL2 T u))

theorem isCausalOnL2_def (R : VectorL2 ι → VectorL2 κ) :
    IsCausalOnL2 R ↔
      ∀ T : ℝ, 0 ≤ T → ∀ u : VectorL2 ι, truncL2 T (R u) = truncL2 T (R (truncL2 T u)) :=
  Iff.rfl

/-- Equivalent history-dependence formulation of causality on `VectorL2`. -/
theorem isCausalOnL2_iff_eq_on_truncL2 (R : VectorL2 ι → VectorL2 κ) :
    IsCausalOnL2 R ↔
      ∀ T : ℝ, 0 ≤ T → ∀ u v : VectorL2 ι,
        truncL2 T u = truncL2 T v → truncL2 T (R u) = truncL2 T (R v) := by
  constructor
  · intro hR T hT u v huv; rw [hR T hT u, hR T hT v, huv]
  · intro hR T hT u; exact hR T hT u (truncL2 T u) (by rw [truncL2_truncL2, min_self])

/-- Causality on $\mathcal{L}_{2e}$: $P_T u = P_T v \implies P_T(R u) = P_T(R v)$ for all
$T \ge 0$. -/
def IsCausalOnExt (R : ExtendedVectorL2 ι → ExtendedVectorL2 κ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ u v : ExtendedVectorL2 ι,
    truncExt T u = truncExt T v → truncExt T (R u) = truncExt T (R v)

theorem isCausalOnExt_def (R : ExtendedVectorL2 ι → ExtendedVectorL2 κ) :
    IsCausalOnExt R ↔
      ∀ T : ℝ, 0 ≤ T → ∀ u v : ExtendedVectorL2 ι,
        truncExt T u = truncExt T v → truncExt T (R u) = truncExt T (R v) :=
  Iff.rfl

/-- Equivalent `toExtended (truncExt T u)` characterization of `IsCausalOnExt`. -/
theorem isCausalOnExt_iff_truncExt_toExtended (R : ExtendedVectorL2 ι → ExtendedVectorL2 κ) :
    IsCausalOnExt R ↔
      ∀ T : ℝ, 0 ≤ T → ∀ u : ExtendedVectorL2 ι,
        truncExt T (R u) = truncExt T (R (toExtended (truncExt T u))) := by
  constructor
  · intro hR T hT u
    exact hR T hT u (toExtended (truncExt T u)) (by rw [truncExt_toExtended, truncL2_truncExt,
      min_self])
  · intro hR T hT u v huv; rw [hR T hT u, hR T hT v, huv]

private noncomputable def causalExtFun (R : VectorL2 ι → VectorL2 κ) (u : ExtendedVectorL2 ι)
    (t : ℝ) : EuclideanSpace ℝ κ :=
  if 0 ≤ t then (R (truncExt (Nat.floor t + 1 : ℕ) u)) t else 0

private lemma causalExtFun_aestronglyMeasurable (R : VectorL2 ι → VectorL2 κ)
    (u : ExtendedVectorL2 ι) :
    AEStronglyMeasurable (causalExtFun R u) halfLineMeasure := by
  let s : ℕ → Set ℝ := fun k ↦ Set.Ico (k : ℝ) (k + 1 : ℝ)
  have hs_union : (⋃ k : ℕ, s k) = Set.Ici (0 : ℝ) := by
    ext t; simp only [Set.mem_iUnion, s, Set.mem_Ico, Set.mem_Ici]
    exact ⟨fun ⟨k, hk0, _⟩ ↦ (Nat.cast_nonneg k).trans hk0,
      fun ht ↦ ⟨Nat.floor t, Nat.floor_le ht, Nat.lt_floor_add_one t⟩⟩
  rw [halfLineMeasure, ← hs_union, aestronglyMeasurable_iUnion_iff]
  intro k
  have hk_eq : Set.EqOn (causalExtFun R u) (R (truncExt (k + 1 : ℕ) u)) (s k) := fun t ht ↦ by
    have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
    simp only [causalExtFun, ht0, ↓reduceIte, Nat.floor_eq_iff ht0 |>.mpr ht]
  exact (AEStronglyMeasurable.mono_set (s := s k) (t := Set.Ici (0 : ℝ))
    (fun _ ht ↦ (Nat.cast_nonneg k).trans ht.1)
    (Lp.aestronglyMeasurable (R (truncExt (k + 1 : ℕ) u)))).congr
    (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ (hk_eq ht).symm)

private lemma causalExtFun_ae_eq_trunc (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R)
    (u : ExtendedVectorL2 ι) (T : ℝ) (hT : 0 ≤ T) :
    (Set.Iic T).indicator (causalExtFun R u) =ᵐ[halfLineMeasure]
      (Set.Iic T).indicator (R (truncExt T u)) := by
  let M : ℕ := Nat.floor T + 1
  have h_pieces : ∀ k : ℕ, k < M →
      ∀ᵐ t ∂halfLineMeasure, t ∈ Set.Ico (k : ℝ) (k + 1 : ℝ) → t ≤ T →
        causalExtFun R u t = (R (truncExt T u)) t := by
    intro k hk
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
    have hk_causal : truncL2 (k + 1 : ℝ) (R (truncExt (k + 1 : ℕ) u)) =
        truncL2 (k + 1 : ℝ) (R (truncExt (M : ℕ) u)) := by
      have h_eq := (isCausalOnL2_iff_eq_on_truncL2 R).mp hR (k + 1 : ℕ) (Nat.cast_nonneg _)
        (truncExt (k + 1 : ℕ) u) (truncExt (M : ℕ) u)
        (by rw [truncL2_truncExt_of_le hk1_le u, truncL2_truncExt, min_self])
      simpa using h_eq
    have hT_causal : truncL2 T (R (truncExt (M : ℕ) u)) = truncL2 T (R (truncExt T u)) :=
      (isCausalOnL2_iff_eq_on_truncL2 R).mp hR T hT (truncExt (M : ℕ) u) (truncExt T u)
        (by rw [truncL2_truncExt_of_le (by simpa [M] using (Nat.lt_floor_add_one T).le) u,
          truncL2_truncExt, min_self])
    have h_ae1 : (truncL2 (k + 1 : ℝ) (R (truncExt (k + 1 : ℕ) u)) :
        ℝ → EuclideanSpace ℝ κ) =ᵐ[halfLineMeasure]
        truncL2 (k + 1 : ℝ) (R (truncExt (M : ℕ) u)) := by rw [hk_causal]
    have h_ae2 : (truncL2 T (R (truncExt (M : ℕ) u)) : ℝ → EuclideanSpace ℝ κ) =ᵐ[halfLineMeasure]
        truncL2 T (R (truncExt T u)) := by rw [hT_causal]
    filter_upwards [truncL2_coeFn_ae (k + 1 : ℝ) (R (truncExt (k + 1 : ℕ) u)), h_ae1,
      truncL2_coeFn_ae (k + 1 : ℝ) (R (truncExt (M : ℕ) u)),
      truncL2_coeFn_ae T (R (truncExt (M : ℕ) u)), h_ae2,
      truncL2_coeFn_ae T (R (truncExt T u))] with t h1 h2 h3 h4 h5 h6 hmem htT
    have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans hmem.1
    rw [Set.indicator_of_mem hmem.2.le] at h1 h3
    rw [Set.indicator_of_mem htT] at h4 h6
    simp only [causalExtFun, ht0, ↓reduceIte, Nat.floor_eq_iff ht0 |>.mpr hmem]
    exact (h1.symm.trans (h2.trans h3)).trans (h4.symm.trans (h5.trans h6))
  have h_all : ∀ᵐ t ∂halfLineMeasure, ∀ k : ℕ, k < M →
      t ∈ Set.Ico (k : ℝ) (k + 1 : ℝ) → t ≤ T → causalExtFun R u t = (R (truncExt T u)) t :=
    ae_all_iff.mpr fun k ↦ by
      by_cases hk : k < M
      · filter_upwards [h_pieces k hk] with t ht _ hmem htT; exact ht hmem htT
      · exact Eventually.of_forall fun _ hlt ↦ (hk hlt).elim
  filter_upwards [ae_restrict_mem measurableSet_Ici, h_all] with t ht0 ht_all
  simp only [Set.indicator_apply, Set.mem_Iic]
  split_ifs with htT
  · exact ht_all (Nat.floor t) (Nat.lt_succ_of_le (Nat.floor_mono htT))
      ⟨Nat.floor_le ht0, Nat.lt_floor_add_one t⟩ htT
  · rfl

/-- Canonical causal extension $R_e : \mathcal{L}_{2e}([0, \infty), \mathbb{R}^\iota) \to
\mathcal{L}_{2e}([0, \infty), \mathbb{R}^\kappa)$ of a causal operator $R : \mathcal{L}_2 \to
\mathcal{L}_2$. -/
def causalExt (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R) :
    ExtendedVectorL2 ι → ExtendedVectorL2 κ :=
  fun u ↦
    ExtendedVectorL2.ofFun (causalExtFun R u) (causalExtFun_aestronglyMeasurable R u)
      fun T hT ↦ ((Lp.memLp (R (truncExt T u))).indicator
        (measurableSet_Iic (a := T)).nullMeasurableSet).ae_eq
        (causalExtFun_ae_eq_trunc R hR u T hT).symm

/-- Truncation compatibility of `causalExt`: for every `T : ℝ`,
`truncExt T (causalExt R hR u) = truncL2 T (R (truncExt T u))`. -/
@[simp, grind =]
theorem truncExt_causalExt (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R)
    (T : ℝ) (u : ExtendedVectorL2 ι) :
    truncExt T (causalExt R hR u) = truncL2 T (R (truncExt T u)) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [truncExt_eq_zero_of_nonpos hT, truncL2_eq_zero_of_nonpos hT]
  · refine Lp.ext ?_
    refine (truncExt_coeFn_ae T _).trans ?_
    have h_ae : (Set.Iic T).indicator (causalExt R hR u).1 =ᵐ[halfLineMeasure]
        (Set.Iic T).indicator (causalExtFun R u) := by
      filter_upwards [ExtendedVectorL2.ofFun_coeFn_ae (causalExtFun R u) _ _] with t ht
      simp only [Set.indicator_apply]
      split_ifs
      · exact ht
      · rfl
    exact h_ae.trans ((causalExtFun_ae_eq_trunc R hR u T hT.le).trans
      (truncL2_coeFn_ae T _).symm)

/-- `causalExt R hR` extends `R` on `VectorL2` via `toExtended`. -/
@[simp, grind =]
theorem causalExt_toExtended (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R)
    (u : VectorL2 ι) :
    causalExt R hR (toExtended u) = toExtended (R u) := by
  refine eq_of_forall_truncExt_eq fun T hT ↦ ?_
  rw [truncExt_causalExt, truncExt_toExtended, truncExt_toExtended, hR T hT u]

/-- `causalExt R hR` is causal on `ExtendedVectorL2`. -/
theorem isCausalOnExt_causalExt (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R) :
    IsCausalOnExt (causalExt R hR) := fun T _ u v huv ↦ by
  rw [truncExt_causalExt, truncExt_causalExt, huv]

/-- Uniqueness of the causal extension: any causal operator on `ExtendedVectorL2` agreeing with
`R` on `Set.range toExtended` equals `causalExt R hR`. -/
theorem causalExt_unique (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R)
    {R' : ExtendedVectorL2 ι → ExtendedVectorL2 κ} (hR'_causal : IsCausalOnExt R')
    (hR'_ext : ∀ u : VectorL2 ι, R' (toExtended u) = toExtended (R u)) :
    R' = causalExt R hR := by
  ext1 u
  refine eq_of_forall_truncExt_eq fun T hT ↦ ?_
  rw [(isCausalOnExt_iff_truncExt_toExtended R').mp hR'_causal T hT u,
    hR'_ext (truncExt T u), truncExt_toExtended, truncExt_causalExt]

end Causality

section Gains

/-- Incremental gain of an operator `R : X → Y` between normed groups:
$\gamma_{\mathrm{inc}}(R) = \sup_{x_1 \neq x_2} \frac{\|R x_1 - R x_2\|}{\|x_1 - x_2\|}$. -/
def incGain {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (R : X → Y) : ℝ≥0∞ :=
  ⨆ (x₁ : X) (x₂ : X) (_ : x₁ ≠ x₂), ENNReal.ofReal (‖R x₁ - R x₂‖ / ‖x₁ - x₂‖)

theorem incGain_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (R : X → Y) :
    incGain R =
      ⨆ (x₁ : X) (x₂ : X) (_ : x₁ ≠ x₂), ENNReal.ofReal (‖R x₁ - R x₂‖ / ‖x₁ - x₂‖) := by rfl

/-- Non-incremental (finite-gain) gain of an operator `R : X → Y` between normed groups:
$\gamma(R) = \sup_{x \neq 0} \frac{\|R x\|}{\|x\|}$. -/
def nonIncGain {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (R : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (_ : x ≠ 0), ENNReal.ofReal (‖R x‖ / ‖x‖)

theorem nonIncGain_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (R : X → Y) :
    nonIncGain R = ⨆ (x : X) (_ : x ≠ 0), ENNReal.ofReal (‖R x‖ / ‖x‖) := by rfl

/-- Extended-space truncated incremental gain of `R : ExtendedVectorL2 ι → ExtendedVectorL2 κ`:
$\sup_{T \ge 0,\, P_T u_1 \neq P_T u_2} \frac{\|P_T R u_1 - P_T R u_2\|}{\|P_T u_1 - P_T u_2\|}$.
-/
def extIncGain {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ExtendedVectorL2 ι → ExtendedVectorL2 κ) : ℝ≥0∞ :=
  ⨆ (u₁ : ExtendedVectorL2 ι) (u₂ : ExtendedVectorL2 ι) (T : ℝ) (_ : 0 ≤ T)
    (_ : truncExt T u₁ ≠ truncExt T u₂),
    ENNReal.ofReal (‖truncExt T (R u₁) - truncExt T (R u₂)‖ / ‖truncExt T u₁ - truncExt T u₂‖)

theorem extIncGain_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ExtendedVectorL2 ι → ExtendedVectorL2 κ) :
    extIncGain R =
      ⨆ (u₁ : ExtendedVectorL2 ι) (u₂ : ExtendedVectorL2 ι) (T : ℝ) (_ : 0 ≤ T)
        (_ : truncExt T u₁ ≠ truncExt T u₂),
        ENNReal.ofReal
          (‖truncExt T (R u₁) - truncExt T (R u₂)‖ / ‖truncExt T u₁ - truncExt T u₂‖) := by
  rfl

/-- Extended-space truncated non-incremental gain of `R : ExtendedVectorL2 ι → ExtendedVectorL2 κ`:
$\sup_{T \ge 0,\, P_T u \neq 0} \frac{\|P_T R u\|}{\|P_T u\|}$. -/
def extNonIncGain {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ExtendedVectorL2 ι → ExtendedVectorL2 κ) : ℝ≥0∞ :=
  ⨆ (u : ExtendedVectorL2 ι) (T : ℝ) (_ : 0 ≤ T) (_ : truncExt T u ≠ 0),
    ENNReal.ofReal (‖truncExt T (R u)‖ / ‖truncExt T u‖)

theorem extNonIncGain_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ExtendedVectorL2 ι → ExtendedVectorL2 κ) :
    extNonIncGain R =
      ⨆ (u : ExtendedVectorL2 ι) (T : ℝ) (_ : 0 ≤ T) (_ : truncExt T u ≠ 0),
        ENNReal.ofReal (‖truncExt T (R u)‖ / ‖truncExt T u‖) := by
  rfl

/-- Equivalence between `incGain R ≤ ENNReal.ofReal γ` and the global Lipschitz inequality. -/
theorem incGain_le_ofReal_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {R : X → Y} {γ : ℝ} (hγ : 0 ≤ γ) :
    incGain R ≤ ENNReal.ofReal γ ↔ ∀ x₁ x₂ : X, ‖R x₁ - R x₂‖ ≤ γ * ‖x₁ - x₂‖ := by
  simp only [incGain_def, iSup_le_iff]
  constructor
  · intro h x₁ x₂
    by_cases heq : x₁ = x₂
    · subst heq; simp
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr heq))).mp
        ((ENNReal.ofReal_le_ofReal_iff hγ).mp (h x₁ x₂ heq))
  · intro h x₁ x₂ heq
    exact ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr heq))).mpr (h x₁ x₂))

/-- Equivalence between `nonIncGain R ≤ ENNReal.ofReal γ` and the nonzero linear-growth bound. -/
theorem nonIncGain_le_ofReal_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {R : X → Y} {γ : ℝ} (hγ : 0 ≤ γ) :
    nonIncGain R ≤ ENNReal.ofReal γ ↔ ∀ x : X, x ≠ 0 → ‖R x‖ ≤ γ * ‖x‖ := by
  simp only [nonIncGain_def, iSup_le_iff]
  exact ⟨fun h x hx ↦ (div_le_iff₀ (norm_pos_iff.mpr hx)).mp
      ((ENNReal.ofReal_le_ofReal_iff hγ).mp (h x hx)),
    fun h x hx ↦ ENNReal.ofReal_le_ofReal ((div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (h x hx))⟩

/-- When `R 0 = 0`, `nonIncGain R ≤ incGain R`. -/
theorem nonIncGain_le_incGain_of_map_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {R : X → Y} (h0 : R 0 = 0) :
    nonIncGain R ≤ incGain R := by
  rw [nonIncGain_def, incGain_def]
  refine iSup₂_le fun x hx ↦ ?_
  have hle : ENNReal.ofReal (‖R x - R 0‖ / ‖x - 0‖) ≤
      ⨆ (x₁ : X) (x₂ : X) (_ : x₁ ≠ x₂), ENNReal.ofReal (‖R x₁ - R x₂‖ / ‖x₁ - x₂‖) :=
    le_iSup_of_le x (le_iSup_of_le 0 (le_iSup_of_le hx le_rfl))
  simpa [h0] using hle

/-- **Preservation of incremental gain under causal extension**: for every causal operator
$R : \mathcal{L}_2 \to \mathcal{L}_2$, the extended truncated incremental gain of `causalExt R hR`
equals `incGain R`. -/
theorem incGain_causalExt_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R) :
    extIncGain (causalExt R hR) = incGain R := by
  refine le_antisymm ?_ ?_
  · rw [extIncGain_def, incGain_def]
    refine iSup_le fun u₁ ↦ iSup_le fun u₂ ↦ iSup_le fun T ↦ iSup_le fun _ ↦
      iSup_le fun hne ↦ ?_
    rw [truncExt_causalExt, truncExt_causalExt]
    have hsub : ‖truncL2 T (R (truncExt T u₁)) - truncL2 T (R (truncExt T u₂))‖ ≤
        ‖R (truncExt T u₁) - R (truncExt T u₂)‖ := by
      rw [← map_sub]; exact norm_truncL2_le T _
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsub (norm_nonneg _))).trans
      (le_iSup_of_le (truncExt T u₁) (le_iSup_of_le (truncExt T u₂) (le_iSup_of_le hne le_rfl)))
  · rw [incGain_def]
    refine iSup_le fun x₁ ↦ iSup_le fun x₂ ↦ iSup_le fun hne ↦ ?_
    have hdiff_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have ht_dom := tendsto_norm_truncL2_atTop (x₁ - x₂)
    have ht_num := tendsto_norm_truncL2_atTop (R x₁ - R x₂)
    have h_ratio : Tendsto
        (fun T : ℝ ↦ ENNReal.ofReal (‖truncL2 T (R x₁ - R x₂)‖ / ‖truncL2 T (x₁ - x₂)‖))
        atTop (𝓝 (ENNReal.ofReal (‖R x₁ - R x₂‖ / ‖x₁ - x₂‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (ht_num.div ht_dom hdiff_pos.ne')
    refine le_of_tendsto h_ratio ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), ht_dom.eventually (Ioi_mem_nhds hdiff_pos)]
      with T hT hpos
    have hne_T : truncExt T (toExtended x₁) ≠ truncExt T (toExtended x₂) := by
      rw [truncExt_toExtended, truncExt_toExtended]
      intro heq; exact hpos.ne' (by rw [map_sub, heq, sub_self, norm_zero])
    rw [show ‖truncL2 T (R x₁ - R x₂)‖ =
        ‖truncExt T (causalExt R hR (toExtended x₁)) -
          truncExt T (causalExt R hR (toExtended x₂))‖ by
        rw [causalExt_toExtended, causalExt_toExtended, truncExt_toExtended, truncExt_toExtended,
          ← map_sub],
      show ‖truncL2 T (x₁ - x₂)‖ =
        ‖truncExt T (toExtended x₁) - truncExt T (toExtended x₂)‖ by
        rw [truncExt_toExtended, truncExt_toExtended, ← map_sub],
      extIncGain_def]
    exact le_iSup_of_le (toExtended x₁) (le_iSup_of_le (toExtended x₂)
      (le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le hne_T le_rfl))))

/-- **Preservation of non-incremental gain under causal extension**: for every causal operator
$R : \mathcal{L}_2 \to \mathcal{L}_2$, the extended truncated non-incremental gain of
`causalExt R hR` equals `nonIncGain R`. -/
theorem nonIncGain_causalExt_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : VectorL2 ι → VectorL2 κ) (hR : IsCausalOnL2 R) :
    extNonIncGain (causalExt R hR) = nonIncGain R := by
  refine le_antisymm ?_ ?_
  · rw [extNonIncGain_def, nonIncGain_def]
    refine iSup_le fun u ↦ iSup_le fun T ↦ iSup_le fun _ ↦ iSup_le fun hne ↦ ?_
    rw [truncExt_causalExt]
    exact (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (norm_truncL2_le T _) (norm_nonneg _))).trans
      (le_iSup_of_le (truncExt T u) (le_iSup_of_le hne le_rfl))
  · rw [nonIncGain_def]
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ht_dom := tendsto_norm_truncL2_atTop x
    have ht_num := tendsto_norm_truncL2_atTop (R x)
    have h_ratio : Tendsto
        (fun T : ℝ ↦ ENNReal.ofReal (‖truncL2 T (R x)‖ / ‖truncL2 T x‖))
        atTop (𝓝 (ENNReal.ofReal (‖R x‖ / ‖x‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (ht_num.div ht_dom hpos.ne')
    refine le_of_tendsto h_ratio ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), ht_dom.eventually (Ioi_mem_nhds hpos)]
      with T hT hposT
    have hne_T : truncExt T (toExtended x) ≠ 0 := by
      rw [truncExt_toExtended]; intro heq; exact hposT.ne' (by rw [heq, norm_zero])
    rw [show ‖truncL2 T (R x)‖ = ‖truncExt T (causalExt R hR (toExtended x))‖ by
        rw [causalExt_toExtended, truncExt_toExtended],
      show ‖truncL2 T x‖ = ‖truncExt T (toExtended x)‖ by rw [truncExt_toExtended],
      extNonIncGain_def]
    exact le_iSup_of_le (toExtended x) (le_iSup_of_le T (le_iSup_of_le hT
      (le_iSup_of_le hne_T le_rfl)))

end Gains

end CausalityAndGains

/-! ### 4. Coordinate subspaces, isometric embeddings, and projections -/

section CoordinateSubspaces

/-- Coordinate subspace of `VectorL2 (Fin p)` consisting of signals whose components `i ≥ q`
vanish almost everywhere on `[0, ∞)`. -/
def coordSubspace (q p : ℕ) : Submodule ℝ (VectorL2 (Fin p)) where
  carrier := {u | ∀ i : Fin p, q ≤ (i : ℕ) → ∀ᵐ t ∂halfLineMeasure, u t i = 0}
  zero_mem' i _ := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin p)) 2 halfLineMeasure] with t ht
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) ht
  add_mem' {a b} ha hb i hi := by
    filter_upwards [Lp.coeFn_add a b, ha i hi, hb i hi] with t hadd h1 h2
    have hi_eq := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hadd
    simpa [h1, h2] using hi_eq
  smul_mem' c x hx i hi := by
    filter_upwards [Lp.coeFn_smul c x, hx i hi] with t hsmul h1
    have hi_eq := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hsmul
    simpa [h1] using hi_eq

@[simp, grind =]
theorem mem_coordSubspace_iff {q p : ℕ} {u : VectorL2 (Fin p)} :
    u ∈ coordSubspace q p ↔
      ∀ i : Fin p, q ≤ (i : ℕ) → ∀ᵐ t ∂halfLineMeasure, u t i = 0 := by rfl

theorem mem_coordSubspace_ae_iff {q p : ℕ} {u : VectorL2 (Fin p)} :
    u ∈ coordSubspace q p ↔
      ∀ᵐ t ∂halfLineMeasure, ∀ i : Fin p, q ≤ (i : ℕ) → u t i = 0 := by
  rw [mem_coordSubspace_iff]
  constructor
  · intro h
    rw [ae_all_iff]
    intro i
    by_cases hi : q ≤ (i : ℕ)
    · filter_upwards [h i hi] with t ht _; exact ht
    · exact Eventually.of_forall fun _ hle ↦ (hi hle).elim
  · intro h i hi
    filter_upwards [h] with t ht; exact ht i hi

private noncomputable def euclidTailProj (q p : ℕ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin p ↦ if q ≤ (i : ℕ) then x i else 0
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (x i))

/-- Every coordinate subspace `coordSubspace q p` is closed in `VectorL2 (Fin p)`. -/
theorem isClosed_coordSubspace (q p : ℕ) :
    IsClosed (coordSubspace q p : Set (VectorL2 (Fin p))) := by
  let T : VectorL2 (Fin p) →L[ℝ] VectorL2 (Fin p) :=
    (euclidTailProj q p).compLpL 2 halfLineMeasure
  have h_eq : (coordSubspace q p : Set (VectorL2 (Fin p))) = T ⁻¹' {0} := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff,
      Lp.eq_zero_iff_ae_eq_zero, mem_coordSubspace_ae_iff]
    have hT : (T u : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[halfLineMeasure]
        fun t ↦ euclidTailProj q p (u t) :=
      ContinuousLinearMap.coeFn_compLpL (euclidTailProj q p) u
    constructor
    · intro h
      filter_upwards [hT, h] with t ht hu
      rw [ht]
      ext i
      simp only [euclidTailProj, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.zero_apply, PiLp.zero_apply]
      split_ifs with hi
      · exact hu i hi
      · rfl
    · intro h
      filter_upwards [hT, h] with t ht h0 i hi
      have hi0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) (ht.symm.trans h0)
      simpa [euclidTailProj, hi] using hi0
  rw [h_eq]
  exact isClosed_singleton.preimage T.continuous

/-- Every coordinate subspace `coordSubspace q p` is a complete normed space (Hilbert subspace).
-/
instance instCompleteSpaceCoordSubspace (q p : ℕ) : CompleteSpace (coordSubspace q p) :=
  (isClosed_coordSubspace q p).completeSpace_coe

private noncomputable def euclidInject (p q : ℕ) (hq : q ≤ p) :
    EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun x := WithLp.toLp 2 fun i : Fin p ↦ if hi : (i : ℕ) < q then x ⟨i, hi⟩ else 0
  map_add' x y := by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
      (fun i : Fin p ↦ (i : ℕ) < q)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬ (i : ℕ) < q),
        (if hi : (i : ℕ) < q then x ⟨i, hi⟩ else 0) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [hi.2]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun j _ ↦ Fin.castLE hq j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.castLE_injective hq h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [j.isLt])).symm

private noncomputable def euclidProject (p q : ℕ) (hp : p ≤ q) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin p ↦ x (Fin.castLE hp i)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      have h_im : (∑ i : Fin p, x (Fin.castLE hp i) ^ 2) =
          ∑ j ∈ Finset.univ.image (Fin.castLE hp), x j ^ 2 := by
        rw [Finset.sum_image]
        intro a _ b _ h; exact Fin.castLE_injective hp h
      rw [h_im]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (x j))

/-- Isometric coordinate embedding $\iota_{q \to p} : \mathcal{L}_2([0, \infty), \mathbb{R}^q)
\to_{\mathrm{iso}} \mathcal{L}_2([0, \infty), \mathbb{R}^p)$ for $q \le p$, zero-padding
coordinates $i \ge q$. -/
def vecInject (p q : ℕ) (hq : q ≤ p) : VectorL2 (Fin q) →ₗᵢ[ℝ] VectorL2 (Fin p) where
  toLinearMap := ((euclidInject p q hq).toContinuousLinearMap.compLpL 2 halfLineMeasure).toLinearMap
  norm_map' u := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    change eLpNorm ((euclidInject p q hq).toContinuousLinearMap.compLpL 2 halfLineMeasure u)
        2 halfLineMeasure = eLpNorm u 2 halfLineMeasure
    rw [eLpNorm_congr_ae (ContinuousLinearMap.coeFn_compLpL _ u)]
    exact eLpNorm_congr_norm_ae
      ((euclidInject p q hq).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (Lp.aestronglyMeasurable u)
      (Eventually.of_forall fun t ↦ (euclidInject p q hq).norm_map (u t))

/-- Almost-everywhere coordinate description of `vecInject p q hq u`. -/
theorem vecInject_coeFn_ae (p q : ℕ) (hq : q ≤ p) (u : VectorL2 (Fin q)) :
    (vecInject p q hq u : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[halfLineMeasure]
      fun t ↦ WithLp.toLp 2
        fun i : Fin p ↦ if hi : (i : ℕ) < q then u t ⟨i, hi⟩ else 0 := by
  change ((euclidInject p q hq).toContinuousLinearMap.compLpL 2 halfLineMeasure u :
      ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[halfLineMeasure] _
  exact ContinuousLinearMap.coeFn_compLpL (euclidInject p q hq).toContinuousLinearMap u

/-- Coordinate projection $\pi_{q \to p} : \mathcal{L}_2([0, \infty), \mathbb{R}^q) \to
\mathcal{L}_2([0, \infty), \mathbb{R}^p)$ onto the first $p \le q$ coordinates. -/
def vecProject (p q : ℕ) (hp : p ≤ q) : VectorL2 (Fin q) →L[ℝ] VectorL2 (Fin p) :=
  (euclidProject p q hp).compLpL 2 halfLineMeasure

/-- Almost-everywhere coordinate description of `vecProject p q hp u`. -/
theorem vecProject_coeFn_ae (p q : ℕ) (hp : p ≤ q) (u : VectorL2 (Fin q)) :
    (vecProject p q hp u : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[halfLineMeasure]
      fun t ↦ WithLp.toLp 2 fun i : Fin p ↦ u t (Fin.castLE hp i) := by
  change ((euclidProject p q hp).compLpL 2 halfLineMeasure u :
      ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[halfLineMeasure] _
  exact ContinuousLinearMap.coeFn_compLpL (euclidProject p q hp) u

/-- Coordinate projection is contractive: `‖vecProject p q hp u‖ ≤ ‖u‖`. -/
theorem norm_vecProject_le (p q : ℕ) (hp : p ≤ q) (u : VectorL2 (Fin q)) :
    ‖vecProject p q hp u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne ?_
  have h_ae : (vecProject p q hp u : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[halfLineMeasure]
      fun t ↦ euclidProject p q hp (u t) := by
    rw [vecProject]
    exact ContinuousLinearMap.coeFn_compLpL (euclidProject p q hp) u
  rw [eLpNorm_congr_ae h_ae]
  refine eLpNorm_mono_ae
    ((euclidProject p q hp).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun t ↦ ?_)
  have hnorm : ‖(euclidProject p q hp :
      EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖euclidProject p q hp (u t)‖
      ≤ ‖euclidProject p q hp‖ * ‖u t‖ := (euclidProject p q hp).le_opNorm (u t)
    _ ≤ 1 * ‖u t‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖u t‖ := one_mul _

/-- Left-inverse property: `vecProject q p hq (vecInject p q hq u) = u`. -/
@[simp, grind =]
theorem vecProject_vecInject (p q : ℕ) (hq : q ≤ p) (u : VectorL2 (Fin q)) :
    vecProject q p hq (vecInject p q hq u) = u := by
  refine Lp.ext ?_
  filter_upwards [vecProject_coeFn_ae q p hq (vecInject p q hq u),
    vecInject_coeFn_ae p q hq u] with t hproj hinj
  ext i
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) hproj
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v (Fin.castLE hq i)) hinj
  rw [h1, h2, WithLp.ofLp_toLp]
  split_ifs with hi
  · rfl
  · exact absurd i.isLt hi

/-- Operator-level left-inverse identity `vecProject q p hq ∘L vecInject p q hq = id`. -/
theorem vecProject_comp_vecInject (p q : ℕ) (hq : q ≤ p) :
    (vecProject q p hq).comp (vecInject p q hq).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (VectorL2 (Fin q)) :=
  ContinuousLinearMap.ext (vecProject_vecInject p q hq)

/-- Every vector in the image of `vecInject p q hq` lies in `coordSubspace q p`. -/
theorem vecInject_mem_coordSubspace (p q : ℕ) (hq : q ≤ p) (u : VectorL2 (Fin q)) :
    vecInject p q hq u ∈ coordSubspace q p := by
  rw [mem_coordSubspace_iff]
  intro i hi
  filter_upwards [vecInject_coeFn_ae p q hq u] with t ht
  have hnot : ¬ (i : ℕ) < q := not_lt.mpr hi
  simpa [hnot] using congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) ht

/-- Right-inverse property on `coordSubspace q p`: `vecInject p q hq (vecProject q p hq v) = v`. -/
theorem vecInject_vecProject_of_mem {p q : ℕ} (hq : q ≤ p) {v : VectorL2 (Fin p)}
    (hv : v ∈ coordSubspace q p) :
    vecInject p q hq (vecProject q p hq v) = v := by
  refine Lp.ext ?_
  rw [mem_coordSubspace_ae_iff] at hv
  filter_upwards [vecInject_coeFn_ae p q hq (vecProject q p hq v),
    vecProject_coeFn_ae q p hq v, hv] with t hinj hproj hv0
  ext i
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin p) ↦ w i) hinj
  rw [h1]
  by_cases hi : (i : ℕ) < q
  · simp only [hi, ↓reduceDIte]
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin q) ↦ w ⟨i, hi⟩) hproj
  · simp only [hi, ↓reduceDIte]
    exact (hv0 i (not_lt.mp hi)).symm

/-- Range of `vecInject p q hq` as a submodule equals `coordSubspace q p`. -/
theorem range_vecInject (p q : ℕ) (hq : q ≤ p) :
    LinearMap.range (vecInject p q hq).toLinearMap = coordSubspace q p := by
  ext v
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ vecInject_mem_coordSubspace p q hq u,
    fun hv ↦ ⟨vecProject q p hq v, vecInject_vecProject_of_mem hq hv⟩⟩

/-- Set-level range of `vecInject p q hq` equals `coordSubspace q p`. -/
theorem set_range_vecInject (p q : ℕ) (hq : q ≤ p) :
    Set.range (vecInject p q hq) = (coordSubspace q p : Set (VectorL2 (Fin p))) := by
  ext v
  simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ vecInject_mem_coordSubspace p q hq u,
    fun hv ↦ ⟨vecProject q p hq v, vecInject_vecProject_of_mem hq hv⟩⟩

/-- Linear isometric equivalence $\mathcal{L}_2([0, \infty), \mathbb{R}^q) \simeq_{\mathrm{iso}}
\mathrm{coordSubspace}(q, p)$ for $q \le p$. -/
def vecInjectEquiv (p q : ℕ) (hq : q ≤ p) :
    VectorL2 (Fin q) ≃ₗᵢ[ℝ] coordSubspace q p where
  toFun u := ⟨vecInject p q hq u, vecInject_mem_coordSubspace p q hq u⟩
  invFun v := vecProject q p hq v.1
  left_inv u := vecProject_vecInject p q hq u
  right_inv v := Subtype.ext (vecInject_vecProject_of_mem hq v.2)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  norm_map' u := (vecInject p q hq).norm_map u

@[simp, grind =]
theorem vecInjectEquiv_apply (p q : ℕ) (hq : q ≤ p) (u : VectorL2 (Fin q)) :
    (vecInjectEquiv p q hq u : VectorL2 (Fin p)) = vecInject p q hq u := by rfl

@[simp, grind =]
theorem vecInjectEquiv_symm_apply (p q : ℕ) (hq : q ≤ p) (v : coordSubspace q p) :
    (vecInjectEquiv p q hq).symm v = vecProject q p hq v.1 := by rfl

/-- Linear isometric equivalence $\mathrm{coordSubspace}(p, q) \simeq_{\mathrm{iso}}
\mathcal{L}_2([0, \infty), \mathbb{R}^p)$ for $p \le q$. -/
def vecProjectEquiv (p q : ℕ) (hp : p ≤ q) :
    coordSubspace p q ≃ₗᵢ[ℝ] VectorL2 (Fin p) :=
  (vecInjectEquiv q p hp).symm

@[simp, grind =]
theorem vecProjectEquiv_apply (p q : ℕ) (hp : p ≤ q) (v : coordSubspace p q) :
    vecProjectEquiv p q hp v = vecProject p q hp v.1 := by rfl

@[simp, grind =]
theorem vecProjectEquiv_symm_apply (p q : ℕ) (hp : p ≤ q) (u : VectorL2 (Fin p)) :
    ((vecProjectEquiv p q hp).symm u : VectorL2 (Fin q)) = vecInject q p hp u := by rfl

/-- `truncL2` commutes with `vecInject`. -/
@[simp, grind =]
theorem truncL2_vecInject (T : ℝ) (p q : ℕ) (hq : q ≤ p) (u : VectorL2 (Fin q)) :
    truncL2 T (vecInject p q hq u) = vecInject p q hq (truncL2 T u) := by
  refine Lp.ext ?_
  filter_upwards [truncL2_coeFn_ae T (vecInject p q hq u), vecInject_coeFn_ae p q hq u,
    vecInject_coeFn_ae p q hq (truncL2 T u), truncL2_coeFn_ae T u] with t ht1 hinj ht2 htu
  rw [ht1, ht2]
  by_cases hT : t ≤ T
  · rw [Set.indicator_of_mem hT] at htu ⊢
    rw [hinj, htu]
  · rw [Set.indicator_of_notMem hT] at htu ⊢
    rw [htu]
    ext i
    simp

/-- `truncL2` commutes with `vecProject`. -/
@[simp, grind =]
theorem truncL2_vecProject (T : ℝ) (p q : ℕ) (hp : p ≤ q) (u : VectorL2 (Fin q)) :
    truncL2 T (vecProject p q hp u) = vecProject p q hp (truncL2 T u) := by
  refine Lp.ext ?_
  filter_upwards [truncL2_coeFn_ae T (vecProject p q hp u), vecProject_coeFn_ae p q hp u,
    vecProject_coeFn_ae p q hp (truncL2 T u), truncL2_coeFn_ae T u] with t ht1 hproj1 hproj2 htu
  rw [ht1, hproj2]
  ext i
  by_cases hT : t ≤ T
  · rw [Set.indicator_of_mem hT] at htu ⊢
    have hi1 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hproj1
    rw [hi1, htu]
  · rw [Set.indicator_of_notMem hT] at htu ⊢
    simp [htu]

end CoordinateSubspaces

/-! ### 5. Non-vacuity and concrete domain witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

private lemma halfLineMeasure_Ioc_zero_one : halfLineMeasure (Set.Ioc (0 : ℝ) 1) = 1 := by
  rw [halfLineMeasure, Measure.restrict_apply measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici 0 = Set.Ioc 0 1 :=
    Set.inter_eq_left.mpr fun _ ht ↦ ht.1.le
  rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- Non-vacuity witness on `Fin 2` and `Fin 3`: constructs a nonzero signal `u : VectorL2 (Fin 2)`
of norm `√5`, embeds it isometrically into `coordSubspace 2 3 ⊆ VectorL2 (Fin 3)`, verifies
projection recovery, and constructs `w : VectorL2 (Fin 3)` outside `coordSubspace 2 3`. -/
theorem nonvacuity_coordSubspace_fin2_fin3 :
    ∃ (u : VectorL2 (Fin 2)) (w : VectorL2 (Fin 3)),
      ‖u‖ = Real.sqrt 5 ∧
      u ≠ 0 ∧
      vecInject 3 2 (by decide) u ∈ coordSubspace 2 3 ∧
      ‖vecInject 3 2 (by decide) u‖ = Real.sqrt 5 ∧
      vecProject 2 3 (by decide) (vecInject 3 2 (by decide) u) = u ∧
      w ∉ coordSubspace 2 3 := by
  have hμ_ne : halfLineMeasure (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [halfLineMeasure_Ioc_zero_one]; simp
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 2
  let c₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 2 then 1 else 0
  let u : VectorL2 (Fin 2) := indicatorConstLp 2 measurableSet_Ioc hμ_ne c₂
  let w : VectorL2 (Fin 3) := indicatorConstLp 2 measurableSet_Ioc hμ_ne c₃
  have hc₂ : ‖c₂‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg c₂), EuclideanSpace.norm_sq_eq]
    congr 1; simp [c₂, Fin.sum_univ_two]; norm_num
  have hu_norm : ‖u‖ = Real.sqrt 5 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), hc₂, Measure.real_def,
      halfLineMeasure_Ioc_zero_one]
    simp
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm0 : Real.sqrt 5 = 0 := by rw [← hu_norm, h0, norm_zero]
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne' hnorm0
  have hw_not : w ∉ coordSubspace 2 3 := by
    intro hw
    rw [mem_coordSubspace_iff] at hw
    have h2 : ∀ᵐ t ∂halfLineMeasure, w t 2 = 0 := hw 2 le_rfl
    have h_ae : ∀ᵐ t ∂halfLineMeasure, t ∈ Set.Ioc (0 : ℝ) 1 → (1 : ℝ) = 0 := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
        (hμs := hμ_ne) (c := c₃), h2] with t hwt hw0 ht
      have ht2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hwt
      rw [Set.indicator_of_mem ht] at ht2
      simp only [c₃, ↓reduceIte] at ht2
      exact ht2.symm.trans hw0
    rw [ae_iff] at h_ae
    simp only [not_imp, one_ne_zero, not_false_eq_true, and_true, Set.ofPred_mem_eq,
      halfLineMeasure_Ioc_zero_one, one_ne_zero] at h_ae
  refine ⟨u, w, hu_norm, hu_ne, vecInject_mem_coordSubspace 3 2 (by decide) u, ?_,
    vecProject_vecInject 3 2 (by decide) u, hw_not⟩
  rw [(vecInject 3 2 (by decide)).norm_map, hu_norm]

/-- Non-vacuity witness for `ExtendedVectorL2`, `mem_range_toExtended_iff_bdd`, `IsCausalOnL2`,
`causalExt`, `incGain_causalExt_eq`, and `nonIncGain_causalExt_eq` on `Fin 2`. -/
theorem nonvacuity_extended_and_causal_fin2 :
    ∃ (uExt : ExtendedVectorL2 (Fin 2)) (R : VectorL2 (Fin 2) → VectorL2 (Fin 2))
      (hR : IsCausalOnL2 R),
      uExt ∉ Set.range (toExtended (ι := Fin 2)) ∧
      IsCausalOnExt (causalExt R hR) ∧
      incGain R = 2 ∧
      extIncGain (causalExt R hR) = 2 ∧
      nonIncGain R = 2 ∧
      extNonIncGain (causalExt R hR) = 2 := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hc_norm : ‖c‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg c), EuclideanSpace.norm_sq_eq]; congr 1; simp [c]
  have hμ_Iic : ∀ T : ℝ, 0 ≤ T → halfLineMeasure (Set.Iic T) = ENNReal.ofReal T := fun T hT ↦ by
    rw [halfLineMeasure, Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ici,
      Real.volume_Icc, sub_zero]
  have hμ_ne : ∀ T : ℝ, 0 ≤ T → halfLineMeasure (Set.Iic T) ≠ ⊤ := fun T hT ↦ by
    rw [hμ_Iic T hT]; exact ENNReal.ofReal_ne_top
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ c
  have hf_loc : ∀ T : ℝ, 0 ≤ T → MemLp ((Set.Iic T).indicator f) 2 halfLineMeasure := fun T hT ↦
    (Lp.memLp (indicatorConstLp 2 (measurableSet_Iic (a := T)) (hμ_ne T hT) c)).ae_eq
      indicatorConstLp_coeFn
  let uExt : ExtendedVectorL2 (Fin 2) :=
    ExtendedVectorL2.ofFun f aestronglyMeasurable_const hf_loc
  have huExt_not : uExt ∉ Set.range (toExtended (ι := Fin 2)) := by
    rw [mem_range_toExtended_iff_bdd]
    rintro ⟨C, hC⟩
    let T : ℝ := C ^ 2 + 1
    have hT : 0 ≤ T := by positivity
    have htr : truncExt T uExt =
        indicatorConstLp 2 (measurableSet_Iic (a := T)) (hμ_ne T hT) c := by
      refine Lp.ext ((truncExt_coeFn_ae T uExt).trans ?_)
      have h_ind : (Set.Iic T).indicator uExt.1 =ᵐ[halfLineMeasure] (Set.Iic T).indicator f := by
        filter_upwards [ExtendedVectorL2.ofFun_coeFn_ae f aestronglyMeasurable_const hf_loc]
          with t ht
        simp only [Set.indicator_apply]
        split_ifs
        · exact ht
        · rfl
      exact h_ind.trans indicatorConstLp_coeFn.symm
    have hnorm : ‖truncExt T uExt‖ = Real.sqrt 2 * Real.sqrt T := by
      rw [htr, norm_indicatorConstLp (by norm_num) (by norm_num), hc_norm, Measure.real_def,
        hμ_Iic T hT, ENNReal.toReal_ofReal hT, ENNReal.toReal_ofNat]
      simp only [Real.sqrt_eq_rpow]
    have hle : Real.sqrt 2 * Real.sqrt T ≤ C := by rw [← hnorm]; exact hC T hT
    have hgt : C < Real.sqrt 2 * Real.sqrt T := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2 : C < Real.sqrt T := by
        rcases le_or_gt C 0 with hC0 | hC0
        · exact hC0.trans_lt (Real.sqrt_pos.mpr (by positivity))
        · exact Real.lt_sqrt_of_sq_lt (by linarith : C ^ 2 < T)
      nlinarith [Real.sqrt_nonneg T]
    linarith
  let R : VectorL2 (Fin 2) → VectorL2 (Fin 2) := fun u ↦ (2 : ℝ) • u
  have hR : IsCausalOnL2 R := fun T _ u ↦ by simp only [R, map_smul, truncL2_truncL2, min_self]
  have hμ01 : halfLineMeasure (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [halfLineMeasure_Ioc_zero_one]; simp
  let x₀ : VectorL2 (Fin 2) := indicatorConstLp 2 measurableSet_Ioc hμ01 c
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hnorm : ‖x₀‖ = Real.sqrt 2 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), hc_norm, Measure.real_def,
        halfLineMeasure_Ioc_zero_one]; simp
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (by rw [← hnorm, h0, norm_zero])
  have h_inc : incGain R = 2 := by
    refine le_antisymm ?_ ?_
    · calc incGain R
          ≤ ENNReal.ofReal 2 := (incGain_le_ofReal_iff (by norm_num)).mpr fun x₁ x₂ ↦ by
            simp only [R, ← smul_sub, norm_smul, Real.norm_ofNat, le_rfl]
        _ = 2 := by norm_num
    · rw [incGain_def]
      refine le_trans ?_ (le_iSup_of_le x₀ (le_iSup_of_le 0 (le_iSup_of_le hx₀_ne le_rfl)))
      have hratio : ‖R x₀ - R 0‖ / ‖x₀ - 0‖ = 2 := by
        simp only [R, smul_zero, sub_zero, norm_smul, Real.norm_ofNat]
        rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx₀_ne)]
      rw [hratio]; norm_num
  have h_non : nonIncGain R = 2 := by
    refine le_antisymm ?_ ?_
    · calc nonIncGain R
          ≤ ENNReal.ofReal 2 := (nonIncGain_le_ofReal_iff (by norm_num)).mpr fun x _ ↦ by
            simp only [R, norm_smul, Real.norm_ofNat, le_rfl]
        _ = 2 := by norm_num
    · rw [nonIncGain_def]
      refine le_trans ?_ (le_iSup_of_le x₀ (le_iSup_of_le hx₀_ne le_rfl))
      have hratio : ‖R x₀‖ / ‖x₀‖ = 2 := by
        simp only [R, norm_smul, Real.norm_ofNat]
        rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx₀_ne)]
      rw [hratio]; norm_num
  exact ⟨uExt, R, hR, huExt_not, isCausalOnExt_causalExt R hR, h_inc,
    (incGain_causalExt_eq R hR).trans h_inc, h_non, (nonIncGain_causalExt_eq R hR).trans h_non⟩

end Witnesses

end Dynamics
