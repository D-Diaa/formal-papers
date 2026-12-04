module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import PaperLib.InformationTheory.MimoCapacity.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Water-Filling Power Allocation over Parallel and Matrix Gaussian Channels

This module develops the convex optimization theory of water-filling power allocation across
parallel Gaussian channels with gains $g : \iota \to \mathbb{R}$ and power budget $P \ge 0$
over a finite index type $\iota$, together with its complex positive-semidefinite matrix
generalization for $\log\mathrm{Re}\det(\mathbf{I}_\iota + \mathbf{D}\mathbf{\Lambda}\mathbf{D})$.

## Main definitions

- `PaperLib.InformationTheory.waterFillingModeAlloc`: single-mode allocation
  $p(\xi, \mu) = \max(0, \mu - \xi^{-1})$ for $\xi > 0$ and $0$ for $\xi \le 0$.
- `PaperLib.InformationTheory.waterFillingTotal`: total allocated power
  $T_g(\mu) = \sum_{i \in \iota} p(g_i, \mu)$ as a function of the water level $\mu$.
- `PaperLib.InformationTheory.waterFillingLevel`: canonical water-filling level
  $\mu^\star(g, P) = \inf \{ \mu \ge 0 \mid P \le T_g(\mu) \}$.
- `PaperLib.InformationTheory.waterFillingAlloc`: optimal power allocation
  $p_i^\star(g, P) = p(g_i, \mu^\star(g, P))$.
- `PaperLib.InformationTheory.scaledWaterFillingAlloc`: bandwidth-scaled allocation
  $p_i^{\star,\kappa}(g, P) = p_i^\star(g / \kappa, P)$.
- `PaperLib.InformationTheory.waterFillingCov`: diagonal complex water-filling transmit
  covariance matrix $\mathrm{diag}(p_i^\star(g, P))_{i \in \iota}$.

## Main results

- `PaperLib.InformationTheory.waterFillingModeAlloc_kkt`: single-mode KKT optimality conditions.
- `PaperLib.InformationTheory.existsUnique_waterFillingLevel` and
  `PaperLib.InformationTheory.waterFillingTotal_waterFillingLevel`: IVT existence, uniqueness, and
  exact budget saturation $\sum_{i \in \iota} p_i^\star(g, P) = P$.
- `PaperLib.InformationTheory.waterFillingAlloc_eq_of_large_power`: high-power closed-form
  expansion once all subchannels are active.
- `PaperLib.InformationTheory.waterFillingAlloc_mono`,
  `PaperLib.InformationTheory.waterFillingAlloc_lipschitz`,
  `PaperLib.InformationTheory.waterFillingAlloc_sum_logb_strictMono`,
  `PaperLib.InformationTheory.measurable_waterFillingLevel`, and
  `PaperLib.InformationTheory.measurable_waterFillingAlloc`: monotonicity, Lipschitz continuity,
  strict sum-rate monotonicity, and Borel measurability.
- `PaperLib.InformationTheory.sum_log_le_sum_log_waterFillingAlloc`,
  `PaperLib.InformationTheory.sum_logb_two_le_sum_logb_two_waterFillingAlloc`,
  `PaperLib.InformationTheory.scaledWaterFillingAlloc_eq_mul_waterFillingAlloc`, and
  `PaperLib.InformationTheory.sum_mul_logb_two_le_scaledWaterFillingAlloc`: global optimality and
  fractional-bandwidth scaling for parallel Gaussian channels.
- `PaperLib.InformationTheory.posLogDet_diagonal_mul_le_waterFilling`,
  `PaperLib.InformationTheory.eq_diagonal_of_posDef_re_det_eq_prod_diag`, and
  `PaperLib.InformationTheory.eq_waterFillingCov_of_posLogDet_eq`: Hadamard equality criterion,
  global PSD optimality, and strict uniqueness of `waterFillingCov`.

## References

- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, 2006, DOI `10.1002/047174882x`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, DOI `10.1017/cbo9780511804441`.
- Robert G. Gallager, *Information Theory and Reliable Communication*, John Wiley & Sons, 1968,
  ISBN `978-0-471-29048-3`.
- Angel Lozano, Antonia Maria Tulino, and Sergio Verdú, *Optimum power allocation for parallel
  Gaussian channels with arbitrary input distributions*, IEEE Trans. Inf. Theory (2006),
  DOI `10.1109/tit.2006.876220`.

## Tags

information theory, channel capacity, water-filling, convex optimization, MIMO
-/

public section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder

namespace PaperLib.InformationTheory

/-! ### 1. Single-mode water-filling allocation and KKT conditions -/

section ModeAlloc

/-- Single-mode water-filling power allocation `max 0 (μ - ξ⁻¹)` for positive channel gain
`ξ > 0` and water level `μ`, vanishing when `ξ ≤ 0`. -/
noncomputable def waterFillingModeAlloc (ξ μ : ℝ) : ℝ :=
  if 0 < ξ then max 0 (μ - ξ⁻¹) else 0

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.waterFillingModeAlloc`. -/
theorem waterFillingModeAlloc_def (ξ μ : ℝ) :
    waterFillingModeAlloc ξ μ = if 0 < ξ then max 0 (μ - ξ⁻¹) else 0 := by rfl

/-- Water-filling allocates zero power to a subchannel with zero gain. -/
theorem waterFillingModeAlloc_zero_gain (μ : ℝ) : waterFillingModeAlloc 0 μ = 0 := by
  simp [waterFillingModeAlloc_def]

/-- Water-filling allocates zero power whenever the subchannel gain is nonpositive. -/
@[simp]
theorem waterFillingModeAlloc_nonpos_gain {ξ : ℝ} (hξ : ξ ≤ 0) (μ : ℝ) :
    waterFillingModeAlloc ξ μ = 0 := by
  rw [waterFillingModeAlloc_def, ite_eq_right_iff]
  intro hlt
  exact absurd hlt (not_lt_of_ge hξ)

/-- Explicit `max` formula for `waterFillingModeAlloc` when the channel gain is positive. -/
theorem waterFillingModeAlloc_pos_gain {ξ : ℝ} (hξ : 0 < ξ) (μ : ℝ) :
    waterFillingModeAlloc ξ μ = max 0 (μ - ξ⁻¹) := by
  rw [waterFillingModeAlloc_def, ite_eq_left_iff]
  intro hnot
  exact absurd hξ hnot

/-- Single-mode water-filling power allocation is always nonnegative. -/
@[simp]
theorem waterFillingModeAlloc_nonneg (ξ μ : ℝ) : 0 ≤ waterFillingModeAlloc ξ μ := by
  rw [waterFillingModeAlloc_def]
  split_ifs
  · exact le_max_left 0 _
  · exact le_rfl

/-- Water-filling allocates zero power at any nonpositive water level `μ ≤ 0`. -/
@[simp]
theorem waterFillingModeAlloc_nonpos_level (ξ : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    waterFillingModeAlloc ξ μ = 0 := by
  rw [waterFillingModeAlloc_def]
  split_ifs with hξ
  · have hinv : 0 < ξ⁻¹ := inv_pos.mpr hξ
    exact max_eq_left (by linarith)
  · rfl

/-- Single-mode water-filling allocation is monotone nondecreasing in the water level `μ`. -/
theorem waterFillingModeAlloc_monotone (ξ : ℝ) : Monotone (waterFillingModeAlloc ξ) := by
  intro μ₁ μ₂ hμ
  rw [waterFillingModeAlloc_def, waterFillingModeAlloc_def]
  split_ifs
  · exact max_le_max le_rfl (sub_le_sub_right hμ _)
  · exact le_rfl

/-- Single-mode water-filling allocation is continuous in the water level `μ`. -/
@[fun_prop]
theorem continuous_waterFillingModeAlloc (ξ : ℝ) : Continuous (waterFillingModeAlloc ξ) := by
  rw [show waterFillingModeAlloc ξ = fun μ ↦ if 0 < ξ then max 0 (μ - ξ⁻¹) else 0 from rfl]
  split_ifs
  · exact continuous_const.max (continuous_id.sub continuous_const)
  · exact continuous_const

/-- For `ξ > 0`, single-mode water-filling allocates zero power whenever `μ ≤ ξ⁻¹`. -/
theorem waterFillingModeAlloc_eq_zero_of_le {ξ μ : ℝ} (hξ : 0 < ξ) (hμ : μ ≤ ξ⁻¹) :
    waterFillingModeAlloc ξ μ = 0 := by
  rw [waterFillingModeAlloc_pos_gain hξ, max_eq_left (sub_nonpos.mpr hμ)]

/-- For `ξ > 0`, single-mode water-filling allocates `μ - ξ⁻¹` whenever `ξ⁻¹ ≤ μ`. -/
theorem waterFillingModeAlloc_eq_sub_of_le {ξ μ : ℝ} (hξ : 0 < ξ) (hμ : ξ⁻¹ ≤ μ) :
    waterFillingModeAlloc ξ μ = μ - ξ⁻¹ := by
  rw [waterFillingModeAlloc_pos_gain hξ, max_eq_right (sub_nonneg.mpr hμ)]

/-- For `ξ > 0`, single-mode water-filling allocates `μ - ξ⁻¹` whenever `ξ⁻¹ < μ`. -/
theorem waterFillingModeAlloc_eq_sub_of_lt {ξ μ : ℝ} (hξ : 0 < ξ) (hμ : ξ⁻¹ < μ) :
    waterFillingModeAlloc ξ μ = μ - ξ⁻¹ :=
  waterFillingModeAlloc_eq_sub_of_le hξ hμ.le

/-- **Karush–Kuhn–Tucker optimality conditions** for single-mode water-filling: for `ξ ≥ 0` and
`μ > 0`, the marginal logarithmic gain `ξ / (1 + ξ * p)` is at most `μ⁻¹`, with equality
whenever `p > 0`. -/
theorem waterFillingModeAlloc_kkt {ξ μ : ℝ} (hξ : 0 ≤ ξ) (hμ : 0 < μ) :
    ξ / (1 + ξ * waterFillingModeAlloc ξ μ) ≤ μ⁻¹ ∧
      (μ⁻¹ - ξ / (1 + ξ * waterFillingModeAlloc ξ μ)) * waterFillingModeAlloc ξ μ = 0 := by
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · simp [inv_nonneg.mpr hμ.le]
  · rcases le_or_gt μ ξ⁻¹ with hle | hlt
    · rw [waterFillingModeAlloc_eq_zero_of_le hξ_pos hle]
      simp only [mul_zero, add_zero, div_one]
      exact ⟨(le_inv_comm₀ hμ hξ_pos).mp hle, by simp⟩
    · rw [waterFillingModeAlloc_eq_sub_of_lt hξ_pos hlt]
      have hden : 1 + ξ * (μ - ξ⁻¹) = ξ * μ := by
        field_simp [hξ_pos.ne']
        ring
      have hdiv : ξ / (1 + ξ * (μ - ξ⁻¹)) = μ⁻¹ := by
        rw [hden, div_mul_cancel_left₀ hξ_pos.ne']
      rw [hdiv]
      exact ⟨le_rfl, by simp⟩

end ModeAlloc

/-! ### 2. Total allocated power and existence/uniqueness of the water level -/

section TotalAndLevel

variable {ι : Type*} [Fintype ι]

/-- Total water-filling power allocated across all subchannels at water level `μ`. -/
noncomputable def waterFillingTotal (g : ι → ℝ) (μ : ℝ) : ℝ :=
  ∑ i : ι, waterFillingModeAlloc (g i) μ

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.waterFillingTotal`. -/
theorem waterFillingTotal_def (g : ι → ℝ) :
    waterFillingTotal g = fun μ : ℝ ↦ ∑ i : ι, waterFillingModeAlloc (g i) μ := by rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.waterFillingTotal`. -/
theorem waterFillingTotal_apply (g : ι → ℝ) (μ : ℝ) :
    waterFillingTotal g μ = ∑ i : ι, waterFillingModeAlloc (g i) μ := by rfl

/-- Explicit `max` formula for `waterFillingTotal` when all channel gains are positive. -/
theorem waterFillingTotal_eq_sum_max {g : ι → ℝ} (hg : ∀ i, 0 < g i) (μ : ℝ) :
    waterFillingTotal g μ = ∑ i : ι, max 0 (μ - (g i)⁻¹) := by
  rw [waterFillingTotal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ waterFillingModeAlloc_pos_gain (hg i) μ

/-- Total water-filling allocated power is always nonnegative. -/
@[simp]
theorem waterFillingTotal_nonneg (g : ι → ℝ) (μ : ℝ) : 0 ≤ waterFillingTotal g μ :=
  Finset.sum_nonneg fun i _ ↦ waterFillingModeAlloc_nonneg (g i) μ

/-- At any nonpositive water level `μ ≤ 0`, the total allocated power vanishes. -/
@[simp]
theorem waterFillingTotal_of_nonpos (g : ι → ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    waterFillingTotal g μ = 0 := by
  simp [waterFillingTotal_apply, waterFillingModeAlloc_nonpos_level _ hμ]

/-- Continuity of `waterFillingTotal g` in the water level `μ`. -/
@[fun_prop]
theorem continuous_waterFillingTotal (g : ι → ℝ) : Continuous (waterFillingTotal g) := by
  rw [waterFillingTotal_def]
  fun_prop

/-- Monotonicity of `waterFillingTotal g` in the water level `μ`. -/
theorem monotone_waterFillingTotal (g : ι → ℝ) : Monotone (waterFillingTotal g) := by
  intro μ₁ μ₂ hμ
  exact Finset.sum_le_sum fun i _ ↦ waterFillingModeAlloc_monotone (g i) hμ

/-- Strict monotonicity of `waterFillingTotal` above any active positive-gain threshold. -/
theorem waterFillingTotal_lt_of_lt {g : ι → ℝ} {i₀ : ι} (hi₀ : 0 < g i₀) {μ₁ μ₂ : ℝ}
    (hμ₁ : (g i₀)⁻¹ ≤ μ₁) (hlt : μ₁ < μ₂) :
    waterFillingTotal g μ₁ < waterFillingTotal g μ₂ := by
  rw [waterFillingTotal_apply, waterFillingTotal_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ waterFillingModeAlloc_monotone (g i) hlt.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [waterFillingModeAlloc_eq_sub_of_le hi₀ hμ₁,
    waterFillingModeAlloc_eq_sub_of_lt hi₀ (lt_of_le_of_lt hμ₁ hlt)]
  exact sub_lt_sub_right hlt _

/-- Linear lower bound `card(ι) * μ - ∑ i, (g i)⁻¹ ≤ waterFillingTotal g μ` for positive gains. -/
theorem card_mul_sub_sum_inv_le_waterFillingTotal {g : ι → ℝ} (hg : ∀ i, 0 < g i) (μ : ℝ) :
    (Fintype.card ι : ℝ) * μ - ∑ i : ι, (g i)⁻¹ ≤ waterFillingTotal g μ := by
  calc (Fintype.card ι : ℝ) * μ - ∑ i : ι, (g i)⁻¹
      = ∑ i : ι, (μ - (g i)⁻¹) := by
          simp [Finset.sum_sub_distrib, nsmul_eq_mul]
    _ ≤ ∑ i : ι, max 0 (μ - (g i)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ le_max_right 0 _
    _ = waterFillingTotal g μ := (waterFillingTotal_eq_sum_max hg μ).symm

/-- Whenever at least one channel gain is positive, `waterFillingTotal g μ` diverges to `+∞`. -/
theorem tendsto_waterFillingTotal_atTop {g : ι → ℝ} (hne : ∃ i, 0 < g i) :
    Tendsto (waterFillingTotal g) atTop atTop := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hle : ∀ μ : ℝ, μ - (g i₀)⁻¹ ≤ waterFillingTotal g μ := fun μ ↦
    calc μ - (g i₀)⁻¹ ≤ max 0 (μ - (g i₀)⁻¹) := le_max_right 0 _
      _ = waterFillingModeAlloc (g i₀) μ := (waterFillingModeAlloc_pos_gain hi₀ μ).symm
      _ ≤ waterFillingTotal g μ :=
          Finset.single_le_sum (fun j _ ↦ waterFillingModeAlloc_nonneg (g j) μ)
            (Finset.mem_univ i₀)
  exact tendsto_atTop_mono hle (tendsto_id.atTop_add tendsto_const_nhds)

/-- **Existence and uniqueness of the water level**: when at least one subchannel gain is positive,
for every `P > 0` there exists a unique `μ > 0` satisfying `waterFillingTotal g μ = P`. -/
theorem existsUnique_waterFillingLevel {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 < P) :
    ∃! μ : ℝ, 0 < μ ∧ waterFillingTotal g μ = P := by
  classical
  let sPos : Finset ι := Finset.univ.filter fun i ↦ 0 < g i
  obtain ⟨i_pos, hi_pos⟩ := hne
  have hsPos_ne : sPos.Nonempty := ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image sPos g hsPos_ne
  have hi₀ : 0 < g i₀ := (Finset.mem_filter.mp hi₀_mem).2
  set μ₀ : ℝ := (g i₀)⁻¹
  set μ₁ : ℝ := (g i₀)⁻¹ + P
  have hμ₀_pos : 0 < μ₀ := inv_pos.mpr hi₀
  have hμ₀_le : μ₀ ≤ μ₁ := le_add_of_nonneg_right hP.le
  have hS₀ : waterFillingTotal g μ₀ = 0 := by
    rw [waterFillingTotal_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hpos : 0 < g i
    · have hi_mem : i ∈ sPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      exact waterFillingModeAlloc_eq_zero_of_le hpos (inv_anti₀ hpos (hi₀_max i hi_mem))
    · exact waterFillingModeAlloc_nonpos_gain (not_lt.mp hpos) μ₀
  have hS₁ : P ≤ waterFillingTotal g μ₁ := by
    have hp : waterFillingModeAlloc (g i₀) μ₁ = P := by
      rw [waterFillingModeAlloc_eq_sub_of_lt hi₀ (lt_add_of_pos_right _ hP)]
      ring
    rw [← hp, waterFillingTotal_apply]
    exact Finset.single_le_sum (fun i _ ↦ waterFillingModeAlloc_nonneg (g i) μ₁)
      (Finset.mem_univ i₀)
  have hmem : P ∈ Set.Icc (waterFillingTotal g μ₀) (waterFillingTotal g μ₁) := by
    rw [hS₀]
    exact ⟨hP.le, hS₁⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc hμ₀_le
    (continuous_waterFillingTotal g).continuousOn hmem
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀_pos hμ_mem.1
  refine ⟨μ, ⟨hμ_pos, hμ_eq⟩, ?_⟩
  rintro μ' ⟨_, hμ'_eq⟩
  have hμ₀_le' : μ₀ ≤ μ' := by
    by_contra hnot
    have hlt : μ' < μ₀ := lt_of_not_ge hnot
    have hle : waterFillingTotal g μ' ≤ 0 := by
      rw [← hS₀]
      exact monotone_waterFillingTotal g hlt.le
    linarith
  rcases lt_trichotomy μ' μ with hlt | rfl | hgt
  · have hlt_S := waterFillingTotal_lt_of_lt hi₀ hμ₀_le' hlt
    linarith
  · rfl
  · have hlt_S := waterFillingTotal_lt_of_lt hi₀ hμ_mem.1 hgt
    linarith

/-- The canonical water-filling level `μ⋆(g, P)` for channel gains `g` and power budget `P`. -/
noncomputable def waterFillingLevel (g : ι → ℝ) (P : ℝ) : ℝ :=
  sInf {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ}

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.waterFillingLevel`. -/
theorem waterFillingLevel_def (g : ι → ℝ) (P : ℝ) :
    waterFillingLevel g P = sInf {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ} := by rfl

private lemma waterFillingLevel_set_bddBelow (g : ι → ℝ) (P : ℝ) :
    BddBelow {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ} :=
  ⟨0, fun _ hx ↦ hx.1⟩

private lemma waterFillingLevel_set_nonempty {g : ι → ℝ} (hne : ∃ i, 0 < g i) (P : ℝ) :
    {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ}.Nonempty := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_waterFillingTotal_atTop hne).eventually_ge_atTop P)
  exact ⟨max 0 M, le_max_left 0 M, hM (max 0 M) (le_max_right 0 M)⟩

/-- The water-filling level is always nonnegative. -/
@[simp]
theorem waterFillingLevel_nonneg (g : ι → ℝ) (P : ℝ) : 0 ≤ waterFillingLevel g P := by
  rw [waterFillingLevel_def]
  by_cases hne : {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ}.Nonempty
  · exact le_csInf hne fun _ hx ↦ hx.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- For any nonpositive budget `P ≤ 0`, the water-filling level vanishes. -/
@[simp]
theorem waterFillingLevel_of_nonpos (g : ι → ℝ) {P : ℝ} (hP : P ≤ 0) :
    waterFillingLevel g P = 0 := by
  apply le_antisymm _ (waterFillingLevel_nonneg g P)
  refine csInf_le (waterFillingLevel_set_bddBelow g P) ⟨le_rfl, ?_⟩
  rw [waterFillingTotal_of_nonpos g le_rfl]
  exact hP

/-- When all channel gains are nonpositive, the water-filling level vanishes for every `P`. -/
theorem waterFillingLevel_eq_zero_of_nonpos_gains {g : ι → ℝ} (hg : ∀ i, g i ≤ 0) (P : ℝ) :
    waterFillingLevel g P = 0 := by
  rcases le_or_gt P 0 with hP | hP
  · exact waterFillingLevel_of_nonpos g hP
  · have htot : ∀ μ : ℝ, waterFillingTotal g μ = 0 := fun μ ↦ by
      rw [waterFillingTotal_apply]
      exact Finset.sum_eq_zero fun i _ ↦ waterFillingModeAlloc_nonpos_gain (hg i) μ
    have hemp : {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ} = ∅ := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      rwa [htot μ]
    rw [waterFillingLevel_def, hemp, Real.sInf_empty]

/-- For `P > 0` and at least one positive gain, the water-filling level is strictly positive. -/
theorem waterFillingLevel_pos {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 < P) :
    0 < waterFillingLevel g P := by
  by_contra hle
  push Not at hle
  have h0 : waterFillingLevel g P = 0 := le_antisymm hle (waterFillingLevel_nonneg g P)
  have hmem : waterFillingLevel g P ∈ {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ} :=
    IsClosed.csInf_mem
      (isClosed_Ici.inter (isClosed_le continuous_const (continuous_waterFillingTotal g)))
      (waterFillingLevel_set_nonempty hne P) (waterFillingLevel_set_bddBelow g P)
  rw [h0] at hmem
  change 0 ≤ (0 : ℝ) ∧ P ≤ waterFillingTotal g 0 at hmem
  have htot0 := waterFillingTotal_of_nonpos g (le_refl (0 : ℝ))
  linarith [hmem.2]

/-- At `μ⋆ = waterFillingLevel g P` with `P ≥ 0` and at least one positive gain, the total
allocated power equals `P` exactly. -/
theorem waterFillingTotal_waterFillingLevel {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P : ℝ}
    (hP : 0 ≤ P) :
    waterFillingTotal g (waterFillingLevel g P) = P := by
  rcases eq_or_lt_of_le hP with rfl | hPpos
  · rw [waterFillingLevel_of_nonpos g le_rfl, waterFillingTotal_of_nonpos g le_rfl]
  have hclosed : IsClosed {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ} :=
    isClosed_Ici.inter (isClosed_le continuous_const (continuous_waterFillingTotal g))
  have hmem := hclosed.csInf_mem (waterFillingLevel_set_nonempty hne P)
    (waterFillingLevel_set_bddBelow g P)
  refine le_antisymm ?_ hmem.2
  by_contra hgt
  push Not at hgt
  have hμpos : 0 < waterFillingLevel g P := waterFillingLevel_pos hne hPpos
  have hcont : ContinuousAt (waterFillingTotal g) (waterFillingLevel g P) :=
    (continuous_waterFillingTotal g).continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont
    ((waterFillingTotal g (waterFillingLevel g P) - P) / 2) (by linarith)
  set μ' := max (waterFillingLevel g P / 2) (waterFillingLevel g P - δ / 2)
  have hμ'0 : 0 ≤ μ' := le_trans (by linarith) (le_max_left _ _)
  have hμ'lt : μ' < waterFillingLevel g P := max_lt (by linarith) (by linarith)
  have hdist : dist μ' (waterFillingLevel g P) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hμ'lt)]
    have : waterFillingLevel g P - δ / 2 ≤ μ' := le_max_right _ _
    linarith
  have hval := hδ hdist
  rw [Real.dist_eq, abs_lt] at hval
  have hP_le : P ≤ waterFillingTotal g μ' := by linarith [hval.1]
  have hle : waterFillingLevel g P ≤ μ' :=
    csInf_le (waterFillingLevel_set_bddBelow g P) ⟨hμ'0, hP_le⟩
  linarith

/-- Uniqueness of the water-filling level for positive power `P > 0` when at least one gain is
positive. -/
theorem eq_waterFillingLevel_of_sum_eq {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 < P)
    {μ : ℝ} (hμ : waterFillingTotal g μ = P) :
    μ = waterFillingLevel g P := by
  have hμpos : 0 < μ := by
    by_contra hle
    push Not at hle
    rw [waterFillingTotal_of_nonpos g hle] at hμ
    linarith
  have hstar_pos : 0 < waterFillingLevel g P := waterFillingLevel_pos hne hP
  have hstar_eq : waterFillingTotal g (waterFillingLevel g P) = P :=
    waterFillingTotal_waterFillingLevel hne hP.le
  exact (existsUnique_waterFillingLevel hne hP).unique ⟨hμpos, hμ⟩ ⟨hstar_pos, hstar_eq⟩

end TotalAndLevel

/-! ### 3. Optimal power allocation, bounds, regularity, and measurability -/

section AllocProperties

variable {ι : Type*} [Fintype ι]

/-- Optimal water-filling power allocation `waterFillingModeAlloc (g i) (waterFillingLevel g P)`. -/
noncomputable def waterFillingAlloc (g : ι → ℝ) (P : ℝ) (i : ι) : ℝ :=
  waterFillingModeAlloc (g i) (waterFillingLevel g P)

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.waterFillingAlloc`. -/
theorem waterFillingAlloc_def (g : ι → ℝ) (P : ℝ) :
    waterFillingAlloc g P = fun i : ι ↦ waterFillingModeAlloc (g i) (waterFillingLevel g P) := by
  rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.waterFillingAlloc`. -/
theorem waterFillingAlloc_apply (g : ι → ℝ) (P : ℝ) (i : ι) :
    waterFillingAlloc g P i = waterFillingModeAlloc (g i) (waterFillingLevel g P) := by rfl

/-- Explicit `max` formula for `waterFillingAlloc` on a positive-gain channel. -/
theorem waterFillingAlloc_eq_max_of_pos {g : ι → ℝ} (P : ℝ) {i : ι} (hi : 0 < g i) :
    waterFillingAlloc g P i = max 0 (waterFillingLevel g P - (g i)⁻¹) :=
  waterFillingModeAlloc_pos_gain hi (waterFillingLevel g P)

/-- Water-filling allocates zero power to any subchannel with nonpositive gain. -/
theorem waterFillingAlloc_eq_zero_of_nonpos_gain {g : ι → ℝ} (P : ℝ) {i : ι} (hi : g i ≤ 0) :
    waterFillingAlloc g P i = 0 :=
  waterFillingModeAlloc_nonpos_gain hi (waterFillingLevel g P)

/-- Every water-filling power allocation is nonnegative. -/
theorem waterFillingAlloc_nonneg (g : ι → ℝ) (P : ℝ) (i : ι) :
    0 ≤ waterFillingAlloc g P i :=
  waterFillingModeAlloc_nonneg (g i) (waterFillingLevel g P)

/-- The water-filling allocations sum to `P` whenever `P ≥ 0` and at least one gain is
positive. -/
theorem sum_waterFillingAlloc_eq {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 ≤ P) :
    ∑ i : ι, waterFillingAlloc g P i = P :=
  waterFillingTotal_waterFillingLevel hne hP

/-- Each individual water-filling allocation is bounded above by the total budget `P`. -/
theorem waterFillingAlloc_le_total {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 ≤ P)
    (i : ι) : waterFillingAlloc g P i ≤ P := by
  calc waterFillingAlloc g P i
      ≤ ∑ j : ι, waterFillingAlloc g P j :=
          Finset.single_le_sum (fun j _ ↦ waterFillingAlloc_nonneg g P j) (Finset.mem_univ i)
    _ = P := sum_waterFillingAlloc_eq hne hP

/-- Lower bound `P / |ι| ≤ waterFillingLevel g P` whenever `P ≥ 0` and at least one gain is
positive. -/
theorem waterFillingLevel_ge_div_card {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 ≤ P) :
    P / Fintype.card ι ≤ waterFillingLevel g P := by
  have ⟨i₀, _⟩ := hne
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (@Fintype.card_pos ι _ ⟨i₀⟩)
  rw [div_le_iff₀ hcard, mul_comm]
  calc P = ∑ i : ι, waterFillingAlloc g P i := (sum_waterFillingAlloc_eq hne hP).symm
    _ ≤ ∑ _i : ι, waterFillingLevel g P := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hgi : 0 < g i
          · rw [waterFillingAlloc_eq_max_of_pos P hgi]
            have : 0 < (g i)⁻¹ := inv_pos.mpr hgi
            exact max_le (waterFillingLevel_nonneg g P) (by linarith)
          · rw [waterFillingAlloc_eq_zero_of_nonpos_gain P (not_lt.mp hgi)]
            exact waterFillingLevel_nonneg g P
    _ = (Fintype.card ι : ℝ) * waterFillingLevel g P := by simp [nsmul_eq_mul]

/-- Upper bound `waterFillingLevel g P ≤ P / |ι| + |ι|⁻¹ * ∑ i, (g i)⁻¹` for positive gains. -/
theorem waterFillingLevel_le_div_card_add [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) {P : ℝ}
    (hP : 0 ≤ P) :
    waterFillingLevel g P ≤ P / Fintype.card ι + (∑ i : ι, (g i)⁻¹) / Fintype.card ι := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : ∃ i, 0 < g i := ⟨i₀, hg i₀⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := card_mul_sub_sum_inv_le_waterFillingTotal hg (waterFillingLevel g P)
  rw [waterFillingTotal_waterFillingLevel hne hP] at h1
  rw [← add_div, le_div_iff₀ hcard, mul_comm]
  linarith

/-- Uniform lower bound `1 + g i * p_i^\star ≥ (P / |ι|) * g i` valid for all `P ≥ 0`. -/
theorem one_add_mul_waterFillingAlloc_ge {g : ι → ℝ} (hg : ∀ i, 0 < g i) {P : ℝ} (hP : 0 ≤ P)
    (i : ι) :
    P / Fintype.card ι * g i ≤ 1 + g i * waterFillingAlloc g P i := by
  have hμ := waterFillingLevel_ge_div_card ⟨i, hg i⟩ hP
  have hgi := hg i
  have hge : waterFillingLevel g P - (g i)⁻¹ ≤ waterFillingAlloc g P i := by
    rw [waterFillingAlloc_eq_max_of_pos P hgi]
    exact le_max_right 0 _
  calc P / Fintype.card ι * g i
      ≤ waterFillingLevel g P * g i := mul_le_mul_of_nonneg_right hμ hgi.le
    _ = 1 + g i * (waterFillingLevel g P - (g i)⁻¹) := by
          rw [mul_sub, mul_inv_cancel₀ hgi.ne']
          ring
    _ ≤ 1 + g i * waterFillingAlloc g P i := by gcongr

/-- Exact high-power closed form `p_i^\star = P / |ι| - (g i)⁻¹ + |ι|⁻¹ * ∑ j, (g j)⁻¹`
whenever `P > 0` and `P ≥ ∑ j, ((g i)⁻¹ - (g j)⁻¹)` for all `i`. -/
theorem waterFillingAlloc_eq_of_large_power [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) {P : ℝ}
    (hPpos : 0 < P) (hP : ∀ i : ι, ∑ j : ι, ((g i)⁻¹ - (g j)⁻¹) ≤ P) (i : ι) :
    waterFillingAlloc g P i =
      P / Fintype.card ι - (g i)⁻¹ + (∑ j : ι, (g j)⁻¹) / Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set μ₀ : ℝ := P / Fintype.card ι + (∑ j : ι, (g j)⁻¹) / Fintype.card ι
  have hactive : ∀ j : ι, (g j)⁻¹ ≤ μ₀ := by
    intro j
    have hj := hP j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hj
    dsimp [μ₀]
    rw [← add_div, le_div_iff₀ hcard]
    linarith
  have hsum : waterFillingTotal g μ₀ = P := by
    rw [waterFillingTotal_eq_sum_max hg μ₀]
    have hmax : ∀ j : ι, max 0 (μ₀ - (g j)⁻¹) = μ₀ - (g j)⁻¹ :=
      fun j ↦ max_eq_right (sub_nonneg.mpr (hactive j))
    simp_rw [hmax, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [μ₀]
    rw [← add_div, mul_div_cancel₀ _ hcard.ne']
    ring
  have hμeq : μ₀ = waterFillingLevel g P :=
    eq_waterFillingLevel_of_sum_eq ⟨i, hg i⟩ hPpos hsum
  rw [waterFillingAlloc_eq_max_of_pos P (hg i), ← hμeq, max_eq_right (sub_nonneg.mpr (hactive i))]
  dsimp [μ₀]
  ring

/-- Monotonicity of `waterFillingLevel g P` in the power budget `P`. -/
theorem waterFillingLevel_mono (g : ι → ℝ) {P₁ P₂ : ℝ} (hP : P₁ ≤ P₂) :
    waterFillingLevel g P₁ ≤ waterFillingLevel g P₂ := by
  by_cases hne : ∃ i, 0 < g i
  · exact csInf_le_csInf (waterFillingLevel_set_bddBelow g P₁)
      (waterFillingLevel_set_nonempty hne P₂) fun _ hμ ↦ ⟨hμ.1, le_trans hP hμ.2⟩
  · have hg : ∀ i, g i ≤ 0 := fun i ↦ not_lt.mp fun h ↦ hne ⟨i, h⟩
    rw [waterFillingLevel_eq_zero_of_nonpos_gains hg P₁,
      waterFillingLevel_eq_zero_of_nonpos_gains hg P₂]

/-- Monotonicity of `waterFillingAlloc g P i` in the power budget `P`. -/
theorem waterFillingAlloc_mono (g : ι → ℝ) {P₁ P₂ : ℝ} (hP : P₁ ≤ P₂) (i : ι) :
    waterFillingAlloc g P₁ i ≤ waterFillingAlloc g P₂ i :=
  waterFillingModeAlloc_monotone (g i) (waterFillingLevel_mono g hP)

/-- 1-Lipschitz continuity of `waterFillingAlloc g P i` in the power budget `P ≥ 0`. -/
theorem waterFillingAlloc_lipschitz {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (i : ι) :
    |waterFillingAlloc g P₁ i - waterFillingAlloc g P₂ i| ≤ |P₁ - P₂| := by
  rcases le_total P₁ P₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (waterFillingAlloc_mono g hle i)),
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
    have hterm_nonneg : ∀ j : ι, 0 ≤ waterFillingAlloc g P₂ j - waterFillingAlloc g P₁ j :=
      fun j ↦ sub_nonneg.mpr (waterFillingAlloc_mono g hle j)
    calc waterFillingAlloc g P₂ i - waterFillingAlloc g P₁ i
        ≤ ∑ j : ι, (waterFillingAlloc g P₂ j - waterFillingAlloc g P₁ j) :=
          Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)
      _ = ∑ j : ι, waterFillingAlloc g P₂ j - ∑ j : ι, waterFillingAlloc g P₁ j := by
          rw [Finset.sum_sub_distrib]
      _ = P₂ - P₁ := by
          rw [sum_waterFillingAlloc_eq hne hP₂, sum_waterFillingAlloc_eq hne hP₁]
  · rw [abs_of_nonneg (sub_nonneg.mpr (waterFillingAlloc_mono g hle i)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    have hterm_nonneg : ∀ j : ι, 0 ≤ waterFillingAlloc g P₁ j - waterFillingAlloc g P₂ j :=
      fun j ↦ sub_nonneg.mpr (waterFillingAlloc_mono g hle j)
    calc waterFillingAlloc g P₁ i - waterFillingAlloc g P₂ i
        ≤ ∑ j : ι, (waterFillingAlloc g P₁ j - waterFillingAlloc g P₂ j) :=
          Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)
      _ = ∑ j : ι, waterFillingAlloc g P₁ j - ∑ j : ι, waterFillingAlloc g P₂ j := by
          rw [Finset.sum_sub_distrib]
      _ = P₁ - P₂ := by
          rw [sum_waterFillingAlloc_eq hne hP₁, sum_waterFillingAlloc_eq hne hP₂]

/-- Strict monotonicity of the achieved base-2 Shannon sum rate in `P ≥ 0`. -/
theorem waterFillingAlloc_sum_logb_strictMono {g : ι → ℝ} (hne : ∃ i, 0 < g i) {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP : P₁ < P₂) :
    ∑ i : ι, Real.logb 2 (1 + g i * waterFillingAlloc g P₁ i) <
      ∑ i : ι, Real.logb 2 (1 + g i * waterFillingAlloc g P₂ i) := by
  have hP₂ : 0 ≤ P₂ := le_trans hP₁ hP.le
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, waterFillingAlloc g P₁ i < waterFillingAlloc g P₂ i := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i : ι, waterFillingAlloc g P₂ i ≤ ∑ i : ι, waterFillingAlloc g P₁ i :=
      Finset.sum_le_sum fun i _ ↦ hall i
    rw [sum_waterFillingAlloc_eq hne hP₁, sum_waterFillingAlloc_eq hne hP₂] at hsum
    linarith
  have hi₀_gain : 0 < g i₀ := by
    by_contra hle
    have hp1 := waterFillingAlloc_eq_zero_of_nonpos_gain P₁ (not_lt.mp hle)
    have hp2 := waterFillingAlloc_eq_zero_of_nonpos_gain P₂ (not_lt.mp hle)
    linarith
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hgi : 0 < g i
    · have hpos1 : 0 < 1 + g i * waterFillingAlloc g P₁ i := by
        have := mul_nonneg hgi.le (waterFillingAlloc_nonneg g P₁ i)
        linarith
      have hpos2 : 0 < 1 + g i * waterFillingAlloc g P₂ i := by
        have := mul_nonneg hgi.le (waterFillingAlloc_nonneg g P₂ i)
        linarith
      exact (Real.logb_le_logb (b := 2) (by norm_num) hpos1 hpos2).mpr
        (by nlinarith [hgi, waterFillingAlloc_mono g hP.le i])
    · have hp1 := waterFillingAlloc_eq_zero_of_nonpos_gain P₁ (not_lt.mp hgi)
      have hp2 := waterFillingAlloc_eq_zero_of_nonpos_gain P₂ (not_lt.mp hgi)
      rw [hp1, hp2]
  · have hpos1 : 0 < 1 + g i₀ * waterFillingAlloc g P₁ i₀ := by
      have := mul_nonneg hi₀_gain.le (waterFillingAlloc_nonneg g P₁ i₀)
      linarith
    exact Real.logb_lt_logb (by norm_num) hpos1 (by nlinarith [hi₀_gain])

/-- Borel measurability of `g ↦ waterFillingLevel g P` for fixed power budget `P`. -/
@[fun_prop]
theorem measurable_waterFillingLevel (P : ℝ) :
    Measurable (fun g : ι → ℝ ↦ waterFillingLevel g P) := by
  refine measurable_of_Iic fun t ↦ ?_
  change MeasurableSet {g : ι → ℝ | waterFillingLevel g P ≤ t}
  by_cases ht : t < 0
  · have hemp : {g : ι → ℝ | waterFillingLevel g P ≤ t} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht (waterFillingLevel_nonneg g P)
    rw [hemp]
    exact MeasurableSet.empty
  · push Not at ht
    by_cases hP : P ≤ 0
    · have huniv : {g : ι → ℝ | waterFillingLevel g P ≤ t} = Set.univ := by
        ext g
        simp [waterFillingLevel_of_nonpos g hP, ht]
      rw [huniv]
      exact MeasurableSet.univ
    · push Not at hP
      have heq : {g : ι → ℝ | waterFillingLevel g P ≤ t} =
          {g : ι → ℝ | P ≤ waterFillingTotal g t} ∪ {g : ι → ℝ | ∀ i : ι, g i ≤ 0} := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro hle
          by_cases hne : ∃ i, 0 < g i
          · left
            have hclosed : IsClosed {μ : ℝ | 0 ≤ μ ∧ P ≤ waterFillingTotal g μ} :=
              isClosed_Ici.inter (isClosed_le continuous_const (continuous_waterFillingTotal g))
            have hmem := hclosed.csInf_mem (waterFillingLevel_set_nonempty hne P)
              (waterFillingLevel_set_bddBelow g P)
            exact le_trans hmem.2 (monotone_waterFillingTotal g hle)
          · right
            exact fun i ↦ not_lt.mp fun h ↦ hne ⟨i, h⟩
        · rintro (hP_le | hnonpos)
          · exact csInf_le (waterFillingLevel_set_bddBelow g P) ⟨ht, hP_le⟩
          · rw [waterFillingLevel_eq_zero_of_nonpos_gains hnonpos P]
            exact ht
      rw [heq]
      have hmeas_tot : Measurable (fun g : ι → ℝ ↦ waterFillingTotal g t) := by
        simp only [waterFillingTotal_def]
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have hmode : (fun g : ι → ℝ ↦ waterFillingModeAlloc (g i) t) =
            fun g : ι → ℝ ↦ if 0 < g i then max 0 (t - (g i)⁻¹) else 0 := by
          ext g
          exact waterFillingModeAlloc_def (g i) t
        rw [hmode]
        exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
          (measurable_const.max (measurable_const.sub (measurable_pi_apply i).inv))
          measurable_const
      have hmeas_nonpos : MeasurableSet {g : ι → ℝ | ∀ i : ι, g i ≤ 0} := by
        have heq_inter : {g : ι → ℝ | ∀ i : ι, g i ≤ 0} = ⋂ i : ι, {g : ι → ℝ | g i ≤ 0} := by
          ext g
          simp
        rw [heq_inter]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
      exact (measurableSet_le measurable_const hmeas_tot).union hmeas_nonpos

/-- Borel measurability of `g ↦ waterFillingAlloc g P i` for fixed budget `P` and channel `i`. -/
@[fun_prop]
theorem measurable_waterFillingAlloc (P : ℝ) (i : ι) :
    Measurable (fun g : ι → ℝ ↦ waterFillingAlloc g P i) := by
  have heq : (fun g : ι → ℝ ↦ waterFillingAlloc g P i) =
      fun g : ι → ℝ ↦ if 0 < g i then max 0 (waterFillingLevel g P - (g i)⁻¹) else 0 := by
    ext g
    exact waterFillingModeAlloc_def (g i) (waterFillingLevel g P)
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
    (measurable_const.max ((measurable_waterFillingLevel P).sub (measurable_pi_apply i).inv))
    measurable_const

end AllocProperties

/-! ### 4. Global optimality and fractional-bandwidth scaling -/

section Optimality

variable {ι : Type*} [Fintype ι]

private lemma log_one_add_le_tangent {u u₀ : ℝ} (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) :
    Real.log (1 + u) ≤ Real.log (1 + u₀) + (u - u₀) / (1 + u₀) := by
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < 1 + u₀ := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne', sub_le_iff_le_add'] at hlog
  have hdiv : (1 + u) / (1 + u₀) - 1 = (u - u₀) / (1 + u₀) := by
    field_simp [h2.ne']
    ring
  linarith

/-- **Global optimality of water-filling power allocation**: for nonnegative channel gains `g_i ≥ 0`
and budget `P ≥ 0`, `waterFillingAlloc g P` maximizes `∑ i, Real.log (1 + g i * x i)` over all
feasible power allocations `x i ≥ 0` with `∑ i, x i ≤ P`. -/
theorem sum_log_le_sum_log_waterFillingAlloc {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {P : ℝ} (hP : 0 ≤ P)
    {x : ι → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : ι, x i ≤ P) :
    ∑ i : ι, Real.log (1 + g i * x i) ≤
      ∑ i : ι, Real.log (1 + g i * waterFillingAlloc g P i) := by
  by_cases hne : ∃ i, 0 < g i
  · rcases eq_or_lt_of_le hP with rfl | hPpos
    · have hx0 : ∀ i, x i = 0 := fun i ↦ le_antisymm
        (le_trans (Finset.single_le_sum (fun j _ ↦ hx_nonneg j) (Finset.mem_univ i)) hx_sum)
        (hx_nonneg i)
      have hwf0 : ∀ i, waterFillingAlloc g 0 i = 0 := fun i ↦
        le_antisymm (waterFillingAlloc_le_total hne le_rfl i) (waterFillingAlloc_nonneg g 0 i)
      simp_rw [hx0, hwf0, mul_zero, add_zero, Real.log_one]
      exact le_rfl
    set μ := waterFillingLevel g P
    have hμpos : 0 < μ := waterFillingLevel_pos hne hPpos
    set ν : ℝ := μ⁻¹
    have hνnonneg : 0 ≤ ν := inv_nonneg.mpr hμpos.le
    have hterm : ∀ i : ι, Real.log (1 + g i * x i) ≤
        Real.log (1 + g i * waterFillingAlloc g P i) + ν * (x i - waterFillingAlloc g P i) := by
      intro i
      have hgi := hg i
      have hwi := waterFillingAlloc_nonneg g P i
      have htan := log_one_add_le_tangent (mul_nonneg hgi (hx_nonneg i)) (mul_nonneg hgi hwi)
      have hfrac : (g i * x i - g i * waterFillingAlloc g P i) /
          (1 + g i * waterFillingAlloc g P i) =
          (g i / (1 + g i * waterFillingAlloc g P i)) * (x i - waterFillingAlloc g P i) := by
        ring
      obtain ⟨hkkt_le, hkkt_eq⟩ := waterFillingModeAlloc_kkt hgi hμpos
      change g i / (1 + g i * waterFillingAlloc g P i) ≤ ν at hkkt_le
      change (ν - g i / (1 + g i * waterFillingAlloc g P i)) * waterFillingAlloc g P i =
        0 at hkkt_eq
      have hlin : (g i / (1 + g i * waterFillingAlloc g P i)) *
          (x i - waterFillingAlloc g P i) ≤ ν * (x i - waterFillingAlloc g P i) := by
        have h1' : (g i / (1 + g i * waterFillingAlloc g P i)) * x i ≤ ν * x i :=
          mul_le_mul_of_nonneg_right hkkt_le (hx_nonneg i)
        have h2' : (g i / (1 + g i * waterFillingAlloc g P i)) * waterFillingAlloc g P i =
            ν * waterFillingAlloc g P i := by linarith
        linarith [h1', h2']
      calc Real.log (1 + g i * x i)
          ≤ Real.log (1 + g i * waterFillingAlloc g P i) +
              (g i * x i - g i * waterFillingAlloc g P i) /
                (1 + g i * waterFillingAlloc g P i) := htan
        _ ≤ Real.log (1 + g i * waterFillingAlloc g P i) +
              ν * (x i - waterFillingAlloc g P i) := by
            rw [hfrac]
            linarith
    calc ∑ i : ι, Real.log (1 + g i * x i)
        ≤ ∑ i : ι, (Real.log (1 + g i * waterFillingAlloc g P i) +
            ν * (x i - waterFillingAlloc g P i)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : ι, Real.log (1 + g i * waterFillingAlloc g P i)) +
            ν * (∑ i : ι, x i - ∑ i : ι, waterFillingAlloc g P i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ i : ι, Real.log (1 + g i * waterFillingAlloc g P i) := by
          rw [sum_waterFillingAlloc_eq hne hP]
          have : ν * (∑ i : ι, x i - P) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hνnonneg (sub_nonpos.mpr hx_sum)
          linarith
  · have hg0 : ∀ i, g i = 0 := fun i ↦ le_antisymm (not_lt.mp fun h ↦ hne ⟨i, h⟩) (hg i)
    simp [hg0]

/-- Base-2 Shannon sum-rate optimality of water-filling power allocation. -/
theorem sum_logb_two_le_sum_logb_two_waterFillingAlloc {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    {P : ℝ} (hP : 0 ≤ P) {x : ι → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : ι, x i ≤ P) :
    ∑ i : ι, Real.logb 2 (1 + g i * x i) ≤
      ∑ i : ι, Real.logb 2 (1 + g i * waterFillingAlloc g P i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (sum_log_le_sum_log_waterFillingAlloc hg hP hx_nonneg hx_sum) (inv_nonneg.mpr hlog2.le)

/-- Bandwidth-scaled water-filling allocation for fractional bandwidth `κ > 0` and budget `P`. -/
noncomputable def scaledWaterFillingAlloc (κ : ℝ) (g : ι → ℝ) (P : ℝ) (i : ι) : ℝ :=
  waterFillingAlloc (fun j ↦ g j / κ) P i

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.scaledWaterFillingAlloc`. -/
theorem scaledWaterFillingAlloc_def (κ : ℝ) (g : ι → ℝ) (P : ℝ) :
    scaledWaterFillingAlloc κ g P = waterFillingAlloc (fun j ↦ g j / κ) P := by rfl

/-- Nonnegativity of `scaledWaterFillingAlloc`. -/
theorem scaledWaterFillingAlloc_nonneg (κ : ℝ) (g : ι → ℝ) (P : ℝ) (i : ι) :
    0 ≤ scaledWaterFillingAlloc κ g P i :=
  waterFillingAlloc_nonneg _ P i

/-- Concavity scaling inequality `κ * log(1 + y / κ) ≤ log(1 + y)` for `κ ∈ (0, 1]` and
`y ≥ 0`. -/
theorem mul_log_one_add_div_le_log_one_add {κ y : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hy : 0 ≤ y) :
    κ * Real.log (1 + y / κ) ≤ Real.log (1 + y) := by
  set t : ℝ := 1 + y / κ
  have ht1 : 1 ≤ t := by
    dsimp [t]
    have : 0 ≤ y / κ := div_nonneg hy hκ0.le
    linarith
  have htpos : 0 < t := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have h1y : 1 + y = 1 + κ * (t - 1) := by
    dsimp [t]
    field_simp [hκ0.ne']
    ring
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hy1)
  rw [Real.log_inv] at hlog_inv
  have hlower : κ * (t - 1) / (1 + y) ≤ Real.log (1 + y) := by
    have : 1 - (1 + y)⁻¹ = κ * (t - 1) / (1 + y) := by
      rw [h1y]
      field_simp [hy1.ne']
      ring
    linarith
  have hlog_ratio := Real.log_le_sub_one_of_pos (div_pos htpos hy1)
  rw [Real.log_div htpos.ne' hy1.ne'] at hlog_ratio
  have hupper : Real.log t - Real.log (1 + y) ≤ (1 - κ) * (t - 1) / (1 + y) := by
    have : t / (1 + y) - 1 = (1 - κ) * (t - 1) / (1 + y) := by
      rw [div_sub_one hy1.ne', h1y]
      ring
    linarith
  have h1 := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hκ1)
  have h2 := mul_le_mul_of_nonneg_left hupper hκ0.le
  have hcancel : (1 - κ) * (κ * (t - 1) / (1 + y)) = κ * ((1 - κ) * (t - 1) / (1 + y)) := by
    ring
  linarith

/-- Base-2 concavity scaling inequality `κ * logb 2 (1 + y / κ) ≤ logb 2 (1 + y)` for
`κ ∈ (0, 1]` and `y ≥ 0`. -/
theorem mul_logb_two_one_add_div_le {κ y : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hy : 0 ≤ y) :
    κ * Real.logb 2 (1 + y / κ) ≤ Real.logb 2 (1 + y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_log_one_add_div_le_log_one_add hκ0 hκ1 hy) hlog2.le

/-- Total power equality for `scaledWaterFillingAlloc`. -/
theorem sum_scaledWaterFillingAlloc_eq {κ : ℝ} (hκ : 0 < κ) {g : ι → ℝ} (hne : ∃ i, 0 < g i)
    {P : ℝ} (hP : 0 ≤ P) :
    ∑ i : ι, scaledWaterFillingAlloc κ g P i = P :=
  sum_waterFillingAlloc_eq (let ⟨i, hi⟩ := hne; ⟨i, div_pos hi hκ⟩) hP

/-- Scaling identity `p_i^{\star,\kappa}(g, P) = κ * p_i^\star(g, P / κ)` for
bandwidth-scaled water-filling with `κ > 0` and `P ≥ 0`. -/
theorem scaledWaterFillingAlloc_eq_mul_waterFillingAlloc {κ : ℝ} (hκ : 0 < κ) {g : ι → ℝ}
    (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 ≤ P) (i : ι) :
    scaledWaterFillingAlloc κ g P i = κ * waterFillingAlloc g (P / κ) i := by
  rcases eq_or_lt_of_le hP with rfl | hPpos
  · have hsum1 : ∑ j : ι, scaledWaterFillingAlloc κ g 0 j = 0 :=
      sum_scaledWaterFillingAlloc_eq hκ hne le_rfl
    have hsum2 : ∑ j : ι, waterFillingAlloc g (0 / κ) j = 0 := by
      rw [zero_div]
      exact sum_waterFillingAlloc_eq hne le_rfl
    have hw1 : scaledWaterFillingAlloc κ g 0 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ scaledWaterFillingAlloc_nonneg κ g 0 j).mp
        hsum1 i (Finset.mem_univ i)
    have hw2 : waterFillingAlloc g (0 / κ) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ waterFillingAlloc_nonneg g (0 / κ) j).mp
        hsum2 i (Finset.mem_univ i)
    rw [hw1, hw2, mul_zero]
  · have hPdiv : 0 < P / κ := div_pos hPpos hκ
    let μ : ℝ := κ * waterFillingLevel g (P / κ)
    have htot : waterFillingTotal (fun j ↦ g j / κ) μ = P := by
      rw [waterFillingTotal_apply]
      have hterm : ∀ j : ι,
          waterFillingModeAlloc (g j / κ) μ =
            κ * waterFillingModeAlloc (g j) (waterFillingLevel g (P / κ)) := by
        intro j
        by_cases hgj : 0 < g j
        · have hgj' : 0 < g j / κ := div_pos hgj hκ
          rw [waterFillingModeAlloc_pos_gain hgj', waterFillingModeAlloc_pos_gain hgj]
          dsimp [μ]
          rw [inv_div, div_eq_mul_inv κ (g j), ← mul_sub, mul_max_of_nonneg _ _ hκ.le, mul_zero]
        · have hgj_le : g j ≤ 0 := not_lt.mp hgj
          rw [waterFillingModeAlloc_nonpos_gain (div_nonpos_of_nonpos_of_nonneg hgj_le hκ.le),
            waterFillingModeAlloc_nonpos_gain hgj_le, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      change κ * waterFillingTotal g (waterFillingLevel g (P / κ)) = P
      rw [waterFillingTotal_waterFillingLevel hne hPdiv.le, mul_div_cancel₀ _ hκ.ne']
    have hne' : ∃ j, 0 < g j / κ := let ⟨j, hj⟩ := hne; ⟨j, div_pos hj hκ⟩
    have hlev := eq_waterFillingLevel_of_sum_eq hne' hPpos htot
    rw [scaledWaterFillingAlloc_def, waterFillingAlloc_apply, ← hlev]
    by_cases hgi : 0 < g i
    · rw [waterFillingModeAlloc_pos_gain (div_pos hgi hκ),
        waterFillingAlloc_eq_max_of_pos (P / κ) hgi]
      dsimp [μ]
      rw [inv_div, div_eq_mul_inv κ (g i), ← mul_sub, mul_max_of_nonneg _ _ hκ.le, mul_zero]
    · have hgi_le : g i ≤ 0 := not_lt.mp hgi
      rw [waterFillingModeAlloc_nonpos_gain (div_nonpos_of_nonpos_of_nonneg hgi_le hκ.le),
        waterFillingAlloc_eq_zero_of_nonpos_gain (P / κ) hgi_le, mul_zero]

/-- Global base-2 Shannon sum-rate optimality of `scaledWaterFillingAlloc` for fractional
bandwidth `κ > 0`. -/
theorem sum_mul_logb_two_le_scaledWaterFillingAlloc {κ : ℝ} (hκ : 0 < κ) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {P : ℝ} (hP : 0 ≤ P) {x : ι → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i : ι, x i ≤ P) :
    ∑ i : ι, κ * Real.logb 2 (1 + g i / κ * x i) ≤
      ∑ i : ι, κ * Real.logb 2 (1 + g i / κ * scaledWaterFillingAlloc κ g P i) := by
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_logb_two_le_sum_logb_two_waterFillingAlloc (fun i ↦ div_nonneg (hg i) hκ.le) hP
      hx_nonneg hx_sum) hκ.le

end Optimality

/-! ### 5. Matrix MIMO water-filling covariance, Hadamard equality, and uniqueness -/

section MatrixWaterFilling

/-- Diagonal complex water-filling transmit covariance matrix for channel gains `g` and power
budget `P`. -/
noncomputable def waterFillingCov {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (P : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (waterFillingAlloc g P i : ℂ)

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.waterFillingCov`. -/
theorem waterFillingCov_def {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (P : ℝ) :
    waterFillingCov g P = Matrix.diagonal fun i ↦ (waterFillingAlloc g P i : ℂ) := by rfl

/-- Diagonal entries of `waterFillingCov`. -/
@[simp]
theorem waterFillingCov_apply_same {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (P : ℝ)
    (i : ι) :
    waterFillingCov g P i i = (waterFillingAlloc g P i : ℂ) := by
  simp [waterFillingCov_def]

/-- Off-diagonal entries of `waterFillingCov` vanish. -/
@[simp]
theorem waterFillingCov_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (P : ℝ)
    {i j : ι} (hij : i ≠ j) :
    waterFillingCov g P i j = 0 := by
  simp [waterFillingCov_def, hij]

/-- The water-filling transmit covariance matrix is positive semidefinite. -/
theorem waterFillingCov_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (P : ℝ) :
    (waterFillingCov g P).PosSemidef := by
  rw [waterFillingCov_def]
  exact Matrix.PosSemidef.diagonal fun i ↦
    RCLike.ofReal_nonneg.2 (waterFillingAlloc_nonneg g P i)

/-- Trace of `waterFillingCov` as a real scalar multiple of `waterFillingTotal`. -/
theorem trace_waterFillingCov {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (P : ℝ) :
    (waterFillingCov g P).trace =
      ((waterFillingTotal g (waterFillingLevel g P) : ℝ) : ℂ) := by
  rw [waterFillingCov_def, Matrix.trace_diagonal, waterFillingTotal_apply,
    ← Complex.ofReal_sum]
  rfl

/-- The real part of the trace of `waterFillingCov` never exceeds a nonnegative budget `P`. -/
theorem trace_waterFillingCov_le {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) {P : ℝ}
    (hP : 0 ≤ P) :
    (waterFillingCov g P).trace.re ≤ P := by
  rw [trace_waterFillingCov, Complex.ofReal_re]
  by_cases hne : ∃ i, 0 < g i
  · rw [waterFillingTotal_waterFillingLevel hne hP]
  · have hg : ∀ i, g i ≤ 0 := fun i ↦ not_lt.mp fun h ↦ hne ⟨i, h⟩
    rw [waterFillingLevel_eq_zero_of_nonpos_gains hg P, waterFillingTotal_of_nonpos g le_rfl]
    exact hP

/-- When at least one channel gain is positive, the real part of the trace of `waterFillingCov`
equals any nonnegative budget `P`. -/
theorem trace_waterFillingCov_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℝ}
    (hne : ∃ i, 0 < g i) {P : ℝ} (hP : 0 ≤ P) :
    (waterFillingCov g P).trace.re = P := by
  rw [trace_waterFillingCov, Complex.ofReal_re, waterFillingTotal_waterFillingLevel hne hP]

private theorem posLogDet_diagonal_mul_waterFillingCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (P : ℝ) :
    Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) * waterFillingCov g P *
      Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) =
      ∑ i, Real.log (1 + g i * waterFillingAlloc g P i) := by
  have hmul : Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) * waterFillingCov g P *
      Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) =
      Matrix.diagonal fun i ↦ ((g i * waterFillingAlloc g P i : ℝ) : ℂ) := by
    rw [waterFillingCov_def]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
      rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg i), ← Complex.ofReal_mul]
    · simp [hij]
  rw [hmul]
  exact Matrix.posLogDet_diagonal fun i ↦ mul_nonneg (hg i) (waterFillingAlloc_nonneg g P i)

/-- **Global optimality of water-filling** on the positive-semidefinite cone: for nonnegative
subchannel gains `g`, nonnegative budget `P`, and any positive-semidefinite matrix `Λ` with
`Re Tr Λ ≤ P`, `waterFillingCov g P` maximizes `posLogDet (diag (√g) * Λ * diag (√g))`. -/
theorem posLogDet_diagonal_mul_le_waterFilling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {P : ℝ} (hP : 0 ≤ P) {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (htr : Λ.trace.re ≤ P) :
    Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) * Λ *
      Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) ≤
      Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) *
        waterFillingCov g P * Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) := by
  refine (hΛ.posLogDet_diagonal_mul_le hg).trans ?_
  rw [posLogDet_diagonal_mul_waterFillingCov hg P]
  have hdiag_nonneg (i : ι) : 0 ≤ (Λ i i).re :=
    (RCLike.nonneg_iff.1 (by simpa using hΛ.diag_nonneg (i := i))).1
  have hdiag_sum : ∑ i : ι, (Λ i i).re ≤ P := by
    have htr' : ∑ i : ι, (Λ i i).re = Λ.trace.re :=
      (Complex.re_sum Finset.univ fun i ↦ Λ i i).symm
    rwa [htr']
  exact sum_log_le_sum_log_waterFillingAlloc hg hP hdiag_nonneg hdiag_sum

private theorem ofReal_re_det_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : (M.det.re : ℂ) = M.det :=
  Complex.conj_eq_iff_re.1 (by rw [← Complex.star_def, ← Matrix.det_conjTranspose, hM.eq])

/-- **Equality case of Hadamard's determinant inequality**: a positive-definite complex matrix
whose determinant real part equals the product of its diagonal real parts is diagonal. -/
theorem eq_diagonal_of_posDef_re_det_eq_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosDef) (hdet : B.det.re = ∏ i, (B i i).re) :
    B = Matrix.diagonal fun i ↦ B i i := by
  have hdiag_pos (i : ι) : 0 < (B i i).re := by
    have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ B *ᵥ Pi.single i (1 : ℂ) = B i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hre : 0 < (star (Pi.single i (1 : ℂ)) ⬝ᵥ B *ᵥ Pi.single i (1 : ℂ)).re :=
      (RCLike.pos_iff.1 (hB.re_dotProduct_pos (x := Pi.single i (1 : ℂ)) (by simp))).1
    rwa [hdot] at hre
  have hdiag_real (i : ι) : ((B i i).re : ℂ) = B i i := by
    rw [← Complex.conj_eq_iff_re, ← Complex.star_def]
    simpa using congrFun (congrFun hB.isHermitian.eq i) i
  let A : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((B i i).re : ℂ)
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦
    RCLike.pos_iff.2 ⟨hdiag_pos i, Complex.ofReal_im ((B i i).re)⟩
  let S : Matrix ι ι ℂ := CFC.sqrt A
  let R : Matrix ι ι ℂ := S⁻¹
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1.eq
  have hS_unit : IsUnit S := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hR_herm : Rᴴ = R := by rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  have hRR : R * R = A⁻¹ := by rw [← hsq, Matrix.mul_inv_rev]
  let C : Matrix ι ι ℂ := R * B * R
  have hC : C.PosDef := by
    have hC' : (R * B * Rᴴ).PosDef :=
      hB.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
        (Matrix.isUnit_nonsing_inv_iff.2 hS_unit))
    simpa only [C, hR_herm] using hC'
  have hAdet_re : A.det.re = ∏ i, (B i i).re := by
    have h1 : A.det = ((∏ i, (B i i).re : ℝ) : ℂ) := by
      simp [A, Matrix.det_diagonal, Complex.ofReal_prod]
    rw [h1, Complex.ofReal_re]
  have hAdet_pos : 0 < A.det.re := (RCLike.pos_iff.1 hA.det_pos).1
  have hA_herm : A.IsHermitian := hA.isHermitian
  have hB_herm : B.IsHermitian := hB.isHermitian
  have hC_herm : C.IsHermitian := hC.isHermitian
  have hCdet_re : C.det.re = 1 := by
    have hCdet : C.det = B.det / A.det := by
      calc C.det = R.det * B.det * R.det := by simp [C, Matrix.det_mul]
        _ = (R * R).det * B.det := by rw [Matrix.det_mul]; ring
        _ = A⁻¹.det * B.det := by rw [hRR]
        _ = B.det / A.det := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_eq_div]
    have h1 : ((C.det.re : ℝ) : ℂ) = (1 : ℂ) := by
      rw [ofReal_re_det_complex hC_herm, hCdet, ← ofReal_re_det_complex hB_herm,
        ← ofReal_re_det_complex hA_herm, hdet, hAdet_re,
        div_self (Complex.ofReal_ne_zero.mpr (hAdet_re ▸ hAdet_pos.ne'))]
    exact Complex.ofReal_injective h1
  have hCtr_re : C.trace.re = Fintype.card ι := by
    have hAinv : A⁻¹ = Matrix.diagonal fun i ↦ (((B i i).re : ℂ))⁻¹ := by
      apply Matrix.inv_eq_right_inv
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [A, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hdiag_pos i).ne')]
      · simp [A, hij]
    have htrC : C.trace = (A⁻¹ * B).trace := by
      calc C.trace = ((R * B) * R).trace := rfl
        _ = (R * (R * B)).trace := (Matrix.trace_mul_comm R (R * B)).symm
        _ = (A⁻¹ * B).trace := by rw [← Matrix.mul_assoc, hRR]
    have htr1 : (A⁻¹ * B).trace = (Fintype.card ι : ℂ) := by
      have hdiag1 (i : ι) : (A⁻¹ * B) i i = 1 := by
        rw [hAinv, Matrix.diagonal_mul, ← hdiag_real i]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hdiag_pos i).ne')
      change ∑ i, (A⁻¹ * B) i i = (Fintype.card ι : ℂ)
      simp [hdiag1]
    simp [htrC, htr1]
  let μ : ι → ℝ := hC_herm.eigenvalues
  have hμ_pos (i : ι) : 0 < μ i := hC.eigenvalues_pos i
  have hμ_prod : ∏ i, μ i = 1 := by
    have h1 : ((∏ i, μ i : ℝ) : ℂ) = ((C.det.re : ℝ) : ℂ) := by
      rw [ofReal_re_det_complex hC_herm, hC_herm.det_eq_prod_eigenvalues]
      simp [μ]
    exact (Complex.ofReal_injective h1).trans hCdet_re
  have hμ_sum : ∑ i, μ i = Fintype.card ι := by
    have h1 : ∑ i, μ i = C.trace.re := by
      simpa [μ] using (congrArg Complex.re hC_herm.trace_eq_sum_eigenvalues).symm
    exact h1.trans hCtr_re
  have hdiff_sum : ∑ i, (μ i - 1 - Real.log (μ i)) = 0 := by
    have hlog_sum : ∑ i, Real.log (μ i) = 0 := by
      rw [← Real.log_prod fun i _ ↦ (hμ_pos i).ne', hμ_prod, Real.log_one]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hμ_eq_one (i : ι) : μ i = 1 := by
    have hnonneg (j : ι) : 0 ≤ μ j - 1 - Real.log (μ j) := by
      linarith [Real.log_le_sub_one_of_pos (hμ_pos j)]
    have hi_zero : μ i - 1 - Real.log (μ i) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg j) |>.mp hdiff_sum i (Finset.mem_univ i)
    by_contra hne1
    have hlt := Real.log_lt_sub_one_of_pos (hμ_pos i) hne1
    linarith
  have hC_one : C = 1 := by
    have hspec := hC_herm.spectral_theorem
    have hdiag_one : Matrix.diagonal (RCLike.ofReal ∘ hC_herm.eigenvalues) =
        (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [μ, hμ_eq_one i]
      · simp [hij]
    rw [hdiag_one, map_one] at hspec
    exact hspec
  have hB_eq_A : B = A := by
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
    have hSR : S * R = 1 := Matrix.mul_nonsing_inv S hS_det
    have hRS : R * S = 1 := Matrix.nonsing_inv_mul S hS_det
    calc B = 1 * B * 1 := by simp
      _ = (S * R) * B * (R * S) := by rw [hSR, hRS]
      _ = S * (R * B * R) * S := by simp only [Matrix.mul_assoc]
      _ = S * C * S := rfl
      _ = S * 1 * S := by rw [hC_one]
      _ = S * S := by simp
      _ = A := hsq
  rw [hB_eq_A]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [A, hdiag_real i]
  · simp [A, hij]

/-- **Strict uniqueness of water-filling**: when all subchannel gains `g i` and the power budget
`P` are strictly positive, `waterFillingCov g P` is the unique positive-semidefinite matrix with
`Re Tr Λ ≤ P` achieving the maximum value of `posLogDet (diag (√g) * Λ * diag (√g))`. -/
theorem eq_waterFillingCov_of_posLogDet_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι → ℝ} (hg : ∀ i, 0 < g i) {P : ℝ} (hP : 0 < P) {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (htr : Λ.trace.re ≤ P)
    (heq : Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) * Λ *
      Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) =
      Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) *
        waterFillingCov g P * Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)))) :
    Λ = waterFillingCov g P := by
  by_cases hn : Nonempty ι
  swap
  · rw [not_nonempty_iff] at hn
    ext i
    exact isEmptyElim i
  obtain ⟨i_any⟩ := hn
  have hne : ∃ i, 0 < g i := ⟨i_any, hg i_any⟩
  have hg₀ : ∀ i, 0 ≤ g i := fun i ↦ (hg i).le
  set D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (g i) : ℂ)
  set μ : ℝ := waterFillingLevel g P
  set p : ι → ℝ := waterFillingAlloc g P
  have hμ : 0 < μ := waterFillingLevel_pos hne hP
  have hp_sum : ∑ i, p i = P := sum_waterFillingAlloc_eq hne hP.le
  have hdiag_nonneg (i : ι) : 0 ≤ (Λ i i).re :=
    (RCLike.nonneg_iff.1 (by simpa using hΛ.diag_nonneg (i := i))).1
  have hpoint (i : ι) : Real.log (1 + g i * (Λ i i).re) - Real.log (1 + g i * p i) ≤
      μ⁻¹ * ((Λ i i).re - p i) := by
    have hp_nonneg : 0 ≤ p i := waterFillingAlloc_nonneg g P i
    have hden_pos : 0 < 1 + g i * p i := by nlinarith [hg i, hp_nonneg]
    have hnum_pos : 0 < 1 + g i * (Λ i i).re := by nlinarith [hg i, hdiag_nonneg i]
    have hlog : Real.log (1 + g i * (Λ i i).re) - Real.log (1 + g i * p i) ≤
        (g i / (1 + g i * p i)) * ((Λ i i).re - p i) := by
      rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
      have hsub1 : (1 + g i * (Λ i i).re) / (1 + g i * p i) - 1 =
          (g i / (1 + g i * p i)) * ((Λ i i).re - p i) := by
        field_simp [hden_pos.ne']
        ring
      rw [← hsub1]
      exact Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)
    obtain ⟨hkkt_le, hkkt_eq⟩ := waterFillingModeAlloc_kkt (hg₀ i) hμ
    change g i / (1 + g i * p i) ≤ μ⁻¹ at hkkt_le
    change (μ⁻¹ - g i / (1 + g i * p i)) * p i = 0 at hkkt_eq
    have h1 : (g i / (1 + g i * p i)) * (Λ i i).re ≤ μ⁻¹ * (Λ i i).re :=
      mul_le_mul_of_nonneg_right hkkt_le (hdiag_nonneg i)
    have h2 : (g i / (1 + g i * p i)) * p i = μ⁻¹ * p i := by linarith
    linarith [h1, h2]
  have hsum_kkt : ∑ i, Real.log (1 + g i * (Λ i i).re) ≤ ∑ i, Real.log (1 + g i * p i) := by
    have hsum_le : ∑ i, (Real.log (1 + g i * (Λ i i).re) - Real.log (1 + g i * p i)) ≤
        ∑ i, μ⁻¹ * ((Λ i i).re - p i) :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    have hrhs : ∑ i, μ⁻¹ * ((Λ i i).re - p i) ≤ 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum]
      have htr' : ∑ i, (Λ i i).re = Λ.trace.re :=
        (Complex.re_sum Finset.univ fun i ↦ Λ i i).symm
      rw [htr']
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hμ.le) (sub_nonpos.mpr htr)
    rw [Finset.sum_sub_distrib] at hsum_le
    linarith
  have hhad_le : Matrix.posLogDet (D * Λ * D) ≤ ∑ i, Real.log (1 + g i * (Λ i i).re) :=
    hΛ.posLogDet_diagonal_mul_le hg₀
  have hrhs_eq : Matrix.posLogDet (D * waterFillingCov g P * D) = ∑ i, Real.log (1 + g i * p i) :=
    posLogDet_diagonal_mul_waterFillingCov hg₀ P
  have hhad_eq : Matrix.posLogDet (D * Λ * D) = ∑ i, Real.log (1 + g i * (Λ i i).re) := by
    linarith
  have hdiag_eq (i : ι) : (Λ i i).re = p i := by
    have hdiff_sum : ∑ j, (μ⁻¹ * ((Λ j j).re - p j) -
        (Real.log (1 + g j * (Λ j j).re) - Real.log (1 + g j * p j))) ≤ 0 := by
      simp only [Finset.sum_sub_distrib]
      have hrhs : ∑ j, μ⁻¹ * ((Λ j j).re - p j) ≤ 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum]
        have htr' : ∑ j, (Λ j j).re = Λ.trace.re :=
          (Complex.re_sum Finset.univ fun j ↦ Λ j j).symm
        rw [htr']
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hμ.le) (sub_nonpos.mpr htr)
      linarith
    have hnonneg (j : ι) : 0 ≤ μ⁻¹ * ((Λ j j).re - p j) -
        (Real.log (1 + g j * (Λ j j).re) - Real.log (1 + g j * p j)) :=
      sub_nonneg.mpr (hpoint j)
    have hsum_zero : ∑ j, (μ⁻¹ * ((Λ j j).re - p j) -
        (Real.log (1 + g j * (Λ j j).re) - Real.log (1 + g j * p j))) = 0 :=
      le_antisymm hdiff_sum (Finset.sum_nonneg fun j _ ↦ hnonneg j)
    have hi_zero := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg j) |>.mp
      hsum_zero i (Finset.mem_univ i)
    have hp_nonneg : 0 ≤ p i := waterFillingAlloc_nonneg g P i
    have hden_pos : 0 < 1 + g i * p i := by nlinarith [hg i, hp_nonneg]
    have hnum_pos : 0 < 1 + g i * (Λ i i).re := by nlinarith [hg i, hdiag_nonneg i]
    set x : ℝ := (1 + g i * (Λ i i).re) / (1 + g i * p i)
    have hx_pos : 0 < x := div_pos hnum_pos hden_pos
    have hx_sub1 : x - 1 = (g i / (1 + g i * p i)) * ((Λ i i).re - p i) := by
      simp only [x]
      field_simp [hden_pos.ne']
      ring
    obtain ⟨hkkt_le, hkkt_compl⟩ := waterFillingModeAlloc_kkt (hg₀ i) hμ
    change g i / (1 + g i * p i) ≤ μ⁻¹ at hkkt_le
    change (μ⁻¹ - g i / (1 + g i * p i)) * p i = 0 at hkkt_compl
    have hx_le : x - 1 ≤ μ⁻¹ * ((Λ i i).re - p i) := by
      have h1 : (g i / (1 + g i * p i)) * (Λ i i).re ≤ μ⁻¹ * (Λ i i).re :=
        mul_le_mul_of_nonneg_right hkkt_le (hdiag_nonneg i)
      have h2 : (g i / (1 + g i * p i)) * p i = μ⁻¹ * p i := by linarith
      rw [hx_sub1]
      linarith [h1, h2]
    have hlog_eq : Real.log x = x - 1 := by
      have hlog_div : Real.log x = Real.log (1 + g i * (Λ i i).re) - Real.log (1 + g i * p i) :=
        Real.log_div hnum_pos.ne' hden_pos.ne'
      linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hx_one : x = 1 := by
      by_contra hx_ne
      have hlt := Real.log_lt_sub_one_of_pos hx_pos hx_ne
      linarith
    have hmul_eq : g i * (Λ i i).re = g i * p i := by
      have hdiv1 : (1 + g i * (Λ i i).re) / (1 + g i * p i) = 1 := hx_one
      have h1 : 1 + g i * (Λ i i).re = 1 + g i * p i := (div_eq_one_iff_eq hden_pos.ne').mp hdiv1
      linarith
    exact mul_left_cancel₀ (hg i).ne' hmul_eq
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D]
    · simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij), star_zero]
  have hM : (D * Λ * D).PosSemidef := by
    simpa only [hD_herm] using hΛ.mul_mul_conjTranspose_same D
  set B : Matrix ι ι ℂ := 1 + D * Λ * D
  have hB : B.PosDef := hM.one_add_posDef
  have hB_diag_re (i : ι) : (B i i).re = 1 + g i * (Λ i i).re := by
    have hsq : (Real.sqrt (g i) : ℂ) * (Real.sqrt (g i) : ℂ) = (g i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg₀ i)]
    simp only [B, D, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Complex.add_re, Complex.one_re]
    rw [mul_right_comm, hsq, Complex.re_ofReal_mul]
  have hB_det : B.det.re = ∏ i, (B i i).re := by
    have hBdet_pos : 0 < B.det.re := (RCLike.pos_iff.1 hB.det_pos).1
    have hterm_pos (i : ι) : 0 < (B i i).re := by
      rw [hB_diag_re i]
      nlinarith [hg i, hdiag_nonneg i]
    have hprod_pos : 0 < ∏ i, (B i i).re := Finset.prod_pos fun i _ ↦ hterm_pos i
    have hlog_eq : Real.log B.det.re = Real.log (∏ i, (B i i).re) := by
      rw [Real.log_prod fun i _ ↦ (hterm_pos i).ne']
      simp only [hB_diag_re]
      rw [← Matrix.posLogDet_def (D * Λ * D)]
      exact hhad_eq
    exact Real.log_injOn_pos hBdet_pos hprod_pos hlog_eq
  have hB_diag : B = Matrix.diagonal fun i ↦ B i i :=
    eq_diagonal_of_posDef_re_det_eq_prod_diag hB hB_det
  ext i j
  by_cases hij : i = j
  · subst hij
    have hii_real : ((Λ i i).re : ℂ) = Λ i i := by
      rw [← Complex.conj_eq_iff_re, ← Complex.star_def]
      simpa using congrFun (congrFun hΛ.isHermitian.eq i) i
    rw [← hii_real, hdiag_eq i, waterFillingCov_apply_same]
  · have hBij : B i j = 0 := by
      have h1 := congrFun (congrFun hB_diag i) j
      simpa [Matrix.diagonal_apply_ne _ hij] using h1
    have hmul0 : (Real.sqrt (g i) : ℂ) * Λ i j * (Real.sqrt (g j) : ℂ) = 0 := by
      simpa [B, D, Matrix.one_apply_ne hij, Matrix.mul_diagonal, Matrix.diagonal_mul] using hBij
    have hsi : (Real.sqrt (g i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hg i))
    have hsj : (Real.sqrt (g j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hg j))
    have hij0 : Λ i j = 0 := by
      have h1 : (Real.sqrt (g i) : ℂ) * Λ i j = 0 := mul_eq_zero.mp hmul0 |>.resolve_right hsj
      exact mul_eq_zero.mp h1 |>.resolve_left hsi
    rw [hij0, waterFillingCov_apply_ne g P hij]

/-! ### 6. Non-vacuity witness -/

example :
    Nontrivial (Fin 2) ∧
      let g : Fin 2 → ℝ := ![2, 1]
      let P : ℝ := 1
      let Λ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 2, 1 / 4], ![1 / 4, 1 / 2]]
      waterFillingLevel g P = 5 / 4 ∧
        (∀ i, waterFillingAlloc g P i = (![3 / 4, 1 / 4] : Fin 2 → ℝ) i) ∧
        waterFillingCov g P = Matrix.diagonal ![(3 / 4 : ℂ), 1 / 4] ∧
        (waterFillingCov g P).PosSemidef ∧
        (waterFillingCov g P).trace.re = 1 ∧
        Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) *
          waterFillingCov g P * Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) =
          Real.log (25 / 8) ∧
        Λ.PosSemidef ∧ Λ.trace.re ≤ P ∧
        Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) * Λ *
          Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) ≤
          Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) *
            waterFillingCov g P * Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set g : Fin 2 → ℝ := ![2, 1]
  set P : ℝ := 1
  set Λ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 2, 1 / 4], ![1 / 4, 1 / 2]]
  have hg : ∀ i, 0 ≤ g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have hne : ∃ i, 0 < g i := ⟨0, by norm_num [g]⟩
  have hP : 0 < P := by norm_num [P]
  have halloc0 : waterFillingModeAlloc (g 0) (5 / 4) = 3 / 4 := by
    rw [waterFillingModeAlloc_eq_sub_of_lt (by norm_num [g]) (by norm_num [g])]
    norm_num [g]
  have halloc1 : waterFillingModeAlloc (g 1) (5 / 4) = 1 / 4 := by
    rw [waterFillingModeAlloc_eq_sub_of_lt (by norm_num [g]) (by norm_num [g])]
    norm_num [g]
  have htot : waterFillingTotal g (5 / 4) = P := by
    rw [waterFillingTotal_apply, Fin.sum_univ_two, halloc0, halloc1]
    norm_num [P]
  have hlevel : waterFillingLevel g P = 5 / 4 :=
    (eq_waterFillingLevel_of_sum_eq hne hP htot).symm
  have halloc_vec : ∀ i, waterFillingAlloc g P i = (![3 / 4, 1 / 4] : Fin 2 → ℝ) i := by
    intro i
    rw [waterFillingAlloc_apply, hlevel]
    fin_cases i
    · exact halloc0
    · exact halloc1
  have hcov : waterFillingCov g P = Matrix.diagonal ![(3 / 4 : ℂ), 1 / 4] := by
    rw [waterFillingCov_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [halloc_vec]
  have hcov_psd : (waterFillingCov g P).PosSemidef := waterFillingCov_posSemidef g P
  have hcov_tr : (waterFillingCov g P).trace.re = 1 := trace_waterFillingCov_eq hne hP.le
  have hopt_val : Matrix.posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) *
      waterFillingCov g P * Matrix.diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))) =
      Real.log (25 / 8) := by
    rw [posLogDet_diagonal_mul_waterFillingCov hg P, Fin.sum_univ_two, halloc_vec 0, halloc_vec 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (1 + g 0 * (3 / 4 : ℝ)) = 5 / 2 := by norm_num [g]
    have h1 : (1 + g 1 * (1 / 4 : ℝ)) = 5 / 4 := by norm_num [g]
    rw [h2, h1, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hΛ_psd : Λ.PosSemidef := by
    have hdecomp : Λ = Matrix.vecMulVec ![1 / 2, 1 / 2] (star ![1 / 2, 1 / 2]) +
        Matrix.vecMulVec ![1 / 2, 0] (star ![1 / 2, 0]) +
        Matrix.vecMulVec ![0, 1 / 2] (star ![0, 1 / 2]) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
      fin_cases i <;> fin_cases j <;> norm_num [Λ]
    rw [hdecomp]
    exact ((Matrix.posSemidef_vecMulVec_self_star _).add
      (Matrix.posSemidef_vecMulVec_self_star _)).add
      (Matrix.posSemidef_vecMulVec_self_star _)
  have hΛ_tr : Λ.trace.re ≤ P := by
    have htr_eq : Λ.trace.re = 1 := by
      change (∑ i, Λ i i).re = 1
      rw [Complex.re_sum, Fin.sum_univ_two]
      norm_num [Λ]
    linarith [hP]
  have hopt := posLogDet_diagonal_mul_le_waterFilling hg hP.le hΛ_psd hΛ_tr
  exact ⟨hlevel, halloc_vec, hcov, hcov_psd, hcov_tr, hopt_val, hΛ_psd, hΛ_tr, hopt⟩

end MatrixWaterFilling

end PaperLib.InformationTheory
