module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice

/-!
# Active-Set Upper-Envelope Minimax on `[0, ∞)`

Pointwise maxima of finite nonempty families of affine functions on `ℝ`, active index sets,
one-sided directional slopes (`rightSlope`, `leftSlope`), exact KKT-style optimality on `[0, ∞)`,
and a terminating active-set descent algorithm (`envelopeMinimax`) for minimizing finite upper
envelopes on `[0, ∞)`.

## Main declarations

- **Finite max-affine envelopes**: `Optimization.maxAffine`, `Optimization.maxAffine_def`,
  `Optimization.maxAffine_apply`, `Optimization.le_maxAffine`, `Optimization.maxAffine_le_iff`,
  `Optimization.exists_eq_maxAffine`, `Optimization.maxAffine_lt_iff`,
  `Optimization.convexOn_maxAffine`, `Optimization.continuous_maxAffine`,
  `Optimization.activeAffineIndices`, `Optimization.activeAffineIndices_def`,
  `Optimization.mem_activeAffineIndices_iff`, `Optimization.activeAffineIndices_nonempty`.
- **Directional slopes and optimality on `[0, ∞)`**: `Optimization.rightSlope`,
  `Optimization.rightSlope_def`, `Optimization.leftSlope`, `Optimization.leftSlope_def`,
  `Optimization.le_rightSlope_of_mem`, `Optimization.leftSlope_le_of_mem`,
  `Optimization.leftSlope_le_rightSlope`,
  `Optimization.exists_mem_activeAffineIndices_rightSlope`,
  `Optimization.exists_mem_activeAffineIndices_leftSlope`,
  `Optimization.maxAffine_add_mul_rightSlope_le`, `Optimization.maxAffine_add_mul_leftSlope_le`,
  `Optimization.nonneg_rightSlope_iff`, `Optimization.leftSlope_nonpos_iff`,
  `Optimization.isMinOn_maxAffine_Ici_zero_iff`,
  `Optimization.nonneg_and_isMinOn_maxAffine_Ici_zero_iff`.
- **Active-set upper-envelope descent algorithm**: `Optimization.steeperAffineIndices`,
  `Optimization.steeperAffineIndices_def`, `Optimization.mem_steeperAffineIndices_iff`,
  `Optimization.envelopeStep_properties`, `Optimization.envelopeMinimaxFrom`,
  `Optimization.envelopeMinimax`, `Optimization.envelopeMinimax_def`,
  `Optimization.envelopeMinimax_eq_some_spec`, `Optimization.envelopeMinimax_eq_some_iff`,
  `Optimization.envelopeMinimax_eq_none_iff`,
  `Optimization.tendsto_maxAffine_atBot_of_forall_neg`,
  `Optimization.tendsto_maxAffine_atBot_of_envelopeMinimax_eq_none`,
  `Optimization.not_isMinOn_maxAffine_Ici_zero_of_forall_neg`.
- **Concrete non-vacuity and sharpness witnesses**:
  `Optimization.maxAffine_twoLine_zero_witness`,
  `Optimization.envelopeMinimax_twoLine_zero_witness`,
  `Optimization.maxAffine_tripleIntersection_pos_witness`,
  `Optimization.envelopeMinimax_tripleIntersection_pos_witness`,
  `Optimization.envelopeMinimax_unbounded_none_witness`.
-/

@[expose] public section

noncomputable section

namespace Optimization

/-! ### 1. Finite max-affine envelopes and active index sets -/

section MaxAffine

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pointwise maximum `t ↦ max_{k : ι} (β k + t * α k)` of a finite nonempty family of affine
functions on `ℝ`. -/
def maxAffine (β α : ι → ℝ) (t : ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦ β k + t * α k

/-- Definitional function-level unfolding of `Optimization.maxAffine`. -/
theorem maxAffine_def (β α : ι → ℝ) :
    maxAffine β α = fun t ↦ Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦ β k + t * α k :=
  rfl

/-- Pointwise evaluation formula for `Optimization.maxAffine`. -/
@[simp, grind =]
theorem maxAffine_apply (β α : ι → ℝ) (t : ℝ) :
    maxAffine β α t = Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦ β k + t * α k :=
  rfl

/-- Every affine member `β k + t * α k` is bounded above by `maxAffine β α t`. -/
theorem le_maxAffine (β α : ι → ℝ) (k : ι) (t : ℝ) : β k + t * α k ≤ maxAffine β α t :=
  Finset.le_sup' (fun j ↦ β j + t * α j) (Finset.mem_univ k)

/-- Upper-bound characterization: `maxAffine β α t ≤ b` iff every affine member is at most `b`. -/
theorem maxAffine_le_iff (β α : ι → ℝ) {t b : ℝ} :
    maxAffine β α t ≤ b ↔ ∀ k : ι, β k + t * α k ≤ b := by
  rw [maxAffine_apply, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Attainment: at any `t : ℝ`, some index `k : ι` attains `maxAffine β α t`. -/
theorem exists_eq_maxAffine (β α : ι → ℝ) (t : ℝ) :
    ∃ k : ι, β k + t * α k = maxAffine β α t := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ β j + t * α j
  exact ⟨k, hk.symm⟩

/-- Strict upper-bound characterization: `maxAffine β α t < b` iff every member is strictly
below `b`. -/
theorem maxAffine_lt_iff (β α : ι → ℝ) {t b : ℝ} :
    maxAffine β α t < b ↔ ∀ k : ι, β k + t * α k < b := by
  rw [maxAffine_apply, Finset.sup'_lt_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Every finite max-affine envelope `maxAffine β α` is globally convex on `ℝ`. -/
theorem convexOn_maxAffine (β α : ι → ℝ) : ConvexOn ℝ Set.univ (maxAffine β α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ (maxAffine_le_iff β α).mpr fun k ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : β k + (a * x + b * y) * α k = a * (β k + x * α k) + b * (β k + y * α k) := by
    calc β k + (a * x + b * y) * α k = (a + b) * β k + (a * x + b * y) * α k := by
          rw [hab, one_mul]
      _ = a * (β k + x * α k) + b * (β k + y * α k) := by ring
  rw [hcomb]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_maxAffine β α k x) ha)
    (mul_le_mul_of_nonneg_left (le_maxAffine β α k y) hb)

/-- Every finite max-affine envelope `maxAffine β α` is continuous on `ℝ`. -/
theorem continuous_maxAffine (β α : ι → ℝ) : Continuous (maxAffine β α) := by
  rw [maxAffine_def]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ by fun_prop

/-- Set of affine indices attaining `maxAffine β α t` at `t : ℝ`. -/
def activeAffineIndices (β α : ι → ℝ) (t : ℝ) : Finset ι :=
  @Finset.filter ι (fun k ↦ β k + t * α k = maxAffine β α t) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Optimization.activeAffineIndices`. -/
theorem activeAffineIndices_def (β α : ι → ℝ) (t : ℝ) :
    activeAffineIndices β α t =
      @Finset.filter ι (fun k ↦ β k + t * α k = maxAffine β α t) (Classical.decPred _)
        Finset.univ :=
  rfl

/-- Membership characterization for `Optimization.activeAffineIndices`. -/
@[simp, grind =]
theorem mem_activeAffineIndices_iff (β α : ι → ℝ) (t : ℝ) (k : ι) :
    k ∈ activeAffineIndices β α t ↔ β k + t * α k = maxAffine β α t := by
  classical
  simp only [activeAffineIndices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At every `t : ℝ`, `activeAffineIndices β α t` is nonempty. -/
theorem activeAffineIndices_nonempty (β α : ι → ℝ) (t : ℝ) :
    (activeAffineIndices β α t).Nonempty := by
  obtain ⟨k, hk⟩ := exists_eq_maxAffine β α t
  exact ⟨k, (mem_activeAffineIndices_iff β α t k).mpr hk⟩

private lemma lt_maxAffine_of_notMem_activeAffineIndices {β α : ι → ℝ} {t : ℝ} {k : ι}
    (hk : k ∉ activeAffineIndices β α t) : β k + t * α k < maxAffine β α t :=
  lt_of_le_of_ne (le_maxAffine β α k t) fun h ↦
    hk ((mem_activeAffineIndices_iff β α t k).mpr h)

end MaxAffine

/-! ### 2. Directional slopes and exact optimality on `[0, ∞)` -/

section SlopesAndOptimality

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Right directional derivative (maximum active slope) of `maxAffine β α` at `t : ℝ`. -/
def rightSlope (β α : ι → ℝ) (t : ℝ) : ℝ :=
  (activeAffineIndices β α t).sup' (activeAffineIndices_nonempty β α t) α

/-- Definitional unfolding of `Optimization.rightSlope`. -/
theorem rightSlope_def (β α : ι → ℝ) (t : ℝ) :
    rightSlope β α t =
      (activeAffineIndices β α t).sup' (activeAffineIndices_nonempty β α t) α :=
  rfl

/-- Left directional derivative (minimum active slope) of `maxAffine β α` at `t : ℝ`. -/
def leftSlope (β α : ι → ℝ) (t : ℝ) : ℝ :=
  (activeAffineIndices β α t).inf' (activeAffineIndices_nonempty β α t) α

/-- Definitional unfolding of `Optimization.leftSlope`. -/
theorem leftSlope_def (β α : ι → ℝ) (t : ℝ) :
    leftSlope β α t =
      (activeAffineIndices β α t).inf' (activeAffineIndices_nonempty β α t) α :=
  rfl

/-- Every active slope at `t` is bounded above by `rightSlope β α t`. -/
theorem le_rightSlope_of_mem {β α : ι → ℝ} {t : ℝ} {k : ι} (hk : k ∈ activeAffineIndices β α t) :
    α k ≤ rightSlope β α t :=
  Finset.le_sup' α hk

/-- Every active slope at `t` is bounded below by `leftSlope β α t`. -/
theorem leftSlope_le_of_mem {β α : ι → ℝ} {t : ℝ} {k : ι} (hk : k ∈ activeAffineIndices β α t) :
    leftSlope β α t ≤ α k :=
  Finset.inf'_le α hk

/-- At every `t : ℝ`, `leftSlope β α t ≤ rightSlope β α t`. -/
theorem leftSlope_le_rightSlope (β α : ι → ℝ) (t : ℝ) :
    leftSlope β α t ≤ rightSlope β α t := by
  obtain ⟨k, hk⟩ := activeAffineIndices_nonempty β α t
  exact (leftSlope_le_of_mem hk).trans (le_rightSlope_of_mem hk)

/-- Some active index at `t` attains `rightSlope β α t`. -/
theorem exists_mem_activeAffineIndices_rightSlope (β α : ι → ℝ) (t : ℝ) :
    ∃ k ∈ activeAffineIndices β α t, α k = rightSlope β α t := by
  obtain ⟨k, hk, hα⟩ := Finset.exists_mem_eq_sup' (activeAffineIndices_nonempty β α t) α
  exact ⟨k, hk, hα.symm⟩

/-- Some active index at `t` attains `leftSlope β α t`. -/
theorem exists_mem_activeAffineIndices_leftSlope (β α : ι → ℝ) (t : ℝ) :
    ∃ k ∈ activeAffineIndices β α t, α k = leftSlope β α t := by
  obtain ⟨k, hk, hα⟩ := Finset.exists_mem_eq_inf' (activeAffineIndices_nonempty β α t) α
  exact ⟨k, hk, hα.symm⟩

private lemma maxAffine_add_mul_le_of_mem_active {β α : ι → ℝ} {t : ℝ} {k : ι}
    (hk : k ∈ activeAffineIndices β α t) (s : ℝ) :
    maxAffine β α t + (s - t) * α k ≤ maxAffine β α s := by
  have hact : β k + t * α k = maxAffine β α t := (mem_activeAffineIndices_iff β α t k).mp hk
  calc maxAffine β α t + (s - t) * α k = β k + s * α k := by rw [← hact]; ring
    _ ≤ maxAffine β α s := le_maxAffine β α k s

/-- Global affine lower bound with slope `rightSlope β α t` anchored at `t`. -/
theorem maxAffine_add_mul_rightSlope_le (β α : ι → ℝ) (t s : ℝ) :
    maxAffine β α t + (s - t) * rightSlope β α t ≤ maxAffine β α s := by
  obtain ⟨k, hk, hα⟩ := exists_mem_activeAffineIndices_rightSlope β α t
  simpa only [hα] using maxAffine_add_mul_le_of_mem_active hk s

/-- Global affine lower bound with slope `leftSlope β α t` anchored at `t`. -/
theorem maxAffine_add_mul_leftSlope_le (β α : ι → ℝ) (t s : ℝ) :
    maxAffine β α t + (s - t) * leftSlope β α t ≤ maxAffine β α s := by
  obtain ⟨k, hk, hα⟩ := exists_mem_activeAffineIndices_leftSlope β α t
  simpa only [hα] using maxAffine_add_mul_le_of_mem_active hk s

private lemma exists_pos_step_lt_maxAffine {β α : ι → ℝ} (t B : ℝ) (hB : 0 < B) (v : ℝ)
    (hslope : ∀ k ∈ activeAffineIndices β α t, v * α k < 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ B ∧ maxAffine β α (t + δ * v) < maxAffine β α t := by
  classical
  let J : Finset ι := Finset.univ.filter fun j ↦ j ∉ activeAffineIndices β α t
  let mrg : ι → ℝ := fun j ↦ (maxAffine β α t - (β j + t * α j)) / (|v * α j| + 1)
  have hmrg_pos : ∀ j ∈ J, 0 < mrg j := by
    intro j hj
    have hj_not : j ∉ activeAffineIndices β α t := (Finset.mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr (lt_maxAffine_of_notMem_activeAffineIndices hj_not)) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_le_B, hδ_lt⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ B ∧ ∀ j ∈ J, δ < mrg j := by
    by_cases hJ : J.Nonempty
    · have hinf_pos : 0 < J.inf' hJ mrg := (Finset.lt_inf'_iff hJ).mpr hmrg_pos
      refine ⟨min B (J.inf' hJ mrg / 2), lt_min hB (half_pos hinf_pos), min_le_left _ _,
        fun j hj ↦ ?_⟩
      exact (min_le_right _ _).trans_lt ((half_lt_self hinf_pos).trans_le (Finset.inf'_le mrg hj))
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      exact ⟨B, hB, le_rfl, fun j hj ↦ by simp [hJ] at hj⟩
  refine ⟨δ, hδ_pos, hδ_le_B, (maxAffine_lt_iff β α).mpr fun k ↦ ?_⟩
  have heq : β k + (t + δ * v) * α k = (β k + t * α k) + δ * (v * α k) := by ring
  rw [heq]
  by_cases hk : k ∈ activeAffineIndices β α t
  · have hact : β k + t * α k = maxAffine β α t := (mem_activeAffineIndices_iff β α t k).mp hk
    have hneg : δ * (v * α k) < 0 := mul_neg_of_pos_of_neg hδ_pos (hslope k hk)
    linarith
  · have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hmul : δ * (|v * α k| + 1) < maxAffine β α t - (β k + t * α k) :=
      (lt_div_iff₀ (by positivity)).mp (hδ_lt k hkJ)
    have habs : δ * (v * α k) ≤ δ * |v * α k| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
    have hsum : δ * |v * α k| + δ = δ * (|v * α k| + 1) := by ring
    linarith

/-- Nonnegativity of `rightSlope β α t` characterizes right-ray minimality at `t`. -/
theorem nonneg_rightSlope_iff (β α : ι → ℝ) (t : ℝ) :
    0 ≤ rightSlope β α t ↔ ∀ s ≥ t, maxAffine β α t ≤ maxAffine β α s := by
  refine ⟨fun hr s hs ↦ ?_, fun hmin ↦ ?_⟩
  · have hbound := maxAffine_add_mul_rightSlope_le β α t s
    have hmul : 0 ≤ (s - t) * rightSlope β α t := mul_nonneg (sub_nonneg.mpr hs) hr
    linarith
  · by_contra! hr
    obtain ⟨δ, _, _, hlt⟩ := exists_pos_step_lt_maxAffine (β := β) (α := α) t 1 zero_lt_one 1
      fun k hk ↦ by simpa only [one_mul] using (le_rightSlope_of_mem hk).trans_lt hr
    have hge := hmin (t + δ * 1) (by linarith)
    linarith

/-- Nonpositivity of `leftSlope β α t` characterizes left-ray minimality at `t`. -/
theorem leftSlope_nonpos_iff (β α : ι → ℝ) (t : ℝ) :
    leftSlope β α t ≤ 0 ↔ ∀ s ≤ t, maxAffine β α t ≤ maxAffine β α s := by
  refine ⟨fun hl s hs ↦ ?_, fun hmin ↦ ?_⟩
  · have hbound := maxAffine_add_mul_leftSlope_le β α t s
    have hmul : 0 ≤ (s - t) * leftSlope β α t :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) hl
    linarith
  · by_contra! hl
    obtain ⟨δ, _, _, hlt⟩ := exists_pos_step_lt_maxAffine (β := β) (α := α) t 1 zero_lt_one
      (-1) fun k hk ↦ by linarith [leftSlope_le_of_mem hk]
    have hge := hmin (t + δ * (-1)) (by linarith)
    linarith

/-- Exact first-order optimality characterization for `maxAffine β α` at `t ∈ [0, ∞)`.
Since Mathlib's `IsMinOn` does not imply domain membership `0 ≤ t`, `ht : 0 ≤ t` is an explicit
hypothesis here. -/
theorem isMinOn_maxAffine_Ici_zero_iff (β α : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsMinOn (maxAffine β α) (Set.Ici 0) t ↔
      0 ≤ rightSlope β α t ∧ (t = 0 ∨ leftSlope β α t ≤ 0) := by
  refine ⟨fun hmin ↦ ⟨?_, ?_⟩, fun ⟨hr, hl⟩ s hs ↦ ?_⟩
  · exact (nonneg_rightSlope_iff β α t).mpr fun s hs ↦ isMinOn_iff.mp hmin s (ht.trans hs)
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact Or.inl rfl
    · refine Or.inr ?_
      by_contra! hl
      obtain ⟨δ, _, hδ_le, hlt⟩ := exists_pos_step_lt_maxAffine (β := β) (α := α) t t ht_pos
        (-1) fun k hk ↦ by linarith [leftSlope_le_of_mem hk]
      have hge := isMinOn_iff.mp hmin (t + δ * (-1)) (Set.mem_Ici.mpr (by linarith))
      linarith
  · have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
    rcases le_or_gt t s with hts | hst
    · exact (nonneg_rightSlope_iff β α t).mp hr s hts
    · rcases hl with rfl | hl_nonpos
      · exact False.elim (not_lt_of_ge hs0 hst)
      · exact (leftSlope_nonpos_iff β α t).mp hl_nonpos s hst.le

/-- Joint domain-membership and optimality equivalence on `[0, ∞)` for `maxAffine β α`. -/
theorem nonneg_and_isMinOn_maxAffine_Ici_zero_iff (β α : ι → ℝ) (t : ℝ) :
    (0 ≤ t ∧ IsMinOn (maxAffine β α) (Set.Ici 0) t) ↔
      0 ≤ t ∧ 0 ≤ rightSlope β α t ∧ (t = 0 ∨ leftSlope β α t ≤ 0) :=
  ⟨fun ⟨ht, hmin⟩ ↦ ⟨ht, (isMinOn_maxAffine_Ici_zero_iff β α ht).mp hmin⟩,
    fun ⟨ht, hcond⟩ ↦ ⟨ht, (isMinOn_maxAffine_Ici_zero_iff β α ht).mpr hcond⟩⟩

end SlopesAndOptimality

/-! ### 3. Active-set upper-envelope descent algorithm (`envelopeMinimax`) -/

section EnvelopeMinimax

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Indices whose affine slope strictly exceeds `rightSlope β α t`. -/
def steeperAffineIndices (β α : ι → ℝ) (t : ℝ) : Finset ι :=
  @Finset.filter ι (fun j ↦ rightSlope β α t < α j) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Optimization.steeperAffineIndices`. -/
theorem steeperAffineIndices_def (β α : ι → ℝ) (t : ℝ) :
    steeperAffineIndices β α t =
      @Finset.filter ι (fun j ↦ rightSlope β α t < α j) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Optimization.steeperAffineIndices`. -/
@[simp, grind =]
theorem mem_steeperAffineIndices_iff (β α : ι → ℝ) (t : ℝ) (j : ι) :
    j ∈ steeperAffineIndices β α t ↔ rightSlope β α t < α j := by
  classical
  simp [steeperAffineIndices]

/-- One active-set step from `t` along an active right-slope maximizer `k`
(`α k = rightSlope β α t`): moving to
`t' = inf_{j ∈ steeperAffineIndices β α t} (β k - β j) / (α j - α k)` strictly increases both
`t` and `rightSlope`, keeps `k` active at `t'` (so `leftSlope β α t' ≤ rightSlope β α t`), and
strictly decreases `(steeperAffineIndices β α _).card`. -/
theorem envelopeStep_properties (β α : ι → ℝ) (t : ℝ) {k : ι}
    (hk : k ∈ activeAffineIndices β α t) (hαk : α k = rightSlope β α t)
    (hS : (steeperAffineIndices β α t).Nonempty) :
    let t' := (steeperAffineIndices β α t).inf' hS fun j ↦ (β k - β j) / (α j - α k)
    t < t' ∧ k ∈ activeAffineIndices β α t' ∧ leftSlope β α t' ≤ rightSlope β α t ∧
      rightSlope β α t < rightSlope β α t' ∧
      (steeperAffineIndices β α t').card < (steeperAffineIndices β α t).card := by
  intro t'
  have hact_k : β k + t * α k = maxAffine β α t := (mem_activeAffineIndices_iff β α t k).mp hk
  have ht_lt : t < t' := by
    rw [Finset.lt_inf'_iff hS]
    intro j hj
    have hgt : α k < α j := hαk ▸ (mem_steeperAffineIndices_iff β α t j).mp hj
    have hj_not : j ∉ activeAffineIndices β α t := fun hj_act ↦
      not_lt_of_ge (le_rightSlope_of_mem hj_act) ((mem_steeperAffineIndices_iff β α t j).mp hj)
    have hj_lt : β j + t * α j < maxAffine β α t :=
      lt_maxAffine_of_notMem_activeAffineIndices hj_not
    exact (lt_div_iff₀ (sub_pos.mpr hgt)).mpr (by linarith)
  obtain ⟨j_star, hj_star_mem, hj_star_eq⟩ :=
    Finset.exists_mem_eq_inf' hS fun j ↦ (β k - β j) / (α j - α k)
  have hj_star_gt : α k < α j_star :=
    hαk ▸ (mem_steeperAffineIndices_iff β α t j_star).mp hj_star_mem
  have hj_star_val : β j_star + t' * α j_star = β k + t' * α k := by
    have hdiff_ne : α j_star - α k ≠ 0 := sub_ne_zero.mpr hj_star_gt.ne'
    have hmul : t' * (α j_star - α k) = β k - β j_star := by
      dsimp only [t']
      rw [hj_star_eq, div_mul_cancel₀ _ hdiff_ne]
    linarith
  have hdom : ∀ i : ι, β i + t' * α i ≤ β k + t' * α k := by
    intro i
    by_cases hi : i ∈ steeperAffineIndices β α t
    · have hgt : α k < α i := hαk ▸ (mem_steeperAffineIndices_iff β α t i).mp hi
      have hle_div : t' ≤ (β k - β i) / (α i - α k) := Finset.inf'_le _ hi
      have hmul : t' * (α i - α k) ≤ β k - β i := (le_div_iff₀ (sub_pos.mpr hgt)).mp hle_div
      linarith
    · have hle_slope : α i ≤ α k :=
        hαk ▸ not_lt.mp ((mem_steeperAffineIndices_iff β α t i).not.mp hi)
      have hle_t : β i + t * α i ≤ β k + t * α k := hact_k.symm ▸ le_maxAffine β α i t
      have hstep : (t' - t) * α i ≤ (t' - t) * α k :=
        mul_le_mul_of_nonneg_left hle_slope (sub_nonneg.mpr ht_lt.le)
      linarith
  have hmax_t' : maxAffine β α t' = β k + t' * α k :=
    le_antisymm ((maxAffine_le_iff β α).mpr hdom) (le_maxAffine β α k t')
  have hk_t' : k ∈ activeAffineIndices β α t' :=
    (mem_activeAffineIndices_iff β α t' k).mpr hmax_t'.symm
  have hj_star_t' : j_star ∈ activeAffineIndices β α t' :=
    (mem_activeAffineIndices_iff β α t' j_star).mpr (hj_star_val.trans hmax_t'.symm)
  have hleft_le : leftSlope β α t' ≤ rightSlope β α t :=
    hαk ▸ leftSlope_le_of_mem hk_t'
  have hright_lt : rightSlope β α t < rightSlope β α t' :=
    ((mem_steeperAffineIndices_iff β α t j_star).mp hj_star_mem).trans_le
      (le_rightSlope_of_mem hj_star_t')
  have hcard_lt : (steeperAffineIndices β α t').card < (steeperAffineIndices β α t).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro i hi
      exact (mem_steeperAffineIndices_iff β α t i).mpr
        (hright_lt.trans ((mem_steeperAffineIndices_iff β α t' i).mp hi))
    · refine ⟨j_star, hj_star_mem, fun hj_t' ↦ ?_⟩
      exact not_lt_of_ge (le_rightSlope_of_mem hj_star_t')
        ((mem_steeperAffineIndices_iff β α t' j_star).mp hj_t')
  exact ⟨ht_lt, hk_t', hleft_le, hright_lt, hcard_lt⟩

/-- Recursive active-set upper-envelope descent starting from `t : ℝ`. -/
def envelopeMinimaxFrom (β α : ι → ℝ) (t : ℝ) : Option (ℝ × ι) :=
  if 0 ≤ rightSlope β α t then
    some (t, Classical.choose (exists_mem_activeAffineIndices_rightSlope β α t))
  else
    let S := steeperAffineIndices β α t
    if hS : S.Nonempty then
      let k_star := Classical.choose (exists_mem_activeAffineIndices_rightSlope β α t)
      let t_next := S.inf' hS fun j ↦ (β k_star - β j) / (α j - α k_star)
      envelopeMinimaxFrom β α t_next
    else
      none
termination_by (steeperAffineIndices β α t).card
decreasing_by
  exact (envelopeStep_properties β α t
    (Classical.choose_spec (exists_mem_activeAffineIndices_rightSlope β α t)).1
    (Classical.choose_spec (exists_mem_activeAffineIndices_rightSlope β α t)).2 hS).2.2.2.2

/-- Active-set upper-envelope minimax algorithm on `[0, ∞)`, starting at `t = 0`. -/
def envelopeMinimax (β α : ι → ℝ) : Option (ℝ × ι) :=
  envelopeMinimaxFrom β α 0

/-- Definitional unfolding of `Optimization.envelopeMinimax`. -/
theorem envelopeMinimax_def (β α : ι → ℝ) :
    envelopeMinimax β α = envelopeMinimaxFrom β α 0 :=
  rfl

private lemma envelopeMinimaxFrom_spec (β α : ι → ℝ) (t : ℝ) :
    (envelopeMinimaxFrom β α t = none → ∀ k : ι, α k < 0) ∧
    (∀ t_star k_star, envelopeMinimaxFrom β α t = some (t_star, k_star) →
      t ≤ t_star ∧ k_star ∈ activeAffineIndices β α t_star ∧ α k_star = rightSlope β α t_star ∧
        0 ≤ α k_star ∧ (t_star = t ∨ leftSlope β α t_star < 0)) := by
  induction t using (measure (fun s ↦ (steeperAffineIndices β α s).card)).wf.induction with
  | h t ih =>
    let hspec := Classical.choose_spec (exists_mem_activeAffineIndices_rightSlope β α t)
    by_cases hr : 0 ≤ rightSlope β α t
    · have heq : envelopeMinimaxFrom β α t =
          some (t, Classical.choose (exists_mem_activeAffineIndices_rightSlope β α t)) := by
        rw [envelopeMinimaxFrom]
        simp only [hr, ↓reduceIte]
      refine ⟨fun h ↦ by simp [heq] at h, fun t_star k_star h ↦ ?_⟩
      rw [heq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, hspec.1, hspec.2, hspec.2.symm ▸ hr, Or.inl rfl⟩
    · have hr_neg : rightSlope β α t < 0 := lt_of_not_ge hr
      by_cases hS : (steeperAffineIndices β α t).Nonempty
      · let k_star := Classical.choose (exists_mem_activeAffineIndices_rightSlope β α t)
        let t_next :=
          (steeperAffineIndices β α t).inf' hS fun j ↦ (β k_star - β j) / (α j - α k_star)
        have hstep := envelopeStep_properties β α t hspec.1 hspec.2 hS
        have heq : envelopeMinimaxFrom β α t = envelopeMinimaxFrom β α t_next := by
          rw [envelopeMinimaxFrom]
          simp only [hr, ↓reduceIte, hS, ↓reduceDIte]
          rfl
        obtain ⟨ih_none, ih_some⟩ := ih t_next hstep.2.2.2.2
        refine ⟨fun h ↦ ih_none (heq ▸ h), fun t_star k_star' h ↦ ?_⟩
        obtain ⟨ht_next_le, hmem, hα, hα_nn, hleft⟩ := ih_some t_star k_star' (heq ▸ h)
        refine ⟨hstep.1.le.trans ht_next_le, hmem, hα, hα_nn, Or.inr ?_⟩
        rcases hleft with rfl | hlt
        · exact hstep.2.2.1.trans_lt hr_neg
        · exact hlt
      · have heq : envelopeMinimaxFrom β α t = none := by
          rw [envelopeMinimaxFrom]
          simp only [hr, ↓reduceIte, hS, ↓reduceDIte]
        refine ⟨fun _ k ↦ ?_, fun _ _ h ↦ by simp [heq] at h⟩
        have hk_not : k ∉ steeperAffineIndices β α t := fun hkS ↦ hS ⟨k, hkS⟩
        have hle : α k ≤ rightSlope β α t :=
          not_lt.mp ((mem_steeperAffineIndices_iff β α t k).not.mp hk_not)
        exact hle.trans_lt hr_neg

/-- Soundness specification when `envelopeMinimax β α` returns `some (t_star, k_star)`. -/
theorem envelopeMinimax_eq_some_spec {β α : ι → ℝ} {t_star : ℝ} {k_star : ι}
    (h : envelopeMinimax β α = some (t_star, k_star)) :
    0 ≤ t_star ∧ k_star ∈ activeAffineIndices β α t_star ∧ 0 ≤ α k_star ∧
      IsMinOn (maxAffine β α) (Set.Ici 0) t_star := by
  obtain ⟨ht, hmem, hα, hα_nn, hleft⟩ := (envelopeMinimaxFrom_spec β α 0).2 t_star k_star h
  refine ⟨ht, hmem, hα_nn, (isMinOn_maxAffine_Ici_zero_iff β α ht).mpr ⟨hα ▸ hα_nn, ?_⟩⟩
  exact hleft.imp id le_of_lt

/-- `envelopeMinimax β α` returns `none` iff every slope `α k` is strictly negative. -/
theorem envelopeMinimax_eq_none_iff (β α : ι → ℝ) :
    envelopeMinimax β α = none ↔ ∀ k : ι, α k < 0 := by
  refine ⟨(envelopeMinimaxFrom_spec β α 0).1, fun hneg ↦ ?_⟩
  cases h : envelopeMinimax β α with
  | none => rfl
  | some p =>
    obtain ⟨_, _, hα_nn, _⟩ := envelopeMinimax_eq_some_spec h
    exact False.elim (not_le_of_gt (hneg p.2) hα_nn)

/-- `envelopeMinimax β α` returns `some (t_star, k_star)` iff at least one slope is nonnegative. -/
theorem envelopeMinimax_eq_some_iff (β α : ι → ℝ) :
    (∃ t_star k_star, envelopeMinimax β α = some (t_star, k_star)) ↔ ∃ k : ι, 0 ≤ α k := by
  constructor
  · rintro ⟨t_star, k_star, h⟩
    exact ⟨k_star, (envelopeMinimax_eq_some_spec h).2.2.1⟩
  · rintro ⟨k, hk⟩
    by_cases hnone : envelopeMinimax β α = none
    · exact False.elim (not_le_of_gt ((envelopeMinimax_eq_none_iff β α).mp hnone k) hk)
    · obtain ⟨⟨t_star, k_star⟩, h⟩ := Option.ne_none_iff_exists'.mp hnone
      exact ⟨t_star, k_star, h⟩

/-- If every slope `α k` is strictly negative, then `maxAffine β α t → -∞` as `t → +∞`. -/
theorem tendsto_maxAffine_atBot_of_forall_neg {β α : ι → ℝ} (hneg : ∀ k : ι, α k < 0) :
    Filter.Tendsto (maxAffine β α) Filter.atTop Filter.atBot := by
  let β_max : ℝ := Finset.univ.sup' Finset.univ_nonempty β
  let α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty α
  have hα_max_neg : α_max < 0 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ hneg k
  have hbound : ∀ᶠ t : ℝ in Filter.atTop, maxAffine β α t ≤ β_max + t * α_max := by
    refine Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (maxAffine_le_iff β α).mpr fun k ↦ ?_⟩
    exact add_le_add (Finset.le_sup' β (Finset.mem_univ k))
      (mul_le_mul_of_nonneg_left (Finset.le_sup' α (Finset.mem_univ k)) ht)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ β_max + t * α_max) Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot_add_const_left Filter.atTop β_max
      (Filter.tendsto_id.atTop_mul_const_of_neg hα_max_neg)
  exact Filter.tendsto_atBot_mono' Filter.atTop hbound hlim

/-- Whenever `envelopeMinimax β α = none`, `maxAffine β α` diverges to `-∞` as `t → +∞`. -/
theorem tendsto_maxAffine_atBot_of_envelopeMinimax_eq_none {β α : ι → ℝ}
    (h : envelopeMinimax β α = none) :
    Filter.Tendsto (maxAffine β α) Filter.atTop Filter.atBot :=
  tendsto_maxAffine_atBot_of_forall_neg ((envelopeMinimax_eq_none_iff β α).mp h)

/-- Whenever every slope is strictly negative, `maxAffine β α` has no minimizer on `[0, ∞)`. -/
theorem not_isMinOn_maxAffine_Ici_zero_of_forall_neg {β α : ι → ℝ} (hneg : ∀ k : ι, α k < 0)
    (t : ℝ) : ¬ IsMinOn (maxAffine β α) (Set.Ici 0) t := by
  intro hmin
  have hev : ∀ᶠ s : ℝ in Filter.atTop, maxAffine β α s < maxAffine β α t :=
    (tendsto_maxAffine_atBot_of_forall_neg hneg).eventually_lt_atBot (maxAffine β α t)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hev
  have hlt := hs₀ (max 0 s₀) (le_max_right 0 s₀)
  have hge := isMinOn_iff.mp hmin (max 0 s₀) (Set.mem_Ici.mpr (le_max_left 0 s₀))
  linarith

end EnvelopeMinimax

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive boundary witness `{1 - t, 1 + t}`: `maxAffine` equals `1 + |t|`, both lines tie at
`t* = 0`, and `0` is the unique minimizer on `[0, ∞)`. -/
theorem maxAffine_twoLine_zero_witness :
    (∀ t : ℝ, maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1] t = 1 + |t|) ∧
      activeAffineIndices (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 = Finset.univ ∧
      leftSlope (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 = -1 ∧
      rightSlope (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 = 1 ∧
      IsMinOn (maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1]) (Set.Ici 0) 0 ∧
      ∀ t ∈ Set.Ici 0, IsMinOn (maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1]) (Set.Ici 0) t →
        t = 0 := by
  have hval : ∀ t : ℝ, maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1] t = 1 + |t| := fun t ↦ by
    apply le_antisymm
    · rw [maxAffine_le_iff]
      intro k
      fin_cases k <;> simp
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    · rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        calc 1 + t = (![1, 1] : Fin 2 → ℝ) 1 + t * (![-1, 1] : Fin 2 → ℝ) 1 := by simp
          _ ≤ maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1] t := le_maxAffine _ _ 1 t
      · rw [abs_of_nonpos ht]
        calc 1 + -t = (![1, 1] : Fin 2 → ℝ) 0 + t * (![-1, 1] : Fin 2 → ℝ) 0 := by simp
          _ ≤ maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1] t := le_maxAffine _ _ 0 t
  have hact : activeAffineIndices (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 = Finset.univ := by
    ext k
    rw [mem_activeAffineIndices_iff, hval]
    fin_cases k <;> simp
  have hleft : leftSlope (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 = -1 := by
    apply le_antisymm
    · have hk0 : (0 : Fin 2) ∈ activeAffineIndices (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 := by
        rw [hact]
        exact Finset.mem_univ 0
      have hle := leftSlope_le_of_mem hk0
      simpa using hle
    · rw [leftSlope_def, Finset.le_inf'_iff]
      intro k _
      fin_cases k <;> norm_num
  have hright : rightSlope (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 = 1 := by
    apply le_antisymm
    · rw [rightSlope_def, Finset.sup'_le_iff]
      intro k _
      fin_cases k <;> norm_num
    · have hk1 : (1 : Fin 2) ∈ activeAffineIndices (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 := by
        rw [hact]
        exact Finset.mem_univ 1
      have hle := le_rightSlope_of_mem hk1
      simpa using hle
  have hmin : IsMinOn (maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1]) (Set.Ici 0) 0 :=
    (isMinOn_maxAffine_Ici_zero_iff (![1, 1] : Fin 2 → ℝ) ![-1, 1] le_rfl).mpr
      ⟨by linarith, Or.inl rfl⟩
  refine ⟨hval, hact, hleft, hright, hmin, fun t ht hmint ↦ ?_⟩
  have hle : maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1] t ≤
      maxAffine (![1, 1] : Fin 2 → ℝ) ![-1, 1] 0 :=
    isMinOn_iff.mp hmint 0 (Set.mem_Ici.mpr le_rfl)
  rw [hval t, hval 0, abs_zero, add_zero, abs_of_nonneg (Set.mem_Ici.mp ht)] at hle
  linarith [Set.mem_Ici.mp ht]

/-- Algorithm output on `{1 - t, 1 + t}`: `envelopeMinimax` terminates immediately at `(0, 1)`. -/
theorem envelopeMinimax_twoLine_zero_witness :
    envelopeMinimax (![1, 1] : Fin 2 → ℝ) ![-1, 1] = some (0, 1) := by
  obtain ⟨t_star, k_star, h⟩ :=
    (envelopeMinimax_eq_some_iff (![1, 1] : Fin 2 → ℝ) ![-1, 1]).mpr ⟨1, by norm_num⟩
  obtain ⟨ht_nn, _, hk_nn, hmin⟩ := envelopeMinimax_eq_some_spec h
  have ht0 : t_star = 0 := maxAffine_twoLine_zero_witness.2.2.2.2.2 t_star ht_nn hmin
  subst ht0
  have hk1 : k_star = 1 := by
    fin_cases k_star
    · norm_num at hk_nn
    · rfl
  simpa only [hk1] using h

/-- Positive interior witness `{5 - 2t, 3 - t, -1 + t}`: all three lines intersect at `t* = 2 > 0`,
`0` is suboptimal, and `t* = 2` is the unique minimizer on `[0, ∞)`. -/
theorem maxAffine_tripleIntersection_pos_witness :
    maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = 1 ∧
      activeAffineIndices (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = Finset.univ ∧
      leftSlope (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = -2 ∧
      rightSlope (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = 1 ∧
      ¬ IsMinOn (maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1]) (Set.Ici 0) 0 ∧
      IsMinOn (maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1]) (Set.Ici 0) 2 ∧
      ∀ t ∈ Set.Ici 0,
        IsMinOn (maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1]) (Set.Ici 0) t → t = 2 := by
  have hval2 : maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = 1 := by
    apply le_antisymm
    · rw [maxAffine_le_iff]
      intro k
      fin_cases k <;> norm_num
    · calc (1 : ℝ) = (![5, 3, -1] : Fin 3 → ℝ) 0 + 2 * (![-2, -1, 1] : Fin 3 → ℝ) 0 := by
            norm_num
        _ ≤ maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 := le_maxAffine _ _ 0 2
  have hact2 : activeAffineIndices (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = Finset.univ := by
    ext k
    rw [mem_activeAffineIndices_iff, hval2]
    fin_cases k <;> simp <;> norm_num
  have hleft2 : leftSlope (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = -2 := by
    apply le_antisymm
    · have hk0 : (0 : Fin 3) ∈ activeAffineIndices (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 := by
        rw [hact2]
        exact Finset.mem_univ 0
      simpa using leftSlope_le_of_mem hk0
    · rw [leftSlope_def, Finset.le_inf'_iff]
      intro k _
      fin_cases k <;> norm_num
  have hright2 : rightSlope (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = 1 := by
    apply le_antisymm
    · rw [rightSlope_def, Finset.sup'_le_iff]
      intro k _
      fin_cases k <;> norm_num
    · have hk2 : (2 : Fin 3) ∈ activeAffineIndices (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 := by
        rw [hact2]
        exact Finset.mem_univ 2
      simpa using le_rightSlope_of_mem hk2
  have hval0 : maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 0 = 5 := by
    apply le_antisymm
    · rw [maxAffine_le_iff]
      intro k
      fin_cases k <;> norm_num
    · calc (5 : ℝ) = (![5, 3, -1] : Fin 3 → ℝ) 0 + 0 * (![-2, -1, 1] : Fin 3 → ℝ) 0 := by
            norm_num
        _ ≤ maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 0 := le_maxAffine _ _ 0 0
  have hnot0 : ¬ IsMinOn (maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1]) (Set.Ici 0) 0 := by
    intro h0
    have hle := isMinOn_iff.mp h0 2 (Set.mem_Ici.mpr (by norm_num))
    linarith [hval0, hval2]
  have hmin2 : IsMinOn (maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1]) (Set.Ici 0) 2 :=
    (isMinOn_maxAffine_Ici_zero_iff (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] (by norm_num)).mpr
      ⟨by linarith, Or.inr (by linarith)⟩
  refine ⟨hval2, hact2, hleft2, hright2, hnot0, hmin2, fun t _ hmint ↦ ?_⟩
  have hle : maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] t ≤ 1 := by
    have hmin_le := isMinOn_iff.mp hmint 2 (Set.mem_Ici.mpr (by norm_num))
    rwa [hval2] at hmin_le
  have h0 : 5 + t * (-2) ≤ 1 := by
    calc 5 + t * (-2)
        = (![5, 3, -1] : Fin 3 → ℝ) 0 + t * (![-2, -1, 1] : Fin 3 → ℝ) 0 := by norm_num
      _ ≤ maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] t := le_maxAffine _ _ 0 t
      _ ≤ 1 := hle
  have h2 : -1 + t * 1 ≤ 1 := by
    calc -1 + t * 1
        = (![5, 3, -1] : Fin 3 → ℝ) 2 + t * (![-2, -1, 1] : Fin 3 → ℝ) 2 := by norm_num
      _ ≤ maxAffine (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] t := le_maxAffine _ _ 2 t
      _ ≤ 1 := hle
  linarith

/-- Algorithm output on `{5 - 2t, 3 - t, -1 + t}`: `envelopeMinimax` descends from `0` to the
triple intersection `(2, 2)`. -/
theorem envelopeMinimax_tripleIntersection_pos_witness :
    envelopeMinimax (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] = some (2, 2) := by
  obtain ⟨t_star, k_star, h⟩ :=
    (envelopeMinimax_eq_some_iff (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1]).mpr ⟨2, by norm_num⟩
  obtain ⟨ht_nn, _, _, hmin⟩ := envelopeMinimax_eq_some_spec h
  have ht2 : t_star = 2 :=
    maxAffine_tripleIntersection_pos_witness.2.2.2.2.2.2 t_star ht_nn hmin
  subst ht2
  have hright2 : rightSlope (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 2 = 1 :=
    maxAffine_tripleIntersection_pos_witness.2.2.2.1
  have hα_eq : (![-2, -1, 1] : Fin 3 → ℝ) k_star = 1 := by
    obtain ⟨_, _, hα, _, _⟩ :=
      (envelopeMinimaxFrom_spec (![5, 3, -1] : Fin 3 → ℝ) ![-2, -1, 1] 0).2 2 k_star h
    exact hα.trans hright2
  have hk2 : k_star = 2 := by
    fin_cases k_star <;> norm_num at hα_eq
    rfl
  simpa only [hk2] using h

/-- Negative / unbounded witness `{2 - t, 5 - 3t}`: `envelopeMinimax` returns `none`,
`maxAffine` diverges to `-∞` as `t → +∞`, and no point minimizes `maxAffine` on `[0, ∞)`. -/
theorem envelopeMinimax_unbounded_none_witness :
    envelopeMinimax (![2, 5] : Fin 2 → ℝ) ![-1, -3] = none ∧
      Filter.Tendsto (maxAffine (![2, 5] : Fin 2 → ℝ) ![-1, -3]) Filter.atTop Filter.atBot ∧
      ∀ t : ℝ, ¬ IsMinOn (maxAffine (![2, 5] : Fin 2 → ℝ) ![-1, -3]) (Set.Ici 0) t := by
  have hneg : ∀ k : Fin 2, (![-1, -3] : Fin 2 → ℝ) k < 0 := fun k ↦ by
    fin_cases k <;> norm_num
  exact ⟨(envelopeMinimax_eq_none_iff (![2, 5] : Fin 2 → ℝ) ![-1, -3]).mpr hneg,
    tendsto_maxAffine_atBot_of_forall_neg hneg,
    not_isMinOn_maxAffine_Ici_zero_of_forall_neg hneg⟩

end Witnesses

end Optimization
