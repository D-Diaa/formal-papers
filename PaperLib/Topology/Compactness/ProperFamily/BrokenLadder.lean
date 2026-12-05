module

public import PaperLib.Topology.Compactness.ProperFamily.PathPullback
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Dense Path Families, Broken Paths, Collar Concatenation, and Ladders

This module develops the broken-path, collar-concatenation, and ladder constructions used to extend
fiberwise invariants across proper families $\pi : M \to P$ over a locally path-connected
pseudometric base $P$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.TopologicalSpace.IsC0DensePathFamily`,
  `PaperLib.TopologicalSpace.exists_shrinking_pathConnected_nhds`,
  `PaperLib.TopologicalSpace.exists_brokenPath_chain`
- `PaperLib.TopologicalSpace.brokenPathInterval`, `PaperLib.TopologicalSpace.brokenPath`,
  `PaperLib.TopologicalSpace.continuous_brokenPath`,
  `PaperLib.TopologicalSpace.brokenPathTailPath`,
  `PaperLib.TopologicalSpace.isCompact_brokenPathPullback`,
  `PaperLib.TopologicalSpace.iInter_brokenPathPullback`,
  `PaperLib.TopologicalSpace.brokenPathPullbackZeroHomeomorph`
- `PaperLib.TopologicalSpace.collarPathConcat`, `PaperLib.TopologicalSpace.range_collarPathConcat`,
  `PaperLib.TopologicalSpace.collarPathConcat_dist_lt`,
  `PaperLib.TopologicalSpace.exists_collarPathConcat_dist_lt`,
  `PaperLib.TopologicalSpace.IsC0DensePathFamily.of_approx_subset`,
  `PaperLib.TopologicalSpace.IsC0DensePathFamily.of_open_approx_nearby`
- `PaperLib.TopologicalSpace.ladderBase`, `PaperLib.TopologicalSpace.ladderLeftRail`,
  `PaperLib.TopologicalSpace.ladderRightRail`, `PaperLib.TopologicalSpace.ladderRung`,
  `PaperLib.TopologicalSpace.ladderSet`, `PaperLib.TopologicalSpace.isCompact_ladderSet`,
  `PaperLib.TopologicalSpace.iInter_ladderSet`, `PaperLib.TopologicalSpace.exists_ladder_rungs`,
  `PaperLib.TopologicalSpace.ladderMap`, `PaperLib.TopologicalSpace.continuousOn_ladderMap`,
  `PaperLib.TopologicalSpace.isCompact_ladderPullback`,
  `PaperLib.TopologicalSpace.iInter_ladderPullback`,
  `PaperLib.TopologicalSpace.ladderBasePullbackHomeomorph`
-/

public section

open Filter Function Set Topology unitInterval

namespace PaperLib

namespace TopologicalSpace

/-! ### `C⁰`-dense path families and shrinking path-connected chains -/

section C0DensePaths

variable {P : Type*} [PseudoMetricSpace P]

/-- A family `Γ` of paths is `$C^0$-dense` over `PStar ⊆ P` if every continuous path between two
points of `PStar` can be uniformly approximated within any `ε > 0` by a path in `Γ`. -/
@[expose]
def IsC0DensePathFamily (PStar : Set P) (Γ : ∀ ⦃p q : P⦄, Set (Path p q)) : Prop :=
  ∀ ⦃p : P⦄, p ∈ PStar → ∀ ⦃q : P⦄, q ∈ PStar →
    ∀ (γ : Path p q) {ε : ℝ}, 0 < ε → ∃ γ' ∈ @Γ p q, ∀ t : I, dist (γ' t) (γ t) < ε

theorem isC0DensePathFamily_def (PStar : Set P) (Γ : ∀ ⦃p q : P⦄, Set (Path p q)) :
    IsC0DensePathFamily PStar Γ ↔ ∀ ⦃p : P⦄, p ∈ PStar → ∀ ⦃q : P⦄, q ∈ PStar →
      ∀ (γ : Path p q) {ε : ℝ}, 0 < ε → ∃ γ' ∈ @Γ p q, ∀ t : I, dist (γ' t) (γ t) < ε := Iff.rfl

theorem IsC0DensePathFamily.mono {PStar₁ PStar₂ : Set P} {Γ₁ Γ₂ : ∀ ⦃p q : P⦄, Set (Path p q)}
    (h : IsC0DensePathFamily PStar₂ Γ₁) (hP : PStar₁ ⊆ PStar₂)
    (hΓ : ∀ ⦃p q : P⦄, @Γ₁ p q ⊆ @Γ₂ p q) : IsC0DensePathFamily PStar₁ Γ₂ :=
  fun _ hp _ hq γ _ hε ↦ let ⟨γ', hγ', hd⟩ := h (hP hp) (hP hq) γ hε; ⟨γ', hΓ hγ', hd⟩

/-- Any path between points of `PStar` inside an open set `U` can be perturbed into `Γ` while
remaining inside `U`. -/
theorem IsC0DensePathFamily.exists_path_subset_isOpen {PStar : Set P}
    {Γ : ∀ ⦃p q : P⦄, Set (Path p q)} (hΓ : IsC0DensePathFamily PStar Γ) {p q : P}
    (hp : p ∈ PStar) (hq : q ∈ PStar) (γ : Path p q) {U : Set P} (hU : IsOpen U)
    (hγU : range γ ⊆ U) : ∃ γ' ∈ @Γ p q, range γ' ⊆ U := by
  obtain ⟨ε, hε, hthick⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open hU hγU
  obtain ⟨γ', hγ', hdist⟩ := hΓ hp hq γ hε
  exact ⟨γ', hγ', by
    rintro _ ⟨t, rfl⟩; exact hthick (Metric.mem_thickening_iff.mpr ⟨γ t, ⟨t, rfl⟩, hdist t⟩)⟩

/-- Every `p` in a locally path-connected pseudometric space admits an antitone sequence of open
path-connected neighborhoods `U k ⊆ Metric.ball p (1 / (k + 1 : ℝ))`. -/
theorem exists_shrinking_pathConnected_nhds [LocallyPathConnectedSpace P] (p : P) :
    ∃ U : ℕ → Set P, (∀ k, IsOpen (U k)) ∧ (∀ k, IsPathConnected (U k)) ∧ (∀ k, p ∈ U k) ∧
      (∀ k, U k ⊆ Metric.ball p (1 / (k + 1 : ℝ))) ∧ Antitone U := by
  classical
  have hstep (V : Set P) (hV : IsOpen V) (hpV : p ∈ V) (k : ℕ) :
      ∃ W : Set P, IsOpen W ∧ IsPathConnected W ∧ p ∈ W ∧
        W ⊆ V ∧ W ⊆ Metric.ball p (1 / (k + 1 : ℝ)) := by
    obtain ⟨W, ⟨hW_open, hpW, hW_pc⟩, hW_sub⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp
      (Filter.inter_mem (hV.mem_nhds hpV)
        (Metric.ball_mem_nhds p (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity)))
    exact ⟨W, hW_open, hW_pc, hpW, hW_sub.trans inter_subset_left, hW_sub.trans inter_subset_right⟩
  let step (V : Set P) (hV : IsOpen V) (hpV : p ∈ V) (k : ℕ) :=
    (⟨Classical.choose (hstep V hV hpV k), Classical.choose_spec (hstep V hV hpV k)⟩ :
      {W : Set P // IsOpen W ∧ IsPathConnected W ∧ p ∈ W ∧
        W ⊆ V ∧ W ⊆ Metric.ball p (1 / (k + 1 : ℝ))})
  let build : ∀ k : ℕ, {W : Set P // IsOpen W ∧ IsPathConnected W ∧ p ∈ W ∧
      W ⊆ Metric.ball p (1 / (k + 1 : ℝ))} :=
    Nat.rec (let s := step univ isOpen_univ (mem_univ p) 0
      ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.2⟩)
      (fun k prev ↦ let s := step prev.1 prev.2.1 prev.2.2.2.1 (k + 1)
        ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.2⟩)
  refine ⟨fun k ↦ (build k).1, fun k ↦ (build k).2.1, fun k ↦ (build k).2.2.1,
    fun k ↦ (build k).2.2.2.1, fun k ↦ (build k).2.2.2.2, antitone_nat_of_succ_le fun k ↦ ?_⟩
  exact (step (build k).1 (build k).2.1 (build k).2.2.2.1 (k + 1)).2.2.2.2.1

/-- Given dense `PStar ⊆ P` and a `$C^0$-dense` path family `Γ`, every `p : P` is the limit of a
broken-path chain `(pSeq, γSeq)` in shrinking path-connected neighborhoods `U k`. -/
theorem exists_brokenPath_chain [LocallyPathConnectedSpace P] {PStar : Set P}
    {Γ : ∀ ⦃p q : P⦄, Set (Path p q)} (hDense : Dense PStar) (hΓ : IsC0DensePathFamily PStar Γ)
    (p : P) :
    ∃ (U : ℕ → Set P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))),
      (∀ k, IsOpen (U k)) ∧ (∀ k, IsPathConnected (U k)) ∧ (∀ k, p ∈ U k) ∧
      (∀ k, U k ⊆ Metric.ball p (1 / (k + 1 : ℝ))) ∧ Antitone U ∧
      (∀ k, pSeq k ∈ U k ∩ PStar) ∧ (∀ k, γSeq k ∈ @Γ (pSeq k) (pSeq (k + 1))) ∧
      (∀ k, range (γSeq k) ⊆ U k) ∧ Tendsto pSeq atTop (𝓝 p) := by
  obtain ⟨U, hU_open, hU_pc, hU_mem, hU_ball, hU_anti⟩ := exists_shrinking_pathConnected_nhds p
  have hp_ex : ∀ k, ∃ q, q ∈ U k ∩ PStar :=
    fun k ↦ hDense.inter_open_nonempty (U k) (hU_open k) ⟨p, hU_mem k⟩
  let pSeq : ℕ → P := fun k ↦ Classical.choose (hp_ex k)
  have hpSeq : ∀ k, pSeq k ∈ U k ∩ PStar := fun k ↦ Classical.choose_spec (hp_ex k)
  have hγ_ex : ∀ k, ∃ γ ∈ @Γ (pSeq k) (pSeq (k + 1)), range γ ⊆ U k := fun k ↦ by
    obtain ⟨γ₀, hγ₀⟩ := (hU_pc k).joinedIn (pSeq k) (hpSeq k).1
      (pSeq (k + 1)) (hU_anti (Nat.le_succ k) (hpSeq (k + 1)).1)
    exact hΓ.exists_path_subset_isOpen (hpSeq k).2 (hpSeq (k + 1)).2 γ₀ (hU_open k)
      (by rintro _ ⟨t, rfl⟩; exact hγ₀ t)
  refine ⟨U, pSeq, fun k ↦ Classical.choose (hγ_ex k), hU_open, hU_pc, hU_mem, hU_ball, hU_anti,
    hpSeq, fun k ↦ (Classical.choose_spec (hγ_ex k)).1,
    fun k ↦ (Classical.choose_spec (hγ_ex k)).2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun k hk ↦ (Metric.mem_ball.mp (hU_ball k (hpSeq k).1)).trans_le
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)) |>.trans hN⟩

end C0DensePaths

/-! ### Broken-path intervals and continuous broken paths -/

section BrokenPathIntervals

/-- The `m`-th broken-path parameter interval `K_m = [0, 1 / (m + 1)] ⊆ ℝ`. -/
@[expose]
noncomputable def brokenPathInterval (m : ℕ) : Set ℝ := Icc (0 : ℝ) (1 / (m + 1 : ℝ))

theorem brokenPathInterval_def (m : ℕ) : brokenPathInterval m = Icc (0 : ℝ) (1 / (m + 1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_brokenPathInterval_iff {m : ℕ} {t : ℝ} :
    t ∈ brokenPathInterval m ↔ 0 ≤ t ∧ t ≤ 1 / (m + 1 : ℝ) := Iff.rfl

theorem isClosed_brokenPathInterval (m : ℕ) : IsClosed (brokenPathInterval m) := isClosed_Icc

theorem isCompact_brokenPathInterval (m : ℕ) : IsCompact (brokenPathInterval m) := isCompact_Icc

theorem zero_mem_brokenPathInterval (m : ℕ) : (0 : ℝ) ∈ brokenPathInterval m :=
  ⟨le_rfl, by positivity⟩

theorem inv_succ_mem_brokenPathInterval (m : ℕ) : (1 / (m + 1 : ℝ)) ∈ brokenPathInterval m :=
  ⟨by positivity, le_rfl⟩

theorem inv_succ_mem_brokenPathInterval_of_le {m k : ℕ} (h : m ≤ k) :
    (1 / (k + 1 : ℝ)) ∈ brokenPathInterval m :=
  ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)⟩

theorem brokenPathInterval_antitone : Antitone brokenPathInterval :=
  fun _ _ hmn _ ht ↦ ⟨ht.1, ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hmn))⟩

/-- The intersection of all broken-path intervals `[0, 1 / (m + 1)]` is `{0}`. -/
theorem iInter_brokenPathInterval : (⋂ m, brokenPathInterval m) = {(0 : ℝ)} := by
  ext t; simp only [mem_iInter, mem_brokenPathInterval_iff, mem_singleton_iff]
  exact ⟨fun ht ↦ le_antisymm
    (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun m ↦ (ht m).2) (ht 0).1,
    by rintro rfl m; exact ⟨le_rfl, by positivity⟩⟩

end BrokenPathIntervals

section BrokenPathMap

variable {P : Type*} [TopologicalSpace P]

/-- The broken path concatenating `γSeq k : Path (pSeq k) (pSeq (k + 1))` on
`[1 / (k + 2), 1 / (k + 1)]`, constantly `p` on `(-∞, 0]` and `pSeq 0` on `[1, ∞)`. -/
@[expose]
noncomputable def brokenPath (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (t : ℝ) : P :=
  if t ≤ 0 then p else if 1 ≤ t then pSeq 0
  else let k : ℕ := ⌊1 / t⌋₊ - 1; (γSeq k).extend (1 / t - (k + 1 : ℝ))

theorem brokenPath_def (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))) (t : ℝ) :
    brokenPath p pSeq γSeq t = if t ≤ 0 then p else if 1 ≤ t then pSeq 0
      else let k : ℕ := ⌊1 / t⌋₊ - 1; (γSeq k).extend (1 / t - (k + 1 : ℝ)) := rfl

theorem brokenPath_of_le_zero (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    {t : ℝ} (ht : t ≤ 0) : brokenPath p pSeq γSeq t = p := by
  rw [brokenPath_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

@[simp, grind =]
theorem brokenPath_zero (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))) :
    brokenPath p pSeq γSeq 0 = p := brokenPath_of_le_zero p pSeq γSeq le_rfl

theorem brokenPath_of_one_le (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    {t : ℝ} (ht : 1 ≤ t) : brokenPath p pSeq γSeq t = pSeq 0 := by
  rw [brokenPath_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem floor_inv_eq_of_Ioc {k : ℕ} {t : ℝ}
    (ht1 : 1 / (k + 2 : ℝ) < t) (ht2 : t ≤ 1 / (k + 1 : ℝ)) : ⌊1 / t⌋₊ = k + 1 := by
  have ht_pos : 0 < t := lt_trans (by positivity) ht1
  have hlow : (k + 1 : ℝ) ≤ 1 / t := by
    rw [le_div_iff₀ ht_pos]
    have hm := mul_le_mul_of_nonneg_left ht2 (show (0 : ℝ) ≤ k + 1 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at hm
  have hhigh : 1 / t < (k + 1 : ℕ) + 1 := by
    push_cast; rw [div_lt_iff₀ ht_pos]
    have hm := mul_lt_mul_of_pos_left ht1 (show (0 : ℝ) < k + 2 by positivity)
    rw [mul_one_div_cancel (by positivity)] at hm; linarith
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by exact_mod_cast hlow, hhigh⟩

private theorem brokenPath_branch_eval (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    {t : ℝ} {k m : ℕ} (hkm : m = k) :
    (γSeq m).extend (1 / t - (m + 1 : ℝ)) = (γSeq k).extend (1 / t - (k + 1 : ℝ)) := hkm ▸ rfl

/-- On `[1 / (k + 2), 1 / (k + 1)]`, `brokenPath` equals `(γSeq k).extend (1 / t - (k + 1))`. -/
theorem brokenPath_eq_extend_on_Icc (p : P) (pSeq : ℕ → P)
    (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))) (k : ℕ) {t : ℝ}
    (ht1 : 1 / (k + 2 : ℝ) ≤ t) (ht2 : t ≤ 1 / (k + 1 : ℝ)) :
    brokenPath p pSeq γSeq t = (γSeq k).extend (1 / t - (k + 1 : ℝ)) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht1
  by_cases h1 : 1 ≤ t
  · have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (2 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.pos_of_ne_zero hne)
      linarith [lt_of_le_of_lt ht2 (by rw [div_lt_one (by positivity)]; linarith)]
    subst hk0; rcases le_antisymm (by simpa using ht2) h1
    rw [brokenPath_of_one_le p pSeq γSeq le_rfl]; simp
  · rw [brokenPath_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_pos),
      ite_eq_right_iff.mpr fun h ↦ absurd h h1]; dsimp only
    rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · have hinv : (1 : ℝ) / (1 / (k + 2 : ℝ)) = ((k + 2 : ℕ) : ℝ) := by
        rw [one_div_one_div]; push_cast; ring
      have hidx : ⌊1 / (1 / (k + 2 : ℝ))⌋₊ - 1 = k + 1 := by rw [hinv, Nat.floor_natCast]; omega
      rw [brokenPath_branch_eval pSeq γSeq hidx,
        show (1 : ℝ) / (1 / (k + 2 : ℝ)) - (((k + 1 : ℕ) : ℝ) + 1) = 0 from by
          rw [hinv]; push_cast; ring,
        show (1 : ℝ) / (1 / (k + 2 : ℝ)) - (k + 1 : ℝ) = 1 from by rw [hinv]; push_cast; ring,
        Path.extend_zero, Path.extend_one]
    · exact brokenPath_branch_eval pSeq γSeq (by have := floor_inv_eq_of_Ioc ht1_lt ht2; omega)

@[grind =]
theorem brokenPath_inv_succ (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (k : ℕ) : brokenPath p pSeq γSeq (1 / (k + 1 : ℝ)) = pSeq k := by
  rw [brokenPath_eq_extend_on_Icc p pSeq γSeq k
    (one_div_le_one_div_of_le (by positivity) (by linarith)) le_rfl,
    show (1 : ℝ) / (1 / (k + 1 : ℝ)) - ((k : ℝ) + 1) = 0 from by rw [one_div_one_div]; ring,
    Path.extend_zero]

@[simp]
theorem brokenPath_inv_succ_inv (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (k : ℕ) : brokenPath p pSeq γSeq ((k : ℝ) + 1)⁻¹ = pSeq k := by
  simpa [one_div] using brokenPath_inv_succ p pSeq γSeq k

end BrokenPathMap

section BrokenPathContinuity

variable {P : Type*} [PseudoMetricSpace P]

/-- Tail bound for `brokenPath` on `(0, 1 / (N + 1)]`. -/
theorem brokenPath_dist_lt_of_pos_le {p : P} {pSeq : ℕ → P}
    {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ))) {N : ℕ} {t : ℝ}
    (ht0 : 0 < t) (htN : t ≤ 1 / (N + 1 : ℝ)) :
    dist (brokenPath p pSeq γSeq t) p < 1 / (N + 1 : ℝ) := by
  by_cases h1 : 1 ≤ t
  · have hN0 : N = 0 := by
      by_contra hne
      have h2 : (2 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.pos_of_ne_zero hne)
      linarith [lt_of_le_of_lt htN (by rw [div_lt_one (by positivity)]; linarith)]
    subst hN0; rw [brokenPath_of_one_le p pSeq γSeq h1]
    simpa using Metric.mem_ball.mp (hball 0 ⟨0, (γSeq 0).source⟩)
  · rw [brokenPath_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0),
      ite_eq_right_iff.mpr fun h ↦ absurd h h1]; dsimp only
    have hinv_ge : (N + 1 : ℝ) ≤ 1 / t := by
      rw [le_div_iff₀ ht0]
      have hm := mul_le_mul_of_nonneg_left htN (show (0 : ℝ) ≤ N + 1 by positivity)
      rwa [mul_one_div_cancel (by positivity)] at hm
    have hNk : N ≤ ⌊1 / t⌋₊ - 1 := by have := Nat.le_floor (by exact_mod_cast hinv_ge); omega
    set k : ℕ := ⌊1 / t⌋₊ - 1
    exact (Metric.mem_ball.mp (hball k ((γSeq k).extend_range ▸ mem_range_self _))).trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNk))

private theorem continuousAt_brokenPath_inv_succ {p : P} {pSeq : ℕ → P}
    {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))} (j : ℕ) :
    ContinuousAt (brokenPath p pSeq γSeq) (1 / ((j + 1 : ℕ) + 1 : ℝ)) := by
  have ht₀ : (1 : ℝ) / ((j + 1 : ℕ) + 1 : ℝ) = 1 / (j + 2 : ℝ) := by push_cast; ring
  rw [ht₀]
  have hj2 : (0 : ℝ) < j + 2 := by positivity
  have hne : (1 / (j + 2 : ℝ)) ≠ 0 := one_div_ne_zero hj2.ne'
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · exact (((γSeq (j + 1)).continuous_extend.continuousAt).comp
      ((continuousAt_const.div continuousAt_id hne).sub
        continuousAt_const)).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioc_mem_nhdsLE
        (one_div_lt_one_div_of_lt hj2 (by push_cast; linarith))) fun s hs ↦
        brokenPath_eq_extend_on_Icc p pSeq γSeq (j + 1) hs.1.le (ht₀.symm ▸ hs.2))
      (ht₀ ▸ brokenPath_eq_extend_on_Icc p pSeq γSeq (j + 1)
        (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) le_rfl)
  · exact (((γSeq j).continuous_extend.continuousAt).comp
      ((continuousAt_const.div continuousAt_id hne).sub
        continuousAt_const)).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ico_mem_nhdsGE
        (one_div_lt_one_div_of_lt (by positivity) (by linarith))) fun s hs ↦
        brokenPath_eq_extend_on_Icc p pSeq γSeq j hs.1 hs.2.le)
      (brokenPath_eq_extend_on_Icc p pSeq γSeq j le_rfl
        (one_div_le_one_div_of_le (by positivity) (by linarith)))

/-- If every `γSeq k` has image in `Metric.ball p (1 / (k + 1 : ℝ))`, then `brokenPath` is
continuous on `ℝ`. -/
theorem continuous_brokenPath {p : P} {pSeq : ℕ → P}
    {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ))) :
    Continuous (brokenPath p pSeq γSeq) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht_neg)
      fun s hs ↦ (brokenPath_of_le_zero p pSeq γSeq hs.le).symm)
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun s hs ↦ ?_⟩
    rw [brokenPath_zero]
    by_cases hs0 : s ≤ 0
    · rw [brokenPath_of_le_zero p pSeq γSeq hs0, dist_self]; exact hε
    · have hs_pos : 0 < s := not_le.mp hs0
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs
      exact (brokenPath_dist_lt_of_pos_le hball hs_pos hs.le).trans hN
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have hfl_ge1 : 1 ≤ ⌊1 / t⌋₊ :=
        Nat.le_floor (by exact_mod_cast ((one_lt_div ht_pos).mpr ht_lt1).le)
      set k : ℕ := ⌊1 / t⌋₊ - 1
      have hfl_eq : ⌊1 / t⌋₊ = k + 1 := by omega
      have ht_le : t ≤ 1 / (k + 1 : ℝ) := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ 1 / t := hfl_eq ▸ Nat.floor_le (by positivity)
        rw [le_div_iff₀ (by positivity)]
        have hm := mul_le_mul_of_nonneg_right h1 ht_pos.le
        rw [one_div_mul_cancel ht_pos.ne'] at hm; simpa [mul_comm] using hm
      have ht_gt : 1 / (k + 2 : ℝ) < t := by
        have h2 : 1 / t < ((k + 1 : ℕ) : ℝ) + 1 := hfl_eq ▸ Nat.lt_floor_add_one (1 / t)
        rw [div_lt_iff₀ (by positivity)]
        have hm := mul_lt_mul_of_pos_right h2 ht_pos
        rw [one_div_mul_cancel ht_pos.ne'] at hm; push_cast at hm; linarith
      rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
      · have hk_pos : 0 < k := by
          by_contra hk0; have hk0' : k = 0 := by omega
          rw [hk0'] at ht_eq; norm_num [ht_eq] at ht_lt1
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [ht_eq, hj]; exact continuousAt_brokenPath_inv_succ j
      · exact (((γSeq k).continuous_extend.continuousAt).comp
          ((continuousAt_const.div continuousAt_id ht_pos.ne').sub continuousAt_const)).congr
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht_gt, ht_lt⟩)
            fun s hs ↦ (brokenPath_eq_extend_on_Icc p pSeq γSeq k hs.1.le hs.2.le).symm)
    · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · exact (((γSeq 0).continuous_extend.continuousAt).comp
          ((continuousAt_const.div continuousAt_id one_ne_zero).sub
            continuousAt_const)).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioc_mem_nhdsLE (by norm_num)) fun s hs ↦
            brokenPath_eq_extend_on_Icc p pSeq γSeq 0 hs.1.le (by simpa using hs.2))
          (brokenPath_eq_extend_on_Icc p pSeq γSeq 0 (by norm_num) (by norm_num))
      · exact (continuousAt_const (y := pSeq 0)).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
            brokenPath_of_one_le p pSeq γSeq hs)
          (brokenPath_of_one_le p pSeq γSeq le_rfl)
    · exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht_gt1)
        fun s hs ↦ (brokenPath_of_one_le p pSeq γSeq hs.le).symm)

/-- Tail path from `pSeq k` to `p` traversing `brokenPath` from `1 / (k + 1)` down to `0`. -/
@[expose]
noncomputable def brokenPathTailPath {p : P} {pSeq : ℕ → P}
    {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ))) (k : ℕ) :
    Path (pSeq k) p where
  toFun t := brokenPath p pSeq γSeq ((1 - (t : ℝ)) / (k + 1 : ℝ))
  continuous_toFun := (continuous_brokenPath hball).comp
    ((continuous_const.sub continuous_subtype_val).div_const _)
  source' := by simp
  target' := by simp

@[simp, grind =]
theorem brokenPathTailPath_apply {p : P} {pSeq : ℕ → P}
    {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ))) (k : ℕ) (t : I) :
    brokenPathTailPath hball k t = brokenPath p pSeq γSeq ((1 - (t : ℝ)) / (k + 1 : ℝ)) := rfl

theorem brokenPathTailPath_dist_lt {p : P} {pSeq : ℕ → P}
    {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ))) (k : ℕ) (t : I) :
    dist (brokenPathTailPath hball k t) p < 1 / (k + 1 : ℝ) := by
  rw [brokenPathTailPath_apply]
  by_cases ht1 : (t : ℝ) = 1
  · rw [ht1, sub_self, zero_div, brokenPath_zero, dist_self]; positivity
  · exact brokenPath_dist_lt_of_pos_le hball
      (div_pos (by linarith [lt_of_le_of_ne t.2.2 ht1]) (by positivity))
      (div_le_div_of_nonneg_right (by linarith [t.2.1]) (by positivity))

/-- Compactness of `setPullback π (brokenPathInterval m) (brokenPath p pSeq γSeq)`. -/
theorem isCompact_brokenPathPullback {M : Type*} [TopologicalSpace M] [T2Space P]
    {π : M → P} (hπ : IsProperMap π) {p : P} {pSeq : ℕ → P}
    {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ))) (m : ℕ) :
    IsCompact (setPullback π (brokenPathInterval m) (brokenPath p pSeq γSeq)) :=
  isCompact_setPullback (isCompact_brokenPathInterval m)
    (continuous_brokenPath hball).continuousOn hπ

/-- Intersection of the nested broken-path pullbacks equals the singleton pullback at `0`. -/
theorem iInter_brokenPathPullback {M : Type*} (π : M → P) (p : P) (pSeq : ℕ → P)
    (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))) :
    (⋂ m, setPullback π (brokenPathInterval m) (brokenPath p pSeq γSeq)) =
      setPullback π {(0 : ℝ)} (brokenPath p pSeq γSeq) :=
  iInter_setPullback iInter_brokenPathInterval

/-- Homeomorphism identifying `setPullback π {0} (brokenPath p pSeq γSeq)` with `π ⁻¹' {p}`. -/
@[expose]
noncomputable def brokenPathPullbackZeroHomeomorph {M : Type*} [TopologicalSpace M]
    (π : M → P) (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))) :
    setPullback π {(0 : ℝ)} (brokenPath p pSeq γSeq) ≃ₜ π ⁻¹' {p} :=
  (setPullbackSingletonHomeomorph π (brokenPath p pSeq γSeq) 0).trans
    (Homeomorph.setCongr (by rw [brokenPath_zero]))

@[simp, grind =]
theorem coe_brokenPathPullbackZeroHomeomorph_apply {M : Type*} [TopologicalSpace M]
    (π : M → P) (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (z : setPullback π {(0 : ℝ)} (brokenPath p pSeq γSeq)) :
    (brokenPathPullbackZeroHomeomorph π p pSeq γSeq z : M) = z.1.2 := rfl

@[simp, grind =]
theorem coe_brokenPathPullbackZeroHomeomorph_symm_apply {M : Type*} [TopologicalSpace M]
    (π : M → P) (p : P) (pSeq : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (y : π ⁻¹' {p}) :
    ((brokenPathPullbackZeroHomeomorph π p pSeq γSeq).symm y : ℝ × M) = (0, y.1) := rfl

end BrokenPathContinuity

/-! ### Collar three-path concatenation and open-dense transfer -/

section CollarConcat

variable {P : Type*} [TopologicalSpace P]

/-- Three-segment collar concatenation of `α : Path x p`, `γ : Path p q`, and `β : Path q y`
on `[0, δ]`, `[δ, 1 - δ]`, and `[1 - δ, 1]`. -/
@[expose]
noncomputable def collarPathConcat {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {x p q y : P} (α : Path x p) (γ : Path p q) (β : Path q y) : Path x y where
  toFun t :=
    if (t : ℝ) ≤ δ then α.extend ((t : ℝ) / δ)
    else if (t : ℝ) ≤ 1 - δ then γ.extend (((t : ℝ) - δ) / (1 - 2 * δ))
    else β.extend (((t : ℝ) - (1 - δ)) / δ)
  continuous_toFun := by
    have h1 : Continuous (fun t : I ↦ α.extend ((t : ℝ) / δ)) :=
      α.continuous_extend.comp (continuous_subtype_val.div_const δ)
    have h2 : Continuous (fun t : I ↦ γ.extend (((t : ℝ) - δ) / (1 - 2 * δ))) :=
      γ.continuous_extend.comp ((continuous_subtype_val.sub continuous_const).div_const _)
    have h3 : Continuous (fun t : I ↦ β.extend (((t : ℝ) - (1 - δ)) / δ)) :=
      β.continuous_extend.comp ((continuous_subtype_val.sub continuous_const).div_const _)
    refine h1.if_le (h2.if_le h3 continuous_subtype_val continuous_const fun t ht ↦ ?_)
      continuous_subtype_val continuous_const fun t ht ↦ ?_
    · have hpos : 0 < 1 - 2 * δ := by linarith
      rw [ht, div_eq_one_iff_eq hpos.ne' |>.mpr (by ring), sub_self, zero_div,
        Path.extend_one, Path.extend_zero]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (t : ℝ) ≤ 1 - δ) h, ht,
        div_self hδ0.ne', sub_self, zero_div, Path.extend_one, Path.extend_zero]
  source' := by
    simp only [Set.Icc.coe_zero, ite_eq_left_iff.mpr fun h ↦ absurd hδ0.le h, zero_div,
      Path.extend_zero]
  target' := by
    simp only [Set.Icc.coe_one]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      show (1 - (1 - δ)) / δ = 1 from by rw [show 1 - (1 - δ) = δ by ring, div_self hδ0.ne'],
      Path.extend_one]

theorem collarPathConcat_apply {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {x p q y : P} (α : Path x p) (γ : Path p q) (β : Path q y) (t : I) :
    collarPathConcat hδ0 hδ1 α γ β t =
      if (t : ℝ) ≤ δ then α.extend ((t : ℝ) / δ)
      else if (t : ℝ) ≤ 1 - δ then γ.extend (((t : ℝ) - δ) / (1 - 2 * δ))
      else β.extend (((t : ℝ) - (1 - δ)) / δ) := rfl

/-- The range of `collarPathConcat hδ0 hδ1 α γ β` is `range α ∪ range γ ∪ range β`. -/
theorem range_collarPathConcat {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {x p q y : P} (α : Path x p) (γ : Path p q) (β : Path q y) :
    range (collarPathConcat hδ0 hδ1 α γ β) = range α ∪ range γ ∪ range β := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; rw [collarPathConcat_apply]; split_ifs
    · exact Or.inl (Or.inl (α.extend_range ▸ mem_range_self _))
    · exact Or.inl (Or.inr (γ.extend_range ▸ mem_range_self _))
    · exact Or.inr (β.extend_range ▸ mem_range_self _)
  · rintro ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
    · refine ⟨⟨(u : ℝ) * δ, mul_nonneg u.2.1 hδ0.le, by nlinarith [u.2.2]⟩, ?_⟩
      rw [collarPathConcat_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by nlinarith [u.2.2]) h,
        mul_div_cancel_right₀ _ hδ0.ne', Path.extend_apply α u.2]
    · have hpos : 0 < 1 - 2 * δ := by linarith
      by_cases hu0 : (u : ℝ) = 0
      · have hu_eq : u = 0 := Subtype.ext hu0
        refine ⟨⟨δ, hδ0.le, by linarith⟩, ?_⟩
        rw [collarPathConcat_apply, ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : δ ≤ δ) h,
          div_self hδ0.ne', Path.extend_one, hu_eq, γ.source]
      · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
        let s : ℝ := δ + (u : ℝ) * (1 - 2 * δ)
        refine ⟨⟨s, by dsimp [s]; nlinarith [u.2.1], by dsimp [s]; nlinarith [u.2.2]⟩, ?_⟩
        rw [collarPathConcat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [s]; nlinarith),
          ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [s]; nlinarith [u.2.2] : s ≤ 1 - δ) h,
          show (s - δ) / (1 - 2 * δ) = (u : ℝ) from by
            dsimp [s]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne'],
          Path.extend_apply γ u.2]
    · by_cases hu0 : (u : ℝ) = 0
      · have hu_eq : u = 0 := Subtype.ext hu0
        have hpos : 0 < 1 - 2 * δ := by linarith
        refine ⟨⟨1 - δ, by linarith, by linarith⟩, ?_⟩
        rw [collarPathConcat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : 1 - δ ≤ 1 - δ) h,
          div_eq_one_iff_eq hpos.ne' |>.mpr (by ring), Path.extend_one, hu_eq, β.source]
      · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
        let s : ℝ := (1 - δ) + (u : ℝ) * δ
        refine ⟨⟨s, by dsimp [s]; nlinarith [u.2.1], by dsimp [s]; nlinarith [u.2.2]⟩, ?_⟩
        rw [collarPathConcat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [s]; nlinarith),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [s]; nlinarith),
          show (s - (1 - δ)) / δ = (u : ℝ) from by
            dsimp [s]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hδ0.ne'],
          Path.extend_apply β u.2]

end CollarConcat

section CollarMetric

variable {P : Type*} [PseudoMetricSpace P]

/-- Quantitative uniform `$C^0$` distance bound for `collarPathConcat`. -/
theorem collarPathConcat_dist_lt {δ ε : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {x p q y : P} {α : Path x p} {γ : Path p q} {β : Path q y}
    (hα : ∀ u : I, dist (α u) p < ε / 2) (hβ : ∀ u : I, dist (β u) q < ε / 2)
    (hγ : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ 2 * δ → dist (γ s) (γ t) < ε / 2) (t : I) :
    dist (collarPathConcat hδ0 (by linarith) α γ β t) (γ t) < ε := by
  have hε2 : 0 < ε / 2 := lt_of_le_of_lt dist_nonneg (hα 0)
  rw [collarPathConcat_apply]; split_ifs with h1 h2
  · have hmem : (t : ℝ) / δ ∈ I := ⟨div_nonneg t.2.1 hδ0.le, (div_le_one hδ0).mpr h1⟩
    rw [Path.extend_apply α hmem]
    have h0 := hγ 0 t (by
      simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.2.1]; linarith)
    rw [γ.source] at h0
    exact (dist_triangle _ p _).trans_lt (by linarith [hα ⟨(t : ℝ) / δ, hmem⟩])
  · have hpos : 0 < 1 - 2 * δ := by linarith
    have hmem : ((t : ℝ) - δ) / (1 - 2 * δ) ∈ I :=
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    rw [Path.extend_apply γ hmem]
    have hdiff : |(((t : ℝ) - δ) / (1 - 2 * δ)) - (t : ℝ)| ≤ 2 * δ := by
      rw [show ((t : ℝ) - δ) / (1 - 2 * δ) - (t : ℝ) = δ * (2 * (t : ℝ) - 1) / (1 - 2 * δ) from by
        rw [div_sub' hpos.ne']; congr 1; ring,
        abs_div, abs_mul, abs_of_pos hδ0, abs_of_pos hpos, div_le_iff₀ hpos]
      have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      nlinarith
    exact (hγ ⟨((t : ℝ) - δ) / (1 - 2 * δ), hmem⟩ t hdiff).trans (by linarith)
  · have hmem : ((t : ℝ) - (1 - δ)) / δ ∈ I :=
      ⟨div_nonneg (by linarith) hδ0.le, (div_le_one hδ0).mpr (by linarith [t.2.2])⟩
    rw [Path.extend_apply β hmem]
    have h1' := hγ 1 t (by
      simp only [Set.Icc.coe_one, abs_of_nonneg (sub_nonneg.mpr t.2.2)]; linarith)
    rw [γ.target] at h1'
    exact (dist_triangle _ q _).trans_lt (by linarith [hβ ⟨((t : ℝ) - (1 - δ)) / δ, hmem⟩])

/-- Automatic collar existence keeping `collarPathConcat` strictly within `ε` of `γ`. -/
theorem exists_collarPathConcat_dist_lt {ε : ℝ} {x p q y : P}
    (α : Path x p) (γ : Path p q) (β : Path q y)
    (hα : ∀ u : I, dist (α u) p < ε / 2) (hβ : ∀ u : I, dist (β u) q < ε / 2) :
    ∃ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2),
      ∀ t : I, dist (collarPathConcat hδ0 hδ1 α γ β t) (γ t) < ε := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (ε / 2)
    (lt_of_le_of_lt dist_nonneg (hα 0))
  let δ : ℝ := min (1 / 4) (η / 3)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  refine ⟨δ, hδ0, lt_of_le_of_lt hδ4 (by norm_num),
    fun t ↦ collarPathConcat_dist_lt hδ0 hδ4 hα hβ (fun s u hsu ↦ ?_) t⟩
  apply huc; rw [Subtype.dist_eq, Real.dist_eq]
  exact hsu.trans_lt (by have : δ ≤ η / 3 := min_le_right _ _; linarith)

/-- Transfer of `$C^0$-density` from paths inside `P₀ ⊆ P` via fixed-endpoint approximation. -/
theorem IsC0DensePathFamily.of_approx_subset {P₀ PStar : Set P}
    {Γ : ∀ ⦃p q : P⦄, Set (Path p q)}
    (hΓ₀ : ∀ ⦃p q : P⦄, p ∈ PStar → q ∈ PStar → ∀ (γ : Path p q), range γ ⊆ P₀ →
      ∀ {ε : ℝ}, 0 < ε → ∃ γ' ∈ @Γ p q, ∀ t : I, dist (γ' t) (γ t) < ε)
    (hApprox : ∀ ⦃p q : P⦄, p ∈ PStar → q ∈ PStar → ∀ (γ : Path p q) {ε : ℝ}, 0 < ε →
      ∃ γ₁ : Path p q, range γ₁ ⊆ P₀ ∧ ∀ t : I, dist (γ₁ t) (γ t) < ε) :
    IsC0DensePathFamily PStar Γ := by
  intro p hp q hq γ ε hε
  obtain ⟨γ₁, hγ₁_sub, hγ₁_dist⟩ := hApprox hp hq γ (half_pos hε)
  obtain ⟨γ', hγ', hγ'_dist⟩ := hΓ₀ hp hq γ₁ hγ₁_sub (half_pos hε)
  exact ⟨γ', hγ', fun t ↦
    (dist_triangle _ (γ₁ t) _).trans_lt (by linarith [hγ'_dist t, hγ₁_dist t])⟩

/-- Open-subspace `$C^0$-dense` path-family transfer using collar concatenation. -/
theorem IsC0DensePathFamily.of_open_approx_nearby [LocallyPathConnectedSpace P] {P₀ PStar : Set P}
    {Γ : ∀ ⦃p q : P⦄, Set (Path p q)} (hP₀ : IsOpen P₀) (hSub : PStar ⊆ P₀)
    (hΓ₀ : ∀ ⦃p q : P⦄, p ∈ PStar → q ∈ PStar → ∀ (γ : Path p q), range γ ⊆ P₀ →
      ∀ {ε : ℝ}, 0 < ε → ∃ γ' ∈ @Γ p q, ∀ t : I, dist (γ' t) (γ t) < ε)
    (hApprox : ∀ ⦃p q : P⦄, p ∈ PStar → q ∈ PStar → ∀ (γ : Path p q) {ε : ℝ}, 0 < ε →
      ∃ (p₁ q₁ : P) (γ₁ : Path p₁ q₁), range γ₁ ⊆ P₀ ∧ ∀ t : I, dist (γ₁ t) (γ t) < ε) :
    IsC0DensePathFamily PStar Γ := by
  refine IsC0DensePathFamily.of_approx_subset hΓ₀ fun p q hp hq γ ε hε ↦ ?_
  have hε8 : 0 < ε / 8 := by linarith
  obtain ⟨Up, ⟨hUp_open, hpUp, hUp_pc⟩, hUp_sub⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp
    (Filter.inter_mem (hP₀.mem_nhds (hSub hp)) (Metric.ball_mem_nhds p hε8))
  obtain ⟨Uq, ⟨hUq_open, hqUq, hUq_pc⟩, hUq_sub⟩ := (isOpen_isPathConnected_basis q).mem_iff.mp
    (Filter.inter_mem (hP₀.mem_nhds (hSub hq)) (Metric.ball_mem_nhds q hε8))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hUp_open p hpUp
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hUq_open q hqUq
  obtain ⟨p₁, q₁, γ₁, hγ₁_sub, hγ₁_dist⟩ := hApprox hp hq γ (lt_min (lt_min hr₁ hr₂) hε8)
  have hp₁_mem : p₁ ∈ Up := hr₁_sub (by
    rw [Metric.mem_ball]; have h0 := hγ₁_dist 0; rw [γ₁.source, γ.source] at h0
    exact h0.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hq₁_mem : q₁ ∈ Uq := hr₂_sub (by
    rw [Metric.mem_ball]; have h1 := hγ₁_dist 1; rw [γ₁.target, γ.target] at h1
    exact h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨α, hα_in⟩ := hUp_pc.joinedIn p hpUp p₁ hp₁_mem
  obtain ⟨β, hβ_in⟩ := hUq_pc.joinedIn q₁ hq₁_mem q hqUq
  obtain ⟨δ, hδ0, hδ1, hconcat_dist⟩ := exists_collarPathConcat_dist_lt α γ₁ β
    (ε := ε / 2) (fun u ↦ by
      have h0 := hγ₁_dist 0; rw [γ₁.source, γ.source, ← dist_comm] at h0
      linarith [Metric.mem_ball.mp (hUp_sub (hα_in u)).2, h0.trans_le (min_le_right _ _),
        dist_triangle (α u) p p₁])
    (fun u ↦ by
      have h1' := hγ₁_dist 1; rw [γ₁.target, γ.target, ← dist_comm] at h1'
      linarith [Metric.mem_ball.mp (hUq_sub (hβ_in u)).2, h1'.trans_le (min_le_right _ _),
        dist_triangle (β u) q q₁])
  refine ⟨collarPathConcat hδ0 hδ1 α γ₁ β, ?_, fun t ↦ ?_⟩
  · rw [range_collarPathConcat]; refine union_subset (union_subset ?_ hγ₁_sub) ?_
    · rintro _ ⟨u, rfl⟩; exact (hUp_sub (hα_in u)).1
    · rintro _ ⟨u, rfl⟩; exact (hUq_sub (hβ_in u)).1
  · exact (dist_triangle _ (γ₁ t) _).trans_lt
      (by linarith [hconcat_dist t, (hγ₁_dist t).trans_le (min_le_right _ _)])

end CollarMetric

/-! ### Compact ladder sets `L_m ⊂ ℝ × ℝ` and continuous ladder maps -/

section LadderSets

/-- Base segment `[0, 1] × {0}` of the ladder in `ℝ × ℝ`. -/
@[expose]
def ladderBase : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}

/-- Left rail `{0} × [0, 1 / (m + 1)]` of the `m`-th ladder in `ℝ × ℝ`. -/
@[expose]
noncomputable def ladderLeftRail (m : ℕ) : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ brokenPathInterval m

/-- Right rail `{1} × [0, 1 / (m + 1)]` of the `m`-th ladder in `ℝ × ℝ`. -/
@[expose]
noncomputable def ladderRightRail (m : ℕ) : Set (ℝ × ℝ) := {(1 : ℝ)} ×ˢ brokenPathInterval m

/-- `k`-th rung `[0, 1] × {1 / (k + 1)}` of the ladder in `ℝ × ℝ`. -/
@[expose]
noncomputable def ladderRung (k : ℕ) : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(1 / (k + 1 : ℝ))}

/-- The `m`-th compact ladder `L_m ⊆ ℝ × ℝ`. -/
@[expose]
noncomputable def ladderSet (m : ℕ) : Set (ℝ × ℝ) :=
  ladderBase ∪ ladderLeftRail m ∪ ladderRightRail m ∪ ⋃ k ≥ m, ladderRung k

theorem ladderBase_def : ladderBase = Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} := rfl

theorem ladderLeftRail_def (m : ℕ) : ladderLeftRail m = {(0 : ℝ)} ×ˢ brokenPathInterval m := rfl

theorem ladderRightRail_def (m : ℕ) : ladderRightRail m = {(1 : ℝ)} ×ˢ brokenPathInterval m := rfl

theorem ladderRung_def (k : ℕ) : ladderRung k = Icc (0 : ℝ) 1 ×ˢ {(1 / (k + 1 : ℝ))} := rfl

theorem ladderSet_def (m : ℕ) :
    ladderSet m = ladderBase ∪ ladderLeftRail m ∪ ladderRightRail m ∪ ⋃ k ≥ m, ladderRung k := rfl

@[simp, grind =]
theorem mem_ladderBase_iff {z : ℝ × ℝ} : z ∈ ladderBase ↔ z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_ladderLeftRail_iff {m : ℕ} {z : ℝ × ℝ} :
    z ∈ ladderLeftRail m ↔ z.1 = 0 ∧ z.2 ∈ brokenPathInterval m := Iff.rfl

@[simp, grind =]
theorem mem_ladderRightRail_iff {m : ℕ} {z : ℝ × ℝ} :
    z ∈ ladderRightRail m ↔ z.1 = 1 ∧ z.2 ∈ brokenPathInterval m := Iff.rfl

@[simp, grind =]
theorem mem_ladderRung_iff {k : ℕ} {z : ℝ × ℝ} :
    z ∈ ladderRung k ↔ z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 = 1 / (k + 1 : ℝ) := Iff.rfl

theorem ladderSet_subset_prod (m : ℕ) : ladderSet m ⊆ Icc (0 : ℝ) 1 ×ˢ brokenPathInterval m := by
  rintro ⟨x, y⟩ (((h | h) | h) | h)
  · exact ⟨h.1, h.2.symm ▸ zero_mem_brokenPathInterval m⟩
  · exact ⟨h.1.symm ▸ ⟨le_rfl, zero_le_one⟩, h.2⟩
  · exact ⟨h.1.symm ▸ ⟨zero_le_one, le_rfl⟩, h.2⟩
  · simp only [mem_iUnion, mem_ladderRung_iff] at h
    obtain ⟨k, hmk, hx, hy⟩ := h; exact ⟨hx, hy ▸ inv_succ_mem_brokenPathInterval_of_le hmk⟩

private noncomputable def rungHeights (m : ℕ) : Set ℝ :=
  {(0 : ℝ)} ∪ {y : ℝ | ∃ k ≥ m, y = 1 / (k + 1 : ℝ)}

private theorem isClosed_rungHeights (m : ℕ) : IsClosed (rungHeights m) := by
  rw [← isSeqClosed_iff_isClosed]; intro u y hu hlim
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  · have hy_nonneg : 0 ≤ y := ge_of_tendsto' hlim fun n ↦ by
      rcases hu n with h0 | ⟨k, _, hk⟩
      · simp [mem_singleton_iff.mp h0]
      · rw [hk]; positivity
    have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy0)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hy_pos)
    let F : Set ℝ := ((Finset.range (N + 1)).image (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) : Set ℝ)
    have hmem_fin : ∀ᶠ n in atTop, u n ∈ F ∩ rungHeights m := by
      filter_upwards [hlim.eventually (Ioi_mem_nhds (half_lt_self hy_pos))] with n hn
      refine ⟨?_, hu n⟩
      rcases hu n with h0 | ⟨k, _, hk⟩
      · exfalso; have h0' : u n = 0 := h0; linarith
      · have hkN : k < N + 1 := by
          by_contra hge; have hNk : N ≤ k := by omega
          have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNk)
          linarith
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkN, hk.symm⟩)
    exact (((Finset.finite_toSet _).subset inter_subset_left).isClosed.mem_of_tendsto
      hlim hmem_fin).2

theorem isClosed_ladderSet (m : ℕ) : IsClosed (ladderSet m) := by
  have heq : ladderSet m =
      (Icc (0 : ℝ) 1 ×ˢ rungHeights m) ∪ ladderLeftRail m ∪ ladderRightRail m := by
    ext ⟨x, y⟩
    simp only [ladderSet, ladderBase, ladderLeftRail, ladderRightRail, ladderRung, rungHeights,
      mem_union, mem_prod, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
    exact ⟨by rintro ((((⟨hx, hy⟩) | hL) | hR) | ⟨k, hmk, hx, hy⟩)
              · exact Or.inl (Or.inl ⟨hx, Or.inl hy⟩)
              · exact Or.inl (Or.inr hL)
              · exact Or.inr hR
              · exact Or.inl (Or.inl ⟨hx, Or.inr ⟨k, hmk, hy⟩⟩),
           by rintro (((⟨hx, rfl | ⟨k, hmk, hy⟩⟩) | hL) | hR)
              · exact Or.inl (Or.inl (Or.inl ⟨hx, rfl⟩))
              · exact Or.inr ⟨k, hmk, hx, hy⟩
              · exact Or.inl (Or.inl (Or.inr hL))
              · exact Or.inl (Or.inr hR)⟩
  rw [heq]
  exact ((isClosed_Icc.prod (isClosed_rungHeights m)).union
    (isClosed_singleton.prod (isClosed_brokenPathInterval m))).union
    (isClosed_singleton.prod (isClosed_brokenPathInterval m))

theorem isCompact_ladderSet (m : ℕ) : IsCompact (ladderSet m) :=
  (isCompact_Icc.prod (isCompact_brokenPathInterval m)).of_isClosed_subset
    (isClosed_ladderSet m) (ladderSet_subset_prod m)

theorem ladderSet_antitone : Antitone ladderSet := by
  rintro m n hmn z (((h | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr ⟨h.1, brokenPathInterval_antitone hmn h.2⟩))
  · exact Or.inl (Or.inr ⟨h.1, brokenPathInterval_antitone hmn h.2⟩)
  · simp only [mem_iUnion] at h; obtain ⟨k, hnk, hk⟩ := h
    exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hmn.trans hnk, hk⟩⟩)

/-- The nested compact ladders `ladderSet m` intersect to `ladderBase`. -/
theorem iInter_ladderSet : (⋂ m, ladderSet m) = ladderBase := by
  ext ⟨x, y⟩; simp only [mem_iInter, mem_ladderBase_iff]
  refine ⟨fun h ↦ ⟨(ladderSet_subset_prod 0 (h 0)).1, ?_⟩,
    fun ⟨hx, hy⟩ m ↦ Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))⟩
  have hy : y ∈ ⋂ m, brokenPathInterval m :=
    mem_iInter.mpr fun m ↦ (ladderSet_subset_prod m (h m)).2
  rwa [iInter_brokenPathInterval, mem_singleton_iff] at hy

end LadderSets

section LadderMap

variable {P : Type*} [PseudoMetricSpace P]

/-- Existence of rungs `rungSeq k ∈ Γ` joining `pSeq k` to `pSeq' k` that uniformly converge to
`γ : Path p p'`. -/
theorem exists_ladder_rungs {PStar : Set P} {Γ : ∀ ⦃a b : P⦄, Set (Path a b)}
    (hΓ : IsC0DensePathFamily PStar Γ) {p p' : P} (γ : Path p p')
    {pSeq pSeq' : ℕ → P} {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    {γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))}
    (hpSeq : ∀ k, pSeq k ∈ PStar) (hpSeq' : ∀ k, pSeq' k ∈ PStar)
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ)))
    (hball' : ∀ k, range (γSeq' k) ⊆ Metric.ball p' (1 / (k + 1 : ℝ))) :
    ∃ (rungSeq : ∀ k, Path (pSeq k) (pSeq' k)) (εSeq : ℕ → ℝ),
      Tendsto εSeq atTop (𝓝 0) ∧ (∀ k, rungSeq k ∈ @Γ (pSeq k) (pSeq' k)) ∧
      (∀ k (x : I), dist (rungSeq k x) (γ x) ≤ εSeq k) := by
  have hrung : ∀ k, ∃ η ∈ @Γ (pSeq k) (pSeq' k),
      ∀ x : I, dist (η x) (γ x) ≤ 3 / (k + 1 : ℝ) := fun k ↦ by
    let α : Path (pSeq k) p := brokenPathTailPath hball k
    let β : Path p' (pSeq' k) := (brokenPathTailPath hball' k).symm
    have hhalf : (2 / (k + 1 : ℝ)) / 2 = 1 / (k + 1 : ℝ) := by ring
    obtain ⟨δ, hδ0, hδ1, hcd⟩ := exists_collarPathConcat_dist_lt α γ β
      (fun u ↦ by rw [hhalf]; exact brokenPathTailPath_dist_lt hball k u)
      (fun u ↦ by
        rw [hhalf]; change dist ((brokenPathTailPath hball' k).symm u) p' < 1 / (k + 1 : ℝ)
        rw [Path.symm_apply]; exact brokenPathTailPath_dist_lt hball' k (unitInterval.symm u))
    obtain ⟨η, hηΓ, hη_dist⟩ := hΓ (hpSeq k) (hpSeq' k) (collarPathConcat hδ0 hδ1 α γ β)
      (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity)
    refine ⟨η, hηΓ, fun x ↦ ?_⟩
    have hd := (dist_triangle (η x) (collarPathConcat hδ0 hδ1 α γ β x) (γ x)).trans_lt
      (add_lt_add (hη_dist x) (hcd x))
    exact ((by ring : 1 / (k + 1 : ℝ) + 2 / (k + 1 : ℝ) = 3 / (k + 1 : ℝ)) ▸ hd).le
  refine ⟨fun k ↦ Classical.choose (hrung k), fun k ↦ 3 / (k + 1 : ℝ), ?_,
    fun k ↦ (Classical.choose_spec (hrung k)).1, fun k ↦ (Classical.choose_spec (hrung k)).2⟩
  simpa [mul_zero, div_eq_mul_inv, mul_comm] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)

/-- The ladder map `Φ : ℝ × ℝ → P` gluing `γ`, the two broken-path rails, and `rungSeq k`. -/
@[expose]
noncomputable def ladderMap {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1)))
    (rungSeq : ∀ k, Path (pSeq k) (pSeq' k)) (z : ℝ × ℝ) : P :=
  if z.2 ≤ 0 then γ.extend z.1 else if z.1 ≤ 0 then brokenPath p pSeq γSeq z.2
  else if 1 ≤ z.1 then brokenPath p' pSeq' γSeq' z.2
  else let k : ℕ := ⌊1 / z.2⌋₊ - 1; (rungSeq k).extend z.1

theorem ladderMap_def {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (z : ℝ × ℝ) : ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq z =
      if z.2 ≤ 0 then γ.extend z.1 else if z.1 ≤ 0 then brokenPath p pSeq γSeq z.2
      else if 1 ≤ z.1 then brokenPath p' pSeq' γSeq' z.2
      else let k : ℕ := ⌊1 / z.2⌋₊ - 1; (rungSeq k).extend z.1 := rfl

@[simp, grind =]
theorem ladderMap_base {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (x : ℝ) : ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq (x, 0) = γ.extend x := by
  rw [ladderMap_def, ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) h]

theorem ladderMap_leftRail {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    {y : ℝ} (hy : 0 ≤ y) :
    ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq (0, y) = brokenPath p pSeq γSeq y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · rw [ladderMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy_pos),
      ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) h]

theorem ladderMap_rightRail {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    {y : ℝ} (hy : 0 ≤ y) :
    ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq (1, y) = brokenPath p' pSeq' γSeq' y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · rw [ladderMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy_pos),
      ite_eq_right_iff.mpr fun h ↦ absurd h (show ¬ (1 : ℝ) ≤ 0 by norm_num),
      ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (1 : ℝ) ≤ 1) h]

theorem ladderMap_rung {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq (x, 1 / (k + 1 : ℝ)) = (rungSeq k).extend x := by
  rw [ladderMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by positivity))]; dsimp only
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) h, brokenPath_inv_succ,
      Path.extend_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0)]
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (1 : ℝ) ≤ 1) h, brokenPath_inv_succ,
        Path.extend_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1)]
      have hinv : (1 : ℝ) / (1 / (k + 1 : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        rw [one_div_one_div]; push_cast; ring
      exact congrArg (fun m ↦ (rungSeq m).extend x) (by rw [hinv, Nat.floor_natCast]; omega)

private theorem exists_open_nhds_inv_succ_isolated (k : ℕ) :
    ∃ V : Set ℝ, IsOpen V ∧ (1 / (k + 1 : ℝ)) ∈ V ∧
      ∀ j : ℕ, (1 / (j + 1 : ℝ)) ∈ V → j = k := by
  cases k with
  | zero =>
    refine ⟨Ioi (1 / 2 : ℝ), isOpen_Ioi, by norm_num, fun j hj ↦ ?_⟩
    by_contra hne
    have h2 : (2 : ℝ) ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.pos_of_ne_zero hne)
    exact not_lt_of_ge (one_div_le_one_div_of_le (by norm_num) h2) hj
  | succ k =>
    refine ⟨Ioo (1 / ((k + 1 : ℕ) + 2 : ℝ)) (1 / (k + 1 : ℝ)), isOpen_Ioo,
      ⟨one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith),
       one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)⟩, fun j hj ↦ ?_⟩
    have hlt1 := (one_div_lt_one_div (by positivity) (by positivity)).mp hj.1
    have hlt2 := (one_div_lt_one_div (by positivity) (by positivity)).mp hj.2
    have hj1 : j < k + 2 := by exact_mod_cast (by push_cast at hlt1; linarith : (j : ℝ) < k + 2)
    have hj2 : k < j := by exact_mod_cast (by linarith : (k : ℝ) < j)
    omega

/-- Continuity of `ladderMap` on each compact ladder `ladderSet m`. -/
theorem continuousOn_ladderMap {p p' : P} (γ : Path p p')
    {pSeq pSeq' : ℕ → P} {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    {γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))}
    {rungSeq : ∀ k, Path (pSeq k) (pSeq' k)} {εSeq : ℕ → ℝ}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ)))
    (hball' : ∀ k, range (γSeq' k) ⊆ Metric.ball p' (1 / (k + 1 : ℝ)))
    (hε : Tendsto εSeq atTop (𝓝 0))
    (hσ : ∀ k (x : I), dist (rungSeq k x) (γ x) ≤ εSeq k) (m : ℕ) :
    ContinuousOn (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq) (ladderSet m) := by
  let Φ := ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq
  have hΦ_LR : ContinuousOn Φ (ladderLeftRail m ∪ ladderRightRail m) :=
    (((continuous_brokenPath hball).comp continuous_snd).continuousOn.congr fun ⟨x, y⟩ hz ↦ by
      have hx : x = 0 := hz.1; rw [hx]
      exact ladderMap_leftRail γ pSeq pSeq' γSeq γSeq' rungSeq hz.2.1)
    |>.union_of_isClosed
    (((continuous_brokenPath hball').comp continuous_snd).continuousOn.congr fun ⟨x, y⟩ hz ↦ by
      have hx : x = 1 := hz.1; rw [hx]
      exact ladderMap_rightRail γ pSeq pSeq' γSeq γSeq' rungSeq hz.2.1)
    (isClosed_singleton.prod (isClosed_brokenPathInterval m))
    (isClosed_singleton.prod (isClosed_brokenPathInterval m))
  have hΦ_rung : ∀ k, ContinuousOn Φ (ladderRung k) := fun k ↦
    ((rungSeq k).continuous_extend.comp continuous_fst).continuousOn.congr fun ⟨x, y⟩ hz ↦ by
      have hy : y = 1 / (k + 1 : ℝ) := hz.2; rw [hy]
      exact ladderMap_rung γ pSeq pSeq' γSeq γSeq' rungSeq k hz.1
  intro ⟨x, y⟩ hxy
  have hsub := ladderSet_subset_prod m hxy
  rcases eq_or_lt_of_le hsub.2.1 with hy0 | hy_pos
  · subst hy0; rw [Metric.continuousWithinAt_iff]; intro r hr
    obtain ⟨δ₁, hδ₁, hγ_cont⟩ :=
      Metric.continuousAt_iff.mp (γ.continuous_extend.continuousAt (x := x)) (r / 2) (half_pos hr)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hε) (r / 2) (half_pos hr)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hr)
    let N : ℕ := max N₁ N₂
    let η : ℝ := min δ₁ (1 / (N + 1 : ℝ))
    refine ⟨η, lt_min hδ₁ (by positivity), fun ⟨x', y'⟩ hmem hdist ↦ ?_⟩
    rw [Prod.dist_eq] at hdist
    have hdx : dist x' x < δ₁ := (le_max_left _ _).trans_lt hdist |>.trans_le (min_le_left _ _)
    have hdy : y' < 1 / (N + 1 : ℝ) := by
      have hd := (le_max_right _ _).trans_lt hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ladderSet_subset_prod m hmem).2.1] at hd
      exact hd.trans_le (min_le_right _ _)
    have hγx' : dist (γ.extend x') (γ.extend x) < r / 2 := hγ_cont hdx
    change dist (Φ (x', y')) (Φ (x, 0)) < r
    rw [show Φ (x, 0) = γ.extend x from ladderMap_base γ pSeq pSeq' γSeq γSeq' rungSeq x]
    rcases hmem with ((hB | hL) | hR) | hK
    · have hy'0 : y' = 0 := hB.2
      rw [hy'0, show Φ (x', 0) = γ.extend x' from ladderMap_base γ pSeq pSeq' γSeq γSeq' rungSeq x']
      exact hγx'.trans (half_lt_self hr)
    · have hx'0 : x' = 0 := hL.1
      rw [hx'0, show Φ (0, y') = brokenPath p pSeq γSeq y' from
        ladderMap_leftRail γ pSeq pSeq' γSeq γSeq' rungSeq hL.2.1]
      have h0x : dist p (γ.extend x) < r / 2 := by simpa [hx'0, γ.extend_zero] using hγx'
      have hbp : dist (brokenPath p pSeq γSeq y') p < r / 2 := by
        rcases eq_or_lt_of_le hL.2.1 with rfl | hy'_pos
        · rw [brokenPath_zero, dist_self]; exact half_pos hr
        · exact (brokenPath_dist_lt_of_pos_le hball hy'_pos hdy.le).trans_le
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ (le_max_right N₁ N₂))) |>.trans hN₂
      exact (dist_triangle _ p _).trans_lt (by linarith)
    · have hx'1 : x' = 1 := hR.1
      rw [hx'1, show Φ (1, y') = brokenPath p' pSeq' γSeq' y' from
        ladderMap_rightRail γ pSeq pSeq' γSeq γSeq' rungSeq hR.2.1]
      have h1x : dist p' (γ.extend x) < r / 2 := by simpa [hx'1, γ.extend_one] using hγx'
      have hbp : dist (brokenPath p' pSeq' γSeq' y') p' < r / 2 := by
        rcases eq_or_lt_of_le hR.2.1 with rfl | hy'_pos
        · rw [brokenPath_zero, dist_self]; exact half_pos hr
        · exact (brokenPath_dist_lt_of_pos_le hball' hy'_pos hdy.le).trans_le
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ (le_max_right N₁ N₂))) |>.trans hN₂
      exact (dist_triangle _ p' _).trans_lt (by linarith)
    · simp only [mem_iUnion, mem_ladderRung_iff] at hK; obtain ⟨k, _, hx', hy'⟩ := hK
      rw [hy', show Φ (x', 1 / (k + 1 : ℝ)) = (rungSeq k).extend x' from
        ladderMap_rung γ pSeq pSeq' γSeq γSeq' rungSeq k hx', Path.extend_apply (rungSeq k) hx']
      have hkN : N ≤ k := by
        have hlt' := (one_div_lt_one_div (by positivity) (by positivity)).mp (hy' ▸ hdy)
        exact Nat.le_of_lt (by exact_mod_cast (by linarith : (N : ℝ) < k))
      have hεk : εSeq k < r / 2 := by
        have hdist0 := hN₁ k ((le_max_left N₁ N₂).trans hkN)
        rw [Real.dist_eq, sub_zero] at hdist0; exact (le_abs_self _).trans_lt hdist0
      have hσk : dist (rungSeq k ⟨x', hx'⟩) (γ.extend x') < r / 2 := by
        rw [Path.extend_apply γ hx']; exact (hσ k ⟨x', hx'⟩).trans_lt hεk
      exact (dist_triangle _ (γ.extend x') _).trans_lt (by linarith)
  · by_cases hky : ∃ k ≥ m, y = 1 / (k + 1 : ℝ)
    · obtain ⟨k, _, rfl⟩ := hky
      obtain ⟨V, hV_open, hVk, hV_iso⟩ := exists_open_nhds_inv_succ_isolated k
      have hloc_sub : (univ ×ˢ (V ∩ Ioi 0)) ∩ ladderSet m ⊆
          ladderLeftRail m ∪ ladderRightRail m ∪ ladderRung k := by
        rintro ⟨x', y'⟩ ⟨⟨_, hy'V, hy'0⟩, (((hB | hL) | hR) | hK)⟩
        · exact absurd hB.2 hy'0.ne'
        · exact Or.inl (Or.inl hL)
        · exact Or.inl (Or.inr hR)
        · simp only [mem_iUnion, mem_ladderRung_iff] at hK; obtain ⟨j, _, hx', hy'j⟩ := hK
          exact Or.inr ⟨hx', hV_iso j (hy'j ▸ hy'V) ▸ hy'j⟩
      refine ((hΦ_LR.union_of_isClosed (hΦ_rung k)
        ((isClosed_singleton.prod (isClosed_brokenPathInterval m)).union
          (isClosed_singleton.prod (isClosed_brokenPathInterval m)))
        (isClosed_Icc.prod isClosed_singleton)) _
        (Or.inr ⟨hsub.1, rfl⟩)).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.mpr ⟨univ ×ˢ (V ∩ Ioi 0), isOpen_univ.prod (hV_open.inter isOpen_Ioi),
        ⟨trivial, hVk, mem_Ioi.mpr (by positivity)⟩, by simpa [inter_comm] using hloc_sub⟩
    · have hy_not_rung : y ∉ rungHeights m := by
        rintro (h0 | ⟨k, hmk, hk⟩); exacts [hy_pos.ne' h0, hky ⟨k, hmk, hk⟩]
      have hloc_sub : (univ ×ˢ (rungHeights m)ᶜ) ∩ ladderSet m ⊆
          ladderLeftRail m ∪ ladderRightRail m := by
        rintro ⟨x', y'⟩ ⟨⟨_, hy'c⟩, (((hB | hL) | hR) | hK)⟩
        · exact absurd (Or.inl hB.2) hy'c
        · exact Or.inl hL
        · exact Or.inr hR
        · simp only [mem_iUnion, mem_ladderRung_iff] at hK; obtain ⟨k, hmk, _, hy'k⟩ := hK
          exact absurd (Or.inr ⟨k, hmk, hy'k⟩) hy'c
      refine (hΦ_LR _ (hloc_sub ⟨⟨trivial, hy_not_rung⟩, hxy⟩)).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.mpr ⟨univ ×ˢ (rungHeights m)ᶜ,
        isOpen_univ.prod (isClosed_rungHeights m).isOpen_compl, ⟨trivial, hy_not_rung⟩,
        by simpa [inter_comm] using hloc_sub⟩

/-- Compactness of `setPullback π (ladderSet m) (ladderMap ...)`. -/
theorem isCompact_ladderPullback {M : Type*} [TopologicalSpace M] [T2Space P]
    {π : M → P} (hπ : IsProperMap π) {p p' : P} (γ : Path p p')
    {pSeq pSeq' : ℕ → P} {γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1))}
    {γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))}
    {rungSeq : ∀ k, Path (pSeq k) (pSeq' k)} {εSeq : ℕ → ℝ}
    (hball : ∀ k, range (γSeq k) ⊆ Metric.ball p (1 / (k + 1 : ℝ)))
    (hball' : ∀ k, range (γSeq' k) ⊆ Metric.ball p' (1 / (k + 1 : ℝ)))
    (hε : Tendsto εSeq atTop (𝓝 0))
    (hσ : ∀ k (x : I), dist (rungSeq k x) (γ x) ≤ εSeq k) (m : ℕ) :
    IsCompact (setPullback π (ladderSet m) (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq)) :=
  isCompact_setPullback (isCompact_ladderSet m)
    (continuousOn_ladderMap γ hball hball' hε hσ m) hπ

/-- Intersection of all nested ladder pullbacks equals the base ladder pullback. -/
theorem iInter_ladderPullback {M : Type*} (π : M → P) {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k)) :
    (⋂ m, setPullback π (ladderSet m) (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq)) =
      setPullback π ladderBase (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq) :=
  iInter_setPullback iInter_ladderSet

theorem ladderBase_mem_pathPullback {M : Type*} (π : M → P) {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (z : setPullback π ladderBase (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq)) :
    ((⟨z.1.1.1, z.2.1.1⟩ : I), z.1.2) ∈ pathPullback π γ := by
  have hEq := z.2.2; have hz1 : z.1.1 = (z.1.1.1, 0) := Prod.ext rfl z.2.1.2
  rwa [hz1, ladderMap_base, Path.extend_apply γ z.2.1.1] at hEq

theorem pathPullback_mem_ladderBase {M : Type*} (π : M → P) {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (w : pathPullback π γ) :
    (((w.1.1 : ℝ), (0 : ℝ)), w.1.2) ∈
      setPullback π ladderBase (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq) :=
  ⟨⟨w.1.1.2, rfl⟩, by rw [ladderMap_base, Path.extend_apply γ w.1.1.2]; exact w.2⟩

/-- Homeomorphism identifying `setPullback π ladderBase (ladderMap ...)` with `pathPullback π γ`. -/
@[expose]
noncomputable def ladderBasePullbackHomeomorph {M : Type*} [TopologicalSpace M]
    (π : M → P) {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k)) :
    setPullback π ladderBase (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq) ≃ₜ pathPullback π γ where
  toFun z := ⟨(⟨z.1.1.1, z.2.1.1⟩, z.1.2),
    ladderBase_mem_pathPullback π γ pSeq pSeq' γSeq γSeq' rungSeq z⟩
  invFun w := ⟨(((w.1.1 : ℝ), 0), w.1.2),
    pathPullback_mem_ladderBase π γ pSeq pSeq' γSeq γSeq' rungSeq w⟩
  left_inv z := Subtype.ext (Prod.ext (Prod.ext rfl z.2.1.2.symm) rfl)
  right_inv _ := rfl
  continuous_toFun :=
    (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
      fun z ↦ z.2.1.1).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk
      (ladderBase_mem_pathPullback π γ pSeq pSeq' γSeq γSeq' rungSeq)
  continuous_invFun :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      continuous_const).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk
      (pathPullback_mem_ladderBase π γ pSeq pSeq' γSeq γSeq' rungSeq)

@[simp, grind =]
theorem ladderBasePullbackHomeomorph_apply_fst {M : Type*} [TopologicalSpace M]
    (π : M → P) {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (z : setPullback π ladderBase (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq)) :
    ((ladderBasePullbackHomeomorph π γ pSeq pSeq' γSeq γSeq' rungSeq z).1.1 : ℝ) = z.1.1.1 := rfl

@[simp, grind =]
theorem ladderBasePullbackHomeomorph_apply_snd {M : Type*} [TopologicalSpace M]
    (π : M → P) {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (z : setPullback π ladderBase (ladderMap γ pSeq pSeq' γSeq γSeq' rungSeq)) :
    (ladderBasePullbackHomeomorph π γ pSeq pSeq' γSeq γSeq' rungSeq z).1.2 = z.1.2 := rfl

@[simp, grind =]
theorem coe_ladderBasePullbackHomeomorph_symm_apply {M : Type*} [TopologicalSpace M]
    (π : M → P) {p p' : P} (γ : Path p p')
    (pSeq pSeq' : ℕ → P) (γSeq : ∀ k, Path (pSeq k) (pSeq (k + 1)))
    (γSeq' : ∀ k, Path (pSeq' k) (pSeq' (k + 1))) (rungSeq : ∀ k, Path (pSeq k) (pSeq' k))
    (w : pathPullback π γ) :
    ((ladderBasePullbackHomeomorph π γ pSeq pSeq' γSeq γSeq' rungSeq).symm w : (ℝ × ℝ) × M) =
      ((w.1.1.1, 0), w.1.2) := rfl

end LadderMap

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

/-- Positive witness of `IsC0DensePathFamily` on `ℝ` with dense open subset `ℝ \ {0}`. -/
theorem isC0DensePathFamily_compl_zero_real :
    IsC0DensePathFamily ({(0 : ℝ)}ᶜ : Set ℝ) (fun ⦃p q : ℝ⦄ ↦ (univ : Set (Path p q))) :=
  fun _ _ _ _ γ _ hε ↦ ⟨γ, trivial, fun _ ↦ by simpa using hε⟩

/-- Negative witness of `IsC0DensePathFamily` on `ℝ`: the empty path family is not `$C^0$-dense`. -/
theorem not_isC0DensePathFamily_empty_real :
    ¬ IsC0DensePathFamily (univ : Set ℝ) (fun ⦃p q : ℝ⦄ ↦ (∅ : Set (Path p q))) := fun h ↦ by
  obtain ⟨_, hmem, _⟩ := @h 0 (mem_univ 0) 0 (mem_univ 0) (Path.refl 0) 1 zero_lt_one; exact hmem

/-- Concrete witness of compact ladder pullbacks for `Prod.fst : ℝ × I → ℝ` over `ℝ × ℝ`. -/
theorem isCompact_ladderPullback_prodFst_unitInterval (m : ℕ) :
    IsCompact (setPullback (Prod.fst : ℝ × I → ℝ) (ladderSet m)
      (ladderMap (Path.refl (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ Path.refl (0 : ℝ)) (fun _ ↦ Path.refl (0 : ℝ)) (fun _ ↦ Path.refl (0 : ℝ)))) := by
  refine isCompact_ladderPullback isProperMap_fst_of_compactSpace (Path.refl (0 : ℝ))
    (εSeq := fun _ ↦ 0) ?_ ?_ tendsto_const_nhds (fun _ _ ↦ by simp) m <;>
  · intro _ _ ⟨_, ht⟩; rw [← ht, Path.refl_apply, Metric.mem_ball, dist_self]; positivity

end Witnesses

end TopologicalSpace

end PaperLib
