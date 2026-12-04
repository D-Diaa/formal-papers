module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.PiecewiseLinear.BoxMinCost

/-!
# Merit-Order Greedy Allocation and Binary Stairstep MILP Reformulation

Reusable convex-optimization and mixed-integer linear programming (MILP) infrastructure for
box-constrained ordered linear minimization over a finite ordered index set `Fin n`: given
nonnegative item capacities `cap : Fin n → ℝ`, monotone unit costs `c : Fin n → ℝ`, and a
target aggregate load `o : ℝ`, we characterize merit-order greedy allocations, connect them
to `Optimization.IsBoxSumFeasible` and `Optimization.boxMinCost`, establish optimality and
uniqueness (for strictly increasing costs), and prove equivalence with a cumulative binary
stairstep MILP formulation reusing `Optimization.IsBinary`.

## Main declarations

- **Merit-order predicate and prefix capacities**: `Optimization.IsMeritOrder`,
  `Optimization.isMeritOrder_def`, `Optimization.isMeritOrder_iff`,
  `Optimization.IsMeritOrder.eq_cap`, `Optimization.prefixCapacity`,
  `Optimization.prefixCapacity_def`, `Optimization.prefixCapacity_apply`,
  `Optimization.prefixCapacity_zero`, `Optimization.prefixCapacity_succ`,
  `Optimization.prefixCapacity_add_one`, `Optimization.prefixCapacity_nonneg`,
  `Optimization.prefixCapacity_add_cap_le_sum`, `Optimization.monotone_prefixCapacity`,
  `Optimization.prefixCapacity_add_cap_le_prefixCapacity`.
- **Canonical greedy merit-order allocation**: `Optimization.meritOrderAlloc`,
  `Optimization.meritOrderAlloc_def`, `Optimization.meritOrderAlloc_apply`,
  `Optimization.meritOrderAlloc_nonneg`, `Optimization.meritOrderAlloc_le_cap`,
  `Optimization.sum_filter_lt_meritOrderAlloc`, `Optimization.sum_meritOrderAlloc_eq_min`,
  `Optimization.isBoxSumFeasible_meritOrderAlloc`, `Optimization.isMeritOrder_meritOrderAlloc`.
- **Optimality, duality, and uniqueness**:
  `Optimization.sum_mul_eq_boxMinCost_of_isMeritOrder`,
  `Optimization.sum_mul_le_of_isBoxSumFeasible_isMeritOrder`,
  `Optimization.sum_mul_meritOrderAlloc_eq_boxMinCost`,
  `Optimization.eq_meritOrderAlloc_of_isBoxSumFeasible_isMeritOrder`,
  `Optimization.eq_of_isBoxSumFeasible_isMeritOrder`,
  `Optimization.isMeritOrder_of_sum_mul_le_of_strictMono`,
  `Optimization.isMinOn_boxSum_iff_isMeritOrder`,
  `Optimization.isMinOn_boxSum_iff_eq_meritOrderAlloc`.
- **Binary stairstep MILP reformulation**: `Optimization.IsMeritOrderMILP`,
  `Optimization.isMeritOrderMILP_def`, `Optimization.isMeritOrderMILP_iff`,
  `Optimization.IsMeritOrderMILP.sum_eq`, `Optimization.IsMeritOrderMILP.isBinary`,
  `Optimization.IsMeritOrderMILP.mul_cap_le`, `Optimization.IsMeritOrderMILP.zero_le`,
  `Optimization.IsMeritOrderMILP.le_cap`, `Optimization.IsMeritOrderMILP.le_prev`,
  `Optimization.IsMeritOrderMILP.le_prev_mul_cap`, `Optimization.IsMeritOrderMILP.u_le_of_le`,
  `Optimization.IsMeritOrderMILP.isBoxSumFeasible`, `Optimization.IsMeritOrderMILP.isMeritOrder`,
  `Optimization.meritOrderBinaryIndicator`, `Optimization.meritOrderBinaryIndicator_def`,
  `Optimization.meritOrderBinaryIndicator_eq_one_iff`,
  `Optimization.meritOrderBinaryIndicator_eq_zero_iff`,
  `Optimization.isBinary_meritOrderBinaryIndicator`, `Optimization.exists_isMeritOrderMILP_iff`,
  `Optimization.exists_isMeritOrderMILP_iff_optimal`.
- **Non-vacuity and sharpness witnesses**: `Optimization.meritOrder_zeroCap_witness`,
  `Optimization.meritOrder_milp_integrality_gap_witness`,
  `Optimization.meritOrder_tied_cost_witness`.
-/

@[expose] public section

namespace Optimization

/-! ### Merit-order predicate and prefix capacity sums -/

section MeritOrderDef

/-- An allocation `p : Fin n → ℝ` respects the merit order for capacities `cap : Fin n → ℝ` if
whenever an item `g'` receives a strictly positive allocation (`0 < p g'`), every earlier item
`g < g'` is saturated at full capacity (`p g = cap g`). -/
def IsMeritOrder {n : ℕ} (cap p : Fin n → ℝ) : Prop :=
  ∀ ⦃g g' : Fin n⦄, g < g' → 0 < p g' → p g = cap g

/-- Definitional equality for `IsMeritOrder`. -/
theorem isMeritOrder_def {n : ℕ} (cap p : Fin n → ℝ) :
    IsMeritOrder cap p = (∀ ⦃g g' : Fin n⦄, g < g' → 0 < p g' → p g = cap g) := rfl

/-- Logical equivalence unfolding `IsMeritOrder`. -/
@[simp, grind =]
theorem isMeritOrder_iff {n : ℕ} (cap p : Fin n → ℝ) :
    IsMeritOrder cap p ↔ ∀ ⦃g g' : Fin n⦄, g < g' → 0 < p g' → p g = cap g := Iff.rfl

/-- Projection extracting saturation of an earlier coordinate `g < g'` from `IsMeritOrder`. -/
theorem IsMeritOrder.eq_cap {n : ℕ} {cap p : Fin n → ℝ} (h : IsMeritOrder cap p)
    {g g' : Fin n} (hlt : g < g') (hpos : 0 < p g') : p g = cap g :=
  h hlt hpos

/-- Cumulative prefix capacity `∑_{h < g} cap h` strictly preceding index `g : Fin n`. -/
noncomputable def prefixCapacity {n : ℕ} (cap : Fin n → ℝ) (g : Fin n) : ℝ :=
  ∑ h ∈ Finset.univ.filter (· < g), cap h

/-- Definitional unfolding lemma for `prefixCapacity`. -/
theorem prefixCapacity_def {n : ℕ} (cap : Fin n → ℝ) (g : Fin n) :
    prefixCapacity cap g = ∑ h ∈ Finset.univ.filter (· < g), cap h := rfl

/-- Evaluation lemma for `prefixCapacity`. -/
@[simp, grind =]
theorem prefixCapacity_apply {n : ℕ} (cap : Fin n → ℝ) (g : Fin n) :
    prefixCapacity cap g = ∑ h ∈ Finset.univ.filter (· < g), cap h := rfl

/-- The prefix capacity before the initial index `0 : Fin n` is `0`. -/
theorem prefixCapacity_zero {n : ℕ} [NeZero n] (cap : Fin n → ℝ) : prefixCapacity cap 0 = 0 := by
  have hfilt : (Finset.univ.filter (· < (0 : Fin n))) = ∅ := by
    ext h
    simp
  rw [prefixCapacity_def, hfilt, Finset.sum_empty]

private lemma filter_lt_eq_insert_filter_lt {n : ℕ} {g g' : Fin n}
    (hstep : g'.val = g.val + 1) :
    Finset.univ.filter (· < g') = insert g (Finset.univ.filter (· < g)) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff]
  omega

/-- Recurrence for `prefixCapacity` along `Fin.succ`: `prefixCapacity cap g.succ` adds
`cap g.castSucc` to `prefixCapacity cap g.castSucc`. -/
theorem prefixCapacity_succ {n : ℕ} (cap : Fin (n + 1) → ℝ) (g : Fin n) :
    prefixCapacity cap g.succ = prefixCapacity cap g.castSucc + cap g.castSucc := by
  have hnotmem : g.castSucc ∉ Finset.univ.filter (· < g.castSucc) := by simp
  rw [prefixCapacity_def, prefixCapacity_def,
    filter_lt_eq_insert_filter_lt (g := g.castSucc) (g' := g.succ) (by simp),
    Finset.sum_insert hnotmem, add_comm]

/-- Recurrence for `prefixCapacity` at an incremented index `⟨g.val + 1, hg⟩ : Fin n`. -/
theorem prefixCapacity_add_one {n : ℕ} (cap : Fin n → ℝ) (g : Fin n) (hg : g.val + 1 < n) :
    prefixCapacity cap ⟨g.val + 1, hg⟩ = prefixCapacity cap g + cap g := by
  have hnotmem : g ∉ Finset.univ.filter (· < g) := by simp
  rw [prefixCapacity_def, prefixCapacity_def,
    filter_lt_eq_insert_filter_lt (g' := ⟨g.val + 1, hg⟩) rfl,
    Finset.sum_insert hnotmem, add_comm]

/-- Prefix capacities are nonnegative when all item capacities are nonnegative. -/
theorem prefixCapacity_nonneg {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g) (g : Fin n) :
    0 ≤ prefixCapacity cap g := by
  rw [prefixCapacity_def]
  exact Finset.sum_nonneg fun h _ ↦ hcap h

/-- For nonnegative capacities, `prefixCapacity cap g + cap g` is bounded above by the total
capacity `∑ h, cap h`. -/
theorem prefixCapacity_add_cap_le_sum {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    (g : Fin n) : prefixCapacity cap g + cap g ≤ ∑ h : Fin n, cap h := by
  have hnotmem : g ∉ Finset.univ.filter (· < g) := by simp
  have hsub : insert g (Finset.univ.filter (· < g)) ⊆ (Finset.univ : Finset (Fin n)) :=
    Finset.subset_univ _
  rw [prefixCapacity_def, add_comm, ← Finset.sum_insert hnotmem]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ ↦ hcap h

/-- Under nonnegative capacities, `prefixCapacity cap` is monotone nondecreasing on `Fin n`. -/
theorem monotone_prefixCapacity {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g) :
    Monotone (prefixCapacity cap) := by
  intro g₁ g₂ hle
  rw [prefixCapacity_def, prefixCapacity_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_) (fun h _ _ ↦ hcap h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  exact lt_of_lt_of_le hh hle

/-- Under nonnegative capacities, `g < g'` implies
`prefixCapacity cap g + cap g ≤ prefixCapacity cap g'`. -/
theorem prefixCapacity_add_cap_le_prefixCapacity {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    {g g' : Fin n} (hlt : g < g') :
    prefixCapacity cap g + cap g ≤ prefixCapacity cap g' := by
  have hnotmem : g ∉ Finset.univ.filter (· < g) := by simp
  have hsub : insert g (Finset.univ.filter (· < g)) ⊆ Finset.univ.filter (· < g') := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rcases hh with rfl | hlt'
    · exact hlt
    · exact lt_trans hlt' hlt
  rw [prefixCapacity_def, prefixCapacity_def, add_comm, ← Finset.sum_insert hnotmem]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ ↦ hcap h

end MeritOrderDef

/-! ### Canonical greedy merit-order allocation -/

section MeritOrderAlloc

/-- Canonical greedy merit-order allocation for item capacities `cap : Fin n → ℝ` and target load
`o : ℝ`: item `g` receives `min (cap g) (max 0 (o - prefixCapacity cap g))`. -/
noncomputable def meritOrderAlloc {n : ℕ} (cap : Fin n → ℝ) (o : ℝ) (g : Fin n) : ℝ :=
  min (cap g) (max 0 (o - prefixCapacity cap g))

/-- Definitional unfolding lemma for `meritOrderAlloc`. -/
theorem meritOrderAlloc_def {n : ℕ} (cap : Fin n → ℝ) (o : ℝ) (g : Fin n) :
    meritOrderAlloc cap o g = min (cap g) (max 0 (o - prefixCapacity cap g)) := rfl

/-- Evaluation lemma for `meritOrderAlloc`. -/
@[simp, grind =]
theorem meritOrderAlloc_apply {n : ℕ} (cap : Fin n → ℝ) (o : ℝ) (g : Fin n) :
    meritOrderAlloc cap o g = min (cap g) (max 0 (o - prefixCapacity cap g)) := rfl

/-- When all item capacities are nonnegative, `meritOrderAlloc cap o g` is nonnegative. -/
theorem meritOrderAlloc_nonneg {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    (o : ℝ) (g : Fin n) : 0 ≤ meritOrderAlloc cap o g := by
  rw [meritOrderAlloc_def]
  exact le_min (hcap g) (le_max_left _ _)

/-- `meritOrderAlloc cap o g` never exceeds the capacity `cap g`. -/
theorem meritOrderAlloc_le_cap {n : ℕ} (cap : Fin n → ℝ) (o : ℝ) (g : Fin n) :
    meritOrderAlloc cap o g ≤ cap g := by
  rw [meritOrderAlloc_def]
  exact min_le_left _ _

private lemma min_add_min_max_sub {o P c : ℝ} (hc : 0 ≤ c) :
    min o P + min c (max 0 (o - P)) = min o (P + c) := by
  rcases le_total o P with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), min_eq_right hc, add_zero,
      min_eq_left (le_add_of_le_of_nonneg hle hc)]
  · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]
    rcases le_total (o - P) c with hoc | hoc
    · rw [min_eq_right hoc, min_eq_left (by linarith)]
      ring
    · rw [min_eq_left hoc, min_eq_right (by linarith)]

private lemma sum_filter_lt_meritOrderAlloc_aux {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    {o : ℝ} (ho : 0 ≤ o) (k : ℕ) (hk : k ≤ n) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin n ↦ h.val < k), meritOrderAlloc cap o h =
      min o (∑ h ∈ Finset.univ.filter (fun h : Fin n ↦ h.val < k), cap h) := by
  induction k with
  | zero =>
    have h0 : (Finset.univ.filter fun h : Fin n ↦ h.val < 0) = ∅ := by
      ext h; simp
    rw [h0, Finset.sum_empty, Finset.sum_empty, min_eq_right ho]
  | succ k ih =>
    have hk' : k < n := hk
    let g : Fin n := ⟨k, hk'⟩
    have hfilt : (Finset.univ.filter fun h : Fin n ↦ h.val < k + 1) =
        insert g (Finset.univ.filter fun h : Fin n ↦ h.val < k) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, g]
      omega
    have hnotmem : g ∉ (Finset.univ.filter fun h : Fin n ↦ h.val < k) := by
      simp [g]
    have hP_eq : ∑ h ∈ Finset.univ.filter (fun h : Fin n ↦ h.val < k), cap h =
        prefixCapacity cap g := by
      rw [prefixCapacity_def]
      congr 1
    rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih (Nat.le_of_lt hk'),
      hP_eq, add_comm (meritOrderAlloc cap o g), meritOrderAlloc_def,
      add_comm (cap g) (prefixCapacity cap g), min_add_min_max_sub (hcap g)]

/-- Partial prefix sum of the greedy merit-order allocation: for nonnegative capacities and
nonnegative load `o`, the sum over all `h < g` equals `min o (prefixCapacity cap g)`. -/
theorem sum_filter_lt_meritOrderAlloc {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    {o : ℝ} (ho : 0 ≤ o) (g : Fin n) :
    ∑ h ∈ Finset.univ.filter (· < g), meritOrderAlloc cap o h = min o (prefixCapacity cap g) := by
  have h1 : (Finset.univ.filter (· < g)) =
      Finset.univ.filter (fun h : Fin n ↦ h.val < g.val) := by
    ext h; rfl
  rw [h1, prefixCapacity_def, ← h1]
  exact sum_filter_lt_meritOrderAlloc_aux hcap ho g.val g.isLt.le

/-- Total allocated sum of `meritOrderAlloc cap o`: under nonnegative capacities and `0 ≤ o`,
`∑ g, meritOrderAlloc cap o g = min o (∑ g, cap g)`. -/
theorem sum_meritOrderAlloc_eq_min {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    {o : ℝ} (ho : 0 ≤ o) :
    ∑ g : Fin n, meritOrderAlloc cap o g = min o (∑ g : Fin n, cap g) := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun h : Fin n ↦ h.val < n) := by
    ext h; simp
  rw [huniv]
  exact sum_filter_lt_meritOrderAlloc_aux hcap ho n le_rfl

/-- Under nonnegative capacities and `0 ≤ o ≤ ∑ g, cap g`, `meritOrderAlloc cap o` is box-sum
feasible for aggregate load `o`. -/
theorem isBoxSumFeasible_meritOrderAlloc {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    {o : ℝ} (ho₀ : 0 ≤ o) (ho₁ : o ≤ ∑ g : Fin n, cap g) :
    IsBoxSumFeasible Finset.univ cap o (meritOrderAlloc cap o) := by
  rw [isBoxSumFeasible_iff]
  refine ⟨fun g _ ↦ ⟨meritOrderAlloc_nonneg hcap o g, meritOrderAlloc_le_cap cap o g⟩, ?_⟩
  rw [sum_meritOrderAlloc_eq_min hcap ho₀, min_eq_left ho₁]

/-- Under nonnegative capacities, `meritOrderAlloc cap o` always satisfies `IsMeritOrder cap`. -/
theorem isMeritOrder_meritOrderAlloc {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ g, 0 ≤ cap g)
    (o : ℝ) : IsMeritOrder cap (meritOrderAlloc cap o) := by
  intro g g' hlt hpos
  rw [meritOrderAlloc_def] at hpos ⊢
  have hdiff_pos : 0 < o - prefixCapacity cap g' := by
    have hmax : 0 < max 0 (o - prefixCapacity cap g') := lt_of_lt_of_le hpos (min_le_right _ _)
    rcases le_or_gt (o - prefixCapacity cap g') 0 with hle | hlt'
    · rw [max_eq_left hle] at hmax
      exact absurd hmax (lt_irrefl 0)
    · exact hlt'
  have hprefix := prefixCapacity_add_cap_le_prefixCapacity hcap hlt
  have hcap_le : cap g ≤ max 0 (o - prefixCapacity cap g) := by
    refine le_trans ?_ (le_max_right _ _)
    linarith
  exact min_eq_left hcap_le

end MeritOrderAlloc

/-! ### Optimality, duality, and uniqueness -/

section OptimalityAndUniqueness

/-- Exact minimum-cost attainment via `BoxMinCost` duality: under nonnegative capacities and
monotone nondecreasing costs `c`, every box-sum feasible merit-order allocation achieves
`boxMinCost Finset.univ c cap o`. -/
theorem sum_mul_eq_boxMinCost_of_isMeritOrder {n : ℕ} {c cap p : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hc : Monotone c) (hp : IsBoxSumFeasible Finset.univ cap o p)
    (hm : IsMeritOrder cap p) :
    ∑ g : Fin n, c g * p g = boxMinCost Finset.univ c cap o := by
  set S : Finset (Fin n) := Finset.univ.filter (fun g ↦ 0 < p g)
  by_cases hS : S.Nonempty
  · let gMax : Fin n := S.max' hS
    have hgMax_mem : gMax ∈ S := Finset.max'_mem S hS
    have hgMax_pos : 0 < p gMax := (Finset.mem_filter.mp hgMax_mem).2
    have hline_eq : boxMinLine Finset.univ c cap (c gMax) o = ∑ g : Fin n, c g * p g := by
      rw [boxMinLine_eq_sum_mul_iff (c gMax) hp]
      intro g _
      constructor
      · intro hlt
        have hgt : gMax < g := by
          by_contra hle
          exact absurd (hc (not_lt.mp hle)) (not_le_of_gt hlt)
        have hnot : g ∉ S := fun hgS ↦ not_le_of_gt hgt (Finset.le_max' S g hgS)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hp.nonneg (Finset.mem_univ g))
      · intro hlt
        have hg_lt : g < gMax := by
          by_contra hle
          exact absurd (hc (not_lt.mp hle)) (not_le_of_gt hlt)
        exact hm hg_lt hgMax_pos
    refine le_antisymm ?_ (boxMinCost_le_sum_mul hp)
    rw [← hline_eq]
    exact boxMinLine_le_boxMinCost (Finset.mem_univ gMax) c cap o
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hp0 : ∀ g : Fin n, p g = 0 := by
      intro g
      have hnot : g ∉ S := by rw [hS]; exact Finset.notMem_empty g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hp.nonneg (Finset.mem_univ g))
    have ho0 : o = 0 := by
      rw [← hp.sum_eq]
      exact Finset.sum_eq_zero fun g _ ↦ hp0 g
    rw [ho0, boxMinCost_zero fun g _ ↦ hcap g]
    exact Finset.sum_eq_zero fun g _ ↦ by rw [hp0 g, mul_zero]

/-- Merit-order optimality: under nonnegative capacities and monotone nondecreasing costs `c`, any
box-sum feasible merit-order allocation minimizes the linear objective `∑ g, c g * q g` over all
box-sum feasible allocations `q`. -/
theorem sum_mul_le_of_isBoxSumFeasible_isMeritOrder {n : ℕ} {c cap p q : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hc : Monotone c) (hp : IsBoxSumFeasible Finset.univ cap o p)
    (hm : IsMeritOrder cap p) (hq : IsBoxSumFeasible Finset.univ cap o q) :
    ∑ g : Fin n, c g * p g ≤ ∑ g : Fin n, c g * q g := by
  rw [sum_mul_eq_boxMinCost_of_isMeritOrder hcap hc hp hm]
  exact boxMinCost_le_sum_mul hq

/-- Under nonnegative capacities, monotone costs `c`, and `0 ≤ o ≤ ∑ g, cap g`, the canonical
allocation `meritOrderAlloc cap o` achieves `boxMinCost Finset.univ c cap o`. -/
theorem sum_mul_meritOrderAlloc_eq_boxMinCost {n : ℕ} {c cap : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hc : Monotone c) (ho₀ : 0 ≤ o) (ho₁ : o ≤ ∑ g : Fin n, cap g) :
    ∑ g : Fin n, c g * meritOrderAlloc cap o g = boxMinCost Finset.univ c cap o :=
  sum_mul_eq_boxMinCost_of_isMeritOrder hcap hc
    (isBoxSumFeasible_meritOrderAlloc hcap ho₀ ho₁) (isMeritOrder_meritOrderAlloc hcap o)

/-- Uniqueness against the canonical greedy allocation: under nonnegative capacities, any box-sum
feasible merit-order allocation equals `meritOrderAlloc cap o`. -/
theorem eq_meritOrderAlloc_of_isBoxSumFeasible_isMeritOrder {n : ℕ} {cap p : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hp : IsBoxSumFeasible Finset.univ cap o p)
    (hm : IsMeritOrder cap p) :
    p = meritOrderAlloc cap o := by
  ext g
  rw [meritOrderAlloc_def]
  have hmem_g : g ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ g
  by_cases htail : ∃ g' : Fin n, g < g' ∧ 0 < p g'
  · obtain ⟨g', hlt, hpos⟩ := htail
    have hpg : p g = cap g := hm hlt hpos
    have hprev : ∀ h ∈ Finset.univ.filter (· < g), p h = cap h := fun h hh ↦
      hm (lt_trans (Finset.mem_filter.mp hh).2 hlt) hpos
    have hsum_le : ∑ h ∈ Finset.univ.filter (· < g), p h + p g + p g' ≤ o := by
      have hdisj_g : g ∉ Finset.univ.filter (· < g) := by simp
      have hsub1 : insert g (Finset.univ.filter (· < g)) ⊆ Finset.univ.filter (· < g') := by
        intro h hh
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        rcases hh with rfl | hh'
        · exact hlt
        · exact lt_trans hh' hlt
      have hnot_g' : g' ∉ insert g (Finset.univ.filter (· < g)) := fun hm' ↦ by
        exact (lt_irrefl g') (Finset.mem_filter.mp (hsub1 hm')).2
      have hsub2 : insert g' (insert g (Finset.univ.filter (· < g))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← hp.sum_eq]
      calc ∑ h ∈ Finset.univ.filter (· < g), p h + p g + p g'
          = ∑ h ∈ insert g' (insert g (Finset.univ.filter (· < g))), p h := by
            rw [Finset.sum_insert hnot_g', Finset.sum_insert hdisj_g]; ring
        _ ≤ ∑ h : Fin n, p h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun h _ _ ↦ hp.nonneg (Finset.mem_univ h)
    have hsum_eq : ∑ h ∈ Finset.univ.filter (· < g), p h = prefixCapacity cap g := by
      rw [prefixCapacity_def]
      exact Finset.sum_congr rfl hprev
    rw [hsum_eq, hpg] at hsum_le
    have hmax : cap g ≤ max 0 (o - prefixCapacity cap g) :=
      le_trans (by linarith) (le_max_right _ _)
    rw [hpg, min_eq_left hmax]
  · push Not at htail
    have hzero_gt : ∀ h : Fin n, g < h → p h = 0 := fun h hlt ↦
      le_antisymm (htail h hlt) (hp.nonneg (Finset.mem_univ h))
    have hsum_split : ∑ h ∈ Finset.univ.filter (· < g), p h + p g = o := by
      have hsub : (Finset.univ : Finset (Fin n)) =
          insert g (Finset.univ.filter (· < g)) ∪ Finset.univ.filter (g < ·) := by
        ext h
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy h g with hlt | rfl | hgt
        · exact Or.inl (Or.inr hlt)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hgt
      have hdisj1 : Disjoint (insert g (Finset.univ.filter (· < g)))
          (Finset.univ.filter (g < ·)) := by
        rw [Finset.disjoint_left]
        intro h h1 h2
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with rfl | hlt
        · exact lt_irrefl h h2
        · exact lt_asymm hlt h2
      have hdisj2 : g ∉ Finset.univ.filter (· < g) := by simp
      have htail0 : ∑ h ∈ Finset.univ.filter (g < ·), p h = 0 :=
        Finset.sum_eq_zero fun h hh ↦ hzero_gt h (Finset.mem_filter.mp hh).2
      have hsum_eq' : ∑ h : Fin n, p h = ∑ h ∈ Finset.univ.filter (· < g), p h + p g := by
        calc ∑ h : Fin n, p h
            = ∑ h ∈ insert g (Finset.univ.filter (· < g)) ∪ Finset.univ.filter (g < ·), p h := by
              rw [← hsub]
          _ = ∑ h ∈ insert g (Finset.univ.filter (· < g)), p h +
                ∑ h ∈ Finset.univ.filter (g < ·), p h := Finset.sum_union hdisj1
          _ = (p g + ∑ h ∈ Finset.univ.filter (· < g), p h) + 0 := by
              rw [Finset.sum_insert hdisj2, htail0]
          _ = ∑ h ∈ Finset.univ.filter (· < g), p h + p g := by ring
      rw [← hp.sum_eq, hsum_eq']
    rcases eq_or_lt_of_le (hp.nonneg hmem_g) with hpg0 | hpg_pos
    · have hle_pref : ∑ h ∈ Finset.univ.filter (· < g), p h ≤ prefixCapacity cap g := by
        rw [prefixCapacity_def]
        exact Finset.sum_le_sum fun h _ ↦ hp.le_cap (Finset.mem_univ h)
      have ho_le : o ≤ prefixCapacity cap g := by linarith
      rw [max_eq_left (sub_nonpos.mpr ho_le), min_eq_right (hcap g), ← hpg0]
    · have hprev : ∀ h ∈ Finset.univ.filter (· < g), p h = cap h := fun h hh ↦
        hm (Finset.mem_filter.mp hh).2 hpg_pos
      have hsum_eq : ∑ h ∈ Finset.univ.filter (· < g), p h = prefixCapacity cap g := by
        rw [prefixCapacity_def]
        exact Finset.sum_congr rfl hprev
      have hp_eq : p g = o - prefixCapacity cap g := by linarith
      have hle_cap : p g ≤ cap g := hp.le_cap hmem_g
      rw [← hp_eq, max_eq_right (hp.nonneg hmem_g), min_eq_right hle_cap]

/-- Uniqueness of box-sum feasible merit-order allocations: under nonnegative capacities, any two
allocations satisfying `IsBoxSumFeasible Finset.univ cap o` and `IsMeritOrder cap` are equal. -/
theorem eq_of_isBoxSumFeasible_isMeritOrder {n : ℕ} {cap p q : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hp : IsBoxSumFeasible Finset.univ cap o p)
    (hmp : IsMeritOrder cap p) (hq : IsBoxSumFeasible Finset.univ cap o q)
    (hmq : IsMeritOrder cap q) :
    p = q := by
  rw [eq_meritOrderAlloc_of_isBoxSumFeasible_isMeritOrder hcap hp hmp,
    eq_meritOrderAlloc_of_isBoxSumFeasible_isMeritOrder hcap hq hmq]

private lemma eq_of_prefix_le_of_sum_eq_of_strictMono :
    ∀ {n : ℕ} {c p q : Fin n → ℝ},
      StrictMono c →
      (∀ g : Fin n, ∑ h ∈ Finset.univ.filter (· ≤ g), p h ≤
        ∑ h ∈ Finset.univ.filter (· ≤ g), q h) →
      ∑ g : Fin n, p g = ∑ g : Fin n, q g →
      ∑ g : Fin n, c g * p g ≤ ∑ g : Fin n, c g * q g →
      p = q
  | 0, _, _, _, _, _, _, _ => funext fun g ↦ Fin.elim0 g
  | 1, _, p, q, _, _, hsum, _ => by
    ext g
    fin_cases g
    simpa [Fin.sum_univ_one] using hsum
  | m + 2, c, p, q, hc, hpref, hsum, hcost => by
    let δ : ℝ := q 0 - p 0
    have h0_le : p 0 ≤ q 0 := by
      have hfilt0 : (Finset.univ.filter (· ≤ (0 : Fin (m + 2)))) = {0} := by
        ext h
        simp
      have h0 := hpref 0
      rwa [hfilt0, Finset.sum_singleton, Finset.sum_singleton] at h0
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr h0_le
    let c' : Fin (m + 1) → ℝ := fun i ↦ c i.succ
    let p' : Fin (m + 1) → ℝ := fun i ↦ p i.succ
    let q' : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then q 1 + δ else q i.succ
    have hc' : StrictMono c' := fun i j hij ↦ hc (Fin.succ_lt_succ_iff.mpr hij)
    have hfilter_succ : ∀ i : Fin (m + 1),
        Finset.univ.filter (· ≤ i.succ) =
          insert (0 : Fin (m + 2))
            ((Finset.univ.filter (· ≤ i)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
      intro i
      ext h
      refine Fin.cases ?_ (fun j ↦ ?_) h
      · simp
      · simp [Fin.succ_le_succ_iff, Fin.succ_ne_zero]
    have hfilter_0_notmem : ∀ i : Fin (m + 1),
        (0 : Fin (m + 2)) ∉
          (Finset.univ.filter (· ≤ i)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      intro i hm
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hm
      obtain ⟨j, _, hj⟩ := hm
      exact Fin.succ_ne_zero j hj
    have hq'_sum_filter : ∀ i : Fin (m + 1),
        ∑ j ∈ Finset.univ.filter (· ≤ i), q' j =
          ∑ j ∈ Finset.univ.filter (· ≤ i), q j.succ + δ := by
      intro i
      have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.filter (· ≤ i) := by simp
      rw [← Finset.add_sum_erase _ q' h0mem, ← Finset.add_sum_erase _ (fun j ↦ q j.succ) h0mem]
      have hrest : ∑ j ∈ (Finset.univ.filter (· ≤ i)).erase 0, q' j =
          ∑ j ∈ (Finset.univ.filter (· ≤ i)).erase 0, q j.succ :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [q', (Finset.mem_erase.mp hj).1]
      rw [hrest]
      simp only [q', ↓reduceIte]
      change q 1 + δ + _ = q (0 : Fin (m + 1)).succ + _ + δ
      have hsucc0 : (0 : Fin (m + 1)).succ = 1 := rfl
      rw [hsucc0]
      ring
    have hpref' : ∀ i : Fin (m + 1),
        ∑ j ∈ Finset.univ.filter (· ≤ i), p' j ≤
          ∑ j ∈ Finset.univ.filter (· ≤ i), q' j := by
      intro i
      have hi := hpref i.succ
      rw [hfilter_succ i, Finset.sum_insert (hfilter_0_notmem i),
        Finset.sum_insert (hfilter_0_notmem i), Finset.sum_map, Finset.sum_map] at hi
      simp only [Function.Embedding.coeFn_mk] at hi
      rw [hq'_sum_filter i]
      change ∑ x ∈ Finset.univ.filter (· ≤ i), p x.succ ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i), q j.succ + δ
      linarith
    have hsum' : ∑ i : Fin (m + 1), p' i = ∑ i : Fin (m + 1), q' i := by
      have huniv : (Finset.univ : Finset (Fin (m + 1))) = Finset.univ.filter (· ≤ Fin.last m) := by
        ext i; simp [Fin.le_last]
      rw [Fin.sum_univ_succ p, Fin.sum_univ_succ q] at hsum
      rw [huniv, hq'_sum_filter (Fin.last m), ← huniv]
      change ∑ i : Fin (m + 1), p i.succ = ∑ i : Fin (m + 1), q i.succ + δ
      linarith
    have hcost_q' : ∑ i : Fin (m + 1), c' i * q' i =
        ∑ i : Fin (m + 1), c i.succ * q i.succ + c 1 * δ := by
      have h0mem : (0 : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ (fun i ↦ c' i * q' i) h0mem,
        ← Finset.add_sum_erase _ (fun i ↦ c i.succ * q i.succ) h0mem]
      have hrest : ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, c' i * q' i =
          ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, c i.succ * q i.succ :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [c', q', (Finset.mem_erase.mp hi).1]
      rw [hrest]
      simp only [c', q', ↓reduceIte]
      have hsucc0 : (0 : Fin (m + 1)).succ = 1 := rfl
      rw [hsucc0]
      ring
    have hc01 : c 0 < c 1 := hc (Fin.lt_def.mpr Nat.zero_lt_one)
    have hcost_diff : ∑ g : Fin (m + 2), c g * p g - ∑ g : Fin (m + 2), c g * q g =
        (c 1 - c 0) * δ + (∑ i : Fin (m + 1), c' i * p' i - ∑ i : Fin (m + 1), c' i * q' i) := by
      rw [Fin.sum_univ_succ (fun g ↦ c g * p g), Fin.sum_univ_succ (fun g ↦ c g * q g)]
      change c 0 * p 0 + ∑ i : Fin (m + 1), c' i * p' i -
        (c 0 * q 0 + ∑ i : Fin (m + 1), c i.succ * q i.succ) = _
      linarith [hcost_q']
    have hcost_le' : ∑ i : Fin (m + 1), c' i * p' i ≤ ∑ i : Fin (m + 1), c' i * q' i := by
      have hnonneg : 0 ≤ (c 1 - c 0) * δ := mul_nonneg (sub_nonneg.mpr hc01.le) hδ0
      linarith
    have hpq' : p' = q' := eq_of_prefix_le_of_sum_eq_of_strictMono hc' hpref' hsum' hcost_le'
    have hδ0_eq : δ = 0 := by
      have heq_cost : ∑ i : Fin (m + 1), c' i * p' i = ∑ i : Fin (m + 1), c' i * q' i := by
        rw [hpq']
      have hmul0 : (c 1 - c 0) * δ ≤ 0 := by linarith
      have hmul0' : (c 1 - c 0) * δ = 0 :=
        le_antisymm hmul0 (mul_nonneg (sub_nonneg.mpr hc01.le) hδ0)
      exact (mul_eq_zero.mp hmul0').resolve_left (sub_ne_zero.mpr hc01.ne')
    have hp0_eq : p 0 = q 0 := by linarith
    ext g
    refine Fin.cases hp0_eq (fun i ↦ ?_) g
    have hi := congrFun hpq' i
    by_cases hi0 : i = 0
    · subst hi0
      simpa [p', q', hδ0_eq] using hi
    · simpa [p', q', hi0] using hi

/-- Converse optimality under strictly increasing costs: under nonnegative capacities and
`StrictMono c`, any box-sum feasible allocation `p` minimizing `∑ g, c g * q g` over all box-sum
feasible allocations must satisfy `IsMeritOrder cap p`. -/
theorem isMeritOrder_of_sum_mul_le_of_strictMono {n : ℕ} {c cap p : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hc : StrictMono c) (hp : IsBoxSumFeasible Finset.univ cap o p)
    (hopt : ∀ q, IsBoxSumFeasible Finset.univ cap o q →
      ∑ g : Fin n, c g * p g ≤ ∑ g : Fin n, c g * q g) :
    IsMeritOrder cap p := by
  let m := meritOrderAlloc cap o
  have hm_feas : IsBoxSumFeasible Finset.univ cap o m :=
    isBoxSumFeasible_meritOrderAlloc hcap hp.load_nonneg hp.load_le_sum_cap
  have hm_merit : IsMeritOrder cap m := isMeritOrder_meritOrderAlloc hcap o
  have hpref : ∀ g : Fin n, ∑ h ∈ Finset.univ.filter (· ≤ g), p h ≤
      ∑ h ∈ Finset.univ.filter (· ≤ g), m h := by
    intro g
    by_cases hgn : g.val + 1 < n
    · let g' : Fin n := ⟨g.val + 1, hgn⟩
      have hfilt : Finset.univ.filter (· ≤ g) = Finset.univ.filter (· < g') := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, g']
        omega
      rw [hfilt, sum_filter_lt_meritOrderAlloc hcap hp.load_nonneg g', le_min_iff]
      constructor
      · rw [← hp.sum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun h _ _ ↦ hp.nonneg (Finset.mem_univ h)
      · rw [prefixCapacity_def]
        exact Finset.sum_le_sum fun h _ ↦ hp.le_cap (Finset.mem_univ h)
    · have huniv : Finset.univ.filter (· ≤ g) = Finset.univ := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
        have := h.isLt
        omega
      rw [huniv, hp.sum_eq, hm_feas.sum_eq]
  have hsum : ∑ g : Fin n, p g = ∑ g : Fin n, m g := by
    rw [hp.sum_eq, hm_feas.sum_eq]
  have hpeq : p = m :=
    eq_of_prefix_le_of_sum_eq_of_strictMono hc hpref hsum (hopt m hm_feas)
  rw [hpeq]
  exact hm_merit

/-- Minimizer equivalence for `IsMinOn` in terms of `IsMeritOrder`: under nonnegative capacities
and strictly increasing costs `c`, a box-sum feasible allocation `p` minimizes the linear cost on
the feasible box-sum set if and only if `IsMeritOrder cap p`. -/
theorem isMinOn_boxSum_iff_isMeritOrder {n : ℕ} {c cap p : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hc : StrictMono c) (hp : IsBoxSumFeasible Finset.univ cap o p) :
    IsMinOn (fun q ↦ ∑ g : Fin n, c g * q g) {q | IsBoxSumFeasible Finset.univ cap o q} p ↔
      IsMeritOrder cap p := by
  constructor
  · intro hmin
    exact isMeritOrder_of_sum_mul_le_of_strictMono hcap hc hp fun q hq ↦
      hmin (Set.mem_ofPred_eq.mpr hq)
  · intro hmerit q hq
    exact sum_mul_le_of_isBoxSumFeasible_isMeritOrder hcap hc.monotone hp hmerit
      (Set.mem_ofPred_eq.mp hq)

/-- Minimizer equivalence for `IsMinOn` in terms of the canonical allocation `meritOrderAlloc`:
under nonnegative capacities and strictly increasing costs `c`, a box-sum feasible allocation `p`
minimizes the linear cost on the feasible box-sum set if and only if `p = meritOrderAlloc cap o`.
-/
theorem isMinOn_boxSum_iff_eq_meritOrderAlloc {n : ℕ} {c cap p : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hc : StrictMono c) (hp : IsBoxSumFeasible Finset.univ cap o p) :
    IsMinOn (fun q ↦ ∑ g : Fin n, c g * q g) {q | IsBoxSumFeasible Finset.univ cap o q} p ↔
      p = meritOrderAlloc cap o := by
  rw [isMinOn_boxSum_iff_isMeritOrder hcap hc hp]
  constructor
  · intro hm
    exact eq_meritOrderAlloc_of_isBoxSumFeasible_isMeritOrder hcap hp hm
  · rintro rfl
    exact isMeritOrder_meritOrderAlloc hcap o

end OptimalityAndUniqueness

/-! ### Binary stairstep MILP reformulation -/

section MeritOrderMILP

/-- Binary stairstep mixed-integer linear programming (MILP) reformulation of box-constrained
merit-order allocation: `(p, u)` satisfies aggregate load `∑ g, p g = o`, binary cumulative
saturation indicators `IsBinary (u g)` with monotone stairstep `u g ≤ u (g - 1)`, lower forcing
`u g * cap g ≤ p g`, and upper gating `p g ≤ u (g - 1) * cap g` (with `1 * cap 0` at `g = 0`).
-/
def IsMeritOrderMILP {n : ℕ} (cap : Fin n → ℝ) (o : ℝ) (p u : Fin n → ℝ) : Prop :=
  ∑ g, p g = o ∧
  (∀ g, IsBinary (u g)) ∧
  (∀ g, u g * cap g ≤ p g) ∧
  (∀ g : Fin n, p g ≤
    (if h : 0 < g.val then u ⟨g.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) g.isLt⟩
      else 1) * cap g) ∧
  (∀ g : Fin n, (h : 0 < g.val) →
    u g ≤ u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩)

/-- Definitional equality for `IsMeritOrderMILP`. -/
theorem isMeritOrderMILP_def {n : ℕ} (cap : Fin n → ℝ) (o : ℝ) (p u : Fin n → ℝ) :
    IsMeritOrderMILP cap o p u =
      (∑ g, p g = o ∧
      (∀ g, IsBinary (u g)) ∧
      (∀ g, u g * cap g ≤ p g) ∧
      (∀ g : Fin n, p g ≤
        (if h : 0 < g.val then u ⟨g.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) g.isLt⟩
          else 1) * cap g) ∧
      (∀ g : Fin n, (h : 0 < g.val) →
        u g ≤ u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩)) := rfl

/-- Logical equivalence unfolding `IsMeritOrderMILP`. -/
@[simp, grind =]
theorem isMeritOrderMILP_iff {n : ℕ} (cap : Fin n → ℝ) (o : ℝ) (p u : Fin n → ℝ) :
    IsMeritOrderMILP cap o p u ↔
      ∑ g, p g = o ∧
      (∀ g, IsBinary (u g)) ∧
      (∀ g, u g * cap g ≤ p g) ∧
      (∀ g : Fin n, p g ≤
        (if h : 0 < g.val then u ⟨g.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) g.isLt⟩
          else 1) * cap g) ∧
      (∀ g : Fin n, (h : 0 < g.val) →
        u g ≤ u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩) := Iff.rfl

/-- Total-load projection of `IsMeritOrderMILP`. -/
theorem IsMeritOrderMILP.sum_eq {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) : ∑ g, p g = o :=
  h.1

/-- Binary-indicator projection of `IsMeritOrderMILP`. -/
theorem IsMeritOrderMILP.isBinary {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) (g : Fin n) : IsBinary (u g) :=
  h.2.1 g

/-- Lower capacity-forcing projection of `IsMeritOrderMILP`. -/
theorem IsMeritOrderMILP.mul_cap_le {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) (g : Fin n) : u g * cap g ≤ p g :=
  h.2.2.1 g

/-- Nonnegativity of `p g` under `IsMeritOrderMILP` and nonnegative capacities. -/
theorem IsMeritOrderMILP.zero_le {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) (hcap : ∀ g, 0 ≤ cap g) (g : Fin n) : 0 ≤ p g :=
  le_trans (mul_nonneg (h.isBinary g).nonneg (hcap g)) (h.mul_cap_le g)

/-- Upper capacity bound `p g ≤ cap g` under `IsMeritOrderMILP` and nonnegative capacities. -/
theorem IsMeritOrderMILP.le_cap {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) (hcap : ∀ g, 0 ≤ cap g) (g : Fin n) : p g ≤ cap g := by
  have hle1 : (if hpos : 0 < g.val then
      u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩ else 1) ≤ 1 := by
    split_ifs with hpos
    · exact (h.isBinary _).le_one
    · exact le_rfl
  exact le_trans (h.2.2.2.1 g) (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (hcap g))

/-- Stairstep predecessor inequality `u g ≤ u ⟨g.val - 1, _⟩` for `0 < g.val`. -/
theorem IsMeritOrderMILP.le_prev {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) {g : Fin n} (hg : 0 < g.val) :
    u g ≤ u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩ :=
  h.2.2.2.2 g hg

/-- Upper gating inequality `p g ≤ u ⟨g.val - 1, _⟩ * cap g` for `0 < g.val`. -/
theorem IsMeritOrderMILP.le_prev_mul_cap {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) {g : Fin n} (hg : 0 < g.val) :
    p g ≤ u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩ * cap g := by
  have h4 := h.2.2.2.1 g
  simpa only [hg, ↓reduceDIte] using h4

/-- Antitonicity of the binary stairstep indicators: `g ≤ g'` implies `u g' ≤ u g`. -/
theorem IsMeritOrderMILP.u_le_of_le {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) {g g' : Fin n} (hle : g ≤ g') : u g' ≤ u g := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hle)
  induction d generalizing g' with
  | zero =>
    have heq : g' = g := Fin.ext (by omega)
    subst heq
    exact le_rfl
  | succ d ih =>
    have hg'_pos : 0 < g'.val := by omega
    let prev : Fin n := ⟨g'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g'.isLt⟩
    have hprev_le : g.val ≤ prev.val := by simp [prev]; omega
    have hprev_eq : prev.val = g.val + d := by simp [prev]; omega
    exact le_trans (h.le_prev hg'_pos) (ih hprev_le hprev_eq)

/-- Every MILP-feasible allocation `p` is box-sum feasible under nonnegative capacities. -/
theorem IsMeritOrderMILP.isBoxSumFeasible {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) (hcap : ∀ g, 0 ≤ cap g) :
    IsBoxSumFeasible Finset.univ cap o p :=
  ⟨fun g _ ↦ ⟨h.zero_le hcap g, h.le_cap hcap g⟩, h.sum_eq⟩

/-- Every MILP-feasible allocation `p` satisfies `IsMeritOrder cap p` under nonnegative capacities.
-/
theorem IsMeritOrderMILP.isMeritOrder {n : ℕ} {cap : Fin n → ℝ} {o : ℝ} {p u : Fin n → ℝ}
    (h : IsMeritOrderMILP cap o p u) (hcap : ∀ g, 0 ≤ cap g) :
    IsMeritOrder cap p := by
  intro g g' hlt hpos
  have hg'_pos : 0 < g'.val := lt_of_le_of_lt (Nat.zero_le _) hlt
  let prev : Fin n := ⟨g'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g'.isLt⟩
  have hgate : p g' ≤ u prev * cap g' := h.le_prev_mul_cap hg'_pos
  have huprev_ne : u prev ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hgate
    exact not_lt_of_ge hgate hpos
  have huprev_one : u prev = 1 := (h.isBinary prev).eq_one_of_ne_zero huprev_ne
  have hg_le_prev : g ≤ prev := by
    rw [Fin.le_def]
    have hlt_val : g.val < g'.val := hlt
    simp only [prev]
    omega
  have hug_ge : 1 ≤ u g := huprev_one ▸ h.u_le_of_le hg_le_prev
  have hug_one : u g = 1 := le_antisymm (h.isBinary g).le_one hug_ge
  have hlower : cap g ≤ p g := by
    have hm := h.mul_cap_le g
    rwa [hug_one, one_mul] at hm
  exact le_antisymm (h.le_cap hcap g) hlower

/-- Cumulative binary saturation indicator for `p` against `cap`: evaluates to `1` if every item
`h ≤ g` operates at full capacity (`p h = cap h`), and `0` otherwise. Using the cumulative
prefix condition avoids violations of `u g ≤ u (g - 1)` at zero-capacity items `cap g = 0`. -/
noncomputable def meritOrderBinaryIndicator {n : ℕ} (cap p : Fin n → ℝ) (g : Fin n) : ℝ := by
  classical
  exact if ∀ h : Fin n, h ≤ g → p h = cap h then 1 else 0

/-- Definitional unfolding lemma for `meritOrderBinaryIndicator`. -/
theorem meritOrderBinaryIndicator_def {n : ℕ} (cap p : Fin n → ℝ) (g : Fin n) :
    meritOrderBinaryIndicator cap p g =
      (by classical exact if ∀ h : Fin n, h ≤ g → p h = cap h then 1 else 0) := rfl

/-- `meritOrderBinaryIndicator cap p g` is always binary (`0` or `1`). -/
theorem isBinary_meritOrderBinaryIndicator {n : ℕ} (cap p : Fin n → ℝ) (g : Fin n) :
    IsBinary (meritOrderBinaryIndicator cap p g) := by
  classical
  rw [meritOrderBinaryIndicator_def]
  exact isBinary_ite _

/-- `meritOrderBinaryIndicator cap p g = 1` if and only if every `h ≤ g` satisfies `p h = cap h`.
-/
@[simp, grind =]
theorem meritOrderBinaryIndicator_eq_one_iff {n : ℕ} (cap p : Fin n → ℝ) (g : Fin n) :
    meritOrderBinaryIndicator cap p g = 1 ↔ ∀ h : Fin n, h ≤ g → p h = cap h := by
  classical
  rw [meritOrderBinaryIndicator_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hall ↦ absurd hall h⟩

/-- `meritOrderBinaryIndicator cap p g = 0` if and only if some `h ≤ g` has `p h ≠ cap h`. -/
@[simp, grind =]
theorem meritOrderBinaryIndicator_eq_zero_iff {n : ℕ} (cap p : Fin n → ℝ) (g : Fin n) :
    meritOrderBinaryIndicator cap p g = 0 ↔ ∃ h : Fin n, h ≤ g ∧ p h ≠ cap h := by
  classical
  rw [meritOrderBinaryIndicator_def]
  split_ifs with h
  · constructor
    · intro h10; norm_num at h10
    · rintro ⟨k, hk, hne⟩; exact absurd (h k hk) hne
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Equivalence between the binary stairstep MILP system and box-sum feasible merit-order
allocations under nonnegative capacities. -/
theorem exists_isMeritOrderMILP_iff {n : ℕ} {cap p : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) :
    (∃ u, IsMeritOrderMILP cap o p u) ↔
      IsBoxSumFeasible Finset.univ cap o p ∧ IsMeritOrder cap p := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨hu.isBoxSumFeasible hcap, hu.isMeritOrder hcap⟩
  · rintro ⟨hfeas, hmerit⟩
    refine ⟨meritOrderBinaryIndicator cap p, hfeas.sum_eq,
      fun g ↦ isBinary_meritOrderBinaryIndicator cap p g, fun g ↦ ?_, fun g ↦ ?_, fun g hg ↦ ?_⟩
    · rcases isBinary_meritOrderBinaryIndicator cap p g with hz | ho
      · rw [hz, zero_mul]
        exact hfeas.nonneg (Finset.mem_univ g)
      · rw [ho, one_mul]
        have hfull := (meritOrderBinaryIndicator_eq_one_iff cap p g).mp ho g le_rfl
        exact hfull.ge
    · split_ifs with hg
      · let prev : Fin n := ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩
        rcases isBinary_meritOrderBinaryIndicator cap p prev with hz | ho
        · rw [hz, zero_mul]
          obtain ⟨h, hh_le, hh_ne⟩ := (meritOrderBinaryIndicator_eq_zero_iff cap p prev).mp hz
          have hlt : h < g := by
            rw [Fin.lt_def]
            have hle_val : h.val ≤ prev.val := hh_le
            simp only [prev] at hle_val
            omega
          by_contra hpos
          push Not at hpos
          exact hh_ne (hmerit hlt hpos)
        · rw [ho, one_mul]
          exact hfeas.le_cap (Finset.mem_univ g)
      · rw [one_mul]
        exact hfeas.le_cap (Finset.mem_univ g)
    · let prev : Fin n := ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩
      have hprev_le : prev ≤ g := by
        rw [Fin.le_def]
        simp only [prev]
        omega
      rcases isBinary_meritOrderBinaryIndicator cap p g with hz | ho
      · rw [hz]
        exact (isBinary_meritOrderBinaryIndicator cap p prev).nonneg
      · have hfull_g := (meritOrderBinaryIndicator_eq_one_iff cap p g).mp ho
        have hfull_prev : ∀ h : Fin n, h ≤ prev → p h = cap h := fun h hh ↦
          hfull_g h (le_trans hh hprev_le)
        rw [ho, (meritOrderBinaryIndicator_eq_one_iff cap p prev).mpr hfull_prev]

/-- Exact MILP optimality equivalence under strictly increasing costs: for `∀ g, 0 ≤ cap g` and
`StrictMono c`, `p` admits a binary stairstep MILP witness `u` if and only if `p` is box-sum
feasible and minimizes `∑ g, c g * q g` over all box-sum feasible allocations `q`. -/
theorem exists_isMeritOrderMILP_iff_optimal {n : ℕ} {c cap p : Fin n → ℝ} {o : ℝ}
    (hcap : ∀ g, 0 ≤ cap g) (hc : StrictMono c) :
    (∃ u, IsMeritOrderMILP cap o p u) ↔
      IsBoxSumFeasible Finset.univ cap o p ∧
        ∀ q, IsBoxSumFeasible Finset.univ cap o q →
          ∑ g : Fin n, c g * p g ≤ ∑ g : Fin n, c g * q g := by
  rw [exists_isMeritOrderMILP_iff hcap]
  refine and_congr_right fun hp ↦ ?_
  exact ⟨fun hm _ hq ↦ sum_mul_le_of_isBoxSumFeasible_isMeritOrder hcap hc.monotone hp hm hq,
    fun hopt ↦ isMeritOrder_of_sum_mul_le_of_strictMono hcap hc hp hopt⟩

end MeritOrderMILP

/-! ### Non-vacuity, zero-capacity, integrality-gap, and tied-cost witnesses -/

section Witnesses

/-- Zero-capacity block witness on `Fin 3` with `cap = ![10, 0, 10]` and `o = 5`:
`p = meritOrderAlloc cap 5` equals `![5, 0, 0]` and is box-sum feasible and merit-order; the
cumulative indicator `u = meritOrderBinaryIndicator cap p = ![0, 0, 0]` satisfies
`IsMeritOrderMILP cap 5 p u`, whereas the naive local indicator `uNaive g = if p g = cap g then 1
else 0` evaluates to `![0, 1, 0]` and violates the stairstep monotonicity `uNaive 1 ≤ uNaive 0`.
-/
theorem meritOrder_zeroCap_witness :
    let cap : Fin 3 → ℝ := ![10, 0, 10]
    let p : Fin 3 → ℝ := meritOrderAlloc cap 5
    let u : Fin 3 → ℝ := meritOrderBinaryIndicator cap p
    let uNaive : Fin 3 → ℝ := ![0, 1, 0]
    p = ![5, 0, 0] ∧
      IsBoxSumFeasible Finset.univ cap 5 p ∧
      IsMeritOrder cap p ∧
      u = ![0, 0, 0] ∧
      IsMeritOrderMILP cap 5 p u ∧
      (∀ g : Fin 3, uNaive g = if p g = cap g then 1 else 0) ∧
      ¬ IsMeritOrderMILP cap 5 p uNaive := by
  intro cap p u uNaive
  have hcap : ∀ g : Fin 3, 0 ≤ cap g := by
    intro g; fin_cases g <;> norm_num [cap]
  have hpref0 : prefixCapacity cap 0 = 0 := prefixCapacity_zero cap
  have hpref1 : prefixCapacity cap 1 = 10 := by
    change prefixCapacity cap (0 : Fin 2).succ = 10
    rw [prefixCapacity_succ, show (0 : Fin 2).castSucc = 0 from rfl, hpref0]
    norm_num [cap]
  have hpref2 : prefixCapacity cap 2 = 10 := by
    change prefixCapacity cap (1 : Fin 2).succ = 10
    rw [prefixCapacity_succ, show (1 : Fin 2).castSucc = 1 from rfl, hpref1]
    norm_num [cap]
  have hp_eq : p = ![5, 0, 0] := by
    ext g
    fin_cases g
    · change meritOrderAlloc cap 5 0 = 5; rw [meritOrderAlloc_apply, hpref0]; norm_num [cap]
    · change meritOrderAlloc cap 5 1 = 0; rw [meritOrderAlloc_apply, hpref1]; norm_num [cap]
    · change meritOrderAlloc cap 5 2 = 0; rw [meritOrderAlloc_apply, hpref2]; norm_num [cap]
  have hfeas : IsBoxSumFeasible Finset.univ cap 5 p :=
    isBoxSumFeasible_meritOrderAlloc hcap (by norm_num) (by rw [Fin.sum_univ_three]; norm_num [cap])
  have hmerit : IsMeritOrder cap p := isMeritOrder_meritOrderAlloc hcap 5
  have hu_eq : u = ![0, 0, 0] := by
    ext g
    fin_cases g <;>
    · dsimp
      rw [meritOrderBinaryIndicator_eq_zero_iff]
      refine ⟨0, Fin.zero_le _, ?_⟩
      rw [hp_eq]
      norm_num [cap]
  have hmilp : IsMeritOrderMILP cap 5 p u := by
    refine ⟨hfeas.sum_eq, fun g ↦ isBinary_meritOrderBinaryIndicator cap p g, ?_, ?_, ?_⟩
    · intro g; fin_cases g <;> rw [hp_eq, hu_eq] <;> norm_num [cap]
    · intro g; fin_cases g <;> rw [hp_eq, hu_eq] <;> norm_num [cap]
    · intro g hg; fin_cases g <;> rw [hu_eq] <;> norm_num
  have hnaive_eq : ∀ g : Fin 3, uNaive g = if p g = cap g then 1 else 0 := by
    intro g
    fin_cases g <;> rw [hp_eq] <;> simp [uNaive, cap]
  have hnaive_fail : ¬ IsMeritOrderMILP cap 5 p uNaive := by
    intro hbad
    have hstep := hbad.le_prev (g := 1) (by decide)
    norm_num [uNaive] at hstep
  exact ⟨hp_eq, hfeas, hmerit, hu_eq, hmilp, hnaive_eq, hnaive_fail⟩

/-- MILP LP-relaxation integrality gap witness on `Fin 2` with `cap = ![10, 10]`,
`c = ![5, 15]`, and `o = 10`: the fractional pair `p = ![5, 5]`, `u = ![1 / 2, 0]` satisfies
box-sum feasibility, `[0, 1]` bounds on `u`, `u g * cap g ≤ p g`, upper gating, and
stairstep monotonicity `u 1 ≤ u 0`, yet `u 0` is non-binary, `p` fails merit order, and
`∑ g, c g * p g = 100 > 50 = boxMinCost Finset.univ c cap 10`. -/
theorem meritOrder_milp_integrality_gap_witness :
    let cap : Fin 2 → ℝ := ![10, 10]
    let c : Fin 2 → ℝ := ![5, 15]
    let p : Fin 2 → ℝ := ![5, 5]
    let u : Fin 2 → ℝ := ![1 / 2, 0]
    IsBoxSumFeasible Finset.univ cap 10 p ∧
      (∀ g : Fin 2, 0 ≤ u g ∧ u g ≤ 1) ∧
      (∀ g : Fin 2, u g * cap g ≤ p g) ∧
      (∀ g : Fin 2, p g ≤
        (if h : 0 < g.val then u ⟨g.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) g.isLt⟩
          else 1) * cap g) ∧
      (∀ g : Fin 2, (h : 0 < g.val) →
        u g ≤ u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩) ∧
      ¬ IsBinary (u 0) ∧
      ¬ IsMeritOrderMILP cap 10 p u ∧
      ¬ IsMeritOrder cap p ∧
      boxMinCost Finset.univ c cap 10 < ∑ g : Fin 2, c g * p g := by
  intro cap c p u
  have hcap : ∀ g : Fin 2, 0 ≤ cap g := by
    intro g; fin_cases g <;> norm_num [cap]
  have hc : Monotone c := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · norm_num [c]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hfeas : IsBoxSumFeasible Finset.univ cap 10 p := by
    refine ⟨fun g _ ↦ ?_, by rw [Fin.sum_univ_two]; norm_num [p]⟩
    fin_cases g <;> norm_num [cap, p]
  have hu_box : ∀ g : Fin 2, 0 ≤ u g ∧ u g ≤ 1 := by
    intro g; fin_cases g <;> norm_num [u]
  have hlower : ∀ g : Fin 2, u g * cap g ≤ p g := by
    intro g; fin_cases g <;> norm_num [u, cap, p]
  have hupper : ∀ g : Fin 2, p g ≤
      (if h : 0 < g.val then u ⟨g.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) g.isLt⟩
        else 1) * cap g := by
    intro g; fin_cases g <;> norm_num [u, cap, p]
  have hstep : ∀ g : Fin 2, (h : 0 < g.val) →
      u g ≤ u ⟨g.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt⟩ := by
    intro g hg; fin_cases g
    · exact absurd hg (lt_irrefl 0)
    · norm_num [u]
  have hnotbin : ¬ IsBinary (u 0) := by
    rw [isBinary_iff]
    norm_num [u]
  have hnotmilp : ¬ IsMeritOrderMILP cap 10 p u := fun hm ↦ hnotbin (hm.isBinary 0)
  have hnotmerit : ¬ IsMeritOrder cap p := by
    intro hm
    have h0 := hm (by decide : (0 : Fin 2) < 1) (by norm_num [p] : 0 < p 1)
    norm_num [p, cap] at h0
  have hopt_cost : boxMinCost Finset.univ c cap 10 = 50 := by
    have halloc := sum_mul_meritOrderAlloc_eq_boxMinCost (o := 10) hcap hc
      (by norm_num) (by rw [Fin.sum_univ_two]; norm_num [cap])
    have hpref0 : prefixCapacity cap 0 = 0 := prefixCapacity_zero cap
    have hpref1 : prefixCapacity cap 1 = 10 := by
      change prefixCapacity cap (0 : Fin 1).succ = 10
      rw [prefixCapacity_succ, show (0 : Fin 1).castSucc = 0 from rfl, hpref0]
      norm_num [cap]
    rw [← halloc, Fin.sum_univ_two, meritOrderAlloc_apply, meritOrderAlloc_apply, hpref0, hpref1]
    norm_num [c, cap]
  have hgap : boxMinCost Finset.univ c cap 10 < ∑ g : Fin 2, c g * p g := by
    rw [hopt_cost, Fin.sum_univ_two]
    norm_num [c, p]
  exact ⟨hfeas, hu_box, hlower, hupper, hstep, hnotbin, hnotmilp, hnotmerit, hgap⟩

/-- Tied-cost sharpness witness on `Fin 2` with `cap = ![10, 10]`, `c = ![5, 5]`, and `o = 10`:
the allocation `p = ![0, 10]` is box-sum feasible and achieves the global minimum cost
`50 = boxMinCost Finset.univ c cap 10` across all feasible allocations, yet fails `IsMeritOrder`,
differs from `meritOrderAlloc cap 10 = ![10, 0]`, and admits no MILP indicator `u`, showing that
`StrictMono c` cannot be relaxed to `Monotone c` in `isMeritOrder_of_sum_mul_le_of_strictMono` or
`exists_isMeritOrderMILP_iff_optimal`. -/
theorem meritOrder_tied_cost_witness :
    let cap : Fin 2 → ℝ := ![10, 10]
    let c : Fin 2 → ℝ := ![5, 5]
    let p : Fin 2 → ℝ := ![0, 10]
    IsBoxSumFeasible Finset.univ cap 10 p ∧
      (∀ q, IsBoxSumFeasible Finset.univ cap 10 q →
        ∑ g : Fin 2, c g * p g ≤ ∑ g : Fin 2, c g * q g) ∧
      ¬ IsMeritOrder cap p ∧
      p ≠ meritOrderAlloc cap 10 ∧
      ¬ ∃ u, IsMeritOrderMILP cap 10 p u := by
  intro cap c p
  have hcap : ∀ g : Fin 2, 0 ≤ cap g := by
    intro g; fin_cases g <;> norm_num [cap]
  have hfeas : IsBoxSumFeasible Finset.univ cap 10 p := by
    refine ⟨fun g _ ↦ ?_, by rw [Fin.sum_univ_two]; norm_num [p]⟩
    fin_cases g <;> norm_num [cap, p]
  have hopt : ∀ q, IsBoxSumFeasible Finset.univ cap 10 q →
      ∑ g : Fin 2, c g * p g ≤ ∑ g : Fin 2, c g * q g := by
    intro q hq
    have hqsum : q 0 + q 1 = 10 := by
      simpa [Fin.sum_univ_two] using hq.sum_eq
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hq_val : c 0 * q 0 + c 1 * q 1 = 50 := by
      have hc0 : c 0 = 5 := rfl
      have hc1 : c 1 = 5 := rfl
      rw [hc0, hc1]
      linarith
    have hp_val : c 0 * p 0 + c 1 * p 1 = 50 := by norm_num [c, p]
    linarith
  have hnotmerit : ¬ IsMeritOrder cap p := by
    intro hm
    have h0 := hm (by decide : (0 : Fin 2) < 1) (by norm_num [p] : 0 < p 1)
    norm_num [p, cap] at h0
  have hne : p ≠ meritOrderAlloc cap 10 := by
    intro heq
    have h0 := congrFun heq 0
    simp [p, meritOrderAlloc_apply, cap] at h0
  have hnomilp : ¬ ∃ u, IsMeritOrderMILP cap 10 p u := by
    rw [exists_isMeritOrderMILP_iff hcap]
    exact fun ⟨_, hm⟩ ↦ hnotmerit hm
  exact ⟨hfeas, hopt, hnotmerit, hne, hnomilp⟩

end Witnesses

end Optimization
