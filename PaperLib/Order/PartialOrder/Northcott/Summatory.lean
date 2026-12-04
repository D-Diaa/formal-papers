module

public import TauCeti.Order.Northcott.Stieltjes

/-!
# Natural-Fiber Regrouping, Infinite-Series Limits, and Stieltjes Jumps for Northcott Summatories

For a natural-valued Northcott function `N : ι → ℕ`, `TauCeti.Order.Northcott.Basic` and
`TauCeti.Order.Northcott.Stieltjes` introduce the real-cutoff finite carrier `TauCeti.normLE`, the
summatory function `TauCeti.summatory`, and the associated right-continuous Stieltjes function
`TauCeti.summatoryStieltjes`. This module publicly exposes the exact natural-level fiber carriers
`PaperLib.Northcott.natFiberFinset` and fiber sums `PaperLib.Northcott.natFiberSum`, proves the
fiberwise regrouping and interval increment formulas for `TauCeti.summatory` at `AddCommMonoid` and
`AddCommGroup` generality, connects unconditional `HasSum`/`tsum` convergence of `w` with
`Filter.atTop` limits of both `TauCeti.summatory` and ordered partial sums of
`PaperLib.Northcott.natFiberSum` as well as unconditional `HasSum`/`tsum` of
`PaperLib.Northcott.natFiberSum`, and evaluates `(TauCeti.summatoryStieltjes N hw).measure` on
singletons, range-disjoint measurable sets, and `Set.univ`.

## Main declarations

* `PaperLib.Northcott.natFiberFinset`: the finite fiber `{i : ι | N i = n}` as a `Finset ι`.
* `PaperLib.Northcott.normLE_eq_biUnion_Icc_natFiberFinset` and
  `PaperLib.Northcott.normLE_natCast_eq_biUnion_Icc_natFiberFinset`: decomposition of
  `TauCeti.normLE N x` (`0 ≤ x`) and `TauCeti.normLE N (m : ℝ)` into the fibers
  `PaperLib.Northcott.natFiberFinset N n`.
* `PaperLib.Northcott.natFiberSum`: the fiber sum
  `∑ i ∈ PaperLib.Northcott.natFiberFinset N n, w i`.
* `PaperLib.Northcott.summatory_eq_sum_Icc_natFiberSum`,
  `PaperLib.Northcott.summatory_natCast_eq_sum_Icc_natFiberSum`,
  `PaperLib.Northcott.summatory_zero_cutoff`,
  `PaperLib.Northcott.summatory_sub_summatory_eq_sum_Ioc_natFiberSum`,
  `PaperLib.Northcott.summatory_natCast_sub_eq_sum_Ioc_natFiberSum`,
  `PaperLib.Northcott.summatory_natCast_succ_sub_eq_natFiberSum`, and
  `PaperLib.Northcott.summatory_natCast_sub_pred_eq_natFiberSum`: regrouping of
  `TauCeti.summatory` values and real/natural cutoff increments into sums of
  `PaperLib.Northcott.natFiberSum`.
* `PaperLib.Northcott.tendsto_summatory_atTop_of_hasSum`,
  `PaperLib.Northcott.tendsto_sum_Icc_natFiberSum_atTop_of_hasSum`,
  `PaperLib.Northcott.hasSum_natFiberSum_of_hasSum`,
  `PaperLib.Northcott.tendsto_summatory_atTop_tsum`,
  `PaperLib.Northcott.summable_natFiberSum`, and `PaperLib.Northcott.tsum_natFiberSum`: limits of
  `TauCeti.summatory N w` and ordered partial sums of `PaperLib.Northcott.natFiberSum N w` along
  `Filter.atTop`, together with unconditional summation of `PaperLib.Northcott.natFiberSum N w`.
* `PaperLib.Northcott.measure_summatoryStieltjes_singleton_natCast`,
  `PaperLib.Northcott.measure_summatoryStieltjes_eq_zero_of_disjoint_range`,
  `PaperLib.Northcott.measure_summatoryStieltjes_singleton_of_forall_ne`,
  `PaperLib.Northcott.measure_summatoryStieltjes_univ`,
  `PaperLib.Northcott.tsum_ofReal_eq_tsum_ofReal_natFiberSum`,
  `PaperLib.Northcott.measure_summatoryStieltjes_univ_eq_tsum_natFiberSum`,
  `PaperLib.Northcott.measure_summatoryStieltjes_univ_of_summable`, and
  `PaperLib.Northcott.isFiniteMeasure_summatoryStieltjes_of_summable`: singleton jumps, vanishing
  off the range of `N`, and total mass of `(TauCeti.summatoryStieltjes N hw).measure`.
-/

public section

namespace PaperLib.Northcott

open MeasureTheory Filter TauCeti
open scoped Topology

section Fibers

variable {ι : Type*} (N : ι → ℕ) [Northcott N]

/-! ### Natural fibers of a Northcott function -/

/-- The finite fiber `{i : ι | N i = n}` of a natural-valued Northcott function `N : ι → ℕ` at
level `n`, realized by filtering `TauCeti.normLE N (n : ℝ)`. -/
noncomputable def natFiberFinset (n : ℕ) : Finset ι :=
  {i ∈ normLE N (n : ℝ) | N i = n}

/-- Unfolded characterization of `natFiberFinset` as a filter of `TauCeti.normLE N (n : ℝ)`. -/
theorem natFiberFinset_def (n : ℕ) :
    natFiberFinset N n = {i ∈ normLE N (n : ℝ) | N i = n} := by
  rw [natFiberFinset]

/-- An index belongs to `natFiberFinset N n` if and only if `N i = n`. -/
@[simp, grind =]
theorem mem_natFiberFinset {i : ι} {n : ℕ} : i ∈ natFiberFinset N n ↔ N i = n := by
  rw [natFiberFinset_def, Finset.mem_filter, mem_normLE_natCast, and_iff_right_of_imp le_of_eq]

/-- Coercing `natFiberFinset N n` to `Set ι` gives the fiber `{i : ι | N i = n}`. -/
@[simp]
theorem coe_natFiberFinset (n : ℕ) : (natFiberFinset N n : Set ι) = {i : ι | N i = n} := by
  ext i
  simp

/-- Distinct natural fibers of `N` are disjoint as finite sets. -/
theorem pairwiseDisjoint_natFiberFinset :
    (Set.univ : Set ℕ).PairwiseDisjoint (natFiberFinset N) :=
  fun _ _ _ _ hmn ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    hmn (((mem_natFiberFinset N).mp hi₁).symm.trans ((mem_natFiberFinset N).mp hi₂))

/-- For a nonnegative real cutoff `x`, `normLE N x` is the biUnion of the natural fibers
`natFiberFinset N n` over `0 ≤ n ≤ ⌊x⌋₊`. The hypothesis `0 ≤ x` guards against `Nat.floor`
clamping negative cutoffs to `0`. -/
theorem normLE_eq_biUnion_Icc_natFiberFinset [DecidableEq ι] {x : ℝ} (hx : 0 ≤ x) :
    normLE N x = (Finset.Icc 0 ⌊x⌋₊).biUnion (natFiberFinset N) := by
  ext i
  simp only [mem_normLE, Finset.mem_biUnion, Finset.mem_Icc, mem_natFiberFinset, zero_le, true_and]
  exact ⟨fun hi ↦ ⟨N i, Nat.le_floor hi, rfl⟩,
    fun ⟨n, hn, hNi⟩ ↦ hNi ▸ (Nat.le_floor_iff hx).mp hn⟩

/-- At a natural cutoff `m`, `normLE N (m : ℝ)` is the biUnion of the natural fibers
`natFiberFinset N n` over `0 ≤ n ≤ m`. -/
theorem normLE_natCast_eq_biUnion_Icc_natFiberFinset [DecidableEq ι] (m : ℕ) :
    normLE N (m : ℝ) = (Finset.Icc 0 m).biUnion (natFiberFinset N) := by
  rw [normLE_eq_biUnion_Icc_natFiberFinset N (Nat.cast_nonneg m), Nat.floor_natCast]

/-! ### Fiber sums and regrouping of summatory functions -/

/-- The total weight `∑_{N i = n} w i` accumulated over the `n`-th natural fiber of `N`. -/
noncomputable def natFiberSum {M : Type*} [AddCommMonoid M] (w : ι → M) (n : ℕ) : M :=
  ∑ i ∈ natFiberFinset N n, w i

/-- Function-level unfolding equation for `natFiberSum`. -/
theorem natFiberSum_def {M : Type*} [AddCommMonoid M] (w : ι → M) :
    natFiberSum N w = fun n ↦ ∑ i ∈ natFiberFinset N n, w i := by
  ext n
  rw [natFiberSum]

/-- Evaluating `natFiberSum N w` at `n` gives the finite sum of `w` over `natFiberFinset N n`. -/
theorem natFiberSum_apply {M : Type*} [AddCommMonoid M] (w : ι → M) (n : ℕ) :
    natFiberSum N w n = ∑ i ∈ natFiberFinset N n, w i := by
  rw [natFiberSum]

/-- The fiber sum of the zero weight vanishes at every level `n`. -/
@[simp]
theorem natFiberSum_zero {M : Type*} [AddCommMonoid M] (n : ℕ) :
    natFiberSum N (0 : ι → M) n = 0 := by
  simp only [natFiberSum_apply, Pi.zero_apply, Finset.sum_const_zero]

/-- Fiber summation distributes over pointwise addition of weights. -/
theorem natFiberSum_add {M : Type*} [AddCommMonoid M] (w₁ w₂ : ι → M) (n : ℕ) :
    natFiberSum N (w₁ + w₂) n = natFiberSum N w₁ n + natFiberSum N w₂ n := by
  simp only [natFiberSum_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- Fiber summation commutes with distributive scalar multiplication on weights. -/
theorem natFiberSum_smul {R M : Type*} [AddCommMonoid M] [DistribSMul R M]
    (c : R) (w : ι → M) (n : ℕ) :
    natFiberSum N (c • w) n = c • natFiberSum N w n := by
  simp only [natFiberSum_apply, Pi.smul_apply, Finset.smul_sum]

/-- Twisting a weight on the right by a function `g : ℕ → R` of `N i` multiplies the `n`-th fiber
sum on the right by `g n`. -/
theorem natFiberSum_mul_twist {R : Type*} [NonUnitalNonAssocSemiring R]
    (w : ι → R) (g : ℕ → R) (n : ℕ) :
    natFiberSum N (fun i ↦ w i * g (N i)) n = natFiberSum N w n * g n := by
  rw [natFiberSum_apply, natFiberSum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(mem_natFiberFinset N).mp hi]

/-- For a nonnegative real cutoff `x`, `summatory N w x` equals the partial sum of `natFiberSum N w`
over `Finset.Icc 0 ⌊x⌋₊`. -/
theorem summatory_eq_sum_Icc_natFiberSum {M : Type*} [AddCommMonoid M] (w : ι → M)
    {x : ℝ} (hx : 0 ≤ x) :
    summatory N w x = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, natFiberSum N w n := by
  have hmaps : ∀ i ∈ normLE N x, N i ∈ Finset.Icc 0 ⌊x⌋₊ := fun i hi ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ((mem_normLE N).mp hi)⟩
  rw [summatory_apply, ← Finset.sum_fiberwise_of_maps_to hmaps w]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [natFiberSum_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  rw [Finset.mem_filter, mem_normLE, mem_natFiberFinset]
  exact ⟨And.right, fun hNi ↦ ⟨hNi ▸ le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2)
    (Nat.floor_le hx), hNi⟩⟩

/-- At a natural cutoff `m`, `summatory N w (m : ℝ)` equals the partial sum of `natFiberSum N w`
over `Finset.Icc 0 m`. -/
theorem summatory_natCast_eq_sum_Icc_natFiberSum {M : Type*} [AddCommMonoid M] (w : ι → M)
    (m : ℕ) :
    summatory N w (m : ℝ) = ∑ n ∈ Finset.Icc 0 m, natFiberSum N w n := by
  rw [summatory_eq_sum_Icc_natFiberSum N w (Nat.cast_nonneg m), Nat.floor_natCast]

/-- At cutoff `0`, `summatory N w 0` equals the level-`0` fiber sum `natFiberSum N w 0`. -/
theorem summatory_zero_cutoff {M : Type*} [AddCommMonoid M] (w : ι → M) :
    summatory N w 0 = natFiberSum N w 0 := by
  simpa only [Nat.cast_zero, Finset.Icc_self, Finset.sum_singleton] using
    summatory_natCast_eq_sum_Icc_natFiberSum N w 0

/-- For cutoffs `0 ≤ a ≤ b`, the increment `summatory N w b - summatory N w a` equals the sum of
`natFiberSum N w` over `Finset.Ioc ⌊a⌋₊ ⌊b⌋₊`. -/
theorem summatory_sub_summatory_eq_sum_Ioc_natFiberSum {M : Type*} [AddCommGroup M]
    (w : ι → M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    summatory N w b - summatory N w a = ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, natFiberSum N w n := by
  have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have hdisj : Disjoint (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) (Finset.Icc 0 ⌊a⌋₊) :=
    Finset.disjoint_left.mpr fun _ hn hn' ↦
      (Finset.mem_Ioc.mp hn).1.not_ge (Finset.mem_Icc.mp hn').2
  have hunion : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ∪ Finset.Icc 0 ⌊a⌋₊ = Finset.Icc 0 ⌊b⌋₊ := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [summatory_eq_sum_Icc_natFiberSum N w (ha.trans hab),
    summatory_eq_sum_Icc_natFiberSum N w ha, sub_eq_iff_eq_add, ← Finset.sum_union hdisj, hunion]

/-- For natural cutoffs `m ≤ k`, the increment `summatory N w (k : ℝ) - summatory N w (m : ℝ)`
equals the sum of `natFiberSum N w` over `Finset.Ioc m k`. -/
theorem summatory_natCast_sub_eq_sum_Ioc_natFiberSum {M : Type*} [AddCommGroup M] (w : ι → M)
    {m k : ℕ} (hmk : m ≤ k) :
    summatory N w (k : ℝ) - summatory N w (m : ℝ) = ∑ n ∈ Finset.Ioc m k, natFiberSum N w n := by
  rw [summatory_sub_summatory_eq_sum_Ioc_natFiberSum N w (Nat.cast_nonneg m)
    (Nat.cast_le.mpr hmk), Nat.floor_natCast, Nat.floor_natCast]

/-- Advancing the natural cutoff from `n` to `n + 1` increments `summatory N w` by the single fiber
sum `natFiberSum N w (n + 1)`. -/
theorem summatory_natCast_succ_sub_eq_natFiberSum {M : Type*} [AddCommGroup M] (w : ι → M)
    (n : ℕ) :
    summatory N w ((n + 1 : ℕ) : ℝ) - summatory N w (n : ℝ) = natFiberSum N w (n + 1) := by
  rw [summatory_natCast_sub_eq_sum_Ioc_natFiberSum N w (Nat.le_succ n), Nat.Ioc_succ_singleton,
    Finset.sum_singleton]

/-- For every `n : ℕ`, the unit increment `summatory N w (n : ℝ) - summatory N w ((n : ℝ) - 1)`
equals `natFiberSum N w n`, including at `n = 0` where `summatory N w (-1) = 0`. -/
theorem summatory_natCast_sub_pred_eq_natFiberSum {M : Type*} [AddCommGroup M] (w : ι → M)
    (n : ℕ) :
    summatory N w (n : ℝ) - summatory N w ((n : ℝ) - 1) = natFiberSum N w n := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_sub, summatory_eq_zero_of_neg N neg_one_lt_zero w, sub_zero,
      summatory_zero_cutoff]
  · have hpred : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by rw [Nat.cast_succ, add_sub_cancel_right]
    rw [hpred, summatory_natCast_succ_sub_eq_natFiberSum]

/-! ### Infinite-series limits and Stieltjes jump measures -/

/-- If `w : ι → M` has unconditional sum `s`, then `summatory N w x` converges to `s` as
`x → ∞` along `Filter.atTop`. -/
theorem tendsto_summatory_atTop_of_hasSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {w : ι → M} {s : M} (hw : HasSum w s) :
    Filter.Tendsto (summatory N w) Filter.atTop (nhds s) := by
  simpa only [Function.comp_def, ← summatory_apply] using hw.comp (tendsto_normLE_atTop N)

/-- If `w : ι → M` has unconditional sum `s`, then the ordered partial sums
`∑ n ∈ Finset.Icc 0 m, natFiberSum N w n` converge to `s` as `m → ∞` along `Filter.atTop`. -/
theorem tendsto_sum_Icc_natFiberSum_atTop_of_hasSum {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {w : ι → M} {s : M} (hw : HasSum w s) :
    Filter.Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 0 m, natFiberSum N w n)
      Filter.atTop (nhds s) := by
  simpa only [Function.comp_def, summatory_natCast_eq_sum_Icc_natFiberSum] using
    (tendsto_summatory_atTop_of_hasSum N hw).comp tendsto_natCast_atTop_atTop

/-- If `w : ι → M` has unconditional sum `s`, then the sequence of finite fiber sums
`natFiberSum N w` also has unconditional sum `s`. Because each fiber of `N` is finite, no
separation or topological-monoid hypotheses on `M` are required. -/
theorem hasSum_natFiberSum_of_hasSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {w : ι → M} {s : M} (hw : HasSum w s) :
    HasSum (natFiberSum N w) s := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Filter.tendsto_atTop'] at hw ⊢
  intro U hU
  obtain ⟨F₀, hF₀⟩ := hw U hU
  refine ⟨F₀.image N, fun J hJ ↦ ?_⟩
  have hsub : F₀ ⊆ J.biUnion (natFiberFinset N) := fun i hi ↦
    Finset.mem_biUnion.mpr ⟨N i, hJ (Finset.mem_image_of_mem N hi),
      (mem_natFiberFinset N).mpr rfl⟩
  have hsum : ∑ n ∈ J, natFiberSum N w n = ∑ i ∈ J.biUnion (natFiberFinset N), w i := by
    rw [Finset.sum_biUnion ((pairwiseDisjoint_natFiberFinset N).subset (Set.subset_univ _))]
    exact Finset.sum_congr rfl fun n _ ↦ natFiberSum_apply N w n
  rw [hsum]
  exact hF₀ (J.biUnion (natFiberFinset N)) hsub

/-- If `w : ι → M` is unconditionally summable, then `summatory N w x` converges to `∑' i, w i` as
`x → ∞` along `Filter.atTop`. -/
theorem tendsto_summatory_atTop_tsum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {w : ι → M} (hw : Summable w) :
    Filter.Tendsto (summatory N w) Filter.atTop (nhds (∑' i, w i)) :=
  tendsto_summatory_atTop_of_hasSum N hw.hasSum

/-- If `w : ι → M` is unconditionally summable, then `natFiberSum N w : ℕ → M` is unconditionally
summable. -/
theorem summable_natFiberSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {w : ι → M} (hw : Summable w) :
    Summable (natFiberSum N w) :=
  let ⟨_, hs⟩ := hw
  (hasSum_natFiberSum_of_hasSum N hs).summable

/-- In a Hausdorff topological additive commutative monoid, regrouping a summable weight `w` along
the natural fibers of `N` preserves its `tsum`. -/
theorem tsum_natFiberSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    {w : ι → M} (hw : Summable w) :
    (∑' n, natFiberSum N w n) = ∑' i, w i :=
  (hasSum_natFiberSum_of_hasSum N hw.hasSum).tsum_eq

/-- At a natural number `n`, the Stieltjes measure of `TauCeti.summatoryStieltjes N hw` assigns to
the singleton `{(n : ℝ)}` the `ℝ≥0∞`-valued fiber sum `ENNReal.ofReal (natFiberSum N w n)`. -/
theorem measure_summatoryStieltjes_singleton_natCast {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    (summatoryStieltjes N hw).measure {(n : ℝ)} = ENNReal.ofReal (natFiberSum N w n) := by
  rw [measure_summatoryStieltjes N hw, Measure.sum_apply _ (measurableSet_singleton _),
    natFiberSum_apply, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  rw [tsum_eq_sum (s := natFiberFinset N n) fun i hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem : (N i : ℝ) ∈ ({(n : ℝ)} : Set ℝ) :=
      Set.mem_singleton_iff.mpr (by exact_mod_cast (mem_natFiberFinset N).mp hi)
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  · have hnot : (N i : ℝ) ∉ ({(n : ℝ)} : Set ℝ) := fun hmem ↦
      hi ((mem_natFiberFinset N).mpr (Nat.cast_inj.mp (Set.mem_singleton_iff.mp hmem)))
    rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Any measurable set `E ⊆ ℝ` disjoint from the range of `i ↦ (N i : ℝ)` has zero measure under
`(TauCeti.summatoryStieltjes N hw).measure`. -/
theorem measure_summatoryStieltjes_eq_zero_of_disjoint_range {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {E : Set ℝ} (hE : MeasurableSet E) (hdisj : ∀ i, (N i : ℝ) ∉ E) :
    (summatoryStieltjes N hw).measure E = 0 := by
  rw [measure_summatoryStieltjes N hw, Measure.sum_apply _ hE]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ hE, smul_eq_mul]
  have hzero (i : ι) : ENNReal.ofReal (w i) * E.indicator 1 (N i : ℝ) = 0 := by
    rw [Set.indicator_of_notMem (hdisj i), mul_zero]
  simp only [hzero, tsum_zero]

/-- At any real point `x` outside the range of `i ↦ (N i : ℝ)`, the Stieltjes measure of
`TauCeti.summatoryStieltjes N hw` assigns zero mass to `{x}`. -/
theorem measure_summatoryStieltjes_singleton_of_forall_ne {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : ℝ} (hx : ∀ i, (N i : ℝ) ≠ x) :
    (summatoryStieltjes N hw).measure {x} = 0 :=
  measure_summatoryStieltjes_eq_zero_of_disjoint_range N hw (measurableSet_singleton x)
    fun i hmem ↦ hx i (Set.mem_singleton_iff.mp hmem)

/-- The total mass of `(TauCeti.summatoryStieltjes N hw).measure` on `Set.univ` equals the `ℝ≥0∞`
series `∑' i, ENNReal.ofReal (w i)`. -/
theorem measure_summatoryStieltjes_univ {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (summatoryStieltjes N hw).measure Set.univ = ∑' i, ENNReal.ofReal (w i) := by
  rw [measure_summatoryStieltjes N hw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]

/-- For a pointwise nonnegative real weight `w`, the `ℝ≥0∞` series `∑' i, ENNReal.ofReal (w i)`
regroups over the natural fibers of `N` as `∑' n, ENNReal.ofReal (natFiberSum N w n)`. -/
theorem tsum_ofReal_eq_tsum_ofReal_natFiberSum {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑' i, ENNReal.ofReal (w i)) = ∑' n, ENNReal.ofReal (natFiberSum N w n) := by
  rw [← tsum_natFiberSum N (w := fun i ↦ ENNReal.ofReal (w i)) CompleteLattice.summable]
  refine tsum_congr fun n ↦ ?_
  rw [natFiberSum_apply, natFiberSum_apply, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i]

/-- The total mass of `(TauCeti.summatoryStieltjes N hw).measure` on `Set.univ` equals the `ℝ≥0∞`
series of natural fiber sums `∑' n, ENNReal.ofReal (natFiberSum N w n)`. -/
theorem measure_summatoryStieltjes_univ_eq_tsum_natFiberSum {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (summatoryStieltjes N hw).measure Set.univ = ∑' n, ENNReal.ofReal (natFiberSum N w n) := by
  rw [measure_summatoryStieltjes_univ N hw, tsum_ofReal_eq_tsum_ofReal_natFiberSum N hw]

/-- When the nonnegative weight `w` is summable in `ℝ`,
`(TauCeti.summatoryStieltjes N hw).measure Set.univ` equals `ENNReal.ofReal (∑' i, w i)`. -/
theorem measure_summatoryStieltjes_univ_of_summable {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : Summable w) :
    (summatoryStieltjes N hw).measure Set.univ = ENNReal.ofReal (∑' i, w i) := by
  rw [measure_summatoryStieltjes_univ N hw, ← ENNReal.ofReal_tsum_of_nonneg hw hsum]

/-- When the nonnegative weight `w` is summable in `ℝ`,
`(TauCeti.summatoryStieltjes N hw).measure` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_summatoryStieltjes_of_summable {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : Summable w) :
    IsFiniteMeasure (summatoryStieltjes N hw).measure := by
  refine ⟨?_⟩
  rw [measure_summatoryStieltjes_univ_of_summable N hw hsum]
  exact ENNReal.ofReal_lt_top

end Fibers

/-- Non-vacuity witness: for the identity Northcott function on `ℕ` and geometric weight
`n ↦ (1 / 2) ^ n`, every natural fiber sum equals `(1 / 2) ^ n` and `TauCeti.summatory`
converges to `2` along `Filter.atTop`. -/
theorem exists_summatory_tendsto_real :
    ∃ (f : ℕ → ℕ) (hf : Northcott f) (w : ℕ → ℝ),
      (∀ n, @natFiberSum ℕ f hf ℝ _ w n = (1 / 2 : ℝ) ^ n) ∧
        Filter.Tendsto (@summatory ℕ f hf ℝ _ w) Filter.atTop (nhds (2 : ℝ)) := by
  let hf : Northcott (id : ℕ → ℕ) := ⟨Set.finite_le_nat⟩
  refine ⟨id, hf, fun n ↦ ((1 : ℝ) / 2) ^ n, fun n ↦ ?_,
    @tendsto_summatory_atTop_of_hasSum ℕ id hf ℝ _ _ _ 2 hasSum_geometric_two⟩
  have hfib : @natFiberFinset ℕ id hf n = {n} := by
    ext k
    rw [@mem_natFiberFinset ℕ id hf, Finset.mem_singleton]
    rfl
  rw [@natFiberSum_apply ℕ id hf, hfib, Finset.sum_singleton, one_div]

end PaperLib.Northcott

end
