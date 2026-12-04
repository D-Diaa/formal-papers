module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Submodularity

/-!
# Countable Subadditivity of Perimeter and Open Dense Finite-Perimeter Unions of Balls

This module establishes countable subadditivity of De Giorgi's perimeter (`TauCeti.perimeter`)
and constructs the classical geometric-measure-theory example of an open dense union of balls in
dimension `N ≥ 2` having finite (and arbitrarily small) Lebesgue measure, finite De Giorgi
perimeter, yet topological boundary of infinite `N`-dimensional Lebesgue measure and infinite
`(N - 1)`-dimensional Hausdorff measure.

## Main declarations

* `TauCeti.perimeter_biUnion_finset_le`: finite subadditivity of `TauCeti.perimeter` over finite
  unions of null-measurable sets.
* `TauCeti.perimeter_iUnion_le`: countable subadditivity of `TauCeti.perimeter` over countable
  unions of null-measurable sets for locally finite measures.
* `TauCeti.open_dense_iUnion_ball_measure_and_perimeter`: for any finite-dimensional real inner
  product space `E` of dimension `n ≥ 2` with additive Haar measure `μ`, any dense sequence
  `x : ℕ → E`, and any positive radii `r : ℕ → ℝ` with `∑ r_k^(n-1) < ∞`, the open dense union
  `U = ⋃ k, ball (x k) (r k)` satisfies `μ U < ∞`, `μ (frontier U) = ∞`,
  `μH[(n : ℝ) - 1] (frontier U) = ∞`, and `TauCeti.perimeter μ ⊤ U < ∞`.
* `TauCeti.exists_open_dense_iUnion_ball_measure_lt_and_perimeter_lt_top`: for every `ε > 0`,
  there exists an open dense union of balls in `E` (`2 ≤ finrank ℝ E`) with `μ U < ε`,
  `μ (frontier U) = ∞`, `μH[(n : ℝ) - 1] (frontier U) = ∞`, and `TauCeti.perimeter μ ⊤ U < ∞`.
* `TauCeti.open_dense_balls_measure_and_perimeter_euclideanSpace`: specialization to
  `EuclideanSpace ℝ (Fin N)` (`2 ≤ N`) with centers enumerating `ℚ^N` and radii `2^{-(n+1)}`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal MeasureTheory symmDiff Topology

/-! ### Finite and countable subadditivity of De Giorgi perimeter -/

section Subadditivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Finite subadditivity of De Giorgi perimeter over finite unions of null-measurable sets. -/
theorem perimeter_biUnion_finset_le {ι : Type*} (Ω : Opens E) (s : Finset ι) (A : ι → Set E)
    (hA : ∀ i ∈ s, NullMeasurableSet (A i) (μ.restrict Ω)) :
    perimeter μ Ω (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, perimeter μ Ω (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hAa : NullMeasurableSet (A a) (μ.restrict Ω) := hA a (Finset.mem_insert_self a s)
    have hAs : NullMeasurableSet (⋃ i ∈ s, A i) (μ.restrict Ω) :=
      NullMeasurableSet.biUnion s.countable_toSet fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    exact (perimeter_union_le hAa hAs).trans
      (add_le_add_right (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)) _)

/-- **Countable subadditivity of De Giorgi perimeter.** For any countable family of null-measurable
sets `A : ℕ → Set E`, `P(⋃ n, A n; Ω) ≤ ∑' n, P(A n; Ω)`. -/
theorem perimeter_iUnion_le (Ω : Opens E) (A : ℕ → Set E)
    (hA : ∀ n, NullMeasurableSet (A n) μ) :
    perimeter μ Ω (⋃ n, A n) ≤ ∑' n, perimeter μ Ω (A n) := by
  let U : ℕ → Set E := fun N ↦ ⋃ n ∈ Finset.range N, A n
  have hU_null (N : ℕ) : NullMeasurableSet (U N) μ :=
    NullMeasurableSet.biUnion (Finset.range N).countable_toSet fun n _ ↦ hA n
  have hU_iUnion_null : NullMeasurableSet (⋃ n, A n) μ := NullMeasurableSet.iUnion hA
  have hconv : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      Tendsto (fun N ↦ μ ((U N ∆ ⋃ n, A n) ∩ K)) atTop (𝓝 0) := by
    intro K hK _
    let D : ℕ → Set E := fun N ↦ ((⋃ n, A n) \ U N) ∩ K
    have hsymm (N : ℕ) : (U N ∆ ⋃ n, A n) ∩ K = D N := by
      have hsub : U N ⊆ ⋃ n, A n :=
        iUnion₂_subset fun n _ ↦ subset_iUnion A n
      rw [symmDiff_of_le hsub]
    simp_rw [hsymm]
    have hanti : Antitone D := by
      intro m n hmn
      refine inter_subset_inter_left K (sdiff_subset_sdiff_right ?_)
      exact biUnion_subset_biUnion_left fun k hk ↦
        Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn)
    have hD_null (N : ℕ) : NullMeasurableSet (D N) μ :=
      (hU_iUnion_null.diff (hU_null N)).inter hK.measurableSet.nullMeasurableSet
    have hD0_fin : μ (D 0) ≠ ⊤ :=
      ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_right)
    have hinter_empty : (⋂ N, D N) = ∅ := by
      ext x
      simp only [mem_iInter, mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false,
        iff_false, D, U]
      intro h
      obtain ⟨⟨⟨n, hxn⟩, _⟩, _⟩ := h 0
      exact (h (n + 1)).1.2 ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hxn⟩
    have htend := tendsto_measure_iInter_atTop hD_null hanti ⟨0, hD0_fin⟩
    simpa [Function.comp_def, hinter_empty] using htend
  have hliminf := perimeter_le_liminf (Ω := Ω) (Eventually.of_forall hU_null) hU_iUnion_null hconv
  have hle (N : ℕ) : perimeter μ Ω (U N) ≤ ∑' n, perimeter μ Ω (A n) := by
    have hfin := perimeter_biUnion_finset_le Ω (Finset.range N) A
      fun n _ ↦ (hA n).mono Measure.restrict_le_self
    exact hfin.trans (sum_le_tsum (Finset.range N))
  exact hliminf.trans (liminf_le_of_frequently_le' (Eventually.of_forall hle).frequently)

end Subadditivity

/-! ### Open dense unions of balls with small measure, finite perimeter, and huge boundary -/

section OpenDenseBalls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma hausdorffMeasure_dim_sub_one_eq_top_of_addHaar_eq_top
    (hn : 2 ≤ finrank ℝ E) {s : Set E} (hs : μ s = ⊤) :
    μH[(finrank ℝ E : ℝ) - 1] s = ⊤ := by
  have hnpos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have h_or := Measure.hausdorffMeasure_zero_or_top
    (d₁ := (finrank ℝ E : ℝ) - 1) (d₂ := (finrank ℝ E : ℝ)) (by linarith) s
  rcases h_or with hzero | htop
  · exfalso
    have hsmul : μ = Measure.addHaarScalarFactor μ μH[(finrank ℝ E : ℝ)] •
        μH[(finrank ℝ E : ℝ)] := Measure.isAddLeftInvariant_eq_smul μ μH[(finrank ℝ E : ℝ)]
    have hμs : μ s = 0 := by
      rw [hsmul, smul_apply, hzero, smul_zero]
    rw [hμs] at hs
    exact ENNReal.zero_ne_top hs
  · exact htop

/-- **Open dense union of balls with finite measure, finite perimeter, and infinite boundary.**
In any finite-dimensional real inner product space `E` of dimension `n ≥ 2` equipped with an
additive Haar measure `μ`, if `x : ℕ → E` has dense range and `r : ℕ → ℝ` is a sequence of
positive radii satisfying `Summable (fun k ↦ r k ^ (n - 1))`, then `U = ⋃ k, ball (x k) (r k)` is
open and dense, yet satisfies:
1. `μ U < ∞`,
2. `μ (frontier U) = ∞`,
3. `μH[(n : ℝ) - 1] (frontier U) = ∞`,
4. `TauCeti.perimeter μ ⊤ U < ∞`. -/
theorem open_dense_iUnion_ball_measure_and_perimeter (hn : 2 ≤ finrank ℝ E)
    {x : ℕ → E} (hx : DenseRange x) {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_sum : Summable fun k ↦ r k ^ (finrank ℝ E - 1)) :
    let U : Set E := ⋃ k : ℕ, ball (x k) (r k)
    IsOpen U ∧ Dense U ∧ μ U < ⊤ ∧ μ (frontier U) = ⊤ ∧
      μH[(finrank ℝ E : ℝ) - 1] (frontier U) = ⊤ ∧ perimeter μ ⊤ U < ⊤ := by
  intro U
  have hnpos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hopen : IsOpen U := isOpen_iUnion fun k ↦ isOpen_ball
  have hdense : Dense U := by
    refine hx.mono ?_
    rintro _ ⟨k, rfl⟩
    exact mem_iUnion.mpr ⟨k, mem_ball_self (hr_pos k)⟩
  have hr_pow_tendsto : Tendsto (fun k ↦ r k ^ (finrank ℝ E - 1)) atTop (𝓝 0) :=
    hr_sum.tendsto_atTop_zero
  have hr_ev_le_one : ∀ᶠ k in atTop, r k ≤ 1 := by
    filter_upwards [hr_pow_tendsto.eventually (Iio_mem_nhds zero_lt_one)] with k hk
    by_contra hgt
    push Not at hgt
    have h1 : 1 ≤ r k ^ (finrank ℝ E - 1) := one_le_pow₀ hgt.le
    linarith [show r k ^ (finrank ℝ E - 1) < 1 from hk]
  have hr_sum_n : Summable fun k ↦ r k ^ finrank ℝ E := by
    refine Summable.of_norm_bounded_eventually_nat hr_sum ?_
    filter_upwards [hr_ev_le_one] with k hk
    rw [Real.norm_of_nonneg (pow_nonneg (hr_pos k).le _)]
    have hsplit : finrank ℝ E = (finrank ℝ E - 1) + 1 := by omega
    rw [hsplit, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (hr_pos k).le _) hk
  have hball_lt_top : μ (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hμU_lt_top : μ U < ⊤ := by
    refine lt_of_le_of_lt (measure_iUnion_le _) ?_
    have hterm (k : ℕ) :
        μ (ball (x k) (r k)) = ENNReal.ofReal (r k ^ finrank ℝ E) * μ (ball (0 : E) 1) := by
      rw [Measure.addHaar_ball μ (x k) (hr_pos k).le, ENNReal.ofReal_pow (hr_pos k).le]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ hball_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (hr_pos k).le _) hr_sum_n]
    exact ENNReal.ofReal_lt_top
  have hfrontier : frontier U = Uᶜ := by
    rw [frontier_eq_closure_inter_closure, hdense.closure_eq, univ_inter,
      hopen.isClosed_compl.closure_eq]
  have hμ_frontier : μ (frontier U) = ⊤ := by
    rw [hfrontier]
    by_contra hne
    have huniv : μ (univ : Set E) ≤ μ U + μ Uᶜ := by
      calc
        μ (univ : Set E) = μ (U ∪ Uᶜ) := by rw [union_compl_self]
        _ ≤ μ U + μ Uᶜ := measure_union_le U Uᶜ
    have hlt : μ U + μ Uᶜ < ⊤ := ENNReal.add_lt_top.mpr ⟨hμU_lt_top, lt_top_iff_ne_top.mpr hne⟩
    have htop : μ (univ : Set E) = ⊤ := measure_univ_of_isAddLeftInvariant μ
    exact hlt.ne (top_unique (htop ▸ huniv))
  have hH_frontier : μH[(finrank ℝ E : ℝ) - 1] (frontier U) = ⊤ :=
    hausdorffMeasure_dim_sub_one_eq_top_of_addHaar_eq_top hn hμ_frontier
  have hper_lt_top : perimeter μ ⊤ U < ⊤ := by
    refine lt_of_le_of_lt (perimeter_iUnion_le ⊤ _ fun k ↦ measurableSet_ball.nullMeasurableSet) ?_
    have hper_ball (k : ℕ) :
        perimeter μ ⊤ (ball (x k) (r k)) =
          (finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal (r k ^ (finrank ℝ E - 1)) * μ (ball (0 : E) 1) :=
      perimeter_ball (hr_pos k)
    simp_rw [hper_ball, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_) hball_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (hr_pos k).le _) hr_sum]
    exact ENNReal.ofReal_lt_top
  exact ⟨hopen, hdense, hμU_lt_top, hμ_frontier, hH_frontier, hper_lt_top⟩

private lemma exists_dyadic_scale_open_dense_balls (hn : 2 ≤ finrank ℝ E)
    {x : ℕ → E} (hx : DenseRange x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      let U : Set E := ⋃ k : ℕ, ball (x k) (c / 2 ^ (k + 1))
      IsOpen U ∧ Dense U ∧ μ U < ε ∧ μ (frontier U) = ⊤ ∧
        μH[(finrank ℝ E : ℝ) - 1] (frontier U) = ⊤ ∧ perimeter μ ⊤ U < ⊤ := by
  have hnpos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hball_pos : 0 < μ (ball (0 : E) 1) :=
    isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)
  have hball_lt_top : μ (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hε_top), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal hε_top, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hε.ne' hε_top
  let b : ℝ := (μ (ball (0 : E) 1)).toReal
  have hb_pos : 0 < b := ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
  let c : ℝ := min 1 (δ / (2 * b))
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_le : c ≤ δ / (2 * b) := min_le_right _ _
  let r : ℕ → ℝ := fun k ↦ c / 2 ^ (k + 1)
  have hr_pos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr_pow_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : r k ^ m ≤ c ^ m * (1 / 2 : ℝ) ^ (k + 1) := by
    dsimp [r]
    rw [div_pow, div_eq_mul_inv, one_div, inv_pow, ← pow_mul]
    have hge : k + 1 ≤ (k + 1) * m := Nat.le_mul_of_pos_right (k + 1) hm
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ ((k + 1) * m) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (pow_nonneg hc_pos.le m)
  have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) :=
    (summable_geometric_two).comp_injective Nat.succ_injective
  have hr_sum : Summable fun k ↦ r k ^ (finrank ℝ E - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (hr_pos k).le _)
      (fun k ↦ hr_pow_le (finrank ℝ E - 1) (by omega) k) (hgeom.mul_left _)
  obtain ⟨hopen, hdense, -, hμ_frontier, hH_frontier, hper_lt_top⟩ :=
    open_dense_iUnion_ball_measure_and_perimeter (μ := μ) hn hx hr_pos hr_sum
  refine ⟨c, hc_pos, hopen, hdense, ?_, hμ_frontier, hH_frontier, hper_lt_top⟩
  have hμU_le : μ (⋃ k : ℕ, ball (x k) (r k)) ≤ ENNReal.ofReal (c * b) := by
    refine (measure_iUnion_le _).trans ?_
    have hterm (k : ℕ) :
        μ (ball (x k) (r k)) ≤
          ENNReal.ofReal (c ^ finrank ℝ E * (1 / 2 : ℝ) ^ (k + 1)) * μ (ball (0 : E) 1) := by
      rw [Measure.addHaar_ball μ (x k) (hr_pos k).le]
      gcongr
      exact hr_pow_le (finrank ℝ E) hnpos k
    refine (tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hgeom.mul_left _),
      tsum_mul_left]
    have htsum_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      have hshift :
          (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        ext k; ring
      rw [hshift, tsum_mul_left, tsum_geometric_two]
      norm_num
    rw [htsum_half, mul_one, ← ENNReal.ofReal_toReal hball_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hc_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc_pow_le : c ^ finrank ℝ E ≤ c := by
      have h1 : finrank ℝ E = (finrank ℝ E - 1) + 1 := by omega
      rw [h1, pow_succ]
      exact mul_le_of_le_one_left hc_pos.le (pow_le_one₀ hc_pos.le hc_le_one)
    exact mul_le_mul_of_nonneg_right hc_pow_le hb_pos.le
  refine lt_of_le_of_lt hμU_le (lt_of_lt_of_le ?_ hδ_lt.le)
  refine (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr ?_
  have hcb : c * b ≤ δ / 2 := by
    calc
      c * b ≤ (δ / (2 * b)) * b := mul_le_mul_of_nonneg_right hc_le hb_pos.le
      _ = δ / 2 := by field_simp [hb_pos.ne']
  linarith

/-- **Arbitrarily small measure version.** In any finite-dimensional real inner product space `E`
of dimension `n ≥ 2` with additive Haar measure `μ`, for every `ε > 0` there exists an open dense
countable union of balls `U` with `μ U < ε`, `μ (frontier U) = ∞`,
`μH[(n : ℝ) - 1] (frontier U) = ∞`, and `TauCeti.perimeter μ ⊤ U < ∞`. -/
theorem exists_open_dense_iUnion_ball_measure_lt_and_perimeter_lt_top (hn : 2 ≤ finrank ℝ E)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (x : ℕ → E) (r : ℕ → ℝ), (∀ k, 0 < r k) ∧
      let U : Set E := ⋃ k : ℕ, ball (x k) (r k)
      IsOpen U ∧ Dense U ∧ μ U < ε ∧ μ (frontier U) = ⊤ ∧
        μH[(finrank ℝ E : ℝ) - 1] (frontier U) = ⊤ ∧ perimeter μ ⊤ U < ⊤ := by
  have hnpos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq E
  obtain ⟨c, hc_pos, hrest⟩ := exists_dyadic_scale_open_dense_balls (μ := μ) hn hx hε
  exact ⟨x, fun k ↦ c / 2 ^ (k + 1), fun k ↦ by positivity, hrest⟩

/-- **Specialization to `EuclideanSpace ℝ (Fin N)` with rational centers and scaled dyadic radii.**
For `N ≥ 2`, any enumeration `x : ℕ → EuclideanSpace ℝ (Fin N)` of `ℚ^N`, and any `ε > 0`, there
exists `c > 0` such that the open dense union `U = ⋃ n, ball (x n) (c / 2 ^ (n + 1))` has volume
`< ε`, infinite boundary volume, infinite `(N - 1)`-Hausdorff measure of the boundary, and finite
De Giorgi perimeter. -/
theorem open_dense_balls_measure_and_perimeter_euclideanSpace (N : ℕ) (hN : 2 ≤ N)
    (x : ℕ → EuclideanSpace ℝ (Fin N))
    (hx : range x = {y : EuclideanSpace ℝ (Fin N) | ∀ i, ∃ q : ℚ, y i = q})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      let U : Set (EuclideanSpace ℝ (Fin N)) := ⋃ n : ℕ, ball (x n) (c / 2 ^ (n + 1))
      IsOpen U ∧ Dense U ∧ volume U < ε ∧ volume (frontier U) = ⊤ ∧
        μH[(N : ℝ) - 1] (frontier U) = ⊤ ∧ perimeter volume ⊤ U < ⊤ := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
    simp [finrank_euclideanSpace]
  have hdense : DenseRange x := by
    rw [DenseRange, hx]
    intro y
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hq (i : Fin N) : ∃ q : ℚ, dist (y.ofLp i) (q : ℝ) < δ / N := by
      have hmem : y.ofLp i ∈ closure (range (Rat.cast : ℚ → ℝ)) :=
        (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ mem_univ _
      exact Metric.mem_closure_range_iff.mp hmem (δ / N) (div_pos hδ hNpos)
    choose q hq using hq
    refine ⟨WithLp.toLp 2 fun i ↦ (q i : ℝ), fun i ↦ ⟨q i, rfl⟩, ?_⟩
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin N, dist (y.ofLp i) (q i : ℝ) ^ 2 ≤
        (∑ i : Fin N, dist (y.ofLp i) (q i : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ dist_nonneg
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    calc
      Real.sqrt (∑ i : Fin N, dist (y.ofLp i) (q i : ℝ) ^ 2)
          ≤ Real.sqrt ((∑ i : Fin N, dist (y.ofLp i) (q i : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ∑ i : Fin N, dist (y.ofLp i) (q i : ℝ) :=
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
      _ < ∑ _i : Fin N, (δ / N) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hq i
      _ = δ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
  have hres := exists_dyadic_scale_open_dense_balls (μ := volume) (by omega) hdense hε
  simpa only [hfin] using hres

end OpenDenseBalls

end TauCeti
