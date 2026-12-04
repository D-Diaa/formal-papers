module

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart

import TauCeti.Analysis.Convex.StdSimplex

/-!
# Arbitrary-Vertex Omission Charts and Open-Face Simplices

This module develops arbitrary-vertex coordinate omission charts for the standard simplex over any
finite vertex index type $\iota$ with decidable equality:

- Equips $\{j : \iota \mid j \ne j_0\} \to \mathbb{R}$ with Euclidean $L^2$ geometry
  (`EuclideanSpace ℝ {j : ι // j ≠ j₀}`) and defines `Affine.Simplex.omitChartSet j₀` as
  non-negative vectors summing to strictly less than $1$, proving convexity, nonemptiness ($0 \in
  \mathrm{omitChartSet}\,j_0$), the Euclidean $L^2$ bounds $\|u\| < 1$ and $\|u\| \le 1$,
  boundedness, Borel measurability, and $\mathrm{int}(\mathrm{omitChartSet}\,j_0) = \{u \mid
  (\forall j,\ 0 < u_j) \wedge \sum_{j \ne j_0} u_j < 1\}$;
- Constructs the continuous affine extension `Affine.Simplex.omitExtend j₀` placing
  $1 - \sum_{j \ne j_0} u_j$ at $j_0$, with linear part, unit coordinate sum, continuity, Fréchet
  differentiability with directional derivatives $e_j - e_{j_0}$, injectivity, and left-inverse
  continuous linear projection `Affine.Simplex.omitProject j₀`;
- Establishes bijections from `Affine.Simplex.omitChartSet j₀` onto $\{w \in
  \Delta(\mathrm{StdSimplex}) \mid 0 < w_{j_0}\}$ and from `interior (omitChartSet j₀)` onto
  $\{w \in \Delta(\mathrm{StdSimplex}) \mid \forall i,\ 0 < w_i\}$, plus compatibility at
  $\iota = \mathrm{Fin}(k + 1)$, $j_0 = 0$ with `Affine.Simplex.coordBarycentric`;
- Exhibits concrete nontrivial non-vacuity and separation witnesses on $\mathrm{Fin}\,3$ omitting
  vertex $1$.

## Main declarations

- `Affine.Simplex.omitChartSet`: open-opposite-face Euclidean chart domain
  $\{u \in \mathbb{R}^{\iota \setminus \{j_0\}} \mid (\forall j,\ 0 \le u_j) \wedge
  \sum_{j \ne j_0} u_j < 1\}$.
- `Affine.Simplex.interior_omitChartSet`: interior characterization of
  `Affine.Simplex.omitChartSet`.
- `Affine.Simplex.omitExtend`: continuous affine extension restoring $1 - \sum_{j \ne j_0} u_j$ at
  $j_0$.
- `Affine.Simplex.omitProject`: continuous linear projection dropping coordinate $j_0$.
- `Affine.Simplex.bijOn_omitExtend_omitChartSet`: bijection between
  `Affine.Simplex.omitChartSet j₀` and $\{w \in \Delta(\mathrm{StdSimplex}) \mid 0 < w_{j_0}\}$.
- `Affine.Simplex.bijOn_omitExtend_interior`: bijection between
  `interior (Affine.Simplex.omitChartSet j₀)` and
  $\{w \in \Delta(\mathrm{StdSimplex}) \mid \forall i,\ 0 < w_i\}$.
- `Affine.Simplex.omitExtend_zero_eq_coordBarycentric`: identifies
  `Affine.Simplex.omitExtend (0 : Fin (k + 1))` with `Affine.Simplex.coordBarycentric`.
- `Affine.Simplex.instNontrivialOmitChartSetFinThree`,
  `Affine.Simplex.quarter_mem_interior_omitChartSet_fin_three`,
  `Affine.Simplex.single_zero_notMem_omitChartSet_fin_three`: concrete witnesses on
  $\mathrm{Fin}\,3$ omitting vertex $1$.
-/

@[expose] public section

namespace Affine.Simplex

section OmitChartSet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean omission chart domain $\{u \in \mathbb{R}^{\iota \setminus \{j_0\}} \mid
(\forall j,\ 0 \le u_j) \wedge \sum_{j \ne j_0} u_j < 1\}$ omitting vertex $j_0$. -/
def omitChartSet (j₀ : ι) : Set (EuclideanSpace ℝ {j : ι // j ≠ j₀}) :=
  {u | (∀ j, 0 ≤ u j) ∧ ∑ j, u j < 1}

/-- Definitional unfolding of `Affine.Simplex.omitChartSet`. -/
theorem omitChartSet_def (j₀ : ι) :
    omitChartSet j₀ = {u | (∀ j, 0 ≤ u j) ∧ ∑ j, u j < 1} := rfl

/-- Membership characterization for `Affine.Simplex.omitChartSet`. -/
@[simp, grind =]
theorem mem_omitChartSet_iff {j₀ : ι} {u : EuclideanSpace ℝ {j : ι // j ≠ j₀}} :
    u ∈ omitChartSet j₀ ↔ (∀ j, 0 ≤ u j) ∧ ∑ j, u j < 1 := Iff.rfl

/-- For every $j_0 \in \iota$, `Affine.Simplex.omitChartSet j₀` is convex. -/
theorem convex_omitChartSet (j₀ : ι) : Convex ℝ (omitChartSet j₀) := by
  rw [convex_iff_forall_pos]
  rintro u hu v hv a b ha hb hab
  rw [mem_omitChartSet_iff] at hu hv ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha.le (hu.1 j)) (mul_nonneg hb.le (hv.1 j)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nlinarith [hu.2, hv.2]

/-- The origin $0 \in \mathbb{R}^{\iota \setminus \{j_0\}}$ lies in
`Affine.Simplex.omitChartSet j₀`. -/
theorem zero_mem_omitChartSet (j₀ : ι) :
    (0 : EuclideanSpace ℝ {j : ι // j ≠ j₀}) ∈ omitChartSet j₀ := by simp

/-- For every $j_0 \in \iota$, `Affine.Simplex.omitChartSet j₀` is nonempty. -/
theorem nonempty_omitChartSet (j₀ : ι) : (omitChartSet j₀).Nonempty :=
  ⟨0, zero_mem_omitChartSet j₀⟩

/-- Every $u \in \mathrm{omitChartSet}\,j_0$ has Euclidean $L^2$ norm strictly less than $1$. -/
theorem norm_lt_one_of_mem_omitChartSet {j₀ : ι} {u : EuclideanSpace ℝ {j : ι // j ≠ j₀}}
    (hu : u ∈ omitChartSet j₀) : ‖u‖ < 1 := by
  obtain ⟨hu0, hu1⟩ := mem_omitChartSet_iff.mp hu
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' zero_lt_one, one_pow]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_lt hu1
  rw [Real.norm_of_nonneg (hu0 j), sq]
  exact mul_le_of_le_one_right (hu0 j)
    ((Finset.single_le_sum (fun k _ ↦ hu0 k) (Finset.mem_univ j)).trans hu1.le)

/-- Every $u \in \mathrm{omitChartSet}\,j_0$ has Euclidean $L^2$ norm at most $1$. -/
theorem norm_le_one_of_mem_omitChartSet {j₀ : ι} {u : EuclideanSpace ℝ {j : ι // j ≠ j₀}}
    (hu : u ∈ omitChartSet j₀) : ‖u‖ ≤ 1 :=
  (norm_lt_one_of_mem_omitChartSet hu).le

/-- `Affine.Simplex.omitChartSet j₀` lies inside the closed Euclidean unit ball. -/
theorem omitChartSet_subset_closedBall (j₀ : ι) :
    omitChartSet j₀ ⊆ Metric.closedBall 0 1 :=
  fun _ hu ↦ mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_omitChartSet hu)

/-- For every $j_0 \in \iota$, `Affine.Simplex.omitChartSet j₀` is bounded. -/
theorem isBounded_omitChartSet (j₀ : ι) : Bornology.IsBounded (omitChartSet j₀) :=
  Metric.isBounded_closedBall.subset (omitChartSet_subset_closedBall j₀)

/-- For every $j_0 \in \iota$, `Affine.Simplex.omitChartSet j₀` is Borel measurable. -/
theorem measurableSet_omitChartSet (j₀ : ι) : MeasurableSet (omitChartSet j₀) := by
  rw [omitChartSet_def, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun j ↦
    (isClosed_le continuous_const (EuclideanSpace.proj j).continuous).measurableSet).inter ?_
  exact (isOpen_lt (by fun_prop : Continuous fun u : EuclideanSpace ℝ {j : ι // j ≠ j₀} ↦
    ∑ j, u j) continuous_const).measurableSet

/-- The interior of `Affine.Simplex.omitChartSet j₀` consists of vectors with strictly positive
coordinates summing to strictly less than $1$. -/
theorem interior_omitChartSet (j₀ : ι) :
    interior (omitChartSet j₀) = {u | (∀ j, 0 < u j) ∧ ∑ j, u j < 1} := by
  refine Set.Subset.antisymm ?_ (interior_maximal ?_ ?_)
  · have hsub : omitChartSet j₀ ⊆
        (EuclideanSpace.equiv {j : ι // j ≠ j₀} ℝ) ⁻¹'
          TauCeti.coordinateSimplex {j : ι // j ≠ j₀} := fun u hu ↦ by
      obtain ⟨h0, h1⟩ := mem_omitChartSet_iff.mp hu
      rw [Set.mem_preimage, TauCeti.mem_coordinateSimplex]
      exact ⟨h0, h1.le⟩
    have hint := (EuclideanSpace.equiv {j : ι // j ≠ j₀} ℝ).toHomeomorph.preimage_interior
      (TauCeti.coordinateSimplex {j : ι // j ≠ j₀})
    rw [ContinuousLinearEquiv.coe_toHomeomorph, TauCeti.interior_coordinateSimplex] at hint
    exact (interior_mono hsub).trans_eq hint.symm
  · intro u hu; exact ⟨fun j ↦ (hu.1 j).le, hu.2⟩
  · rw [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).inter ?_
    exact isOpen_lt (by fun_prop : Continuous fun u : EuclideanSpace ℝ {j : ι // j ≠ j₀} ↦
      ∑ j, u j) continuous_const

/-- Membership in `interior (Affine.Simplex.omitChartSet j₀)`. -/
@[simp, grind =]
theorem mem_interior_omitChartSet_iff {j₀ : ι} {u : EuclideanSpace ℝ {j : ι // j ≠ j₀}} :
    u ∈ interior (omitChartSet j₀) ↔ (∀ j, 0 < u j) ∧ ∑ j, u j < 1 := by
  rw [interior_omitChartSet, Set.mem_ofPred_eq]

end OmitChartSet

section OmitProject

variable {ι : Type*}

/-- Continuous linear projection dropping the $j_0$-th coordinate into
`EuclideanSpace ℝ {j : ι // j ≠ j₀}`. -/
noncomputable def omitProject (j₀ : ι) :
    (ι → ℝ) →L[ℝ] EuclideanSpace ℝ {j : ι // j ≠ j₀} where
  toFun w := WithLp.toLp 2 (fun j : {j : ι // j ≠ j₀} ↦ w j.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_apply j.1)

/-- Definitional unfolding of `Affine.Simplex.omitProject`. -/
theorem omitProject_def (j₀ : ι) :
    ⇑(omitProject j₀) = fun w ↦ WithLp.toLp 2 (fun j : {j : ι // j ≠ j₀} ↦ w j.1) := rfl

/-- Evaluating `Affine.Simplex.omitProject j₀` at coordinate $j \ne j_0$ yields $w_j$. -/
@[simp, grind =]
theorem omitProject_apply (j₀ : ι) (w : ι → ℝ) (j : {j : ι // j ≠ j₀}) :
    omitProject j₀ w j = w j.1 := rfl

end OmitProject

section OmitExtend

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous affine extension restoring $1 - \sum_{j \ne j_0} u_j$ at the omitted vertex
$j_0$ and placing $u_j$ at $j \ne j_0$. -/
noncomputable def omitExtend (j₀ : ι) :
    EuclideanSpace ℝ {j : ι // j ≠ j₀} →ᴬ[ℝ] (ι → ℝ) where
  toFun u i := if h : i = j₀ then 1 - ∑ j, u j else u ⟨i, h⟩
  linear :=
    { toFun := fun u i ↦ if h : i = j₀ then -∑ j, u j else u ⟨i, h⟩
      map_add' := fun u v ↦ by
        ext i
        by_cases hi : i = j₀ <;> simp [hi, Finset.sum_add_distrib]; ring
      map_smul' := fun r u ↦ by
        ext i
        by_cases hi : i = j₀ <;> simp [hi, ← Finset.mul_sum] }
  map_vadd' := fun u v ↦ by
    ext i
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : i = j₀
    · simp [hi, Finset.sum_add_distrib]; ring
    · simp [hi]
  cont := by
    refine continuous_pi fun i ↦ ?_
    split_ifs
    · exact continuous_const.sub
        (by fun_prop : Continuous fun u : EuclideanSpace ℝ {j : ι // j ≠ j₀} ↦ ∑ j, u j)
    · exact (EuclideanSpace.proj _).continuous

/-- Definitional unfolding of `Affine.Simplex.omitExtend`. -/
theorem omitExtend_def (j₀ : ι) :
    ⇑(omitExtend j₀) = fun u i ↦ if h : i = j₀ then 1 - ∑ j, u j else u ⟨i, h⟩ := rfl

/-- Explicit coordinate formula for the linear part of `Affine.Simplex.omitExtend`. -/
theorem omitExtend_linear (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    (omitExtend j₀).linear u = fun i ↦ if h : i = j₀ then -∑ j, u j else u ⟨i, h⟩ := rfl

/-- At $j_0$, `Affine.Simplex.omitExtend j₀` evaluates to $1 - \sum_{j \ne j_0} u_j$. -/
@[simp, grind =]
theorem omitExtend_apply_self (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    omitExtend j₀ u j₀ = 1 - ∑ j, u j := by simp [omitExtend_def]

/-- At any $i \ne j_0$, `Affine.Simplex.omitExtend j₀` evaluates to $u_i$. -/
@[simp, grind =]
theorem omitExtend_apply_ne (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) {i : ι}
    (hi : i ≠ j₀) : omitExtend j₀ u i = u ⟨i, hi⟩ := by simp [omitExtend_def, hi]

/-- The coordinates of `Affine.Simplex.omitExtend j₀ u` sum to $1$. -/
@[simp, grind =]
theorem sum_omitExtend (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    ∑ i : ι, omitExtend j₀ u i = 1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, omitExtend_apply_self]
  have hsum : (∑ j : {j : ι // j ≠ j₀}, omitExtend j₀ u j.1) = ∑ j, u j :=
    Fintype.sum_congr _ _ fun j ↦ omitExtend_apply_ne j₀ u j.2
  rw [hsum, sub_add_cancel]

/-- For every $j_0 \in \iota$, `Affine.Simplex.omitExtend j₀` is continuous. -/
@[fun_prop]
theorem continuous_omitExtend (j₀ : ι) : Continuous (omitExtend j₀) := (omitExtend j₀).continuous

/-- `Affine.Simplex.omitExtend j₀` has constant Fréchet derivative `(omitExtend j₀).contLinear`. -/
theorem hasFDerivAt_omitExtend (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    HasFDerivAt (omitExtend j₀) (omitExtend j₀).contLinear u := (omitExtend j₀).hasFDerivAt

/-- For every $j_0 \in \iota$, `Affine.Simplex.omitExtend j₀` is Fréchet differentiable. -/
@[fun_prop]
theorem differentiable_omitExtend (j₀ : ι) : Differentiable ℝ (omitExtend j₀) :=
  (omitExtend j₀).differentiable

/-- The directional derivative of `Affine.Simplex.omitExtend j₀` along $e_j$ ($j \ne j_0$) equals
the standard simplex edge vector $e_j - e_{j_0}$. -/
theorem fderiv_omitExtend_single_one (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀})
    (j : {j : ι // j ≠ j₀}) :
    fderiv ℝ (omitExtend j₀) u (EuclideanSpace.single j 1) =
      Pi.single j.1 (1 : ℝ) - Pi.single j₀ (1 : ℝ) := by
  rw [(omitExtend j₀).fderiv, ContinuousAffineMap.coe_contLinear, omitExtend_linear]
  ext i
  by_cases hi : i = j₀
  · subst hi; simp [j.2.symm]
  · by_cases hij : i = j.1
    · subst hij; simp [hi]
    · simp [hi, hij, show (⟨i, hi⟩ : {j : ι // j ≠ j₀}) ≠ j from
        fun h ↦ hij (congrArg Subtype.val h)]

/-- Projecting away from $j_0$ after `Affine.Simplex.omitExtend j₀` recovers $u$. -/
@[simp]
theorem omitProject_omitExtend (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    omitProject j₀ (omitExtend j₀ u) = u := by ext j; simp [j.2]

/-- Extending after `Affine.Simplex.omitProject j₀` recovers any weight tuple summing to $1$. -/
theorem omitExtend_omitProject_of_sum_eq_one (j₀ : ι) {w : ι → ℝ} (hw : ∑ i, w i = 1) :
    omitExtend j₀ (omitProject j₀ w) = w := by
  ext i
  by_cases hi : i = j₀
  · subst hi
    rw [omitExtend_apply_self, sub_eq_iff_eq_add]
    simpa [omitProject_apply] using hw.symm.trans (Fintype.sum_eq_add_sum_subtype_ne w i)
  · simp [hi]

/-- For every $j_0 \in \iota$, `Affine.Simplex.omitExtend j₀` is injective. -/
theorem injective_omitExtend (j₀ : ι) : Function.Injective (omitExtend j₀) := fun u v h ↦ by
  simpa using congrArg (omitProject j₀) h

end OmitExtend

section StdSimplexCorrespondence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Affine.Simplex.omitExtend j₀ u` lies in the `Convexity.StdSimplex ℝ ι` weight range iff $u$
is non-negative with coordinate sum at most $1$. -/
theorem omitExtend_mem_stdSimplex_iff (j₀ : ι) (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    omitExtend j₀ u ∈
        Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) ↔
      (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ 1 := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, and_iff_left (sum_omitExtend j₀ u)]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
  · simpa [j.2] using h j.1
  · simpa [sub_nonneg] using h j₀
  · by_cases hi : i = j₀
    · subst hi; simpa [sub_nonneg] using h1
    · simpa [hi] using h0 ⟨i, hi⟩

/-- `Affine.Simplex.omitExtend j₀ u` lies in the standard simplex with $0 < w_{j_0}$ iff
$u \in \mathrm{omitChartSet}\,j_0$. -/
theorem omitExtend_mem_stdSimplex_and_pos_iff (j₀ : ι)
    (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    omitExtend j₀ u ∈
        {w ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) |
          0 < w j₀} ↔
      u ∈ omitChartSet j₀ := by
  rw [Set.mem_sep_iff, omitExtend_mem_stdSimplex_iff, omitExtend_apply_self,
    mem_omitChartSet_iff, sub_pos]
  exact ⟨fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.le⟩, h1⟩⟩

/-- `Affine.Simplex.omitExtend j₀` maps `Affine.Simplex.omitChartSet j₀` bijectively onto
$\{w \in \Delta(\mathrm{StdSimplex}) \mid 0 < w_{j_0}\}$. -/
theorem bijOn_omitExtend_omitChartSet (j₀ : ι) :
    Set.BijOn (omitExtend j₀) (omitChartSet j₀)
      {w ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) | 0 < w j₀} := by
  refine ⟨fun u hu ↦ (omitExtend_mem_stdSimplex_and_pos_iff j₀ u).mpr hu,
    (injective_omitExtend j₀).injOn, fun w hw ↦ ?_⟩
  have hw1 : ∑ i, w i = 1 := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hw.1).2
  refine ⟨omitProject j₀ w, ?_, omitExtend_omitProject_of_sum_eq_one j₀ hw1⟩
  rw [← omitExtend_mem_stdSimplex_and_pos_iff, omitExtend_omitProject_of_sum_eq_one j₀ hw1]
  exact hw

/-- `Affine.Simplex.omitExtend j₀ u` lies in the open standard simplex iff
$u \in \mathrm{interior}(\mathrm{omitChartSet}\,j_0)$. -/
theorem omitExtend_mem_openStdSimplex_iff (j₀ : ι)
    (u : EuclideanSpace ℝ {j : ι // j ≠ j₀}) :
    omitExtend j₀ u ∈
        {w ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) |
          ∀ i, 0 < w i} ↔
      u ∈ interior (omitChartSet j₀) := by
  rw [Set.mem_sep_iff, omitExtend_mem_stdSimplex_iff, mem_interior_omitChartSet_iff]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨fun j ↦ (h0 j).le, h1.le⟩, ?_⟩⟩
  · simpa [j.2] using hpos j.1
  · simpa [sub_pos] using hpos j₀
  · intro i
    by_cases hi : i = j₀
    · subst hi; simpa [sub_pos] using h1
    · simpa [hi] using h0 ⟨i, hi⟩

/-- `Affine.Simplex.omitExtend j₀` maps `interior (Affine.Simplex.omitChartSet j₀)` bijectively
onto $\{w \in \Delta(\mathrm{StdSimplex}) \mid \forall i,\ 0 < w_i\}$. -/
theorem bijOn_omitExtend_interior (j₀ : ι) :
    Set.BijOn (omitExtend j₀) (interior (omitChartSet j₀))
      {w ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) |
        ∀ i, 0 < w i} := by
  refine ⟨fun u hu ↦ (omitExtend_mem_openStdSimplex_iff j₀ u).mpr hu,
    (injective_omitExtend j₀).injOn, fun w hw ↦ ?_⟩
  have hw1 : ∑ i, w i = 1 := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hw.1).2
  refine ⟨omitProject j₀ w, ?_, omitExtend_omitProject_of_sum_eq_one j₀ hw1⟩
  rw [← omitExtend_mem_openStdSimplex_iff, omitExtend_omitProject_of_sum_eq_one j₀ hw1]
  exact hw

/-- Compatibility at $\iota = \mathrm{Fin}(k + 1)$ and $j_0 = 0$: `Affine.Simplex.omitExtend 0`
agrees with `Affine.Simplex.coordBarycentric`. -/
theorem omitExtend_zero_eq_coordBarycentric {k : ℕ}
    (u : EuclideanSpace ℝ {j : Fin (k + 1) // j ≠ 0}) :
    omitExtend (0 : Fin (k + 1)) u =
      coordBarycentric
        (WithLp.toLp 2 (fun i : Fin k ↦ u ⟨i.succ, Fin.succ_ne_zero i⟩)) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    have hsum : (∑ j : {j : Fin (k + 1) // j ≠ 0}, u j) =
        ∑ i : Fin k, u ⟨i.succ, Fin.succ_ne_zero i⟩ := by
      rw [← (finSuccAboveEquiv (0 : Fin (k + 1))).sum_comp]
      exact Fintype.sum_congr _ _ fun i ↦ by simp [finSuccAboveEquiv_apply]
    simp [hsum]
  | succ i => simp [Fin.succ_ne_zero i]

/-- Reindexing $\alpha \in \mathbb{R}^k$ along `finSuccAboveEquiv 0` identifies
`Affine.Simplex.omitExtend 0` with `Affine.Simplex.coordBarycentric α`. -/
theorem omitExtend_zero_piLpCongrLeft_eq_coordBarycentric {k : ℕ}
    (α : EuclideanSpace ℝ (Fin k)) :
    omitExtend (0 : Fin (k + 1))
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finSuccAboveEquiv (0 : Fin (k + 1))) α) =
      coordBarycentric α := by
  rw [omitExtend_zero_eq_coordBarycentric]; rfl

end StdSimplexCorrespondence

section ConcreteWitnesses

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$, $(1/4, 1/4)$ lies in
`interior (Affine.Simplex.omitChartSet 1)`. -/
theorem quarter_mem_interior_omitChartSet_fin_three :
    WithLp.toLp 2 (fun _ : {j : Fin 3 // j ≠ 1} ↦ (1 / 4 : ℝ)) ∈
      interior (omitChartSet (1 : Fin 3)) := by
  rw [mem_interior_omitChartSet_iff]
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  have hcard : Fintype.card {j : Fin 3 // j ≠ 1} = 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  simp [hcard]; norm_num

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$, `interior (Affine.Simplex.omitChartSet 1)` is
nonempty. -/
theorem exists_mem_interior_omitChartSet_fin_three :
    ∃ u : EuclideanSpace ℝ {j : Fin 3 // j ≠ 1}, u ∈ interior (omitChartSet (1 : Fin 3)) :=
  ⟨_, quarter_mem_interior_omitChartSet_fin_three⟩

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$, `Affine.Simplex.omitChartSet 1` is nontrivial. -/
instance instNontrivialOmitChartSetFinThree :
    Nontrivial (omitChartSet (1 : Fin 3)) := by
  refine ⟨⟨0, zero_mem_omitChartSet (1 : Fin 3)⟩,
    ⟨WithLp.toLp 2 (fun _ : {j : Fin 3 // j ≠ 1} ↦ (1 / 4 : ℝ)),
      interior_subset quarter_mem_interior_omitChartSet_fin_three⟩, ?_⟩
  intro h
  have h0 := congr_fun (congrArg (fun x : omitChartSet (1 : Fin 3) ↦ ⇑x.1) h) ⟨0, by decide⟩
  norm_num at h0

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$, `Affine.Simplex.omitChartSet 1` is nontrivial. -/
theorem nontrivial_omitChartSet_fin_three : Nontrivial (omitChartSet (1 : Fin 3)) := inferInstance

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$,
$0 \notin \mathrm{interior}(\mathrm{omitChartSet}\,1)$. -/
theorem zero_notMem_interior_omitChartSet_fin_three :
    (0 : EuclideanSpace ℝ {j : Fin 3 // j ≠ 1}) ∉ interior (omitChartSet (1 : Fin 3)) := by
  rw [mem_interior_omitChartSet_iff]
  exact fun h ↦ lt_irrefl (0 : ℝ) (h.1 ⟨0, by decide⟩)

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$, $e_0 \notin \mathrm{omitChartSet}\,1$. -/
theorem single_zero_notMem_omitChartSet_fin_three :
    EuclideanSpace.single (⟨0, by decide⟩ : {j : Fin 3 // j ≠ 1}) (1 : ℝ) ∉
      omitChartSet (1 : Fin 3) := by simp

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$, there exists a point outside `omitChartSet 1`. -/
theorem exists_notMem_omitChartSet_fin_three :
    ∃ u : EuclideanSpace ℝ {j : Fin 3 // j ≠ 1}, u ∉ omitChartSet (1 : Fin 3) :=
  ⟨_, single_zero_notMem_omitChartSet_fin_three⟩

/-- On $\mathrm{Fin}\,3$ omitting vertex $1$, there exist an interior point and a boundary point
outside `omitChartSet 1` whose `omitExtend 1` image lies in the standard simplex. -/
theorem exists_omitChartSet_fin_three_mem_interior_notMem :
    ∃ u ∈ interior (omitChartSet (1 : Fin 3)),
      ∃ v ∉ omitChartSet (1 : Fin 3),
        omitExtend (1 : Fin 3) v ∈
          Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ)) := by
  refine ⟨_, quarter_mem_interior_omitChartSet_fin_three,
    EuclideanSpace.single ⟨0, by decide⟩ (1 : ℝ), single_zero_notMem_omitChartSet_fin_three, ?_⟩
  rw [omitExtend_mem_stdSimplex_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hj : j = ⟨0, by decide⟩ <;> simp [hj]

end ConcreteWitnesses

end Affine.Simplex
