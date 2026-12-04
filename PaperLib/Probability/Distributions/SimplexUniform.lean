module

public import PaperLib.Probability.PointProcess.SimplexUniform
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.Probability.HasLaw
public import TauCeti.Geometry.Convex.FullSimplex
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform Distributions on Standard Simplices and Simplex Caps

This module unifies the standard $p$-dimensional simplex uniform probability models in
`EuclideanSpace ℝ (Fin (p + 1))` and `EuclideanSpace ℝ (Fin p)` and establishes the cap
homothety and conditional uniform representation:

1. **Standard Euclidean simplex, simplex caps, and homothety maps**:
   `ProbabilityTheory.stdSimplexEucl`, `ProbabilityTheory.simplexCap`, and
   `ProbabilityTheory.simplexCapMap`, together with convexity, closedness, compactness,
   measurability, and coordinate evaluation APIs.
2. **Chart, full-simplex, and exponential-normalization identifications**:
   the affine chart `ProbabilityTheory.stdSimplexChart` mapping `Fin p → ℝ` onto the hyperplane
   `∑ i, x i = 1`, proving that the symmetric Dirichlet law
   `TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))` coincides with:
   - the pushforward of `ProbabilityTheory.simplexUniformMeasure p 1` under `stdSimplexChart p`
     (`ProbabilityTheory.dirichletMeasure_ones_eq_map_simplexUniformMeasure`),
   - the pushforward of normalized Lebesgue measure on `TauCeti.fullSimplex p` under
     `TauCeti.simplexMapAmbient (Fin.succAbove 0)`
     (`ProbabilityTheory.dirichletMeasure_ones_eq_map_fullSimplex`), and
   - the pushforward of i.i.d. unit-rate exponential laws under
     `TauCeti.Probability.dirichletNormalize`
     (`ProbabilityTheory.dirichletMeasure_ones_eq_map_expNormalize`).
3. **Normalized $p$-dimensional Euclidean Hausdorff measure on the standard simplex**:
   identifying `stdSimplexEucl (p + 1)` with the closed interior of the standard affine
   $p$-simplex `ProbabilityTheory.stdAffineSimplex p`, proving
   `0 < μHE[p] (stdSimplexEucl (p + 1))` and `μHE[p] (stdSimplexEucl (p + 1)) < ∞`, and showing
   by Haar uniqueness on the simplex hyperplane that
   `dirichletMeasure (fun _ ↦ 1) = μHE[p][|stdSimplexEucl (p + 1)]`
   (`ProbabilityTheory.dirichletMeasure_ones_eq_cond_euclideanHausdorffMeasure`).
4. **Simplex cap volume and conditional cap uniformity**:
   proving `simplexCap (p + 1) α i = simplexCapMap (p + 1) α i '' stdSimplexEucl (p + 1)` for
   `0 < α ≤ 1`, deducing the exact cap Hausdorff volume scaling
   `μHE[p].real (simplexCap (p + 1) α i) = α ^ p * μHE[p].real (stdSimplexEucl (p + 1))` via
   `MeasureTheory.euclideanHausdorffMeasure_homothety_image`, proving conditional cap invariance
   `(dirichletMeasure (fun _ ↦ 1))[|simplexCap (p + 1) α i] =`
   `(dirichletMeasure (fun _ ↦ 1)).map (simplexCapMap (p + 1) α i)`, and showing that
   `simplexCapMap (p + 1) α i (dirichletNormalize E)` has law `μHE[p][|simplexCap (p + 1) α i]`
   for i.i.d. `expMeasure 1` variables `E`
   (`ProbabilityTheory.hasLaw_simplexCapMap_dirichletNormalize_exp`), together with $p = 0$ and
   $p = 1$ base-case witnesses.

## Main declarations

- `ProbabilityTheory.stdSimplexEucl`, `ProbabilityTheory.stdSimplexEucl_def`,
  `ProbabilityTheory.mem_stdSimplexEucl_iff`, `ProbabilityTheory.convex_stdSimplexEucl`,
  `ProbabilityTheory.isClosed_stdSimplexEucl`, `ProbabilityTheory.isCompact_stdSimplexEucl`,
  `ProbabilityTheory.measurableSet_stdSimplexEucl`: standard simplex in `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.simplexCap`, `ProbabilityTheory.simplexCap_def`,
  `ProbabilityTheory.mem_simplexCap_iff`, `ProbabilityTheory.measurableSet_simplexCap`,
  `ProbabilityTheory.convex_simplexCap`, `ProbabilityTheory.isCompact_simplexCap`,
  `ProbabilityTheory.simplexCapMap`, `ProbabilityTheory.simplexCapMap_def`,
  `ProbabilityTheory.simplexCapMap_apply`, `ProbabilityTheory.measurable_simplexCapMap`,
  `ProbabilityTheory.continuous_simplexCapMap`: vertex cap and cap homothety map.
- `ProbabilityTheory.stdSimplexChart`, `ProbabilityTheory.stdSimplexChart_def`,
  `ProbabilityTheory.stdSimplexChart_apply`,
  `ProbabilityTheory.dirichletMeasure_ones_eq_map_simplexUniformMeasure`,
  `ProbabilityTheory.dirichletMeasure_ones_eq_map_fullSimplex`,
  `ProbabilityTheory.dirichletMeasure_ones_eq_map_expNormalize`: chart, full-simplex, and
  normalized-exponential representations of the symmetric Dirichlet law.
- `ProbabilityTheory.stdAffineSimplex`,
  `ProbabilityTheory.closedInterior_stdAffineSimplex`,
  `ProbabilityTheory.euclideanHausdorffMeasure_stdSimplexEucl_pos`,
  `ProbabilityTheory.euclideanHausdorffMeasure_stdSimplexEucl_lt_top`,
  `ProbabilityTheory.dirichletMeasure_ones_eq_cond_euclideanHausdorffMeasure`: normalized
  Euclidean Hausdorff measure identification on `stdSimplexEucl (p + 1)`.
- `ProbabilityTheory.simplexCap_eq_image_simplexCapMap`,
  `ProbabilityTheory.euclideanHausdorffMeasure_simplexCap`,
  `ProbabilityTheory.dirichletMeasure_ones_cond_simplexCap`,
  `ProbabilityTheory.hasLaw_simplexCapMap_dirichletNormalize_exp`,
  `ProbabilityTheory.stdSimplexEucl_one_eq_singleton`,
  `ProbabilityTheory.euclideanHausdorffMeasure_simplexCap_one`: cap volume scaling, conditional
  cap uniformity, i.i.d. exponential realization, and $p = 0, 1$ base-case witnesses.
-/

public section

noncomputable section

open Affine AffineSubspace Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Standard Simplex, Vertex Caps, and Homothety Maps in Euclidean Space -/

/-- The standard $(d - 1)$-dimensional probability simplex embedded in `EuclideanSpace ℝ (Fin d)`:
$\Delta^{d-1} = \{x \in \mathbb{R}^d : (\forall i,\, 0 \le x_i) \wedge \sum_i x_i = 1\}$. -/
def stdSimplexEucl (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Defining equation for `ProbabilityTheory.stdSimplexEucl`. -/
theorem stdSimplexEucl_def (d : ℕ) :
    stdSimplexEucl d = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by rfl

@[simp, grind =]
theorem mem_stdSimplexEucl_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdSimplexEucl d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by rfl

/-- The standard simplex `stdSimplexEucl d` is convex. -/
theorem convex_stdSimplexEucl (d : ℕ) : Convex ℝ (stdSimplexEucl d) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_stdSimplexEucl_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- The standard simplex `stdSimplexEucl d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_stdSimplexEucl (d : ℕ) : IsClosed (stdSimplexEucl d) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun i : Fin d ↦
        isClosed_le continuous_const (EuclideanSpace.proj i).continuous
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∑ i, x i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- The standard simplex `stdSimplexEucl d` is Borel measurable. -/
theorem measurableSet_stdSimplexEucl (d : ℕ) : MeasurableSet (stdSimplexEucl d) :=
  (isClosed_stdSimplexEucl d).measurableSet

/-- The standard simplex `stdSimplexEucl d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_stdSimplexEucl (d : ℕ) : IsCompact (stdSimplexEucl d) := by
  have hsub : stdSimplexEucl d ⊆
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc 0 1 := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    rw [← hx.2]
    exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
  have hcomp : IsCompact
      ((EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc 0 1) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact hcomp.of_isClosed_subset (isClosed_stdSimplexEucl d) hsub

@[simp]
theorem stdSimplexEucl_zero : stdSimplexEucl 0 = ∅ := by
  ext x
  simp

/-- The $i$-th standard basis vector `EuclideanSpace.single i 1` belongs to `stdSimplexEucl d`. -/
theorem single_mem_stdSimplexEucl {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ stdSimplexEucl d := by
  simp only [mem_stdSimplexEucl_iff, PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, and_true]
  intro j
  split_ifs <;> norm_num

/-- In positive ambient dimension $p + 1$, `stdSimplexEucl (p + 1)` is nonempty. -/
theorem stdSimplexEucl_nonempty (p : ℕ) : (stdSimplexEucl (p + 1)).Nonempty :=
  ⟨EuclideanSpace.single 0 1, single_mem_stdSimplexEucl 0⟩

/-- The vertex cap of height $\alpha$ at vertex $i$ of `stdSimplexEucl d`:
$\{x \in \Delta^{d-1} : 1 - \alpha \le x_i\}$. -/
def simplexCap (d : ℕ) (α : ℝ) (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ stdSimplexEucl d | 1 - α ≤ x i}

/-- Defining equation for `ProbabilityTheory.simplexCap`. -/
theorem simplexCap_def (d : ℕ) (α : ℝ) (i : Fin d) :
    simplexCap d α i = {x ∈ stdSimplexEucl d | 1 - α ≤ x i} := by rfl

@[simp, grind =]
theorem mem_simplexCap_iff {d : ℕ} {α : ℝ} {i : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexCap d α i ↔ ((∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) ∧ 1 - α ≤ x i := by rfl

/-- The simplex cap `simplexCap d α i` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_simplexCap (d : ℕ) (α : ℝ) (i : Fin d) : IsClosed (simplexCap d α i) :=
  (isClosed_stdSimplexEucl d).inter
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous)

/-- The simplex cap `simplexCap d α i` is Borel measurable. -/
theorem measurableSet_simplexCap (d : ℕ) (α : ℝ) (i : Fin d) : MeasurableSet (simplexCap d α i) :=
  (isClosed_simplexCap d α i).measurableSet

/-- The simplex cap `simplexCap d α i` is convex. -/
theorem convex_simplexCap (d : ℕ) (α : ℝ) (i : Fin d) : Convex ℝ (simplexCap d α i) := by
  have heq : simplexCap d α i = stdSimplexEucl d ∩ {x : EuclideanSpace ℝ (Fin d) | 1 - α ≤ x i} :=
    rfl
  rw [heq]
  refine (convex_stdSimplexEucl d).inter fun x hx y hy a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc
    1 - α = (a + b) * (1 - α) := by rw [hab, one_mul]
    _ = a * (1 - α) + b * (1 - α) := add_mul a b (1 - α)
    _ ≤ a * x i + b * y i :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- The simplex cap `simplexCap d α i` is compact. -/
theorem isCompact_simplexCap (d : ℕ) (α : ℝ) (i : Fin d) : IsCompact (simplexCap d α i) :=
  (isCompact_stdSimplexEucl d).of_isClosed_subset (isClosed_simplexCap d α i) (fun _ hx ↦ hx.1)

/-- The homothety centered at vertex $e_i$ with ratio $\alpha$:
$T_{i,\alpha}(q) = (1 - \alpha) e_i + \alpha q$. -/
def simplexCapMap (d : ℕ) (α : ℝ) (i : Fin d) (q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - α) • EuclideanSpace.single i 1 + α • q

/-- Defining equation for `ProbabilityTheory.simplexCapMap`. -/
theorem simplexCapMap_def (d : ℕ) (α : ℝ) (i : Fin d) :
    simplexCapMap d α i =
      fun q : EuclideanSpace ℝ (Fin d) ↦ (1 - α) • EuclideanSpace.single i 1 + α • q := by
  rfl

@[simp]
theorem simplexCapMap_apply (d : ℕ) (α : ℝ) (i : Fin d) (q : EuclideanSpace ℝ (Fin d)) :
    simplexCapMap d α i q = (1 - α) • EuclideanSpace.single i 1 + α • q := by rfl

private theorem simplexCapMap_eq_homothety (d : ℕ) (α : ℝ) (i : Fin d) :
    simplexCapMap d α i = AffineMap.homothety (EuclideanSpace.single i (1 : ℝ)) α := by
  ext q j
  simp only [simplexCapMap_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The cap homothety map `simplexCapMap d α i` is continuous. -/
@[fun_prop]
theorem continuous_simplexCapMap (d : ℕ) (α : ℝ) (i : Fin d) :
    Continuous (simplexCapMap d α i) := by
  rw [simplexCapMap_def]
  fun_prop

/-- The cap homothety map `simplexCapMap d α i` is Borel measurable. -/
@[fun_prop]
theorem measurable_simplexCapMap (d : ℕ) (α : ℝ) (i : Fin d) :
    Measurable (simplexCapMap d α i) :=
  (continuous_simplexCapMap d α i).measurable

/-! ### Chart, Full-Simplex, and Exponential-Normalization Representations -/

/-- The canonical affine chart from $\mathbb{R}^p$ onto the hyperplane
$\{x \in \mathbb{R}^{p+1} : \sum_i x_i = 1\}$, sending $y = (y_0, \dots, y_{p-1})$ to
$(1 - \sum_{k=0}^{p-1} y_k,\, y_0, \dots, y_{p-1})$. -/
def stdSimplexChart (p : ℕ) : (Fin p → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin (p + 1)) where
  toFun y := WithLp.toLp 2 (Fin.cons (1 - ∑ k, y k) y)
  linear :=
    { toFun := fun y ↦ WithLp.toLp 2 (Fin.cons (-∑ k, y k) y)
      map_add' := fun y z ↦ by
        ext i
        cases i using Fin.cases with
        | zero =>
          simp only [WithLp.ofLp_add, Pi.add_apply, Fin.cons_zero, Finset.sum_add_distrib]
          ring
        | succ k => simp
      map_smul' := fun c y ↦ by
        ext i
        cases i using Fin.cases with
        | zero => simp [Finset.mul_sum]
        | succ k => simp }
  map_vadd' y z := by
    ext i
    cases i using Fin.cases with
    | zero => simp [Finset.sum_add_distrib]; ring
    | succ k => simp [add_comm]
  cont := by
    refine (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      fun_prop
    | succ k => simpa using continuous_apply k

/-- Defining equation for `ProbabilityTheory.stdSimplexChart`. -/
theorem stdSimplexChart_def (p : ℕ) :
    ⇑(stdSimplexChart p) =
      fun y : Fin p → ℝ ↦ WithLp.toLp 2 (Fin.cons (1 - ∑ k, y k) y) := by rfl

@[simp]
theorem stdSimplexChart_apply (p : ℕ) (y : Fin p → ℝ) :
    stdSimplexChart p y = WithLp.toLp 2 (Fin.cons (1 - ∑ k, y k) y) := by rfl

theorem stdSimplexChart_apply_zero (p : ℕ) (y : Fin p → ℝ) :
    stdSimplexChart p y 0 = 1 - ∑ k, y k := by rfl

theorem stdSimplexChart_apply_succ (p : ℕ) (y : Fin p → ℝ) (k : Fin p) :
    stdSimplexChart p y k.succ = y k := by rfl

theorem sum_stdSimplexChart (p : ℕ) (y : Fin p → ℝ) :
    ∑ i, stdSimplexChart p y i = 1 := by
  rw [Fin.sum_univ_succ]
  simp

/-- A point $y \in \mathbb{R}^p$ belongs to `closedSimplex p 1` if and only if its chart image
`stdSimplexChart p y` lies in `stdSimplexEucl (p + 1)`. -/
theorem stdSimplexChart_mem_stdSimplexEucl_iff (p : ℕ) (y : Fin p → ℝ) :
    stdSimplexChart p y ∈ stdSimplexEucl (p + 1) ↔ y ∈ closedSimplex p 1 := by
  simp only [mem_stdSimplexEucl_iff, sum_stdSimplexChart, and_true, Fin.forall_fin_succ,
    stdSimplexChart_apply_zero, stdSimplexChart_apply_succ, sub_nonneg, mem_closedSimplex_iff]
  tauto

/-- `stdSimplexChart p` agrees with `TauCeti.simplexMapAmbient (Fin.succAbove 0)` composed with
`(EuclideanSpace.equiv (Fin p) ℝ).symm`. -/
theorem stdSimplexChart_eq_simplexMapAmbient (p : ℕ) (y : Fin p → ℝ) :
    stdSimplexChart p y =
      TauCeti.simplexMapAmbient (Fin.succAbove 0) ((EuclideanSpace.equiv (Fin p) ℝ).symm y) := by
  rw [TauCeti.simplexMapAmbient_succAbove_zero]
  rfl

private def chartSuccEquiv (p : ℕ) : {i : Fin (p + 1) // i ≠ 0} ≃ Fin p where
  toFun j := j.1.pred j.2
  invFun k := ⟨k.succ, Fin.succ_ne_zero k⟩
  left_inv j := Subtype.ext (Fin.succ_pred j.1 j.2)
  right_inv k := Fin.pred_succ k

private theorem dirichletChart_zero_eq_stdSimplexChart (p : ℕ)
    (x : {i : Fin (p + 1) // i ≠ 0} → ℝ) :
    TauCeti.Probability.dirichletChart (0 : Fin (p + 1)) x =
      stdSimplexChart p (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (chartSuccEquiv p) x) := by
  have hsum : ∑ j : {i : Fin (p + 1) // i ≠ 0}, x j =
      ∑ k : Fin p, MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (chartSuccEquiv p) x k := by
    refine Fintype.sum_equiv (chartSuccEquiv p) _ _ fun j ↦ ?_
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (chartSuccEquiv p) x j
    exact h.symm
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [TauCeti.Probability.dirichletChart_apply_self, stdSimplexChart_apply_zero, hsum]
  | succ k =>
    rw [TauCeti.Probability.dirichletChart_apply_of_ne 0 x (Fin.succ_ne_zero k),
      stdSimplexChart_apply_succ]
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ)
      (chartSuccEquiv p) x ⟨k.succ, Fin.succ_ne_zero k⟩
    simpa [chartSuccEquiv] using h.symm

private theorem volume_boundary_closedSimplex_one (p : ℕ) :
    (volume : Measure (Fin p → ℝ))
      {y ∈ closedSimplex p 1 | (∃ k, y k = 0) ∨ ∑ k, y k = 1} = 0 := by
  have hsub : {y ∈ closedSimplex p 1 | (∃ k, y k = 0) ∨ ∑ k, y k = 1} ⊆
      (⋃ k : Fin p, {y : Fin p → ℝ | y k = 0}) ∪ {y : Fin p → ℝ | ∑ k, y k = 1} := by
    rintro y ⟨_, hk | hs⟩
    · rcases hk with ⟨k, hk⟩
      exact Or.inl (Set.mem_iUnion.2 ⟨k, hk⟩)
    · exact Or.inr hs
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun k ↦ ?_
    have hker : {y : Fin p → ℝ | y k = 0} =
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k).ker : Set (Fin p → ℝ)) := rfl
    rw [hker]
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : (Pi.single k (1 : ℝ) : Fin p → ℝ) ∈
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k).ker := by
      rw [htop]
      trivial
    simp at hmem
  · cases p with
    | zero =>
      have hemp : {y : Fin 0 → ℝ | ∑ k, y k = 1} = ∅ := by
        ext y
        simp
      rw [hemp, measure_empty]
    | succ q =>
      let f : (Fin (q + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y ↦ ∑ k, y k
          map_add' := fun y z ↦ Finset.sum_add_distrib
          map_smul' := fun c y ↦ by simp [Finset.mul_sum] }
      have hshift : {y : Fin (q + 1) → ℝ | ∑ k, y k = 1} =
          (fun y : Fin (q + 1) → ℝ ↦ y + Pi.single 0 1) '' (LinearMap.ker f : Set _) := by
        ext y
        simp only [mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, f,
          LinearMap.coe_mk, AddHom.coe_mk]
        refine ⟨fun hy ↦ ⟨y - Pi.single 0 1, ?_, sub_add_cancel y _⟩, ?_⟩
        · simp [Finset.sum_sub_distrib, hy]
        · rintro ⟨z, hz, rfl⟩
          simp [Finset.sum_add_distrib, hz]
      rw [hshift, image_add_right, measure_preimage_add_right]
      refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
      have hmem : (Pi.single (0 : Fin (q + 1)) (1 : ℝ)) ∈ LinearMap.ker f := by
        rw [htop]
        trivial
      simp [f] at hmem

/-- **Chart representation of the symmetric Dirichlet law.** The Dirichlet distribution with unit
concentration parameters on `EuclideanSpace ℝ (Fin (p + 1))` equals the pushforward of
`simplexUniformMeasure p 1` under `stdSimplexChart p`. -/
theorem dirichletMeasure_ones_eq_map_simplexUniformMeasure (p : ℕ) :
    TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ)) =
      (simplexUniformMeasure p 1).map (stdSimplexChart p) := by
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
    (fun _ ↦ zero_lt_one) (0 : Fin (p + 1))]
  let e := chartSuccEquiv p
  let Φ := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hΦ : MeasurePreserving Φ volume volume := volume_measurePreserving_piCongrLeft _ e
  have hchart_comp :
      TauCeti.Probability.dirichletChart (0 : Fin (p + 1)) = (stdSimplexChart p) ∘ Φ :=
    funext (dirichletChart_zero_eq_stdSimplexChart p)
  let U : Set (Fin p → ℝ) := {y | (∀ k, 0 < y k) ∧ ∑ k, y k < 1}
  have hmem_iff (x : {i : Fin (p + 1) // i ≠ 0} → ℝ) :
      x ∈ TauCeti.Probability.dirichletChartRegion (0 : Fin (p + 1)) ↔ Φ x ∈ U := by
    simp only [TauCeti.Probability.mem_dirichletChartRegion_iff, U, mem_ofPred_eq]
    have hsum : ∑ j : {i : Fin (p + 1) // i ≠ 0}, x j = ∑ k : Fin p, Φ x k := by
      refine Fintype.sum_equiv e _ _ fun j ↦ ?_
      exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e x j).symm
    rw [hsum]
    refine and_congr ⟨fun hx k ↦ ?_, fun hy j ↦ ?_⟩ Iff.rfl
    · have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e x (e.symm k)
      rw [Equiv.apply_symm_apply] at h
      dsimp only [Φ]
      rw [h]
      exact hx (e.symm k)
    · have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e x j
      rw [← h]
      exact hy (e j)
  have hpdf (x : {i : Fin (p + 1) // i ≠ 0} → ℝ) :
      TauCeti.Probability.dirichletChartPDF (fun _ : Fin (p + 1) ↦ (1 : ℝ)) 0 x =
        ENNReal.ofReal (p.factorial : ℝ) * U.indicator 1 (Φ x) := by
    by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion (0 : Fin (p + 1))
    · have hΦx : Φ x ∈ U := (hmem_iff x).1 hx
      rw [TauCeti.Probability.dirichletChartPDF_of_mem _ hx, indicator_of_mem hΦx, Pi.one_apply,
        mul_one]
      have hsum1 : ∑ _ : Fin (p + 1), (1 : ℝ) = (p : ℝ) + 1 := by simp
      rw [hsum1, Real.Gamma_nat_eq_factorial]
      simp
    · have hΦx : Φ x ∉ U := fun h ↦ hx ((hmem_iff x).2 h)
      rw [TauCeti.Probability.dirichletChartPDF_of_notMem _ hx, indicator_of_notMem hΦx, mul_zero]
  have hU_meas : MeasurableSet U := by
    have h1 : MeasurableSet {y : Fin p → ℝ | ∀ k, 0 < y k} := by
      simpa [Set.ofPred_forall] using
        MeasurableSet.iInter fun k : Fin p ↦
          measurableSet_lt measurable_const (measurable_pi_apply k)
    exact h1.inter (measurableSet_lt (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
      measurable_const)
  have hU_ae : (U : Set (Fin p → ℝ)) =ᵐ[volume] closedSimplex p 1 := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy ↦ ?_) measure_empty
      exfalso
      rcases hy with ⟨hyU, hnot⟩
      exact hnot (mem_closedSimplex_iff.2 ⟨fun k ↦ (hyU.1 k).le, hyU.2.le⟩)
    · refine measure_mono_null (fun y hy ↦ ?_) (volume_boundary_closedSimplex_one p)
      rcases hy with ⟨hcs, hnotU⟩
      have hcs' := mem_closedSimplex_iff.1 hcs
      refine ⟨hcs, ?_⟩
      by_cases hsum1 : ∑ k, y k = 1
      · exact Or.inr hsum1
      · refine Or.inl ?_
        by_contra hpos
        push Not at hpos
        exact hnotU ⟨fun k ↦ lt_of_le_of_ne (hcs'.1 k) (Ne.symm (hpos k)),
          lt_of_le_of_ne hcs'.2 hsum1⟩
  have hw_map : ((volume : Measure ({i : Fin (p + 1) // i ≠ 0} → ℝ)).withDensity
      (TauCeti.Probability.dirichletChartPDF (fun _ : Fin (p + 1) ↦ (1 : ℝ)) 0)).map Φ =
      simplexUniformMeasure p 1 := by
    ext B hB
    rw [Measure.map_apply Φ.measurable hB, withDensity_apply _ (Φ.measurable hB),
      simplexUniformMeasure_apply]
    have hcongr : ∀ x ∈ Φ ⁻¹' B,
        TauCeti.Probability.dirichletChartPDF (fun _ : Fin (p + 1) ↦ (1 : ℝ)) 0 x =
          (Φ ⁻¹' U).indicator (fun _ ↦ ENNReal.ofReal (p.factorial : ℝ)) x := by
      intro x _
      rw [hpdf x]
      by_cases hx : Φ x ∈ U
      · have hx' : x ∈ Φ ⁻¹' U := hx
        rw [indicator_of_mem hx, indicator_of_mem hx', Pi.one_apply, mul_one]
      · have hx' : x ∉ Φ ⁻¹' U := hx
        rw [indicator_of_notMem hx, indicator_of_notMem hx', mul_zero]
    rw [setLIntegral_congr_fun (Φ.measurable hB) hcongr,
      lintegral_indicator_const (Φ.measurable hU_meas),
      Measure.restrict_apply' (Φ.measurable hB),
      ← Set.preimage_inter,
      hΦ.measure_preimage (hU_meas.inter hB).nullMeasurableSet,
      measure_congr (Filter.EventuallyEqSet.inter hU_ae Filter.EventuallyEqSet.rfl)]
    simp [Set.inter_comm]
  rw [hchart_comp,
    ← Measure.map_map (stdSimplexChart p).continuous.measurable Φ.measurable,
    hw_map]

/-- **Full-simplex representation of the symmetric Dirichlet law.** Pushing normalized Lebesgue
measure on `TauCeti.fullSimplex p` along `TauCeti.simplexMapAmbient (Fin.succAbove 0)` yields
`TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))`. -/
theorem dirichletMeasure_ones_eq_map_fullSimplex (p : ℕ) :
    TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin p)))[|TauCeti.fullSimplex p]).map
        (TauCeti.simplexMapAmbient (Fin.succAbove 0)) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin p → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin p)
  have hpre : (@WithLp.ofLp 2 (Fin p → ℝ)) ⁻¹' closedSimplex p 1 = TauCeti.fullSimplex p := by
    ext x
    simp [TauCeti.mem_fullSimplex_iff, mem_closedSimplex_iff]
  have hrest := (hmp.restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm.measurableEmbedding (closedSimplex p 1)).map_eq
  have hcond_map : ((volume : Measure (EuclideanSpace ℝ (Fin p)))[|TauCeti.fullSimplex p]).map
      (@WithLp.ofLp 2 (Fin p → ℝ)) = simplexUniformMeasure p 1 := by
    rw [simplexUniformMeasure_eq_cond_volume zero_lt_one, ProbabilityTheory.cond,
      ProbabilityTheory.cond, ← hpre,
      ← hmp.measure_preimage (measurableSet_closedSimplex p 1).nullMeasurableSet,
      Measure.map_smul _ hmp.measurable.aemeasurable, hrest]
  rw [dirichletMeasure_ones_eq_map_simplexUniformMeasure, ← hcond_map,
    Measure.map_map (stdSimplexChart p).continuous.measurable hmp.measurable]
  congr 1
  refine funext fun x ↦ ?_
  exact stdSimplexChart_eq_simplexMapAmbient p x.ofLp

/-- **Exponential-normalization representation of the symmetric Dirichlet law.** Normalizing
$p + 1$ independent standard exponential random variables by their sum yields
`TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))`. -/
theorem dirichletMeasure_ones_eq_map_expNormalize (p : ℕ) :
    TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ)) =
      (Measure.pi fun _ : Fin (p + 1) ↦ expMeasure 1).map
        TauCeti.Probability.dirichletNormalize := by
  rw [TauCeti.Probability.dirichletMeasure_of_pos (fun _ ↦ zero_lt_one)]
  rfl

/-! ### Normalized $p$-Dimensional Euclidean Hausdorff Measure on the Standard Simplex -/

/-- The standard $p$-dimensional affine simplex in `EuclideanSpace ℝ (Fin (p + 1))` with vertices
at the standard basis vectors $e_0, \dots, e_p$. -/
def stdAffineSimplex (p : ℕ) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (p + 1))) p where
  points i := EuclideanSpace.single i 1
  independent :=
    (EuclideanSpace.orthonormal_single
      (𝕜 := ℝ) (ι := Fin (p + 1))).linearIndependent.affineIndependent

/-- The closed interior of `stdAffineSimplex p` coincides with `stdSimplexEucl (p + 1)`. -/
theorem closedInterior_stdAffineSimplex (p : ℕ) :
    (stdAffineSimplex p).closedInterior = stdSimplexEucl (p + 1) := by
  have hcomb (w : Fin (p + 1) → ℝ) (hw : ∑ i, w i = 1) :
      Finset.univ.affineCombination ℝ (stdAffineSimplex p).points w = WithLp.toLp 2 w := by
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w _ hw 0]
    ext j
    simp [Finset.weightedVSubOfPoint_apply, stdAffineSimplex, Pi.single_apply]
  ext x
  simp only [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_Icc,
    mem_ofPred_eq, mem_stdSimplexEucl_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hw01, rfl⟩
    rw [hcomb w hw]
    exact ⟨fun i ↦ (hw01 i).1, hw⟩
  · rintro ⟨hx0, hxsum⟩
    refine ⟨x.ofLp, hxsum, fun i ↦ ⟨hx0 i, ?_⟩, ?_⟩
    · rw [← hxsum]
      exact Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)
    · rw [hcomb x.ofLp hxsum]

/-- The $p$-dimensional Euclidean Hausdorff measure of `stdSimplexEucl (p + 1)` is strictly
positive. -/
theorem euclideanHausdorffMeasure_stdSimplexEucl_pos (p : ℕ) :
    0 < (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (stdSimplexEucl (p + 1)) := by
  rw [← closedInterior_stdAffineSimplex]
  have hvol := (stdAffineSimplex p).volume_eq_euclideanHausdorffMeasure_real_closedInterior
  have hpos : 0 < (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))).real
      (stdAffineSimplex p).closedInterior := by
    rw [← hvol]
    exact (stdAffineSimplex p).volume_pos
  exact (ENNReal.toReal_pos_iff.mp hpos).1

/-- The $p$-dimensional Euclidean Hausdorff measure of `stdSimplexEucl (p + 1)` is finite. -/
theorem euclideanHausdorffMeasure_stdSimplexEucl_lt_top (p : ℕ) :
    (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (stdSimplexEucl (p + 1)) < ⊤ := by
  rw [← closedInterior_stdAffineSimplex]
  have hvol := (stdAffineSimplex p).volume_eq_euclideanHausdorffMeasure_real_closedInterior
  have hpos : 0 < (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))).real
      (stdAffineSimplex p).closedInterior := by
    rw [← hvol]
    exact (stdAffineSimplex p).volume_pos
  exact (ENNReal.toReal_pos_iff.mp hpos).2

/-- **Normalized Hausdorff measure characterization of the symmetric Dirichlet law.** Conditioning
the $p$-dimensional Euclidean Hausdorff measure `μHE[p]` on `stdSimplexEucl (p + 1)` yields
`TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))`. -/
theorem dirichletMeasure_ones_eq_cond_euclideanHausdorffMeasure (p : ℕ) :
    TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ)) =
      (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))[|stdSimplexEucl (p + 1)] := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (p + 1))) :=
    affineSpan ℝ (Set.range (stdAffineSimplex p).points)
  have : Nonempty H :=
    ⟨⟨(stdAffineSimplex p).points 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩⟩
  have hfinrank : Module.finrank ℝ H.direction = p := by
    rw [direction_affineSpan]
    exact (stdAffineSimplex p).independent.finrank_vectorSpan (Fintype.card_fin (p + 1))
  have hsub : stdSimplexEucl (p + 1) ⊆ (H : Set (EuclideanSpace ℝ (Fin (p + 1)))) := by
    rw [← closedInterior_stdAffineSimplex]
    exact Affine.Simplex.closedInterior_subset_affineSpan
  have hx0_mem : stdSimplexChart p 0 ∈ H :=
    hsub ((stdSimplexChart_mem_stdSimplexEucl_iff p 0).2 (zero_mem_closedSimplex zero_le_one))
  let x₀ : H := ⟨stdSimplexChart p 0, hx0_mem⟩
  have hlin_mem (y : Fin p → ℝ) : (stdSimplexChart p).contLinear y ∈ H.direction := by
    have heq : (stdSimplexChart p).contLinear y =
        ∑ k : Fin p,
          y k • ((stdAffineSimplex p).points k.succ -ᵥ (stdAffineSimplex p).points 0) := by
      refine PiLp.ext fun i ↦ ?_
      cases i using Fin.cases with
      | zero =>
        simp [stdSimplexChart, stdAffineSimplex]
      | succ j =>
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · simp [stdSimplexChart, stdAffineSimplex]
        · intro k _ hkj
          have hne : j.succ ≠ k.succ := (Fin.succ_injective _).ne hkj.symm
          simp [stdAffineSimplex, hne]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
    rw [heq]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self k.succ) (Set.mem_range_self 0)
  let L₀ : (Fin p → ℝ) →ₗ[ℝ] H.direction :=
    { toFun := fun y ↦ ⟨(stdSimplexChart p).contLinear y, hlin_mem y⟩
      map_add' := fun y z ↦ Subtype.ext ((stdSimplexChart p).contLinear.map_add y z)
      map_smul' := fun c y ↦ Subtype.ext ((stdSimplexChart p).contLinear.map_smul c y) }
  have hL₀_inj : Function.Injective L₀ := by
    intro y z h
    have h' : (stdSimplexChart p).contLinear y = (stdSimplexChart p).contLinear z :=
      congrArg Subtype.val h
    ext k
    simpa [stdSimplexChart] using congrArg (fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ v k.succ) h'
  have hL₀_range : LinearMap.range L₀ = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((LinearEquiv.ofInjective L₀ hL₀_inj).finrank_eq.symm.trans (by simp [hfinrank]))
  let L : (Fin p → ℝ) ≃L[ℝ] H.direction :=
    ((LinearEquiv.ofInjective L₀ hL₀_inj).trans
      (LinearEquiv.ofTop _ hL₀_range)).toContinuousLinearEquiv
  let ψ : (Fin p → ℝ) ≃ₜ H :=
    L.toHomeomorph.trans (IsometryEquiv.vaddConst x₀).toHomeomorph
  have hψ_coe (y : Fin p → ℝ) :
      ((ψ y : H) : EuclideanSpace ℝ (Fin (p + 1))) = stdSimplexChart p y := by
    have h1 : ((ψ y : H) : EuclideanSpace ℝ (Fin (p + 1))) =
        (stdSimplexChart p).contLinear y + stdSimplexChart p 0 := rfl
    rw [h1]
    refine PiLp.ext fun i ↦ ?_
    cases i using Fin.cases with
    | zero =>
      simp only [PiLp.add_apply, stdSimplexChart_apply_zero, Pi.zero_apply,
        Finset.sum_const_zero, sub_zero]
      dsimp [stdSimplexChart, ContinuousAffineMap.contLinear]
      simp only [Fin.cons_zero]
      ring
    | succ j =>
      simp
      rfl
  let μ' : Measure (Fin p → ℝ) := (μHE[p] : Measure H).map ψ.symm
  have hμ'_eq_map : μ' = (volume : Measure H.direction).map L.symm := by
    have h1 : (μHE[Module.finrank ℝ H.direction] : Measure H) =
        (volume : Measure H.direction).map (IsometryEquiv.vaddConst x₀) :=
      EuclideanGeometry.euclideanHausdorffMeasure_eq x₀
    rw [hfinrank] at h1
    dsimp only [μ']
    rw [h1, Measure.map_map ψ.symm.measurable (IsometryEquiv.vaddConst x₀).continuous.measurable]
    congr 1
    ext v
    simp [ψ]
  have hμ'_haar : μ'.IsAddHaarMeasure := by
    rw [hμ'_eq_map]
    exact L.symm.toAddEquiv.isAddHaarMeasure_map volume L.symm.continuous L.continuous
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ' volume
  have hc_eq : μ' = c • volume := Measure.isAddLeftInvariant_eq_smul μ' volume
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hzero : μ' = 0 := by
      rw [hc_eq, hc0, zero_smul]
    exact (Measure.IsOpenPosMeasure.open_pos (μ := μ') Set.univ isOpen_univ Set.univ_nonempty)
      (by simp [hzero])
  have hH_eq : (μHE[p] : Measure H) = c • volume.map ψ := by
    have hmap : μ'.map ψ = (μHE[p] : Measure H) := by
      rw [Measure.map_map ψ.measurable ψ.symm.measurable]
      simp
    rw [← hmap, hc_eq, Measure.map_smul _ ψ.measurable.aemeasurable]
  have hchart_meas :
      (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))).restrict (H : Set _) =
        (c : ℝ≥0∞) • (volume : Measure (Fin p → ℝ)).map (stdSimplexChart p) := by
    have hrange : Set.range (Subtype.val : H → EuclideanSpace ℝ (Fin (p + 1))) = (H : Set _) :=
      Subtype.range_coe
    rw [← hrange, ← isometry_subtype_coe.map_euclideanHausdorffMeasure, hH_eq,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_map measurable_subtype_coe ψ.measurable]
    have hcomp : (Subtype.val : H → EuclideanSpace ℝ (Fin (p + 1))) ∘ ψ = stdSimplexChart p :=
      funext hψ_coe
    rw [hcomp, ENNReal.smul_def]
  let c' : ℝ≥0∞ := (c : ℝ≥0∞) * volume (closedSimplex p 1)
  have hvol_pos : volume (closedSimplex p 1) ≠ 0 := by
    rw [volume_closedSimplex zero_le_one]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvol_top : volume (closedSimplex p 1) ≠ ⊤ := by
    rw [volume_closedSimplex zero_le_one]
    exact ENNReal.ofReal_ne_top
  have hc'_ne_zero : c' ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.2 hc_ne) hvol_pos
  have hc'_ne_top : c' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hvol_top
  have hrest_eq :
      (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))).restrict (stdSimplexEucl (p + 1)) =
        c' • (simplexUniformMeasure p 1).map (stdSimplexChart p) := by
    rw [← Set.inter_eq_left.mpr hsub,
      ← Measure.restrict_restrict (measurableSet_stdSimplexEucl (p + 1)), hchart_meas,
      Measure.restrict_smul]
    ext B hB
    have hchart_m : Measurable (stdSimplexChart p) := (stdSimplexChart p).continuous.measurable
    have hpre : (stdSimplexChart p) ⁻¹' (B ∩ stdSimplexEucl (p + 1)) =
        (stdSimplexChart p) ⁻¹' B ∩ closedSimplex p 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, stdSimplexChart_mem_stdSimplexEucl_iff]
    dsimp only [c']
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_stdSimplexEucl (p + 1)),
      Measure.map_apply hchart_m (hB.inter (measurableSet_stdSimplexEucl (p + 1))),
      hpre, smul_apply, smul_eq_mul, Measure.map_apply hchart_m hB,
      simplexUniformMeasure_eq_cond_volume zero_lt_one, ProbabilityTheory.cond,
      smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_closedSimplex p 1),
      mul_assoc (c : ℝ≥0∞), ← mul_assoc (volume (closedSimplex p 1)),
      ENNReal.mul_inv_cancel hvol_pos hvol_top, one_mul]
  have htot :
      (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (stdSimplexEucl (p + 1)) = c' := by
    have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin (p + 1))) ↦ m Set.univ) hrest_eq
    have : IsProbabilityMeasure (simplexUniformMeasure p 1) :=
      isProbabilityMeasure_simplexUniformMeasure zero_lt_one
    have : IsProbabilityMeasure ((simplexUniformMeasure p 1).map (stdSimplexChart p)) :=
      ⟨by rw [Measure.map_apply (stdSimplexChart p).continuous.measurable MeasurableSet.univ]; simp⟩
    simpa [Measure.restrict_apply' (measurableSet_stdSimplexEucl (p + 1))] using h1
  rw [dirichletMeasure_ones_eq_map_simplexUniformMeasure, ProbabilityTheory.cond, hrest_eq, htot,
    smul_smul, ENNReal.inv_mul_cancel hc'_ne_zero hc'_ne_top, one_smul]

/-! ### Simplex Cap Volume and Conditional Cap Uniformity -/

/-- **Geometric image characterization of a simplex cap.** For $0 < \alpha \le 1$, the vertex cap
`simplexCap (p + 1) α i` equals the image of `stdSimplexEucl (p + 1)` under the homothety
`simplexCapMap (p + 1) α i`. -/
theorem simplexCap_eq_image_simplexCapMap {p : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (i : Fin (p + 1)) :
    simplexCap (p + 1) α i = simplexCapMap (p + 1) α i '' stdSimplexEucl (p + 1) := by
  ext y
  simp only [mem_simplexCap_iff, Set.mem_image, mem_stdSimplexEucl_iff, simplexCapMap_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hy0, hysum⟩, hyi⟩
    let q : EuclideanSpace ℝ (Fin (p + 1)) :=
      α⁻¹ • (y - (1 - α) • EuclideanSpace.single i 1)
    refine ⟨q, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · simp only [q, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.2 hα0.le) ?_
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte, mul_one]
        linarith
      · simp only [hj, ↓reduceIte, mul_zero, sub_zero]
        exact hy0 j
    · simp only [q, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hysum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_one]
      have hsub : 1 - (1 - α) = α := by ring
      rw [hsub, inv_mul_cancel₀ hα0.ne']
    · ext j
      simp only [q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hα0.ne']
      ring
  · rintro ⟨q, ⟨hq0, hqsum⟩, rfl⟩
    refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      refine add_nonneg ?_ (mul_nonneg hα0.le (hq0 j))
      split_ifs
      · linarith
      · simp
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hqsum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_one]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one, le_add_iff_nonneg_right]
      exact mul_nonneg hα0.le (hq0 i)

/-- **Simplex cap Euclidean Hausdorff measure scaling.** For $0 < \alpha \le 1$, the
$p$-dimensional Euclidean Hausdorff measure of `simplexCap (p + 1) α i` scales by $\alpha^p$:
$\mu_{\mathrm{HE}}^p(\mathrm{Cap}_{i,\alpha}) = \alpha^p\,\mu_{\mathrm{HE}}^p(\Delta^p)$. -/
theorem euclideanHausdorffMeasure_simplexCap {p : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (i : Fin (p + 1)) :
    (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))).real (simplexCap (p + 1) α i) =
      α ^ p *
        (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))).real (stdSimplexEucl (p + 1)) := by
  rw [simplexCap_eq_image_simplexCapMap hα0 hα1 i, simplexCapMap_eq_homothety,
    measureReal_def,
    MeasureTheory.euclideanHausdorffMeasure_homothety_image p
      (EuclideanSpace.single i (1 : ℝ)) hα0.ne' (stdSimplexEucl (p + 1)),
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hα0, measureReal_def]

/-- **Conditional cap uniformity of the symmetric Dirichlet law.** Conditioning
`TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))` on `simplexCap (p + 1) α i`
($0 < \alpha \le 1$) coincides with pushing the symmetric Dirichlet law forward along the cap
homothety `simplexCapMap (p + 1) α i`. -/
theorem dirichletMeasure_ones_cond_simplexCap {p : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (i : Fin (p + 1)) :
    (TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ)))[|
        simplexCap (p + 1) α i] =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))).map
        (simplexCapMap (p + 1) α i) := by
  have hsub : simplexCap (p + 1) α i ⊆ stdSimplexEucl (p + 1) := fun _ hx ↦ hx.1
  have hpos := euclideanHausdorffMeasure_stdSimplexEucl_pos p
  have hlt := euclideanHausdorffMeasure_stdSimplexEucl_lt_top p
  have hcap_lt : (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (simplexCap (p + 1) α i) < ⊤ :=
    (measure_mono hsub).trans_lt hlt
  have hcap_eq :
      (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (simplexCap (p + 1) α i) =
        ENNReal.ofReal (α ^ p) *
          (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (stdSimplexEucl (p + 1)) := by
    rw [← ENNReal.ofReal_toReal hcap_lt.ne, ← ENNReal.ofReal_toReal hlt.ne,
      ← measureReal_def, ← measureReal_def, euclideanHausdorffMeasure_simplexCap hα0 hα1 i,
      ENNReal.ofReal_mul (pow_nonneg hα0.le p)]
  have hcond_lhs :
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ)))[|
          simplexCap (p + 1) α i] =
        (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))[|simplexCap (p + 1) α i] := by
    rw [dirichletMeasure_ones_eq_cond_euclideanHausdorffMeasure, ProbabilityTheory.cond,
      ProbabilityTheory.cond,
      Measure.restrict_smul,
      Measure.restrict_restrict (measurableSet_simplexCap (p + 1) α i),
      smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_simplexCap (p + 1) α i),
      Set.inter_eq_left.mpr hsub,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hlt.ne))
        (Or.inl (ENNReal.inv_ne_top.2 hpos.ne')),
      smul_smul, inv_inv, mul_right_comm,
      ENNReal.mul_inv_cancel hpos.ne' hlt.ne, one_mul]
    rfl
  rw [hcond_lhs, dirichletMeasure_ones_eq_cond_euclideanHausdorffMeasure]
  ext B hB
  have hmap_m : Measurable (simplexCapMap (p + 1) α i) := measurable_simplexCapMap (p + 1) α i
  have himg_eq : simplexCapMap (p + 1) α i ''
      ((simplexCapMap (p + 1) α i) ⁻¹' B ∩ stdSimplexEucl (p + 1)) =
      B ∩ simplexCap (p + 1) α i := by
    rw [simplexCap_eq_image_simplexCapMap hα0 hα1 i]
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxB, hxS⟩, rfl⟩
      exact ⟨hxB, x, hxS, rfl⟩
    · rintro ⟨hyB, x, hxS, rfl⟩
      exact ⟨x, ⟨hyB, hxS⟩, rfl⟩
  have hhom : (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))
      (B ∩ simplexCap (p + 1) α i) =
      ENNReal.ofReal (α ^ p) *
        (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))
          ((simplexCapMap (p + 1) α i) ⁻¹' B ∩ stdSimplexEucl (p + 1)) := by
    rw [← himg_eq, simplexCapMap_eq_homothety,
      MeasureTheory.euclideanHausdorffMeasure_homothety_image p
        (EuclideanSpace.single i (1 : ℝ)) hα0.ne',
      ENNReal.smul_def, smul_eq_mul]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos hα0]
  calc
    (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))[|simplexCap (p + 1) α i] B
      = ((μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (simplexCap (p + 1) α i))⁻¹ *
          (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (B ∩ simplexCap (p + 1) α i) := by
        rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          Measure.restrict_apply' (measurableSet_simplexCap (p + 1) α i)]
    _ = ((ENNReal.ofReal (α ^ p))⁻¹ *
          ((μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (stdSimplexEucl (p + 1)))⁻¹) *
          (ENNReal.ofReal (α ^ p) *
            (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))
              ((simplexCapMap (p + 1) α i) ⁻¹' B ∩ stdSimplexEucl (p + 1))) := by
        rw [hcap_eq,
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hα0 p)).ne')
            (Or.inl ENNReal.ofReal_ne_top),
          hhom]
    _ = ((μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1)))) (stdSimplexEucl (p + 1)))⁻¹ *
          (μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))
            ((simplexCapMap (p + 1) α i) ⁻¹' B ∩ stdSimplexEucl (p + 1)) := by
        rw [mul_mul_mul_comm,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hα0 p)).ne'
            ENNReal.ofReal_ne_top,
          one_mul]
    _ = ((μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))[|stdSimplexEucl (p + 1)].map
          (simplexCapMap (p + 1) α i)) B := by
        rw [Measure.map_apply hmap_m hB, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          Measure.restrict_apply' (measurableSet_stdSimplexEucl (p + 1))]

/-- **I.I.D. exponential realization of the conditional cap uniform law.** If
$E_0, \dots, E_p$ are independent standard exponential random variables (`expMeasure 1`), then
applying the cap homothety `simplexCapMap (p + 1) α i` to their normalized vector
`TauCeti.Probability.dirichletNormalize (fun j ↦ E j ω)` yields a random vector distributed as
`μHE[p][|simplexCap (p + 1) α i]`. -/
theorem hasLaw_simplexCapMap_dirichletNormalize_exp {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Fin (p + 1) → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ j, HasLaw (E j) (expMeasure 1) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (i : Fin (p + 1)) :
    HasLaw
      (fun ω ↦ simplexCapMap (p + 1) α i
        (TauCeti.Probability.dirichletNormalize (fun j ↦ E j ω)))
      ((μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))[|simplexCap (p + 1) α i]) P := by
  have hpi : HasLaw (fun ω j ↦ E j ω) (Measure.pi fun _ : Fin (p + 1) ↦ expMeasure 1) P :=
    hindep.hasLaw_pi hlaw
  have hnorm : HasLaw (fun ω ↦ TauCeti.Probability.dirichletNormalize (fun j ↦ E j ω))
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))) P :=
    (HasLaw.fun_comp
      ⟨TauCeti.Probability.measurable_dirichletNormalize.aemeasurable,
        (dirichletMeasure_ones_eq_map_expNormalize p).symm⟩ hpi)
  have hcap : HasLaw (simplexCapMap (p + 1) α i)
      ((μHE[p] : Measure (EuclideanSpace ℝ (Fin (p + 1))))[|simplexCap (p + 1) α i])
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (p + 1) ↦ (1 : ℝ))) := by
    have hsub : simplexCap (p + 1) α i ⊆ stdSimplexEucl (p + 1) := fun _ hx ↦ hx.1
    have hpos := euclideanHausdorffMeasure_stdSimplexEucl_pos p
    have hlt := euclideanHausdorffMeasure_stdSimplexEucl_lt_top p
    refine ⟨(measurable_simplexCapMap (p + 1) α i).aemeasurable, ?_⟩
    rw [← dirichletMeasure_ones_cond_simplexCap hα0 hα1 i,
      dirichletMeasure_ones_eq_cond_euclideanHausdorffMeasure, ProbabilityTheory.cond,
      ProbabilityTheory.cond, Measure.restrict_smul,
      Measure.restrict_restrict (measurableSet_simplexCap (p + 1) α i),
      smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_simplexCap (p + 1) α i),
      Set.inter_eq_left.mpr hsub,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hlt.ne))
        (Or.inl (ENNReal.inv_ne_top.2 hpos.ne')),
      smul_smul, inv_inv, mul_right_comm,
      ENNReal.mul_inv_cancel hpos.ne' hlt.ne, one_mul]
    rfl
  exact hcap.fun_comp hnorm

/-! ### Base-Case Witnesses ($p = 0$ and $p = 1$) -/

/-- Base-case witness ($p = 0$, $d = 1$): the $0$-dimensional standard simplex `stdSimplexEucl 1`
in $\mathbb{R}^1$ is the singleton $\{e_0\}$. -/
theorem stdSimplexEucl_one_eq_singleton :
    stdSimplexEucl 1 = {EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} := by
  ext x
  simp only [mem_stdSimplexEucl_iff, Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hx0⟩ ↦ ?_, fun hx ↦ ?_⟩
  · ext j
    fin_cases j
    simpa [PiLp.single_apply] using hx0
  · subst hx
    simp

/-- Base-case witness ($p = 1$, $d = 2$): for $0 < \alpha \le 1$, each vertex cap of the
$1$-simplex in $\mathbb{R}^2$ has $1$-dimensional Euclidean Hausdorff measure $\alpha \sqrt{2}$. -/
theorem euclideanHausdorffMeasure_simplexCap_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (i : Fin 2) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (simplexCap 2 α i) =
      α * Real.sqrt 2 := by
  rw [euclideanHausdorffMeasure_simplexCap (p := 1) hα0 hα1 i, pow_one,
    ← closedInterior_stdAffineSimplex 1,
    ← (stdAffineSimplex 1).volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    Affine.Simplex.volume_eq_dist]
  congr 1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [stdAffineSimplex]
  norm_num

end ProbabilityTheory
