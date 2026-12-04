/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
public import TauCeti.Topology.MetricSpace.Lipschitz.Parametrizable

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.L1Ball

/-!
# Logarithmic Cones, Standard Simplices, and Trace-Zero Slices

This module develops the Euclidean and Lebesgue-measure geometry of non-positive logarithmic cones,
trace-zero hyperplanes, standard simplices, and centered trace-zero simplices in the $S$-unit
logarithmic space `TauCeti.NumberField.SUnit.logSpace S` of a number field $K$.

For a finite index type $\iota$, intersecting a translate $v + C_\iota$ of $C_\iota = \{x \mid
\forall i, x_i \le 0\}$ with the trace-zero hyperplane $H_\iota = \{x \mid \sum_i x_i = 0\}$
gives a subset of the closed ball of supremum radius $\max(1, |\iota| - 1)\|v\|_\infty \le
|\iota|\|v\|_\infty$ and Euclidean radius $|\iota|^{3/2}\|v\|_2$. Decomposing the $\ell^1$ unit
ball into $2^{|\iota|}$ open sign orthants yields $\mathrm{vol}(\Delta_\iota) = 1 / |\iota|!$ for
the standard simplex $\Delta_\iota$.

Over $K$ and a finite set $S$ of finite places, dropping the distinguished infinite place $w_0$
identifies $H_{\mathrm{InfinitePlace}(K) \oplus S}$ linearly with `logSpace S`. Under this
identification, the trace-zero slice of $(-y) + C$ is empty when $\sum_j y_j > 0$, the singleton
$\{-y\}$ when $\sum_j y_j = 0$, and an affine dilate by $-\sum_j y_j > 0$ of the centered simplex
`sUnitLogSimplex K S` when $\sum_j y_j < 0$. The simplex `sUnitLogSimplex K S` is compact, convex,
lies in the unit ball, contains $0$ in its interior, has Lebesgue volume
$1/(\mathrm{rank}(K) + |S|)!$, and has a frontier that is Lipschitz parametrizable in codimension
one.

## Main declarations

- `NumberField.AdelicAnalysis.logCone`, `NumberField.AdelicAnalysis.mem_logCone_iff`,
  `NumberField.AdelicAnalysis.zero_mem_logCone`, `NumberField.AdelicAnalysis.mem_vadd_logCone_iff`,
  `NumberField.AdelicAnalysis.traceZeroHyperplane`,
  `NumberField.AdelicAnalysis.mem_traceZeroHyperplane_iff`,
  `NumberField.AdelicAnalysis.norm_le_of_mem_vadd_logCone_of_mem_traceZeroHyperplane`,
  `NumberField.AdelicAnalysis.vadd_logCone_inter_traceZeroHyperplane_subset_closedBall`,
  `NumberField.AdelicAnalysis.norm_toLp_le_of_mem_vadd_logCone_of_mem_traceZeroHyperplane`.
- `NumberField.AdelicAnalysis.standardSimplex`,
  `NumberField.AdelicAnalysis.mem_standardSimplex_iff`,
  `NumberField.AdelicAnalysis.isClosed_standardSimplex`,
  `NumberField.AdelicAnalysis.volume_standardSimplex`,
  `NumberField.AdelicAnalysis.measureReal_standardSimplex`.
- `NumberField.AdelicAnalysis.sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.mem_sUnitLogSimplex_iff`,
  `NumberField.AdelicAnalysis.zero_mem_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.sUnitLogSimplex_subset_closedBall_one`,
  `NumberField.AdelicAnalysis.isBounded_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.isClosed_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.isCompact_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.convex_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.zero_mem_interior_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.smul_sUnitLogSimplex_subset_of_le_one`,
  `NumberField.AdelicAnalysis.volume_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.measureReal_sUnitLogSimplex`,
  `NumberField.AdelicAnalysis.measureReal_sUnitLogSimplex_pos`,
  `NumberField.AdelicAnalysis.isLipschitzParametrizable_frontier_sUnitLogSimplex`.
- `NumberField.AdelicAnalysis.dropDistinguishedPlace`,
  `NumberField.AdelicAnalysis.dropDistinguishedPlace_apply_inl`,
  `NumberField.AdelicAnalysis.dropDistinguishedPlace_apply_inr`,
  `NumberField.AdelicAnalysis.traceZeroHyperplaneEquivLogSpace`,
  `NumberField.AdelicAnalysis.traceZeroHyperplaneEquivLogSpace_apply`,
  `NumberField.AdelicAnalysis.traceZeroHyperplaneEquivLogSpace_symm_apply_inl_of_ne`,
  `NumberField.AdelicAnalysis.traceZeroHyperplaneEquivLogSpace_symm_apply_inl_w₀`,
  `NumberField.AdelicAnalysis.traceZeroHyperplaneEquivLogSpace_symm_apply_inr`,
  `NumberField.AdelicAnalysis.centerToTraceZero`,
  `NumberField.AdelicAnalysis.centerToTraceZero_apply`,
  `NumberField.AdelicAnalysis.centerToTraceZero_mem_traceZeroHyperplane`,
  `NumberField.AdelicAnalysis.notMem_neg_vadd_logCone_of_sum_pos`,
  `NumberField.AdelicAnalysis.mem_neg_vadd_logCone_of_sum_eq_zero_iff`,
  `NumberField.AdelicAnalysis.mem_neg_vadd_logCone_iff_mem_smul_sUnitLogSimplex`.
-/

public section

open scoped Finset NumberField Pointwise Topology
open Bornology Function IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.Units.dirichletUnitTheorem TauCeti.NumberField.SUnit

-- Infinite places carry no computable equality decidability; matching Mathlib's `regulator`
-- instances supplies `Fintype` on subtypes of `InfinitePlace K`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField.AdelicAnalysis

/-! ### Logarithmic cone and trace-zero hyperplane -/

section LogCone

/-- The non-positive logarithmic cone `{x : ι → ℝ | ∀ i, x i ≤ 0}`. -/
def logCone (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, x i ≤ 0}

@[simp, grind =]
theorem mem_logCone_iff {ι : Type*} (x : ι → ℝ) : x ∈ logCone ι ↔ ∀ i, x i ≤ 0 := by rfl

/-- The origin lies in the logarithmic cone. -/
theorem zero_mem_logCone (ι : Type*) : (0 : ι → ℝ) ∈ logCone ι := fun _ ↦ le_rfl

/-- Membership in a translate `v +ᵥ logCone ι` is coordinatewise domination by `v`. -/
@[grind =]
theorem mem_vadd_logCone_iff {ι : Type*} (v x : ι → ℝ) :
    x ∈ v +ᵥ logCone ι ↔ ∀ i, x i ≤ v i := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [vadd_eq_add, Pi.add_apply]
    linarith [(mem_logCone_iff y).mp hy i]
  · intro hx
    refine ⟨x - v, (mem_logCone_iff _).mpr fun i ↦ sub_nonpos.mpr (hx i), by simp [vadd_eq_add]⟩

/-- The trace-zero hyperplane `{x : ι → ℝ | ∑ i, x i = 0}` as an `ℝ`-submodule of `ι → ℝ`. -/
def traceZeroHyperplane (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker
    ({ toFun := fun x ↦ ∑ i, x i
       map_add' := fun _ _ ↦ Finset.sum_add_distrib
       map_smul' := fun c x ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] } :
      (ι → ℝ) →ₗ[ℝ] ℝ)

@[simp, grind =]
theorem mem_traceZeroHyperplane_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ∈ traceZeroHyperplane ι ↔ ∑ i, x i = 0 := by rfl

/-- Any vector in the trace-zero hyperplane dominated coordinatewise by `v` has supremum norm at
most `max 1 (|ι| - 1) * ‖v‖`. -/
theorem norm_le_of_mem_vadd_logCone_of_mem_traceZeroHyperplane
    {ι : Type*} [Fintype ι] {v x : ι → ℝ}
    (hx : x ∈ v +ᵥ logCone ι) (hsum : x ∈ traceZeroHyperplane ι) :
    ‖x‖ ≤ max 1 ((Fintype.card ι : ℝ) - 1) * ‖v‖ := by
  classical
  have hle : ∀ i, x i ≤ v i := (mem_vadd_logCone_iff v x).mp hx
  have hzero : ∑ i, x i = 0 := (mem_traceZeroHyperplane_iff x).mp hsum
  have hC : (0 : ℝ) ≤ max 1 ((Fintype.card ι : ℝ) - 1) := le_trans zero_le_one (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hvi (j : ι) : v j ≤ ‖v‖ :=
    (le_abs_self (v j)).trans <| by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
  have hupper : x i ≤ max 1 ((Fintype.card ι : ℝ) - 1) * ‖v‖ :=
    (show x i ≤ 1 * ‖v‖ by linarith [hle i, hvi i]).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  have hlower : -(max 1 ((Fintype.card ι : ℝ) - 1) * ‖v‖) ≤ x i := by
    have herase : x i + ∑ j ∈ Finset.univ.erase i, x j = 0 := by
      rwa [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
    have hsum_le : ∑ j ∈ Finset.univ.erase i, x j ≤ ((Finset.univ.erase i).card : ℝ) * ‖v‖ :=
      (Finset.sum_le_sum fun j _ ↦ (hle j).trans (hvi j)).trans_eq (by simp [nsmul_eq_mul])
    have hcard_eq : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
    have hbound : ((Fintype.card ι : ℝ) - 1) * ‖v‖ ≤ max 1 ((Fintype.card ι : ℝ) - 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
    linarith [hcard_eq ▸ hsum_le]
  exact ⟨hlower, hupper⟩

/-- The intersection of `v +ᵥ logCone ι` with `traceZeroHyperplane ι` lies inside the closed
supremum ball of radius `|ι| * ‖v‖`. -/
theorem vadd_logCone_inter_traceZeroHyperplane_subset_closedBall
    {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (v +ᵥ logCone ι) ∩ (traceZeroHyperplane ι : Set (ι → ℝ)) ⊆
      Metric.closedBall 0 ((Fintype.card ι : ℝ) * ‖v‖) := by
  rintro x ⟨hx, hsum⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Fintype.card_eq_zero, Subsingleton.elim x 0]
  · have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    exact (norm_le_of_mem_vadd_logCone_of_mem_traceZeroHyperplane hx hsum).trans
      (mul_le_mul_of_nonneg_right (max_le h1 (by linarith)) (norm_nonneg v))

/-- Euclidean `PiLp 2` norm bound on the intersection of `v +ᵥ logCone ι` with
`traceZeroHyperplane ι`. -/
theorem norm_toLp_le_of_mem_vadd_logCone_of_mem_traceZeroHyperplane
    {ι : Type*} [Fintype ι] {v x : ι → ℝ}
    (hx : x ∈ v +ᵥ logCone ι) (hsum : x ∈ traceZeroHyperplane ι) :
    ‖WithLp.toLp 2 x‖ ≤
      Real.sqrt (Fintype.card ι) * (Fintype.card ι : ℝ) * ‖WithLp.toLp 2 v‖ := by
  have hx_sup : ‖x‖ ≤ (Fintype.card ι : ℝ) * ‖v‖ := by
    have hmem := vadd_logCone_inter_traceZeroHyperplane_subset_closedBall v ⟨hx, hsum⟩
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hv_sup : ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 v) i
  have hx_l2 : ‖WithLp.toLp 2 x‖ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
    rw [PiLp.norm_eq_of_L2]
    have hsq : ∑ i : ι, ‖x i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2)
        |>.trans_eq (by simp [nsmul_eq_mul])
    exact (Real.sqrt_le_sqrt hsq).trans_eq <| by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc ‖WithLp.toLp 2 x‖
      ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := hx_l2
    _ ≤ Real.sqrt (Fintype.card ι) * ((Fintype.card ι : ℝ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hx_sup (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card ι) * (Fintype.card ι : ℝ) * ‖v‖ := by ring
    _ ≤ Real.sqrt (Fintype.card ι) * (Fintype.card ι : ℝ) * ‖WithLp.toLp 2 v‖ :=
        mul_le_mul_of_nonneg_left hv_sup (by positivity)

end LogCone

/-! ### Standard simplex and exact Lebesgue volume -/

section StandardSimplex

/-- The standard closed simplex `{x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}` in `ι → ℝ`. -/
def standardSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

@[simp, grind =]
theorem mem_standardSimplex_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ∈ standardSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by rfl

/-- The standard simplex is closed in `ι → ℝ`. -/
theorem isClosed_standardSimplex (ι : Type*) [Fintype ι] : IsClosed (standardSimplex ι) := by
  have heq : standardSimplex ι = (⋂ i : ι, {x : ι → ℝ | 0 ≤ x i}) ∩ {x : ι → ℝ | ∑ i, x i ≤ 1} := by
    ext x; simp [mem_standardSimplex_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

private lemma volume_iUnion_coord_eq_zero (ι : Type*) [Fintype ι] :
    MeasureTheory.volume (⋃ i : ι, {x : ι → ℝ | x i = 0}) = 0 := by
  classical
  refine measure_iUnion_null fun i ↦ ?_
  let f : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  change MeasureTheory.volume (LinearMap.ker f : Set (ι → ℝ)) = 0
  refine Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker f) fun htop ↦ ?_
  have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker f := htop.symm ▸ trivial
  simp [f, LinearMap.mem_ker] at hmem

/-- The exact Lebesgue measure of `standardSimplex ι` is `1 / (|ι|!)`, including for empty `ι`. -/
theorem volume_standardSimplex (ι : Type*) [Fintype ι] :
    MeasureTheory.volume (standardSimplex ι) =
      ENNReal.ofReal (((Fintype.card ι).factorial : ℝ)⁻¹) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · have huniv : standardSimplex ι = Set.univ := by ext x; simp [mem_standardSimplex_iff]
    rw [huniv, Measure.volume_pi_eq_dirac (0 : ι → ℝ)]
    simp [Fintype.card_eq_zero]
  · let P : Set (ι → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ 1}
    let Z : Set (ι → ℝ) := ⋃ i : ι, {x : ι → ℝ | x i = 0}
    let flip : (ι → Bool) → (ι → ℝ) → (ι → ℝ) := fun σ x i ↦ if σ i then x i else -x i
    have hZ : MeasureTheory.volume Z = 0 := volume_iUnion_coord_eq_zero ι
    have hP_meas : MeasurableSet P := by
      have heq : P = (⋂ i : ι, {x : ι → ℝ | 0 < x i}) ∩ {x : ι → ℝ | ∑ i, x i ≤ 1} := by
        ext x; simp [P]
      rw [heq]
      exact (MeasurableSet.iInter fun i ↦
        (isOpen_lt continuous_const (continuous_apply i)).measurableSet).inter
        (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hvolP : MeasureTheory.volume P = MeasureTheory.volume (standardSimplex ι) := by
      refine le_antisymm (measure_mono fun x hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩) ?_
      have hsub : standardSimplex ι ⊆ P ∪ Z := fun x hx ↦ by
        by_cases hpos : ∀ i, 0 < x i
        · exact Or.inl ⟨hpos, hx.2⟩
        · push Not at hpos; obtain ⟨i, hi⟩ := hpos
          exact Or.inr <| Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hx.1 i)⟩
      exact (measure_mono hsub).trans <| (measure_union_le P Z).trans (by rw [hZ, add_zero])
    have hflip_invol (σ : ι → Bool) (x : ι → ℝ) : flip σ (flip σ x) = x := by
      ext i; cases h : σ i <;> simp [flip, h]
    have hflip_mp (σ : ι → Bool) :
        MeasurePreserving (flip σ) MeasureTheory.volume MeasureTheory.volume := by
      refine volume_preserving_pi (α' := fun _ : ι ↦ ℝ) (β' := fun _ : ι ↦ ℝ)
        (f := fun i r ↦ if σ i then r else -r) fun i ↦ ?_
      cases hσ : σ i
      · simpa [hσ] using Measure.measurePreserving_neg (MeasureTheory.volume : Measure ℝ)
      · simp only [↓reduceIte]
        exact MeasurePreserving.id (MeasureTheory.volume : Measure ℝ)
    have hflip_img (σ : ι → Bool) : flip σ '' P = flip σ ⁻¹' P := by
      ext y
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [Set.mem_preimage, hflip_invol] using hx,
        fun hy ↦ ⟨flip σ y, hy, hflip_invol σ y⟩⟩
    have hvol_img (σ : ι → Bool) : MeasureTheory.volume (flip σ '' P) = MeasureTheory.volume P := by
      rw [hflip_img σ, (hflip_mp σ).measure_preimage hP_meas.nullMeasurableSet]
    have hdisj : Pairwise (Disjoint on fun σ : ι → Bool ↦ flip σ '' P) := by
      intro σ₁ σ₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      apply hne; funext i
      have hi : flip σ₂ x₂ i = flip σ₁ x₁ i := congrFun heq i
      cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp only [flip, h1, h2, Bool.false_eq_true,
        ↓reduceIte] at hi
      · rfl
      · linarith [hx₁.1 i, hx₂.1 i]
      · linarith [hx₁.1 i, hx₂.1 i]
      · rfl
    have hsub_ball : (⋃ σ : ι → Bool, flip σ '' P) ⊆ TauCeti.l1Ball ι := by
      rintro y hy; obtain ⟨σ, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
      rw [TauCeti.mem_l1Ball]
      have habs : ∀ i, |flip σ x i| = x i := fun i ↦ by
        cases hσ : σ i <;> simp [flip, hσ, abs_of_pos (hx.1 i)]
      simpa [habs] using hx.2
    have hball_sub : TauCeti.l1Ball ι ⊆ (⋃ σ : ι → Bool, flip σ '' P) ∪ Z := by
      intro y hy
      by_cases hyZ : y ∈ Z
      · exact Or.inr hyZ
      · refine Or.inl ?_
        have hnz : ∀ i, y i ≠ 0 := fun i hi ↦ hyZ (Set.mem_iUnion.mpr ⟨i, hi⟩)
        let σ : ι → Bool := fun i ↦ decide (0 < y i)
        have habs : ∀ i, flip σ y i = |y i| := fun i ↦ by
          by_cases hpos : 0 < y i
          · simp [flip, σ, hpos, abs_of_pos hpos]
          · simp [flip, σ, hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (hnz i))]
        exact Set.mem_iUnion.mpr ⟨σ, flip σ y,
          ⟨fun i ↦ by rw [habs i]; exact abs_pos.mpr (hnz i),
            by simpa [habs] using (TauCeti.mem_l1Ball ι y).mp hy⟩,
          hflip_invol σ y⟩
    have hvol_ball : MeasureTheory.volume (TauCeti.l1Ball ι) =
        MeasureTheory.volume (⋃ σ : ι → Bool, flip σ '' P) :=
      le_antisymm
        ((measure_mono hball_sub).trans <| (measure_union_le _ Z).trans (by rw [hZ, add_zero]))
        (measure_mono hsub_ball)
    have hvol_union : MeasureTheory.volume (⋃ σ : ι → Bool, flip σ '' P) =
        (2 ^ Fintype.card ι : ENNReal) * MeasureTheory.volume (standardSimplex ι) := by
      rw [measure_iUnion hdisj fun σ ↦ by rw [hflip_img σ]; exact (hflip_mp σ).measurable hP_meas]
      simp [hvol_img, hvolP, tsum_fintype, Fintype.card_bool]
    have hmul : (2 ^ Fintype.card ι : ENNReal) * MeasureTheory.volume (standardSimplex ι) =
        (2 ^ Fintype.card ι : ENNReal) * ENNReal.ofReal (((Fintype.card ι).factorial : ℝ)⁻¹) := by
      rw [← hvol_union, ← hvol_ball, TauCeti.volume_l1Ball ι, div_eq_mul_inv,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    exact (ENNReal.mul_right_inj (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp hmul

/-- The real Lebesgue volume of `standardSimplex ι` is `1 / (|ι|!)`. -/
theorem measureReal_standardSimplex (ι : Type*) [Fintype ι] :
    MeasureTheory.volume.real (standardSimplex ι) = ((Fintype.card ι).factorial : ℝ)⁻¹ := by
  rw [measureReal_def, volume_standardSimplex, ENNReal.toReal_ofReal (by positivity)]

end StandardSimplex

/-! ### Centered trace-zero simplex in `S`-unit logarithmic space -/

section SUnitLogSimplex

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The centered trace-zero simplex in `TauCeti.NumberField.SUnit.logSpace S`, bounded above by
`(|InfinitePlace K| + |S|)⁻¹` in every coordinate and in minus the coordinate sum. -/
noncomputable def sUnitLogSimplex : Set (logSpace S) :=
  {z | (∀ i, z i ≤ ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹) ∧
    -∑ i, z i ≤ ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹}

variable {K S} in
@[simp, grind =]
theorem mem_sUnitLogSimplex_iff (z : logSpace S) :
    z ∈ sUnitLogSimplex K S ↔
      (∀ i, z i ≤ ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹) ∧
        -∑ i, z i ≤ ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹ := by rfl

private lemma card_logSpace_index_eq :
    Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ S) = NumberField.Units.rank K + S.card := by
  simp [NumberField.Units.rank]

private lemma card_logSpace_index_add_one :
    Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ S) + 1 =
      Fintype.card (InfinitePlace K) + S.card := by
  rw [card_logSpace_index_eq]
  have hpos : 1 ≤ Fintype.card (InfinitePlace K) := Fintype.card_pos
  change Fintype.card (InfinitePlace K) - 1 + S.card + 1 = Fintype.card (InfinitePlace K) + S.card
  omega

private lemma card_infinitePlace_add_pos : 0 < Fintype.card (InfinitePlace K) + S.card :=
  Nat.add_pos_left Fintype.card_pos S.card

/-- The origin lies in `sUnitLogSimplex K S`. -/
theorem zero_mem_sUnitLogSimplex : (0 : logSpace S) ∈ sUnitLogSimplex K S := by
  rw [mem_sUnitLogSimplex_iff]
  exact ⟨fun _ ↦ by positivity, by
    simp only [Pi.zero_apply, Finset.sum_const_zero, neg_zero]; positivity⟩

/-- The centered simplex `sUnitLogSimplex K S` lies inside the closed unit ball around `0`. -/
theorem sUnitLogSimplex_subset_closedBall_one : sUnitLogSimplex K S ⊆ Metric.closedBall 0 1 := by
  intro z hz
  rw [mem_sUnitLogSimplex_iff] at hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  set N : ℕ := Fintype.card (InfinitePlace K) + S.card with hN_def
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast card_infinitePlace_add_pos K S
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlower : -1 ≤ z i := by
    have herase := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
    have hsum_le : ∑ j ∈ Finset.univ.erase i, z j ≤ ((Finset.univ.erase i).card : ℝ) * (N : ℝ)⁻¹ :=
      (Finset.sum_le_sum fun j _ ↦ hz.1 j).trans_eq (by simp [nsmul_eq_mul])
    have hcard_le : (Finset.univ.erase i).card + 1 ≤ N := by
      rw [Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ, hN_def]
      have hadd := card_logSpace_index_add_one K S; omega
    have hcard_real : ((Finset.univ.erase i).card : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hcard_le
    have hmul : (((Finset.univ.erase i).card : ℝ) + 1) * (N : ℝ)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hcard_real (by positivity)).trans_eq (mul_inv_cancel₀ hNpos.ne')
    linarith [hz.2]
  exact ⟨hlower, (hz.1 i).trans (inv_le_one_of_one_le₀ hN1)⟩

/-- The centered simplex `sUnitLogSimplex K S` is bounded. -/
theorem isBounded_sUnitLogSimplex : Bornology.IsBounded (sUnitLogSimplex K S) :=
  Metric.isBounded_closedBall.subset (sUnitLogSimplex_subset_closedBall_one K S)

/-- The centered simplex `sUnitLogSimplex K S` is closed. -/
theorem isClosed_sUnitLogSimplex : IsClosed (sUnitLogSimplex K S) := by
  have heq : sUnitLogSimplex K S =
      (⋂ i, {z : logSpace S | z i ≤ ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹}) ∩
        {z : logSpace S | -∑ i, z i ≤ ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹} := by
    ext z; simp [mem_sUnitLogSimplex_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- The centered simplex `sUnitLogSimplex K S` is compact. -/
theorem isCompact_sUnitLogSimplex : IsCompact (sUnitLogSimplex K S) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_sUnitLogSimplex K S) (isBounded_sUnitLogSimplex K S)

/-- The centered simplex `sUnitLogSimplex K S` is convex. -/
theorem convex_sUnitLogSimplex : Convex ℝ (sUnitLogSimplex K S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sUnitLogSimplex_iff] at hx hy ⊢
  set c : ℝ := ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹
  have hcomb : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hx.1 i) ha, mul_le_mul_of_nonneg_left (hy.1 i) hb]
  · have hsum : ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]
    linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]

private lemma mem_interior_sUnitLogSimplex_of_lt {z : logSpace S}
    (h1 : ∀ i, z i < ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹)
    (h2 : -∑ i, z i < ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹) :
    z ∈ interior (sUnitLogSimplex K S) := by
  set c : ℝ := ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹
  let U : Set (logSpace S) := (⋂ i, {w | w i < c}) ∩ {w | -∑ i, w i < c}
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  exact mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (hU_open.mem_nhds ⟨Set.mem_iInter.mpr h1, h2⟩) fun w hw ↦
      (mem_sUnitLogSimplex_iff w).mpr ⟨fun i ↦ (Set.mem_iInter.mp hw.1 i).le, hw.2.le⟩

/-- The origin lies in the interior of `sUnitLogSimplex K S`. -/
theorem zero_mem_interior_sUnitLogSimplex : (0 : logSpace S) ∈ interior (sUnitLogSimplex K S) := by
  have hc : (0 : ℝ) < ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast card_infinitePlace_add_pos K S)
  exact mem_interior_sUnitLogSimplex_of_lt K S (fun _ ↦ hc) (by simpa using hc)

/-- Contracting `sUnitLogSimplex K S` by a factor `t ∈ [0, 1]` stays inside the simplex. -/
theorem smul_sUnitLogSimplex_subset_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • sUnitLogSimplex K S ⊆ sUnitLogSimplex K S := by
  rintro _ ⟨z, hz, rfl⟩
  simpa using convex_sUnitLogSimplex K S (zero_mem_sUnitLogSimplex K S) hz
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- The exact Lebesgue measure of `sUnitLogSimplex K S` is `1 / (rank K + |S|)!`. -/
theorem volume_sUnitLogSimplex :
    MeasureTheory.volume (sUnitLogSimplex K S) =
      ENNReal.ofReal (((NumberField.Units.rank K + S.card).factorial : ℝ)⁻¹) := by
  set N : ℕ := Fintype.card (InfinitePlace K) + S.card
  set c : logSpace S := fun _ ↦ (N : ℝ)⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast card_infinitePlace_add_pos K S
  have hcard_real : (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ S) : ℝ) = (N : ℝ) - 1 := by
    have h : (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ S) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast card_logSpace_index_add_one K S
    linarith
  have hpre : sUnitLogSimplex K S =
      (fun z ↦ c - z) ⁻¹' standardSimplex ({w : InfinitePlace K // w ≠ w₀} ⊕ S) := by
    ext z
    rw [mem_sUnitLogSimplex_iff, Set.mem_preimage, mem_standardSimplex_iff]
    have hsum_c : ∑ i : {w : InfinitePlace K // w ≠ w₀} ⊕ S, (c - z) i =
        1 - (N : ℝ)⁻¹ - ∑ i, z i := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, c, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard_real]
      have hmul : ((N : ℝ) - 1) * (N : ℝ)⁻¹ = 1 - (N : ℝ)⁻¹ := by
        rw [sub_mul, one_mul, mul_inv_cancel₀ hNpos.ne']
      linarith
    rw [hsum_c]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ sub_nonneg.mpr (h1 i), by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ sub_nonneg.mp (h1 i), by linarith⟩⟩
  have hmp : MeasurePreserving (fun z : logSpace S ↦ c - z)
      MeasureTheory.volume MeasureTheory.volume :=
    Measure.measurePreserving_sub_left MeasureTheory.volume c
  rw [hpre, hmp.measure_preimage (isClosed_standardSimplex _).measurableSet.nullMeasurableSet,
    volume_standardSimplex, card_logSpace_index_eq]

/-- The real Lebesgue volume of `sUnitLogSimplex K S` is `1 / (rank K + |S|)!`. -/
theorem measureReal_sUnitLogSimplex :
    MeasureTheory.volume.real (sUnitLogSimplex K S) =
      ((NumberField.Units.rank K + S.card).factorial : ℝ)⁻¹ := by
  rw [measureReal_def, volume_sUnitLogSimplex, ENNReal.toReal_ofReal (by positivity)]

/-- The Lebesgue volume of `sUnitLogSimplex K S` is strictly positive. -/
theorem measureReal_sUnitLogSimplex_pos : 0 < MeasureTheory.volume.real (sUnitLogSimplex K S) := by
  rw [measureReal_sUnitLogSimplex]; positivity

private lemma isLipschitzParametrizable_facet_sUnitLogSimplex
    (f : logSpace S →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) :
    TauCeti.IsLipschitzParametrizable (Module.finrank ℝ (logSpace S) - 1)
      {z ∈ sUnitLogSimplex K S | f z = c} := by
  set F : Set (logSpace S) := {z ∈ sUnitLogSimplex K S | f z = c}
  rcases Set.eq_empty_or_nonempty F with hemp | ⟨z₀, hz₀⟩
  · rw [hemp]; exact .empty
  · have hf_ne : f ≠ 0 := fun hzero ↦ hc <| by
      have hfz : f z₀ = c := hz₀.2; rw [hzero, LinearMap.zero_apply] at hfz; exact hfz.symm
    let T : Set (logSpace S) := (-z₀) +ᵥ F
    have hTb : Bornology.IsBounded T :=
      ((isBounded_sUnitLogSimplex K S).subset fun _ (hz : _ ∈ F) ↦ hz.1).vadd (-z₀)
    have hTker : T ⊆ LinearMap.ker f := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add, map_add, map_neg, hz.2, hz₀.2,
        neg_add_cancel]
    have hshift : (fun z ↦ z + z₀) '' T = F := by
      ext z
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [vadd_eq_add] using hw,
        fun hz ↦ ⟨-z₀ + z, ⟨z, hz, rfl⟩, neg_add_cancel_comm z₀ z⟩⟩
    rw [← hshift]
    exact (TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker hf_ne hTb hTker).image
      (isometry_add_right z₀).lipschitzWith

/-- The frontier of `sUnitLogSimplex K S` is Lipschitz parametrizable in codimension one. -/
theorem isLipschitzParametrizable_frontier_sUnitLogSimplex :
    TauCeti.IsLipschitzParametrizable (Module.finrank ℝ (logSpace S) - 1)
      (frontier (sUnitLogSimplex K S)) := by
  set c : ℝ := ((Fintype.card (InfinitePlace K) + S.card : ℕ) : ℝ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast (card_infinitePlace_add_pos K S).ne')
  let proj : ({w : InfinitePlace K // w ≠ w₀} ⊕ S) → (logSpace S →ₗ[ℝ] ℝ) :=
    fun i ↦ LinearMap.proj i
  let negSum : logSpace S →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ -∑ i, z i
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add]
      map_smul' := fun r z ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_neg] }
  have hcov : frontier (sUnitLogSimplex K S) ⊆
      (⋃ i : {w : InfinitePlace K // w ≠ w₀} ⊕ S,
          {z ∈ sUnitLogSimplex K S | proj i z = c}) ∪
        {z ∈ sUnitLogSimplex K S | negSum z = c} := by
    intro z hz
    have hz_mem : z ∈ sUnitLogSimplex K S :=
      (isClosed_sUnitLogSimplex K S).closure_eq ▸ frontier_subset_closure hz
    by_contra hnot
    have hlt1 : ∀ i, z i < c := fun i ↦
      lt_of_le_of_ne (((mem_sUnitLogSimplex_iff z).mp hz_mem).1 i) fun heq ↦
        hnot (Or.inl (Set.mem_iUnion.mpr ⟨i, hz_mem, heq⟩))
    have hlt2 : -∑ i, z i < c :=
      lt_of_le_of_ne ((mem_sUnitLogSimplex_iff z).mp hz_mem).2 fun heq ↦
        hnot (Or.inr ⟨hz_mem, heq⟩)
    exact hz.2 (mem_interior_sUnitLogSimplex_of_lt K S hlt1 hlt2)
  exact .mono (.union
    (.iUnion fun i ↦ isLipschitzParametrizable_facet_sUnitLogSimplex K S (proj i) hc)
    (isLipschitzParametrizable_facet_sUnitLogSimplex K S negSum hc)) hcov

end SUnitLogSimplex

/-! ### Projection to `SUnit.logSpace` and affine slice identities -/

/-- Orthogonal projection of a vector `y : ι → ℝ` onto `traceZeroHyperplane ι`, subtracting the
coordinate average `(∑ j, y j) / |ι|` from every coordinate. -/
noncomputable def centerToTraceZero {ι : Type*} [Fintype ι] (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ y i - (∑ j, y j) / (Fintype.card ι : ℝ)

@[simp, grind =]
theorem centerToTraceZero_apply {ι : Type*} [Fintype ι] (y : ι → ℝ) (i : ι) :
    centerToTraceZero y i = y i - (∑ j, y j) / (Fintype.card ι : ℝ) := by rfl

/-- For nonempty finite `ι`, `centerToTraceZero y` lies in `traceZeroHyperplane ι`. -/
theorem centerToTraceZero_mem_traceZeroHyperplane {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → ℝ) : centerToTraceZero y ∈ traceZeroHyperplane ι := by
  rw [mem_traceZeroHyperplane_iff]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centerToTraceZero_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hcard, sub_self]

/-- When `∑ j, y j > 0`, no trace-zero vector lies in `(-y) +ᵥ logCone ι`. -/
theorem notMem_neg_vadd_logCone_of_sum_pos {ι : Type*} [Fintype ι] {y x : ι → ℝ}
    (hy : 0 < ∑ j, y j) (hx : x ∈ traceZeroHyperplane ι) : x ∉ (-y) +ᵥ logCone ι := by
  intro hx_cone
  have hsum_le : ∑ j, x j ≤ ∑ j, -y j :=
    Finset.sum_le_sum fun j _ ↦ (mem_vadd_logCone_iff (-y) x).mp hx_cone j
  rw [(mem_traceZeroHyperplane_iff x).mp hx, Finset.sum_neg_distrib] at hsum_le
  linarith

/-- When `∑ j, y j = 0`, the unique trace-zero vector in `(-y) +ᵥ logCone ι` is `-y`. -/
theorem mem_neg_vadd_logCone_of_sum_eq_zero_iff {ι : Type*} [Fintype ι] {y x : ι → ℝ}
    (hy : ∑ j, y j = 0) (hx : x ∈ traceZeroHyperplane ι) :
    x ∈ (-y) +ᵥ logCone ι ↔ x = -y := by
  rw [mem_vadd_logCone_iff]
  refine ⟨fun hle ↦ ?_, fun h j ↦ h ▸ le_rfl⟩
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ -y j - x j :=
    fun j _ ↦ sub_nonneg.mpr (hle j)
  have hsum0 : ∑ j ∈ (Finset.univ : Finset ι), (-y j - x j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hy,
      (mem_traceZeroHyperplane_iff x).mp hx, neg_zero, sub_zero]
  ext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j (Finset.mem_univ j)
  simp only [Pi.neg_apply]; linarith

section AffineSlice

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Linear projection from `InfinitePlace K ⊕ S → ℝ` to `TauCeti.NumberField.SUnit.logSpace S`
dropping the coordinate at the distinguished infinite place `w₀`. -/
noncomputable def dropDistinguishedPlace : (InfinitePlace K ⊕ S → ℝ) →ₗ[ℝ] logSpace S where
  toFun x := Sum.elim (fun w ↦ x (Sum.inl w.1)) (fun v ↦ x (Sum.inr v))
  map_add' _ _ := by ext i; cases i <;> rfl
  map_smul' _ _ := by ext i; cases i <;> rfl

variable {K S} in
@[simp, grind =]
theorem dropDistinguishedPlace_apply_inl (x : InfinitePlace K ⊕ S → ℝ)
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    dropDistinguishedPlace K S x (Sum.inl w) = x (Sum.inl w.1) := by rfl

variable {K S} in
@[simp, grind =]
theorem dropDistinguishedPlace_apply_inr (x : InfinitePlace K ⊕ S → ℝ) (v : S) :
    dropDistinguishedPlace K S x (Sum.inr v) = x (Sum.inr v) := by rfl

variable {K S} in
private lemma sum_eq_apply_w₀_add_sum_dropDistinguishedPlace (x : InfinitePlace K ⊕ S → ℝ) :
    ∑ j, x j = x (Sum.inl w₀) + ∑ i, dropDistinguishedPlace K S x i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ x (Sum.inl w)) w₀]
  simp only [dropDistinguishedPlace_apply_inl, dropDistinguishedPlace_apply_inr, add_assoc]

/-- The linear equivalence between `traceZeroHyperplane (InfinitePlace K ⊕ S)` and
`TauCeti.NumberField.SUnit.logSpace S`, dropping and recovering the coordinate at `w₀`. -/
noncomputable def traceZeroHyperplaneEquivLogSpace :
    traceZeroHyperplane (InfinitePlace K ⊕ S) ≃ₗ[ℝ] logSpace S where
  toFun x := dropDistinguishedPlace K S x.1
  map_add' x y := map_add (dropDistinguishedPlace K S) x.1 y.1
  map_smul' c x := map_smul (dropDistinguishedPlace K S) c x.1
  invFun z :=
    ⟨Sum.elim (fun w ↦ if h : w = w₀ then -∑ i, z i else z (Sum.inl ⟨w, h⟩))
        (fun v ↦ z (Sum.inr v)), by
      rw [mem_traceZeroHyperplane_iff, Fintype.sum_sum_type,
        Fintype.sum_eq_add_sum_subtype_ne _ w₀]
      have hsub : ∑ w : {w : InfinitePlace K // w ≠ w₀},
          (if h : w.1 = w₀ then -∑ i, z i else z (Sum.inl ⟨w.1, h⟩)) =
          ∑ w : {w : InfinitePlace K // w ≠ w₀}, z (Sum.inl w) :=
        Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
      simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceDIte, hsub, add_assoc,
        ← Fintype.sum_sum_type, neg_add_cancel]⟩
  left_inv x := by
    ext j
    cases j with
    | inl w =>
      simp only [Sum.elim_inl]
      split_ifs with hw
      · subst hw
        have hsum := sum_eq_apply_w₀_add_sum_dropDistinguishedPlace x.1
        have hx0 : ∑ j, x.1 j = 0 := (mem_traceZeroHyperplane_iff x.1).mp x.2
        linarith
      · rfl
    | inr v => rfl
  right_inv z := by
    ext i
    cases i with
    | inl w => simp [dropDistinguishedPlace_apply_inl, w.2]
    | inr v => rfl

variable {K S}

@[simp, grind =]
theorem traceZeroHyperplaneEquivLogSpace_apply (x : traceZeroHyperplane (InfinitePlace K ⊕ S)) :
    traceZeroHyperplaneEquivLogSpace K S x = dropDistinguishedPlace K S x.1 := by rfl

@[simp]
theorem traceZeroHyperplaneEquivLogSpace_symm_apply_inl_of_ne (z : logSpace S)
    {w : InfinitePlace K} (hw : w ≠ w₀) :
    ((traceZeroHyperplaneEquivLogSpace K S).symm z : InfinitePlace K ⊕ S → ℝ) (Sum.inl w) =
      z (Sum.inl ⟨w, hw⟩) := by
  simp [traceZeroHyperplaneEquivLogSpace, hw]

@[simp]
theorem traceZeroHyperplaneEquivLogSpace_symm_apply_inl_w₀ (z : logSpace S) :
    ((traceZeroHyperplaneEquivLogSpace K S).symm z : InfinitePlace K ⊕ S → ℝ) (Sum.inl w₀) =
      -∑ i, z i := by
  simp [traceZeroHyperplaneEquivLogSpace]

@[simp]
theorem traceZeroHyperplaneEquivLogSpace_symm_apply_inr (z : logSpace S) (v : S) :
    ((traceZeroHyperplaneEquivLogSpace K S).symm z : InfinitePlace K ⊕ S → ℝ) (Sum.inr v) =
      z (Sum.inr v) := by rfl

/-- When `∑ j, y j < 0`, a trace-zero vector `x` lies in `(-y) +ᵥ logCone (InfinitePlace K ⊕ S)`
iff its projection to `logSpace S` lies in the affine dilate
`(-dropDistinguishedPlace K S (centerToTraceZero y)) +ᵥ ((-(∑ j, y j)) • sUnitLogSimplex K S)`. -/
theorem mem_neg_vadd_logCone_iff_mem_smul_sUnitLogSimplex {y x : InfinitePlace K ⊕ S → ℝ}
    (hy : ∑ j, y j < 0) (hx : x ∈ traceZeroHyperplane (InfinitePlace K ⊕ S)) :
    x ∈ (-y) +ᵥ logCone (InfinitePlace K ⊕ S) ↔
      dropDistinguishedPlace K S x ∈
        (-dropDistinguishedPlace K S (centerToTraceZero y)) +ᵥ
          ((-(∑ j, y j)) • sUnitLogSimplex K S) := by
  set t : ℝ := -(∑ j, y j)
  have ht : 0 < t := neg_pos.mpr hy
  set N : ℕ := Fintype.card (InfinitePlace K) + S.card
  have hcard : Fintype.card (InfinitePlace K ⊕ S) = N := by
    rw [Fintype.card_sum, Fintype.card_coe]
  have hcenter (j : InfinitePlace K ⊕ S) : centerToTraceZero y j = y j + t * (N : ℝ)⁻¹ := by
    rw [centerToTraceZero_apply, hcard, div_eq_mul_inv]
    change y j - (∑ k, y k) * (N : ℝ)⁻¹ = y j + -(∑ k, y k) * (N : ℝ)⁻¹; ring
  have hmem_affine :
      dropDistinguishedPlace K S x ∈
          (-dropDistinguishedPlace K S (centerToTraceZero y)) +ᵥ (t • sUnitLogSimplex K S) ↔
        t⁻¹ • dropDistinguishedPlace K S (x + centerToTraceZero y) ∈ sUnitLogSimplex K S := by
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      dsimp only at heq
      have hu_eq : t⁻¹ • dropDistinguishedPlace K S (x + centerToTraceZero y) = u := by
        rw [map_add, ← heq, vadd_eq_add, neg_add_cancel_comm, inv_smul_smul₀ ht.ne']
      rwa [hu_eq]
    · intro hu
      refine ⟨t • (t⁻¹ • dropDistinguishedPlace K S (x + centerToTraceZero y)), ⟨_, hu, rfl⟩, ?_⟩
      dsimp only
      rw [smul_inv_smul₀ ht.ne', map_add, vadd_eq_add, neg_add_cancel_comm_assoc]
  rw [mem_vadd_logCone_iff, hmem_affine, mem_sUnitLogSimplex_iff]
  have hsum_xc : x + centerToTraceZero y ∈ traceZeroHyperplane (InfinitePlace K ⊕ S) :=
    Submodule.add_mem _ hx (centerToTraceZero_mem_traceZeroHyperplane y)
  have hneg_sum : -∑ i, dropDistinguishedPlace K S (x + centerToTraceZero y) i =
      (x + centerToTraceZero y) (Sum.inl w₀) := by
    have h0 : ∑ j, (x + centerToTraceZero y) j = 0 := (mem_traceZeroHyperplane_iff _).mp hsum_xc
    linarith [sum_eq_apply_w₀_add_sum_dropDistinguishedPlace (x + centerToTraceZero y)]
  have hcoord_iff (i : {w : InfinitePlace K // w ≠ w₀} ⊕ S) :
      (t⁻¹ • dropDistinguishedPlace K S (x + centerToTraceZero y)) i ≤ (N : ℝ)⁻¹ ↔
        match i with
        | Sum.inl w => x (Sum.inl w.1) ≤ -y (Sum.inl w.1)
        | Sum.inr v => x (Sum.inr v) ≤ -y (Sum.inr v) := by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [inv_mul_le_iff₀ ht]
    cases i with
    | inl w =>
      simp only [dropDistinguishedPlace_apply_inl, Pi.add_apply, hcenter]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    | inr v =>
      simp only [dropDistinguishedPlace_apply_inr, Pi.add_apply, hcenter]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hw0_iff :
      -∑ i, (t⁻¹ • dropDistinguishedPlace K S (x + centerToTraceZero y)) i ≤ (N : ℝ)⁻¹ ↔
        x (Sum.inl w₀) ≤ -y (Sum.inl w₀) := by
    have hpull : -∑ i, (t⁻¹ • dropDistinguishedPlace K S (x + centerToTraceZero y)) i =
        t⁻¹ * (-∑ i, dropDistinguishedPlace K S (x + centerToTraceZero y) i) := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]
    rw [hpull, inv_mul_le_iff₀ ht, hneg_sum, Pi.add_apply, hcenter]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · intro hle
    refine ⟨fun i ↦ (hcoord_iff i).mpr ?_, hw0_iff.mpr (hle (Sum.inl w₀))⟩
    cases i with | inl w => exact hle (Sum.inl w.1) | inr v => exact hle (Sum.inr v)
  · rintro ⟨h1, h2⟩ j
    cases j with
    | inl w =>
      by_cases hw : w = w₀
      · subst hw; exact hw0_iff.mp h2
      · exact (hcoord_iff (Sum.inl ⟨w, hw⟩)).mp (h1 (Sum.inl ⟨w, hw⟩))
    | inr v => exact (hcoord_iff (Sum.inr v)).mp (h1 (Sum.inr v))

end AffineSlice

end NumberField.AdelicAnalysis

end
