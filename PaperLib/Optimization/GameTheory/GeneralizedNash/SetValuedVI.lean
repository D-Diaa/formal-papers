module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import PaperLib.Optimization.GameTheory.Kakutani
import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Set-Valued Variational Inequalities and Aubin's Existence Theorem

This module develops set-valued Stampacchia and Minty variational inequalities in real inner
product spaces, Aubin's finite-dimensional existence theorem for upper hemicontinuous
correspondences with nonempty compact convex values, and nontrivial positive and sharpness
witnesses. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.GameTheory.IsSetValuedSVISol`, `PaperLib.GameTheory.setValuedSVISolSet`: set-valued
  Stampacchia variational inequality solution predicate and solution set.
- `PaperLib.GameTheory.IsSetValuedMVISol`, `PaperLib.GameTheory.setValuedMVISolSet`: set-valued
  Minty variational inequality solution predicate and solution set.

## Main results

- `PaperLib.GameTheory.isSetValuedSVISol_singleton_iff`,
  `PaperLib.GameTheory.isSetValuedMVISol_singleton_iff`,
  `PaperLib.GameTheory.isSetValuedMVISol_singleton_iff_isVariationalInequalitySol`: singleton
  bridges to `GameTheory.IsVariationalInequalitySol` and Minty's lemma.
- `PaperLib.GameTheory.IsSetValuedSVISol.mono_correspondence`,
  `PaperLib.GameTheory.IsSetValuedSVISol.mono_set`,
  `PaperLib.GameTheory.IsSetValuedMVISol.mono_correspondence`,
  `PaperLib.GameTheory.IsSetValuedMVISol.mono_set`,
  `PaperLib.GameTheory.IsSetValuedSVISol.isSetValuedMVISol_of_monotone`: monotonicity in the
  correspondence and feasible set, and Minty-from-Stampacchia under correspondence monotonicity.
- `PaperLib.GameTheory.isClosed_setValuedMVISolSet`,
  `PaperLib.GameTheory.isCompact_setValuedMVISolSet`,
  `PaperLib.GameTheory.convex_setValuedMVISolSet`: closedness, compactness, and convexity of the
  set-valued Minty VI solution set.
- `PaperLib.GameTheory.exists_pos_subset_closedBall_of_upperHemicontinuousOn`,
  `PaperLib.GameTheory.exists_isSetValuedSVISol_of_upperHemicontinuousOn`,
  `PaperLib.GameTheory.isCompact_setValuedSVISolSet`: uniform boundedness on compact sets, Aubin's
  set-valued Stampacchia VI existence theorem via `GameTheory.kakutani_fixed_point`, and
  compactness of the set-valued SVI solution set.
- `PaperLib.GameTheory.upperHemicontinuousOn_Icc_sub_add`,
  `PaperLib.GameTheory.isSetValuedSVISol_Icc_sub_add_zero`,
  `PaperLib.GameTheory.not_isSetValuedMVISol_Icc_sub_add_zero`,
  `PaperLib.GameTheory.exists_upperHemicontinuousOn_nonconvex_no_svi`,
  `PaperLib.GameTheory.exists_convex_not_upperHemicontinuousOn_no_svi`,
  `PaperLib.GameTheory.not_exists_isSetValuedSVISol_real_univ_const_neg_one`: positive and
  sharpness witnesses on `ℝ` separating SVI from MVI and showing convexity of values, upper
  hemicontinuity, and compactness of the feasible set cannot be dropped.

## References

- Francisco Facchinei and Jong-Shi Pang, *Finite-Dimensional Variational Inequalities and
  Complementarity Problems*, Springer, 2004, doi:10.1007/b97544.
- David Kinderlehrer and Guido Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, SIAM, 2000, doi:10.1137/1.9780898719451.
- Jean-Pierre Aubin, *Optima and Equilibria: An Introduction to Nonlinear Analysis*, Springer,
  1998.
-/

public section

open Filter Set Topology

namespace PaperLib.GameTheory

open _root_.GameTheory

/-! ### Set-valued Stampacchia and Minty variational inequalities -/

section SetValuedVIDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `x : E` solves the set-valued Stampacchia variational inequality `SVI(T, X)` on
`X : Set E` for a correspondence `T : E → Set E` if `x ∈ X` and there exists `xStar ∈ T x` such
that `0 ≤ inner ℝ xStar (y - x)` for all `y ∈ X`. -/
def IsSetValuedSVISol (T : E → Set E) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∃ xStar ∈ T x, ∀ y ∈ X, 0 ≤ inner ℝ xStar (y - x)

/-- Definitional equality for `PaperLib.GameTheory.IsSetValuedSVISol`. -/
lemma isSetValuedSVISol_def (T : E → Set E) (X : Set E) (x : E) :
    IsSetValuedSVISol T X x = (x ∈ X ∧ ∃ xStar ∈ T x, ∀ y ∈ X, 0 ≤ inner ℝ xStar (y - x)) := by
  rw [IsSetValuedSVISol]

/-- Logical equivalence unfolding `PaperLib.GameTheory.IsSetValuedSVISol`. -/
@[grind =]
lemma isSetValuedSVISol_iff {T : E → Set E} {X : Set E} {x : E} :
    IsSetValuedSVISol T X x ↔ x ∈ X ∧ ∃ xStar ∈ T x, ∀ y ∈ X, 0 ≤ inner ℝ xStar (y - x) :=
  Iff.rfl

/-- Any set-valued Stampacchia variational inequality solution belongs to `X`. -/
lemma IsSetValuedSVISol.mem {T : E → Set E} {X : Set E} {x : E}
    (h : IsSetValuedSVISol T X x) : x ∈ X :=
  h.1

/-- Any set-valued Stampacchia variational inequality solution `x` admits a dual witness
`xStar ∈ T x` satisfying `0 ≤ inner ℝ xStar (y - x)` for all `y ∈ X`. -/
lemma IsSetValuedSVISol.exists_inner_nonneg {T : E → Set E} {X : Set E} {x : E}
    (h : IsSetValuedSVISol T X x) :
    ∃ xStar ∈ T x, ∀ y ∈ X, 0 ≤ inner ℝ xStar (y - x) :=
  h.2

/-- Specialization of `PaperLib.GameTheory.IsSetValuedSVISol` to a singleton-valued correspondence
`z ↦ {F z}` coincides with `GameTheory.IsVariationalInequalitySol`. -/
theorem isSetValuedSVISol_singleton_iff {F : E → E} {X : Set E} {x : E} :
    IsSetValuedSVISol (fun z ↦ {F z}) X x ↔ IsVariationalInequalitySol X F x := by
  simp only [isSetValuedSVISol_iff, isVariationalInequalitySol_iff, Set.mem_singleton_iff,
    exists_eq_left]

/-- Enlarging a correspondence on `X` preserves set-valued Stampacchia variational inequality
solutions. -/
theorem IsSetValuedSVISol.mono_correspondence {T₁ T₂ : E → Set E} {X : Set E} {x : E}
    (h : IsSetValuedSVISol T₁ X x) (hT : ∀ z ∈ X, T₁ z ⊆ T₂ z) :
    IsSetValuedSVISol T₂ X x :=
  let ⟨xStar, hxStar, hvi⟩ := h.2
  ⟨h.1, xStar, hT x h.1 hxStar, hvi⟩

/-- Restricting the feasible set `X₂` to a subset `X₁ ⊆ X₂` containing `x` preserves set-valued
Stampacchia variational inequality solutions. -/
theorem IsSetValuedSVISol.mono_set {T : E → Set E} {X₁ X₂ : Set E} {x : E}
    (h : IsSetValuedSVISol T X₂ x) (hsub : X₁ ⊆ X₂) (hx : x ∈ X₁) :
    IsSetValuedSVISol T X₁ x :=
  let ⟨xStar, hxStar, hvi⟩ := h.2
  ⟨hx, xStar, hxStar, fun y hy ↦ hvi y (hsub hy)⟩

/-- A point `x : E` solves the set-valued Minty variational inequality `MVI(T, X)` on `X : Set E`
for a correspondence `T : E → Set E` if `x ∈ X` and `0 ≤ inner ℝ yStar (y - x)` for every `y ∈ X`
and every `yStar ∈ T y`. -/
def IsSetValuedMVISol (T : E → Set E) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, ∀ yStar ∈ T y, 0 ≤ inner ℝ yStar (y - x)

/-- Definitional equality for `PaperLib.GameTheory.IsSetValuedMVISol`. -/
lemma isSetValuedMVISol_def (T : E → Set E) (X : Set E) (x : E) :
    IsSetValuedMVISol T X x = (x ∈ X ∧ ∀ y ∈ X, ∀ yStar ∈ T y, 0 ≤ inner ℝ yStar (y - x)) := by
  rw [IsSetValuedMVISol]

/-- Logical equivalence unfolding `PaperLib.GameTheory.IsSetValuedMVISol`. -/
@[grind =]
lemma isSetValuedMVISol_iff {T : E → Set E} {X : Set E} {x : E} :
    IsSetValuedMVISol T X x ↔ x ∈ X ∧ ∀ y ∈ X, ∀ yStar ∈ T y, 0 ≤ inner ℝ yStar (y - x) :=
  Iff.rfl

/-- Any set-valued Minty variational inequality solution belongs to `X`. -/
lemma IsSetValuedMVISol.mem {T : E → Set E} {X : Set E} {x : E}
    (h : IsSetValuedMVISol T X x) : x ∈ X :=
  h.1

/-- Any set-valued Minty variational inequality solution `x` satisfies
`0 ≤ inner ℝ yStar (y - x)` for all `y ∈ X` and `yStar ∈ T y`. -/
lemma IsSetValuedMVISol.inner_nonneg {T : E → Set E} {X : Set E} {x : E}
    (h : IsSetValuedMVISol T X x) {y yStar : E} (hy : y ∈ X) (hyStar : yStar ∈ T y) :
    0 ≤ inner ℝ yStar (y - x) :=
  h.2 y hy yStar hyStar

/-- Specialization of `PaperLib.GameTheory.IsSetValuedMVISol` to a singleton-valued correspondence
`z ↦ {F z}`. -/
theorem isSetValuedMVISol_singleton_iff {F : E → E} {X : Set E} {x : E} :
    IsSetValuedMVISol (fun z ↦ {F z}) X x ↔ x ∈ X ∧ ∀ y ∈ X, 0 ≤ inner ℝ (F y) (y - x) := by
  simp only [isSetValuedMVISol_iff, Set.mem_singleton_iff, forall_eq]

/-- For a continuous monotone single-valued operator `F` on a convex set `X`, set-valued Minty
variational inequality solutions of `z ↦ {F z}` coincide with `IsVariationalInequalitySol X F`. -/
theorem isSetValuedMVISol_singleton_iff_isVariationalInequalitySol {X : Set E}
    (hconv : Convex ℝ X) {F : E → E} (hmono : IsMonotoneOperatorOn X F)
    (hcont : ContinuousOn F X) {x : E} :
    IsSetValuedMVISol (fun z ↦ {F z}) X x ↔ IsVariationalInequalitySol X F x := by
  rw [isSetValuedMVISol_singleton_iff, isVariationalInequalitySol_iff_minty hconv hmono hcont]

/-- Shrinking a correspondence on `X` preserves set-valued Minty variational inequality
solutions. -/
theorem IsSetValuedMVISol.mono_correspondence {T₁ T₂ : E → Set E} {X : Set E} {x : E}
    (h : IsSetValuedMVISol T₂ X x) (hT : ∀ z ∈ X, T₁ z ⊆ T₂ z) :
    IsSetValuedMVISol T₁ X x :=
  ⟨h.1, fun y hy yStar hyStar ↦ h.2 y hy yStar (hT y hy hyStar)⟩

/-- Restricting the feasible set `X₂` to a subset `X₁ ⊆ X₂` containing `x` preserves set-valued
Minty variational inequality solutions. -/
theorem IsSetValuedMVISol.mono_set {T : E → Set E} {X₁ X₂ : Set E} {x : E}
    (h : IsSetValuedMVISol T X₂ x) (hsub : X₁ ⊆ X₂) (hx : x ∈ X₁) :
    IsSetValuedMVISol T X₁ x :=
  ⟨hx, fun y hy ↦ h.2 y (hsub hy)⟩

/-- Any set-valued Stampacchia variational inequality solution of a monotone correspondence `T`
on `X` is also a set-valued Minty variational inequality solution. -/
theorem IsSetValuedSVISol.isSetValuedMVISol_of_monotone {T : E → Set E} {X : Set E} {x : E}
    (h : IsSetValuedSVISol T X x)
    (hmono : ∀ u ∈ X, ∀ uStar ∈ T u, ∀ v ∈ X, ∀ vStar ∈ T v,
      0 ≤ inner ℝ (vStar - uStar) (v - u)) :
    IsSetValuedMVISol T X x := by
  obtain ⟨hx, xStar, hxStar, hvi⟩ := h
  refine ⟨hx, fun y hy yStar hyStar ↦ ?_⟩
  have hm := hmono x hx xStar hxStar y hy yStar hyStar
  rw [inner_sub_left] at hm
  linarith [hvi y hy]

/-- Solution set `{x | IsSetValuedSVISol T X x}` of the set-valued Stampacchia variational
inequality `SVI(T, X)`. -/
def setValuedSVISolSet (T : E → Set E) (X : Set E) : Set E :=
  {x | IsSetValuedSVISol T X x}

/-- Definitional equality for `PaperLib.GameTheory.setValuedSVISolSet`. -/
lemma setValuedSVISolSet_def (T : E → Set E) (X : Set E) :
    setValuedSVISolSet T X = {x | IsSetValuedSVISol T X x} := by
  rw [setValuedSVISolSet]

/-- Membership characterization for `PaperLib.GameTheory.setValuedSVISolSet`. -/
@[simp, grind =]
lemma mem_setValuedSVISolSet_iff {T : E → Set E} {X : Set E} {x : E} :
    x ∈ setValuedSVISolSet T X ↔ IsSetValuedSVISol T X x :=
  Iff.rfl

/-- Every point of `PaperLib.GameTheory.setValuedSVISolSet T X` belongs to `X`. -/
lemma setValuedSVISolSet_subset {T : E → Set E} {X : Set E} :
    setValuedSVISolSet T X ⊆ X :=
  fun _ hx ↦ hx.mem

/-- Solution set `{x | IsSetValuedMVISol T X x}` of the set-valued Minty variational inequality
`MVI(T, X)`. -/
def setValuedMVISolSet (T : E → Set E) (X : Set E) : Set E :=
  {x | IsSetValuedMVISol T X x}

/-- Definitional equality for `PaperLib.GameTheory.setValuedMVISolSet`. -/
lemma setValuedMVISolSet_def (T : E → Set E) (X : Set E) :
    setValuedMVISolSet T X = {x | IsSetValuedMVISol T X x} := by
  rw [setValuedMVISolSet]

/-- Membership characterization for `PaperLib.GameTheory.setValuedMVISolSet`. -/
@[simp, grind =]
lemma mem_setValuedMVISolSet_iff {T : E → Set E} {X : Set E} {x : E} :
    x ∈ setValuedMVISolSet T X ↔ IsSetValuedMVISol T X x :=
  Iff.rfl

/-- Every point of `PaperLib.GameTheory.setValuedMVISolSet T X` belongs to `X`. -/
lemma setValuedMVISolSet_subset {T : E → Set E} {X : Set E} :
    setValuedMVISolSet T X ⊆ X :=
  fun _ hx ↦ hx.mem

/-- Whenever `X` is closed, the set-valued Minty variational inequality solution set
`PaperLib.GameTheory.setValuedMVISolSet T X` is closed for any correspondence `T`. -/
theorem isClosed_setValuedMVISolSet {T : E → Set E} {X : Set E} (hX_closed : IsClosed X) :
    IsClosed (setValuedMVISolSet T X) := by
  have heq : setValuedMVISolSet T X =
      X ∩ ⋂ y : E, ⋂ _ : y ∈ X, ⋂ yStar : E, ⋂ _ : yStar ∈ T y,
        {x : E | 0 ≤ inner ℝ yStar (y - x)} := by
    ext x
    simp only [mem_setValuedMVISolSet_iff, isSetValuedMVISol_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine hX_closed.inter (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun yStar ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_le continuous_const
    (continuous_const.inner (continuous_const.sub continuous_id))

/-- Whenever `X` is compact, the set-valued Minty variational inequality solution set
`PaperLib.GameTheory.setValuedMVISolSet T X` is compact for any correspondence `T`. -/
theorem isCompact_setValuedMVISolSet {T : E → Set E} {X : Set E} (hX_comp : IsCompact X) :
    IsCompact (setValuedMVISolSet T X) :=
  hX_comp.of_isClosed_subset (isClosed_setValuedMVISolSet hX_comp.isClosed)
    setValuedMVISolSet_subset

/-- Whenever `X` is convex, the set-valued Minty variational inequality solution set
`PaperLib.GameTheory.setValuedMVISolSet T X` is convex for any correspondence `T`. -/
theorem convex_setValuedMVISolSet {T : E → Set E} {X : Set E} (hX_conv : Convex ℝ X) :
    Convex ℝ (setValuedMVISolSet T X) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_setValuedMVISolSet_iff, isSetValuedMVISol_iff] at hx₁ hx₂ ⊢
  refine ⟨hX_conv hx₁.1 hx₂.1 ha hb hab, fun y hy yStar hyStar ↦ ?_⟩
  have hsub : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
    have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]
    calc y - (a • x₁ + b • x₂)
        = (a • y + b • y) - (a • x₁ + b • x₂) := by rw [hy]
      _ = (a • y - a • x₁) + (b • y - b • x₂) := by abel
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx₁.2 y hy yStar hyStar))
    (mul_nonneg hb (hx₂.2 y hy yStar hyStar))

end SetValuedVIDefs

/-! ### Aubin's set-valued Stampacchia variational inequality existence theorem -/

section SetValuedVIExistence

/-- An upper hemicontinuous correspondence `T : E → Set E` with compact values on a compact
subset `X : Set E` of a normed additive commutative group maps `X` into a single closed ball
`Metric.closedBall 0 R` for some `0 < R`. -/
theorem exists_pos_subset_closedBall_of_upperHemicontinuousOn {E : Type*} [NormedAddCommGroup E]
    {X : Set E} (hX_comp : IsCompact X) {T : E → Set E} (hT_uhc : UpperHemicontinuousOn T X)
    (hT_comp : ∀ x ∈ X, IsCompact (T x)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ X, T x ⊆ Metric.closedBall (0 : E) R := by
  classical
  have hloc : ∀ i : ↥X, ∃ R_i : ℝ, 0 < R_i ∧ ∃ V : Set E,
      IsOpen V ∧ i.1 ∈ V ∧ ∀ x' ∈ X, x' ∈ V → T x' ⊆ Metric.ball (0 : E) R_i := by
    intro i
    obtain ⟨R₀, hR₀⟩ := (hT_comp i.1 i.2).isBounded.subset_ball (0 : E)
    let R_i : ℝ := max R₀ 1
    have hR_pos : 0 < R_i := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hsub₀ : T i.1 ⊆ Metric.ball (0 : E) R_i :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
    obtain ⟨V, hVo, hiV, hVsub⟩ :=
      (upperHemicontinuousOn_iff_exists_open.mp hT_uhc) i.1 i.2 (Metric.ball (0 : E) R_i)
        Metric.isOpen_ball hsub₀
    exact ⟨R_i, hR_pos, V, hVo, hiV, hVsub⟩
  choose R_loc hR_pos V hV_open hiV hVsub using hloc
  obtain ⟨s, hs_cov⟩ := hX_comp.elim_finite_subcover V hV_open fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hiV ⟨x, hx⟩⟩
  let R : ℝ := 1 + ∑ i ∈ s, R_loc i
  have hR_sum_nonneg : 0 ≤ ∑ i ∈ s, R_loc i :=
    Finset.sum_nonneg fun i _ ↦ (hR_pos i).le
  refine ⟨R, by linarith, fun x hx ↦ ?_⟩
  obtain ⟨i, his, hxiV⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
  have hRi_le : R_loc i ≤ R := by
    have hsingle : R_loc i ≤ ∑ j ∈ s, R_loc j :=
      Finset.single_le_sum (fun j _ ↦ (hR_pos j).le) his
    linarith
  exact (hVsub i x hx hxiV).trans
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hRi_le))

/-- **Aubin's set-valued Stampacchia variational inequality existence theorem** (Aubin 1998): if `X`
is a nonempty compact convex subset of a finite-dimensional real inner product space `E` and
`T : E → Set E` is upper hemicontinuous on `X` with nonempty compact convex values, then
`SVI(T, X)` admits at least one solution. -/
theorem exists_isSetValuedSVISol_of_upperHemicontinuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) {T : E → Set E}
    (hT_uhc : UpperHemicontinuousOn T X) (hT_ne : ∀ x ∈ X, (T x).Nonempty)
    (hT_comp : ∀ x ∈ X, IsCompact (T x)) (hT_conv : ∀ x ∈ X, Convex ℝ (T x)) :
    ∃ x, IsSetValuedSVISol T X x := by
  obtain ⟨R, hR_pos, hT_bound⟩ :=
    exists_pos_subset_closedBall_of_upperHemicontinuousOn hX_comp hT_uhc hT_comp
  let C : Set E := Metric.closedBall (0 : E) R
  let K : Set (E × E) := X ×ˢ C
  have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  have hC_comp : IsCompact C := isCompact_closedBall (0 : E) R
  have hC_conv : Convex ℝ C := convex_closedBall (0 : E) R
  have hK_ne : K.Nonempty := hX_ne.prod hC_ne
  have hK_comp : IsCompact K := hX_comp.prod hC_comp
  have hK_conv : Convex ℝ K := hX_conv.prod hC_conv
  let f : E × E → E → ℝ := fun q z ↦ -inner ℝ q.2 z
  let Φ : E × E → Set (E × E) := fun p ↦ argmaxOn X f p ×ˢ T p.1
  have hΦ_sub : ∀ p ∈ K, Φ p ⊆ K := by
    intro p hp q hq
    exact ⟨argmaxOn_subset hq.1, hT_bound p.1 hp.1 hq.2⟩
  have hΦ_ne : ∀ p ∈ K, (Φ p).Nonempty := by
    intro p hp
    have hcont : ContinuousOn (f p) X :=
      (continuous_const.inner continuous_id).neg.continuousOn
    exact (nonempty_argmaxOn hX_ne hX_comp hcont).prod (hT_ne p.1 hp.1)
  have hΦ_conv : ∀ p ∈ K, Convex ℝ (Φ p) := by
    intro p hp
    have hqc : QuasiconcaveOn ℝ X (f p) := by
      refine ConcaveOn.quasiconcaveOn ⟨hX_conv, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩
      simp only [f, smul_eq_mul]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, neg_add]
      ring_nf
      exact le_rfl
    exact (convex_argmaxOn hqc).prod (hT_conv p.1 hp.1)
  have hΦ_closed : HasClosedGraphOn K K Φ := by
    have h1 : HasClosedGraphOn K X (argmaxOn X f) := by
      refine hasClosedGraphOn_argmaxOn ?_
      have huncurry : Continuous (Function.uncurry f) :=
        ((continuous_snd.comp continuous_fst).inner continuous_snd).neg
      exact huncurry.continuousOn
    have hT_cg : HasClosedGraphOn X C T :=
      hasClosedGraphOn_iff.mpr
        (isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact hT_uhc hT_comp)
    have h2 : HasClosedGraphOn K C (T ∘ Prod.fst) :=
      hT_cg.comp_continuousOn continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    exact h1.prod h2
  obtain ⟨⟨x, xStar⟩, _, hx_mem_Φ⟩ :=
    kakutani_fixed_point hK_ne hK_comp hK_conv hΦ_sub hΦ_ne hΦ_conv hΦ_closed
  have hx_argmax : x ∈ argmaxOn X f (x, xStar) := hx_mem_Φ.1
  have hxStar_T : xStar ∈ T x := hx_mem_Φ.2
  rw [mem_argmaxOn_iff] at hx_argmax
  refine ⟨x, hx_argmax.1, xStar, hxStar_T, fun y hy ↦ ?_⟩
  have hle : -inner ℝ xStar y ≤ -inner ℝ xStar x := hx_argmax.2 y hy
  rw [inner_sub_right]
  linarith

/-- In a finite-dimensional real inner product space, if `X` is compact and `T : E → Set E` is
upper hemicontinuous on `X` with compact values, then `PaperLib.GameTheory.setValuedSVISolSet T X`
is compact. -/
theorem isCompact_setValuedSVISolSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hX_comp : IsCompact X) {T : E → Set E}
    (hT_uhc : UpperHemicontinuousOn T X) (hT_comp : ∀ x ∈ X, IsCompact (T x)) :
    IsCompact (setValuedSVISolSet T X) := by
  obtain ⟨R, -, hT_bound⟩ :=
    exists_pos_subset_closedBall_of_upperHemicontinuousOn hX_comp hT_uhc hT_comp
  let C : Set E := Metric.closedBall (0 : E) R
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX_comp
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let G : Set (↥X × ↥C) :=
    {p : ↥X × ↥C | (p.2 : E) ∈ T (p.1 : E)} ∩
      ⋂ y : ↥X, {p : ↥X × ↥C | 0 ≤ inner ℝ (p.2 : E) (y.1 - (p.1 : E))}
  have hG_closed : IsClosed G := by
    refine (isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact hT_uhc hT_comp).inter
      (isClosed_iInter fun y ↦ isClosed_le continuous_const ?_)
    exact (continuous_subtype_val.comp continuous_snd).inner
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have hG_img : (fun p : ↥X × ↥C ↦ (p.1 : E)) '' G = setValuedSVISolSet T X := by
    ext x
    simp only [G, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Prod.exists, Subtype.exists, mem_setValuedSVISolSet_iff, isSetValuedSVISol_iff]
    constructor
    · rintro ⟨a, ha, xStar, _, ⟨hxT, hvi⟩, rfl⟩
      exact ⟨ha, xStar, hxT, fun y hy ↦ hvi ⟨y, hy⟩⟩
    · rintro ⟨hx, xStar, hxT, hvi⟩
      exact ⟨x, hx, xStar, hT_bound x hx hxT, ⟨hxT, fun y ↦ hvi y.1 y.2⟩, rfl⟩
  rw [← hG_img]
  exact hG_closed.isCompact.image (continuous_subtype_val.comp continuous_fst)

end SetValuedVIExistence

/-! ### Nontrivial positive and sharpness witnesses on `ℝ` -/

section SetValuedVIWitnesses

/-- On `[-1, 1] ⊆ ℝ`, the interval correspondence `x ↦ [x - 1, x + 1]` is upper hemicontinuous. -/
theorem upperHemicontinuousOn_Icc_sub_add :
    UpperHemicontinuousOn (fun x : ℝ ↦ Set.Icc (x - 1) (x + 1)) (Set.Icc (-1 : ℝ) 1) := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let L : Set ℝ := Set.Icc (-2 : ℝ) 2
  have hsub : ∀ x ∈ X, Set.Icc (x - 1) (x + 1) ⊆ L := by
    intro x hx y hy
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hclosed : IsClosed {p : ↥X × ↥L | (p.2 : ℝ) ∈ Set.Icc ((p.1 : ℝ) - 1) ((p.1 : ℝ) + 1)} := by
    have heq : {p : ↥X × ↥L | (p.2 : ℝ) ∈ Set.Icc ((p.1 : ℝ) - 1) ((p.1 : ℝ) + 1)} =
        {p : ↥X × ↥L | (p.1 : ℝ) - 1 ≤ (p.2 : ℝ)} ∩
          {p : ↥X × ↥L | (p.2 : ℝ) ≤ (p.1 : ℝ) + 1} := by
      ext p
      simp [Set.mem_Icc]
    rw [heq]
    exact (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
      (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd)
        ((continuous_subtype_val.comp continuous_fst).add continuous_const))
  exact upperHemicontinuousOn_of_isClosed_subspace_graph isCompact_Icc hsub hclosed

/-- On `[-1, 1] ⊆ ℝ`, `0` solves the set-valued Stampacchia variational inequality for
`x ↦ [x - 1, x + 1]`. -/
theorem isSetValuedSVISol_Icc_sub_add_zero :
    IsSetValuedSVISol (fun x : ℝ ↦ Set.Icc (x - 1) (x + 1)) (Set.Icc (-1 : ℝ) 1) 0 := by
  refine ⟨by norm_num, 0, by norm_num, fun y _ ↦ ?_⟩
  simp

/-- On `[-1, 1] ⊆ ℝ`, `0` does not solve the set-valued Minty variational inequality for
`x ↦ [x - 1, x + 1]`, separating set-valued Stampacchia and Minty solutions. -/
theorem not_isSetValuedMVISol_Icc_sub_add_zero :
    ¬ IsSetValuedMVISol (fun x : ℝ ↦ Set.Icc (x - 1) (x + 1)) (Set.Icc (-1 : ℝ) 1) 0 := by
  intro hmvi
  have h := hmvi.inner_nonneg (y := (1 / 2 : ℝ)) (yStar := (-1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  simp only [sub_zero, RCLike.inner_apply, conj_trivial] at h
  norm_num at h

/- Genuinely set-valued positive witness for Aubin's theorem: on `[-1, 1] ⊆ ℝ`, the
correspondence `T x = [x - 1, x + 1]` is upper hemicontinuous with nonempty compact convex values,
takes a non-singleton value at `0`, and has `0` as a set-valued Stampacchia VI solution. -/
example :
    ∃ T : ℝ → Set ℝ,
      UpperHemicontinuousOn T (Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (T x).Nonempty) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (T x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, Convex ℝ (T x)) ∧
      (∃ y₁ ∈ T 0, ∃ y₂ ∈ T 0, y₁ ≠ y₂) ∧
      IsSetValuedSVISol T (Set.Icc (-1 : ℝ) 1) 0 := by
  refine ⟨fun x : ℝ ↦ Set.Icc (x - 1) (x + 1), upperHemicontinuousOn_Icc_sub_add,
    fun x _ ↦ Set.nonempty_Icc.mpr (by linarith), fun _ _ ↦ isCompact_Icc,
    fun x _ ↦ convex_Icc (x - 1) (x + 1), ⟨-1, by norm_num, 1, by norm_num, by norm_num⟩,
    isSetValuedSVISol_Icc_sub_add_zero⟩

/-- On `[-1, 1] ⊆ ℝ`, the non-convex sign-splitting correspondence mapping `x < 0` to `{-1}`,
`x > 0` to `{1}`, and `0` to `{-1, 1}` is upper hemicontinuous. -/
theorem upperHemicontinuousOn_Icc_signSplit :
    UpperHemicontinuousOn
      (fun x : ℝ ↦ if x < 0 then {(-1 : ℝ)} else if 0 < x then {1} else {-1, 1})
      (Set.Icc (-1 : ℝ) 1) := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let T : ℝ → Set ℝ := fun x ↦ if x < 0 then {(-1 : ℝ)} else if 0 < x then {1} else {-1, 1}
  have hsub : ∀ x ∈ X, T x ⊆ X := by
    intro x _ y hy
    dsimp only [T] at hy
    split_ifs at hy
    · simp only [Set.mem_singleton_iff] at hy
      subst hy
      norm_num [X]
    · simp only [Set.mem_singleton_iff] at hy
      subst hy
      norm_num [X]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> norm_num [X]
  have hclosed : IsClosed {p : ↥X × ↥X | (p.2 : ℝ) ∈ T (p.1 : ℝ)} := by
    have heq : {p : ↥X × ↥X | (p.2 : ℝ) ∈ T (p.1 : ℝ)} =
        ({p : ↥X × ↥X | (p.1 : ℝ) ≤ 0} ∩ {p : ↥X × ↥X | (p.2 : ℝ) = -1}) ∪
          ({p : ↥X × ↥X | 0 ≤ (p.1 : ℝ)} ∩ {p : ↥X × ↥X | (p.2 : ℝ) = 1}) := by
      ext p
      simp only [T, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      rcases lt_trichotomy (p.1 : ℝ) 0 with hlt | heq0 | hgt
      · simp [hlt, hlt.le, not_le.mpr hlt]
      · simp [heq0]
      · simp [hgt, hgt.le, not_lt.mpr hgt.le, not_le.mpr hgt]
    rw [heq]
    exact ((isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const))
  exact upperHemicontinuousOn_of_isClosed_subspace_graph isCompact_Icc hsub hclosed

/-- On `[-1, 1] ⊆ ℝ`, the non-convex sign-splitting correspondence mapping `x < 0` to `{-1}`,
`x > 0` to `{1}`, and `0` to `{-1, 1}` admits no set-valued Stampacchia variational inequality
solution. -/
theorem not_exists_isSetValuedSVISol_Icc_signSplit :
    ¬ ∃ x, IsSetValuedSVISol
      (fun x : ℝ ↦ if x < 0 then {(-1 : ℝ)} else if 0 < x then {1} else {-1, 1})
      (Set.Icc (-1 : ℝ) 1) x := by
  rintro ⟨x, hx, xStar, hxStar, hvi⟩
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte, Set.mem_singleton_iff] at hxStar
    subst hxStar
    have h := hvi 1 (by norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  · simp only [lt_irrefl, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hxStar
    rcases hxStar with rfl | rfl
    · have h := hvi 1 (by norm_num)
      simp only [sub_zero, RCLike.inner_apply, conj_trivial] at h
      norm_num at h
    · have h := hvi (-1) (by norm_num)
      simp only [sub_zero, RCLike.inner_apply, conj_trivial] at h
      norm_num at h
  · simp only [not_lt.mpr hgt.le, ↓reduceIte, hgt, Set.mem_singleton_iff] at hxStar
    subst hxStar
    have h := hvi (-1) (by norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith

/-- **Necessity of convex values in Aubin's set-valued VI theorem**: on `[-1, 1] ⊆ ℝ`, there
exists an upper hemicontinuous correspondence with nonempty compact values failing convexity at `0`
that admits no set-valued Stampacchia variational inequality solution. -/
theorem exists_upperHemicontinuousOn_nonconvex_no_svi :
    ∃ T : ℝ → Set ℝ,
      UpperHemicontinuousOn T (Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (T x).Nonempty) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (T x)) ∧
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, ¬ Convex ℝ (T x)) ∧
      ¬ ∃ x, IsSetValuedSVISol T (Set.Icc (-1 : ℝ) 1) x := by
  let T : ℝ → Set ℝ := fun x ↦ if x < 0 then {(-1 : ℝ)} else if 0 < x then {1} else {-1, 1}
  refine ⟨T, upperHemicontinuousOn_Icc_signSplit, fun x _ ↦ ?_, fun x _ ↦ ?_,
    ⟨0, by norm_num, fun hconv ↦ ?_⟩, not_exists_isSetValuedSVISol_Icc_signSplit⟩
  · dsimp only [T]
    split_ifs <;> simp
  · dsimp only [T]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact isCompact_singleton.insert (-1)
  · have hm1 : (-1 : ℝ) ∈ T 0 := by simp [T]
    have hp1 : (1 : ℝ) ∈ T 0 := by simp [T]
    have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ T 0 :=
      hconv hm1 hp1 (by norm_num) (by norm_num) (by norm_num)
    simp only [T, lt_irrefl, ↓reduceIte, smul_eq_mul, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmid
    norm_num at hmid

/-- On `[-1, 1] ⊆ ℝ`, the discontinuous step map `x ≤ 0 ↦ {-1}`, `x > 0 ↦ {1}` admits no
set-valued Stampacchia variational inequality solution. -/
theorem not_exists_isSetValuedSVISol_Icc_openGraphSign :
    ¬ ∃ x, IsSetValuedSVISol (fun x : ℝ ↦ if x ≤ 0 then {(-1 : ℝ)} else {1})
      (Set.Icc (-1 : ℝ) 1) x := by
  rintro ⟨x, -, xStar, hxStar, hvi⟩
  by_cases hle : x ≤ 0
  · simp only [hle, ↓reduceIte, Set.mem_singleton_iff] at hxStar
    subst hxStar
    have h := hvi 1 (by norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  · simp only [hle, ↓reduceIte, Set.mem_singleton_iff] at hxStar
    subst hxStar
    have h := hvi (-1) (by norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith [not_le.mp hle]

/-- On `[-1, 1] ⊆ ℝ`, the discontinuous step map `x ≤ 0 ↦ {-1}`, `x > 0 ↦ {1}` fails
`UpperHemicontinuousOn`. -/
theorem not_upperHemicontinuousOn_Icc_openGraphSign :
    ¬ UpperHemicontinuousOn (fun x : ℝ ↦ if x ≤ 0 then {(-1 : ℝ)} else {1})
      (Set.Icc (-1 : ℝ) 1) := by
  intro huhc
  let T : ℝ → Set ℝ := fun x ↦ if x ≤ 0 then {(-1 : ℝ)} else {1}
  have hne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (T x).Nonempty := fun x _ ↦ by
    dsimp only [T]
    split_ifs <;> exact Set.singleton_nonempty _
  have hcomp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (T x) := fun x _ ↦ by
    dsimp only [T]
    split_ifs <;> exact isCompact_singleton
  have hconv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Convex ℝ (T x) := fun x _ ↦ by
    dsimp only [T]
    split_ifs <;> exact convex_singleton _
  exact not_exists_isSetValuedSVISol_Icc_openGraphSign
    (exists_isSetValuedSVISol_of_upperHemicontinuousOn (Set.nonempty_Icc.mpr (by norm_num))
      isCompact_Icc (convex_Icc (-1) 1) huhc hne hcomp hconv)

/-- **Necessity of upper hemicontinuity in Aubin's set-valued VI theorem**: on `[-1, 1] ⊆ ℝ`,
there exists a correspondence with nonempty compact convex values that fails `UpperHemicontinuousOn`
and admits no set-valued Stampacchia variational inequality solution. -/
theorem exists_convex_not_upperHemicontinuousOn_no_svi :
    ∃ T : ℝ → Set ℝ,
      ¬ UpperHemicontinuousOn T (Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (T x).Nonempty) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (T x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, Convex ℝ (T x)) ∧
      ¬ ∃ x, IsSetValuedSVISol T (Set.Icc (-1 : ℝ) 1) x := by
  let T : ℝ → Set ℝ := fun x ↦ if x ≤ 0 then {(-1 : ℝ)} else {1}
  refine ⟨T, not_upperHemicontinuousOn_Icc_openGraphSign,
    fun x _ ↦ by dsimp only [T]; split_ifs <;> exact Set.singleton_nonempty _,
    fun x _ ↦ by dsimp only [T]; split_ifs <;> exact isCompact_singleton,
    fun x _ ↦ by dsimp only [T]; split_ifs <;> exact convex_singleton _,
    not_exists_isSetValuedSVISol_Icc_openGraphSign⟩

/-- **Necessity of compactness of `X` in Aubin's set-valued VI theorem**: the constant singleton
correspondence `x ↦ {-1}` on the unbounded closed convex set `Set.univ : Set ℝ` admits no
set-valued Stampacchia variational inequality solution. -/
theorem not_exists_isSetValuedSVISol_real_univ_const_neg_one :
    ¬ ∃ x : ℝ, IsSetValuedSVISol (fun _ : ℝ ↦ {(-1 : ℝ)}) (Set.univ : Set ℝ) x := by
  rintro ⟨x, hx⟩
  rw [isSetValuedSVISol_singleton_iff] at hx
  exact not_exists_isVariationalInequalitySol_real_univ_const_neg_one ⟨x, hx⟩

end SetValuedVIWitnesses

end PaperLib.GameTheory

end
