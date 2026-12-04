module

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Affine Decision Rules and Canonical Uncertainty Sets for Adaptive Robust Optimization

Foundational definitions and geometric/topological APIs for affinely adjustable robust linear
optimization over arbitrary finite decision and perturbation index types `n` and `p`:

1. **Affine decision rules (`PaperLib.Optimization.affineDecisionRule`)**: affine recourse policies
   `u ↦ z + V *ᵥ u`, evaluation at zero recourse or zero perturbation, perturbation additivity, and
   inner-product rearrangements isolating the effective sensitivity vector `Vᵀ *ᵥ a - d`.
2. **Static and affine robust constraint feasibility and worst-case linear objective**:
   constraint-wise static feasibility (`PaperLib.Optimization.IsStaticConstraintFeasible`), affine
   recourse feasibility (`PaperLib.Optimization.IsAffineConstraintFeasible`), coordinatewise
   non-negativity recourse feasibility (`PaperLib.Optimization.IsAffineNonnegFeasible`), and
   guarded `sInf` worst-case linear objective evaluation
   (`PaperLib.Optimization.worstCaseLinearObjective`).
3. **Canonical uncertainty sets in `Set (p → ℝ)`**: box, upper-box, and lower-box sets
   (`PaperLib.Optimization.boxUncertaintySet`, `PaperLib.Optimization.upperBoxUncertaintySet`,
   `PaperLib.Optimization.lowerBoxUncertaintySet`), Euclidean balls
   (`PaperLib.Optimization.l2BallUncertaintySet`), positive-definite ellipsoids via operator square
   roots (`PaperLib.Optimization.ellipsoidUncertaintySet`), ball-box intersections
   (`PaperLib.Optimization.ballBoxUncertaintySet`), and symmetric `ℓ_∞ ∩ ℓ_1` budgeted sets
   (`PaperLib.Optimization.symmetricBudgetUncertaintySet`), together with nonemptiness, convexity,
   closedness, compactness, regime reductions, and bridges to
   `PaperLib.Optimization.budgetPolytope`.

## Main declarations

- **Affine decision rules**: `PaperLib.Optimization.affineDecisionRule`,
  `PaperLib.Optimization.affineDecisionRule_def`, `PaperLib.Optimization.affineDecisionRule_apply`,
  `PaperLib.Optimization.affineDecisionRule_zero_matrix`,
  `PaperLib.Optimization.affineDecisionRule_zero_perturbation`,
  `PaperLib.Optimization.affineDecisionRule_add_perturbation`,
  `PaperLib.Optimization.dotProduct_affineDecisionRule`,
  `PaperLib.Optimization.dotProduct_affineDecisionRule_sub`.
- **Feasibility predicates and worst-case objective**:
  `PaperLib.Optimization.IsStaticConstraintFeasible`,
  `PaperLib.Optimization.IsAffineConstraintFeasible`,
  `PaperLib.Optimization.isAffineConstraintFeasible_zero_matrix_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_iff_dotProduct_le`,
  `PaperLib.Optimization.isAffineConstraintFeasible_iff_ereal_sSup_le`,
  `PaperLib.Optimization.isAffineConstraintFeasible_iff_sSup_le`,
  `PaperLib.Optimization.convex_isAffineConstraintFeasible`,
  `PaperLib.Optimization.isClosed_isAffineConstraintFeasible`,
  `PaperLib.Optimization.IsAffineNonnegFeasible`,
  `PaperLib.Optimization.isAffineNonnegFeasible_zero_matrix_iff`,
  `PaperLib.Optimization.isAffineNonnegFeasible_iff_forall_constraint`,
  `PaperLib.Optimization.worstCaseLinearObjective`,
  `PaperLib.Optimization.worstCaseLinearObjective_zero_matrix`,
  `PaperLib.Optimization.bddBelow_image_dotProduct_affineDecisionRule`,
  `PaperLib.Optimization.bddBelow_image_dotProduct_affineDecisionRule_iff`,
  `PaperLib.Optimization.worstCaseLinearObjective_eq_add_sInf`,
  `PaperLib.Optimization.worstCaseLinearObjective_le_of_mem`,
  `PaperLib.Optimization.le_worstCaseLinearObjective`,
  `PaperLib.Optimization.le_worstCaseLinearObjective_iff_isAffineConstraintFeasible`,
  `PaperLib.Optimization.convex_bddBelow_worstCaseLinearObjective`,
  `PaperLib.Optimization.concaveOn_worstCaseLinearObjective`,
  `PaperLib.Optimization.upperSemicontinuousOn_worstCaseLinearObjective`,
  `PaperLib.Optimization.concaveOn_univ_worstCaseLinearObjective`,
  `PaperLib.Optimization.upperSemicontinuous_worstCaseLinearObjective`,
  `PaperLib.Optimization.worstCaseLinearObjective_anti_set`.
- **Canonical uncertainty sets**: `PaperLib.Optimization.boxUncertaintySet`,
  `PaperLib.Optimization.upperBoxUncertaintySet`, `PaperLib.Optimization.lowerBoxUncertaintySet`,
  `PaperLib.Optimization.boxUncertaintySet_self`,
  `PaperLib.Optimization.isBounded_boxUncertaintySet`,
  `PaperLib.Optimization.not_isBounded_upperBoxUncertaintySet`,
  `PaperLib.Optimization.not_isBounded_lowerBoxUncertaintySet`,
  `PaperLib.Optimization.l2BallUncertaintySet`, `PaperLib.Optimization.ellipsoidUncertaintySet`,
  `PaperLib.Optimization.isUnit_cfc_sqrt_of_posDef`,
  `PaperLib.Optimization.mem_ellipsoidUncertaintySet_iff_exists_l2Ball`,
  `PaperLib.Optimization.ellipsoidUncertaintySet_zero_radius`,
  `PaperLib.Optimization.ellipsoidUncertaintySet_nonempty_iff`,
  `PaperLib.Optimization.isClosed_ellipsoidUncertaintySet`,
  `PaperLib.Optimization.ballBoxUncertaintySet`,
  `PaperLib.Optimization.ballBoxUncertaintySet_eq_inter`,
  `PaperLib.Optimization.ballBoxUncertaintySet_eq_l2BallUncertaintySet`,
  `PaperLib.Optimization.ballBoxUncertaintySet_eq_boxUncertaintySet`,
  `PaperLib.Optimization.ballBoxUncertaintySet_zero`,
  `PaperLib.Optimization.symmetricBudgetUncertaintySet`,
  `PaperLib.Optimization.symmetricBudgetUncertaintySet_eq_boxUncertaintySet`,
  `PaperLib.Optimization.abs_mem_budgetPolytope_of_mem_symmetricBudgetUncertaintySet`,
  `PaperLib.Optimization.mem_symmetricBudgetUncertaintySet_one_iff_abs`,
  `PaperLib.Optimization.image_abs_symmetricBudgetUncertaintySet_one`,
  `PaperLib.Optimization.mem_symmetricBudgetUncertaintySet_iff_div`,
  `PaperLib.Optimization.symmetricBudgetUncertaintySet_eq_smul_image`.
-/

public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace PaperLib.Optimization

/-! ### Affine decision rules -/

section AffineDecisionRule

variable {n p : Type*} [Fintype p]

/-- Affine decision rule `x(u) = z + V *ᵥ u` mapping a perturbation `u : p → ℝ` to a recourse
decision in `n → ℝ` with nominal vector `z : n → ℝ` and recourse matrix `V : Matrix n p ℝ`. -/
@[expose] def affineDecisionRule (z : n → ℝ) (V : Matrix n p ℝ) (u : p → ℝ) : n → ℝ :=
  z + V *ᵥ u

lemma affineDecisionRule_def (z : n → ℝ) (V : Matrix n p ℝ) (u : p → ℝ) :
    affineDecisionRule z V u = z + V *ᵥ u := rfl

@[simp, grind =]
lemma affineDecisionRule_apply (z : n → ℝ) (V : Matrix n p ℝ) (u : p → ℝ) (j : n) :
    affineDecisionRule z V u j = z j + (V *ᵥ u) j := rfl

@[simp, grind =]
lemma affineDecisionRule_zero_matrix (z : n → ℝ) (u : p → ℝ) :
    affineDecisionRule z (0 : Matrix n p ℝ) u = z := by
  simp [affineDecisionRule_def]

@[simp, grind =]
lemma affineDecisionRule_zero_perturbation (z : n → ℝ) (V : Matrix n p ℝ) :
    affineDecisionRule z V 0 = z := by
  simp [affineDecisionRule_def]

/-- Perturbation increment identity `x(u₁ + u₂) = x(u₁) + V *ᵥ u₂` for `affineDecisionRule`. -/
theorem affineDecisionRule_add_perturbation (z : n → ℝ) (V : Matrix n p ℝ) (u₁ u₂ : p → ℝ) :
    affineDecisionRule z V (u₁ + u₂) = affineDecisionRule z V u₁ + V *ᵥ u₂ := by
  rw [affineDecisionRule_def, affineDecisionRule_def, Matrix.mulVec_add, add_assoc]

end AffineDecisionRule

section AffineDecisionRuleDotProduct

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Inner product of a vector `a : n → ℝ` with `affineDecisionRule z V u`, isolating the adjoint
action `(Vᵀ *ᵥ a) ⬝ᵥ u`. -/
theorem dotProduct_affineDecisionRule (a z : n → ℝ) (V : Matrix n p ℝ) (u : p → ℝ) :
    a ⬝ᵥ affineDecisionRule z V u = a ⬝ᵥ z + (Vᵀ *ᵥ a) ⬝ᵥ u := by
  rw [affineDecisionRule_def, dotProduct_add, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Rearrangement of `a ⬝ᵥ affineDecisionRule z V u - d ⬝ᵥ u` in terms of the effective perturbation
sensitivity `Vᵀ *ᵥ a - d`. -/
theorem dotProduct_affineDecisionRule_sub (a z : n → ℝ) (d : p → ℝ) (V : Matrix n p ℝ)
    (u : p → ℝ) :
    a ⬝ᵥ affineDecisionRule z V u - d ⬝ᵥ u = a ⬝ᵥ z + (Vᵀ *ᵥ a - d) ⬝ᵥ u := by
  rw [dotProduct_affineDecisionRule, sub_dotProduct]
  ring

end AffineDecisionRuleDotProduct

/-! ### Robust constraint feasibility and worst-case linear objective -/

section Feasibility

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Static robust feasibility of `x : n → ℝ` for the uncertain linear inequality
`a ⬝ᵥ x ≤ b + d ⬝ᵥ u` across all perturbations `u ∈ U`. -/
@[expose] def IsStaticConstraintFeasible (U : Set (p → ℝ)) (a : n → ℝ) (b : ℝ) (d : p → ℝ)
    (x : n → ℝ) : Prop :=
  ∀ u ∈ U, a ⬝ᵥ x ≤ b + d ⬝ᵥ u

lemma isStaticConstraintFeasible_def (U : Set (p → ℝ)) (a : n → ℝ) (b : ℝ) (d : p → ℝ)
    (x : n → ℝ) :
    IsStaticConstraintFeasible U a b d x = (∀ u ∈ U, a ⬝ᵥ x ≤ b + d ⬝ᵥ u) := rfl

@[grind =]
lemma isStaticConstraintFeasible_iff {U : Set (p → ℝ)} {a : n → ℝ} {b : ℝ} {d : p → ℝ}
    {x : n → ℝ} :
    IsStaticConstraintFeasible U a b d x ↔ ∀ u ∈ U, a ⬝ᵥ x ≤ b + d ⬝ᵥ u := Iff.rfl

/-- Shrinking the uncertainty set preserves static robust constraint feasibility. -/
theorem IsStaticConstraintFeasible.mono_set {U₁ U₂ : Set (p → ℝ)} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {x : n → ℝ} (h : IsStaticConstraintFeasible U₂ a b d x) (hU : U₁ ⊆ U₂) :
    IsStaticConstraintFeasible U₁ a b d x :=
  fun u hu ↦ h u (hU hu)

/-- Static robust constraint feasibility holds vacuously over the empty uncertainty set `∅`. -/
theorem isStaticConstraintFeasible_empty (a : n → ℝ) (b : ℝ) (d : p → ℝ) (x : n → ℝ) :
    IsStaticConstraintFeasible (∅ : Set (p → ℝ)) a b d x := by
  simp [isStaticConstraintFeasible_iff]

/-- Over the nominal singleton `{0}`, static robust feasibility reduces to `a ⬝ᵥ x ≤ b`. -/
theorem isStaticConstraintFeasible_singleton_zero {a : n → ℝ} {b : ℝ} {d : p → ℝ} {x : n → ℝ} :
    IsStaticConstraintFeasible ({0} : Set (p → ℝ)) a b d x ↔ a ⬝ᵥ x ≤ b := by
  simp [isStaticConstraintFeasible_iff]

/-- Affine robust feasibility of `(z, V)` for the uncertain linear inequality
`a ⬝ᵥ affineDecisionRule z V u ≤ b + d ⬝ᵥ u` across all perturbations `u ∈ U`. -/
@[expose] def IsAffineConstraintFeasible (U : Set (p → ℝ)) (a : n → ℝ) (b : ℝ) (d : p → ℝ)
    (z : n → ℝ) (V : Matrix n p ℝ) : Prop :=
  ∀ u ∈ U, a ⬝ᵥ affineDecisionRule z V u ≤ b + d ⬝ᵥ u

lemma isAffineConstraintFeasible_def (U : Set (p → ℝ)) (a : n → ℝ) (b : ℝ) (d : p → ℝ)
    (z : n → ℝ) (V : Matrix n p ℝ) :
    IsAffineConstraintFeasible U a b d z V =
      (∀ u ∈ U, a ⬝ᵥ affineDecisionRule z V u ≤ b + d ⬝ᵥ u) := rfl

@[grind =]
lemma isAffineConstraintFeasible_iff {U : Set (p → ℝ)} {a : n → ℝ} {b : ℝ} {d : p → ℝ}
    {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible U a b d z V ↔
      ∀ u ∈ U, a ⬝ᵥ affineDecisionRule z V u ≤ b + d ⬝ᵥ u := Iff.rfl

/-- Zero recourse (`V = 0`) reduces affine robust constraint feasibility to static robust
constraint feasibility. -/
@[grind =]
theorem isAffineConstraintFeasible_zero_matrix_iff {U : Set (p → ℝ)} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} :
    IsAffineConstraintFeasible U a b d z (0 : Matrix n p ℝ) ↔
      IsStaticConstraintFeasible U a b d z := by
  simp [isAffineConstraintFeasible_iff, isStaticConstraintFeasible_iff]

/-- Characterization of `IsAffineConstraintFeasible` via `a ⬝ᵥ z + (Vᵀ *ᵥ a - d) ⬝ᵥ u ≤ b`. -/
theorem isAffineConstraintFeasible_iff_dotProduct_le {U : Set (p → ℝ)} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible U a b d z V ↔
      ∀ u ∈ U, a ⬝ᵥ z + (Vᵀ *ᵥ a - d) ⬝ᵥ u ≤ b := by
  refine forall₂_congr fun u _ ↦ ?_
  rw [← dotProduct_affineDecisionRule_sub, sub_le_iff_le_add]

/-- Extended-real support-function characterization of `IsAffineConstraintFeasible` in `EReal`:
`((a ⬝ᵥ z : ℝ) : EReal) + sSup ((fun u ↦ ((Vᵀ *ᵥ a - d) ⬝ᵥ u : EReal)) '' U) ≤ b`. -/
theorem isAffineConstraintFeasible_iff_ereal_sSup_le {U : Set (p → ℝ)} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible U a b d z V ↔
      ((a ⬝ᵥ z : ℝ) : EReal) +
        sSup ((fun u ↦ (((Vᵀ *ᵥ a - d) ⬝ᵥ u : ℝ) : EReal)) '' U) ≤ (b : EReal) := by
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  constructor
  · intro h
    have hsub : sSup ((fun u ↦ (((Vᵀ *ᵥ a - d) ⬝ᵥ u : ℝ) : EReal)) '' U) ≤
        ((b - a ⬝ᵥ z : ℝ) : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨u, hu, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (by linarith [h u hu])
    rw [EReal.coe_sub] at hsub
    simpa [add_comm] using EReal.add_le_of_le_sub hsub
  · intro h u hu
    have hle : (((Vᵀ *ᵥ a - d) ⬝ᵥ u : ℝ) : EReal) ≤
        sSup ((fun u ↦ (((Vᵀ *ᵥ a - d) ⬝ᵥ u : ℝ) : EReal)) '' U) :=
      le_sSup ⟨u, hu, rfl⟩
    have hadd : ((a ⬝ᵥ z : ℝ) : EReal) + (((Vᵀ *ᵥ a - d) ⬝ᵥ u : ℝ) : EReal) ≤ (b : EReal) :=
      (add_le_add_right hle _).trans h
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hadd
    exact hadd

/-- Real-valued support-function characterization of `IsAffineConstraintFeasible` when `U` is
nonempty and `(Vᵀ *ᵥ a - d) ⬝ᵥ ·` is bounded above on `U`. -/
theorem isAffineConstraintFeasible_iff_sSup_le {U : Set (p → ℝ)} (hU : U.Nonempty) {a : n → ℝ}
    {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    (hbdd : BddAbove ((fun u ↦ (Vᵀ *ᵥ a - d) ⬝ᵥ u) '' U)) :
    IsAffineConstraintFeasible U a b d z V ↔
      a ⬝ᵥ z + sSup ((fun u ↦ (Vᵀ *ᵥ a - d) ⬝ᵥ u) '' U) ≤ b := by
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  have hiff : sSup ((fun u ↦ (Vᵀ *ᵥ a - d) ⬝ᵥ u) '' U) ≤ b - a ⬝ᵥ z ↔
      ∀ u ∈ U, (Vᵀ *ᵥ a - d) ⬝ᵥ u ≤ b - a ⬝ᵥ z := by
    rw [csSup_le_iff hbdd (hU.image _)]
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    have hle := hiff.mpr fun u hu ↦ by linarith [h u hu]
    linarith
  · intro h u hu
    have hle := hiff.mp (by linarith) u hu
    linarith

/-- The set of affinely robustly feasible pairs `(z, V)` for `(a, b, d)` over `U` is convex in
`(n → ℝ) × Matrix n p ℝ`. -/
theorem convex_isAffineConstraintFeasible (U : Set (p → ℝ)) (a : n → ℝ) (b : ℝ) (d : p → ℝ) :
    Convex ℝ {zv : (n → ℝ) × Matrix n p ℝ | IsAffineConstraintFeasible U a b d zv.1 zv.2} := by
  have hEq : {zv : (n → ℝ) × Matrix n p ℝ | IsAffineConstraintFeasible U a b d zv.1 zv.2} =
      ⋂ u ∈ U, {zv : (n → ℝ) × Matrix n p ℝ | a ⬝ᵥ zv.1 + (zv.2ᵀ *ᵥ a - d) ⬝ᵥ u ≤ b} := by
    ext zv
    simp [isAffineConstraintFeasible_iff_dotProduct_le]
  rw [hEq]
  refine convex_iInter₂ fun u _ ↦ ?_
  have hlin : IsLinearMap ℝ (fun zv : (n → ℝ) × Matrix n p ℝ ↦
      a ⬝ᵥ zv.1 + (zv.2ᵀ *ᵥ a) ⬝ᵥ u) :=
    { map_add := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, Matrix.transpose_add,
          Matrix.add_mulVec, add_dotProduct]
        ring
      map_smul := fun r x ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dotProduct_smul,
          Matrix.transpose_smul, Matrix.smul_mulVec, smul_dotProduct]
        ring }
  have hset : {zv : (n → ℝ) × Matrix n p ℝ | a ⬝ᵥ zv.1 + (zv.2ᵀ *ᵥ a - d) ⬝ᵥ u ≤ b} =
      {zv : (n → ℝ) × Matrix n p ℝ | a ⬝ᵥ zv.1 + (zv.2ᵀ *ᵥ a) ⬝ᵥ u ≤ b + d ⬝ᵥ u} := by
    ext zv
    simp only [Set.mem_ofPred_eq, sub_dotProduct]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  exact convex_halfSpace_le hlin (b + d ⬝ᵥ u)

/-- The set of affinely robustly feasible pairs `(z, V)` for `(a, b, d)` over `U` is closed in
`(n → ℝ) × Matrix n p ℝ`. -/
theorem isClosed_isAffineConstraintFeasible (U : Set (p → ℝ)) (a : n → ℝ) (b : ℝ) (d : p → ℝ) :
    IsClosed {zv : (n → ℝ) × Matrix n p ℝ | IsAffineConstraintFeasible U a b d zv.1 zv.2} := by
  have hEq : {zv : (n → ℝ) × Matrix n p ℝ | IsAffineConstraintFeasible U a b d zv.1 zv.2} =
      ⋂ u ∈ U, {zv : (n → ℝ) × Matrix n p ℝ | a ⬝ᵥ zv.1 + (zv.2ᵀ *ᵥ a - d) ⬝ᵥ u ≤ b} := by
    ext zv
    simp [isAffineConstraintFeasible_iff_dotProduct_le]
  rw [hEq]
  refine isClosed_biInter fun u _ ↦ isClosed_le ?_ continuous_const
  refine (continuous_const.dotProduct continuous_fst).add ?_
  exact Continuous.dotProduct
    ((continuous_snd.matrix_transpose.matrix_mulVec continuous_const).sub continuous_const)
    continuous_const

/-- Shrinking the uncertainty set preserves affine robust constraint feasibility. -/
theorem IsAffineConstraintFeasible.mono_set {U₁ U₂ : Set (p → ℝ)} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    (h : IsAffineConstraintFeasible U₂ a b d z V) (hU : U₁ ⊆ U₂) :
    IsAffineConstraintFeasible U₁ a b d z V :=
  fun u hu ↦ h u (hU hu)

/-- Affine robust constraint feasibility holds vacuously over the empty uncertainty set `∅`. -/
theorem isAffineConstraintFeasible_empty (a : n → ℝ) (b : ℝ) (d : p → ℝ) (z : n → ℝ)
    (V : Matrix n p ℝ) :
    IsAffineConstraintFeasible (∅ : Set (p → ℝ)) a b d z V := by
  simp [isAffineConstraintFeasible_iff]

/-- Over the nominal singleton `{0}`, affine robust feasibility reduces to `a ⬝ᵥ z ≤ b`. -/
theorem isAffineConstraintFeasible_singleton_zero {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ}
    {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible ({0} : Set (p → ℝ)) a b d z V ↔ a ⬝ᵥ z ≤ b := by
  simp [isAffineConstraintFeasible_iff]

end Feasibility

section AffineNonnegFeasibility

variable {n p : Type*} [Fintype p]

/-- Robust coordinatewise non-negativity `0 ≤ (z + V *ᵥ u) j` of an affine decision rule across all
`u ∈ U` and coordinates `j : n`. -/
@[expose] def IsAffineNonnegFeasible (U : Set (p → ℝ)) (z : n → ℝ) (V : Matrix n p ℝ) : Prop :=
  ∀ u ∈ U, ∀ j : n, 0 ≤ affineDecisionRule z V u j

lemma isAffineNonnegFeasible_def (U : Set (p → ℝ)) (z : n → ℝ) (V : Matrix n p ℝ) :
    IsAffineNonnegFeasible U z V = (∀ u ∈ U, ∀ j : n, 0 ≤ affineDecisionRule z V u j) := rfl

@[grind =]
lemma isAffineNonnegFeasible_iff {U : Set (p → ℝ)} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineNonnegFeasible U z V ↔ ∀ u ∈ U, ∀ j : n, 0 ≤ affineDecisionRule z V u j := Iff.rfl

/-- Over a nonempty uncertainty set `U`, zero-recourse non-negativity reduces to `∀ j, 0 ≤ z j`. -/
theorem isAffineNonnegFeasible_zero_matrix_iff {U : Set (p → ℝ)} (hU : U.Nonempty) {z : n → ℝ} :
    IsAffineNonnegFeasible U z (0 : Matrix n p ℝ) ↔ ∀ j : n, 0 ≤ z j := by
  obtain ⟨u₀, hu₀⟩ := hU
  simp only [isAffineNonnegFeasible_iff, affineDecisionRule_zero_matrix]
  exact ⟨fun h j ↦ h u₀ hu₀ j, fun h _ _ j ↦ h j⟩

/-- Shrinking the uncertainty set preserves robust non-negativity of an affine decision rule. -/
theorem IsAffineNonnegFeasible.mono_set {U₁ U₂ : Set (p → ℝ)} {z : n → ℝ} {V : Matrix n p ℝ}
    (h : IsAffineNonnegFeasible U₂ z V) (hU : U₁ ⊆ U₂) :
    IsAffineNonnegFeasible U₁ z V :=
  fun u hu j ↦ h u (hU hu) j

variable [Fintype n] [DecidableEq n] in
/-- Reformulation of `IsAffineNonnegFeasible` as a family of `n` scalar robust linear constraints
with row vectors `-Pi.single j 1`. -/
theorem isAffineNonnegFeasible_iff_forall_constraint {U : Set (p → ℝ)} {z : n → ℝ}
    {V : Matrix n p ℝ} :
    IsAffineNonnegFeasible U z V ↔
      ∀ j : n, IsAffineConstraintFeasible U (-Pi.single j 1) 0 0 z V := by
  simp only [isAffineNonnegFeasible_iff, isAffineConstraintFeasible_iff, neg_dotProduct,
    single_dotProduct, one_mul, zero_dotProduct, add_zero, neg_nonpos]
  exact ⟨fun h j u hu ↦ h u hu j, fun h u hu j ↦ h j u hu⟩

end AffineNonnegFeasibility

section WorstCaseLinearObjective

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Worst-case linear objective value `inf_{u ∈ U} c ⬝ᵥ (z + V *ᵥ u)` of an affine decision rule
under maximization of `c ⬝ᵥ x(u)` over `U`. -/
@[expose] noncomputable def worstCaseLinearObjective (U : Set (p → ℝ)) (c : n → ℝ) (z : n → ℝ)
    (V : Matrix n p ℝ) : ℝ :=
  sInf ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U)

lemma worstCaseLinearObjective_def (U : Set (p → ℝ)) (c : n → ℝ) (z : n → ℝ)
    (V : Matrix n p ℝ) :
    worstCaseLinearObjective U c z V =
      sInf ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U) := rfl

/-- Over any nonempty uncertainty set `U`, a static policy (`V = 0`) achieves deterministic
objective value `c ⬝ᵥ z`. -/
theorem worstCaseLinearObjective_zero_matrix {U : Set (p → ℝ)} (hU : U.Nonempty)
    {c z : n → ℝ} :
    worstCaseLinearObjective U c z (0 : Matrix n p ℝ) = c ⬝ᵥ z := by
  simp only [worstCaseLinearObjective_def, affineDecisionRule_zero_matrix]
  rw [hU.image_const, csInf_singleton]

@[simp]
theorem worstCaseLinearObjective_singleton_zero (c z : n → ℝ) (V : Matrix n p ℝ) :
    worstCaseLinearObjective ({0} : Set (p → ℝ)) c z V = c ⬝ᵥ z := by
  rw [worstCaseLinearObjective_def, Set.image_singleton, affineDecisionRule_zero_perturbation,
    csInf_singleton]

/-- On any bounded uncertainty set `U ⊆ p → ℝ`, the affine objective values
`{c ⬝ᵥ affineDecisionRule z V u | u ∈ U}` are bounded below. -/
theorem bddBelow_image_dotProduct_affineDecisionRule {U : Set (p → ℝ)}
    (hU : Bornology.IsBounded U) (c z : n → ℝ) (V : Matrix n p ℝ) :
    BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : p → ℝ)] at hU
  obtain ⟨R, hR⟩ := hU
  refine ⟨c ⬝ᵥ z - ∑ k : p, |(Vᵀ *ᵥ c) k| * max R 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [dotProduct_affineDecisionRule]
  have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
  have hnorm : ‖u‖ ≤ max R 0 := huR.trans (le_max_left R 0)
  have hsum : -∑ k : p, |(Vᵀ *ᵥ c) k| * max R 0 ≤ (Vᵀ *ᵥ c) ⬝ᵥ u := by
    rw [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have huk : |u k| ≤ max R 0 := (norm_le_pi_norm u k).trans hnorm
    have habs : |(Vᵀ *ᵥ c) k * u k| ≤ |(Vᵀ *ᵥ c) k| * max R 0 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left huk (abs_nonneg _)
    linarith [neg_abs_le ((Vᵀ *ᵥ c) k * u k)]
  linarith

/-- Equivalence between lower-boundedness of `{c ⬝ᵥ affineDecisionRule z V u | u ∈ U}` and
lower-boundedness of `{(Vᵀ *ᵥ c) ⬝ᵥ u | u ∈ U}`. -/
theorem bddBelow_image_dotProduct_affineDecisionRule_iff {U : Set (p → ℝ)} (c z : n → ℝ)
    (V : Matrix n p ℝ) :
    BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U) ↔
      BddBelow ((fun u ↦ (Vᵀ *ᵥ c) ⬝ᵥ u) '' U) := by
  simp only [BddBelow, Set.Nonempty, mem_lowerBounds, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, dotProduct_affineDecisionRule]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨L - c ⬝ᵥ z, fun u hu ↦ by linarith [hL u hu]⟩,
    fun ⟨L, hL⟩ ↦ ⟨c ⬝ᵥ z + L, fun u hu ↦ by linarith [hL u hu]⟩⟩

/-- When `U` is nonempty and `(Vᵀ *ᵥ c) ⬝ᵥ ·` is bounded below on `U`, `worstCaseLinearObjective`
splits as `c ⬝ᵥ z + sInf ((fun u ↦ (Vᵀ *ᵥ c) ⬝ᵥ u) '' U)`. -/
theorem worstCaseLinearObjective_eq_add_sInf {U : Set (p → ℝ)} (hU : U.Nonempty) (c z : n → ℝ)
    (V : Matrix n p ℝ) (hbdd : BddBelow ((fun u ↦ (Vᵀ *ᵥ c) ⬝ᵥ u) '' U)) :
    worstCaseLinearObjective U c z V = c ⬝ᵥ z + sInf ((fun u ↦ (Vᵀ *ᵥ c) ⬝ᵥ u) '' U) := by
  have hbdd' := (bddBelow_image_dotProduct_affineDecisionRule_iff c z V).mpr hbdd
  refine le_antisymm ?_ ?_
  · have hle : sInf ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U) - c ⬝ᵥ z ≤
        sInf ((fun u ↦ (Vᵀ *ᵥ c) ⬝ᵥ u) '' U) := by
      refine le_csInf (hU.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu' : worstCaseLinearObjective U c z V ≤ c ⬝ᵥ affineDecisionRule z V u :=
        csInf_le hbdd' ⟨u, hu, rfl⟩
      rw [worstCaseLinearObjective_def, dotProduct_affineDecisionRule] at hu'
      linarith
    rw [worstCaseLinearObjective_def]
    linarith
  · rw [worstCaseLinearObjective_def]
    refine le_csInf (hU.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu' : sInf ((fun u ↦ (Vᵀ *ᵥ c) ⬝ᵥ u) '' U) ≤ (Vᵀ *ᵥ c) ⬝ᵥ u :=
      csInf_le hbdd ⟨u, hu, rfl⟩
    dsimp only
    rw [dotProduct_affineDecisionRule]
    linarith

/-- For `u ∈ U` and a bounded-below objective image, `worstCaseLinearObjective U c z V` is at most
the realized objective `c ⬝ᵥ affineDecisionRule z V u`. -/
theorem worstCaseLinearObjective_le_of_mem {U : Set (p → ℝ)} {c z : n → ℝ} {V : Matrix n p ℝ}
    {u : p → ℝ} (hbdd : BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U)) (hu : u ∈ U) :
    worstCaseLinearObjective U c z V ≤ c ⬝ᵥ affineDecisionRule z V u :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- Lower-bound criterion for `worstCaseLinearObjective` over a nonempty uncertainty set `U`. -/
theorem le_worstCaseLinearObjective {U : Set (p → ℝ)} {c z : n → ℝ} {V : Matrix n p ℝ} {t : ℝ}
    (hU : U.Nonempty) (ht : ∀ u ∈ U, t ≤ c ⬝ᵥ affineDecisionRule z V u) :
    t ≤ worstCaseLinearObjective U c z V :=
  le_csInf (hU.image _) (by rintro _ ⟨u, hu, rfl⟩; exact ht u hu)

/-- Epigraph characterization of `worstCaseLinearObjective` over a nonempty uncertainty set `U`
when the objective image is bounded below: `t ≤ worstCaseLinearObjective U c z V` if and only if
`IsAffineConstraintFeasible U (-c) (-t) 0 z V`. -/
theorem le_worstCaseLinearObjective_iff_isAffineConstraintFeasible {U : Set (p → ℝ)}
    (hU : U.Nonempty) {c z : n → ℝ} {V : Matrix n p ℝ} {t : ℝ}
    (hbdd : BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U)) :
    t ≤ worstCaseLinearObjective U c z V ↔ IsAffineConstraintFeasible U (-c) (-t) 0 z V := by
  rw [worstCaseLinearObjective_def, le_csInf_iff hbdd (hU.image _), isAffineConstraintFeasible_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    neg_dotProduct, zero_dotProduct, add_zero, neg_le_neg_iff]

/-- The bounded-below domain `{zv | BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u) '' U)}`
of `worstCaseLinearObjective U c` is convex. -/
theorem convex_bddBelow_worstCaseLinearObjective (U : Set (p → ℝ)) (c : n → ℝ) :
    Convex ℝ {zv : (n → ℝ) × Matrix n p ℝ |
      BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u) '' U)} := by
  intro x hx y hy a b ha hb _
  obtain ⟨L₁, hL₁⟩ := hx
  obtain ⟨L₂, hL₂⟩ := hy
  refine ⟨a * L₁ + b * L₂, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  have h1 : L₁ ≤ c ⬝ᵥ affineDecisionRule x.1 x.2 u := hL₁ ⟨u, hu, rfl⟩
  have h2 : L₂ ≤ c ⬝ᵥ affineDecisionRule y.1 y.2 u := hL₂ ⟨u, hu, rfl⟩
  have hid : c ⬝ᵥ affineDecisionRule (a • x + b • y).1 (a • x + b • y).2 u =
      a * (c ⬝ᵥ affineDecisionRule x.1 x.2 u) +
        b * (c ⬝ᵥ affineDecisionRule y.1 y.2 u) := by
    simp only [affineDecisionRule_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    ring
  rw [hid]
  nlinarith

/-- For nonempty `U`, `worstCaseLinearObjective U c` is concave on its bounded-below domain. -/
theorem concaveOn_worstCaseLinearObjective {U : Set (p → ℝ)} (hU : U.Nonempty) (c : n → ℝ) :
    ConcaveOn ℝ {zv : (n → ℝ) × Matrix n p ℝ |
        BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u) '' U)}
      (fun zv ↦ worstCaseLinearObjective U c zv.1 zv.2) := by
  refine concaveOn_iff_forall_pos.mpr ⟨convex_bddBelow_worstCaseLinearObjective U c, ?_⟩
  intro x hx y hy a b _ _ _
  refine le_csInf (hU.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  have hid : c ⬝ᵥ affineDecisionRule (a • x + b • y).1 (a • x + b • y).2 u =
      a * (c ⬝ᵥ affineDecisionRule x.1 x.2 u) +
        b * (c ⬝ᵥ affineDecisionRule y.1 y.2 u) := by
    simp only [affineDecisionRule_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    ring
  rw [hid]
  have hxle := worstCaseLinearObjective_le_of_mem hx hu
  have hyle := worstCaseLinearObjective_le_of_mem hy hu
  simp only [smul_eq_mul]
  nlinarith

/-- `worstCaseLinearObjective U c` is upper semicontinuous on its bounded-below domain. -/
theorem upperSemicontinuousOn_worstCaseLinearObjective (U : Set (p → ℝ)) (c : n → ℝ) :
    UpperSemicontinuousOn (fun zv : (n → ℝ) × Matrix n p ℝ ↦
        worstCaseLinearObjective U c zv.1 zv.2)
      {zv : (n → ℝ) × Matrix n p ℝ |
        BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u) '' U)} := by
  let S : Set ((n → ℝ) × Matrix n p ℝ) :=
    {zv | BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u) '' U)}
  let f : ↥U → ((n → ℝ) × Matrix n p ℝ) → ℝ :=
    fun u zv ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u.1
  have hbdd : ∀ zv ∈ S, BddBelow (Set.range fun u : ↥U ↦ f u zv) := by
    intro zv hzv
    obtain ⟨L, hL⟩ := hzv
    refine ⟨L, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hL ⟨u.1, u.2, rfl⟩
  have husc_u : ∀ u : ↥U, UpperSemicontinuousOn (f u) S := fun _ ↦
    (continuous_const.dotProduct (continuous_fst.add
      (continuous_snd.matrix_mulVec continuous_const))).upperSemicontinuous.upperSemicontinuousOn
      S
  have heq :
      (fun zv : (n → ℝ) × Matrix n p ℝ ↦ worstCaseLinearObjective U c zv.1 zv.2) =
        fun zv ↦ ⨅ u : ↥U, f u zv := by
    ext zv
    rw [worstCaseLinearObjective_def, iInf]
    congr 1
    ext r
    simp [f]
  rw [heq]
  exact upperSemicontinuousOn_ciInf hbdd husc_u

/-- When `U` is nonempty and bounded, `worstCaseLinearObjective U c` is globally concave on
`(n → ℝ) × Matrix n p ℝ`. -/
theorem concaveOn_univ_worstCaseLinearObjective {U : Set (p → ℝ)} (hU : U.Nonempty)
    (hbdd : Bornology.IsBounded U) (c : n → ℝ) :
    ConcaveOn ℝ Set.univ (fun zv : (n → ℝ) × Matrix n p ℝ ↦
      worstCaseLinearObjective U c zv.1 zv.2) := by
  have hS : {zv : (n → ℝ) × Matrix n p ℝ |
      BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u) '' U)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun zv ↦
      bddBelow_image_dotProduct_affineDecisionRule hbdd c zv.1 zv.2
  simpa [hS] using concaveOn_worstCaseLinearObjective hU c

/-- When `U` is bounded, `worstCaseLinearObjective U c` is globally upper semicontinuous on
`(n → ℝ) × Matrix n p ℝ`. -/
theorem upperSemicontinuous_worstCaseLinearObjective {U : Set (p → ℝ)}
    (hbdd : Bornology.IsBounded U) (c : n → ℝ) :
    UpperSemicontinuous (fun zv : (n → ℝ) × Matrix n p ℝ ↦
      worstCaseLinearObjective U c zv.1 zv.2) := by
  let f : ↥U → ((n → ℝ) × Matrix n p ℝ) → ℝ :=
    fun u zv ↦ c ⬝ᵥ affineDecisionRule zv.1 zv.2 u.1
  have hbdd' : ∀ zv : (n → ℝ) × Matrix n p ℝ, BddBelow (Set.range fun u : ↥U ↦ f u zv) := by
    intro zv
    obtain ⟨L, hL⟩ := bddBelow_image_dotProduct_affineDecisionRule hbdd c zv.1 zv.2
    refine ⟨L, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hL ⟨u.1, u.2, rfl⟩
  have husc_u : ∀ u : ↥U, UpperSemicontinuous (f u) := fun _ ↦
    (continuous_const.dotProduct
      (continuous_fst.add (continuous_snd.matrix_mulVec continuous_const))).upperSemicontinuous
  have heq :
      (fun zv : (n → ℝ) × Matrix n p ℝ ↦ worstCaseLinearObjective U c zv.1 zv.2) =
        fun zv ↦ ⨅ u : ↥U, f u zv := by
    ext zv
    rw [worstCaseLinearObjective_def, iInf]
    congr 1
    ext r
    simp [f]
  rw [heq]
  exact upperSemicontinuous_ciInf hbdd' husc_u

/-- Enlarging a nonempty uncertainty set from `U₁` to `U₂` (with bounded-below objective image on
`U₂`) cannot increase `worstCaseLinearObjective`. -/
theorem worstCaseLinearObjective_anti_set {U₁ U₂ : Set (p → ℝ)} {c z : n → ℝ} {V : Matrix n p ℝ}
    (hU₁ : U₁.Nonempty) (hsub : U₁ ⊆ U₂)
    (hbdd : BddBelow ((fun u ↦ c ⬝ᵥ affineDecisionRule z V u) '' U₂)) :
    worstCaseLinearObjective U₂ c z V ≤ worstCaseLinearObjective U₁ c z V :=
  csInf_le_csInf hbdd (hU₁.image _) (Set.image_mono hsub)

end WorstCaseLinearObjective

/-! ### Canonical uncertainty sets -/

section BoxUncertaintySets

variable {p : Type*}

/-- Coordinatewise box uncertainty set `{u : p → ℝ | ∀ k, L k ≤ u k ∧ u k ≤ U k}`. -/
@[expose] def boxUncertaintySet (L U : p → ℝ) : Set (p → ℝ) :=
  {u | ∀ k, L k ≤ u k ∧ u k ≤ U k}

lemma boxUncertaintySet_def (L U : p → ℝ) :
    boxUncertaintySet L U = {u | ∀ k, L k ≤ u k ∧ u k ≤ U k} := rfl

@[grind =]
lemma mem_boxUncertaintySet_iff {L U u : p → ℝ} :
    u ∈ boxUncertaintySet L U ↔ ∀ k, L k ≤ u k ∧ u k ≤ U k := Iff.rfl

/-- Semi-bounded upper-box uncertainty set `{u : p → ℝ | ∀ k, u k ≤ U k}`. -/
@[expose] def upperBoxUncertaintySet (U : p → ℝ) : Set (p → ℝ) :=
  {u | ∀ k, u k ≤ U k}

lemma upperBoxUncertaintySet_def (U : p → ℝ) :
    upperBoxUncertaintySet U = {u | ∀ k, u k ≤ U k} := rfl

@[grind =]
lemma mem_upperBoxUncertaintySet_iff {U u : p → ℝ} :
    u ∈ upperBoxUncertaintySet U ↔ ∀ k, u k ≤ U k := Iff.rfl

/-- Semi-bounded lower-box uncertainty set `{u : p → ℝ | ∀ k, L k ≤ u k}`. -/
@[expose] def lowerBoxUncertaintySet (L : p → ℝ) : Set (p → ℝ) :=
  {u | ∀ k, L k ≤ u k}

lemma lowerBoxUncertaintySet_def (L : p → ℝ) :
    lowerBoxUncertaintySet L = {u | ∀ k, L k ≤ u k} := rfl

@[grind =]
lemma mem_lowerBoxUncertaintySet_iff {L u : p → ℝ} :
    u ∈ lowerBoxUncertaintySet L ↔ ∀ k, L k ≤ u k := Iff.rfl

/-- Decomposition of `boxUncertaintySet L U` as the intersection
`lowerBoxUncertaintySet L ∩ upperBoxUncertaintySet U`. -/
theorem boxUncertaintySet_eq_lower_inter_upper (L U : p → ℝ) :
    boxUncertaintySet L U = lowerBoxUncertaintySet L ∩ upperBoxUncertaintySet U := by
  ext u
  simp [mem_boxUncertaintySet_iff, mem_lowerBoxUncertaintySet_iff, mem_upperBoxUncertaintySet_iff,
    forall_and]

/-- `boxUncertaintySet L U` is nonempty if and only if `L k ≤ U k` for every coordinate `k`. -/
theorem boxUncertaintySet_nonempty_iff {L U : p → ℝ} :
    (boxUncertaintySet L U).Nonempty ↔ ∀ k, L k ≤ U k :=
  ⟨fun ⟨_, hu⟩ k ↦ (hu k).1.trans (hu k).2, fun h ↦ ⟨L, fun k ↦ ⟨le_rfl, h k⟩⟩⟩

/-- `lowerBoxUncertaintySet L` is convex. -/
theorem convex_lowerBoxUncertaintySet (L : p → ℝ) : Convex ℝ (lowerBoxUncertaintySet L) := by
  intro x hx y hy a b ha hb hab k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a * L k ≤ a * x k := mul_le_mul_of_nonneg_left (hx k) ha
  have h2 : b * L k ≤ b * y k := mul_le_mul_of_nonneg_left (hy k) hb
  linarith [show a * L k + b * L k = L k by linear_combination L k * hab]

/-- `upperBoxUncertaintySet U` is convex. -/
theorem convex_upperBoxUncertaintySet (U : p → ℝ) : Convex ℝ (upperBoxUncertaintySet U) := by
  intro x hx y hy a b ha hb hab k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a * x k ≤ a * U k := mul_le_mul_of_nonneg_left (hx k) ha
  have h2 : b * y k ≤ b * U k := mul_le_mul_of_nonneg_left (hy k) hb
  linarith [show a * U k + b * U k = U k by linear_combination U k * hab]

/-- `boxUncertaintySet L U` is convex. -/
theorem convex_boxUncertaintySet (L U : p → ℝ) : Convex ℝ (boxUncertaintySet L U) := by
  rw [boxUncertaintySet_eq_lower_inter_upper]
  exact (convex_lowerBoxUncertaintySet L).inter (convex_upperBoxUncertaintySet U)

/-- `lowerBoxUncertaintySet L` is closed in the product topology on `p → ℝ`. -/
theorem isClosed_lowerBoxUncertaintySet (L : p → ℝ) : IsClosed (lowerBoxUncertaintySet L) := by
  have hEq : lowerBoxUncertaintySet L = ⋂ k : p, {u : p → ℝ | L k ≤ u k} := by
    ext u; simp [mem_lowerBoxUncertaintySet_iff]
  rw [hEq]
  exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)

/-- `upperBoxUncertaintySet U` is closed in the product topology on `p → ℝ`. -/
theorem isClosed_upperBoxUncertaintySet (U : p → ℝ) : IsClosed (upperBoxUncertaintySet U) := by
  have hEq : upperBoxUncertaintySet U = ⋂ k : p, {u : p → ℝ | u k ≤ U k} := by
    ext u; simp [mem_upperBoxUncertaintySet_iff]
  rw [hEq]
  exact isClosed_iInter fun k ↦ isClosed_le (continuous_apply k) continuous_const

/-- `boxUncertaintySet L U` is closed in the product topology on `p → ℝ`. -/
theorem isClosed_boxUncertaintySet (L U : p → ℝ) : IsClosed (boxUncertaintySet L U) := by
  rw [boxUncertaintySet_eq_lower_inter_upper]
  exact (isClosed_lowerBoxUncertaintySet L).inter (isClosed_upperBoxUncertaintySet U)

/-- `boxUncertaintySet L U` is compact in the product topology on `p → ℝ`. -/
theorem isCompact_boxUncertaintySet (L U : p → ℝ) : IsCompact (boxUncertaintySet L U) := by
  have hEq : boxUncertaintySet L U = Set.univ.pi fun k : p ↦ Set.Icc (L k) (U k) := by
    ext u; simp [mem_boxUncertaintySet_iff, Pi.le_def, forall_and]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `boxUncertaintySet L L` collapses to the singleton `{L}`. -/
theorem boxUncertaintySet_self (L : p → ℝ) : boxUncertaintySet L L = {L} := by
  ext u
  simp only [mem_boxUncertaintySet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ funext fun k ↦ le_antisymm (h k).2 (h k).1, fun h k ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- `upperBoxUncertaintySet U` is always nonempty (witnessed by `U`). -/
theorem upperBoxUncertaintySet_nonempty (U : p → ℝ) : (upperBoxUncertaintySet U).Nonempty :=
  ⟨U, fun _ ↦ le_rfl⟩

/-- `lowerBoxUncertaintySet L` is always nonempty (witnessed by `L`). -/
theorem lowerBoxUncertaintySet_nonempty (L : p → ℝ) : (lowerBoxUncertaintySet L).Nonempty :=
  ⟨L, fun _ ↦ le_rfl⟩

/-- `boxUncertaintySet L U` is bounded in `p → ℝ`. -/
theorem isBounded_boxUncertaintySet (L U : p → ℝ) :
    Bornology.IsBounded (boxUncertaintySet L U) := by
  have heq : boxUncertaintySet L U = Set.univ.pi fun k ↦ Set.Icc (L k) (U k) := by
    ext u
    simp [boxUncertaintySet, Pi.le_def, forall_and]
  rw [heq]
  exact Bornology.IsBounded.pi fun k ↦ Metric.isBounded_Icc (L k) (U k)

variable [Nonempty p] in
/-- For nonempty `p`, `upperBoxUncertaintySet U` is unbounded. -/
theorem not_isBounded_upperBoxUncertaintySet (U : p → ℝ) :
    ¬ Bornology.IsBounded (upperBoxUncertaintySet U) := by
  have heq : upperBoxUncertaintySet U = Set.univ.pi fun k ↦ Set.Iic (U k) := by
    ext u
    simp [upperBoxUncertaintySet, Pi.le_def]
  rw [heq, Bornology.isBounded_pi]
  rintro (⟨i, hi⟩ | h)
  · exact Set.nonempty_Iic.ne_empty hi
  · obtain ⟨k₀⟩ := ‹Nonempty p›
    exact not_bddBelow_Iic (U k₀) (h k₀).bddBelow

variable [Nonempty p] in
/-- For nonempty `p`, `lowerBoxUncertaintySet L` is unbounded. -/
theorem not_isBounded_lowerBoxUncertaintySet (L : p → ℝ) :
    ¬ Bornology.IsBounded (lowerBoxUncertaintySet L) := by
  have heq : lowerBoxUncertaintySet L = Set.univ.pi fun k ↦ Set.Ici (L k) := by
    ext u
    simp [lowerBoxUncertaintySet, Pi.le_def]
  rw [heq, Bornology.isBounded_pi]
  rintro (⟨i, hi⟩ | h)
  · exact Set.nonempty_Ici.ne_empty hi
  · obtain ⟨k₀⟩ := ‹Nonempty p›
    exact not_bddAbove_Ici (L k₀) (h k₀).bddAbove

end BoxUncertaintySets

section L2BallUncertaintySet

variable {p : Type*} [Fintype p]

/-- Euclidean `ℓ_2`-ball uncertainty set `{u : p → ℝ | ‖WithLp.toLp 2 u‖ ≤ ρ}` of radius `ρ`. -/
@[expose] def l2BallUncertaintySet (ρ : ℝ) : Set (p → ℝ) :=
  {u | ‖WithLp.toLp 2 u‖ ≤ ρ}

lemma l2BallUncertaintySet_def (ρ : ℝ) :
    l2BallUncertaintySet (p := p) ρ = {u | ‖WithLp.toLp 2 u‖ ≤ ρ} := rfl

@[simp, grind =]
lemma mem_l2BallUncertaintySet_iff {ρ : ℝ} {u : p → ℝ} :
    u ∈ l2BallUncertaintySet ρ ↔ ‖WithLp.toLp 2 u‖ ≤ ρ := Iff.rfl

private lemma l2BallUncertaintySet_eq_image_closedBall (ρ : ℝ) :
    l2BallUncertaintySet (p := p) ρ =
      WithLp.ofLp '' Metric.closedBall (0 : PiLp 2 fun _ : p ↦ ℝ) ρ := by
  ext u
  simp only [mem_l2BallUncertaintySet_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun hu ↦ ⟨WithLp.toLp 2 u, hu, rfl⟩, fun ⟨_, hx, hxu⟩ ↦ hxu ▸ hx⟩

/-- For `ρ < 0`, `l2BallUncertaintySet ρ` is empty. -/
theorem l2BallUncertaintySet_eq_empty_of_neg {ρ : ℝ} (hρ : ρ < 0) :
    l2BallUncertaintySet (p := p) ρ = ∅ := by
  ext u
  simp only [mem_l2BallUncertaintySet_iff, Set.mem_empty_iff_false, iff_false]
  intro hu
  linarith [norm_nonneg (WithLp.toLp 2 u)]

/-- `l2BallUncertaintySet ρ` is nonempty if and only if `0 ≤ ρ`. -/
theorem l2BallUncertaintySet_nonempty_iff {ρ : ℝ} :
    (l2BallUncertaintySet (p := p) ρ).Nonempty ↔ 0 ≤ ρ :=
  ⟨fun ⟨u, hu⟩ ↦ (norm_nonneg (WithLp.toLp 2 u)).trans hu,
    fun hρ ↦ ⟨0, by simp [hρ]⟩⟩

/-- At radius `ρ = 0`, `l2BallUncertaintySet 0` is the singleton `{0}`. -/
theorem l2BallUncertaintySet_zero : l2BallUncertaintySet (p := p) 0 = {0} := by
  ext u
  simp only [mem_l2BallUncertaintySet_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : WithLp.toLp 2 u = 0 := norm_le_zero_iff.mp hu
  exact congrArg WithLp.ofLp h0

/-- `l2BallUncertaintySet ρ` is monotone in the radius `ρ`. -/
theorem l2BallUncertaintySet_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    l2BallUncertaintySet (p := p) ρ₁ ⊆ l2BallUncertaintySet ρ₂ :=
  fun _ hu ↦ hu.trans h

/-- `l2BallUncertaintySet ρ` is convex. -/
theorem convex_l2BallUncertaintySet (ρ : ℝ) : Convex ℝ (l2BallUncertaintySet (p := p) ρ) := by
  rw [l2BallUncertaintySet_eq_image_closedBall]
  exact (convex_closedBall (0 : PiLp 2 fun _ : p ↦ ℝ) ρ).linear_image
    (WithLp.linearEquiv 2 ℝ (p → ℝ)).toLinearMap

/-- `l2BallUncertaintySet ρ` is compact. -/
theorem isCompact_l2BallUncertaintySet (ρ : ℝ) : IsCompact (l2BallUncertaintySet (p := p) ρ) := by
  rw [l2BallUncertaintySet_eq_image_closedBall]
  exact (isCompact_closedBall (0 : PiLp 2 fun _ : p ↦ ℝ) ρ).image
    (PiLp.continuous_ofLp 2 fun _ : p ↦ ℝ)

/-- `l2BallUncertaintySet ρ` is closed. -/
theorem isClosed_l2BallUncertaintySet (ρ : ℝ) : IsClosed (l2BallUncertaintySet (p := p) ρ) :=
  (isCompact_l2BallUncertaintySet ρ).isClosed

/-- `l2BallUncertaintySet ρ` is bounded. -/
theorem isBounded_l2BallUncertaintySet (ρ : ℝ) :
    Bornology.IsBounded (l2BallUncertaintySet (p := p) ρ) :=
  (isCompact_l2BallUncertaintySet ρ).isBounded

end L2BallUncertaintySet

section EllipsoidUncertaintySet

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- Ellipsoidal uncertainty set `{u : p → ℝ | ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (u - μ))‖ ≤ ρ}`
centered at `μ : p → ℝ` with shape matrix `S : Matrix p p ℝ` and radius `ρ : ℝ`. -/
@[expose] noncomputable def ellipsoidUncertaintySet (μ : p → ℝ) (S : Matrix p p ℝ) (ρ : ℝ) :
    Set (p → ℝ) :=
  {u | ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (u - μ))‖ ≤ ρ}

lemma ellipsoidUncertaintySet_def (μ : p → ℝ) (S : Matrix p p ℝ) (ρ : ℝ) :
    ellipsoidUncertaintySet μ S ρ =
      {u | ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (u - μ))‖ ≤ ρ} := rfl

@[simp, grind =]
lemma mem_ellipsoidUncertaintySet_iff {μ : p → ℝ} {S : Matrix p p ℝ} {ρ : ℝ} {u : p → ℝ} :
    u ∈ ellipsoidUncertaintySet μ S ρ ↔
      ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (u - μ))‖ ≤ ρ := Iff.rfl

/-- For `ρ < 0`, `ellipsoidUncertaintySet μ S ρ` is empty. -/
theorem ellipsoidUncertaintySet_eq_empty_of_neg {μ : p → ℝ} {S : Matrix p p ℝ} {ρ : ℝ}
    (hρ : ρ < 0) : ellipsoidUncertaintySet μ S ρ = ∅ := by
  ext u
  simp only [mem_ellipsoidUncertaintySet_iff, Set.mem_empty_iff_false, iff_false]
  intro hu
  linarith [norm_nonneg (WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (u - μ)))]

/-- The center `μ` belongs to `ellipsoidUncertaintySet μ S ρ` if and only if `0 ≤ ρ`. -/
theorem self_mem_ellipsoidUncertaintySet_iff {μ : p → ℝ} {S : Matrix p p ℝ} {ρ : ℝ} :
    μ ∈ ellipsoidUncertaintySet μ S ρ ↔ 0 ≤ ρ := by
  simp

@[simp]
theorem ellipsoidUncertaintySet_zero_one (ρ : ℝ) :
    ellipsoidUncertaintySet (0 : p → ℝ) (1 : Matrix p p ℝ) ρ = l2BallUncertaintySet ρ := by
  ext u
  simp [CFC.sqrt_one]

/-- The matrix square root `CFC.sqrt S` of a positive-definite real matrix `S` is a unit. -/
theorem isUnit_cfc_sqrt_of_posDef {S : Matrix p p ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (CFC.sqrt S * CFC.sqrt S).det = S.det :=
    congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
  rw [Matrix.det_mul] at hdet
  have hu : (CFC.sqrt S).det * (CFC.sqrt S).det ≠ 0 :=
    hdet.symm ▸ isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hu).1

/-- For positive-definite `S`, `u ∈ ellipsoidUncertaintySet μ S ρ` if and only if
`u = μ + CFC.sqrt S *ᵥ ξ` for some `ξ ∈ l2BallUncertaintySet ρ`. -/
theorem mem_ellipsoidUncertaintySet_iff_exists_l2Ball {μ : p → ℝ} {S : Matrix p p ℝ}
    (hS : S.PosDef) {ρ : ℝ} {u : p → ℝ} :
    u ∈ ellipsoidUncertaintySet μ S ρ ↔
      ∃ ξ ∈ l2BallUncertaintySet ρ, u = μ + CFC.sqrt S *ᵥ ξ := by
  have hdet : IsUnit (CFC.sqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt S)).mp (isUnit_cfc_sqrt_of_posDef hS)
  constructor
  · intro hu
    refine ⟨(CFC.sqrt S)⁻¹ *ᵥ (u - μ), hu, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, add_sub_cancel]
  · rintro ⟨ξ, hξ, rfl⟩
    rw [mem_ellipsoidUncertaintySet_iff, add_sub_cancel_left, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    exact hξ

private noncomputable def ellipsoidAffineMap (μ : p → ℝ) (S : Matrix p p ℝ) :
    (p → ℝ) →ᵃ[ℝ] (p → ℝ) where
  toFun := fun ξ ↦ μ + CFC.sqrt S *ᵥ ξ
  linear := Matrix.mulVecLin (CFC.sqrt S)
  map_vadd' := fun q v ↦ by
    simp only [vadd_eq_add, Matrix.mulVecLin_apply, Matrix.mulVec_add]
    abel

private lemma ellipsoidUncertaintySet_eq_image_l2Ball {μ : p → ℝ} {S : Matrix p p ℝ}
    (hS : S.PosDef) (ρ : ℝ) :
    ellipsoidUncertaintySet μ S ρ = ellipsoidAffineMap μ S '' l2BallUncertaintySet ρ := by
  ext u
  simp only [mem_ellipsoidUncertaintySet_iff_exists_l2Ball hS, Set.mem_image, ellipsoidAffineMap,
    AffineMap.coe_mk]
  exact ⟨fun ⟨ξ, hξ, hu⟩ ↦ ⟨ξ, hξ, hu.symm⟩, fun ⟨ξ, hξ, hu⟩ ↦ ⟨ξ, hξ, hu.symm⟩⟩

/-- For positive-definite `S` and radius `ρ = 0`, `ellipsoidUncertaintySet μ S 0` collapses to
the singleton `{μ}`. -/
theorem ellipsoidUncertaintySet_zero_radius (μ : p → ℝ) {S : Matrix p p ℝ} (hS : S.PosDef) :
    ellipsoidUncertaintySet μ S 0 = {μ} := by
  ext u
  rw [mem_ellipsoidUncertaintySet_iff_exists_l2Ball hS, l2BallUncertaintySet_zero]
  simp

/-- `ellipsoidUncertaintySet μ S ρ` is nonempty if and only if `0 ≤ ρ`. -/
theorem ellipsoidUncertaintySet_nonempty_iff {μ : p → ℝ} {S : Matrix p p ℝ} {ρ : ℝ} :
    (ellipsoidUncertaintySet μ S ρ).Nonempty ↔ 0 ≤ ρ :=
  ⟨fun ⟨_, hu⟩ ↦ (norm_nonneg _).trans hu,
    fun hρ ↦ ⟨μ, self_mem_ellipsoidUncertaintySet_iff.mpr hρ⟩⟩

/-- For positive-definite `S`, `ellipsoidUncertaintySet μ S ρ` is convex. -/
theorem convex_ellipsoidUncertaintySet (μ : p → ℝ) {S : Matrix p p ℝ} (hS : S.PosDef) (ρ : ℝ) :
    Convex ℝ (ellipsoidUncertaintySet μ S ρ) := by
  rw [ellipsoidUncertaintySet_eq_image_l2Ball hS]
  exact (convex_l2BallUncertaintySet ρ).affine_image (ellipsoidAffineMap μ S)

/-- `ellipsoidUncertaintySet μ S ρ` is closed. -/
theorem isClosed_ellipsoidUncertaintySet (μ : p → ℝ) (S : Matrix p p ℝ) (ρ : ℝ) :
    IsClosed (ellipsoidUncertaintySet μ S ρ) := by
  have hcont : Continuous (fun u : p → ℝ ↦
      ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (u - μ))‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_const.matrix_mulVec (continuous_id.sub continuous_const)))
  exact isClosed_le hcont continuous_const

/-- For positive-definite `S`, `ellipsoidUncertaintySet μ S ρ` is compact. -/
theorem isCompact_ellipsoidUncertaintySet (μ : p → ℝ) {S : Matrix p p ℝ} (hS : S.PosDef)
    (ρ : ℝ) :
    IsCompact (ellipsoidUncertaintySet μ S ρ) := by
  rw [ellipsoidUncertaintySet_eq_image_l2Ball hS]
  have hcont : Continuous (ellipsoidAffineMap μ S) := by
    change Continuous (fun ξ : p → ℝ ↦ μ + CFC.sqrt S *ᵥ ξ)
    exact continuous_const.add (Matrix.mulVecLin (CFC.sqrt S)).continuous_of_finiteDimensional
  exact (isCompact_l2BallUncertaintySet ρ).image hcont

/-- For positive-definite `S`, `ellipsoidUncertaintySet μ S ρ` is bounded. -/
theorem isBounded_ellipsoidUncertaintySet (μ : p → ℝ) {S : Matrix p p ℝ} (hS : S.PosDef)
    (ρ : ℝ) :
    Bornology.IsBounded (ellipsoidUncertaintySet μ S ρ) :=
  (isCompact_ellipsoidUncertaintySet μ hS ρ).isBounded

end EllipsoidUncertaintySet

section BallBoxUncertaintySet

variable {p : Type*} [Fintype p]

/-- Ball-box uncertainty set `{u : p → ℝ | ‖WithLp.toLp 2 u‖ ≤ ρ ∧ ‖WithLp.toLp ⊤ u‖ ≤ 1}`
combining an Euclidean `ℓ_2` ball of radius `ρ` with the unit `ℓ_∞` hypercube `[-1, 1]^p`. -/
@[expose] def ballBoxUncertaintySet (ρ : ℝ) : Set (p → ℝ) :=
  {u | ‖WithLp.toLp 2 u‖ ≤ ρ ∧ ‖WithLp.toLp ⊤ u‖ ≤ 1}

lemma ballBoxUncertaintySet_def (ρ : ℝ) :
    ballBoxUncertaintySet (p := p) ρ =
      {u | ‖WithLp.toLp 2 u‖ ≤ ρ ∧ ‖WithLp.toLp ⊤ u‖ ≤ 1} := rfl

@[simp, grind =]
lemma mem_ballBoxUncertaintySet_iff {ρ : ℝ} {u : p → ℝ} :
    u ∈ ballBoxUncertaintySet ρ ↔ ‖WithLp.toLp 2 u‖ ≤ ρ ∧ ‖WithLp.toLp ⊤ u‖ ≤ 1 := Iff.rfl

/-- Decomposition of `ballBoxUncertaintySet ρ` as the intersection of `l2BallUncertaintySet ρ`
and `boxUncertaintySet (fun _ ↦ -1) (fun _ ↦ 1)`. -/
theorem ballBoxUncertaintySet_eq_inter (ρ : ℝ) :
    ballBoxUncertaintySet (p := p) ρ =
      l2BallUncertaintySet ρ ∩ boxUncertaintySet (fun _ ↦ -1) (fun _ ↦ 1) := by
  ext u
  simp only [mem_ballBoxUncertaintySet_iff, Set.mem_inter_iff, mem_l2BallUncertaintySet_iff,
    mem_boxUncertaintySet_iff, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, abs_le]

/-- When `ρ ≤ 1`, the `ℓ_∞` bound is redundant and `ballBoxUncertaintySet ρ` equals
`l2BallUncertaintySet ρ`. -/
theorem ballBoxUncertaintySet_eq_l2BallUncertaintySet {ρ : ℝ} (hρ : ρ ≤ 1) :
    ballBoxUncertaintySet (p := p) ρ = l2BallUncertaintySet ρ := by
  ext u
  simp only [mem_ballBoxUncertaintySet_iff, mem_l2BallUncertaintySet_iff, and_iff_left_iff_imp]
  intro hu
  have hle : ‖u‖ ≤ ‖WithLp.toLp 2 u‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun k ↦ PiLp.norm_apply_le (WithLp.toLp 2 u) k
  rw [PiLp.norm_toLp]
  exact hle.trans (hu.trans hρ)

/-- When `Real.sqrt (Fintype.card p) ≤ ρ`, the `ℓ_2` bound is redundant and
`ballBoxUncertaintySet ρ` equals the unit hypercube `boxUncertaintySet (fun _ ↦ -1) (fun _ ↦ 1)`. -/
theorem ballBoxUncertaintySet_eq_boxUncertaintySet {ρ : ℝ}
    (hρ : Real.sqrt (Fintype.card p) ≤ ρ) :
    ballBoxUncertaintySet (p := p) ρ = boxUncertaintySet (fun _ ↦ -1) (fun _ ↦ 1) := by
  rw [ballBoxUncertaintySet_eq_inter, Set.inter_eq_right]
  intro u hu
  rw [mem_l2BallUncertaintySet_iff]
  have hsup : ‖u‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    rw [Real.norm_eq_abs, abs_le]
    exact hu k
  have hl2 : ‖WithLp.toLp 2 u‖ ≤ Real.sqrt (Fintype.card p) * ‖u‖ := by
    calc ‖WithLp.toLp 2 u‖
        = Real.sqrt (∑ k : p, ‖u k‖ ^ 2) := PiLp.norm_eq_of_L2 _
      _ ≤ Real.sqrt (∑ _k : p, ‖u‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u k) 2)
      _ = Real.sqrt (Fintype.card p : ℝ) * ‖u‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq (norm_nonneg u)]
  calc ‖WithLp.toLp 2 u‖
      ≤ Real.sqrt (Fintype.card p) * ‖u‖ := hl2
    _ ≤ Real.sqrt (Fintype.card p) * 1 :=
        mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card p) := mul_one _
    _ ≤ ρ := hρ

/-- For `ρ < 0`, `ballBoxUncertaintySet ρ` is empty. -/
theorem ballBoxUncertaintySet_eq_empty_of_neg {ρ : ℝ} (hρ : ρ < 0) :
    ballBoxUncertaintySet (p := p) ρ = ∅ := by
  rw [ballBoxUncertaintySet_eq_inter, l2BallUncertaintySet_eq_empty_of_neg hρ, Set.empty_inter]

/-- At radius `ρ = 0`, `ballBoxUncertaintySet 0` collapses to `{0}`. -/
theorem ballBoxUncertaintySet_zero : ballBoxUncertaintySet (p := p) 0 = {0} := by
  rw [ballBoxUncertaintySet_eq_l2BallUncertaintySet (by norm_num), l2BallUncertaintySet_zero]

/-- `ballBoxUncertaintySet ρ` is nonempty if and only if `0 ≤ ρ`. -/
theorem ballBoxUncertaintySet_nonempty_iff {ρ : ℝ} :
    (ballBoxUncertaintySet (p := p) ρ).Nonempty ↔ 0 ≤ ρ :=
  ⟨fun ⟨u, hu⟩ ↦ (norm_nonneg (WithLp.toLp 2 u)).trans hu.1,
    fun hρ ↦ ⟨0, by simp [hρ]⟩⟩

/-- `ballBoxUncertaintySet ρ` is convex. -/
theorem convex_ballBoxUncertaintySet (ρ : ℝ) : Convex ℝ (ballBoxUncertaintySet (p := p) ρ) := by
  rw [ballBoxUncertaintySet_eq_inter]
  exact (convex_l2BallUncertaintySet ρ).inter (convex_boxUncertaintySet _ _)

/-- `ballBoxUncertaintySet ρ` is compact. -/
theorem isCompact_ballBoxUncertaintySet (ρ : ℝ) :
    IsCompact (ballBoxUncertaintySet (p := p) ρ) := by
  rw [ballBoxUncertaintySet_eq_inter]
  exact (isCompact_l2BallUncertaintySet ρ).inter_right (isClosed_boxUncertaintySet _ _)

/-- `ballBoxUncertaintySet ρ` is closed. -/
theorem isClosed_ballBoxUncertaintySet (ρ : ℝ) : IsClosed (ballBoxUncertaintySet (p := p) ρ) :=
  (isCompact_ballBoxUncertaintySet ρ).isClosed

/-- `ballBoxUncertaintySet ρ` is bounded. -/
theorem isBounded_ballBoxUncertaintySet (ρ : ℝ) :
    Bornology.IsBounded (ballBoxUncertaintySet (p := p) ρ) :=
  (isCompact_ballBoxUncertaintySet ρ).isBounded

end BallBoxUncertaintySet

section SymmetricBudgetUncertaintySet

variable {p : Type*} [Fintype p]

/-- Symmetric budgeted uncertainty set
`{u : p → ℝ | ‖WithLp.toLp ⊤ u‖ ≤ ρ ∧ ‖WithLp.toLp 1 u‖ ≤ Γ}` cut out by an `ℓ_∞` box radius `ρ`
and an `ℓ_1` budget `Γ`. -/
@[expose] def symmetricBudgetUncertaintySet (ρ Γ : ℝ) : Set (p → ℝ) :=
  {u | ‖WithLp.toLp ⊤ u‖ ≤ ρ ∧ ‖WithLp.toLp 1 u‖ ≤ Γ}

lemma symmetricBudgetUncertaintySet_def (ρ Γ : ℝ) :
    symmetricBudgetUncertaintySet (p := p) ρ Γ =
      {u | ‖WithLp.toLp ⊤ u‖ ≤ ρ ∧ ‖WithLp.toLp 1 u‖ ≤ Γ} := rfl

@[simp, grind =]
lemma mem_symmetricBudgetUncertaintySet_iff {ρ Γ : ℝ} {u : p → ℝ} :
    u ∈ symmetricBudgetUncertaintySet ρ Γ ↔
      ‖WithLp.toLp ⊤ u‖ ≤ ρ ∧ ‖WithLp.toLp 1 u‖ ≤ Γ := Iff.rfl

/-- If `ρ < 0` or `Γ < 0`, `symmetricBudgetUncertaintySet ρ Γ` is empty. -/
theorem symmetricBudgetUncertaintySet_eq_empty_of_neg {ρ Γ : ℝ} (h : ρ < 0 ∨ Γ < 0) :
    symmetricBudgetUncertaintySet (p := p) ρ Γ = ∅ := by
  ext u
  simp only [mem_symmetricBudgetUncertaintySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro htop h1
  rcases h with hρ | hΓ
  · linarith [norm_nonneg (WithLp.toLp ⊤ u)]
  · linarith [norm_nonneg (WithLp.toLp 1 u)]

/-- `symmetricBudgetUncertaintySet ρ Γ` is nonempty if and only if `0 ≤ ρ ∧ 0 ≤ Γ`. -/
theorem symmetricBudgetUncertaintySet_nonempty_iff {ρ Γ : ℝ} :
    (symmetricBudgetUncertaintySet (p := p) ρ Γ).Nonempty ↔ 0 ≤ ρ ∧ 0 ≤ Γ :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨(norm_nonneg (WithLp.toLp ⊤ u)).trans hu.1,
      (norm_nonneg (WithLp.toLp 1 u)).trans hu.2⟩,
    fun ⟨hρ, hΓ⟩ ↦ ⟨0, by simp [hρ, hΓ]⟩⟩

/-- When `ρ = 0` and `0 ≤ Γ`, `symmetricBudgetUncertaintySet 0 Γ` collapses to `{0}`. -/
theorem symmetricBudgetUncertaintySet_zero_left {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    symmetricBudgetUncertaintySet (p := p) 0 Γ = {0} := by
  ext u
  simp only [mem_symmetricBudgetUncertaintySet_iff, PiLp.norm_toLp, Set.mem_singleton_iff]
  refine ⟨fun ⟨htop, _⟩ ↦ norm_le_zero_iff.mp htop, fun hu ↦ ?_⟩
  subst hu
  simp [hΓ]

/-- When `0 ≤ ρ` and `Γ = 0`, `symmetricBudgetUncertaintySet ρ 0` collapses to `{0}`. -/
theorem symmetricBudgetUncertaintySet_zero_right {ρ : ℝ} (hρ : 0 ≤ ρ) :
    symmetricBudgetUncertaintySet (p := p) ρ 0 = {0} := by
  ext u
  simp only [mem_symmetricBudgetUncertaintySet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h1⟩ ↦ ?_, fun hu ↦ ?_⟩
  · exact congrArg WithLp.ofLp (norm_le_zero_iff.mp h1)
  · subst hu
    simp [hρ]

/-- When `0 ≤ ρ` and `(Fintype.card p : ℝ) * ρ ≤ Γ`, the `ℓ_1` budget is redundant and
`symmetricBudgetUncertaintySet ρ Γ` equals `boxUncertaintySet (fun _ ↦ -ρ) (fun _ ↦ ρ)`. -/
theorem symmetricBudgetUncertaintySet_eq_boxUncertaintySet {ρ Γ : ℝ} (hρ : 0 ≤ ρ)
    (hΓ : (Fintype.card p : ℝ) * ρ ≤ Γ) :
    symmetricBudgetUncertaintySet (p := p) ρ Γ =
      boxUncertaintySet (fun _ ↦ -ρ) (fun _ ↦ ρ) := by
  ext u
  simp only [mem_symmetricBudgetUncertaintySet_iff, mem_boxUncertaintySet_iff, PiLp.norm_toLp,
    pi_norm_le_iff_of_nonneg hρ, Real.norm_eq_abs, abs_le, PiLp.norm_eq_of_L1,
    and_iff_left_iff_imp]
  intro hbox
  calc ∑ k : p, |u k|
      ≤ ∑ _k : p, ρ := Finset.sum_le_sum fun k _ ↦ abs_le.mpr (hbox k)
    _ = (Fintype.card p : ℝ) * ρ := by simp
    _ ≤ Γ := hΓ

/-- `symmetricBudgetUncertaintySet ρ Γ` is convex. -/
theorem convex_symmetricBudgetUncertaintySet (ρ Γ : ℝ) :
    Convex ℝ (symmetricBudgetUncertaintySet (p := p) ρ Γ) := by
  have hEq : symmetricBudgetUncertaintySet (p := p) ρ Γ =
      ((WithLp.linearEquiv ⊤ ℝ (p → ℝ)).symm.toLinearMap ⁻¹'
        Metric.closedBall (0 : PiLp ⊤ fun _ : p ↦ ℝ) ρ) ∩
      ((WithLp.linearEquiv 1 ℝ (p → ℝ)).symm.toLinearMap ⁻¹'
        Metric.closedBall (0 : PiLp 1 fun _ : p ↦ ℝ) Γ) := by
    ext u
    simp [mem_symmetricBudgetUncertaintySet_iff, Metric.mem_closedBall, dist_zero_right]
  rw [hEq]
  exact ((convex_closedBall _ ρ).linear_preimage _).inter
    ((convex_closedBall _ Γ).linear_preimage _)

/-- `symmetricBudgetUncertaintySet ρ Γ` is compact. -/
theorem isCompact_symmetricBudgetUncertaintySet (ρ Γ : ℝ) :
    IsCompact (symmetricBudgetUncertaintySet (p := p) ρ Γ) := by
  by_cases hρ : 0 ≤ ρ
  · have hclosed : IsClosed (symmetricBudgetUncertaintySet (p := p) ρ Γ) := by
      have hEq : symmetricBudgetUncertaintySet (p := p) ρ Γ =
          {u : p → ℝ | ‖WithLp.toLp ⊤ u‖ ≤ ρ} ∩ {u : p → ℝ | ‖WithLp.toLp 1 u‖ ≤ Γ} := rfl
      rw [hEq]
      exact (isClosed_le (continuous_norm.comp (PiLp.continuous_toLp ⊤ _)) continuous_const).inter
        (isClosed_le (continuous_norm.comp (PiLp.continuous_toLp 1 _)) continuous_const)
    refine (isCompact_boxUncertaintySet (fun _ : p ↦ -ρ) (fun _ ↦ ρ)).of_isClosed_subset hclosed
      fun u hu k ↦ ?_
    have hnorm : ‖u‖ ≤ ρ := by simpa [PiLp.norm_toLp] using hu.1
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans hnorm)
  · rw [symmetricBudgetUncertaintySet_eq_empty_of_neg (Or.inl ( lt_of_not_ge hρ ))]
    exact isCompact_empty

/-- `symmetricBudgetUncertaintySet ρ Γ` is closed. -/
theorem isClosed_symmetricBudgetUncertaintySet (ρ Γ : ℝ) :
    IsClosed (symmetricBudgetUncertaintySet (p := p) ρ Γ) :=
  (isCompact_symmetricBudgetUncertaintySet ρ Γ).isClosed

/-- `symmetricBudgetUncertaintySet ρ Γ` is bounded. -/
theorem isBounded_symmetricBudgetUncertaintySet (ρ Γ : ℝ) :
    Bornology.IsBounded (symmetricBudgetUncertaintySet (p := p) ρ Γ) :=
  (isCompact_symmetricBudgetUncertaintySet ρ Γ).isBounded

/-- Coordinatewise absolute values carry `symmetricBudgetUncertaintySet 1 Γ` into the
Bertsimas--Sim budgeted polytope `PaperLib.Optimization.budgetPolytope p Γ`. -/
theorem abs_mem_budgetPolytope_of_mem_symmetricBudgetUncertaintySet {Γ : ℝ} {u : p → ℝ}
    (hu : u ∈ symmetricBudgetUncertaintySet 1 Γ) :
    (fun k ↦ |u k|) ∈ PaperLib.Optimization.budgetPolytope p Γ := by
  rw [PaperLib.Optimization.mem_budgetPolytope_iff]
  have htop : ‖u‖ ≤ 1 := by simpa [PiLp.norm_toLp] using hu.1
  have h1 : ∑ k : p, |u k| ≤ Γ := by
    simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using hu.2
  refine ⟨fun k ↦ ⟨abs_nonneg (u k), ?_⟩, h1⟩
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans htop

/-- Exact characterization of `symmetricBudgetUncertaintySet 1 Γ` via coordinatewise absolute
values in `PaperLib.Optimization.budgetPolytope p Γ`. -/
theorem mem_symmetricBudgetUncertaintySet_one_iff_abs {Γ : ℝ} {u : p → ℝ} :
    u ∈ symmetricBudgetUncertaintySet 1 Γ ↔
      (fun k ↦ |u k|) ∈ PaperLib.Optimization.budgetPolytope p Γ := by
  rw [mem_symmetricBudgetUncertaintySet_iff, PaperLib.Optimization.mem_budgetPolytope_iff,
    PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs, abs_nonneg]

/-- The map `u ↦ fun k ↦ |u k|` carries `symmetricBudgetUncertaintySet 1 Γ` surjectively onto
`PaperLib.Optimization.budgetPolytope p Γ`. -/
theorem image_abs_symmetricBudgetUncertaintySet_one (Γ : ℝ) :
    (fun u : p → ℝ ↦ fun k ↦ |u k|) '' symmetricBudgetUncertaintySet 1 Γ =
      PaperLib.Optimization.budgetPolytope p Γ := by
  ext δ
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact abs_mem_budgetPolytope_of_mem_symmetricBudgetUncertaintySet hu
  · intro hδ
    obtain ⟨h01, hsum⟩ := PaperLib.Optimization.mem_budgetPolytope_iff.mp hδ
    refine ⟨δ, ?_, funext fun k ↦ abs_of_nonneg (h01 k).1⟩
    rw [mem_symmetricBudgetUncertaintySet_one_iff_abs]
    simpa only [fun k ↦ abs_of_nonneg (h01 k).1] using hδ

/-- For `ρ > 0`, `u ∈ symmetricBudgetUncertaintySet ρ Γ` if and only if
`(fun k ↦ |u k| / ρ) ∈ PaperLib.Optimization.budgetPolytope p (Γ / ρ)`. -/
theorem mem_symmetricBudgetUncertaintySet_iff_div {ρ : ℝ} (hρ : 0 < ρ) (Γ : ℝ) {u : p → ℝ} :
    u ∈ symmetricBudgetUncertaintySet ρ Γ ↔
      (fun k ↦ |u k| / ρ) ∈ PaperLib.Optimization.budgetPolytope p (Γ / ρ) := by
  rw [mem_symmetricBudgetUncertaintySet_iff, PaperLib.Optimization.mem_budgetPolytope_iff,
    PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hρ.le, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]
  have hdiv : ∀ k : p, 0 ≤ |u k| / ρ ∧ (|u k| / ρ ≤ 1 ↔ |u k| ≤ ρ) := fun k ↦
    ⟨div_nonneg (abs_nonneg _) hρ.le, div_le_one hρ⟩
  have hsum : (∑ k : p, |u k| / ρ) ≤ Γ / ρ ↔ ∑ k : p, |u k| ≤ Γ := by
    rw [← Finset.sum_div]
    exact div_le_div_iff_of_pos_right hρ
  constructor
  · rintro ⟨htop, hsum'⟩
    exact ⟨fun k ↦ ⟨(hdiv k).1, (hdiv k).2.mpr (htop k)⟩, hsum.mpr hsum'⟩
  · rintro ⟨h01, hsum'⟩
    exact ⟨fun k ↦ (hdiv k).2.mp (h01 k).2, hsum.mp hsum'⟩

/-- For `ρ > 0`, `symmetricBudgetUncertaintySet ρ Γ` equals the scalar dilation
`(fun v ↦ ρ • v) '' symmetricBudgetUncertaintySet 1 (Γ / ρ)`. -/
theorem symmetricBudgetUncertaintySet_eq_smul_image {ρ : ℝ} (hρ : 0 < ρ) (Γ : ℝ) :
    symmetricBudgetUncertaintySet (p := p) ρ Γ =
      (fun v : p → ℝ ↦ ρ • v) '' symmetricBudgetUncertaintySet 1 (Γ / ρ) := by
  ext u
  simp only [Set.mem_image, mem_symmetricBudgetUncertaintySet_iff, PiLp.norm_toLp,
    PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  constructor
  · intro ⟨htop, h1⟩
    refine ⟨ρ⁻¹ • u, ⟨?_, ?_⟩, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      have hk := (pi_norm_le_iff_of_nonneg hρ.le).mp htop k
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hρ]
      rw [Real.norm_eq_abs] at hk
      rw [inv_mul_eq_div, div_le_one hρ]
      exact hk
    · calc ∑ k : p, |(ρ⁻¹ • u) k|
          = ∑ k : p, |u k| / ρ := Finset.sum_congr rfl fun k _ ↦ by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
        _ = (∑ k : p, |u k|) / ρ := (Finset.sum_div _ _ _).symm
        _ ≤ Γ / ρ := div_le_div_of_nonneg_right h1 hρ.le
    · ext k; simp [hρ.ne']
  · rintro ⟨v, ⟨htop, h1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg hρ.le]
      intro k
      have hk := (pi_norm_le_iff_of_nonneg zero_le_one).mp htop k
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
      rw [Real.norm_eq_abs] at hk
      nlinarith
    · calc ∑ k : p, |(ρ • v) k|
          = ρ * ∑ k : p, |v k| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [abs_mul, abs_of_pos hρ]
        _ ≤ ρ * (Γ / ρ) := mul_le_mul_of_nonneg_left h1 hρ.le
        _ = Γ := mul_div_cancel₀ Γ hρ.ne'

end SymmetricBudgetUncertaintySet

/-! ### Concrete `Fin 2` strict-inclusion witnesses -/

section Fin2Witnesses

/-- Concrete `Fin 2` strict-subset witnesses: `ballBoxUncertaintySet (5 / 4)` is a proper subset of
`l2BallUncertaintySet (5 / 4)` (separated by `![5 / 4, 0]`) and of `[-1, 1]^2` (separated by
`![1, 1]`), and `symmetricBudgetUncertaintySet 1 1` is a proper subset of `[-1, 1]^2` (separated
by `![1, 1]`). -/
private theorem fin2_uncertaintySet_strict_subset_witnesses :
    ballBoxUncertaintySet (p := Fin 2) (5 / 4) ⊂ l2BallUncertaintySet (5 / 4) ∧
      ballBoxUncertaintySet (p := Fin 2) (5 / 4) ⊂
        boxUncertaintySet (fun _ : Fin 2 ↦ -1) (fun _ ↦ 1) ∧
      symmetricBudgetUncertaintySet (p := Fin 2) 1 1 ⊂
        boxUncertaintySet (fun _ : Fin 2 ↦ -1) (fun _ ↦ 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro u hu
    exact hu.1
  · intro hsub
    have hin : ![(5 / 4 : ℝ), 0] ∈ l2BallUncertaintySet (p := Fin 2) (5 / 4) := by
      rw [mem_l2BallUncertaintySet_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      rw [show |(5 / 4 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hbb : ![(5 / 4 : ℝ), 0] ∈ ballBoxUncertaintySet (p := Fin 2) (5 / 4) := hsub hin
    rw [ballBoxUncertaintySet_eq_inter] at hbb
    have h0 := (hbb.2 0).2
    norm_num at h0
  · intro u hu k
    have htop : ‖u‖ ≤ 1 := by simpa [PiLp.norm_toLp] using hu.2
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans htop)
  · intro hsub
    have hbox : ![(1 : ℝ), 1] ∈ boxUncertaintySet (fun _ : Fin 2 ↦ -1) (fun _ ↦ 1) :=
      fun k ↦ by fin_cases k <;> norm_num
    have hbb : ![(1 : ℝ), 1] ∈ ballBoxUncertaintySet (p := Fin 2) (5 / 4) := hsub hbox
    have hl2 : ‖WithLp.toLp 2 (![(1 : ℝ), 1] : Fin 2 → ℝ)‖ ≤ 5 / 4 := hbb.1
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two] at hl2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at hl2
    have hsq : Real.sqrt (|(1 : ℝ)| ^ 2 + |(1 : ℝ)| ^ 2) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hl2 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · intro u hu k
    have htop : ‖u‖ ≤ 1 := by simpa [PiLp.norm_toLp] using hu.1
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans htop)
  · intro hsub
    have hbox : ![(1 : ℝ), 1] ∈ boxUncertaintySet (fun _ : Fin 2 ↦ -1) (fun _ ↦ 1) :=
      fun k ↦ by fin_cases k <;> norm_num
    have hbud : ![(1 : ℝ), 1] ∈ symmetricBudgetUncertaintySet (p := Fin 2) 1 1 := hsub hbox
    have h1 : ∑ k : Fin 2, |(![(1 : ℝ), 1] : Fin 2 → ℝ) k| ≤ 1 := by
      simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using hbud.2
    rw [Fin.sum_univ_two] at h1
    norm_num at h1

end Fin2Witnesses

end PaperLib.Optimization
