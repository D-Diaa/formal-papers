/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stampacchia and Minty Variational Inequalities, Projections, and Lions–Stampacchia Existence

This module develops the foundational Hilbert-space theory of Stampacchia and Minty variational
inequalities on closed convex sets:

1. **Stampacchia and Minty formulations**: `Optimization.StampacchiaMinty.IsStampacchiaSol`
   (`∀ y ∈ C, 0 ≤ ⟪F x, y - x⟫_ℝ`) and `Optimization.StampacchiaMinty.IsMintySol`
   (`∀ y ∈ C, 0 ≤ ⟪F y, y - x⟫_ℝ`), their solution sets `stampacchiaSolSet` and `mintySolSet`,
   and canonical bridges to `GameTheory.IsVariationalInequalitySol` and `MonotoneOperator.Basic`
   via the Fréchet–Riesz map `InnerProductSpace.toDualMap`.
2. **Minty's linearization lemma and solution-set geometry**: equivalence between Stampacchia and
   Minty solutions for monotone, segment-hemicontinuous operators on convex sets
   (`stampacchia_iff_minty_of_hemicontinuous_monotone`), and closed convexity of the Minty
   solution set (`mintySolSet_closed_convex`) and hence of the Stampacchia solution set under
   monotonicity and segment hemicontinuity.
3. **Projected fixed-point, normal-cone, and convex-optimization equivalences**:
   exact equivalence with projected fixed points `x = P_C(x - γ F x)` for `γ > 0`
   (`stampacchia_iff_proj_fixedPoint`), normal-cone inclusion `0 ∈ F x + N_C(x)`
   (`stampacchia_iff_normalCone_inclusion`) and Fréchet normal-cone inclusion, and first-order
   optimality for constrained convex minimization with `F = ∇f`
   (`isMinOn_iff_isStampacchiaSol_of_convexOn_hasGradientAt`).
4. **Lions–Stampacchia and Hartman–Stampacchia existence, uniqueness, and stability**:
   unique existence for `μ`-strongly monotone `L`-Lipschitz operators on nonempty complete convex
   sets via Banach contraction (`stampacchia_unique_of_stronglyMonotone_lipschitz`),
   `(1 / μ)`-Lipschitz data stability with respect to operator and right-hand-side perturbations
   (`norm_sub_le_inv_mul_of_stronglyMonotone`, `lionsStampacchia_lipschitz_stability`), and
   Hartman–Stampacchia existence on nonempty compact convex sets in finite dimensions
   (`hartmanStampacchia_exists_of_compact_convex`).
5. **Restricted Auslender (Minty) dual gap function**: `dualGapFun` and its exact zero-level-set
   characterization `dualGapFun_eq_zero_iff_mintySol`, together with non-vacuity and sharpness
   witnesses on Euclidean spaces and `ℝ`.

## Main declarations

- `Optimization.StampacchiaMinty.IsStampacchiaSol`, `Optimization.StampacchiaMinty.IsMintySol`,
  `Optimization.StampacchiaMinty.stampacchiaSolSet`, `Optimization.StampacchiaMinty.mintySolSet`,
  `Optimization.StampacchiaMinty.IsSegmentHemicontinuousOn`.
- `Optimization.StampacchiaMinty.stampacchia_iff_minty_of_hemicontinuous_monotone`,
  `Optimization.StampacchiaMinty.mintySolSet_closed_convex`,
  `Optimization.StampacchiaMinty.stampacchiaSolSet_closed_convex_of_hemicontinuous_monotone`.
- `Optimization.StampacchiaMinty.stampacchia_iff_proj_fixedPoint`,
  `Optimization.StampacchiaMinty.stampacchia_iff_normalCone_inclusion`,
  `Optimization.StampacchiaMinty.isMinOn_iff_isStampacchiaSol_of_convexOn_hasGradientAt`.
- `Optimization.StampacchiaMinty.stampacchia_unique_of_stronglyMonotone_lipschitz`,
  `Optimization.StampacchiaMinty.norm_sub_le_inv_mul_of_stronglyMonotone`,
  `Optimization.StampacchiaMinty.lionsStampacchia_lipschitz_stability`,
  `Optimization.StampacchiaMinty.hartmanStampacchia_exists_of_compact_convex`.
- `Optimization.StampacchiaMinty.dualGapFun`,
  `Optimization.StampacchiaMinty.dualGapFun_eq_zero_iff_mintySol`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization.StampacchiaMinty

section DefinitionsAndBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `x` solves the **Stampacchia variational inequality** $\mathrm{SVI}(C, F)$ if
`x ∈ C` and `0 ≤ ⟪F x, y - x⟫_ℝ` for all `y ∈ C`. -/
def IsStampacchiaSol (C : Set H) (F : H → H) (x : H) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F x, y - x⟫_ℝ

/-- Definitional unfolding of `IsStampacchiaSol`. -/
lemma isStampacchiaSol_def (C : Set H) (F : H → H) (x : H) :
    IsStampacchiaSol C F x = (x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F x, y - x⟫_ℝ) := by
  rfl

/-- Characterization of `IsStampacchiaSol`. -/
@[simp, grind =]
lemma isStampacchiaSol_iff {C : Set H} {F : H → H} {x : H} :
    IsStampacchiaSol C F x ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F x, y - x⟫_ℝ :=
  Iff.rfl

/-- A Stampacchia solution lies in the constraint set `C`. -/
lemma IsStampacchiaSol.mem {C : Set H} {F : H → H} {x : H} (h : IsStampacchiaSol C F x) :
    x ∈ C :=
  h.1

/-- Variational inequality satisfied by a Stampacchia solution. -/
lemma IsStampacchiaSol.inner_nonneg {C : Set H} {F : H → H} {x y : H}
    (h : IsStampacchiaSol C F x) (hy : y ∈ C) : 0 ≤ ⟪F x, y - x⟫_ℝ :=
  h.2 y hy

/-- Canonical bridge between `IsStampacchiaSol` and `GameTheory.IsVariationalInequalitySol`. -/
theorem isStampacchiaSol_iff_isVariationalInequalitySol {C : Set H} {F : H → H} {x : H} :
    IsStampacchiaSol C F x ↔ GameTheory.IsVariationalInequalitySol C F x :=
  Iff.rfl

/-- A point `x` solves the **Minty (dual) variational inequality** $\mathrm{MVI}(C, F)$ if
`x ∈ C` and `0 ≤ ⟪F y, y - x⟫_ℝ` for all `y ∈ C`. -/
def IsMintySol (C : Set H) (F : H → H) (x : H) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F y, y - x⟫_ℝ

/-- Definitional unfolding of `IsMintySol`. -/
lemma isMintySol_def (C : Set H) (F : H → H) (x : H) :
    IsMintySol C F x = (x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F y, y - x⟫_ℝ) := by
  rfl

/-- Characterization of `IsMintySol`. -/
@[simp, grind =]
lemma isMintySol_iff {C : Set H} {F : H → H} {x : H} :
    IsMintySol C F x ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F y, y - x⟫_ℝ :=
  Iff.rfl

/-- A Minty solution lies in the constraint set `C`. -/
lemma IsMintySol.mem {C : Set H} {F : H → H} {x : H} (h : IsMintySol C F x) : x ∈ C :=
  h.1

/-- Dual variational inequality satisfied by a Minty solution. -/
lemma IsMintySol.inner_nonneg {C : Set H} {F : H → H} {x y : H}
    (h : IsMintySol C F x) (hy : y ∈ C) : 0 ≤ ⟪F y, y - x⟫_ℝ :=
  h.2 y hy

/-- The set of all Stampacchia variational inequality solutions of `(C, F)`. -/
def stampacchiaSolSet (C : Set H) (F : H → H) : Set H :=
  {x | IsStampacchiaSol C F x}

/-- Definitional unfolding of `stampacchiaSolSet`. -/
lemma stampacchiaSolSet_def (C : Set H) (F : H → H) :
    stampacchiaSolSet C F = {x | IsStampacchiaSol C F x} := by
  rfl

/-- Membership characterization for `stampacchiaSolSet`. -/
@[simp, grind =]
lemma mem_stampacchiaSolSet_iff {C : Set H} {F : H → H} {x : H} :
    x ∈ stampacchiaSolSet C F ↔ IsStampacchiaSol C F x :=
  Iff.rfl

/-- The set of all Minty variational inequality solutions of `(C, F)`. -/
def mintySolSet (C : Set H) (F : H → H) : Set H :=
  {x | IsMintySol C F x}

/-- Definitional unfolding of `mintySolSet`. -/
lemma mintySolSet_def (C : Set H) (F : H → H) :
    mintySolSet C F = {x | IsMintySol C F x} := by
  rfl

/-- Membership characterization for `mintySolSet`. -/
@[simp, grind =]
lemma mem_mintySolSet_iff {C : Set H} {F : H → H} {x : H} :
    x ∈ mintySolSet C F ↔ IsMintySol C F x :=
  Iff.rfl

/-- An operator `F : H → H` is **segment hemicontinuous** on `C` if for every `x, y ∈ C`,
the scalar function `t ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ` is continuous on `[0, 1]`. -/
def IsSegmentHemicontinuousOn (C : Set H) (F : H → H) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ContinuousOn (fun t : ℝ ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ) (Set.Icc 0 1)

/-- Definitional unfolding of `IsSegmentHemicontinuousOn`. -/
lemma isSegmentHemicontinuousOn_def (C : Set H) (F : H → H) :
    IsSegmentHemicontinuousOn C F =
      (∀ x ∈ C, ∀ y ∈ C,
        ContinuousOn (fun t : ℝ ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ) (Set.Icc 0 1)) := by
  rfl

/-- Characterization of `IsSegmentHemicontinuousOn`. -/
@[simp, grind =]
lemma isSegmentHemicontinuousOn_iff {C : Set H} {F : H → H} :
    IsSegmentHemicontinuousOn C F ↔
      ∀ x ∈ C, ∀ y ∈ C,
        ContinuousOn (fun t : ℝ ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ) (Set.Icc 0 1) :=
  Iff.rfl

/-- Any operator continuous on a convex set `C` is segment hemicontinuous on `C`. -/
theorem isSegmentHemicontinuousOn_of_continuousOn {C : Set H} (hconv : Convex ℝ C) {F : H → H}
    (hcont : ContinuousOn F C) : IsSegmentHemicontinuousOn C F := by
  intro x hx y hy
  have hseg : ContinuousOn (fun t : ℝ ↦ x + t • (y - x)) (Set.Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hmaps : Set.MapsTo (fun t : ℝ ↦ x + t • (y - x)) (Set.Icc 0 1) C := by
    intro t ht
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    dsimp only
    rw [hcomb]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  exact (hcont.comp hseg hmaps).inner continuousOn_const

/-- Bridge from global `MonotoneOperator.IsHemicontinuous` (via `InnerProductSpace.toDualMap`)
to `IsSegmentHemicontinuousOn`. -/
theorem isSegmentHemicontinuousOn_of_isHemicontinuous_toDualMap {C : Set H} {F : H → H}
    (hhemi : MonotoneOperator.IsHemicontinuous (fun x ↦ InnerProductSpace.toDualMap ℝ H (F x))) :
    IsSegmentHemicontinuousOn C F := by
  intro x _ y _
  have hcont := hhemi.continuous x (y - x)
  simpa only [InnerProductSpace.toDualMap_apply_apply] using hcont.continuousOn

/-- Bridge from `MonotoneOperator.IsMonotone` (via `InnerProductSpace.toDualMap`) to
`GameTheory.IsMonotoneOperatorOn`. -/
theorem isMonotoneOperatorOn_of_isMonotone_toDualMap {C : Set H} {F : H → H}
    (hmono : MonotoneOperator.IsMonotone (fun x ↦ InnerProductSpace.toDualMap ℝ H (F x))) :
    GameTheory.IsMonotoneOperatorOn C F := by
  intro x _ y _
  have h := hmono.sub_nonneg x y
  simpa only [sub_apply, InnerProductSpace.toDualMap_apply_apply, inner_sub_left] using h

/-- Bridge from `MonotoneOperator.IsStrictlyMonotone` (via `InnerProductSpace.toDualMap`) to
`GameTheory.IsStrictlyMonotoneOperatorOn`. -/
theorem isStrictlyMonotoneOperatorOn_of_isStrictlyMonotone_toDualMap {C : Set H} {F : H → H}
    (hstrict :
      MonotoneOperator.IsStrictlyMonotone (fun x ↦ InnerProductSpace.toDualMap ℝ H (F x))) :
    GameTheory.IsStrictlyMonotoneOperatorOn C F := by
  intro x _ y _ hxy
  have h := hstrict.sub_pos hxy
  simpa only [sub_apply, InnerProductSpace.toDualMap_apply_apply, inner_sub_left] using h

end DefinitionsAndBridges

section MintyLinearization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a monotone operator on `C`, every Stampacchia solution is a Minty solution. -/
theorem IsStampacchiaSol.isMintySol_of_monotone {C : Set H} {F : H → H}
    (hmono : GameTheory.IsMonotoneOperatorOn C F) {x : H} (h : IsStampacchiaSol C F x) :
    IsMintySol C F x := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  have hm := hmono y hy x h.1
  rw [inner_sub_left] at hm
  linarith [h.2 y hy]

/-- For a segment-hemicontinuous operator on a convex set `C`, every Minty solution is a
Stampacchia solution. -/
theorem IsMintySol.isStampacchiaSol_of_hemicontinuous {C : Set H} (hconv : Convex ℝ C)
    {F : H → H} (hhemi : IsSegmentHemicontinuousOn C F) {x : H} (h : IsMintySol C F x) :
    IsStampacchiaSol C F x := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ
  have hcont : ContinuousWithinAt φ (Set.Icc 0 1) 0 :=
    hhemi x h.1 y hy 0 ⟨le_rfl, zero_le_one⟩
  have htend : Tendsto φ (𝓝[Set.Ioc 0 1] 0) (𝓝 (φ 0)) :=
    hcont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
  have hnonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ φ t := by
    intro t ht
    have hmem : x + t • (y - x) ∈ C := by
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [hcomb]
      exact hconv h.1 hy (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    have hm := h.2 (x + t • (y - x)) hmem
    have hdiff : x + t • (y - x) - x = t • (y - x) := by abel
    rw [hdiff, inner_smul_right] at hm
    exact (mul_nonneg_iff_of_pos_left ht.1).mp hm
  have : NeBot (𝓝[Set.Ioc (0 : ℝ) 1] 0) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have h0 : 0 ≤ φ 0 := ge_of_tendsto htend (eventually_nhdsWithin_of_forall hnonneg)
  simpa only [φ, zero_smul, add_zero] using h0

/-- **Minty's Linearization Lemma**: on a convex set `C`, for any monotone and
segment-hemicontinuous operator `F : H → H`, Stampacchia and Minty solutions coincide. -/
theorem stampacchia_iff_minty_of_hemicontinuous_monotone {C : Set H} (hconv : Convex ℝ C)
    {F : H → H} (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hhemi : IsSegmentHemicontinuousOn C F) {x : H} :
    IsStampacchiaSol C F x ↔ IsMintySol C F x :=
  ⟨fun h ↦ h.isMintySol_of_monotone hmono,
    fun h ↦ h.isStampacchiaSol_of_hemicontinuous hconv hhemi⟩

/-- The Minty solution set `mintySolSet C F` is closed and convex whenever `C` is closed and
convex (requiring no continuity or monotonicity of `F`). -/
theorem mintySolSet_closed_convex {C : Set H} (hcl : IsClosed C) (hconv : Convex ℝ C)
    (F : H → H) :
    IsClosed (mintySolSet C F) ∧ Convex ℝ (mintySolSet C F) := by
  have heq : mintySolSet C F = C ∩ ⋂ y ∈ C, {x : H | 0 ≤ ⟪F y, y - x⟫_ℝ} := by
    ext x
    simp [mintySolSet, IsMintySol]
  rw [heq]
  constructor
  · refine hcl.inter (isClosed_biInter fun y _ ↦ ?_)
    exact isClosed_le continuous_const
      (continuous_const.inner (continuous_const.sub continuous_id))
  · refine hconv.inter (convex_iInter fun y ↦ convex_iInter fun _ ↦ ?_)
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    have hcomb : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
      calc y - (a • x₁ + b • x₂)
          = (a + b) • y - (a • x₁ + b • x₂) := by rw [hab, one_smul]
        _ = a • (y - x₁) + b • (y - x₂) := by module
    rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)

/-- Under monotonicity and segment hemicontinuity on a closed convex set `C`, the Stampacchia
solution set is closed and convex. -/
theorem stampacchiaSolSet_closed_convex_of_hemicontinuous_monotone {C : Set H} (hcl : IsClosed C)
    (hconv : Convex ℝ C) {F : H → H} (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hhemi : IsSegmentHemicontinuousOn C F) :
    IsClosed (stampacchiaSolSet C F) ∧ Convex ℝ (stampacchiaSolSet C F) := by
  have heq : stampacchiaSolSet C F = mintySolSet C F := by
    ext x
    exact stampacchia_iff_minty_of_hemicontinuous_monotone hconv hmono hhemi
  rw [heq]
  exact mintySolSet_closed_convex hcl hconv F

end MintyLinearization

section ProjectionNormalConeAndOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Projected fixed-point equivalence**: for any nonempty complete convex set `C ⊆ H` and
step size `γ > 0`, `x` is a Stampacchia solution iff `x = P_C(x - γ F x)`. -/
theorem stampacchia_iff_proj_fixedPoint {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ : ℝ} (hγ : 0 < γ) {x : H} :
    IsStampacchiaSol C F x ↔
      x = GameTheory.hilbertProjection C hne hcomp hconv (x - γ • F x) := by
  rw [isStampacchiaSol_iff_isVariationalInequalitySol,
    GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hγ, eq_comm]

/-- Closed-set specialization of `stampacchia_iff_proj_fixedPoint` in a complete Hilbert space. -/
theorem stampacchia_iff_proj_fixedPoint_of_isClosed [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) {F : H → H} {γ : ℝ} (hγ : 0 < γ)
    {x : H} :
    IsStampacchiaSol C F x ↔
      x = GameTheory.hilbertProjection C hne hcl.isComplete hconv (x - γ • F x) :=
  stampacchia_iff_proj_fixedPoint hne hcl.isComplete hconv hγ

/-- Equivalence between Stampacchia solutions and `-F x ∈ N_C(x)` in the Hilbert-space normal cone
`Optimization.normalCone`. -/
theorem stampacchia_iff_neg_mem_normalCone {C : Set H} {F : H → H} {x : H} :
    IsStampacchiaSol C F x ↔ -F x ∈ Optimization.normalCone C x := by
  rw [isStampacchiaSol_iff, Optimization.mem_normalCone_iff]
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun y hy ↦ ?_⟩
  · rw [inner_neg_left]
    linarith [h y hy]
  · have hy' := h y hy
    rw [inner_neg_left] at hy'
    linarith

/-- **Normal-cone inclusion equivalence**: `x` is a Stampacchia solution iff
`0 ∈ F x + N_C(x)` (expressed as `∃ v ∈ Optimization.normalCone C x, F x + v = 0`). -/
theorem stampacchia_iff_normalCone_inclusion {C : Set H} {F : H → H} {x : H} :
    IsStampacchiaSol C F x ↔ ∃ v ∈ Optimization.normalCone C x, F x + v = 0 := by
  rw [stampacchia_iff_neg_mem_normalCone]
  constructor
  · intro h
    exact ⟨-F x, h, add_neg_cancel (F x)⟩
  · rintro ⟨v, hv, hfv⟩
    have hv_eq : v = -F x := eq_neg_of_add_eq_zero_right hfv
    rwa [← hv_eq]

/-- Bridge to the dual Fréchet normal cone `VariationalAnalysis.frechetNormalCone` on convex
sets: `IsStampacchiaSol C F x` iff `-toDualMap (F x) ∈ frechetNormalCone C x`. -/
theorem stampacchia_iff_neg_toDualMap_mem_frechetNormalCone {C : Set H} (hconv : Convex ℝ C)
    {F : H → H} {x : H} :
    IsStampacchiaSol C F x ↔
      -(InnerProductSpace.toDualMap ℝ H (F x)) ∈ VariationalAnalysis.frechetNormalCone C x := by
  constructor
  · intro h
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv h.1]
    intro y hy
    simp only [neg_apply, InnerProductSpace.toDualMap_apply_apply]
    linarith [h.2 y hy]
  · intro h
    have hx : x ∈ C := (VariationalAnalysis.mem_frechetNormalCone_iff.mp h).1
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hx] at h
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hy' := h y hy
    simp only [neg_apply, InnerProductSpace.toDualMap_apply_apply] at hy'
    linarith

/-- **First-order optimality for constrained convex minimization**: on a real Hilbert space, if
`f : H → ℝ` is convex on `C` and has gradient `F x` at `x ∈ C`, then `x` minimizes `f` on `C`
iff `x` solves the Stampacchia variational inequality `IsStampacchiaSol C F x`. -/
theorem isMinOn_iff_isStampacchiaSol_of_convexOn_hasGradientAt [CompleteSpace H] {C : Set H}
    {f : H → ℝ} {F : H → H} (hconv : ConvexOn ℝ C f) {x : H} (hx : x ∈ C)
    (hgrad : HasGradientAt f (F x) x) :
    IsMinOn f C x ↔ IsStampacchiaSol C F x := by
  have hfderiv : HasFDerivAt f (InnerProductSpace.toDual ℝ H (F x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hderiv_seg : ∀ y : H,
      HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪F x, y - x⟫_ℝ 0 := by
    intro y
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hfderiv0 :
        HasFDerivAt f (InnerProductSpace.toDual ℝ H (F x)) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hfderiv
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x)))
        ((InnerProductSpace.toDual ℝ H (F x)) (y - x)) 0 :=
      hfderiv0.comp_hasDerivAt (0 : ℝ) hline
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  constructor
  · intro hmin
    refine ⟨hx, fun y hy ↦ ?_⟩
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
        (𝓝[>] 0) (𝓝 ⟪F x, y - x⟫_ℝ) := by
      have h := (hderiv_seg y).tendsto_slope_zero_right
      simpa only [smul_eq_mul, zero_smul, add_zero, zero_add] using h
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * (f (x + t • (y - x)) - f x) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      have hmem : x + t • (y - x) ∈ C := by
        have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
        rw [hcomb]
        exact hconv.1 hx hy (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin hmem))
    exact ge_of_tendsto htend hev
  · intro hsol y hy
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
        (𝓝[>] 0) (𝓝 ⟪F x, y - x⟫_ℝ) := by
      have h := (hderiv_seg y).tendsto_slope_zero_right
      simpa only [smul_eq_mul, zero_smul, add_zero, zero_add] using h
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
      have hcvx := hconv.2 hx hy (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
      have hsub : f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
    have hle : ⟪F x, y - x⟫_ℝ ≤ f y - f x := le_of_tendsto htend hev
    change f x ≤ f y
    linarith [hsol.2 y hy]

/-- Global constrained convex minimization equivalence when `f` has gradient `F` at every point
of `C`. -/
theorem mem_and_isMinOn_iff_isStampacchiaSol_of_convexOn_hasGradientAt [CompleteSpace H]
    {C : Set H} {f : H → ℝ} {F : H → H} (hconv : ConvexOn ℝ C f)
    (hgrad : ∀ z ∈ C, HasGradientAt f (F z) z) {x : H} :
    (x ∈ C ∧ IsMinOn f C x) ↔ IsStampacchiaSol C F x := by
  constructor
  · rintro ⟨hx, hmin⟩
    exact (isMinOn_iff_isStampacchiaSol_of_convexOn_hasGradientAt hconv hx (hgrad x hx)).mp hmin
  · intro hsol
    exact ⟨hsol.1,
      (isMinOn_iff_isStampacchiaSol_of_convexOn_hasGradientAt hconv hsol.1
        (hgrad x hsol.1)).mpr hsol⟩

end ProjectionNormalConeAndOptimality

section LionsAndHartmanStampacchia

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lions–Stampacchia existence and uniqueness**: every `μ`-strongly monotone, `L`-Lipschitz
operator `F` on a nonempty complete convex subset `C` of a real inner product space admits a
unique Stampacchia solution (proved via Banach contraction of `x ↦ P_C(x - (μ / L^2) F x)` when
`C` is nontrivial, and trivially on singletons). -/
theorem stampacchia_unique_of_stronglyMonotone_lipschitz {C : Set H} (hne : C.Nonempty)
    (hcomp : IsComplete C) (hconv : Convex ℝ C) {F : H → H} {μ L : ℝ} (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn C μ F)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∃! x, IsStampacchiaSol C F x := by
  by_cases hsub : C.Subsingleton
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀, ⟨hx₀, fun y hy ↦ ?_⟩, fun x hx ↦ hsub hx.1 hx₀⟩
    rw [hsub hy hx₀, sub_self, inner_zero_right]
  · obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hsub
    have hnorm_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hμ_le_L : μ ≤ L := by
      have h1 : μ * ‖u - v‖ ^ 2 ≤ ⟪F u - F v, u - v⟫_ℝ := hstrong u hu v hv
      have h2 : ⟪F u - F v, u - v⟫_ℝ ≤ ‖F u - F v‖ * ‖u - v‖ := real_inner_le_norm _ _
      have h3 : ‖F u - F v‖ * ‖u - v‖ ≤ L * ‖u - v‖ ^ 2 := by
        nlinarith [hlip u hu v hv]
      have hsq : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos hnorm_pos
      nlinarith
    simpa only [isStampacchiaSol_iff_isVariationalInequalitySol] using
      GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hcomp hconv
        hμ hμ_le_L hstrong hlip

/-- Closed-set specialization of Lions–Stampacchia existence and uniqueness in a Hilbert space. -/
theorem stampacchia_unique_of_stronglyMonotone_lipschitz_of_isClosed [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) {F : H → H} {μ L : ℝ} (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn C μ F)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∃! x, IsStampacchiaSol C F x :=
  stampacchia_unique_of_stronglyMonotone_lipschitz hne hcl.isComplete hconv hμ hstrong hlip

/-- **Operator perturbation stability (`(1 / μ)`-Lipschitz bound)**: if `F₁` is `μ`-strongly
monotone on `C` (`μ > 0`), and `x₁`, `x₂` solve `SVI(C, F₁)` and `SVI(C, F₂)` respectively, then
`‖x₁ - x₂‖ ≤ μ⁻¹ * ‖F₁ x₂ - F₂ x₂‖`. -/
theorem norm_sub_le_inv_mul_of_stronglyMonotone {C : Set H} {F₁ F₂ : H → H} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn C μ F₁) {x₁ x₂ : H}
    (hx₁ : IsStampacchiaSol C F₁ x₁) (hx₂ : IsStampacchiaSol C F₂ x₂) :
    ‖x₁ - x₂‖ ≤ μ⁻¹ * ‖F₁ x₂ - F₂ x₂‖ := by
  by_cases heq : x₁ = x₂
  · rw [heq, sub_self, norm_zero]
    positivity
  · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hsm : μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪F₁ x₁ - F₁ x₂, x₁ - x₂⟫_ℝ := hstrong x₁ hx₁.1 x₂ hx₂.1
    have h1 : 0 ≤ ⟪F₁ x₁, x₂ - x₁⟫_ℝ := hx₁.2 x₂ hx₂.1
    have h2 : 0 ≤ ⟪F₂ x₂, x₁ - x₂⟫_ℝ := hx₂.2 x₁ hx₁.1
    have hsplit : ⟪F₁ x₁ - F₁ x₂, x₁ - x₂⟫_ℝ =
        -⟪F₁ x₁, x₂ - x₁⟫_ℝ - ⟪F₂ x₂, x₁ - x₂⟫_ℝ + ⟪F₂ x₂ - F₁ x₂, x₁ - x₂⟫_ℝ := by
      have hneg : ⟪F₁ x₁, x₂ - x₁⟫_ℝ = -⟪F₁ x₁, x₁ - x₂⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [hneg, inner_sub_left, inner_sub_left]
      ring
    have hcs : ⟪F₂ x₂ - F₁ x₂, x₁ - x₂⟫_ℝ ≤ ‖F₁ x₂ - F₂ x₂‖ * ‖x₁ - x₂‖ := by
      calc ⟪F₂ x₂ - F₁ x₂, x₁ - x₂⟫_ℝ
          ≤ ‖F₂ x₂ - F₁ x₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
        _ = ‖F₁ x₂ - F₂ x₂‖ * ‖x₁ - x₂‖ := by rw [norm_sub_rev]
    have hquad : μ * ‖x₁ - x₂‖ ^ 2 ≤ ‖F₁ x₂ - F₂ x₂‖ * ‖x₁ - x₂‖ := by linarith
    have hlin : μ * ‖x₁ - x₂‖ ≤ ‖F₁ x₂ - F₂ x₂‖ := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hμ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at hmul

/-- **Lions–Stampacchia `(1 / μ)`-Lipschitz data stability**: for right-hand-side perturbations
`F(x) - f₁` and `F(x) - f₂` of a `μ`-strongly monotone operator `F` on `C`, the corresponding
Stampacchia solutions satisfy `‖x₁ - x₂‖ ≤ μ⁻¹ * ‖f₁ - f₂‖`. -/
theorem lionsStampacchia_lipschitz_stability {C : Set H} {F : H → H} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn C μ F) {f₁ f₂ x₁ x₂ : H}
    (hx₁ : IsStampacchiaSol C (fun x ↦ F x - f₁) x₁)
    (hx₂ : IsStampacchiaSol C (fun x ↦ F x - f₂) x₂) :
    ‖x₁ - x₂‖ ≤ μ⁻¹ * ‖f₁ - f₂‖ := by
  have hstrong₁ : GameTheory.IsStronglyMonotoneOperatorOn C μ (fun x ↦ F x - f₁) := by
    intro u hu v hv
    have hsub : (F u - f₁) - (F v - f₁) = F u - F v := by abel
    rw [hsub]
    exact hstrong u hu v hv
  have h := norm_sub_le_inv_mul_of_stronglyMonotone hμ hstrong₁ hx₁ hx₂
  have hdiff : (F x₂ - f₁) - (F x₂ - f₂) = f₂ - f₁ := by abel
  rw [hdiff, norm_sub_rev f₂ f₁] at h
  exact h

/-- **Hartman–Stampacchia existence theorem**: every continuous operator `F` on a nonempty
compact convex subset `C` of a finite-dimensional real inner product space admits a Stampacchia
solution. -/
theorem hartmanStampacchia_exists_of_compact_convex [FiniteDimensional ℝ H] {C : Set H}
    (hne : C.Nonempty) (hcomp : IsCompact C) (hconv : Convex ℝ C) {F : H → H}
    (hcont : ContinuousOn F C) :
    ∃ x, IsStampacchiaSol C F x := by
  simpa only [isStampacchiaSol_iff_isVariationalInequalitySol] using
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv hcont

end LionsAndHartmanStampacchia

section AuslenderDualGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Restricted Auslender (Minty) dual gap function**: for a subset `B ⊆ H`, operator `F : H → H`,
and point `x : H`, `dualGapFun B F x = sup_{y ∈ B} ⟪F y, x - y⟫_ℝ`. -/
noncomputable def dualGapFun (B : Set H) (F : H → H) (x : H) : ℝ :=
  sSup ((fun y ↦ ⟪F y, x - y⟫_ℝ) '' B)

/-- Definitional unfolding of `dualGapFun`. -/
lemma dualGapFun_def (B : Set H) (F : H → H) (x : H) :
    dualGapFun B F x = sSup ((fun y ↦ ⟪F y, x - y⟫_ℝ) '' B) := by
  rfl

/-- Every point `y ∈ B` provides a lower bound on `dualGapFun B F x` when the image is bounded
above. -/
theorem inner_le_dualGapFun {B : Set H} {F : H → H} {x y : H} (hy : y ∈ B)
    (hbdd : BddAbove ((fun z ↦ ⟪F z, x - z⟫_ℝ) '' B)) :
    ⟪F y, x - y⟫_ℝ ≤ dualGapFun B F x :=
  le_csSup hbdd ⟨y, hy, rfl⟩

/-- `dualGapFun B F x` is nonnegative whenever `x ∈ B` and the gap image is bounded above. -/
theorem dualGapFun_nonneg {B : Set H} {F : H → H} {x : H} (hx : x ∈ B)
    (hbdd : BddAbove ((fun y ↦ ⟪F y, x - y⟫_ℝ) '' B)) :
    0 ≤ dualGapFun B F x := by
  have h := inner_le_dualGapFun (F := F) hx hbdd
  simpa only [sub_self, inner_zero_right] using h

/-- Upper-bound characterization of `dualGapFun B F x` on a nonempty set `B`. -/
theorem dualGapFun_le_iff {B : Set H} (hne : B.Nonempty) {F : H → H} {x : H} {M : ℝ} :
    BddAbove ((fun y ↦ ⟪F y, x - y⟫_ℝ) '' B) →
      (dualGapFun B F x ≤ M ↔ ∀ y ∈ B, ⟪F y, x - y⟫_ℝ ≤ M) := by
  intro hbdd
  rw [dualGapFun_def, csSup_le_iff hbdd (hne.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Direct upper bound on `dualGapFun B F x` from a uniform pointwise bound on `B` (discharging
boundedness automatically). -/
theorem dualGapFun_le_of_forall {B : Set H} (hne : B.Nonempty) {F : H → H} {x : H} {M : ℝ}
    (hM : ∀ y ∈ B, ⟪F y, x - y⟫_ℝ ≤ M) :
    dualGapFun B F x ≤ M := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hM y hy

/-- On a compact set `B`, a continuous operator `F` has a bounded-above dual-gap image. -/
theorem bddAbove_dualGapImage_of_isCompact {B : Set H} (hcomp : IsCompact B) {F : H → H}
    (hcont : ContinuousOn F B) (x : H) :
    BddAbove ((fun y ↦ ⟪F y, x - y⟫_ℝ) '' B) :=
  (hcomp.image_of_continuousOn
    (hcont.inner (continuousOn_const.sub continuousOn_id))).bddAbove

/-- On a bounded set `B`, a Lipschitz operator `F` has a bounded-above dual-gap image. -/
theorem bddAbove_dualGapImage_of_bounded_lipschitzOn {B : Set H} {F : H → H} {L R : ℝ}
    {x₀ : H} (hR : ∀ y ∈ B, ‖y - x₀‖ ≤ R) (hlip : ∀ u ∈ B, ∀ v ∈ B, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (x : H) :
    BddAbove ((fun y ↦ ⟪F y, x - y⟫_ℝ) '' B) := by
  by_cases hne : B.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    refine ⟨(‖F y₀‖ + |L| * (2 * max R 0)) * (‖x - x₀‖ + max R 0), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyR : ‖y - x₀‖ ≤ max R 0 := (hR y hy).trans (le_max_left R 0)
    have hy₀R : ‖y₀ - x₀‖ ≤ max R 0 := (hR y₀ hy₀).trans (le_max_left R 0)
    have hdiff : ‖y - y₀‖ ≤ 2 * max R 0 := by
      have htri : y - y₀ = (y - x₀) - (y₀ - x₀) := by abel
      rw [htri]
      calc ‖(y - x₀) - (y₀ - x₀)‖
          ≤ ‖y - x₀‖ + ‖y₀ - x₀‖ := norm_sub_le _ _
        _ ≤ max R 0 + max R 0 := add_le_add hyR hy₀R
        _ = 2 * max R 0 := by ring
    have hFy : ‖F y‖ ≤ ‖F y₀‖ + |L| * (2 * max R 0) := by
      have htri : F y = F y₀ + (F y - F y₀) := by abel
      have hlip_y : ‖F y - F y₀‖ ≤ L * ‖y - y₀‖ := hlip y hy y₀ hy₀
      calc ‖F y‖ = ‖F y₀ + (F y - F y₀)‖ := by rw [← htri]
        _ ≤ ‖F y₀‖ + ‖F y - F y₀‖ := norm_add_le _ _
        _ ≤ ‖F y₀‖ + L * ‖y - y₀‖ := by gcongr
        _ ≤ ‖F y₀‖ + |L| * ‖y - y₀‖ := by
            gcongr
            exact le_abs_self L
        _ ≤ ‖F y₀‖ + |L| * (2 * max R 0) := by
            gcongr
    have hxy : ‖x - y‖ ≤ ‖x - x₀‖ + max R 0 := by
      have htri : x - y = (x - x₀) - (y - x₀) := by abel
      rw [htri]
      calc ‖(x - x₀) - (y - x₀)‖
          ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
        _ ≤ ‖x - x₀‖ + max R 0 := by gcongr
    calc ⟪F y, x - y⟫_ℝ
        ≤ ‖F y‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ ≤ (‖F y₀‖ + |L| * (2 * max R 0)) * (‖x - x₀‖ + max R 0) :=
          mul_le_mul hFy hxy (norm_nonneg _) (by positivity)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
    exact bddAbove_empty

/-- **Auslender dual-gap characterization**: for `x ∈ B` with bounded-above dual-gap image,
`dualGapFun B F x = 0` iff `x` is a Minty solution on `B`. -/
theorem dualGapFun_eq_zero_iff_mintySol {B : Set H} {F : H → H} {x : H} (hx : x ∈ B)
    (hbdd : BddAbove ((fun y ↦ ⟪F y, x - y⟫_ℝ) '' B)) :
    dualGapFun B F x = 0 ↔ IsMintySol B F x := by
  constructor
  · intro hzero
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hle : ⟪F y, x - y⟫_ℝ ≤ 0 := hzero ▸ inner_le_dualGapFun (F := F) hy hbdd
    have hneg : ⟪F y, y - x⟫_ℝ = -⟪F y, x - y⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  · intro hminty
    refine le_antisymm ?_ (dualGapFun_nonneg hx hbdd)
    refine dualGapFun_le_of_forall ⟨x, hx⟩ fun y hy ↦ ?_
    have hneg : ⟪F y, x - y⟫_ℝ = -⟪F y, y - x⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith [hminty.2 y hy]

/-- Compact-domain specialization of `dualGapFun_eq_zero_iff_mintySol` without an explicit
boundedness side condition. -/
theorem dualGapFun_eq_zero_iff_mintySol_of_isCompact {B : Set H} (hcomp : IsCompact B)
    {F : H → H} (hcont : ContinuousOn F B) {x : H} (hx : x ∈ B) :
    dualGapFun B F x = 0 ↔ IsMintySol B F x :=
  dualGapFun_eq_zero_iff_mintySol hx (bddAbove_dualGapImage_of_isCompact hcomp hcont x)

end AuslenderDualGap

section Witnesses

/-- Non-vacuity and sharpness witness for Stampacchia vs Minty without monotonicity: on `[-1, 1]`,
for `F(x) = -x`, `0` is a Stampacchia solution yet fails to be a Minty solution. -/
theorem exists_stampacchiaSol_not_mintySol_Icc_neg :
    IsStampacchiaSol (Set.Icc (-1 : ℝ) 1) (fun y : ℝ ↦ -y) 0 ∧
      ¬ IsMintySol (Set.Icc (-1 : ℝ) 1) (fun y : ℝ ↦ -y) 0 := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun y _ ↦ by simp⟩, ?_⟩
  intro hm
  have h1 := hm.2 1 ⟨by norm_num, le_rfl⟩
  simp at h1
  norm_num at h1

/-- Non-vacuity and sharpness witness for Lions–Stampacchia `(1 / μ)`-Lipschitz stability on
`EuclideanSpace ℝ (Fin 2)`: for `F(x) = μ • x` (`μ > 0`), the unique Stampacchia solutions of
`F(x) - f₁` and `F(x) - f₂` on `Set.univ` attain equality `‖x₁ - x₂‖ = μ⁻¹ * ‖f₁ - f₂‖`. -/
theorem exists_lionsStampacchia_sharp_stability {μ : ℝ} (hμ : 0 < μ)
    (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    IsStampacchiaSol (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ μ • x - f₁) (μ⁻¹ • f₁) ∧
      IsStampacchiaSol (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ μ • x - f₂) (μ⁻¹ • f₂) ∧
      ‖μ⁻¹ • f₁ - μ⁻¹ • f₂‖ = μ⁻¹ * ‖f₁ - f₂‖ := by
  refine ⟨⟨Set.mem_univ _, fun y _ ↦ ?_⟩, ⟨Set.mem_univ _, fun y _ ↦ ?_⟩, ?_⟩
  · simp [smul_smul, mul_inv_cancel₀ hμ.ne']
  · simp [smul_smul, mul_inv_cancel₀ hμ.ne']
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]

/-- Concrete constrained convex minimization witness: on a nonempty closed convex set `C ⊆ H`,
the quadratic objective `f(x) = (1 / 2) * ‖x - c‖ ^ 2` has gradient `x - c`, and its unique
minimizer on `C` is the Hilbert metric projection `P_C(c)`. -/
theorem isMinOn_half_norm_sq_sub_iff_eq_hilbertProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) (c x : H) :
    (x ∈ C ∧ IsMinOn (fun y : H ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) C x) ↔
      x = GameTheory.hilbertProjection C hne hcl.isComplete hconv c := by
  have hconv_f : ConvexOn ℝ C (fun y : H ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := by
    refine ⟨hconv, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcomb : (a • u + b • v) - c = a • (u - c) + b • (v - c) := by
      calc (a • u + b • v) - c
          = (a • u + b • v) - (a + b) • c := by rw [hab, one_smul]
        _ = a • (u - c) + b • (v - c) := by module
    rw [hcomb]
    have htri : ‖a • (u - c) + b • (v - c)‖ ≤ a * ‖u - c‖ + b * ‖v - c‖ := by
      calc ‖a • (u - c) + b • (v - c)‖
          ≤ ‖a • (u - c)‖ + ‖b • (v - c)‖ := norm_add_le _ _
        _ = a * ‖u - c‖ + b * ‖v - c‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • (u - c) + b • (v - c)‖ ^ 2 ≤ (a * ‖u - c‖ + b * ‖v - c‖) ^ 2 := by
      nlinarith [norm_nonneg (a • (u - c) + b • (v - c)), norm_nonneg (u - c), norm_nonneg (v - c)]
    have hjen : (a * ‖u - c‖ + b * ‖v - c‖) ^ 2 ≤ a * ‖u - c‖ ^ 2 + b * ‖v - c‖ ^ 2 := by
      have hdiff :
          a * ‖u - c‖ ^ 2 + b * ‖v - c‖ ^ 2 - (a * ‖u - c‖ + b * ‖v - c‖) ^ 2 =
            a * b * (‖u - c‖ - ‖v - c‖) ^ 2 := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖u - c‖ - ‖v - c‖)]
    nlinarith
  have hgrad : ∀ z ∈ C, HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) (z - c) z := by
    intro z _
    rw [hasGradientAt_iff_hasFDerivAt]
    have hnorm : HasFDerivAt (fun y : H ↦ ‖y - c‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ H (z - c)) z := by
      have h1 : HasFDerivAt (fun y : H ↦ y - c) (ContinuousLinearMap.id ℝ H) z :=
        (hasFDerivAt_id z).sub_const c
      have h2 := h1.inner ℝ h1
      have hfun : (fun y : H ↦ ‖y - c‖ ^ 2) = (fun y : H ↦ ⟪y - c, y - c⟫_ℝ) := by
        ext y; exact (real_inner_self_eq_norm_sq (y - c)).symm
      rw [hfun]
      convert h2 using 1
      ext v
      simp [two_mul, inner_sub_left, inner_sub_right, real_inner_comm]
    have hmul := hnorm.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ext v
    simp
  rw [mem_and_isMinOn_iff_isStampacchiaSol_of_convexOn_hasGradientAt hconv_f hgrad,
    isStampacchiaSol_iff, GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv]
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun y hy ↦ ?_⟩
  · have hy' := h y hy
    have hneg : ⟪c - x, y - x⟫_ℝ = -⟪x - c, y - x⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  · have hy' := h y hy
    have hneg : ⟪x - c, y - x⟫_ℝ = -⟪c - x, y - x⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    linarith

/-- Non-vacuity witness for `dualGapFun` on `Set.Icc (0 : ℝ) 1` with `F = id`: the gap vanishes
at the unique Minty solution `x = 0` and satisfies `1 / 4 ≤ dualGapFun ... 1` (hence `> 0`) at
`x = 1`. -/
theorem dualGapFun_Icc_id_witness :
    dualGapFun (Set.Icc (0 : ℝ) 1) (id : ℝ → ℝ) 0 = 0 ∧
      (1 / 4 : ℝ) ≤ dualGapFun (Set.Icc (0 : ℝ) 1) (id : ℝ → ℝ) 1 ∧
      0 < dualGapFun (Set.Icc (0 : ℝ) 1) (id : ℝ → ℝ) 1 := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hcont : ContinuousOn (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) := continuousOn_id
  refine ⟨?_, ?_⟩
  · rw [dualGapFun_eq_zero_iff_mintySol_of_isCompact hcomp hcont ⟨le_rfl, zero_le_one⟩]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
    simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq]
    positivity
  · have hbdd := bddAbove_dualGapImage_of_isCompact hcomp hcont (1 : ℝ)
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hle := inner_le_dualGapFun (F := (id : ℝ → ℝ)) (x := (1 : ℝ)) hhalf hbdd
    have hval : ⟪(id : ℝ → ℝ) (1 / 2 : ℝ), (1 : ℝ) - (1 / 2 : ℝ)⟫_ℝ = 1 / 4 := by
      simp [RCLike.inner_apply]
      norm_num
    exact ⟨by linarith, by linarith⟩

end Witnesses

end Optimization.StampacchiaMinty
