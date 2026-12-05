/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Order.Compact

/-!
# Ghoussoub's Min-Max Principle on Banach–Finsler Manifolds

This module develops homotopy-stable families of compact sets with extended boundary, genuine
Banach-modeled `C^1`-Finsler manifolds in the sense of Palais, dual cotangent norms of manifold
derivatives, Ghoussoub's general min-max theorem with dual sets, and canonical `C^1`-Finsler
structures on real Banach spaces and product manifolds (including `ℝ × X`). Smooth gnomonic charts
and the `C^1`-Finsler structure on Hilbert operator constraint spheres live in
`PaperLib.Analysis.CalculusOfVariations.ConstraintSphere`.

## Main declarations

* `PaperLib.CalculusOfVariations.IsHomotopyStableFamily`,
  `PaperLib.CalculusOfVariations.admissibleHomotopyComp`,
  `PaperLib.CalculusOfVariations.minimaxLevel`: homotopy-stable families with extended boundary and
  minimax levels.
* `PaperLib.CalculusOfVariations.C1FinslerManifold`,
  `PaperLib.CalculusOfVariations.cotangentNorm`,
  `PaperLib.CalculusOfVariations.dualDerivNorm`: Banach-modeled `C^1`-Finsler manifolds and dual
  derivative norms, with canonical instances on normed spaces and product manifolds.
* `PaperLib.CalculusOfVariations.ghoussoub_minimax`,
  `PaperLib.CalculusOfVariations.ghoussoub_minimax_of_sSup_le_sInf`,
  `PaperLib.CalculusOfVariations.ghoussoub_minimax_exists`,
  `PaperLib.CalculusOfVariations.ghoussoub_minimax_banach`: Ghoussoub's min-max principle with
  dual sets.

## Source correspondence

* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge Tracts in
  Mathematics **107**, Cambridge University Press, 1993, Chapter 3 (Definition 3.1) and Chapter 5
  (Theorem 5.2).
* R. S. Palais, *Lusternik–Schnirelmann theory on Banach manifolds*, Topology **5** (1966),
  115–132, Definition 2.2.

## References

* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge Tracts in
  Mathematics **107**, Cambridge University Press, 1993, Chapter 3 and Chapter 5.
* R. S. Palais, *Lusternik–Schnirelmann theory on Banach manifolds*, Topology **5** (1966),
  115–132.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

universe u v w u' v' w'

public section

namespace PaperLib.CalculusOfVariations

/-! ### Homotopy-stable families with extended boundary and minimax levels -/

section HomotopyStable

variable {X : Type*} [TopologicalSpace X]

/-- A family `ℱ` of subsets of `X` is *homotopy-stable with extended boundary `B`* in the sense of
Ghoussoub if every member is compact and `ℱ` is closed under time-`1` images of continuous
deformations `η : [0, 1] × X → X` starting at the identity and fixing `B` at all times. -/
def IsHomotopyStableFamily (B : Set X) (ℱ : Set (Set X)) : Prop :=
  (∀ A ∈ ℱ, IsCompact A) ∧
    ∀ A ∈ ℱ, ∀ η : C(Icc (0 : ℝ) 1 × X, X),
      (∀ x : X, η (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x) →
      (∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η (t, x) = x) →
      (fun x ↦ η (⟨1, right_mem_Icc.mpr zero_le_one⟩, x)) '' A ∈ ℱ

theorem isHomotopyStableFamily_def (B : Set X) (ℱ : Set (Set X)) :
    IsHomotopyStableFamily B ℱ = ((∀ A ∈ ℱ, IsCompact A) ∧
      ∀ A ∈ ℱ, ∀ η : C(Icc (0 : ℝ) 1 × X, X),
        (∀ x : X, η (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x) →
        (∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η (t, x) = x) →
        (fun x ↦ η (⟨1, right_mem_Icc.mpr zero_le_one⟩, x)) '' A ∈ ℱ) := by rfl

@[grind =]
theorem isHomotopyStableFamily_iff {B : Set X} {ℱ : Set (Set X)} :
    IsHomotopyStableFamily B ℱ ↔ (∀ A ∈ ℱ, IsCompact A) ∧
      ∀ A ∈ ℱ, ∀ η : C(Icc (0 : ℝ) 1 × X, X),
        (∀ x : X, η (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x) →
        (∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η (t, x) = x) →
        (fun x ↦ η (⟨1, right_mem_Icc.mpr zero_le_one⟩, x)) '' A ∈ ℱ := by exact Iff.rfl

/-- Every member of a homotopy-stable family is compact. -/
theorem IsHomotopyStableFamily.isCompact {B : Set X} {ℱ : Set (Set X)}
    (hℱ : IsHomotopyStableFamily B ℱ) {A : Set X} (hA : A ∈ ℱ) : IsCompact A := hℱ.1 A hA

/-- Time-`1` deformation stability of `IsHomotopyStableFamily`. -/
theorem IsHomotopyStableFamily.image_mem {B : Set X} {ℱ : Set (Set X)}
    (hℱ : IsHomotopyStableFamily B ℱ) {A : Set X} (hA : A ∈ ℱ) (η : C(Icc (0 : ℝ) 1 × X, X))
    (h0 : ∀ x : X, η (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x)
    (hB : ∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η (t, x) = x) :
    (fun x ↦ η (⟨1, right_mem_Icc.mpr zero_le_one⟩, x)) '' A ∈ ℱ := hℱ.2 A hA η h0 hB

/-- Enlarging the extended boundary `B₁ ⊆ B₂` preserves homotopy stability. -/
theorem IsHomotopyStableFamily.mono_boundary {B₁ B₂ : Set X} {ℱ : Set (Set X)}
    (hsub : B₁ ⊆ B₂) (hℱ : IsHomotopyStableFamily B₁ ℱ) : IsHomotopyStableFamily B₂ ℱ :=
  ⟨hℱ.1, fun A hA η h0 hB ↦ hℱ.2 A hA η h0 fun t x hx ↦ hB t x (hsub hx)⟩

/-- Pointwise-in-time composition `(t, x) ↦ η₂ (t, η₁ (t, x))` of continuous homotopies. -/
def admissibleHomotopyComp (η₂ η₁ : C(Icc (0 : ℝ) 1 × X, X)) : C(Icc (0 : ℝ) 1 × X, X) where
  toFun p := η₂ (p.1, η₁ p)
  continuous_toFun := η₂.continuous.comp (continuous_fst.prodMk η₁.continuous)

theorem admissibleHomotopyComp_def (η₂ η₁ : C(Icc (0 : ℝ) 1 × X, X)) :
    (admissibleHomotopyComp η₂ η₁ : Icc (0 : ℝ) 1 × X → X) = fun p ↦ η₂ (p.1, η₁ p) := by rfl

@[simp, grind =]
theorem admissibleHomotopyComp_apply (η₂ η₁ : C(Icc (0 : ℝ) 1 × X, X)) (p : Icc (0 : ℝ) 1 × X) :
    admissibleHomotopyComp η₂ η₁ p = η₂ (p.1, η₁ p) := by rfl

/-- Composition of two homotopies starting at the identity also starts at the identity. -/
theorem admissibleHomotopyComp_zero {η₂ η₁ : C(Icc (0 : ℝ) 1 × X, X)}
    (h₂ : ∀ x : X, η₂ (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x)
    (h₁ : ∀ x : X, η₁ (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x) (x : X) :
    admissibleHomotopyComp η₂ η₁ (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x := by
  rw [admissibleHomotopyComp_apply, h₁ x, h₂ x]

/-- Composition of two homotopies fixing `B` also fixes `B` at all times. -/
theorem admissibleHomotopyComp_mem_boundary {B : Set X} {η₂ η₁ : C(Icc (0 : ℝ) 1 × X, X)}
    (h₂ : ∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η₂ (t, x) = x)
    (h₁ : ∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η₁ (t, x) = x)
    (t : Icc (0 : ℝ) 1) {x : X} (hx : x ∈ B) :
    admissibleHomotopyComp η₂ η₁ (t, x) = x := by
  rw [admissibleHomotopyComp_apply, h₁ t x hx, h₂ t x hx]

/-- Closure of `IsHomotopyStableFamily` under composed admissible homotopies. -/
theorem IsHomotopyStableFamily.comp_image_mem {B : Set X} {ℱ : Set (Set X)}
    (hℱ : IsHomotopyStableFamily B ℱ) {A : Set X} (hA : A ∈ ℱ) (η₂ η₁ : C(Icc (0 : ℝ) 1 × X, X))
    (h₂_0 : ∀ x : X, η₂ (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x)
    (h₂_B : ∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η₂ (t, x) = x)
    (h₁_0 : ∀ x : X, η₁ (⟨0, left_mem_Icc.mpr zero_le_one⟩, x) = x)
    (h₁_B : ∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → η₁ (t, x) = x) :
    (fun x ↦ η₂ (⟨1, right_mem_Icc.mpr zero_le_one⟩,
      η₁ (⟨1, right_mem_Icc.mpr zero_le_one⟩, x))) '' A ∈ ℱ :=
  hℱ.image_mem hA (admissibleHomotopyComp η₂ η₁) (admissibleHomotopyComp_zero h₂_0 h₁_0)
    fun t _ hx ↦ admissibleHomotopyComp_mem_boundary h₂_B h₁_B t hx

end HomotopyStable

section MinimaxLevel

/-- The minimax level `inf_{A ∈ ℱ} sup_{x ∈ A} φ(x)` of a real-valued functional `φ` over `ℱ`. -/
noncomputable def minimaxLevel {X : Type*} (φ : X → ℝ) (ℱ : Set (Set X)) : ℝ :=
  sInf ((fun A : Set X ↦ sSup (φ '' A)) '' ℱ)

theorem minimaxLevel_def {X : Type*} (φ : X → ℝ) (ℱ : Set (Set X)) :
    minimaxLevel φ ℱ = sInf ((fun A : Set X ↦ sSup (φ '' A)) '' ℱ) := by rfl

/-- When the family of suprema is bounded below, `minimaxLevel φ ℱ ≤ sSup (φ '' A)` for `A ∈ ℱ`. -/
theorem minimaxLevel_le_of_mem {X : Type*} {φ : X → ℝ} {ℱ : Set (Set X)} {A : Set X}
    (hbdd : BddBelow ((fun A' : Set X ↦ sSup (φ '' A')) '' ℱ)) (hA : A ∈ ℱ) :
    minimaxLevel φ ℱ ≤ sSup (φ '' A) := csInf_le hbdd (mem_image_of_mem _ hA)

/-- Any uniform lower bound on `sSup (φ '' A)` over a nonempty `ℱ` bounds `minimaxLevel φ ℱ`. -/
theorem le_minimaxLevel {X : Type*} {φ : X → ℝ} {ℱ : Set (Set X)} {c : ℝ} (hℱ : ℱ.Nonempty)
    (hc : ∀ A ∈ ℱ, c ≤ sSup (φ '' A)) : c ≤ minimaxLevel φ ℱ :=
  le_csInf (hℱ.image _) <| forall_mem_image.mpr hc

/-- If every `A ∈ ℱ` is compact and meets `F` where continuous `φ` is bounded below by `c`, then
`(fun A ↦ sSup (φ '' A)) '' ℱ` is bounded below by `c`. -/
theorem bddBelow_image_sSup_of_inter_nonempty {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) {ℱ : Set (Set X)} (hK : ∀ A ∈ ℱ, IsCompact A) {F : Set X}
    (hinter : ∀ A ∈ ℱ, (A ∩ F).Nonempty) {c : ℝ} (hc : ∀ y ∈ F, c ≤ φ y) :
    BddBelow ((fun A : Set X ↦ sSup (φ '' A)) '' ℱ) := ⟨c, forall_mem_image.mpr fun A hA ↦ by
  obtain ⟨y, hyA, hyF⟩ := hinter A hA
  exact (hc y hyF).trans (le_csSup ((hK A hA).image hφ).bddAbove (mem_image_of_mem φ hyA))⟩

/-- If `ℱ` is nonempty, every `A ∈ ℱ` is compact and meets `F`, and `c ≤ φ` on `F`, then
`c ≤ minimaxLevel φ ℱ`. -/
theorem le_minimaxLevel_of_inter_nonempty {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) {ℱ : Set (Set X)} (hℱ : ℱ.Nonempty) (hK : ∀ A ∈ ℱ, IsCompact A)
    {F : Set X} (hinter : ∀ A ∈ ℱ, (A ∩ F).Nonempty) {c : ℝ} (hc : ∀ y ∈ F, c ≤ φ y) :
    c ≤ minimaxLevel φ ℱ :=
  le_minimaxLevel hℱ fun A hA ↦ by
    obtain ⟨y, hyA, hyF⟩ := hinter A hA
    exact (hc y hyF).trans (le_csSup ((hK A hA).image hφ).bddAbove (mem_image_of_mem φ hyA))

/-- Every nonempty family `ℱ` whose suprema are bounded below admits a minimizing sequence
in `ℱ`. -/
theorem exists_seq_mem_tendsto_minimaxLevel {X : Type*} {φ : X → ℝ} {ℱ : Set (Set X)}
    (hℱ : ℱ.Nonempty) (hbdd : BddBelow ((fun A : Set X ↦ sSup (φ '' A)) '' ℱ)) :
    ∃ A : ℕ → Set X, (∀ n, A n ∈ ℱ) ∧
      Tendsto (fun n ↦ sSup (φ '' A n)) atTop (𝓝 (minimaxLevel φ ℱ)) := by
  have hstep (n : ℕ) : ∃ A ∈ ℱ, sSup (φ '' A) < minimaxLevel φ ℱ + ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hℱ.image _)
      (lt_add_of_pos_right _ (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
    exact ⟨A, hA, hlt⟩
  choose A hA_mem hA_lt using hstep
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨A, hA_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add h0)
    (fun n ↦ minimaxLevel_le_of_mem hbdd (hA_mem n)) fun n ↦ (hA_lt n).le⟩

end MinimaxLevel

/-! ### Banach-modeled `C^1`-Finsler manifolds and dual cotangent norms -/

section FinslerManifold

/-- A boundaryless Banach-modeled `C^1` metric manifold `X` is a *`C^1`-Finsler manifold* in the
sense of Palais if each tangent fiber `TangentSpace I x` carries a norm `tangentNorm x` that is
locally asymptotically isometric (`k → 1⁺`) to the extended-chart differential and to the metric
distance on `X`. -/
class C1FinslerManifold {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type v) [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X] where
  /-- Pointwise Finsler norm on the tangent fiber `TangentSpace I x`. -/
  tangentNorm : ∀ x : X, TangentSpace I x → ℝ
  /-- Nonnegativity of `tangentNorm x`. -/
  tangentNorm_nonneg : ∀ (x : X) (v : TangentSpace I x), 0 ≤ tangentNorm x v
  /-- Absolute homogeneity of `tangentNorm x` with respect to real scalars. -/
  tangentNorm_smul : ∀ (x : X) (c : ℝ) (v : TangentSpace I x),
    tangentNorm x (c • v) = |c| * tangentNorm x v
  /-- Triangle inequality for `tangentNorm x` on each tangent fiber. -/
  tangentNorm_add_le : ∀ (x : X) (v w : TangentSpace I x),
    tangentNorm x (v + w) ≤ tangentNorm x v + tangentNorm x w
  /-- Definite positivity of `tangentNorm x`. -/
  eq_zero_of_tangentNorm_eq_zero : ∀ (x : X) (v : TangentSpace I x),
    tangentNorm x v = 0 → v = 0
  /-- Local Palais compatibility of `tangentNorm` and `dist` with `extChartAt I x₀`. -/
  eventually_extChartAt_compat : ∀ (x₀ : X) {k : ℝ}, 1 < k →
    ∃ r > 0, Metric.ball x₀ r ⊆ (extChartAt I x₀).source ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ v : TangentSpace I x,
        k⁻¹ * ‖mvfderiv I (extChartAt I x₀) x v‖ ≤ tangentNorm x v ∧
          tangentNorm x v ≤ k * ‖mvfderiv I (extChartAt I x₀) x v‖) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        k⁻¹ * ‖extChartAt I x₀ x - extChartAt I x₀ y‖ ≤ dist x y ∧
          dist x y ≤ k * ‖extChartAt I x₀ x - extChartAt I x₀ y‖)

private lemma eq_of_forall_one_lt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ {k : ℝ}, 1 < k → k⁻¹ * b ≤ a ∧ a ≤ k * b) : a = b := by
  refine le_antisymm ?_ ?_ <;> by_contra! hlt
  · have hk := (h (lt_add_of_pos_right 1 (div_pos (half_pos (sub_pos.mpr hlt))
      (by positivity : 0 < b + 1)))).2
    have h2 : (a - b) / 2 / (b + 1) * b ≤ (a - b) / 2 := (mul_le_mul_of_nonneg_left
      (by linarith) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    rw [add_mul, one_mul] at hk; linarith
  · have hk : 1 < 1 + (b - a) / 2 / (a + 1) :=
      lt_add_of_pos_right 1 (div_pos (half_pos (sub_pos.mpr hlt)) (by positivity))
    have hm := mul_le_mul_of_nonneg_left (h hk).1 (zero_lt_one.trans hk).le
    rw [← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans hk).ne', one_mul, add_mul, one_mul] at hm
    have h2 : (b - a) / 2 / (a + 1) * a ≤ (b - a) / 2 := (mul_le_mul_of_nonneg_left
      (by linarith) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    linarith

section BasicFinsler

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {X : Type v} [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X] [C1FinslerManifold I X]

@[simp, grind =]
theorem tangentNorm_zero (x : X) : C1FinslerManifold.tangentNorm (I := I) x 0 = 0 := by
  simpa using C1FinslerManifold.tangentNorm_smul (I := I) x 0 0

@[simp, grind =]
theorem tangentNorm_neg (x : X) (v : TangentSpace I x) :
    C1FinslerManifold.tangentNorm (I := I) x (-v) = C1FinslerManifold.tangentNorm (I := I) x v := by
  simpa [neg_one_smul] using C1FinslerManifold.tangentNorm_smul (I := I) x (-1) v

omit [I.Boundaryless] [C1FinslerManifold I X] in
private lemma mvfderiv_extChartAt_self_apply (x : X) (v : TangentSpace I x) :
    mvfderiv I (extChartAt I x) x v = tangentSpaceCastModel I x v := by
  change (NormedSpace.fromTangentSpace (extChartAt I x x))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x v) = tangentSpaceCastModel I x v
  rw [mfderiv_extChartAt_self]; rfl

/-- Letting `k → 1⁺` at `x` identifies `tangentNorm x v` with `‖tangentSpaceCastModel I x v‖`. -/
theorem tangentNorm_eq_norm_tangentSpaceCastModel (x : X) (v : TangentSpace I x) :
    C1FinslerManifold.tangentNorm (I := I) x v = ‖tangentSpaceCastModel I x v‖ :=
  eq_of_forall_one_lt_mul_le (C1FinslerManifold.tangentNorm_nonneg x v) (norm_nonneg _)
    fun {k} hk ↦
      let ⟨_, hr, _, htan, _⟩ := C1FinslerManifold.eventually_extChartAt_compat (I := I) x hk
      by simpa only [mvfderiv_extChartAt_self_apply] using htan x (Metric.mem_ball_self hr) v

/-- The *dual cotangent norm* `sup { |α v| : tangentNorm x v ≤ 1 }` of
`α : TangentSpace I x →L[ℝ] ℝ`. -/
noncomputable def cotangentNorm (x : X) (α : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  sSup ((fun v : TangentSpace I x ↦ |α v|) ''
    {v : TangentSpace I x | C1FinslerManifold.tangentNorm (I := I) x v ≤ 1})

theorem cotangentNorm_def (x : X) (α : TangentSpace I x →L[ℝ] ℝ) :
    cotangentNorm I x α = sSup ((fun v : TangentSpace I x ↦ |α v|) ''
      {v : TangentSpace I x | C1FinslerManifold.tangentNorm (I := I) x v ≤ 1}) := by rfl

/-- Identification of `cotangentNorm I x α` with `‖α ∘L (tangentSpaceCastModel I x).symm‖`. -/
theorem cotangentNorm_eq_opNorm_comp_cast (x : X) (α : TangentSpace I x →L[ℝ] ℝ) :
    cotangentNorm I x α = ‖α.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap‖ := by
  set β : E →L[ℝ] ℝ := α.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  have hset : ((fun v : TangentSpace I x ↦ |α v|) ''
      {v : TangentSpace I x | C1FinslerManifold.tangentNorm (I := I) x v ≤ 1}) =
      (fun w : E ↦ |β w|) '' {w : E | ‖w‖ ≤ 1} := by
    ext r; refine ⟨fun ⟨v, hv, h⟩ ↦ ⟨tangentSpaceCastModel I x v, ?_, ?_⟩,
      fun ⟨w, hw, h⟩ ↦ ⟨(tangentSpaceCastModel I x).symm w, ?_, ?_⟩⟩
    · simpa [tangentNorm_eq_norm_tangentSpaceCastModel] using hv
    · simpa [β] using h
    · simpa [tangentNorm_eq_norm_tangentSpaceCastModel] using hw
    · simpa [β] using h
  have hub (w : E) (hw : ‖w‖ ≤ 1) : |β w| ≤ ‖β‖ := (Real.norm_eq_abs _).symm.trans_le
    ((β.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw))
  have hbdd : BddAbove ((fun z : E ↦ |β z|) '' {z : E | ‖z‖ ≤ 1}) :=
    ⟨‖β‖, by rintro _ ⟨z, hz, rfl⟩; exact hub z hz⟩
  have h0 : |β 0| ∈ (fun z : E ↦ |β z|) '' {z : E | ‖z‖ ≤ 1} := ⟨0, by simp, rfl⟩
  rw [cotangentNorm_def, hset]
  refine le_antisymm (csSup_le ⟨|β 0|, h0⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hub w hw))
    (β.opNorm_le_of_unit_norm ((abs_nonneg _).trans (le_csSup hbdd h0)) fun w hw ↦
      Real.norm_eq_abs _ ▸ le_csSup hbdd ⟨w, hw.le, rfl⟩)

/-- Nonnegativity of `PaperLib.CalculusOfVariations.cotangentNorm`. -/
theorem cotangentNorm_nonneg (x : X) (α : TangentSpace I x →L[ℝ] ℝ) : 0 ≤ cotangentNorm I x α := by
  rw [cotangentNorm_eq_opNorm_comp_cast]; exact norm_nonneg _

/-- Fundamental duality bound `|α v| ≤ cotangentNorm I x α * tangentNorm x v`. -/
theorem abs_apply_le_cotangentNorm_mul (x : X) (α : TangentSpace I x →L[ℝ] ℝ)
    (v : TangentSpace I x) :
    |α v| ≤ cotangentNorm I x α * C1FinslerManifold.tangentNorm (I := I) x v := by
  rw [cotangentNorm_eq_opNorm_comp_cast, tangentNorm_eq_norm_tangentSpaceCastModel]
  have hv : α v = (α.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap)
      (tangentSpaceCastModel I x v) := by simp
  rw [hv, ← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _

/-- Whenever `0 < m < cotangentNorm I x α`, there is a unit-Finsler-ball vector `v` along which
`α v < -m`. -/
theorem exists_tangentNorm_le_one_and_apply_lt_neg {x : X} {α : TangentSpace I x →L[ℝ] ℝ}
    {m : ℝ} (hm : 0 < m) (hα : m < cotangentNorm I x α) :
    ∃ v : TangentSpace I x, C1FinslerManifold.tangentNorm (I := I) x v ≤ 1 ∧ α v < -m := by
  rw [cotangentNorm_eq_opNorm_comp_cast] at hα
  set β : E →L[ℝ] ℝ := α.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  by_contra! h; refine hα.not_ge (β.opNorm_le_of_unit_norm hm.le fun w hw ↦ ?_)
  set v : TangentSpace I x := (tangentSpaceCastModel I x).symm w
  have hv_norm : C1FinslerManifold.tangentNorm (I := I) x v ≤ 1 := by
    simpa [v, tangentNorm_eq_norm_tangentSpaceCastModel] using hw.le
  have hneg : -m ≤ -β w := by
    simpa [β, v, map_neg] using h (-v) (by simpa only [tangentNorm_neg] using hv_norm)
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by simpa [β, v] using h v hv_norm, by linarith⟩

/-- The *dual manifold derivative norm* `‖dφ(x)‖_* = cotangentNorm I x (mvfderiv I φ x)`. -/
noncomputable def dualDerivNorm (φ : X → ℝ) (x : X) : ℝ := cotangentNorm I x (mvfderiv I φ x)

theorem dualDerivNorm_def (φ : X → ℝ) (x : X) :
    dualDerivNorm I φ x = cotangentNorm I x (mvfderiv I φ x) := by rfl

/-- Nonnegativity of `PaperLib.CalculusOfVariations.dualDerivNorm`. -/
theorem dualDerivNorm_nonneg (φ : X → ℝ) (x : X) : 0 ≤ dualDerivNorm I φ x :=
  cotangentNorm_nonneg I x _

end BasicFinsler

/-! ### Canonical `C^1`-Finsler structures on Banach spaces and product manifolds -/

section BanachAndProdInstances

/-- Canonical `C^1`-Finsler manifold structure on any real normed space `E` via `𝓘(ℝ, E)`. -/
noncomputable instance instC1FinslerManifoldSelf (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : C1FinslerManifold 𝓘(ℝ, E) E where
  tangentNorm x v := ‖NormedSpace.fromTangentSpace x v‖
  tangentNorm_nonneg _ _ := norm_nonneg _
  tangentNorm_smul _ c v := by rw [map_smul, norm_smul, Real.norm_eq_abs]
  tangentNorm_add_le _ v w := by rw [map_add]; exact norm_add_le _ _
  eq_zero_of_tangentNorm_eq_zero x _ hv :=
    (NormedSpace.fromTangentSpace x).injective (norm_eq_zero.mp hv)
  eventually_extChartAt_compat x₀ {k} hk := by
    have hkinv : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk.le
    refine ⟨1, one_pos, by simp, fun x _ v ↦ ?_, fun x _ y _ ↦ ?_⟩
    · rw [show mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v =
        NormedSpace.fromTangentSpace x v by simp [mvfderiv_eq_fderiv]]
      exact ⟨mul_le_of_le_one_left (norm_nonneg _) hkinv,
        le_mul_of_one_le_left (norm_nonneg _) hk.le⟩
    · simp only [extChartAt_self_eq, dist_eq_norm]
      exact ⟨mul_le_of_le_one_left (norm_nonneg _) hkinv,
        le_mul_of_one_le_left (norm_nonneg _) hk.le⟩

/-- On a real normed space `E`, `dualDerivNorm 𝓘(ℝ, E) φ x` equals `‖fderiv ℝ φ x‖`. -/
@[simp, grind =]
theorem dualDerivNorm_self_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x : E) : dualDerivNorm 𝓘(ℝ, E) φ x = ‖fderiv ℝ φ x‖ := by
  rw [dualDerivNorm_def, cotangentNorm_eq_opNorm_comp_cast, mvfderiv_eq_fderiv]; rfl

section ProdManifold

variable {E₁ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type w} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {E₂ : Type u'} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type w'} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]

/-- Canonical `ℓ^∞` (`max`) `C^1`-Finsler structure on `X₁ × X₂` (including `ℝ × X`). -/
noncomputable instance instC1FinslerManifoldProd (X₁ : Type v) [MetricSpace X₁]
    [ChartedSpace H₁ X₁] [IsManifold I₁ 1 X₁] [C1FinslerManifold I₁ X₁]
    (X₂ : Type v') [MetricSpace X₂] [ChartedSpace H₂ X₂] [IsManifold I₂ 1 X₂]
    [C1FinslerManifold I₂ X₂] : C1FinslerManifold (I₁.prod I₂) (X₁ × X₂) where
  tangentNorm p v :=
    max (C1FinslerManifold.tangentNorm (I := I₁) p.1 (mfderiv (I₁.prod I₂) I₁ Prod.fst p v))
        (C1FinslerManifold.tangentNorm (I := I₂) p.2 (mfderiv (I₁.prod I₂) I₂ Prod.snd p v))
  tangentNorm_nonneg p _ := le_max_of_le_left (C1FinslerManifold.tangentNorm_nonneg p.1 _)
  tangentNorm_smul p c v := by
    rw [map_smul, map_smul, C1FinslerManifold.tangentNorm_smul,
      C1FinslerManifold.tangentNorm_smul, ← mul_max_of_nonneg _ _ (abs_nonneg c)]
  tangentNorm_add_le p v w := by
    rw [map_add, map_add]
    exact max_le ((C1FinslerManifold.tangentNorm_add_le p.1 _ _).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((C1FinslerManifold.tangentNorm_add_le p.2 _ _).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  eq_zero_of_tangentNorm_eq_zero p v hv := by
    have hle := max_le_iff.mp hv.le
    have h₁ := C1FinslerManifold.eq_zero_of_tangentNorm_eq_zero p.1 _
      (le_antisymm hle.1 (C1FinslerManifold.tangentNorm_nonneg p.1 _))
    have h₂ := C1FinslerManifold.eq_zero_of_tangentNorm_eq_zero p.2 _
      (le_antisymm hle.2 (C1FinslerManifold.tangentNorm_nonneg p.2 _))
    rw [mfderiv_fst] at h₁; rw [mfderiv_snd] at h₂
    exact (tangentSpaceCastModel (I₁.prod I₂) p).injective (Prod.ext h₁ h₂)
  eventually_extChartAt_compat p₀ {k} hk := by
    obtain ⟨r₁, hr₁, hsub₁, htan₁, hdist₁⟩ :=
      C1FinslerManifold.eventually_extChartAt_compat (I := I₁) p₀.1 hk
    obtain ⟨r₂, hr₂, hsub₂, htan₂, hdist₂⟩ :=
      C1FinslerManifold.eventually_extChartAt_compat (I := I₂) p₀.2 hk
    have hk_pos : 0 ≤ k := (zero_lt_one.trans hk).le; have hki : 0 ≤ k⁻¹ := inv_nonneg.mpr hk_pos
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun p hp ↦ ?_, fun p hp v ↦ ?_, fun p hp q hq ↦ ?_⟩
    · simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp; rw [extChartAt_prod]
      exact ⟨hsub₁ (hp.1.trans_le (min_le_left _ _)), hsub₂ (hp.2.trans_le (min_le_right _ _))⟩
    · simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      have hp₁ : p.1 ∈ Metric.ball p₀.1 r₁ := hp.1.trans_le (min_le_left _ _)
      have hp₂ : p.2 ∈ Metric.ball p₀.2 r₂ := hp.2.trans_le (min_le_right _ _)
      have hd₁ := mdifferentiableAt_extChartAt (I := I₁) (by simpa using hsub₁ hp₁)
      have hd₂ := mdifferentiableAt_extChartAt (I := I₂) (by simpa using hsub₂ hp₂)
      have hmv_eq : mvfderiv (I₁.prod I₂) (extChartAt (I₁.prod I₂) p₀) p v =
          (mvfderiv I₁ (extChartAt I₁ p₀.1) p.1 (mfderiv (I₁.prod I₂) I₁ Prod.fst p v),
            mvfderiv I₂ (extChartAt I₂ p₀.2) p.2 (mfderiv (I₁.prod I₂) I₂ Prod.snd p v)) := by
        rw [show (extChartAt (I₁.prod I₂) p₀ : X₁ × X₂ → E₁ × E₂) =
            fun q ↦ (extChartAt I₁ p₀.1 q.1, extChartAt I₂ p₀.2 q.2) from by ext q <;> simp]
        have hpm : HasMFDerivAt (I₁.prod I₂) 𝓘(ℝ, E₁ × E₂)
            (fun q : X₁ × X₂ ↦ (extChartAt I₁ p₀.1 q.1, extChartAt I₂ p₀.2 q.2)) p
            ((mfderiv (I₁.prod I₂) 𝓘(ℝ, E₁) (fun q ↦ extChartAt I₁ p₀.1 q.1) p).prod
              (mfderiv (I₁.prod I₂) 𝓘(ℝ, E₂) (fun q ↦ extChartAt I₂ p₀.2 q.2) p)) := by
          rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
          exact (hd₁.comp p mdifferentiableAt_fst).hasMFDerivAt.prodMk
            (hd₂.comp p mdifferentiableAt_snd).hasMFDerivAt
        rw [← mvfderiv_comp_apply p hd₁ (mdifferentiableAt_fst (I := I₁) (I' := I₂)) v,
          ← mvfderiv_comp_apply p hd₂ (mdifferentiableAt_snd (I := I₁) (I' := I₂)) v]
        simp only [mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply, hpm.mfderiv]; rfl
      rw [hmv_eq, Prod.norm_mk, mul_max_of_nonneg _ _ hki, mul_max_of_nonneg _ _ hk_pos]
      exact ⟨max_le_max (htan₁ p.1 hp₁ _).1 (htan₂ p.2 hp₂ _).1,
        max_le_max (htan₁ p.1 hp₁ _).2 (htan₂ p.2 hp₂ _).2⟩
    · simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp hq
      have hb₁ := hdist₁ p.1 (hp.1.trans_le (min_le_left _ _)) q.1 (hq.1.trans_le (min_le_left _ _))
      have hb₂ :=
        hdist₂ p.2 (hp.2.trans_le (min_le_right _ _)) q.2 (hq.2.trans_le (min_le_right _ _))
      rw [show ‖extChartAt (I₁.prod I₂) p₀ p - extChartAt (I₁.prod I₂) p₀ q‖ =
          max ‖extChartAt I₁ p₀.1 p.1 - extChartAt I₁ p₀.1 q.1‖
            ‖extChartAt I₂ p₀.2 p.2 - extChartAt I₂ p₀.2 q.2‖ by simp [Prod.norm_def],
        Prod.dist_eq, mul_max_of_nonneg _ _ hki, mul_max_of_nonneg _ _ hk_pos]
      exact ⟨max_le_max hb₁.1 hb₂.1, max_le_max hb₁.2 hb₂.2⟩

/-- On `X₁ × X₂`, `cotangentNorm` is the `ℓ^1` sum of the partial cotangent norms. -/
theorem cotangentNorm_prod_eq {X₁ : Type v} [MetricSpace X₁] [ChartedSpace H₁ X₁]
    [IsManifold I₁ 1 X₁] [C1FinslerManifold I₁ X₁] {X₂ : Type v'} [MetricSpace X₂]
    [ChartedSpace H₂ X₂] [IsManifold I₂ 1 X₂] [C1FinslerManifold I₂ X₂] (p : X₁ × X₂)
    (α : TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) :
    cotangentNorm (I₁.prod I₂) p α =
      cotangentNorm I₁ p.1 (α.comp ((ContinuousLinearMap.id ℝ (TangentSpace I₁ p.1)).prod
          (0 : TangentSpace I₁ p.1 →L[ℝ] TangentSpace I₂ p.2))) +
        cotangentNorm I₂ p.2 (α.comp ((0 : TangentSpace I₂ p.2 →L[ℝ] TangentSpace I₁ p.1).prod
          (ContinuousLinearMap.id ℝ (TangentSpace I₂ p.2)))) := by
  simp only [cotangentNorm_eq_opNorm_comp_cast]
  let ι₁ : TangentSpace I₁ p.1 →L[ℝ] TangentSpace (I₁.prod I₂) p :=
    (ContinuousLinearMap.id ℝ _).prod 0
  let ι₂ : TangentSpace I₂ p.2 →L[ℝ] TangentSpace (I₁.prod I₂) p :=
    (0 : TangentSpace I₂ p.2 →L[ℝ] _).prod (ContinuousLinearMap.id ℝ _)
  let β₁ := (α.comp ι₁).comp (tangentSpaceCastModel I₁ p.1).symm.toContinuousLinearMap
  let β₂ := (α.comp ι₂).comp (tangentSpaceCastModel I₂ p.2).symm.toContinuousLinearMap
  let β := α.comp (tangentSpaceCastModel (I₁.prod I₂) p).symm.toContinuousLinearMap
  change ‖β‖ = ‖β₁‖ + ‖β₂‖
  have hβ (w : E₁ × E₂) : β w = β₁ w.1 + β₂ w.2 := by
    have hd : (tangentSpaceCastModel (I₁.prod I₂) p).symm w =
        ι₁ ((tangentSpaceCastModel I₁ p.1).symm w.1) +
        ι₂ ((tangentSpaceCastModel I₂ p.2).symm w.2) :=
      (tangentSpaceCastModel (I₁.prod I₂) p).injective <|
        Prod.ext (add_zero _).symm (zero_add _).symm
    change α ((tangentSpaceCastModel (I₁.prod I₂) p).symm w) = _; rw [hd, map_add]; rfl
  refine le_antisymm (β.opNorm_le_bound (by positivity) fun w ↦ ?_) ?_
  · rw [hβ]; exact (norm_add_le _ _).trans <| ((add_le_add (β₁.le_opNorm w.1)
      (β₂.le_opNorm w.2)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ‖w.1‖ ‖w.2‖) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right ‖w.1‖ ‖w.2‖) (norm_nonneg _)))).trans_eq
      (add_mul _ _ _).symm
  · have hpair {w₁ : E₁} (hw₁ : ‖w₁‖ ≤ 1) {w₂ : E₂} (hw₂ : ‖w₂‖ ≤ 1) :
        ‖β₁ w₁‖ + ‖β₂ w₂‖ ≤ ‖β‖ := by
      have hb {u₁ : E₁} (hu₁ : ‖u₁‖ ≤ 1) {u₂ : E₂} (hu₂ : ‖u₂‖ ≤ 1) : |β₁ u₁ + β₂ u₂| ≤ ‖β‖ := by
        simpa [hβ, Real.norm_eq_abs] using (β.le_opNorm (u₁, u₂)).trans
          (mul_le_of_le_one_right (norm_nonneg _) (max_le hu₁ hu₂))
      have hpp := hb hw₁ hw₂; have hpm := hb hw₁ (by simpa using hw₂ : ‖-w₂‖ ≤ 1)
      simp only [map_neg, Real.norm_eq_abs] at hpm ⊢
      rcases abs_cases (β₁ w₁) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (β₂ w₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [(abs_le.mp hpp).1, (abs_le.mp hpp).2, (abs_le.mp hpm).1, (abs_le.mp hpm).2]
    have h₂_le : ‖β₂‖ ≤ ‖β‖ := β₂.opNorm_le_of_unit_norm (norm_nonneg _) fun w₂ hw₂ ↦ by
      simpa using hpair (w₁ := 0) (by simp) hw₂.le
    refine le_of_sub_nonneg (sub_nonneg.mpr ?_); rw [← le_sub_iff_add_le]
    refine β₁.opNorm_le_of_unit_norm (sub_nonneg.mpr h₂_le) fun w₁ hw₁ ↦ ?_
    have h₂_sub := β₂.opNorm_le_of_unit_norm
      (sub_nonneg.mpr <| by simpa using hpair hw₁.le (w₂ := 0) (by simp))
      fun w₂ hw₂ ↦ le_sub_iff_add_le'.mpr (hpair hw₁.le hw₂.le)
    linarith

/-- Decomposition of `dualDerivNorm` on `X₁ × X₂` into partial manifold derivative norms. -/
theorem dualDerivNorm_prod_eq {X₁ : Type v} [MetricSpace X₁] [ChartedSpace H₁ X₁]
    [IsManifold I₁ 1 X₁] [C1FinslerManifold I₁ X₁] {X₂ : Type v'} [MetricSpace X₂]
    [ChartedSpace H₂ X₂] [IsManifold I₂ 1 X₂] [C1FinslerManifold I₂ X₂]
    {ψ : X₁ × X₂ → ℝ} {p : X₁ × X₂} (hψ : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, ℝ) ψ p) :
    dualDerivNorm (I₁.prod I₂) ψ p =
      dualDerivNorm I₁ (fun x₁ ↦ ψ (x₁, p.2)) p.1 +
        dualDerivNorm I₂ (fun x₂ ↦ ψ (p.1, x₂)) p.2 := by
  rw [dualDerivNorm_def, cotangentNorm_prod_eq, dualDerivNorm_def, dualDerivNorm_def]
  have hmk₁ : HasMFDerivAt I₁ (I₁.prod I₂) (fun x₁ : X₁ ↦ (x₁, p.2)) p.1
      ((ContinuousLinearMap.id ℝ _).prod (0 : TangentSpace I₁ p.1 →L[ℝ] TangentSpace I₂ p.2)) :=
    (hasMFDerivAt_id (I := I₁) p.1).prodMk (hasMFDerivAt_const (I := I₁) (I' := I₂) p.2 p.1)
  have hmk₂ : HasMFDerivAt I₂ (I₁.prod I₂) (fun x₂ : X₂ ↦ (p.1, x₂)) p.2
      ((0 : TangentSpace I₂ p.2 →L[ℝ] TangentSpace I₁ p.1).prod (ContinuousLinearMap.id ℝ _)) :=
    (hasMFDerivAt_const (I := I₂) (I' := I₁) p.1 p.2).prodMk (hasMFDerivAt_id (I := I₂) p.2)
  have hc₁ := mvfderiv_comp p.1 (I' := I₁) (I := I₁.prod I₂)
    (by simpa using hψ) hmk₁.mdifferentiableAt
  have hc₂ := mvfderiv_comp p.2 (I' := I₂) (I := I₁.prod I₂)
    (by simpa using hψ) hmk₂.mdifferentiableAt
  rw [hmk₁.mfderiv] at hc₁; rw [hmk₂.mfderiv] at hc₂; rw [hc₁.symm, hc₂.symm]; rfl

end ProdManifold

/-- Exact formula for `dualDerivNorm` on `ℝ × X`. -/
theorem dualDerivNorm_real_prod_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {X : Type v} [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X] [C1FinslerManifold I X]
    {ψ : ℝ × X → ℝ} {s : ℝ} {x : X}
    (hψ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ψ (s, x)) :
    dualDerivNorm (𝓘(ℝ, ℝ).prod I) ψ (s, x) =
      |deriv (fun t : ℝ ↦ ψ (t, x)) s| + dualDerivNorm I (fun y : X ↦ ψ (s, y)) x := by
  rw [dualDerivNorm_prod_eq 𝓘(ℝ, ℝ) I hψ, dualDerivNorm_self_eq,
    ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]

end BanachAndProdInstances

end FinslerManifold

/-! ### Ghoussoub's min-max principle with dual sets -/

section GhoussoubMinimax

private abbrev unitIccZero : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩

private abbrev unitIccOne : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩

@[ext]
private structure BoundedHomotopy {X : Type v} [MetricSpace X] (B : Set X) where
  toContinuousMap : C(Icc (0 : ℝ) 1 × X, X)
  bdd_disp : ∃ C : ℝ, ∀ p : Icc (0 : ℝ) 1 × X, dist (toContinuousMap p) p.2 ≤ C
  map_zero : ∀ x : X, toContinuousMap (unitIccZero, x) = x
  map_mem_boundary : ∀ (t : Icc (0 : ℝ) 1) (x : X), x ∈ B → toContinuousMap (t, x) = x

private lemma bddAbove_dist_range {X : Type v} [MetricSpace X] {B : Set X}
    (η₁ η₂ : BoundedHomotopy B) : BddAbove (range fun p : Icc (0 : ℝ) 1 × X ↦
      dist (η₁.toContinuousMap p) (η₂.toContinuousMap p)) :=
  let ⟨C₁, hC₁⟩ := η₁.bdd_disp; let ⟨C₂, hC₂⟩ := η₂.bdd_disp
  ⟨C₁ + C₂, forall_mem_range.mpr fun p ↦ by
    have htri := dist_triangle (η₁.toContinuousMap p) p.2 (η₂.toContinuousMap p)
    rw [dist_comm p.2] at htri; linarith [hC₁ p, hC₂ p]⟩

private noncomputable instance instMetricSpaceBoundedHomotopy {X : Type v} [MetricSpace X]
    {B : Set X} : MetricSpace (BoundedHomotopy B) where
  dist η₁ η₂ := sSup (range fun p : Icc (0 : ℝ) 1 × X ↦
    dist (η₁.toContinuousMap p) (η₂.toContinuousMap p))
  dist_self η := by
    rcases isEmpty_or_nonempty X with hX | hne
    · have : IsEmpty (Icc (0 : ℝ) 1 × X) := ⟨fun p ↦ hX.false p.2⟩
      simp [Set.range_eq_empty, Real.sSup_empty]
    · have : Nonempty (Icc (0 : ℝ) 1 × X) := hne.map (unitIccZero, ·)
      rw [show (range fun p : Icc (0 : ℝ) 1 × X ↦
        dist (η.toContinuousMap p) (η.toContinuousMap p)) = {0} from by ext; simp, csSup_singleton]
  dist_comm η₁ η₂ := by congr 1; ext r; simp only [mem_range, dist_comm]
  dist_triangle η₁ η₂ η₃ := by
    rcases isEmpty_or_nonempty X with hX | hne
    · have : IsEmpty (Icc (0 : ℝ) 1 × X) := ⟨fun p ↦ hX.false p.2⟩
      simp [Set.range_eq_empty, Real.sSup_empty]
    · have : Nonempty (Icc (0 : ℝ) 1 × X) := hne.map (unitIccZero, ·)
      exact csSup_le (range_nonempty _) (forall_mem_range.mpr fun p ↦ (dist_triangle _
        (η₂.toContinuousMap p) _).trans (add_le_add (le_csSup (bddAbove_dist_range η₁ η₂)
          (mem_range_self p)) (le_csSup (bddAbove_dist_range η₂ η₃) (mem_range_self p))))
  eq_of_dist_eq_zero {η₁ η₂} h0 := by
    ext1; ext p
    exact dist_le_zero.mp ((le_csSup (bddAbove_dist_range η₁ η₂) (mem_range_self p)).trans_eq h0)

private lemma dist_boundedHomotopy_apply_le {X : Type v} [MetricSpace X] {B : Set X}
    (η₁ η₂ : BoundedHomotopy B) (p : Icc (0 : ℝ) 1 × X) :
    dist (η₁.toContinuousMap p) (η₂.toContinuousMap p) ≤ dist η₁ η₂ :=
  le_csSup (bddAbove_dist_range η₁ η₂) (mem_range_self p)

private lemma dist_boundedHomotopy_le_iff {X : Type v} [MetricSpace X] {B : Set X}
    {η₁ η₂ : BoundedHomotopy B} {C : ℝ} (hC : 0 ≤ C) :
    dist η₁ η₂ ≤ C ↔ ∀ p : Icc (0 : ℝ) 1 × X,
      dist (η₁.toContinuousMap p) (η₂.toContinuousMap p) ≤ C := by
  refine ⟨fun h p ↦ (dist_boundedHomotopy_apply_le η₁ η₂ p).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hne
  · have : IsEmpty (Icc (0 : ℝ) 1 × X) := ⟨fun p ↦ hX.false p.2⟩
    change sSup (range _) ≤ C; rw [Set.range_eq_empty, Real.sSup_empty]; exact hC
  · have : Nonempty (Icc (0 : ℝ) 1 × X) := hne.map (unitIccZero, ·)
    exact csSup_le (range_nonempty _) (forall_mem_range.mpr h)

private noncomputable instance instCompleteSpaceBoundedHomotopy {X : Type v} [MetricSpace X]
    [CompleteSpace X] {B : Set X} : CompleteSpace (BoundedHomotopy B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose lim hlim using fun p ↦ cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ (dist_boundedHomotopy_apply_le (u m) (u n) p).trans_lt (hN m hm n hn)⟩)
  have hunif {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, ∀ p,
      dist ((u m).toContinuousMap p) (lim p) ≤ ε :=
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    ⟨N, fun m hm p ↦ le_of_tendsto (tendsto_const_nhds.dist (hlim p)) (eventually_atTop.mpr
      ⟨N, fun n hn ↦ (dist_boundedHomotopy_apply_le _ _ p).trans (hN m hm n hn).le⟩)⟩
  have hcont : Continuous lim := Metric.continuous_iff.mpr fun p₀ ε hε ↦ by
    obtain ⟨N, hN⟩ := hunif (by positivity : 0 < ε / 3)
    obtain ⟨δ, hδ, hcN⟩ := Metric.continuousAt_iff.mp
      (u N).toContinuousMap.continuous.continuousAt (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩; have h₁ := hN N le_rfl p; rw [dist_comm] at h₁
    linarith [hcN hp, hN N le_rfl p₀,
      dist_triangle4 (lim p) ((u N).toContinuousMap p) ((u N).toContinuousMap p₀) (lim p₀)]
  obtain ⟨N₀, hN₀⟩ := hunif one_pos; obtain ⟨C₀, hC₀⟩ := (u N₀).bdd_disp
  refine ⟨⟨⟨lim, hcont⟩, ⟨C₀ + 1, fun p ↦ by
      dsimp only [ContinuousMap.coe_mk]; have h₁ := hN₀ N₀ le_rfl p; rw [dist_comm] at h₁
      linarith [hC₀ p, dist_triangle (lim p) ((u N₀).toContinuousMap p) p.2]⟩,
    fun x ↦ tendsto_nhds_unique (hlim (unitIccZero, x))
      (by simpa only [(u _).map_zero x] using tendsto_const_nhds),
    fun t x hx ↦ tendsto_nhds_unique (hlim (t, x))
      (by simpa only [(u _).map_mem_boundary t x hx] using tendsto_const_nhds)⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := hunif (half_pos hε)
      ⟨N, fun m hm ↦ ((dist_boundedHomotopy_le_iff (half_pos hε).le).mpr (hN m hm)).trans_lt
        (half_lt_self hε)⟩⟩

private def boundedHomotopyId {X : Type v} [MetricSpace X] (B : Set X) : BoundedHomotopy B :=
  ⟨⟨Prod.snd, continuous_snd⟩, ⟨0, fun _ ↦ by simp⟩, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

private noncomputable def boundaryCutoff {X : Type v} [MetricSpace X] (B : Set X) (x : X) : ℝ := by
  classical exact if B = ∅ then 1 else min 1 (Metric.infDist x B)

private lemma boundaryCutoff_le_one {X : Type v} [MetricSpace X] (B : Set X) (x : X) :
    boundaryCutoff B x ≤ 1 := by
  classical dsimp only [boundaryCutoff]; split_ifs; exacts [le_rfl, min_le_left _ _]

private lemma boundaryCutoff_eq_zero_of_mem {X : Type v} [MetricSpace X] {B : Set X} {x : X}
    (hx : x ∈ B) : boundaryCutoff B x = 0 := by
  classical simp [boundaryCutoff, nonempty_iff_ne_empty.mp ⟨x, hx⟩, Metric.infDist_zero_of_mem hx]

private lemma boundaryCutoff_pos_of_notMem {X : Type v} [MetricSpace X] {B : Set X}
    (hB : IsClosed B) {x : X} (hx : x ∉ B) : 0 < boundaryCutoff B x := by
  classical dsimp only [boundaryCutoff]; split_ifs with h_emp
  · exact one_pos
  · exact lt_min one_pos ((hB.notMem_iff_infDist_pos (nonempty_iff_ne_empty.mpr h_emp)).mp hx)

private lemma abs_boundaryCutoff_sub_le {X : Type v} [MetricSpace X] (B : Set X) (x y : X) :
    |boundaryCutoff B x - boundaryCutoff B y| ≤ dist x y := by
  classical dsimp only [boundaryCutoff]; split_ifs; · simp
  have haux (a b : X) : min 1 (Metric.infDist a B) ≤ min 1 (Metric.infDist b B) + dist a b := by
    rcases le_total 1 (Metric.infDist b B) with h1 | h2
    · rw [min_eq_left h1]; exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
    · rw [min_eq_right h2]; exact (min_le_right _ _).trans Metric.infDist_le_infDist_add_dist
  exact abs_le.mpr ⟨by have := haux y x; rw [dist_comm] at this; linarith, by linarith [haux x y]⟩

private lemma continuous_boundaryCutoff {X : Type v} [MetricSpace X] (B : Set X) :
    Continuous (boundaryCutoff B) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun {y} hy ↦ by
    rw [Real.dist_eq]; exact (abs_boundaryCutoff_sub_le B y x).trans_lt hy⟩

private lemma continuous_finset_sum_real {X : Type v} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section LocalChartDescent

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {X : Type v} [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X] [C1FinslerManifold I X]

private lemma exists_local_chart_descent {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {B : Set X} (hB : IsClosed B) {ε : ℝ} (hε : 0 < ε) {y : X} (hyB : y ∉ B)
    (hderiv : 8 * ε < dualDerivNorm I φ y) :
    ∃ (r τ : ℝ) (w : E), 0 < r ∧ 0 < τ ∧
      Metric.ball y (2 * r) ⊆ (extChartAt I y).source ∩ Bᶜ ∧
      ∀ z ∈ Metric.ball y (2 * r), ∀ s ∈ Icc (0 : ℝ) τ,
        extChartAt I y z + s • w ∈ (extChartAt I y).target ∧
          dist ((extChartAt I y).symm (extChartAt I y z + s • w)) z ≤ (5 / 4) * s ∧
          φ ((extChartAt I y).symm (extChartAt I y z + s • w)) ≤ φ z - 6 * ε * s := by
  set ψ := extChartAt I y; set u₀ : E := ψ y
  obtain ⟨v, hv_norm, hv_lt⟩ :=
    exists_tangentNorm_le_one_and_apply_lt_neg I (by positivity : 0 < 8 * ε) hderiv
  set w : E := mvfderiv I ψ y v
  obtain ⟨r₀, hr₀, hsub₀, htan₀, hdist₀⟩ :=
    C1FinslerManifold.eventually_extChartAt_compat (I := I) y (k := 10 / 9) (by norm_num)
  have hw_norm : ‖w‖ ≤ 10 / 9 := by linarith [(htan₀ y (Metric.mem_ball_self hr₀) v).1, hv_norm]
  obtain ⟨rB, hrB, hballB⟩ := Metric.isOpen_iff.mp hB.isOpen_compl y hyB
  set g : E → ℝ := φ ∘ ψ.symm
  have hg_c1 : ContDiffOn ℝ 1 g ψ.target :=
    (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm y)).contDiffOn
  have hu₀_mem : u₀ ∈ ψ.target := mem_extChartAt_target y
  have hψ_open : IsOpen ψ.target := isOpen_extChartAt_target y
  have hg_diff_u₀ : DifferentiableAt ℝ g u₀ :=
    (hg_c1.contDiffAt (hψ_open.mem_nhds hu₀_mem)).differentiableAt one_ne_zero
  have hfderiv_u₀ : (fderiv ℝ g u₀) w < -8 * ε := by
    have hmf := (hg_diff_u₀.hasFDerivAt.hasMFDerivAt.comp y
      (mdifferentiableAt_extChartAt (mem_chart_source H y)).hasMFDerivAt).congr_of_eventuallyEq
      (by filter_upwards [extChartAt_source_mem_nhds (I := I) y] with z hz
          exact (congrArg φ ((extChartAt I y).left_inv hz)).symm)
    have hrew : mvfderiv I φ y v = (fderiv ℝ g u₀) w := by
      change (NormedSpace.fromTangentSpace (φ y)) (mfderiv I 𝓘(ℝ, ℝ) φ y v) =
        (fderiv ℝ g u₀) ((NormedSpace.fromTangentSpace (ψ y)) (mfderiv I 𝓘(ℝ, E) ψ y v))
      rw [hmf.mfderiv]; rfl
    linarith [hv_lt]
  have hcont_fd : ContinuousAt (fun u ↦ (fderiv ℝ g u) w) u₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_continuousOn
      (hg_c1.continuousOn_fderiv_of_isOpen hψ_open le_rfl)).continuousAt (hψ_open.mem_nhds hu₀_mem)
  obtain ⟨ρ₁, hρ₁, hball_ρ₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem (hψ_open.mem_nhds hu₀_mem)
      (hcont_fd.eventually (gt_mem_nhds (by linarith : (fderiv ℝ g u₀) w < -7 * ε))))
  set R₁ : ℝ := min (r₀ / 2) (rB / 2)
  obtain ⟨ρ₂, hρ₂, hball_ρ₂⟩ := Metric.mem_nhds_iff.mp
    (extChartAt_image_nhds_mem_nhds_of_boundaryless (I := I)
      (Metric.ball_mem_nhds y (lt_min (half_pos hr₀) (half_pos hrB))))
  set ρ : ℝ := min ρ₁ ρ₂; have hρ_pos : 0 < ρ := lt_min hρ₁ hρ₂
  refine ⟨min (R₁ / 3) (9 * ρ / 40), 9 * ρ / 25, w, by positivity, by positivity, fun z hz ↦ ?_,
    fun z hz s hs ↦ ?_⟩
  · rw [Metric.mem_ball] at hz
    exact ⟨hsub₀ (Metric.mem_ball.mpr
        (by linarith [min_le_left (R₁ / 3) (9 * ρ / 40), min_le_left (r₀ / 2) (rB / 2)])),
      hballB (Metric.mem_ball.mpr
        (by linarith [min_le_left (R₁ / 3) (9 * ρ / 40), min_le_right (r₀ / 2) (rB / 2)]))⟩
  · have hz_r₀ : z ∈ Metric.ball y r₀ := Metric.mem_ball.mpr (by
      rw [Metric.mem_ball] at hz
      linarith [min_le_left (R₁ / 3) (9 * ρ / 40), min_le_left (r₀ / 2) (rB / 2)])
    have hψz_dist : ‖ψ z - u₀‖ < ρ / 2 := by
      have hd := (hdist₀ z hz_r₀ y (Metric.mem_ball_self hr₀)).1
      rw [Metric.mem_ball] at hz; linarith [min_le_right (R₁ / 3) (9 * ρ / 40)]
    have hsw_norm : ∀ θ ∈ Icc (0 : ℝ) s, ‖ψ z + θ • w - u₀‖ < ρ := fun θ hθ ↦ by
      have hθw : ‖θ • w‖ ≤ 2 * ρ / 5 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        nlinarith [hw_norm, hθ.1, hθ.2.trans hs.2, hρ_pos]
      linarith [show ‖ψ z + θ • w - u₀‖ ≤ ‖ψ z - u₀‖ + ‖θ • w‖ by
        simpa only [add_sub_right_comm] using norm_add_le (ψ z - u₀) (θ • w)]
    have hus_ρ : ψ z + s • w ∈ Metric.ball u₀ ρ :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hsw_norm s ⟨hs.1, le_rfl⟩)
    obtain ⟨z', hz'_R₁, hz'_eq⟩ := hball_ρ₂ (Metric.ball_subset_ball (min_le_right _ _) hus_ρ)
    have hz'_r₀ : z' ∈ Metric.ball y r₀ := by
      rw [Metric.mem_ball] at hz'_R₁ ⊢; linarith [min_le_left (r₀ / 2) (rB / 2)]
    refine ⟨(hball_ρ₁ _ (Metric.ball_subset_ball (min_le_left _ _) hus_ρ)).1, ?_, ?_⟩
    · rw [show ψ.symm (ψ z + s • w) = z' by rw [← hz'_eq]; exact ψ.left_inv (hsub₀ hz'_r₀)]
      have hd := (hdist₀ z' hz'_r₀ z hz_r₀).2
      rw [hz'_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hd
      nlinarith [hw_norm, hs.1]
    · set γ : ℝ → E := fun θ ↦ ψ z + θ • w
      have hγ_ball : ∀ θ ∈ Icc (0 : ℝ) s, γ θ ∈ Metric.ball u₀ ρ₁ := fun θ hθ ↦
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hsw_norm θ hθ).trans_le (min_le_left _ _))
      have hf_diff : ∀ θ ∈ Icc (0 : ℝ) s, HasDerivAt (g ∘ γ) ((fderiv ℝ g (γ θ)) w) θ :=
        fun θ hθ ↦ ((hg_c1.contDiffAt (hψ_open.mem_nhds
          (hball_ρ₁ _ (hγ_ball θ hθ)).1)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
          θ (by simpa only [id_eq, one_smul] using ((hasDerivAt_id θ).smul_const w).const_add (ψ z))
      have hmvt := (convex_Icc (0 : ℝ) s).image_sub_le_mul_sub_of_deriv_le
        (fun θ hθ ↦ (hf_diff θ hθ).continuousAt.continuousWithinAt)
        (fun θ hθ ↦ (hf_diff θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
        (fun θ hθ ↦ by
          rw [(hf_diff θ (interior_subset hθ)).deriv]
          exact (hball_ρ₁ _ (hγ_ball θ (interior_subset hθ))).2.le)
        0 (left_mem_Icc.mpr hs.1) s (right_mem_Icc.mpr hs.1) hs.1
      have hg0 : (g ∘ γ) 0 = φ z := by
        change φ (ψ.symm (ψ z + (0 : ℝ) • w)) = φ z
        rw [zero_smul, add_zero, ψ.left_inv (hsub₀ hz_r₀)]
      change φ (ψ.symm (ψ z + s • w)) ≤ _; rw [show (g ∘ γ) s = φ (ψ.symm (ψ z + s • w)) from rfl,
        hg0, sub_zero] at hmvt; nlinarith [hs.1, hε]

omit [C1FinslerManifold I X] in
private lemma continuous_single_chart_step {r s : ℝ} (hr : 0 < r) {y : X} {w : E} {θ : C(X, ℝ)}
    (hθ_supp : ∀ x : X, r ≤ dist x y → θ x = 0) {z_prev : C(Icc (0 : ℝ) 1 × X, X)}
    (hz_in : ∀ p : Icc (0 : ℝ) 1 × X, dist p.2 y < (3 / 2) * r →
      z_prev p ∈ (extChartAt I y).source ∧
        extChartAt I y (z_prev p) + ((p.1 : ℝ) * s * θ p.2) • w ∈ (extChartAt I y).target) :
    Continuous (fun p : Icc (0 : ℝ) 1 × X ↦ if dist p.2 y < r then
      (extChartAt I y).symm (extChartAt I y (z_prev p) + ((p.1 : ℝ) * s * θ p.2) • w)
    else z_prev p) := by
  set F : Icc (0 : ℝ) 1 × X → X := fun p ↦ if dist p.2 y < r then
    (extChartAt I y).symm (extChartAt I y (z_prev p) + ((p.1 : ℝ) * s * θ p.2) • w) else z_prev p
  rw [continuous_iff_continuousAt]; intro p₀
  by_cases hp₀ : dist p₀.2 y < (3 / 2) * r
  · have heq : F =ᶠ[𝓝 p₀] fun p ↦
        (extChartAt I y).symm (extChartAt I y (z_prev p) + ((p.1 : ℝ) * s * θ p.2) • w) := by
      filter_upwards [(isOpen_lt (continuous_snd.dist continuous_const) continuous_const).mem_nhds
        hp₀] with p hp; dsimp only [F]; split_ifs with hlt; · rfl
      rw [hθ_supp p.2 (not_lt.mp hlt), mul_zero, zero_smul, add_zero,
        (extChartAt I y).left_inv (hz_in p hp).1]
    obtain ⟨hz_src, hu_tgt⟩ := hz_in p₀ hp₀
    have hsymm := (contMDiffOn_extChartAt_symm (I := I) (n := 1) y).continuousOn.continuousAt
      ((isOpen_extChartAt_target y).mem_nhds hu_tgt)
    have hsum : ContinuousAt (fun p : Icc (0 : ℝ) 1 × X ↦
        extChartAt I y (z_prev p) + ((p.1 : ℝ) * s * θ p.2) • w) p₀ :=
      ((continuousAt_extChartAt' hz_src).comp z_prev.continuous.continuousAt).add
        ((((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
          (θ.continuous.comp continuous_snd)).smul continuous_const).continuousAt
    exact (hsymm.comp_of_eq hsum rfl).congr heq.symm
  · have heq : F =ᶠ[𝓝 p₀] z_prev := by
      filter_upwards [(isOpen_lt continuous_const (continuous_snd.dist continuous_const)).mem_nhds
        (by linarith [not_lt.mp hp₀] : r < dist p₀.2 y)] with p hp
      dsimp only [F]; split_ifs with hlt; exacts [absurd hlt (not_lt.mpr hp.le), rfl]
    exact z_prev.continuous.continuousAt.congr heq.symm

omit [I.Boundaryless] [ChartedSpace H X] [IsManifold I 1 X] [C1FinslerManifold I X] in
private lemma exists_ball_partition_of_unity {M_star : Set X} (hM_comp : IsCompact M_star)
    (hM_ne : M_star.Nonempty) {r : X → ℝ} (hr : ∀ y, 0 < r y) :
    ∃ (N : ℕ) (_ : 0 < N) (y_i : Fin N → X) (θ : Fin N → C(X, ℝ)) (S : C(X, ℝ)),
      (∀ i, y_i i ∈ M_star) ∧ (∀ i x, 0 ≤ θ i x) ∧
      (∀ i x, r (y_i i) ≤ dist x (y_i i) → θ i x = 0) ∧
      (∀ x, S x = ∑ i, θ i x) ∧ (∀ x, 0 ≤ S x ∧ S x ≤ 1) ∧ (∀ x ∈ M_star, S x = 1) := by
  classical
  obtain ⟨pts, hpts_sub, hpts_fin, hcover⟩ :=
    hM_comp.elim_finite_subcover_image (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := r y))
      fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (hr y))
  let Fset : Finset X := hpts_fin.toFinset
  have hF_cover : M_star ⊆ ⋃ y ∈ Fset, Metric.ball y (r y) := fun x hx ↦
    let ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    mem_iUnion₂.mpr ⟨y, hpts_fin.mem_toFinset.mpr hy, hxy⟩
  have hF_ne : Fset.Nonempty := let ⟨y₀, hy₀⟩ := hM_ne
    let ⟨y, hyF, _⟩ := mem_iUnion₂.mp (hF_cover hy₀); ⟨y, hyF⟩
  let N : ℕ := Fset.card; let e : Fin N ≃ Fset := Fset.equivFin.symm
  let y_i : Fin N → X := fun i ↦ (e i).1
  let raw : Fin N → C(X, ℝ) := fun i ↦ ⟨fun x ↦ max 0 (r (y_i i) - dist x (y_i i)),
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  let sumRaw : C(X, ℝ) := ⟨fun x ↦ ∑ i : Fin N, raw i x,
    continuous_finset_sum_real _ fun i _ ↦ (raw i).continuous⟩
  have hsum_pos : ∀ x ∈ M_star, 0 < sumRaw x := fun x hx ↦ by
    obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF_cover hx); let i₀ : Fin N := e.symm ⟨y, hyF⟩
    have hpos : 0 < raw i₀ x := by
      change 0 < max 0 _; rw [lt_max_iff]; right
      rw [show y_i i₀ = y by simp [y_i, i₀]]; exact sub_pos.mpr (Metric.mem_ball.mp hxy)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j ↦ raw j x)
      (fun j _ ↦ le_max_left 0 _) (Finset.mem_univ i₀))
  obtain ⟨x_min, hx_min_M, hx_min_le⟩ :=
    hM_comp.exists_isMinOn hM_ne sumRaw.continuous.continuousOn
  let denom : C(X, ℝ) := ⟨fun x ↦ max (sumRaw x_min) (sumRaw x),
    continuous_const.max sumRaw.continuous⟩
  have hden_pos (x : X) : 0 < denom x :=
    lt_of_lt_of_le (hsum_pos x_min hx_min_M) (le_max_left _ _)
  let θ : Fin N → C(X, ℝ) := fun i ↦
    ⟨fun x ↦ raw i x / denom x, (raw i).continuous.div denom.continuous fun x ↦ (hden_pos x).ne'⟩
  let S : C(X, ℝ) := ⟨fun x ↦ ∑ i : Fin N, θ i x,
    continuous_finset_sum_real _ fun i _ ↦ (θ i).continuous⟩
  have hS_div (x : X) : S x = sumRaw x / denom x := by
    change (∑ i : Fin N, raw i x / denom x) = (∑ i : Fin N, raw i x) / denom x
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hθ_nn (i : Fin N) (x : X) : 0 ≤ θ i x := div_nonneg (le_max_left 0 _) (hden_pos x).le
  refine ⟨N, Finset.card_pos.mpr hF_ne, y_i, θ, S,
    fun i ↦ hpts_sub (hpts_fin.mem_toFinset.mp (e i).2), hθ_nn, fun i x hd ↦ by
      have h0 : raw i x = 0 := max_eq_left (sub_nonpos.mpr hd)
      change raw i x / denom x = 0; rw [h0, zero_div],
    fun _ ↦ rfl, fun x ↦ ⟨show 0 ≤ ∑ i : Fin N, θ i x from Finset.sum_nonneg fun i _ ↦ hθ_nn i x,
      by rw [hS_div, div_le_one (hden_pos x)]; exact le_max_right _ _⟩,
    fun x hx ↦ by
      rw [hS_div, show denom x = sumRaw x from max_eq_right (isMinOn_iff.mp hx_min_le x hx),
        div_self (hsum_pos x hx).ne']⟩

private lemma exists_multi_chart_homotopy {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {B M_star : Set X} (hB : IsClosed B) (hM_comp : IsCompact M_star) (hM_ne : M_star.Nonempty)
    (hM_disj : ∀ y ∈ M_star, y ∉ B) {ε : ℝ} (hε : 0 < ε)
    (hderiv : ∀ y ∈ M_star, 8 * ε < dualDerivNorm I φ y) :
    ∃ (S : C(X, ℝ)) (s_max : ℝ), 0 < s_max ∧
      (∀ x : X, 0 ≤ S x ∧ S x ≤ 1) ∧ (∀ y ∈ M_star, S y = 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) s_max, ∃ ζ : BoundedHomotopy B,
        (∀ p : Icc (0 : ℝ) 1 × X, dist (ζ.toContinuousMap p) p.2 ≤ (5 / 4) * s) ∧
        ∀ x : X, φ (ζ.toContinuousMap (unitIccOne, x)) ≤ φ x - 6 * ε * s * S x := by
  classical
  have hloc (y : X) : ∃ (r τ : ℝ) (w : E), 0 < r ∧ 0 < τ ∧
      (y ∈ M_star → Metric.ball y (2 * r) ⊆ (extChartAt I y).source ∩ Bᶜ ∧
        ∀ z ∈ Metric.ball y (2 * r), ∀ s ∈ Icc (0 : ℝ) τ,
          extChartAt I y z + s • w ∈ (extChartAt I y).target ∧
            dist ((extChartAt I y).symm (extChartAt I y z + s • w)) z ≤ (5 / 4) * s ∧
            φ ((extChartAt I y).symm (extChartAt I y z + s • w)) ≤ φ z - 6 * ε * s) := by
    by_cases hy : y ∈ M_star
    · obtain ⟨r, τ, w, hr, hτ, hsub, hstep⟩ :=
        exists_local_chart_descent I hφ hB hε (hM_disj y hy) (hderiv y hy)
      exact ⟨r, τ, w, hr, hτ, fun _ ↦ ⟨hsub, hstep⟩⟩
    · exact ⟨1, 1, 0, one_pos, one_pos, fun h ↦ (hy h).elim⟩
  choose r τ w hr hτ hspec using hloc
  obtain ⟨N, hN, y_i, θ, S, hy_mem, hθ_nn, hθ_supp, hS_eq, hS_bds, hS_one⟩ :=
    exists_ball_partition_of_unity hM_comp hM_ne hr
  have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  set s_max : ℝ := Finset.inf' Finset.univ hne_univ (fun i ↦ min (τ (y_i i)) (r (y_i i) / 3))
  refine ⟨S, s_max, (Finset.lt_inf'_iff _).mpr fun i _ ↦
    lt_min (hτ (y_i i)) (by positivity [hr (y_i i)]), hS_bds, hS_one, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have hs_lt_i (i : Fin N) : s < τ (y_i i) ∧ s < r (y_i i) / 3 :=
    lt_min_iff.mp (hs.2.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
  have hpart_le (m : ℕ) (x : X) : (∑ j : Fin N with j.1 < m, θ j x) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hθ_nn j x).trans
      ((hS_eq x).symm ▸ (hS_bds x).2)
  have hind : ∀ k : ℕ, k ≤ N → ∃ z_k : BoundedHomotopy B,
      (∀ p : Icc (0 : ℝ) 1 × X, dist (z_k.toContinuousMap p) p.2 ≤
        (5 / 4) * s * ∑ j : Fin N with j.1 < k, θ j p.2) ∧
      ∀ x : X, φ (z_k.toContinuousMap (unitIccOne, x)) ≤
        φ x - 6 * ε * s * ∑ j : Fin N with j.1 < k, θ j x := by
    intro k hk; induction k with
    | zero => exact ⟨boundedHomotopyId B, fun _ ↦ by simp [boundedHomotopyId],
        fun _ ↦ by simp [boundedHomotopyId]⟩
    | succ k ih =>
      obtain ⟨z_k, hdist_k, hφ_k⟩ := ih (Nat.le_of_succ_le hk); let i : Fin N := ⟨k, hk⟩
      obtain ⟨hsub_i, hstep_i⟩ := hspec (y_i i) (hy_mem i)
      have hz_in : ∀ p : Icc (0 : ℝ) 1 × X, dist p.2 (y_i i) < (3 / 2) * r (y_i i) →
          z_k.toContinuousMap p ∈ Metric.ball (y_i i) (2 * r (y_i i)) ∧
            ((p.1 : ℝ) * s * θ i p.2) ∈ Icc (0 : ℝ) (τ (y_i i)) := fun p hp ↦ by
        have hd_prev : dist (z_k.toContinuousMap p) p.2 < r (y_i i) / 2 := by
          nlinarith [hdist_k p, hpart_le k p.2, (hs_lt_i i).2, hs_pos]
        have hθ_le1 : θ i p.2 ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hθ_nn j p.2)
          (Finset.mem_univ i)).trans ((hS_eq p.2).symm ▸ (hS_bds p.2).2)
        refine ⟨Metric.mem_ball.mpr (by
            linarith [dist_triangle (z_k.toContinuousMap p) p.2 (y_i i)]),
          mul_nonneg (mul_nonneg p.1.2.1 hs_pos.le) (hθ_nn i p.2), ?_⟩
        exact ((mul_le_of_le_one_right (mul_nonneg p.1.2.1 hs_pos.le) hθ_le1).trans
          (mul_le_of_le_one_left hs_pos.le p.1.2.2)).trans (hs_lt_i i).1.le
      let nextMap : C(Icc (0 : ℝ) 1 × X, X) :=
        ⟨fun p ↦ if dist p.2 (y_i i) < r (y_i i) then
            (extChartAt I (y_i i)).symm (extChartAt I (y_i i) (z_k.toContinuousMap p) +
              ((p.1 : ℝ) * s * θ i p.2) • w (y_i i))
          else z_k.toContinuousMap p,
          continuous_single_chart_step I (hr (y_i i)) (hθ_supp i) fun p hp ↦
            ⟨(hsub_i (hz_in p hp).1).1, (hstep_i _ (hz_in p hp).1 _ (hz_in p hp).2).1⟩⟩
      have hsum_succ (x : X) : (∑ j : Fin N with j.1 < k + 1, θ j x) =
          (∑ j : Fin N with j.1 < k, θ j x) + θ i x := by
        have hfilt : Finset.filter (fun j : Fin N ↦ j.1 < k + 1) Finset.univ =
            insert i (Finset.filter (fun j : Fin N ↦ j.1 < k) Finset.univ) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i]; omega
        rw [hfilt, Finset.sum_insert (by simp [i]), add_comm]
      have hdist_succ (p : Icc (0 : ℝ) 1 × X) :
          dist (nextMap p) p.2 ≤ (5 / 4) * s * ∑ j : Fin N with j.1 < k + 1, θ j p.2 := by
        rw [hsum_succ, mul_add]; have htri := dist_triangle (nextMap p) (z_k.toContinuousMap p) p.2
        dsimp only [nextMap, ContinuousMap.coe_mk] at htri ⊢; split_ifs at htri ⊢ with hlt
        · obtain ⟨hb, ht⟩ := hz_in p (by linarith [hr (y_i i)])
          have ht_le := mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left hs_pos.le p.1.2.2) (hθ_nn i p.2)
          nlinarith [(hstep_i _ hb _ ht).2.1, hdist_k p]
        · rw [hθ_supp i p.2 (not_lt.mp hlt), mul_zero, add_zero]; exact hdist_k p
      refine ⟨⟨nextMap,
          ⟨(5 / 4) * s, fun p ↦ by nlinarith [hdist_succ p, hpart_le (k + 1) p.2, hs_pos]⟩,
          fun x ↦ by
            dsimp only [nextMap, ContinuousMap.coe_mk]; split_ifs with hlt
            · obtain ⟨hb, -⟩ := hz_in (unitIccZero, x) (by linarith [hr (y_i i)])
              have hx_src := (hsub_i hb).1; rw [z_k.map_zero x] at hx_src
              simp only [unitIccZero, zero_mul, zero_smul, add_zero, z_k.map_zero x]
              exact (extChartAt I (y_i i)).left_inv hx_src
            · exact z_k.map_zero x,
          fun t x hxB ↦ by
            dsimp only [nextMap, ContinuousMap.coe_mk]; split_ifs with hlt
            · exact ((hsub_i (Metric.mem_ball.mpr (by linarith [hr (y_i i)]))).2 hxB).elim
            · exact z_k.map_mem_boundary t x hxB⟩, hdist_succ, fun x ↦ ?_⟩
      rw [hsum_succ, mul_add]; change φ (nextMap (unitIccOne, x)) ≤ _
      dsimp only [nextMap, ContinuousMap.coe_mk]; split_ifs with hlt
      · obtain ⟨hb, ht⟩ := hz_in (unitIccOne, x) (by linarith [hr (y_i i)])
        have hφ_step := (hstep_i _ hb _ ht).2.2
        simp only [unitIccOne, one_mul] at hφ_step ⊢; linarith [hφ_k x]
      · rw [hθ_supp i x (not_lt.mp hlt), mul_zero, add_zero]; exact hφ_k x
  obtain ⟨ζ, hζ_dist, hζ_φ⟩ := hind N le_rfl
  have hfilt_N (x : X) : (∑ j : Fin N with j.1 < N, θ j x) = S x := by
    rw [show Finset.filter (fun j : Fin N ↦ j.1 < N) Finset.univ = Finset.univ by ext j; simp,
      hS_eq]
  refine ⟨ζ, fun p ↦ ?_, fun x ↦ by simpa only [hfilt_N x] using hζ_φ x⟩
  have h1 := hζ_dist p; rw [hfilt_N p.2] at h1; nlinarith [(hS_bds p.2).2, hs_pos]

end LocalChartDescent

private lemma exists_ekeland_boundedHomotopy {X : Type v} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ_cont : Continuous φ) {B F : Set X} (hB : IsClosed B)
    {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily B ℱ)
    (hlink : ∀ A ∈ ℱ, ((A ∩ F) \ B).Nonempty)
    (hB_le : ∀ b ∈ B, φ b ≤ minimaxLevel φ ℱ) (hle_F : ∀ y ∈ F, minimaxLevel φ ℱ ≤ φ y)
    {A₀ : Set X} (hA₀ : A₀ ∈ ℱ) {δ : ℝ} (hδ : 0 < δ)
    (hsup_le : sSup (φ '' A₀) ≤ minimaxLevel φ ℱ + δ) :
    let ε := √δ; let σ := min δ (ε / 4)
    let Θ := fun x ↦ φ x - 2 * ε * Metric.infDist x F + σ * boundaryCutoff B x
    ∃ (η_star : BoundedHomotopy B) (Φ_star : ℝ),
      (∀ a ∈ A₀, φ (η_star.toContinuousMap (unitIccOne, a)) ≤ minimaxLevel φ ℱ + δ) ∧
      Φ_star = sSup (Θ '' ((fun a ↦ η_star.toContinuousMap (unitIccOne, a)) '' A₀)) ∧
      (∀ y ∈ (fun a ↦ η_star.toContinuousMap (unitIccOne, a)) '' A₀, Θ y = Φ_star →
        y ∉ B ∧ |φ y - minimaxLevel φ ℱ| ≤ δ ∧ Metric.infDist y F ≤ ε ∧
          Metric.infDist y A₀ ≤ ε) ∧
      (∀ η : BoundedHomotopy B,
        (∀ a ∈ A₀, φ (η.toContinuousMap (unitIccOne, a)) ≤ minimaxLevel φ ℱ + δ) → η ≠ η_star →
        Φ_star < sSup (Θ '' ((fun a ↦ η.toContinuousMap (unitIccOne, a)) '' A₀)) +
          2 * ε * dist η η_star) := by
  set m : ℝ := minimaxLevel φ ℱ; set ε : ℝ := √δ
  have hε : 0 < ε := Real.sqrt_pos.mpr hδ; have hε_sq : ε ^ 2 = δ := Real.sq_sqrt hδ.le
  set σ : ℝ := min δ (ε / 4); have hσ : 0 < σ := lt_min hδ (by positivity)
  set Θ : X → ℝ := fun x ↦ φ x - 2 * ε * Metric.infDist x F + σ * boundaryCutoff B x
  have hΘ_cont : Continuous Θ :=
    (hφ_cont.sub (continuous_const.mul (Metric.lipschitz_infDist_pt F).continuous)).add
      (continuous_const.mul (continuous_boundaryCutoff B))
  set H₀ : Set (BoundedHomotopy B) := {η | ∀ a ∈ A₀, φ (η.toContinuousMap (unitIccOne, a)) ≤ m + δ}
  have hH₀_closed : IsClosed H₀ := by
    rw [show H₀ = ⋂ a ∈ A₀, {η : BoundedHomotopy B |
      φ (η.toContinuousMap (unitIccOne, a)) ≤ m + δ} by ext η; simp [H₀]]
    exact isClosed_biInter fun a _ ↦ isClosed_le (hφ_cont.comp (Metric.continuous_iff.mpr
      fun η₀ r hr ↦ ⟨r, hr, fun {η} hη ↦
        (dist_boundedHomotopy_apply_le η η₀ (unitIccOne, a)).trans_lt hη⟩)) continuous_const
  have hid_mem : boundedHomotopyId B ∈ H₀ := fun a ha ↦
    (le_csSup ((hℱ.isCompact hA₀).image hφ_cont).bddAbove (mem_image_of_mem φ ha)).trans hsup_le
  have : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
  set Φ : H₀ → ℝ := fun η ↦ sSup ((fun a : X ↦ Θ (η.1.toContinuousMap (unitIccOne, a))) '' A₀)
  have hΦ_cont : Continuous Φ := (hℱ.isCompact hA₀).continuous_sSup (hΘ_cont.comp <|
    Metric.continuous_iff.mpr fun ⟨η₀, a₀⟩ r hr ↦ by
      obtain ⟨r₁, hr₁, hc₀⟩ := Metric.continuousAt_iff.mp
        (η₀.1.toContinuousMap.continuous.continuousAt (x := (unitIccOne, a₀))) (r / 2) (half_pos hr)
      refine ⟨min (r / 2) r₁, lt_min (half_pos hr) hr₁, fun {p} hp ↦ ?_⟩
      simp only [Prod.dist_eq, max_lt_iff] at hp
      have hd₁ := (dist_boundedHomotopy_apply_le p.1.1 η₀.1 (unitIccOne, p.2)).trans_lt
        (hp.1.trans_le (min_le_left _ _))
      have hd₂ := hc₀ (x := (unitIccOne, p.2)) (by
        simp only [Prod.dist_eq, max_lt_iff, dist_self]
        exact ⟨hr₁, hp.2.trans_le (min_le_right _ _)⟩)
      linarith [dist_triangle (p.1.1.toContinuousMap (unitIccOne, p.2))
        (η₀.1.toContinuousMap (unitIccOne, p.2)) (η₀.1.toContinuousMap (unitIccOne, a₀))])
  have hm_lt_Φ (η : H₀) : m < Φ η := by
    obtain ⟨q, ⟨⟨a, ha, rfl⟩, hqF⟩, hqB⟩ :=
      hlink _ (hℱ.image_mem hA₀ η.1.toContinuousMap η.1.map_zero η.1.map_mem_boundary)
    have hΘq : m < Θ (η.1.toContinuousMap (unitIccOne, a)) := by
      dsimp only [Θ]; rw [Metric.infDist_zero_of_mem hqF]
      linarith [hle_F _ hqF, mul_pos hσ (boundaryCutoff_pos_of_notMem hB hqB)]
    exact hΘq.trans_le (le_csSup (((hℱ.isCompact hA₀).image (hΘ_cont.comp
      (η.1.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id)))).bddAbove)
      (mem_image_of_mem _ ha))
  let η_id : H₀ := ⟨boundedHomotopyId B, hid_mem⟩; have : Nonempty H₀ := ⟨η_id⟩
  have hA₀_ne : A₀.Nonempty := let ⟨q, ⟨hqA, _⟩, _⟩ := hlink A₀ hA₀; ⟨q, hqA⟩
  have hΦ_id_le : Φ η_id ≤ (⨅ η : H₀, Φ η) + 2 * δ := by
    have hle : Φ η_id ≤ m + 2 * δ := csSup_le (hA₀_ne.image _) (forall_mem_image.mpr fun a ha ↦ by
      have hφa : φ a ≤ m + δ := hid_mem a ha
      have hcut : σ * boundaryCutoff B a ≤ δ :=
        (mul_le_of_le_one_right hσ.le (boundaryCutoff_le_one B a)).trans (min_le_left _ _)
      change Θ a ≤ m + 2 * δ; dsimp only [Θ]
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * ε) (Metric.infDist_nonneg (x := a) (s := F))])
    linarith [show m ≤ ⨅ η : H₀, Φ η from le_ciInf fun η ↦ (hm_lt_Φ η).le]
  obtain ⟨η_star, -, hdist_id, hstrict_ek⟩ := TauCeti.ekeland_two_param
    hΦ_cont.lowerSemicontinuous ⟨m, forall_mem_range.mpr fun η ↦ (hm_lt_Φ η).le⟩
    (by positivity : 0 < 2 * δ) hε hΦ_id_le
  rw [show 2 * δ / ε = 2 * ε by rw [← hε_sq]; field_simp [hε.ne']] at hstrict_ek
  refine ⟨η_star.1, Φ η_star, η_star.2, by simp only [Φ, Θ, σ, image_image], ?_,
    fun η hη hne ↦ by
      have hk := hstrict_ek ⟨η, hη⟩ fun h ↦ hne (congrArg Subtype.val h)
      simpa only [Φ, Θ, σ, image_image, Subtype.dist_eq] using hk⟩
  rintro y ⟨a, ha, rfl⟩ hyΘ; set z := η_star.1.toContinuousMap (unitIccOne, a)
  have hz_φ_le : φ z ≤ m + δ := η_star.2 a ha
  have hm_lt : m < Θ z := (hm_lt_Φ η_star).trans_eq hyΘ.symm
  have hz_notB : z ∉ B := fun hzB ↦ hm_lt.not_ge <| by
    dsimp only [Θ]; rw [boundaryCutoff_eq_zero_of_mem hzB, mul_zero, add_zero]
    linarith [hB_le z hzB, mul_nonneg (by positivity : 0 ≤ 2 * ε)
      (Metric.infDist_nonneg (x := z) (s := F))]
  have hcut_le : σ * boundaryCutoff B z ≤ δ :=
    (mul_le_of_le_one_right hσ.le (boundaryCutoff_le_one B z)).trans (min_le_left _ _)
  have hz_F : Metric.infDist z F ≤ ε := by
    have : 2 * ε * Metric.infDist z F < 2 * ε ^ 2 := by
      rw [hε_sq]; dsimp only [Θ] at hm_lt; linarith
    nlinarith
  have hz_φ_ge : m - δ ≤ φ z := by
    dsimp only [Θ] at hm_lt
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * ε) (Metric.infDist_nonneg (x := z) (s := F))]
  exact ⟨hz_notB, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, hz_F,
    (Metric.infDist_le_dist_of_mem ha).trans
      ((dist_boundedHomotopy_apply_le η_star.1 (boundedHomotopyId B)
        (unitIccOne, a)).trans hdist_id)⟩

section MainTheorem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {X : Type v} [MetricSpace X] [CompleteSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [C1FinslerManifold I X]

private lemma ghoussoub_minimax_step {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {B F : Set X} (hB : IsClosed B) {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily B ℱ)
    (hlink : ∀ A ∈ ℱ, ((A ∩ F) \ B).Nonempty)
    (hB_le : ∀ b ∈ B, φ b ≤ minimaxLevel φ ℱ) (hle_F : ∀ y ∈ F, minimaxLevel φ ℱ ≤ φ y)
    {A₀ : Set X} (hA₀ : A₀ ∈ ℱ) {δ : ℝ} (hδ : 0 < δ)
    (hsup_le : sSup (φ '' A₀) ≤ minimaxLevel φ ℱ + δ) :
    ∃ y : X, |φ y - minimaxLevel φ ℱ| ≤ δ ∧ dualDerivNorm I φ y ≤ 8 * √δ ∧
      Metric.infDist y F ≤ √δ ∧ Metric.infDist y A₀ ≤ √δ := by
  set m : ℝ := minimaxLevel φ ℱ; set ε : ℝ := √δ; set σ : ℝ := min δ (ε / 4)
  have hε : 0 < ε := Real.sqrt_pos.mpr hδ; have hσ : 0 < σ := lt_min hδ (by positivity)
  set Θ : X → ℝ := fun x ↦ φ x - 2 * ε * Metric.infDist x F + σ * boundaryCutoff B x
  have hΘ_cont : Continuous Θ :=
    (hφ.continuous.sub (continuous_const.mul (Metric.lipschitz_infDist_pt F).continuous)).add
      (continuous_const.mul (continuous_boundaryCutoff B))
  have hΘ_diff (x z : X) : Θ z - Θ x ≤ φ z - φ x + (9 / 4) * ε * dist z x := by
    have hF_lip : Metric.infDist x F - Metric.infDist z F ≤ dist z x := by
      have := Metric.infDist_le_infDist_add_dist (x := x) (y := z) (s := F)
      rw [dist_comm] at this; linarith
    have h1 := mul_le_mul_of_nonneg_left hF_lip (by positivity : 0 ≤ 2 * ε)
    have h2 : σ * (boundaryCutoff B z - boundaryCutoff B x) ≤ (ε / 4) * dist z x :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_boundaryCutoff_sub_le B z x))
        hσ.le).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)
    dsimp only [Θ]; linarith
  obtain ⟨η_star, Φ_star, hη_star_mem, hΦ_star_eq, hy_props, hstrict_ek⟩ :=
    exists_ekeland_boundedHomotopy hφ.continuous hB hℱ hlink hB_le hle_F hA₀ hδ hsup_le
  set K_star : Set X := (fun a : X ↦ η_star.toContinuousMap (unitIccOne, a)) '' A₀
  have hK_comp : IsCompact K_star := (hℱ.isCompact hA₀).image
    (η_star.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id))
  have hA₀_ne : A₀.Nonempty := let ⟨q, ⟨hqA, _⟩, _⟩ := hlink A₀ hA₀; ⟨q, hqA⟩
  have hK_ne : K_star.Nonempty := hA₀_ne.image _
  set M_star : Set X := {y ∈ K_star | Θ y = Φ_star}
  have hM_comp : IsCompact M_star := hK_comp.inter_right (isClosed_eq hΘ_cont continuous_const)
  have hM_ne : M_star.Nonempty := by
    obtain ⟨y, hyK, hy_max⟩ := hK_comp.exists_isMaxOn hK_ne hΘ_cont.continuousOn
    refine ⟨y, hyK, hΦ_star_eq ▸ le_antisymm
      (le_csSup (hK_comp.image hΘ_cont).bddAbove (mem_image_of_mem Θ hyK))
      (csSup_le (hK_ne.image Θ) (forall_mem_image.mpr fun z hz ↦ isMaxOn_iff.mp hy_max z hz))⟩
  suffices ∃ y ∈ M_star, dualDerivNorm I φ y ≤ 8 * ε by
    obtain ⟨y, ⟨hyK, hyΘ⟩, hy_d⟩ := this
    obtain ⟨-, hy_abs, hy_F, hy_A⟩ := hy_props y hyK hyΘ; exact ⟨y, hy_abs, hy_d, hy_F, hy_A⟩
  by_contra! h_all_gt
  obtain ⟨S, s_max, hs_max_pos, hS_bounds, hS_one, hbuild⟩ := exists_multi_chart_homotopy
    I hφ hB hM_comp hM_ne (fun y hy ↦ (hy_props y hy.1 hy.2).1) hε h_all_gt
  set U : Set X := {x : X | 9 / 10 < S x}
  obtain ⟨s, hs_mem, hs_outside⟩ : ∃ s ∈ Ioo (0 : ℝ) s_max,
      ∀ x ∈ K_star \ U, Θ x + (85 / 16) * ε * s < Φ_star := by
    rcases (K_star \ U).eq_empty_or_nonempty with hemp | hne_diff
    · exact ⟨s_max / 2, ⟨half_pos hs_max_pos, half_lt_self hs_max_pos⟩,
        fun x hx ↦ (hemp ▸ hx).elim⟩
    · obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := (hK_comp.diff (isOpen_lt continuous_const
        S.continuous)).exists_isMaxOn hne_diff hΘ_cont.continuousOn
      have hx₁_lt : Θ x₁ < Φ_star := by
        have hle : Θ x₁ ≤ Φ_star := hΦ_star_eq ▸
          le_csSup (hK_comp.image hΘ_cont).bddAbove (mem_image_of_mem Θ hx₁_mem.1)
        refine lt_of_le_of_ne hle fun heq ↦ hx₁_mem.2 ?_
        change 9 / 10 < S x₁; rw [hS_one x₁ ⟨hx₁_mem.1, heq⟩]; norm_num
      set gap := Φ_star - Θ x₁; have hgap_pos : 0 < gap := sub_pos.mpr hx₁_lt
      set s₀ := min (s_max / 2) (gap / (2 * ((85 / 16) * ε)))
      refine ⟨s₀, ⟨lt_min (half_pos hs_max_pos) (by positivity),
        (min_le_left _ _).trans_lt (half_lt_self hs_max_pos)⟩, fun x hx ↦ ?_⟩
      have hpos_c : 0 < (85 / 16) * ε := by positivity
      have hs₀_gap : (85 / 16) * ε * s₀ ≤ gap / 2 := (mul_le_mul_of_nonneg_left
        (min_le_right _ _) hpos_c.le).trans_eq (by field_simp [hpos_c.ne'])
      linarith [isMaxOn_iff.mp hx₁_max x hx]
  obtain ⟨ζ, hζ_dist, hζ_φ⟩ := hbuild s hs_mem; obtain ⟨C_star, hC_star⟩ := η_star.bdd_disp
  let η_s : BoundedHomotopy B :=
    ⟨admissibleHomotopyComp ζ.toContinuousMap η_star.toContinuousMap,
      ⟨(5 / 4) * s + C_star, fun p ↦ (dist_triangle _ (η_star.toContinuousMap p) _).trans
        (add_le_add (hζ_dist (p.1, η_star.toContinuousMap p)) (hC_star p))⟩,
      admissibleHomotopyComp_zero ζ.map_zero η_star.map_zero,
      fun t _ hx ↦ admissibleHomotopyComp_mem_boundary ζ.map_mem_boundary η_star.map_mem_boundary
        t hx⟩
  have hη_s_mem (a : X) (ha : a ∈ A₀) : φ (η_s.toContinuousMap (unitIccOne, a)) ≤ m + δ := by
    have h1 := hζ_φ (η_star.toContinuousMap (unitIccOne, a))
    have h3 : 0 ≤ 6 * ε * s * S (η_star.toContinuousMap (unitIccOne, a)) :=
      mul_nonneg (by positivity [hs_mem.1]) (hS_bounds _).1
    change φ (ζ.toContinuousMap (unitIccOne, η_star.toContinuousMap (unitIccOne, a))) ≤ m + δ
    linarith [hη_star_mem a ha]
  have hdist_ηs : dist η_s η_star ≤ (5 / 4) * s := (dist_boundedHomotopy_le_iff
    (by positivity [hs_mem.1])).mpr fun p ↦ hζ_dist (p.1, η_star.toContinuousMap p)
  have hεs : 0 < ε * s := mul_pos hε hs_mem.1
  have hΘ_strict : ∀ x ∈ K_star,
      Θ (ζ.toContinuousMap (unitIccOne, x)) < Φ_star - (5 / 2) * ε * s := fun x hxK ↦ by
    have hdiff := hΘ_diff x (ζ.toContinuousMap (unitIccOne, x))
    have hd_le := hζ_dist (unitIccOne, x); have hφ_le := hζ_φ x
    by_cases hxU : x ∈ U
    · have hS_gt : 9 / 10 < S x := hxU
      have hΘx_le : Θ x ≤ Φ_star := hΦ_star_eq ▸
        le_csSup (hK_comp.image hΘ_cont).bddAbove (mem_image_of_mem Θ hxK)
      nlinarith [hε, hs_mem.1, hεs]
    · nlinarith [hs_outside x ⟨hxK, hxU⟩, (hS_bounds x).1, hε, hs_mem.1, hεs]
  have hΦ_s_lt : sSup (Θ '' ((fun a ↦ η_s.toContinuousMap (unitIccOne, a)) '' A₀)) <
      Φ_star - (5 / 2) * ε * s := by
    rw [show Θ '' ((fun a ↦ η_s.toContinuousMap (unitIccOne, a)) '' A₀) =
      (fun x ↦ Θ (ζ.toContinuousMap (unitIccOne, x))) '' K_star by ext r; simp [η_s, K_star]]
    obtain ⟨x_max, hx_max, hv_max⟩ := hK_comp.exists_isMaxOn hK_ne
      (hΘ_cont.comp (ζ.toContinuousMap.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn
    exact (csSup_le (hK_ne.image _) (forall_mem_image.mpr fun z hz ↦
      isMaxOn_iff.mp hv_max z hz)).trans_lt (hΘ_strict x_max hx_max)
  have hne_s : η_s ≠ η_star := fun heq ↦ by rw [heq, ← hΦ_star_eq] at hΦ_s_lt; nlinarith [hεs]
  nlinarith [hstrict_ek η_s hη_s_mem hne_s, hdist_ηs, hε]

/-- **Ghoussoub's min-max principle with dual sets.**
Let `X` be a complete boundaryless `C^1`-Finsler manifold modeled on `(E, H, I)`, `φ : X → ℝ` be
`C^1`, `B ⊆ X` be closed, `F ⊆ X` be a dual set, and `ℱ` be homotopy-stable with extended boundary
`B`. Suppose `(A ∩ F) \ B` is nonempty for all `A ∈ ℱ`, `φ ≤ minimaxLevel φ ℱ` on `B`, and
`minimaxLevel φ ℱ ≤ φ` on `F`. Then for every sequence `A : ℕ → Set X` in `ℱ` with
`sSup (φ '' A n) → minimaxLevel φ ℱ`, there exists `x : ℕ → X` such that
`φ (x n) → minimaxLevel φ ℱ`, `dualDerivNorm I φ (x n) → 0`, `Metric.infDist (x n) F → 0`, and
`Metric.infDist (x n) (A n) → 0`. -/
theorem ghoussoub_minimax {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {B F : Set X} (hB : IsClosed B) {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily B ℱ)
    (hlink : ∀ A ∈ ℱ, ((A ∩ F) \ B).Nonempty)
    (hB_le : ∀ b ∈ B, φ b ≤ minimaxLevel φ ℱ) (hle_F : ∀ y ∈ F, minimaxLevel φ ℱ ≤ φ y)
    {A : ℕ → Set X} (hA_mem : ∀ n, A n ∈ ℱ)
    (hA_lim : Tendsto (fun n ↦ sSup (φ '' A n)) atTop (𝓝 (minimaxLevel φ ℱ))) :
    ∃ x : ℕ → X,
      Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (minimaxLevel φ ℱ)) ∧
      Tendsto (fun n ↦ dualDerivNorm I φ (x n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) F) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) (A n)) atTop (𝓝 0) := by
  set m : ℝ := minimaxLevel φ ℱ
  let δ : ℕ → ℝ := fun n ↦ max 0 (sSup (φ '' A n) - m) + (((n : ℝ) + 1)⁻¹) ^ 2
  have hstep (n : ℕ) := ghoussoub_minimax_step I hφ hB hℱ hlink hB_le hle_F (hA_mem n)
    (δ := δ n) (add_pos_of_nonneg_of_pos (le_max_left _ _)
      (pow_pos (inv_pos.mpr (by positivity)) 2))
    (by dsimp only [δ]; linarith [le_max_right 0 (sSup (φ '' A n) - m), sq_nonneg ((n : ℝ) + 1)⁻¹])
  choose x hx_φ hx_d hx_F hx_A using hstep
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [sub_self, max_self, add_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      ((tendsto_const_nhds (x := (0 : ℝ))).max (hA_lim.sub_const m)).add (h0.pow 2)
  have hε_lim : Tendsto (fun n ↦ √(δ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hδ_lim
  refine ⟨x, ?_,
    squeeze_zero (fun n ↦ dualDerivNorm_nonneg I φ (x n)) hx_d (by simpa using hε_lim.const_mul 8),
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hx_F hε_lim,
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hx_A hε_lim⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using hx_φ n) hδ_lim

/-- Sup/inf formulation of `PaperLib.CalculusOfVariations.ghoussoub_minimax`. -/
theorem ghoussoub_minimax_of_sSup_le_sInf {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {B F : Set X} (hB : IsClosed B) {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily B ℱ)
    (hlink : ∀ A ∈ ℱ, ((A ∩ F) \ B).Nonempty)
    (hB_bdd : BddAbove (φ '' B)) (hB_sup : B.Nonempty → sSup (φ '' B) ≤ minimaxLevel φ ℱ)
    (hF_inf : minimaxLevel φ ℱ ≤ sInf (φ '' F)) (hF_bdd : BddBelow (φ '' F))
    {A : ℕ → Set X} (hA_mem : ∀ n, A n ∈ ℱ)
    (hA_lim : Tendsto (fun n ↦ sSup (φ '' A n)) atTop (𝓝 (minimaxLevel φ ℱ))) :
    ∃ x : ℕ → X,
      Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (minimaxLevel φ ℱ)) ∧
      Tendsto (fun n ↦ dualDerivNorm I φ (x n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) F) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) (A n)) atTop (𝓝 0) :=
  ghoussoub_minimax I hφ hB hℱ hlink
    (fun b hb ↦ (le_csSup hB_bdd ⟨b, hb, rfl⟩).trans (hB_sup ⟨b, hb⟩))
    (fun y hy ↦ hF_inf.trans (csInf_le hF_bdd ⟨y, hy, rfl⟩)) hA_mem hA_lim

/-- Unlocalized corollary of `PaperLib.CalculusOfVariations.ghoussoub_minimax` automatically
selecting a minimizing sequence `(A_n)` in `ℱ`. -/
theorem ghoussoub_minimax_exists {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {B F : Set X} (hB : IsClosed B) {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily B ℱ)
    (hℱ_ne : ℱ.Nonempty) (hlink : ∀ A ∈ ℱ, ((A ∩ F) \ B).Nonempty)
    (hB_le : ∀ b ∈ B, φ b ≤ minimaxLevel φ ℱ) (hle_F : ∀ y ∈ F, minimaxLevel φ ℱ ≤ φ y) :
    ∃ x : ℕ → X,
      Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (minimaxLevel φ ℱ)) ∧
      Tendsto (fun n ↦ dualDerivNorm I φ (x n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) F) atTop (𝓝 0) := by
  obtain ⟨A, hA_mem, hA_lim⟩ := exists_seq_mem_tendsto_minimaxLevel hℱ_ne
    (bddBelow_image_sSup_of_inter_nonempty hφ.continuous hℱ.1
      (fun A hA ↦ let ⟨y, hy, _⟩ := hlink A hA; ⟨y, hy⟩) hle_F)
  obtain ⟨x, hx₁, hx₂, hx₃, -⟩ := ghoussoub_minimax I hφ hB hℱ hlink hB_le hle_F hA_mem hA_lim
  exact ⟨x, hx₁, hx₂, hx₃⟩

end MainTheorem

/-- Specialization of `PaperLib.CalculusOfVariations.ghoussoub_minimax` to a real Banach space
`E`. -/
theorem ghoussoub_minimax_banach
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {B F : Set E} (hB : IsClosed B)
    {ℱ : Set (Set E)} (hℱ : IsHomotopyStableFamily B ℱ)
    (hlink : ∀ A ∈ ℱ, ((A ∩ F) \ B).Nonempty)
    (hB_le : ∀ b ∈ B, φ b ≤ minimaxLevel φ ℱ) (hle_F : ∀ y ∈ F, minimaxLevel φ ℱ ≤ φ y)
    {A : ℕ → Set E} (hA_mem : ∀ n, A n ∈ ℱ)
    (hA_lim : Tendsto (fun n ↦ sSup (φ '' A n)) atTop (𝓝 (minimaxLevel φ ℱ))) :
    ∃ x : ℕ → E,
      Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (minimaxLevel φ ℱ)) ∧
      Tendsto (fun n ↦ ‖fderiv ℝ φ (x n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) F) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) (A n)) atTop (𝓝 0) := by
  obtain ⟨x, hx₁, hx₂, hx₃, hx₄⟩ :=
    ghoussoub_minimax 𝓘(ℝ, E) hφ.contMDiff hB hℱ hlink hB_le hle_F hA_mem hA_lim
  simp only [dualDerivNorm_self_eq] at hx₂; exact ⟨x, hx₁, hx₂, hx₃, hx₄⟩

end GhoussoubMinimax

end PaperLib.CalculusOfVariations

end
