module

public import PaperLib.Analysis.Quasiconformal.CurveFamily

/-!
# Topological Curve Families and First-Exit Minorization Extensions

This module extends the affine subcurve, curve family minorization, and connecting curve family
infrastructure of `PaperLib.Analysis.Quasiconformal.CurveFamily` (`Metric.affineSubcurve`,
`Metric.CurveFamilyMinorized`, and `Metric.connectingCurves`) under standard Lean axioms:

- **Affine subcurve calculus and pushforward minorization**: postcomposition commutativity, closed
  and open interval image formulas (`uIcc` and `uIoo`), orientation reversal on connecting
  families, and functoriality of `Metric.CurveFamilyMinorized` under arbitrary maps `f : X → Y`.
- **Continuous curves on `[0, 1]`**: `PaperLib.TopologicalSpace.IsCurve` with continuity
  projections, composition, congruence, and affine subcurve closure.
- **Global connecting curve families**: `PaperLib.Metric.connectingCurvesUniv` (`Γ(E, F) =
  Γ(E, F, Set.univ)`) with membership characterizations, endpoint/continuity projections,
  monotonicity, and minorization laws.
- **Kuratowski first-exit and last-entrance times**: explicit first-exit parameter `tstar ∈ (0, 1]`
  and symmetric last-entrance parameter `tstar ∈ [0, 1)` for connecting curve families relative to
  a separating open set `A` (`PaperLib.Metric.exists_firstExitTime_mem_connectingCurves` and
  `PaperLib.Metric.exists_lastEntranceTime_mem_connectingCurves`).

## Main definitions

- `PaperLib.TopologicalSpace.IsCurve`: predicate characterizing maps `γ : ℝ → X` continuous on
  `Set.Icc 0 1`.
- `PaperLib.Metric.connectingCurvesUniv`: global connecting curve family `Γ(E, F, Set.univ)` in a
  topological space `X`.

## Main results

- `PaperLib.Metric.comp_affineSubcurve`, `PaperLib.Metric.image_affineSubcurve_Icc`,
  `PaperLib.Metric.image_affineSubcurve_Ioo`, `PaperLib.Metric.curveFamilyMinorized_image`:
  postcomposition, interval images, and pushforward functoriality for `Metric.affineSubcurve` and
  `Metric.CurveFamilyMinorized`.
- `PaperLib.TopologicalSpace.isCurve_iff`, `PaperLib.TopologicalSpace.IsCurve.continuousOn`,
  `PaperLib.TopologicalSpace.isCurve_const`, `PaperLib.TopologicalSpace.isCurve_of_continuous`,
  `PaperLib.TopologicalSpace.IsCurve.comp`, `PaperLib.TopologicalSpace.IsCurve.comp_continuousOn`,
  `PaperLib.TopologicalSpace.IsCurve.congr`, `PaperLib.TopologicalSpace.isCurve_affineSubcurve`:
  interface and permanence properties for `PaperLib.TopologicalSpace.IsCurve`.
- `PaperLib.Metric.connectingCurvesUniv_eq_connectingCurves`,
  `PaperLib.Metric.mem_connectingCurvesUniv_iff`,
  `PaperLib.Metric.connectingCurvesUniv_mono`,
  `PaperLib.Metric.curveFamilyMinorized_connectingCurvesUniv_symm`,
  `PaperLib.Metric.curveFamilyMinorized_connectingCurvesUniv_entrance`,
  `PaperLib.Metric.curveFamilyMinorized_connectingCurvesUniv_exit`: calculus and minorization laws
  for `PaperLib.Metric.connectingCurvesUniv`.
- `PaperLib.Metric.exists_firstExitTime_mem_connectingCurves`,
  `PaperLib.Metric.exists_lastEntranceTime_mem_connectingCurves`,
  `PaperLib.Metric.exists_firstExitTime_mem_connectingCurvesUniv`,
  `PaperLib.Metric.exists_lastEntranceTime_mem_connectingCurvesUniv`: explicit first-exit and
  last-entrance parameters onto `frontier A` for connecting curve families.

## References

* Jussi Väisälä, *Lectures on n-Dimensional Quasiconformal Mappings*, Lecture Notes in Mathematics
  229, Springer-Verlag, Berlin–New York, 1971, §§6, 10.
* Kazimierz Kuratowski, *Topology*, Vol. II, Academic Press / PWN, 1968, §46.
* Ryszard Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, Chapter 6, ISBN 3-88538-006-4, MR1039321.

## Tags

curve, affine subcurve, minorization, connecting curves, Kuratowski
-/

public section

open Set
open _root_.Metric (affineSubcurve affineSubcurve_apply affineSubcurve_one_zero
  affineSubcurve_affineSubcurve CurveFamilyMinorized curveFamilyMinorized_iff
  connectingCurves mem_connectingCurves_iff connectingCurves_mono
  curveFamilyMinorized_connectingCurves_mono curveFamilyMinorized_connectingCurves_symm
  curveFamilyMinorized_connectingCurves_entrance curveFamilyMinorized_connectingCurves_exit)

namespace PaperLib

namespace Metric

section AffineSubcurveExtensions

variable {X Y : Type*}

/-- Postcomposition commutes with taking affine subcurves:
`f ∘ Metric.affineSubcurve γ a b = Metric.affineSubcurve (f ∘ γ) a b`. -/
lemma comp_affineSubcurve (f : X → Y) (γ : ℝ → X) (a b : ℝ) :
    f ∘ affineSubcurve γ a b = affineSubcurve (f ∘ γ) a b := by
  ext t
  simp only [Function.comp_apply, affineSubcurve_apply]

/-- The image of `[0, 1]` under `Metric.affineSubcurve γ a b` equals `γ '' Set.uIcc a b`. -/
lemma image_affineSubcurve_Icc (γ : ℝ → X) (a b : ℝ) :
    affineSubcurve γ a b '' Icc (0 : ℝ) 1 = γ '' uIcc a b := by
  have hline : (AffineMap.lineMap (k := ℝ) a b) '' Icc (0 : ℝ) 1 = uIcc a b := by
    rw [← segment_eq_image_lineMap ℝ a b, segment_eq_uIcc]
  rw [← hline, ← image_comp]
  exact image_congr fun t _ ↦ affineSubcurve_apply γ a b t

/-- When `a ≠ b`, the image of `(0, 1)` under `Metric.affineSubcurve γ a b` equals
`γ '' Set.uIoo a b`. -/
lemma image_affineSubcurve_Ioo (γ : ℝ → X) {a b : ℝ} (hab : a ≠ b) :
    affineSubcurve γ a b '' Ioo (0 : ℝ) 1 = γ '' uIoo a b := by
  have hopen : openSegment ℝ a b = uIoo a b := by
    rcases hab.lt_or_gt with hlt | hgt
    · rw [openSegment_eq_Ioo hlt, uIoo, min_eq_left hlt.le, max_eq_right hlt.le]
    · rw [openSegment_symm ℝ a b, openSegment_eq_Ioo hgt, uIoo, min_eq_right hgt.le,
        max_eq_left hgt.le]
  have hline : (AffineMap.lineMap (k := ℝ) a b) '' Ioo (0 : ℝ) 1 = uIoo a b := by
    rw [← openSegment_eq_image_lineMap ℝ a b, hopen]
  rw [← hline, ← image_comp]
  exact image_congr fun t _ ↦ affineSubcurve_apply γ a b t

/-- For any map `f : X → Y`, if `Γ₁` is minorized by `Γ₂`, then `(f ∘ ·) '' Γ₁` is minorized by
`(f ∘ ·) '' Γ₂`. -/
theorem curveFamilyMinorized_image (f : X → Y) {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : CurveFamilyMinorized Γ₁ Γ₂) :
    CurveFamilyMinorized ((fun γ ↦ f ∘ γ) '' Γ₁) ((fun γ ↦ f ∘ γ) '' Γ₂) := by
  rw [curveFamilyMinorized_iff] at h ⊢
  rintro _ ⟨γ, hγ, rfl⟩
  rcases h γ hγ with ⟨a, ha, b, hb, hsub⟩
  exact ⟨a, ha, b, hb, affineSubcurve γ a b, hsub, comp_affineSubcurve f γ a b⟩

end AffineSubcurveExtensions

end Metric

namespace TopologicalSpace

section Curves

variable {X : Type*} [TopologicalSpace X]

/-- A map `γ : ℝ → X` into a topological space `X` is a *curve on `[0, 1]`* if `γ` is continuous
on `Set.Icc 0 1`. -/
def IsCurve (γ : ℝ → X) : Prop :=
  ContinuousOn γ (Icc 0 1)

/-- Characterization of `PaperLib.TopologicalSpace.IsCurve` in terms of `ContinuousOn`. -/
lemma isCurve_iff {γ : ℝ → X} : IsCurve γ ↔ ContinuousOn γ (Icc 0 1) :=
  Iff.rfl

/-- Every curve on `[0, 1]` is continuous on `Set.Icc 0 1`. -/
@[fun_prop]
lemma IsCurve.continuousOn {γ : ℝ → X} (hγ : IsCurve γ) : ContinuousOn γ (Icc 0 1) :=
  hγ

/-- Every constant map `ℝ → X` is a continuous curve on `[0, 1]`. -/
@[simp]
lemma isCurve_const (x₀ : X) : IsCurve (fun _ : ℝ ↦ x₀) :=
  continuousOn_const

/-- Every globally continuous map `ℝ → X` is a continuous curve on `[0, 1]`. -/
lemma isCurve_of_continuous {γ : ℝ → X} (hγ : Continuous γ) : IsCurve γ :=
  hγ.continuousOn

/-- Postcomposing a curve on `[0, 1]` with a continuous map yields a curve on `[0, 1]`. -/
lemma IsCurve.comp {Y : Type*} [TopologicalSpace Y] {γ : ℝ → X} (hγ : IsCurve γ)
    {f : X → Y} (hf : Continuous f) : IsCurve (f ∘ γ) :=
  hf.continuousOn.comp hγ.continuousOn (mapsTo_univ _ _)

/-- Postcomposing a curve `γ` on `[0, 1]` mapping into `s` with a map continuous on `s` yields a
curve on `[0, 1]`. -/
lemma IsCurve.comp_continuousOn {Y : Type*} [TopologicalSpace Y] {γ : ℝ → X} (hγ : IsCurve γ)
    {f : X → Y} {s : Set X} (hf : ContinuousOn f s) (hmaps : MapsTo γ (Icc 0 1) s) :
    IsCurve (f ∘ γ) :=
  hf.comp hγ.continuousOn hmaps

/-- Being a curve on `[0, 1]` depends only on the values of `γ` on `Set.Icc 0 1`. -/
lemma IsCurve.congr {γ₁ γ₂ : ℝ → X} (hγ₁ : IsCurve γ₁) (heq : EqOn γ₁ γ₂ (Icc 0 1)) :
    IsCurve γ₂ :=
  hγ₁.continuousOn.congr heq.symm

/-- If `γ : ℝ → X` is a curve on `[0, 1]` and `a, b ∈ [0, 1]`, then
`Metric.affineSubcurve γ a b` is a curve on `[0, 1]`. -/
lemma isCurve_affineSubcurve {γ : ℝ → X} (hγ : IsCurve γ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsCurve (affineSubcurve γ a b) :=
  (hγ.continuousOn.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
    ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ha hb)).congr fun t _ ↦
      affineSubcurve_apply γ a b t

private theorem not_isCurve_indicator_singleton_zero_real :
    ¬ IsCurve (({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) := by
  intro hcont
  rcases (_root_.Metric.continuousWithinAt_iff.mp (hcont.continuousOn 0 ⟨le_rfl, zero_le_one⟩))
      (1 / 2) (by norm_num) with ⟨δ, hδ, hball⟩
  have hs_pos : 0 < min (1 : ℝ) (δ / 2) := lt_min zero_lt_one (half_pos hδ)
  have hlt := hball ⟨hs_pos.le, min_le_left _ _⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
  simp only [indicator_of_mem (mem_singleton (0 : ℝ)),
    indicator_of_notMem (mem_singleton_iff.not.mpr hs_pos.ne'), Real.dist_eq, zero_sub, abs_neg,
    abs_one] at hlt
  linarith

-- Non-vacuity and non-tautology sanity witnesses for `PaperLib.TopologicalSpace.IsCurve` on `ℝ`.
example : ∃ γ : ℝ → ℝ, Function.Injective γ ∧ IsCurve γ :=
  ⟨id, Function.injective_id, isCurve_of_continuous continuous_id⟩

example : ∃ γ : ℝ → ℝ, ¬ IsCurve γ :=
  ⟨({0} : Set ℝ).indicator (fun _ ↦ 1), not_isCurve_indicator_singleton_zero_real⟩

end Curves

end TopologicalSpace

namespace Metric

section GlobalConnectingCurvesAndFirstExit

variable {X : Type*} [TopologicalSpace X]

/-- The global connecting curve family `Γ(E, F) = Γ(E, F, Set.univ)` in `X`. -/
def connectingCurvesUniv (E F : Set X) : Set (ℝ → X) :=
  connectingCurves E F univ

/-- `PaperLib.Metric.connectingCurvesUniv E F` coincides with
`Metric.connectingCurves E F Set.univ`. -/
lemma connectingCurvesUniv_eq_connectingCurves (E F : Set X) :
    connectingCurvesUniv E F = connectingCurves E F univ := by
  rw [connectingCurvesUniv]

/-- Membership characterization for `PaperLib.Metric.connectingCurvesUniv`. -/
lemma mem_connectingCurvesUniv_iff {E F : Set X} {γ : ℝ → X} :
    γ ∈ connectingCurvesUniv E F ↔
      ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ E ∧ γ 1 ∈ F := by
  simp only [connectingCurvesUniv, mem_connectingCurves_iff, mem_univ, implies_true, and_true]

/-- Every curve in `PaperLib.Metric.connectingCurvesUniv E F` is continuous on `[0, 1]`. -/
lemma continuousOn_of_mem_connectingCurvesUniv {E F : Set X} {γ : ℝ → X}
    (hγ : γ ∈ connectingCurvesUniv E F) : ContinuousOn γ (Icc 0 1) :=
  (mem_connectingCurvesUniv_iff.mp hγ).1

/-- Every curve in `PaperLib.Metric.connectingCurvesUniv E F` is a curve on `[0, 1]`. -/
lemma isCurve_of_mem_connectingCurvesUniv {E F : Set X} {γ : ℝ → X}
    (hγ : γ ∈ connectingCurvesUniv E F) : TopologicalSpace.IsCurve γ :=
  (mem_connectingCurvesUniv_iff.mp hγ).1

/-- Every curve in `PaperLib.Metric.connectingCurvesUniv E F` starts in `E`. -/
lemma apply_zero_mem_of_mem_connectingCurvesUniv {E F : Set X} {γ : ℝ → X}
    (hγ : γ ∈ connectingCurvesUniv E F) : γ 0 ∈ E :=
  (mem_connectingCurvesUniv_iff.mp hγ).2.1

/-- Every curve in `PaperLib.Metric.connectingCurvesUniv E F` ends in `F`. -/
lemma apply_one_mem_of_mem_connectingCurvesUniv {E F : Set X} {γ : ℝ → X}
    (hγ : γ ∈ connectingCurvesUniv E F) : γ 1 ∈ F :=
  (mem_connectingCurvesUniv_iff.mp hγ).2.2

/-- Inclusion monotonicity of `PaperLib.Metric.connectingCurvesUniv` in both endpoint sets. -/
@[gcongr]
lemma connectingCurvesUniv_mono {E₁ E₂ F₁ F₂ : Set X} (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂) :
    connectingCurvesUniv E₁ F₁ ⊆ connectingCurvesUniv E₂ F₂ :=
  connectingCurves_mono hE hF Subset.rfl

/-- If the initial set is empty, `PaperLib.Metric.connectingCurvesUniv ∅ F` is empty. -/
@[simp]
lemma connectingCurvesUniv_empty_left (F : Set X) :
    connectingCurvesUniv (∅ : Set X) F = ∅ := by
  ext γ
  simp only [mem_connectingCurvesUniv_iff, mem_empty_iff_false, false_and, and_false]

/-- If the terminal set is empty, `PaperLib.Metric.connectingCurvesUniv E ∅` is empty. -/
@[simp]
lemma connectingCurvesUniv_empty_right (E : Set X) :
    connectingCurvesUniv E (∅ : Set X) = ∅ := by
  ext γ
  simp only [mem_connectingCurvesUniv_iff, mem_empty_iff_false, and_false]

/-- Enlarging `E` and `F` minorizes `Γ(E₁, F₁)` by `Γ(E₂, F₂)`. -/
theorem curveFamilyMinorized_connectingCurvesUniv_mono {E₁ E₂ F₁ F₂ : Set X}
    (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂) :
    CurveFamilyMinorized (connectingCurvesUniv E₁ F₁) (connectingCurvesUniv E₂ F₂) :=
  curveFamilyMinorized_connectingCurves_mono hE hF Subset.rfl

/-- Orientation reversal via `a = 1, b = 0` minorizes `Γ(E, F)` by `Γ(F, E)`. -/
theorem curveFamilyMinorized_connectingCurvesUniv_symm (E F : Set X) :
    CurveFamilyMinorized (connectingCurvesUniv E F) (connectingCurvesUniv F E) :=
  curveFamilyMinorized_connectingCurves_symm E F univ

/-- Kuratowski's topological entrance minorization for global connecting curve families. -/
theorem curveFamilyMinorized_connectingCurvesUniv_entrance {E F A : Set X} (hA : IsOpen A)
    (hEA : Disjoint E A) (hFA : F ⊆ A) :
    CurveFamilyMinorized (connectingCurvesUniv E F) (connectingCurves (frontier A) F A) := by
  simpa only [connectingCurvesUniv_eq_connectingCurves, inter_univ] using
    curveFamilyMinorized_connectingCurves_entrance hA hEA hFA (D := univ)

/-- Kuratowski's topological exit minorization for global connecting curve families. -/
theorem curveFamilyMinorized_connectingCurvesUniv_exit {E F A : Set X} (hA : IsOpen A)
    (hEA : E ⊆ A) (hFA : Disjoint F A) :
    CurveFamilyMinorized (connectingCurvesUniv E F) (connectingCurves E (frontier A) A) := by
  simpa only [connectingCurvesUniv_eq_connectingCurves, inter_univ] using
    curveFamilyMinorized_connectingCurves_exit hA hEA hFA (D := univ)

/-- Orientation reversal `Metric.affineSubcurve γ 1 0` maps `Metric.connectingCurves E F D` into
`Metric.connectingCurves F E D`. -/
lemma affineSubcurve_one_zero_mem_connectingCurves {E F D : Set X} {γ : ℝ → X}
    (hγ : γ ∈ connectingCurves E F D) :
    affineSubcurve γ 1 0 ∈ connectingCurves F E D := by
  rcases mem_connectingCurves_iff.mp hγ with ⟨hcont, h0, h1, hD⟩
  refine mem_connectingCurves_iff.mpr ⟨?_, ?_, ?_, fun t ht ↦ ?_⟩
  · exact TopologicalSpace.isCurve_affineSubcurve hcont ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  · simpa only [affineSubcurve_one_zero, sub_zero] using h1
  · simpa only [affineSubcurve_one_zero, sub_self] using h0
  · rw [affineSubcurve_one_zero]
    exact hD (1 - t) ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩

/-- If `A ⊆ X` is open, `E ⊆ A`, and `Disjoint F A`, then every curve
`γ ∈ Metric.connectingCurves E F D` admits a first exit time `tstar ∈ (0, 1]` from `A` such that
`Metric.affineSubcurve γ 0 tstar` belongs to `Metric.connectingCurves E (frontier A) (A ∩ D)`. -/
theorem exists_firstExitTime_mem_connectingCurves {E F D A : Set X}
    (hA : IsOpen A) (hEA : E ⊆ A) (hFA : Disjoint F A)
    {γ : ℝ → X} (hγ : γ ∈ connectingCurves E F D) :
    ∃ tstar ∈ Ioc (0 : ℝ) 1,
      affineSubcurve γ 0 tstar ∈ connectingCurves E (frontier A) (A ∩ D) := by
  rcases mem_connectingCurves_iff.mp hγ with ⟨hcont, h0, h1, hD⟩
  -- Step 1: Isolate the closed exit-time locus `S ⊆ [0, 1]` and its least element `tstar`.
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Aᶜ
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed_compl
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, Disjoint.notMem_of_mem_left hFA h1⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_Icc : tstar ∈ Icc (0 : ℝ) 1 := htstar_mem.1
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_Icc.1
    (Ne.symm fun h_eq ↦ htstar_mem.2 (h_eq ▸ hEA h0))
  have h_before : ∀ s ∈ Ico (0 : ℝ) tstar, γ s ∈ A := fun s hs ↦ by
    by_contra hs_notA
    exact notMem_of_lt_csInf hs.2 hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_Icc.2⟩, hs_notA⟩
  -- Step 2: Use continuity at `tstar > 0` to place `γ tstar` in `frontier A`.
  have htstar_clos : γ tstar ∈ closure A := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rcases _root_.Metric.mem_nhdsWithin_iff.mp (hcont tstar htstar_Icc hU) with ⟨δ, hδ, hball⟩
    let s := max (0 : ℝ) (tstar - δ / 2)
    have hs_lt : s < tstar := max_lt htstar_pos (by linarith)
    have hs_ball : s ∈ _root_.Metric.ball tstar δ := by
      rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
      have hge : tstar - δ / 2 ≤ s := le_max_right _ _
      exact ⟨by linarith, by linarith⟩
    exact ⟨γ s, hball ⟨hs_ball, le_max_left _ _, hs_lt.le.trans htstar_Icc.2⟩,
      h_before s ⟨le_max_left _ _, hs_lt⟩⟩
  have htstar_front : γ tstar ∈ frontier A := by
    rw [frontier, mem_sdiff, hA.interior_eq]
    exact ⟨htstar_clos, htstar_mem.2⟩
  -- Step 3: Verify the affine subcurve `affineSubcurve γ 0 tstar` lies in the target family.
  refine ⟨tstar, ⟨htstar_pos, htstar_Icc.2⟩, mem_connectingCurves_iff.mpr
    ⟨TopologicalSpace.isCurve_affineSubcurve hcont ⟨le_rfl, zero_le_one⟩ htstar_Icc,
      ?_, ?_, fun t ht ↦ ?_⟩⟩
  · simpa only [affineSubcurve_apply, AffineMap.lineMap_apply_zero] using h0
  · simpa only [affineSubcurve_apply, AffineMap.lineMap_apply_one] using htstar_front
  · have hparam : AffineMap.lineMap (k := ℝ) 0 tstar t ∈ Ioo 0 tstar :=
      openSegment_eq_Ioo htstar_pos ▸ lineMap_mem_openSegment ℝ 0 tstar ht
    rw [affineSubcurve_apply]
    exact ⟨h_before _ ⟨hparam.1.le, hparam.2⟩, hD _ ⟨hparam.1, hparam.2.trans_le htstar_Icc.2⟩⟩

/-- If `A ⊆ X` is open, `Disjoint E A`, and `F ⊆ A`, then every curve
`γ ∈ Metric.connectingCurves E F D` admits a last entrance time `tstar ∈ [0, 1)` into `A` such
that `Metric.affineSubcurve γ tstar 1` belongs to
`Metric.connectingCurves (frontier A) F (A ∩ D)`. -/
theorem exists_lastEntranceTime_mem_connectingCurves {E F D A : Set X}
    (hA : IsOpen A) (hEA : Disjoint E A) (hFA : F ⊆ A)
    {γ : ℝ → X} (hγ : γ ∈ connectingCurves E F D) :
    ∃ tstar ∈ Ico (0 : ℝ) 1,
      affineSubcurve γ tstar 1 ∈ connectingCurves (frontier A) F (A ∩ D) := by
  obtain ⟨u, hu, hsub⟩ :=
    exists_firstExitTime_mem_connectingCurves hA hFA hEA
      (affineSubcurve_one_zero_mem_connectingCurves hγ)
  have hrev := affineSubcurve_one_zero_mem_connectingCurves hsub
  have hline : AffineMap.lineMap (1 : ℝ) 0 u = 1 - u := by
    rw [AffineMap.lineMap_apply_ring']
    ring
  simp only [affineSubcurve_affineSubcurve, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, hline] at hrev
  exact ⟨1 - u, ⟨sub_nonneg.mpr hu.2, sub_lt_self 1 hu.1⟩, hrev⟩

/-- Global connecting-family specialization of
`PaperLib.Metric.exists_firstExitTime_mem_connectingCurves`: every curve
`γ ∈ PaperLib.Metric.connectingCurvesUniv E F` admits a first exit time `tstar ∈ (0, 1]` from `A`
with `Metric.affineSubcurve γ 0 tstar ∈ Metric.connectingCurves E (frontier A) A`. -/
theorem exists_firstExitTime_mem_connectingCurvesUniv {E F A : Set X}
    (hA : IsOpen A) (hEA : E ⊆ A) (hFA : Disjoint F A)
    {γ : ℝ → X} (hγ : γ ∈ connectingCurvesUniv E F) :
    ∃ tstar ∈ Ioc (0 : ℝ) 1,
      affineSubcurve γ 0 tstar ∈ connectingCurves E (frontier A) A := by
  have h := exists_firstExitTime_mem_connectingCurves hA hEA hFA
    (connectingCurvesUniv_eq_connectingCurves E F ▸ hγ)
  simp only [inter_univ] at h
  exact h

/-- Global connecting-family specialization of
`PaperLib.Metric.exists_lastEntranceTime_mem_connectingCurves`: every curve
`γ ∈ PaperLib.Metric.connectingCurvesUniv E F` admits a last entrance time `tstar ∈ [0, 1)` into
`A` with `Metric.affineSubcurve γ tstar 1 ∈ Metric.connectingCurves (frontier A) F A`. -/
theorem exists_lastEntranceTime_mem_connectingCurvesUniv {E F A : Set X}
    (hA : IsOpen A) (hEA : Disjoint E A) (hFA : F ⊆ A)
    {γ : ℝ → X} (hγ : γ ∈ connectingCurvesUniv E F) :
    ∃ tstar ∈ Ico (0 : ℝ) 1,
      affineSubcurve γ tstar 1 ∈ connectingCurves (frontier A) F A := by
  have h := exists_lastEntranceTime_mem_connectingCurves hA hEA hFA
    (connectingCurvesUniv_eq_connectingCurves E F ▸ hγ)
  simp only [inter_univ] at h
  exact h

-- Sanity examples for first-exit and last-entrance times on `ℝ`.
example :
    ∃ tstar ∈ Ioc (0 : ℝ) 1,
      affineSubcurve (id : ℝ → ℝ) 0 tstar ∈
        connectingCurves {0} (frontier (Iio (1 / 2 : ℝ))) (Iio (1 / 2 : ℝ) ∩ univ) :=
  exists_firstExitTime_mem_connectingCurves isOpen_Iio
    (singleton_subset_iff.mpr (by norm_num))
    (disjoint_singleton_left.mpr (by norm_num))
    (mem_connectingCurves_iff.mpr ⟨continuousOn_id, rfl, rfl, fun _ _ ↦ trivial⟩)

example :
    ∃ tstar ∈ Ico (0 : ℝ) 1,
      affineSubcurve (id : ℝ → ℝ) tstar 1 ∈
        connectingCurves (frontier (Ioi (1 / 2 : ℝ))) {1} (Ioi (1 / 2 : ℝ)) :=
  exists_lastEntranceTime_mem_connectingCurvesUniv isOpen_Ioi
    (disjoint_singleton_left.mpr (by norm_num))
    (singleton_subset_iff.mpr (by norm_num))
    (mem_connectingCurvesUniv_iff.mpr ⟨continuousOn_id, rfl, rfl⟩)

end GlobalConnectingCurvesAndFirstExit

end Metric

end PaperLib
