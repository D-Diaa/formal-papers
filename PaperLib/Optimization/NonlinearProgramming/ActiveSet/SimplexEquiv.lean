/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.ActiveSet.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Equivalence of the Active-Set Method and the Simplex Method on Linear Objectives

This module establishes the exact correspondence between Dantzig's primal simplex method and the
active-set method (`PaperLib.GeomHPolytope.IsActiveSetStep`,
`PaperLib.GeomHPolytope.IsActiveSetTrace`) when maximizing a linear functional `y ↦ c ⬝ᵥ y` over a
bounded non-degenerate geometric facet $H$-polytope `P : GeomHPolytope F n`.

## Main definitions

* `PaperLib.GeomHPolytope.IsNonDegenerate`: primal non-degeneracy of a facet $H$-polytope (linear
  independence of active outer normals at every nonempty face).
* `PaperLib.GeomHPolytope.IsImprovingEdgeDir`: improving edge directions at a point `x` (feasible
  improving directions orthogonal to `n - 1` active facet normals).
* `PaperLib.GeomHPolytope.linearStepLen`: pure boundary-exit step length along a direction `d`.
* `PaperLib.GeomHPolytope.IsSimplexStep`, `PaperLib.GeomHPolytope.IsSimplexTrace`,
  `PaperLib.GeomHPolytope.IsMaximalSimplexTrace`: relational vertex-to-vertex simplex pivot
  transitions and traces.

## Main results

* `PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.isNonDegenerate`,
  `PaperLib.GeomHPolytope.IsNonDegenerate.card_le_of_nonempty_faceSet`,
  `PaperLib.GeomHPolytope.IsNonDegenerate.card_activeFacets_le`,
  `PaperLib.GeomHPolytope.IsNonDegenerate.mem_vertices_of_card_eq`,
  `PaperLib.GeomHPolytope.IsNonDegenerate.exists_dual_vectors_of_card_eq`: face cardinality bounds
  and dual edge-vector bases at vertices of non-degenerate $H$-polytopes.
* `PaperLib.GeomHPolytope.activeSetStepLen_linear_eq`,
  `PaperLib.GeomHPolytope.linearStepLen_smul_of_pos`: coincidence of active-set and boundary-exit
  step lengths on linear objectives and positive ray scaling.
* `PaperLib.GeomHPolytope.IsNonDegenerate.isMaxZeroImprovingDir_vertex_iff_isImprovingEdgeDir`,
  `PaperLib.GeomHPolytope.IsNonDegenerate.existsUnique_neg_activeFacet_of_isImprovingEdgeDir`,
  `PaperLib.GeomHPolytope.IsNonDegenerate.isMaxZeroImprovingDir_erase_iff_exists_pos_smul`,
  `PaperLib.GeomHPolytope.IsNonDegenerate.linearStep_vertex_properties`: structural characterization
  of maximally active improving directions, positive ray scaling, and adjacent vertex transitions.
* `PaperLib.GeomHPolytope.isSimplexStep_iff_isActiveSetStep`,
  `PaperLib.GeomHPolytope.isSimplexTrace_iff_isActiveSetTrace`: one-to-one step and trace
  equivalence between the simplex method and the active-set method on non-degenerate $H$-polytopes.
* `PaperLib.Optimization.unitCube_two_maximal_trace`: concrete two-dimensional unit-square
  maximal trajectory example.

## References

* R. Fletcher, *Practical Methods of Optimization*, 2nd ed., Wiley, 1987,
  `doi:10.1002/9781118723203`, Section 8.3 and Exercise 8.17.
* P. E. Gill and W. Murray, *Numerically stable methods for quadratic programming*, *Mathematical
  Programming* 14(1) (1978), 349–372, `doi:10.1007/bf01588976`.
* R. G. Bland, *New finite pivoting rules for the simplex method*, *Mathematics of Operations
  Research* 2(2) (1977), 103–107, `doi:10.1287/moor.2.2.103`.
-/

public section

open scoped Matrix

/-! ### 1. Primal non-degeneracy, improving edge directions, and linear step lengths -/
namespace PaperLib.GeomHPolytope
open _root_.GeomHPolytope
section NonDegeneracyAndEdges

/-- A geometric facet $H$-polytope `P` on a facet set `F` is *primal non-degenerate* if at every
nonempty face `P.faceSet σ`, the active outer normals `{P.normal f | f ∈ σ}` are linearly
independent in `ℝⁿ`. -/
def IsNonDegenerate {F : Type*} {n : ℕ} (P : GeomHPolytope F n) : Prop :=
  ∀ σ : Finset F, (P.faceSet σ).Nonempty → LinearIndependent ℝ (fun f : σ ↦ P.normal f.1)

lemma isNonDegenerate_def {F : Type*} {n : ℕ} (P : GeomHPolytope F n) :
    IsNonDegenerate P =
      (∀ σ : Finset F, (P.faceSet σ).Nonempty → LinearIndependent ℝ (fun f : σ ↦ P.normal f.1)) :=
  by rfl

lemma isNonDegenerate_iff {F : Type*} {n : ℕ} {P : GeomHPolytope F n} :
    IsNonDegenerate P ↔
      ∀ σ : Finset F, (P.faceSet σ).Nonempty → LinearIndependent ℝ (fun f : σ ↦ P.normal f.1) :=
  Iff.rfl

/-- Every compact simple facet $H$-polytope is primal non-degenerate. -/
theorem IsCompactSimpleHPolytope.isNonDegenerate {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) : IsNonDegenerate P :=
  hP.geomSimple

/-- At any nonempty face `P.faceSet σ` of a non-degenerate $H$-polytope, `σ.card ≤ n`. -/
theorem IsNonDegenerate.card_le_of_nonempty_faceSet {F : Type*} {n : ℕ}
    {P : GeomHPolytope F n} (hP : IsNonDegenerate P) {σ : Finset F}
    (hσ : (P.faceSet σ).Nonempty) : σ.card ≤ n := by
  have hli := hP σ hσ
  simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank

/-- At any feasible point `x ∈ P.carrier` of a non-degenerate $H$-polytope, at most `n` facets
are active. -/
theorem IsNonDegenerate.card_activeFacets_le {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : IsNonDegenerate P) {x : Fin n → ℝ} (hx : x ∈ P.carrier) :
    (P.activeFacets x).card ≤ n :=
  hP.card_le_of_nonempty_faceSet
    ⟨x, (subset_activeFacets_iff_mem_faceSet hx).mp Finset.Subset.rfl⟩

/-- Any feasible point `w ∈ P.faceSet σ` with `σ.card = n` in a non-degenerate $H$-polytope is a
vertex with exact active facet set `σ`. -/
theorem IsNonDegenerate.mem_vertices_of_card_eq {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : IsNonDegenerate P) {σ : Finset F} {w : Fin n → ℝ}
    (hw : w ∈ P.faceSet σ) (hcard : σ.card = n) : w ∈ P.vertices ∧ P.activeFacets w = σ := by
  have hwP : w ∈ P.carrier := (mem_faceSet_iff.mp hw).1
  have hsub : σ ⊆ P.activeFacets w := (subset_activeFacets_iff_mem_faceSet hwP).mpr hw
  have hle : (P.activeFacets w).card ≤ n := hP.card_activeFacets_le hwP
  have heq : P.activeFacets w = σ :=
    (Finset.eq_of_subset_of_card_le hsub (hle.trans hcard.symm.le)).symm
  exact ⟨mem_vertices_iff.mpr ⟨hwP, by rw [heq, hcard]⟩, heq⟩

private lemma span_normal_eq_top_of_card_eq {F : Type*} {n : ℕ} {P : GeomHPolytope F n}
    {σ : Finset F} (hli : LinearIndependent ℝ (fun f : σ ↦ P.normal f.1))
    (hcard : σ.card = n) : Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.1) = ⊤ := by
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.1)) =
      Module.finrank ℝ (Fin n → ℝ) := by
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, Module.finrank_fin_fun]
  exact Submodule.eq_top_of_finrank_eq hfin

/-- For a nonempty face `P.faceSet σ` of cardinality `n` in a non-degenerate $H$-polytope,
construct dual basis vectors `u f` satisfying `P.normal g.1 ⬝ᵥ u f = if g = f then 1 else 0`. -/
theorem IsNonDegenerate.exists_dual_vectors_of_card_eq {F : Type*}
    {n : ℕ} {P : GeomHPolytope F n} (hP : IsNonDegenerate P) {σ : Finset F}
    (hσ : (P.faceSet σ).Nonempty) (hcard : σ.card = n) :
    ∃ u : σ → (Fin n → ℝ), ∀ f g : σ,
      P.normal g.1 ⬝ᵥ u f = @ite ℝ (g = f) (Classical.propDecidable _) 1 0 := by
  classical
  have hli := hP σ hσ
  let b : Module.Basis σ ℝ (Fin n → ℝ) :=
    Module.Basis.mk hli (span_normal_eq_top_of_card_eq hli hcard).ge
  let u : σ → (Fin n → ℝ) := fun f i ↦ b.coord f (Pi.single i 1)
  refine ⟨u, fun f g ↦ ?_⟩
  have hdot : ∀ x : Fin n → ℝ, x ⬝ᵥ u f = b.coord f x := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [u, dotProduct, smul_eq_mul]
  rw [hdot (P.normal g.1)]
  have hbg : P.normal g.1 = b g := by simp [b]
  rw [hbg, b.coord_apply, b.repr_self, Finsupp.single_apply, eq_comm]
  congr 1

private lemma eq_sum_dotProduct_smul_dual {F : Type*} {n : ℕ} {P : GeomHPolytope F n}
    {σ : Finset F} (hli : LinearIndependent ℝ (fun f : σ ↦ P.normal f.1))
    (hcard : σ.card = n) {u : σ → (Fin n → ℝ)}
    (hu : ∀ f g : σ, P.normal g.1 ⬝ᵥ u f = @ite ℝ (g = f) (Classical.propDecidable _) 1 0)
    (w : Fin n → ℝ) :
    w = ∑ f : σ, (P.normal f.1 ⬝ᵥ w) • u f := by
  set r : Fin n → ℝ := ∑ f : σ, (P.normal f.1 ⬝ᵥ w) • u f
  have hspan := span_normal_eq_top_of_card_eq hli hcard
  have hdiff : ∀ z : Fin n → ℝ, z ⬝ᵥ (w - r) = 0 := fun z ↦ by
    have hz : z ∈ Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.1) := by
      rw [hspan]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, rfl⟩ := hv
      have hgr : P.normal g.1 ⬝ᵥ r = P.normal g.1 ⬝ᵥ w := by
        simp only [r, dotProduct_sum, dotProduct_smul, smul_eq_mul, hu]
        rw [Finset.sum_eq_single g]
        · simp
        · intro f _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ g) hnot
      rw [dotProduct_sub, hgr, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul a v _ hv => rw [smul_dotProduct, hv, smul_eq_mul, mul_zero]
  have hzero : (w - r) ⬝ᵥ (w - r) = 0 := hdiff (w - r)
  have hwr : w - r = 0 := by
    ext i
    have hle : (w - r) i * (w - r) i ≤ 0 := by
      rw [← hzero]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((w - r) j)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  exact sub_eq_zero.mp hwr

/-- A direction `d : Fin n → ℝ` is an *improving edge direction* for linear cost `c` at `x` on `P`
if `d` is a feasible improving direction at `x` whose inner product vanishes on `n - 1` active
facet normals at `x`. -/
noncomputable def IsImprovingEdgeDir {F : Type*} [Fintype F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) (x : Fin n → ℝ) (d : Fin n → ℝ) : Prop :=
  d ∈ improvingDirs P (fun y ↦ c ⬝ᵥ y) x ∧ zeroActiveCount P (P.activeFacets x) d = n - 1

lemma isImprovingEdgeDir_def {F : Type*} [Fintype F] {n : ℕ}
    (P : GeomHPolytope F n) (c x d : Fin n → ℝ) :
    IsImprovingEdgeDir P c x d =
      (d ∈ improvingDirs P (fun y ↦ c ⬝ᵥ y) x ∧
        zeroActiveCount P (P.activeFacets x) d = n - 1) := by rfl

lemma isImprovingEdgeDir_iff {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {c x d : Fin n → ℝ} :
    IsImprovingEdgeDir P c x d ↔
      d ∈ improvingDirs P (fun y ↦ c ⬝ᵥ y) x ∧
        zeroActiveCount P (P.activeFacets x) d = n - 1 := Iff.rfl

/-- Pure boundary-exit step length `inf {μ ≥ 0 | x + μ • d ∉ P.carrier}` along direction `d`. -/
noncomputable def linearStepLen {F : Type*} {n : ℕ} (P : GeomHPolytope F n)
    (x d : Fin n → ℝ) : ℝ :=
  sInf {μ : ℝ | 0 ≤ μ ∧ x + μ • d ∉ P.carrier}

lemma linearStepLen_def {F : Type*} {n : ℕ} (P : GeomHPolytope F n) (x d : Fin n → ℝ) :
    linearStepLen P x d = sInf {μ : ℝ | 0 ≤ μ ∧ x + μ • d ∉ P.carrier} := by rfl

/-- Along any direction `d` strictly ascending for `c` (`0 < c ⬝ᵥ d`), the active-set step length
for `y ↦ c ⬝ᵥ y` coincides with the pure boundary-exit step length `linearStepLen P x d`. -/
theorem activeSetStepLen_linear_eq {F : Type*} {n : ℕ} (P : GeomHPolytope F n)
    {c x d : Fin n → ℝ} (hcd : 0 < c ⬝ᵥ d) :
    activeSetStepLen P (fun y ↦ c ⬝ᵥ y) x d = linearStepLen P x d := by
  rw [activeSetStepLen_def, linearStepLen_def]
  congr 1; ext μ
  simp [Optimization.gradVec_linear, hcd.not_ge]

/-- Positive ray scaling of the pure boundary-exit step length:
`linearStepLen P x (α • d) = α⁻¹ * linearStepLen P x d` for every `0 < α`. -/
theorem linearStepLen_smul_of_pos {F : Type*} {n : ℕ} (P : GeomHPolytope F n)
    (x d : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    linearStepLen P x (α • d) = α⁻¹ * linearStepLen P x d := by
  rw [linearStepLen_def, linearStepLen_def]
  set S₁ : Set ℝ := {μ : ℝ | 0 ≤ μ ∧ x + μ • (α • d) ∉ P.carrier}
  set S₂ : Set ℝ := {ν : ℝ | 0 ≤ ν ∧ x + ν • d ∉ P.carrier}
  have hS : S₁ = (fun ν ↦ α⁻¹ * ν) '' S₂ := by
    ext μ; simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hμ0, hmem⟩ ↦ ⟨μ * α, ⟨mul_nonneg hμ0 hα.le, by simpa [smul_smul] using hmem⟩,
      by calc α⁻¹ * (μ * α) = μ * (α⁻¹ * α) := by ring
        _ = μ := by rw [inv_mul_cancel₀ hα.ne', mul_one]⟩, ?_⟩
    rintro ⟨ν, ⟨hν0, hmem⟩, rfl⟩
    refine ⟨mul_nonneg (inv_nonneg.mpr hα.le) hν0, ?_⟩
    have hmul : α⁻¹ * ν * α = ν := by
      calc α⁻¹ * ν * α = ν * (α⁻¹ * α) := by ring
        _ = ν := by rw [inv_mul_cancel₀ hα.ne', mul_one]
    rw [smul_smul, hmul]; exact hmem
  rw [hS]
  rcases S₂.eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · have hbdd : BddBelow S₂ := ⟨0, fun _ h ↦ h.1⟩
    have hbdd₁ : BddBelow ((fun ν ↦ α⁻¹ * ν) '' S₂) :=
      ⟨0, by rintro _ ⟨ν, hν, rfl⟩; exact mul_nonneg (inv_nonneg.mpr hα.le) hν.1⟩
    refine le_antisymm ?_ ?_
    · have hmul : α * sInf ((fun ν ↦ α⁻¹ * ν) '' S₂) ≤ sInf S₂ :=
        le_csInf hne fun ν hν ↦ by
          have hle := csInf_le hbdd₁ ⟨ν, hν, rfl⟩
          calc α * sInf ((fun ν ↦ α⁻¹ * ν) '' S₂) ≤ α * (α⁻¹ * ν) :=
                mul_le_mul_of_nonneg_left hle hα.le
            _ = ν := mul_inv_cancel_left₀ hα.ne' ν
      calc sInf ((fun ν ↦ α⁻¹ * ν) '' S₂)
          = α⁻¹ * (α * sInf ((fun ν ↦ α⁻¹ * ν) '' S₂)) :=
            (inv_mul_cancel_left₀ hα.ne' _).symm
        _ ≤ α⁻¹ * sInf S₂ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨ν, hν, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hν) (inv_nonneg.mpr hα.le)

end NonDegeneracyAndEdges

/-! ### 2. Simplex transitions, traces, and edge-direction structure -/
section SimplexStructure

/-- One vertex-to-vertex pivot transition `(s, s')` of Dantzig's simplex method on `P` for linear
objective `y ↦ c ⬝ᵥ y`: `s = (x, P.activeFacets x)` is a non-critical vertex state, `d` is an
improving edge direction at `x` strictly decreasing on a single active constraint `l ∈ s.2` and
orthogonal to `s.2.erase l`, and `s' = (y, insert j (s.2.erase l))` where
`y = x + linearStepLen P x d • d` and `j ∈ P.activeFacets y \ s.2.erase l`. -/
noncomputable def IsSimplexStep {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) (s s' : (Fin n → ℝ) × Finset F) : Prop :=
  s.1 ∈ P.vertices ∧ s.2 = P.activeFacets s.1 ∧
    ¬ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) s.1 ∧
    ∃ d : Fin n → ℝ, IsImprovingEdgeDir P c s.1 d ∧
      ∃ l ∈ s.2, P.normal l ⬝ᵥ d < 0 ∧
        (∀ i ∈ s.2.erase l, P.normal i ⬝ᵥ d = 0) ∧
        let y := s.1 + linearStepLen P s.1 d • d
        ∃ j ∈ P.activeFacets y \ s.2.erase l, s' = (y, insert j (s.2.erase l))

lemma isSimplexStep_def {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) (s s' : (Fin n → ℝ) × Finset F) :
    IsSimplexStep P c s s' =
      (s.1 ∈ P.vertices ∧ s.2 = P.activeFacets s.1 ∧
        ¬ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) s.1 ∧
        ∃ d : Fin n → ℝ, IsImprovingEdgeDir P c s.1 d ∧
          ∃ l ∈ s.2, P.normal l ⬝ᵥ d < 0 ∧
            (∀ i ∈ s.2.erase l, P.normal i ⬝ᵥ d = 0) ∧
            let y := s.1 + linearStepLen P s.1 d • d
            ∃ j ∈ P.activeFacets y \ s.2.erase l, s' = (y, insert j (s.2.erase l))) := by rfl

lemma isSimplexStep_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {c : Fin n → ℝ} {s s' : (Fin n → ℝ) × Finset F} :
    IsSimplexStep P c s s' ↔
      s.1 ∈ P.vertices ∧ s.2 = P.activeFacets s.1 ∧
        ¬ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) s.1 ∧
        ∃ d : Fin n → ℝ, IsImprovingEdgeDir P c s.1 d ∧
          ∃ l ∈ s.2, P.normal l ⬝ᵥ d < 0 ∧
            (∀ i ∈ s.2.erase l, P.normal i ⬝ᵥ d = 0) ∧
            let y := s.1 + linearStepLen P s.1 d • d
            ∃ j ∈ P.activeFacets y \ s.2.erase l, s' = (y, insert j (s.2.erase l)) := Iff.rfl

/-- A finite simplex trace is a non-empty list of `(x, A)` states whose consecutive pairs satisfy
`IsSimplexStep P c`. -/
inductive IsSimplexTrace {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) : List ((Fin n → ℝ) × Finset F) → Prop
  | singleton (s : (Fin n → ℝ) × Finset F) : IsSimplexTrace P c [s]
  | cons {s s' : (Fin n → ℝ) × Finset F} {L : List ((Fin n → ℝ) × Finset F)}
      (hstep : IsSimplexStep P c s s') (htail : IsSimplexTrace P c (s' :: L)) :
      IsSimplexTrace P c (s :: s' :: L)

@[simp] lemma isSimplexTrace_nil_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) : ¬ IsSimplexTrace P c [] := by rintro ⟨_⟩

@[simp] lemma isSimplexTrace_singleton {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) (s : (Fin n → ℝ) × Finset F) :
    IsSimplexTrace P c [s] := IsSimplexTrace.singleton s

lemma isSimplexTrace_cons_cons_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {c : Fin n → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    {L : List ((Fin n → ℝ) × Finset F)} :
    IsSimplexTrace P c (s :: s' :: L) ↔ IsSimplexStep P c s s' ∧ IsSimplexTrace P c (s' :: L) :=
  ⟨by rintro (_ | ⟨h1, h2⟩); exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ IsSimplexTrace.cons h1 h2⟩

/-- Every adjacent pair `(L[k], L[k + 1])` in a simplex trace satisfies `IsSimplexStep P c`. -/
theorem IsSimplexTrace.step_getElem {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {c : Fin n → ℝ} {L : List ((Fin n → ℝ) × Finset F)}
    (hL : IsSimplexTrace P c L) :
    ∀ k : ℕ, (hk : k + 1 < L.length) → IsSimplexStep P c L[k] L[k + 1] := by
  induction hL with
  | singleton _ => intro k hk; simp at hk
  | cons hstep _ ih =>
    intro k hk; cases k with | zero => exact hstep | succ k => exact ih k (by simpa using hk)

/-- A maximal simplex trace is a simplex trace whose final state is an optimal (critical) point. -/
def IsMaximalSimplexTrace {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) (L : List ((Fin n → ℝ) × Finset F)) : Prop :=
  IsSimplexTrace P c L ∧
    ∃ s, L.getLast? = some s ∧ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) s.1

lemma isMaximalSimplexTrace_def {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (c : Fin n → ℝ) (L : List ((Fin n → ℝ) × Finset F)) :
    IsMaximalSimplexTrace P c L =
      (IsSimplexTrace P c L ∧
        ∃ s, L.getLast? = some s ∧ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) s.1) := by rfl

lemma isMaximalSimplexTrace_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {c : Fin n → ℝ} {L : List ((Fin n → ℝ) × Finset F)} :
    IsMaximalSimplexTrace P c L ↔
      IsSimplexTrace P c L ∧
        ∃ s, L.getLast? = some s ∧ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) s.1 := Iff.rfl

/-- At a vertex `x ∈ P.vertices` of a non-degenerate $H$-polytope `P`, every feasible improving
direction `d` for `y ↦ c ⬝ᵥ y` satisfies `zeroActiveCount P (P.activeFacets x) d ≤ n - 1`. -/
theorem IsNonDegenerate.zeroActiveCount_le_sub_one_of_mem_improvingDirs {F : Type*} [Fintype F]
    {n : ℕ} {P : GeomHPolytope F n} (hP : IsNonDegenerate P) {c x d : Fin n → ℝ}
    (hx : x ∈ P.vertices) (hd : d ∈ improvingDirs P (fun y ↦ c ⬝ᵥ y) x) :
    zeroActiveCount P (P.activeFacets x) d ≤ n - 1 := by
  classical
  obtain ⟨hxP, hxcard⟩ := mem_vertices_iff.mp hx
  set σ := P.activeFacets x
  let Z : Finset F := σ.filter (fun i ↦ P.normal i ⬝ᵥ d = 0)
  have hZ_sub : Z ⊆ σ := Finset.filter_subset _ _
  have hZ_le : Z.card ≤ n := (Finset.card_le_card hZ_sub).trans hxcard.le
  have hZ_lt : Z.card < n := by
    refine lt_of_le_of_ne hZ_le fun hcard ↦ ?_
    have hZ_eq : Z = σ := Finset.eq_of_subset_of_card_le hZ_sub (by rw [hcard, hxcard])
    have hall_zero : ∀ i ∈ σ, P.normal i ⬝ᵥ d = 0 := fun i hi ↦ by
      rw [← hZ_eq] at hi; exact (Finset.mem_filter.mp hi).2
    have hσne : (P.faceSet σ).Nonempty :=
      ⟨x, (subset_activeFacets_iff_mem_faceSet hxP).mp Finset.Subset.rfl⟩
    have hspan := span_normal_eq_top_of_card_eq (hP σ hσne) hxcard
    have hall_span : ∀ v ∈ Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.1), v ⬝ᵥ d = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem u hu => obtain ⟨f, rfl⟩ := hu; exact hall_zero f.1 f.2
      | zero => simp
      | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul a u _ hu => rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
    have hcd0 : c ⬝ᵥ d = 0 := hall_span c (by rw [hspan]; exact Submodule.mem_top)
    have hpos := (mem_improvingDirs_iff.mp hd).2
    rw [Optimization.gradVec_linear] at hpos
    linarith
  have hcard_eq : zeroActiveCount P σ d = Z.card := by
    rw [zeroActiveCount_def]
  omega

/-- At any non-critical vertex `x ∈ P.vertices` of a non-degenerate $H$-polytope `P`, there exists
an improving edge direction `d` for linear cost `c`. -/
theorem IsNonDegenerate.exists_isImprovingEdgeDir_of_not_isCriticalPoint {F : Type*} [Fintype F]
    {n : ℕ} {P : GeomHPolytope F n} (hP : IsNonDegenerate P) {c x : Fin n → ℝ}
    (hx : x ∈ P.vertices) (hncrit : ¬ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) x) :
    ∃ d : Fin n → ℝ, IsImprovingEdgeDir P c x d := by
  classical
  obtain ⟨hxP, hxcard⟩ := mem_vertices_iff.mp hx
  have himp : (improvingDirs P (fun y ↦ c ⬝ᵥ y) x).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hncrit (isCriticalPoint_iff.mpr ⟨hxP, h⟩)
  obtain ⟨d₀, hd₀⟩ := himp
  obtain ⟨hd₀_feas, hd₀_pos⟩ := mem_improvingDirs_iff.mp hd₀
  set σ := P.activeFacets x
  have hσne : (P.faceSet σ).Nonempty :=
    ⟨x, (subset_activeFacets_iff_mem_faceSet hxP).mp Finset.Subset.rfl⟩
  obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq hσne hxcard
  have hd₀_exp := eq_sum_dotProduct_smul_dual (hP σ hσne) hxcard hu d₀
  have hcd₀ : 0 < c ⬝ᵥ d₀ := by simpa [Optimization.gradVec_linear] using hd₀_pos
  have hsum_pos : 0 < ∑ f : σ, (-(P.normal f.1 ⬝ᵥ d₀)) * (c ⬝ᵥ (-u f)) := by
    calc 0 < c ⬝ᵥ d₀ := hcd₀
      _ = c ⬝ᵥ ∑ f : σ, (P.normal f.1 ⬝ᵥ d₀) • u f := by conv_lhs => rw [hd₀_exp]
      _ = ∑ f : σ, (P.normal f.1 ⬝ᵥ d₀) * (c ⬝ᵥ u f) := by
          simp [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      _ = ∑ f : σ, (-(P.normal f.1 ⬝ᵥ d₀)) * (c ⬝ᵥ (-u f)) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_; simp [dotProduct_neg]
  have hex_f : ∃ f : σ, 0 < c ⬝ᵥ (-u f) := by
    by_contra! hall
    have hle : ∑ f : σ, (-(P.normal f.1 ⬝ᵥ d₀)) * (c ⬝ᵥ (-u f)) ≤ 0 :=
      Finset.sum_nonpos fun f _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (neg_nonneg.mpr (mem_feasibleDirs_iff.mp hd₀_feas f.1 f.2)) (hall f)
    linarith
  obtain ⟨f₀, hf₀⟩ := hex_f
  refine ⟨-u f₀, ⟨mem_improvingDirs_iff.mpr ⟨mem_feasibleDirs_iff.mpr fun g hg ↦ ?_,
    by simpa [Optimization.gradVec_linear] using hf₀⟩, ?_⟩⟩
  · have hdot : P.normal g ⬝ᵥ (-u f₀) =
        -(@ite ℝ ((⟨g, hg⟩ : σ) = f₀) (Classical.propDecidable _) 1 0) := by
      rw [dotProduct_neg, hu f₀ ⟨g, hg⟩]
    rw [hdot]; split_ifs <;> norm_num
  · have hfilt : (@Finset.filter F (fun g ↦ P.normal g ⬝ᵥ (-u f₀) = 0)
        (Classical.decPred _) σ) = σ.erase f₀.1 := by
      ext g; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hg, hdot⟩ ↦ ⟨fun hge ↦ ?_, hg⟩, fun ⟨hne, hg⟩ ↦ ⟨hg, ?_⟩⟩
      · have hsub : (⟨g, hg⟩ : σ) = f₀ := Subtype.ext hge
        rw [dotProduct_neg, hu f₀ ⟨g, hg⟩] at hdot; simp [hsub] at hdot
      · have hsub : (⟨g, hg⟩ : σ) ≠ f₀ := fun h ↦ hne (congrArg Subtype.val h)
        rw [dotProduct_neg, hu f₀ ⟨g, hg⟩]; simp [hsub]
    rw [zeroActiveCount_def, hfilt, Finset.card_erase_of_mem f₀.2, hxcard]

/-- At a vertex `x ∈ P.vertices` of a non-degenerate $H$-polytope `P`, a direction `d` is a
maximally active improving direction with respect to `P.activeFacets x` if and only if `d` is an
improving edge direction at `x`. -/
theorem IsNonDegenerate.isMaxZeroImprovingDir_vertex_iff_isImprovingEdgeDir {F : Type*} [Fintype F]
    {n : ℕ} {P : GeomHPolytope F n} (hP : IsNonDegenerate P) {c x d : Fin n → ℝ}
    (hx : x ∈ P.vertices) :
    IsMaxZeroImprovingDir P (fun y ↦ c ⬝ᵥ y) x (P.activeFacets x) d ↔
      IsImprovingEdgeDir P c x d := by
  rw [isMaxZeroImprovingDir_iff, isImprovingEdgeDir_iff]
  refine ⟨fun ⟨hd, hmax⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hcnt⟩ ↦ ⟨hd, fun d' hd' ↦ ?_⟩⟩
  · have hncrit : ¬ IsCriticalPoint P (fun y ↦ c ⬝ᵥ y) x := by
      intro hcrit; obtain ⟨_, hemp⟩ := isCriticalPoint_iff.mp hcrit; rw [hemp] at hd; exact hd
    obtain ⟨d_edge, hd_edge⟩ := hP.exists_isImprovingEdgeDir_of_not_isCriticalPoint hx hncrit
    exact le_antisymm (hP.zeroActiveCount_le_sub_one_of_mem_improvingDirs hx hd)
      (hd_edge.2 ▸ hmax d_edge hd_edge.1)
  · rw [hcnt]; exact hP.zeroActiveCount_le_sub_one_of_mem_improvingDirs hx hd'

/-- For any improving edge direction `d` at a vertex `x ∈ P.vertices` of a non-degenerate
$H$-polytope `P`, there exists a unique active facet `l ∈ P.activeFacets x` with
`P.normal l ⬝ᵥ d < 0`. -/
theorem IsNonDegenerate.existsUnique_neg_activeFacet_of_isImprovingEdgeDir {F : Type*} [Fintype F]
    {n : ℕ} {P : GeomHPolytope F n} (hP : IsNonDegenerate P)
    {c x d : Fin n → ℝ} (hx : x ∈ P.vertices) (hd : IsImprovingEdgeDir P c x d) :
    ∃! l ∈ P.activeFacets x, P.normal l ⬝ᵥ d < 0 := by
  classical
  obtain ⟨_, hxcard⟩ := mem_vertices_iff.mp hx
  obtain ⟨hd_feas, hd_pos⟩ := mem_improvingDirs_iff.mp hd.1
  set σ := P.activeFacets x
  let Z : Finset F := σ.filter (fun i ↦ P.normal i ⬝ᵥ d = 0)
  have hZ_sub : Z ⊆ σ := Finset.filter_subset _ _
  have hZ_card : Z.card = n - 1 := by
    have h := hd.2; rw [zeroActiveCount_def] at h; exact h
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hcd := hd_pos
    rw [Optimization.gradVec_linear] at hcd
    simp at hcd
  have hsdiff_card : (σ \ Z).card = 1 := by
    rw [Finset.card_sdiff_of_subset hZ_sub, hxcard, hZ_card]; omega
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hl_mem : l ∈ σ \ Z := hl_eq ▸ Finset.mem_singleton_self l
  obtain ⟨hl_σ, hl_notZ⟩ := Finset.mem_sdiff.mp hl_mem
  have hl_ne0 : P.normal l ⬝ᵥ d ≠ 0 := fun hz ↦ hl_notZ (Finset.mem_filter.mpr ⟨hl_σ, hz⟩)
  refine ⟨l, ⟨hl_σ, (mem_feasibleDirs_iff.mp hd_feas l hl_σ).lt_of_ne hl_ne0⟩, ?_⟩
  rintro l' ⟨hl'_σ, hl'_lt⟩
  have hl'_sdiff : l' ∈ σ \ Z :=
    Finset.mem_sdiff.mpr ⟨hl'_σ, fun hmem ↦ hl'_lt.ne (Finset.mem_filter.mp hmem).2⟩
  rw [hl_eq, Finset.mem_singleton] at hl'_sdiff
  exact hl'_sdiff

/-- If `d` is an improving edge direction at a vertex `x ∈ P.vertices` of a non-degenerate
$H$-polytope `P` and `l ∈ P.activeFacets x` satisfies `P.normal l ⬝ᵥ d < 0`, then
`P.normal i ⬝ᵥ d = 0` for every `i ∈ (P.activeFacets x).erase l`. -/
theorem IsNonDegenerate.dotProduct_eq_zero_of_mem_erase_of_isImprovingEdgeDir {F : Type*}
    [Fintype F] [DecidableEq F] {n : ℕ} {P : GeomHPolytope F n} (hP : IsNonDegenerate P)
    {c x d : Fin n → ℝ} {l : F} (hx : x ∈ P.vertices) (hd : IsImprovingEdgeDir P c x d)
    (hl : l ∈ P.activeFacets x) (hld : P.normal l ⬝ᵥ d < 0)
    {i : F} (hi : i ∈ (P.activeFacets x).erase l) : P.normal i ⬝ᵥ d = 0 := by
  obtain ⟨hne, hi_σ⟩ := Finset.mem_erase.mp hi
  by_contra hne0
  have hd_feas := (mem_improvingDirs_iff.mp hd.1).1
  have hi_lt : P.normal i ⬝ᵥ d < 0 := (mem_feasibleDirs_iff.mp hd_feas i hi_σ).lt_of_ne hne0
  obtain ⟨_, _, huniq⟩ := hP.existsUnique_neg_activeFacet_of_isImprovingEdgeDir hx hd
  exact hne ((huniq i ⟨hi_σ, hi_lt⟩).trans (huniq l ⟨hl, hld⟩).symm)

/-- At the reduced working set `P.activeFacets x \ {l}` obtained by dropping the unique outgoing
constraint `l` of an improving edge direction `d` at a vertex `x`, a feasible improving direction
`d'` is maximally active if and only if `d' = α • d` for some `0 < α`. -/
theorem IsNonDegenerate.isMaxZeroImprovingDir_erase_iff_exists_pos_smul {F : Type*} [Fintype F]
    [DecidableEq F] {n : ℕ} {P : GeomHPolytope F n} (hP : IsNonDegenerate P)
    {c x d d' : Fin n → ℝ} {l : F} (hx : x ∈ P.vertices)
    (hd : IsImprovingEdgeDir P c x d) (hl : l ∈ P.activeFacets x)
    (hld : P.normal l ⬝ᵥ d < 0) :
    IsMaxZeroImprovingDir P (fun y ↦ c ⬝ᵥ y) x (P.activeFacets x \ {l}) d' ↔
      ∃ α : ℝ, 0 < α ∧ d' = α • d := by
  classical
  obtain ⟨hxP, hxcard⟩ := mem_vertices_iff.mp hx
  obtain ⟨hd_feas, hd_pos⟩ := mem_improvingDirs_iff.mp hd.1
  set σ := P.activeFacets x
  set A_mid := σ \ {l}
  have hA_eq_erase : A_mid = σ.erase l := Finset.sdiff_singleton_eq_erase l σ
  have hA_card : A_mid.card = n - 1 := by rw [hA_eq_erase, Finset.card_erase_of_mem hl, hxcard]
  have hd_zero_mid : ∀ i ∈ A_mid, P.normal i ⬝ᵥ d = 0 := fun i hi ↦
    hP.dotProduct_eq_zero_of_mem_erase_of_isImprovingEdgeDir hx hd hl hld (hA_eq_erase ▸ hi)
  have hz_d : zeroActiveCount P A_mid d = n - 1 := by
    have hfilt : (@Finset.filter F (fun i ↦ P.normal i ⬝ᵥ d = 0)
        (Classical.decPred _) A_mid) = A_mid :=
      Finset.filter_true_of_mem hd_zero_mid
    rw [zeroActiveCount_def, hfilt, hA_card]
  rw [isMaxZeroImprovingDir_iff]
  refine ⟨fun ⟨hd', hmax⟩ ↦ ?_, ?_⟩
  · have hz_le : zeroActiveCount P A_mid d' ≤ n - 1 := by
      rw [zeroActiveCount_def, ← hA_card]; exact Finset.card_filter_le _ _
    have hz_eq : zeroActiveCount P A_mid d' = A_mid.card := by
      rw [hA_card]; exact le_antisymm hz_le (hz_d ▸ hmax d hd.1)
    have hfilt_eq : (@Finset.filter F (fun i ↦ P.normal i ⬝ᵥ d' = 0)
        (Classical.decPred _) A_mid) = A_mid :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [← zeroActiveCount_def, hz_eq])
    have hd'_zero_mid : ∀ i ∈ A_mid, P.normal i ⬝ᵥ d' = 0 := fun i hi ↦ by
      rw [← hfilt_eq] at hi; exact (Finset.mem_filter.mp hi).2
    have hσne : (P.faceSet σ).Nonempty :=
      ⟨x, (subset_activeFacets_iff_mem_faceSet hxP).mp Finset.Subset.rfl⟩
    obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq hσne hxcard
    let lf : σ := ⟨l, hl⟩
    have hd_exp : d = (P.normal l ⬝ᵥ d) • u lf := by
      conv_lhs => rw [eq_sum_dotProduct_smul_dual (hP σ hσne) hxcard hu d]
      exact Fintype.sum_eq_single lf fun f hne ↦ by
        have hf_mid : f.1 ∈ A_mid :=
          hA_eq_erase ▸ Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), f.2⟩
        rw [hd_zero_mid f.1 hf_mid, zero_smul]
    have hd'_exp : d' = (P.normal l ⬝ᵥ d') • u lf := by
      conv_lhs => rw [eq_sum_dotProduct_smul_dual (hP σ hσne) hxcard hu d']
      exact Fintype.sum_eq_single lf fun f hne ↦ by
        have hf_mid : f.1 ∈ A_mid :=
          hA_eq_erase ▸ Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), f.2⟩
        rw [hd'_zero_mid f.1 hf_mid, zero_smul]
    let α : ℝ := (P.normal l ⬝ᵥ d') / (P.normal l ⬝ᵥ d)
    have hd'_eq : d' = α • d := by
      rw [hd_exp, hd'_exp, smul_smul, div_mul_cancel₀ _ hld.ne]
    have hcd : 0 < c ⬝ᵥ d := by simpa [Optimization.gradVec_linear] using hd_pos
    have hcd' : 0 < c ⬝ᵥ d' := by
      simpa [Optimization.gradVec_linear] using (mem_improvingDirs_iff.mp hd').2
    rw [hd'_eq, dotProduct_smul, smul_eq_mul] at hcd'
    exact ⟨α, pos_of_mul_pos_left hcd' hcd.le, hd'_eq⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨mem_improvingDirs_iff.mpr ⟨mem_feasibleDirs_iff.mpr fun i hi ↦ ?_, ?_⟩,
      fun d'' _ ↦ ?_⟩
    · rw [dotProduct_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hα.le (mem_feasibleDirs_iff.mp hd_feas i hi)
    · have hcd : 0 < c ⬝ᵥ d := by simpa [Optimization.gradVec_linear] using hd_pos
      rw [Optimization.gradVec_linear, dotProduct_smul, smul_eq_mul]
      exact mul_pos hα hcd
    · have hz_α : zeroActiveCount P A_mid (α • d) = n - 1 := by
        have hfilt : (@Finset.filter F (fun i ↦ P.normal i ⬝ᵥ (α • d) = 0)
            (Classical.decPred _) A_mid) = A_mid :=
          Finset.filter_true_of_mem fun i hi ↦ by
            rw [dotProduct_smul, smul_eq_mul, hd_zero_mid i hi, mul_zero]
        rw [zeroActiveCount_def, hfilt, hA_card]
      rw [hz_α, zeroActiveCount_def, ← hA_card]
      exact Finset.card_filter_le _ _

/-- Moving from a vertex `x ∈ P.vertices` of a bounded non-degenerate $H$-polytope `P` along an
improving edge direction `d` (with outgoing facet `l ∈ P.activeFacets x`, `P.normal l ⬝ᵥ d < 0`) by
step length `linearStepLen P x d` produces an adjacent vertex `y := x + linearStepLen P x d • d`
with strictly larger linear objective `c ⬝ᵥ x < c ⬝ᵥ y`, `l ∉ P.activeFacets y`, and a unique
entering constraint `j ∈ P.activeFacets y \ (P.activeFacets x \ {l})` satisfying
`P.activeFacets y = insert j (P.activeFacets x \ {l})`. -/
theorem IsNonDegenerate.linearStep_vertex_properties {F : Type*} [Fintype F] [DecidableEq F]
    {n : ℕ} {P : GeomHPolytope F n} (hbdd : Bornology.IsBounded P.carrier)
    (hP : IsNonDegenerate P) {c x d : Fin n → ℝ} {l : F} (hx : x ∈ P.vertices)
    (hd : IsImprovingEdgeDir P c x d) (hl : l ∈ P.activeFacets x)
    (hld : P.normal l ⬝ᵥ d < 0) :
    let y := x + linearStepLen P x d • d
    y ∈ P.vertices ∧ c ⬝ᵥ x < c ⬝ᵥ y ∧ l ∉ P.activeFacets y ∧
      ∃! j : F, j ∈ P.activeFacets y \ (P.activeFacets x \ {l}) ∧
        P.activeFacets y = insert j (P.activeFacets x \ {l}) := by
  classical
  dsimp only
  obtain ⟨hxP, hxcard⟩ := mem_vertices_iff.mp hx
  let f : (Fin n → ℝ) → ℝ := fun z ↦ c ⬝ᵥ z
  have hcd : 0 < c ⬝ᵥ d := by
    simpa [Optimization.gradVec_linear] using (mem_improvingDirs_iff.mp hd.1).2
  have hcont : Continuous (Optimization.gradVec f) := by
    have heq : Optimization.gradVec f = fun _ ↦ c :=
      funext fun z ↦ Optimization.gradVec_linear c z
    rw [heq]; exact continuous_const
  have hdiff : Differentiable ℝ f := by
    have hpoly : f = fun z ↦
        MvPolynomial.eval z (∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i) := by
      ext z; simp [f, dotProduct]
    rw [hpoly]; exact Optimization.differentiable_mvPolynomial_eval _
  have hstep_eq : activeSetStepLen P f x d = linearStepLen P x d :=
    activeSetStepLen_linear_eq P hcd
  set μstar := linearStepLen P x d
  set y := x + μstar • d
  have hμ_pos : 0 < μstar := hstep_eq ▸ activeSetStepLen_pos hbdd hcont hxP hd.1
  have hy_mem : y ∈ P.carrier := by
    have h := add_activeSetStepLen_smul_mem_carrier hbdd hcont hxP hd.1
    rwa [hstep_eq] at h
  have hlt : c ⬝ᵥ x < c ⬝ᵥ y := by
    have h := lt_of_activeSetStepLen hbdd hdiff hcont hxP hd.1
    rwa [hstep_eq] at h
  have hl_not_y : l ∉ P.activeFacets y := by
    rw [mem_activeFacets_iff]
    have hdot : P.normal l ⬝ᵥ y = P.normal l ⬝ᵥ x + μstar * (P.normal l ⬝ᵥ d) := by
      simp [y, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot, mem_activeFacets_iff.mp hl]
    linarith [mul_neg_of_pos_of_neg hμ_pos hld]
  set A_mid := P.activeFacets x \ {l}
  have hA_eq_erase : A_mid = (P.activeFacets x).erase l := Finset.sdiff_singleton_eq_erase l _
  have hA_sub_y : A_mid ⊆ P.activeFacets y := fun i hi ↦ by
    rw [mem_activeFacets_iff]
    have hi_x : i ∈ P.activeFacets x := (Finset.mem_sdiff.mp hi).1
    have hi_d : P.normal i ⬝ᵥ d = 0 :=
      hP.dotProduct_eq_zero_of_mem_erase_of_isImprovingEdgeDir hx hd hl hld (hA_eq_erase ▸ hi)
    have hdot : P.normal i ⬝ᵥ y = P.normal i ⬝ᵥ x + μstar * (P.normal i ⬝ᵥ d) := by
      simp [y, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot, mem_activeFacets_iff.mp hi_x, hi_d, mul_zero, add_zero]
  have hy_grad_pos : 0 < Optimization.gradVec f (x + activeSetStepLen P f x d • d) ⬝ᵥ d := by
    rw [Optimization.gradVec_linear]; exact hcd
  obtain ⟨j₀, hj₀, _⟩ :=
    exists_new_activeFacet_of_activeSetStepLen hbdd hcont hxP hd.1 hy_grad_pos
  rw [hstep_eq] at hj₀
  have hj₀_sdiff : j₀ ∈ P.activeFacets y \ A_mid := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hj₀).1,
      fun hmem ↦ (Finset.mem_sdiff.mp hj₀).2 (Finset.mem_sdiff.mp hmem).1⟩
  have hn_pos : 1 ≤ n := by
    have h := Finset.card_pos.mpr ⟨l, hl⟩; omega
  have hA_card : A_mid.card = n - 1 := by rw [hA_eq_erase, Finset.card_erase_of_mem hl, hxcard]
  have hcard_ins : ∀ j ∈ P.activeFacets y \ A_mid, (insert j A_mid).card = n := fun j hj ↦ by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2, hA_card]; omega
  have hy_card_le : (P.activeFacets y).card ≤ n := hP.card_activeFacets_le hy_mem
  have hy_eq_ins : ∀ j ∈ P.activeFacets y \ A_mid, P.activeFacets y = insert j A_mid := fun j hj ↦
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (Finset.mem_sdiff.mp hj).1 hA_sub_y)
      (hy_card_le.trans (hcard_ins j hj).symm.le)).symm
  have hy_v : y ∈ P.vertices :=
    mem_vertices_iff.mpr ⟨hy_mem, by rw [hy_eq_ins j₀ hj₀_sdiff, hcard_ins j₀ hj₀_sdiff]⟩
  refine ⟨hy_v, hlt, hl_not_y, j₀, ⟨hj₀_sdiff, hy_eq_ins j₀ hj₀_sdiff⟩, ?_⟩
  rintro j' ⟨hj'_sdiff, _⟩
  have heq_ins : insert j' A_mid = insert j₀ A_mid :=
    (hy_eq_ins j' hj'_sdiff).symm.trans (hy_eq_ins j₀ hj₀_sdiff)
  have hj'_mem : j' ∈ insert j₀ A_mid := heq_ins ▸ Finset.mem_insert_self j' A_mid
  rcases Finset.mem_insert.mp hj'_mem with rfl | hmemA
  · rfl
  · exact absurd hmemA (Finset.mem_sdiff.mp hj'_sdiff).2

end SimplexStructure

/-! ### 3. Step and trace equivalence between the simplex and active-set methods -/
section SimplexActiveSetEquiv

/-- Every simplex transition preserves the vertex-state invariant `s.1 ∈ P.vertices` and
`s.2 = P.activeFacets s.1` on a bounded non-degenerate $H$-polytope. -/
theorem IsSimplexStep.mem_vertices_and_activeFacets {F : Type*} [Fintype F] [DecidableEq F]
    {n : ℕ} {P : GeomHPolytope F n} (hbdd : Bornology.IsBounded P.carrier)
    (hP : IsNonDegenerate P) {c : Fin n → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    (hstep : IsSimplexStep P c s s') : s'.1 ∈ P.vertices ∧ s'.2 = P.activeFacets s'.1 := by
  rw [isSimplexStep_iff] at hstep
  obtain ⟨hs_v, hs_act, _, d, hd_edge, l, hl_s2, hld, _, j, hj, hs'⟩ := hstep
  obtain ⟨_, hs_card⟩ := mem_vertices_iff.mp hs_v
  have hl_act : l ∈ P.activeFacets s.1 := hs_act ▸ hl_s2
  obtain ⟨hy_v, _, _, j₀, ⟨_, hy_eq⟩, huniq⟩ :=
    hP.linearStep_vertex_properties hbdd hs_v hd_edge hl_act hld
  have hy_mem : s.1 + linearStepLen P s.1 d • d ∈ P.carrier := (mem_vertices_iff.mp hy_v).1
  have hj_sdiff : j ∈ P.activeFacets (s.1 + linearStepLen P s.1 d • d) \
      (P.activeFacets s.1 \ {l}) := by
    have h1 : j ∈ P.activeFacets (s.1 + linearStepLen P s.1 d • d) \ (P.activeFacets s.1).erase l :=
      hs_act ▸ hj
    rwa [← Finset.sdiff_singleton_eq_erase] at h1
  have hcard_ins : (insert j (P.activeFacets s.1 \ {l})).card = n := by
    have h1 : (P.activeFacets s.1 \ {l}).card = n - 1 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hl_act, hs_card]
    have hn_pos : 1 ≤ n := by have h := Finset.card_pos.mpr ⟨l, hl_act⟩; omega
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj_sdiff).2, h1]; omega
  have heq_ins : P.activeFacets (s.1 + linearStepLen P s.1 d • d) =
      insert j (P.activeFacets s.1 \ {l}) :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (Finset.mem_sdiff.mp hj_sdiff).1 fun i hi ↦ by
        have hi' : i ∈ s.2.erase l := by
          rw [Finset.sdiff_singleton_eq_erase, ← hs_act] at hi; exact hi
        have hi_x : i ∈ P.activeFacets s.1 := hs_act ▸ Finset.mem_of_mem_erase hi'
        have hi_d : P.normal i ⬝ᵥ d = 0 :=
          hP.dotProduct_eq_zero_of_mem_erase_of_isImprovingEdgeDir hs_v hd_edge hl_act hld
            (hs_act ▸ hi')
        rw [mem_activeFacets_iff]
        have hdot : P.normal i ⬝ᵥ (s.1 + linearStepLen P s.1 d • d) =
            P.normal i ⬝ᵥ s.1 + linearStepLen P s.1 d * (P.normal i ⬝ᵥ d) := by
          simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        rw [hdot, mem_activeFacets_iff.mp hi_x, hi_d, mul_zero, add_zero])
      ((hP.card_activeFacets_le hy_mem).trans hcard_ins.symm.le)).symm
  have hj_eq : j = j₀ := huniq j ⟨hj_sdiff, heq_ins⟩
  rw [hs']
  refine ⟨hy_v, ?_⟩
  dsimp only
  rw [hy_eq, ← hj_eq, Finset.sdiff_singleton_eq_erase, ← hs_act]

/-- **Main step equivalence theorem (Fletcher, Exercise 8.17)**: on a primal non-degenerate
facet $H$-polytope `P`, starting from any simplex vertex state `s` (`s.1 ∈ P.vertices` and
`s.2 = P.activeFacets s.1`), a vertex-to-vertex simplex pivot `IsSimplexStep P c s s'` occurs if
and only if `IsActiveSetStep P (fun y ↦ c ⬝ᵥ y) s s'` holds. -/
theorem isSimplexStep_iff_isActiveSetStep {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : IsNonDegenerate P)
    (c : Fin n → ℝ) {s s' : (Fin n → ℝ) × Finset F}
    (hs_v : s.1 ∈ P.vertices) (hs_act : s.2 = P.activeFacets s.1) :
    IsSimplexStep P c s s' ↔ IsActiveSetStep P (fun y ↦ c ⬝ᵥ y) s s' := by
  let f : (Fin n → ℝ) → ℝ := fun y ↦ c ⬝ᵥ y
  constructor
  · intro hsimp
    rw [isSimplexStep_iff] at hsimp
    obtain ⟨_, _, _, d, hd_edge, l, hl_s2, hld, hzero_mid, j, hj_sdiff, hs'⟩ := hsimp
    have hd_max : IsMaxZeroImprovingDir P f s.1 s.2 d := by
      rw [hs_act]; exact (hP.isMaxZeroImprovingDir_vertex_iff_isImprovingEdgeDir hs_v).mpr hd_edge
    have hcd : 0 < c ⬝ᵥ d := by
      simpa [Optimization.gradVec_linear] using (mem_improvingDirs_iff.mp hd_edge.1).2
    have hstep_eq : activeSetStepLen P f s.1 d = linearStepLen P s.1 d :=
      activeSetStepLen_linear_eq P hcd
    have hy_grad : 0 < Optimization.gradVec f (s.1 + activeSetStepLen P f s.1 d • d) ⬝ᵥ d := by
      rw [Optimization.gradVec_linear]; exact hcd
    rw [isActiveSetStep_iff]
    refine ⟨d, hd_max, s.2.erase l,
      Or.inl ⟨⟨l, hl_s2, hld.ne⟩, l, hl_s2, hld, rfl⟩,
      Or.inr ⟨hzero_mid, Or.inl ⟨hy_grad, j, ?_, ?_⟩⟩⟩
    · rwa [hstep_eq]
    · rw [hstep_eq]; exact hs'
  · intro has
    have hncrit : ¬ IsCriticalPoint P f s.1 := has.not_isCriticalPoint
    rw [isActiveSetStep_iff] at has
    obtain ⟨d, hd_max, A_mid, hmid, hnext⟩ := has
    have hd_edge : IsImprovingEdgeDir P c s.1 d := by
      have h := hd_max; rw [hs_act] at h
      exact (hP.isMaxZeroImprovingDir_vertex_iff_isImprovingEdgeDir hs_v).mp h
    obtain ⟨l, ⟨hl_act, hld⟩, huniq_l⟩ :=
      hP.existsUnique_neg_activeFacet_of_isImprovingEdgeDir hs_v hd_edge
    have hl_s2 : l ∈ s.2 := hs_act ▸ hl_act
    have hzero_erase : ∀ i ∈ s.2.erase l, P.normal i ⬝ᵥ d = 0 := fun i hi ↦
      hP.dotProduct_eq_zero_of_mem_erase_of_isImprovingEdgeDir hs_v hd_edge hl_act hld
        (hs_act ▸ hi)
    have hmid_eq : A_mid = s.2.erase l := by
      rcases hmid with ⟨_, l', hl'_s2, hl'_lt, rfl⟩ | ⟨hall_zero, _⟩
      · have hl'_eq : l' = l := huniq_l l' ⟨hs_act ▸ hl'_s2, hl'_lt⟩
        rw [hl'_eq]
      · exact absurd (hall_zero l hl_s2) hld.ne
    rcases hnext with ⟨⟨i₀, hi₀, hne₀⟩, _⟩ | ⟨_, hnext_move⟩
    · exact absurd (hzero_erase i₀ (hmid_eq ▸ hi₀)) hne₀
    · dsimp only at hnext_move
      have hcd : 0 < c ⬝ᵥ d := by
        simpa [Optimization.gradVec_linear] using (mem_improvingDirs_iff.mp hd_edge.1).2
      have hstep_eq : activeSetStepLen P f s.1 d = linearStepLen P s.1 d :=
        activeSetStepLen_linear_eq P hcd
      have hy_grad : 0 < Optimization.gradVec f (s.1 + activeSetStepLen P f s.1 d • d) ⬝ᵥ d := by
        rw [Optimization.gradVec_linear]; exact hcd
      rcases hnext_move with ⟨_, j, hj, hs'⟩ | ⟨hle, _⟩
      · rw [isSimplexStep_iff]
        refine ⟨hs_v, hs_act, hncrit, d, hd_edge, l, hl_s2, hld, hzero_erase, j, ?_, ?_⟩
        · rwa [← hmid_eq, ← hstep_eq]
        · rw [← hmid_eq, ← hstep_eq]; exact hs'
      · exact absurd hy_grad hle.not_gt

/-- **Trace equivalence theorem**: on a bounded non-degenerate facet $H$-polytope `P`, a finite
state list `L` whose initial state is a simplex vertex state (`s.1 ∈ P.vertices` and
`s.2 = P.activeFacets s.1`) is a relational simplex trace `IsSimplexTrace P c L` if and only if
it is a relational active-set trace `IsActiveSetTrace P (fun y ↦ c ⬝ᵥ y) L`. -/
theorem isSimplexTrace_iff_isActiveSetTrace {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} (hbdd : Bornology.IsBounded P.carrier) (hP : IsNonDegenerate P)
    (c : Fin n → ℝ) {L : List ((Fin n → ℝ) × Finset F)}
    (hhead : ∀ s ∈ L.head?, s.1 ∈ P.vertices ∧ s.2 = P.activeFacets s.1) :
    IsSimplexTrace P c L ↔ IsActiveSetTrace P (fun y ↦ c ⬝ᵥ y) L := by
  induction L with
  | nil => simp
  | cons s L ih =>
    cases L with
    | nil => simp
    | cons s' L =>
      obtain ⟨hs_v, hs_act⟩ := hhead s rfl
      simp only [isSimplexTrace_cons_cons_iff, isActiveSetTrace_cons_cons_iff]
      refine ⟨fun ⟨hsimp, htail⟩ ↦ ?_, fun ⟨has, htail⟩ ↦ ?_⟩
      · have has := (isSimplexStep_iff_isActiveSetStep hP c hs_v hs_act).mp hsimp
        have hs' := hsimp.mem_vertices_and_activeFacets hbdd hP
        exact ⟨has, (ih fun u hu ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
          subst hu; exact hs').mp htail⟩
      · have hsimp := (isSimplexStep_iff_isActiveSetStep hP c hs_v hs_act).mpr has
        have hs' := hsimp.mem_vertices_and_activeFacets hbdd hP
        exact ⟨hsimp, (ih fun u hu ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
          subst hu; exact hs').mpr htail⟩

end SimplexActiveSetEquiv
end PaperLib.GeomHPolytope

/-! ### 4. Concrete two-dimensional unit-cube simplex/active-set benchmark -/
namespace PaperLib.Optimization
section SimplexBenchmarks

private lemma unitCube_two_activeFacets_zero :
    (GeomHPolytope.unitCube 2).activeFacets 0 = {(0, true), (1, true)} := by
  ext ⟨i, b⟩; rcases i with ⟨_ | _ | _, hi⟩ <;> cases b <;> simp; omega

private lemma unitCube_two_activeFacets_e0 :
    (GeomHPolytope.unitCube 2).activeFacets ![1, 0] = {(0, false), (1, true)} := by
  ext ⟨i, b⟩; rcases i with ⟨_ | _ | _, hi⟩ <;> cases b <;> simp; omega

private lemma unitCube_two_activeFacets_one :
    (GeomHPolytope.unitCube 2).activeFacets (fun _ : Fin 2 ↦ 1) = {(0, false), (1, false)} := by
  ext ⟨i, b⟩; rcases i with ⟨_ | _ | _, hi⟩ <;> cases b <;> simp; omega

private lemma unitCube_two_step_from_e0 :
    GeomHPolytope.IsActiveSetStep (GeomHPolytope.unitCube 2) (fun x ↦ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x)
      (![1, 0], (GeomHPolytope.unitCube 2).activeFacets ![1, 0])
      (fun _ : Fin 2 ↦ 1, (GeomHPolytope.unitCube 2).activeFacets (fun _ : Fin 2 ↦ 1)) := by
  classical
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x
  let d : Fin 2 → ℝ := ![0, 1]
  have hd_feas : d ∈ GeomHPolytope.feasibleDirs (GeomHPolytope.unitCube 2) ![1, 0] := by
    rw [GeomHPolytope.mem_feasibleDirs_iff, unitCube_two_activeFacets_e0]; rintro ⟨i, b⟩ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dotProduct, d]
  have hd_pos : 0 < gradVec f ![1, 0] ⬝ᵥ d := by
    dsimp only [f, d]; rw [gradVec_linear]; simp [dotProduct]
  have hzero_d : GeomHPolytope.zeroActiveCount (GeomHPolytope.unitCube 2)
      ((GeomHPolytope.unitCube 2).activeFacets ![1, 0]) d = 1 := by
    rw [GeomHPolytope.zeroActiveCount_def, unitCube_two_activeFacets_e0]
    have h0 : (GeomHPolytope.unitCube 2).normal (0, false) ⬝ᵥ d = 0 := by simp [dotProduct, d]
    have h1 : ¬ ((GeomHPolytope.unitCube 2).normal (1, true) ⬝ᵥ d = 0) := by simp [dotProduct, d]
    rw [Finset.filter_insert, Finset.filter_singleton]; split_ifs; simp
  have hd_max : GeomHPolytope.IsMaxZeroImprovingDir (GeomHPolytope.unitCube 2) f ![1, 0]
      ((GeomHPolytope.unitCube 2).activeFacets ![1, 0]) d := by
    rw [GeomHPolytope.isMaxZeroImprovingDir_iff]
    refine ⟨GeomHPolytope.mem_improvingDirs_iff.mpr ⟨hd_feas, hd_pos⟩, fun d' hd' ↦ ?_⟩
    rw [hzero_d, GeomHPolytope.zeroActiveCount_def, unitCube_two_activeFacets_e0,
      Finset.filter_insert, Finset.filter_singleton]
    split_ifs with h0 h1
    · have h0' : d' 0 = 0 := by simpa [dotProduct] using h0
      have h1' : d' 1 = 0 := by simpa [dotProduct] using h1
      exact absurd (funext fun i ↦ by fin_cases i <;> [exact h0'; exact h1'])
        (GeomHPolytope.ne_zero_of_mem_improvingDirs hd')
    · simp
    · simp
    · decide
  have hstep_len : GeomHPolytope.activeSetStepLen (GeomHPolytope.unitCube 2) f ![1, 0] d = 1 := by
    rw [GeomHPolytope.activeSetStepLen_def]
    set S : Set ℝ := {μ : ℝ | 0 ≤ μ ∧ ((![1, 0] : Fin 2 → ℝ) + μ • d ∉
      (GeomHPolytope.unitCube 2).carrier ∨
      gradVec f ((![1, 0] : Fin 2 → ℝ) + μ • d) ⬝ᵥ d ≤ 0)}
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (le_csInf ⟨2, by norm_num, Or.inl fun hmem ↦ ?_⟩ fun μ ⟨h0, hcond⟩ ↦ ?_)
    · have hbddS : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
      have hmemS : (1 + ε / 2 : ℝ) ∈ S := ⟨by positivity, Or.inl fun hmem ↦ by
        rw [GeomHPolytope.mem_unitCube_carrier_iff] at hmem
        have h := (hmem 1).2; simp [d] at h; linarith⟩
      exact (csInf_le hbddS hmemS).trans_lt (by linarith)
    · rw [GeomHPolytope.mem_unitCube_carrier_iff] at hmem; have h := (hmem 1).2; simp [d] at h
    · by_contra hlt; have hμ1 : μ < 1 := lt_of_not_ge hlt
      rcases hcond with hnot | hle
      · exact hnot (GeomHPolytope.mem_unitCube_carrier_iff.mpr fun i ↦ by
          fin_cases i <;> [simp [d]; simpa [d] using ⟨h0, hμ1.le⟩])
      · have hg : gradVec f ((![1, 0] : Fin 2 → ℝ) + μ • d) ⬝ᵥ d = 1 := by
          dsimp only [f, d]; rw [gradVec_linear]; simp [dotProduct]
        linarith
  rw [GeomHPolytope.isActiveSetStep_iff]
  have hdrop : ∃ i ∈ (GeomHPolytope.unitCube 2).activeFacets ![1, 0],
      (GeomHPolytope.unitCube 2).normal i ⬝ᵥ d ≠ 0 :=
    ⟨(1, true), by rw [unitCube_two_activeFacets_e0]; simp, by simp [dotProduct, d]⟩
  have hmid_eq : ({(0, false)} : Finset (Fin 2 × Bool)) =
      ((GeomHPolytope.unitCube 2).activeFacets ![1, 0]).erase (1, true) := by
    rw [unitCube_two_activeFacets_e0]; decide
  refine ⟨d, hd_max, {(0, false)}, Or.inl ⟨hdrop, (1, true),
      by rw [unitCube_two_activeFacets_e0]; simp, by simp [dotProduct, d], hmid_eq⟩,
    Or.inr ⟨by simp [dotProduct, d], ?_⟩⟩
  have hy : (![1, 0] : Fin 2 → ℝ) +
      GeomHPolytope.activeSetStepLen (GeomHPolytope.unitCube 2) f ![1, 0] d • d =
      fun _ : Fin 2 ↦ 1 := by
    rw [hstep_len, funext_iff, Fin.forall_fin_two]; simp [d]
  dsimp only; rw [hy]
  refine Or.inl ⟨by dsimp only [f, d]; rw [gradVec_linear]; simp [dotProduct],
    (1, false), by rw [Finset.mem_sdiff, unitCube_two_activeFacets_one]; simp, ?_⟩
  rw [unitCube_two_activeFacets_one, Finset.pair_comm]

/-- Concrete non-vacuity and equivalence benchmark on `GeomHPolytope.unitCube 2` with linear
objective `y ↦ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ y`: the vertex trajectory `(0, 0) → (1, 0) → (1, 1)` is
simultaneously a maximal relational simplex trace and a maximal relational active-set trace. -/
theorem unitCube_two_maximal_trace :
    let P := GeomHPolytope.unitCube 2
    let c : Fin 2 → ℝ := ![1, 1]
    let s₀ : (Fin 2 → ℝ) × Finset (Fin 2 × Bool) := (0, P.activeFacets 0)
    let s₁ : (Fin 2 → ℝ) × Finset (Fin 2 × Bool) := (![1, 0], P.activeFacets ![1, 0])
    let s₂ : (Fin 2 → ℝ) × Finset (Fin 2 × Bool) :=
      (fun _ : Fin 2 ↦ 1, P.activeFacets (fun _ : Fin 2 ↦ 1))
    s₀.1 ∈ P.vertices ∧ s₂.1 ∈ P.vertices ∧
      GeomHPolytope.IsMaximalSimplexTrace P c [s₀, s₁, s₂] ∧
      GeomHPolytope.IsMaximalActiveSetTrace P (fun y ↦ c ⬝ᵥ y) [s₀, s₁, s₂] := by
  dsimp only
  set P := GeomHPolytope.unitCube 2
  set c : Fin 2 → ℝ := ![1, 1]
  set s₀ : (Fin 2 → ℝ) × Finset (Fin 2 × Bool) := (0, P.activeFacets 0)
  set s₁ : (Fin 2 → ℝ) × Finset (Fin 2 × Bool) := (![1, 0], P.activeFacets ![1, 0])
  set s₂ : (Fin 2 → ℝ) × Finset (Fin 2 × Bool) :=
    (fun _ : Fin 2 ↦ 1, P.activeFacets (fun _ : Fin 2 ↦ 1))
  have hP_cs : P.IsCompactSimpleHPolytope := GeomHPolytope.isCompactSimpleHPolytope_unitCube 2
  have hs₀_v : s₀.1 ∈ P.vertices := by
    rw [GeomHPolytope.unitCube_vertices_eq]; intro i; exact Or.inl rfl
  have hs₂_v : s₂.1 ∈ P.vertices := by
    rw [GeomHPolytope.unitCube_vertices_eq]; intro i; exact Or.inr rfl
  have has_trace : GeomHPolytope.IsActiveSetTrace P (fun y ↦ c ⬝ᵥ y) [s₀, s₁, s₂] :=
    GeomHPolytope.IsActiveSetTrace.cons unitCube_two_step_from_zero
      (GeomHPolytope.IsActiveSetTrace.cons unitCube_two_step_from_e0
        (GeomHPolytope.IsActiveSetTrace.singleton s₂))
  have hsimp_trace : GeomHPolytope.IsSimplexTrace P c [s₀, s₁, s₂] :=
    (GeomHPolytope.isSimplexTrace_iff_isActiveSetTrace hP_cs.isBounded
      (GeomHPolytope.IsCompactSimpleHPolytope.isNonDegenerate hP_cs) c fun u hu ↦ by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
        subst hu; exact ⟨hs₀_v, rfl⟩).mpr has_trace
  refine ⟨hs₀_v, hs₂_v, ⟨hsimp_trace, s₂, rfl, unitCube_two_isCriticalPoint_one⟩,
    GeomHPolytope.isMaximalActiveSetTrace_iff.mpr
      ⟨has_trace, s₂, rfl, unitCube_two_isCriticalPoint_one⟩⟩

end SimplexBenchmarks
end PaperLib.Optimization
