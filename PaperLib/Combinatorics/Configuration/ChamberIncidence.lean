/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Configuration.DesarguesPlane
public import PaperLib.Combinatorics.Tiling.DelaneyDress.Symbol

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chamber Complex Incidence Realizations in Affine Planes

This module associates geometric edge lines in a combinatorial affine plane
(`Configuration.AffinePlane`) to 2-dimensional Delaney–Dress chamber complexes (`ChamberComplex`)
equipped with a vertex assignment `v : D → P`.

## Main definitions

- `PaperLib.Combinatorics.Configuration.chamberEdgeLine`: the affine line
  `Configuration.lineOf L (hv d)` joining `v d` and `v (C.s₀ d)` (unfolded by
  `chamberEdgeLine_def`).
- `PaperLib.Combinatorics.Configuration.polyVertex`: canonical vertex map `ZMod n × Bool → P`
  along a closed polygon `γ : ZMod n → P` (unfolded by `polyVertex_def`, `polyVertex_true`,
  `polyVertex_false`).
- `PaperLib.Combinatorics.Configuration.pentagonCoord`: a convex coordinate pentagon in `ℚ × ℚ`
  (unfolded by `pentagonCoord_def`).

## Main results

- **Incidence and involution invariance**: `mem_chamberEdgeLine_self`, `mem_chamberEdgeLine_s₀`,
  `eq_chamberEdgeLine`, `chamberEdgeLine_eq_iff`, `chamberEdgeLine_s₀`,
  `chamberEdgeLine_s₁_s₁`, `chamberEdgeLine_s₂_s₂`, `chamberEdgeLine_s₂`,
  `chamberEdgeLine_s₀_s₂`, `chamberEdgeLine_const_on_edgeOrbit`, and
  `mem_chamberEdgeLine_of_mem_edgeOrbit`.
- **Non-parallel corners and functoriality**: `chamberEdgeLine_not_parallel_of_s₁_triangle`,
  `notMem_chamberEdgeLine_of_noncollinear`, `interPoint_chamberEdgeLine_s₁`,
  `chamberEdgeLine_iso`, and `chamberEdgeLine_chamberEquiv`.
- **Polygonal realizations and coordinate pentagon**: `polyVertex_polyS₁`, `polyVertex_ne_polyS₀`,
  `chamberEdgeLine_polygonChamberComplex_false`, `chamberEdgeLine_polygonChamberComplex_true`,
  `chamberEdgeLine_mirrorPolygonChamberComplex_const_on_edgeOrbit`, `pentagonCoord_ne_succ`,
  `pentagonCoord_triple_noncollinear`, and `pentagonCoord_interPoint_s₁`.

## References

- R. Hartshorne, *Geometry: Euclid and Beyond*, Undergraduate Texts in Mathematics, Springer,
  New York, 2000, Chapter 6.
- F. Buekenhout and A. M. Cohen, *Diagram Geometry: Related to Classical Groups and Buildings*,
  Ergebnisse der Mathematik und ihrer Grenzgebiete 57, Springer, Heidelberg, 2013, Chapter 1.
- A. W. M. Dress and D. H. Huson, *On tilings of the plane*, Geometriae Dedicata 24 (1987),
  295–310.

## Tags

chamber complex, affine plane, incidence geometry, polygon realization
-/

public section

namespace PaperLib.Combinatorics.Configuration

open PaperLib

section ChamberEdgeLine

variable {D P : Type*} (L : Type*) [Membership P L] [Configuration.AffinePlane P L]

/-- Geometric edge line in an affine plane `(P, L)` attached to a chamber `d : D` of a
2-dimensional chamber complex `C` along a vertex map `v : D → P` satisfying
`∀ d, v d ≠ v (C.s₀ d)`. -/
noncomputable def chamberEdgeLine (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) : L :=
  Configuration.lineOf L (hv d)

variable {L}

/-- Definitional unfolding of `chamberEdgeLine`. -/
lemma chamberEdgeLine_def (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) :
    chamberEdgeLine L C v hv d = Configuration.lineOf L (hv d) := by
  unfold chamberEdgeLine; rfl

/-- The vertex `v d` lies on `chamberEdgeLine L C v hv d`. -/
@[simp] theorem mem_chamberEdgeLine_self (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) :
    v d ∈ chamberEdgeLine L C v hv d := by
  rw [chamberEdgeLine_def]; exact Configuration.mem_lineOf_left (L := L) (hv d)

/-- The `s₀`-opposite vertex `v (C.s₀ d)` lies on `chamberEdgeLine L C v hv d`. -/
@[simp] theorem mem_chamberEdgeLine_s₀ (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) :
    v (C.s₀ d) ∈ chamberEdgeLine L C v hv d := by
  rw [chamberEdgeLine_def]; exact Configuration.mem_lineOf_right (L := L) (hv d)

/-- Any line containing both `v d` and `v (C.s₀ d)` equals `chamberEdgeLine L C v hv d`. -/
theorem eq_chamberEdgeLine {C : ChamberComplex D} {v : D → P}
    {hv : ∀ d : D, v d ≠ v (C.s₀ d)} {d : D} {l : L}
    (h₁ : v d ∈ l) (h₂ : v (C.s₀ d) ∈ l) : l = chamberEdgeLine L C v hv d := by
  rw [chamberEdgeLine_def]; exact Configuration.eq_lineOf (L := L) (h := hv d) h₁ h₂

/-- Characterization of equality with `chamberEdgeLine L C v hv d`. -/
theorem chamberEdgeLine_eq_iff {C : ChamberComplex D} {v : D → P}
    {hv : ∀ d : D, v d ≠ v (C.s₀ d)} {d : D} {l : L} :
    chamberEdgeLine L C v hv d = l ↔ v d ∈ l ∧ v (C.s₀ d) ∈ l := by
  rw [chamberEdgeLine_def, Configuration.lineOf_eq_iff]

/-- The edge line is invariant under the 0-involution `C.s₀`. -/
@[simp] theorem chamberEdgeLine_s₀ (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) :
    chamberEdgeLine L C v hv (C.s₀ d) = chamberEdgeLine L C v hv d := by
  rw [chamberEdgeLine_def, chamberEdgeLine_def, Configuration.lineOf_comm (L := L) (hv d)]
  have h1 : v (C.s₀ d) ∈ Configuration.lineOf L (hv d).symm :=
    Configuration.mem_lineOf_left (L := L) (hv d).symm
  have h2 : v (C.s₀ (C.s₀ d)) ∈ Configuration.lineOf L (hv d).symm := by
    rw [C.s₀_apply_s₀]; exact Configuration.mem_lineOf_right (L := L) (hv d).symm
  exact (Configuration.eq_lineOf (L := L) (h := hv (C.s₀ d)) h1 h2).symm

/-- Applying `C.s₁` twice leaves `chamberEdgeLine` unchanged. -/
theorem chamberEdgeLine_s₁_s₁ (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) :
    chamberEdgeLine L C v hv (C.s₁ (C.s₁ d)) = chamberEdgeLine L C v hv d := by
  rw [C.s₁_apply_s₁]

/-- Applying `C.s₂` twice leaves `chamberEdgeLine` unchanged. -/
theorem chamberEdgeLine_s₂_s₂ (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) :
    chamberEdgeLine L C v hv (C.s₂ (C.s₂ d)) = chamberEdgeLine L C v hv d := by
  rw [C.s₂_apply_s₂]

/-- When `v` is invariant under the edge-crossing involution `C.s₂`, `chamberEdgeLine` is
invariant under `C.s₂`. -/
theorem chamberEdgeLine_s₂ (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (hs₂ : ∀ d : D, v (C.s₂ d) = v d) (d : D) :
    chamberEdgeLine L C v hv (C.s₂ d) = chamberEdgeLine L C v hv d := by
  refine (eq_chamberEdgeLine (L := L) (hv := hv) ?_ ?_).symm
  · rw [hs₂ d]; exact mem_chamberEdgeLine_self C v hv d
  · rw [C.s₀_s₂_apply, hs₂ (C.s₀ d)]; exact mem_chamberEdgeLine_s₀ C v hv d

/-- Under `C.s₂`-invariance of `v`, `chamberEdgeLine` is invariant under `C.s₀ ∘ C.s₂`. -/
theorem chamberEdgeLine_s₀_s₂ (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (hs₂ : ∀ d : D, v (C.s₂ d) = v d) (d : D) :
    chamberEdgeLine L C v hv (C.s₀ (C.s₂ d)) = chamberEdgeLine L C v hv d := by
  rw [chamberEdgeLine_s₀, chamberEdgeLine_s₂ C v hv hs₂ d]

/-- Under `C.s₂`-invariance of `v`, `chamberEdgeLine` is constant on every edge orbit
`C.edgeOrbit d`. -/
theorem chamberEdgeLine_const_on_edgeOrbit (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (hs₂ : ∀ d : D, v (C.s₂ d) = v d)
    {d x : D} (hx : x ∈ C.edgeOrbit d) :
    chamberEdgeLine L C v hv x = chamberEdgeLine L C v hv d := by
  rw [C.edgeOrbit_eq d] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rfl
  · exact chamberEdgeLine_s₀ C v hv d
  · exact chamberEdgeLine_s₂ C v hv hs₂ d
  · exact chamberEdgeLine_s₀_s₂ C v hv hs₂ d

/-- Every chamber `x ∈ C.edgeOrbit d` has its vertex `v x` on `chamberEdgeLine L C v hv d` when
`v` is `C.s₂`-invariant. -/
theorem mem_chamberEdgeLine_of_mem_edgeOrbit (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (hs₂ : ∀ d : D, v (C.s₂ d) = v d)
    {d x : D} (hx : x ∈ C.edgeOrbit d) :
    v x ∈ chamberEdgeLine L C v hv d := by
  rw [← chamberEdgeLine_const_on_edgeOrbit C v hv hs₂ hx]; exact mem_chamberEdgeLine_self C v hv x

/-- At a corner where `v (C.s₁ d) = v d` and the opposite endpoint `v (C.s₀ (C.s₁ d))` does not lie
on `chamberEdgeLine L C v hv d`, the two incident edge lines are not parallel. -/
theorem chamberEdgeLine_not_parallel_of_s₁_triangle (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D)
    (hs₁ : v (C.s₁ d) = v d) (hnoncol : v (C.s₀ (C.s₁ d)) ∉ chamberEdgeLine L C v hv d) :
    ¬ Configuration.Parallel P
        (chamberEdgeLine L C v hv d) (chamberEdgeLine L C v hv (C.s₁ d)) := by
  intro hpar
  have h1 : v d ∈ chamberEdgeLine L C v hv d := mem_chamberEdgeLine_self C v hv d
  have h2 : v d ∈ chamberEdgeLine L C v hv (C.s₁ d) := by
    rw [← hs₁]; exact mem_chamberEdgeLine_self C v hv (C.s₁ d)
  exact Configuration.not_parallel_of_mem_of_notMem h2 h1
    (mem_chamberEdgeLine_s₀ C v hv (C.s₁ d)) hnoncol hpar.symm

/-- Non-collinearity of the corner triple `(v d, v (C.s₀ d), v (C.s₀ (C.s₁ d)))` implies
`v (C.s₀ (C.s₁ d)) ∉ chamberEdgeLine L C v hv d`. -/
theorem notMem_chamberEdgeLine_of_noncollinear (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D)
    (hnc : ¬ ∃ l : L, v d ∈ l ∧ v (C.s₀ d) ∈ l ∧ v (C.s₀ (C.s₁ d)) ∈ l) :
    v (C.s₀ (C.s₁ d)) ∉ chamberEdgeLine L C v hv d :=
  fun hmem ↦ hnc ⟨chamberEdgeLine L C v hv d, mem_chamberEdgeLine_self C v hv d,
    mem_chamberEdgeLine_s₀ C v hv d, hmem⟩

/-- The unique intersection point of `chamberEdgeLine L C v hv d` and
`chamberEdgeLine L C v hv (C.s₁ d)` at a non-collinear `s₁`-corner is `v d`. -/
theorem interPoint_chamberEdgeLine_s₁ (C : ChamberComplex D) (v : D → P)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D)
    (hs₁ : v (C.s₁ d) = v d) (hnoncol : v (C.s₀ (C.s₁ d)) ∉ chamberEdgeLine L C v hv d) :
    Configuration.AffinePlane.interPoint
        (chamberEdgeLine_not_parallel_of_s₁_triangle C v hv d hs₁ hnoncol) = v d := by
  symm; rw [Configuration.AffinePlane.eq_interPoint_iff]
  refine ⟨mem_chamberEdgeLine_self C v hv d, ?_⟩
  rw [← hs₁]; exact mem_chamberEdgeLine_self C v hv (C.s₁ d)

/-- Functoriality of `chamberEdgeLine` under an affine-plane incidence isomorphism
`Configuration.Iso P₁ L₁ P₂ L₂`. -/
theorem chamberEdgeLine_iso {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [Configuration.AffinePlane P₁ L₁] [Configuration.AffinePlane P₂ L₂]
    (e : Configuration.Iso P₁ L₁ P₂ L₂) (C : ChamberComplex D) (v : D → P₁)
    (hv : ∀ d : D, v d ≠ v (C.s₀ d)) (d : D) :
    e.lineEquiv (chamberEdgeLine L₁ C v hv d) =
      chamberEdgeLine L₂ C (e.pointEquiv ∘ v)
        (fun x ↦ e.pointEquiv.injective.ne (hv x)) d := by
  refine eq_chamberEdgeLine (L := L₂) (C := C) (v := e.pointEquiv ∘ v)
    (hv := fun x ↦ e.pointEquiv.injective.ne (hv x)) ?_ ?_
  · exact e.mem_iff.mpr (mem_chamberEdgeLine_self C v hv d)
  · exact e.mem_iff.mpr (mem_chamberEdgeLine_s₀ C v hv d)

/-- Contravariant functoriality of `chamberEdgeLine` under a chamber complex equivalence
`ChamberEquiv C₁ C₂`. -/
theorem chamberEdgeLine_chamberEquiv {D₁ D₂ : Type*} {C₁ : ChamberComplex D₁}
    {C₂ : ChamberComplex D₂} (f : ChamberEquiv C₁ C₂) (v : D₂ → P)
    (hv : ∀ d₂ : D₂, v d₂ ≠ v (C₂.s₀ d₂)) (d₁ : D₁) :
    chamberEdgeLine L C₁ (v ∘ f)
        (fun x ↦ by dsimp only [Function.comp_apply]; rw [f.map_s₀]; exact hv (f x)) d₁ =
      chamberEdgeLine L C₂ v hv (f d₁) := by
  refine (eq_chamberEdgeLine (L := L) (C := C₁) (v := v ∘ f) ?_ ?_).symm
  · exact mem_chamberEdgeLine_self C₂ v hv (f d₁)
  · dsimp only [Function.comp_apply]; rw [f.map_s₀]; exact mem_chamberEdgeLine_s₀ C₂ v hv (f d₁)

end ChamberEdgeLine

section PolygonVertex

/-- Canonical vertex assignment `ZMod n × Bool → P` along a closed polygonal cycle `γ : ZMod n → P`,
mapping `(i, false)` to `γ i` and `(i, true)` to `γ (i + 1)`. -/
def polyVertex {P : Type*} {n : ℕ} (γ : ZMod n → P) (c : ZMod n × Bool) : P :=
  if c.2 then γ (c.1 + 1) else γ c.1

/-- Definitional unfolding of `polyVertex`. -/
lemma polyVertex_def {P : Type*} {n : ℕ} (γ : ZMod n → P) (c : ZMod n × Bool) :
    polyVertex γ c = if c.2 then γ (c.1 + 1) else γ c.1 := by
  unfold polyVertex; rfl

/-- Evaluation of `polyVertex` on a positively oriented chamber `(i, true)`. -/
@[simp] lemma polyVertex_true {P : Type*} {n : ℕ} (γ : ZMod n → P) (i : ZMod n) :
    polyVertex γ (i, true) = γ (i + 1) := by rw [polyVertex_def]; rfl

/-- Evaluation of `polyVertex` on a negatively oriented chamber `(i, false)`. -/
@[simp] lemma polyVertex_false {P : Type*} {n : ℕ} (γ : ZMod n → P) (i : ZMod n) :
    polyVertex γ (i, false) = γ i := by rw [polyVertex_def]; rfl

/-- `polyVertex` is invariant under the corner involution `ChamberComplex.polyS₁ n`. -/
theorem polyVertex_polyS₁ {P : Type*} (n : ℕ) (γ : ZMod n → P) (c : ZMod n × Bool) :
    polyVertex γ (ChamberComplex.polyS₁ n c) = polyVertex γ c := by
  rcases c with ⟨i, b⟩; cases b
  · change polyVertex γ (i - 1, true) = polyVertex γ (i, false)
    rw [polyVertex_true, polyVertex_false, sub_add_cancel]
  · change polyVertex γ (i + 1, false) = polyVertex γ (i, true)
    rw [polyVertex_false, polyVertex_true]

/-- Adjacent-vertex distinctness ensures `polyVertex γ c ≠ polyVertex γ (ChamberComplex.polyS₀ n c)`
for every chamber `c`. -/
theorem polyVertex_ne_polyS₀ {P : Type*} {n : ℕ} (γ : ZMod n → P)
    (hγ : ∀ i : ZMod n, γ i ≠ γ (i + 1)) (c : ZMod n × Bool) :
    polyVertex γ c ≠ polyVertex γ (ChamberComplex.polyS₀ n c) := by
  rcases c with ⟨i, b⟩; cases b
  · change polyVertex γ (i, false) ≠ polyVertex γ (i, true)
    rw [polyVertex_false, polyVertex_true]; exact hγ i
  · change polyVertex γ (i, true) ≠ polyVertex γ (i, false)
    rw [polyVertex_true, polyVertex_false]; exact (hγ i).symm

/-- On `polygonChamberComplex n`, the edge line at `(i, false)` is `Configuration.lineOf L (hγ i)`.
-/
theorem chamberEdgeLine_polygonChamberComplex_false {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] {n : ℕ} (γ : ZMod n → P)
    (hγ : ∀ i : ZMod n, γ i ≠ γ (i + 1)) (i : ZMod n) :
    chamberEdgeLine L (ChamberComplex.polygonChamberComplex n) (polyVertex γ)
        (polyVertex_ne_polyS₀ γ hγ) (i, false) = Configuration.lineOf L (hγ i) := by
  refine (eq_chamberEdgeLine (L := L) (C := ChamberComplex.polygonChamberComplex n)
    (v := polyVertex γ) (hv := polyVertex_ne_polyS₀ γ hγ) ?_ ?_).symm
  · rw [polyVertex_false]; exact Configuration.mem_lineOf_left (L := L) (hγ i)
  · change polyVertex γ (i, true) ∈ Configuration.lineOf L (hγ i)
    rw [polyVertex_true]; exact Configuration.mem_lineOf_right (L := L) (hγ i)

/-- On `polygonChamberComplex n`, the edge line at `(i, true)` is `Configuration.lineOf L (hγ i)`.
-/
theorem chamberEdgeLine_polygonChamberComplex_true {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] {n : ℕ} (γ : ZMod n → P)
    (hγ : ∀ i : ZMod n, γ i ≠ γ (i + 1)) (i : ZMod n) :
    chamberEdgeLine L (ChamberComplex.polygonChamberComplex n) (polyVertex γ)
        (polyVertex_ne_polyS₀ γ hγ) (i, true) = Configuration.lineOf L (hγ i) := by
  rw [← chamberEdgeLine_polygonChamberComplex_false (L := L) γ hγ i]
  exact chamberEdgeLine_s₀ (ChamberComplex.polygonChamberComplex n) (polyVertex γ)
    (polyVertex_ne_polyS₀ γ hγ) (i, false)

/-- On `mirrorPolygonChamberComplex n`, `chamberEdgeLine` is constant on every edge orbit. -/
theorem chamberEdgeLine_mirrorPolygonChamberComplex_const_on_edgeOrbit {P L : Type*}
    [Membership P L] [Configuration.AffinePlane P L] {n : ℕ} (γ : ZMod n → P)
    (hγ : ∀ i : ZMod n, γ i ≠ γ (i + 1)) {c x : ZMod n × Bool}
    (hx : x ∈ (ChamberComplex.mirrorPolygonChamberComplex n).edgeOrbit c) :
    chamberEdgeLine L (ChamberComplex.mirrorPolygonChamberComplex n) (polyVertex γ)
        (polyVertex_ne_polyS₀ γ hγ) x =
      chamberEdgeLine L (ChamberComplex.mirrorPolygonChamberComplex n) (polyVertex γ)
        (polyVertex_ne_polyS₀ γ hγ) c :=
  chamberEdgeLine_const_on_edgeOrbit
    (ChamberComplex.mirrorPolygonChamberComplex n) (polyVertex γ)
    (polyVertex_ne_polyS₀ γ hγ) (fun _ ↦ rfl) hx

end PolygonVertex

section CoordinatePentagon

/-- Concrete convex pentagon in `ℚ × ℚ` with vertices
`(0, 0), (2, 0), (3, 2), (1, 3), (-1, 2)`. -/
def pentagonCoord (i : ZMod 5) : ℚ × ℚ :=
  ![(0, 0), (2, 0), (3, 2), (1, 3), (-1, 2)] i

/-- Definitional unfolding of `pentagonCoord`. -/
lemma pentagonCoord_def (i : ZMod 5) :
    pentagonCoord i = ![(0, 0), (2, 0), (3, 2), (1, 3), (-1, 2)] i := by
  unfold pentagonCoord; rfl

/-- Adjacent vertices of `pentagonCoord` are distinct. -/
theorem pentagonCoord_ne_succ (i : ZMod 5) : pentagonCoord i ≠ pentagonCoord (i + 1) := by
  rw [pentagonCoord_def, pentagonCoord_def]
  fin_cases i <;> decide

private lemma not_collinear_coord_of_det_ne_zero {K : Type*} [Field K] {p₁ p₂ p₃ : K × K}
    (hdet : (p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1) ≠ 0) :
    ¬ ∃ l : Configuration.AffinePlaneLine K, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := by
  rintro ⟨l, h1, h2, h3⟩
  rw [Configuration.mem_affinePlaneLine_iff] at h1 h2 h3
  have hv2 : p₂ -ᵥ p₁ ∈ l.1.direction := AffineSubspace.vsub_mem_direction h2 h1
  have hv3 : p₃ -ᵥ p₁ ∈ l.1.direction := AffineSubspace.vsub_mem_direction h3 h1
  obtain ⟨⟨v, _⟩, _, hv_span⟩ := finrank_eq_one_iff'.mp l.2
  obtain ⟨c₂, hc₂⟩ := hv_span ⟨p₂ -ᵥ p₁, hv2⟩
  obtain ⟨c₃, hc₃⟩ := hv_span ⟨p₃ -ᵥ p₁, hv3⟩
  have h2eq : p₂ - p₁ = c₂ • v := congrArg Subtype.val hc₂.symm
  have h3eq : p₃ - p₁ = c₃ • v := congrArg Subtype.val hc₃.symm
  have h21 : p₂.1 - p₁.1 = c₂ * v.1 := congrArg Prod.fst h2eq
  have h22 : p₂.2 - p₁.2 = c₂ * v.2 := congrArg Prod.snd h2eq
  have h31 : p₃.1 - p₁.1 = c₃ * v.1 := congrArg Prod.fst h3eq
  have h32 : p₃.2 - p₁.2 = c₃ * v.2 := congrArg Prod.snd h3eq
  apply hdet; rw [h21, h22, h31, h32]; ring

private lemma zmod5_cases (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> tauto

/-- Every `s₁`-corner of `pentagonCoord` is non-collinear in `(ℚ × ℚ, AffinePlaneLine ℚ)`. -/
theorem pentagonCoord_triple_noncollinear (c : ZMod 5 × Bool) :
    ¬ ∃ l : Configuration.AffinePlaneLine ℚ,
      polyVertex pentagonCoord c ∈ l ∧
      polyVertex pentagonCoord ((ChamberComplex.polygonChamberComplex 5).s₀ c) ∈ l ∧
      polyVertex pentagonCoord
        ((ChamberComplex.polygonChamberComplex 5).s₀
          ((ChamberComplex.polygonChamberComplex 5).s₁ c)) ∈ l := by
  have hs₀ (i : ZMod 5) (b : Bool) :
      (ChamberComplex.polygonChamberComplex 5).s₀ (i, b) = (i, !b) := by cases b <;> rfl
  have hs₁ (i : ZMod 5) (b : Bool) :
      (ChamberComplex.polygonChamberComplex 5).s₁ (i, b) =
        if b then (i + 1, false) else (i - 1, true) := by cases b <;> rfl
  have ha : (0 : ZMod 5) + 1 = 1 ∧ (1 : ZMod 5) + 1 = 2 ∧ (2 : ZMod 5) + 1 = 3 ∧
      (3 : ZMod 5) + 1 = 4 ∧ (4 : ZMod 5) + 1 = 0 := by decide
  have hs : (0 : ZMod 5) - 1 = 4 ∧ (1 : ZMod 5) - 1 = 0 ∧ (2 : ZMod 5) - 1 = 1 ∧
      (3 : ZMod 5) - 1 = 2 ∧ (4 : ZMod 5) - 1 = 3 := by decide
  have hp : pentagonCoord 0 = (0, 0) ∧ pentagonCoord 1 = (2, 0) ∧ pentagonCoord 2 = (3, 2) ∧
      pentagonCoord 3 = (1, 3) ∧ pentagonCoord 4 = (-1, 2) := by
    simp only [pentagonCoord_def]; decide
  rcases c with ⟨i, b⟩
  refine not_collinear_coord_of_det_ne_zero ?_
  rw [hs₁, hs₀, hs₀]
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> cases b <;>
    simp only [polyVertex_def, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
      ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2] <;> norm_num

/-- At every chamber `c` of the 5-gon, the two incident edge lines of `pentagonCoord` are
non-parallel and intersect uniquely at `polyVertex pentagonCoord c`. -/
theorem pentagonCoord_interPoint_s₁ (c : ZMod 5 × Bool) :
    ∃ hnp : ¬ Configuration.Parallel (ℚ × ℚ)
        (chamberEdgeLine (Configuration.AffinePlaneLine ℚ)
          (ChamberComplex.polygonChamberComplex 5) (polyVertex pentagonCoord)
          (polyVertex_ne_polyS₀ pentagonCoord pentagonCoord_ne_succ) c)
        (chamberEdgeLine (Configuration.AffinePlaneLine ℚ)
          (ChamberComplex.polygonChamberComplex 5) (polyVertex pentagonCoord)
          (polyVertex_ne_polyS₀ pentagonCoord pentagonCoord_ne_succ)
          ((ChamberComplex.polygonChamberComplex 5).s₁ c)),
      Configuration.AffinePlane.interPoint hnp = polyVertex pentagonCoord c := by
  have hnc := notMem_chamberEdgeLine_of_noncollinear (L := Configuration.AffinePlaneLine ℚ)
    (ChamberComplex.polygonChamberComplex 5) (polyVertex pentagonCoord)
    (polyVertex_ne_polyS₀ pentagonCoord pentagonCoord_ne_succ) c
    (pentagonCoord_triple_noncollinear c)
  have hs₁ := polyVertex_polyS₁ 5 pentagonCoord c
  exact ⟨chamberEdgeLine_not_parallel_of_s₁_triangle _ _ _ c hs₁ hnc,
    interPoint_chamberEdgeLine_s₁ _ _ _ c hs₁ hnc⟩

end CoordinatePentagon

end PaperLib.Combinatorics.Configuration

end
