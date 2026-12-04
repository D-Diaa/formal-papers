module

public import PaperLib.Combinatorics.Tiling.Lozenge.DiscreteHeatKernel
public import PaperLib.Combinatorics.Tiling.Lozenge.Lattice
public import PaperLib.KnotTheory.QuandleCohomology.KasteleynDimer
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kasteleyn Determinantal Correlation Kernel and Boundary Recursion for Lozenge Tilings

This module proves Kasteleyn's enumeration theorem, the determinantal edge-correlation kernel
formula, and the inverse Kasteleyn boundary-value recursion for planar lozenge-tiling domains
under standard Lean axioms:

- `Combinatorics.LozengeTiling.LozengeDomain`, `Combinatorics.LozengeTiling.DimerCovering`,
  `Combinatorics.LozengeTiling.LozengeDomain.IsTileable`,
  `Combinatorics.LozengeTiling.LozengeDomain.IsHeightCompatible`,
  `Combinatorics.LozengeTiling.LozengeDomain.IsBoundaryHeightCoherent`: finite lozenge domains,
  dimer matchings, and boundary height coherence.
- `Combinatorics.LozengeTiling.perm_sign_eq_one_of_height_eq_on_boundary`,
  `Combinatorics.LozengeTiling.LozengeDomain.kasteleynMatrix`,
  `Combinatorics.LozengeTiling.isKasteleynDimerSigning_kasteleynMatrix`,
  `Combinatorics.LozengeTiling.abs_det_kasteleynMatrix_eq_card_dimerCovering`: Thurston unit-hexagon
  flip parity and Kasteleyn's enumeration theorem.
- `Combinatorics.LozengeTiling.LozengeDomain.inverseKasteleyn`,
  `Combinatorics.LozengeTiling.kasteleynMatrix_mul_inverseKasteleyn`,
  `Combinatorics.LozengeTiling.inverseKasteleyn_mul_kasteleynMatrix`,
  `Combinatorics.LozengeTiling.dimerEdgeProbability_eq_mul_det_inverseKasteleyn`: canonical inverse
  Kasteleyn matrix and determinantal correlation kernel theorem.
- `Combinatorics.LozengeTiling.LozengeDomain.IsBlueBoundaryTriangle`,
  `Combinatorics.LozengeTiling.LozengeDomain.extendedInverseKasteleyn`,
  `Combinatorics.LozengeTiling.extendedInverseKasteleyn_unique_of_recursion`: blue boundary
  triangles and unique boundary-recursion characterization.
- `Combinatorics.LozengeTiling.unitHexagonDomain`,
  `Combinatorics.LozengeTiling.unitHexagonDomain_witness`,
  `Combinatorics.LozengeTiling.puncturedClusterDomain_counterexample`: positive unit-hexagon witness
  and topological sharpness counterexample (`det K = 0 ≠ 2`).
-/

@[expose] public section

namespace Combinatorics.LozengeTiling

open scoped BigOperators

/-! ### 1. Finite Lozenge Domains, Dimer Coverings, and Boundary Height Coherence -/

/-- A finite bicolored triangular-face domain in the dual honeycomb graph of the triangular
lattice, specified by its finite sets of white and blue triangles in `ℤ × ℤ`. -/
@[ext]
structure LozengeDomain where
  /-- White triangles contained in the domain. -/
  whiteTriangles : Finset (ℤ × ℤ)
  /-- Blue triangles contained in the domain. -/
  blueTriangles : Finset (ℤ × ℤ)
  deriving DecidableEq

namespace LozengeDomain

/-- Domain induced by a finite vertex set `V ⊆ ℤ × ℤ`, retaining all white and blue triangles
whose three lattice vertices lie in `V`. -/
def ofVertices (V : Finset (ℤ × ℤ)) : LozengeDomain where
  whiteTriangles :=
    (V.biUnion fun v ↦ ({v, (v.1, v.2 + 1), (v.1 - 1, v.2)} : Finset (ℤ × ℤ))).filter
      fun w ↦ whiteTriangleVertices w ⊆ V
  blueTriangles :=
    (V.biUnion fun v ↦ ({v, (v.1 - 1, v.2), (v.1 - 1, v.2 - 1)} : Finset (ℤ × ℤ))).filter
      fun b ↦ blueTriangleVertices b ⊆ V

@[simp, grind =]
theorem mem_whiteTriangles_ofVertices {V : Finset (ℤ × ℤ)} {w : ℤ × ℤ} :
    w ∈ (ofVertices V).whiteTriangles ↔ whiteTriangleVertices w ⊆ V := by
  simp only [ofVertices, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨w, h (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))),
    Or.inl rfl⟩, h⟩⟩

@[simp, grind =]
theorem mem_blueTriangles_ofVertices {V : Finset (ℤ × ℤ)} {b : ℤ × ℤ} :
    b ∈ (ofVertices V).blueTriangles ↔ blueTriangleVertices b ⊆ V := by
  simp only [ofVertices, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨b, h (mem_blueTriangleVertices.mpr (Or.inl rfl)),
    Or.inl rfl⟩, h⟩⟩

/-- Finite set of lattice vertices covered by the triangles of `D`. -/
def vertices (D : LozengeDomain) : Finset (ℤ × ℤ) :=
  D.whiteTriangles.biUnion whiteTriangleVertices ∪ D.blueTriangles.biUnion blueTriangleVertices

theorem subset_vertices_of_mem_white (D : LozengeDomain) {w : ℤ × ℤ} (hw : w ∈ D.whiteTriangles) :
    whiteTriangleVertices w ⊆ D.vertices :=
  fun _ hv ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hw, hv⟩)

theorem subset_vertices_of_mem_blue (D : LozengeDomain) {b : ℤ × ℤ} (hb : b ∈ D.blueTriangles) :
    blueTriangleVertices b ⊆ D.vertices :=
  fun _ hv ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hv⟩)

/-- An interior vertex `v` of `D` is one surrounded by all three incident white triangles and all
three incident blue triangles of `SimpleGraph.triangularLatticeGraph`. -/
def IsInteriorVertex (D : LozengeDomain) (v : ℤ × ℤ) : Prop :=
  v ∈ D.whiteTriangles ∧ (v.1, v.2 + 1) ∈ D.whiteTriangles ∧ (v.1 - 1, v.2) ∈ D.whiteTriangles ∧
    v ∈ D.blueTriangles ∧ (v.1 - 1, v.2) ∈ D.blueTriangles ∧ (v.1 - 1, v.2 - 1) ∈ D.blueTriangles

instance instDecidablePredIsInteriorVertex (D : LozengeDomain) :
    DecidablePred D.IsInteriorVertex :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Boundary vertices of `D`: vertices of `D` not surrounded by all six incident triangles. -/
def boundaryVertices (D : LozengeDomain) : Finset (ℤ × ℤ) :=
  D.vertices.filter fun v ↦ ¬ D.IsInteriorVertex v

@[simp, grind =]
theorem mem_boundaryVertices {D : LozengeDomain} {v : ℤ × ℤ} :
    v ∈ D.boundaryVertices ↔ v ∈ D.vertices ∧ ¬ D.IsInteriorVertex v :=
  Finset.mem_filter

end LozengeDomain

/-- A **dimer covering** (perfect matching / lozenge tiling) of `D`: a bijection
`M : D.whiteTriangles ≃ D.blueTriangles` matching each white triangle to a dual-adjacent blue
triangle. -/
abbrev DimerCovering (D : LozengeDomain) : Type :=
  { M : D.whiteTriangles ≃ D.blueTriangles // ∀ w : D.whiteTriangles, DualAdj w.1 (M w).1 }

namespace LozengeDomain

/-- `D` is tileable if it admits at least one dimer covering. -/
def IsTileable (D : LozengeDomain) : Prop :=
  Nonempty (DimerCovering D)

@[simp, grind =]
theorem isTileable_iff {D : LozengeDomain} :
    D.IsTileable ↔ Nonempty (DimerCovering D) := Iff.rfl

/-- Compatibility of a discrete height function `H : ℤ × ℤ → ℤ` with every tile of a dimer
covering `M : DimerCovering D`. -/
def IsHeightCompatible (D : LozengeDomain) (M : DimerCovering D) (H : (ℤ × ℤ) → ℤ) : Prop :=
  ∀ w : D.whiteTriangles, IsLozengeHeightCompatible w.1 (M.1 w).1 H

@[simp, grind =]
theorem isHeightCompatible_iff {D : LozengeDomain} {M : DimerCovering D} {H : (ℤ × ℤ) → ℤ} :
    D.IsHeightCompatible M H ↔
      ∀ w : D.whiteTriangles, IsLozengeHeightCompatible w.1 (M.1 w).1 H := Iff.rfl

/-- Shifting `H` by a constant integer preserves `IsHeightCompatible`. -/
theorem IsHeightCompatible.add_const {D : LozengeDomain} {M : DimerCovering D} {H : (ℤ × ℤ) → ℤ}
    (h : D.IsHeightCompatible M H) (c : ℤ) :
    D.IsHeightCompatible M (fun v ↦ H v + c) := by
  intro w
  rw [isLozengeHeightCompatible_def]
  rcases (isLozengeHeightCompatible_def w.1 (M.1 w).1 H).mp (h w) with
    ⟨hb, h1, h2, h3⟩ | ⟨hb, h1, h2, h3⟩ | ⟨hb, h1, h2, h3⟩
  · exact Or.inl ⟨hb, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨hb, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨hb, by omega, by omega, by omega⟩)

/-- Boundary height coherence on `D` (satisfied by all simply connected planar lozenge domains):
every dimer covering admits a compatible discrete height function, and any two compatible height
functions differ by a global additive constant on `D.boundaryVertices`. -/
def IsBoundaryHeightCoherent (D : LozengeDomain) : Prop :=
  (∀ M : DimerCovering D, ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H) ∧
    ∀ (M₁ M₂ : DimerCovering D) (H₁ H₂ : (ℤ × ℤ) → ℤ),
      D.IsHeightCompatible M₁ H₁ → D.IsHeightCompatible M₂ H₂ →
        ∃ c : ℤ, ∀ v ∈ D.boundaryVertices, H₁ v = H₂ v + c

@[simp, grind =]
theorem isBoundaryHeightCoherent_iff {D : LozengeDomain} :
    D.IsBoundaryHeightCoherent ↔
      (∀ M : DimerCovering D, ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H) ∧
        ∀ (M₁ M₂ : DimerCovering D) (H₁ H₂ : (ℤ × ℤ) → ℤ),
          D.IsHeightCompatible M₁ H₁ → D.IsHeightCompatible M₂ H₂ →
            ∃ c : ℤ, ∀ v ∈ D.boundaryVertices, H₁ v = H₂ v + c := Iff.rfl

end LozengeDomain

/-! ### 2. Thurston Unit-Hexagon Flip Induction and Kasteleyn's Enumeration Theorem -/

private lemma blue_eq_of_height_eq_on_white {w b₁ b₂ : ℤ × ℤ} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (hc₁ : IsLozengeHeightCompatible w b₁ H₁) (hc₂ : IsLozengeHeightCompatible w b₂ H₂)
    (heq : ∀ v ∈ whiteTriangleVertices w, H₁ v = H₂ v) : b₁ = b₂ := by
  have hw0 : w ∈ whiteTriangleVertices w := mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))
  have hw1 : (w.1, w.2 - 1) ∈ whiteTriangleVertices w := mem_whiteTriangleVertices.mpr (Or.inl rfl)
  have hw2 : (w.1 + 1, w.2) ∈ whiteTriangleVertices w :=
    mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl))
  have e0 := heq w hw0; have e1 := heq (w.1, w.2 - 1) hw1; have e2 := heq (w.1 + 1, w.2) hw2
  by_cases h3 : b₁ = w
  · have hH : H₂ (w.1 + 1, w.2) = H₂ w := by
      have := (isLozengeHeightCompatible_typeIII_iff hc₁).mp h3; omega
    exact h3.trans ((isLozengeHeightCompatible_typeIII_iff hc₂).mpr hH).symm
  · by_cases h2 : b₁ = (w.1 - 1, w.2 - 1)
    · have hH : H₂ w - H₂ (w.1, w.2 - 1) = -1 := by
        have := (isLozengeHeightCompatible_typeII_iff hc₁).mp h2; omega
      exact h2.trans ((isLozengeHeightCompatible_typeII_iff hc₂).mpr hH).symm
    · rcases (dualAdj_def w b₁).mp hc₁.dualAdj with rfl | hb₁ | rfl
      · exact absurd rfl h3
      · have hH : H₂ (w.1 + 1, w.2) - H₂ (w.1, w.2 - 1) = 1 := by
          have := (isLozengeHeightCompatible_typeI_iff hc₁).mp hb₁; omega
        exact hb₁.trans ((isLozengeHeightCompatible_typeI_iff hc₂).mpr hH).symm
      · exact absurd rfl h2

private lemma interior_edge_increments {D : LozengeDomain} {M : DimerCovering D}
    {H : (ℤ × ℤ) → ℤ} (hM : D.IsHeightCompatible M H) {v : ℤ × ℤ}
    (hint : D.IsInteriorVertex v) :
    (H (v.1 + 1, v.2) - H v ∈ ({0, 1} : Set ℤ)) ∧
      (H (v.1, v.2 - 1) - H v ∈ ({0, 1} : Set ℤ)) ∧
      (H (v.1 + 1, v.2 + 1) - H v ∈ ({0, 1} : Set ℤ)) ∧
      (H v - H (v.1 - 1, v.2) ∈ ({0, 1} : Set ℤ)) ∧
      (H v - H (v.1, v.2 + 1) ∈ ({0, 1} : Set ℤ)) ∧
      (H v - H (v.1 - 1, v.2 - 1) ∈ ({0, 1} : Set ℤ)) := by
  rcases hint with ⟨hw0, hw1, hw2, _, _, _⟩
  have hd0 := isDiscreteHeightOn_lozengeVertices_of_compatible (hM ⟨v, hw0⟩)
  have hd1 := isDiscreteHeightOn_lozengeVertices_of_compatible (hM ⟨(v.1, v.2 + 1), hw1⟩)
  have hd2 := isDiscreteHeightOn_lozengeVertices_of_compatible (hM ⟨(v.1 - 1, v.2), hw2⟩)
  have hsub0 : (whiteTriangleVertices v : Set (ℤ × ℤ)) ⊆ lozengeVertices v (M.1 ⟨v, hw0⟩).1 :=
    fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
  have hsub1 : (whiteTriangleVertices (v.1, v.2 + 1) : Set (ℤ × ℤ)) ⊆
      lozengeVertices (v.1, v.2 + 1) (M.1 ⟨(v.1, v.2 + 1), hw1⟩).1 :=
    fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
  have hsub2 : (whiteTriangleVertices (v.1 - 1, v.2) : Set (ℤ × ℤ)) ⊆
      lozengeVertices (v.1 - 1, v.2) (M.1 ⟨(v.1 - 1, v.2), hw2⟩).1 :=
    fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
  have hv_w0 : v ∈ (whiteTriangleVertices v : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have hv_w1 : v ∈ (whiteTriangleVertices (v.1, v.2 + 1) : Set (ℤ × ℤ)) := by
    rw [Finset.mem_coe, mem_whiteTriangleVertices]; left; ext <;> simp
  have hw2_v : v ∈ (whiteTriangleVertices (v.1 - 1, v.2) : Set (ℤ × ℤ)) := by
    rw [Finset.mem_coe, mem_whiteTriangleVertices]; right; right; ext <;> simp
  have hp10_step : v + (1, 0) = (v.1 + 1, v.2) := by ext <;> simp
  have hp0m1_step : v + (0, -1) = (v.1, v.2 - 1) := by ext <;> simp [sub_eq_add_neg]
  have hp11_step : v + (1, 1) = (v.1 + 1, v.2 + 1) := by ext <;> simp
  have hm01 : (v.1, v.2 + 1) ∈ (whiteTriangleVertices (v.1, v.2 + 1) : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have hm01_step : (v.1, v.2 + 1) + (0, -1) = v := by ext <;> simp
  have hm10 : (v.1 - 1, v.2) ∈ (whiteTriangleVertices (v.1 - 1, v.2) : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have hm10_step : (v.1 - 1, v.2) + (1, 0) = v := by ext <;> simp
  have hm11 : (v.1 - 1, v.2 - 1) ∈ (whiteTriangleVertices (v.1 - 1, v.2) : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inl rfl))
  have hm11_step : (v.1 - 1, v.2 - 1) + (1, 1) = v := by ext <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hd0 v (hsub0 hv_w0) (1, 0) (by simp) (by
      rw [hp10_step]
      exact hsub0 (Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))))
    rwa [hp10_step] at h
  · have h := hd0 v (hsub0 hv_w0) (0, -1) (by simp) (by
      rw [hp0m1_step]
      exact hsub0 (Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inl rfl))))
    rwa [hp0m1_step] at h
  · have h := hd1 v (hsub1 hv_w1) (1, 1) (by simp) (by
      rw [hp11_step]
      exact hsub1 (Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))))
    rwa [hp11_step] at h
  · have h := hd2 (v.1 - 1, v.2) (hsub2 hm10) (1, 0) (by simp) (by
      rw [hm10_step]; exact hsub2 hw2_v)
    rwa [hm10_step] at h
  · have h := hd1 (v.1, v.2 + 1) (hsub1 hm01) (0, -1) (by simp) (by
      rw [hm01_step]; exact hsub1 hv_w1)
    rwa [hm01_step] at h
  · have h := hd2 (v.1 - 1, v.2 - 1) (hsub2 hm11) (1, 1) (by simp) (by
      rw [hm11_step]; exact hsub2 hw2_v)
    rwa [hm11_step] at h

private lemma notMem_lozengeVertices_of_ne_incident {v w b : ℤ × ℤ} (hwb : DualAdj w b)
    (hw0 : w ≠ v) (hw1 : w ≠ (v.1, v.2 + 1)) (hw2 : w ≠ (v.1 - 1, v.2))
    (hb0 : b ≠ v) (hb1 : b ≠ (v.1 - 1, v.2)) (hb2 : b ≠ (v.1 - 1, v.2 - 1)) :
    v ∉ lozengeVertices w b := by
  have _ := hwb
  rw [lozengeVertices_def, Finset.mem_union, mem_whiteTriangleVertices, mem_blueTriangleVertices]
  rintro ((h | h | h) | (h | h | h))
  · exact hw1 (by simp only [Prod.ext_iff] at h ⊢; omega)
  · exact hw0 h.symm
  · exact hw2 (by simp only [Prod.ext_iff] at h ⊢; omega)
  · exact hb0 h.symm
  · exact hb1 (by simp only [Prod.ext_iff] at h ⊢; omega)
  · exact hb2 (by simp only [Prod.ext_iff] at h ⊢; omega)

private lemma lozengeHeightCompatible_congr {w b : ℤ × ℤ} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h : IsLozengeHeightCompatible w b H₁)
    (heq : ∀ u ∈ lozengeVertices w b, H₁ u = H₂ u) :
    IsLozengeHeightCompatible w b H₂ := by
  have hmem_w : ∀ u ∈ whiteTriangleVertices w, H₁ u = H₂ u :=
    fun u hu ↦ heq u (Finset.mem_union_left _ hu)
  have hmem_b : ∀ u ∈ blueTriangleVertices b, H₁ u = H₂ u :=
    fun u hu ↦ heq u (Finset.mem_union_right _ hu)
  have ew0 := hmem_w w (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have ew1 := hmem_w (w.1, w.2 - 1) (mem_whiteTriangleVertices.mpr (Or.inl rfl))
  have ew2 := hmem_w (w.1 + 1, w.2) (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  rw [isLozengeHeightCompatible_def] at h ⊢
  rcases h with ⟨hb, h1, h2, h3⟩ | ⟨hb, h1, h2, h3⟩ | ⟨hb, h1, h2, h3⟩
  · have eb := hmem_b (w.1 + 1, w.2 + 1) (by
      rw [hb, mem_blueTriangleVertices]; exact Or.inr (Or.inr rfl))
    exact Or.inl ⟨hb, by omega, by omega, by omega⟩
  · have eb := hmem_b (w.1 + 1, w.2 - 1) (by
      rw [hb, mem_blueTriangleVertices]; exact Or.inr (Or.inl rfl))
    exact Or.inr (Or.inl ⟨hb, by omega, by omega, by omega⟩)
  · have eb := hmem_b (w.1 - 1, w.2 - 1) (by
      rw [hb, mem_blueTriangleVertices]; exact Or.inl rfl)
    exact Or.inr (Or.inr ⟨hb, by omega, by omega, by omega⟩)

/-- Single downward unit-hexagon flip at a local height peak `v`: flips the three lozenges around
an interior vertex `v` along a $3$-cycle (`Perm.sign = 1`) and decrements `H₁ v` by `1`. -/
private lemma exists_downward_hexagon_flip {D : LozengeDomain}
    {M₁ M₂ : DimerCovering D} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h₁ : D.IsHeightCompatible M₁ H₁) (h₂ : D.IsHeightCompatible M₂ H₂)
    (hbd : ∀ v ∈ D.boundaryVertices, H₁ v = H₂ v)
    (hpos : ∃ u ∈ D.vertices, H₂ u < H₁ u) :
    ∃ (M₁' : DimerCovering D) (H₁' : (ℤ × ℤ) → ℤ),
      D.IsHeightCompatible M₁' H₁' ∧
      (∀ v ∈ D.boundaryVertices, H₁' v = H₂ v) ∧
      Equiv.Perm.sign (M₁'.1.trans M₁.1.symm) = 1 ∧
      (∑ u ∈ D.vertices, (H₁' u - H₂ u).natAbs) <
        ∑ u ∈ D.vertices, (H₁ u - H₂ u).natAbs := by
  obtain ⟨u₀, hu₀, hlt₀⟩ := hpos
  let diffs := D.vertices.image fun u ↦ H₁ u - H₂ u
  have hdiffs_ne : diffs.Nonempty := ⟨H₁ u₀ - H₂ u₀, Finset.mem_image_of_mem _ hu₀⟩
  let dmax : ℤ := diffs.max' hdiffs_ne
  have hdmax_le : ∀ u ∈ D.vertices, H₁ u - H₂ u ≤ dmax :=
    fun u hu ↦ Finset.le_max' diffs _ (Finset.mem_image_of_mem _ hu)
  have hdmax_pos : 1 ≤ dmax := by
    have := hdmax_le u₀ hu₀
    omega
  let Smax := D.vertices.filter fun u ↦ H₁ u - H₂ u = dmax
  have hSmax_ne : Smax.Nonempty := by
    obtain ⟨u, hu, hval⟩ := Finset.mem_image.mp (Finset.max'_mem diffs hdiffs_ne)
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hval⟩⟩
  let hmax : ℤ := (Smax.image H₁).max' (hSmax_ne.image H₁)
  have hhmax_le : ∀ u ∈ Smax, H₁ u ≤ hmax :=
    fun u hu ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hu)
  let Stop := Smax.filter fun u ↦ H₁ u = hmax
  have hStop_ne : Stop.Nonempty := by
    obtain ⟨u, hu, hval⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hSmax_ne.image H₁))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hval⟩⟩
  obtain ⟨v, hv_top, hv_min⟩ := Finset.exists_min_image Stop (fun u ↦ 2 * u.1 - u.2) hStop_ne
  have hv_Smax : v ∈ Smax := (Finset.mem_filter.mp hv_top).1
  have hv_H1 : H₁ v = hmax := (Finset.mem_filter.mp hv_top).2
  have hv_mem : v ∈ D.vertices := (Finset.mem_filter.mp hv_Smax).1
  have hv_diff : H₁ v - H₂ v = dmax := (Finset.mem_filter.mp hv_Smax).2
  have hv_int : D.IsInteriorVertex v := by
    by_contra hni
    have := hbd v (LozengeDomain.mem_boundaryVertices.mpr ⟨hv_mem, hni⟩)
    omega
  have ⟨hw0, hw1, hw2, hb0, hb1, hb2⟩ := hv_int
  have ⟨i1_p10, i1_p0m1, i1_p11, i1_m10, i1_m01, i1_m11⟩ := interior_edge_increments h₁ hv_int
  have ⟨i2_p10, i2_p0m1, i2_p11, i2_m10, i2_m01, i2_m11⟩ := interior_edge_increments h₂ hv_int
  have mem_p10 : (v.1 + 1, v.2) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hw0 (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  have mem_p0m1 : (v.1, v.2 - 1) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hw0 (mem_whiteTriangleVertices.mpr (Or.inl rfl))
  have mem_p11 : (v.1 + 1, v.2 + 1) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hw1 (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  have mem_m10 : (v.1 - 1, v.2) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hw2 (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have mem_m01 : (v.1, v.2 + 1) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hw1 (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have mem_m11 : (v.1 - 1, v.2 - 1) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hw2 (mem_whiteTriangleVertices.mpr (Or.inl rfl))
  have hf_eq : ∀ u : ℤ × ℤ, u ∈ D.vertices →
      H₁ u - H₁ v ∈ ({0, 1} : Set ℤ) → H₂ u - H₂ v ∈ ({0, 1} : Set ℤ) → H₁ u = H₁ v := by
    intro u hu e1 e2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e1 e2
    rcases e1 with h0 | h1_up
    · omega
    · exfalso
      have hge : dmax ≤ H₁ u - H₂ u := by
        rcases e2 with g0 | g1 <;> omega
      have hu_Smax : u ∈ Smax :=
        Finset.mem_filter.mpr ⟨hu, le_antisymm (hdmax_le u hu) hge⟩
      have := hhmax_le u hu_Smax
      omega
  have hb_eq : ∀ u : ℤ × ℤ, u ∈ D.vertices → 2 * u.1 - u.2 < 2 * v.1 - v.2 →
      H₁ v - H₁ u ∈ ({0, 1} : Set ℤ) → H₂ v - H₂ u ∈ ({0, 1} : Set ℤ) → H₁ u = H₁ v - 1 := by
    intro u hu hord e1 e2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e1 e2
    rcases e1 with h0 | h1_dn
    · exfalso
      have hge : dmax ≤ H₁ u - H₂ u := by
        rcases e2 with g0 | g1 <;> omega
      have hu_Smax : u ∈ Smax :=
        Finset.mem_filter.mpr ⟨hu, le_antisymm (hdmax_le u hu) hge⟩
      have hu_Stop : u ∈ Stop := Finset.mem_filter.mpr ⟨hu_Smax, by omega⟩
      have hmin := hv_min u hu_Stop
      omega
    · omega
  have e_p10 : H₁ (v.1 + 1, v.2) = H₁ v := hf_eq _ mem_p10 i1_p10 i2_p10
  have e_p0m1 : H₁ (v.1, v.2 - 1) = H₁ v := hf_eq _ mem_p0m1 i1_p0m1 i2_p0m1
  have e_p11 : H₁ (v.1 + 1, v.2 + 1) = H₁ v := hf_eq _ mem_p11 i1_p11 i2_p11
  have e_m10 : H₁ (v.1 - 1, v.2) = H₁ v - 1 := hb_eq _ mem_m10 (by omega) i1_m10 i2_m10
  have e_m01 : H₁ (v.1, v.2 + 1) = H₁ v - 1 := hb_eq _ mem_m01 (by omega) i1_m01 i2_m01
  have e_m11 : H₁ (v.1 - 1, v.2 - 1) = H₁ v - 1 := hb_eq _ mem_m11 (by omega) i1_m11 i2_m11
  let W0 : D.whiteTriangles := ⟨v, hw0⟩
  let W1 : D.whiteTriangles := ⟨(v.1, v.2 + 1), hw1⟩
  let W2 : D.whiteTriangles := ⟨(v.1 - 1, v.2), hw2⟩
  let B0 : D.blueTriangles := ⟨v, hb0⟩
  let B1 : D.blueTriangles := ⟨(v.1 - 1, v.2), hb1⟩
  let B2 : D.blueTriangles := ⟨(v.1 - 1, v.2 - 1), hb2⟩
  have hM0 : M₁.1 W0 = B0 := Subtype.ext <|
    (isLozengeHeightCompatible_typeIII_iff (h₁ W0)).mpr e_p10
  have hM1 : M₁.1 W1 = B1 := Subtype.ext <| by
    have hv_eq : (v.1, v.2 + 1 - 1) = v := by ext <;> simp
    have hc := (isLozengeHeightCompatible_typeII_iff (h₁ W1)).mpr (by
      dsimp [W1]; rw [hv_eq]; omega)
    simpa [W1, B1] using hc
  have hM2 : M₁.1 W2 = B2 := Subtype.ext <| by
    have hv_eq : (v.1 - 1 + 1, v.2) = v := by ext <;> simp
    have hc := (isLozengeHeightCompatible_typeI_iff (h₁ W2)).mpr (by
      dsimp [W2]; rw [hv_eq]; omega)
    simpa [W2, B2] using hc
  have hne01 : W0 ≠ W1 := fun h ↦ by
    have := congrArg (fun x ↦ x.1.2) h; dsimp [W0, W1] at this; omega
  have hne02 : W0 ≠ W2 := fun h ↦ by
    have := congrArg (fun x ↦ x.1.1) h; dsimp [W0, W2] at this; omega
  have hne12 : W1 ≠ W2 := fun h ↦ by
    have := congrArg (fun x ↦ x.1.1) h; dsimp [W1, W2] at this; omega
  let τ : Equiv.Perm D.whiteTriangles := Equiv.swap W0 W1 * Equiv.swap W0 W2
  have hτ0 : τ W0 = W2 := by
    simp [τ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm]
  have hτ1 : τ W1 = W0 := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hne01.symm hne12, Equiv.swap_apply_right]
  have hτ2 : τ W2 = W1 := by
    simp [τ, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hτ_other : ∀ w : D.whiteTriangles, w ≠ W0 → w ≠ W1 → w ≠ W2 → τ w = w := by
    intro w h0 h1 h2
    simp [τ, Equiv.swap_apply_of_ne_of_ne h0 h2, Equiv.swap_apply_of_ne_of_ne h0 h1]
  let M₁_fn : D.whiteTriangles ≃ D.blueTriangles := τ.trans M₁.1
  let H₁' : (ℤ × ℤ) → ℤ := fun u ↦ if u = v then H₁ v - 1 else H₁ u
  have hcompat' : ∀ w : D.whiteTriangles, IsLozengeHeightCompatible w.1 (M₁_fn w).1 H₁' := by
    intro w
    by_cases hw_0 : w = W0
    · subst hw_0
      have hm : (M₁_fn W0).1 = (v.1 - 1, v.2 - 1) := by simp [M₁_fn, hτ0, hM2, B2]
      rw [hm, isLozengeHeightCompatible_def]
      right; right
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [W0, H₁', ite_true] <;>
        rw [ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega)] <;> omega
    · by_cases hw_1 : w = W1
      · subst hw_1
        have hm : (M₁_fn W1).1 = v := by simp [M₁_fn, hτ1, hM0, B0]
        rw [hm, isLozengeHeightCompatible_def]
        right; left
        refine ⟨by ext <;> simp [W1], ?_, ?_, ?_⟩
        · simp only [W1]
          have hv_eq : (v.1, v.2 + 1 - 1) = v := by ext <;> simp
          rw [hv_eq]; simp only [H₁', ite_true]
          rw [ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega)]; omega
        · simp only [W1, add_sub_cancel_right, H₁']
          rw [ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega),
            ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega)]; omega
        · simp only [W1, H₁']
          rw [ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega),
            ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega)]; omega
      · by_cases hw_2 : w = W2
        · subst hw_2
          have hm : (M₁_fn W2).1 = (v.1 - 1, v.2) := by simp [M₁_fn, hτ2, hM1, B1]
          rw [hm, isLozengeHeightCompatible_def]; left
          refine ⟨rfl, ?_, ?_, ?_⟩
          · simp only [W2, H₁']
            rw [ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega),
              ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega)]; omega
          · simp only [W2]
            have hv_eq : (v.1 - 1 + 1, v.2) = v := by ext <;> simp
            rw [hv_eq]; simp only [H₁', ite_true]
            rw [ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega)]; omega
          · simp only [W2]
            have hv_eq : (v.1 - 1 + 1, v.2 + 1) = (v.1, v.2 + 1) := by ext <;> simp
            rw [hv_eq]; simp only [H₁']
            rw [ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega),
              ite_eq_right (by intro h; simp only [Prod.ext_iff] at h; omega)]; omega
        · have hm : M₁_fn w = M₁.1 w := by simp [M₁_fn, hτ_other w hw_0 hw_1 hw_2]
          rw [hm]
          have hb_ne0 : M₁.1 w ≠ B0 := fun h ↦ hw_0 (M₁.1.injective (h.trans hM0.symm))
          have hb_ne1 : M₁.1 w ≠ B1 := fun h ↦ hw_1 (M₁.1.injective (h.trans hM1.symm))
          have hb_ne2 : M₁.1 w ≠ B2 := fun h ↦ hw_2 (M₁.1.injective (h.trans hM2.symm))
          have hnotMem := notMem_lozengeVertices_of_ne_incident (M₁.2 w)
            (Subtype.coe_ne_coe.mpr hw_0) (Subtype.coe_ne_coe.mpr hw_1)
            (Subtype.coe_ne_coe.mpr hw_2) (Subtype.coe_ne_coe.mpr hb_ne0)
            (Subtype.coe_ne_coe.mpr hb_ne1) (Subtype.coe_ne_coe.mpr hb_ne2)
          exact lozengeHeightCompatible_congr (h₁ w) fun u hu ↦ by
            have huv : u ≠ v := fun h ↦ by
              dsimp only [W0] at hnotMem
              rw [h] at hu
              exact hnotMem hu
            simp [H₁', huv]
  let M₁' : DimerCovering D := ⟨M₁_fn, fun w ↦ (hcompat' w).dualAdj⟩
  refine ⟨M₁', H₁', hcompat', ?_, ?_, ?_⟩
  · intro u hu
    have huv : u ≠ v := fun h ↦ (LozengeDomain.mem_boundaryVertices.mp hu).2 (by rwa [h])
    simp [H₁', huv, hbd u hu]
  · have hperm : M₁'.1.trans M₁.1.symm = τ :=
      Equiv.ext fun w ↦ by simp [M₁', M₁_fn]
    rw [hperm, map_mul, Equiv.Perm.sign_swap hne01, Equiv.Perm.sign_swap hne02]
    decide
  · rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
    have hrest : ∑ u ∈ D.vertices.erase v, (H₁' u - H₂ u).natAbs =
        ∑ u ∈ D.vertices.erase v, (H₁ u - H₂ u).natAbs :=
      Finset.sum_congr rfl fun u hu ↦ by simp [H₁', (Finset.mem_erase.mp hu).1]
    rw [hrest]
    have hv_lt : (H₁' v - H₂ v).natAbs < (H₁ v - H₂ u₀ + (H₂ u₀ - H₂ v)).natAbs := by
      simp only [H₁', ite_true]
      omega
    have hv_eq2 : H₁ v - H₂ u₀ + (H₂ u₀ - H₂ v) = H₁ v - H₂ v := by ring
    rw [hv_eq2] at hv_lt
    omega

/-- **Thurston unit-hexagon flip parity theorem**: if two dimer coverings `M₁, M₂` of a finite
lozenge domain `D` admit compatible height functions `H₁, H₂` agreeing on `D.boundaryVertices`,
then `M₂.1.trans M₁.1.symm : Equiv.Perm D.whiteTriangles` has permutation sign `+1`. -/
theorem perm_sign_eq_one_of_height_eq_on_boundary {D : LozengeDomain}
    {M₁ M₂ : DimerCovering D} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h₁ : D.IsHeightCompatible M₁ H₁) (h₂ : D.IsHeightCompatible M₂ H₂)
    (hbd : ∀ v ∈ D.boundaryVertices, H₁ v = H₂ v) :
    Equiv.Perm.sign (M₂.1.trans M₁.1.symm) = 1 := by
  suffices key : ∀ (n : ℕ) (M₁ M₂ : DimerCovering D) (H₁ H₂ : (ℤ × ℤ) → ℤ),
      D.IsHeightCompatible M₁ H₁ → D.IsHeightCompatible M₂ H₂ →
      (∀ v ∈ D.boundaryVertices, H₁ v = H₂ v) →
      (∑ u ∈ D.vertices, (H₁ u - H₂ u).natAbs) = n →
      Equiv.Perm.sign (M₂.1.trans M₁.1.symm) = 1 from
    key _ M₁ M₂ H₁ H₂ h₁ h₂ hbd rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M₁ M₂ H₁ H₂ hc₁ hc₂ hbd₀ hn
    by_cases hgt : ∃ u ∈ D.vertices, H₂ u < H₁ u
    · obtain ⟨M₁', H₁', hc₁', hbd', hsign, hlt⟩ :=
        exists_downward_hexagon_flip hc₁ hc₂ hbd₀ hgt
      rw [hn] at hlt
      have hrec := ih _ hlt M₁' M₂ H₁' H₂ hc₁' hc₂ hbd' rfl
      have hcomp : M₂.1.trans M₁.1.symm =
          (M₁'.1.trans M₁.1.symm) * (M₂.1.trans M₁'.1.symm) :=
        Equiv.ext fun w ↦ by simp [Equiv.Perm.mul_apply]
      rw [hcomp, map_mul, hsign, hrec, one_mul]
    · by_cases hlt' : ∃ u ∈ D.vertices, H₁ u < H₂ u
      · obtain ⟨M₂', H₂', hc₂', hbd', hsign, hlt⟩ :=
          exists_downward_hexagon_flip hc₂ hc₁ (fun v hv ↦ (hbd₀ v hv).symm) hlt'
        have hsym_sum : (∑ u ∈ D.vertices, (H₂ u - H₁ u).natAbs) = n := by
          rw [← hn]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Int.natAbs_neg, neg_sub]
        rw [hsym_sum] at hlt
        have hsym_sum' : (∑ u ∈ D.vertices, (H₁ u - H₂' u).natAbs) =
            ∑ u ∈ D.vertices, (H₂' u - H₁ u).natAbs := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Int.natAbs_neg, neg_sub]
        have hlt2 : (∑ u ∈ D.vertices, (H₁ u - H₂' u).natAbs) < n := by
          rwa [hsym_sum']
        have hrec := ih _ hlt2 M₁ M₂' H₁ H₂' hc₁ hc₂'
          (fun v hv ↦ (hbd' v hv).symm) rfl
        have hcomp : M₂'.1.trans M₁.1.symm =
            (M₂.1.trans M₁.1.symm) * (M₂'.1.trans M₂.1.symm) :=
          Equiv.ext fun w ↦ by simp [Equiv.Perm.mul_apply]
        have hsign_eq := congrArg Equiv.Perm.sign hcomp
        rw [hrec, map_mul, hsign, mul_one] at hsign_eq
        exact hsign_eq.symm
      · push Not at hgt hlt'
        have hall : ∀ u ∈ D.vertices, H₁ u = H₂ u :=
          fun u hu ↦ le_antisymm (hgt u hu) (hlt' u hu)
        have hM_eq : M₁.1 = M₂.1 := by
          ext w : 1
          exact Subtype.ext <| blue_eq_of_height_eq_on_white (hc₁ w) (hc₂ w)
            fun u hu ↦ hall u (D.subset_vertices_of_mem_white w.2 hu)
        have hid : M₂.1.trans M₁.1.symm = 1 :=
          Equiv.ext fun w ↦ by simp [hM_eq]
        rw [hid, map_one]

namespace LozengeDomain

/-- Integer Kasteleyn matrix `K_ℤ ∈ ℝ^{W × B}` (over `ℤ`) of `D`. -/
def intKasteleynMatrix (D : LozengeDomain) :
    Matrix D.whiteTriangles D.blueTriangles ℤ :=
  Matrix.of fun w b ↦ kasteleynWeight w.1 b.1

/-- Real Kasteleyn matrix `K ∈ ℝ^{W × B}` of `D`. -/
def kasteleynMatrix (D : LozengeDomain) :
    Matrix D.whiteTriangles D.blueTriangles ℝ :=
  Matrix.of fun w b ↦ (kasteleynWeight w.1 b.1 : ℝ)

@[simp, grind =]
theorem intKasteleynMatrix_apply (D : LozengeDomain)
    (w : D.whiteTriangles) (b : D.blueTriangles) :
    D.intKasteleynMatrix w b = kasteleynWeight w.1 b.1 := rfl

@[simp, grind =]
theorem kasteleynMatrix_apply (D : LozengeDomain)
    (w : D.whiteTriangles) (b : D.blueTriangles) :
    D.kasteleynMatrix w b = (kasteleynWeight w.1 b.1 : ℝ) := rfl

end LozengeDomain

private lemma prod_kasteleynWeight_matching_eq_gauge {D : LozengeDomain} (M : DimerCovering D) :
    (∏ w : D.whiteTriangles, kasteleynWeight w.1 (M.1 w).1) =
      (∏ w : D.whiteTriangles, (w.1.2.negOnePow : ℤ)) *
        (∏ b : D.blueTriangles, (b.1.2.negOnePow : ℤ)) := by
  have hterm : ∀ w : D.whiteTriangles,
      kasteleynWeight w.1 (M.1 w).1 =
        (w.1.2.negOnePow : ℤ) * ((M.1 w).1.2.negOnePow : ℤ) :=
    fun w ↦ kasteleynWeight_eq_negOnePow_mul (M.2 w)
  rw [Finset.prod_congr rfl fun w _ ↦ hterm w, Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv M.1 _ (fun b ↦ (b.1.2.negOnePow : ℤ)) fun _ ↦ rfl

private lemma gauge_sq_eq_one (D : LozengeDomain) :
    ((∏ w : D.whiteTriangles, (w.1.2.negOnePow : ℤ)) *
      (∏ b : D.blueTriangles, (b.1.2.negOnePow : ℤ))) ^ 2 = 1 := by
  have hsq : ∀ k : ℤ, (k.negOnePow : ℤ) ^ 2 = 1 := fun k ↦ by
    rw [sq, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul,
      Units.val_one]
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
    Finset.prod_eq_one fun _ _ ↦ hsq _, Finset.prod_eq_one fun _ _ ↦ hsq _, one_mul]

/-- **Kasteleyn Dimer Signing Theorem** on any boundary-height coherent lozenge domain `D`: for
every bijection `e : D.whiteTriangles ≃ D.blueTriangles`, there exists `ε ∈ {-1, 1}` (as `ℤ` or
`ℝ`) such that `(D.kasteleynMatrix.submatrix id e, ε)` is a `Matrix.IsKasteleynDimerSigning` on
`{p | DualAdj p.1.1 (e p.2).1}` and `(D.kasteleynMatrix.submatrix id e).det` equals
`ε * #(DimerCovering D)`. -/
theorem exists_kasteleynDimerSigning_and_det {D : LozengeDomain}
    (hcoh : D.IsBoundaryHeightCoherent) (e : D.whiteTriangles ≃ D.blueTriangles) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧
      Matrix.IsKasteleynDimerSigning
        {p : D.whiteTriangles × D.whiteTriangles | DualAdj p.1.1 (e p.2).1}
        (D.kasteleynMatrix.submatrix id e) ε ∧
      (D.kasteleynMatrix.submatrix id e).det = ε * (Fintype.card (DimerCovering D) : ℝ) := by
  let gℤ : ℤ := (∏ w : D.whiteTriangles, (w.1.2.negOnePow : ℤ)) *
    (∏ b : D.blueTriangles, (b.1.2.negOnePow : ℤ))
  have hgℤ_sq : gℤ ^ 2 = 1 := gauge_sq_eq_one D
  by_cases htil : D.IsTileable
  · obtain ⟨M₀⟩ := htil
    obtain ⟨H₀, hH₀⟩ := hcoh.1 M₀
    let σ₀ : Equiv.Perm D.whiteTriangles := M₀.1.trans e.symm
    let εℤ : ℤ := (Equiv.Perm.sign σ₀ : ℤ) * gℤ
    have hε_sq : ((εℤ : ℝ)) ^ 2 = 1 := by
      have h1 : εℤ ^ 2 = 1 := by
        dsimp only [εℤ]
        rw [mul_pow, hgℤ_sq, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with hs | hs <;> simp [hs]
      exact_mod_cast h1
    have hsign_const : ∀ σ : Equiv.Perm D.whiteTriangles,
        (∀ w : D.whiteTriangles, DualAdj w.1 (e (σ w)).1) →
        (Equiv.Perm.sign σ : ℝ) * (∏ w : D.whiteTriangles, D.kasteleynMatrix w (e (σ w))) =
          (εℤ : ℝ) := by
      intro σ hσ
      let M : DimerCovering D := ⟨σ.trans e, hσ⟩
      obtain ⟨H, hH⟩ := hcoh.1 M
      obtain ⟨c, hc⟩ := hcoh.2 M M₀ H H₀ hH hH₀
      let H₀' : (ℤ × ℤ) → ℤ := fun v ↦ H₀ v + c
      have hH₀' : D.IsHeightCompatible M₀ H₀' := hH₀.add_const c
      have hrel := perm_sign_eq_one_of_height_eq_on_boundary hH hH₀' hc
      have hcomp : M₀.1.trans M.1.symm = σ⁻¹ * σ₀ :=
        Equiv.ext fun w ↦ by simp [M, σ₀, Equiv.Perm.mul_apply]
      rw [hcomp, map_mul, map_inv] at hrel
      have hss : Equiv.Perm.sign σ = Equiv.Perm.sign σ₀ := by
        have hmul := congrArg (Equiv.Perm.sign σ * ·) hrel
        simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at hmul
        exact hmul.symm
      have hprod : (∏ w : D.whiteTriangles, D.kasteleynMatrix w (e (σ w))) = (gℤ : ℝ) := by
        dsimp only [gℤ]
        simp only [LozengeDomain.kasteleynMatrix_apply]
        rw [← Int.cast_prod]
        exact congrArg (Int.cast (R := ℝ)) (prod_kasteleynWeight_matching_eq_gauge M)
      rw [hprod]
      dsimp only [εℤ]
      rw [hss]
      push_cast
      rfl
    refine ⟨(εℤ : ℝ), hε_sq, ⟨hε_sq, fun σ hσ ↦ hsign_const σ hσ⟩, ?_⟩
    rw [Matrix.det_eq_sum_perm_row]
    let validPerms := Finset.univ.filter fun σ : Equiv.Perm D.whiteTriangles ↦
      ∀ w : D.whiteTriangles, DualAdj w.1 (e (σ w)).1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm D.whiteTriangles ↦ ∀ w : D.whiteTriangles, DualAdj w.1 (e (σ w)).1)]
    have hzero : ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm D.whiteTriangles ↦ ¬ ∀ w : D.whiteTriangles, DualAdj w.1 (e (σ w)).1),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ w : D.whiteTriangles, D.kasteleynMatrix.submatrix id e w (σ w) = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hnot := (Finset.mem_filter.mp hσ).2
      push Not at hnot
      obtain ⟨w, hw⟩ := hnot
      have hw0 : D.kasteleynMatrix.submatrix id e w (σ w) = 0 := by
        simp [kasteleynWeight_of_not_dualAdj hw]
      rw [Finset.prod_eq_zero (Finset.mem_univ w) hw0, mul_zero]
    rw [hzero, add_zero]
    simp only [Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_congr rfl fun σ hσ ↦ hsign_const σ (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : validPerms.card = Fintype.card (DimerCovering D) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun σ ↦ ⟨σ.1.trans e, (Finset.mem_filter.mp σ.2).2⟩
          invFun := fun M ↦ ⟨M.1.trans e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun w ↦ by simpa using M.2 w⟩⟩
          left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun w ↦ by simp)
          right_inv := fun M ↦ Subtype.ext (Equiv.ext fun w ↦ by simp) }
    exact_mod_cast hcard
  · refine ⟨1, one_pow 2, ⟨one_pow 2, fun σ hσ ↦ (htil ⟨⟨σ.trans e, hσ⟩⟩).elim⟩, ?_⟩
    have hcard0 : Fintype.card (DimerCovering D) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun M ↦ htil ⟨M⟩⟩
    rw [hcard0, Nat.cast_zero, mul_zero, Matrix.det_eq_sum_perm_row]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hnot : ¬ ∀ w : D.whiteTriangles, DualAdj w.1 (e (σ w)).1 :=
      fun hσ ↦ htil ⟨⟨σ.trans e, hσ⟩⟩
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    have hw0 : D.kasteleynMatrix.submatrix id e w (σ w) = 0 := by
      simp [kasteleynWeight_of_not_dualAdj hw]
    rw [Finset.prod_eq_zero (Finset.mem_univ w) hw0, mul_zero]

/-- Explicit `Matrix.IsKasteleynDimerSigning` specialization on a boundary-height coherent
lozenge domain. -/
theorem isKasteleynDimerSigning_kasteleynMatrix {D : LozengeDomain}
    (hcoh : D.IsBoundaryHeightCoherent) (e : D.whiteTriangles ≃ D.blueTriangles) :
    ∃ ε : ℝ, Matrix.IsKasteleynDimerSigning
      {p : D.whiteTriangles × D.whiteTriangles | DualAdj p.1.1 (e p.2).1}
      (D.kasteleynMatrix.submatrix id e) ε := by
  obtain ⟨ε, _, hsign, _⟩ := exists_kasteleynDimerSigning_and_det hcoh e
  exact ⟨ε, hsign⟩

/-- **Kasteleyn's Enumeration Theorem for Planar Lozenge Domains**: on any boundary-height coherent
domain `D` and bijection `e : D.whiteTriangles ≃ D.blueTriangles`,
`|(D.kasteleynMatrix.submatrix id e).det| = #(DimerCovering D)`. -/
theorem abs_det_kasteleynMatrix_eq_card_dimerCovering {D : LozengeDomain}
    (hcoh : D.IsBoundaryHeightCoherent) (e : D.whiteTriangles ≃ D.blueTriangles) :
    |(D.kasteleynMatrix.submatrix id e).det| = (Fintype.card (DimerCovering D) : ℝ) := by
  obtain ⟨ε, hε, _, hdet⟩ := exists_kasteleynDimerSigning_and_det hcoh e
  have habs : |ε| = 1 := by
    have := sq_eq_one_iff.mp hε
    rcases this with rfl | rfl <;> simp
  rw [hdet, abs_mul, habs, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-! ### 3. Canonical Inverse Kasteleyn Matrix and Determinantal Correlation Kernel -/

namespace LozengeDomain

/-- Canonical inverse Kasteleyn matrix `K⁻¹ ∈ ℝ^{B × W}`, equal to the unique two-sided inverse of
`D.kasteleynMatrix` when `D` is tileable and boundary-height coherent, and `0` otherwise. -/
noncomputable def inverseKasteleyn (D : LozengeDomain) :
    Matrix D.blueTriangles D.whiteTriangles ℝ := by
  classical
  exact if h : D.IsTileable ∧ D.IsBoundaryHeightCoherent then
    let e : D.whiteTriangles ≃ D.blueTriangles := (Classical.choice h.1).1
    (D.kasteleynMatrix.submatrix id e)⁻¹.submatrix e.symm id
  else 0

end LozengeDomain

/-- Right-inverse identity `K * K⁻¹ = 1` on any tileable, boundary-height coherent domain `D`. -/
theorem kasteleynMatrix_mul_inverseKasteleyn {D : LozengeDomain}
    (htil : D.IsTileable) (hcoh : D.IsBoundaryHeightCoherent) :
    D.kasteleynMatrix * D.inverseKasteleyn = 1 := by
  classical
  let e : D.whiteTriangles ≃ D.blueTriangles := (Classical.choice htil).1
  have hinv_def : D.inverseKasteleyn =
      (D.kasteleynMatrix.submatrix id e)⁻¹.submatrix e.symm id := by
    simp only [LozengeDomain.inverseKasteleyn, htil, hcoh, and_self, ↓reduceDIte]; rfl
  rw [hinv_def]
  set A := D.kasteleynMatrix.submatrix id e
  have hcard_pos : 0 < (Fintype.card (DimerCovering D) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ htil)
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have habs := abs_det_kasteleynMatrix_eq_card_dimerCovering hcoh e
    change |A.det| = _ at habs
    rw [h0, abs_zero] at habs
    linarith
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne)
  ext w₁ w₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  simpa [A, Matrix.submatrix_apply, Matrix.mul_apply] using congrFun (congrFun hAA w₁) w₂

/-- Left-inverse identity `K⁻¹ * K = 1` on any tileable, boundary-height coherent domain `D`. -/
theorem inverseKasteleyn_mul_kasteleynMatrix {D : LozengeDomain}
    (htil : D.IsTileable) (hcoh : D.IsBoundaryHeightCoherent) :
    D.inverseKasteleyn * D.kasteleynMatrix = 1 := by
  classical
  let e : D.whiteTriangles ≃ D.blueTriangles := (Classical.choice htil).1
  have hinv_def : D.inverseKasteleyn =
      (D.kasteleynMatrix.submatrix id e)⁻¹.submatrix e.symm id := by
    simp only [LozengeDomain.inverseKasteleyn, htil, hcoh, and_self, ↓reduceDIte]; rfl
  rw [hinv_def]
  set A := D.kasteleynMatrix.submatrix id e
  have hcard_pos : 0 < (Fintype.card (DimerCovering D) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ htil)
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have habs := abs_det_kasteleynMatrix_eq_card_dimerCovering hcoh e
    change |A.det| = _ at habs
    rw [h0, abs_zero] at habs
    linarith
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet_ne)
  ext b₁ b₂
  have hentry := congrFun (congrFun hAA (e.symm b₁)) (e.symm b₂)
  simpa [A, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff]
    using hentry

/-- **Kasteleyn Determinantal Correlation Kernel Theorem**: for any tileable, boundary-height
coherent lozenge domain `D` and `k` pairwise distinct dual edges `(w i, b i)` (`i : Fin k`), the
uniform dimer-covering probability that all `k` edges occur equals
`(∏ i, K(w i, b i)) * det_{i, j}(K⁻¹(b i, w j))`. -/
theorem dimerEdgeProbability_eq_mul_det_inverseKasteleyn {D : LozengeDomain}
    (htil : D.IsTileable) (hcoh : D.IsBoundaryHeightCoherent) {k : ℕ}
    (w : Fin k → D.whiteTriangles) (b : Fin k → D.blueTriangles)
    (hadj : ∀ i : Fin k, DualAdj (w i).1 (b i).1)
    (hdist : Function.Injective fun i : Fin k ↦ ((w i).1, (b i).1)) :
    ((Finset.univ.filter (fun M : DimerCovering D ↦ ∀ i : Fin k, M.1 (w i) = b i)).card : ℝ) /
        (Fintype.card (DimerCovering D) : ℝ) =
      (∏ i : Fin k, D.kasteleynMatrix (w i) (b i)) *
        (Matrix.of fun i j : Fin k ↦ D.inverseKasteleyn (b i) (w j)).det := by
  have _ := hadj
  by_cases hw : Function.Injective w
  · by_cases hb : Function.Injective b
    · have hcard_M_pos : (0 : ℝ) < (Fintype.card (DimerCovering D) : ℝ) :=
        Nat.cast_pos.mpr (@Fintype.card_pos _ _ htil)
      let M_any : DimerCovering D := Classical.choice htil
      have hcard_WB : Fintype.card D.whiteTriangles = Fintype.card D.blueTriangles :=
        Fintype.card_congr M_any.1
      let SW : Finset D.whiteTriangles := Finset.univ.image w
      let SB : Finset D.blueTriangles := Finset.univ.image b
      have hcard_SW : SW.card = k := by
        rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
      have hcard_SB : SB.card = k := by
        rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
      let ew : Fin k ≃ SW := Equiv.ofBijective
        (fun i ↦ ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun i j h ↦ hw (Subtype.ext_iff.mp h),
           by rw [Fintype.card_fin, Fintype.card_coe, hcard_SW]⟩)
      let eb : Fin k ≃ SB := Equiv.ofBijective
        (fun i ↦ ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun i j h ↦ hb (Subtype.ext_iff.mp h),
           by rw [Fintype.card_fin, Fintype.card_coe, hcard_SB]⟩)
      have hcompl_card : Fintype.card {u : D.whiteTriangles // u ∉ SW} =
          Fintype.card {v : D.blueTriangles // v ∉ SB} := by
        have hcW : Fintype.card {u : D.whiteTriangles // u ∉ SW} =
            (Finset.univ \ SW).card := by
          rw [Fintype.card_subtype,
            show Finset.univ.filter (fun u ↦ u ∉ SW) = Finset.univ \ SW by ext u; simp]
        have hcB : Fintype.card {v : D.blueTriangles // v ∉ SB} =
            (Finset.univ \ SB).card := by
          rw [Fintype.card_subtype,
            show Finset.univ.filter (fun v ↦ v ∉ SB) = Finset.univ \ SB by ext v; simp]
        rw [hcW, hcB, Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Finset.card_univ, hcard_WB, hcard_SW, hcard_SB]
      let erest : {u : D.whiteTriangles // u ∉ SW} ≃ {v : D.blueTriangles // v ∉ SB} :=
        Fintype.equivOfCardEq hcompl_card
      let splitW : SW ⊕ {u : D.whiteTriangles // u ∉ SW} ≃ D.whiteTriangles :=
        Equiv.sumCompl (· ∈ SW)
      let splitB : SB ⊕ {v : D.blueTriangles // v ∉ SB} ≃ D.blueTriangles :=
        Equiv.sumCompl (· ∈ SB)
      let e₀ : D.whiteTriangles ≃ D.blueTriangles :=
        splitW.symm.trans ((Equiv.sumCongr (ew.symm.trans eb) erest).trans splitB)
      have he₀_w : ∀ i : Fin k, e₀ (w i) = b i := by
        intro i
        have hmem : w i ∈ SW := Finset.mem_image_of_mem w (Finset.mem_univ i)
        have hsplit : splitW.symm (w i) = Sum.inl (ew i) := by
          apply splitW.injective
          simp [splitW, ew, hmem]
        simp [e₀, hsplit, splitB, eb]
      obtain ⟨ε, hε_sq, hsign_e₀, hdet_A⟩ := exists_kasteleynDimerSigning_and_det hcoh e₀
      let A : Matrix D.whiteTriangles D.whiteTriangles ℝ := D.kasteleynMatrix.submatrix id e₀
      let Binv : Matrix D.whiteTriangles D.whiteTriangles ℝ :=
        Matrix.of fun u₁ u₂ ↦ D.inverseKasteleyn (e₀ u₁) u₂
      have hAB : A * Binv = 1 := by
        have hKK := kasteleynMatrix_mul_inverseKasteleyn htil hcoh
        ext u₁ u₂
        rw [Matrix.mul_apply]
        dsimp only [A, Binv, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        exact (e₀.sum_comp (fun b ↦ D.kasteleynMatrix u₁ b * D.inverseKasteleyn b u₂)).trans
          (by simpa [Matrix.mul_apply] using congrFun (congrFun hKK u₁) u₂)
      have hdet_AB : A.det * Binv.det = 1 := by
        rw [← Matrix.det_mul, hAB, Matrix.det_one]
      let P : Matrix D.whiteTriangles D.whiteTriangles ℝ :=
        Matrix.of fun u v ↦ if u ∈ SW then (if u = v then 1 else 0) else A u v
      have hprod_Pdet : (∏ i : Fin k, D.kasteleynMatrix (w i) (b i)) * P.det =
          ε * ((Finset.univ.filter (fun M : DimerCovering D ↦
            ∀ i : Fin k, M.1 (w i) = b i)).card : ℝ) := by
        rw [Matrix.det_eq_sum_perm_row, Finset.mul_sum]
        let goodPerms := Finset.univ.filter fun σ : Equiv.Perm D.whiteTriangles ↦
          (∀ i : Fin k, σ (w i) = w i) ∧ ∀ u : D.whiteTriangles, DualAdj u.1 (e₀ (σ u)).1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun σ : Equiv.Perm D.whiteTriangles ↦
            (∀ i : Fin k, σ (w i) = w i) ∧ ∀ u : D.whiteTriangles, DualAdj u.1 (e₀ (σ u)).1)]
        have hbad : ∑ σ ∈ Finset.univ.filter
            (fun σ : Equiv.Perm D.whiteTriangles ↦
              ¬ ((∀ i : Fin k, σ (w i) = w i) ∧
                ∀ u : D.whiteTriangles, DualAdj u.1 (e₀ (σ u)).1)),
            (∏ i : Fin k, D.kasteleynMatrix (w i) (b i)) *
              ((Equiv.Perm.sign σ : ℝ) * ∏ u : D.whiteTriangles, P u (σ u)) = 0 := by
          refine Finset.sum_eq_zero fun σ hσ ↦ ?_
          have hnot := (Finset.mem_filter.mp hσ).2
          by_cases hfix : ∀ i : Fin k, σ (w i) = w i
          · have hnad : ¬ ∀ u : D.whiteTriangles, DualAdj u.1 (e₀ (σ u)).1 :=
              fun had ↦ hnot ⟨hfix, had⟩
            push Not at hnad
            obtain ⟨u, hu⟩ := hnad
            have hu_notSW : u ∉ SW := by
              intro huSW
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huSW
              rw [hfix i, he₀_w i] at hu
              exact hu (hadj i)
            have hPu : P u (σ u) = 0 := by
              simp [P, hu_notSW, A, kasteleynWeight_of_not_dualAdj hu]
            rw [Finset.prod_eq_zero (Finset.mem_univ u) hPu, mul_zero, mul_zero]
          · push Not at hfix
            obtain ⟨i, hi⟩ := hfix
            have hw_mem : w i ∈ SW := Finset.mem_image_of_mem w (Finset.mem_univ i)
            have hPw : P (w i) (σ (w i)) = 0 := by
              simp [P, hw_mem, Ne.symm hi]
            rw [Finset.prod_eq_zero (Finset.mem_univ (w i)) hPw, mul_zero, mul_zero]
        rw [hbad, add_zero]
        have hgood_term : ∀ σ ∈ goodPerms,
            (∏ i : Fin k, D.kasteleynMatrix (w i) (b i)) *
              ((Equiv.Perm.sign σ : ℝ) * ∏ u : D.whiteTriangles, P u (σ u)) = ε := by
          intro σ hσ
          obtain ⟨hfix, had⟩ := (Finset.mem_filter.mp hσ).2
          have hSW_prod : (∏ i : Fin k, D.kasteleynMatrix (w i) (b i)) =
              ∏ u ∈ SW, A u (σ u) := by
            rw [Finset.prod_image (fun i _ j _ hij ↦ hw hij)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [A, hfix i, he₀_w i]
          have hP_prod : (∏ u : D.whiteTriangles, P u (σ u)) =
              ∏ u ∈ Finset.univ \ SW, A u (σ u) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ SW)]
            have hSW_one : ∏ u ∈ SW, P u (σ u) = 1 := by
              refine Finset.prod_eq_one fun u hu ↦ ?_
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
              simp [P, hu, hfix i]
            rw [hSW_one, mul_one]
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            have hnot : u ∉ SW := (Finset.mem_sdiff.mp hu).2
            simp [P, hnot]
          have hcomb : (∏ u ∈ Finset.univ \ SW, A u (σ u)) * (∏ u ∈ SW, A u (σ u)) =
              ∏ u : D.whiteTriangles, A u (σ u) :=
            Finset.prod_sdiff (Finset.subset_univ SW)
          calc (∏ i : Fin k, D.kasteleynMatrix (w i) (b i)) *
                ((Equiv.Perm.sign σ : ℝ) * ∏ u : D.whiteTriangles, P u (σ u))
              = (Equiv.Perm.sign σ : ℝ) *
                  ((∏ u ∈ Finset.univ \ SW, A u (σ u)) * (∏ u ∈ SW, A u (σ u))) := by
                rw [hSW_prod, hP_prod]; ring
            _ = (Equiv.Perm.sign σ : ℝ) * ∏ u : D.whiteTriangles, A u (σ u) := by rw [hcomb]
            _ = ε := hsign_e₀.2 σ had
        rw [Finset.sum_congr rfl hgood_term, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have hbij_card : goodPerms.card =
            (Finset.univ.filter (fun M : DimerCovering D ↦
              ∀ i : Fin k, M.1 (w i) = b i)).card := by
          rw [← Fintype.card_coe, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun σ ↦
                ⟨⟨σ.1.trans e₀, (Finset.mem_filter.mp σ.2).2.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
                    have hf := (Finset.mem_filter.mp σ.2).2.1 i
                    simp [hf, he₀_w i]⟩⟩
              invFun := fun M ↦
                ⟨M.1.1.trans e₀.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨fun i ↦ by
                    have hm := (Finset.mem_filter.mp M.2).2 i
                    apply e₀.injective
                    simpa [he₀_w i] using hm,
                  fun u ↦ by simpa using M.1.2 u⟩⟩⟩
              left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun u ↦ by simp)
              right_inv := fun M ↦ Subtype.ext (Subtype.ext (Equiv.ext fun u ↦ by simp)) }
        exact_mod_cast hbij_card
      let eSplitF : Fin k ⊕ {u : D.whiteTriangles // u ∉ SW} ≃ D.whiteTriangles :=
        (Equiv.sumCongr ew (Equiv.refl _)).trans splitW
      have hPB_det : (P * Binv).det =
          (Matrix.of fun i j : Fin k ↦ D.inverseKasteleyn (b i) (w j)).det := by
        have hQ_entry : ∀ u v : D.whiteTriangles,
            (P * Binv) u v = if u ∈ SW then Binv u v else if u = v then 1 else 0 := by
          intro u v
          by_cases hu : u ∈ SW
          · rw [ite_eq_left hu, Matrix.mul_apply]
            simp [P, hu]
          · rw [ite_eq_right hu]
            have hrow : (P * Binv) u v = (A * Binv) u v := by
              rw [Matrix.mul_apply, Matrix.mul_apply]
              exact Finset.sum_congr rfl fun z _ ↦ by simp [P, hu]
            rw [hrow, hAB, Matrix.one_apply]
        let M11 : Matrix (Fin k) (Fin k) ℝ :=
          Matrix.of fun i j ↦ D.inverseKasteleyn (b i) (w j)
        let M12 : Matrix (Fin k) {u : D.whiteTriangles // u ∉ SW} ℝ :=
          Matrix.of fun i v ↦ Binv (w i) v.1
        have hreidx : Matrix.reindex eSplitF.symm eSplitF.symm (P * Binv) =
            Matrix.fromBlocks M11 M12 0 1 := by
          ext x y
          cases x with
          | inl i =>
            cases y with
            | inl j =>
              have hwi : eSplitF (Sum.inl i) = w i := rfl
              have hwj : eSplitF (Sum.inl j) = w j := rfl
              have hmem : w i ∈ SW := Finset.mem_image_of_mem w (Finset.mem_univ i)
              simp [Matrix.reindex_apply, Matrix.submatrix_apply, hwi, hwj, hQ_entry, hmem,
                Binv, he₀_w i, M11]
            | inr v =>
              have hwi : eSplitF (Sum.inl i) = w i := rfl
              have hv : eSplitF (Sum.inr v) = v.1 := rfl
              have hmem : w i ∈ SW := Finset.mem_image_of_mem w (Finset.mem_univ i)
              simp [Matrix.reindex_apply, Matrix.submatrix_apply, hwi, hv, hQ_entry, hmem, M12]
          | inr u =>
            cases y with
            | inl j =>
              have hu : eSplitF (Sum.inr u) = u.1 := rfl
              have hwj : eSplitF (Sum.inl j) = w j := rfl
              have hne : u.1 ≠ w j :=
                fun h ↦ u.2 (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ j))
              simp [Matrix.reindex_apply, Matrix.submatrix_apply, hu, hwj, hQ_entry, u.2, hne]
            | inr v =>
              have hu : eSplitF (Sum.inr u) = u.1 := rfl
              have hv : eSplitF (Sum.inr v) = v.1 := rfl
              have huv_iff : (u.1 = v.1) ↔ (u = v) := Subtype.ext_iff.symm
              simp [Matrix.reindex_apply, Matrix.submatrix_apply, hu, hv, hQ_entry, u.2,
                Matrix.one_apply, huv_iff]
        have hdet_eq : (P * Binv).det =
            (Matrix.reindex eSplitF.symm eSplitF.symm (P * Binv)).det :=
          (Matrix.det_reindex_self eSplitF.symm (P * Binv)).symm
        rw [hdet_eq, hreidx, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      rw [← hPB_det, Matrix.det_mul, ← mul_assoc, hprod_Pdet]
      have hBdet : Binv.det = ε / (Fintype.card (DimerCovering D) : ℝ) := by
        have hAdet_eq : A.det = ε * (Fintype.card (DimerCovering D) : ℝ) := hdet_A
        rw [hAdet_eq] at hdet_AB
        apply eq_div_of_mul_eq hcard_M_pos.ne'
        calc Binv.det * (Fintype.card (DimerCovering D) : ℝ)
            = ε ^ 2 * (Binv.det * (Fintype.card (DimerCovering D) : ℝ)) := by rw [hε_sq, one_mul]
          _ = ε * ((ε * (Fintype.card (DimerCovering D) : ℝ)) * Binv.det) := by ring
          _ = ε * 1 := by rw [hdet_AB]
          _ = ε := mul_one ε
      rw [hBdet]
      symm
      calc ε * ((Finset.univ.filter (fun M : DimerCovering D ↦
              ∀ i : Fin k, M.1 (w i) = b i)).card : ℝ) *
            (ε / (Fintype.card (DimerCovering D) : ℝ))
          = ε ^ 2 * (((Finset.univ.filter (fun M : DimerCovering D ↦
              ∀ i : Fin k, M.1 (w i) = b i)).card : ℝ) /
            (Fintype.card (DimerCovering D) : ℝ)) := by ring
        _ = _ := by rw [hε_sq, one_mul]
    · unfold Function.Injective at hb
      push Not at hb
      obtain ⟨i, j, hbij, hij⟩ := hb
      have hempty : (Finset.univ.filter fun M : DimerCovering D ↦
          ∀ r : Fin k, M.1 (w r) = b r) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro M hM
        have hm := (Finset.mem_filter.mp hM).2
        have hwij : w i = w j := M.1.injective ((hm i).trans (hbij.trans (hm j).symm))
        exact hij (hdist (Prod.ext (congrArg Subtype.val hwij) (congrArg Subtype.val hbij)))
      have hdet0 : (Matrix.of fun r c : Fin k ↦ D.inverseKasteleyn (b r) (w c)).det = 0 :=
        Matrix.det_zero_of_row_eq hij (by ext c; simp [hbij])
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, hdet0, mul_zero]
  · unfold Function.Injective at hw
    push Not at hw
    obtain ⟨i, j, hwij, hij⟩ := hw
    have hempty : (Finset.univ.filter fun M : DimerCovering D ↦
        ∀ r : Fin k, M.1 (w r) = b r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro M hM
      have hm := (Finset.mem_filter.mp hM).2
      have hbij : b i = b j := (hm i).symm.trans ((congrArg M.1 hwij).trans (hm j))
      exact hij (hdist (Prod.ext (congrArg Subtype.val hwij) (congrArg Subtype.val hbij)))
    have hdet0 : (Matrix.of fun r c : Fin k ↦ D.inverseKasteleyn (b r) (w c)).det = 0 :=
      Matrix.det_zero_of_column_eq hij (fun r ↦ by simp [hwij])
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, hdet0, mul_zero]

/-! ### 4. Blue Boundary Triangles and Inverse Kasteleyn Boundary Recursion -/

namespace LozengeDomain

/-- Exterior blue triangle sharing its vertical edge with an interior white triangle of `D`. -/
def IsVerticalBlueBoundaryTriangle (D : LozengeDomain) (b : ℤ × ℤ) : Prop :=
  b ∉ D.blueTriangles ∧ (b.1 + 1, b.2 + 1) ∈ D.whiteTriangles

/-- Exterior blue triangle sharing its unit-slope edge with an interior white triangle of `D`. -/
def IsUnitSlopeBlueBoundaryTriangle (D : LozengeDomain) (b : ℤ × ℤ) : Prop :=
  b ∉ D.blueTriangles ∧ (b.1, b.2 + 1) ∈ D.whiteTriangles

/-- Exterior blue triangle sharing its horizontal edge with an interior white triangle of `D`. -/
def IsHorizontalBlueBoundaryTriangle (D : LozengeDomain) (b : ℤ × ℤ) : Prop :=
  b ∉ D.blueTriangles ∧ b ∈ D.whiteTriangles

/-- **Blue boundary triangle** of `D`: an exterior blue triangle `b ∉ D.blueTriangles` sharing a
vertical, unit-slope, or horizontal edge with an interior white triangle of `D`. -/
def IsBlueBoundaryTriangle (D : LozengeDomain) (b : ℤ × ℤ) : Prop :=
  D.IsVerticalBlueBoundaryTriangle b ∨ D.IsUnitSlopeBlueBoundaryTriangle b ∨
    D.IsHorizontalBlueBoundaryTriangle b

/-- Dual-adjacency characterization of `IsBlueBoundaryTriangle`: `b` is a blue boundary triangle
of `D` if and only if `b ∉ D.blueTriangles` and `∃ w ∈ D.whiteTriangles, DualAdj w b`. -/
@[simp, grind =]
theorem isBlueBoundaryTriangle_iff (D : LozengeDomain) (b : ℤ × ℤ) :
    D.IsBlueBoundaryTriangle b ↔
      b ∉ D.blueTriangles ∧ ∃ w ∈ D.whiteTriangles, DualAdj w b := by
  unfold IsBlueBoundaryTriangle IsVerticalBlueBoundaryTriangle IsUnitSlopeBlueBoundaryTriangle
    IsHorizontalBlueBoundaryTriangle
  constructor
  · rintro (⟨hnb, hw⟩ | ⟨hnb, hw⟩ | ⟨hnb, hw⟩)
    · exact ⟨hnb, (b.1 + 1, b.2 + 1), hw, Or.inr (Or.inr (by ext <;> simp))⟩
    · exact ⟨hnb, (b.1, b.2 + 1), hw, Or.inr (Or.inl (by ext <;> simp))⟩
    · exact ⟨hnb, b, hw, Or.inl rfl⟩
  · rintro ⟨hnb, w, hw, hadj⟩
    rcases (dualAdj_def w b).mp hadj with rfl | hb1 | hb2
    · exact Or.inr (Or.inr ⟨hnb, hw⟩)
    · refine Or.inr (Or.inl ⟨hnb, ?_⟩)
      have heq : (b.1, b.2 + 1) = w := by rw [hb1]; ext <;> simp
      rwa [heq]
    · refine Or.inl ⟨hnb, ?_⟩
      have heq : (b.1 + 1, b.2 + 1) = w := by rw [hb2]; ext <;> simp
      rwa [heq]

/-- Zero-extended inverse Kasteleyn kernel `K⁻¹ : (ℤ × ℤ) → (ℤ × ℤ) → ℝ` on all of `ℤ² × ℤ²`. -/
noncomputable def extendedInverseKasteleyn (D : LozengeDomain) (b w : ℤ × ℤ) : ℝ :=
  if hb : b ∈ D.blueTriangles then
    if hw : w ∈ D.whiteTriangles then D.inverseKasteleyn ⟨b, hb⟩ ⟨w, hw⟩ else 0
  else 0

@[simp, grind =]
theorem extendedInverseKasteleyn_of_mem (D : LozengeDomain) {b w : ℤ × ℤ}
    (hb : b ∈ D.blueTriangles) (hw : w ∈ D.whiteTriangles) :
    D.extendedInverseKasteleyn b w = D.inverseKasteleyn ⟨b, hb⟩ ⟨w, hw⟩ := by
  simp [extendedInverseKasteleyn, hb, hw]

@[simp, grind =]
theorem extendedInverseKasteleyn_of_notMem_blue (D : LozengeDomain) {b : ℤ × ℤ}
    (hb : b ∉ D.blueTriangles) (w : ℤ × ℤ) :
    D.extendedInverseKasteleyn b w = 0 := by simp [extendedInverseKasteleyn, hb]

end LozengeDomain

/-- **Inverse Kasteleyn Boundary-Value Recursion Characterization**: `D.extendedInverseKasteleyn`
is uniquely characterized on `(D.blueTriangles ∪ {b | D.IsBlueBoundaryTriangle b}) ×
D.whiteTriangles` by vanishing on blue boundary triangles and satisfying the Kasteleyn recursion. -/
theorem extendedInverseKasteleyn_unique_of_recursion {D : LozengeDomain}
    (htil : D.IsTileable) (hcoh : D.IsBoundaryHeightCoherent) :
    ((∀ b : ℤ × ℤ, D.IsBlueBoundaryTriangle b → ∀ w ∈ D.whiteTriangles,
        D.extendedInverseKasteleyn b w = 0) ∧
      (∀ w' ∈ D.whiteTriangles, ∀ w ∈ D.whiteTriangles,
        D.extendedInverseKasteleyn w' w - D.extendedInverseKasteleyn (w'.1 - 1, w'.2 - 1) w -
          D.extendedInverseKasteleyn (w'.1, w'.2 - 1) w = if w' = w then 1 else 0)) ∧
    ∀ F : (ℤ × ℤ) → (ℤ × ℤ) → ℝ,
      (∀ b : ℤ × ℤ, D.IsBlueBoundaryTriangle b → ∀ w ∈ D.whiteTriangles, F b w = 0) →
      (∀ w' ∈ D.whiteTriangles, ∀ w ∈ D.whiteTriangles,
        F w' w - F (w'.1 - 1, w'.2 - 1) w - F (w'.1, w'.2 - 1) w =
          if w' = w then 1 else 0) →
      ∀ b : ℤ × ℤ, (b ∈ D.blueTriangles ∨ D.IsBlueBoundaryTriangle b) →
        ∀ w ∈ D.whiteTriangles, F b w = D.extendedInverseKasteleyn b w := by
  have hKK := kasteleynMatrix_mul_inverseKasteleyn htil hcoh
  have hLK := inverseKasteleyn_mul_kasteleynMatrix htil hcoh
  have hsum_op : ∀ (G : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (w' w : ℤ × ℤ)
      (hw' : w' ∈ D.whiteTriangles), w ∈ D.whiteTriangles →
      (∀ b : ℤ × ℤ, D.IsBlueBoundaryTriangle b → G b w = 0) →
      G w' w - G (w'.1 - 1, w'.2 - 1) w - G (w'.1, w'.2 - 1) w =
        ∑ b : D.blueTriangles, D.kasteleynMatrix ⟨w', hw'⟩ b * G b.1 w := by
    intro G w' w hw' hw hG0
    have hnb := sum_dualNeighbors_kasteleynWeight_mul w' (fun b ↦ G b w)
    have hlhs : G w' w - G (w'.1, w'.2 - 1) w - G (w'.1 - 1, w'.2 - 1) w =
        G w' w - G (w'.1 - 1, w'.2 - 1) w - G (w'.1, w'.2 - 1) w := by ring
    rw [← hlhs, ← hnb]
    have hfilt : ∑ b ∈ dualNeighbors w', (kasteleynWeight w' b : ℝ) * G b w =
        ∑ b ∈ (dualNeighbors w').filter (· ∈ D.blueTriangles),
          (kasteleynWeight w' b : ℝ) * G b w := by
      rw [← Finset.sum_filter_add_sum_filter_not (dualNeighbors w') (· ∈ D.blueTriangles)]
      have hout : ∑ b ∈ (dualNeighbors w').filter (· ∉ D.blueTriangles),
          (kasteleynWeight w' b : ℝ) * G b w = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hmem := Finset.mem_filter.mp hb
        have hbb : D.IsBlueBoundaryTriangle b :=
          (D.isBlueBoundaryTriangle_iff b).mpr ⟨hmem.2, w', hw', mem_dualNeighbors.mp hmem.1⟩
        rw [hG0 b hbb, mul_zero]
      rw [hout, add_zero]
    rw [hfilt]
    have hsub : ∑ b : D.blueTriangles, D.kasteleynMatrix ⟨w', hw'⟩ b * G b.1 w =
        ∑ b ∈ D.blueTriangles, (kasteleynWeight w' b : ℝ) * G b w := by
      simpa using Finset.sum_coe_sort D.blueTriangles
        (fun b ↦ (kasteleynWeight w' b : ℝ) * G b w)
    rw [hsub]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not D.blueTriangles (· ∈ dualNeighbors w')]
    have hnotAdj : ∑ b ∈ D.blueTriangles.filter (· ∉ dualNeighbors w'),
        (kasteleynWeight w' b : ℝ) * G b w = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hna : ¬ DualAdj w' b := by
        rw [← mem_dualNeighbors]
        exact (Finset.mem_filter.mp hb).2
      rw [kasteleynWeight_of_not_dualAdj hna, Int.cast_zero, zero_mul]
    rw [hnotAdj, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b
    simp [Finset.mem_filter, and_comm]
  have hex_bb : ∀ b : ℤ × ℤ, D.IsBlueBoundaryTriangle b → ∀ w ∈ D.whiteTriangles,
      D.extendedInverseKasteleyn b w = 0 := by
    intro b hb w _
    exact D.extendedInverseKasteleyn_of_notMem_blue ((D.isBlueBoundaryTriangle_iff b).mp hb).1 w
  have hex_rec : ∀ w' ∈ D.whiteTriangles, ∀ w ∈ D.whiteTriangles,
      D.extendedInverseKasteleyn w' w -
        D.extendedInverseKasteleyn (w'.1 - 1, w'.2 - 1) w -
        D.extendedInverseKasteleyn (w'.1, w'.2 - 1) w =
          if w' = w then 1 else 0 := by
    intro w' hw' w hw
    rw [hsum_op D.extendedInverseKasteleyn w' w hw' hw fun b hb ↦ hex_bb b hb w hw]
    have h1 := congrFun (congrFun hKK ⟨w', hw'⟩) ⟨w, hw⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at h1
    simpa [hw] using h1
  refine ⟨⟨hex_bb, hex_rec⟩, fun F hF_bb hF_rec b hb w hw ↦ ?_⟩
  rcases hb with hb_in | hb_bd
  · let MF : Matrix D.blueTriangles D.whiteTriangles ℝ :=
      Matrix.of fun b' w' ↦ F b'.1 w'.1
    have hKMF : D.kasteleynMatrix * MF = 1 := by
      ext ⟨w', hw'⟩ ⟨w₀, hw₀⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq, MF, Matrix.of_apply]
      rw [← hsum_op F w' w₀ hw' hw₀ fun b' hb' ↦ hF_bb b' hb' w₀ hw₀]
      exact hF_rec w' hw' w₀ hw₀
    have hMF_eq : MF = D.inverseKasteleyn := by
      calc MF = (D.inverseKasteleyn * D.kasteleynMatrix) * MF := by rw [hLK, Matrix.one_mul]
        _ = D.inverseKasteleyn * (D.kasteleynMatrix * MF) := Matrix.mul_assoc _ _ _
        _ = D.inverseKasteleyn := by rw [hKMF, Matrix.mul_one]
    have hentry := congrFun (congrFun hMF_eq ⟨b, hb_in⟩) ⟨w, hw⟩
    simpa [MF, hb_in, hw] using hentry
  · rw [hF_bb b hb_bd w hw, hex_bb b hb_bd w hw]

/-! ### 5. Unit-Hexagon Witness and Punctured-Cluster Sharpness Counterexample -/

/-- The unit hexagon `LozengeDomain` induced by `unitHexagon = triangularBall (0, 0) 1`. -/
def unitHexagonDomain : LozengeDomain :=
  LozengeDomain.ofVertices unitHexagon

private lemma unitHexagonDomain_triangles :
    unitHexagonDomain.whiteTriangles = {(0, 0), (0, 1), (-1, 0)} ∧
      unitHexagonDomain.blueTriangles = {(0, 0), (-1, 0), (-1, -1)} ∧
      unitHexagonDomain.boundaryVertices =
        {(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} := by
  have hW : unitHexagonDomain.whiteTriangles = {(0, 0), (0, 1), (-1, 0)} := by
    rw [unitHexagonDomain, LozengeDomain.ofVertices, unitHexagon_eq]; decide
  have hB : unitHexagonDomain.blueTriangles = {(0, 0), (-1, 0), (-1, -1)} := by
    rw [unitHexagonDomain, LozengeDomain.ofVertices, unitHexagon_eq]; decide
  refine ⟨hW, hB, ?_⟩
  have hD : unitHexagonDomain = ⟨{(0, 0), (0, 1), (-1, 0)}, {(0, 0), (-1, 0), (-1, -1)}⟩ :=
    LozengeDomain.ext hW hB
  rw [hD]; decide

/-- Positive witness on `unitHexagonDomain`: `IsBoundaryHeightCoherent`, `IsTileable`, and
`Fintype.card (DimerCovering unitHexagonDomain) = 2`. -/
theorem unitHexagonDomain_witness :
    unitHexagonDomain.IsBoundaryHeightCoherent ∧
      unitHexagonDomain.IsTileable ∧
      Fintype.card (DimerCovering unitHexagonDomain) = 2 := by
  obtain ⟨hW, hB, hBd⟩ := unitHexagonDomain_triangles
  have memW (x : ℤ × ℤ) : x ∈ unitHexagonDomain.whiteTriangles ↔
      x = (0, 0) ∨ x = (0, 1) ∨ x = (-1, 0) := by rw [hW]; simp
  have memB (x : ℤ × ℤ) : x ∈ unitHexagonDomain.blueTriangles ↔
      x = (0, 0) ∨ x = (-1, 0) ∨ x = (-1, -1) := by rw [hB]; simp
  have memBd (x : ℤ × ℤ) : x ∈ unitHexagonDomain.boundaryVertices ↔
      x = (1, 0) ∨ x = (1, 1) ∨ x = (0, 1) ∨ x = (-1, 0) ∨ x = (-1, -1) ∨ x = (0, -1) := by
    rw [hBd]; simp
  have hcard : Fintype.card (DimerCovering unitHexagonDomain) = 2 := by
    rw [LozengeDomain.ext hW hB (y := ⟨{(0, 0), (0, 1), (-1, 0)}, {(0, 0), (-1, 0), (-1, -1)}⟩)]
    decide
  have htil : unitHexagonDomain.IsTileable := Fintype.card_pos_iff.mp (by omega)
  have hw0 : ((0 : ℤ), (0 : ℤ)) ∈ unitHexagonDomain.whiteTriangles := (memW _).mpr (Or.inl rfl)
  have hw1 : ((0 : ℤ), (1 : ℤ)) ∈ unitHexagonDomain.whiteTriangles := (memW _).mpr (.inr (.inl rfl))
  have hw2 : ((-1 : ℤ), (0 : ℤ)) ∈ unitHexagonDomain.whiteTriangles :=
    (memW _).mpr (.inr (.inr rfl))
  have hM_cases (M : DimerCovering unitHexagonDomain) :
      ((M.1 ⟨(0, 0), hw0⟩).1 = (0, 0) ∧ (M.1 ⟨(0, 1), hw1⟩).1 = (-1, 0) ∧
        (M.1 ⟨(-1, 0), hw2⟩).1 = (-1, -1)) ∨
      ((M.1 ⟨(0, 0), hw0⟩).1 = (-1, -1) ∧ (M.1 ⟨(0, 1), hw1⟩).1 = (0, 0) ∧
        (M.1 ⟨(-1, 0), hw2⟩).1 = (-1, 0)) := by
    have b0 := (memB _).mp (M.1 ⟨(0, 0), hw0⟩).2; have b1 := (memB _).mp (M.1 ⟨(0, 1), hw1⟩).2
    have b2 := (memB _).mp (M.1 ⟨(-1, 0), hw2⟩).2
    have d0 := (dualAdj_def _ _).mp (M.2 ⟨(0, 0), hw0⟩)
    have d1 := (dualAdj_def _ _).mp (M.2 ⟨(0, 1), hw1⟩)
    have d2 := (dualAdj_def _ _).mp (M.2 ⟨(-1, 0), hw2⟩)
    have ne01 : (M.1 ⟨(0, 0), hw0⟩).1 ≠ (M.1 ⟨(0, 1), hw1⟩).1 :=
      fun h ↦ by have := M.1.injective (Subtype.ext h); simp at this
    have ne02 : (M.1 ⟨(0, 0), hw0⟩).1 ≠ (M.1 ⟨(-1, 0), hw2⟩).1 :=
      fun h ↦ by have := M.1.injective (Subtype.ext h); simp at this
    have ne12 : (M.1 ⟨(0, 1), hw1⟩).1 ≠ (M.1 ⟨(-1, 0), hw2⟩).1 :=
      fun h ↦ by have := M.1.injective (Subtype.ext h); simp at this
    rcases b0 with e0 | e0 | e0 <;> rcases b1 with e1 | e1 | e1 <;> rcases b2 with e2 | e2 | e2
    all_goals simp_all
  refine ⟨⟨?_, ?_⟩, htil, hcard⟩
  · intro M
    obtain ⟨H₁, H₂, _, _, _, _, ⟨c1a, c1b, c1c⟩, ⟨c2a, c2b, c2c⟩⟩ :=
      exists_compatible_discreteHeight_unitHexagon
    rcases hM_cases M with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · refine ⟨H₁, fun w ↦ ?_⟩
      rcases (memW w.1).mp w.2 with hw_eq | hw_eq | hw_eq
      · rw [(Subtype.ext hw_eq : w = ⟨(0, 0), hw0⟩), e0]; exact c1c
      · rw [(Subtype.ext hw_eq : w = ⟨(0, 1), hw1⟩), e1]; exact c1b
      · rw [(Subtype.ext hw_eq : w = ⟨(-1, 0), hw2⟩), e2]; exact c1a
    · refine ⟨H₂, fun w ↦ ?_⟩
      rcases (memW w.1).mp w.2 with hw_eq | hw_eq | hw_eq
      · rw [(Subtype.ext hw_eq : w = ⟨(0, 0), hw0⟩), e0]; exact c2c
      · rw [(Subtype.ext hw_eq : w = ⟨(0, 1), hw1⟩), e1]; exact c2b
      · rw [(Subtype.ext hw_eq : w = ⟨(-1, 0), hw2⟩), e2]; exact c2a
  · intro M₁ M₂ H₁ H₂ hc₁ hc₂
    have hextract : ∀ (M : DimerCovering unitHexagonDomain) (H : (ℤ × ℤ) → ℤ),
        unitHexagonDomain.IsHeightCompatible M H →
        ∀ v ∈ unitHexagonDomain.boundaryVertices,
          H v = H (-1, 0) + (if v = (1, 0) ∨ v = (1, 1) ∨ v = (0, -1) then 1 else 0) := by
      intro M H hc v hv
      have p0 := hc ⟨(0, 0), hw0⟩; have p1 := hc ⟨(0, 1), hw1⟩; have p2 := hc ⟨(-1, 0), hw2⟩
      have hv_cases := (memBd v).mp hv
      rcases hM_cases M with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · rw [e0, isLozengeHeightCompatible_def] at p0; rw [e1, isLozengeHeightCompatible_def] at p1
        rw [e2, isLozengeHeightCompatible_def] at p2
        rcases p0 with ⟨_, a0, c0, d0⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩; swap; · simp at h0
        swap; · simp at h0
        rcases p1 with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, a1, c1, d1⟩; · simp at h1
        · simp at h1
        rcases p2 with ⟨h2, _, _, _⟩ | ⟨_, a2, c2, d2⟩ | ⟨h2, _, _, _⟩; · simp at h2
        swap; · simp at h2
        norm_num at a0 c0 d0 a1 c1 d1 a2 c2 d2
        rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      · rw [e0, isLozengeHeightCompatible_def] at p0; rw [e1, isLozengeHeightCompatible_def] at p1
        rw [e2, isLozengeHeightCompatible_def] at p2
        rcases p0 with ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨_, a0, c0, d0⟩; · simp at h0
        · simp at h0
        rcases p1 with ⟨h1, _, _, _⟩ | ⟨_, a1, c1, d1⟩ | ⟨h1, _, _, _⟩; · simp at h1
        swap; · simp at h1
        rcases p2 with ⟨_, a2, c2, d2⟩ | ⟨h2, _, _, _⟩ | ⟨h2, _, _, _⟩
        · norm_num at a0 c0 d0 a1 c1 d1 a2 c2 d2
          rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
        all_goals simp at h2
    refine ⟨H₁ (-1, 0) - H₂ (-1, 0), fun v hv ↦ ?_⟩
    have h1 := hextract M₁ H₁ hc₁ v hv; have h2 := hextract M₂ H₂ hc₂ v hv; omega

/-- Punctured $6 \times 6$ annular domain obtained by deleting the central blue triangle `(0, 0)`
from the $3$-hexagon cluster around `(0, 0)`, `(1, 0)`, and `(1, 1)`. -/
def puncturedClusterDomain : LozengeDomain where
  whiteTriangles := {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)}
  blueTriangles := {(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)}

private def pcdWhiteEquiv : Fin 6 ≃ puncturedClusterDomain.whiteTriangles where
  toFun i := ⟨[(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)][i.1]'(by simp),
    by fin_cases i <;> decide⟩
  invFun w := if w.1 = (-1, 0) then 0 else if w.1 = (0, 0) then 1 else if w.1 = (0, 1) then 2
    else if w.1 = (1, 0) then 3 else if w.1 = (1, 1) then 4 else 5
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨w, hw⟩ ↦ by
    have hw' : w ∈ ({(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)} : Finset (ℤ × ℤ)) := hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Subtype.ext rfl

private def pcdBlueEquiv : Fin 6 ≃ puncturedClusterDomain.blueTriangles where
  toFun i := ⟨[(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)][i.1]'(by simp),
    by fin_cases i <;> decide⟩
  invFun b := if b.1 = (-1, -1) then 0 else if b.1 = (-1, 0) then 1 else if b.1 = (0, -1) then 2
    else if b.1 = (0, 1) then 3 else if b.1 = (1, 0) then 4 else 5
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨b, hb⟩ ↦ by
    have hb' : b ∈ ({(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)) := hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Subtype.ext rfl

/-- Sharpness counterexample on `puncturedClusterDomain`: the punctured annular domain admits
exactly `2` dimer coverings, yet its Kasteleyn determinant vanishes (`det K = 0 ≠ 2`), so
`IsBoundaryHeightCoherent` fails when the interior puncture is present. -/
theorem puncturedClusterDomain_counterexample :
    Fintype.card (DimerCovering puncturedClusterDomain) = 2 ∧
      (∀ e : puncturedClusterDomain.whiteTriangles ≃ puncturedClusterDomain.blueTriangles,
        (puncturedClusterDomain.intKasteleynMatrix.submatrix id e).det = 0) ∧
      ¬ puncturedClusterDomain.IsBoundaryHeightCoherent := by
  let M6 : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of fun i j : Fin 6 ↦ kasteleynWeight (pcdWhiteEquiv i).1 (pcdBlueEquiv j).1
  have hM6_det : M6.det = 0 := by
    by_contra hne
    have hv : M6.mulVec (![1, 1, -1, 1, -1, -1] : Fin 6 → ℤ) = 0 := by clear hne; decide
    have hv0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hne hv) 0
    norm_num at hv0
  let σ₁ : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * (Equiv.swap 3 4 * Equiv.swap 4 5)
  let σ₂ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hσ₁_adj : ∀ i : Fin 6, DualAdj (pcdWhiteEquiv i).1 (pcdBlueEquiv (σ₁ i)).1 := fun i ↦ by
    fin_cases i <;> decide
  have hσ₂_adj : ∀ i : Fin 6, DualAdj (pcdWhiteEquiv i).1 (pcdBlueEquiv (σ₂ i)).1 := fun i ↦ by
    fin_cases i <;> decide
  have row_opts : ∀ i j : Fin 6, DualAdj (pcdWhiteEquiv i).1 (pcdBlueEquiv j).1 →
      (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
      (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
      (i = 4 ∧ (j = 4 ∨ j = 5)) ∨ (i = 5 ∧ (j = 3 ∨ j = 5)) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hσ₁_val : σ₁ 0 = 0 ∧ σ₁ 1 = 2 ∧ σ₁ 2 = 1 ∧ σ₁ 3 = 4 ∧ σ₁ 4 = 5 ∧ σ₁ 5 = 3 := by decide
  have hσ₂_val : σ₂ 0 = 1 ∧ σ₂ 1 = 0 ∧ σ₂ 2 = 3 ∧ σ₂ 3 = 2 ∧ σ₂ 4 = 4 ∧ σ₂ 5 = 5 := by decide
  let M₁ : DimerCovering puncturedClusterDomain :=
    ⟨pcdWhiteEquiv.symm.trans (σ₁.trans pcdBlueEquiv), fun w ↦ by
      simpa using hσ₁_adj (pcdWhiteEquiv.symm w)⟩
  let M₂ : DimerCovering puncturedClusterDomain :=
    ⟨pcdWhiteEquiv.symm.trans (σ₂.trans pcdBlueEquiv), fun w ↦ by
      simpa using hσ₂_adj (pcdWhiteEquiv.symm w)⟩
  have hcard : Fintype.card (DimerCovering puncturedClusterDomain) = 2 := by
    refine (Fintype.card_congr
      { toFun := fun b : Bool ↦ if b then M₁ else M₂
        invFun := fun M ↦ decide (pcdBlueEquiv.symm (M.1 (pcdWhiteEquiv 0)) = 0)
        left_inv := fun b ↦ by cases b <;> simp [M₁, M₂, hσ₁_val.1, hσ₂_val.1]
        right_inv := fun M ↦ ?_ }).symm.trans Fintype.card_bool
    let σ : Equiv.Perm (Fin 6) := (pcdWhiteEquiv.trans M.1).trans pcdBlueEquiv.symm
    have h : ∀ i : Fin 6, DualAdj (pcdWhiteEquiv i).1 (pcdBlueEquiv (σ i)).1 := fun i ↦ by
      simpa [σ] using M.2 (pcdWhiteEquiv i)
    have c0 : σ 0 = 0 ∨ σ 0 = 1 := by simpa using row_opts 0 (σ 0) (h 0)
    have c1 : σ 1 = 0 ∨ σ 1 = 2 := by simpa using row_opts 1 (σ 1) (h 1)
    have c2 : σ 2 = 1 ∨ σ 2 = 3 := by simpa using row_opts 2 (σ 2) (h 2)
    have c3 : σ 3 = 2 ∨ σ 3 = 4 := by simpa using row_opts 3 (σ 3) (h 3)
    have c4 : σ 4 = 4 ∨ σ 4 = 5 := by simpa using row_opts 4 (σ 4) (h 4)
    have c5 : σ 5 = 3 ∨ σ 5 = 5 := by simpa using row_opts 5 (σ 5) (h 5)
    have ne : ∀ i j : Fin 6, i ≠ j → σ i ≠ σ j := fun _ _ hij heq ↦ hij (σ.injective heq)
    rcases c0 with s0 | s0
    · have s1 : σ 1 = 2 := c1.resolve_left (fun x ↦ ne 1 0 (by decide) (x.trans s0.symm))
      have s3 : σ 3 = 4 := c3.resolve_left (fun x ↦ ne 3 1 (by decide) (x.trans s1.symm))
      have s4 : σ 4 = 5 := c4.resolve_left (fun x ↦ ne 4 3 (by decide) (x.trans s3.symm))
      have s5 : σ 5 = 3 := c5.resolve_right (fun x ↦ ne 5 4 (by decide) (x.trans s4.symm))
      have s2 : σ 2 = 1 := c2.resolve_right (fun x ↦ ne 2 5 (by decide) (x.trans s5.symm))
      have hσ : σ = σ₁ := Equiv.ext fun i ↦ by
        fin_cases i <;> [exact s0.trans hσ₁_val.1.symm; exact s1.trans hσ₁_val.2.1.symm;
          exact s2.trans hσ₁_val.2.2.1.symm; exact s3.trans hσ₁_val.2.2.2.1.symm;
          exact s4.trans hσ₁_val.2.2.2.2.1.symm; exact s5.trans hσ₁_val.2.2.2.2.2.symm]
      have h0 : pcdBlueEquiv.symm (M.1 (pcdWhiteEquiv 0)) = 0 := s0
      simp only [h0, decide_true, ↓reduceIte]
      exact Subtype.ext (Equiv.ext fun w ↦ by
        simpa [σ, M₁] using (congrArg (fun f : Equiv.Perm (Fin 6) ↦
          pcdBlueEquiv (f (pcdWhiteEquiv.symm w))) hσ).symm)
    · have s2 : σ 2 = 3 := c2.resolve_left (fun x ↦ ne 2 0 (by decide) (x.trans s0.symm))
      have s5 : σ 5 = 5 := c5.resolve_left (fun x ↦ ne 5 2 (by decide) (x.trans s2.symm))
      have s4 : σ 4 = 4 := c4.resolve_right (fun x ↦ ne 4 5 (by decide) (x.trans s5.symm))
      have s3 : σ 3 = 2 := c3.resolve_right (fun x ↦ ne 3 4 (by decide) (x.trans s4.symm))
      have s1 : σ 1 = 0 := c1.resolve_right (fun x ↦ ne 1 3 (by decide) (x.trans s3.symm))
      have hσ : σ = σ₂ := Equiv.ext fun i ↦ by
        fin_cases i <;> [exact s0.trans hσ₂_val.1.symm; exact s1.trans hσ₂_val.2.1.symm;
          exact s2.trans hσ₂_val.2.2.1.symm; exact s3.trans hσ₂_val.2.2.2.1.symm;
          exact s4.trans hσ₂_val.2.2.2.2.1.symm; exact s5.trans hσ₂_val.2.2.2.2.2.symm]
      have h0 : pcdBlueEquiv.symm (M.1 (pcdWhiteEquiv 0)) ≠ 0 := by
        change σ 0 ≠ 0; rw [s0]; decide
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Subtype.ext (Equiv.ext fun w ↦ by
        simpa [σ, M₂] using (congrArg (fun f : Equiv.Perm (Fin 6) ↦
          pcdBlueEquiv (f (pcdWhiteEquiv.symm w))) hσ).symm)
  have hdet0 : ∀ e : puncturedClusterDomain.whiteTriangles ≃ puncturedClusterDomain.blueTriangles,
      (puncturedClusterDomain.intKasteleynMatrix.submatrix id e).det = 0 := by
    intro e
    have hrel : puncturedClusterDomain.intKasteleynMatrix.submatrix pcdWhiteEquiv
        (pcdWhiteEquiv.trans e) =
        M6.submatrix id ((pcdWhiteEquiv.trans e).trans pcdBlueEquiv.symm) := by
      ext i j
      change kasteleynWeight (pcdWhiteEquiv i).1 (e (pcdWhiteEquiv j)).1 =
        kasteleynWeight (pcdWhiteEquiv i).1
          (pcdBlueEquiv (pcdBlueEquiv.symm (e (pcdWhiteEquiv j)))).1
      rw [Equiv.apply_symm_apply]
    have hdet1 : (puncturedClusterDomain.intKasteleynMatrix.submatrix id e).det =
        (puncturedClusterDomain.intKasteleynMatrix.submatrix pcdWhiteEquiv
          (pcdWhiteEquiv.trans e)).det := by
      simpa [Matrix.submatrix_submatrix] using
        (Matrix.det_reindex_self pcdWhiteEquiv.symm
          (puncturedClusterDomain.intKasteleynMatrix.submatrix id e)).symm
    rw [hdet1, hrel, Matrix.det_permute', hM6_det, mul_zero]
  refine ⟨hcard, hdet0, fun hcoh ↦ ?_⟩
  have htil : puncturedClusterDomain.IsTileable := Fintype.card_pos_iff.mp (by omega)
  let e : puncturedClusterDomain.whiteTriangles ≃ puncturedClusterDomain.blueTriangles :=
    (Classical.choice htil).1
  have habs := abs_det_kasteleynMatrix_eq_card_dimerCovering hcoh e
  have hcast : (puncturedClusterDomain.kasteleynMatrix.submatrix id e).det =
      ((puncturedClusterDomain.intKasteleynMatrix.submatrix id e).det : ℝ) := by
    have hmap : puncturedClusterDomain.kasteleynMatrix.submatrix id e =
        (Int.castRingHom ℝ).mapMatrix
          (puncturedClusterDomain.intKasteleynMatrix.submatrix id e) := by
      ext w b; rfl
    rw [hmap, ← RingHom.map_det]
    rfl
  rw [hcast, hdet0 e, Int.cast_zero, abs_zero, hcard] at habs
  norm_num at habs

end Combinatorics.LozengeTiling
