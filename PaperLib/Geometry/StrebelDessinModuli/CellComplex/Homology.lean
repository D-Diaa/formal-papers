module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex

/-!
# Cellular Ribbon Chain Complexes and Euler–Poincaré Homology Alternation

Every finite uncolored ribbon graph `M` carries a canonical cellular chain complex `C_•(M; R)` of
finitely generated free `R`-modules supported in degrees `0, 1, 2` (vertices, edges, faces) with
boundary operators satisfying `∂₁ ∘ ∂₂ = 0`. Over any field `K`, bounded finite-dimensional
Euler–Poincaré alternation recovers `M.eulerChar` from the cellular Betti numbers `b₀ - b₁ + b₂`.

## Main declarations

* `HomologicalComplex.finiteDimensional_homology_of_le`,
  `HomologicalComplex.alternating_sum_finrank_eq_of_subsingleton_succ`.
* `PaperLib.RibbonGraph.exists_edgeSection`, `PaperLib.RibbonGraph.dartSign`,
  `PaperLib.RibbonGraph.edgeBoundary`, `PaperLib.RibbonGraph.faceBoundary`,
  `PaperLib.RibbonGraph.edgeBoundary_comp_faceBoundary`,
  `PaperLib.RibbonGraph.cellularChainComplex`,
  `PaperLib.RibbonGraph.cellularH0`, `PaperLib.RibbonGraph.cellularH1`,
  `PaperLib.RibbonGraph.cellularH2`.
* `PaperLib.RibbonGraph.finrank_cellularChainComplex_homology_eulerChar`,
  `PaperLib.RibbonGraph.finrank_cellularH0_of_vertexCount_eq_one`,
  `PaperLib.RibbonGraph.finrank_cellularH2_of_faceCount_eq_one`.
* `PaperLib.RibbonGraph.surjective_faceBoundary_planarBouquet`,
  `PaperLib.RibbonGraph.finrank_cellularHomology_planarBouquet`,
  `PaperLib.RibbonGraph.finrank_cellularHomology_torusBouquet`,
  `PaperLib.RibbonGraph.exists_nontrivial_cellularH1_zero_and_pos`.
-/

public section

open CategoryTheory Equiv Equiv.Perm TauCeti

/-! ### 1. Bounded finite-dimensional Euler–Poincaré rank alternation -/

namespace HomologicalComplex

section EulerPoincare

universe u v

/-- Every homology group `C.homology i` (`i ≤ n`) of a `ℕ`-indexed homological complex `C` of
`K`-vector spaces whose terms through degree `n` are finite-dimensional is itself
finite-dimensional over `K`. -/
theorem finiteDimensional_homology_of_le {K : Type u} [Field K]
    (C : HomologicalComplex (ModuleCat.{v} K) (ComplexShape.down ℕ)) {n : ℕ}
    (hfin : ∀ i ≤ n, FiniteDimensional K (C.X i)) {i : ℕ} (hi : i ≤ n) :
    FiniteDimensional K (C.homology i) := by
  have : FiniteDimensional K (C.sc i).X₂ := hfin i hi
  exact ShortComplex.finite_homology (C.sc i)

/-- **Bounded finite-dimensional Euler–Poincaré alternating rank formula.** Let `K` be a field and
let `C` be a `HomologicalComplex (ModuleCat K) (ComplexShape.down ℕ)` whose terms in degrees
`0 ≤ i ≤ n` are finite-dimensional over `K` and whose term `C.X (n + 1)` in degree `n + 1` is a
subsingleton. Then the alternating sum of chain dimensions equals the alternating sum of homology
dimensions:
`∑ i ∈ Finset.range (n + 1), (-1)^i * finrank K (C.X i) =
 ∑ i ∈ Finset.range (n + 1), (-1)^i * finrank K (C.homology i)`. -/
theorem alternating_sum_finrank_eq_of_subsingleton_succ {K : Type u} [Field K]
    (C : HomologicalComplex (ModuleCat.{v} K) (ComplexShape.down ℕ)) {n : ℕ}
    (hfin : ∀ i ≤ n, FiniteDimensional K (C.X i)) [Subsingleton (C.X (n + 1))] :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank K (C.X i) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank K (C.homology i) : ℤ) := by
  have hd : C.d (n + 1) n = 0 := by
    ext x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  exact ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology C hfin hd

end EulerPoincare

end HomologicalComplex

namespace PaperLib.RibbonGraph
open TauCeti

universe u v

/-! ### 2. Cellular ribbon chain complex and `∂₁ ∘ ∂₂ = 0` -/

/-- Every finite ribbon graph admits an edge orientation section `s : M.Edge → M.D` choosing one
representative dart in each two-element `edgeRev`-orbit. -/
theorem exists_edgeSection (M : RibbonGraph.{u}) :
    ∃ s : M.Edge → M.D, ∀ e : M.Edge, M.edgeOf (s e) = e :=
  ⟨fun e ↦ (M.edgeOf_surjective e).choose, fun e ↦ (M.edgeOf_surjective e).choose_spec⟩

section CellularChainComplex

/-- The orientation sign `ε(d) ∈ {+1, -1}` of a dart `d : M.D` relative to a chosen edge section
`s : M.Edge → M.D`, equal to `+1` when `d = s (M.edgeOf d)` and `-1` otherwise. -/
def dartSign (M : RibbonGraph.{u}) (R : Type v) [CommRing R] (s : M.Edge → M.D) (d : M.D) : R :=
  if d = s (M.edgeOf d) then 1 else -1

/-- Definitional formula for `RibbonGraph.dartSign`. -/
theorem dartSign_def (M : RibbonGraph.{u}) (R : Type v) [CommRing R] (s : M.Edge → M.D)
    (d : M.D) :
    M.dartSign R s d = if d = s (M.edgeOf d) then 1 else -1 := (rfl)

/-- Every orientation sign squares to `1`. -/
@[simp, grind =]
theorem dartSign_mul_self (M : RibbonGraph.{u}) (R : Type v) [CommRing R] (s : M.Edge → M.D)
    (d : M.D) :
    M.dartSign R s d * M.dartSign R s d = 1 := by
  rw [M.dartSign_def]
  split_ifs <;> ring

/-- On the chosen representative dart `s e` of an edge `e`, `dartSign` evaluates to `1`. -/
theorem dartSign_section {M : RibbonGraph.{u}} {R : Type v} [CommRing R] {s : M.Edge → M.D}
    (hs : ∀ e, M.edgeOf (s e) = e) (e : M.Edge) :
    M.dartSign R s (s e) = 1 := by
  rw [M.dartSign_def, hs e]
  simp

/-- Reversing a dart negates its orientation sign relative to any edge section `s`. -/
theorem dartSign_edgeRev {M : RibbonGraph.{u}} {R : Type v} [CommRing R] {s : M.Edge → M.D}
    (hs : ∀ e, M.edgeOf (s e) = e) (d : M.D) :
    M.dartSign R s (M.edgeRev d) = - M.dartSign R s d := by
  rw [M.dartSign_def, M.dartSign_def, M.edgeOf_edgeRev]
  set d₀ := s (M.edgeOf d)
  have he : M.edgeOf d₀ = M.edgeOf d := hs (M.edgeOf d)
  rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with hds | hds
  · have hne : M.edgeRev d ≠ d₀ := by rw [← hds]; exact M.edgeRev_ne d
    simp only [hds, ite_true] at *
    simp only [hne, ite_false]
  · have hne : d ≠ d₀ := by rw [hds]; exact M.edgeRev_ne d₀
    have heq : M.edgeRev d = d₀ := by rw [hds, M.edgeRev_apply_apply]
    simp only [heq, hne, ite_true, ite_false, neg_neg]

/-- The cellular `1`-boundary operator `∂₁ : (M.Edge →₀ R) →ₗ[R] (M.Vertex →₀ R)` sending each
oriented basis edge `[e]` with representative dart `s e` to `[edgeRev (s e)]_rot - [s e]_rot`. -/
noncomputable def edgeBoundary (M : RibbonGraph.{u}) (R : Type v) [CommRing R]
    (s : M.Edge → M.D) : (M.Edge →₀ R) →ₗ[R] (M.Vertex →₀ R) :=
  Finsupp.linearCombination R fun e ↦
    Finsupp.single (M.vertexOf (M.edgeRev (s e))) (1 : R) -
      Finsupp.single (M.vertexOf (s e)) (1 : R)

/-- Definitional formula for `RibbonGraph.edgeBoundary`. -/
theorem edgeBoundary_def (M : RibbonGraph.{u}) (R : Type v) [CommRing R] (s : M.Edge → M.D) :
    M.edgeBoundary R s =
      Finsupp.linearCombination R fun e ↦
        Finsupp.single (M.vertexOf (M.edgeRev (s e))) (1 : R) -
          Finsupp.single (M.vertexOf (s e)) (1 : R) := (rfl)

/-- Action of `RibbonGraph.edgeBoundary` on a single weighted edge `Finsupp.single e r`. -/
@[simp, grind =]
theorem edgeBoundary_single (M : RibbonGraph.{u}) (R : Type v) [CommRing R] (s : M.Edge → M.D)
    (e : M.Edge) (r : R) :
    M.edgeBoundary R s (Finsupp.single e r) =
      Finsupp.single (M.vertexOf (M.edgeRev (s e))) r -
        Finsupp.single (M.vertexOf (s e)) r := by
  rw [M.edgeBoundary_def, Finsupp.linearCombination_single, smul_sub, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Orientation-independent dart boundary formula: for every dart `d : M.D`,
`M.dartSign R s d • ∂₁([edgeOf d]) = [vertexOf (edgeRev d)] - [vertexOf d]`. -/
theorem dartSign_smul_edgeBoundary_single {M : RibbonGraph.{u}} {R : Type v} [CommRing R]
    {s : M.Edge → M.D} (hs : ∀ e, M.edgeOf (s e) = e) (d : M.D) :
    M.dartSign R s d • M.edgeBoundary R s (Finsupp.single (M.edgeOf d) 1) =
      Finsupp.single (M.vertexOf (M.edgeRev d)) 1 - Finsupp.single (M.vertexOf d) 1 := by
  rw [M.edgeBoundary_single, M.dartSign_def]
  set d₀ := s (M.edgeOf d)
  have he : M.edgeOf d₀ = M.edgeOf d := hs (M.edgeOf d)
  rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with hds | hds
  · simp only [hds, ite_true, one_smul]
  · have hne : d ≠ d₀ := by rw [hds]; exact M.edgeRev_ne d₀
    have hrev : M.edgeRev d = d₀ := by rw [hds, M.edgeRev_apply_apply]
    simp only [hne, ite_false, neg_smul, one_smul, neg_sub]
    rw [← hrev, M.edgeRev_apply_apply]

/-- The cellular `2`-boundary operator `∂₂ : (M.Face →₀ R) →ₗ[R] (M.Edge →₀ R)` sending each
basis face `[f]` to the signed sum `∑_{faceOf d = f} ε(d) [edgeOf d]` of oriented edges traversed
around the `facePerm`-cycle of `f`. -/
noncomputable def faceBoundary (M : RibbonGraph.{u}) (R : Type v) [CommRing R]
    (s : M.Edge → M.D) : (M.Face →₀ R) →ₗ[R] (M.Edge →₀ R) :=
  Finsupp.linearCombination R fun f ↦
    ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
      Finsupp.single (M.edgeOf d) (M.dartSign R s d)

/-- Definitional formula for `RibbonGraph.faceBoundary`. -/
theorem faceBoundary_def (M : RibbonGraph.{u}) (R : Type v) [CommRing R] (s : M.Edge → M.D) :
    M.faceBoundary R s =
      Finsupp.linearCombination R fun f ↦
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
          Finsupp.single (M.edgeOf d) (M.dartSign R s d) := (rfl)

/-- Action of `RibbonGraph.faceBoundary` on a single weighted face `Finsupp.single f r`. -/
@[simp, grind =]
theorem faceBoundary_single (M : RibbonGraph.{u}) (R : Type v) [CommRing R] (s : M.Edge → M.D)
    (f : M.Face) (r : R) :
    M.faceBoundary R s (Finsupp.single f r) =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
        Finsupp.single (M.edgeOf d) (r * M.dartSign R s d) := by
  rw [M.faceBoundary_def, Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul]

/-- **Cellular chain condition (`∂₁ ∘ ∂₂ = 0`).** Over any commutative ring `R` and for any edge
orientation section `s : M.Edge → M.D`, the composite `(M.edgeBoundary R s) ∘ₗ (M.faceBoundary R s)`
vanishes identically because `facePerm = rot⁻¹ * edgeRev` telescopes vertex differences around each
face cycle. -/
theorem edgeBoundary_comp_faceBoundary {M : RibbonGraph.{u}} {R : Type v} [CommRing R]
    {s : M.Edge → M.D} (hs : ∀ e, M.edgeOf (s e) = e) :
    (M.edgeBoundary R s).comp (M.faceBoundary R s) = 0 := by
  apply Finsupp.lhom_ext'
  intro f
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    faceBoundary_single, one_mul, map_sum]
  have hterm : ∀ d : M.D,
      M.edgeBoundary R s (Finsupp.single (M.edgeOf d) (M.dartSign R s d)) =
        Finsupp.single (M.vertexOf (M.facePerm d)) 1 - Finsupp.single (M.vertexOf d) 1 := by
    intro d
    have hsingle : Finsupp.single (M.edgeOf d) (M.dartSign R s d) =
        M.dartSign R s d • Finsupp.single (M.edgeOf d) (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hfp : M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
      exact M.vertexOf_eq_vertexOf_iff.mpr ⟨1, by simp⟩
    rw [hsingle, map_smul, dartSign_smul_edgeBoundary_single hs, hfp]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hperm : ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
      Finsupp.single (M.vertexOf (M.facePerm d)) (1 : R) =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
        Finsupp.single (M.vertexOf d) (1 : R) := by
    refine Finset.sum_bij (fun d _ ↦ M.facePerm d)
      (fun d hd ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (M.faceOf_facePerm d).trans (Finset.mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h ↦ M.facePerm.injective h)
      (fun d hd ↦ ⟨M.facePerm⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← M.faceOf_facePerm (M.facePerm⁻¹ d)]
        simpa using (Finset.mem_filter.mp hd).2⟩, by simp⟩)
      (fun _ _ ↦ rfl)
  rw [hperm, sub_self]

end CellularChainComplex

section CellularComplexPackaging

variable (M : RibbonGraph.{u})

/-- Graded cell index family of a finite ribbon graph `M`: `M.Vertex` in degree `0`, `M.Edge` in
degree `1`, `M.Face` in degree `2`, and empty in degrees `≥ 3`. -/
@[expose] def CellularCell : ℕ → Type u
  | 0 => M.Vertex
  | 1 => M.Edge
  | 2 => M.Face
  | _ + 3 => PEmpty.{u + 1}

/-- Finiteness of the `n`-cells of `M` in every degree `n : ℕ`. -/
instance instFintypeCellularCell : (n : ℕ) → Fintype (M.CellularCell n)
  | 0 => M.instFintypeVertex
  | 1 => M.instFintypeEdge
  | 2 => M.instFintypeFace
  | _ + 3 => inferInstanceAs (Fintype PEmpty.{u + 1})

variable (R : Type v) [CommRing R]

/-- Degree-`n` free `R`-module object `(M.CellularCell n →₀ R)` in `ModuleCat R`. -/
@[expose] noncomputable def cellularChainObj (n : ℕ) : ModuleCat.{max u v} R :=
  ModuleCat.of R (M.CellularCell n →₀ R)

/-- Differential family of the cellular ribbon chain complex: `edgeBoundary` from degree `1` to
`0`, `faceBoundary` from degree `2` to `1`, and `0` elsewhere. -/
@[expose] noncomputable def cellularChainDiff (s : M.Edge → M.D) :
    ∀ i j : ℕ, M.cellularChainObj R i ⟶ M.cellularChainObj R j
  | 1, 0 => ModuleCat.ofHom (M.edgeBoundary R s)
  | 2, 1 => ModuleCat.ofHom (M.faceBoundary R s)
  | _, _ => 0

/-- The **cellular ribbon chain complex** `C_•(M; R)` of a finite uncolored ribbon graph `M` with
orientation section `s : M.Edge → M.D`, packaged as a
`HomologicalComplex (ModuleCat R) (ComplexShape.down ℕ)` supported in degrees `0, 1, 2`. -/
@[expose] noncomputable def cellularChainComplex (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e) :
    HomologicalComplex (ModuleCat.{max u v} R) (ComplexShape.down ℕ) where
  X := M.cellularChainObj R
  d := M.cellularChainDiff R s
  shape i j hij := by
    change ¬ (j + 1 = i) at hij
    match i, j with
    | 1, 0 | 2, 1 => exact (hij rfl).elim
    | 0, _ | 1, _ + 1 | 2, 0 | 2, _ + 2 | _ + 3, _ => rfl
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij hjk
    match k with
    | 0 =>
      change ModuleCat.ofHom (M.faceBoundary R s) ≫ ModuleCat.ofHom (M.edgeBoundary R s) = 0
      rw [← ModuleCat.ofHom_comp, edgeBoundary_comp_faceBoundary hs, ModuleCat.ofHom_zero]
    | 1 | _ + 2 => exact Limits.zero_comp

/-- Degree-`0` cellular homology object `H_0(C_•(M; R))`. -/
noncomputable abbrev cellularH0 (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e) :
    ModuleCat.{max u v} R :=
  (M.cellularChainComplex R s hs).homology 0

/-- Degree-`1` cellular homology object `H_1(C_•(M; R))`. -/
noncomputable abbrev cellularH1 (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e) :
    ModuleCat.{max u v} R :=
  (M.cellularChainComplex R s hs).homology 1

/-- Degree-`2` cellular homology object `H_2(C_•(M; R))`. -/
noncomputable abbrev cellularH2 (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e) :
    ModuleCat.{max u v} R :=
  (M.cellularChainComplex R s hs).homology 2

/-- Every term `(M.cellularChainComplex R s hs).X (n + 3)` in degree `≥ 3` is a subsingleton. -/
instance instSubsingletonCellularChainComplexXAddThree (s : M.Edge → M.D)
    (hs : ∀ e, M.edgeOf (s e) = e) (n : ℕ) :
    Subsingleton ((M.cellularChainComplex R s hs).X (n + 3)) :=
  inferInstanceAs (Subsingleton (PEmpty.{u + 1} →₀ R))

end CellularComplexPackaging

/-! ### 3. Cellular Euler–Poincaré identity over fields -/

section CellularField

variable (M : RibbonGraph.{u}) (K : Type v) [Field K] (s : M.Edge → M.D)
  (hs : ∀ e, M.edgeOf (s e) = e)

/-- Over any field `K`, every chain group `(M.cellularChainComplex K s hs).X n` is
finite-dimensional. -/
instance instFiniteDimensionalCellularChainComplexX (n : ℕ) :
    FiniteDimensional K ((M.cellularChainComplex K s hs).X n) :=
  inferInstanceAs (FiniteDimensional K (M.CellularCell n →₀ K))

/-- Over any field `K`, every cellular homology group `(M.cellularChainComplex K s hs).homology n`
is finite-dimensional. -/
instance instFiniteDimensionalCellularChainComplexHomology (n : ℕ) :
    FiniteDimensional K ((M.cellularChainComplex K s hs).homology n) :=
  HomologicalComplex.finiteDimensional_homology_of_le (M.cellularChainComplex K s hs)
    (n := n) (fun _ _ ↦ inferInstance) le_rfl

/-- Dimension of `C_0(M; K)` equals `M.vertexCount`. -/
@[simp]
theorem finrank_cellularChainComplex_X_zero :
    Module.finrank K ((M.cellularChainComplex K s hs).X 0) = M.vertexCount := by
  change Module.finrank K (M.Vertex →₀ K) = M.vertexCount
  rw [Module.finrank_finsupp_self, M.vertexCount_def]

/-- Dimension of `C_1(M; K)` equals `M.edgeCount`. -/
@[simp]
theorem finrank_cellularChainComplex_X_one :
    Module.finrank K ((M.cellularChainComplex K s hs).X 1) = M.edgeCount := by
  change Module.finrank K (M.Edge →₀ K) = M.edgeCount
  rw [Module.finrank_finsupp_self, M.edgeCount_def]

/-- Dimension of `C_2(M; K)` equals `M.faceCount`. -/
@[simp]
theorem finrank_cellularChainComplex_X_two :
    Module.finrank K ((M.cellularChainComplex K s hs).X 2) = M.faceCount := by
  change Module.finrank K (M.Face →₀ K) = M.faceCount
  rw [Module.finrank_finsupp_self, M.faceCount_def]

/-- **Cellular Euler–Poincaré identity for ribbon graphs.** Over any field `K` and for any edge
orientation section `s : M.Edge → M.D`,
`dim_K H_0(C_•(M; K)) - dim_K H_1(C_•(M; K)) + dim_K H_2(C_•(M; K)) = M.eulerChar`. -/
theorem finrank_cellularChainComplex_homology_eulerChar :
    (Module.finrank K ((M.cellularChainComplex K s hs).homology 0) : ℤ) -
      (Module.finrank K ((M.cellularChainComplex K s hs).homology 1) : ℤ) +
      (Module.finrank K ((M.cellularChainComplex K s hs).homology 2) : ℤ) =
      M.eulerChar := by
  have hep := HomologicalComplex.alternating_sum_finrank_eq_of_subsingleton_succ
    (M.cellularChainComplex K s hs) (n := 2) (fun _ _ ↦ inferInstance)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    M.finrank_cellularChainComplex_X_zero K s hs,
    M.finrank_cellularChainComplex_X_one K s hs,
    M.finrank_cellularChainComplex_X_two K s hs] at hep
  rw [M.eulerChar_def]
  omega

end CellularField

section CellularSpecialRank

/-- Any ribbon graph with a single vertex (`M.vertexCount = 1`) has `dim_K H_0(C_•(M; K)) = 1`
because `edgeBoundary` vanishes identically on a subsingleton vertex set. -/
theorem finrank_cellularH0_of_vertexCount_eq_one {M : RibbonGraph.{u}} (K : Type v) [Field K]
    (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e) (hv : M.vertexCount = 1) :
    Module.finrank K (M.cellularH0 K s hs) = 1 := by
  let C := M.cellularChainComplex K s hs
  have h1 : (C.d 1 0).hom = 0 := by
    change M.edgeBoundary K s = 0
    apply Finsupp.lhom_ext'
    intro e
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      edgeBoundary_single]
    have hsub : Subsingleton M.Vertex :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← M.vertexCount_def, hv])
    rw [Subsingleton.elim (M.vertexOf (M.edgeRev (s e))) (M.vertexOf (s e)), sub_self]
  have hrk := ChainComplex.finrank_X_zero C
  rw [M.finrank_cellularChainComplex_X_zero K s hs, hv, h1, LinearMap.range_zero,
    finrank_bot, add_zero] at hrk
  exact hrk.symm

/-- Over a field `K` of characteristic zero, any ribbon graph with a single face
(`M.faceCount = 1`) has `dim_K H_2(C_•(M; K)) = 1` because every edge appears twice with opposite
signs in the unique boundary cycle. -/
theorem finrank_cellularH2_of_faceCount_eq_one {M : RibbonGraph.{u}} (K : Type v) [Field K]
    [CharZero K] (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e) (hf : M.faceCount = 1) :
    Module.finrank K (M.cellularH2 K s hs) = 1 := by
  let C := M.cellularChainComplex K s hs
  have h2 : (C.d 2 1).hom = 0 := by
    change M.faceBoundary K s = 0
    apply Finsupp.lhom_ext'
    intro f
    apply LinearMap.ext_ring
    have hsub : Subsingleton M.Face :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← M.faceCount_def, hf])
    have hfilt : Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f) = Finset.univ :=
      Finset.filter_eq_self.mpr fun _ _ ↦ Subsingleton.elim _ _
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      faceBoundary_single, one_mul, hfilt]
    have hsum2 : (2 : K) • ∑ d : M.D, Finsupp.single (M.edgeOf d) (M.dartSign K s d) = 0 := by
      have hrev : ∑ d : M.D, Finsupp.single (M.edgeOf d) (M.dartSign K s d) =
          ∑ d : M.D, Finsupp.single (M.edgeOf (M.edgeRev d)) (M.dartSign K s (M.edgeRev d)) :=
        (Equiv.sum_comp M.edgeRev _).symm
      have hneg :
          ∑ d : M.D, Finsupp.single (M.edgeOf (M.edgeRev d)) (M.dartSign K s (M.edgeRev d)) =
            - ∑ d : M.D, Finsupp.single (M.edgeOf d) (M.dartSign K s d) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [M.edgeOf_edgeRev, dartSign_edgeRev hs d, Finsupp.single_neg]
      rw [two_smul, ← add_eq_zero_iff_eq_neg.mpr (hrev.trans hneg)]
    exact (smul_eq_zero.mp hsum2).resolve_left two_ne_zero
  have hrk := ChainComplex.finrank_X_succ C 1
  have h3 : (C.d 3 2).hom = 0 := rfl
  have hX2 : Module.finrank K (C.X (1 + 1)) = 1 := by
    rw [M.finrank_cellularChainComplex_X_two K s hs, hf]
  have hr2 : Module.finrank K (LinearMap.range (C.d (1 + 1) 1).hom) = 0 := by
    change Module.finrank K (LinearMap.range (C.d 2 1).hom) = 0
    rw [h2, LinearMap.range_zero, finrank_bot]
  have hr3 : Module.finrank K (LinearMap.range (C.d (1 + 2) (1 + 1)).hom) = 0 := by
    change Module.finrank K (LinearMap.range (C.d 3 2).hom) = 0
    rw [h3, LinearMap.range_zero, finrank_bot]
  rw [hX2, hr2, hr3, add_zero, add_zero] at hrk
  exact hrk.symm

end CellularSpecialRank

/-! ### 4. Concrete cellular homology witnesses on `Fin 4` -/

section ConcreteWitnesses

/-- In `planarBouquet`, the cellular `2`-boundary `faceBoundary R s` is surjective over every
commutative ring `R` because the two monogonal faces `{1}` and `{3}` hit the two basis edges up to
units `±1`. -/
theorem surjective_faceBoundary_planarBouquet (R : Type v) [CommRing R]
    (s : planarBouquet.Edge → planarBouquet.D) :
    Function.Surjective (planarBouquet.faceBoundary R s) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  rw [← z.sum_single]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  obtain ⟨d, rfl⟩ := planarBouquet.edgeOf_surjective e
  have hd_all : ∀ x : planarBouquet.D,
      planarBouquet.edgeOf x = planarBouquet.edgeOf (1 : Fin 4) ∨
        planarBouquet.edgeOf x = planarBouquet.edgeOf (3 : Fin 4) := by decide
  have hsingle_mem : ∀ d₀ : planarBouquet.D,
      (Finset.univ.filter (fun x : planarBouquet.D ↦
        planarBouquet.faceOf x = planarBouquet.faceOf d₀)) = {d₀} →
      Finsupp.single (planarBouquet.edgeOf d₀) (z (planarBouquet.edgeOf d₀)) ∈
        LinearMap.range (planarBouquet.faceBoundary R s) := fun d₀ hfilt ↦
    ⟨Finsupp.single (planarBouquet.faceOf d₀)
      (z (planarBouquet.edgeOf d₀) * planarBouquet.dartSign R s d₀), by
      rw [faceBoundary_single, hfilt, Finset.sum_singleton, mul_assoc, dartSign_mul_self, mul_one]⟩
  rcases hd_all d with h1 | h3
  · rw [h1]; exact hsingle_mem (1 : Fin 4) (by decide)
  · rw [h3]; exact hsingle_mem (3 : Fin 4) (by decide)

/-- Over any field `K`, `planarBouquet` (`S²`) has cellular Betti numbers
`b₀ = 1, b₁ = 0, b₂ = 1`. -/
theorem finrank_cellularHomology_planarBouquet (K : Type v) [Field K]
    (s : planarBouquet.Edge → planarBouquet.D) (hs : ∀ e, planarBouquet.edgeOf (s e) = e) :
    Module.finrank K (planarBouquet.cellularH0 K s hs) = 1 ∧
      Module.finrank K (planarBouquet.cellularH1 K s hs) = 0 ∧
      Module.finrank K (planarBouquet.cellularH2 K s hs) = 1 := by
  let C := planarBouquet.cellularChainComplex K s hs
  have hb0 : Module.finrank K (planarBouquet.cellularH0 K s hs) = 1 :=
    finrank_cellularH0_of_vertexCount_eq_one K s hs vertexCount_planarBouquet
  have hsurj : LinearMap.range (C.d 2 1).hom = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_faceBoundary_planarBouquet K s)
  have hrange2 : Module.finrank K (LinearMap.range (C.d 2 1).hom) = 2 := by
    rw [hsurj, finrank_top, planarBouquet.finrank_cellularChainComplex_X_one K s hs,
      edgeCount_planarBouquet]
  have hrk2 := ChainComplex.finrank_X_succ C 1
  have h3 : (C.d 3 2).hom = 0 := rfl
  have hX2 : Module.finrank K (C.X (1 + 1)) = 3 := by
    rw [planarBouquet.finrank_cellularChainComplex_X_two K s hs, faceCount_planarBouquet]
  have hr2 : Module.finrank K (LinearMap.range (C.d (1 + 1) 1).hom) = 2 := hrange2
  have hr3 : Module.finrank K (LinearMap.range (C.d (1 + 2) (1 + 1)).hom) = 0 := by
    change Module.finrank K (LinearMap.range (C.d 3 2).hom) = 0
    rw [h3, LinearMap.range_zero, finrank_bot]
  rw [hX2, hr2, hr3, add_zero] at hrk2
  have hb2 : Module.finrank K (planarBouquet.cellularH2 K s hs) = 1 := by
    change Module.finrank K (C.homology (1 + 1)) = 1; omega
  have hep := planarBouquet.finrank_cellularChainComplex_homology_eulerChar K s hs
  rw [eulerChar_planarBouquet] at hep
  change (Module.finrank K (planarBouquet.cellularH0 K s hs) : ℤ) -
      (Module.finrank K (planarBouquet.cellularH1 K s hs) : ℤ) +
      (Module.finrank K (planarBouquet.cellularH2 K s hs) : ℤ) = 2 at hep
  rw [hb0, hb2] at hep
  exact ⟨hb0, by omega, hb2⟩

/-- Over any field `K` of characteristic zero, `torusBouquet` (`T²`) has cellular Betti numbers
`b₀ = 1, b₁ = 2, b₂ = 1`. -/
theorem finrank_cellularHomology_torusBouquet (K : Type v) [Field K] [CharZero K]
    (s : torusBouquet.Edge → torusBouquet.D) (hs : ∀ e, torusBouquet.edgeOf (s e) = e) :
    Module.finrank K (torusBouquet.cellularH0 K s hs) = 1 ∧
      Module.finrank K (torusBouquet.cellularH1 K s hs) = 2 ∧
      Module.finrank K (torusBouquet.cellularH2 K s hs) = 1 := by
  have hb0 : Module.finrank K (torusBouquet.cellularH0 K s hs) = 1 :=
    finrank_cellularH0_of_vertexCount_eq_one K s hs vertexCount_torusBouquet
  have hb2 : Module.finrank K (torusBouquet.cellularH2 K s hs) = 1 :=
    finrank_cellularH2_of_faceCount_eq_one K s hs faceCount_torusBouquet
  have hep := torusBouquet.finrank_cellularChainComplex_homology_eulerChar K s hs
  rw [eulerChar_torusBouquet] at hep
  change (Module.finrank K (torusBouquet.cellularH0 K s hs) : ℤ) -
      (Module.finrank K (torusBouquet.cellularH1 K s hs) : ℤ) +
      (Module.finrank K (torusBouquet.cellularH2 K s hs) : ℤ) = 0 at hep
  rw [hb0, hb2] at hep
  exact ⟨hb0, by omega, hb2⟩

/-- Nontrivial rational cellular homology witness separating `planarBouquet` (`dim_ℚ H₁ = 0`,
`χ = 2`) from `torusBouquet` (`dim_ℚ H₁ = 2`, `χ = 0`) on `[Nontrivial M.D]` four-dart ribbon
graphs. -/
theorem exists_nontrivial_cellularH1_zero_and_pos :
    (∃ (M : RibbonGraph.{0}) (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e),
      Nontrivial M.D ∧ M.IsConnected ∧ Module.finrank ℚ (M.cellularH1 ℚ s hs) = 0) ∧
    (∃ (M : RibbonGraph.{0}) (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e),
      Nontrivial M.D ∧ M.IsConnected ∧ Module.finrank ℚ (M.cellularH1 ℚ s hs) = 2) := by
  obtain ⟨s₁, hs₁⟩ := planarBouquet.exists_edgeSection
  obtain ⟨s₂, hs₂⟩ := torusBouquet.exists_edgeSection
  refine ⟨⟨planarBouquet, s₁, hs₁,
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_planarBouquet]; decide),
      isConnected_planarBouquet,
      (finrank_cellularHomology_planarBouquet ℚ s₁ hs₁).2.1⟩,
    ⟨torusBouquet, s₂, hs₂,
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_torusBouquet]; decide),
      isConnected_torusBouquet,
      (finrank_cellularHomology_torusBouquet ℚ s₂ hs₂).2.1⟩⟩

end ConcreteWitnesses

end PaperLib.RibbonGraph
