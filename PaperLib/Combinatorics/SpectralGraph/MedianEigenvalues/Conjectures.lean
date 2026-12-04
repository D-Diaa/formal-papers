module

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MedianEigenvalues.Basic

import PaperLib.Combinatorics.SpectralGraph.MedianEigenvalues.MomentsIntegrality

/-!
# Open Conjectures on Median Eigenvalues and Sharpness Below Degree Two

This module formulates canonical `Prop` statements under standard Lean axioms for the central open
conjectures on median eigenvalues of bounded-degree and bounded-average-degree finite simple graphs,
establishes their `Fin (n + 1)` and universe-polymorphic characterizations and conditional
implications, characterizes vertex-disjoint unions of projective-plane incidence graphs of order `3`
(`PG(2, 3)`), and constructs the infinite family `PaperLib.SimpleGraph.triangleEdgeUnionGraph a b`
($a K_3 \sqcup b K_2$) refuting the `√(d - 1)` median-eigenvalue bound across the entire average-
degree interval `d ∈ [1, 2)`.

## Main declarations

- **Order-`3` projective-plane incidence unions**:
  `PaperLib.SimpleGraph.IsProjectivePlaneOrderThreeIncidenceUnion`,
  `PaperLib.SimpleGraph.isProjectivePlaneOrderThreeIncidenceUnion_def`,
  `PaperLib.SimpleGraph.isProjectivePlaneOrderThreeIncidenceUnion_iff_order`,
  `PaperLib.SimpleGraph.Iso.isProjectivePlaneOrderThreeIncidenceUnion_iff`,
  `PaperLib.SimpleGraph.IsProjectivePlaneOrderThreeIncidenceUnion.card_supp_eq_twenty_six`,
  `PaperLib.SimpleGraph.IsProjectivePlaneOrderThreeIncidenceUnion.twenty_six_dvd_card`,
  `PaperLib.SimpleGraph.not_isProjectivePlaneOrderThreeIncidenceUnion_top_fin_four`.
- **Canonical open conjectures on median eigenvalues**:
  `PaperLib.SimpleGraph.MoharMedianEigenvalueConjecture`,
  `PaperLib.SimpleGraph.moharMedianEigenvalueConjecture_def`,
  `PaperLib.SimpleGraph.moharMedianEigenvalueConjecture_iff_fin`,
  `PaperLib.SimpleGraph.moharMedianEigenvalueConjecture_iff`,
  `PaperLib.SimpleGraph.SubquarticLowerMedianConjecture`,
  `PaperLib.SimpleGraph.subquarticLowerMedianConjecture_def`,
  `PaperLib.SimpleGraph.subquarticLowerMedianConjecture_iff_fin`,
  `PaperLib.SimpleGraph.subquarticLowerMedianConjecture_iff`,
  `PaperLib.SimpleGraph.subquarticLowerMedianConjecture_iff_lowerMedianEigenvalue`,
  `PaperLib.SimpleGraph.SubquarticStrengthenedMedianConjecture`,
  `PaperLib.SimpleGraph.subquarticStrengthenedMedianConjecture_def`,
  `PaperLib.SimpleGraph.subquarticStrengthenedMedianConjecture_iff_fin`,
  `PaperLib.SimpleGraph.subquarticStrengthenedMedianConjecture_iff`,
  `PaperLib.SimpleGraph.AverageDegreeMedianEigenvalueConjecture`,
  `PaperLib.SimpleGraph.averageDegreeMedianEigenvalueConjecture_def`,
  `PaperLib.SimpleGraph.averageDegreeMedianEigenvalueConjecture_iff_fin`,
  `PaperLib.SimpleGraph.averageDegreeMedianEigenvalueConjecture_iff`,
  `PaperLib.SimpleGraph.MoharMedianEigenvalueConjecture.subquarticLowerMedianConjecture`,
  `PaperLib.SimpleGraph.AverageDegreeMedianEigenvalueConjecture.moharMedianEigenvalueConjecture`,
  `PaperLib.SimpleGraph.AverageDegreeMedianEigenvalueConjecture.subquarticLowerMedianConjecture`,
  `PaperLib.SimpleGraph.not_moharMedianEigenvalueConjecture_one`.
- **Disjoint triangle-edge unions $a K_3 \sqcup b K_2$ and counterexamples on $d \in [1, 2)$**:
  `PaperLib.SimpleGraph.triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.triangleEdgeUnionGraph_def`,
  `PaperLib.SimpleGraph.instDecidableRelTriangleEdgeUnionGraphAdj`,
  `PaperLib.SimpleGraph.card_verts_triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.averageDegree_triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.charpoly_adjMatrix_triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.spectrumMultiset_triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_triangleEdgeUnionGraph_zero_left`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_triangleEdgeUnionGraph_zero_left`,
  `PaperLib.SimpleGraph.abs_upperMedianEigenvalue_triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.abs_lowerMedianEigenvalue_triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.sqrt_averageDegree_sub_one_lt_abs_medianEigenvalues_triangleEdgeUnionGraph`,
  `PaperLib.SimpleGraph.exists_fin_one_lt_averageDegree_le_and_medianEigenvalues_eq_neg_one`,
  `PaperLib.SimpleGraph.exists_fin_averageDegree_le_and_sqrt_sub_one_lt_abs_medianEigenvalues`.

## References

- B. Mohar, "Median eigenvalues and the HOMO–LUMO index of graphs," *J. Combin. Theory Ser. B*
  112 (2015), 78–92, `doi:10.1016/j.jctb.2014.12.001`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
- H. Acharya, Z. Jiang, and S. Zhang, "Bounds on median eigenvalues of graphs of bounded degree"
  (2026).
-/

public section

open scoped Finset Polynomial
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Private Isomorphism and Component Helpers -/

section PrivateHelpers

private def induceConnectedComponentIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    G.induce c.supp ≃g H.induce (e.connectedComponentEquiv c).supp where
  toEquiv := c.isoEquivSupp e
  map_rel_iff' := e.map_rel_iff

end PrivateHelpers

/-! ### 2. Disjoint Unions of Order-`3` Projective-Plane Incidence Graphs -/

section ProjectivePlaneOrderThreeUnion

/-- A graph `G` is a **vertex-disjoint union of incidence graphs of projective planes of order `3`**
if every connected component `G.induce c.supp` is isomorphic to `Configuration.leviGraph P L` for
some `4`-symmetric (`order = 3`) finite projective plane `(P, L)`. -/
@[expose] def IsProjectivePlaneOrderThreeIncidenceUnion {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent,
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
      (_ : Configuration.ProjectivePlane P L),
      Configuration.IsSymmetricConfig P L 4 ∧
        Nonempty (G.induce c.supp ≃g Configuration.leviGraph P L)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsProjectivePlaneOrderThreeIncidenceUnion`. -/
theorem isProjectivePlaneOrderThreeIncidenceUnion_def {V : Type*} (G : SimpleGraph V) :
    IsProjectivePlaneOrderThreeIncidenceUnion G =
      ∀ c : G.ConnectedComponent,
        ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
          (_ : Configuration.ProjectivePlane P L),
          Configuration.IsSymmetricConfig P L 4 ∧
            Nonempty (G.induce c.supp ≃g Configuration.leviGraph P L) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsProjectivePlaneOrderThreeIncidenceUnion` in terms of
`Configuration.ProjectivePlane.order P L = 3`. -/
theorem isProjectivePlaneOrderThreeIncidenceUnion_iff_order {V : Type*} (G : SimpleGraph V) :
    IsProjectivePlaneOrderThreeIncidenceUnion G ↔
      ∀ c : G.ConnectedComponent,
        ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
          (_ : Configuration.ProjectivePlane P L),
          Configuration.ProjectivePlane.order P L = 3 ∧
            Nonempty (G.induce c.supp ≃g Configuration.leviGraph P L) := by
  refine forall_congr' fun c ↦ exists_congr fun P ↦ exists_congr fun L ↦
    exists_congr fun hFP ↦ exists_congr fun hFL ↦ exists_congr fun hMem ↦
      exists_congr fun hPP ↦ and_congr_left fun _ ↦ ?_
  let _ : Fintype P := hFP
  let _ : Fintype L := hFL
  let _ : Membership P L := hMem
  let _ : Configuration.ProjectivePlane P L := hPP
  constructor
  · intro hSym
    let _ : Configuration.IsSymmetricConfig P L 4 := hSym
    obtain ⟨p, -⟩ := Configuration.ProjectivePlane.exists_config (P := P) (L := L)
    have h1 : Configuration.lineCount L p = 4 :=
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := 4) p
    have h2 : Configuration.lineCount L p = Configuration.ProjectivePlane.order P L + 1 :=
      Configuration.ProjectivePlane.lineCount_eq L p
    omega
  · intro hord
    have hsym := Configuration.ProjectivePlane.instIsSymmetricConfig (P := P) (L := L)
    rwa [hord] at hsym

private lemma isProjectivePlaneOrderThreeIncidenceUnion_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (hG : IsProjectivePlaneOrderThreeIncidenceUnion G) :
    IsProjectivePlaneOrderThreeIncidenceUnion H := fun c₂ ↦ by
  let c₁ := φ.connectedComponentEquiv.symm c₂
  obtain ⟨P, L, hFP, hFL, hMem, hPP, hSym, ⟨isoL⟩⟩ := hG c₁
  let _ : Membership P L := hMem
  have hc : φ.connectedComponentEquiv c₁ = c₂ := φ.connectedComponentEquiv.apply_symm_apply c₂
  have hiso_ind : H.induce c₂.supp ≃g G.induce c₁.supp := by
    rw [← hc]
    exact (induceConnectedComponentIso φ c₁).symm
  exact ⟨P, L, hFP, hFL, hMem, hPP, hSym, ⟨hiso_ind.trans isoL⟩⟩

/-- `PaperLib.SimpleGraph.IsProjectivePlaneOrderThreeIncidenceUnion` is invariant under graph
isomorphism. -/
theorem Iso.isProjectivePlaneOrderThreeIncidenceUnion_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsProjectivePlaneOrderThreeIncidenceUnion G ↔ IsProjectivePlaneOrderThreeIncidenceUnion H :=
  ⟨isProjectivePlaneOrderThreeIncidenceUnion_of_iso e,
    isProjectivePlaneOrderThreeIncidenceUnion_of_iso e.symm⟩

/-- Every connected component of a graph satisfying `IsProjectivePlaneOrderThreeIncidenceUnion` has
exactly `26` vertices (`2 * (3^2 + 3 + 1) = 26`). -/
theorem IsProjectivePlaneOrderThreeIncidenceUnion.card_supp_eq_twenty_six {V : Type*}
    {G : SimpleGraph V} (hG : IsProjectivePlaneOrderThreeIncidenceUnion G)
    (c : G.ConnectedComponent) [Fintype c.supp] :
    Fintype.card c.supp = 26 := by
  obtain ⟨P, L, hFP, hFL, hMem, hPP, hord, ⟨isoL⟩⟩ :=
    ((isProjectivePlaneOrderThreeIncidenceUnion_iff_order G).mp hG) c
  let _ : Fintype P := hFP
  let _ : Fintype L := hFL
  let _ : Membership P L := hMem
  let _ : Configuration.ProjectivePlane P L := hPP
  have hcard_eq : Fintype.card c.supp = Fintype.card (P ⊕ L) :=
    Fintype.card_congr isoL.toEquiv
  have hmoore := Configuration.ProjectivePlane.fintypeCard_leviGraph_eq_mooreBound (P := P) (L := L)
  rw [hcard_eq, hmoore, hord]
  norm_num

/-- If `G` is a finite graph satisfying `IsProjectivePlaneOrderThreeIncidenceUnion`, then `26`
divides `Fintype.card V`. -/
theorem IsProjectivePlaneOrderThreeIncidenceUnion.twenty_six_dvd_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsProjectivePlaneOrderThreeIncidenceUnion G) :
    26 ∣ Fintype.card V := by
  classical
  have hcard : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c := by
    rw [Fintype.card_congr G.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
  rw [hcard]
  refine ⟨Fintype.card G.ConnectedComponent, ?_⟩
  have hconst : ∀ c : G.ConnectedComponent, Fintype.card c = 26 := fun c ↦ by
    have heq : Fintype.card c = Fintype.card c.supp := Fintype.card_congr (Equiv.refl _)
    rw [heq]
    exact hG.card_supp_eq_twenty_six c
  simp [hconst, mul_comm]

/-- Concrete negative benchmark: `K₄` (`⊤ : SimpleGraph (Fin 4)`) has maximum degree `3 ≤ 4` and is
not a disjoint union of incidence graphs of projective planes of order `3`. -/
theorem not_isProjectivePlaneOrderThreeIncidenceUnion_top_fin_four :
    ¬ IsProjectivePlaneOrderThreeIncidenceUnion (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  have hdvd := h.twenty_six_dvd_card
  rw [Fintype.card_fin] at hdvd
  omega

end ProjectivePlaneOrderThreeUnion

/-! ### 3. Canonical Open Conjectures on Median Eigenvalues -/

section OpenConjectures

private lemma exists_fin_iso_of_nonempty.{u} (V : Type u) [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin (n + 1))), Nonempty (H ≃g G) := by
  cases nonempty_fintype V
  let n : ℕ := Fintype.card V - 1
  have hn : Fintype.card V = n + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e : V ≃ Fin (n + 1) := (Fintype.equivFin V).trans (finCongr hn)
  exact ⟨n, G.comap e.symm, ⟨_root_.SimpleGraph.Iso.comap e.symm G⟩⟩

/-- **Mohar's median eigenvalue conjecture** (Mohar, 2015, conjectured for all integers `3 ≤ d`):
every nonempty finite simple graph `G` of maximum degree `G.maxDegree ≤ d` has both median
eigenvalues in `[-√(d - 1), √(d - 1)]`. -/
@[expose] def MoharMedianEigenvalueConjecture (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d →
      |upperMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1) ∧
        |lowerMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1)

/-- Definitional expansion of `PaperLib.SimpleGraph.MoharMedianEigenvalueConjecture`. -/
theorem moharMedianEigenvalueConjecture_def (d : ℕ) :
    MoharMedianEigenvalueConjecture d =
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        G.maxDegree ≤ d →
          |upperMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1) ∧
            |lowerMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1) :=
  rfl

/-- Universe-polymorphic equivalence for `PaperLib.SimpleGraph.MoharMedianEigenvalueConjecture` via
reduction to `Fin (n + 1)`. -/
theorem moharMedianEigenvalueConjecture_iff.{u} (d : ℕ) :
    MoharMedianEigenvalueConjecture d ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        G.maxDegree ≤ d →
          |upperMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1) ∧
            |lowerMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1) := by
  constructor
  · intro h V _ _ _ G _ hd
    classical
    obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
    have hH_deg : H.maxDegree ≤ d := iso.maxDegree_eq.trans_le hd
    have hH := h (Fin (n + 1)) H hH_deg
    rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hH
  · intro h V _ _ _ G _ hd
    classical
    obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
    let U : Type u := ULift.{u} (Fin (n + 1))
    let H' : SimpleGraph U := H.comap Equiv.ulift.{u}
    let isoU : H' ≃g H := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} H
    let isoTot : H' ≃g G := isoU.trans iso
    have hdeg : H'.maxDegree ≤ d := isoTot.maxDegree_eq.trans_le hd
    have hU := h U H' hdeg
    rwa [Iso.upperMedianEigenvalue_eq isoTot, Iso.lowerMedianEigenvalue_eq isoTot] at hU

/-- `Fin (n + 1)` characterization of `PaperLib.SimpleGraph.MoharMedianEigenvalueConjecture`. -/
theorem moharMedianEigenvalueConjecture_iff_fin (d : ℕ) :
    MoharMedianEigenvalueConjecture d ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
        G.maxDegree ≤ d →
          |upperMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1) ∧
            |lowerMedianEigenvalue G| ≤ Real.sqrt ((d : ℝ) - 1) := by
  refine ⟨fun h n G _ hd ↦ h (Fin (n + 1)) G hd, fun h V _ _ _ G _ hd ↦ ?_⟩
  classical
  obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
  have hH := h n H (iso.maxDegree_eq.trans_le hd)
  rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hH

/-- Sharpness of `3 ≤ d` in Mohar's conjecture at `d = 1`: `MoharMedianEigenvalueConjecture 1` is
false, witnessed by `K₂` (`⊤ : SimpleGraph (Fin 2)`). -/
theorem not_moharMedianEigenvalueConjecture_one : ¬ MoharMedianEigenvalueConjecture 1 := by
  intro h
  have hdeg : (⊤ : SimpleGraph (Fin 2)).maxDegree ≤ 1 := by decide
  have hbound := (h (Fin 2) (⊤ : SimpleGraph (Fin 2)) hdeg).1
  rw [upperMedianEigenvalue_top_fin_two] at hbound
  norm_num at hbound

/-- **Subquartic lower median-eigenvalue conjecture** (Mohar, 2015; Acharya–Jiang–Zhang, 2026):
every nonempty finite simple graph `G` with `G.maxDegree ≤ 4` satisfies
`-√3 ≤ lowerMedianEigenvalue G` and `-√3 ≤ upperMedianEigenvalue G`. -/
@[expose] def SubquarticLowerMedianConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 4 →
      -Real.sqrt 3 ≤ lowerMedianEigenvalue G ∧ -Real.sqrt 3 ≤ upperMedianEigenvalue G

/-- Definitional expansion of `PaperLib.SimpleGraph.SubquarticLowerMedianConjecture`. -/
theorem subquarticLowerMedianConjecture_def :
    SubquarticLowerMedianConjecture =
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        G.maxDegree ≤ 4 →
          -Real.sqrt 3 ≤ lowerMedianEigenvalue G ∧ -Real.sqrt 3 ≤ upperMedianEigenvalue G :=
  rfl

/-- `Fin (n + 1)` characterization of `PaperLib.SimpleGraph.SubquarticLowerMedianConjecture`. -/
theorem subquarticLowerMedianConjecture_iff_fin :
    SubquarticLowerMedianConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
        G.maxDegree ≤ 4 →
          -Real.sqrt 3 ≤ lowerMedianEigenvalue G ∧ -Real.sqrt 3 ≤ upperMedianEigenvalue G := by
  refine ⟨fun h n G _ hd ↦ h (Fin (n + 1)) G hd, fun h V _ _ _ G _ hd ↦ ?_⟩
  classical
  obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
  have hH := h n H (iso.maxDegree_eq.trans_le hd)
  rwa [Iso.lowerMedianEigenvalue_eq iso, Iso.upperMedianEigenvalue_eq iso] at hH

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.SubquarticLowerMedianConjecture`. -/
theorem subquarticLowerMedianConjecture_iff.{u} :
    SubquarticLowerMedianConjecture ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        G.maxDegree ≤ 4 →
          -Real.sqrt 3 ≤ lowerMedianEigenvalue G ∧ -Real.sqrt 3 ≤ upperMedianEigenvalue G := by
  rw [subquarticLowerMedianConjecture_iff_fin]
  refine ⟨fun h V _ _ _ G _ hd ↦ ?_, fun h n G _ hd ↦ ?_⟩
  · classical
    obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
    have hH := h n H (iso.maxDegree_eq.trans_le hd)
    rwa [Iso.lowerMedianEigenvalue_eq iso, Iso.upperMedianEigenvalue_eq iso] at hH
  · classical
    let U : Type u := ULift.{u} (Fin (n + 1))
    let G' : SimpleGraph U := G.comap Equiv.ulift.{u}
    let iso : G' ≃g G := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} G
    have hU := h U G' (iso.maxDegree_eq.trans_le hd)
    rwa [Iso.lowerMedianEigenvalue_eq iso, Iso.upperMedianEigenvalue_eq iso] at hU

/-- Because `lowerMedianEigenvalue G ≤ upperMedianEigenvalue G` unconditionally,
`SubquarticLowerMedianConjecture` is equivalent to bounding `lowerMedianEigenvalue G` below by
`-√3`. -/
theorem subquarticLowerMedianConjecture_iff_lowerMedianEigenvalue :
    SubquarticLowerMedianConjecture ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        G.maxDegree ≤ 4 → -Real.sqrt 3 ≤ lowerMedianEigenvalue G :=
  ⟨fun h V _ _ _ G _ hd ↦ (h V G hd).1, fun h V _ _ _ G _ hd ↦
    ⟨h V G hd, (h V G hd).trans (lowerMedianEigenvalue_le_upperMedianEigenvalue G)⟩⟩

/-- `MoharMedianEigenvalueConjecture 4` implies `SubquarticLowerMedianConjecture`. -/
theorem MoharMedianEigenvalueConjecture.subquarticLowerMedianConjecture
    (h : MoharMedianEigenvalueConjecture 4) :
    SubquarticLowerMedianConjecture := by
  intro V _ _ _ G _ hd
  have h4 := h V G hd
  have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  rw [h3] at h4
  exact ⟨(abs_le.mp h4.2).1, (abs_le.mp h4.1).1⟩

/-- **Strengthened subquartic `√2` median-eigenvalue conjecture** (Acharya–Jiang–Zhang, 2026):
every nonempty finite simple graph `G` with `G.maxDegree ≤ 4` that is not a vertex-disjoint union
of incidence graphs of projective planes of order `3` has both median eigenvalues in `[-√2, √2]`. -/
@[expose] def SubquarticStrengthenedMedianConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 4 →
      ¬ IsProjectivePlaneOrderThreeIncidenceUnion G →
        |upperMedianEigenvalue G| ≤ Real.sqrt 2 ∧
          |lowerMedianEigenvalue G| ≤ Real.sqrt 2

/-- Definitional expansion of `PaperLib.SimpleGraph.SubquarticStrengthenedMedianConjecture`. -/
theorem subquarticStrengthenedMedianConjecture_def :
    SubquarticStrengthenedMedianConjecture =
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        G.maxDegree ≤ 4 →
          ¬ IsProjectivePlaneOrderThreeIncidenceUnion G →
            |upperMedianEigenvalue G| ≤ Real.sqrt 2 ∧
              |lowerMedianEigenvalue G| ≤ Real.sqrt 2 :=
  rfl

/-- `Fin (n + 1)` characterization of
`PaperLib.SimpleGraph.SubquarticStrengthenedMedianConjecture`. -/
theorem subquarticStrengthenedMedianConjecture_iff_fin :
    SubquarticStrengthenedMedianConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
        G.maxDegree ≤ 4 →
          ¬ IsProjectivePlaneOrderThreeIncidenceUnion G →
            |upperMedianEigenvalue G| ≤ Real.sqrt 2 ∧
              |lowerMedianEigenvalue G| ≤ Real.sqrt 2 := by
  refine ⟨fun h n G _ hd hnot ↦ h (Fin (n + 1)) G hd hnot, fun h V _ _ _ G _ hd hnot ↦ ?_⟩
  classical
  obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
  have hH_not : ¬ IsProjectivePlaneOrderThreeIncidenceUnion H :=
    mt (Iso.isProjectivePlaneOrderThreeIncidenceUnion_iff iso).mp hnot
  have hH := h n H (iso.maxDegree_eq.trans_le hd) hH_not
  rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hH

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.SubquarticStrengthenedMedianConjecture`. -/
theorem subquarticStrengthenedMedianConjecture_iff.{u} :
    SubquarticStrengthenedMedianConjecture ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        G.maxDegree ≤ 4 →
          ¬ IsProjectivePlaneOrderThreeIncidenceUnion G →
            |upperMedianEigenvalue G| ≤ Real.sqrt 2 ∧
              |lowerMedianEigenvalue G| ≤ Real.sqrt 2 := by
  rw [subquarticStrengthenedMedianConjecture_iff_fin]
  refine ⟨fun h V _ _ _ G _ hd hnot ↦ ?_, fun h n G _ hd hnot ↦ ?_⟩
  · classical
    obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
    have hH := h n H (iso.maxDegree_eq.trans_le hd)
      (mt (Iso.isProjectivePlaneOrderThreeIncidenceUnion_iff iso).mp hnot)
    rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hH
  · classical
    let U : Type u := ULift.{u} (Fin (n + 1))
    let G' : SimpleGraph U := G.comap Equiv.ulift.{u}
    let iso : G' ≃g G := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} G
    have hU := h U G' (iso.maxDegree_eq.trans_le hd)
      (mt (Iso.isProjectivePlaneOrderThreeIncidenceUnion_iff iso).mp hnot)
    rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hU

/-- **Average-degree median eigenvalue conjecture** (Acharya–Jiang–Zhang, 2026): for every real
number `2 ≤ d` and every nonempty finite simple graph `G` with `G.averageDegree ≤ d`, both median
eigenvalues satisfy `|λ| ≤ √(d - 1)`. -/
@[expose] def AverageDegreeMedianEigenvalueConjecture : Prop :=
  ∀ ⦃d : ℝ⦄, 2 ≤ d →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.averageDegree ≤ d →
        |upperMedianEigenvalue G| ≤ Real.sqrt (d - 1) ∧
          |lowerMedianEigenvalue G| ≤ Real.sqrt (d - 1)

/-- Definitional expansion of `PaperLib.SimpleGraph.AverageDegreeMedianEigenvalueConjecture`. -/
theorem averageDegreeMedianEigenvalueConjecture_def :
    AverageDegreeMedianEigenvalueConjecture =
      ∀ ⦃d : ℝ⦄, 2 ≤ d →
        ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
          [DecidableRel G.Adj],
          G.averageDegree ≤ d →
            |upperMedianEigenvalue G| ≤ Real.sqrt (d - 1) ∧
              |lowerMedianEigenvalue G| ≤ Real.sqrt (d - 1) :=
  rfl

/-- `Fin (n + 1)` characterization of
`PaperLib.SimpleGraph.AverageDegreeMedianEigenvalueConjecture`. -/
theorem averageDegreeMedianEigenvalueConjecture_iff_fin :
    AverageDegreeMedianEigenvalueConjecture ↔
      ∀ ⦃d : ℝ⦄, 2 ≤ d →
        ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
          G.averageDegree ≤ d →
            |upperMedianEigenvalue G| ≤ Real.sqrt (d - 1) ∧
              |lowerMedianEigenvalue G| ≤ Real.sqrt (d - 1) := by
  refine ⟨fun h d hd2 n G _ havg ↦ h hd2 (Fin (n + 1)) G havg,
    fun h d hd2 V _ _ _ G _ havg ↦ ?_⟩
  classical
  obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
  have hH := h hd2 n H (iso.averageDegree_eq.trans_le havg)
  rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hH

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.AverageDegreeMedianEigenvalueConjecture`. -/
theorem averageDegreeMedianEigenvalueConjecture_iff.{u} :
    AverageDegreeMedianEigenvalueConjecture ↔
      ∀ ⦃d : ℝ⦄, 2 ≤ d →
        ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
          [DecidableRel G.Adj],
          G.averageDegree ≤ d →
            |upperMedianEigenvalue G| ≤ Real.sqrt (d - 1) ∧
              |lowerMedianEigenvalue G| ≤ Real.sqrt (d - 1) := by
  rw [averageDegreeMedianEigenvalueConjecture_iff_fin]
  refine ⟨fun h d hd2 V _ _ _ G _ havg ↦ ?_, fun h d hd2 n G _ havg ↦ ?_⟩
  · classical
    obtain ⟨n, H, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty V G
    have hH := h hd2 n H (iso.averageDegree_eq.trans_le havg)
    rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hH
  · classical
    let U : Type u := ULift.{u} (Fin (n + 1))
    let G' : SimpleGraph U := G.comap Equiv.ulift.{u}
    let iso : G' ≃g G := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} G
    have hU := h hd2 U G' (iso.averageDegree_eq.trans_le havg)
    rwa [Iso.upperMedianEigenvalue_eq iso, Iso.lowerMedianEigenvalue_eq iso] at hU

/-- For every integer `2 ≤ d`, `AverageDegreeMedianEigenvalueConjecture` implies
`MoharMedianEigenvalueConjecture d`. -/
theorem AverageDegreeMedianEigenvalueConjecture.moharMedianEigenvalueConjecture {d : ℕ}
    (hd : 2 ≤ d) (h : AverageDegreeMedianEigenvalueConjecture) :
    MoharMedianEigenvalueConjecture d := by
  intro V _ _ _ G _ hmax
  exact h (by exact_mod_cast hd) V G (averageDegree_le_of_maxDegree_le G hmax)

/-- `AverageDegreeMedianEigenvalueConjecture` implies `SubquarticLowerMedianConjecture`. -/
theorem AverageDegreeMedianEigenvalueConjecture.subquarticLowerMedianConjecture
    (h : AverageDegreeMedianEigenvalueConjecture) :
    SubquarticLowerMedianConjecture :=
  (h.moharMedianEigenvalueConjecture (d := 4) (by decide)).subquarticLowerMedianConjecture

end OpenConjectures

/-! ### 4. Disjoint Unions $a K_3 \sqcup b K_2$ and Counterexamples for $d \in [1, 2)$ -/

section CounterexamplesBelowTwo

private def botBoxProdSuccIso {W : Type*} (k : ℕ) (H : SimpleGraph W) :
    ((⊥ : SimpleGraph (Fin (k + 1))) □ H) ≃g (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ H)) where
  toEquiv :=
    { toFun := fun ⟨i, w⟩ ↦
        if h : i.1 = 0 then Sum.inl w else Sum.inr (⟨i.1 - 1, by omega⟩, w)
      invFun := fun x ↦ match x with
        | Sum.inl w => (⟨0, Nat.succ_pos k⟩, w)
        | Sum.inr (j, w) => (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, w)
      left_inv := fun ⟨⟨m, hm⟩, w⟩ ↦ by
        rcases m with _ | m <;> simp
      right_inv := fun x ↦ by
        rcases x with w | ⟨j, w⟩ <;> simp }
  map_rel_iff' := by
    rintro ⟨⟨m₁, hm₁⟩, w₁⟩ ⟨⟨m₂, hm₂⟩, w₂⟩
    rcases m₁ with _ | m₁ <;> rcases m₂ with _ | m₂ <;> simp [boxProd_adj]

private lemma charpoly_adjMatrix_bot_boxProd {W : Type*} [Fintype W] [DecidableEq W] (k : ℕ)
    (H : SimpleGraph W) (R : Type*) [CommRing R] [DecidableRel H.Adj] :
    (((⊥ : SimpleGraph (Fin k)) □ H).adjMatrix R).charpoly = (H.adjMatrix R).charpoly ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact charpoly_adjMatrix_of_isEmpty _ R
  | succ k ih =>
    rw [(botBoxProdSuccIso k H).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum, ih, pow_succ']

private lemma charpoly_adjMatrix_top_fin_two (R : Type*) [CommRing R] :
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
  let iso : (⊤ : SimpleGraph (Fin 2)) ≃g pathGraph 2 :=
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }
  rw [iso.charpoly_adjMatrix_eq R, charpoly_adjMatrix_pathGraph_two]

/-- The vertex-disjoint union `G_{a,b} = a K₃ ⊔ b K₂` of `a` triangles (`⊤ : SimpleGraph (Fin 3)`)
and `b` single edges (`⊤ : SimpleGraph (Fin 2)`), modeled on `Fin a × Fin 3 ⊕ Fin b × Fin 2`. -/
@[expose] def triangleEdgeUnionGraph (a b : ℕ) : SimpleGraph (Fin a × Fin 3 ⊕ Fin b × Fin 2) :=
  ((⊥ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin 3))) ⊕g
    ((⊥ : SimpleGraph (Fin b)) □ (⊤ : SimpleGraph (Fin 2)))

/-- Definitional expansion of `PaperLib.SimpleGraph.triangleEdgeUnionGraph`. -/
theorem triangleEdgeUnionGraph_def (a b : ℕ) :
    triangleEdgeUnionGraph a b =
      ((⊥ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin 3))) ⊕g
        ((⊥ : SimpleGraph (Fin b)) □ (⊤ : SimpleGraph (Fin 2))) :=
  rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.triangleEdgeUnionGraph a b`. -/
instance instDecidableRelTriangleEdgeUnionGraphAdj (a b : ℕ) :
    DecidableRel (triangleEdgeUnionGraph a b).Adj :=
  inferInstanceAs (DecidableRel
    (((⊥ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin 3))) ⊕g
      ((⊥ : SimpleGraph (Fin b)) □ (⊤ : SimpleGraph (Fin 2)))).Adj)

/-- `triangleEdgeUnionGraph a b` has `3 * a + 2 * b` vertices. -/
theorem card_verts_triangleEdgeUnionGraph (a b : ℕ) :
    Fintype.card (Fin a × Fin 3 ⊕ Fin b × Fin 2) = 3 * a + 2 * b := by
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

private lemma degree_triangleEdgeUnionGraph_inl (a b : ℕ) (x : Fin a × Fin 3) :
    (triangleEdgeUnionGraph a b).degree (Sum.inl x) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : #((Finset.univ : Finset (Fin 3)).erase x.2) =
      #((triangleEdgeUnionGraph a b).neighborFinset (Sum.inl x)) := by
    refine Finset.card_bij (fun u _ ↦ Sum.inl (x.1, u)) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2) (fun z hz ↦ ?_)
    · rw [mem_neighborFinset]
      exact Or.inr ⟨(Finset.mem_erase.mp hu).1.symm, rfl⟩
    · rw [mem_neighborFinset] at hz
      rcases z with ⟨i, u⟩ | y
      · rcases hz with ⟨hbot, -⟩ | ⟨hne, hi⟩
        · exact False.elim hbot
        · exact ⟨u, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u⟩, by simp [hi]⟩
      · exact False.elim (not_adj_sum_inl_inr x y hz)
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma degree_triangleEdgeUnionGraph_inr (a b : ℕ) (y : Fin b × Fin 2) :
    (triangleEdgeUnionGraph a b).degree (Sum.inr y) = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : #((Finset.univ : Finset (Fin 2)).erase y.2) =
      #((triangleEdgeUnionGraph a b).neighborFinset (Sum.inr y)) := by
    refine Finset.card_bij (fun u _ ↦ Sum.inr (y.1, u)) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2) (fun z hz ↦ ?_)
    · rw [mem_neighborFinset]
      exact Or.inr ⟨(Finset.mem_erase.mp hu).1.symm, rfl⟩
    · rw [mem_neighborFinset] at hz
      rcases z with x | ⟨j, u⟩
      · exact False.elim (not_adj_sum_inl_inr x y hz.symm)
      · rcases hz with ⟨hbot, -⟩ | ⟨hne, hj⟩
        · exact False.elim hbot
        · exact ⟨u, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u⟩, by simp [hj]⟩
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- Exact average degree of `triangleEdgeUnionGraph a b`:
`d̄(a K₃ ⊔ b K₂) = (6 a + 2 b) / (3 a + 2 b)`. -/
theorem averageDegree_triangleEdgeUnionGraph (a b : ℕ) :
    (triangleEdgeUnionGraph a b).averageDegree =
      (6 * (a : ℝ) + 2 * (b : ℝ)) / (3 * (a : ℝ) + 2 * (b : ℝ)) := by
  rw [(triangleEdgeUnionGraph a b).averageDegree_eq_sum_degrees_div,
    card_verts_triangleEdgeUnionGraph]
  have hsum :
      ∑ v : Fin a × Fin 3 ⊕ Fin b × Fin 2, ((triangleEdgeUnionGraph a b).degree v : ℝ) =
        6 * (a : ℝ) + 2 * (b : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp only [degree_triangleEdgeUnionGraph_inl, degree_triangleEdgeUnionGraph_inr, Nat.cast_ofNat,
      Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hsum]
  push_cast
  rfl

/-- Exact monic adjacency characteristic polynomial of `triangleEdgeUnionGraph a b` over any
commutative ring `R`: `(X - 2) ^ a * (X - 1) ^ b * (X + 1) ^ (2 * a + b)`. -/
theorem charpoly_adjMatrix_triangleEdgeUnionGraph (a b : ℕ) (R : Type*) [CommRing R] :
    ((triangleEdgeUnionGraph a b).adjMatrix R).charpoly =
      (Polynomial.X - 2 : R[X]) ^ a * (Polynomial.X - 1) ^ b *
        (Polynomial.X + 1) ^ (2 * a + b) := by
  change ((((⊥ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin 3))) ⊕g
    ((⊥ : SimpleGraph (Fin b)) □ (⊤ : SimpleGraph (Fin 2)))).adjMatrix R).charpoly = _
  have h2 : ((⊤ : SimpleGraph (Fin 2)).adjMatrix R).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) := by
    rw [charpoly_adjMatrix_top_fin_two]
    ring
  rw [charpoly_adjMatrix_sum, charpoly_adjMatrix_bot_boxProd,
    charpoly_adjMatrix_bot_boxProd, charpoly_adjMatrix_top_fin_three, h2,
    mul_pow, mul_pow, ← pow_mul, pow_add]
  ring

/-- Exact real adjacency spectrum multiset of `triangleEdgeUnionGraph a b`: `2` with multiplicity
`a`, `1` with multiplicity `b`, and `-1` with multiplicity `2 * a + b`. -/
theorem spectrumMultiset_triangleEdgeUnionGraph (a b : ℕ) :
    (triangleEdgeUnionGraph a b).spectrumMultiset =
      Multiset.replicate a 2 + Multiset.replicate b 1 + Multiset.replicate (2 * a + b) (-1) := by
  have hpoly : ((triangleEdgeUnionGraph a b).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) ^ a *
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ b *
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (2 * a + b) := by
    rw [charpoly_adjMatrix_triangleEdgeUnionGraph]
    simp only [map_ofNat, map_one, map_neg]
    ring
  have hne2 : (Polynomial.X - Polynomial.C (2 : ℝ)) ^ a ≠ 0 :=
    pow_ne_zero a (Polynomial.X_sub_C_ne_zero _)
  have hne1 : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ b ≠ 0 :=
    pow_ne_zero b (Polynomial.X_sub_C_ne_zero _)
  have hnen1 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (2 * a + b) ≠ 0 :=
    pow_ne_zero (2 * a + b) (Polynomial.X_sub_C_ne_zero _)
  rw [spectrumMultiset_def, hpoly, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne2 hne1) hnen1),
    Polynomial.roots_mul (mul_ne_zero hne2 hne1), Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  simp [Multiset.nsmul_singleton]

private lemma card_filter_adjEigenvalues_triangleEdgeUnionGraph (a b : ℕ) (P : ℝ → Prop)
    [DecidablePred P] :
    #(Finset.univ.filter fun i ↦ P ((triangleEdgeUnionGraph a b).adjEigenvalues i)) =
      ((Multiset.replicate a (2 : ℝ)).filter P).card +
        ((Multiset.replicate b (1 : ℝ)).filter P).card +
        ((Multiset.replicate (2 * a + b) (-1 : ℝ)).filter P).card := by
  have hcard :
      #(Finset.univ.filter fun i ↦ P ((triangleEdgeUnionGraph a b).adjEigenvalues i)) =
        ((triangleEdgeUnionGraph a b).spectrumMultiset.filter P).card := by
    rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hcard, spectrumMultiset_triangleEdgeUnionGraph, Multiset.filter_add, Multiset.filter_add,
    Multiset.card_add, Multiset.card_add]

private lemma filter_replicate_eq_of_pos {n : ℕ} {x : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hx : P x) :
    (Multiset.replicate n x).filter P = Multiset.replicate n x :=
  Multiset.filter_eq_self.mpr fun _ hy ↦ (Multiset.mem_replicate.mp hy).2 ▸ hx

private lemma filter_replicate_eq_zero_of_neg {n : ℕ} {x : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hx : ¬ P x) :
    (Multiset.replicate n x).filter P = 0 :=
  Multiset.filter_eq_nil.mpr fun _ hy ↦ (Multiset.mem_replicate.mp hy).2 ▸ hx

private lemma neg_one_le_lowerMedianEigenvalue_triangleEdgeUnionGraph {a b : ℕ}
    [Nonempty (Fin a × Fin 3 ⊕ Fin b × Fin 2)] :
    (-1 : ℝ) ≤ lowerMedianEigenvalue (triangleEdgeUnionGraph a b) := by
  rw [le_lowerMedianEigenvalue_iff_card_filter_lt (triangleEdgeUnionGraph a b),
    card_filter_adjEigenvalues_triangleEdgeUnionGraph a b (· < -1),
    filter_replicate_eq_zero_of_neg (· < -1) (by norm_num : ¬ (2 : ℝ) < -1),
    filter_replicate_eq_zero_of_neg (· < -1) (by norm_num : ¬ (1 : ℝ) < -1),
    filter_replicate_eq_zero_of_neg (· < -1) (by norm_num : ¬ (-1 : ℝ) < -1)]
  simpa using Fintype.card_pos (α := Fin a × Fin 3 ⊕ Fin b × Fin 2)

/-- Whenever `1 ≤ a`, the upper median eigenvalue of `triangleEdgeUnionGraph a b` ($a K_3 \sqcup
b K_2$) equals `-1`. -/
theorem upperMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left {a b : ℕ}
    [Nonempty (Fin a × Fin 3 ⊕ Fin b × Fin 2)] (ha : 1 ≤ a) :
    upperMedianEigenvalue (triangleEdgeUnionGraph a b) = -1 := by
  have hle : upperMedianEigenvalue (triangleEdgeUnionGraph a b) ≤ -1 := by
    rw [upperMedianEigenvalue_le_iff_card_filter_lt (triangleEdgeUnionGraph a b),
      card_filter_adjEigenvalues_triangleEdgeUnionGraph,
      filter_replicate_eq_of_pos _ (by norm_num : (-1 : ℝ) < 2),
      filter_replicate_eq_of_pos _ (by norm_num : (-1 : ℝ) < 1),
      filter_replicate_eq_zero_of_neg _ (by norm_num : ¬ (-1 : ℝ) < -1),
      Multiset.card_replicate, Multiset.card_replicate, Multiset.card_zero,
      card_verts_triangleEdgeUnionGraph]
    omega
  have hge : (-1 : ℝ) ≤ upperMedianEigenvalue (triangleEdgeUnionGraph a b) :=
    (neg_one_le_lowerMedianEigenvalue_triangleEdgeUnionGraph (a := a) (b := b)).trans
      (lowerMedianEigenvalue_le_upperMedianEigenvalue (triangleEdgeUnionGraph a b))
  exact le_antisymm hle hge

/-- Whenever `1 ≤ a`, the lower median eigenvalue of `triangleEdgeUnionGraph a b` ($a K_3 \sqcup
b K_2$) equals `-1`. -/
theorem lowerMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left {a b : ℕ}
    [Nonempty (Fin a × Fin 3 ⊕ Fin b × Fin 2)] (ha : 1 ≤ a) :
    lowerMedianEigenvalue (triangleEdgeUnionGraph a b) = -1 := by
  refine le_antisymm ?_ (neg_one_le_lowerMedianEigenvalue_triangleEdgeUnionGraph (a := a) (b := b))
  exact (lowerMedianEigenvalue_le_upperMedianEigenvalue (triangleEdgeUnionGraph a b)).trans_eq
    (upperMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left ha)

/-- For `a = 0` and nonempty `triangleEdgeUnionGraph 0 b` ($b K_2$, `1 ≤ b`), the upper median
eigenvalue equals `1`. -/
theorem upperMedianEigenvalue_triangleEdgeUnionGraph_zero_left (b : ℕ)
    [Nonempty (Fin 0 × Fin 3 ⊕ Fin b × Fin 2)] :
    upperMedianEigenvalue (triangleEdgeUnionGraph 0 b) = 1 := by
  have hb : 1 ≤ b := by
    have hpos := Fintype.card_pos (α := Fin 0 × Fin 3 ⊕ Fin b × Fin 2)
    rw [card_verts_triangleEdgeUnionGraph] at hpos
    omega
  have hle : upperMedianEigenvalue (triangleEdgeUnionGraph 0 b) ≤ 1 := by
    rw [upperMedianEigenvalue_le_iff_card_filter_lt (triangleEdgeUnionGraph 0 b),
      card_filter_adjEigenvalues_triangleEdgeUnionGraph, Multiset.replicate_zero,
      Multiset.filter_zero, Multiset.card_zero,
      filter_replicate_eq_zero_of_neg _ (by norm_num : ¬ (1 : ℝ) < 1),
      filter_replicate_eq_zero_of_neg _ (by norm_num : ¬ (1 : ℝ) < -1),
      Multiset.card_zero, card_verts_triangleEdgeUnionGraph]
    omega
  have hge : (1 : ℝ) ≤ upperMedianEigenvalue (triangleEdgeUnionGraph 0 b) := by
    by_contra hlt
    replace hlt : upperMedianEigenvalue (triangleEdgeUnionGraph 0 b) < 1 := lt_of_not_ge hlt
    have hself :=
      (upperMedianEigenvalue_le_iff_card_filter_lt (triangleEdgeUnionGraph 0 b)
        (c := upperMedianEigenvalue (triangleEdgeUnionGraph 0 b))).mp le_rfl
    rw [card_filter_adjEigenvalues_triangleEdgeUnionGraph, Multiset.replicate_zero,
      Multiset.filter_zero, Multiset.card_zero, filter_replicate_eq_of_pos _ hlt,
      Multiset.card_replicate, card_verts_triangleEdgeUnionGraph] at hself
    omega
  exact le_antisymm hle hge

/-- For `a = 0` and nonempty `triangleEdgeUnionGraph 0 b` ($b K_2$, `1 ≤ b`), the lower median
eigenvalue equals `-1`. -/
theorem lowerMedianEigenvalue_triangleEdgeUnionGraph_zero_left (b : ℕ)
    [Nonempty (Fin 0 × Fin 3 ⊕ Fin b × Fin 2)] :
    lowerMedianEigenvalue (triangleEdgeUnionGraph 0 b) = -1 := by
  refine le_antisymm ?_ (neg_one_le_lowerMedianEigenvalue_triangleEdgeUnionGraph (a := 0) (b := b))
  by_contra hgt
  replace hgt : (-1 : ℝ) < lowerMedianEigenvalue (triangleEdgeUnionGraph 0 b) := lt_of_not_ge hgt
  have hself :=
    (le_lowerMedianEigenvalue_iff_card_filter_lt (triangleEdgeUnionGraph 0 b)
      (c := lowerMedianEigenvalue (triangleEdgeUnionGraph 0 b))).mp le_rfl
  rw [card_filter_adjEigenvalues_triangleEdgeUnionGraph 0 b
      (· < lowerMedianEigenvalue (triangleEdgeUnionGraph 0 b)),
    Multiset.replicate_zero, Multiset.filter_zero, Multiset.card_zero,
    filter_replicate_eq_of_pos
      (· < lowerMedianEigenvalue (triangleEdgeUnionGraph 0 b)) hgt,
    Multiset.card_replicate, card_verts_triangleEdgeUnionGraph] at hself
  omega

/-- Whenever `triangleEdgeUnionGraph a b` is nonempty, `|upperMedianEigenvalue| = 1`. -/
@[simp, grind =]
theorem abs_upperMedianEigenvalue_triangleEdgeUnionGraph (a b : ℕ)
    [Nonempty (Fin a × Fin 3 ⊕ Fin b × Fin 2)] :
    |upperMedianEigenvalue (triangleEdgeUnionGraph a b)| = 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [upperMedianEigenvalue_triangleEdgeUnionGraph_zero_left b, abs_one]
  · rw [upperMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left ha, abs_neg, abs_one]

/-- Whenever `triangleEdgeUnionGraph a b` is nonempty, `|lowerMedianEigenvalue| = 1`. -/
@[simp, grind =]
theorem abs_lowerMedianEigenvalue_triangleEdgeUnionGraph (a b : ℕ)
    [Nonempty (Fin a × Fin 3 ⊕ Fin b × Fin 2)] :
    |lowerMedianEigenvalue (triangleEdgeUnionGraph a b)| = 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [lowerMedianEigenvalue_triangleEdgeUnionGraph_zero_left b, abs_neg, abs_one]
  · rw [lowerMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left ha, abs_neg, abs_one]

/-- Whenever `1 ≤ b`, `triangleEdgeUnionGraph a b` has average degree in `[1, 2)` and both median
eigenvalues strictly exceed `√(averageDegree - 1)` in absolute value. -/
theorem sqrt_averageDegree_sub_one_lt_abs_medianEigenvalues_triangleEdgeUnionGraph {a b : ℕ}
    [Nonempty (Fin a × Fin 3 ⊕ Fin b × Fin 2)] (hb : 1 ≤ b) :
    1 ≤ (triangleEdgeUnionGraph a b).averageDegree ∧
      (triangleEdgeUnionGraph a b).averageDegree < 2 ∧
      Real.sqrt ((triangleEdgeUnionGraph a b).averageDegree - 1) <
        |upperMedianEigenvalue (triangleEdgeUnionGraph a b)| ∧
      Real.sqrt ((triangleEdgeUnionGraph a b).averageDegree - 1) <
        |lowerMedianEigenvalue (triangleEdgeUnionGraph a b)| := by
  have hb_real : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hden_pos : (0 : ℝ) < 3 * (a : ℝ) + 2 * (b : ℝ) := by positivity
  have havg1 : 1 ≤ (triangleEdgeUnionGraph a b).averageDegree := by
    rw [averageDegree_triangleEdgeUnionGraph, one_le_div hden_pos]
    linarith
  have havg2 : (triangleEdgeUnionGraph a b).averageDegree < 2 := by
    rw [averageDegree_triangleEdgeUnionGraph, div_lt_iff₀ hden_pos]
    linarith
  have hsqrt_lt : Real.sqrt ((triangleEdgeUnionGraph a b).averageDegree - 1) < 1 := by
    have hlt1 :
        Real.sqrt ((triangleEdgeUnionGraph a b).averageDegree - 1) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    simpa only [Real.sqrt_one] using hlt1
  rw [abs_upperMedianEigenvalue_triangleEdgeUnionGraph,
    abs_lowerMedianEigenvalue_triangleEdgeUnionGraph]
  exact ⟨havg1, havg2, hsqrt_lt, hsqrt_lt⟩

/-- **Dense counterexample family on `d ∈ (1, 2)`**: for every real `d` with `1 < d` and `d < 2`,
there exists a finite simple graph `G` on `Fin (n + 1)` (`1 < G.averageDegree ≤ d`) whose upper and
lower median eigenvalues both equal `-1`, refuting `|λ| ≤ √(d - 1)` strictly inside `(1, 2)`. -/
theorem exists_fin_one_lt_averageDegree_le_and_medianEigenvalues_eq_neg_one {d : ℝ}
    (hd₁ : 1 < d) (hd₂ : d < 2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (_ : DecidableRel G.Adj),
      1 < G.averageDegree ∧ G.averageDegree ≤ d ∧
        upperMedianEigenvalue G = -1 ∧ lowerMedianEigenvalue G = -1 ∧
        Real.sqrt (d - 1) < |upperMedianEigenvalue G| ∧
        Real.sqrt (d - 1) < |lowerMedianEigenvalue G| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (2 * (d - 1)))
  let b : ℕ := k + 1
  have hb_pos : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le k)
  let H := triangleEdgeUnionGraph 1 b
  have hnonempty : Nonempty (Fin 1 × Fin 3 ⊕ Fin b × Fin 2) := ⟨Sum.inl (0, 0)⟩
  obtain ⟨n, G, ⟨iso⟩⟩ := exists_fin_iso_of_nonempty _ H
  have hsqrt_d : Real.sqrt (d - 1) < 1 := by
    have hlt1 : Real.sqrt (d - 1) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    simpa only [Real.sqrt_one] using hlt1
  classical
  refine ⟨n, G, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iso.averageDegree_eq, averageDegree_triangleEdgeUnionGraph, Nat.cast_one]
    have hb_real : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb_pos
    have hden_pos : (0 : ℝ) < 3 * (1 : ℝ) + 2 * (b : ℝ) := by linarith
    rw [one_lt_div hden_pos]
    linarith
  · rw [iso.averageDegree_eq, averageDegree_triangleEdgeUnionGraph, Nat.cast_one]
    have hb_real : (k : ℝ) < (b : ℝ) := by simp [b]
    have hk' : 3 < (b : ℝ) * (2 * (d - 1)) := by
      have h1 : 3 / (2 * (d - 1)) < (b : ℝ) := hk.trans hb_real
      rwa [div_lt_iff₀ (by linarith)] at h1
    have hden_pos : (0 : ℝ) < 3 * (1 : ℝ) + 2 * (b : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    nlinarith
  · rw [Iso.upperMedianEigenvalue_eq iso]
    exact upperMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left (a := 1) (b := b) le_rfl
  · rw [Iso.lowerMedianEigenvalue_eq iso]
    exact lowerMedianEigenvalue_triangleEdgeUnionGraph_of_pos_left (a := 1) (b := b) le_rfl
  · rw [Iso.upperMedianEigenvalue_eq iso, abs_upperMedianEigenvalue_triangleEdgeUnionGraph]
    exact hsqrt_d
  · rw [Iso.lowerMedianEigenvalue_eq iso, abs_lowerMedianEigenvalue_triangleEdgeUnionGraph]
    exact hsqrt_d

/-- **Sharpness counterexample for `AverageDegreeMedianEigenvalueConjecture` on `[1, 2)`**: for
every real `d` with `1 ≤ d` and `d < 2`, there exists a nonempty finite simple graph `G` on
`Fin (n + 1)` with `G.averageDegree ≤ d` such that `|upperMedianEigenvalue G| = 1 > √(d - 1)` and
`|lowerMedianEigenvalue G| = 1 > √(d - 1)`. -/
theorem exists_fin_averageDegree_le_and_sqrt_sub_one_lt_abs_medianEigenvalues {d : ℝ}
    (hd₁ : 1 ≤ d) (hd₂ : d < 2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (_ : DecidableRel G.Adj),
      G.averageDegree ≤ d ∧
        |upperMedianEigenvalue G| = 1 ∧
        |lowerMedianEigenvalue G| = 1 ∧
        Real.sqrt (d - 1) < |upperMedianEigenvalue G| ∧
        Real.sqrt (d - 1) < |lowerMedianEigenvalue G| := by
  rcases eq_or_lt_of_le hd₁ with rfl | hd_gt
  · refine ⟨1, ⊤, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · rw [averageDegree_top, Fintype.card_fin]
      norm_num
    · rw [upperMedianEigenvalue_top_fin_two, abs_one]
    · rw [lowerMedianEigenvalue_top_fin_two, abs_neg, abs_one]
    · rw [upperMedianEigenvalue_top_fin_two]
      norm_num
    · rw [lowerMedianEigenvalue_top_fin_two]
      norm_num
  · obtain ⟨n, G, inst, -, hle, hhi, hlo, hlt_hi, hlt_lo⟩ :=
      exists_fin_one_lt_averageDegree_le_and_medianEigenvalues_eq_neg_one hd_gt hd₂
    exact ⟨n, G, inst, hle, by rw [hhi, abs_neg, abs_one], by rw [hlo, abs_neg, abs_one],
      hlt_hi, hlt_lo⟩

end CounterexamplesBelowTwo

end PaperLib.SimpleGraph
