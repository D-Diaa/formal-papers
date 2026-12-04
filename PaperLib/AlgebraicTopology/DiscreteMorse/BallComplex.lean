module

public import PaperLib.AlgebraicTopology.Cellular.Cochain
public import PaperLib.AlgebraicTopology.Cellular.Subcomplex
public import PaperLib.AlgebraicTopology.DiscreteMorse.PuncturedBall
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Topology.CWComplex.Connectedness
public import PaperLib.Topology.CWComplex.RegularCW

import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence

/-!
# Regular CW Incidence, Upper-Ideal Complements, and Punctured-Cell Homotopy Equivalence

This module develops the cellular incidence properties and upper-ideal complement deformation
theory for regular finite CW complexes of dimension at most $3$:

1. **Regular CW incidence across all dimensions** (`\label{def:dm-regular-ball-complex}`):
   - Injectivity of attaching maps (`Topology.CWComplex.IsRegular.injective_cellAttachingMap`),
     unit cellular incidence for covering pairs
     (`Topology.CWComplex.IsRegular.isUnit_cellularIncidence_of_lt`), and vanishing outside the
     face poset (`Topology.CWComplex.IsRegular.cellularIncidence_eq_zero_of_not_lt`).
2. **Upper-ideal complement subcomplexes and local-homology homotopy equivalence**
   (`\label{thm:dm-face-degree-two}`):
   - Upper-ideal complement subcomplex `Topology.CWComplex.complCellUpperSubcomplex`, incident
     $3$-cells `Topology.CWComplex.incidentVolumes`, and boundary/interior face predicates
     (`Topology.CWComplex.IsBoundaryFace`, `Topology.CWComplex.IsInteriorFace`).
   - Two-stage finite-closed-cover pasting of cellwise quadratic ray retractions proving that
     `complCellUpperSubcomplex C ⟨2, f⟩ ↪ C \ {x}` is a strong deformation retract and homotopy
     equivalence (`Topology.CWComplex.complCellUpperSubcomplexHomotopyEquiv`) for
     `x ∈ openCell 2 f`, identifying `H_k(C, K_other; R) ≅ H_k(C, C \ {x}; R)`.

## Main declarations

- `Topology.CWComplex.IsRegular.injective_cellAttachingMap`
- `Topology.CWComplex.IsRegular.isUnit_cellularIncidence_of_lt`
- `Topology.CWComplex.IsRegular.cellularIncidence_eq_zero_of_not_lt`
- `Topology.CWComplex.complCellUpperSubcomplex`
- `Topology.CWComplex.incidentVolumes`
- `Topology.CWComplex.IsBoundaryFace`
- `Topology.CWComplex.IsInteriorFace`
- `Topology.CWComplex.complCellUpperSubcomplexHomotopyEquiv`
- `Topology.CWComplex.singularHomologyComplCellUpper_isIso`
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open scoped RealInnerProductSpace unitInterval

universe w v u

namespace Topology.CWComplex

/-! ### 1. Regular CW Incidence Units and Upper-Ideal Complements -/

section RegularIncidence

variable {X : Type w} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff regular relative CW complex, every positive-dimensional attaching map is
injective. -/
theorem IsRegular.injective_cellAttachingMap {C D : Set X} [RelCWComplex C D]
    [RelCWComplex.IsRegular C] {n : ℕ} (j : cell C (n + 1)) :
    Function.Injective (TauCeti.cellAttachingMap j) := by
  intro z₁ z₂ h
  have hval : (TauCeti.cellAttachingMap j z₁ : X) = (TauCeti.cellAttachingMap j z₂ : X) :=
    congrArg Subtype.val h
  rw [TauCeti.coe_cellAttachingMap_apply, TauCeti.coe_cellAttachingMap_apply] at hval
  exact (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion (n + 1)).injective
    ((TauCeti.diskHomeomorphClosedBall (n + 1)).injective (Subtype.ext
      (RelCWComplex.injOn_map_closedBall (n + 1) j
        (TauCeti.diskHomeomorphClosedBall (n + 1) _).2
        (TauCeti.diskHomeomorphClosedBall (n + 1) _).2 hval)))

/-- In any Hausdorff regular relative CW complex, whenever `(n, i) < (n + 1, j)` in `FacePoset C`,
the cellular incidence coefficient `[j : i]` is a unit in `R` (valid for all `n : ℕ`, including
`n = 0`). -/
theorem IsRegular.isUnit_cellularIncidence_of_lt {C D : Set X} [RelCWComplex C D]
    [RelCWComplex.IsRegular C] (R : Type w) [Ring R] {n : ℕ} {i : cell C n}
    {j : cell C (n + 1)} (hlt : (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) :
    IsUnit (TauCeti.cellularIncidence C R n i j) := by
  have hsub : openCell (C := C) n i ⊆ cellFrontier (C := C) (n + 1) j := by
    simpa only [RelCWComplex.FacePoset.openCell_def, RelCWComplex.FacePoset.cellFrontier_def] using
      RelCWComplex.FacePoset.lt_iff_openCell_subset_cellFrontier.mp hlt
  cases n with
  | zero =>
    exact TauCeti.isUnit_cellularIncidence_zero_of_injective C R
      (IsRegular.injective_cellAttachingMap j) hsub
  | succ m =>
    exact TauCeti.isUnit_cellularIncidence_of_injective C R
      (IsRegular.injective_cellAttachingMap j) hsub

/-- In any Hausdorff regular CW complex, if `¬ ((n, i) < (n + 1, j))` in `FacePoset C`, then the
cellular incidence coefficient `[j : i]` vanishes. -/
theorem IsRegular.cellularIncidence_eq_zero_of_not_lt {C : Set X} [CWComplex C]
    [CWComplex.IsRegular C] (R : Type w) [Ring R] {n : ℕ} {i : cell C n}
    {j : cell C (n + 1)} (hnot : ¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩)) :
    TauCeti.cellularIncidence C R n i j = 0 := by
  obtain ⟨x₀, hx₀⟩ := openCell_nonempty (C := C) n i
  let x : TauCeti.skeletonObj C (n + 1) := ⟨x₀, openCell_subset_skeletonLT n i hx₀⟩
  refine TauCeti.cellularIncidence_eq_zero_of_not_mem_cellFrontier C R x hx₀ j fun hxF ↦ hnot ?_
  have hxF' : x₀ ∈ (⟨n + 1, j⟩ : FacePoset C).cellFrontier := by
    simpa only [RelCWComplex.FacePoset.cellFrontier_def] using hxF
  rw [cellFrontier_eq_iUnion_openCell] at hxF'
  obtain ⟨e', he'lt, hxe'⟩ := mem_iUnion₂.mp hxF'
  have hxe'' : x₀ ∈ openCell (C := C) e'.dim e'.index := by
    rw [← RelCWComplex.FacePoset.openCell_def]
    exact hxe'
  have hsig : (⟨n, i⟩ : Σ m, cell C m) = ⟨e'.dim, e'.index⟩ :=
    eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x₀, hx₀, hxe''⟩)
  have heq : (⟨n, i⟩ : FacePoset C) = e' :=
    RelCWComplex.FacePoset.toSigma.injective
      (by simpa only [RelCWComplex.FacePoset.toSigma_apply] using hsig)
  exact heq ▸ he'lt

end RegularIncidence

section UpperIdealComplement

section Definitions

variable {X : Type w} [TopologicalSpace X]

/-- The set of `3`-cells (volumes) of `C` having the `2`-cell `f` in their boundary. -/
def incidentVolumes (C : Set X) [CWComplex C] (f : cell C 2) : Set (cell C 3) :=
  {c : cell C 3 | (⟨2, f⟩ : FacePoset C) < ⟨3, c⟩}

theorem incidentVolumes_def (C : Set X) [CWComplex C] (f : cell C 2) :
    incidentVolumes C f = {c : cell C 3 | (⟨2, f⟩ : FacePoset C) < ⟨3, c⟩} := by
  rw [incidentVolumes]

@[simp, grind =]
theorem mem_incidentVolumes_iff {C : Set X} [CWComplex C] {f : cell C 2} {c : cell C 3} :
    c ∈ incidentVolumes C f ↔ (⟨2, f⟩ : FacePoset C) < ⟨3, c⟩ := Iff.rfl

/-- A `2`-cell `f` is `≤` a `3`-cell `c` in `FacePoset C` iff `c ∈ incidentVolumes C f`. -/
theorem le_three_iff_mem_incidentVolumes {C : Set X} [CWComplex C] {f : cell C 2} {c : cell C 3} :
    ((⟨2, f⟩ : FacePoset C) ≤ ⟨3, c⟩) ↔ c ∈ incidentVolumes C f :=
  ⟨fun h ↦ lt_of_le_of_ne h (fun heq ↦ by
      have hdim := congrArg RelCWComplex.FacePoset.dim heq
      norm_num at hdim),
    fun h ↦ le_of_lt h⟩

/-- A `2`-cell `f` of `C` is a *boundary face* if it lies in the boundary of exactly one
`3`-cell. -/
def IsBoundaryFace (C : Set X) [CWComplex C] (f : cell C 2) : Prop :=
  (incidentVolumes C f).ncard = 1

theorem isBoundaryFace_def (C : Set X) [CWComplex C] (f : cell C 2) :
    IsBoundaryFace C f ↔ (incidentVolumes C f).ncard = 1 := Iff.rfl

@[simp, grind =]
theorem isBoundaryFace_iff {C : Set X} [CWComplex C] {f : cell C 2} :
    IsBoundaryFace C f ↔ (incidentVolumes C f).ncard = 1 := Iff.rfl

/-- A `2`-cell `f` of `C` is an *interior face* if it lies in the boundary of exactly two
`3`-cells. -/
def IsInteriorFace (C : Set X) [CWComplex C] (f : cell C 2) : Prop :=
  (incidentVolumes C f).ncard = 2

theorem isInteriorFace_def (C : Set X) [CWComplex C] (f : cell C 2) :
    IsInteriorFace C f ↔ (incidentVolumes C f).ncard = 2 := Iff.rfl

@[simp, grind =]
theorem isInteriorFace_iff {C : Set X} [CWComplex C] {f : cell C 2} :
    IsInteriorFace C f ↔ (incidentVolumes C f).ncard = 2 := Iff.rfl

end Definitions

variable {X : Type w} [TopologicalSpace X] [T2Space X]

private lemma isCellularClosed_complCellUpper (C : Set X) [CWComplex C] [HasCellClosureProperty C]
    (e₀ : FacePoset C) :
    CWComplex.IsCellularClosed C
      (fun m ↦ {j : cell C m | ¬ (e₀ ≤ (⟨m, j⟩ : FacePoset C))}) := by
  rw [CWComplex.isCellularClosed_iff]
  intro n i hi
  rw [← RelCWComplex.FacePoset.cellFrontier_def ⟨n, i⟩, cellFrontier_eq_iUnion_openCell]
  refine iUnion₂_subset fun e' he' ↦ ?_
  rw [RelCWComplex.FacePoset.openCell_def]
  exact subset_iUnion_of_subset e'.dim
    (subset_iUnion_of_subset (RelCWComplex.FacePoset.dim_lt_of_lt he')
      (subset_iUnion_of_subset e'.index
        (subset_iUnion_of_subset (fun hle ↦ hi (hle.trans he'.le)) Subset.rfl)))

/-- For a CW complex `C` satisfying `HasCellClosureProperty` and a cell `e₀ : FacePoset C`, the
subcomplex keeping all cells `e` with `¬ (e₀ ≤ e)` (i.e. removing the principal upper ideal of
`e₀`). -/
def complCellUpperSubcomplex (C : Set X) [CWComplex C] [HasCellClosureProperty C]
    (e₀ : FacePoset C) : Subcomplex C :=
  RelCWComplex.Subcomplex.ofIsCellularClosed (isCellularClosed_complCellUpper C e₀)

theorem complCellUpperSubcomplex_def (C : Set X) [CWComplex C] [HasCellClosureProperty C]
    (e₀ : FacePoset C) :
    (complCellUpperSubcomplex C e₀ : Set X) =
      ⋃ (m : ℕ) (j : {j : cell C m | ¬ (e₀ ≤ (⟨m, j⟩ : FacePoset C))}),
        openCell (C := C) m j.1 :=
  CWComplex.Subcomplex.coe_ofIsCellularClosed (isCellularClosed_complCellUpper C e₀)

@[simp, grind =]
theorem complCellUpperSubcomplex_I (C : Set X) [CWComplex C] [HasCellClosureProperty C]
    (e₀ : FacePoset C) (m : ℕ) :
    (complCellUpperSubcomplex C e₀).I m =
      {j : cell C m | ¬ (e₀ ≤ (⟨m, j⟩ : FacePoset C))} := by
  rw [complCellUpperSubcomplex, RelCWComplex.Subcomplex.ofIsCellularClosed_I]

/-- Cell-index membership in `complCellUpperSubcomplex C e₀`. -/
@[grind =]
theorem mem_complCellUpperSubcomplex_I_iff {C : Set X} [CWComplex C] [HasCellClosureProperty C]
    {e₀ : FacePoset C} {m : ℕ} {j : cell C m} :
    j ∈ (complCellUpperSubcomplex C e₀).I m ↔ ¬ (e₀ ≤ (⟨m, j⟩ : FacePoset C)) := by
  rw [complCellUpperSubcomplex_I]
  rfl

/-- Underlying carrier of `complCellUpperSubcomplex C e₀` as `C` minus the open cells in the upper
ideal `{e | e₀ ≤ e}`. -/
theorem coe_complCellUpperSubcomplex_eq_sdiff (C : Set X) [CWComplex C]
    [HasCellClosureProperty C] (e₀ : FacePoset C) :
    (complCellUpperSubcomplex C e₀ : Set X) =
      C \ ⋃ (e : FacePoset C) (_ : e₀ ≤ e), e.openCell := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    refine ⟨(complCellUpperSubcomplex C e₀).subset_complex hz, ?_⟩
    rw [complCellUpperSubcomplex_def] at hz
    obtain ⟨m, hj⟩ := mem_iUnion.mp hz
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hj
    intro hzU
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hzU
    have hze' : z ∈ openCell (C := C) e.dim e.index := by
      rw [← RelCWComplex.FacePoset.openCell_def]
      exact hze
    have hsig : (⟨m, j.1⟩ : Σ d, cell C d) = ⟨e.dim, e.index⟩ :=
      eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨z, hzj, hze'⟩)
    have heq : (⟨m, j.1⟩ : FacePoset C) = e :=
      RelCWComplex.FacePoset.toSigma.injective
        (by simpa only [RelCWComplex.FacePoset.toSigma_apply] using hsig)
    exact j.2 (heq ▸ he)
  · rintro z ⟨hzC, hznot⟩
    rw [← iUnion_openCell_eq_complex (C := C)] at hzC
    obtain ⟨m, hm⟩ := mem_iUnion.mp hzC
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hm
    rw [complCellUpperSubcomplex_def]
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨⟨j, fun hle ↦
      hznot (mem_iUnion₂.mpr ⟨⟨m, j⟩, hle, ?_⟩)⟩, hzj⟩⟩
    rw [RelCWComplex.FacePoset.openCell_def]
    exact hzj

/-- Pasting lemma for strong deformation retractions across a finite closed cover of a subspace `T`:
if `T = S ∪ ⋃ i, A i` where `S` and each `A i` (`[Finite ι]`) are relatively closed in `T`,
`A i ∩ A j ⊆ S` for `i ≠ j`, `A i ∩ S ⊆ B i ⊆ A i ∩ S`, and each `A i` strong deformation retracts
onto `B i`, then `T` strong deformation retracts onto `S`. -/
private lemma exists_deformation_retract_of_finite_closed_cover {Y ι : Type*}
    [TopologicalSpace Y] [_root_.Finite ι] {S T : Set Y} (hST : S ⊆ T)
    {A B : ι → Set Y} (hBA : ∀ i, B i ⊆ A i) (hBS : ∀ i, B i ⊆ S) (hAT : ∀ i, A i ⊆ T)
    (hcov : T ⊆ S ∪ ⋃ i, A i)
    (hS_closed : IsClosed (Subtype.val ⁻¹' S : Set T))
    (hA_closed : ∀ i, IsClosed (Subtype.val ⁻¹' A i : Set T))
    (hAS : ∀ i, A i ∩ S ⊆ B i)
    (hAA : ∀ ⦃i j⦄, i ≠ j → A i ∩ A j ⊆ S)
    (hdef : ∀ i, ∃ r : C(↥(A i), ↥(B i)),
      (∀ b, r (ContinuousMap.inclusion (hBA i) b) = b) ∧
      Nonempty (((ContinuousMap.inclusion (hBA i)).comp r).HomotopyRel
        (ContinuousMap.id ↥(A i)) {z : ↥(A i) | (z : Y) ∈ B i})) :
    ∃ r : C(T, S), (∀ s, r (ContinuousMap.inclusion hST s) = s) ∧
      Nonempty (((ContinuousMap.inclusion hST).comp r).HomotopyRel
        (ContinuousMap.id T) {z : T | (z : Y) ∈ S}) := by
  classical
  let hr_exists := fun i ↦ (hdef i).choose_spec
  let r := fun i ↦ (hdef i).choose
  let H := fun i ↦ (hr_exists i).2.some
  have hex : ∀ z : T, (z : Y) ∉ S → ∃ i, (z : Y) ∈ A i := fun z hzS ↦
    mem_iUnion.mp ((hcov z.2).resolve_left hzS)
  let F : I × T → T := fun p ↦
    if hpS : (p.2 : Y) ∈ S then p.2
    else
      let i := (hex p.2 hpS).choose
      ContinuousMap.inclusion (hAT i) (H i (p.1, ⟨p.2.1, (hex p.2 hpS).choose_spec⟩))
  have hF_S (t : I) (z : T) (hzS : (z : Y) ∈ S) : F (t, z) = z := by
    simp only [F, hzS, ↓reduceDIte]
  have hF_A (i : ι) (t : I) (z : T) (hzA : (z : Y) ∈ A i) :
      F (t, z) = ContinuousMap.inclusion (hAT i) (H i (t, ⟨z.1, hzA⟩)) := by
    by_cases hzS : (z : Y) ∈ S
    · have hFz : F (t, z) = z := hF_S t z hzS
      have hzB : (z : Y) ∈ B i := hAS i ⟨hzA, hzS⟩
      have heq := (H i).eq_snd t (x := ⟨z.1, hzA⟩) hzB
      exact hFz.trans (Subtype.ext (congrArg Subtype.val heq).symm)
    · have hFz : F (t, z) = ContinuousMap.inclusion (hAT (hex z hzS).choose)
          (H (hex z hzS).choose (t, ⟨z.1, (hex z hzS).choose_spec⟩)) := by
        simp only [F, hzS, ↓reduceDIte]
      set j := (hex z hzS).choose
      have hzj : (z : Y) ∈ A j := (hex z hzS).choose_spec
      have hij : j = i := by_contra fun hne ↦ hzS (hAA hne ⟨hzj, hzA⟩)
      subst hij
      exact hFz
  have hcont : Continuous F := by
    rw [continuous_iff_isClosed]
    intro U hU
    let K₀ : Set (I × T) := Set.univ ×ˢ (Subtype.val ⁻¹' S : Set T)
    let K : ι → Set (I × T) := fun i ↦ Set.univ ×ˢ (Subtype.val ⁻¹' A i : Set T)
    have hK₀_cl : IsClosed K₀ := isClosed_univ.prod hS_closed
    have hK_cl (i : ι) : IsClosed (K i) := isClosed_univ.prod (hA_closed i)
    have hpre_eq : F ⁻¹' U = (K₀ ∩ F ⁻¹' U) ∪ ⋃ i, (K i ∩ F ⁻¹' U) := by
      ext p
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion, K₀, K, mem_prod, mem_univ,
        true_and]
      exact ⟨fun hpU ↦ (hcov p.2.2).elim (fun hpS ↦ Or.inl ⟨hpS, hpU⟩)
        fun hpA ↦ let ⟨i, hpi⟩ := mem_iUnion.mp hpA; Or.inr ⟨i, hpi, hpU⟩,
        fun h ↦ h.elim And.right fun ⟨_, _, hpU⟩ ↦ hpU⟩
    rw [hpre_eq]
    refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun i ↦ ?_)
    · let g₀ : K₀ → T := fun q ↦ q.1.2
      have hg₀ : Continuous g₀ := continuous_snd.comp continuous_subtype_val
      have himg : K₀ ∩ F ⁻¹' U = Subtype.val '' (g₀ ⁻¹' U) := by
        ext p
        simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
        exact ⟨fun ⟨hp₀, hpU⟩ ↦ ⟨p, hp₀, by
            change p.2 ∈ U
            rwa [← hF_S p.1 p.2 hp₀.2], rfl⟩,
          fun ⟨q, hq₀, hqU, hqp⟩ ↦ hqp ▸ ⟨hq₀, by
            rw [hF_S q.1 q.2 hq₀.2]
            exact hqU⟩⟩
      rw [himg]
      exact hK₀_cl.isClosedMap_subtype_val _ (hU.preimage hg₀)
    · let g : K i → T := fun q ↦
        ContinuousMap.inclusion (hAT i) (H i (q.1.1, ⟨q.1.2.1, q.2.2⟩))
      have hg : Continuous g :=
        (ContinuousMap.inclusion (hAT i)).continuous.comp <| (H i).continuous.comp <|
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      have himg : K i ∩ F ⁻¹' U = Subtype.val '' (g ⁻¹' U) := by
        ext p
        simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
        exact ⟨fun ⟨hpi, hpU⟩ ↦ ⟨p, hpi, by
            change ContinuousMap.inclusion (hAT i) (H i (p.1, ⟨p.2.1, hpi.2⟩)) ∈ U
            rwa [← hF_A i p.1 p.2 hpi.2], rfl⟩,
          fun ⟨q, hqi, hqU, hqp⟩ ↦ hqp ▸ ⟨hqi, by
            rw [hF_A i q.1 q.2 hqi.2]
            exact hqU⟩⟩
      rw [himg]
      exact (hK_cl i).isClosedMap_subtype_val _ (hU.preimage hg)
  have hF0_mem (z : T) : (F (0, z) : Y) ∈ S := by
    rcases hcov z.2 with hzS | hzU
    · rw [hF_S 0 z hzS]; exact hzS
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
      rw [hF_A i 0 z hzi]
      change (((H i) (0, ⟨z.1, hzi⟩) : ↥(A i)) : Y) ∈ S
      rw [(H i).apply_zero]
      exact hBS i (r i ⟨z.1, hzi⟩).2
  let R : C(T, S) :=
    ⟨fun z ↦ ⟨(F (0, z) : Y), hF0_mem z⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp
        (hcont.comp (continuous_const.prodMk continuous_id))) _⟩
  refine ⟨R, fun s ↦ Subtype.ext ?_, ⟨?_⟩⟩
  · have hF0 : (F (0, ContinuousMap.inclusion hST s) : Y) = s.1 :=
      congrArg Subtype.val (hF_S 0 (ContinuousMap.inclusion hST s) s.2)
    exact hF0
  exact
    { toFun := F
      continuous_toFun := hcont
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun z ↦ by
        rcases hcov z.2 with hzS | hzU
        · exact hF_S 1 z hzS
        · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
          rw [hF_A i 1 z hzi, (H i).apply_one]
          rfl
      prop' := fun t z hzS ↦ Subtype.ext (congrArg Subtype.val
        ((hF_S t z hzS).trans (hF_S 0 z hzS).symm)) }

omit [T2Space X] in
private lemma exists_deformation_closedCell_sphere {C : Set X} [CWComplex C]
    [CWComplex.IsRegular C] {n : ℕ} (c : cell C n) {x : X}
    (hxF : x ∈ cellFrontier (C := C) n c) :
    ∃ r : C(↥(closedCell (C := C) n c \ {x}), ↥(cellFrontier (C := C) n c \ {x})),
      (∀ b, r (ContinuousMap.inclusion
        (sdiff_le_sdiff_right (cellFrontier_subset_closedCell n c)) b) = b) ∧
      Nonempty (((ContinuousMap.inclusion
        (sdiff_le_sdiff_right (cellFrontier_subset_closedCell n c))).comp r).HomotopyRel
        (ContinuousMap.id ↥(closedCell (C := C) n c \ {x}))
        {z : ↥(closedCell (C := C) n c \ {x}) | (z : X) ∈ cellFrontier (C := C) n c \ {x}}) := by
  let ψ := closedCellHomeomorphEuclidean (C := C) n c
  let x₀ : closedCell (C := C) n c := ⟨x, cellFrontier_subset_closedCell n c hxF⟩
  let y := ψ.symm x₀
  have hy : (y : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 := by
    rw [← RelCWComplex.closedCellHomeomorphEuclidean_mem_cellFrontier_iff (C := C) n c y,
      ψ.apply_symm_apply]
    exact hxF
  let A₀ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Subtype.val ⁻¹' (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1})
  let B₀ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Subtype.val ⁻¹' (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1})
  have hBA₀ : B₀ ⊆ A₀ := preimage_mono (sdiff_le_sdiff_right sphere_subset_closedBall)
  let eA₀ : A₀ ≃ₜ ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1}) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hdef₀ : ∃ r : C(A₀, B₀), (∀ b, r (ContinuousMap.inclusion hBA₀ b) = b) ∧
      Nonempty (((ContinuousMap.inclusion hBA₀).comp r).HomotopyRel (.id A₀)
        {u : A₀ | u.1 ∈ B₀}) := by
    let eB₀ : B₀ ≃ₜ ↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1}) :=
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun v ↦ ⟨⟨v.1, sphere_subset_closedBall v.2.1⟩, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let r₀ : C(A₀, B₀) := (eB₀.symm : C(_, B₀)).comp
      ((puncturedClosedBallSphereRetraction hy).comp (eA₀ : C(A₀, _)))
    let H₀ := puncturedClosedBallSphereDeformationRetract hy
    refine ⟨r₀, fun b ↦ ?_, ⟨?_⟩⟩
    · exact Subtype.ext (Subtype.ext (congrArg (fun v : ↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \
          {y.1}) ↦ (v : EuclideanSpace ℝ (Fin n)))
        (puncturedClosedBallSphereRetraction_inclusion hy (eB₀ b))))
    · exact
        { toFun := fun p ↦ eA₀.symm (H₀ (p.1, eA₀ p.2))
          continuous_toFun := eA₀.symm.continuous.comp
            (H₀.continuous.comp (continuous_fst.prodMk (eA₀.continuous.comp continuous_snd)))
          map_zero_left := fun a ↦ Subtype.ext (Subtype.ext
            (congrArg (fun v : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1}) ↦
              (v : EuclideanSpace ℝ (Fin n))) (H₀.apply_zero (eA₀ a))))
          map_one_left := fun a ↦ Subtype.ext (Subtype.ext
            (congrArg (fun v : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1}) ↦
              (v : EuclideanSpace ℝ (Fin n))) (H₀.apply_one (eA₀ a))))
          prop' := fun t a ha ↦ by
            have h1 := congrArg (fun v : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1}) ↦
              (v : EuclideanSpace ℝ (Fin n))) (H₀.eq_snd t (x := eA₀ a) ha)
            have h2 : (((ContinuousMap.id _ ) (eA₀ a) :
                ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1})) :
                EuclideanSpace ℝ (Fin n)) =
              ((eA₀ a : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1})) :
                EuclideanSpace ℝ (Fin n)) := rfl
            have h3 : (puncturedClosedBallSphereRetraction hy (eA₀ a) :
                EuclideanSpace ℝ (Fin n)) = (eA₀ a : EuclideanSpace ℝ (Fin n)) :=
              congrArg (fun v : ↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y.1}) ↦
                  (v : EuclideanSpace ℝ (Fin n)))
                (puncturedClosedBallSphereRetraction_inclusion hy ⟨(eA₀ a).1, ha⟩)
            exact Subtype.ext (Subtype.ext (h1.trans (h2.trans h3.symm))) }
  let A₁ : Set (closedCell (C := C) n c) := Subtype.val ⁻¹' (closedCell (C := C) n c \ {x})
  let B₁ : Set (closedCell (C := C) n c) := Subtype.val ⁻¹' (cellFrontier (C := C) n c \ {x})
  have hBA₁ : B₁ ⊆ A₁ :=
    preimage_mono (sdiff_le_sdiff_right (cellFrontier_subset_closedCell n c))
  have hψA : ψ '' A₀ = A₁ := by
    ext z
    simp only [mem_image, A₀, A₁, mem_preimage, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨u, ⟨_, huy⟩, huz⟩ ↦ ?_, fun ⟨_, hzx⟩ ↦ ⟨ψ.symm z, ⟨(ψ.symm z).2, ?_⟩,
        ψ.apply_symm_apply z⟩⟩
    · subst huz
      refine ⟨(ψ u).2, fun hxeq ↦ huy ?_⟩
      exact congrArg Subtype.val (ψ.symm_apply_eq.mpr (Subtype.ext hxeq.symm)).symm
    · intro huy
      exact hzx (congrArg (fun w : closedCell (C := C) n c ↦ (w : X))
        (ψ.symm.injective (Subtype.ext huy)))
  have hψB : ψ '' B₀ = B₁ := by
    ext z
    simp only [mem_image, B₀, B₁, mem_preimage, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨u, ⟨hus, huy⟩, huz⟩ ↦ ?_, fun ⟨hzF, hzx⟩ ↦ ⟨ψ.symm z, ⟨?_, ?_⟩,
        ψ.apply_symm_apply z⟩⟩
    · subst huz
      refine ⟨(RelCWComplex.closedCellHomeomorphEuclidean_mem_cellFrontier_iff n c u).mpr hus,
        fun hxeq ↦ huy ?_⟩
      exact congrArg Subtype.val (ψ.symm_apply_eq.mpr (Subtype.ext hxeq.symm)).symm
    · have hzF' : (ψ (ψ.symm z) : X) ∈ cellFrontier (C := C) n c := by
        rwa [ψ.apply_symm_apply]
      exact (RelCWComplex.closedCellHomeomorphEuclidean_mem_cellFrontier_iff n c _).mp hzF'
    · intro huy
      exact hzx (congrArg (fun w : closedCell (C := C) n c ↦ (w : X))
        (ψ.symm.injective (Subtype.ext huy)))
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := ψ.exists_deformation_of_image_eq hBA₀ hBA₁ hψA hψB hdef₀
  let eA₁ : A₁ ≃ₜ ↥(closedCell (C := C) n c \ {x}) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eB₁ : B₁ ≃ₜ ↥(cellFrontier (C := C) n c \ {x}) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, cellFrontier_subset_closedCell n c v.2.1⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨(eB₁ : C(B₁, _)).comp (r₁.comp (eA₁.symm : C(_, A₁))),
    fun b ↦ Subtype.ext (congrArg (fun w : B₁ ↦ w.1.1) (hr₁ (eB₁.symm b))), ⟨?_⟩⟩
  exact
    { toFun := fun p ↦ eA₁ (H₁ (p.1, eA₁.symm p.2))
      continuous_toFun := eA₁.continuous.comp
        (H₁.continuous.comp (continuous_fst.prodMk (eA₁.symm.continuous.comp continuous_snd)))
      map_zero_left := fun a ↦ Subtype.ext (congrArg (fun w : A₁ ↦ w.1.1)
        (H₁.apply_zero (eA₁.symm a)))
      map_one_left := fun a ↦ Subtype.ext (congrArg (fun w : A₁ ↦ w.1.1)
        (H₁.apply_one (eA₁.symm a)))
      prop' := fun t a ha ↦ by
        have h1 : (H₁ (t, eA₁.symm a) : closedCell (C := C) n c) = (eA₁.symm a).1 :=
          congrArg Subtype.val (H₁.eq_snd t (x := eA₁.symm a) ha)
        have h2 : (r₁ (eA₁.symm a) : closedCell (C := C) n c) = (eA₁.symm a).1 :=
          congrArg Subtype.val (hr₁ ⟨(eA₁.symm a).1, ha⟩)
        exact Subtype.ext (congrArg (fun w : closedCell (C := C) n c ↦ (w : X))
          (h1.trans h2.symm)) }

omit [T2Space X] in
private lemma exists_deformation_closedCell_interior {C : Set X} [CWComplex C]
    [CWComplex.IsRegular C] {n : ℕ} (f : cell C n) {x : X}
    (hxO : x ∈ openCell (C := C) n f) :
    have hsub : cellFrontier (C := C) n f ⊆ closedCell (C := C) n f \ {x} := fun _ hz ↦
      ⟨cellFrontier_subset_closedCell n f hz, fun hzx ↦
        (disjoint_openCell_cellFrontier n f).notMem_of_mem_left hxO (mem_singleton_iff.mp hzx ▸ hz)⟩
    ∃ r : C(↥(closedCell (C := C) n f \ {x}), cellFrontier (C := C) n f),
      (∀ b, r (ContinuousMap.inclusion hsub b) = b) ∧
      Nonempty (((ContinuousMap.inclusion hsub).comp r).HomotopyRel
        (ContinuousMap.id ↥(closedCell (C := C) n f \ {x}))
        {z : ↥(closedCell (C := C) n f \ {x}) | (z : X) ∈ cellFrontier (C := C) n f}) := by
  intro hsub
  let ψ := closedCellHomeomorphEuclidean (C := C) n f
  let x₀ : closedCell (C := C) n f := ⟨x, openCell_subset_closedCell n f hxO⟩
  let y₀ := ψ.symm x₀
  have hy₀ : (y₀ : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := by
    rw [← RelCWComplex.closedCellHomeomorphEuclidean_mem_openCell_iff (C := C) n f y₀,
      ψ.apply_symm_apply]
    exact hxO
  let A₀ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Subtype.val ⁻¹' (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y₀.1})
  let B₀ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hBA₀ : B₀ ⊆ A₀ := preimage_mono (fun z (hz : z ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
    ⟨sphere_subset_closedBall hz, fun hzy ↦ by
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hy1 : ‖y₀.1‖ < 1 := mem_ball_zero_iff.mp hy₀
      rw [mem_singleton_iff.mp hzy] at hz1
      linarith⟩)
  let eA₀ : A₀ ≃ₜ ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y₀.1}) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eB₀ : B₀ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, sphere_subset_closedBall v.2⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hdef₀ : ∃ r : C(A₀, B₀), (∀ b, r (ContinuousMap.inclusion hBA₀ b) = b) ∧
      Nonempty (((ContinuousMap.inclusion hBA₀).comp r).HomotopyRel (.id A₀)
        {u : A₀ | u.1 ∈ B₀}) := by
    let r₀ : C(A₀, B₀) := (eB₀.symm : C(_, B₀)).comp
      ((puncturedClosedBallInteriorRetraction hy₀).comp (eA₀ : C(A₀, _)))
    let H₀ := puncturedClosedBallInteriorDeformationRetract hy₀
    refine ⟨r₀, fun b ↦ ?_, ⟨?_⟩⟩
    · exact Subtype.ext (Subtype.ext (congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (v : EuclideanSpace ℝ (Fin n)))
        (puncturedClosedBallInteriorRetraction_inclusion hy₀ (eB₀ b))))
    · exact
        { toFun := fun p ↦ eA₀.symm (H₀ (p.1, eA₀ p.2))
          continuous_toFun := eA₀.symm.continuous.comp
            (H₀.continuous.comp (continuous_fst.prodMk (eA₀.continuous.comp continuous_snd)))
          map_zero_left := fun a ↦ Subtype.ext (Subtype.ext
            (congrArg (fun v : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y₀.1}) ↦
              (v : EuclideanSpace ℝ (Fin n))) (H₀.apply_zero (eA₀ a))))
          map_one_left := fun a ↦ Subtype.ext (Subtype.ext
            (congrArg (fun v : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y₀.1}) ↦
              (v : EuclideanSpace ℝ (Fin n))) (H₀.apply_one (eA₀ a))))
          prop' := fun t a ha ↦ by
            have h1 := congrArg (fun v : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y₀.1}) ↦
              (v : EuclideanSpace ℝ (Fin n))) (H₀.eq_snd t (x := eA₀ a) ha)
            have h2 : (((ContinuousMap.id _ ) (eA₀ a) :
                ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y₀.1})) :
                EuclideanSpace ℝ (Fin n)) =
              ((eA₀ a : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {y₀.1})) :
                EuclideanSpace ℝ (Fin n)) := rfl
            have h3 : (puncturedClosedBallInteriorRetraction hy₀ (eA₀ a) :
                EuclideanSpace ℝ (Fin n)) = (eA₀ a : EuclideanSpace ℝ (Fin n)) :=
              congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
                  (v : EuclideanSpace ℝ (Fin n)))
                (puncturedClosedBallInteriorRetraction_inclusion hy₀ ⟨(eA₀ a).1, ha⟩)
            exact Subtype.ext (Subtype.ext (h1.trans (h2.trans h3.symm))) }
  let A₁ : Set (closedCell (C := C) n f) := Subtype.val ⁻¹' (closedCell (C := C) n f \ {x})
  let B₁ : Set (closedCell (C := C) n f) := Subtype.val ⁻¹' cellFrontier (C := C) n f
  have hBA₁ : B₁ ⊆ A₁ := preimage_mono hsub
  have hψA : ψ '' A₀ = A₁ := by
    ext z
    simp only [mem_image, A₀, A₁, mem_preimage, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨u, ⟨_, huy⟩, huz⟩ ↦ ?_, fun ⟨_, hzx⟩ ↦ ⟨ψ.symm z, ⟨(ψ.symm z).2, ?_⟩,
        ψ.apply_symm_apply z⟩⟩
    · subst huz
      refine ⟨(ψ u).2, fun hxeq ↦ huy ?_⟩
      exact congrArg Subtype.val (ψ.symm_apply_eq.mpr (Subtype.ext hxeq.symm)).symm
    · intro huy
      exact hzx (congrArg (fun w : closedCell (C := C) n f ↦ (w : X))
        (ψ.symm.injective (Subtype.ext huy)))
  have hψB : ψ '' B₀ = B₁ := by
    ext z
    simp only [mem_image, B₀, B₁, mem_preimage]
    refine ⟨fun ⟨u, hus, huz⟩ ↦ ?_, fun hzF ↦ ⟨ψ.symm z, ?_, ψ.apply_symm_apply z⟩⟩
    · subst huz
      exact (RelCWComplex.closedCellHomeomorphEuclidean_mem_cellFrontier_iff n f u).mpr hus
    · have hzF' : (ψ (ψ.symm z) : X) ∈ cellFrontier (C := C) n f := by
        rwa [ψ.apply_symm_apply]
      exact (RelCWComplex.closedCellHomeomorphEuclidean_mem_cellFrontier_iff n f _).mp hzF'
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := ψ.exists_deformation_of_image_eq hBA₀ hBA₁ hψA hψB hdef₀
  let eA₁ : A₁ ≃ₜ ↥(closedCell (C := C) n f \ {x}) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eB₁ : B₁ ≃ₜ cellFrontier (C := C) n f :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, cellFrontier_subset_closedCell n f v.2⟩, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨(eB₁ : C(B₁, _)).comp (r₁.comp (eA₁.symm : C(_, A₁))),
    fun b ↦ Subtype.ext (congrArg (fun w : B₁ ↦ w.1.1) (hr₁ (eB₁.symm b))), ⟨?_⟩⟩
  exact
    { toFun := fun p ↦ eA₁ (H₁ (p.1, eA₁.symm p.2))
      continuous_toFun := eA₁.continuous.comp
        (H₁.continuous.comp (continuous_fst.prodMk (eA₁.symm.continuous.comp continuous_snd)))
      map_zero_left := fun a ↦ Subtype.ext (congrArg (fun w : A₁ ↦ w.1.1)
        (H₁.apply_zero (eA₁.symm a)))
      map_one_left := fun a ↦ Subtype.ext (congrArg (fun w : A₁ ↦ w.1.1)
        (H₁.apply_one (eA₁.symm a)))
      prop' := fun t a ha ↦ by
        have h1 : (H₁ (t, eA₁.symm a) : closedCell (C := C) n f) = (eA₁.symm a).1 :=
          congrArg Subtype.val (H₁.eq_snd t (x := eA₁.symm a) ha)
        have h2 : (r₁ (eA₁.symm a) : closedCell (C := C) n f) = (eA₁.symm a).1 :=
          congrArg Subtype.val (hr₁ ⟨(eA₁.symm a).1, ha⟩)
        exact Subtype.ext (congrArg (fun w : closedCell (C := C) n f ↦ (w : X))
          (h1.trans h2.symm)) }

theorem openCell_two_notMem_complCellUpper {C : Set X} [CWComplex C]
    [HasCellClosureProperty C] (f : cell C 2) {z : X} (hz : z ∈ openCell (C := C) 2 f) :
    z ∉ (complCellUpperSubcomplex C ⟨2, f⟩ : Set X) := by
  rw [coe_complCellUpperSubcomplex_eq_sdiff]
  rintro ⟨_, hzU⟩
  refine hzU (mem_iUnion₂.mpr ⟨⟨2, f⟩, le_rfl, ?_⟩)
  rw [RelCWComplex.FacePoset.openCell_def]
  exact hz

private lemma complCellUpper_inter_closedCell_three_subset {C : Set X} [CWComplex C]
    [CWComplex.IsRegular C] {f : cell C 2} {x : X} (_hxO : x ∈ openCell (C := C) 2 f)
    {c : cell C 3} (hc : c ∈ incidentVolumes C f) :
    (closedCell (C := C) 3 c \ {x}) ∩
        ((complCellUpperSubcomplex C ⟨2, f⟩ : Set X) ∪ openCell (C := C) 2 f \ {x}) ⊆
      cellFrontier (C := C) 3 c \ {x} := by
  rintro z ⟨⟨hzcl, hzx⟩, hzM⟩
  refine ⟨?_, hzx⟩
  rw [← RelCWComplex.closedCell_diff_openCell 3 c]
  refine ⟨hzcl, fun hzopen ↦ ?_⟩
  rcases hzM with hzK | hzF
  · rw [coe_complCellUpperSubcomplex_eq_sdiff] at hzK
    exact hzK.2 (mem_iUnion₂.mpr ⟨⟨3, c⟩, hc.le,
      by simpa only [RelCWComplex.FacePoset.openCell_def] using hzopen⟩)
  · exact (disjoint_openCell_of_ne (n := 3) (m := 2) (i := c) (j := f) (by simp)).notMem_of_mem_left
      hzopen hzF.1

private lemma cellFrontier_three_sdiff_subset_middle {C : Set X} [CWComplex C]
    [CWComplex.IsRegular C] (_hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m))
    {f : cell C 2} {x : X} (_hxO : x ∈ openCell (C := C) 2 f)
    (c : cell C 3) :
    cellFrontier (C := C) 3 c \ {x} ⊆
      (complCellUpperSubcomplex C ⟨2, f⟩ : Set X) ∪ openCell (C := C) 2 f \ {x} := by
  rintro z ⟨hzF, hzx⟩
  have hzC : z ∈ C := cellFrontier_subset_complex 3 c hzF
  by_cases hz2 : z ∈ openCell (C := C) 2 f
  · exact Or.inr ⟨hz2, hzx⟩
  · refine Or.inl ?_
    rw [coe_complCellUpperSubcomplex_eq_sdiff]
    refine ⟨hzC, fun hzU ↦ ?_⟩
    obtain ⟨e', he'le, hze'⟩ := mem_iUnion₂.mp hzU
    have hze'' : z ∈ openCell (C := C) e'.dim e'.index := by
      simpa only [RelCWComplex.FacePoset.openCell_def] using hze'
    have hzF' : z ∈ (⟨3, c⟩ : FacePoset C).cellFrontier := by
      simpa only [RelCWComplex.FacePoset.cellFrontier_def] using hzF
    rw [cellFrontier_eq_iUnion_openCell] at hzF'
    obtain ⟨e'', he''lt, hze''_in⟩ := mem_iUnion₂.mp hzF'
    have hsig : (⟨e'.dim, e'.index⟩ : Σ d, cell C d) = ⟨e''.dim, e''.index⟩ :=
      eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨z, hze'',
        by simpa only [RelCWComplex.FacePoset.openCell_def] using hze''_in⟩)
    have heq : e' = e'' := RelCWComplex.FacePoset.toSigma.injective
      (by simpa only [RelCWComplex.FacePoset.toSigma_apply] using hsig)
    have hle2 : 2 ≤ e''.dim := RelCWComplex.FacePoset.dim_le_of_le (heq ▸ he'le)
    have hlt3 : e''.dim < 3 := RelCWComplex.FacePoset.dim_lt_of_lt he''lt
    have hdim2 : e''.dim = 2 := by omega
    have heq_f : (⟨2, f⟩ : FacePoset C) = e'' :=
      RelCWComplex.FacePoset.eq_of_le_of_dim_eq (heq ▸ he'le) hdim2.symm
    have hze''_in' : z ∈ openCell (C := C) e''.dim e''.index := by
      simpa only [RelCWComplex.FacePoset.openCell_def] using hze''_in
    exact hz2 (by
      have h1 : openCell (C := C) 2 f = openCell (C := C) e''.dim e''.index := by
        simpa only [RelCWComplex.FacePoset.openCell_def] using congrArg FacePoset.openCell heq_f
      rw [h1]
      exact hze''_in')

private lemma isClosed_complCellUpper_union_openCell_two {C : Set X} [CWComplex C]
    [CWComplex.IsRegular C] (f : cell C 2) :
    IsClosed ((complCellUpperSubcomplex C ⟨2, f⟩ : Set X) ∪ openCell (C := C) 2 f) := by
  let J : ∀ n, Set (cell C n) := fun n ↦
    if hn2 : n = 2 then hn2 ▸ ((complCellUpperSubcomplex C ⟨2, f⟩).I 2 ∪ {f})
    else (complCellUpperSubcomplex C ⟨2, f⟩).I n
  have hsub_n : ∀ m, (complCellUpperSubcomplex C ⟨2, f⟩).I m ⊆ J m := fun m k hk ↦ by
    by_cases hm2 : m = 2
    · subst hm2
      exact Or.inl hk
    · change k ∈ dite (m = 2) _ _
      rw [dite_eq_right]
      · exact hk
      · exact fun h ↦ absurd h hm2
  have hJ : CWComplex.IsCellularClosed C J := by
    rw [CWComplex.isCellularClosed_iff]
    intro n i hi
    rcases eq_or_ne n 2 with rfl | hn2
    · have hi2 : i ∈ (complCellUpperSubcomplex C ⟨2, f⟩).I 2 ∪ {f} := hi
      rcases hi2 with hiK | hif
      · refine ((CWComplex.isCellularClosed_iff.mp (isCellularClosed_complCellUpper C ⟨2, f⟩))
            2 i hiK).trans ?_
        refine iUnion₂_mono fun m _ ↦ ?_
        exact iUnion₂_subset fun j hj ↦ subset_iUnion_of_subset j
          (subset_iUnion_of_subset (hsub_n m hj) Subset.rfl)
      · rw [mem_singleton_iff.mp hif, ← RelCWComplex.FacePoset.cellFrontier_def ⟨2, f⟩,
          cellFrontier_eq_iUnion_openCell]
        refine iUnion₂_subset fun e' he' ↦ ?_
        have hlt2 : e'.dim < 2 := RelCWComplex.FacePoset.dim_lt_of_lt he'
        have hnot : ¬ ((⟨2, f⟩ : FacePoset C) ≤ e') := fun hle ↦ by
          have hle2 : (⟨2, f⟩ : FacePoset C).dim ≤ e'.dim := RelCWComplex.FacePoset.dim_le_of_le hle
          change 2 ≤ e'.dim at hle2
          omega
        refine subset_iUnion_of_subset e'.dim (subset_iUnion_of_subset hlt2
          (subset_iUnion_of_subset e'.index (subset_iUnion_of_subset (hsub_n e'.dim hnot) ?_)))
        rw [RelCWComplex.FacePoset.openCell_def]
    · have hiK : i ∈ (complCellUpperSubcomplex C ⟨2, f⟩).I n := by
        change i ∈ dite (n = 2) _ _ at hi
        rw [dite_eq_right] at hi
        · exact hi
        · exact fun h ↦ absurd h hn2
      refine ((CWComplex.isCellularClosed_iff.mp (isCellularClosed_complCellUpper C ⟨2, f⟩))
          n i hiK).trans ?_
      refine iUnion₂_mono fun m _ ↦ ?_
      exact iUnion₂_subset fun j hj ↦ subset_iUnion_of_subset j
        (subset_iUnion_of_subset (hsub_n m hj) Subset.rfl)
  let E : Subcomplex C := RelCWComplex.Subcomplex.ofIsCellularClosed hJ
  have hEeq :
      (E : Set X) = (complCellUpperSubcomplex C ⟨2, f⟩ : Set X) ∪ openCell (C := C) 2 f := by
    change (RelCWComplex.Subcomplex.ofIsCellularClosed hJ : Set X) = _
    rw [CWComplex.Subcomplex.coe_ofIsCellularClosed, complCellUpperSubcomplex_def]
    refine subset_antisymm ?_ ?_
    · refine iUnion₂_subset fun m j ↦ ?_
      by_cases hm2 : m = 2
      · subst hm2
        have hj2 : j.1 ∈ (complCellUpperSubcomplex C ⟨2, f⟩).I 2 ∪ {f} := j.2
        rcases hj2 with hjK | hjf
        · exact subset_union_of_subset_left
            (subset_iUnion_of_subset 2 (subset_iUnion_of_subset
              (⟨j.1, hjK⟩ : (complCellUpperSubcomplex C ⟨2, f⟩).I 2)
              (by exact Subset.rfl))) _
        · rw [mem_singleton_iff.mp hjf]
          exact subset_union_right
      · have hjK : j.1 ∈ (complCellUpperSubcomplex C ⟨2, f⟩).I m := by
          have h := j.2
          change j.1 ∈ dite (m = 2) _ _ at h
          rw [dite_eq_right] at h
          · exact h
          · exact fun h' ↦ absurd h' hm2
        exact subset_union_of_subset_left
          (subset_iUnion_of_subset m (subset_iUnion_of_subset
            (⟨j.1, hjK⟩ : (complCellUpperSubcomplex C ⟨2, f⟩).I m) (by exact Subset.rfl))) _
    · refine union_subset (iUnion₂_subset fun m j ↦ ?_) ?_
      · exact subset_iUnion_of_subset m (subset_iUnion_of_subset
          (⟨j.1, hsub_n m j.2⟩ : J m) (by exact Subset.rfl))
      · exact subset_iUnion_of_subset 2
          (subset_iUnion_of_subset (⟨f, Or.inr rfl⟩ : J 2) (by exact Subset.rfl))
  exact hEeq ▸ E.closed

private lemma exists_deformation_retract_complCellUpper_of_cellDim_le_three {C : Set X}
    [CWComplex C] [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) {f : cell C 2} {x : X}
    (hxO : x ∈ openCell (C := C) 2 f) :
    let K_other : Set X := complCellUpperSubcomplex C ⟨2, f⟩
    have hsub : K_other ⊆ C \ {x} := fun _ hz ↦
      ⟨(complCellUpperSubcomplex C ⟨2, f⟩).subset_complex hz, fun hzx ↦
        openCell_two_notMem_complCellUpper f (mem_singleton_iff.mp hzx ▸ hxO) hz⟩
    ∃ r : C(↥(C \ {x}), K_other),
      (∀ s, r (ContinuousMap.inclusion hsub s) = s) ∧
      Nonempty (((ContinuousMap.inclusion hsub).comp r).HomotopyRel
        (ContinuousMap.id ↥(C \ {x})) {z : ↥(C \ {x}) | (z : X) ∈ K_other}) := by
  intro K_other hsub
  classical
  let T : Set X := C \ {x}
  let M : Set X := K_other ∪ openCell (C := C) 2 f \ {x}
  have hKM : K_other ⊆ M := subset_union_left
  have hMT : M ⊆ T := by
    rintro z (hzK | ⟨hz2, hzx⟩)
    · exact hsub hzK
    · exact ⟨openCell_subset_complex 2 f hz2, hzx⟩
  have h_fin3 : _root_.Finite (cell C 3) := RelCWComplex.FiniteType.finite_cell 3
  have h_fin_inc : _root_.Finite (incidentVolumes C f) := Subtype.finite
  have hM_eq : Subtype.val ⁻¹' M = (Subtype.val ⁻¹' (K_other ∪ openCell (C := C) 2 f) : Set T) := by
    ext z
    simp only [mem_preimage, mem_union, mem_sdiff, mem_singleton_iff, M]
    exact ⟨fun h ↦ h.elim Or.inl (fun ⟨hz2, _⟩ ↦ Or.inr hz2),
      fun h ↦ h.elim Or.inl (fun hz2 ↦ Or.inr ⟨hz2, z.2.2⟩)⟩
  have hM_closed : IsClosed (Subtype.val ⁻¹' M : Set T) := by
    rw [hM_eq]
    exact (isClosed_complCellUpper_union_openCell_two f).preimage continuous_subtype_val
  have hK_closed : IsClosed (Subtype.val ⁻¹' K_other : Set M) :=
    (complCellUpperSubcomplex C ⟨2, f⟩).closed.preimage continuous_subtype_val
  -- Step 1: Deform `T = C \ {x}` onto `M = K_other ∪ (openCell 2 f \ {x})`.
  have hdef₁ : ∃ r₁ : C(T, M), (∀ m, r₁ (ContinuousMap.inclusion hMT m) = m) ∧
      Nonempty (((ContinuousMap.inclusion hMT).comp r₁).HomotopyRel (.id T)
        {z : T | (z : X) ∈ M}) := by
    let ι := incidentVolumes C f
    let A : ι → Set X := fun c ↦ closedCell (C := C) 3 c.1 \ {x}
    let B : ι → Set X := fun c ↦ cellFrontier (C := C) 3 c.1 \ {x}
    have hBA : ∀ c, B c ⊆ A c := fun c _ hz ↦ ⟨cellFrontier_subset_closedCell 3 c.1 hz.1, hz.2⟩
    have hBS : ∀ c, B c ⊆ M := fun c ↦ cellFrontier_three_sdiff_subset_middle hdim hxO c.1
    have hAT : ∀ c, A c ⊆ T := fun c _ hz ↦ ⟨closedCell_subset_complex 3 c.1 hz.1, hz.2⟩
    have hcov : T ⊆ M ∪ ⋃ c, A c := by
      rintro z ⟨hzC, hzx⟩
      by_cases hzM : z ∈ M
      · exact Or.inl hzM
      · refine Or.inr ?_
        have hnotK : z ∉ K_other := fun h ↦ hzM (Or.inl h)
        rw [show K_other = (complCellUpperSubcomplex C ⟨2, f⟩ : Set X) from rfl,
          coe_complCellUpperSubcomplex_eq_sdiff] at hnotK
        have hzU : z ∈ ⋃ (e : FacePoset C) (_ : ⟨2, f⟩ ≤ e), e.openCell := by
          by_contra hnotU
          exact hnotK ⟨hzC, hnotU⟩
        obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hzU
        have hze' : z ∈ openCell (C := C) e.dim e.index := by
          simpa only [RelCWComplex.FacePoset.openCell_def] using hze
        have hdim_e : e.dim < 4 := by
          by_contra hge
          exact (hdim e.dim (not_lt.mp hge)).false e.index
        have hle2 : 2 ≤ e.dim := RelCWComplex.FacePoset.dim_le_of_le he
        rcases (show e.dim = 2 ∨ e.dim = 3 by omega) with h2 | h3
        · have heq : (⟨2, f⟩ : FacePoset C) = e :=
            RelCWComplex.FacePoset.eq_of_le_of_dim_eq he h2.symm
          have hz2 : z ∈ openCell (C := C) 2 f := by
            have h1 : openCell (C := C) 2 f = openCell (C := C) e.dim e.index := by
              simpa only [RelCWComplex.FacePoset.openCell_def] using congrArg FacePoset.openCell heq
            rw [h1]
            exact hze'
          exact (hzM (Or.inr ⟨hz2, hzx⟩)).elim
        · cases e with
          | mk d idx =>
            dsimp at h3
            subst h3
            have hc : idx ∈ incidentVolumes C f := by
              rw [mem_incidentVolumes_iff]
              exact lt_of_le_of_ne he fun h ↦ by
                have hd := congrArg RelCWComplex.FacePoset.dim h
                norm_num at hd
            refine mem_iUnion.mpr ⟨⟨idx, hc⟩, ?_, hzx⟩
            exact openCell_subset_closedCell 3 idx hze'
    have hA_closed : ∀ c, IsClosed (Subtype.val ⁻¹' A c : Set T) := by
      intro c
      have hAeq : Subtype.val ⁻¹' A c = (Subtype.val ⁻¹' closedCell (C := C) 3 c.1 : Set T) := by
        ext z
        simp only [mem_preimage, mem_sdiff, mem_singleton_iff, A]
        exact ⟨And.left, fun hzcl ↦ ⟨hzcl, z.2.2⟩⟩
      rw [hAeq]
      exact RelCWComplex.isClosed_closedCell.preimage continuous_subtype_val
    have hAS : ∀ c, A c ∩ M ⊆ B c := fun c ↦
      complCellUpper_inter_closedCell_three_subset hxO c.2
    have hAA : ∀ ⦃c₁ c₂ : ι⦄, c₁ ≠ c₂ → A c₁ ∩ A c₂ ⊆ M := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hne z ⟨⟨hz₁, hzx⟩, ⟨hz₂, _⟩⟩
      by_cases h1 : z ∈ openCell (C := C) 3 c₁
      · have hnot3₂ : z ∉ openCell (C := C) 3 c₂ := fun h2 ↦
          hne (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp
            (eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨z, h1, h2⟩))).2))
        have hF₂ : z ∈ cellFrontier (C := C) 3 c₂ := by
          rw [← RelCWComplex.closedCell_diff_openCell 3 c₂]
          exact ⟨hz₂, hnot3₂⟩
        exact hBS ⟨c₂, hc₂⟩ ⟨hF₂, hzx⟩
      · have hF₁ : z ∈ cellFrontier (C := C) 3 c₁ := by
          rw [← RelCWComplex.closedCell_diff_openCell 3 c₁]
          exact ⟨hz₁, h1⟩
        exact hBS ⟨c₁, hc₁⟩ ⟨hF₁, hzx⟩
    have hdef_c : ∀ c : ι, ∃ r : C(↥(A c), ↥(B c)),
        (∀ b, r (ContinuousMap.inclusion (hBA c) b) = b) ∧
        Nonempty (((ContinuousMap.inclusion (hBA c)).comp r).HomotopyRel
          (ContinuousMap.id ↥(A c)) {z : ↥(A c) | (z : X) ∈ B c}) := fun c ↦
      exists_deformation_closedCell_sphere c.1 (by
        have hxF' : x ∈ (⟨3, c.1⟩ : FacePoset C).cellFrontier :=
          RelCWComplex.FacePoset.lt_iff_openCell_subset_cellFrontier.mp c.2
            (by simpa only [RelCWComplex.FacePoset.openCell_def] using hxO)
        simpa only [RelCWComplex.FacePoset.cellFrontier_def] using hxF')
    exact exists_deformation_retract_of_finite_closed_cover hMT hBA hBS hAT hcov hM_closed hA_closed
      hAS hAA hdef_c
  -- Step 2: Deform `M = K_other ∪ (openCell 2 f \ {x})` onto `K_other`.
  have hdef₂ : ∃ r₂ : C(M, K_other), (∀ k, r₂ (ContinuousMap.inclusion hKM k) = k) ∧
      Nonempty (((ContinuousMap.inclusion hKM).comp r₂).HomotopyRel (.id M)
        {z : M | (z : X) ∈ K_other}) := by
    let A : Unit → Set X := fun _ ↦ closedCell (C := C) 2 f \ {x}
    let B : Unit → Set X := fun _ ↦ cellFrontier (C := C) 2 f
    have hBA : ∀ i, B i ⊆ A i := fun _ z hz ↦ ⟨cellFrontier_subset_closedCell 2 f hz, fun hzx ↦
      (disjoint_openCell_cellFrontier 2 f).notMem_of_mem_left hxO (mem_singleton_iff.mp hzx ▸ hz)⟩
    have hBS : ∀ i, B i ⊆ K_other := fun _ z hz ↦ by
      change z ∈ (complCellUpperSubcomplex C ⟨2, f⟩ : Set X)
      rw [coe_complCellUpperSubcomplex_eq_sdiff]
      refine ⟨cellFrontier_subset_complex 2 f hz, fun hzU ↦ ?_⟩
      obtain ⟨e', he'le, hze'⟩ := mem_iUnion₂.mp hzU
      have hzF' : z ∈ (⟨2, f⟩ : FacePoset C).cellFrontier := by
        simpa only [RelCWComplex.FacePoset.cellFrontier_def] using hz
      rw [cellFrontier_eq_iUnion_openCell] at hzF'
      obtain ⟨e'', he''lt, hze''⟩ := mem_iUnion₂.mp hzF'
      have hsig : (⟨e'.dim, e'.index⟩ : Σ d, cell C d) = ⟨e''.dim, e''.index⟩ :=
        eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨z,
          by simpa only [RelCWComplex.FacePoset.openCell_def] using hze',
          by simpa only [RelCWComplex.FacePoset.openCell_def] using hze''⟩)
      have heq : e' = e'' := RelCWComplex.FacePoset.toSigma.injective
        (by simpa only [RelCWComplex.FacePoset.toSigma_apply] using hsig)
      have hle2 : 2 ≤ e''.dim := RelCWComplex.FacePoset.dim_le_of_le (heq ▸ he'le)
      have hlt2 : e''.dim < 2 := RelCWComplex.FacePoset.dim_lt_of_lt he''lt
      omega
    have hAT : ∀ i, A i ⊆ M := fun _ z ⟨hzcl, hzx⟩ ↦ by
      rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hzcl
      rcases hzcl with hzF | hzO
      · exact Or.inl (hBS () hzF)
      · exact Or.inr ⟨hzO, hzx⟩
    have hcov : M ⊆ K_other ∪ ⋃ i, A i := by
      rintro z (hzK | ⟨hz2, hzx⟩)
      · exact Or.inl hzK
      · exact Or.inr (mem_iUnion.mpr ⟨(), openCell_subset_closedCell 2 f hz2, hzx⟩)
    have hA_closed : ∀ i, IsClosed (Subtype.val ⁻¹' A i : Set M) := fun _ ↦ by
      have hAeq : Subtype.val ⁻¹' A () =
          (Subtype.val ⁻¹' closedCell (C := C) 2 f : Set M) := by
        ext z
        simp only [mem_preimage, mem_sdiff, mem_singleton_iff, A]
        exact ⟨And.left, fun hzcl ↦ ⟨hzcl, (hMT z.2).2⟩⟩
      rw [hAeq]
      exact RelCWComplex.isClosed_closedCell.preimage continuous_subtype_val
    have hAS : ∀ i, A i ∩ K_other ⊆ B i := fun _ z ⟨⟨hzcl, _⟩, hzK⟩ ↦ by
      change z ∈ cellFrontier (C := C) 2 f
      rw [← RelCWComplex.closedCell_diff_openCell 2 f]
      exact ⟨hzcl, fun hzO ↦ openCell_two_notMem_complCellUpper f hzO hzK⟩
    have hAA : ∀ ⦃i j : Unit⦄, i ≠ j → A i ∩ A j ⊆ K_other := fun _ _ h ↦ (h rfl).elim
    have hdef_f : ∀ i : Unit, ∃ r : C(↥(A i), ↥(B i)),
        (∀ b, r (ContinuousMap.inclusion (hBA i) b) = b) ∧
        Nonempty (((ContinuousMap.inclusion (hBA i)).comp r).HomotopyRel
          (ContinuousMap.id ↥(A i)) {z : ↥(A i) | (z : X) ∈ B i}) := fun _ ↦
      exists_deformation_closedCell_interior f hxO
    exact exists_deformation_retract_of_finite_closed_cover hKM hBA hBS hAT hcov hK_closed hA_closed
      hAS hAA hdef_f
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := hdef₁
  obtain ⟨r₂, hr₂, ⟨H₂⟩⟩ := hdef₂
  have e₁ : range (ContinuousMap.inclusion hMT) = {z : T | (z : X) ∈ M} := range_inclusion hMT
  have e₂ : range (ContinuousMap.inclusion hKM) = {z : M | (z : X) ∈ K_other} :=
    range_inclusion hKM
  have hX1 : (ContinuousMap.id T).HomotopicRel ((ContinuousMap.inclusion hMT).comp r₁)
      (range (ContinuousMap.inclusion hMT)) := by
    rw [e₁]
    exact ⟨H₁.symm⟩
  have hX2 : (ContinuousMap.id M).HomotopicRel ((ContinuousMap.inclusion hKM).comp r₂)
      (range (ContinuousMap.inclusion hKM)) := by
    rw [e₂]
    exact ⟨H₂.symm⟩
  obtain ⟨H⟩ := ContinuousMap.HomotopicRel.comp_retractions hX1 hX2 hr₁
  have er : range ((ContinuousMap.inclusion hMT).comp (ContinuousMap.inclusion hKM)) =
      {z : T | (z : X) ∈ K_other} := by
    ext z
    refine ⟨?_, fun hzK ↦ ⟨⟨z.1, hzK⟩, Subtype.ext rfl⟩⟩
    rintro ⟨w, hw⟩
    rw [← hw]
    exact w.2
  rw [er] at H
  refine ⟨r₂.comp r₁, fun s ↦ ?_, ⟨H.symm⟩⟩
  · have hm : ContinuousMap.inclusion hsub s =
        ContinuousMap.inclusion hMT (ContinuousMap.inclusion hKM s) := Subtype.ext rfl
    rw [hm, ContinuousMap.comp_apply, hr₁, hr₂]

/-- **Homotopy equivalence from the upper-ideal complement to the punctured complex**: for a
finite Hausdorff regular CW complex `C` with cells of dimension at most `3`, a `2`-cell `f`, and
a point `x ∈ openCell 2 f`, the inclusion `complCellUpperSubcomplex C ⟨2, f⟩ ↪ C \ {x}` is a
homotopy equivalence. -/
def complCellUpperSubcomplexHomotopyEquiv {C : Set X} [CWComplex C] [CWComplex.IsRegular C]
    [RelCWComplex.Finite C] (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m))
    {f : cell C 2} {x : X} (hxO : x ∈ openCell (C := C) 2 f) :
    ContinuousMap.HomotopyEquiv (complCellUpperSubcomplex C ⟨2, f⟩) ↥(C \ {x}) := by
  let hsub : (complCellUpperSubcomplex C ⟨2, f⟩ : Set X) ⊆ C \ {x} := fun z hz ↦
    ⟨(complCellUpperSubcomplex C ⟨2, f⟩).subset_complex hz, fun hzx ↦
      openCell_two_notMem_complCellUpper f (mem_singleton_iff.mp hzx ▸ hxO) hz⟩
  have hex := exists_deformation_retract_complCellUpper_of_cellDim_le_three hdim hxO
  exact ContinuousMap.HomotopyEquiv.ofRetraction hsub hex.choose hex.choose_spec.1
    hex.choose_spec.2.some.toHomotopy

@[simp]
theorem complCellUpperSubcomplexHomotopyEquiv_toFun {C : Set X} [CWComplex C]
    [CWComplex.IsRegular C] [RelCWComplex.Finite C] (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m))
    {f : cell C 2} {x : X} (hxO : x ∈ openCell (C := C) 2 f)
    (z : complCellUpperSubcomplex C ⟨2, f⟩) :
    (complCellUpperSubcomplexHomotopyEquiv hdim hxO z : X) = z.1 := by
  rw [complCellUpperSubcomplexHomotopyEquiv]
  exact ContinuousMap.HomotopyEquiv.coe_ofRetraction_apply _ _ _ _ z

/-- **Relative homology of `(C, K_other)` agrees with local homology at `x ∈ openCell 2 f`**:
for a finite Hausdorff regular CW complex `C` of dimension at most `3` and `x ∈ openCell 2 f`,
the inclusion of pairs `(C, complCellUpperSubcomplex C ⟨2, f⟩) ⟶ (C, C \ {x})` induces
isomorphisms on relative singular homology in every degree `k`. -/
theorem singularHomologyComplCellUpper_isIso {C : Set X} [CWComplex C] [CWComplex.IsRegular C]
    [RelCWComplex.Finite C] (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m))
    {f : cell C 2} {x : X} (hxO : x ∈ openCell (C := C) 2 f)
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) (B := Subtype.val ⁻¹'
        (complCellUpperSubcomplex C ⟨2, f⟩ : Set X))
        (B' := ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ : Set (TopCat.of C)))
        fun _ hz hzx ↦ openCell_two_notMem_complCellUpper f
          (congrArg Subtype.val hzx ▸ hxO) hz) R k) := by
  let S : Set (TopCat.of C) := Subtype.val ⁻¹' (complCellUpperSubcomplex C ⟨2, f⟩ : Set X)
  let N : Set (TopCat.of C) := {⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ
  have hSN : Set.MapsTo (𝟙 (TopCat.of C)) S N := fun z hz hzx ↦
    openCell_two_notMem_complCellUpper f (congrArg Subtype.val hzx ▸ hxO) hz
  let e := complCellUpperSubcomplexHomotopyEquiv hdim hxO
  let e_sub : (complCellUpperSubcomplex C ⟨2, f⟩ : Set X) ≃ₜ S :=
    { toFun := fun z ↦ ⟨⟨z.1, (complCellUpperSubcomplex C ⟨2, f⟩).subset_complex z.2⟩, z.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e_punct : ↥(C \ {x}) ≃ₜ N :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun h ↦ z.2.2 (congrArg Subtype.val h)⟩
      invFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let hfst (m : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) hSN))) R m) := by
    have hfst_id : TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) hSN) = 𝟙 _ :=
      TopPair.ofSubsetMap_fst (𝟙 (TopCat.of C)) hSN
    have : IsIso (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) hSN)) := by
      rw [hfst_id]
      exact IsIso.id _
    infer_instance
  let hsnd (m : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) hSN))) R m) := by
    let eSN : ContinuousMap.HomotopyEquiv S N :=
      e_sub.symm.toHomotopyEquiv.trans (e.trans e_punct.toHomotopyEquiv)
    have heq : (TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) hSN) : TopCat.of S ⟶
        TopCat.of N) = TopCat.ofHom eSN.toFun := by
      ext z
      refine Subtype.ext (Subtype.ext ?_)
      have hz1 : ((TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) hSN) z :
          (TopPair.ofSubset N).snd).1 : C).1 = z.1.1 :=
        congrArg Subtype.val (TopPair.ofSubsetMap_snd_apply (𝟙 (TopCat.of C)) hSN z)
      have hz2 : ((eSN.toFun z : N).1 : C).1 = z.1.1 :=
        complCellUpperSubcomplexHomotopyEquiv_toFun hdim hxO (e_sub.symm z)
      exact hz1.trans hz2.symm
    have h_iso := (eSN.singularHomologyIso R m).isIso_hom
    rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] at h_iso
    change IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eSN.toFun)) R m) at h_iso
    rw [heq]
    exact h_iso
  exact TopPair.isIso_singularHomologyMap_of_isIso R _ k (hfst k) (hsnd k) (fun m _ ↦ hfst m)
    fun m _ ↦ hsnd m

end UpperIdealComplement

end Topology.CWComplex

