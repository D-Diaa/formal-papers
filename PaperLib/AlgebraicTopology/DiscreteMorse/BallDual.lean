module

public import PaperLib.AlgebraicTopology.Cellular.IncidenceIntegrality
public import PaperLib.AlgebraicTopology.DiscreteMorse.BallComplex

import TauCeti.AlgebraicTopology.Cellular.Augmentation
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Regular Ball CW Face Incidence, Dual Multigraphs, and Coboundary Ranks

This module builds on `PaperLib.AlgebraicTopology.DiscreteMorse.BallComplex` to establish the
face-incidence bounds, exterior-augmented dual-multigraph connectivity, Euler identity, and
cellular coboundary rank formulas for regular $3$-ball CW complexes:

1. **Regular finite $3$-ball CW complexes and face-volume incidence**
   (`\label{def:dm-regular-ball-complex}`, `\label{thm:dm-face-degree-two}`):
   - Nonemptiness of $0$-cells and $3$-cells (`nonempty_cell_zero_of_homeomorph_disk`,
     `nonempty_cell_three_of_homeomorph_disk`).
   - Sharp face-incidence bounds `1 ≤ (incidentVolumes C f).ncard ≤ 2`
     (`one_le_ncard_incidentVolumes`, `ncard_incidentVolumes_le_two`) and exact topological
     characterizations of boundary faces (`ncard = 1`) and interior faces (`ncard = 2`).
2. **Dual multigraph connectedness, Euler identity, and coboundary ranks**
   (`\label{thm:dm-dual-multigraph-connected}`, `\label{thm:dm-ball-homology-ranks}`):
   - Complete dual multigraph `Topology.CWComplex.dualMultigraph` with exterior vertex `none` and
     volume vertices `some c`, proved connected (`Topology.CWComplex.connected_dualMultigraph`) via
     $\mathbb{Z}/2\mathbb{Z}$ cellular homology.
   - Alternating cell-count Euler identity `Topology.CWComplex.cwEulerChar_ball`
     (`V - E + F - T = 1`), exactness of `TauCeti.cellularCoboundary` in positive degrees,
     surjectivity of `δ²`, and exact `Module.finrank` formulas for `range δ²`, `range δ¹`, and
     `range δ⁰` over any field.

## Main declarations

- `Topology.CWComplex.nonempty_cell_zero_of_homeomorph_disk`,
  `Topology.CWComplex.nonempty_cell_three_of_homeomorph_disk`,
  `Topology.CWComplex.one_le_ncard_incidentVolumes`,
  `Topology.CWComplex.ncard_incidentVolumes_le_two`,
  `Topology.CWComplex.ncard_incidentVolumes_eq_one_iff`,
  `Topology.CWComplex.ncard_incidentVolumes_eq_two_iff`,
  `Topology.CWComplex.isBoundaryFace_iff_openCell_subset`,
  `Topology.CWComplex.isInteriorFace_iff_openCell_subset`
- `Topology.CWComplex.dualMultigraph`,
  `Topology.CWComplex.connected_dualMultigraph`,
  `Topology.CWComplex.cwEulerChar_ball`,
  `Topology.CWComplex.exact_cellularCoboundary_ball`,
  `Topology.CWComplex.exact_cellularCoboundary_zero_one_ball`,
  `Topology.CWComplex.exact_cellularCoboundary_one_two_ball`,
  `Topology.CWComplex.surjective_cellularCoboundary_two_ball`,
  `Topology.CWComplex.finrank_range_cellularCoboundary_two_ball`,
  `Topology.CWComplex.finrank_range_cellularCoboundary_one_ball`,
  `Topology.CWComplex.finrank_range_cellularCoboundary_zero_ball`
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open scoped RealInnerProductSpace Graph

universe w v u

namespace Topology.CWComplex

/-! ### 1. Regular 3-Ball CW Complexes and Face-Volume Incidence -/

section RelativeSubcomplexCellular

private def complexBasePairToSubsetPreimageIso {X : Type w} [TopologicalSpace X] [T2Space X]
    {E : Set X} (C' : Set X) [RelCWComplex C' E] :
    TauCeti.complexBasePair C' ≅ TopPair.ofSubset (Subtype.val ⁻¹' E : Set (TopCat.of C')) := by
  let f : TauCeti.complexBasePair C' ⟶
      TopPair.ofSubset (Subtype.val ⁻¹' E : Set (TopCat.of C')) :=
    TopPair.ofHom (𝟙 (TopCat.of C'))
      (TopCat.ofHom ⟨fun z ↦ ⟨⟨z.1, (RelCWComplex.skeletonLT C' 0).subset_complex z.2⟩, by
          have hz : (z.1 : X) ∈ ((RelCWComplex.skeletonLT C' (0 : ℕ∞) : Subcomplex C') : Set X) :=
            z.2
          have h0 : ((RelCWComplex.skeletonLT C' (0 : ℕ∞) : Subcomplex C') : Set X) = E :=
            RelCWComplex.skeletonLT_zero_eq_base
          exact h0.subset hz⟩,
        Continuous.subtype_mk
          (continuous_subtype_val.subtype_mk (fun z ↦ (RelCWComplex.skeletonLT C' 0).subset_complex
            z.2))
          (fun z ↦ by
            have hz : (z.1 : X) ∈ ((RelCWComplex.skeletonLT C' (0 : ℕ∞) : Subcomplex C') : Set X) :=
              z.2
            have h0 : ((RelCWComplex.skeletonLT C' (0 : ℕ∞) : Subcomplex C') : Set X) = E :=
              RelCWComplex.skeletonLT_zero_eq_base
            exact h0.subset hz)⟩)
      (by ext z; rfl)
  have : IsIso (TopPair.Hom.fst f) := IsIso.id _
  have hsurj : Function.Surjective (TopPair.Hom.snd f) := fun z ↦
    ⟨⟨z.1.1, show (z.1 : X) ∈ (RelCWComplex.skeletonLT C' (0 : ℕ∞) : Set X) by
        rw [RelCWComplex.skeletonLT_zero_eq_base]
        exact z.2⟩,
      Subtype.ext (Subtype.ext rfl)⟩
  exact @asIso _ _ _ _ f (TopPair.isIso_of_isIso_fst_of_surjective_snd f hsurj)

private def relCellularToSubsetPreimageHomologyIso {X : Type w} [TopologicalSpace X] [T2Space X]
    {E : Set X} (C' : Set X) [RelCWComplex C' E]
    (R : Type w) [CommRing R] (k : ℕ) :
    (TauCeti.cellularChainComplex C' (ModuleCat.of R R)).homology k ≅
      (TopPair.ofSubset (Subtype.val ⁻¹' E : Set (TopCat.of C'))).singularHomology
        (ModuleCat.of R R) k :=
  TauCeti.cellularSingularHomologyIso C' (ModuleCat.of R R) k ≪≫
    (SSetPair.homologyFunctor (ModuleCat.of R R) k).mapIso
      (TopPair.toSSetPair.mapIso (complexBasePairToSubsetPreimageIso C'))

private lemma relCellularHomologyTwoIsoOfUnique {X : Type w} [TopologicalSpace X] [T2Space X]
    {E : Set X} (C' : Set X) [RelCWComplex C' E]
    (R : Type w) [CommRing R] [IsEmpty (cell C' 1)] [IsEmpty (cell C' 3)] [Unique (cell C' 2)] :
    Nonempty ((TauCeti.cellularChainComplex C' (ModuleCat.of R R)).homology 2 ≅
      ModuleCat.of R R) := by
  let M := ModuleCat.of R R
  let KC := TauCeti.cellularChainComplex C' M
  have hZ1 : IsZero (KC.X 1) := by
    rw [TauCeti.cellularChainComplex_X]
    exact TauCeti.isZero_cellularChainGroup C' 1 M
  have hZ3 : IsZero (KC.X 3) := by
    rw [TauCeti.cellularChainComplex_X]
    exact TauCeti.isZero_cellularChainGroup C' 3 M
  have hd_in : (KC.sc' 3 2 1).f = 0 := hZ3.eq_of_src _ _
  have hd_out : (KC.sc' 3 2 1).g = 0 := hZ1.eq_of_tgt _ _
  have hb_iso : KC.X 2 ≅ M :=
    eqToIso (TauCeti.cellularChainComplex_X C' M 2) ≪≫
      (TauCeti.cellularChainBasis C' R 2).repr.toModuleIso ≪≫
      (Finsupp.uniqueLinearEquiv R R (default : cell C' 2)).toModuleIso
  exact ⟨KC.homologyIsoSc' 3 2 1 (by simp) (by simp) ≪≫
    (KC.sc' 3 2 1).asIsoHomologyι hd_out ≪≫
    (KC.sc' 3 2 1).moduleCatOpcyclesIso ≪≫
    (Submodule.quotEquivOfEqBot _ (LinearMap.range_eq_bot.2
      (congrArg ModuleCat.Hom.hom hd_in))).toModuleIso ≪≫ hb_iso⟩

private lemma relCellularHomologyThreeFinrankGe {X : Type w} [TopologicalSpace X] [T2Space X]
    {E : Set X} (C' : Set X) [RelCWComplex C' E]
    (R : Type w) [Field R] [IsEmpty (cell C' 4)] [Unique (cell C' 2)] [_root_.Finite (cell C' 3)]
    (hcard : 3 ≤ Nat.card (cell C' 3)) :
    2 ≤ Module.finrank R ((TauCeti.cellularChainComplex C' (ModuleCat.of R R)).homology 3) := by
  let M := ModuleCat.of R R
  let KC := TauCeti.cellularChainComplex C' M
  have hZ4 : IsZero (KC.X 4) := by
    rw [TauCeti.cellularChainComplex_X]
    exact TauCeti.isZero_cellularChainGroup C' 4 M
  have hd_in : (KC.sc' 4 3 2).f = 0 := hZ4.eq_of_src _ _
  have hH3_iso : KC.homology 3 ≅ ModuleCat.of R (LinearMap.ker (KC.sc' 4 3 2).g.hom) :=
    KC.homologyIsoSc' 4 3 2 (by simp) (by simp) ≪≫
      ((KC.sc' 4 3 2).asIsoHomologyπ hd_in).symm ≪≫
      (KC.sc' 4 3 2).moduleCatCyclesIso
  have hfin3 : Module.Finite R (KC.sc' 4 3 2).X₂ := TauCeti.finite_cellularChainComplex_X C' M 3
  have hfin2 : Module.Finite R (KC.sc' 4 3 2).X₃ := TauCeti.finite_cellularChainComplex_X C' M 2
  have hrk3 : Module.finrank R (KC.sc' 4 3 2).X₂ = Nat.card (cell C' 3) := by
    change Module.finrank R (KC.X 3) = _
    rw [TauCeti.finrank_cellularChainComplex_X, Module.finrank_self, mul_one]
  have hrk2 : Module.finrank R (KC.sc' 4 3 2).X₃ = 1 := by
    change Module.finrank R (KC.X 2) = 1
    rw [TauCeti.finrank_cellularChainComplex_X, Module.finrank_self, mul_one, Nat.card_unique]
  have h_rn : Module.finrank R (LinearMap.range (KC.sc' 4 3 2).g.hom) +
      Module.finrank R (LinearMap.ker (KC.sc' 4 3 2).g.hom) =
      Module.finrank R (KC.sc' 4 3 2).X₂ :=
    LinearMap.finrank_range_add_finrank_ker (KC.sc' 4 3 2).g.hom
  have h_le1 : Module.finrank R (LinearMap.range (KC.sc' 4 3 2).g.hom) ≤ 1 := by
    have hle := Submodule.finrank_le (LinearMap.range (KC.sc' 4 3 2).g.hom)
    rwa [hrk2] at hle
  have h_eq : Module.finrank R ((TauCeti.cellularChainComplex C' (ModuleCat.of R R)).homology 3) =
      Module.finrank R (LinearMap.ker (KC.sc' 4 3 2).g.hom) :=
    hH3_iso.toLinearEquiv.finrank_eq
  rw [h_eq]
  omega

private lemma relCellularHomologyThreeFinrankEq {X : Type w} [TopologicalSpace X] [T2Space X]
    {E : Set X} (C' : Set X) [RelCWComplex C' E]
    (R : Type w) [Field R] [IsEmpty (cell C' 4)] [Unique (cell C' 2)] [_root_.Finite (cell C' 3)]
    (c₀ : cell C' 3) (hunit : IsUnit (TauCeti.cellularIncidence C' R 2 default c₀)) :
    Module.finrank R ((TauCeti.cellularChainComplex C' (ModuleCat.of R R)).homology 3) + 1 =
      Nat.card (cell C' 3) := by
  let M := ModuleCat.of R R
  let KC := TauCeti.cellularChainComplex C' M
  have hZ4 : IsZero (KC.X 4) := by
    rw [TauCeti.cellularChainComplex_X]
    exact TauCeti.isZero_cellularChainGroup C' 4 M
  have hd_in : (KC.sc' 4 3 2).f = 0 := hZ4.eq_of_src _ _
  have hH3_iso : KC.homology 3 ≅ ModuleCat.of R (LinearMap.ker (KC.sc' 4 3 2).g.hom) :=
    KC.homologyIsoSc' 4 3 2 (by simp) (by simp) ≪≫
      ((KC.sc' 4 3 2).asIsoHomologyπ hd_in).symm ≪≫
      (KC.sc' 4 3 2).moduleCatCyclesIso
  have hfin3 : Module.Finite R (KC.sc' 4 3 2).X₂ := TauCeti.finite_cellularChainComplex_X C' M 3
  have hfin2 : Module.Finite R (KC.sc' 4 3 2).X₃ := TauCeti.finite_cellularChainComplex_X C' M 2
  have hrk3 : Module.finrank R (KC.sc' 4 3 2).X₂ = Nat.card (cell C' 3) := by
    change Module.finrank R (KC.X 3) = _
    rw [TauCeti.finrank_cellularChainComplex_X, Module.finrank_self, mul_one]
  have hrk2 : Module.finrank R (KC.sc' 4 3 2).X₃ = 1 := by
    change Module.finrank R (KC.X 2) = 1
    rw [TauCeti.finrank_cellularChainComplex_X, Module.finrank_self, mul_one, Nat.card_unique]
  let b3 := TauCeti.cellularChainBasis C' R 3
  let b2 := TauCeti.cellularChainBasis C' R 2
  have h_hit : (KC.sc' 4 3 2).g.hom (eqToHom (TauCeti.cellularChainComplex_X C' M 3).symm (b3 c₀)) =
      (TauCeti.cellularIncidence C' R 2 default c₀) •
        eqToHom (TauCeti.cellularChainComplex_X C' M 2).symm (b2 default) := by
    have hg_d : (KC.sc' 4 3 2).g = KC.d 3 2 := rfl
    rw [hg_d, TauCeti.cellularChainComplex_d]
    have h_eq1 : eqToHom (TauCeti.cellularChainComplex_X C' M 3).symm ≫
        eqToHom (TauCeti.cellularChainComplex_X C' M 3) = 𝟙 _ := by simp
    have h_app : (eqToHom (TauCeti.cellularChainComplex_X C' M 3)).hom
        ((eqToHom (TauCeti.cellularChainComplex_X C' M 3).symm).hom (b3 c₀)) = b3 c₀ :=
      congrArg (fun φ : TauCeti.cellularChainGroup C' M 3 ⟶ TauCeti.cellularChainGroup C' M 3 ↦
        φ.hom (b3 c₀)) h_eq1
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h_app]
    rw [TauCeti.cellularDifferential_basis, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Finset.univ_unique, Finset.sum_singleton, map_smul, TauCeti.cellularBoundaryColumn_apply]
  have h_surj : Function.Surjective (KC.sc' 4 3 2).g.hom := by
    let b2X := (TauCeti.cellularChainBasis C' R 2).map
      (eqToIso (TauCeti.cellularChainComplex_X C' M 2).symm).toLinearEquiv
    intro y
    have hy_repr : y = b2X.repr y default • b2X default := by
      conv_lhs => rw [← b2X.linearCombination_repr y, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.univ_unique, Finset.sum_singleton]
    obtain ⟨u, hu⟩ := hunit
    refine ⟨(b2X.repr y default * (u.inv : R)) •
        eqToHom (TauCeti.cellularChainComplex_X C' M 3).symm (b3 c₀), ?_⟩
    rw [map_smul, h_hit, smul_smul, mul_assoc, ← hu, mul_comm (u.inv : R), u.val_inv, mul_one]
    exact hy_repr.symm
  have h_range : LinearMap.range (KC.sc' 4 3 2).g.hom = ⊤ :=
    LinearMap.range_eq_top.mpr h_surj
  have h_rn : Module.finrank R (LinearMap.range (KC.sc' 4 3 2).g.hom) +
      Module.finrank R (LinearMap.ker (KC.sc' 4 3 2).g.hom) =
      Module.finrank R (KC.sc' 4 3 2).X₂ :=
    LinearMap.finrank_range_add_finrank_ker (KC.sc' 4 3 2).g.hom
  rw [h_range, finrank_top, hrk2, hrk3, add_comm] at h_rn
  have h_eq : Module.finrank R ((TauCeti.cellularChainComplex C' (ModuleCat.of R R)).homology 3) =
      Module.finrank R (LinearMap.ker (KC.sc' 4 3 2).g.hom) :=
    hH3_iso.toLinearEquiv.finrank_eq
  rw [h_eq]
  exact h_rn

end RelativeSubcomplexCellular

section FaceIncidence

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

omit [T2Space X] in
/-- Any CW complex homeomorphic to `TopCat.disk n` has a nonempty `0`-cell set. -/
theorem nonempty_cell_zero_of_homeomorph_disk {n : ℕ} (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} n)) :
    Nonempty (cell C 0) := by
  classical
  obtain ⟨e⟩ := hBall
  have hCne : C.Nonempty :=
    ⟨(e.symm (TauCeti.diskCenter.{w} n)).1, (e.symm (TauCeti.diskCenter.{w} n)).2⟩
  obtain ⟨x, hxC⟩ := hCne
  rw [← iUnion_openCell_eq_complex (C := C)] at hxC
  obtain ⟨m, i, _⟩ := mem_iUnion₂.mp hxC
  suffices h : ∀ (d : ℕ), Nonempty (cell C d) → Nonempty (cell C 0) from h m ⟨i⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro ⟨j⟩
    cases d with
    | zero => exact ⟨j⟩
    | succ k =>
      let y0 : Fin (k + 1) → ℝ := Fin.cons (1 : ℝ) (fun _ : Fin k ↦ 0)
      have hy : y0 ∈ sphere (0 : Fin (k + 1) → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, Pi.norm_def]
        norm_cast
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun b _ ↦ ?_
          refine Fin.cases ?_ ?_ b
          · simp [y0]
          · intro _; simp [y0]
        · exact le_trans (by simp [y0])
            (Finset.le_sup (f := fun b : Fin (k + 1) ↦ ‖y0 b‖₊) (Finset.mem_univ (0 : Fin (k + 1))))
      have hyF : map (C := C) (k + 1) j y0 ∈ cellFrontier (C := C) (k + 1) j := ⟨y0, hy, rfl⟩
      obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) (k + 1) j
      have hyU := hJ hyF
      simp only [mem_iUnion, exists_prop] at hyU
      obtain ⟨m', hm', j', _, _⟩ := hyU
      exact ih m' hm' ⟨j'⟩

private lemma exists_nonempty_isOpen_subset_of_finite_closed_cover
    {Y ι : Type*} [TopologicalSpace Y] {s : Finset ι} {K : ι → Set Y}
    (hK : ∀ i ∈ s, IsClosed (K i)) {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty)
    (hcov : U ⊆ ⋃ i ∈ s, K i) :
    ∃ i ∈ s, ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ W ⊆ K i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => obtain ⟨y, hy⟩ := hUne; simpa using hcov hy
  | @insert a t _ ih =>
    by_cases hsub : U ⊆ K a
    · exact ⟨a, Finset.mem_insert_self a t, U, hU, hUne, Subset.rfl, hsub⟩
    · obtain ⟨y, hyU, hyKa⟩ := Set.not_subset.mp hsub
      have hcov' : U \ K a ⊆ ⋃ i ∈ t, K i := fun z ⟨hzU, hzKa⟩ ↦ by
        obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcov hzU)
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact (hzKa hzi).elim
        · exact mem_iUnion₂.mpr ⟨i, hit, hzi⟩
      obtain ⟨i, hit, W, hWo, hWne, hWU', hWKi⟩ :=
        ih (fun b hb ↦ hK b (Finset.mem_insert_of_mem hb))
          (hU.sdiff (hK a (Finset.mem_insert_self a t))) ⟨y, hyU, hyKa⟩ hcov'
      exact ⟨i, Finset.mem_insert_of_mem hit, W, hWo, hWne, hWU'.trans sdiff_subset, hWKi⟩

/-- Any regular finite CW complex homeomorphic to `TopCat.disk 3` with cells of dimension at most
`3` has at least one `3`-cell (by invariance of dimension). -/
theorem nonempty_cell_three_of_homeomorph_disk [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3)) :
    Nonempty (cell C 3) := by
  classical
  by_contra h3
  rw [not_nonempty_iff] at h3
  obtain ⟨e⟩ := hBall
  have hfin (m : ℕ) : _root_.Finite (cell C m) := RelCWComplex.FiniteType.finite_cell m
  have hft (m : ℕ) : Fintype (cell C m) := Fintype.ofFinite (cell C m)
  let s : Finset (Σ m : Fin 3, cell C m.1) := Finset.univ.sigma fun _ ↦ Finset.univ
  let chartFun : EuclideanSpace ℝ (ULift.{w} (Fin 3)) → TopCat.disk.{w} 3 :=
    _root_.TopCat.ballInclusion.{w} 3 ∘ (TauCeti.ballHomeomorphEuclideanSpace.{w} 3).symm
  have hchart : IsOpenEmbedding chartFun :=
    TauCeti.isOpenEmbedding_ballInclusion_comp_ballHomeomorphEuclideanSpace_symm.{w} 3
  let K : (Σ m : Fin 3, cell C m.1) → Set (EuclideanSpace ℝ (ULift.{w} (Fin 3))) :=
    fun p ↦ chartFun ⁻¹' (e '' (Subtype.val ⁻¹' closedCell (C := C) p.1.1 p.2 : Set C))
  have hK_closed : ∀ p ∈ s, IsClosed (K p) := fun p _ ↦ by
    have hclC : IsClosed (Subtype.val ⁻¹' closedCell (C := C) p.1.1 p.2 : Set C) :=
      RelCWComplex.isClosed_closedCell.preimage continuous_subtype_val
    have hclD : IsClosed (e '' (Subtype.val ⁻¹' closedCell (C := C) p.1.1 p.2 : Set C)) :=
      e.isClosed_image.mpr hclC
    exact hclD.preimage hchart.continuous
  have hU_cov : (Set.univ : Set (EuclideanSpace ℝ (ULift.{w} (Fin 3)))) ⊆ ⋃ p ∈ s, K p := by
    intro v _
    let d : TopCat.disk.{w} 3 := chartFun v
    have hd : (e.symm d).1 ∈ C := (e.symm d).2
    have hd_union : (e.symm d).1 ∈ ⋃ n, ⋃ j, openCell (C := C) n j := by
      rwa [iUnion_openCell_eq_complex (C := C)]
    obtain ⟨m, j, hmj⟩ := mem_iUnion₂.mp hd_union
    have hm3 : m < 3 := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hm4 | rfl
      · exact (hdim m hm4).false j
      · exact h3.false j
    refine mem_iUnion₂.mpr ⟨⟨⟨m, hm3⟩, j⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, e.symm d,
      openCell_subset_closedCell m j hmj, ?_⟩
    exact e.apply_symm_apply d
  obtain ⟨⟨⟨m, hm3⟩, j⟩, _, W, hW_open, ⟨w₀, hw₀⟩, _, hW_sub⟩ :=
    exists_nonempty_isOpen_subset_of_finite_closed_cover hK_closed isOpen_univ ⟨0, mem_univ _⟩
      hU_cov
  have : Nonempty ↥W := ⟨⟨w₀, hw₀⟩⟩
  have hg : IsOpenEmbedding (Subtype.val : ↥W → EuclideanSpace ℝ (ULift.{w} (Fin 3))) :=
    hW_open.isOpenEmbedding_subtypeVal
  have hW_cl : ∀ w : ↥W, (e.symm (chartFun w.1)).1 ∈ closedCell (C := C) m j := fun w ↦ by
    obtain ⟨u, hucl, hue⟩ := hW_sub w.2
    have huc : u = e.symm (chartFun w.1) := by rw [← hue, e.symm_apply_apply]
    exact huc ▸ hucl
  let g : ↥W → closedCell (C := C) m j := fun w ↦ ⟨(e.symm (chartFun w.1)).1, hW_cl w⟩
  have hg_emb : IsEmbedding g := by
    have hcont : Continuous g :=
      (continuous_subtype_val.comp (e.symm.continuous.comp
        (hchart.continuous.comp continuous_subtype_val))).subtype_mk _
    have hcomp_eq : Subtype.val ∘ g =
        (Subtype.val : C → X) ∘ e.symm ∘ chartFun ∘ Subtype.val := rfl
    have hcomp_emb : IsEmbedding (Subtype.val ∘ g) := by
      rw [hcomp_eq]
      exact IsEmbedding.subtypeVal.comp
        (e.symm.isEmbedding.comp (hchart.isEmbedding.comp hg.isEmbedding))
    exact IsEmbedding.of_comp hcont continuous_subtype_val hcomp_emb
  let f : ↥W → EuclideanSpace ℝ (Fin m) := fun w ↦
    (closedCellHomeomorphEuclidean (C := C) m j).symm (g w)
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp
      ((closedCellHomeomorphEuclidean (C := C) m j).symm.isEmbedding.comp hg_emb)
  have hle := hg.finrank_le_of_isEmbedding hf
  rw [TauCeti.finrank_euclideanSpace_ulift_fin, finrank_euclideanSpace_fin] at hle
  omega

/-- Over `ULift.{w} (ZMod 2)` (so `(2 : ULift.{w} (ZMod 2)) = 0`), the cellular incidence
coefficient `[c : f]` equals `1` iff `c ∈ incidentVolumes C f` and `0` otherwise. -/
private lemma cellularIncidence_uliftZMod2_eq_ite [CWComplex.IsRegular C]
    (f : cell C 2) (c : cell C 3) :
    TauCeti.cellularIncidence C (ULift.{w} (ZMod 2)) 2 f c =
      @ite _ (c ∈ incidentVolumes C f) (Classical.propDecidable _) 1 0 := by
  classical
  have h_unit : ∀ u : ULift.{w} (ZMod 2), IsUnit u → u = 1 := by
    rintro ⟨u⟩ hu
    have hu' : IsUnit u := (ULift.ringEquiv : ULift.{w} (ZMod 2) ≃+* ZMod 2).toRingHom.isUnit_map hu
    ext
    have hne : u ≠ 0 := hu'.ne_zero
    fin_cases u
    · exact absurd rfl hne
    · rfl
  by_cases hc : c ∈ incidentVolumes C f
  · rw [ite_eq_left hc]
    exact h_unit _ (IsRegular.isUnit_cellularIncidence_of_lt (ULift.{w} (ZMod 2))
      (mem_incidentVolumes_iff.mp hc))
  · rw [ite_eq_right hc]
    exact IsRegular.cellularIncidence_eq_zero_of_not_lt (ULift.{w} (ZMod 2))
      (fun hlt ↦ hc (mem_incidentVolumes_iff.mpr hlt))

/-- Auxiliary isomorphism `H_k(C, K_other; R) ≅ H_k(C, C \ {x}; R)` combining cellular-singular
comparison for the relative CW complex `(C, K_other)` with the pasting retraction equivalence. -/
private lemma singularHomology_relSubcomplex_iso_local
    {f : cell C 2} {x : X} (hxO : x ∈ openCell (C := C) 2 f)
    [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m))
    (R : Type w) [CommRing R] (k : ℕ) :
    let K_other := complCellUpperSubcomplex C ⟨2, f⟩
    Nonempty ((@TauCeti.cellularChainComplex X _ _ (K_other : Set X) C K_other.relCWComplex
        (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R)).homology k ≅
      (TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (ModuleCat.of R R) k) := by
  intro K_other
  let M := ModuleCat.of R R
  let S : Set (TopCat.of C) := Subtype.val ⁻¹' (K_other : Set X)
  have h_iso₁ :
      (@TauCeti.cellularChainComplex X _ _ (K_other : Set X) C K_other.relCWComplex
        (ModuleCat.{w} R) _ _ _ M).homology k ≅
      (TopPair.ofSubset S).singularHomology M k :=
    @relCellularToSubsetPreimageHomologyIso X _ _ (K_other : Set X) C
      K_other.relCWComplex R _ k
  have h_isIso := singularHomologyComplCellUpper_isIso hdim hxO M k
  let g_pair : TopPair.ofSubset S ⟶
      TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ : Set (TopCat.of C)) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of C)) (B := S)
      (B' := ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ : Set (TopCat.of C)))
      fun _ hz hzx ↦ openCell_two_notMem_complCellUpper f
        (congrArg Subtype.val hzx ▸ hxO) hz
  have h_isIso' : IsIso (TopPair.singularHomologyMap g_pair M k) := h_isIso
  let h_iso₂ : (TopPair.ofSubset S).singularHomology M k ≅
      (TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology M k :=
    @asIso _ _ _ _ (TopPair.singularHomologyMap g_pair M k) h_isIso'
  exact ⟨h_iso₁ ≪≫ h_iso₂⟩

omit [T2Space X] [CWComplex C] in
/-- At any point `x` of a `3`-ball CW complex, the local homology `H_k(C, C \ {x}; R)` either
vanishes for all `k` (boundary point) or equals `R` in `k = 3` and `0` in `k ≠ 3` (interior
point). -/
private lemma localHomology_ball_dichotomy {x : C} (e : C ≃ₜ TopCat.disk.{w} 3)
    (R : Type w) [CommRing R] :
    (∀ k : ℕ, IsZero ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C))).singularHomology
      (ModuleCat.of R R) k)) ∨
    (Nonempty ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C))).singularHomology
        (ModuleCat.of R R) 3 ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ 3 → IsZero ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C))).singularHomology
        (ModuleCat.of R R) k)) := by
  let M := ModuleCat.of R R
  let hx_iso (k : ℕ) :
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C))).singularHomology M k ≅
      (TopPair.ofSubset ({e x}ᶜ : Set (TopCat.disk.{w} 3))).singularHomology M k :=
    (SSetPair.homologyFunctor M k).mapIso
      (TopPair.toSSetPair.mapIso (TopPair.ofSubsetIso e fun z ↦ by simp))
  rcases TauCeti.range_ballInclusion_union_range_diskBoundaryInclusion 3 ▸ mem_univ (e x) with
      h_int | h_bd
  · refine Or.inr ⟨⟨hx_iso 3 ≪≫
        singularHomologyDiskComplSingletonIsoOfMemBall M (by decide : 1 ≤ 3) h_int⟩, fun k hk ↦ ?_⟩
    exact (isZero_singularHomology_disk_complSingleton_of_mem_ball_of_ne M h_int hk).of_iso
      (hx_iso k)
  · refine Or.inl fun k ↦ ?_
    exact (isZero_singularHomology_disk_complSingleton_of_mem_boundary M h_bd k).of_iso
      (hx_iso k)

private lemma uniqueComplCellUpperTwo [CWComplex.IsRegular C] (f : cell C 2) :
    ∃ u2 : Unique ↥((complCellUpperSubcomplex C ⟨2, f⟩).I 2)ᶜ, u2.default.1 = f :=
  ⟨{ default := ⟨f, by rw [mem_compl_iff, complCellUpperSubcomplex_I]; exact fun h ↦ h le_rfl⟩
     uniq := fun c ↦ Subtype.ext <| by
       have hc : (⟨2, f⟩ : FacePoset C) ≤ ⟨2, c.1⟩ := by
         by_contra hnot
         exact c.2 (mem_complCellUpperSubcomplex_I_iff.mpr hnot)
       have h1 : (⟨2, f⟩ : FacePoset C) = ⟨2, c.1⟩ :=
         RelCWComplex.FacePoset.eq_of_le_of_dim_eq hc rfl
       exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg (fun p : FacePoset C ↦
         (⟨p.dim, p.index⟩ : Σ m, cell C m)) h1)).2).symm }, rfl⟩

/-- **Lower bound on incident volumes (`1 ≤ (incidentVolumes C f).ncard`)**: every `2`-cell `f` of
a finite regular CW decomposition of `TopCat.disk 3` lies in the boundary of at least one
`3`-cell. -/
theorem one_le_ncard_incidentVolumes [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (f : cell C 2) :
    1 ≤ (incidentVolumes C f).ncard := by
  classical
  by_contra hlt
  have hzero : (incidentVolumes C f).ncard = 0 := by omega
  have h_fin3 : _root_.Finite (cell C 3) := RelCWComplex.FiniteType.finite_cell 3
  have hempty : incidentVolumes C f = ∅ :=
    (Set.ncard_eq_zero (s := incidentVolumes C f)).mp hzero
  let K_other : Subcomplex C := complCellUpperSubcomplex C ⟨2, f⟩
  obtain ⟨u2, _⟩ := uniqueComplCellUpperTwo C f
  have h_uniq2 : Unique (@cell X _ C (K_other : Set X) K_other.relCWComplex 2) :=
    @Equiv.unique _ _ u2 (K_other.relCWComplexCellEquiv 2)
  have h_empty1 : IsEmpty (@cell X _ C (K_other : Set X) K_other.relCWComplex 1) :=
    (K_other.relCWComplexCellEquiv 1).isEmpty_congr.mpr ⟨fun c ↦ by
      have hle : (⟨2, f⟩ : FacePoset C) ≤ ⟨1, c.1⟩ := by
        by_contra hnot
        exact c.2 (mem_complCellUpperSubcomplex_I_iff.mpr hnot)
      have h := RelCWComplex.FacePoset.dim_le_of_le hle
      change 2 ≤ 1 at h
      omega⟩
  have h_empty3 : IsEmpty (@cell X _ C (K_other : Set X) K_other.relCWComplex 3) :=
    (K_other.relCWComplexCellEquiv 3).isEmpty_congr.mpr ⟨fun c ↦ by
      have hle : (⟨2, f⟩ : FacePoset C) ≤ ⟨3, c.1⟩ := by
        by_contra hnot
        exact c.2 (mem_complCellUpperSubcomplex_I_iff.mpr hnot)
      have hmem := le_three_iff_mem_incidentVolumes.mp hle
      rw [hempty] at hmem
      exact hmem⟩
  let R := ULift.{w} (ZMod 2)
  obtain ⟨hH2_iso⟩ := @relCellularHomologyTwoIsoOfUnique X _ _ (K_other : Set X) C
    K_other.relCWComplex R _ h_empty1 h_empty3 h_uniq2
  obtain ⟨e⟩ := hBall
  obtain ⟨x, hxO⟩ := openCell_nonempty (C := C) 2 f
  obtain ⟨hloc⟩ := singularHomology_relSubcomplex_iso_local C hxO hdim R 2
  have hH2_nt : Nontrivial ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
      Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 2) :=
    @Equiv.nontrivial _ _ (hloc.symm.trans hH2_iso).toLinearEquiv.toEquiv
      (inferInstanceAs (Nontrivial (ULift.{w} (ZMod 2))))
  rcases localHomology_ball_dichotomy (C := C) e R with h_bd | ⟨_, h_off⟩
  · have hsub : Subsingleton ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 2) :=
      ModuleCat.isZero_iff_subsingleton.mp (h_bd 2)
    exact @false_of_nontrivial_of_subsingleton _ hH2_nt hsub
  · have hsub : Subsingleton ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 2) :=
      ModuleCat.isZero_iff_subsingleton.mp (h_off 2 (by decide))
    exact @false_of_nontrivial_of_subsingleton _ hH2_nt hsub

/-- **Upper bound on incident volumes (`(incidentVolumes C f).ncard ≤ 2`)**: every `2`-cell `f`
of a finite regular CW decomposition of `TopCat.disk 3` lies in the boundary of at most two
`3`-cells. -/
theorem ncard_incidentVolumes_le_two [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (f : cell C 2) :
    (incidentVolumes C f).ncard ≤ 2 := by
  classical
  by_contra hgt
  have h3_le : 3 ≤ (incidentVolumes C f).ncard := by omega
  have h_fin3 : _root_.Finite (cell C 3) := RelCWComplex.FiniteType.finite_cell 3
  let K_other : Subcomplex C := complCellUpperSubcomplex C ⟨2, f⟩
  obtain ⟨u2, _⟩ := uniqueComplCellUpperTwo C f
  have h_uniq2 : Unique (@cell X _ C (K_other : Set X) K_other.relCWComplex 2) :=
    @Equiv.unique _ _ u2 (K_other.relCWComplexCellEquiv 2)
  have h_empty4 : IsEmpty (@cell X _ C (K_other : Set X) K_other.relCWComplex 4) :=
    (K_other.relCWComplexCellEquiv 4).isEmpty_congr.mpr ⟨fun c ↦ (hdim 4 le_rfl).false c.1⟩
  have h_equiv3 : (@cell X _ C (K_other : Set X) K_other.relCWComplex 3) ≃ incidentVolumes C f :=
    (K_other.relCWComplexCellEquiv 3).trans
      { toFun := fun c ↦ ⟨c.1, le_three_iff_mem_incidentVolumes.mp (by
          by_contra hnot
          exact c.2 (mem_complCellUpperSubcomplex_I_iff.mpr hnot))⟩
        invFun := fun c ↦ ⟨c.1, by
          rw [mem_compl_iff, mem_complCellUpperSubcomplex_I_iff, not_not]
          exact le_three_iff_mem_incidentVolumes.mpr c.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hfin_rel : @RelCWComplex.Finite X _ C (K_other : Set X) K_other.relCWComplex :=
    K_other.finite_relCWComplex
  have h_fin3_rel : _root_.Finite (@cell X _ C (K_other : Set X) K_other.relCWComplex 3) :=
    @RelCWComplex.FiniteType.finite_cell X _ C (K_other : Set X) K_other.relCWComplex
      hfin_rel.toFiniteType 3
  have hcard : 3 ≤ Nat.card (@cell X _ C (K_other : Set X) K_other.relCWComplex 3) := by
    rw [Nat.card_congr h_equiv3]
    have hncard : (incidentVolumes C f).ncard = Nat.card (incidentVolumes C f) :=
      Set.ncard_def (incidentVolumes C f)
    omega
  let R := ULift.{w} (ZMod 2)
  have h_rk_ker := @relCellularHomologyThreeFinrankGe X _ _ (K_other : Set X) C
    K_other.relCWComplex R _ h_empty4 h_uniq2 h_fin3_rel hcard
  obtain ⟨e⟩ := hBall
  obtain ⟨x, hxO⟩ := openCell_nonempty (C := C) 2 f
  obtain ⟨hloc⟩ := singularHomology_relSubcomplex_iso_local C hxO hdim R 3
  have h_rk_loc : Module.finrank R ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
      Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) ≤ 1 := by
    rcases localHomology_ball_dichotomy (C := C) e R with h_bd | ⟨⟨h_iso⟩, _⟩
    · have : Subsingleton ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
          Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) :=
        ModuleCat.isZero_iff_subsingleton.mp (h_bd 3)
      rw [Module.finrank_zero_of_subsingleton]
      exact zero_le_one
    · rw [h_iso.toLinearEquiv.finrank_eq, Module.finrank_self]
  have h_eq : Module.finrank R ((@TauCeti.cellularChainComplex X _ _ (K_other : Set X) C
      K_other.relCWComplex (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R)).homology 3) =
      Module.finrank R ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) :=
    hloc.toLinearEquiv.finrank_eq
  omega

/-- Auxiliary exact calculation of `Module.finrank (ULift (ZMod 2)) (KC.homology 3)` for
`(C, complCellUpperSubcomplex C ⟨2, f⟩)` using `[c : f] = 1` over `ZMod 2`. -/
private lemma relSubcomplex_homology_three_finrank_eq [CWComplex.IsRegular C]
    [RelCWComplex.Finite C] (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (f : cell C 2) :
    let K_other := complCellUpperSubcomplex C ⟨2, f⟩
    let R := ULift.{w} (ZMod 2)
    Module.finrank R ((@TauCeti.cellularChainComplex X _ _ (K_other : Set X) C
        K_other.relCWComplex (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R)).homology 3) + 1 =
      (incidentVolumes C f).ncard ∨ (incidentVolumes C f).ncard = 0 := by
  classical
  intro K_other R
  have h_fin3 : _root_.Finite (cell C 3) := RelCWComplex.FiniteType.finite_cell 3
  by_cases h0 : (incidentVolumes C f).ncard = 0
  · exact Or.inr h0
  · refine Or.inl ?_
    have hne : (incidentVolumes C f).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      exact h0 (by simp [hem])
    obtain ⟨u2, hu2⟩ := uniqueComplCellUpperTwo C f
    have h_uniq2 : Unique (@cell X _ C (K_other : Set X) K_other.relCWComplex 2) :=
      @Equiv.unique _ _ u2 (K_other.relCWComplexCellEquiv 2)
    have h_empty4 : IsEmpty (@cell X _ C (K_other : Set X) K_other.relCWComplex 4) :=
      (K_other.relCWComplexCellEquiv 4).isEmpty_congr.mpr ⟨fun c ↦ (hdim 4 le_rfl).false c.1⟩
    have h_equiv3 : (@cell X _ C (K_other : Set X) K_other.relCWComplex 3) ≃
        incidentVolumes C f :=
      (K_other.relCWComplexCellEquiv 3).trans
        { toFun := fun c ↦ ⟨c.1, le_three_iff_mem_incidentVolumes.mp (by
            by_contra hnot
            exact c.2 (mem_complCellUpperSubcomplex_I_iff.mpr hnot))⟩
          invFun := fun c ↦ ⟨c.1, by
            rw [mem_compl_iff, mem_complCellUpperSubcomplex_I_iff, not_not]
            exact le_three_iff_mem_incidentVolumes.mpr c.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hfin_rel : @RelCWComplex.Finite X _ C (K_other : Set X) K_other.relCWComplex :=
      K_other.finite_relCWComplex
    have h_fin3_rel : _root_.Finite (@cell X _ C (K_other : Set X) K_other.relCWComplex 3) :=
      @RelCWComplex.FiniteType.finite_cell X _ C (K_other : Set X) K_other.relCWComplex
        hfin_rel.toFiniteType 3
    obtain ⟨c₀, hc₀⟩ := hne
    let hc₀_mem : c₀ ∈ (K_other.I 3)ᶜ := by
      rw [mem_compl_iff, mem_complCellUpperSubcomplex_I_iff, not_not]
      exact le_three_iff_mem_incidentVolumes.mpr hc₀
    let c₀_rel : @cell X _ C (K_other : Set X) K_other.relCWComplex 3 :=
      (K_other.relCWComplexCellEquiv 3).symm ⟨c₀, hc₀_mem⟩
    have h_inc_one : @TauCeti.cellularIncidence X _ _ (K_other : Set X) C K_other.relCWComplex
        R _ 2 default c₀_rel = 1 := by
      rw [@TauCeti.cellularIncidence_relCWComplex X _ _ ∅ C _ K_other R _ 2 default c₀_rel]
      have hf_eq : (K_other.relCWComplexCellEquiv 2 default).1 = f := by
        have h1 : K_other.relCWComplexCellEquiv 2 default = u2.default := Subsingleton.elim _ _
        exact (congrArg Subtype.val h1).trans hu2
      have hc_eq : (K_other.relCWComplexCellEquiv 3 c₀_rel).1 = c₀ :=
        congrArg Subtype.val ((K_other.relCWComplexCellEquiv 3).apply_symm_apply ⟨c₀, hc₀_mem⟩)
      rw [hf_eq, hc_eq, cellularIncidence_uliftZMod2_eq_ite]
      exact ite_eq_left hc₀
    have h_eq := @relCellularHomologyThreeFinrankEq X _ _ (K_other : Set X) C K_other.relCWComplex
      R _ h_empty4 h_uniq2 h_fin3_rel c₀_rel (h_inc_one ▸ isUnit_one)
    have h_card : Nat.card (@cell X _ C (K_other : Set X) K_other.relCWComplex 3) =
        (incidentVolumes C f).ncard := by
      rw [Nat.card_congr h_equiv3, Set.ncard_def]
      rfl
    rwa [h_card] at h_eq

/-- **Boundary-face characterization (`(incidentVolumes C f).ncard = 1`)**: for a finite regular
CW decomposition of `TopCat.disk 3` with homeomorphism `e : C ≃ₜ TopCat.disk 3`, a `2`-cell `f`
has exactly one incident `3`-cell if and only if every point of `openCell 2 f` maps to the
boundary sphere `Set.range (TopCat.diskBoundaryInclusion 3)`. -/
theorem ncard_incidentVolumes_eq_one_iff [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (e : C ≃ₜ TopCat.disk.{w} 3)
    (f : cell C 2) :
    (incidentVolumes C f).ncard = 1 ↔
      ∀ x (hx : x ∈ openCell (C := C) 2 f),
        e ⟨x, openCell_subset_complex 2 f hx⟩ ∈
          Set.range (_root_.TopCat.diskBoundaryInclusion.{w} 3) := by
  classical
  let R := ULift.{w} (ZMod 2)
  have h_one : 1 ≤ (incidentVolumes C f).ncard := one_le_ncard_incidentVolumes C hdim ⟨e⟩ f
  have h_rk_eq := (relSubcomplex_homology_three_finrank_eq C hdim f).resolve_right (by omega)
  constructor
  · intro hcard x hxO
    obtain ⟨hloc⟩ := singularHomology_relSubcomplex_iso_local C hxO hdim R 3
    have h_rk0 : Module.finrank R ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) = 0 := by
      rw [← hloc.toLinearEquiv.finrank_eq]
      have h_rk_eq' : Module.finrank R ((@TauCeti.cellularChainComplex X _ _
          ((complCellUpperSubcomplex C ⟨2, f⟩ : Subcomplex C) : Set X) C
          (complCellUpperSubcomplex C ⟨2, f⟩).relCWComplex (ModuleCat.{w} R) _ _ _
          (ModuleCat.of R R)).homology 3) + 1 = (incidentVolumes C f).ncard := h_rk_eq
      omega
    by_contra hnot_bd
    have h_int : e ⟨x, openCell_subset_complex 2 f hxO⟩ ∈
        Set.range (_root_.TopCat.ballInclusion.{w} 3) := by
      rw [TauCeti.range_ballInclusion_eq_compl_range_diskBoundaryInclusion]
      exact hnot_bd
    let hx_iso :
        (TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
          Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3 ≅
        ModuleCat.of R R :=
      (SSetPair.homologyFunctor (ModuleCat.of R R) 3).mapIso
          (TopPair.toSSetPair.mapIso (TopPair.ofSubsetIso e fun z ↦ by simp)) ≪≫
        singularHomologyDiskComplSingletonIsoOfMemBall (ModuleCat.of R R) (by decide : 1 ≤ 3) h_int
    have h_rk1 : Module.finrank R ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) = 1 := by
      rw [hx_iso.toLinearEquiv.finrank_eq, Module.finrank_self]
    omega
  · intro h_bd
    obtain ⟨x, hxO⟩ := openCell_nonempty (C := C) 2 f
    obtain ⟨hloc⟩ := singularHomology_relSubcomplex_iso_local C hxO hdim R 3
    have h_zero : IsZero ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) :=
      (isZero_singularHomology_disk_complSingleton_of_mem_boundary (ModuleCat.of R R)
        (h_bd x hxO) 3).of_iso ((SSetPair.homologyFunctor (ModuleCat.of R R) 3).mapIso
          (TopPair.toSSetPair.mapIso (TopPair.ofSubsetIso e fun z ↦ by simp)))
    have : Subsingleton ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) :=
      ModuleCat.isZero_iff_subsingleton.mp h_zero
    have h_rk0 : Module.finrank R ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) = 0 :=
      Module.finrank_zero_of_subsingleton
    have h_rk_cel : Module.finrank R ((@TauCeti.cellularChainComplex X _ _
        ((complCellUpperSubcomplex C ⟨2, f⟩ : Subcomplex C) : Set X) C
        (complCellUpperSubcomplex C ⟨2, f⟩).relCWComplex (ModuleCat.{w} R) _ _ _
        (ModuleCat.of R R)).homology 3) = 0 := by
      rw [hloc.toLinearEquiv.finrank_eq]
      exact h_rk0
    have h_rk_eq' : Module.finrank R ((@TauCeti.cellularChainComplex X _ _
        ((complCellUpperSubcomplex C ⟨2, f⟩ : Subcomplex C) : Set X) C
        (complCellUpperSubcomplex C ⟨2, f⟩).relCWComplex (ModuleCat.{w} R) _ _ _
        (ModuleCat.of R R)).homology 3) + 1 = (incidentVolumes C f).ncard := h_rk_eq
    omega

/-- **Interior-face characterization (`(incidentVolumes C f).ncard = 2`)**: for a finite regular
CW decomposition of `TopCat.disk 3` with homeomorphism `e : C ≃ₜ TopCat.disk 3`, a `2`-cell `f`
has exactly two incident `3`-cells if and only if every point of `openCell 2 f` maps to the open
interior ball `Set.range (TopCat.ballInclusion 3)`. -/
theorem ncard_incidentVolumes_eq_two_iff [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (e : C ≃ₜ TopCat.disk.{w} 3)
    (f : cell C 2) :
    (incidentVolumes C f).ncard = 2 ↔
      ∀ x (hx : x ∈ openCell (C := C) 2 f),
        e ⟨x, openCell_subset_complex 2 f hx⟩ ∈
          Set.range (_root_.TopCat.ballInclusion.{w} 3) := by
  have h1 := one_le_ncard_incidentVolumes C hdim ⟨e⟩ f
  have h2 := ncard_incidentVolumes_le_two C hdim ⟨e⟩ f
  have h_bd_iff := ncard_incidentVolumes_eq_one_iff C hdim e f
  let R := ULift.{w} (ZMod 2)
  have h_rk_eq := (relSubcomplex_homology_three_finrank_eq C hdim f).resolve_right (by omega)
  constructor
  · intro hcard x hxO
    rw [TauCeti.range_ballInclusion_eq_compl_range_diskBoundaryInclusion]
    intro hbd
    have h_zero : IsZero ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) :=
      (isZero_singularHomology_disk_complSingleton_of_mem_boundary (ModuleCat.of R R) hbd 3).of_iso
        ((SSetPair.homologyFunctor (ModuleCat.of R R) 3).mapIso
          (TopPair.toSSetPair.mapIso (TopPair.ofSubsetIso e fun z ↦ by simp)))
    have : Subsingleton ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) :=
      ModuleCat.isZero_iff_subsingleton.mp h_zero
    have h_rk0 : Module.finrank R ((TopPair.ofSubset ({⟨x, openCell_subset_complex 2 f hxO⟩}ᶜ :
        Set (TopCat.of C))).singularHomology (C := ModuleCat.{w} R) (ModuleCat.of R R) 3) = 0 :=
      Module.finrank_zero_of_subsingleton
    obtain ⟨hloc⟩ := singularHomology_relSubcomplex_iso_local C hxO hdim R 3
    have h_rk_cel : Module.finrank R ((@TauCeti.cellularChainComplex X _ _
        ((complCellUpperSubcomplex C ⟨2, f⟩ : Subcomplex C) : Set X) C
        (complCellUpperSubcomplex C ⟨2, f⟩).relCWComplex (ModuleCat.{w} R) _ _ _
        (ModuleCat.of R R)).homology 3) = 0 := by
      rw [hloc.toLinearEquiv.finrank_eq]
      exact h_rk0
    have h_rk_eq' : Module.finrank R ((@TauCeti.cellularChainComplex X _ _
        ((complCellUpperSubcomplex C ⟨2, f⟩ : Subcomplex C) : Set X) C
        (complCellUpperSubcomplex C ⟨2, f⟩).relCWComplex (ModuleCat.{w} R) _ _ _
        (ModuleCat.of R R)).homology 3) + 1 = (incidentVolumes C f).ncard := h_rk_eq
    omega
  · intro h_int
    have h_ne1 : (incidentVolumes C f).ncard ≠ 1 := by
      intro hc1
      obtain ⟨x, hxO⟩ := openCell_nonempty (C := C) 2 f
      have hbd := (h_bd_iff.mp hc1) x hxO
      exact (TauCeti.disjoint_range_ballInclusion_range_diskBoundaryInclusion 3).notMem_of_mem_left
        (h_int x hxO) hbd
    omega

/-- A `2`-cell `f` is a boundary face (`(incidentVolumes C f).ncard = 1`) if and only if
`e '' (C ∩ openCell 2 f) ⊆ Set.range (TopCat.diskBoundaryInclusion 3)`. -/
theorem isBoundaryFace_iff_openCell_subset [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (e : C ≃ₜ TopCat.disk.{w} 3)
    (f : cell C 2) :
    IsBoundaryFace C f ↔
      (fun x : C ↦ e x) '' (Subtype.val ⁻¹' openCell (C := C) 2 f) ⊆
        Set.range (_root_.TopCat.diskBoundaryInclusion.{w} 3) := by
  rw [isBoundaryFace_iff, ncard_incidentVolumes_eq_one_iff C hdim e f]
  refine ⟨fun h y ⟨⟨x, hxC⟩, hxO, hy⟩ ↦ hy ▸ h x hxO, fun h x hxO ↦
    h ⟨⟨x, openCell_subset_complex 2 f hxO⟩, hxO, rfl⟩⟩

/-- A `2`-cell `f` is an interior face (`(incidentVolumes C f).ncard = 2`) if and only if
`e '' (C ∩ openCell 2 f) ⊆ Set.range (TopCat.ballInclusion 3)`. -/
theorem isInteriorFace_iff_openCell_subset [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (e : C ≃ₜ TopCat.disk.{w} 3)
    (f : cell C 2) :
    IsInteriorFace C f ↔
      (fun x : C ↦ e x) '' (Subtype.val ⁻¹' openCell (C := C) 2 f) ⊆
        Set.range (_root_.TopCat.ballInclusion.{w} 3) := by
  rw [isInteriorFace_iff, ncard_incidentVolumes_eq_two_iff C hdim e f]
  refine ⟨fun h y ⟨⟨x, hxC⟩, hxO, hy⟩ ↦ hy ▸ h x hxO, fun h x hxO ↦
    h ⟨⟨x, openCell_subset_complex 2 f hxO⟩, hxO, rfl⟩⟩

end FaceIncidence

/-! ### 2. Complete Dual Multigraph, Euler Identity, and Coboundary Ranks -/

section DualMultigraph

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- The **dual multigraph** `Topology.CWComplex.dualMultigraph C` of a CW complex `C` with cells of
dimension at most `3`:
- Vertices: `Option (cell C 3)`, where `some c` represents the `3`-cell `c` and `none` represents
  the exterior region.
- Edges: `cell C 2`, where each `2`-cell `f`:
  - links `some c₁` and `some c₂` when `incidentVolumes C f = {c₁, c₂}` (`c₁ ≠ c₂`),
  - links `some c` and `none` when `incidentVolumes C f = {c}` (boundary face),
  - and otherwise links `none` to `none` (when `incidentVolumes C f` is empty or has `≥ 3`
    elements; in a regular `3`-ball CW complex every `2`-cell has `ncard ∈ {1, 2}`). -/
def dualMultigraph : Graph (Option (cell C 3)) (cell C 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink f u v :=
    ((∃ c₁ c₂, c₁ ≠ c₂ ∧ incidentVolumes C f = {c₁, c₂} ∧
      ((u = some c₁ ∧ v = some c₂) ∨ (u = some c₂ ∧ v = some c₁))) ∨
    (∃ c, incidentVolumes C f = {c} ∧
      ((u = some c ∧ v = none) ∨ (u = none ∧ v = some c)))) ∨
    ((¬ ∃ c₁ c₂, c₁ ≠ c₂ ∧ incidentVolumes C f = {c₁, c₂}) ∧
      (¬ ∃ c, incidentVolumes C f = {c}) ∧ u = none ∧ v = none)
  isLink_symm := fun f _ ↦ ⟨fun u v h ↦ by
    rcases h with (⟨c₁, c₂, hne, hset, hpair⟩ | ⟨c, hset, hpair⟩) | ⟨h2, h1, hu, hv⟩
    · exact Or.inl (Or.inl ⟨c₁, c₂, hne, hset, hpair.symm.imp And.symm And.symm⟩)
    · exact Or.inl (Or.inr ⟨c, hset, hpair.symm.imp And.symm And.symm⟩)
    · exact Or.inr ⟨h2, h1, hv, hu⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro f u v a b huv hab
    rcases huv with (⟨c₁, c₂, hne, hset, hu1⟩ | ⟨c, hset, hu1⟩) | ⟨h2, h1, hu, hv⟩
    · rcases hab with (⟨d₁, d₂, hne', hset', ha1⟩ | ⟨d, hset', _⟩) | ⟨h2', _, _, _⟩
      · have hpair : ({c₁, c₂} : Set (cell C 3)) = {d₁, d₂} := hset.symm.trans hset'
        have hc1_mem : c₁ ∈ ({d₁, d₂} : Set (cell C 3)) := hpair ▸ mem_insert c₁ _
        have hc2_mem : c₂ ∈ ({d₁, d₂} : Set (cell C 3)) := hpair ▸ mem_insert_of_mem c₁ rfl
        rcases hu1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hc1_mem with rfl | rfl <;> tauto
        · rcases hc1_mem with rfl | rfl <;> tauto
        · rcases hc2_mem with rfl | rfl <;> tauto
        · rcases hc2_mem with rfl | rfl <;> tauto
      · exfalso
        have hpair : ({c₁, c₂} : Set (cell C 3)) = {d} := hset.symm.trans hset'
        have h1 : c₁ = d := mem_singleton_iff.mp (hpair ▸ mem_insert c₁ _)
        have h2 : c₂ = d := mem_singleton_iff.mp (hpair ▸ mem_insert_of_mem c₁ rfl)
        exact hne (h1.trans h2.symm)
      · exact (h2' ⟨c₁, c₂, hne, hset⟩).elim
    · rcases hab with (⟨d₁, d₂, hne', hset', _⟩ | ⟨d, hset', ha1⟩) | ⟨_, h1', _, _⟩
      · exfalso
        have hpair : ({d₁, d₂} : Set (cell C 3)) = {c} := hset'.symm.trans hset
        have h1 : d₁ = c := mem_singleton_iff.mp (hpair ▸ mem_insert d₁ _)
        have h2 : d₂ = c := mem_singleton_iff.mp (hpair ▸ mem_insert_of_mem d₁ rfl)
        exact hne' (h1.trans h2.symm)
      · have hmem : c ∈ ({d} : Set (cell C 3)) := by
          rw [← hset', hset]
          exact mem_singleton c
        have hcd : c = d := mem_singleton_iff.mp hmem
        subst hcd
        rcases hu1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          tauto
      · exact (h1' ⟨c, hset⟩).elim
    · rcases hab with (⟨c₁, c₂, hne', hset', _⟩ | ⟨c, hset', _⟩) | ⟨_, _, ha, hb⟩
      · exact (h2 ⟨c₁, c₂, hne', hset'⟩).elim
      · exact (h1 ⟨c, hset'⟩).elim
      · exact Or.inl (hu.trans ha.symm)
  edge_mem_iff_exists_isLink := fun f ↦ by
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ f⟩
    by_cases h2 : ∃ c₁ c₂, c₁ ≠ c₂ ∧ incidentVolumes C f = {c₁, c₂}
    · obtain ⟨c₁, c₂, hne, hset⟩ := h2
      exact ⟨some c₁, some c₂, Or.inl (Or.inl ⟨c₁, c₂, hne, hset, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · by_cases h1 : ∃ c, incidentVolumes C f = {c}
      · obtain ⟨c, hset⟩ := h1
        exact ⟨some c, none, Or.inl (Or.inr ⟨c, hset, Or.inl ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨none, none, Or.inr ⟨h2, h1, rfl, rfl⟩⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ mem_univ _

omit [T2Space X] in
@[simp]
lemma dualMultigraph_vertexSet : V(dualMultigraph C) = Set.univ := by rw [dualMultigraph]

omit [T2Space X] in
@[simp]
lemma dualMultigraph_edgeSet : E(dualMultigraph C) = Set.univ := by rw [dualMultigraph]

omit [T2Space X] in
lemma dualMultigraph_isLink_of_ncard_eq_one {f : cell C 2} {c : cell C 3}
    (hset : incidentVolumes C f = {c}) :
    (dualMultigraph C).IsLink f (some c) none :=
  Or.inl (Or.inr ⟨c, hset, Or.inl ⟨rfl, rfl⟩⟩)

omit [T2Space X] in
lemma dualMultigraph_isLink_of_ncard_eq_two {f : cell C 2} {c₁ c₂ : cell C 3}
    (hne : c₁ ≠ c₂) (hset : incidentVolumes C f = {c₁, c₂}) :
    (dualMultigraph C).IsLink f (some c₁) (some c₂) :=
  Or.inl (Or.inl ⟨c₁, c₂, hne, hset, Or.inl ⟨rfl, rfl⟩⟩)

/-- **Connectedness of the dual multigraph** (`\label{thm:dm-dual-multigraph-connected}`): for a
finite regular CW decomposition of `TopCat.disk 3`, `Topology.CWComplex.dualMultigraph C` is
connected. -/
theorem connected_dualMultigraph [CWComplex.IsRegular C] [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3)) :
    (dualMultigraph C).Connected := by
  classical
  have h_fin3 : _root_.Finite (cell C 3) := RelCWComplex.FiniteType.finite_cell 3
  have h_fin2 : _root_.Finite (cell C 2) := RelCWComplex.FiniteType.finite_cell 2
  let hft3 : Fintype (cell C 3) := Fintype.ofFinite (cell C 3)
  let hft2 : Fintype (cell C 2) := Fintype.ofFinite (cell C 2)
  have hVne : V(dualMultigraph C).Nonempty := ⟨none, mem_univ _⟩
  rw [Graph.connected_iff_forall_closed hVne]
  intro H hHG hHne
  by_contra hne_G
  have hV_sub : V(H) ⊂ V(dualMultigraph C) := by
    refine ssubset_iff_subset_ne.mpr ⟨hHG.le.vertexSet_mono, fun hVeq ↦ hne_G ?_⟩
    exact hHG.isInducedSubgraph.ext_of_vertexSet hVeq
  let R := ULift.{w} (ZMod 2)
  let inSide : Option (cell C 3) → Prop := fun v ↦
    if none ∈ V(H) then v ∉ V(H) else v ∈ V(H)
  have h_some_ex : ∃ c : cell C 3, inSide (some c) := by
    by_cases hn : none ∈ V(H)
    · obtain ⟨v, _, hvnot⟩ := Set.exists_of_ssubset hV_sub
      rcases v with _ | c
      · exact (hvnot hn).elim
      · exact ⟨c, by dsimp [inSide]; rw [ite_eq_left hn]; exact hvnot⟩
    · obtain ⟨v, hv⟩ := hHne
      rcases v with _ | c
      · exact (hn hv).elim
      · exact ⟨c, by dsimp [inSide]; rw [ite_eq_right hn]; exact hv⟩
  let M := ModuleCat.of R R
  let z_coeff : cell C 3 → R := fun c ↦ if inSide (some c) then 1 else 0
  let b3X := (TauCeti.cellularChainBasis C R 3).map
    (eqToIso (TauCeti.cellularChainComplex_X C M 3).symm).toLinearEquiv
  let b2X := (TauCeti.cellularChainBasis C R 2).map
    (eqToIso (TauCeti.cellularChainComplex_X C M 2).symm).toLinearEquiv
  let z : (TauCeti.cellularChainComplex C M).X 3 :=
    ∑ c : cell C 3, z_coeff c • b3X c
  have hz_cycle : (TauCeti.cellularChainComplex C M).d 3 2 z = 0 := by
    have h_basis (c : cell C 3) :
        (TauCeti.cellularChainComplex C M).d 3 2 (b3X c) =
        ∑ f : cell C 2, TauCeti.cellularIncidence C R 2 f c • b2X f := by
      rw [TauCeti.cellularChainComplex_d]
      change ((eqToHom (TauCeti.cellularChainComplex_X C M 3) ≫
          TauCeti.cellularDifferential C M 2 ≫
          eqToHom (TauCeti.cellularChainComplex_X C M 2).symm).hom
        ((eqToHom (TauCeti.cellularChainComplex_X C M 3).symm).hom
          (TauCeti.cellularChainBasis C R 3 c))) = _
      have h_id : eqToHom (TauCeti.cellularChainComplex_X C M 3).symm ≫
          eqToHom (TauCeti.cellularChainComplex_X C M 3) = 𝟙 _ := by simp
      have h_app : (eqToHom (TauCeti.cellularChainComplex_X C M 3)).hom
          ((eqToHom (TauCeti.cellularChainComplex_X C M 3).symm).hom
            (TauCeti.cellularChainBasis C R 3 c)) = TauCeti.cellularChainBasis C R 3 c :=
        congrArg (fun g ↦ g.hom (TauCeti.cellularChainBasis C R 3 c)) h_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h_app]
      rw [TauCeti.cellularDifferential_basis, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [map_smul, TauCeti.cellularBoundaryColumn_apply]
      rfl
    have h_eq0 : ∀ f : cell C 2,
        ∑ c : cell C 3, z_coeff c * TauCeti.cellularIncidence C R 2 f c = 0 := by
      intro f
      have h1 := one_le_ncard_incidentVolumes C hdim hBall f
      have h2 := ncard_incidentVolumes_le_two C hdim hBall f
      rcases (show (incidentVolumes C f).ncard = 1 ∨ (incidentVolumes C f).ncard = 2 by omega) with
          hc1 | hc2
      · obtain ⟨c₀, hc₀⟩ := Set.ncard_eq_one.mp hc1
        have hlink : (dualMultigraph C).IsLink f (some c₀) none :=
          dualMultigraph_isLink_of_ncard_eq_one C hc₀
        have h_same : some c₀ ∈ V(H) ↔ none ∈ V(H) := hHG.mem_iff_of_isLink hlink
        have hc₀_not : ¬ inSide (some c₀) := by
          dsimp only [inSide]
          split_ifs with hn
          · exact not_not.mpr (h_same.mpr hn)
          · exact mt h_same.mp hn
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [cellularIncidence_uliftZMod2_eq_ite]
        by_cases hcf : c ∈ incidentVolumes C f
        · have hceq : c = c₀ := by rw [hc₀] at hcf; exact mem_singleton_iff.mp hcf
          subst hceq
          simp [z_coeff, hc₀_not]
        · simp [hcf]
      · obtain ⟨c₁, c₂, hne, hc₁₂⟩ := Set.ncard_eq_two.mp hc2
        have hlink : (dualMultigraph C).IsLink f (some c₁) (some c₂) :=
          dualMultigraph_isLink_of_ncard_eq_two C hne hc₁₂
        have h_same : some c₁ ∈ V(H) ↔ some c₂ ∈ V(H) := hHG.mem_iff_of_isLink hlink
        have h_inSide_iff : inSide (some c₁) ↔ inSide (some c₂) := by
          dsimp only [inSide]
          split_ifs <;> simp [h_same]
        have h_sum_eq : ∑ c : cell C 3,
            z_coeff c * (if c ∈ incidentVolumes C f then (1 : R) else 0) =
            z_coeff c₁ + z_coeff c₂ := by
          have hc1m : c₁ ∈ incidentVolumes C f := by rw [hc₁₂]; exact mem_insert _ _
          have hc2m : c₂ ∈ incidentVolumes C f := by rw [hc₁₂]; exact mem_insert_of_mem _ rfl
          have h_add : ∑ c : cell C 3,
              z_coeff c * (if c ∈ incidentVolumes C f then (1 : R) else 0) =
              z_coeff c₁ * (if c₁ ∈ incidentVolumes C f then (1 : R) else 0) +
              z_coeff c₂ * (if c₂ ∈ incidentVolumes C f then (1 : R) else 0) :=
            Finset.sum_eq_add c₁ c₂ hne
              (fun c _ hc ↦ by
                have hnot : c ∉ incidentVolumes C f := by
                  rw [hc₁₂]
                  rintro (rfl | rfl)
                  · exact hc.1 rfl
                  · exact hc.2 rfl
                rw [ite_eq_right hnot, mul_zero])
              (fun h ↦ absurd (Finset.mem_univ c₁) h)
              (fun h ↦ absurd (Finset.mem_univ c₂) h)
          rw [h_add, ite_eq_left hc1m, ite_eq_left hc2m, mul_one, mul_one]
        have h_rw_inc : ∀ c : cell C 3,
            TauCeti.cellularIncidence C R 2 f c = if c ∈ incidentVolumes C f then 1 else 0 :=
          fun c ↦ cellularIncidence_uliftZMod2_eq_ite C f c
        simp_rw [h_rw_inc]
        rw [h_sum_eq]
        by_cases hs : inSide (some c₁)
        · have hs2 : inSide (some c₂) := h_inSide_iff.mp hs
          have hzc1 : z_coeff c₁ = 1 := ite_eq_left hs
          have hzc2 : z_coeff c₂ = 1 := ite_eq_left hs2
          rw [hzc1, hzc2]
          decide
        · have hs2 : ¬ inSide (some c₂) := fun h ↦ hs (h_inSide_iff.mpr h)
          have hzc1 : z_coeff c₁ = 0 := ite_eq_right hs
          have hzc2 : z_coeff c₂ = 0 := ite_eq_right hs2
          rw [hzc1, hzc2, add_zero]
    rw [map_sum]
    simp only [map_smul, h_basis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [← Finset.sum_smul, h_eq0 f, zero_smul]
  obtain ⟨e⟩ := hBall
  have hContr : ContractibleSpace ↥C := e.contractibleSpace
  have hEx : (TauCeti.cellularChainComplex C M).ExactAt 3 :=
    @TauCeti.exactAt_cellularChainComplex_of_contractibleSpace X _ _ C _ _ _ _ _ M
      (fun _ ↦ inferInstance) hContr 2 inferInstance
  have h_empty4 : IsEmpty (cell C 4) := hdim 4 le_rfl
  have hZ4 : IsZero ((TauCeti.cellularChainComplex C M).X 4) := by
    rw [TauCeti.cellularChainComplex_X]
    exact TauCeti.isZero_cellularChainGroup C 4 M
  have h_d4 : (TauCeti.cellularChainComplex C M).d 4 3 = 0 := hZ4.eq_of_src _ _
  have h_mono : Mono ((TauCeti.cellularChainComplex C M).d 3 2) := by
    have hex_sc : ((TauCeti.cellularChainComplex C M).sc' 4 3 2).Exact :=
      ((TauCeti.cellularChainComplex C M).exactAt_iff' 4 3 2 (by simp) (by simp)).mp hEx
    exact hex_sc.mono_g h_d4
  have hz0 : z = 0 := (ModuleCat.mono_iff_injective _).mp h_mono (hz_cycle.trans (map_zero _).symm)
  obtain ⟨c₀, hc₀⟩ := h_some_ex
  have hrepr : b3X.repr z c₀ = 0 := by rw [hz0, map_zero, Finsupp.zero_apply]
  have hrepr_val : b3X.repr z c₀ = z_coeff c₀ := by
    change b3X.repr (∑ c : cell C 3, z_coeff c • b3X c) c₀ = z_coeff c₀
    rw [map_sum]
    change (∑ c : cell C 3, b3X.repr (z_coeff c • b3X c)) c₀ = z_coeff c₀
    rw [Finset.sum_apply', Finset.sum_eq_single c₀
      (fun c _ hc ↦ by simp [map_smul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hc.symm])
      (fun h ↦ absurd (Finset.mem_univ c₀) h)]
    simp [Module.Basis.repr_self]
  rw [hrepr_val] at hrepr
  simp only [z_coeff, ite_eq_left hc₀] at hrepr
  exact one_ne_zero hrepr

end DualMultigraph

/-! ### 3. Euler Characteristic and Cellular Coboundary Exactness & Ranks -/

section EulerAndCoboundaryRanks

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- **Euler identity for regular `3`-ball CW complexes** (`\label{thm:dm-ball-homology-ranks}`):
for a finite CW complex `C` with cells of dimension at most `3` homeomorphic to `TopCat.disk 3`,
`(V : ℤ) - E + F - T = 1`. -/
theorem cwEulerChar_ball [RelCWComplex.Finite C] (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m))
    (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3)) :
    (Nat.card (cell C 0) : ℤ) - Nat.card (cell C 1) + Nat.card (cell C 2) -
      Nat.card (cell C 3) = 1 := by
  obtain ⟨e⟩ := hBall
  have hContr : ContractibleSpace ↥C := e.contractibleSpace
  have heuler : TauCeti.cwEulerChar C = 1 := by
    rw [← TauCeti.eulerChar_cwComplex C]
    exact @TauCeti.eulerChar_of_contractibleSpace C _ hContr
  rw [TauCeti.cwEulerChar_eq_sum_range C hdim, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at heuler
  norm_num at heuler
  linarith

private lemma exact_cellularCochainComplex_ball (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (k : Type w) [Field k] (n : ℕ) (hn : 0 < n) :
    (TauCeti.cellularCochainComplex C (ModuleCat.of k k) k (ModuleCat.of k k)).ExactAt n := by
  obtain ⟨e⟩ := hBall
  have hContr : ContractibleSpace ↥C := e.contractibleSpace
  have hEx : (TauCeti.cellularChainComplex C (ModuleCat.of k k)).ExactAt n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact @TauCeti.exactAt_cellularChainComplex_of_contractibleSpace X _ _ C _ _ _ _ _
      (ModuleCat.of k k) (fun _ ↦ inferInstance) hContr m inferInstance
  have hZ_hom : IsZero ((TauCeti.cellularChainComplex C (ModuleCat.of k k)).homology n) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ n).mp hEx
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hProj (m : ℕ) :
      Projective ((TauCeti.cellularChainComplex C (ModuleCat.of k k)).homology m) := by
    have : Module.Free k ((TauCeti.cellularChainComplex C (ModuleCat.of k k)).homology m) :=
      Module.Free.of_divisionRing k _
    have : Module.Projective k ((TauCeti.cellularChainComplex C (ModuleCat.of k k)).homology m) :=
      Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  have h_bij : Function.Bijective (TauCeti.cellularKronecker C (ModuleCat.of k k) k
      (ModuleCat.of k k) n) :=
    TauCeti.cellularKronecker_bijective_of_projective_lt C (ModuleCat.of k k) (ModuleCat.of k k)
      n (fun j _ ↦ hProj j)
  have h_sub : Subsingleton ((TauCeti.cellularCochainComplex C (ModuleCat.of k k) k
      (ModuleCat.of k k)).homology n) := by
    let eqv := LinearEquiv.ofBijective _ h_bij
    refine ⟨fun x y ↦ eqv.injective (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))⟩
    have hz : z = 0 := (ModuleCat.isZero_iff_subsingleton.mp hZ_hom).elim z 0
    simp [hz]
  exact ModuleCat.isZero_iff_subsingleton.mpr h_sub

/-- **Positive-degree cellular coboundary exactness over any field**
(`\label{thm:dm-ball-homology-ranks}`): for a CW complex homeomorphic to `TopCat.disk 3` and any
field `k`, the coordinate cellular coboundary sequence
`C^0 → C^1 → C^2 → C^3 → 0` is exact at every degree `n ≥ 1`. -/
theorem exact_cellularCoboundary_ball (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (k : Type w) [Field k] (n : ℕ) (hn : 0 < n) :
    (TauCeti.cellularCoordCochainComplex C k k (ModuleCat.of k k)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hZ := (HomologicalComplex.exactAt_iff_isZero_homology _ n).mp
    (exact_cellularCochainComplex_ball C hBall k n hn)
  exact hZ.of_iso ((TauCeti.cellularCohomologyCoordEquiv C k (ModuleCat.of k k) n).symm.toModuleIso)

/-- Helper identifying `exactAt (n + 1)` of `cellularCoordCochainComplex` with
`range (cellularCoboundary n) = ker (cellularCoboundary (n + 1))`. -/
private lemma range_eq_ker_cellularCoboundary_of_exactAt
    (k : Type w) [Field k] (n : ℕ)
    (hex : (TauCeti.cellularCoordCochainComplex C k k (ModuleCat.of k k)).ExactAt (n + 1)) :
    LinearMap.range (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) n) =
      LinearMap.ker (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) (n + 1)) := by
  have hex_sc := ((TauCeti.cellularCoordCochainComplex C k k (ModuleCat.of k k)).exactAt_iff'
    n (n + 1) (n + 2) (by simp) (by simp)).mp hex
  let hX0 := TauCeti.cellularCoordCochainComplex_X C k k (ModuleCat.of k k) n
  let hX1 := TauCeti.cellularCoordCochainComplex_X C k k (ModuleCat.of k k) (n + 1)
  let hX2 := TauCeti.cellularCoordCochainComplex_X C k k (ModuleCat.of k k) (n + 2)
  let S0 : ShortComplex (ModuleCat.{w} k) :=
    ShortComplex.mk
      (ModuleCat.ofHom (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) n))
      (ModuleCat.ofHom (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) (n + 1)))
      (by
        ext φ j
        exact congrFun (TauCeti.cellularCoboundary_cellularCoboundary_apply C k k
          (ModuleCat.of k k) n φ) j)
  have hex0 : S0.Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (eqToIso hX0) (eqToIso hX1) (eqToIso hX2)
      (by simp [S0, TauCeti.cellularCoordCochainComplex_d])
      (by simp [S0, TauCeti.cellularCoordCochainComplex_d]))).mp hex_sc
  exact hex0.moduleCat_range_eq_ker

/-- Exactness `range (δ^0) = ker (δ^1)` for a `3`-ball CW complex over any field `k`. -/
theorem exact_cellularCoboundary_zero_one_ball (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (k : Type w) [Field k] :
    LinearMap.range (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0) =
      LinearMap.ker (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 1) :=
  range_eq_ker_cellularCoboundary_of_exactAt C k 0
    (exact_cellularCoboundary_ball C hBall k 1 (by decide))

/-- Exactness `range (δ^1) = ker (δ^2)` for a `3`-ball CW complex over any field `k`. -/
theorem exact_cellularCoboundary_one_two_ball (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (k : Type w) [Field k] :
    LinearMap.range (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 1) =
      LinearMap.ker (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 2) :=
  range_eq_ker_cellularCoboundary_of_exactAt C k 1
    (exact_cellularCoboundary_ball C hBall k 2 (by decide))

/-- **Surjectivity of `δ^2`** (`\label{thm:dm-ball-homology-ranks}`): for a CW complex of
dimension at most `3` homeomorphic to `TopCat.disk 3` and any field `k`,
`TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 2 : (cell C 2 → k) →ₗ[k] (cell C 3 → k)`
is surjective. -/
theorem surjective_cellularCoboundary_two_ball (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m))
    (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3)) (k : Type w) [Field k] :
    Function.Surjective (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 2) := by
  have h_eq := range_eq_ker_cellularCoboundary_of_exactAt C k 2
    (exact_cellularCoboundary_ball C hBall k 3 (by decide))
  have h_empty4 : IsEmpty (cell C 4) := hdim 4 le_rfl
  have h_zero3 : TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 3 = 0 := by
    ext φ j
    exact (h_empty4.false j).elim
  rw [h_zero3, LinearMap.ker_zero] at h_eq
  exact LinearMap.range_eq_top.mp h_eq

/-- **Rank of `δ^2`**: `dim (range δ^2) = T = Nat.card (cell C 3)`. -/
theorem finrank_range_cellularCoboundary_two_ball [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (k : Type w) [Field k] :
    Module.finrank k (LinearMap.range (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 2)) =
      Nat.card (cell C 3) := by
  have h_fin3 : _root_.Finite (cell C 3) := RelCWComplex.FiniteType.finite_cell 3
  let hft3 : Fintype (cell C 3) := Fintype.ofFinite (cell C 3)
  rw [LinearMap.range_eq_top.mpr (surjective_cellularCoboundary_two_ball C hdim hBall k),
    finrank_top, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **Rank of `δ^0`**: `dim (range δ^0) = V - 1 = Nat.card (cell C 0) - 1`. -/
theorem finrank_range_cellularCoboundary_zero_ball [RelCWComplex.Finite C]
    (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3)) (k : Type w) [Field k] :
    Module.finrank k (LinearMap.range (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0)) + 1 =
      Nat.card (cell C 0) := by
  have h_fin0 : _root_.Finite (cell C 0) := RelCWComplex.FiniteType.finite_cell 0
  let hft0 : Fintype (cell C 0) := Fintype.ofFinite (cell C 0)
  have h_rk0 : Module.finrank k ((TauCeti.cellularCoordCochainComplex C k k
      (ModuleCat.of k k)).homology 0) = 1 := by
    obtain ⟨e⟩ := hBall
    have hContr : ContractibleSpace ↥C := e.contractibleSpace
    let eqv1 := (TauCeti.cellularCohomologyCoordEquiv C k (ModuleCat.of k k) 0).symm
    let eqv2 := LinearEquiv.ofBijective _ (TauCeti.cellularKronecker_bijective_zero C
      (ModuleCat.of k k) k (ModuleCat.of k k))
    have h_rk_H0 : Module.finrank k ((TauCeti.cellularChainComplex C
        (ModuleCat.of k k)).homology 0) = 1 := by
      rw [(TauCeti.cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of k k)
        0).toLinearEquiv.finrank_eq,
        @ModuleCat.finrank_singularHomology_of_contractibleSpace k _ (ModuleCat.of k k)
          (TopCat.of C) hContr _ 0,
        ite_eq_left rfl, Module.finrank_self]
    have h_fin_H0 : Module.Finite k ((TauCeti.cellularChainComplex C
        (ModuleCat.of k k)).homology 0) := by
      have := TauCeti.finite_cellularHomology C (ModuleCat.of k k) 0
      infer_instance
    have h_hom : ((TauCeti.cellularChainComplex C (ModuleCat.of k k)).homology 0 ⟶
        ModuleCat.of k k) ≃ₗ[k]
        (((TauCeti.cellularChainComplex C (ModuleCat.of k k)).homology 0 : ModuleCat k) →ₗ[k]
          k) :=
      { toFun := fun f ↦ f.hom
        invFun := fun f ↦ ModuleCat.ofHom f
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [(eqv1.trans (eqv2.trans h_hom)).finrank_eq, Module.finrank_linearMap, h_rk_H0,
      Module.finrank_self, mul_one]
  let L := TauCeti.cellularCoordCochainComplex C k k (ModuleCat.of k k)
  have h_shape : L.d 0 0 = 0 := L.shape 0 0 (by simp)
  have hH0_iso : L.homology 0 ≅
      ModuleCat.of k (LinearMap.ker (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0)) := by
    let S := L.sc' 0 0 1
    have hf0 : S.f = 0 := h_shape
    have hX0 := TauCeti.cellularCoordCochainComplex_X C k k (ModuleCat.of k k) 0
    have hX1 := TauCeti.cellularCoordCochainComplex_X C k k (ModuleCat.of k k) 1
    let heqv := (eqToIso hX0).toLinearEquiv
    let heqv1 := (eqToIso hX1.symm).toLinearEquiv
    have hg_eq : S.g.hom = (heqv1.toLinearMap.comp
        (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0)).comp heqv.toLinearMap := by
      change (L.d 0 1).hom = _
      rw [TauCeti.cellularCoordCochainComplex_d]
      rfl
    have h_ker_iso : LinearMap.ker S.g.hom ≃ₗ[k]
        LinearMap.ker (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0) :=
      { toFun := fun v ↦ ⟨heqv v.1, by
          have hv' : S.g.hom v.1 = 0 := LinearMap.mem_ker.mp v.2
          have hv'' := (congrArg (fun φ ↦ φ v.1) hg_eq).symm.trans hv'
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hv''
          exact heqv1.injective (hv''.trans (map_zero _).symm)⟩
        invFun := fun b ↦ ⟨heqv.symm b.1, by
          rw [LinearMap.mem_ker]
          have hb : ((heqv1.toLinearMap.comp
              (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0)).comp heqv.toLinearMap)
              (heqv.symm b.1) = 0 := by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heqv.apply_symm_apply,
              LinearMap.mem_ker.mp b.2, map_zero]
          exact (congrArg (fun φ ↦ φ (heqv.symm b.1)) hg_eq).trans hb⟩
        left_inv := fun v ↦ Subtype.ext (heqv.symm_apply_apply v.1)
        right_inv := fun b ↦ Subtype.ext (heqv.apply_symm_apply b.1)
        map_add' := fun a b ↦ by ext; simp
        map_smul' := fun r a ↦ by ext; simp }
    exact L.homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
      (S.asIsoHomologyπ hf0).symm ≪≫
      S.moduleCatCyclesIso ≪≫
      h_ker_iso.toModuleIso
  have h_rk_ker : Module.finrank k (LinearMap.ker
      (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0)) = 1 := by
    rw [← hH0_iso.toLinearEquiv.finrank_eq]
    exact h_rk0
  have h_rn := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 0)
  rw [h_rk_ker, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h_rn
  exact h_rn

/-- **Rank of `δ^1`**: `dim (range δ^1) = F - T = Nat.card (cell C 2) - Nat.card (cell C 3)`. -/
theorem finrank_range_cellularCoboundary_one_ball [RelCWComplex.Finite C]
    (hdim : ∀ m, 4 ≤ m → IsEmpty (cell C m)) (hBall : Nonempty (C ≃ₜ TopCat.disk.{w} 3))
    (k : Type w) [Field k] :
    Module.finrank k (LinearMap.range (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 1)) +
      Nat.card (cell C 3) = Nat.card (cell C 2) := by
  have h_fin2 : _root_.Finite (cell C 2) := RelCWComplex.FiniteType.finite_cell 2
  have h_fin3 : _root_.Finite (cell C 3) := RelCWComplex.FiniteType.finite_cell 3
  let hft2 : Fintype (cell C 2) := Fintype.ofFinite (cell C 2)
  let hft3 : Fintype (cell C 3) := Fintype.ofFinite (cell C 3)
  have h_rn := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.cellularCoboundary C k k (ModuleCat.of k k) 2)
  rw [finrank_range_cellularCoboundary_two_ball C hdim hBall k,
    ← exact_cellularCoboundary_one_two_ball C hBall k,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h_rn
  exact h_rn.symm.trans (add_comm _ _) ▸ rfl

end EulerAndCoboundaryRanks

end Topology.CWComplex

