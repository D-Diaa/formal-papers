module

public import PaperLib.AlgebraicTopology.DiscreteMorse.BallDual

import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Finite Geometric Simplicial Complex Realization Bridge

This module implements the simplicial realization bridge
(`\label{prop:dm-simplicial-realization-bridge}`), connecting finite geometric simplicial complexes
`K : Geometry.SimplicialComplex ℝ E` (in a real normed space `E`, and specifically
`EuclideanSpace ℝ (Fin 3)`) with the regular CW complex framework of
`PaperLib.AlgebraicTopology.DiscreteMorse.BallComplex` and
`PaperLib.AlgebraicTopology.DiscreteMorse.BallDual`:

1. **Regularity of weak simplicial realizations**:
   `Topology.CWComplex.isRegular_realizationCWComplex` equips `Set.univ : Set K.Realization` with
   `Topology.CWComplex.IsRegular` via `RelCWComplex.isRegular_iff_injOn`.
2. **Active-complex geometric realization homeomorphism**:
   for any finite `K : Geometry.SimplicialComplex ℝ E`,
   `Geometry.SimplicialComplex.activeComplexRealizationHomeomorph` constructs a canonical
   homeomorphism `K.toPreAbstractSimplicialComplex.activeComplex.Realization ≃ₜ K.space`,
   carrying barycentric coordinates to convex combinations in `E` and mapping distinct open
   simplices to disjoint intrinsic interiors of faces of `K`.
3. **Dimension bound and transferred `3`-ball face incidence & dual multigraph**:
   in `EuclideanSpace ℝ (Fin 3)`, affine independence bounds every face cardinality to at most `4`
   (`Geometry.SimplicialComplex.card_le_four_of_mem_faces`), so every cell has dimension at most
   `3`. When `K.space ≃ₜ TopCat.disk 3`, every `2`-simplex `f` has `1 ≤ deg ≤ 2` incident
   `3`-simplices (`Geometry.SimplicialComplex.one_le_ncard_incidentTetrahedra`,
   `Geometry.SimplicialComplex.ncard_incidentTetrahedra_le_two`), and the tetrahedral dual
   multigraph `Geometry.SimplicialComplex.dualMultigraph K` is connected
   (`Geometry.SimplicialComplex.connected_dualMultigraph`).

## Main declarations

- `Topology.CWComplex.isRegular_realizationCWComplex`
- `Geometry.SimplicialComplex.activeComplexRealizationHomeomorph`
- `Geometry.SimplicialComplex.card_le_four_of_mem_faces`
- `Geometry.SimplicialComplex.incidentTetrahedra`
- `Geometry.SimplicialComplex.one_le_ncard_incidentTetrahedra`
- `Geometry.SimplicialComplex.ncard_incidentTetrahedra_le_two`
- `Geometry.SimplicialComplex.dualMultigraph`
- `Geometry.SimplicialComplex.connected_dualMultigraph`
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology Topology.RelCWComplex
open scoped Graph

/-! ### 1. Regularity of Weak Simplicial Realizations -/

namespace Topology.CWComplex

/-- The weak geometric realization of an abstract simplicial complex on a linearly ordered vertex
type is a regular CW complex: every characteristic map is injective on `closedBall 0 1` by
`AbstractSimplicialComplex.RealizationCell.injOn_characteristicMap_closedBall`. -/
instance isRegular_realizationCWComplex {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) :
    let _ := AbstractSimplicialComplex.realizationCWComplex K
    RelCWComplex.IsRegular (Set.univ : Set K.Realization) :=
  let _ := AbstractSimplicialComplex.realizationCWComplex K
  (RelCWComplex.isRegular_iff_injOn (Set.univ : Set K.Realization)).mpr fun _ c ↦ by
    let d := AbstractSimplicialComplex.realizationCellEquiv K _ c
    have hd : (AbstractSimplicialComplex.realizationCellEquiv K _).symm d = c :=
      Equiv.symm_apply_apply _ _
    rw [← hd, AbstractSimplicialComplex.map_realizationCellEquiv_symm]
    exact AbstractSimplicialComplex.RealizationCell.injOn_characteristicMap_closedBall d

end Topology.CWComplex

/-! ### 2. Finite Geometric Simplicial Complex Realization Bridge -/

open PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex (activeComplex mem_activeComplex_iff)

namespace Geometry.SimplicialComplex

section ActiveComplexRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinates of any point `x : K.Realization` are nonnegative and sum to `1`. -/
private lemma realization_nonneg_and_sum_eq_one {ι : Type*} {K : AbstractSimplicialComplex ι}
    (x : K.Realization) :
    (∀ v, 0 ≤ x.1 v) ∧ ∑ v ∈ x.1.support, x.1 v = 1 := by
  classical
  have hx := AbstractSimplicialComplex.mem_realization_iff.mp x.2
  obtain ⟨σ, _, hxσ⟩ := hx
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff] at hxσ
  exact ⟨hxσ.1, hxσ.2.1⟩

/-- Canonical evaluation map from the realization of
`K.toPreAbstractSimplicialComplex.activeComplex` to `K.space` given by convex combinations of
active vertices. -/
private def activeComplexEval (K : SimplicialComplex ℝ E) :
    (activeComplex K.toPreAbstractSimplicialComplex).Realization → K.space := fun x ↦
  ⟨∑ v ∈ x.1.support, x.1 v • (v.1 : E), by
    classical
    let σ : Finset E := x.1.support.map (Function.Embedding.subtype _)
    have hσ_mem : σ ∈ K.faces := AbstractSimplicialComplex.support_mem _ x
    refine mem_space_iff.mpr ⟨σ, hσ_mem, ?_⟩
    rw [Finset.mem_convexHull']
    obtain ⟨hnonneg, hsum⟩ := realization_nonneg_and_sum_eq_one x
    let w : E → ℝ := fun y ↦
      if hy : ({y} : Finset E) ∈ K.toPreAbstractSimplicialComplex then x.1 ⟨y, hy⟩ else 0
    refine ⟨w, fun y _ ↦ ?_, ?_, ?_⟩
    · dsimp only [w]
      split_ifs with hy
      · exact hnonneg ⟨y, hy⟩
      · exact le_rfl
    · rw [Finset.sum_map]
      have h_eq : ∑ v ∈ x.1.support, w (Function.Embedding.subtype _ v) =
          ∑ v ∈ x.1.support, x.1 v :=
        Finset.sum_congr rfl fun v _ ↦ by simp [w, v.2]
      exact h_eq.trans hsum
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [w, v.2]⟩

private lemma continuous_activeComplexEval (K : SimplicialComplex ℝ E)
    (hfin : K.faces.Finite) : Continuous (activeComplexEval K) := by
  classical
  have hV : {v : E | ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex}.Finite := by
    refine Set.Finite.of_finite_image (f := fun v : E ↦ ({v} : Finset E))
      (hfin.subset ?_) (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  have hft : Fintype {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} := hV.fintype
  have hcomp : Continuous (fun x : (activeComplex K.toPreAbstractSimplicialComplex).Realization ↦
      ∑ v : {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex},
        x.1 v • (v.1 : E)) := by
    have hsum : ∀ (s : Finset {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex}),
        Continuous (fun x : (activeComplex K.toPreAbstractSimplicialComplex).Realization ↦
          ∑ v ∈ s, x.1 v • (v.1 : E)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        exact (((continuous_apply a).comp (AbstractSimplicialComplex.continuous_realization_coe
          _)).smul continuous_const).add ih
    exact hsum Finset.univ
  refine (hcomp.congr fun x ↦ ?_).subtype_mk _
  rw [← Finset.sum_subset (Finset.subset_univ x.1.support)]
  intro v _ hv
  simp [Finsupp.notMem_support_iff.mp hv]

/-- **Canonical homeomorphism `K.activeComplex.Realization ≃ₜ K.space`**
(`\label{prop:dm-simplicial-realization-bridge}`): for any finite geometric simplicial complex
`K : Geometry.SimplicialComplex ℝ E`, the weak realization of the active abstract simplicial
complex `K.toPreAbstractSimplicialComplex.activeComplex` is homeomorphic to `K.space`. -/
def activeComplexRealizationHomeomorph (K : SimplicialComplex ℝ E) (hfin : K.faces.Finite) :
    (activeComplex K.toPreAbstractSimplicialComplex).Realization ≃ₜ K.space := by
  classical
  have hfin_act : (activeComplex K.toPreAbstractSimplicialComplex).faces.Finite := by
    refine Set.Finite.of_finite_image (f := fun σ ↦ σ.map (Function.Embedding.subtype _)) ?_
      (fun a _ b _ h ↦ Finset.map_injective _ h)
    refine hfin.subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact hσ
  have hcomp : CompactSpace (activeComplex K.toPreAbstractSimplicialComplex).Realization :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ hfin_act
  have hbij : Function.Bijective (activeComplexEval K) := by
    constructor
    · intro x y hxy
      have hxyE : (activeComplexEval K x : E) = (activeComplexEval K y : E) :=
        congrArg Subtype.val hxy
      let σx : Finset E := x.1.support.map (Function.Embedding.subtype _)
      let σy : Finset E := y.1.support.map (Function.Embedding.subtype _)
      have hσx : σx ∈ K.faces := AbstractSimplicialComplex.support_mem _ x
      have hσy : σy ∈ K.faces := AbstractSimplicialComplex.support_mem _ y
      have h_sum_eq (z : (activeComplex K.toPreAbstractSimplicialComplex).Realization) :
          let σz : Finset E := z.1.support.map (Function.Embedding.subtype _)
          ∀ (hσz : σz ∈ K.faces),
          let w : σz → ℝ := fun p ↦ z.1 ⟨p.1, K.down_closed hσz
            (Finset.singleton_subset_iff.mpr p.2) (Finset.singleton_nonempty _)⟩
          ∑ p : σz, w p = ∑ v ∈ z.1.support, z.1 v ∧
          ∑ p : σz, w p • (p.1 : E) = ∑ v ∈ z.1.support, z.1 v • (v.1 : E) := by
        intro σz hσz w
        have h1 : (∑ p : σz, w p) = ∑ v ∈ z.1.support, z.1 v :=
          Finset.sum_bij (fun p _ ↦ ⟨p.1, K.down_closed hσz
              (Finset.singleton_subset_iff.mpr p.2) (Finset.singleton_nonempty _)⟩)
            (fun p _ ↦ by
              have hp : p.1 ∈ σz := p.2
              rw [Finset.mem_map] at hp
              obtain ⟨q, hq, hqp⟩ := hp
              have hq' : (⟨p.1, K.down_closed hσz (Finset.singleton_subset_iff.mpr p.2)
                  (Finset.singleton_nonempty _)⟩ :
                  {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex}) = q :=
                Subtype.ext hqp.symm
              exact hq' ▸ hq)
            (fun a _ b _ hab ↦ Subtype.ext (congrArg (Subtype.val :
              {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} → E) hab))
            (fun q hq ↦ ⟨⟨q.1, Finset.mem_map.mpr ⟨q, hq, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have h2 : (∑ p : σz, w p • (p.1 : E)) = ∑ v ∈ z.1.support, z.1 v • (v.1 : E) :=
          Finset.sum_bij (fun p _ ↦ ⟨p.1, K.down_closed hσz
              (Finset.singleton_subset_iff.mpr p.2) (Finset.singleton_nonempty _)⟩)
            (fun p _ ↦ by
              have hp : p.1 ∈ σz := p.2
              rw [Finset.mem_map] at hp
              obtain ⟨q, hq, hqp⟩ := hp
              have hq' : (⟨p.1, K.down_closed hσz (Finset.singleton_subset_iff.mpr p.2)
                  (Finset.singleton_nonempty _)⟩ :
                  {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex}) = q :=
                Subtype.ext hqp.symm
              exact hq' ▸ hq)
            (fun a _ b _ hab ↦ Subtype.ext (congrArg (Subtype.val :
              {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} → E) hab))
            (fun q hq ↦ ⟨⟨q.1, Finset.mem_map.mpr ⟨q, hq, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        exact ⟨h1, h2⟩
      have h_in_int : ∀ (z : (activeComplex K.toPreAbstractSimplicialComplex).Realization),
          let σz : Finset E := z.1.support.map (Function.Embedding.subtype _)
          (hσz : σz ∈ K.faces) →
          (activeComplexEval K z : E) ∈ intrinsicInterior ℝ (convexHull ℝ (σz : Set E)) := by
        intro z σz hσz
        obtain ⟨hnonneg, hsum⟩ := realization_nonneg_and_sum_eq_one z
        rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype,
          AffineIndependent.mem_intrinsicInterior_convexHull_iff (K.indep hσz)]
        let w : σz → ℝ := fun p ↦
          z.1 ⟨p.1, K.down_closed hσz (Finset.singleton_subset_iff.mpr p.2)
            (Finset.singleton_nonempty _)⟩
        have hw_pos : ∀ p : σz, 0 < w p := fun p ↦ by
          have hp : p.1 ∈ σz := p.2
          rw [Finset.mem_map] at hp
          obtain ⟨q, hq, hqp⟩ := hp
          have hq_eq : (⟨p.1, K.down_closed hσz (Finset.singleton_subset_iff.mpr p.2)
              (Finset.singleton_nonempty _)⟩ :
              {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex}) = q :=
            Subtype.ext hqp.symm
          rw [show w p = z.1 q from congrArg z.1 hq_eq]
          exact lt_of_le_of_ne (hnonneg q) (Finsupp.mem_support_iff.mp hq).symm
        have hw_sum : ∑ p : σz, w p = 1 := (h_sum_eq z hσz).1.trans hsum
        refine ⟨w, hw_pos, hw_sum, ?_⟩
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
        exact (h_sum_eq z hσz).2
      have hx_int : (activeComplexEval K x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (σx : Set E)) :=
        h_in_int x hσx
      have hy_int : (activeComplexEval K y : E) ∈ intrinsicInterior ℝ (convexHull ℝ (σy : Set E)) :=
        h_in_int y hσy
      have hσ_eq : σx = σy :=
        Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hσx hσy hx_int (hxyE ▸ hy_int)
      have h_supp_eq : x.1.support = y.1.support := by
        ext v
        have hv : (v : E) ∈ σx ↔ (v : E) ∈ σy := by rw [hσ_eq]
        constructor
        · intro h
          have hmem : (v : E) ∈ σy := hv.mp (Finset.mem_map.mpr ⟨v, h, rfl⟩)
          rw [Finset.mem_map] at hmem
          obtain ⟨w, hw, hwe⟩ := hmem
          exact (Subtype.ext hwe) ▸ hw
        · intro h
          have hmem : (v : E) ∈ σx := hv.mpr (Finset.mem_map.mpr ⟨v, h, rfl⟩)
          rw [Finset.mem_map] at hmem
          obtain ⟨w, hw, hwe⟩ := hmem
          exact (Subtype.ext hwe) ▸ hw
      let wx : σx → ℝ := fun p ↦ x.1 ⟨p.1, K.down_closed hσx (Finset.singleton_subset_iff.mpr p.2)
        (Finset.singleton_nonempty _)⟩
      let wy : σx → ℝ := fun p ↦ y.1 ⟨p.1, K.down_closed hσx (Finset.singleton_subset_iff.mpr p.2)
        (Finset.singleton_nonempty _)⟩
      have h_sx : ∑ p : σx, wx p = 1 :=
        (h_sum_eq x hσx).1.trans (realization_nonneg_and_sum_eq_one x).2
      have h_sy : ∑ p : σx, wy p = 1 := by
        have h_bij_y : (∑ p : σx, wy p) = ∑ v ∈ y.1.support, y.1 v := by
          rw [← h_supp_eq]
          refine Finset.sum_bij (fun p _ ↦ ⟨p.1, K.down_closed hσx
              (Finset.singleton_subset_iff.mpr p.2) (Finset.singleton_nonempty _)⟩)
            (fun p _ ↦ by
              have hp : p.1 ∈ σx := p.2
              rw [Finset.mem_map] at hp
              obtain ⟨q, hq, hqp⟩ := hp
              have hq' : (⟨p.1, K.down_closed hσx (Finset.singleton_subset_iff.mpr p.2)
                  (Finset.singleton_nonempty _)⟩ :
                  {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex}) = q :=
                Subtype.ext hqp.symm
              exact hq' ▸ hq)
            (fun a _ b _ hab ↦ Subtype.ext (congrArg (Subtype.val :
              {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} → E) hab))
            (fun q hq ↦ ⟨⟨q.1, Finset.mem_map.mpr ⟨q, hq, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        exact h_bij_y.trans (realization_nonneg_and_sum_eq_one y).2
      have h_aff : Finset.univ.affineCombination ℝ (Subtype.val : σx → E) wx =
          Finset.univ.affineCombination ℝ (Subtype.val : σx → E) wy := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ h_sx,
          Finset.affineCombination_eq_linear_combination _ _ _ h_sy]
        have h_lx : (∑ p : σx, wx p • (p.1 : E)) = (activeComplexEval K x : E) :=
          (h_sum_eq x hσx).2
        have h_ly : (∑ p : σx, wy p • (p.1 : E)) = (activeComplexEval K y : E) := by
          change (∑ p : σx, wy p • (p.1 : E)) = ∑ v ∈ y.1.support, y.1 v • (v.1 : E)
          rw [← h_supp_eq]
          refine Finset.sum_bij (fun p _ ↦ ⟨p.1, K.down_closed hσx
              (Finset.singleton_subset_iff.mpr p.2) (Finset.singleton_nonempty _)⟩)
            (fun p _ ↦ by
              have hp : p.1 ∈ σx := p.2
              rw [Finset.mem_map] at hp
              obtain ⟨q, hq, hqp⟩ := hp
              have hq' : (⟨p.1, K.down_closed hσx (Finset.singleton_subset_iff.mpr p.2)
                  (Finset.singleton_nonempty _)⟩ :
                  {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex}) = q :=
                Subtype.ext hqp.symm
              exact hq' ▸ hq)
            (fun a _ b _ hab ↦ Subtype.ext (congrArg (Subtype.val :
              {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} → E) hab))
            (fun q hq ↦ ⟨⟨q.1, Finset.mem_map.mpr ⟨q, hq, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [h_lx, h_ly, hxyE]
      have h_inj := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
        (Subtype.val : σx → E)).mp (K.indep hσx) wx wy h_sx h_sy h_aff
      ext v
      by_cases hv : v ∈ x.1.support
      · have hv_mem : v.1 ∈ σx := Finset.mem_map.mpr ⟨v, hv, rfl⟩
        exact congrFun h_inj ⟨v.1, hv_mem⟩
      · have hvy : v ∉ y.1.support := by rwa [← h_supp_eq]
        rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hvy]
    · rintro ⟨z, hz⟩
      obtain ⟨σ, hσ, hzx⟩ := mem_space_iff.mp hz
      rw [Finset.mem_convexHull'] at hzx
      obtain ⟨w, hw0, hw1, hsum_w⟩ := hzx
      let supp : Finset {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} :=
        (σ.filter fun y ↦ w y ≠ 0).attach.image fun y ↦
          ⟨y.1, K.down_closed hσ (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp y.2).1)
            (Finset.singleton_nonempty _)⟩
      let x0 : {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} →₀ ℝ :=
        Finsupp.mk supp (fun v ↦ if v.1 ∈ σ then w v.1 else 0) (fun v ↦ by
          simp only [supp, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_filter, ne_eq]
          constructor
          · rintro ⟨a, ⟨ha, hne⟩, hEq⟩
            have ha' : a = v.1 := congrArg Subtype.val hEq
            subst ha'
            simpa [ha] using hne
          · intro hne
            by_cases hvs : v.1 ∈ σ
            · refine ⟨v.1, ⟨hvs, by simpa [hvs] using hne⟩, Subtype.ext rfl⟩
            · simp [hvs] at hne)
      have hx0_mem : x0 ∈ (AbstractSimplicialComplex.standardGeometricComplex
          (activeComplex K.toPreAbstractSimplicialComplex)).space := by
        let σ_act : Finset {v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} :=
          σ.attach.image fun y ↦ ⟨y.1, K.down_closed hσ (Finset.singleton_subset_iff.mpr y.2)
            (Finset.singleton_nonempty _)⟩
        have hσ_act : σ_act ∈ (activeComplex K.toPreAbstractSimplicialComplex) := by
          rw [mem_activeComplex_iff, Finset.map_eq_image]
          have himg : σ_act.image Subtype.val = σ := by
            ext u
            simp only [σ_act, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨fun ⟨a, _, ⟨b, hb, hba⟩, hau⟩ ↦ by
                have hba' : b = a := congrArg Subtype.val hba
                exact hau ▸ hba' ▸ hb,
              fun hu ↦ ⟨u, K.down_closed hσ (Finset.singleton_subset_iff.mpr hu)
                (Finset.singleton_nonempty _), ⟨u, hu, rfl⟩, rfl⟩⟩
          exact himg.symm ▸ hσ
        refine AbstractSimplicialComplex.mem_realization_iff.mpr ⟨σ_act, hσ_act, ?_⟩
        have h_sub : x0.support ⊆ σ_act := by
          intro v hv
          rw [Finsupp.mem_support_iff] at hv
          dsimp only [x0, Finsupp.coe_mk] at hv
          by_cases hvs : v.1 ∈ σ
          · exact Finset.mem_image.mpr ⟨⟨v.1, hvs⟩, Finset.mem_attach _ _, rfl⟩
          · rw [ite_eq_right hvs] at hv
            exact (hv rfl).elim
        have h_sum1 : ∑ v ∈ x0.support, x0 v = 1 := by
          have h_supp_sum : ∑ v ∈ x0.support, x0 v =
              ∑ y ∈ σ.filter (fun y ↦ w y ≠ 0), w y := by
            refine Finset.sum_bij (fun v _ ↦ v.1)
              (fun v hv ↦ by
                rw [Finsupp.mem_support_iff] at hv
                dsimp only [x0, Finsupp.coe_mk] at hv
                by_cases hvs : v.1 ∈ σ
                · rw [ite_eq_left hvs] at hv
                  exact Finset.mem_filter.mpr ⟨hvs, hv⟩
                · rw [ite_eq_right hvs] at hv
                  exact (hv rfl).elim)
              (fun a _ b _ hab ↦ Subtype.ext hab)
              (fun y hy ↦ ⟨⟨y, K.down_closed hσ (Finset.singleton_subset_iff.mpr
                (Finset.mem_filter.mp hy).1) (Finset.singleton_nonempty _)⟩,
                by
                  rw [Finsupp.mem_support_iff]
                  dsimp only [x0, Finsupp.coe_mk]
                  rw [ite_eq_left (Finset.mem_filter.mp hy).1]
                  exact (Finset.mem_filter.mp hy).2, rfl⟩)
              (fun v hv ↦ by
                rw [Finsupp.mem_support_iff] at hv
                dsimp only [x0, Finsupp.coe_mk] at hv
                by_cases hvs : v.1 ∈ σ
                · simp [x0, hvs]
                · rw [ite_eq_right hvs] at hv
                  exact (hv rfl).elim)
          rw [h_supp_sum, Finset.sum_filter_ne_zero, hw1]
        let S : Set ({v : E // ({v} : Finset E) ∈ K.toPreAbstractSimplicialComplex} →₀ ℝ) :=
          (σ_act.image fun v ↦ Finsupp.single v (1 : ℝ) : Set _)
        have hx0_cvx : (∑ v ∈ x0.support, x0 v • Finsupp.single v (1 : ℝ)) ∈
            convexHull ℝ S :=
          (convex_convexHull ℝ S).sum_mem
            (fun v _ ↦ by
              dsimp only [x0, Finsupp.coe_mk]
              split_ifs with h
              · exact hw0 _ h
              · exact le_rfl)
            h_sum1
            (fun v hv ↦ subset_convexHull ℝ S (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨v, h_sub hv, rfl⟩)))
        have hx0_eq : (∑ v ∈ x0.support, x0 v • Finsupp.single v (1 : ℝ)) = x0 := by
          simpa [Finsupp.sum] using x0.sum_single
        have hx0_mem_S : x0 ∈ convexHull ℝ S := hx0_eq ▸ hx0_cvx
        convert hx0_mem_S
      refine ⟨⟨x0, hx0_mem⟩, Subtype.ext ?_⟩
      change ∑ v ∈ x0.support, x0 v • (v.1 : E) = z
      rw [← hsum_w]
      have h_eq_sum : ∑ v ∈ x0.support, x0 v • (v.1 : E) =
          ∑ y ∈ σ.filter (fun y ↦ w y ≠ 0), w y • y := by
        refine Finset.sum_bij (fun v _ ↦ v.1)
          (fun v hv ↦ by
            rw [Finsupp.mem_support_iff] at hv
            dsimp only [x0, Finsupp.coe_mk] at hv
            by_cases hvs : v.1 ∈ σ
            · rw [ite_eq_left hvs] at hv
              exact Finset.mem_filter.mpr ⟨hvs, hv⟩
            · rw [ite_eq_right hvs] at hv
              exact (hv rfl).elim)
          (fun a _ b _ hab ↦ Subtype.ext hab)
          (fun y hy ↦ ⟨⟨y, K.down_closed hσ (Finset.singleton_subset_iff.mpr
            (Finset.mem_filter.mp hy).1) (Finset.singleton_nonempty _)⟩,
            by
              rw [Finsupp.mem_support_iff]
              dsimp only [x0, Finsupp.coe_mk]
              rw [ite_eq_left (Finset.mem_filter.mp hy).1]
              exact (Finset.mem_filter.mp hy).2, rfl⟩)
          (fun v hv ↦ by
            rw [Finsupp.mem_support_iff] at hv
            dsimp only [x0, Finsupp.coe_mk] at hv
            by_cases hvs : v.1 ∈ σ
            · simp [x0, hvs]
            · rw [ite_eq_right hvs] at hv
              exact (hv rfl).elim)
      rw [h_eq_sum]
      exact Finset.sum_filter_of_ne (fun y _ hy ↦ left_ne_zero_of_smul hy)
  exact Continuous.homeoOfEquivCompactToT2 (continuous_activeComplexEval K hfin)
    (f := Equiv.ofBijective (activeComplexEval K) hbij)

end ActiveComplexRealization

section Euclidean3D

open Topology.CWComplex

/-- In `EuclideanSpace ℝ (Fin 3)`, every face of a geometric simplicial complex has at most `4`
vertices (by affine independence). -/
theorem card_le_four_of_mem_faces {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
    {s : Finset (EuclideanSpace ℝ (Fin 3))} (hs : s ∈ K.faces) :
    s.card ≤ 4 := by
  have hind := K.indep hs
  have hle := hind.card_le_finrank_succ
  have hfinrank : Module.finrank ℝ (vectorSpan ℝ (range (Subtype.val : s →
      EuclideanSpace ℝ (Fin 3)))) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.finrank_le _
  rw [finrank_euclideanSpace_fin] at hfinrank
  rw [Fintype.card_coe] at hle
  omega

/-- The set of `3`-simplices (tetrahedra) of `K` incident to a `2`-simplex `f` (meaning
`f.1.1 ⊆ c.1.1` in `K.toPreAbstractSimplicialComplex.activeComplex`). -/
def incidentTetrahedra (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (f : (activeComplex K.toPreAbstractSimplicialComplex).RealizationCell 2) :
    Set ((activeComplex K.toPreAbstractSimplicialComplex).RealizationCell 3) :=
  {c | f.1.1 ⊆ c.1.1}

@[simp]
theorem mem_incidentTetrahedra_iff (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    {f : (activeComplex K.toPreAbstractSimplicialComplex).RealizationCell 2}
    {c : (activeComplex K.toPreAbstractSimplicialComplex).RealizationCell 3} :
    c ∈ incidentTetrahedra K f ↔ f.1.1 ⊆ c.1.1 := Iff.rfl

private lemma activeComplex_dim_le_three (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex}] :
    let _ := AbstractSimplicialComplex.realizationCWComplex
      (activeComplex K.toPreAbstractSimplicialComplex)
    ∀ m, 4 ≤ m → IsEmpty (cell (Set.univ :
      Set (activeComplex K.toPreAbstractSimplicialComplex).Realization) m) := by
  intro _ m hm
  refine ⟨fun c ↦ ?_⟩
  let d : (activeComplex K.toPreAbstractSimplicialComplex).RealizationCell m :=
    AbstractSimplicialComplex.realizationCellEquiv _ m c
  have hc_face : d.1.1.map (Function.Embedding.subtype _) ∈ K.faces := d.1.2
  have hle := card_le_four_of_mem_faces hc_face
  rw [Finset.card_map, d.2] at hle
  omega

private lemma finite_realizationCWComplex_activeComplex
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex}]
    (hfin : K.faces.Finite) :
    let _ := AbstractSimplicialComplex.realizationCWComplex
      (activeComplex K.toPreAbstractSimplicialComplex)
    RelCWComplex.Finite (Set.univ :
      Set (activeComplex K.toPreAbstractSimplicialComplex).Realization) := by
  have hfin_act : (activeComplex K.toPreAbstractSimplicialComplex).faces.Finite := by
    refine Set.Finite.of_finite_image (f := fun σ ↦ σ.map (Function.Embedding.subtype _)) ?_
      (fun a _ b _ h ↦ Finset.map_injective _ h)
    refine hfin.subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact hσ
  have hft :
      _root_.Finite (TauCeti.SetLike.Face (activeComplex K.toPreAbstractSimplicialComplex)) :=
    hfin_act.to_subtype
  exact @AbstractSimplicialComplex.finite_realizationCWComplex _
    (activeComplex K.toPreAbstractSimplicialComplex) _ hft

private lemma incidentTetrahedra_eq_incidentVolumes
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex}]
    (f : (activeComplex K.toPreAbstractSimplicialComplex).RealizationCell 2) :
    let _ := AbstractSimplicialComplex.realizationCWComplex
      (activeComplex K.toPreAbstractSimplicialComplex)
    (AbstractSimplicialComplex.realizationCellEquiv _ 3).symm '' incidentTetrahedra K f =
      incidentVolumes (Set.univ : Set (activeComplex K.toPreAbstractSimplicialComplex).Realization)
        ((AbstractSimplicialComplex.realizationCellEquiv _ 2).symm f) := by
  let _ := AbstractSimplicialComplex.realizationCWComplex
    (activeComplex K.toPreAbstractSimplicialComplex)
  ext c
  rw [Set.mem_image, mem_incidentVolumes_iff,
    RelCWComplex.FacePoset.lt_iff_openCell_subset_cellFrontier]
  constructor
  · rintro ⟨c', hc', rfl⟩
    simp only [RelCWComplex.FacePoset.openCell_def, RelCWComplex.FacePoset.cellFrontier_def]
    rw [AbstractSimplicialComplex.openCell_realizationCellEquiv_symm,
      AbstractSimplicialComplex.cellFrontier_realizationCellEquiv_symm]
    intro x hx
    change x.1.support = f.1.1 at hx
    change x.1.support ⊂ c'.1.1
    rw [hx, Finset.ssubset_iff_subset_ne]
    refine ⟨hc', fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    rw [f.2, c'.2] at hcard
    omega
  · intro hsub
    refine ⟨AbstractSimplicialComplex.realizationCellEquiv _ 3 c, ?_,
      Equiv.symm_apply_apply _ _⟩
    have hc_eq : c = (AbstractSimplicialComplex.realizationCellEquiv _ 3).symm
        (AbstractSimplicialComplex.realizationCellEquiv _ 3 c) :=
      (Equiv.symm_apply_apply _ _).symm
    simp only [RelCWComplex.FacePoset.openCell_def, RelCWComplex.FacePoset.cellFrontier_def] at hsub
    rw [hc_eq, AbstractSimplicialComplex.openCell_realizationCellEquiv_symm,
      AbstractSimplicialComplex.cellFrontier_realizationCellEquiv_symm] at hsub
    obtain ⟨x, hx⟩ := openCell_nonempty (C := (Set.univ :
      Set (activeComplex K.toPreAbstractSimplicialComplex).Realization)) 2
      ((AbstractSimplicialComplex.realizationCellEquiv _ 2).symm f)
    rw [AbstractSimplicialComplex.openCell_realizationCellEquiv_symm] at hx
    have hxf : x.1.support = f.1.1 := hx
    have hxc : x.1.support ⊂
        (AbstractSimplicialComplex.realizationCellEquiv _ 3 c).1.1 := hsub hx
    change f.1.1 ⊆ (AbstractSimplicialComplex.realizationCellEquiv _ 3 c).1.1
    exact hxf ▸ hxc.subset

private lemma realization_homeomorph_disk_of_space
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (hfin : K.faces.Finite) (hBall : Nonempty (K.space ≃ₜ TopCat.disk.{0} 3)) :
    Nonempty ((Set.univ : Set (activeComplex K.toPreAbstractSimplicialComplex).Realization) ≃ₜ
      TopCat.disk.{0} 3) := by
  obtain ⟨e⟩ := hBall
  exact ⟨(Homeomorph.Set.univ _).trans
    ((activeComplexRealizationHomeomorph.{0} K hfin).trans e)⟩

/-- Every `2`-simplex of a finite geometric simplicial complex in `ℝ³` whose underlying space is
homeomorphic to `TopCat.disk 3` lies in the boundary of at least one `3`-simplex. -/
theorem one_le_ncard_incidentTetrahedra (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (hfin : K.faces.Finite) (hBall : Nonempty (K.space ≃ₜ TopCat.disk.{0} 3))
    (f : (activeComplex K.toPreAbstractSimplicialComplex).RealizationCell 2) :
    1 ≤ (incidentTetrahedra K f).ncard := by
  let _ : LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex} :=
    IsWellOrder.linearOrder WellOrderingRel
  let _ := AbstractSimplicialComplex.realizationCWComplex
    (activeComplex K.toPreAbstractSimplicialComplex)
  have hfin_cw := finite_realizationCWComplex_activeComplex K hfin
  have hBall_cw := realization_homeomorph_disk_of_space K hfin hBall
  rw [← Set.ncard_image_of_injective _
      (AbstractSimplicialComplex.realizationCellEquiv _ 3).symm.injective,
    incidentTetrahedra_eq_incidentVolumes K f]
  exact @one_le_ncard_incidentVolumes _ _ _ _ _ _ hfin_cw (activeComplex_dim_le_three K) hBall_cw
    ((AbstractSimplicialComplex.realizationCellEquiv _ 2).symm f)

/-- Every `2`-simplex of a finite geometric simplicial complex in `ℝ³` whose underlying space is
homeomorphic to `TopCat.disk 3` lies in the boundary of at most two `3`-simplices. -/
theorem ncard_incidentTetrahedra_le_two (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (hfin : K.faces.Finite) (hBall : Nonempty (K.space ≃ₜ TopCat.disk.{0} 3))
    (f : (activeComplex K.toPreAbstractSimplicialComplex).RealizationCell 2) :
    (incidentTetrahedra K f).ncard ≤ 2 := by
  let _ : LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex} :=
    IsWellOrder.linearOrder WellOrderingRel
  let _ := AbstractSimplicialComplex.realizationCWComplex
    (activeComplex K.toPreAbstractSimplicialComplex)
  have hfin_cw := finite_realizationCWComplex_activeComplex K hfin
  have hBall_cw := realization_homeomorph_disk_of_space K hfin hBall
  rw [← Set.ncard_image_of_injective _
      (AbstractSimplicialComplex.realizationCellEquiv _ 3).symm.injective,
    incidentTetrahedra_eq_incidentVolumes K f]
  exact @ncard_incidentVolumes_le_two _ _ _ _ _ _ hfin_cw (activeComplex_dim_le_three K) hBall_cw
    ((AbstractSimplicialComplex.realizationCellEquiv _ 2).symm f)

/-- The tetrahedral dual multigraph of a `3`-dimensional geometric simplicial complex `K`, induced
by its CW realization structure. -/
def dualMultigraph (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex}] :
    let _ := AbstractSimplicialComplex.realizationCWComplex
      (activeComplex K.toPreAbstractSimplicialComplex)
    Graph
      (Option (cell (Set.univ :
        Set (activeComplex K.toPreAbstractSimplicialComplex).Realization) 3))
      (cell (Set.univ :
        Set (activeComplex K.toPreAbstractSimplicialComplex).Realization) 2) :=
  let _ := AbstractSimplicialComplex.realizationCWComplex
    (activeComplex K.toPreAbstractSimplicialComplex)
  Topology.CWComplex.dualMultigraph (Set.univ :
    Set (activeComplex K.toPreAbstractSimplicialComplex).Realization)

@[simp]
theorem dualMultigraph_vertexSet (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex}] :
    V(Geometry.SimplicialComplex.dualMultigraph K) = Set.univ := by
  let _ := AbstractSimplicialComplex.realizationCWComplex
    (activeComplex K.toPreAbstractSimplicialComplex)
  exact Topology.CWComplex.dualMultigraph_vertexSet (Set.univ :
    Set (activeComplex K.toPreAbstractSimplicialComplex).Realization)

@[simp]
theorem dualMultigraph_edgeSet (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex}] :
    E(Geometry.SimplicialComplex.dualMultigraph K) = Set.univ := by
  let _ := AbstractSimplicialComplex.realizationCWComplex
    (activeComplex K.toPreAbstractSimplicialComplex)
  exact Topology.CWComplex.dualMultigraph_edgeSet (Set.univ :
    Set (activeComplex K.toPreAbstractSimplicialComplex).Realization)

/-- The tetrahedral dual multigraph of a finite geometric simplicial triangulation of
`TopCat.disk 3` is connected. -/
theorem connected_dualMultigraph (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [LinearOrder {v : EuclideanSpace ℝ (Fin 3) //
      ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.toPreAbstractSimplicialComplex}]
    (hfin : K.faces.Finite) (hBall : Nonempty (K.space ≃ₜ TopCat.disk.{0} 3)) :
    (Geometry.SimplicialComplex.dualMultigraph K).Connected := by
  let _ := AbstractSimplicialComplex.realizationCWComplex
    (activeComplex K.toPreAbstractSimplicialComplex)
  have hfin_cw := finite_realizationCWComplex_activeComplex K hfin
  have hBall_cw := realization_homeomorph_disk_of_space K hfin hBall
  exact @Topology.CWComplex.connected_dualMultigraph _ _ _ _ _ _ hfin_cw
    (activeComplex_dim_le_three K) hBall_cw

end Euclidean3D

end Geometry.SimplicialComplex
