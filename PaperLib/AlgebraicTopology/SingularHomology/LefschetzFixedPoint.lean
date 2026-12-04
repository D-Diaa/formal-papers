module

public import PaperLib.AlgebraicTopology.SingularHomology.LefschetzNumber
public import TauCeti.Topology.Triangulable.FiniteCWType

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Fatness
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph
import TauCeti.Data.Fintype.Card.FilterOrder

/-!
# The Polyhedral and Triangulable Lefschetz Fixed-Point Theorem and Rational Witnesses

Using the homological Lefschetz number (`TauCeti.lefschetzNumber`), the cellular Hopf trace formula,
and the local-degree cell-disjointness vanishing criterion from
`PaperLib.AlgebraicTopology.SingularHomology.LefschetzNumber`, this module establishes the
Lefschetz fixed-point theorem on finite polyhedra, compact triangulable spaces, and their retracts,
together with concrete rational positive and negative witnesses on disks and spheres:

1. **Edgewise subdivision cellularity and simplicial star approximation**: on any finite ordered
   abstract simplicial complex, the inverse edgewise subdivision homeomorphism preserves support
   cardinality bounds and is therefore cellular with respect to `realizationCWComplex`, while
   Lebesgue's number lemma on open vertex stars yields a simplicial approximation after sufficient
   edgewise subdivision together with a straight-line barycentric homotopy.
2. **Polyhedral, compact triangulable, and retract Lefschetz fixed-point theorems**: for any field
   `K`, any continuous self-map `g` with `lefschetzNumber K g ≠ 0` on a finite polyhedron
   `AbstractSimplicialComplex.Realization L`, on a compact triangulable space `Y`, or on a space of
   finite CW type that is a retract of a compact triangulable space admits a fixed point `g y = y`.
   In particular, every continuous self-map of a nonempty `K`-acyclic or contractible compact
   triangulable space (or retract thereof) has a fixed point.
3. **Rational witnesses (`K = ℚ`)**: positive witnesses `lefschetzNumber ℚ (.id S^2) = 2 ≠ 0` and
   `lefschetzNumber ℚ f = 1 ≠ 0` (yielding `∃ x, f x = x`) on `TopCat.disk n`, paired with
   fixed-point-free negative witnesses `lefschetzNumber ℚ (diskBoundaryNeg 3).hom = 0` on `S^2` and
   `lefschetzNumber ℚ (diskBoundaryNeg 2).hom = 0` on `S^1`.

## Main declarations

- `TauCeti.exists_fixed_of_lefschetzNumber_ne_zero_realization`: polyhedral Lefschetz fixed-point
  theorem on `AbstractSimplicialComplex.Realization L` for finite complexes `L`.
- `TauCeti.exists_fixed_of_lefschetzNumber_ne_zero_of_isTriangulable`,
  `TauCeti.exists_fixed_of_lefschetzNumber_ne_zero_of_retract_isTriangulable`: Lefschetz fixed-point
  theorem on compact triangulable spaces and on finite-CW-type retracts of compact triangulable
  spaces.
- `TauCeti.exists_fixed_of_isZero_reducedSingularHomology_of_isTriangulable`,
  `TauCeti.exists_fixed_of_isZero_reducedSingularHomology_of_retract_isTriangulable`,
  `TauCeti.exists_fixed_of_contractibleSpace_of_isTriangulable`,
  `TauCeti.exists_fixed_of_contractibleSpace_of_retract_isTriangulable`: fixed-point corollaries for
  nonempty `K`-acyclic and contractible spaces.
- `TauCeti.isTriangulable_topCatDisk`, `TauCeti.isTriangulable_topCatSphere`,
  `TauCeti.lefschetzNumber_id_sphere_two_rat`, `TauCeti.lefschetzNumber_topCatDisk_rat`,
  `TauCeti.exists_fixed_topCatDisk`, `TauCeti.lefschetzNumber_diskBoundaryNeg_three_rat`,
  `TauCeti.lefschetzNumber_diskBoundaryNeg_two_rat`: triangulability and rational Lefschetz
  fixed-point vs. fixed-point-free witnesses.
-/

public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex PreAbstractSimplicialComplex Topology
  Topology.RelCWComplex TauCeti.SetLike

universe w v u'

namespace TauCeti

/-! ### Edgewise subdivision combinatorics, mesh bounds, and simplicial approximation -/

section PolyhedralHelpers

private lemma support_edgewiseSubdivisionRealizationMap {α : Type w} [LinearOrder α]
    (M : AbstractSimplicialComplex α) {m : ℕ}
    (x : Realization (M.toPreAbstractSimplicialComplex.edgewiseSubdivision m)) :
    (edgewiseSubdivisionRealizationMap M m x).1.support =
      x.1.support.biUnion fun u ↦ Finset.univ.image u.1 := by
  ext a
  rw [Finsupp.mem_support_iff, edgewiseSubdivisionRealizationMap_val,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply', Finset.mem_biUnion]
  have hnonneg (u : M.toPreAbstractSimplicialComplex.EdgewiseVertex m) :
      0 ≤ x.1 u * edgewisePoint u.1 a := by
    rw [edgewisePoint_apply]
    exact mul_nonneg (Realization.nonneg _ x u) (by positivity)
  constructor
  · intro hne
    have hpos : 0 < ∑ u ∈ x.1.support, x.1 u * edgewisePoint u.1 a :=
      (Finset.sum_nonneg fun u _ ↦ hnonneg u).lt_of_ne' hne
    obtain ⟨u, hu, hu_pos⟩ := Finset.sum_pos_iff_of_nonneg (fun u _ ↦ hnonneg u) |>.mp hpos
    have hpt : edgewisePoint u.1 a ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
    rw [← Finsupp.mem_support_iff, support_edgewisePoint] at hpt
    exact ⟨u, hu, hpt⟩
  · rintro ⟨u, hu, ha⟩
    rw [← support_edgewisePoint, Finsupp.mem_support_iff] at ha
    have ha_pos : 0 < edgewisePoint u.1 a := by
      have h0 : 0 ≤ edgewisePoint u.1 a := by rw [edgewisePoint_apply]; positivity
      exact h0.lt_of_ne' ha
    have hterm_pos : 0 < x.1 u * edgewisePoint u.1 a :=
      mul_pos (Realization.pos_of_mem_support _ x hu) ha_pos
    have hsum_pos : 0 < ∑ w ∈ x.1.support, x.1 w * edgewisePoint w.1 a :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun w _ ↦ hnonneg w) hu)
    simpa only [Finsupp.smul_apply, smul_eq_mul] using hsum_pos.ne'

private lemma card_le_of_mem_edgewiseSubdivision {α : Type w} [LinearOrder α]
    {M : PreAbstractSimplicialComplex α} {m : ℕ}
    {ρ : Finset (M.EdgewiseVertex m)} (hρ : ρ ∈ M.edgewiseSubdivision m)
    {σ : Finset α} (hρσ : ∀ u ∈ ρ, ∀ l : Fin m, u.1 l ∈ σ) :
    ρ.card ≤ σ.card := by
  classical
  have hρ_ne : ρ.Nonempty := (mem_edgewiseSubdivision_iff.mp hρ).1
  obtain ⟨u₀, hu₀⟩ := (mem_edgewiseSubdivision_iff.mp hρ).1
  have hm0 : m ≠ 0 := u₀.ne_zero
  have hσ_ne : σ.Nonempty := ⟨u₀.1 ⟨0, Nat.pos_of_ne_zero hm0⟩, hρσ u₀ hu₀ _⟩
  obtain ⟨uMax, huMax⟩ := Finset.exists_maximal hρ_ne
  have huMax_mem : uMax ∈ ρ := huMax.prop
  have hle_uMax (u : M.EdgewiseVertex m) (hu : u ∈ ρ) : u ≤ uMax := by
    rcases le_or_le_of_mem_edgewiseSubdivision hρ hu huMax_mem with h | h
    · exact h
    · exact huMax.le_of_ge hu h
  let iMax := σ.max' hσ_ne
  let s := σ.erase iMax
  let Φ : M.EdgewiseVertex m → ℕ := fun u ↦
    ∑ i ∈ s, (Finset.card {l : Fin m | u.1 l ≤ i} - Finset.card {l : Fin m | uMax.1 l ≤ i})
  have hterm_le_one {u : M.EdgewiseVertex m} (hu : u ∈ ρ) (i : α) :
      Finset.card {l : Fin m | u.1 l ≤ i} - Finset.card {l : Fin m | uMax.1 l ≤ i} ≤ 1 := by
    have h := card_filter_le_card_filter_add_one_of_mem_edgewiseSubdivision hρ hu huMax_mem
      (p := (· ≤ i)) antitone_le
    omega
  have hΦ_lt {u : M.EdgewiseVertex m} (hu : u ∈ ρ) : Φ u ∈ Finset.range σ.card := by
    rw [Finset.mem_range]
    have hle : Φ u ≤ s.card := by
      calc Φ u ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ ↦ hterm_le_one hu i
        _ = s.card := by simp
    have hs : s.card + 1 = σ.card := Finset.card_erase_add_one (σ.max'_mem hσ_ne)
    omega
  have hΦ_inj : Set.InjOn Φ ρ := by
    have hlt_of_lt {u w : M.EdgewiseVertex m} (hu : u ∈ ρ) (hw : w ∈ ρ) (huw : u < w) :
        Φ w < Φ u := by
      have hw_le : w.1 ≤ uMax.1 := hle_uMax w hw
      have hu_le_w : u.1 ≤ w.1 := huw.le
      have hne_val : u.1 ≠ w.1 := fun h ↦ huw.ne (Subtype.ext h)
      obtain ⟨j, hj⟩ := exists_card_filter_lt_card_filter hu_le_w hne_val
      have hj_ne_max : u.1 j ≠ iMax := by
        intro heq
        rw [heq] at hj
        have hall_w : Finset.filter (fun l : Fin m ↦ w.1 l ≤ iMax) Finset.univ = Finset.univ :=
          Finset.filter_true_of_mem fun l _ ↦ σ.le_max' (w.1 l) (hρσ w hw l)
        have hall_u : Finset.filter (fun l : Fin m ↦ u.1 l ≤ iMax) Finset.univ = Finset.univ :=
          Finset.filter_true_of_mem fun l _ ↦ σ.le_max' (u.1 l) (hρσ u hu l)
        rw [hall_w, hall_u] at hj
        exact lt_irrefl _ hj
      have hj_mem_s : u.1 j ∈ s := Finset.mem_erase.mpr ⟨hj_ne_max, hρσ u hu j⟩
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨u.1 j, hj_mem_s, ?_⟩
      · have h1 := card_filter_le_card_filter_of_le hw_le (p := (· ≤ i)) antitone_le
        have h2 := card_filter_le_card_filter_of_le hu_le_w (p := (· ≤ i)) antitone_le
        omega
      · have h1 := card_filter_le_card_filter_of_le hw_le (p := (· ≤ u.1 j)) antitone_le
        omega
    intro u hu w hw hΦeq
    rcases lt_or_eq_or_lt_of_mem_edgewiseSubdivision hρ hu hw with h | h | h
    · exact absurd hΦeq (hlt_of_lt hu hw h).ne'
    · exact h
    · exact absurd hΦeq (hlt_of_lt hw hu h).ne
  calc ρ.card ≤ (Finset.range σ.card).card :=
        Finset.card_le_card_of_injOn Φ (fun u hu ↦ hΦ_lt hu) hΦ_inj
    _ = σ.card := Finset.card_range σ.card

private lemma card_support_le_card_support_edgewiseSubdivisionRealizationMap
    {α : Type w} [LinearOrder α] (M : AbstractSimplicialComplex α) {m : ℕ}
    (x : Realization (M.toPreAbstractSimplicialComplex.edgewiseSubdivision m)) :
    x.1.support.card ≤ (edgewiseSubdivisionRealizationMap M m x).1.support.card := by
  rw [support_edgewiseSubdivisionRealizationMap]
  exact card_le_of_mem_edgewiseSubdivision (support_mem _ x) fun u hu l ↦
    Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩

private lemma norm_edgewiseSubdivisionRealizationMap_sub_le
    {α : Type w} [LinearOrder α] [Fintype α] (M : AbstractSimplicialComplex α) {k : ℕ}
    {ρ : Finset (M.toPreAbstractSimplicialComplex.EdgewiseVertex k)}
    (hρ : ρ ∈ M.toPreAbstractSimplicialComplex.edgewiseSubdivision k)
    {z₁ z₂ : Realization (M.toPreAbstractSimplicialComplex.edgewiseSubdivision k)}
    (hz₁ : z₁.1.support ⊆ ρ) (hz₂ : z₂.1.support ⊆ ρ) :
    ‖((edgewiseSubdivisionRealizationMap M k z₁).1 : α → ℝ) -
      ((edgewiseSubdivisionRealizationMap M k z₂).1 : α → ℝ)‖ ≤ (k : ℝ)⁻¹ := by
  have hexp (z : Realization (M.toPreAbstractSimplicialComplex.edgewiseSubdivision k))
      (hz : z.1.support ⊆ ρ) (a : α) :
      (edgewiseSubdivisionRealizationMap M k z).1 a = ∑ u ∈ ρ, z.1 u * edgewisePoint u.1 a := by
    have hsupp : z.1 ∈ Finsupp.supported ℝ ℝ (ρ : Set _) := (Finsupp.mem_supported ℝ z.1).mpr hz
    rw [edgewiseSubdivisionRealizationMap_val,
      Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp]
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  have hsum_eq_one (z : Realization (M.toPreAbstractSimplicialComplex.edgewiseSubdivision k))
      (hz : z.1.support ⊆ ρ) : ∑ u ∈ ρ, z.1 u = 1 := by
    rw [← Realization.sum_eq_one _ z, Finsupp.sum]
    exact (Finset.sum_subset hz fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu).symm
  have hpt_dist {u w : M.toPreAbstractSimplicialComplex.EdgewiseVertex k}
      (hu : u ∈ ρ) (hw : w ∈ ρ) (a : α) :
      |edgewisePoint u.1 a - edgewisePoint w.1 a| ≤ (k : ℝ)⁻¹ := by
    have h := norm_edgewisePoint_sub_edgewisePoint_le hρ hu hw (Finset.univ : Finset α)
    have ha := norm_le_pi_norm
      ((fun i : (Finset.univ : Finset α) ↦ edgewisePoint u.1 i.1) -
        fun i : (Finset.univ : Finset α) ↦ edgewisePoint w.1 i.1)
      ⟨a, Finset.mem_univ a⟩
    rw [Pi.sub_apply, Real.norm_eq_abs] at ha
    exact ha.trans h
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, hexp z₁ hz₁ a, hexp z₂ hz₂ a]
  have hrew : (∑ u ∈ ρ, z₁.1 u * edgewisePoint u.1 a) - ∑ w ∈ ρ, z₂.1 w * edgewisePoint w.1 a =
      ∑ u ∈ ρ, ∑ w ∈ ρ, z₁.1 u * z₂.1 w * (edgewisePoint u.1 a - edgewisePoint w.1 a) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ x ∈ ρ, ∑ y ∈ ρ, z₁.1 x * z₂.1 y * edgewisePoint x.1 a =
        ∑ x ∈ ρ, z₁.1 x * edgewisePoint x.1 a := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have : ∑ y ∈ ρ, z₁.1 x * z₂.1 y * edgewisePoint x.1 a =
          (z₁.1 x * edgewisePoint x.1 a) * ∑ y ∈ ρ, z₂.1 y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, hsum_eq_one z₂ hz₂, mul_one]
    have h2 : ∑ x ∈ ρ, ∑ y ∈ ρ, z₁.1 x * z₂.1 y * edgewisePoint y.1 a =
        ∑ y ∈ ρ, z₂.1 y * edgewisePoint y.1 a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have : ∑ x ∈ ρ, z₁.1 x * z₂.1 y * edgewisePoint y.1 a =
          (z₂.1 y * edgewisePoint y.1 a) * ∑ x ∈ ρ, z₁.1 x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, hsum_eq_one z₁ hz₁, mul_one]
    rw [h1, h2]
  rw [hrew]
  calc |∑ u ∈ ρ, ∑ w ∈ ρ, z₁.1 u * z₂.1 w * (edgewisePoint u.1 a - edgewisePoint w.1 a)|
      ≤ ∑ u ∈ ρ, |∑ w ∈ ρ, z₁.1 u * z₂.1 w * (edgewisePoint u.1 a - edgewisePoint w.1 a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ ρ, ∑ w ∈ ρ, |z₁.1 u * z₂.1 w * (edgewisePoint u.1 a - edgewisePoint w.1 a)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ ρ, ∑ w ∈ ρ, z₁.1 u * z₂.1 w * (k : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun w hw ↦ ?_
        have hnn : 0 ≤ z₁.1 u * z₂.1 w :=
          mul_nonneg (Realization.nonneg _ z₁ u) (Realization.nonneg _ z₂ w)
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hpt_dist hu hw a) hnn
    _ = (∑ u ∈ ρ, z₁.1 u) * (∑ w ∈ ρ, z₂.1 w) * (k : ℝ)⁻¹ := by
        simp_rw [← Finset.sum_mul]
        congr 1
        exact (Finset.sum_mul_sum ρ ρ (fun u ↦ z₁.1 u) (fun w ↦ z₂.1 w)).symm
    _ = (k : ℝ)⁻¹ := by rw [hsum_eq_one z₁ hz₁, hsum_eq_one z₂ hz₂, one_mul, one_mul]

private lemma lineSegment_mem_realization {α : Type w} (M : AbstractSimplicialComplex α)
    {y₁ y₂ : Realization M} (hsub : y₁.1.support ⊆ y₂.1.support) (t : unitInterval) :
    (1 - (t : ℝ)) • y₁.1 + (t : ℝ) • y₂.1 ∈ (standardGeometricComplex M).space := by
  classical
  have hy₂ := mem_convexHull_carrier M y₂
  have hy₁_carr := mem_convexHull_carrier M y₁
  rw [Finset.coe_image, carrier_val] at hy₂ hy₁_carr
  have hy₁ := convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) hy₁_carr
  have hmem := (convex_convexHull ℝ _) hy₁ hy₂ (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  refine (M.mem_realization_iff).mpr ⟨y₂.1.support, support_mem M y₂, ?_⟩
  rwa [Finset.coe_image]

private lemma exists_simplicialMap_edgewiseSubdivision
    {V₁ : Type w} [LinearOrder V₁] [_root_.Finite V₁]
    (L₁ : AbstractSimplicialComplex V₁) (g₁ : C(Realization L₁, Realization L₁)) :
    ∃ (m : ℕ) (hm : m ≠ 0)
      (φ : SimplicialMap
        (L₁.toPreAbstractSimplicialComplex.edgewiseSubdivision m).toPreAbstractSimplicialComplex
        L₁.toPreAbstractSimplicialComplex),
      (∀ z : Realization (L₁.toPreAbstractSimplicialComplex.edgewiseSubdivision m),
        (φ.realizationMap z).1.support ⊆
          (g₁ (edgewiseSubdivisionRealizationHomeomorph L₁ hm z)).1.support) ∧
      Nonempty (φ.realizationMap.Homotopy
        (g₁.comp (edgewiseSubdivisionRealizationHomeomorph L₁ hm :
          C(Realization (L₁.toPreAbstractSimplicialComplex.edgewiseSubdivision m),
            Realization L₁)))) := by
  classical
  let _ := Fintype.ofFinite V₁
  have hfin₁ : L₁.faces.Finite := Set.toFinite L₁.faces
  let eR := L₁.realizationHomeomorphRange hfin₁
  let S := Set.range fun x : Realization L₁ ↦ (x.1 : V₁ → ℝ)
  have hS_comp : IsCompact (Set.univ : Set S) := by
    have : CompactSpace S := eR.compactSpace
    exact isCompact_univ
  let c : V₁ → Set S := fun w ↦ eR.symm ⁻¹' (g₁ ⁻¹' (L₁.openStarRealization w))
  have hc_open (w : V₁) : IsOpen (c w) :=
    ((L₁.isOpen_openStarRealization w).preimage g₁.continuous).preimage eR.symm.continuous
  have hc_cov : (Set.univ : Set S) ⊆ ⋃ w : V₁, c w := fun y _ ↦ by
    obtain ⟨w, hw⟩ := L₁.exists_mem_openStarRealization (g₁ (eR.symm y))
    exact Set.mem_iUnion.mpr ⟨w, hw⟩
  obtain ⟨η, hη_pos, hη_ball⟩ := lebesgue_number_lemma_of_metric hS_comp hc_open hc_cov
  obtain ⟨m, hm_gt⟩ := exists_nat_gt η⁻¹
  have hm_pos : (0 : ℝ) < m := (inv_pos.mpr hη_pos).trans hm_gt
  have hm : m ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hm_inv : (m : ℝ)⁻¹ < η := inv_lt_of_inv_lt₀ hη_pos hm_gt
  let L₂ := L₁.toPreAbstractSimplicialComplex.edgewiseSubdivision m
  let h₂ := edgewiseSubdivisionRealizationHomeomorph L₁ hm
  have hstar_ex (u : L₁.toPreAbstractSimplicialComplex.EdgewiseVertex m) :
      ∃ w : V₁, ∀ z : Realization L₂, u ∈ z.1.support →
        w ∈ (g₁ (h₂ z)).1.support := by
    let p_u : S := eR (h₂ (vertex L₂ u))
    obtain ⟨w, hw_ball⟩ := hη_ball p_u (Set.mem_univ _)
    refine ⟨w, fun z hzu ↦ ?_⟩
    have hz_ball : eR (h₂ z) ∈ Metric.ball p_u η := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, coe_realizationHomeomorphRange_apply,
        coe_realizationHomeomorphRange_apply, edgewiseSubdivisionRealizationHomeomorph_apply,
        edgewiseSubdivisionRealizationHomeomorph_apply]
      have hsub_u : (vertex L₂ u).1.support ⊆ z.1.support := by
        rw [support_vertex]
        exact Finset.singleton_subset_iff.mpr hzu
      exact (norm_edgewiseSubdivisionRealizationMap_sub_le L₁ (support_mem L₂ z)
        Finset.Subset.rfl hsub_u).trans_lt hm_inv
    have hmem : eR (h₂ z) ∈ c w := hw_ball hz_ball
    dsimp only [c] at hmem
    rw [Set.mem_preimage, Set.mem_preimage, eR.symm_apply_apply,
      L₁.mem_openStarRealization_iff_mem_support] at hmem
    exact hmem
  let φ_fun : L₁.toPreAbstractSimplicialComplex.EdgewiseVertex m → V₁ :=
    fun u ↦ Classical.choose (hstar_ex u)
  have hφ_mem (u : L₁.toPreAbstractSimplicialComplex.EdgewiseVertex m)
      (z : Realization L₂) (hzu : u ∈ z.1.support) :
      φ_fun u ∈ (g₁ (h₂ z)).1.support :=
    Classical.choose_spec (hstar_ex u) z hzu
  have hφ_face : ∀ ⦃ρ : Finset (L₁.toPreAbstractSimplicialComplex.EdgewiseVertex m)⦄,
      ρ ∈ L₂.toPreAbstractSimplicialComplex →
        ρ.image φ_fun ∈ L₁.toPreAbstractSimplicialComplex := by
    intro ρ hρ
    let b : Realization L₂ :=
      ⟨faceBarycenter L₂ ⟨ρ, hρ⟩,
        (L₂.mem_realization_iff).mpr ⟨ρ, hρ, L₂.faceBarycenter_mem ⟨ρ, hρ⟩⟩⟩
    have hb_supp : b.1.support = ρ := by
      ext u
      rw [Finsupp.mem_support_iff]
      change faceBarycenter L₂ ⟨ρ, hρ⟩ u ≠ 0 ↔ u ∈ ρ
      rw [faceBarycenter_apply]
      split_ifs with hu
      · have hne : ρ.Nonempty := L₂.isRelLowerSet_faces.prop_of_mem hρ
        have hpos : (0 : ℝ) < ρ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        exact ⟨fun _ ↦ hu, fun _ ↦ inv_ne_zero hpos.ne'⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hu⟩
    have himg : ρ.image φ_fun ⊆ (g₁ (h₂ b)).1.support := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hφ_mem u b (hb_supp ▸ hu)
    exact L₁.isRelLowerSet_faces.mem_of_le (support_mem L₁ (g₁ (h₂ b))) himg
      ((L₂.isRelLowerSet_faces.prop_of_mem hρ).image φ_fun)
  let φ : SimplicialMap L₂.toPreAbstractSimplicialComplex L₁.toPreAbstractSimplicialComplex :=
    ⟨φ_fun, hφ_face⟩
  have hsupp (z : Realization L₂) :
      (φ.realizationMap z).1.support ⊆ (g₁ (h₂ z)).1.support := by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact hφ_mem u z hu
  have hseg_mem (p : unitInterval × Realization L₂) :
      (1 - (p.1 : ℝ)) • (φ.realizationMap p.2).1 + (p.1 : ℝ) • (g₁ (h₂ p.2)).1 ∈
        (standardGeometricComplex L₁).space :=
    lineSegment_mem_realization L₁ (hsupp p.2) p.1
  let H_fun : unitInterval × Realization L₂ → Realization L₁ :=
    fun p ↦ ⟨(1 - (p.1 : ℝ)) • (φ.realizationMap p.2).1 + (p.1 : ℝ) • (g₁ (h₂ p.2)).1, hseg_mem p⟩
  have hH_cont : Continuous H_fun := by
    refine (L₁.isClosedEmbedding_realization_coe hfin₁).isInducing.continuous_iff.mpr ?_
    refine continuous_pi fun w ↦ ?_
    have ht : Continuous fun p : unitInterval × Realization L₂ ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hφw : Continuous fun p : unitInterval × Realization L₂ ↦ (φ.realizationMap p.2).1 w :=
      (continuous_apply w).comp ((continuous_realization_coe L₁).comp
        (φ.realizationMap.continuous.comp continuous_snd))
    have hgw : Continuous fun p : unitInterval × Realization L₂ ↦ (g₁ (h₂ p.2)).1 w :=
      (continuous_apply w).comp ((continuous_realization_coe L₁).comp
        (g₁.continuous.comp (h₂.continuous.comp continuous_snd)))
    exact ((continuous_const.sub ht).mul hφw).add (ht.mul hgw)
  refine ⟨m, hm, φ, hsupp, ⟨
    { toFun := H_fun
      continuous_toFun := hH_cont
      map_zero_left := fun z ↦ Subtype.ext <| Finsupp.ext fun w ↦ by simp [H_fun]
      map_one_left := fun z ↦ Subtype.ext <| Finsupp.ext fun w ↦ by simp [H_fun, h₂] }⟩⟩

private lemma lefschetzNumber_eq_zero_of_subdivision_data
    {K : Type w} [Field K]
    {ι V₁ V₂ : Type w} [Fintype ι]
    [LinearOrder V₁] [LinearOrder V₂] [_root_.Finite V₂]
    {L : AbstractSimplicialComplex ι} {L₁ : AbstractSimplicialComplex V₁}
    {L₂ : AbstractSimplicialComplex V₂}
    {g : C(Realization L, Realization L)} {δ : ℝ}
    (hsep : ∀ x : Realization L, δ ≤ ‖((g x).1 : ι → ℝ) - (x.1 : ι → ℝ)‖)
    (h₁ : Realization L₁ ≃ₜ Realization L)
    (h₂ : Realization L₂ ≃ₜ Realization L₁)
    (φ : SimplicialMap L₂.toPreAbstractSimplicialComplex L₁.toPreAbstractSimplicialComplex)
    (hcard : ∀ z : Realization L₂, z.1.support.card ≤ (h₂ z).1.support.card)
    (hmesh : ∀ σ ∈ L₁, ∀ y₁ y₂ : Realization L₁, y₁.1.support ⊆ σ → y₂.1.support ⊆ σ →
      ‖((h₁ y₁).1 : ι → ℝ) - ((h₁ y₂).1 : ι → ℝ)‖ < δ / 3)
    (hL₂_face : ∀ ρ ∈ L₂, ∃ σ ∈ L₁, ∀ z : Realization L₂, z.1.support ⊆ ρ → (h₂ z).1.support ⊆ σ)
    (hsupp : ∀ z : Realization L₂,
      (φ.realizationMap z).1.support ⊆ (h₁.symm (g (h₁ (h₂ z)))).1.support)
    (hH : Nonempty (φ.realizationMap.Homotopy
      (((h₁.symm : C(Realization L, Realization L₁)).comp
        (g.comp (h₁ : C(Realization L₁, Realization L)))).comp
          (h₂ : C(Realization L₂, Realization L₁))))) :
    lefschetzNumber K g = 0 := by
  let _ := realizationCWComplex L₁
  let _ := realizationCWComplex L₂
  have _ := finite_realizationCWComplex L₂
  let f_map : C(Realization L₂, Realization L₂) :=
    (h₂.symm : C(Realization L₁, Realization L₂)).comp φ.realizationMap
  let eU := Homeomorph.Set.univ (Realization L₂)
  let f_univ : C((Set.univ : Set (Realization L₂)), (Set.univ : Set (Realization L₂))) :=
    f_map.restrictPreimage Set.univ
  have hf_cell : IsCellular (Set.univ : Set (Realization L₂)) (Set.univ : Set (Realization L₂))
      (TopCat.ofHom f_univ) := by
    have hcomp : TopCat.ofHom f_univ =
        TopCat.ofHom (φ.realizationMap.restrictPreimage Set.univ) ≫
          TopCat.ofHom ((h₂.symm : C(_, _)).restrictPreimage Set.univ) := rfl
    have hsymm_cell : IsCellular (Set.univ : Set (Realization L₁))
        (Set.univ : Set (Realization L₂))
        (TopCat.ofHom ((h₂.symm : C(Realization L₁, Realization L₂)).restrictPreimage Set.univ)) :=
      fun n x hx ↦ by
        change x.1 ∈ (skeletonLT (Set.univ : Set (Realization L₁)) (n : ℕ∞) : Set _) at hx
        change h₂.symm x.1 ∈ (skeletonLT (Set.univ : Set (Realization L₂)) (n : ℕ∞) : Set _)
        simp only [skeletonLT_realizationCWComplex, Set.mem_ofPred_eq,
          ENat.natCast_le_natCast] at hx ⊢
        exact (h₂.apply_symm_apply x.1 ▸ hcard (h₂.symm x.1)).trans hx
    rw [hcomp]
    exact IsCellular.comp _ _ φ.isCellular_realizationMap hsymm_cell
  have hdisj (i : ℕ) (e : cell (Set.univ : Set (Realization L₂)) i) :
      Disjoint
        (Subtype.val '' (f_univ ''
          {x : (Set.univ : Set (Realization L₂)) | (x : Realization L₂) ∈ closedCell i e}))
        (openCell i e) := by
    rw [Set.disjoint_left]
    rintro w ⟨_, ⟨zC, hz_closed, rfl⟩, rfl⟩ hw_open
    let c := realizationCellEquiv L₂ i e
    have he_eq : e = (realizationCellEquiv L₂ i).symm c :=
      ((realizationCellEquiv L₂ i).symm_apply_apply e).symm
    rw [Set.mem_ofPred_eq, he_eq, closedCell_realizationCellEquiv_symm,
      Set.mem_ofPred_eq] at hz_closed
    rw [he_eq, openCell_realizationCellEquiv_symm, Set.mem_ofPred_eq] at hw_open
    let z : Realization L₂ := zC.1
    let w₀ : Realization L₂ := f_map z
    have hw_sub : w₀.1.support ⊆ c.1.1 := hw_open.le
    have hφw : φ.realizationMap z = h₂ w₀ := (h₂.apply_symm_apply (φ.realizationMap z)).symm
    obtain ⟨σ₁, hσ₁, hσ₁_sub⟩ := hL₂_face c.1.1 c.1.2
    have hd1 : ‖((h₁ (h₂ w₀)).1 : ι → ℝ) - ((h₁ (h₂ z)).1 : ι → ℝ)‖ < δ / 3 :=
      hmesh σ₁ hσ₁ (h₂ w₀) (h₂ z) (hσ₁_sub w₀ hw_sub) (hσ₁_sub z hz_closed)
    let y_gz := h₁.symm (g (h₁ (h₂ z)))
    have hd2 : ‖((g (h₁ (h₂ z))).1 : ι → ℝ) - ((h₁ (h₂ w₀)).1 : ι → ℝ)‖ < δ / 3 := by
      have hy_eq : h₁ y_gz = g (h₁ (h₂ z)) := h₁.apply_symm_apply _
      rw [← hy_eq]
      exact hmesh y_gz.1.support (support_mem L₁ y_gz) y_gz (h₂ w₀) Finset.Subset.rfl
        (hφw ▸ hsupp z)
    have htri : ‖((g (h₁ (h₂ z))).1 : ι → ℝ) - ((h₁ (h₂ z)).1 : ι → ℝ)‖ ≤
        ‖((g (h₁ (h₂ z))).1 : ι → ℝ) - ((h₁ (h₂ w₀)).1 : ι → ℝ)‖ +
          ‖((h₁ (h₂ w₀)).1 : ι → ℝ) - ((h₁ (h₂ z)).1 : ι → ℝ)‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (((g (h₁ (h₂ z))).1 : ι → ℝ) - ((h₁ (h₂ w₀)).1 : ι → ℝ))
          (((h₁ (h₂ w₀)).1 : ι → ℝ) - ((h₁ (h₂ z)).1 : ι → ℝ))
    have hge : δ ≤ ‖((g (h₁ (h₂ z))).1 : ι → ℝ) - ((h₁ (h₂ z)).1 : ι → ℝ)‖ := hsep (h₁ (h₂ z))
    have hnn : 0 ≤ ‖((h₁ (h₂ w₀)).1 : ι → ℝ) - ((h₁ (h₂ z)).1 : ι → ℝ)‖ := norm_nonneg _
    linarith
  have hL_zero : lefschetzNumber K f_univ = 0 :=
    lefschetzNumber_eq_zero_of_forall_disjoint_openCell _ K hf_cell hdisj
  have hf_map_zero : lefschetzNumber K f_map = 0 := by
    have hconj : (eU.symm : C(_, _)).comp (f_map.comp (eU : C(_, _))) = f_univ := rfl
    rw [← lefschetzNumber_conj_homeomorph K eU f_map, hconj, hL_zero]
  obtain ⟨H⟩ := hH
  let h := h₂.trans h₁
  have hhom : f_map.Homotopy
      ((h.symm : C(Realization L, Realization L₂)).comp
        (g.comp (h : C(Realization L₂, Realization L)))) := by
    have H' := (ContinuousMap.Homotopy.refl (h₂.symm : C(Realization L₁, Realization L₂))).comp H
    have hrhs : (h₂.symm : C(Realization L₁, Realization L₂)).comp
        (((h₁.symm : C(Realization L, Realization L₁)).comp
          (g.comp (h₁ : C(Realization L₁, Realization L)))).comp
            (h₂ : C(Realization L₂, Realization L₁))) =
        (h.symm : C(Realization L, Realization L₂)).comp
          (g.comp (h : C(Realization L₂, Realization L))) :=
      ContinuousMap.ext fun _ ↦ rfl
    rwa [hrhs] at H'
  rw [← lefschetzNumber_conj_homeomorph K h g, ← lefschetzNumber_eq_of_homotopy K hhom,
    hf_map_zero]

private lemma lefschetzNumber_eq_zero_of_step1
    {K : Type w} [Field K]
    {ι V₁ : Type w} [Fintype ι] [_root_.Finite V₁]
    {L : AbstractSimplicialComplex ι} (L₁ : AbstractSimplicialComplex V₁)
    {g : C(Realization L, Realization L)} {δ : ℝ}
    (hsep : ∀ x : Realization L, δ ≤ ‖((g x).1 : ι → ℝ) - (x.1 : ι → ℝ)‖)
    (h₁ : Realization L₁ ≃ₜ Realization L)
    (hmesh : ∀ σ ∈ L₁, ∀ y₁ y₂ : Realization L₁, y₁.1.support ⊆ σ → y₂.1.support ⊆ σ →
      ‖((h₁ y₁).1 : ι → ℝ) - ((h₁ y₂).1 : ι → ℝ)‖ < δ / 3) :
    lefschetzNumber K g = 0 := by
  let _ : LinearOrder V₁ := IsWellOrder.linearOrder WellOrderingRel
  let g₁ : C(Realization L₁, Realization L₁) :=
    (h₁.symm : C(Realization L, Realization L₁)).comp
      (g.comp (h₁ : C(Realization L₁, Realization L)))
  obtain ⟨m, hm, φ, hsupp, hH⟩ := exists_simplicialMap_edgewiseSubdivision L₁ g₁
  let L₂ := L₁.toPreAbstractSimplicialComplex.edgewiseSubdivision m
  let h₂ := edgewiseSubdivisionRealizationHomeomorph L₁ hm
  have hfin₂ : _root_.Finite (L₁.toPreAbstractSimplicialComplex.EdgewiseVertex m) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hL₂_face (ρ : Finset (L₁.toPreAbstractSimplicialComplex.EdgewiseVertex m)) (hρ : ρ ∈ L₂) :
      ∃ σ ∈ L₁, ∀ z : Realization L₂, z.1.support ⊆ ρ → (h₂ z).1.support ⊆ σ := by
    refine ⟨ρ.biUnion fun u ↦ Finset.univ.image u.1,
      biUnion_image_mem_of_mem_edgewiseSubdivision hρ, fun z hz ↦ ?_⟩
    rw [edgewiseSubdivisionRealizationHomeomorph_apply, support_edgewiseSubdivisionRealizationMap]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hz
  have hcard (z : Realization L₂) : z.1.support.card ≤ (h₂ z).1.support.card := by
    rw [edgewiseSubdivisionRealizationHomeomorph_apply]
    exact card_support_le_card_support_edgewiseSubdivisionRealizationMap L₁ z
  let step3 : ∀ (W : Type w) [_root_.Finite W] (M₂ : AbstractSimplicialComplex W)
      (e₂ : Realization M₂ ≃ₜ Realization L₁)
      (ψ : SimplicialMap M₂.toPreAbstractSimplicialComplex L₁.toPreAbstractSimplicialComplex),
      (∀ z : Realization M₂, z.1.support.card ≤ (e₂ z).1.support.card) →
      (∀ ρ ∈ M₂, ∃ σ ∈ L₁, ∀ z : Realization M₂, z.1.support ⊆ ρ → (e₂ z).1.support ⊆ σ) →
      (∀ z : Realization M₂, (ψ.realizationMap z).1.support ⊆ (g₁ (e₂ z)).1.support) →
      Nonempty (ψ.realizationMap.Homotopy
        (g₁.comp (e₂ : C(Realization M₂, Realization L₁)))) →
      lefschetzNumber K g = 0 := by
    intro W _ M₂ e₂ ψ hc hf₂ hs hh
    let _ : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
    exact lefschetzNumber_eq_zero_of_subdivision_data hsep h₁ e₂ ψ hc hmesh hf₂ hs hh
  exact step3 _ L₂ h₂ φ hcard hL₂_face hsupp hH

end PolyhedralHelpers

/-! ### Polyhedral, compact triangulable, and retract Lefschetz fixed-point theorems -/

section FixedPointTheorems

/-- **Polyhedral Lefschetz Fixed-Point Theorem.** Let `L` be an abstract simplicial complex with
finitely many faces (`[Finite (Face L)]`, for instance whenever `[Finite ι]`), let `K` be a field,
and let `g : C(Realization L, Realization L)` be a continuous self-map of its geometric realization.
If `lefschetzNumber K g ≠ 0`, then `g` admits a fixed point `x : Realization L` with `g x = x`. -/
theorem exists_fixed_of_lefschetzNumber_ne_zero_realization
    {K : Type w} [Field K] {ι : Type w} {L : AbstractSimplicialComplex ι}
    [_root_.Finite (Face L)] {g : C(Realization L, Realization L)}
    (hg : lefschetzNumber K g ≠ 0) :
    ∃ x : Realization L, g x = x := by
  classical
  have hfin_ι : _root_.Finite ι := by
    refine Finite.of_injective (fun v : ι ↦ (⟨{v}, L.singleton_mem v⟩ : Face L)) fun a b hab ↦ ?_
    exact Finset.singleton_injective (congrArg Subtype.val hab)
  let _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have : IsEmpty (Realization L) := ⟨fun x ↦ by
      obtain ⟨v, _⟩ := L.isRelLowerSet_faces.prop_of_mem (support_mem L x)
      exact isEmptyElim v⟩
    have : DiscreteTopology (Realization L) :=
      discreteTopology_iff_forall_isOpen.mpr fun s ↦ by
        convert isOpen_empty
        ext x
        exact isEmptyElim x
    have h0 : lefschetzNumber K g = 0 := by
      rw [lefschetzNumber_of_discreteTopology, Nat.card_of_isEmpty, Nat.cast_zero]
    exact absurd h0 hg
  by_contra! hne
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hdist_cont : Continuous fun x : Realization L ↦ ‖((g x).1 : ι → ℝ) - (x.1 : ι → ℝ)‖ :=
    continuous_norm.comp (((continuous_realization_coe L).comp g.continuous).sub
      (continuous_realization_coe L))
  have hne_R : (Set.univ : Set (Realization L)).Nonempty :=
    ⟨vertex L (Classical.arbitrary ι), Set.mem_univ _⟩
  obtain ⟨xMin, -, hxMin⟩ := isCompact_univ.exists_isMinOn hne_R hdist_cont.continuousOn
  let δ : ℝ := ‖((g xMin).1 : ι → ℝ) - (xMin.1 : ι → ℝ)‖
  have hδ_pos : 0 < δ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h ↦ hne xMin (injective_realization_coe L h)
  have hsep (x : Realization L) : δ ≤ ‖((g x).1 : ι → ℝ) - (x.1 : ι → ℝ)‖ :=
    hxMin (Set.mem_univ x)
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (3 / δ)
  have hk_pos : (0 : ℝ) < k := (div_pos zero_lt_three hδ_pos).trans hk_gt
  have hk : k ≠ 0 := by exact_mod_cast hk_pos.ne'
  have hk_inv : (k : ℝ)⁻¹ < δ / 3 := by
    have h1 : (δ / 3)⁻¹ < (k : ℝ) := by rwa [inv_div]
    exact inv_lt_of_inv_lt₀ (by positivity) h1
  let L₁ := L.toPreAbstractSimplicialComplex.edgewiseSubdivision k
  let h₁ := edgewiseSubdivisionRealizationHomeomorph L hk
  have hfin₁ : _root_.Finite (L.toPreAbstractSimplicialComplex.EdgewiseVertex k) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let _ := Fintype.ofFinite (L.toPreAbstractSimplicialComplex.EdgewiseVertex k)
  have hmesh (σ : Finset (L.toPreAbstractSimplicialComplex.EdgewiseVertex k)) (hσ : σ ∈ L₁)
      (y₁ y₂ : Realization L₁) (hy₁ : y₁.1.support ⊆ σ) (hy₂ : y₂.1.support ⊆ σ) :
      ‖((h₁ y₁).1 : ι → ℝ) - ((h₁ y₂).1 : ι → ℝ)‖ < δ / 3 := by
    rw [edgewiseSubdivisionRealizationHomeomorph_apply,
      edgewiseSubdivisionRealizationHomeomorph_apply]
    exact (norm_edgewiseSubdivisionRealizationMap_sub_le L hσ hy₁ hy₂).trans_lt hk_inv
  exact hg (lefschetzNumber_eq_zero_of_step1 L₁ hsep h₁ hmesh)

/-- **Lefschetz Fixed-Point Theorem on compact triangulable spaces.** Let `Y` be a compact
triangulable space (`hY : IsTriangulable Y`, so `hY.finiteCWType : FiniteCWType Y`) and let
`g : C(Y, Y)` be a continuous self-map. If `lefschetzNumber K g ≠ 0` over a field `K`, then `g`
admits a fixed point `y : Y` with `g y = y`. -/
theorem exists_fixed_of_lefschetzNumber_ne_zero_of_isTriangulable
    {K : Type w} [Field K] {Y : Type w} [TopologicalSpace Y] [CompactSpace Y]
    (hY : IsTriangulable.{v} Y) [FiniteCWType Y] {g : C(Y, Y)}
    (hg : lefschetzNumber K g ≠ 0) :
    ∃ y : Y, g y = y := by
  obtain ⟨ι, L, ⟨e⟩⟩ := (isTriangulable_iff Y).mp (hY.lift_of_compactSpace : IsTriangulable.{w} Y)
  have : CompactSpace (Realization L) := e.symm.compactSpace
  have : _root_.Finite ι := (L.compactSpace_realization_iff_finite).mp inferInstance
  let gL : C(Realization L, Realization L) :=
    (e.symm : C(Y, Realization L)).comp (g.comp (e : C(Realization L, Y)))
  have hgL : lefschetzNumber K gL ≠ 0 := by
    rwa [lefschetzNumber_conj_homeomorph K e g]
  obtain ⟨x, hx⟩ := exists_fixed_of_lefschetzNumber_ne_zero_realization hgL
  refine ⟨e x, ?_⟩
  rw [← e.symm_apply_eq]
  exact hx

/-- **Lefschetz Fixed-Point Theorem on retracts of compact triangulable spaces.** If `Y` is a space
of finite CW type that is a retract (`r.comp i = ContinuousMap.id Y`) of a compact triangulable
space `Z`, then every continuous self-map `g : C(Y, Y)` with `lefschetzNumber K g ≠ 0` admits a
fixed point `y : Y` with `g y = y`. -/
theorem exists_fixed_of_lefschetzNumber_ne_zero_of_retract_isTriangulable
    {K : Type w} [Field K] {Y : Type w} [TopologicalSpace Y] [FiniteCWType Y]
    {Z : Type u'} [TopologicalSpace Z] [CompactSpace Z] (hZ : IsTriangulable.{v} Z)
    {i : C(Y, Z)} {r : C(Z, Y)} (hr : r.comp i = ContinuousMap.id Y)
    {g : C(Y, Y)} (hg : lefschetzNumber K g ≠ 0) :
    ∃ y : Y, g y = y := by
  obtain ⟨ι, L, ⟨e⟩⟩ := (isTriangulable_iff Z).mp (hZ.lift_of_compactSpace : IsTriangulable.{w} Z)
  have : CompactSpace (Realization L) := e.symm.compactSpace
  have : _root_.Finite ι := (L.compactSpace_realization_iff_finite).mp inferInstance
  let i' : C(Y, Realization L) := (e.symm : C(Z, Realization L)).comp i
  let r' : C(Realization L, Y) := r.comp (e : C(Realization L, Z))
  have hr' : r'.comp i' = ContinuousMap.id Y := by
    ext y
    change r (e (e.symm (i y))) = y
    rw [e.apply_symm_apply]
    exact DFunLike.congr_fun hr y
  let gL : C(Realization L, Realization L) := i'.comp (g.comp r')
  have hgL : lefschetzNumber K gL ≠ 0 := by
    have hcomm : lefschetzNumber K gL = lefschetzNumber K g := by
      rw [lefschetzNumber_comp_comm K (g.comp r') i', ContinuousMap.comp_assoc, hr',
        ContinuousMap.comp_id]
    rwa [hcomm]
  obtain ⟨x, hx⟩ := exists_fixed_of_lefschetzNumber_ne_zero_realization hgL
  refine ⟨r' x, ?_⟩
  have hx' := congrArg r' hx
  have hri : r' (i' (g (r' x))) = g (r' x) := DFunLike.congr_fun hr' (g (r' x))
  exact hri.symm.trans hx'

/-- **Fixed-point theorem on nonempty `K`-acyclic compact triangulable spaces.** Every continuous
self-map `g : C(Y, Y)` of a nonempty compact triangulable space `Y` with vanishing reduced singular
homology `H̃_i(Y; K) = 0` (`∀ i : ℕ`) admits a fixed point. -/
theorem exists_fixed_of_isZero_reducedSingularHomology_of_isTriangulable
    (K : Type w) [Field K] {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (hY : IsTriangulable.{v} Y)
    (hacyc : ∀ i,
      Limits.IsZero ((reducedSingularHomologyFunctor (ModuleCat.of K K) i).obj (TopCat.of Y)))
    (g : C(Y, Y)) :
    ∃ y : Y, g y = y := by
  have : FiniteCWType Y := hY.finiteCWType
  refine exists_fixed_of_lefschetzNumber_ne_zero_of_isTriangulable hY (K := K) ?_
  rw [lefschetzNumber_eq_one_of_isZero_reducedSingularHomology K hacyc g]
  exact one_ne_zero

/-- **Fixed-point theorem on nonempty `K`-acyclic retracts of compact triangulable spaces.** If a
nonempty space `Y` of finite CW type is `K`-acyclic and a retract of a compact triangulable space,
then every continuous self-map `g : C(Y, Y)` admits a fixed point. -/
theorem exists_fixed_of_isZero_reducedSingularHomology_of_retract_isTriangulable
    (K : Type w) [Field K] {Y : Type w} [TopologicalSpace Y] [Nonempty Y] [FiniteCWType Y]
    {Z : Type u'} [TopologicalSpace Z] [CompactSpace Z] (hZ : IsTriangulable.{v} Z)
    {i : C(Y, Z)} {r : C(Z, Y)} (hr : r.comp i = ContinuousMap.id Y)
    (hacyc : ∀ n,
      Limits.IsZero ((reducedSingularHomologyFunctor (ModuleCat.of K K) n).obj (TopCat.of Y)))
    (g : C(Y, Y)) :
    ∃ y : Y, g y = y := by
  refine exists_fixed_of_lefschetzNumber_ne_zero_of_retract_isTriangulable hZ hr (K := K) ?_
  rw [lefschetzNumber_eq_one_of_isZero_reducedSingularHomology K hacyc g]
  exact one_ne_zero

/-- **Fixed-point theorem on contractible compact triangulable spaces.** Every continuous self-map
`g : C(Y, Y)` of a contractible compact triangulable space `Y` admits a fixed point. -/
theorem exists_fixed_of_contractibleSpace_of_isTriangulable
    {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [ContractibleSpace Y]
    (hY : IsTriangulable.{v} Y) (g : C(Y, Y)) :
    ∃ y : Y, g y = y :=
  exists_fixed_of_isZero_reducedSingularHomology_of_isTriangulable (ULift.{w} ℚ) hY
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ (TopCat.of Y)) g

/-- **Fixed-point theorem on contractible retracts of compact triangulable spaces.** Every
continuous self-map `g : C(Y, Y)` of a contractible retract `Y` of a compact triangulable space `Z`
admits a fixed point. -/
theorem exists_fixed_of_contractibleSpace_of_retract_isTriangulable
    {Y : Type w} [TopologicalSpace Y] [ContractibleSpace Y]
    {Z : Type u'} [TopologicalSpace Z] [CompactSpace Z] (hZ : IsTriangulable.{v} Z)
    {i : C(Y, Z)} {r : C(Z, Y)} (hr : r.comp i = ContinuousMap.id Y) (g : C(Y, Y)) :
    ∃ y : Y, g y = y :=
  exists_fixed_of_isZero_reducedSingularHomology_of_retract_isTriangulable (ULift.{w} ℚ) hZ hr
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ (TopCat.of Y)) g

end FixedPointTheorems

/-! ### Triangulability of disks and spheres and rational Lefschetz witnesses (`K = ℚ`) -/

section Witnesses

/-- Every closed Euclidean disk `TopCat.disk n` is triangulable (homeomorphic to the standard
`n`-simplex `⊤ : AbstractSimplicialComplex (Fin (n + 1))`). -/
theorem isTriangulable_topCatDisk (n : ℕ) : IsTriangulable.{0} (TopCat.disk.{w} n) :=
  (isTriangulable_iff _).mpr
    ⟨Fin (n + 1), ⊤, ⟨(realizationTopHomeomorphClosedBall n).trans Homeomorph.ulift.symm⟩⟩

/-- Every Euclidean sphere `TopCat.sphere n` is triangulable (homeomorphic to the boundary complex
`standardSuccSimplexBoundary n` of the standard `(n + 1)`-simplex). -/
theorem isTriangulable_topCatSphere (n : ℕ) : IsTriangulable.{0} (TopCat.sphere.{w} n) :=
  (isTriangulable_iff _).mpr ⟨Fin (n + 2), standardSuccSimplexBoundary n,
    ⟨(realizationStandardSuccSimplexBoundaryHomeomorphSphere n).trans Homeomorph.ulift.symm⟩⟩

/-- Positive witness on `S^2`: `lefschetzNumber ℚ (ContinuousMap.id (TopCat.sphere 2)) = 2`. -/
theorem lefschetzNumber_id_sphere_two_rat :
    lefschetzNumber ℚ (ContinuousMap.id (TopCat.sphere.{0} 2)) = 2 := by
  rw [lefschetzNumber_topCatSphere ℚ (by decide : 1 ≤ 2), sphereIntDegree_id]
  norm_num

/-- Non-vanishing rational Lefschetz witness on `S^2`:
`lefschetzNumber ℚ (ContinuousMap.id (TopCat.sphere 2)) ≠ 0`. -/
theorem lefschetzNumber_id_sphere_two_rat_ne_zero :
    lefschetzNumber ℚ (ContinuousMap.id (TopCat.sphere.{0} 2)) ≠ 0 := by
  rw [lefschetzNumber_id_sphere_two_rat]
  norm_num

/-- Positive witness on `D^n`: every continuous self-map `f` of `TopCat.disk n` satisfies
`lefschetzNumber ℚ f = 1`. -/
theorem lefschetzNumber_topCatDisk_rat (n : ℕ) (f : C(TopCat.disk.{0} n, TopCat.disk.{0} n)) :
    lefschetzNumber ℚ f = 1 :=
  lefschetzNumber_of_contractibleSpace ℚ f

/-- Active Brouwer fixed-point witness deduced from the compact triangulable Lefschetz fixed-point
theorem on `TopCat.disk n`: every `f : C(TopCat.disk n, TopCat.disk n)` has
`lefschetzNumber ℚ f = 1` and therefore admits a fixed point `f x = x`. -/
theorem exists_fixed_topCatDisk (n : ℕ) (f : C(TopCat.disk.{0} n, TopCat.disk.{0} n)) :
    ∃ x : TopCat.disk.{0} n, f x = x := by
  refine exists_fixed_of_lefschetzNumber_ne_zero_of_isTriangulable (isTriangulable_topCatDisk n)
    (K := ℚ) ?_
  rw [lefschetzNumber_topCatDisk_rat]
  exact one_ne_zero

/-- Negative witness on `S^2`: the antipodal involution `(diskBoundaryNeg 3).hom` has rational
Lefschetz number `0`. -/
theorem lefschetzNumber_diskBoundaryNeg_three_rat :
    lefschetzNumber ℚ
      ((diskBoundaryNeg.{0} 3).hom : C(TopCat.sphere.{0} 2, TopCat.sphere.{0} 2)) = 0 := by
  refine (lefschetzNumber_topCatSphere ℚ (n := 2) (by decide)
    (diskBoundaryNeg.{0} 3).hom).trans ?_
  rw [sphereIntDegree_diskBoundaryNeg]
  norm_num

/-- Sharpness witness on `S^2`: the antipodal involution has `lefschetzNumber ℚ = 0` and no fixed
points. -/
theorem lefschetzNumber_diskBoundaryNeg_three_rat_and_forall_ne :
    lefschetzNumber ℚ
      ((diskBoundaryNeg.{0} 3).hom : C(TopCat.sphere.{0} 2, TopCat.sphere.{0} 2)) = 0 ∧
      ∀ x : TopCat.sphere.{0} 2, diskBoundaryNeg.{0} 3 x ≠ x :=
  ⟨lefschetzNumber_diskBoundaryNeg_three_rat, forall_diskBoundaryNeg_three_ne_self⟩

/-- Negative witness on `S^1`: the antipodal involution `(diskBoundaryNeg 2).hom` has degree `1` and
rational Lefschetz number `1 + (-1)^1 * 1 = 0`. -/
theorem lefschetzNumber_diskBoundaryNeg_two_rat :
    lefschetzNumber ℚ
      ((diskBoundaryNeg.{0} 2).hom : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1)) = 0 := by
  refine (lefschetzNumber_topCatSphere ℚ (n := 1) (by decide)
    (diskBoundaryNeg.{0} 2).hom).trans ?_
  rw [sphereIntDegree_diskBoundaryNeg]
  norm_num

/-- Sharpness witness on `S^1`: the antipodal involution has `lefschetzNumber ℚ = 0` and no fixed
points. -/
theorem lefschetzNumber_diskBoundaryNeg_two_rat_and_forall_ne :
    lefschetzNumber ℚ
      ((diskBoundaryNeg.{0} 2).hom : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1)) = 0 ∧
      ∀ x : TopCat.sphere.{0} 1, diskBoundaryNeg.{0} 2 x ≠ x :=
  ⟨lefschetzNumber_diskBoundaryNeg_two_rat, forall_diskBoundaryNeg_two_ne_self⟩

end Witnesses

end TauCeti
