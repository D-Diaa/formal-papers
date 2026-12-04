module

public import PaperLib.KnotTheory.Slice.ConcordanceComplement
public import PaperLib.KnotTheory.Slice.ConcordanceFlow
public import PaperLib.KnotTheory.Slice.RibbonConcordance
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.KnotTheory.SmoothCircle

import PaperLib.KnotTheory.Alexander.KnotComplement.Basic
import PaperLib.KnotTheory.Slice.CriticalGraphChart
import PaperLib.KnotTheory.Slice.PuncturedGraphModel
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# Fundamental-Group Surjectivity for Ribbon Concordances

This module proves Gordon's fundamental-group surjectivity theorem for smooth ribbon concordances
in `S³` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
combining three geometric-topological ingredients:

1. **Collar homotopy equivalences**: for any smooth concordance `F : Concordance K₀ K₁` in `S³`,
   `superlevelCompl F 1 = (Set.range K₁)ᶜ ×ˢ Set.Ioi 1` is path-connected and homotopy equivalent
   to `(Set.range K₁)ᶜ`, while `F.compl` is homotopy equivalent to `superlevelCompl F (-1)`.
   This reduces `π₁`-surjectivity of `F.complInclTop` to `π₁`-surjectivity of the superlevel
   inclusion `superlevelCompl F 1 ⊆ superlevelCompl F (-1)`.
2. **Single critical-level crossing**: across an isolated critical level `c` of a ribbon
   concordance `F`, every critical point at height `c` is non-maximal, so
   `exists_criticalGraphChart` provides pairwise disjoint punctured graph-box neighborhoods `V i`.
   Each `V i \ range F` satisfies the local punctured-box `π₁`-surjectivity criterion of
   `PuncturedGraphModel`, Seifert--van Kampen (`surjective_fundamentalGroup_map_union_fin`)
   extends surjectivity to `superlevelCompl F t₀ ∪ ⋃ i, (V i \ range F)`, and the tangential
   ambient flow (`exists_homotopy_retract_across_criticalLevel`) retracts
   `superlevelCompl F (c - δ)` into this union.
3. **Finite induction over critical values**: since `F.height` is Morse on `S¹ × ℝ` with compact
   critical set, it has finitely many critical values inside `(0, 1)`. Inducting on the number of
   critical values in `[a, b]` yields path-connectedness of `superlevelCompl F a` and
   `π₁`-surjectivity of `superlevelCompl F b ⊆ superlevelCompl F a` for all regular values `a < b`.
4. **Assembly**: specializing to `a = -1`, `b = 1` establishes
   `KnotTheory.Slice.surjective_fundamentalGroup_map_complInclTop_of_isRibbonConcordance`.

## Main declarations

* `KnotTheory.Slice.superlevelCompl_one_eq`
* `KnotTheory.Slice.isPathConnected_superlevelCompl_one`
* `KnotTheory.Slice.surjective_fundamentalGroup_map_superlevelCompl_of_isRibbonConcordance`
* `KnotTheory.Slice.surjective_fundamentalGroup_map_complInclTop_of_isRibbonConcordance`
-/

public section

noncomputable section

open Metric Set Topology
open scoped ContDiff ContinuousMap Manifold

namespace KnotTheory.Slice

open TauCeti TauCeti.SmoothEmbedding

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

section CollarReduction

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

private theorem mem_range_concordance_iff_of_one_le (F : Concordance K₀ K₁)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} (ht : 1 ≤ t) :
    (y, t) ∈ Set.range F ↔ y ∈ Set.range K₁ := by
  constructor
  · rintro ⟨⟨x, s⟩, hxs⟩
    have h2 : (F (x, s)).2 = t := congrArg Prod.snd hxs
    have hs : 1 ≤ s := by
      by_contra hlt
      rw [not_le] at hlt
      have h1_notMem : (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by simp
      have := (F.isCollaredTrack.snd_apply_lt_iff x h1_notMem).2 hlt
      linarith
    rw [F.isCollaredTrack.apply_of_one_le x hs] at hxs
    exact ⟨x, congrArg Prod.fst hxs⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, t), F.isCollaredTrack.apply_of_one_le x ht⟩

private theorem mem_range_concordance_iff_of_nonpos (F : Concordance K₀ K₁)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} (ht : t ≤ 0) :
    (y, t) ∈ Set.range F ↔ y ∈ Set.range K₀ := by
  constructor
  · rintro ⟨⟨x, s⟩, hxs⟩
    have h2 : (F (x, s)).2 = t := congrArg Prod.snd hxs
    have hs : s ≤ 0 := by
      by_contra hlt
      rw [not_le] at hlt
      have h0_notMem : (0 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by simp
      have := (F.isCollaredTrack.lt_snd_apply_iff x h0_notMem).2 hlt
      linarith
    rw [F.isCollaredTrack.apply_of_nonpos x hs] at hxs
    exact ⟨x, congrArg Prod.fst hxs⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, t), F.isCollaredTrack.apply_of_nonpos x ht⟩

/-- Above height `1`, the superlevel complement of a collared concordance `F : Concordance K₀ K₁`
splits as the product `(Set.range K₁)ᶜ ×ˢ Set.Ioi 1`. -/
theorem superlevelCompl_one_eq (F : Concordance K₀ K₁) :
    superlevelCompl F 1 = (Set.range K₁)ᶜ ×ˢ Set.Ioi (1 : ℝ) := by
  ext ⟨y, t⟩
  simp only [mem_superlevelCompl_iff, mem_prod, mem_compl_iff, mem_Ioi]
  exact ⟨fun ⟨hF, ht⟩ ↦ ⟨fun hy ↦ hF ((mem_range_concordance_iff_of_one_le F ht.le).2 hy), ht⟩,
    fun ⟨hy, ht⟩ ↦ ⟨fun hF ↦ hy ((mem_range_concordance_iff_of_one_le F ht.le).1 hF), ht⟩⟩

/-- For any smooth concordance `F : Concordance K₀ K₁` in `S³`, the top superlevel complement
`superlevelCompl F 1` is path-connected. -/
theorem isPathConnected_superlevelCompl_one (F : Concordance K₀ K₁) :
    IsPathConnected (superlevelCompl F 1) := by
  rw [superlevelCompl_one_eq]
  have hK₁ : IsPathConnected ((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    open PaperLib.KnotTheory.Alexander.KnotComplement in
    isPathConnected_iff_pathConnectedSpace.2
      (SmoothCircleEmbedding.pathConnectedSpace_compl_range K₁)
  have hIoi : IsPathConnected (Set.Ioi (1 : ℝ)) :=
    (convex_Ioi (1 : ℝ)).isPathConnected ⟨2, by norm_num⟩
  exact hK₁.prod hIoi

private def topSliceToSuperlevelOne (F : Concordance K₀ K₁) :
    C(↥((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ↥(superlevelCompl F 1)) where
  toFun y := ⟨(y.1, 2), (Set.ext_iff.mp (superlevelCompl_one_eq F) _).mpr ⟨y.2, by norm_num⟩⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

private def superlevelOneToTopSlice (F : Concordance K₀ K₁) :
    C(↥(superlevelCompl F 1),
      ↥((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) where
  toFun q := ⟨q.1.1, ((Set.ext_iff.mp (superlevelCompl_one_eq F) q.1).mp q.2).1⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

private def topSliceHomotopyEquiv (F : Concordance K₀ K₁) :
    ↥((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₕ
      ↥(superlevelCompl F 1) where
  toFun := topSliceToSuperlevelOne F
  invFun := superlevelOneToTopSlice F
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv :=
    ⟨{ toFun := fun p ↦
        ⟨(p.2.1.1, (1 - (p.1 : ℝ)) * 2 + (p.1 : ℝ) * p.2.1.2),
          (Set.ext_iff.mp (superlevelCompl_one_eq F) _).mpr <| by
            have hq := (Set.ext_iff.mp (superlevelCompl_one_eq F) p.2.1).mp p.2.2
            refine ⟨hq.1, ?_⟩
            have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
            have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
            have hq2 : 1 < p.2.1.2 := hq.2
            change 1 < (1 - (p.1 : ℝ)) * 2 + (p.1 : ℝ) * p.2.1.2
            rcases eq_or_lt_of_le ht0 with h | h
            · rw [← h]; norm_num
            · nlinarith⟩
       continuous_toFun := by
         refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
         · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
         · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             continuous_const).add
             ((continuous_subtype_val.comp continuous_fst).mul
               (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
       map_zero_left := fun q ↦ Subtype.ext (by
         simp [topSliceToSuperlevelOne, superlevelOneToTopSlice])
       map_one_left := fun q ↦ Subtype.ext (by simp) }⟩

private theorem projIcc_notMem_range_concordance (F : Concordance K₀ K₁)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ}
    (hyt : (y, t) ∉ Set.range F) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    (y, (1 - τ) * (Set.projIcc 0 1 zero_le_one t : ℝ) + τ * t) ∉ Set.range F := by
  by_cases ht0 : t ≤ 0
  · have hp : (Set.projIcc 0 1 zero_le_one t : ℝ) = 0 := by
      simp [Set.projIcc_of_le_left zero_le_one ht0]
    rw [hp, mul_zero, zero_add]
    have hle : τ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ0 ht0
    rw [mem_range_concordance_iff_of_nonpos F hle]
    rwa [mem_range_concordance_iff_of_nonpos F ht0] at hyt
  · by_cases ht1 : 1 ≤ t
    · have hp : (Set.projIcc 0 1 zero_le_one t : ℝ) = 1 := by
        simp [Set.projIcc_of_right_le zero_le_one ht1]
      rw [hp, mul_one]
      have hge : 1 ≤ (1 - τ) + τ * t := by nlinarith
      rw [mem_range_concordance_iff_of_one_le F hge]
      rwa [mem_range_concordance_iff_of_one_le F ht1] at hyt
    · have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_ge ht0, le_of_not_ge ht1⟩
      have hp : (Set.projIcc 0 1 zero_le_one t : ℝ) = t := by
        simp [Set.projIcc_of_mem zero_le_one hmem]
      rw [hp]
      have heq : (1 - τ) * t + τ * t = t := by ring
      rwa [heq]

private def complToSuperlevelNegOne (F : Concordance K₀ K₁) :
    C(F.compl, ↥(superlevelCompl F (-1))) where
  toFun p :=
    ⟨(p.1.1, (p.1.2 : ℝ)), (mem_superlevelCompl_iff F (-1) _).mpr
      ⟨(Concordance.mem_complSet_iff F p.1).mp p.2, by dsimp only; linarith [p.1.2.2.1]⟩⟩
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

private def superlevelNegOneToCompl (F : Concordance K₀ K₁) :
    C(↥(superlevelCompl F (-1)), F.compl) where
  toFun q :=
    ⟨(q.1.1, Set.projIcc 0 1 zero_le_one q.1.2),
      (Concordance.mem_complSet_iff F _).mpr <| by
        have hq := (mem_superlevelCompl_iff F (-1) q.1).mp q.2
        simpa using projIcc_notMem_range_concordance F hq.1 (le_refl 0)⟩
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_projIcc.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

private def complHomotopyEquivSuperlevelNegOne (F : Concordance K₀ K₁) :
    F.compl ≃ₕ ↥(superlevelCompl F (-1)) where
  toFun := complToSuperlevelNegOne F
  invFun := superlevelNegOneToCompl F
  left_inv := by
    have hcomp : (superlevelNegOneToCompl F).comp (complToSuperlevelNegOne F) =
        ContinuousMap.id F.compl := by
      ext p
      · rfl
      · exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one p.1.2.2)
    rw [hcomp]
  right_inv :=
    ⟨{ toFun := fun p ↦
        ⟨(p.2.1.1,
          (1 - (p.1 : ℝ)) * (Set.projIcc 0 1 zero_le_one p.2.1.2 : ℝ) + (p.1 : ℝ) * p.2.1.2),
          (mem_superlevelCompl_iff F (-1) _).mpr
            ⟨projIcc_notMem_range_concordance F
                ((mem_superlevelCompl_iff F (-1) p.2.1).mp p.2.2).1 p.1.2.1, by
              have h0 : 0 ≤ (Set.projIcc 0 1 zero_le_one p.2.1.2 : ℝ) :=
                (Set.projIcc 0 1 zero_le_one p.2.1.2).2.1
              have hq2 : -1 < p.2.1.2 := ((mem_superlevelCompl_iff F (-1) p.2.1).mp p.2.2).2
              have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
              have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
              dsimp only
              rcases eq_or_lt_of_le ht0 with h | h
              · rw [← h]; linarith
              · nlinarith⟩⟩
       continuous_toFun := by
         refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
         · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
         · have hproj : Continuous fun p : unitInterval × ↥(superlevelCompl F (-1)) ↦
               (Set.projIcc 0 1 zero_le_one p.2.1.2 : ℝ) :=
             continuous_subtype_val.comp
               (continuous_projIcc.comp
                 (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
           exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hproj).add
             ((continuous_subtype_val.comp continuous_fst).mul
               (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
       map_zero_left := fun q ↦ Subtype.ext (by
         simp [complToSuperlevelNegOne, superlevelNegOneToCompl])
       map_one_left := fun q ↦ Subtype.ext (by simp) }⟩

private theorem surjective_complInclTop_of_superlevelCompl_negOne_one (F : Concordance K₀ K₁)
    (z₁ : ↥((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (hsurj : Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (superlevelCompl_anti F (by norm_num : (-1 : ℝ) ≤ 1)))
        ((topSliceHomotopyEquiv F).toFun z₁))) :
    Function.Surjective (FundamentalGroup.map F.complInclTop z₁) := by
  let eTop := topSliceHomotopyEquiv F
  let eCompl := complHomotopyEquivSuperlevelNegOne F
  let ι := ContinuousMap.inclusion (superlevelCompl_anti F (by norm_num : (-1 : ℝ) ≤ 1))
  let H : (ι.comp eTop.toFun).Homotopy (eCompl.toFun.comp F.complInclTop) :=
    { toFun := fun p ↦
        ⟨(p.2.1, 2 - (p.1 : ℝ)), (mem_superlevelCompl_iff F (-1) _).mpr <| by
          have hge : 1 ≤ 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
          refine ⟨?_, by linarith [p.1.2.2]⟩
          rw [mem_range_concordance_iff_of_one_le F hge]
          exact p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_subtype_val.comp continuous_snd
        · fun_prop
      map_zero_left := fun y ↦ Subtype.ext (by
        change (y.1, 2 - (0 : ℝ)) = (y.1, 2)
        simp)
      map_one_left := fun y ↦ Subtype.ext (by
        simp [eCompl, complHomotopyEquivSuperlevelNegOne, complToSuperlevelNegOne,
          Concordance.coe_complInclTop_apply]
        norm_num) }
  have h1 : Function.Surjective (FundamentalGroup.map (ι.comp eTop.toFun) z₁) := by
    rw [FundamentalGroup.map_comp]
    exact hsurj.comp (eTop.fundamentalGroup_map_bijective z₁).2
  have h2 : Function.Surjective (FundamentalGroup.map (eCompl.toFun.comp F.complInclTop) z₁) := by
    intro q
    let eqv := FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt z₁)
    obtain ⟨g, hg⟩ := h1 (eqv.symm q)
    refine ⟨g, ?_⟩
    rw [← ContinuousMap.Homotopy.fundamentalGroupMulEquivOfPath_evalAt_map H z₁ g]
    exact (congrArg eqv hg).trans (eqv.apply_symm_apply q)
  rw [FundamentalGroup.map_comp] at h2
  have hinj : Function.Injective (FundamentalGroup.map eCompl.toFun (F.complInclTop z₁)) :=
    (eCompl.fundamentalGroup_map_bijective (F.complInclTop z₁)).1
  intro b
  obtain ⟨a, ha⟩ := h2 (FundamentalGroup.map eCompl.toFun (F.complInclTop z₁) b)
  exact ⟨a, hinj ha⟩

end CollarReduction

/-! ### Single Critical-Level Crossing -/

section CriticalLevelCrossing

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

private theorem exists_pairwise_disjoint_open_nhds {X : Type*} [MetricSpace X] {r : ℕ}
    (x : Fin r → X) (hx : Function.Injective x) :
    ∃ W : Fin r → Set X,
      (∀ i, IsOpen (W i)) ∧ (∀ i, x i ∈ W i) ∧ Pairwise (Function.onFun Disjoint W) := by
  classical
  let P : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin r, i ≠ j → 2 * ε < dist (x i) (x j) := by
    by_cases hP : P.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ :=
        Finset.exists_min_image P (fun p : Fin r × Fin r ↦ dist (x p.1) (x p.2)) hP
      have hne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      have hpos : 0 < dist (x p₀.1) (x p₀.2) := dist_pos.mpr (hx.ne hne)
      refine ⟨dist (x p₀.1) (x p₀.2) / 3, by linarith, fun i j hij ↦ ?_⟩
      have hle : dist (x p₀.1) (x p₀.2) ≤ dist (x i) (x j) :=
        hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      exact False.elim (hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
  obtain ⟨ε, hε_pos, hε_sep⟩ := hε
  refine ⟨fun i ↦ Metric.ball (x i) ε, fun _ ↦ Metric.isOpen_ball,
    fun _ ↦ Metric.mem_ball_self hε_pos, fun i j hij ↦ ?_⟩
  rw [Function.onFun, Set.disjoint_left]
  intro q hqi hqj
  have h1 : dist (x i) q < ε := by rw [dist_comm]; exact Metric.mem_ball.mp hqi
  have h2 : dist q (x j) < ε := Metric.mem_ball.mp hqj
  have htri : dist (x i) (x j) ≤ dist (x i) q + dist q (x j) := dist_triangle _ _ _
  linarith [hε_sep i j hij]

private theorem exists_crossing_criticalLevel (F : Concordance K₀ K₁) (hF : F.IsRibbonConcordance)
    {c δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p ∈ Set.Icc (c - δ) (c + δ) → F.height p = c) :
    ∃ t₀ : ℝ, ∃ ht₀ : t₀ ∈ Set.Ioo c (c + δ),
      IsPathConnected (superlevelCompl F t₀) →
        IsPathConnected (superlevelCompl F (c - δ)) ∧
          ∀ (q₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)
            (hq₀ : q₀ ∈ superlevelCompl F t₀),
            Function.Surjective
              (FundamentalGroup.map
                (ContinuousMap.inclusion
                  (superlevelCompl_anti F (by linarith [ht₀.1] : c - δ ≤ t₀)))
                ⟨q₀, hq₀⟩) := by
  classical
  let Sc : Set (Circle × ℝ) :=
    {p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height | F.height p = c}
  have hSc_fin : Sc.Finite :=
    (F.finite_criticalPoints_height hF.isMorse_height).subset fun _ hp ↦ hp.1
  let Sc_fs : Finset (Circle × ℝ) := hSc_fin.toFinset
  let r : ℕ := Sc_fs.card
  let idxEquiv : Fin r ≃ ↥Sc_fs :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sc_fs)).symm
  let pts : Fin r → Circle × ℝ := fun i ↦ (idxEquiv i).1
  have hpts_mem : ∀ i, pts i ∈ Sc := fun i ↦ hSc_fin.mem_toFinset.mp (idxEquiv i).2
  have hpts_crit : ∀ i, pts i ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height := fun i ↦ (hpts_mem i).1
  have hpts_ht : ∀ i, F.height (pts i) = c := fun i ↦ (hpts_mem i).2
  have hpts_inj : Function.Injective pts := fun i j hij ↦
    idxEquiv.injective (Subtype.ext hij)
  have hpts_cover : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      F.height p = c → ∃ i, p = pts i := by
    intro p hcrit hp
    have hmem : p ∈ Sc_fs := hSc_fin.mem_toFinset.mpr ⟨hcrit, hp⟩
    refine ⟨idxEquiv.symm ⟨p, hmem⟩, ?_⟩
    simp [pts]
  have hFpts_inj : Function.Injective (fun i ↦ F (pts i)) :=
    F.toSmoothEmbedding.isEmbedding.injective.comp hpts_inj
  obtain ⟨W₀, hW₀_open, hW₀_mem, hW₀_disj⟩ :=
    exists_pairwise_disjoint_open_nhds (fun i ↦ F (pts i)) hFpts_inj
  have hcharts : ∀ i : Fin r,
      ∃ (ρ δ₀ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ))
        (e : ↥(V ∩ (Set.range F)ᶜ) ≃ₜ ↥(puncturedModelBox ρ δ₀))
        (xstar : EuclideanSpace ℝ (Fin 2)),
        0 < ρ ∧ 0 < δ₀ ∧ δ₀ < δ / 2 ∧
          IsOpen V ∧ F (pts i) ∈ V ∧ V ⊆ W₀ i ∧
          (∀ q ∈ V, c - δ < q.2) ∧
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, |ψ x - c| < δ₀ / 4) ∧
          xstar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ ∧ c < ψ xstar ∧
          (∀ p : ↥(V ∩ (Set.range F)ᶜ), p.1.2 = ψ (e p).1.1 + (e p).1.2.2) := by
    intro i
    obtain ⟨ρ, δ₀, ψ, V, e₀, hρ, hδ₀, hδ₀_lt, hV_open, hV_mem, hV_sub, hV_band, hψ_b,
      ⟨xstar, hxstar_ball, hxstar_gt⟩, he_ht⟩ :=
      exists_criticalGraphChart F (hpts_crit i) (hF.not_isLocalMax (pts i))
        (hW₀_open i) (hW₀_mem i) (half_pos hδ)
    have hbox_eq :
        {p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) |
          p.1 ∈ Metric.ball 0 ρ ∧
            p.2.1 ∈ Set.Ioo (-δ₀) δ₀ ∧ p.2.2 ∈ Set.Ioo (-δ₀) δ₀ ∧ p.2 ≠ (0, 0)} =
        puncturedModelBox ρ δ₀ := by
      ext p
      simp only [mem_ofPred_eq, mem_puncturedModelBox_iff, mem_modelBox_iff]
      tauto
    let e : ↥(V ∩ (Set.range F)ᶜ) ≃ₜ ↥(puncturedModelBox ρ δ₀) :=
      e₀.trans (Homeomorph.setCongr hbox_eq)
    refine ⟨ρ, δ₀, ψ, V, e, xstar, hρ, hδ₀, hδ₀_lt, hV_open, hV_mem, hV_sub, ?_, ?_,
      hxstar_ball, ?_, ?_⟩
    · intro q hq
      have h1 := (hV_band q hq).1
      rw [hpts_ht i] at h1
      linarith
    · intro x hx
      simpa [hpts_ht i] using hψ_b x hx
    · simpa [hpts_ht i] using hxstar_gt
    · intro p
      exact he_ht p
  choose ρ δ₀ ψ V e xstar hρ hδ₀ hδ₀_lt hV_open hV_mem hV_sub hV_above hψ_b
    hxstar_ball hxstar_gt he_ht using hcharts
  obtain ⟨η, hη_pos, hη_lt, hretract⟩ :=
    exists_homotopy_retract_across_criticalLevel F hδ hiso pts hpts_cover V hV_open hV_mem
      (t₂ := c - δ) le_rfl (by linarith) hV_above
  have hm_ex : ∃ m : ℝ, 0 < m ∧ m ≤ η ∧ ∀ i : Fin r, m ≤ δ₀ i / 4 ∧ m ≤ ψ i (xstar i) - c := by
    by_cases hne : (Finset.univ : Finset (Fin r)).Nonempty
    · let g : Fin r → ℝ := fun i ↦ min (δ₀ i / 4) (ψ i (xstar i) - c)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ g hne
      have hg0 : 0 < g i₀ := lt_min (by linarith [hδ₀ i₀]) (by linarith [hxstar_gt i₀])
      refine ⟨min η (g i₀), lt_min hη_pos hg0, min_le_left _ _, fun i ↦ ?_⟩
      have hle : min η (g i₀) ≤ g i := (min_le_right _ _).trans (hi₀ i (Finset.mem_univ i))
      exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
    · refine ⟨η, hη_pos, le_rfl, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
  obtain ⟨m, hm_pos, hm_le_η, hm_le_i⟩ := hm_ex
  let t₀ : ℝ := c + m / 2
  have ht₀_gt : c < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt_η : t₀ < c + η := by dsimp [t₀]; linarith
  have ht₀_mem : t₀ ∈ Set.Ioo c (c + δ) := ⟨ht₀_gt, by linarith⟩
  refine ⟨t₀, ht₀_mem, fun hY₀_pc ↦ ?_⟩
  let Y₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := superlevelCompl F t₀
  let U : Fin r → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :=
    fun i ↦ V i ∩ (Set.range F)ᶜ
  have hY₀_open : IsOpen Y₀ := isOpen_superlevelCompl F t₀
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦
    (hV_open i).inter (isClosed_range_concordance F).isOpen_compl
  have hU_disj : Pairwise (Function.onFun Disjoint U) := fun i j hij ↦
    (hW₀_disj hij).mono (Set.inter_subset_left.trans (hV_sub i))
      (Set.inter_subset_left.trans (hV_sub j))
  have hloc : ∀ i : Fin r,
      IsPathConnected (U i) ∧ IsPathConnected (Y₀ ∩ U i) ∧
        ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (hx : x ∈ Y₀ ∩ U i),
          Function.Surjective
            (FundamentalGroup.map
              (ContinuousMap.inclusion (Set.inter_subset_right : Y₀ ∩ U i ⊆ U i)) ⟨x, hx⟩) := by
    intro i
    have ht₀_δ : t₀ < c + δ₀ i / 4 := by dsimp [t₀]; linarith [(hm_le_i i).1]
    have ht₀_ψ : t₀ < ψ i (xstar i) := by dsimp [t₀]; linarith [(hm_le_i i).2]
    refine surjective_fundamentalGroup_map_of_puncturedModelHomeomorph
      (U := U i) (U_above := Y₀ ∩ U i) Set.inter_subset_right
      (hρ i) (hδ₀ i) ht₀_δ (hψ_b i) ⟨xstar i, hxstar_ball i, ht₀_ψ⟩ (e i) ?_
    intro p
    simp only [mem_inter_iff, Y₀, mem_superlevelCompl_iff, mem_superlevelModelBox_iff]
    refine ⟨fun hp ↦ ⟨(e i p).2, ?_⟩, fun hp ↦ ⟨⟨p.2.2, ?_⟩, p.2⟩⟩
    · rw [← he_ht i p]; exact hp.1.2
    · rw [he_ht i p]; exact hp.2
  obtain ⟨hW_pc, hY₀_to_W⟩ := surjective_fundamentalGroup_map_union_fin
    hY₀_open hY₀_pc hU_open (fun i ↦ (hloc i).1) hU_disj
    (fun i ↦ (hloc i).2.1) (fun i ↦ (hloc i).2.2)
  let W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := Y₀ ∪ ⋃ i, U i
  have hW_sub : W ⊆ superlevelCompl F (c - δ) := by
    rintro q (hq | hq)
    · exact superlevelCompl_anti F (by linarith [ht₀_gt]) hq
    · rcases Set.mem_iUnion.mp hq with ⟨i, hqi, hqF⟩
      exact (mem_superlevelCompl_iff F (c - δ) q).mpr ⟨hqF, hV_above i q hqi⟩
  obtain ⟨f, ⟨H⟩⟩ := hretract ht₀_gt ht₀_lt_η
  obtain ⟨hZ_pc, hW_to_Z⟩ :=
    surjective_fundamentalGroup_map_of_retract_homotopic_id hW_sub hW_pc f H
  refine ⟨hZ_pc, fun q₀ hq₀ ↦ ?_⟩
  have hinc :
      ContinuousMap.inclusion (superlevelCompl_anti F (by linarith [ht₀_gt] : c - δ ≤ t₀)) =
      (ContinuousMap.inclusion hW_sub).comp
        (ContinuousMap.inclusion (Set.subset_union_left : Y₀ ⊆ W)) := rfl
  rw [hinc, FundamentalGroup.map_comp]
  exact (hW_to_Z q₀ (Or.inl hq₀)).comp (hY₀_to_W q₀ hq₀)

end CriticalLevelCrossing

/-! ### Finite Induction over Critical Values and Main Assembly -/

section MainInduction

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

private theorem superlevelCompl_surjective_of_no_crit (F : Concordance K₀ K₁) {a b : ℝ}
    (hab : a < b)
    (hreg : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height, F.height p ∉ Set.Icc a b)
    (hb_pc : IsPathConnected (superlevelCompl F b)) :
    IsPathConnected (superlevelCompl F a) ∧
      ∀ (q₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (hq₀ : q₀ ∈ superlevelCompl F b),
        Function.Surjective
          (FundamentalGroup.map
            (ContinuousMap.inclusion (superlevelCompl_anti F hab.le)) ⟨q₀, hq₀⟩) := by
  obtain ⟨f, ⟨H⟩⟩ := exists_homotopy_retract_superlevelCompl_of_no_crit F hab hreg
  exact surjective_fundamentalGroup_map_of_retract_homotopic_id
    (superlevelCompl_anti F hab.le) hb_pc f H

private theorem superlevelCompl_surjective_of_card_le (F : Concordance K₀ K₁)
    (hF : F.IsRibbonConcordance) (n : ℕ) :
    ∀ {a b : ℝ} (hab : a < b),
      a ∉ F.height '' criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height →
      b ∉ F.height '' criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height →
      ((((F.finite_criticalPoints_height hF.isMorse_height).image F.height).toFinset).filter
        (· ∈ Set.Icc a b)).card ≤ n →
      IsPathConnected (superlevelCompl F b) →
      IsPathConnected (superlevelCompl F a) ∧
        ∀ (q₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (hq₀ : q₀ ∈ superlevelCompl F b),
          Function.Surjective
            (FundamentalGroup.map
              (ContinuousMap.inclusion (superlevelCompl_anti F hab.le)) ⟨q₀, hq₀⟩) := by
  classical
  have hCV_fin : (F.height '' criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height).Finite :=
    (F.finite_criticalPoints_height hF.isMorse_height).image F.height
  let S : Finset ℝ := hCV_fin.toFinset
  have hmemS : ∀ x : ℝ, x ∈ S ↔ x ∈ F.height '' criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height :=
    fun x ↦ hCV_fin.mem_toFinset
  induction n with
  | zero =>
    intro a b hab _ _ hcard hb_pc
    have hreg : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height, F.height p ∉ Set.Icc a b := by
      intro p hcrit hp
      have hmem : F.height p ∈ S.filter (· ∈ Set.Icc a b) :=
        Finset.mem_filter.mpr ⟨(hmemS _).mpr ⟨p, hcrit, rfl⟩, hp⟩
      have hemp : S.filter (· ∈ Set.Icc a b) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    exact superlevelCompl_surjective_of_no_crit F hab hreg hb_pc
  | succ n ih =>
    intro a b hab ha hb hcard hb_pc
    let T : Finset ℝ := S.filter (· ∈ Set.Icc a b)
    by_cases hT : T = ∅
    · refine ih hab ha hb ?_ hb_pc
      change T.card ≤ n
      rw [hT, Finset.card_empty]
      exact Nat.zero_le n
    · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
      let c : ℝ := T.max' hT_ne
      have hc_T : c ∈ T := Finset.max'_mem T hT_ne
      have hc_S : c ∈ S := (Finset.mem_filter.mp hc_T).1
      have hc_Icc : c ∈ Set.Icc a b := (Finset.mem_filter.mp hc_T).2
      have ha_lt_c : a < c := lt_of_le_of_ne hc_Icc.1 (fun h ↦ ha (h ▸ (hmemS c).mp hc_S))
      have hc_lt_b : c < b := lt_of_le_of_ne hc_Icc.2 (fun h ↦ hb (h.symm ▸ (hmemS c).mp hc_S))
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ a < c - δ ∧ c + δ < b ∧
          ∀ x ∈ S, x ∈ Set.Icc (c - δ) (c + δ) → x = c := by
        let R : Finset ℝ := S.erase c
        by_cases hR : R.Nonempty
        · obtain ⟨x₀, hx₀_R, hx₀_min⟩ := Finset.exists_min_image R (fun x ↦ |x - c|) hR
          have hx₀_ne : x₀ ≠ c := (Finset.mem_erase.mp hx₀_R).1
          have hgap : 0 < |x₀ - c| := abs_pos.mpr (sub_ne_zero.mpr hx₀_ne)
          let δ : ℝ := min (min (c - a) (b - c)) |x₀ - c| / 2
          have hδ_pos : 0 < δ := half_pos (lt_min (lt_min (by linarith) (by linarith)) hgap)
          have hδ_ca : δ < c - a := by
            have h1 : min (min (c - a) (b - c)) |x₀ - c| ≤ c - a :=
              (min_le_left _ _).trans (min_le_left _ _)
            dsimp [δ]; linarith
          have hδ_bc : δ < b - c := by
            have h1 : min (min (c - a) (b - c)) |x₀ - c| ≤ b - c :=
              (min_le_left _ _).trans (min_le_right _ _)
            dsimp [δ]; linarith
          have hδ_gap : δ < |x₀ - c| := by
            have h1 : min (min (c - a) (b - c)) |x₀ - c| ≤ |x₀ - c| := min_le_right _ _
            dsimp [δ]; linarith
          refine ⟨δ, hδ_pos, by linarith, by linarith, fun x hxS hxIcc ↦ ?_⟩
          by_contra hne
          have hxR : x ∈ R := Finset.mem_erase.mpr ⟨hne, hxS⟩
          have hle : |x₀ - c| ≤ |x - c| := hx₀_min x hxR
          have hle2 : |x - c| ≤ δ := abs_le.mpr ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩
          linarith
        · let δ : ℝ := min (c - a) (b - c) / 2
          have hδ_pos : 0 < δ := half_pos (lt_min (by linarith) (by linarith))
          have hδ_ca : δ < c - a := by
            have h1 : min (c - a) (b - c) ≤ c - a := min_le_left _ _
            dsimp [δ]; linarith
          have hδ_bc : δ < b - c := by
            have h1 : min (c - a) (b - c) ≤ b - c := min_le_right _ _
            dsimp [δ]; linarith
          refine ⟨δ, hδ_pos, by linarith, by linarith, fun x hxS _ ↦ ?_⟩
          by_contra hne
          exact hR ⟨x, Finset.mem_erase.mpr ⟨hne, hxS⟩⟩
      obtain ⟨δ, hδ_pos, ha_lt_cd, hcd_lt_b, hδ_iso⟩ := hδ_ex
      have hiso : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
          F.height p ∈ Set.Icc (c - δ) (c + δ) → F.height p = c := fun p hcrit hp ↦
        hδ_iso (F.height p) ((hmemS _).mpr ⟨p, hcrit, rfl⟩) hp
      obtain ⟨t₀, ht₀_mem, hcross⟩ := exists_crossing_criticalLevel F hF hδ_pos hiso
      have ht₀_lt_b : t₀ < b := lt_trans ht₀_mem.2 hcd_lt_b
      have hreg_top : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
          F.height p ∉ Set.Icc t₀ b := by
        intro p hcrit hp
        have hp_T : F.height p ∈ T :=
          Finset.mem_filter.mpr ⟨(hmemS _).mpr ⟨p, hcrit, rfl⟩,
            ⟨by linarith [ha_lt_c, ht₀_mem.1, hp.1], hp.2⟩⟩
        have hle_c : F.height p ≤ c := Finset.le_max' T _ hp_T
        linarith [ht₀_mem.1, hp.1]
      obtain ⟨ht₀_pc, h_tb_surj⟩ :=
        superlevelCompl_surjective_of_no_crit F ht₀_lt_b hreg_top hb_pc
      obtain ⟨hcd_pc, h_cdt₀_surj⟩ := hcross ht₀_pc
      have hcd_not_cv : c - δ ∉ F.height '' criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height := by
        intro hmem
        have heq := hδ_iso (c - δ) ((hmemS _).mpr hmem) ⟨le_rfl, by linarith⟩
        linarith
      have hssub : S.filter (· ∈ Set.Icc a (c - δ)) ⊂ T := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨hxS, hxIcc⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxS, ⟨hxIcc.1, by linarith [hxIcc.2, hc_lt_b]⟩⟩
        · have hc_mem : c ∈ S.filter (· ∈ Set.Icc a (c - δ)) := heq ▸ hc_T
          linarith [(Finset.mem_filter.mp hc_mem).2.2]
      have hcard_lt : (S.filter (· ∈ Set.Icc a (c - δ))).card ≤ n :=
        Nat.lt_succ_iff.mp ((Finset.card_lt_card hssub).trans_le hcard)
      obtain ⟨ha_pc, h_acd_surj⟩ := ih ha_lt_cd ha hcd_not_cv hcard_lt hcd_pc
      refine ⟨ha_pc, fun q₀ hq₀ ↦ ?_⟩
      have hcomp :
          ContinuousMap.inclusion (superlevelCompl_anti F hab.le) =
          (ContinuousMap.inclusion (superlevelCompl_anti F ha_lt_cd.le)).comp
            ((ContinuousMap.inclusion
              (superlevelCompl_anti F (by linarith [ht₀_mem.1] : c - δ ≤ t₀))).comp
              (ContinuousMap.inclusion (superlevelCompl_anti F ht₀_lt_b.le))) := rfl
      rw [hcomp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
      have hq₀_t₀ : q₀ ∈ superlevelCompl F t₀ := superlevelCompl_anti F ht₀_lt_b.le hq₀
      have hq₀_cd : q₀ ∈ superlevelCompl F (c - δ) :=
        superlevelCompl_anti F (by linarith [ht₀_mem.1]) hq₀_t₀
      exact (h_acd_surj q₀ hq₀_cd).comp ((h_cdt₀_surj q₀ hq₀_t₀).comp (h_tb_surj q₀ hq₀))

/-- For any smooth ribbon concordance `F : Concordance K₀ K₁` in `S³` and any regular values
`a < b` of `F.height` with `superlevelCompl F b` path-connected, `superlevelCompl F a` is
path-connected and the inclusion `superlevelCompl F b ⊆ superlevelCompl F a` induces a surjection
on fundamental groups at every basepoint in `superlevelCompl F b`. -/
theorem surjective_fundamentalGroup_map_superlevelCompl_of_isRibbonConcordance
    (F : Concordance K₀ K₁) (hF : F.IsRibbonConcordance) {a b : ℝ} (hab : a < b)
    (ha : IsRegularValue ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) F.height a)
    (hb : IsRegularValue ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) F.height b)
    (hb_pc : IsPathConnected (superlevelCompl F b)) :
    IsPathConnected (superlevelCompl F a) ∧
      ∀ (q₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (hq₀ : q₀ ∈ superlevelCompl F b),
        Function.Surjective
          (FundamentalGroup.map
            (ContinuousMap.inclusion (superlevelCompl_anti F hab.le)) ⟨q₀, hq₀⟩) := by
  classical
  rw [isRegularValue_iff_notMem_image_criticalPoints] at ha hb
  exact superlevelCompl_surjective_of_card_le F hF _ hab ha hb le_rfl hb_pc

/-- **Gordon's Ribbon Concordance Surjectivity Theorem** (proved unconditionally under standard
Lean axioms): for any smooth ribbon concordance `F : Concordance K₀ K₁` between knots in `S³`
and any basepoint `z₁ ∈ S³ \ K₁(S¹)`, the top boundary inclusion
`F.complInclTop : S³ \ K₁(S¹) ↪ F.compl` induces a surjective homomorphism on fundamental
groups. -/
theorem surjective_fundamentalGroup_map_complInclTop_of_isRibbonConcordance
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (F : Concordance K₀ K₁) (hF : F.IsRibbonConcordance)
    (z₁ : ↥((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Surjective (FundamentalGroup.map F.complInclTop z₁) := by
  have hreg_neg1 : IsRegularValue ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) F.height (-1) :=
    F.isRegularValue_height_of_nonpos (by norm_num)
  have hreg_one : IsRegularValue ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) F.height 1 :=
    F.isRegularValue_height_of_one_le le_rfl
  have hsurj :=
    (surjective_fundamentalGroup_map_superlevelCompl_of_isRibbonConcordance F hF
      (by norm_num : (-1 : ℝ) < 1) hreg_neg1 hreg_one
      (isPathConnected_superlevelCompl_one F)).2
      ((topSliceHomotopyEquiv F).toFun z₁).1 ((topSliceHomotopyEquiv F).toFun z₁).2
  exact surjective_complInclTop_of_superlevelCompl_negOne_one F z₁ hsurj

end MainInduction

end KnotTheory.Slice

end
