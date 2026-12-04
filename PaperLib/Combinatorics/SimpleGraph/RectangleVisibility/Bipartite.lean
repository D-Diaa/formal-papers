module

public import PaperLib.Combinatorics.SimpleGraph.RectangleVisibility.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Bipartite Visibility Bounds and Complete Bipartite Transparent Rectangle Visibility Graphs

Extremal bipartite visibility bounds and the complete classification of complete bipartite
transparent rectangle visibility graphs (TRVGs) and intersecting transparent rectangle visibility
graphs (ITRVGs):

1. **Horizontal and vertical sight finsets and disjoint-interval bipartite visibility bounds
   (`PaperLib.EuclideanGeometry.AxisAlignedRect`, `PaperLib.Real`)**: finite horizontal and
   vertical sight sets (`horizSightFinset`, `vertSightFinset`), left-endpoint sorting and
   index-sum injectivity bounding sight pairs between two pairwise non-seeing families by
   `p + q - 1` (`card_seesHoriz_pairs_le`, `card_seesVert_pairs_le`, `sum_horizSight_sub_le`,
   `sum_vertSight_sub_le`), and one-dimensional open-interval corollaries
   (`PaperLib.Real.card_inter_Ioo_pairs_le`, `PaperLib.Real.sum_card_inter_Ioo_sub_le`).
2. **Independent-set sight bounds, exclusive-or decomposition, and bipartite edge bounds
   (`PaperLib.SimpleGraph`)**: horizontal and vertical sight bounds across independent vertex sets
   in `ITRVGRep`, `InteriorDisjointTRVGRep`, and `TRVGRep`, the exclusive-or (`Xor`) decomposition
   of adjacency on interior-disjoint representations (`InteriorDisjointTRVGRep.adj_iff_xor`,
   `InteriorDisjointTRVGRep.card_adj_pairs_eq_add`), and the `2 |V| - 2` edge bound for nonempty
   finite bipartite ITRVGs and TRVGs (`IsITRVG.card_edgeFinset_le_of_isBipartite`,
   `IsTRVG.card_edgeFinset_le_of_isBipartite`).
3. **Classification of complete bipartite TRVGs and ITRVGs (`PaperLib.SimpleGraph`)**: explicit
   integer-coordinate closed-disjoint representations for `K_{2,q}` (`completeBipartiteTRVGRepTwo`)
   and `K_{3,4}` (`completeBipartiteTRVGRepThreeFour`), the converse edge-density obstruction
   `(p - 2)(q - 2) ≤ 2` for `p, q ≥ 3`, the complete characterization of `K_{p,q}` as a TRVG or
   ITRVG (`isTRVG_completeBipartiteGraph_iff`, `isTRVG_completeBipartiteGraph_iff_of_le`,
   `isITRVG_completeBipartiteGraph_iff`, `isITRVG_completeBipartiteGraph_iff_isTRVG`), and
   non-representability of `K_{3,5}` and `K_{4,4}`.

## Main declarations

* `PaperLib.EuclideanGeometry.AxisAlignedRect.horizSightFinset`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.vertSightFinset`
* `PaperLib.EuclideanGeometry.AxisAlignedRect.card_seesHoriz_pairs_le`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.sum_horizSight_sub_le`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.card_seesVert_pairs_le`,
  `PaperLib.EuclideanGeometry.AxisAlignedRect.sum_vertSight_sub_le`
* `PaperLib.Real.card_inter_Ioo_pairs_le`, `PaperLib.Real.sum_card_inter_Ioo_sub_le`
* `PaperLib.SimpleGraph.ITRVGRep.sum_horizSight_sub_le`,
  `PaperLib.SimpleGraph.ITRVGRep.sum_vertSight_sub_le`,
  `PaperLib.SimpleGraph.InteriorDisjointTRVGRep.sum_horizSight_sub_le`,
  `PaperLib.SimpleGraph.InteriorDisjointTRVGRep.sum_vertSight_sub_le`,
  `PaperLib.SimpleGraph.TRVGRep.sum_horizSight_sub_le`,
  `PaperLib.SimpleGraph.TRVGRep.sum_vertSight_sub_le`
* `PaperLib.SimpleGraph.InteriorDisjointTRVGRep.adj_iff_xor`,
  `PaperLib.SimpleGraph.InteriorDisjointTRVGRep.adj_iff_xor_of_disjoint`,
  `PaperLib.SimpleGraph.InteriorDisjointTRVGRep.card_adj_pairs_eq_add`,
  `PaperLib.SimpleGraph.TRVGRep.adj_iff_xor`,
  `PaperLib.SimpleGraph.TRVGRep.adj_iff_xor_of_disjoint`,
  `PaperLib.SimpleGraph.TRVGRep.card_adj_pairs_eq_add`
* `PaperLib.SimpleGraph.IsITRVG.card_edgeFinset_le_of_isBipartite`,
  `PaperLib.SimpleGraph.IsITRVG.natCast_card_edgeFinset_le_of_isBipartite`,
  `PaperLib.SimpleGraph.IsTRVG.card_edgeFinset_le_of_isBipartite`,
  `PaperLib.SimpleGraph.IsTRVG.natCast_card_edgeFinset_le_of_isBipartite`
* `PaperLib.SimpleGraph.completeBipartiteTRVGRepTwo`,
  `PaperLib.SimpleGraph.completeBipartiteTRVGRepThreeFour`,
  `PaperLib.SimpleGraph.isTRVG_completeBipartiteGraph_iff`,
  `PaperLib.SimpleGraph.isTRVG_completeBipartiteGraph_iff_of_le`,
  `PaperLib.SimpleGraph.isITRVG_completeBipartiteGraph_iff`,
  `PaperLib.SimpleGraph.isITRVG_completeBipartiteGraph_iff_isTRVG`

## References

* A. M. Dean and J. P. Hutchinson, *Rectangle-visibility representations of bipartite graphs*,
  Discrete Appl. Math. **75** (1997), 9–25, `doi:10.1016/s0166-218x(96)00029-7`.
* J. P. Hutchinson, T. Shermer, and A. Vince, *On representations of some thickness-two graphs*,
  Comput. Geom. **13** (1999), 161–171, `doi:10.1016/s0925-7721(99)00018-8`.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  `doi:10.1007/978-1-4613-0039-7`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
-/

public section

namespace PaperLib

private lemma sum_natCard_subtype_eq {ι κ : Type*} [Fintype ι] [Finite κ] (P : ι → κ → Prop) :
    ∑ i : ι, Nat.card {j : κ // P i j} = Nat.card {p : ι × κ // P p.1 p.2} := by
  classical
  cases nonempty_fintype κ
  have heq : Nat.card {p : ι × κ // P p.1 p.2} = Nat.card (Σ i : ι, {j : κ // P i j}) :=
    Nat.card_congr
      { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, ⟨j, h⟩⟩
        invFun := fun ⟨i, ⟨j, h⟩⟩ ↦ ⟨⟨i, j⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.card_eq_fintype_card]

namespace EuclideanGeometry.AxisAlignedRect

/-! ### Finite horizontal and vertical sight finsets -/

section SightFinset

variable {α : Type*}

/-- Subset of `B : Finset α` whose assigned rectangles `rect b` are horizontally seen by `R`. -/
@[expose] noncomputable def horizSightFinset (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) : Finset α := by
  classical exact B.filter fun b ↦ R.SeesHoriz (rect b)

theorem horizSightFinset_def (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) :
    R.horizSightFinset B rect =
      @Finset.filter α (fun b ↦ R.SeesHoriz (rect b)) (Classical.decPred _) B := rfl

@[simp, grind =] theorem mem_horizSightFinset {R : AxisAlignedRect} {B : Finset α}
    {rect : α → AxisAlignedRect} {b : α} :
    b ∈ R.horizSightFinset B rect ↔ b ∈ B ∧ R.SeesHoriz (rect b) := by
  classical simp [horizSightFinset_def]

/-- `R.horizSightFinset B rect` is contained in `B`. -/
theorem horizSightFinset_subset (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) : R.horizSightFinset B rect ⊆ B :=
  fun _ hb ↦ (mem_horizSightFinset.mp hb).1

/-- Cardinality of `R.horizSightFinset B rect` as the subtype cardinality of elements in `B`
seen horizontally by `R`. -/
theorem card_horizSightFinset (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) :
    (R.horizSightFinset B rect).card = Nat.card {b : B // R.SeesHoriz (rect b)} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨b, hb⟩ ↦
        have h := mem_horizSightFinset.mp hb
        ⟨⟨b, h.1⟩, h.2⟩
      invFun := fun ⟨⟨b, hbB⟩, hs⟩ ↦ ⟨b, mem_horizSightFinset.mpr ⟨hbB, hs⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- Subset of `B : Finset α` whose assigned rectangles `rect b` are vertically seen by `R`. -/
@[expose] noncomputable def vertSightFinset (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) : Finset α := by
  classical exact B.filter fun b ↦ R.SeesVert (rect b)

theorem vertSightFinset_def (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) :
    R.vertSightFinset B rect =
      @Finset.filter α (fun b ↦ R.SeesVert (rect b)) (Classical.decPred _) B := rfl

@[simp, grind =] theorem mem_vertSightFinset {R : AxisAlignedRect} {B : Finset α}
    {rect : α → AxisAlignedRect} {b : α} :
    b ∈ R.vertSightFinset B rect ↔ b ∈ B ∧ R.SeesVert (rect b) := by
  classical simp [vertSightFinset_def]

/-- `R.vertSightFinset B rect` is contained in `B`. -/
theorem vertSightFinset_subset (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) : R.vertSightFinset B rect ⊆ B :=
  fun _ hb ↦ (mem_vertSightFinset.mp hb).1

/-- Cardinality of `R.vertSightFinset B rect` as the subtype cardinality of elements in `B`
seen vertically by `R`. -/
theorem card_vertSightFinset (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) :
    (R.vertSightFinset B rect).card = Nat.card {b : B // R.SeesVert (rect b)} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨b, hb⟩ ↦
        have h := mem_vertSightFinset.mp hb
        ⟨⟨b, h.1⟩, h.2⟩
      invFun := fun ⟨⟨b, hbB⟩, hs⟩ ↦ ⟨b, mem_vertSightFinset.mpr ⟨hbB, hs⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

@[simp] theorem vertSightFinset_swapAxes (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) :
    R.swapAxes.vertSightFinset B (fun b ↦ (rect b).swapAxes) = R.horizSightFinset B rect := by
  ext b; simp

@[simp] theorem horizSightFinset_swapAxes (R : AxisAlignedRect) (B : Finset α)
    (rect : α → AxisAlignedRect) :
    R.swapAxes.horizSightFinset B (fun b ↦ (rect b).swapAxes) = R.vertSightFinset B rect := by
  ext b; simp

/-- If `R.openSet` is disjoint from `(rect b).openSet` for every `b ∈ B`, then the vertical and
horizontal sight subsets of `B` from `R` are disjoint. -/
theorem disjoint_vertSightFinset_horizSightFinset {R : AxisAlignedRect} {B : Finset α}
    {rect : α → AxisAlignedRect} (hdisj : ∀ b ∈ B, Disjoint R.openSet (rect b).openSet) :
    Disjoint (R.vertSightFinset B rect) (R.horizSightFinset B rect) :=
  Finset.disjoint_left.mpr fun b hbv hbh ↦
    not_seesVert_and_seesHoriz_of_disjoint_openSet (hdisj b (mem_vertSightFinset.mp hbv).1)
      ⟨(mem_vertSightFinset.mp hbv).2, (mem_horizSightFinset.mp hbh).2⟩

end SightFinset

/-! ### Disjoint-interval bipartite visibility bounds -/

private lemma exists_equiv_fin_y₂_le_y₁ {ι : Type*} [Fintype ι] {I : ι → AxisAlignedRect}
    (hI : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).SeesHoriz (I i₂)) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ {a b : Fin (Fintype.card ι)},
      a < b → (I (e a)).y₂ ≤ (I (e b)).y₁ := by
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℝ := fun a ↦ (I (e₀ a)).y₁
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort f
  refine ⟨σ.trans e₀, fun {a b} hab ↦ ?_⟩
  have hmono : (f ∘ σ) a ≤ (f ∘ σ) b := Tuple.monotone_sort f hab.le
  dsimp only [Function.comp_apply, f] at hmono
  have hne : e₀ (σ a) ≠ e₀ (σ b) := (σ.trans e₀).injective.ne hab.ne
  rcases not_seesHoriz_iff.mp (hI hne) with hle | hge
  · exact hle
  · linarith [(I (e₀ (σ b))).y₁_lt_y₂]

private lemma not_seesHoriz_of_index_sum_eq {p q : ℕ} {I' : Fin p → AxisAlignedRect}
    {J' : Fin q → AxisAlignedRect}
    (heI : ∀ {a b : Fin p}, a < b → (I' a).y₂ ≤ (I' b).y₁)
    (heJ : ∀ {c d : Fin q}, c < d → (J' c).y₂ ≤ (J' d).y₁)
    {a₁ a₂ : Fin p} {c₁ c₂ : Fin q}
    (h₁ : (I' a₁).SeesHoriz (J' c₁)) (h₂ : (I' a₂).SeesHoriz (J' c₂))
    (hsum : (a₁ : ℕ) + (c₁ : ℕ) = (a₂ : ℕ) + (c₂ : ℕ)) (ha : a₁ < a₂) : False := by
  have hc : c₂ < c₁ := Fin.lt_def.mpr (by have := Fin.lt_def.mp ha; omega)
  have hyI : (I' a₁).y₂ ≤ (I' a₂).y₁ := heI ha
  have hyJ : (J' c₂).y₂ ≤ (J' c₁).y₁ := heJ hc
  have hs₁ : (J' c₁).y₁ < (I' a₁).y₂ :=
    (max_lt_iff.mp ((seesHoriz_iff_max_lt_min.mp h₁).trans_le (min_le_left _ _))).2
  have hs₂ : (I' a₂).y₁ < (J' c₂).y₂ :=
    (max_lt_iff.mp ((seesHoriz_iff_max_lt_min.mp h₂).trans_le (min_le_right _ _))).1
  linarith

/-- **Disjoint-interval bipartite horizontal visibility bound**: for two finite nonempty families
`I : ι → AxisAlignedRect` and `J : κ → AxisAlignedRect` each pairwise horizontally non-seeing, at
most `Fintype.card ι + Fintype.card κ - 1` pairs `(i, j) : ι × κ` see each other horizontally. -/
theorem card_seesHoriz_pairs_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {I : ι → AxisAlignedRect} {J : κ → AxisAlignedRect}
    (hI : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).SeesHoriz (I i₂))
    (hJ : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).SeesHoriz (J j₂)) :
    Nat.card {p : ι × κ // (I p.1).SeesHoriz (J p.2)} ≤ Fintype.card ι + Fintype.card κ - 1 := by
  set p := Fintype.card ι
  set q := Fintype.card κ
  have hp : 0 < p := Fintype.card_pos
  have hq : 0 < q := Fintype.card_pos
  obtain ⟨eI, heI⟩ := exists_equiv_fin_y₂_le_y₁ hI
  obtain ⟨eJ, heJ⟩ := exists_equiv_fin_y₂_le_y₁ hJ
  let M := {x : Fin p × Fin q // (I (eI x.1)).SeesHoriz (J (eJ x.2))}
  have hcard : Nat.card {x : ι × κ // (I x.1).SeesHoriz (J x.2)} = Nat.card M :=
    Nat.card_congr
      { toFun := fun ⟨⟨i, j⟩, h⟩ ↦
          ⟨(eI.symm i, eJ.symm j), by simpa only [Equiv.apply_symm_apply] using h⟩
        invFun := fun ⟨⟨a, c⟩, h⟩ ↦ ⟨(eI a, eJ c), h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  let Φ : M → Fin (p + q - 1) := fun ⟨⟨a, c⟩, _⟩ ↦ ⟨(a : ℕ) + (c : ℕ), by omega⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨⟨a₁, c₁⟩, h₁⟩ ⟨⟨a₂, c₂⟩, h₂⟩ heq
    have hsum : (a₁ : ℕ) + (c₁ : ℕ) = (a₂ : ℕ) + (c₂ : ℕ) := congrArg Fin.val heq
    rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
    · exact False.elim (not_seesHoriz_of_index_sum_eq heI heJ h₁ h₂ hsum ha)
    · have hc : c₁ = c₂ := Fin.ext (by omega)
      subst hc; rfl
    · exact False.elim (not_seesHoriz_of_index_sum_eq heI heJ h₂ h₁ hsum.symm ha)
  rw [hcard, ← Nat.card_fin (p + q - 1)]
  exact Nat.card_le_card_of_injective Φ hΦ

/-- **Horizontal sight-sum bound**: for a finite nonempty family `I : ι → AxisAlignedRect` and an
arbitrary finite family `J : κ → AxisAlignedRect` each pairwise horizontally non-seeing,
`(∑ i, α_i) - (|ι| - 1) ≤ |κ|`, where `α_i` is the number of `j : κ` horizontally seen by `I i`. -/
theorem sum_horizSight_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {I : ι → AxisAlignedRect} {J : κ → AxisAlignedRect}
    (hI : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).SeesHoriz (I i₂))
    (hJ : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).SeesHoriz (J j₂)) :
    (∑ i : ι, (Nat.card {j : κ // (I i).SeesHoriz (J j)} : ℤ)) - (Fintype.card ι - 1 : ℤ) ≤
      Fintype.card κ := by
  classical
  have hp : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [← Nat.cast_sum, sum_natCard_subtype_eq]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hzero : Nat.card {p : ι × κ // (I p.1).SeesHoriz (J p.2)} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    have hκ0 : Fintype.card κ = 0 := Fintype.card_eq_zero
    rw [hzero, hκ0]; omega
  · have hq : 1 ≤ Fintype.card κ := Fintype.card_pos
    have hle := card_seesHoriz_pairs_le hI hJ
    omega

/-- **Disjoint-interval bipartite vertical visibility bound**: for two finite nonempty families
`I : ι → AxisAlignedRect` and `J : κ → AxisAlignedRect` each pairwise vertically non-seeing, at
most `Fintype.card ι + Fintype.card κ - 1` pairs `(i, j) : ι × κ` see each other vertically. -/
theorem card_seesVert_pairs_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {I : ι → AxisAlignedRect} {J : κ → AxisAlignedRect}
    (hI : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).SeesVert (I i₂))
    (hJ : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).SeesVert (J j₂)) :
    Nat.card {p : ι × κ // (I p.1).SeesVert (J p.2)} ≤ Fintype.card ι + Fintype.card κ - 1 := by
  have hI' : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).swapAxes.SeesHoriz (I i₂).swapAxes := by
    intro i₁ i₂ hne; rw [seesHoriz_swapAxes]; exact hI hne
  have hJ' : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).swapAxes.SeesHoriz (J j₂).swapAxes := by
    intro j₁ j₂ hne; rw [seesHoriz_swapAxes]; exact hJ hne
  simpa only [seesHoriz_swapAxes] using
    card_seesHoriz_pairs_le (I := fun i ↦ (I i).swapAxes) (J := fun j ↦ (J j).swapAxes) hI' hJ'

/-- **Vertical sight-sum bound**: for a finite nonempty family `I : ι → AxisAlignedRect` and an
arbitrary finite family `J : κ → AxisAlignedRect` each pairwise vertically non-seeing,
`(∑ i, α_i) - (|ι| - 1) ≤ |κ|`, where `α_i` is the number of `j : κ` vertically seen by `I i`. -/
theorem sum_vertSight_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {I : ι → AxisAlignedRect} {J : κ → AxisAlignedRect}
    (hI : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).SeesVert (I i₂))
    (hJ : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).SeesVert (J j₂)) :
    (∑ i : ι, (Nat.card {j : κ // (I i).SeesVert (J j)} : ℤ)) - (Fintype.card ι - 1 : ℤ) ≤
      Fintype.card κ := by
  have hI' : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).swapAxes.SeesHoriz (I i₂).swapAxes := by
    intro i₁ i₂ hne; rw [seesHoriz_swapAxes]; exact hI hne
  have hJ' : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).swapAxes.SeesHoriz (J j₂).swapAxes := by
    intro j₁ j₂ hne; rw [seesHoriz_swapAxes]; exact hJ hne
  simpa only [seesHoriz_swapAxes] using
    sum_horizSight_sub_le (I := fun i ↦ (I i).swapAxes) (J := fun j ↦ (J j).swapAxes) hI' hJ'

end EuclideanGeometry.AxisAlignedRect

namespace Real

open PaperLib.EuclideanGeometry

/-- **One-dimensional disjoint open-interval intersection bound**: for two finite nonempty families
of pairwise disjoint nonempty open intervals `(a i, b i)` (`i : ι`) and `(c j, d j)` (`j : κ`), at
most `Fintype.card ι + Fintype.card κ - 1` pairs `(i, j)` have nonempty intersection. -/
theorem card_inter_Ioo_pairs_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {a b : ι → ℝ} {c d : κ → ℝ} (hab : ∀ i, a i < b i) (hcd : ∀ j, c j < d j)
    (hI : Pairwise fun i₁ i₂ ↦ Disjoint (Set.Ioo (a i₁) (b i₁)) (Set.Ioo (a i₂) (b i₂)))
    (hJ : Pairwise fun j₁ j₂ ↦ Disjoint (Set.Ioo (c j₁) (d j₁)) (Set.Ioo (c j₂) (d j₂))) :
    Nat.card {p : ι × κ // (Set.Ioo (a p.1) (b p.1) ∩ Set.Ioo (c p.2) (d p.2)).Nonempty} ≤
      Fintype.card ι + Fintype.card κ - 1 := by
  let I : ι → AxisAlignedRect := fun i ↦ ⟨0, 1, a i, b i, zero_lt_one, hab i⟩
  let J : κ → AxisAlignedRect := fun j ↦ ⟨0, 1, c j, d j, zero_lt_one, hcd j⟩
  have hIJ : ∀ (i : ι) (j : κ),
      (Set.Ioo (a i) (b i) ∩ Set.Ioo (c j) (d j)).Nonempty ↔ (I i).SeesHoriz (J j) := by
    intro i j
    rw [AxisAlignedRect.seesHoriz_def, AxisAlignedRect.yIoo_def, AxisAlignedRect.yIoo_def]
  have hI' : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).SeesHoriz (I i₂) := by
    intro i₁ i₂ hne
    rw [AxisAlignedRect.seesHoriz_def, AxisAlignedRect.yIoo_def, AxisAlignedRect.yIoo_def]
    exact Set.disjoint_iff_inter_eq_empty.mp (hI hne) ▸ Set.not_nonempty_empty
  have hJ' : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).SeesHoriz (J j₂) := by
    intro j₁ j₂ hne
    rw [AxisAlignedRect.seesHoriz_def, AxisAlignedRect.yIoo_def, AxisAlignedRect.yIoo_def]
    exact Set.disjoint_iff_inter_eq_empty.mp (hJ hne) ▸ Set.not_nonempty_empty
  have hcard :
      Nat.card {p : ι × κ // (Set.Ioo (a p.1) (b p.1) ∩ Set.Ioo (c p.2) (d p.2)).Nonempty} =
        Nat.card {p : ι × κ // (I p.1).SeesHoriz (J p.2)} :=
    Nat.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, (hIJ p.1 p.2).mp hp⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, (hIJ p.1 p.2).mpr hp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard]
  exact AxisAlignedRect.card_seesHoriz_pairs_le hI' hJ'

/-- **One-dimensional disjoint open-interval sight-sum bound**: for a finite nonempty family of
pairwise disjoint nonempty open intervals `(a i, b i)` (`i : ι`) and any finite family of pairwise
disjoint nonempty open intervals `(c j, d j)` (`j : κ`), the number of intersecting pairs minus
`(|ι| - 1)` is at most `|κ|`. -/
theorem sum_card_inter_Ioo_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {a b : ι → ℝ} {c d : κ → ℝ} (hab : ∀ i, a i < b i) (hcd : ∀ j, c j < d j)
    (hI : Pairwise fun i₁ i₂ ↦ Disjoint (Set.Ioo (a i₁) (b i₁)) (Set.Ioo (a i₂) (b i₂)))
    (hJ : Pairwise fun j₁ j₂ ↦ Disjoint (Set.Ioo (c j₁) (d j₁)) (Set.Ioo (c j₂) (d j₂))) :
    (∑ i : ι, (Nat.card {j : κ //
        (Set.Ioo (a i) (b i) ∩ Set.Ioo (c j) (d j)).Nonempty} : ℤ)) -
      (Fintype.card ι - 1 : ℤ) ≤ Fintype.card κ := by
  let I : ι → AxisAlignedRect := fun i ↦ ⟨0, 1, a i, b i, zero_lt_one, hab i⟩
  let J : κ → AxisAlignedRect := fun j ↦ ⟨0, 1, c j, d j, zero_lt_one, hcd j⟩
  have hIJ : ∀ (i : ι) (j : κ),
      (Set.Ioo (a i) (b i) ∩ Set.Ioo (c j) (d j)).Nonempty ↔ (I i).SeesHoriz (J j) := by
    intro i j
    rw [AxisAlignedRect.seesHoriz_def, AxisAlignedRect.yIoo_def, AxisAlignedRect.yIoo_def]
  have hI' : Pairwise fun i₁ i₂ ↦ ¬ (I i₁).SeesHoriz (I i₂) := by
    intro i₁ i₂ hne
    rw [AxisAlignedRect.seesHoriz_def, AxisAlignedRect.yIoo_def, AxisAlignedRect.yIoo_def]
    exact Set.disjoint_iff_inter_eq_empty.mp (hI hne) ▸ Set.not_nonempty_empty
  have hJ' : Pairwise fun j₁ j₂ ↦ ¬ (J j₁).SeesHoriz (J j₂) := by
    intro j₁ j₂ hne
    rw [AxisAlignedRect.seesHoriz_def, AxisAlignedRect.yIoo_def, AxisAlignedRect.yIoo_def]
    exact Set.disjoint_iff_inter_eq_empty.mp (hJ hne) ▸ Set.not_nonempty_empty
  have hsum : (∑ i : ι, (Nat.card {j : κ //
        (Set.Ioo (a i) (b i) ∩ Set.Ioo (c j) (d j)).Nonempty} : ℤ)) =
      ∑ i : ι, (Nat.card {j : κ // (I i).SeesHoriz (J j)} : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hc : Nat.card {j : κ // (Set.Ioo (a i) (b i) ∩ Set.Ioo (c j) (d j)).Nonempty} =
          Nat.card {j : κ // (I i).SeesHoriz (J j)} :=
        Nat.card_congr
          { toFun := fun ⟨j, hj⟩ ↦ ⟨j, (hIJ i j).mp hj⟩
            invFun := fun ⟨j, hj⟩ ↦ ⟨j, (hIJ i j).mpr hj⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [hc]
  rw [hsum]
  exact AxisAlignedRect.sum_horizSight_sub_le hI' hJ'

end Real

namespace SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanGeometry

/-! ### Independent-set sight bounds and exclusive-or visibility decomposition -/

/-- Forgetful map from an open-interior-disjoint `InteriorDisjointTRVGRep` to an unrestricted
`ITRVGRep`. -/
@[expose] def InteriorDisjointTRVGRep.toITRVGRep {V : Type*} {G : SimpleGraph V}
    (R : InteriorDisjointTRVGRep G) : ITRVGRep G :=
  ⟨R.rect, R.adj_iff⟩

@[simp, grind =] theorem InteriorDisjointTRVGRep.toITRVGRep_rect {V : Type*} {G : SimpleGraph V}
    (R : InteriorDisjointTRVGRep G) : R.toITRVGRep.rect = R.rect := rfl

private lemma pairwise_not_sees_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    (R : ITRVGRep G) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (Pairwise fun u v : S ↦ ¬ (R.rect u).SeesHoriz (R.rect v)) ∧
      (Pairwise fun u v : S ↦ ¬ (R.rect u).SeesVert (R.rect v)) := by
  have hind := G.isIndepSet_iff.mp hS
  refine ⟨fun u v huv hh ↦ ?_, fun u v huv hv ↦ ?_⟩
  · have hne : (u : V) ≠ (v : V) := mt Subtype.ext huv
    exact hind u.2 v.2 hne ((R.adj_iff hne).mpr (AxisAlignedRect.sees_def _ _ |>.mpr (Or.inr hh)))
  · have hne : (u : V) ≠ (v : V) := mt Subtype.ext huv
    exact hind u.2 v.2 hne ((R.adj_iff hne).mpr (AxisAlignedRect.sees_def _ _ |>.mpr (Or.inl hv)))

/-- **Horizontal sight bound on independent sets (`ITRVGRep`)**: for independent finite vertex sets
`A` (`A.Nonempty`) and `B`, `(∑ a ∈ A, α_a^hor) - (A.card - 1) ≤ B.card`. -/
theorem ITRVGRep.sum_horizSight_sub_le {V : Type*} {G : SimpleGraph V} (R : ITRVGRep G)
    {A B : Finset V} (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAne : A.Nonempty) :
    (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)} : ℤ)) -
      (A.card - 1 : ℤ) ≤ B.card := by
  have : Nonempty A := hAne.coe_sort
  have h := AxisAlignedRect.sum_horizSight_sub_le
    (I := fun a : A ↦ R.rect a) (J := fun b : B ↦ R.rect b)
    (pairwise_not_sees_of_isIndepSet R hA).1 (pairwise_not_sees_of_isIndepSet R hB).1
  rw [Fintype.card_coe, Fintype.card_coe,
    Finset.sum_coe_sort A (fun a ↦ (Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)} : ℤ))] at h
  exact h

/-- **Vertical sight bound on independent sets (`ITRVGRep`)**: for independent finite vertex sets
`A` (`A.Nonempty`) and `B`, `(∑ a ∈ A, α_a^ver) - (A.card - 1) ≤ B.card`. -/
theorem ITRVGRep.sum_vertSight_sub_le {V : Type*} {G : SimpleGraph V} (R : ITRVGRep G)
    {A B : Finset V} (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAne : A.Nonempty) :
    (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesVert (R.rect b)} : ℤ)) -
      (A.card - 1 : ℤ) ≤ B.card := by
  have : Nonempty A := hAne.coe_sort
  have h := AxisAlignedRect.sum_vertSight_sub_le
    (I := fun a : A ↦ R.rect a) (J := fun b : B ↦ R.rect b)
    (pairwise_not_sees_of_isIndepSet R hA).2 (pairwise_not_sees_of_isIndepSet R hB).2
  rw [Fintype.card_coe, Fintype.card_coe,
    Finset.sum_coe_sort A (fun a ↦ (Nat.card {b : B // (R.rect a).SeesVert (R.rect b)} : ℤ))] at h
  exact h

/-- **Horizontal sight bound on independent sets (`InteriorDisjointTRVGRep`)**. -/
theorem InteriorDisjointTRVGRep.sum_horizSight_sub_le {V : Type*} {G : SimpleGraph V}
    (R : InteriorDisjointTRVGRep G) {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) (hAne : A.Nonempty) :
    (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)} : ℤ)) -
      (A.card - 1 : ℤ) ≤ B.card :=
  R.toITRVGRep.sum_horizSight_sub_le hA hB hAne

/-- **Vertical sight bound on independent sets (`InteriorDisjointTRVGRep`)**. -/
theorem InteriorDisjointTRVGRep.sum_vertSight_sub_le {V : Type*} {G : SimpleGraph V}
    (R : InteriorDisjointTRVGRep G) {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) (hAne : A.Nonempty) :
    (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesVert (R.rect b)} : ℤ)) -
      (A.card - 1 : ℤ) ≤ B.card :=
  R.toITRVGRep.sum_vertSight_sub_le hA hB hAne

/-- **Horizontal sight bound on independent sets (`TRVGRep`)**. -/
theorem TRVGRep.sum_horizSight_sub_le {V : Type*} {G : SimpleGraph V} (R : TRVGRep G)
    {A B : Finset V} (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAne : A.Nonempty) :
    (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)} : ℤ)) -
      (A.card - 1 : ℤ) ≤ B.card :=
  R.toITRVGRep.sum_horizSight_sub_le hA hB hAne

/-- **Vertical sight bound on independent sets (`TRVGRep`)**. -/
theorem TRVGRep.sum_vertSight_sub_le {V : Type*} {G : SimpleGraph V} (R : TRVGRep G)
    {A B : Finset V} (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAne : A.Nonempty) :
    (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesVert (R.rect b)} : ℤ)) -
      (A.card - 1 : ℤ) ≤ B.card :=
  R.toITRVGRep.sum_vertSight_sub_le hA hB hAne

/-- In an interior-disjoint TRVG representation, two distinct vertices are adjacent iff their
rectangles see each other either horizontally or vertically, but not both (`Xor`). -/
theorem InteriorDisjointTRVGRep.adj_iff_xor {V : Type*} {G : SimpleGraph V}
    (R : InteriorDisjointTRVGRep G) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ Xor ((R.rect u).SeesHoriz (R.rect v)) ((R.rect u).SeesVert (R.rect v)) := by
  have hnot := AxisAlignedRect.not_seesVert_and_seesHoriz_of_disjoint_openSet
    (R.pairwise_disjoint_openSet huv)
  rw [R.adj_iff huv, AxisAlignedRect.sees_def, Xor]
  tauto

/-- For disjoint vertex sets `A` and `B` in an interior-disjoint TRVG representation, `a ∈ A` and
`b ∈ B` are adjacent iff `(R.rect a)` sees `(R.rect b)` either horizontally or vertically
(`Xor`). -/
theorem InteriorDisjointTRVGRep.adj_iff_xor_of_disjoint {V : Type*} {G : SimpleGraph V}
    (R : InteriorDisjointTRVGRep G) {A B : Finset V} (hdisj : Disjoint A B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    G.Adj a b ↔ Xor ((R.rect a).SeesHoriz (R.rect b)) ((R.rect a).SeesVert (R.rect b)) :=
  R.adj_iff_xor fun hab ↦ Finset.disjoint_left.mp hdisj ha (hab ▸ hb)

/-- In a closed-disjoint TRVG representation, two distinct vertices are adjacent iff their
rectangles see each other either horizontally or vertically, but not both (`Xor`). -/
theorem TRVGRep.adj_iff_xor {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ Xor ((R.rect u).SeesHoriz (R.rect v)) ((R.rect u).SeesVert (R.rect v)) :=
  R.toInteriorDisjointTRVGRep.adj_iff_xor huv

/-- For disjoint vertex sets `A` and `B` in a closed-disjoint TRVG representation, `a ∈ A` and
`b ∈ B` are adjacent iff `(R.rect a)` sees `(R.rect b)` either horizontally or vertically
(`Xor`). -/
theorem TRVGRep.adj_iff_xor_of_disjoint {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) {A B : Finset V} (hdisj : Disjoint A B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    G.Adj a b ↔ Xor ((R.rect a).SeesHoriz (R.rect b)) ((R.rect a).SeesVert (R.rect b)) :=
  R.toInteriorDisjointTRVGRep.adj_iff_xor_of_disjoint hdisj ha hb

private lemma filter_adj_eq_union_sightFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (R : ITRVGRep G) {A B : Finset V} (hdisj : Disjoint A B) {a : V} (ha : a ∈ A)
    [DecidablePred (G.Adj a)] :
    B.filter (G.Adj a) =
      (R.rect a).horizSightFinset B R.rect ∪ (R.rect a).vertSightFinset B R.rect := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_union, AxisAlignedRect.mem_horizSightFinset,
    AxisAlignedRect.mem_vertSightFinset]
  have hne_of : b ∈ B → a ≠ b := fun hbB hab ↦ Finset.disjoint_left.mp hdisj ha (hab ▸ hbB)
  refine ⟨fun ⟨hbB, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact ((AxisAlignedRect.sees_def _ _).mp ((R.adj_iff (hne_of hbB)).mp hadj)).elim
      (fun hv ↦ Or.inr ⟨hbB, hv⟩) (fun hh ↦ Or.inl ⟨hbB, hh⟩)
  · exact h.elim
      (fun ⟨hbB, hh⟩ ↦ ⟨hbB, (R.adj_iff (hne_of hbB)).mpr
        ((AxisAlignedRect.sees_def _ _).mpr (Or.inr hh))⟩)
      (fun ⟨hbB, hv⟩ ↦ ⟨hbB, (R.adj_iff (hne_of hbB)).mpr
        ((AxisAlignedRect.sees_def _ _).mpr (Or.inl hv))⟩)

private lemma natCard_subtype_eq_card_filter {V : Type*} (B : Finset V) (P : V → Prop)
    [DecidablePred P] : Nat.card {b : B // P b.1} = (B.filter P).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨⟨b, hbB⟩, hp⟩ ↦ ⟨b, Finset.mem_filter.mpr ⟨hbB, hp⟩⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, (Finset.mem_filter.mp hb).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For disjoint vertex sets `A` and `B` in an `ITRVGRep`, the number of adjacent pairs in `A × B`
is at most the sum of horizontal and vertical sight counts between `A` and `B`. -/
theorem ITRVGRep.card_adj_pairs_le_add {V : Type*} {G : SimpleGraph V} (R : ITRVGRep G)
    {A B : Finset V} (hdisj : Disjoint A B) :
    Nat.card {p : A × B // G.Adj p.1.1 p.2.1} ≤
      (∑ a ∈ A, Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)}) +
        (∑ a ∈ A, Nat.card {b : B // (R.rect a).SeesVert (R.rect b)}) := by
  classical
  rw [← sum_natCard_subtype_eq (fun (a : A) (b : B) ↦ G.Adj a.1 b.1),
    Finset.sum_coe_sort A (fun a ↦ Nat.card {b : B // G.Adj a b.1}), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [← AxisAlignedRect.card_horizSightFinset, ← AxisAlignedRect.card_vertSightFinset,
    natCard_subtype_eq_card_filter, filter_adj_eq_union_sightFinset R hdisj ha]
  exact Finset.card_union_le _ _

/-- **Exclusive-or cross-edge identity (`InteriorDisjointTRVGRep`)**: for disjoint vertex sets
`A` and `B`, the number of edges joining `A` to `B` equals the sum of horizontal and vertical
sight counts between `A` and `B`. -/
theorem InteriorDisjointTRVGRep.card_adj_pairs_eq_add {V : Type*} {G : SimpleGraph V}
    (R : InteriorDisjointTRVGRep G) {A B : Finset V} (hdisj : Disjoint A B) :
    Nat.card {p : A × B // G.Adj p.1.1 p.2.1} =
      (∑ a ∈ A, Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)}) +
        (∑ a ∈ A, Nat.card {b : B // (R.rect a).SeesVert (R.rect b)}) := by
  classical
  rw [← sum_natCard_subtype_eq (fun (a : A) (b : B) ↦ G.Adj a.1 b.1),
    Finset.sum_coe_sort A (fun a ↦ Nat.card {b : B // G.Adj a b.1}), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdisj_vh :
      Disjoint ((R.rect a).horizSightFinset B R.rect) ((R.rect a).vertSightFinset B R.rect) :=
    (AxisAlignedRect.disjoint_vertSightFinset_horizSightFinset fun b hbB ↦
      @R.pairwise_disjoint_openSet a b fun hab ↦
        Finset.disjoint_left.mp hdisj ha (hab ▸ hbB)).symm
  rw [← AxisAlignedRect.card_horizSightFinset, ← AxisAlignedRect.card_vertSightFinset,
    ← Finset.card_union_of_disjoint hdisj_vh, natCard_subtype_eq_card_filter,
    filter_adj_eq_union_sightFinset R.toITRVGRep hdisj ha]
  rfl

/-- **Exclusive-or cross-edge identity (`TRVGRep`)**: for disjoint vertex sets `A` and `B`, the
number of edges joining `A` to `B` equals the sum of horizontal and vertical sight counts between
`A` and `B`. -/
theorem TRVGRep.card_adj_pairs_eq_add {V : Type*} {G : SimpleGraph V}
    (R : TRVGRep G) {A B : Finset V} (hdisj : Disjoint A B) :
    Nat.card {p : A × B // G.Adj p.1.1 p.2.1} =
      (∑ a ∈ A, Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)}) +
        (∑ a ∈ A, Nat.card {b : B // (R.rect a).SeesVert (R.rect b)}) :=
  R.toInteriorDisjointTRVGRep.card_adj_pairs_eq_add hdisj

/-! ### Bipartite TRVG and ITRVG edge bounds -/

/-- **Bipartite ITRVG integer edge bound**: every nonempty finite bipartite ITRVG `G` (`|V| ≥ 1`)
satisfies `(|E(G)| : ℤ) ≤ 2 |V(G)| - 2`. -/
theorem IsITRVG.natCast_card_edgeFinset_le_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsITRVG G) (hbip : G.IsBipartite)
    (hcard : 1 ≤ Fintype.card V) :
    (G.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) - 2 := by
  classical
  obtain ⟨c⟩ := hbip
  obtain ⟨R⟩ := isITRVG_def G |>.mp hG
  let A : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    have h0 := (Finset.mem_filter.mp hvA).2
    have h1 := (Finset.mem_filter.mp hvB).2
    exact absurd (h0.symm.trans h1) (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases c v with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hcardAB : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hAind : G.IsIndepSet (A : Set V) := G.isIndepSet_iff.mpr fun u hu v hv _ hadj ↦
    c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hBind : G.IsIndepSet (B : Set V) := G.isIndepSet_iff.mpr fun u hu v hv _ hadj ↦
    c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hbw : G.IsBipartiteWith (A : Set V) (B : Set V) :=
    { disjoint := Finset.disjoint_coe.mpr hdisj
      mem_of_adj := fun u v hadj ↦ by
        simp only [Finset.mem_coe, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcv := c.valid hadj
        rcases hcu : c u with ⟨_ | _ | m, hm⟩ <;> rcases hcv' : c v with ⟨_ | _ | n, hn⟩
        · exact absurd (hcu.trans hcv'.symm) hcv
        · exact Or.inl ⟨rfl, rfl⟩
        · omega
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd (hcu.trans hcv'.symm) hcv
        · omega
        · omega
        · omega
        · omega }
  have hedges : G.edgeFinset.card = Nat.card {p : A × B // G.Adj p.1.1 p.2.1} := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hbw,
      ← sum_natCard_subtype_eq (fun (a : A) (b : B) ↦ G.Adj a.1 b.1),
      Finset.sum_coe_sort A (fun a ↦ Nat.card {b : B // G.Adj a b.1})]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hbw ha,
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨b, hb⟩ ↦ ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, (Finset.mem_filter.mp hb).2⟩
        invFun := fun ⟨⟨b, hbB⟩, hadj⟩ ↦ ⟨b, Finset.mem_filter.mpr ⟨hbB, hadj⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · have hedg0 : G.edgeFinset.card = 0 := by
      rw [← isBipartiteWith_sum_degrees_eq_card_edges hbw, hA0, Finset.sum_empty]
    rw [hedg0]; omega
  · have hle := R.card_adj_pairs_le_add hdisj
    have hhor := R.sum_horizSight_sub_le hAind hBind hAne
    have hver := R.sum_vertSight_sub_le hAind hBind hAne
    rw [hedges]
    have _hle' : (Nat.card {p : A × B // G.Adj p.1.1 p.2.1} : ℤ) ≤
        (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesHoriz (R.rect b)} : ℤ)) +
          (∑ a ∈ A, (Nat.card {b : B // (R.rect a).SeesVert (R.rect b)} : ℤ)) := by
      exact_mod_cast hle
    linarith

/-- **Bipartite ITRVG edge bound**: every nonempty finite bipartite ITRVG `G` (`|V| ≥ 1`) satisfies
`G.edgeFinset.card ≤ 2 * Fintype.card V - 2`. -/
theorem IsITRVG.card_edgeFinset_le_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsITRVG G) (hbip : G.IsBipartite) (hcard : 1 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 2 := by
  have h := IsITRVG.natCast_card_edgeFinset_le_of_isBipartite hG hbip hcard
  omega

/-- **Bipartite TRVG integer edge bound**: every nonempty finite bipartite TRVG `G` (`|V| ≥ 1`)
satisfies `(|E(G)| : ℤ) ≤ 2 |V(G)| - 2`. -/
theorem IsTRVG.natCast_card_edgeFinset_le_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTRVG G) (hbip : G.IsBipartite)
    (hcard : 1 ≤ Fintype.card V) :
    (G.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) - 2 :=
  IsITRVG.natCast_card_edgeFinset_le_of_isBipartite hG.isITRVG hbip hcard

/-- **Bipartite TRVG edge bound**: every nonempty finite bipartite TRVG `G` (`|V| ≥ 1`) satisfies
`G.edgeFinset.card ≤ 2 * Fintype.card V - 2`. -/
theorem IsTRVG.card_edgeFinset_le_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsTRVG G) (hbip : G.IsBipartite) (hcard : 1 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 2 :=
  IsITRVG.card_edgeFinset_le_of_isBipartite hG.isITRVG hbip hcard

/-! ### Complete bipartite TRVG representations and classification -/

private def completeBipartiteGraphComm (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (a | a) (b | b) <;> simp [or_comm]

private def completeBipartiteGraphEmbedding {V₁ V₂ W₁ W₂ : Type*} (f : V₁ ↪ V₂) (g : W₁ ↪ W₂) :
    completeBipartiteGraph V₁ W₁ ↪g completeBipartiteGraph V₂ W₂ where
  toEmbedding := f.sumMap g
  map_rel_iff' := by rintro (a | a) (b | b) <;> simp

private lemma card_edgeFinset_completeBipartiteGraph (p q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] :
    (completeBipartiteGraph (Fin p) (Fin q)).edgeFinset.card = p * q := by
  have henc := encard_edgeSet_completeBipartiteGraph (W₁ := Fin p) (W₂ := Fin q)
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin, ← ENat.natCast_mul] at henc
  exact ENat.natCast_inj.mp henc

/-- Explicit closed-disjoint TRVG representation of `K_{2,q}`
(`completeBipartiteGraph (Fin 2) (Fin q)`) in non-negative integer coordinates for every `q : ℕ`. -/
@[expose] def completeBipartiteTRVGRepTwo (q : ℕ) :
    TRVGRep (completeBipartiteGraph (Fin 2) (Fin q)) :=
  let k2qRect : Fin 2 ⊕ Fin q → AxisAlignedRect
    | .inl 0 => ⟨0, 2 * (q : ℝ) + 1, 2 * (q : ℝ) + 2, 2 * (q : ℝ) + 3,
        by positivity, by linarith⟩
    | .inl 1 => ⟨2 * (q : ℝ) + 2, 2 * (q : ℝ) + 3, 0, 2 * (q : ℝ) + 1,
        by linarith, by positivity⟩
    | .inr j => ⟨2 * (j : ℝ) + 1, 2 * (j : ℝ) + 2, 2 * (j : ℝ) + 1, 2 * (j : ℝ) + 2,
        by linarith, by linarith⟩
  { rect := k2qRect
    pairwise_disjoint := by
      have hinl_inr0 : ∀ j : Fin q,
          Disjoint (k2qRect (.inl 0)).closedSet (k2qRect (.inr j)).closedSet := fun j ↦ by
        have hj : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        exact AxisAlignedRect.disjoint_closedSet_iff.mpr
          (Or.inr (Or.inr (Or.inr (by dsimp [k2qRect]; linarith))))
      have hinl_inr1 : ∀ j : Fin q,
          Disjoint (k2qRect (.inl 1)).closedSet (k2qRect (.inr j)).closedSet := fun j ↦ by
        have hj : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        exact AxisAlignedRect.disjoint_closedSet_iff.mpr
          (Or.inr (Or.inl (by dsimp [k2qRect]; linarith)))
      rintro (i₁ | j₁) (i₂ | j₂) hne
      · fin_cases i₁ <;> fin_cases i₂
        · exact absurd rfl hne
        · exact AxisAlignedRect.disjoint_closedSet_iff.mpr
            (Or.inl (by dsimp [k2qRect]; linarith))
        · exact AxisAlignedRect.disjoint_closedSet_iff.mpr
            (Or.inr (Or.inl (by dsimp [k2qRect]; linarith)))
        · exact absurd rfl hne
      · fin_cases i₁
        · exact hinl_inr0 j₂
        · exact hinl_inr1 j₂
      · fin_cases i₂
        · exact (hinl_inr0 j₁).symm
        · exact (hinl_inr1 j₁).symm
      · have hjne : (j₁ : ℕ) ≠ (j₂ : ℕ) := mt Fin.ext (mt (congrArg Sum.inr) hne)
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
          exact AxisAlignedRect.disjoint_closedSet_iff.mpr
            (Or.inl (by dsimp [k2qRect]; linarith))
        · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
          exact AxisAlignedRect.disjoint_closedSet_iff.mpr
            (Or.inr (Or.inl (by dsimp [k2qRect]; linarith)))
    adj_iff := by
      have hsee0 : ∀ j : Fin q, (k2qRect (.inl 0)).Sees (k2qRect (.inr j)) := fun j ↦ by
        have hj : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        refine (AxisAlignedRect.sees_def _ _).mpr (Or.inl ?_)
        simp only [AxisAlignedRect.seesVert_iff_max_lt_min, max_lt_iff, lt_min_iff, k2qRect]
        exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
      have hsee1 : ∀ j : Fin q, (k2qRect (.inl 1)).Sees (k2qRect (.inr j)) := fun j ↦ by
        have hj : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        refine (AxisAlignedRect.sees_def _ _).mpr (Or.inr ?_)
        simp only [AxisAlignedRect.seesHoriz_iff_max_lt_min, max_lt_iff, lt_min_iff, k2qRect]
        exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
      rintro (i₁ | j₁) (i₂ | j₂) hne
      · refine iff_of_false (by simp) ?_
        rw [AxisAlignedRect.sees_def, not_or,
          AxisAlignedRect.not_seesVert_iff, AxisAlignedRect.not_seesHoriz_iff]
        fin_cases i₁ <;> fin_cases i₂
        · exact absurd rfl hne
        · exact ⟨Or.inl (by dsimp [k2qRect]; linarith), Or.inr (by dsimp [k2qRect]; linarith)⟩
        · exact ⟨Or.inr (by dsimp [k2qRect]; linarith), Or.inl (by dsimp [k2qRect]; linarith)⟩
        · exact absurd rfl hne
      · refine iff_of_true (by simp) ?_
        fin_cases i₁
        · exact hsee0 j₂
        · exact hsee1 j₂
      · refine iff_of_true (by simp) ?_
        fin_cases i₂
        · exact (hsee0 j₁).symm
        · exact (hsee1 j₁).symm
      · refine iff_of_false (by simp) ?_
        rw [AxisAlignedRect.sees_def, not_or,
          AxisAlignedRect.not_seesVert_iff, AxisAlignedRect.not_seesHoriz_iff]
        have hjne : (j₁ : ℕ) ≠ (j₂ : ℕ) := mt Fin.ext (mt (congrArg Sum.inr) hne)
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
          exact ⟨Or.inl (by dsimp [k2qRect]; linarith), Or.inl (by dsimp [k2qRect]; linarith)⟩
        · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
          exact ⟨Or.inr (by dsimp [k2qRect]; linarith), Or.inr (by dsimp [k2qRect]; linarith)⟩ }

/-- For every `q : ℕ`, the complete bipartite graph `K_{2,q}` is a TRVG. -/
theorem isTRVG_completeBipartiteGraph_two_left (q : ℕ) :
    IsTRVG (completeBipartiteGraph (Fin 2) (Fin q)) :=
  isTRVG_def _ |>.mpr ⟨completeBipartiteTRVGRepTwo q⟩

/-- Whenever `min p q ≤ 2`, the complete bipartite graph `K_{p,q}` is a TRVG. -/
theorem isTRVG_completeBipartiteGraph_of_min_le_two {p q : ℕ} (h : min p q ≤ 2) :
    IsTRVG (completeBipartiteGraph (Fin p) (Fin q)) := by
  rcases min_cases p q with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at h
    exact (isTRVG_completeBipartiteGraph_two_left q).of_embedding
      (completeBipartiteGraphEmbedding (Fin.castLEEmb h) (Function.Embedding.refl _))
  · rw [hmin] at h
    have hswap := (IsTRVG.congr (completeBipartiteGraphComm (Fin 2) (Fin p))).mp
      (isTRVG_completeBipartiteGraph_two_left p)
    exact hswap.of_embedding
      (completeBipartiteGraphEmbedding (Function.Embedding.refl _) (Fin.castLEEmb h))

/-- Explicit closed-disjoint TRVG representation of the extremal complete bipartite graph `K_{3,4}`
(`completeBipartiteGraph (Fin 3) (Fin 4)`) in integer coordinates. -/
@[expose] def completeBipartiteTRVGRepThreeFour :
    TRVGRep (completeBipartiteGraph (Fin 3) (Fin 4)) :=
  let k34Rect : Fin 3 ⊕ Fin 4 → AxisAlignedRect
    | .inl 0 => ⟨0, 4, 0, 4, by norm_num, by norm_num⟩
    | .inl 1 => ⟨6, 10, 6, 10, by norm_num, by norm_num⟩
    | .inl 2 => ⟨12, 16, 12, 16, by norm_num, by norm_num⟩
    | .inr 0 => ⟨3, 7, 14, 15, by norm_num, by norm_num⟩
    | .inr 1 => ⟨9, 13, 1, 2, by norm_num, by norm_num⟩
    | .inr 2 => ⟨14, 15, 3, 7, by norm_num, by norm_num⟩
    | .inr 3 => ⟨1, 2, 9, 13, by norm_num, by norm_num⟩
  { rect := k34Rect
    pairwise_disjoint := by
      rintro (i₁ | j₁) (i₂ | j₂) hne
      · fin_cases i₁ <;> fin_cases i₂ <;>
          first | exact absurd rfl hne |
            (rw [AxisAlignedRect.disjoint_closedSet_iff]; dsimp [k34Rect]; norm_num)
      · fin_cases i₁ <;> fin_cases j₂ <;>
          (rw [AxisAlignedRect.disjoint_closedSet_iff]; dsimp [k34Rect]; norm_num)
      · fin_cases j₁ <;> fin_cases i₂ <;>
          (rw [AxisAlignedRect.disjoint_closedSet_iff]; dsimp [k34Rect]; norm_num)
      · fin_cases j₁ <;> fin_cases j₂ <;>
          first | exact absurd rfl hne |
            (rw [AxisAlignedRect.disjoint_closedSet_iff]; dsimp [k34Rect]; norm_num)
    adj_iff := by
      rintro (i₁ | j₁) (i₂ | j₂) hne
      · refine iff_of_false (by simp) ?_
        rw [AxisAlignedRect.sees_def, AxisAlignedRect.seesVert_iff_max_lt_min,
          AxisAlignedRect.seesHoriz_iff_max_lt_min]
        fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | (dsimp [k34Rect]; norm_num)
      · refine iff_of_true (by simp) ?_
        rw [AxisAlignedRect.sees_def, AxisAlignedRect.seesVert_iff_max_lt_min,
          AxisAlignedRect.seesHoriz_iff_max_lt_min]
        fin_cases i₁ <;> fin_cases j₂ <;> (dsimp [k34Rect]; norm_num)
      · refine iff_of_true (by simp) ?_
        rw [AxisAlignedRect.sees_def, AxisAlignedRect.seesVert_iff_max_lt_min,
          AxisAlignedRect.seesHoriz_iff_max_lt_min]
        fin_cases j₁ <;> fin_cases i₂ <;> (dsimp [k34Rect]; norm_num)
      · refine iff_of_false (by simp) ?_
        rw [AxisAlignedRect.sees_def, AxisAlignedRect.seesVert_iff_max_lt_min,
          AxisAlignedRect.seesHoriz_iff_max_lt_min]
        fin_cases j₁ <;> fin_cases j₂ <;>
          first | exact absurd rfl hne | (dsimp [k34Rect]; norm_num) }

/-- The complete bipartite graph `K_{3,4}` is a TRVG. -/
theorem isTRVG_completeBipartiteGraph_three_four :
    IsTRVG (completeBipartiteGraph (Fin 3) (Fin 4)) :=
  isTRVG_def _ |>.mpr ⟨completeBipartiteTRVGRepThreeFour⟩

/-- Edge-density obstruction for complete bipartite ITRVGs: if `1 ≤ p + q` and `K_{p,q}` is an
ITRVG, then `p * q ≤ 2 * (p + q) - 2`. -/
theorem mul_le_of_isITRVG_completeBipartiteGraph {p q : ℕ} (hpq : 1 ≤ p + q)
    (h : IsITRVG (completeBipartiteGraph (Fin p) (Fin q))) :
    p * q ≤ 2 * (p + q) - 2 := by
  classical
  have hcard : Fintype.card (Fin p ⊕ Fin q) = p + q := by simp
  have hle := IsITRVG.card_edgeFinset_le_of_isBipartite h
    (IsBipartite.completeBipartiteGraph (Fin p) (Fin q)) (by omega)
  rwa [card_edgeFinset_completeBipartiteGraph, hcard] at hle

/-- If `3 ≤ p`, `3 ≤ q`, and `K_{p,q}` is an ITRVG, then `(p, q) ∈ {(3, 3), (3, 4), (4, 3)}`. -/
theorem eq_of_isITRVG_completeBipartiteGraph_of_three_le {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (h : IsITRVG (completeBipartiteGraph (Fin p) (Fin q))) :
    (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) := by
  have hmul := mul_le_of_isITRVG_completeBipartiteGraph (by omega) h
  rcases le_or_gt 4 p with hp4 | hp4
  · rcases le_or_gt 4 q with hq4 | hq4
    · have hprod : (2 : ℤ) * 2 ≤ ((p : ℤ) - 2) * ((q : ℤ) - 2) :=
        mul_le_mul (by omega) (by omega) (by norm_num) (by omega)
      have hmul' : (p : ℤ) * (q : ℤ) ≤ 2 * ((p : ℤ) + (q : ℤ)) - 2 := by
        have : 2 ≤ 2 * (p + q) := by omega
        omega
      linarith
    · have hq3 : q = 3 := by omega
      subst hq3; omega
  · have hp3 : p = 3 := by omega
    subst hp3; omega

/-- **Classification of complete bipartite TRVGs**: `completeBipartiteGraph (Fin p) (Fin q)` is a
transparent rectangle visibility graph if and only if `min p q ≤ 2` or
`(p, q) ∈ {(3, 3), (3, 4), (4, 3)}`. -/
theorem isTRVG_completeBipartiteGraph_iff {p q : ℕ} :
    IsTRVG (completeBipartiteGraph (Fin p) (Fin q)) ↔
      min p q ≤ 2 ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_or_gt (min p q) 2 with hmin | hmin
    · exact Or.inl hmin
    · have hp : 3 ≤ p := by omega
      have hq : 3 ≤ q := by omega
      exact Or.inr (eq_of_isITRVG_completeBipartiteGraph_of_three_le hp hq h.isITRVG)
  · rintro (hmin | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isTRVG_completeBipartiteGraph_of_min_le_two hmin
    · exact isTRVG_completeBipartiteGraph_three_four.of_embedding
        (completeBipartiteGraphEmbedding (Function.Embedding.refl _) (Fin.castLEEmb (by decide)))
    · exact isTRVG_completeBipartiteGraph_three_four
    · exact (IsTRVG.congr (completeBipartiteGraphComm (Fin 3) (Fin 4))).mp
        isTRVG_completeBipartiteGraph_three_four

/-- **Ordered classification of complete bipartite TRVGs**: for `p ≤ q`,
`completeBipartiteGraph (Fin p) (Fin q)` is a TRVG iff `p ≤ 2` or `(p, q) ∈ {(3, 3), (3, 4)}`. -/
theorem isTRVG_completeBipartiteGraph_iff_of_le {p q : ℕ} (hpq : p ≤ q) :
    IsTRVG (completeBipartiteGraph (Fin p) (Fin q)) ↔
      p ≤ 2 ∨ (p, q) ∈ ({(3, 3), (3, 4)} : Set (ℕ × ℕ)) := by
  rw [isTRVG_completeBipartiteGraph_iff, min_eq_left hpq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- **Classification of complete bipartite ITRVGs**: `completeBipartiteGraph (Fin p) (Fin q)` is an
intersecting transparent rectangle visibility graph if and only if `min p q ≤ 2` or
`(p, q) ∈ {(3, 3), (3, 4), (4, 3)}`. -/
theorem isITRVG_completeBipartiteGraph_iff {p q : ℕ} :
    IsITRVG (completeBipartiteGraph (Fin p) (Fin q)) ↔
      min p q ≤ 2 ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isTRVG_completeBipartiteGraph_iff.mpr h).isITRVG⟩
  rcases le_or_gt (min p q) 2 with hmin | hmin
  · exact Or.inl hmin
  · exact Or.inr (eq_of_isITRVG_completeBipartiteGraph_of_three_le (by omega) (by omega) h)

/-- A complete bipartite graph `K_{p,q}` is an ITRVG if and only if it is a TRVG. -/
theorem isITRVG_completeBipartiteGraph_iff_isTRVG {p q : ℕ} :
    IsITRVG (completeBipartiteGraph (Fin p) (Fin q)) ↔
      IsTRVG (completeBipartiteGraph (Fin p) (Fin q)) := by
  rw [isITRVG_completeBipartiteGraph_iff, isTRVG_completeBipartiteGraph_iff]

/-- The complete bipartite graph `K_{3,5}` is not a TRVG. -/
theorem not_isTRVG_completeBipartiteGraph_three_five :
    ¬ IsTRVG (completeBipartiteGraph (Fin 3) (Fin 5)) := by
  rw [isTRVG_completeBipartiteGraph_iff]; omega

/-- The complete bipartite graph `K_{4,4}` is not a TRVG. -/
theorem not_isTRVG_completeBipartiteGraph_four_four :
    ¬ IsTRVG (completeBipartiteGraph (Fin 4) (Fin 4)) := by
  rw [isTRVG_completeBipartiteGraph_iff]; omega

end SimpleGraph

end PaperLib
