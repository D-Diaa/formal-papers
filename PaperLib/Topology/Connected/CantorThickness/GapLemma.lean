module

public import PaperLib.Topology.Connected.CantorThickness.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.Topology.Order.Compact

/-!
# Newhouse's Gap Lemma, Lateral Thickness Criteria, and Cantor Sumsets

This module builds on `PaperLib.Topology.Connected.CantorThickness.Basic` to establish Newhouse's
classical Gap Lemma, its asymmetric lateral-thickness counterpart via gap presentations, and the
Newhouse--Astels interval sumset criterion:

1. **Linked gap pairs (`PaperLib.Topology.IsLinkedGapPair`)**:
   interleaving pairs `(u, v)` of bounded gaps (`u.1 < v.1 < u.2 < v.2` or
   `v.1 < u.1 < v.2 < u.2`), compactness distance separation, finiteness of linked gap pairs
   between a closed set with bounded gap lengths and a compact set, and existence of initial linked
   pairs when convex hulls meet without gap containment.
2. **Local bridge--gap criterion and Newhouse--Astels Gap Lemma**:
   - `PaperLib.Topology.halfLine_inter_nonempty_of_bridgeLength`: intersection of a closed
     bounded-below set with uniformly bounded gap lengths and unbounded above against a compact
     set under the non-strict local bridge--gap condition `|B_E| ≥ |G_K|` or `|B_K| ≥ |G_E|`.
   - `PaperLib.Topology.inter_nonempty_of_bridgeLength` and
     `PaperLib.Topology.newhouse_gap_lemma`: Newhouse's Gap Lemma for two compact Cantor sets
     `C₁, C₂ ⊆ ℝ` with `1 ≤ newhouseThickness C₁ * newhouseThickness C₂` (and strict `1 < ...`
     corollary `PaperLib.Topology.newhouse_gap_lemma_strict`).
   - `PaperLib.Topology.add_eq_Icc_of_newhouseThickness`: the Newhouse--Astels interval sumset
     criterion `C₁ + C₂ = Set.Icc (sInf C₁ + sInf C₂) (sSup C₁ + sSup C₂)` when
     `maxgap C₁ ≤ sSup C₂ - sInf C₂`, `maxgap C₂ ≤ sSup C₁ - sInf C₁`, and
     `1 ≤ newhouseThickness C₁ * newhouseThickness C₂`.
3. **Asymmetric lateral-thickness intersection and half-line criteria**:
   - `PaperLib.Topology.GapPresentation.newhouseThickness_le_min_lateralThickness_of_antitone`:
     comparison between Newhouse thickness and lateral thicknesses for gap-length-antitone
     presentations.
   - `PaperLib.Topology.halfLine_inter_nonempty_of_lateralThickness`: half-line intersection
     criterion when `1 < U.rightLateralThickness * V.leftLateralThickness` and
     `1 < U.leftLateralThickness * V.rightLateralThickness`.
   - `PaperLib.Topology.inter_nonempty_of_lateralThickness`: asymmetric Gap Lemma for two compact
     Cantor sets equipped with gap presentations.
   - `PaperLib.Topology.Ici_subset_add_of_lateralThickness`: half-line sumset criterion
     `Set.Ici (sInf E + sInf K) ⊆ E + K` from lateral thickness estimates.
4. **Benchmark instantiations**:
   computation of `sInf`, `sSup`, and `maxgap` for `middleThirdTree.limitSet`, Steinhaus's theorem
   `PaperLib.Topology.middleThirdTree_limitSet_add_self` (`middleThirdTree.limitSet +
   middleThirdTree.limitSet = Set.Icc 0 2`), and concrete presentation-based intersection witnesses.

## Main declarations

- `PaperLib.Topology.IsLinkedGapPair`, `PaperLib.Topology.isLinkedGapPair_def`,
  `PaperLib.Topology.isLinkedGapPair_iff`, `PaperLib.Topology.IsLinkedGapPair.symm`.
- `PaperLib.Topology.halfLine_inter_nonempty_of_bridgeLength`,
  `PaperLib.Topology.inter_nonempty_of_bridgeLength`, `PaperLib.Topology.newhouse_gap_lemma`,
  `PaperLib.Topology.newhouse_gap_lemma_strict`,
  `PaperLib.Topology.add_eq_Icc_of_newhouseThickness`.
- `PaperLib.Topology.GapPresentation.newhouseThickness_le_min_lateralThickness_of_antitone`,
  `PaperLib.Topology.halfLine_inter_nonempty_of_lateralThickness`,
  `PaperLib.Topology.inter_nonempty_of_lateralThickness`,
  `PaperLib.Topology.Ici_subset_add_of_lateralThickness`.
- `PaperLib.Topology.sInf_middleThirdTree_limitSet`,
  `PaperLib.Topology.sSup_middleThirdTree_limitSet`,
  `PaperLib.Topology.maxgap_middleThirdTree_limitSet`,
  `PaperLib.Topology.middleThirdTree_limitSet_add_self`.
-/

public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace PaperLib.Topology

section LinkedGapPairs

/-- Two open intervals `(u.1, u.2)` and `(v.1, v.2)` form a **linked gap pair**
(`PaperLib.Topology.IsLinkedGapPair u v`) if their endpoints strictly interleave in one of the two
orders `u.1 < v.1 < u.2 < v.2` or `v.1 < u.1 < v.2 < u.2`. -/
def IsLinkedGapPair (u v : ℝ × ℝ) : Prop :=
  (u.1 < v.1 ∧ v.1 < u.2 ∧ u.2 < v.2) ∨ (v.1 < u.1 ∧ u.1 < v.2 ∧ v.2 < u.2)

/-- Definitional unfolding of `PaperLib.Topology.IsLinkedGapPair`. -/
lemma isLinkedGapPair_def (u v : ℝ × ℝ) :
    IsLinkedGapPair u v =
      ((u.1 < v.1 ∧ v.1 < u.2 ∧ u.2 < v.2) ∨ (v.1 < u.1 ∧ u.1 < v.2 ∧ v.2 < u.2)) :=
  by rfl

/-- Characterization of `PaperLib.Topology.IsLinkedGapPair`. -/
@[simp, grind =]
theorem isLinkedGapPair_iff {u v : ℝ × ℝ} :
    IsLinkedGapPair u v ↔
      (u.1 < v.1 ∧ v.1 < u.2 ∧ u.2 < v.2) ∨ (v.1 < u.1 ∧ u.1 < v.2 ∧ v.2 < u.2) :=
  Iff.rfl

/-- Symmetry of `PaperLib.Topology.IsLinkedGapPair`. -/
theorem IsLinkedGapPair.symm {u v : ℝ × ℝ} (h : IsLinkedGapPair u v) :
    IsLinkedGapPair v u := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩

/-- Disjoint closed and compact nonempty subsets of `ℝ` have a strictly positive separation
distance. -/
private lemma exists_pos_dist_le_of_isClosed_isCompact {E K : Set ℝ}
    (hE : IsClosed E) (hK : IsCompact K) (hK_ne : K.Nonempty) (hdisj : Disjoint E K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, ∀ y ∈ K, δ ≤ |x - y| := by
  classical
  have hopen : ∀ k ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball k r ⊆ Eᶜ := fun k hk ↦
    Metric.isOpen_iff.mp hE.isOpen_compl k (Set.disjoint_right.mp hdisj hk)
  choose r hr_pos hr_sub using fun k (hk : k ∈ K) ↦ hopen k hk
  let U : K → Set ℝ := fun k ↦ Metric.ball k.1 (r k.1 k.2 / 2)
  have hU_open : ∀ k : K, IsOpen (U k) := fun k ↦ Metric.isOpen_ball
  have hK_cov : K ⊆ ⋃ k : K, U k := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos y hy))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hK_cov
  obtain ⟨y₀, hy₀⟩ := hK_ne
  obtain ⟨k₀, hk₀, _⟩ := Set.mem_iUnion₂.mp (ht hy₀)
  have ht_ne : t.Nonempty := ⟨k₀, hk₀⟩
  let δ : ℝ := t.inf' ht_ne fun k ↦ r k.1 k.2 / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun k _ ↦ half_pos (hr_pos k.1 k.2)
  refine ⟨δ, hδ_pos, fun x hxE y hyK ↦ ?_⟩
  obtain ⟨k, hkt, hyk⟩ := Set.mem_iUnion₂.mp (ht hyK)
  have hδ_le : δ ≤ r k.1 k.2 / 2 := Finset.inf'_le (fun m : K ↦ r m.1 m.2 / 2) hkt
  by_contra hlt
  push Not at hlt
  have hx_ball : x ∈ Metric.ball k.1 (r k.1 k.2) := by
    rw [Metric.mem_ball]
    calc
      dist x k.1 ≤ dist x y + dist y k.1 := dist_triangle x y k.1
      _ < δ + r k.1 k.2 / 2 := add_lt_add (by simpa [Real.dist_eq] using hlt) hyk
      _ ≤ r k.1 k.2 / 2 + r k.1 k.2 / 2 := add_le_add_left hδ_le _
      _ = r k.1 k.2 := add_halves (r k.1 k.2)
  exact hr_sub k.1 k.2 hx_ball hxE

/-- Finiteness of linked gap pairs between a closed set `E` with uniformly bounded gap lengths and
a compact set `K` when `Disjoint E K`. -/
private lemma finite_linkedGapPairs_of_bddAbove {E K : Set ℝ}
    (hE_closed : IsClosed E) (hE_bdd : BddAbove (gapLengths E))
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hdisj : Disjoint E K) :
    {p : (ℝ × ℝ) × (ℝ × ℝ) |
      IsBoundedGap E p.1.1 p.1.2 ∧ IsBoundedGap K p.2.1 p.2.2 ∧
        IsLinkedGapPair p.1 p.2}.Finite := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    exists_pos_dist_le_of_isClosed_isCompact hE_closed hK_comp hK_ne hdisj
  let α : ℝ := sInf K
  let β : ℝ := sSup K
  let D : ℝ := max (sSup (gapLengths E)) 1
  have hD_ge : ∀ a b, IsBoundedGap E a b → b - a ≤ D := fun a b hab ↦
    (le_csSup hE_bdd (mem_gapLengths.mpr ⟨a, b, hab, rfl⟩)).trans (le_max_left _ _)
  let S_E : Set (ℝ × ℝ) :=
    {u : ℝ × ℝ | IsBoundedGap E u.1 u.2 ∧ α - D ≤ u.1 ∧ u.2 ≤ β + D ∧ δ / 2 < u.2 - u.1}
  let S_K : Set (ℝ × ℝ) :=
    {v : ℝ × ℝ | IsBoundedGap K v.1 v.2 ∧ α ≤ v.1 ∧ v.2 ≤ β ∧ δ / 2 < v.2 - v.1}
  have hSE_fin : S_E.Finite := setOf_isBoundedGap_sub_Icc_finite (half_pos hδ_pos)
  have hSK_fin : S_K.Finite := setOf_isBoundedGap_sub_Icc_finite (half_pos hδ_pos)
  refine (hSE_fin.prod hSK_fin).subset fun ⟨u, v⟩ ⟨hu, hv, hlink⟩ ↦ ?_
  have hv₁_ge : α ≤ v.1 := csInf_le hK_comp.bddBelow hv.left_mem
  have hv₂_le : v.2 ≤ β := le_csSup hK_comp.bddAbove hv.right_mem
  have hu_len : u.2 - u.1 ≤ D := hD_ge u.1 u.2 hu
  rcases hlink with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hd1 : δ ≤ v.1 - u.1 := by
      simpa [abs_of_neg (sub_neg.mpr h1)] using hδ_le u.1 hu.left_mem v.1 hv.left_mem
    have hd2 : δ ≤ v.2 - u.2 := by
      simpa [abs_of_neg (sub_neg.mpr h3)] using hδ_le u.2 hu.right_mem v.2 hv.right_mem
    refine ⟨⟨hu, by linarith, by linarith, by linarith⟩,
      ⟨hv, hv₁_ge, hv₂_le, by linarith⟩⟩
  · have hd1 : δ ≤ u.1 - v.1 := by
      simpa [abs_of_pos (sub_pos.mpr h1)] using hδ_le u.1 hu.left_mem v.1 hv.left_mem
    have hd2 : δ ≤ u.2 - v.2 := by
      simpa [abs_of_pos (sub_pos.mpr h3)] using hδ_le u.2 hu.right_mem v.2 hv.right_mem
    refine ⟨⟨hu, by linarith, by linarith, by linarith⟩,
      ⟨hv, hv₁_ge, hv₂_le, by linarith⟩⟩

/-- Existence of an initial linked gap pair when `E` is closed, bounded below, unbounded above,
and disjoint from a compact set `K` whose convex hull meets `[sInf E, ∞)` without lying inside a
single bounded gap of `E`. -/
private lemma exists_linkedGapPair_of_halfLine {E K : Set ℝ}
    (hE_closed : IsClosed E) (hE_bdd : BddBelow E) (hE_ne : E.Nonempty) (hE_unbdd : ¬ BddAbove E)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hdisj : Disjoint E K)
    (hconv : sInf E ≤ sSup K) (hno_gap : ∀ a b, IsBoundedGap E a b → ¬ K ⊆ Set.Ioo a b) :
    ∃ u v : ℝ × ℝ, IsBoundedGap E u.1 u.2 ∧ IsBoundedGap K v.1 v.2 ∧ IsLinkedGapPair u v := by
  let a : ℝ := sInf E
  let β : ℝ := sSup K
  have ha_mem : a ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have hβ_mem : β ∈ K := hK_comp.isClosed.csSup_mem hK_ne hK_comp.bddAbove
  have ha_lt_β : a < β := lt_of_le_of_ne hconv fun heq ↦
    Set.disjoint_left.mp hdisj ha_mem (heq ▸ hβ_mem)
  obtain ⟨e₁, he₁_mem, hβ_lt_e₁⟩ := not_bddAbove_iff.mp hE_unbdd β
  have hβ_notE : β ∉ E := Set.disjoint_right.mp hdisj hβ_mem
  obtain ⟨u₁, u₂, hu, hβ_Ioo, _, _⟩ :=
    exists_isBoundedGap_of_not_mem hE_closed ha_mem he₁_mem hβ_notE ⟨ha_lt_β.le, hβ_lt_e₁.le⟩
  have hnot_sub : ¬ K ⊆ Set.Ioo u₁ u₂ := hno_gap u₁ u₂ hu
  rw [Set.not_subset] at hnot_sub
  obtain ⟨k, hk_mem, hk_not⟩ := hnot_sub
  have hk_le_β : k ≤ β := le_csSup hK_comp.bddAbove hk_mem
  have hk_le_u₁ : k ≤ u₁ := by
    by_contra hlt
    exact hk_not ⟨not_le.mp hlt, hk_le_β.trans_lt hβ_Ioo.2⟩
  have hk_lt_u₁ : k < u₁ := lt_of_le_of_ne hk_le_u₁ fun heq ↦
    Set.disjoint_right.mp hdisj (heq ▸ hk_mem) hu.left_mem
  have hu₁_notK : u₁ ∉ K := Set.disjoint_left.mp hdisj hu.left_mem
  obtain ⟨v₁, v₂, hv, hu₁_Ioo, _, _⟩ :=
    exists_isBoundedGap_of_not_mem hK_comp.isClosed hk_mem hβ_mem hu₁_notK
      ⟨hk_lt_u₁.le, hβ_Ioo.1.le⟩
  have hv₂_le_β : v₂ ≤ β := le_csSup hK_comp.bddAbove hv.right_mem
  exact ⟨(u₁, u₂), (v₁, v₂), hu, hv, Or.inr ⟨hu₁_Ioo.1, hu₁_Ioo.2, hv₂_le_β.trans_lt hβ_Ioo.2⟩⟩

/-- Existence of an initial linked gap pair when two disjoint compact nonempty sets `E, K ⊆ ℝ`
have intersecting convex hulls and neither lies inside a single bounded gap of the other. -/
private lemma exists_linkedGapPair_of_compact {E K : Set ℝ}
    (hE_comp : IsCompact E) (hE_ne : E.Nonempty)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hdisj : Disjoint E K)
    (hconv₁ : sInf E ≤ sSup K) (hconv₂ : sInf K ≤ sSup E)
    (hno_gap₁ : ∀ a b, IsBoundedGap E a b → ¬ K ⊆ Set.Ioo a b)
    (hno_gap₂ : ∀ a b, IsBoundedGap K a b → ¬ E ⊆ Set.Ioo a b) :
    ∃ u v : ℝ × ℝ, IsBoundedGap E u.1 u.2 ∧ IsBoundedGap K v.1 v.2 ∧ IsLinkedGapPair u v := by
  let aE : ℝ := sInf E
  let bE : ℝ := sSup E
  let aK : ℝ := sInf K
  let bK : ℝ := sSup K
  have haE : aE ∈ E := hE_comp.isClosed.csInf_mem hE_ne hE_comp.bddBelow
  have hbE : bE ∈ E := hE_comp.isClosed.csSup_mem hE_ne hE_comp.bddAbove
  have haK : aK ∈ K := hK_comp.isClosed.csInf_mem hK_ne hK_comp.bddBelow
  have hbK : bK ∈ K := hK_comp.isClosed.csSup_mem hK_ne hK_comp.bddAbove
  rcases lt_trichotomy bK bE with hlt | heq | hlt
  · have haE_lt_bK : aE < bK := lt_of_le_of_ne hconv₁ fun h ↦
      Set.disjoint_left.mp hdisj haE (h ▸ hbK)
    obtain ⟨u₁, u₂, hu, hbK_Ioo, _, _⟩ :=
      exists_isBoundedGap_of_not_mem hE_comp.isClosed haE hbE
        (Set.disjoint_right.mp hdisj hbK) ⟨haE_lt_bK.le, hlt.le⟩
    have hnot_sub : ¬ K ⊆ Set.Ioo u₁ u₂ := hno_gap₁ u₁ u₂ hu
    rw [Set.not_subset] at hnot_sub
    obtain ⟨k, hk_mem, hk_not⟩ := hnot_sub
    have hk_le_bK : k ≤ bK := le_csSup hK_comp.bddAbove hk_mem
    have hk_le_u₁ : k ≤ u₁ := by
      by_contra hlt'
      exact hk_not ⟨not_le.mp hlt', hk_le_bK.trans_lt hbK_Ioo.2⟩
    have hk_lt_u₁ : k < u₁ := lt_of_le_of_ne hk_le_u₁ fun h ↦
      Set.disjoint_right.mp hdisj (h ▸ hk_mem) hu.left_mem
    obtain ⟨v₁, v₂, hv, hu₁_Ioo, _, _⟩ :=
      exists_isBoundedGap_of_not_mem hK_comp.isClosed hk_mem hbK
        (Set.disjoint_left.mp hdisj hu.left_mem) ⟨hk_lt_u₁.le, hbK_Ioo.1.le⟩
    have hv₂_le_bK : v₂ ≤ bK := le_csSup hK_comp.bddAbove hv.right_mem
    exact ⟨(u₁, u₂), (v₁, v₂), hu, hv, Or.inr ⟨hu₁_Ioo.1, hu₁_Ioo.2, hv₂_le_bK.trans_lt hbK_Ioo.2⟩⟩
  · exact False.elim (Set.disjoint_left.mp hdisj hbE (heq ▸ hbK))
  · have haK_lt_bE : aK < bE := lt_of_le_of_ne hconv₂ fun h ↦
      Set.disjoint_right.mp hdisj haK (h ▸ hbE)
    obtain ⟨v₁, v₂, hv, hbE_Ioo, _, _⟩ :=
      exists_isBoundedGap_of_not_mem hK_comp.isClosed haK hbK
        (Set.disjoint_left.mp hdisj hbE) ⟨haK_lt_bE.le, hlt.le⟩
    have hnot_sub : ¬ E ⊆ Set.Ioo v₁ v₂ := hno_gap₂ v₁ v₂ hv
    rw [Set.not_subset] at hnot_sub
    obtain ⟨e, he_mem, he_not⟩ := hnot_sub
    have he_le_bE : e ≤ bE := le_csSup hE_comp.bddAbove he_mem
    have he_le_v₁ : e ≤ v₁ := by
      by_contra hlt'
      exact he_not ⟨not_le.mp hlt', he_le_bE.trans_lt hbE_Ioo.2⟩
    have he_lt_v₁ : e < v₁ := lt_of_le_of_ne he_le_v₁ fun h ↦
      Set.disjoint_left.mp hdisj (h ▸ he_mem) hv.left_mem
    obtain ⟨u₁, u₂, hu, hv₁_Ioo, _, _⟩ :=
      exists_isBoundedGap_of_not_mem hE_comp.isClosed he_mem hbE
        (Set.disjoint_right.mp hdisj hv.left_mem) ⟨he_lt_v₁.le, hbE_Ioo.1.le⟩
    have hu₂_le_bE : u₂ ≤ bE := le_csSup hE_comp.bddAbove hu.right_mem
    exact ⟨(u₁, u₂), (v₁, v₂), hu, hv, Or.inl ⟨hv₁_Ioo.1, hv₁_Ioo.2,
      hu₂_le_bE.trans_lt hbE_Ioo.2⟩⟩

end LinkedGapPairs

section LocalBridgeAndGapLemma

private lemma exists_mem_of_lt_bridgeLength_true {C : Set ℝ} {a b d : ℝ}
    (hlt : ENNReal.ofReal d < bridgeLength C a b true) :
    ∃ c ∈ C, b + d ≤ c := by
  rw [bridgeLength_def] at hlt
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hl_br, hl_gt⟩ := lt_iSup_iff.mp hl
  obtain ⟨c, hcC, hlc⟩ := (isNewhouseBridge_true_iff.mp hl_br).2.1
  have hpos : 0 < l - b := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hl_gt)
  have hlt_real : d < l - b := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hl_gt
  exact ⟨c, hcC, by linarith⟩

private lemma exists_mem_of_lt_bridgeLength_false {C : Set ℝ} {a b d : ℝ}
    (hlt : ENNReal.ofReal d < bridgeLength C a b false) :
    ∃ c ∈ C, c ≤ a - d := by
  rw [bridgeLength_def] at hlt
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hl_br, hl_gt⟩ := lt_iSup_iff.mp hl
  obtain ⟨c, hcC, hcl⟩ := (isNewhouseBridge_false_iff.mp hl_br).2.1
  have hpos : 0 < a - l := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hl_gt)
  have hlt_real : d < a - l := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hl_gt
  exact ⟨c, hcC, by linarith⟩

private lemma linked_bridgeLength_step_one {E K : Set ℝ}
    (hE_closed : IsClosed E) (hK_closed : IsClosed K) (hdisj : Disjoint E K)
    {u v : ℝ × ℝ} (hu : IsBoundedGap E u.1 u.2) (hv : IsBoundedGap K v.1 v.2)
    (hord : u.1 < v.1 ∧ v.1 < u.2 ∧ u.2 < v.2)
    (hstep : ENNReal.ofReal (v.2 - v.1) ≤ bridgeLength E u.1 u.2 true ∨
      ENNReal.ofReal (u.2 - u.1) ≤ bridgeLength K v.1 v.2 false) :
    ∃ u' v' : ℝ × ℝ, IsBoundedGap E u'.1 u'.2 ∧ IsBoundedGap K v'.1 v'.2 ∧
      IsLinkedGapPair u' v' ∧ (u'.2 - u'.1) + (v'.2 - v'.1) < (u.2 - u.1) + (v.2 - v.1) := by
  rcases hord with ⟨huv₁, hv₁u₂, huv₂⟩
  rcases hstep with hbr | hbr
  · let d : ℝ := v.2 - u.2
    have hd_pos : 0 < d := sub_pos.mpr huv₂
    have hd_lt : d < v.2 - v.1 := by dsimp [d]; linarith
    have hlt_enn : ENNReal.ofReal d < bridgeLength E u.1 u.2 true :=
      ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hv.lt)).mpr hd_lt).trans_le hbr
    obtain ⟨c, hcE, hle_c⟩ := exists_mem_of_lt_bridgeLength_true hlt_enn
    have hx_not : u.2 + d ∉ E := by
      have heq : u.2 + d = v.2 := by dsimp [d]; ring
      rw [heq]
      exact Set.disjoint_right.mp hdisj hv.right_mem
    obtain ⟨u₁', u₂', hu', hu₂_le, hmem', hlen'⟩ :=
      exists_isBoundedGap_right_of_le_bridgeLength hE_closed hu hd_pos hlt_enn.le hx_not
        ⟨c, hcE, hle_c⟩
    have heq : u.2 + d = v.2 := by dsimp [d]; ring
    rw [heq] at hmem'
    exact ⟨(u₁', u₂'), v, hu', hv, Or.inr ⟨hv₁u₂.trans_le hu₂_le, hmem'.1, hmem'.2⟩,
      by linarith⟩
  · let d : ℝ := v.1 - u.1
    have hd_pos : 0 < d := sub_pos.mpr huv₁
    have hd_lt : d < u.2 - u.1 := by dsimp [d]; linarith
    have hlt_enn : ENNReal.ofReal d < bridgeLength K v.1 v.2 false :=
      ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hu.lt)).mpr hd_lt).trans_le hbr
    obtain ⟨c, hcK, hle_c⟩ := exists_mem_of_lt_bridgeLength_false hlt_enn
    have hx_not : v.1 - d ∉ K := by
      have heq : v.1 - d = u.1 := by dsimp [d]; ring
      rw [heq]
      exact Set.disjoint_left.mp hdisj hu.left_mem
    obtain ⟨v₁', v₂', hv', hv₂_le, hmem', hlen'⟩ :=
      exists_isBoundedGap_left_of_le_bridgeLength hK_closed hv hd_pos hlt_enn.le hx_not
        ⟨c, hcK, hle_c⟩
    have heq : v.1 - d = u.1 := by dsimp [d]; ring
    rw [heq] at hmem'
    exact ⟨u, (v₁', v₂'), hu, hv', Or.inr ⟨hmem'.1, hmem'.2, hv₂_le.trans_lt hv₁u₂⟩,
      by linarith⟩

private lemma false_of_linked_bridgeLength {E K : Set ℝ}
    (hE_closed : IsClosed E) (hK_closed : IsClosed K) (hdisj : Disjoint E K)
    (hL_fin : {p : (ℝ × ℝ) × (ℝ × ℝ) |
      IsBoundedGap E p.1.1 p.1.2 ∧ IsBoundedGap K p.2.1 p.2.2 ∧ IsLinkedGapPair p.1 p.2}.Finite)
    (hL_ne : {p : (ℝ × ℝ) × (ℝ × ℝ) |
      IsBoundedGap E p.1.1 p.1.2 ∧ IsBoundedGap K p.2.1 p.2.2 ∧
        IsLinkedGapPair p.1 p.2}.Nonempty)
    (hloc : ∀ u₁ u₂ v₁ v₂, IsBoundedGap E u₁ u₂ → IsBoundedGap K v₁ v₂ →
      ((u₁ < v₁ ∧ v₁ < u₂ ∧ u₂ < v₂) →
        ENNReal.ofReal (v₂ - v₁) ≤ bridgeLength E u₁ u₂ true ∨
        ENNReal.ofReal (u₂ - u₁) ≤ bridgeLength K v₁ v₂ false) ∧
      ((v₁ < u₁ ∧ u₁ < v₂ ∧ v₂ < u₂) →
        ENNReal.ofReal (v₂ - v₁) ≤ bridgeLength E u₁ u₂ false ∨
        ENNReal.ofReal (u₂ - u₁) ≤ bridgeLength K v₁ v₂ true)) :
    False := by
  classical
  obtain ⟨p₀, hp₀⟩ := hL_ne
  let lenSum : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ (p.1.2 - p.1.1) + (p.2.2 - p.2.1)
  obtain ⟨⟨u, v⟩, hp_mem, hp_min⟩ :=
    hL_fin.toFinset.exists_min_image lenSum ⟨p₀, hL_fin.mem_toFinset.mpr hp₀⟩
  obtain ⟨hu, hv, hlink⟩ := hL_fin.mem_toFinset.mp hp_mem
  rcases hlink with hord | hord
  · obtain ⟨u', v', hu', hv', hlink', hlt⟩ :=
      linked_bridgeLength_step_one hE_closed hK_closed hdisj hu hv hord
        ((hloc u.1 u.2 v.1 v.2 hu hv).1 hord)
    have hmem' : (u', v') ∈ hL_fin.toFinset := hL_fin.mem_toFinset.mpr ⟨hu', hv', hlink'⟩
    exact hlt.not_ge (hp_min (u', v') hmem')
  · obtain ⟨v', u', hv', hu', hlink', hlt⟩ :=
      linked_bridgeLength_step_one hK_closed hE_closed hdisj.symm hv hu hord
        ((hloc u.1 u.2 v.1 v.2 hu hv).2 hord).symm
    have hmem' : (u', v') ∈ hL_fin.toFinset := hL_fin.mem_toFinset.mpr ⟨hu', hv', hlink'.symm⟩
    have hlt' : lenSum (u', v') < lenSum (u, v) := by
      dsimp [lenSum] at hlt ⊢; linarith
    exact hlt'.not_ge (hp_min (u', v') hmem')

/-- **Half-line local bridge--gap intersection criterion**: let `E ⊆ ℝ` be closed, bounded below,
nonempty, unbounded above, and have uniformly bounded gap lengths (`BddAbove (gapLengths E)`), and
let `K ⊆ ℝ` be a compact nonempty subset whose convex hull meets `[sInf E, ∞)` without lying
inside any single bounded gap of `E`. If every linked pair `(u₁, u₂)` of `E` and `(v₁, v₂)` of `K`
has either bridge length at least the other gap's length, then `(E ∩ K).Nonempty`. -/
theorem halfLine_inter_nonempty_of_bridgeLength {E K : Set ℝ}
    (hE_closed : IsClosed E) (hE_bdd : BddBelow E) (hE_ne : E.Nonempty) (hE_unbdd : ¬ BddAbove E)
    (hE_maxgap : BddAbove (gapLengths E))
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hconv : sInf E ≤ sSup K) (hno_gap : ∀ a b, IsBoundedGap E a b → ¬ K ⊆ Set.Ioo a b)
    (hloc : ∀ u₁ u₂ v₁ v₂, IsBoundedGap E u₁ u₂ → IsBoundedGap K v₁ v₂ →
      ((u₁ < v₁ ∧ v₁ < u₂ ∧ u₂ < v₂) →
        ENNReal.ofReal (v₂ - v₁) ≤ bridgeLength E u₁ u₂ true ∨
        ENNReal.ofReal (u₂ - u₁) ≤ bridgeLength K v₁ v₂ false) ∧
      ((v₁ < u₁ ∧ u₁ < v₂ ∧ v₂ < u₂) →
        ENNReal.ofReal (v₂ - v₁) ≤ bridgeLength E u₁ u₂ false ∨
        ENNReal.ofReal (u₂ - u₁) ≤ bridgeLength K v₁ v₂ true)) :
    (E ∩ K).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  obtain ⟨u, v, hu, hv, hlink⟩ := exists_linkedGapPair_of_halfLine hE_closed hE_bdd hE_ne
    hE_unbdd hK_comp hK_ne hempty hconv hno_gap
  exact false_of_linked_bridgeLength hE_closed hK_comp.isClosed hempty
    (finite_linkedGapPairs_of_bddAbove hE_closed hE_maxgap hK_comp hK_ne hempty)
    ⟨(u, v), hu, hv, hlink⟩ hloc

/-- **Compact local bridge--gap intersection criterion**: if `C₁, C₂ ⊆ ℝ` are nonempty compact
subsets with intersecting convex hulls (`sInf C₁ ≤ sSup C₂` and `sInf C₂ ≤ sSup C₁`), neither is
contained in a bounded gap of the other, and every linked gap pair satisfies the non-strict
bridge--gap inequality, then `(C₁ ∩ C₂).Nonempty`. -/
theorem inter_nonempty_of_bridgeLength {C₁ C₂ : Set ℝ}
    (hC₁_comp : IsCompact C₁) (hC₁_ne : C₁.Nonempty)
    (hC₂_comp : IsCompact C₂) (hC₂_ne : C₂.Nonempty)
    (hconv₁ : sInf C₁ ≤ sSup C₂) (hconv₂ : sInf C₂ ≤ sSup C₁)
    (hno_gap₁ : ∀ a b, IsBoundedGap C₁ a b → ¬ C₂ ⊆ Set.Ioo a b)
    (hno_gap₂ : ∀ a b, IsBoundedGap C₂ a b → ¬ C₁ ⊆ Set.Ioo a b)
    (hloc : ∀ u₁ u₂ v₁ v₂, IsBoundedGap C₁ u₁ u₂ → IsBoundedGap C₂ v₁ v₂ →
      ((u₁ < v₁ ∧ v₁ < u₂ ∧ u₂ < v₂) →
        ENNReal.ofReal (v₂ - v₁) ≤ bridgeLength C₁ u₁ u₂ true ∨
        ENNReal.ofReal (u₂ - u₁) ≤ bridgeLength C₂ v₁ v₂ false) ∧
      ((v₁ < u₁ ∧ u₁ < v₂ ∧ v₂ < u₂) →
        ENNReal.ofReal (v₂ - v₁) ≤ bridgeLength C₁ u₁ u₂ false ∨
        ENNReal.ofReal (u₂ - u₁) ≤ bridgeLength C₂ v₁ v₂ true)) :
    (C₁ ∩ C₂).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  obtain ⟨u, v, hu, hv, hlink⟩ := exists_linkedGapPair_of_compact hC₁_comp hC₁_ne hC₂_comp hC₂_ne
    hempty hconv₁ hconv₂ hno_gap₁ hno_gap₂
  have hC₁_bdd : BddAbove (gapLengths C₁) := by
    obtain ⟨r, hr⟩ := hC₁_comp.isBounded.subset_ball 0
    refine ⟨2 * r, ?_⟩
    intro l hl
    obtain ⟨a, b, hab, rfl⟩ := mem_gapLengths.mp hl
    have ha_ball : |a| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hr hab.left_mem
    have hb_ball : |b| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hr hab.right_mem
    have ha : -r ≤ a := (abs_le.mp ha_ball.le).1
    have hb : b ≤ r := (abs_le.mp hb_ball.le).2
    linarith
  exact false_of_linked_bridgeLength hC₁_comp.isClosed hC₂_comp.isClosed hempty
    (finite_linkedGapPairs_of_bddAbove hC₁_comp.isClosed hC₁_bdd hC₂_comp hC₂_ne hempty)
    ⟨(u, v), hu, hv, hlink⟩ hloc

private lemma bridge_ge_or_bridge_ge_of_one_le_thickness_mul {C₁ C₂ : Set ℝ}
    (hthick : 1 ≤ newhouseThickness C₁ * newhouseThickness C₂)
    {u₁ u₂ v₁ v₂ : ℝ} (hu : IsBoundedGap C₁ u₁ u₂) (hv : IsBoundedGap C₂ v₁ v₂)
    (s₁ s₂ : Bool) :
    ENNReal.ofReal (v₂ - v₁) ≤ bridgeLength C₁ u₁ u₂ s₁ ∨
      ENNReal.ofReal (u₂ - u₁) ≤ bridgeLength C₂ v₁ v₂ s₂ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  set G₁ : ℝ≥0∞ := ENNReal.ofReal (u₂ - u₁)
  set G₂ : ℝ≥0∞ := ENNReal.ofReal (v₂ - v₁)
  set B₁ : ℝ≥0∞ := bridgeLength C₁ u₁ u₂ s₁
  set B₂ : ℝ≥0∞ := bridgeLength C₂ v₁ v₂ s₂
  have hB₁_top : B₁ ≠ ⊤ := (h1.trans ENNReal.ofReal_lt_top).ne
  have hB₂_top : B₂ ≠ ⊤ := (h2.trans ENNReal.ofReal_lt_top).ne
  have hprod : G₁ * G₂ ≤ B₁ * B₂ := by
    calc
      G₁ * G₂ = 1 * (G₁ * G₂) := (one_mul _).symm
      _ ≤ (newhouseThickness C₁ * newhouseThickness C₂) * (G₁ * G₂) :=
        mul_le_mul' hthick le_rfl
      _ = (newhouseThickness C₁ * G₁) * (newhouseThickness C₂ * G₂) := by ring
      _ ≤ B₁ * B₂ :=
        mul_le_mul' (newhouseThickness_mul_le_bridgeLength hu s₁)
          (newhouseThickness_mul_le_bridgeLength hv s₂)
  have hr1 : B₁.toReal < v₂ - v₁ := by
    simpa [G₂, ENNReal.toReal_ofReal (sub_pos.mpr hv.lt).le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h1
  have hr2 : B₂.toReal < u₂ - u₁ := by
    simpa [G₁, ENNReal.toReal_ofReal (sub_pos.mpr hu.lt).le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h2
  have hmul : B₁.toReal * B₂.toReal < (u₂ - u₁) * (v₂ - v₁) :=
    (mul_lt_mul'' hr1 hr2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
  have hle_real := ENNReal.toReal_mono (ENNReal.mul_ne_top hB₁_top hB₂_top) hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_pos.mpr hu.lt).le,
    ENNReal.toReal_ofReal (sub_pos.mpr hv.lt).le] at hle_real
  linarith

/-- **Newhouse--Astels Gap Lemma**: if `C₁, C₂ ⊆ ℝ` are Cantor sets whose convex hulls meet
(`sInf C₁ ≤ sSup C₂` and `sInf C₂ ≤ sSup C₁`), neither is contained in a bounded gap of the other,
and `1 ≤ newhouseThickness C₁ * newhouseThickness C₂`, then `(C₁ ∩ C₂).Nonempty`. -/
theorem newhouse_gap_lemma {C₁ C₂ : Set ℝ}
    (hC₁ : Descriptive.IsCantorSet C₁) (hC₂ : Descriptive.IsCantorSet C₂)
    (hconv₁ : sInf C₁ ≤ sSup C₂) (hconv₂ : sInf C₂ ≤ sSup C₁)
    (hno_gap₁ : ∀ a b, IsBoundedGap C₁ a b → ¬ C₂ ⊆ Set.Ioo a b)
    (hno_gap₂ : ∀ a b, IsBoundedGap C₂ a b → ¬ C₁ ⊆ Set.Ioo a b)
    (hthick : 1 ≤ newhouseThickness C₁ * newhouseThickness C₂) :
    (C₁ ∩ C₂).Nonempty := by
  refine inter_nonempty_of_bridgeLength hC₁.isCompact hC₁.nonempty hC₂.isCompact hC₂.nonempty
    hconv₁ hconv₂ hno_gap₁ hno_gap₂ fun u₁ u₂ v₁ v₂ hu hv ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact bridge_ge_or_bridge_ge_of_one_le_thickness_mul hthick hu hv true false
  · exact bridge_ge_or_bridge_ge_of_one_le_thickness_mul hthick hu hv false true

/-- **Classical Newhouse Gap Lemma (strict thickness product)**: if `C₁, C₂ ⊆ ℝ` are Cantor sets
whose convex hulls meet, neither is contained in a bounded gap of the other, and
`1 < newhouseThickness C₁ * newhouseThickness C₂`, then `(C₁ ∩ C₂).Nonempty`. -/
theorem newhouse_gap_lemma_strict {C₁ C₂ : Set ℝ}
    (hC₁ : Descriptive.IsCantorSet C₁) (hC₂ : Descriptive.IsCantorSet C₂)
    (hconv₁ : sInf C₁ ≤ sSup C₂) (hconv₂ : sInf C₂ ≤ sSup C₁)
    (hno_gap₁ : ∀ a b, IsBoundedGap C₁ a b → ¬ C₂ ⊆ Set.Ioo a b)
    (hno_gap₂ : ∀ a b, IsBoundedGap C₂ a b → ¬ C₁ ⊆ Set.Ioo a b)
    (hthick : 1 < newhouseThickness C₁ * newhouseThickness C₂) :
    (C₁ ∩ C₂).Nonempty :=
  newhouse_gap_lemma hC₁ hC₂ hconv₁ hconv₂ hno_gap₁ hno_gap₂ hthick.le

private lemma sInf_reflectSet {C : Set ℝ} (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (x : ℝ) :
    sInf (reflectSet x C) = x - sSup C := by
  have hmem : x - sSup C ∈ reflectSet x C := by
    simpa [mem_reflectSet] using hC_comp.isClosed.csSup_mem hC_ne hC_comp.bddAbove
  have hle : ∀ y ∈ reflectSet x C, x - sSup C ≤ y := fun y hy ↦ by
    have h1 := le_csSup hC_comp.bddAbove (mem_reflectSet.mp hy)
    linarith
  exact le_antisymm (csInf_le ⟨x - sSup C, hle⟩ hmem) (le_csInf ⟨x - sSup C, hmem⟩ hle)

private lemma sSup_reflectSet {C : Set ℝ} (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (x : ℝ) :
    sSup (reflectSet x C) = x - sInf C := by
  have hmem : x - sInf C ∈ reflectSet x C := by
    simpa [mem_reflectSet] using hC_comp.isClosed.csInf_mem hC_ne hC_comp.bddBelow
  have hle : ∀ y ∈ reflectSet x C, y ≤ x - sInf C := fun y hy ↦ by
    have h1 := csInf_le hC_comp.bddBelow (mem_reflectSet.mp hy)
    linarith
  exact le_antisymm (csSup_le ⟨x - sInf C, hmem⟩ hle) (le_csSup ⟨x - sInf C, hle⟩ hmem)

/-- **Newhouse--Astels interval sumset criterion**: if `C₁, C₂ ⊆ ℝ` are Cantor sets satisfying
`maxgap C₁ ≤ sSup C₂ - sInf C₂`, `maxgap C₂ ≤ sSup C₁ - sInf C₁`, and
`1 ≤ newhouseThickness C₁ * newhouseThickness C₂`, then their Minkowski sum equals the closed
interval `Set.Icc (sInf C₁ + sInf C₂) (sSup C₁ + sSup C₂)`. -/
theorem add_eq_Icc_of_newhouseThickness {C₁ C₂ : Set ℝ}
    (hC₁ : Descriptive.IsCantorSet C₁) (hC₂ : Descriptive.IsCantorSet C₂)
    (hgap₁ : maxgap C₁ ≤ sSup C₂ - sInf C₂)
    (hgap₂ : maxgap C₂ ≤ sSup C₁ - sInf C₁)
    (hthick : 1 ≤ newhouseThickness C₁ * newhouseThickness C₂) :
    C₁ + C₂ = Set.Icc (sInf C₁ + sInf C₂) (sSup C₁ + sSup C₂) := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro z ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact ⟨add_le_add (csInf_le hC₁.isCompact.bddBelow hy₁) (csInf_le hC₂.isCompact.bddBelow hy₂),
      add_le_add (le_csSup hC₁.isCompact.bddAbove hy₁) (le_csSup hC₂.isCompact.bddAbove hy₂)⟩
  · have hC₂' : Descriptive.IsCantorSet (reflectSet x C₂) := isCantorSet_reflectSet hC₂ x
    have hinf' : sInf (reflectSet x C₂) = x - sSup C₂ :=
      sInf_reflectSet hC₂.isCompact hC₂.nonempty x
    have hsup' : sSup (reflectSet x C₂) = x - sInf C₂ :=
      sSup_reflectSet hC₂.isCompact hC₂.nonempty x
    have hconv₁ : sInf C₁ ≤ sSup (reflectSet x C₂) := by rw [hsup']; linarith [hx.1]
    have hconv₂ : sInf (reflectSet x C₂) ≤ sSup C₁ := by rw [hinf']; linarith [hx.2]
    have hno₁ : ∀ a b, IsBoundedGap C₁ a b → ¬ reflectSet x C₂ ⊆ Set.Ioo a b := by
      intro a b hab hsub
      have ha_mem := hsub (hinf' ▸ hC₂'.isCompact.isClosed.csInf_mem hC₂'.nonempty
        hC₂'.isCompact.bddBelow)
      have hb_mem := hsub (hsup' ▸ hC₂'.isCompact.isClosed.csSup_mem hC₂'.nonempty
        hC₂'.isCompact.bddAbove)
      have hle_max : b - a ≤ maxgap C₁ := by
        obtain ⟨a', b', _, hmax_eq, hle_all⟩ := exists_isBoundedGap_maxgap_of_isCantorSet hC₁
        rw [hmax_eq]
        exact hle_all a b hab
      linarith [ha_mem.1, hb_mem.2]
    have hno₂ : ∀ a b, IsBoundedGap (reflectSet x C₂) a b → ¬ C₁ ⊆ Set.Ioo a b := by
      intro a b hab hsub
      have ha_mem := hsub (hC₁.isCompact.isClosed.csInf_mem hC₁.nonempty hC₁.isCompact.bddBelow)
      have hb_mem := hsub (hC₁.isCompact.isClosed.csSup_mem hC₁.nonempty hC₁.isCompact.bddAbove)
      have hle_max : b - a ≤ maxgap C₂ := by
        obtain ⟨a', b', _, hmax_eq, hle_all⟩ := exists_isBoundedGap_maxgap_of_isCantorSet hC₂
        rw [hmax_eq]
        have hlen := hle_all (x - b) (x - a) ((IsBoundedGap.reflectSet x).mpr
          (by simpa [sub_sub_cancel] using hab))
        linarith
      linarith [ha_mem.1, hb_mem.2]
    have hthick' : 1 ≤ newhouseThickness C₁ * newhouseThickness (reflectSet x C₂) := by
      simpa [newhouseThickness_reflectSet] using hthick
    obtain ⟨z, hz₁, hz₂⟩ := newhouse_gap_lemma hC₁ hC₂' hconv₁ hconv₂ hno₁ hno₂ hthick'
    exact Set.mem_add.mpr ⟨z, hz₁, x - z, mem_reflectSet.mp hz₂, add_sub_cancel z x⟩

end LocalBridgeAndGapLemma

section LateralThicknessCriteria

/-- For any gap presentation `U : GapPresentation C` whose gap lengths `n ↦ (U.gap n).2 -
(U.gap n).1` are non-increasing, Newhouse thickness is bounded above by both lateral thicknesses:
`newhouseThickness C ≤ min U.leftLateralThickness U.rightLateralThickness`. -/
theorem GapPresentation.newhouseThickness_le_min_lateralThickness_of_antitone {C : Set ℝ}
    (U : GapPresentation C) (hanti : Antitone (fun n ↦ (U.gap n).2 - (U.gap n).1)) :
    newhouseThickness C ≤ min U.leftLateralThickness U.rightLateralThickness := by
  rw [newhouseThickness_def, GapPresentation.leftLateralThickness_def,
    GapPresentation.rightLateralThickness_def]
  refine le_min ?_ ?_ <;> refine le_iInf fun n ↦ ?_
  · exact (iInf_le_of_le (U.gap n).1 (iInf_le_of_le (U.gap n).2
      (iInf_le_of_le (U.isGap n) (iInf_le _ false)))).trans
      (ENNReal.div_le_div_right (U.bridgeLength_le_presBridge_of_antitone hanti n false) _)
  · exact (iInf_le_of_le (U.gap n).1 (iInf_le_of_le (U.gap n).2
      (iInf_le_of_le (U.isGap n) (iInf_le _ true)))).trans
      (ENNReal.div_le_div_right (U.bridgeLength_le_presBridge_of_antitone hanti n true) _)

private lemma exists_mem_of_lt_presBridge_true {C : Set ℝ} (U : GapPresentation C)
    {n : ℕ} {d : ℝ} (hlt : ENNReal.ofReal d < U.presBridge n true) :
    ∃ c ∈ C, (U.gap n).2 + d ≤ c := by
  rw [GapPresentation.presBridge_def] at hlt
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hl_br, hl_gt⟩ := lt_iSup_iff.mp hl
  obtain ⟨c, hcC, hlc⟩ := (U.isBridge_true_iff n l).mp hl_br |>.2.1
  have hpos : 0 < l - (U.gap n).2 := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hl_gt)
  have hlt_real : d < l - (U.gap n).2 := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hl_gt
  exact ⟨c, hcC, by linarith⟩

private lemma exists_mem_of_lt_presBridge_false {C : Set ℝ} (U : GapPresentation C)
    {n : ℕ} {d : ℝ} (hlt : ENNReal.ofReal d < U.presBridge n false) :
    ∃ c ∈ C, c ≤ (U.gap n).1 - d := by
  rw [GapPresentation.presBridge_def] at hlt
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hl_br, hl_gt⟩ := lt_iSup_iff.mp hl
  obtain ⟨c, hcC, hcl⟩ := (U.isBridge_false_iff n l).mp hl_br |>.2.1
  have hpos : 0 < (U.gap n).1 - l := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hl_gt)
  have hlt_real : d < (U.gap n).1 - l := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hl_gt
  exact ⟨c, hcC, by linarith⟩

private lemma linked_lateral_step_one {E K : Set ℝ}
    (hE_closed : IsClosed E) (hK_closed : IsClosed K) (hdisj : Disjoint E K)
    (U : GapPresentation E) (V : GapPresentation K)
    (hlat : 1 < U.rightLateralThickness * V.leftLateralThickness)
    {n m : ℕ}
    (hord : (U.gap n).1 < (V.gap m).1 ∧ (V.gap m).1 < (U.gap n).2 ∧ (U.gap n).2 < (V.gap m).2) :
    ∃ p' : ℕ × ℕ, IsLinkedGapPair (U.gap p'.1) (V.gap p'.2) ∧ n + m < p'.1 + p'.2 := by
  rcases hord with ⟨huv₁, hv₁u₂, huv₂⟩
  have hu := U.isGap n
  have hv := V.isGap m
  set GU : ℝ≥0∞ := ENNReal.ofReal ((U.gap n).2 - (U.gap n).1)
  set GV : ℝ≥0∞ := ENNReal.ofReal ((V.gap m).2 - (V.gap m).1)
  set RU : ℝ≥0∞ := U.presBridge n true
  set LV : ℝ≥0∞ := V.presBridge m false
  have hGU_pos : 0 < GU := ENNReal.ofReal_pos.mpr (sub_pos.mpr hu.lt)
  have hGV_pos : 0 < GV := ENNReal.ofReal_pos.mpr (sub_pos.mpr hv.lt)
  have hG_prod_pos : GU * GV ≠ 0 := (ENNReal.mul_pos hGU_pos.ne' hGV_pos.ne').ne'
  have hG_prod_top : GU * GV ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hRU_ge : U.rightLateralThickness * GU ≤ RU := by
    rw [GapPresentation.rightLateralThickness_def]
    exact ENNReal.mul_le_of_le_div (iInf_le _ n)
  have hLV_ge : V.leftLateralThickness * GV ≤ LV := by
    rw [GapPresentation.leftLateralThickness_def]
    exact ENNReal.mul_le_of_le_div (iInf_le _ m)
  have hstrict : GU * GV < RU * LV := by
    calc
      GU * GV = 1 * (GU * GV) := (one_mul _).symm
      _ < (U.rightLateralThickness * V.leftLateralThickness) * (GU * GV) :=
        ENNReal.mul_lt_mul_left hG_prod_pos hG_prod_top hlat
      _ = (U.rightLateralThickness * GU) * (V.leftLateralThickness * GV) := by ring
      _ ≤ RU * LV := mul_le_mul' hRU_ge hLV_ge
  have hcmp : GV < RU ∨ GU < LV := by
    by_contra hnot
    push Not at hnot
    exact hstrict.not_ge ((mul_le_mul' hnot.1 hnot.2).trans_eq (mul_comm _ _))
  rcases hcmp with hlt_bridge | hlt_bridge
  · let d : ℝ := (V.gap m).2 - (U.gap n).2
    have hd_pos : 0 < d := sub_pos.mpr huv₂
    have hd_lt : d < (V.gap m).2 - (V.gap m).1 := by dsimp [d]; linarith
    have hlt_enn : ENNReal.ofReal d < U.presBridge n true :=
      ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hv.lt)).mpr hd_lt).trans hlt_bridge
    obtain ⟨c, hcE, hle_c⟩ := exists_mem_of_lt_presBridge_true U hlt_enn
    have hx_not : (U.gap n).2 + d ∉ E := by
      have heq : (U.gap n).2 + d = (V.gap m).2 := by dsimp [d]; ring
      rw [heq]
      exact Set.disjoint_right.mp hdisj hv.right_mem
    obtain ⟨n', hn'_gt, hmem'⟩ :=
      U.exists_mem_gap_right_of_le_presBridge hE_closed hd_pos hlt_enn.le hx_not ⟨c, hcE, hle_c⟩
    have heq : (U.gap n).2 + d = (V.gap m).2 := by dsimp [d]; ring
    rw [heq] at hmem'
    have hu₂_le_u' : (U.gap n).2 ≤ (U.gap n').1 := by
      by_contra hlt
      exact (U.isGap n').not_mem_of_mem_Ioo ⟨not_le.mp hlt, huv₂.trans hmem'.2⟩ hu.right_mem
    exact ⟨(n', m), Or.inr ⟨hv₁u₂.trans_le hu₂_le_u', hmem'.1, hmem'.2⟩, by omega⟩
  · let d : ℝ := (V.gap m).1 - (U.gap n).1
    have hd_pos : 0 < d := sub_pos.mpr huv₁
    have hd_lt : d < (U.gap n).2 - (U.gap n).1 := by dsimp [d]; linarith
    have hlt_enn : ENNReal.ofReal d < V.presBridge m false :=
      ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hu.lt)).mpr hd_lt).trans hlt_bridge
    obtain ⟨c, hcK, hle_c⟩ := exists_mem_of_lt_presBridge_false V hlt_enn
    have hx_not : (V.gap m).1 - d ∉ K := by
      have heq : (V.gap m).1 - d = (U.gap n).1 := by dsimp [d]; ring
      rw [heq]
      exact Set.disjoint_left.mp hdisj hu.left_mem
    obtain ⟨m', hm'_gt, hmem'⟩ :=
      V.exists_mem_gap_left_of_le_presBridge hK_closed hd_pos hlt_enn.le hx_not ⟨c, hcK, hle_c⟩
    have heq : (V.gap m).1 - d = (U.gap n).1 := by dsimp [d]; ring
    rw [heq] at hmem'
    have hv'₂_le_v₁ : (V.gap m').2 ≤ (V.gap m).1 := by
      by_contra hlt
      exact (V.isGap m').not_mem_of_mem_Ioo ⟨hmem'.1.trans huv₁, not_le.mp hlt⟩ hv.left_mem
    exact ⟨(n, m'), Or.inr ⟨hmem'.1, hmem'.2, hv'₂_le_v₁.trans_lt hv₁u₂⟩, by omega⟩

private lemma false_of_linked_lateralThickness {E K : Set ℝ}
    (hE_closed : IsClosed E) (hK_closed : IsClosed K) (hdisj : Disjoint E K)
    (U : GapPresentation E) (V : GapPresentation K)
    (hL_fin : {p : (ℝ × ℝ) × (ℝ × ℝ) |
      IsBoundedGap E p.1.1 p.1.2 ∧ IsBoundedGap K p.2.1 p.2.2 ∧ IsLinkedGapPair p.1 p.2}.Finite)
    (hL_ne : {p : (ℝ × ℝ) × (ℝ × ℝ) |
      IsBoundedGap E p.1.1 p.1.2 ∧ IsBoundedGap K p.2.1 p.2.2 ∧
        IsLinkedGapPair p.1 p.2}.Nonempty)
    (hlat_RL : 1 < U.rightLateralThickness * V.leftLateralThickness)
    (hlat_LR : 1 < U.leftLateralThickness * V.rightLateralThickness) :
    False := by
  classical
  let L_idx : Set (ℕ × ℕ) := {p : ℕ × ℕ | IsLinkedGapPair (U.gap p.1) (V.gap p.2)}
  have hL_idx_fin : L_idx.Finite :=
    (hL_fin.preimage (U.injective.prodMap V.injective).injOn).subset
      fun p hp ↦ ⟨U.isGap p.1, V.isGap p.2, hp⟩
  obtain ⟨⟨u₀, v₀⟩, hu₀, hv₀, hlink₀⟩ := hL_ne
  obtain ⟨n₀, hn₀⟩ := U.surjective u₀.1 u₀.2 hu₀
  obtain ⟨m₀, hm₀⟩ := V.surjective v₀.1 v₀.2 hv₀
  have hp₀ : (n₀, m₀) ∈ L_idx := by simpa [L_idx, hn₀, hm₀] using hlink₀
  obtain ⟨⟨n, m⟩, hnm_mem, hnm_max⟩ :=
    hL_idx_fin.toFinset.exists_max_image (fun p : ℕ × ℕ ↦ p.1 + p.2)
      ⟨(n₀, m₀), hL_idx_fin.mem_toFinset.mpr hp₀⟩
  have hlink := hL_idx_fin.mem_toFinset.mp hnm_mem
  rcases hlink with hord | hord
  · obtain ⟨p', hlink', hlt⟩ :=
      linked_lateral_step_one hE_closed hK_closed hdisj U V hlat_RL hord
    exact hlt.not_ge (hnm_max p' (hL_idx_fin.mem_toFinset.mpr hlink'))
  · obtain ⟨p', hlink', hlt⟩ :=
      linked_lateral_step_one hK_closed hE_closed hdisj.symm V U
        (mul_comm U.leftLateralThickness V.rightLateralThickness ▸ hlat_LR) hord
    have hmem' : (p'.2, p'.1) ∈ L_idx := hlink'.symm
    have hlt' : n + m < p'.2 + p'.1 := by omega
    exact hlt'.not_ge (hnm_max (p'.2, p'.1) (hL_idx_fin.mem_toFinset.mpr hmem'))

/-- **Half-line lateral-thickness intersection criterion**: let `E ⊆ ℝ` be closed, bounded below,
nonempty, unbounded above, with uniformly bounded gap lengths (`BddAbove (gapLengths E)`) and gap
presentation `U : GapPresentation E`, and let `K ⊆ ℝ` be a compact nonempty subset with gap
presentation `V : GapPresentation K` whose convex hull meets `[sInf E, ∞)` without lying inside a
single bounded gap of `E`. If `1 < U.rightLateralThickness * V.leftLateralThickness` and
`1 < U.leftLateralThickness * V.rightLateralThickness`, then `(E ∩ K).Nonempty`. -/
theorem halfLine_inter_nonempty_of_lateralThickness {E K : Set ℝ}
    (hE_closed : IsClosed E) (hE_bdd : BddBelow E) (hE_ne : E.Nonempty) (hE_unbdd : ¬ BddAbove E)
    (hE_maxgap : BddAbove (gapLengths E)) (U : GapPresentation E)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (V : GapPresentation K)
    (hconv : sInf E ≤ sSup K) (hno_gap : ∀ a b, IsBoundedGap E a b → ¬ K ⊆ Set.Ioo a b)
    (hlat_RL : 1 < U.rightLateralThickness * V.leftLateralThickness)
    (hlat_LR : 1 < U.leftLateralThickness * V.rightLateralThickness) :
    (E ∩ K).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  obtain ⟨u, v, hu, hv, hlink⟩ := exists_linkedGapPair_of_halfLine hE_closed hE_bdd hE_ne
    hE_unbdd hK_comp hK_ne hempty hconv hno_gap
  exact false_of_linked_lateralThickness hE_closed hK_comp.isClosed hempty U V
    (finite_linkedGapPairs_of_bddAbove hE_closed hE_maxgap hK_comp hK_ne hempty)
    ⟨(u, v), hu, hv, hlink⟩ hlat_RL hlat_LR

/-- **Asymmetric Gap Lemma for gap presentations**: if `C₁, C₂ ⊆ ℝ` are compact nonempty sets
with gap presentations `U : GapPresentation C₁` and `V : GapPresentation C₂`, intersecting convex
hulls, neither contained in a bounded gap of the other, and
`1 < U.rightLateralThickness * V.leftLateralThickness` and
`1 < U.leftLateralThickness * V.rightLateralThickness`, then `(C₁ ∩ C₂).Nonempty`. -/
theorem inter_nonempty_of_lateralThickness {C₁ C₂ : Set ℝ}
    (hC₁_comp : IsCompact C₁) (hC₁_ne : C₁.Nonempty) (U : GapPresentation C₁)
    (hC₂_comp : IsCompact C₂) (hC₂_ne : C₂.Nonempty) (V : GapPresentation C₂)
    (hconv₁ : sInf C₁ ≤ sSup C₂) (hconv₂ : sInf C₂ ≤ sSup C₁)
    (hno_gap₁ : ∀ a b, IsBoundedGap C₁ a b → ¬ C₂ ⊆ Set.Ioo a b)
    (hno_gap₂ : ∀ a b, IsBoundedGap C₂ a b → ¬ C₁ ⊆ Set.Ioo a b)
    (hlat_RL : 1 < U.rightLateralThickness * V.leftLateralThickness)
    (hlat_LR : 1 < U.leftLateralThickness * V.rightLateralThickness) :
    (C₁ ∩ C₂).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  obtain ⟨u, v, hu, hv, hlink⟩ := exists_linkedGapPair_of_compact hC₁_comp hC₁_ne hC₂_comp hC₂_ne
    hempty hconv₁ hconv₂ hno_gap₁ hno_gap₂
  have hC₁_bdd : BddAbove (gapLengths C₁) := by
    obtain ⟨r, hr⟩ := hC₁_comp.isBounded.subset_ball 0
    refine ⟨2 * r, ?_⟩
    intro l hl
    obtain ⟨a, b, hab, rfl⟩ := mem_gapLengths.mp hl
    have ha_ball : |a| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hr hab.left_mem
    have hb_ball : |b| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hr hab.right_mem
    have ha : -r ≤ a := (abs_le.mp ha_ball.le).1
    have hb : b ≤ r := (abs_le.mp hb_ball.le).2
    linarith
  exact false_of_linked_lateralThickness hC₁_comp.isClosed hC₂_comp.isClosed hempty U V
    (finite_linkedGapPairs_of_bddAbove hC₁_comp.isClosed hC₁_bdd hC₂_comp hC₂_ne hempty)
    ⟨(u, v), hu, hv, hlink⟩ hlat_RL hlat_LR

/-- **Half-line lateral-thickness sumset criterion**: under the hypotheses of
`PaperLib.Topology.halfLine_inter_nonempty_of_lateralThickness`, if every bounded gap of `E` has
length at most `sSup K - sInf K`, `1 < U.rightLateralThickness * V.rightLateralThickness`, and
`1 < U.leftLateralThickness * V.leftLateralThickness`, then
`Set.Ici (sInf E + sInf K) ⊆ E + K`. -/
theorem Ici_subset_add_of_lateralThickness {E K : Set ℝ}
    (hE_closed : IsClosed E) (hE_bdd : BddBelow E) (hE_ne : E.Nonempty) (hE_unbdd : ¬ BddAbove E)
    (hE_maxgap : BddAbove (gapLengths E)) (U : GapPresentation E)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (V : GapPresentation K)
    (hgap_E : ∀ a b, IsBoundedGap E a b → b - a ≤ sSup K - sInf K)
    (hlat_RR : 1 < U.rightLateralThickness * V.rightLateralThickness)
    (hlat_LL : 1 < U.leftLateralThickness * V.leftLateralThickness) :
    Set.Ici (sInf E + sInf K) ⊆ E + K := by
  intro x hx
  have hinf' : sInf (reflectSet x K) = x - sSup K := sInf_reflectSet hK_comp hK_ne x
  have hsup' : sSup (reflectSet x K) = x - sInf K := sSup_reflectSet hK_comp hK_ne x
  have hK'_comp : IsCompact (reflectSet x K) :=
    (isCompact_Icc (a := x - sSup K) (b := x - sInf K)).of_isClosed_subset
      (isClosed_reflectSet hK_comp.isClosed x) fun y hy ↦
        ⟨by have h1 := le_csSup hK_comp.bddAbove (mem_reflectSet.mp hy); linarith,
         by have h1 := csInf_le hK_comp.bddBelow (mem_reflectSet.mp hy); linarith⟩
  have hK'_ne : (reflectSet x K).Nonempty :=
    ⟨x - sInf K, by simpa [mem_reflectSet] using hK_comp.isClosed.csInf_mem hK_ne hK_comp.bddBelow⟩
  have hconv : sInf E ≤ sSup (reflectSet x K) := by rw [hsup']; linarith [Set.mem_Ici.mp hx]
  have hno_gap : ∀ a b, IsBoundedGap E a b → ¬ reflectSet x K ⊆ Set.Ioo a b := by
    intro a b hab hsub
    have ha_mem := hsub (hinf' ▸ hK'_comp.isClosed.csInf_mem hK'_ne hK'_comp.bddBelow)
    have hb_mem := hsub (hsup' ▸ hK'_comp.isClosed.csSup_mem hK'_ne hK'_comp.bddAbove)
    have hle := hgap_E a b hab
    linarith [ha_mem.1, hb_mem.2]
  have hlat_RL : 1 < U.rightLateralThickness * (V.reflect x).leftLateralThickness := by
    simpa [GapPresentation.leftLateralThickness_reflect] using hlat_RR
  have hlat_LR : 1 < U.leftLateralThickness * (V.reflect x).rightLateralThickness := by
    simpa [GapPresentation.rightLateralThickness_reflect] using hlat_LL
  obtain ⟨z, hzE, hzK'⟩ := halfLine_inter_nonempty_of_lateralThickness hE_closed hE_bdd hE_ne
    hE_unbdd hE_maxgap U hK'_comp hK'_ne (V.reflect x) hconv hno_gap hlat_RL hlat_LR
  exact Set.mem_add.mpr ⟨z, hzE, x - z, mem_reflectSet.mp hzK', add_sub_cancel z x⟩

end LateralThicknessCriteria

section BenchmarkInstantiations

/-- The infimum of the middle-third Cantor subdivision limit set is `0`. -/
theorem sInf_middleThirdTree_limitSet : sInf middleThirdTree.limitSet = 0 := by
  have h0 : (0 : ℝ) ∈ middleThirdTree.limitSet :=
    middleThirdTree_left_nil ▸ middleThirdTree.left_mem_limitSet []
  have hle : ∀ x ∈ middleThirdTree.limitSet, (0 : ℝ) ≤ x := fun x hx ↦
    middleThirdTree_left_nil ▸ (middleThirdTree.limitSet_subset_root_interval hx).1
  exact le_antisymm (csInf_le ⟨0, hle⟩ h0) (le_csInf ⟨0, h0⟩ hle)

/-- The supremum of the middle-third Cantor subdivision limit set is `1`. -/
theorem sSup_middleThirdTree_limitSet : sSup middleThirdTree.limitSet = 1 := by
  have h1 : (1 : ℝ) ∈ middleThirdTree.limitSet :=
    middleThirdTree_right_nil ▸ middleThirdTree.right_mem_limitSet []
  have hle : ∀ x ∈ middleThirdTree.limitSet, x ≤ (1 : ℝ) := fun x hx ↦
    middleThirdTree_right_nil ▸ (middleThirdTree.limitSet_subset_root_interval hx).2
  exact le_antisymm (csSup_le ⟨1, h1⟩ hle) (le_csSup ⟨1, hle⟩ h1)

/-- The maximal bounded gap length of the middle-third Cantor subdivision limit set is `1 / 3`. -/
theorem maxgap_middleThirdTree_limitSet : maxgap middleThirdTree.limitSet = 1 / 3 := by
  have hgap_root : IsBoundedGap middleThirdTree.limitSet (1 / 3) (2 / 3) :=
    middleThirdTree_gapLeft_nil ▸ middleThirdTree_gapRight_nil ▸
      middleThirdTree.isBoundedGap_gap []
  have hmem : (1 / 3 : ℝ) ∈ gapLengths middleThirdTree.limitSet :=
    mem_gapLengths.mpr ⟨1 / 3, 2 / 3, hgap_root, by norm_num⟩
  have hle : ∀ l ∈ gapLengths middleThirdTree.limitSet, l ≤ (1 / 3 : ℝ) := by
    intro l hl
    obtain ⟨a, b, hab, rfl⟩ := mem_gapLengths.mp hl
    obtain ⟨w, rfl, rfl⟩ := middleThirdTree.isBoundedGap_limitSet_iff.mp hab
    rw [middleThirdTree_gap_sub w]
    calc
      (1 / 3 : ℝ) ^ (w.length + 1) ≤ (1 / 3 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 3 := pow_one _
  rw [maxgap_def]
  exact le_antisymm (csSup_le ⟨1 / 3, hmem⟩ hle) (le_csSup ⟨1 / 3, hle⟩ hmem)

/-- **Steinhaus sumset theorem via Newhouse--Astels thickness**: the Minkowski sum of the
middle-third Cantor subdivision limit set with itself equals `[0, 2]`. -/
theorem middleThirdTree_limitSet_add_self :
    middleThirdTree.limitSet + middleThirdTree.limitSet = Set.Icc 0 2 := by
  have hC := middleThirdTree.isCantorSet_limitSet
  have hgap : maxgap middleThirdTree.limitSet ≤
      sSup middleThirdTree.limitSet - sInf middleThirdTree.limitSet := by
    rw [maxgap_middleThirdTree_limitSet, sSup_middleThirdTree_limitSet,
      sInf_middleThirdTree_limitSet]
    norm_num
  have hthick : 1 ≤
      newhouseThickness middleThirdTree.limitSet * newhouseThickness middleThirdTree.limitSet := by
    have h1 := one_le_newhouseThickness_middleThirdTree
    calc
      (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
      _ ≤ newhouseThickness middleThirdTree.limitSet * newhouseThickness middleThirdTree.limitSet :=
        mul_le_mul' h1 h1
  have hadd := add_eq_Icc_of_newhouseThickness hC hC hgap hgap hthick
  rw [sInf_middleThirdTree_limitSet, sSup_middleThirdTree_limitSet] at hadd
  convert hadd using 2 <;> norm_num

end BenchmarkInstantiations

end PaperLib.Topology
