module

public import PaperLib.Combinatorics.MinDegreeThreshold.Conjectures

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.OddGirthHom
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.LinearRemovalCounting
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.GoodEdgeCounting
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.LinearRemovalLower
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.LinearRemovalCases

/-!
# Case 3 Upper Bound (`1 / 4`) and Master Three-Case Theorem for `3`-Chromatic Linear Removal

This module completes the unconditional proof of the Gishboliner–Jin–Sudakov three-case theorem
on the linear removal threshold of finite `3`-chromatic simple graphs under standard Lean axioms:
1. **Case 3 upper bound (`linRemovalThreshold_le_quarter_of_isCriticalEdge_and_triangleFree`)**:
   applying Szemerédi's regularity lemma at minimum degree `(1 / 4 + η) n`, the reduced graph `R'`
   either contains `K_3` or `C_5` (giving `Ω(n ^ |V(H)|)` copies via regularity counting), is
   non-bipartite `{K_3, C_5}`-free with `C_5`-free `H` (giving `C_7 ⊑ R'` and `H →g C_7`), is
   bipartite (forcing every copy of `H` to contain a good edge), or admits a homomorphism to `C_7`
   via `OddGirthHom` while `C_5 ⊑ H` (forcing every copy of `H` to contain a good edge via
   the `Fin 7` subset-coloring lemma).
2. **Master theorem (`linRemovalThreshold_eq_gjsThreeChromaticLinRemovalValue`)**: combines the
   lower bounds (`LinearRemovalLower`) and all three upper bounds (`LinearRemovalCases`
   and Case 3) into `H.linRemovalThreshold = gjsThreeChromaticLinRemovalValue H`.

## Main declarations

* `PaperLib.SimpleGraph.linRemovalThreshold_le_quarter_of_isCriticalEdge_and_triangleFree`
* `PaperLib.SimpleGraph.linRemovalThreshold_eq_gjsThreeChromaticLinRemovalValue`

## References

* L. Gishboliner, Z. Jin, and B. Sudakov, *The minimum degree removal lemma thresholds*, J. Combin.
  Theory Ser. B **166** (2024), 203–221.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

section CaseThreeUpper

/-- Interedge count equals edge density times product of part sizes for nonempty parts. -/
private lemma card_interedges_eq_edgeDensity_mul {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (hX : 0 < #X) (hY : 0 < #Y) :
    (#(G.interedges X Y) : ℝ) = (G.edgeDensity X Y : ℝ) * ((#X : ℝ) * (#Y : ℝ)) := by
  rw [SimpleGraph.edgeDensity, Rel.edgeDensity]
  push_cast
  have hX' : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX
  have hY' : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr hY
  rw [div_mul_cancel₀ _ (by positivity)]
  rfl

/-- Splitting a finite sum over `S` into three exceptional subsets `A, B, C ⊆ S` (bounded by `M`)
and the remainder `S \ (A ∪ B ∪ C)` (bounded by `M * d`). -/
private lemma sum_le_of_union_cover {α : Type*} (S A B C : Finset α)
    (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) (f : α → ℝ) (M d : ℝ)
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hbig : ∀ x ∈ S, f x ≤ M)
    (hsmall : ∀ x ∈ S, x ∉ A → x ∉ B → x ∉ C → f x ≤ M * d) :
    ∑ x ∈ S, f x ≤ M * ((#A : ℝ) + (#B : ℝ) + (#C : ℝ) + d * (#S : ℝ)) := by
  classical
  let U := A ∪ B ∪ C
  have hUS : U ⊆ S := Finset.union_subset (Finset.union_subset hA hB) hC
  have hsplit : ∑ x ∈ S, f x = ∑ x ∈ U, f x + ∑ x ∈ S \ U, f x := by
    rw [← Finset.sum_sdiff hUS, add_comm]
  have h1 : ∑ x ∈ U, f x ≤ (#U : ℝ) * M := by
    calc
      ∑ x ∈ U, f x ≤ ∑ _x ∈ U, M := Finset.sum_le_sum fun x hx ↦ hbig x (hUS hx)
      _ = (#U : ℝ) * M := by simp [Finset.sum_const]
  have hU_card : (#U : ℝ) ≤ (#A : ℝ) + (#B : ℝ) + (#C : ℝ) := by
    have hnat : #U ≤ #A + #B + #C :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact_mod_cast hnat
  have h2 : ∑ x ∈ S \ U, f x ≤ (#S : ℝ) * (M * d) := by
    have hle : ∑ x ∈ S \ U, f x ≤ ∑ _x ∈ S \ U, (M * d) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
      exact hsmall x hxS
        (fun h ↦ hxU (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        (fun h ↦ hxU (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        (fun h ↦ hxU (Finset.mem_union_right _ h))
    have hcard : (#(S \ U) : ℝ) ≤ (#S : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    calc
      ∑ x ∈ S \ U, f x ≤ (#(S \ U) : ℝ) * (M * d) := by
        simpa [Finset.sum_const] using hle
      _ ≤ (#S : ℝ) * (M * d) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hM hd)
  have h1' : (#U : ℝ) * M ≤ ((#A : ℝ) + (#B : ℝ) + (#C : ℝ)) * M :=
    mul_le_mul_of_nonneg_right hU_card hM
  rw [hsplit]
  linarith

/-- If two active clusters `U₁` of `p` and `U₂` of `q` share a regular dense neighbor `Z`, then
the edge `(p, q)` is `((d * η / 8) ^ 2 / (16 * M ^ 3))`-good. -/
private lemma isGoodEdge_of_common_reduced_neighbor {n m M : ℕ} {d η ξ : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd_pos : 0 < d) (hη_pos : 0 < η) (hξ_le_η4 : ξ ≤ η / 4)
    (hξ_le_quarter : ξ ≤ 1 / 4) (hξ_le_d2 : ξ ≤ d / 2)
    (hM_pos : 0 < M) (hn_div_2M : (n : ℝ) / (2 * (M : ℝ)) ≤ (m : ℝ))
    {p q : Fin n} (hpq : G.Adj p q)
    {U₁ U₂ Z : Finset (Fin n)}
    (hA₁_ge : (η / 4) * (#U₁ : ℝ) ≤ (#(G.neighborFinset p ∩ U₁) : ℝ))
    (hA₂_ge : (η / 4) * (#U₂ : ℝ) ≤ (#(G.neighborFinset q ∩ U₂) : ℝ))
    (hU₁m : (m : ℝ) ≤ (#U₁ : ℝ)) (hU₂m : (m : ℝ) ≤ (#U₂ : ℝ))
    (hZm : (m : ℝ) ≤ (#Z : ℝ))
    (hZU₁_unif : G.IsUniform ξ Z U₁) (hZU₁_den : d ≤ (G.edgeDensity Z U₁ : ℝ))
    (hZU₂_unif : G.IsUniform ξ Z U₂) (hZU₂_den : d ≤ (G.edgeDensity Z U₂ : ℝ)) :
    IsGoodEdge G ((d * η / 8) ^ 2 / (16 * (M : ℝ) ^ 3)) p q := by
  refine ⟨hpq, ?_⟩
  let A₁ := G.neighborFinset p ∩ U₁
  let A₂ := G.neighborFinset q ∩ U₂
  let B₁ := Z.filter fun a ↦ (#(G.neighborFinset a ∩ A₁) : ℝ) < (d - ξ) * (#A₁ : ℝ)
  let B₂ := Z.filter fun a ↦ (#(G.neighborFinset a ∩ A₂) : ℝ) < (d - ξ) * (#A₂ : ℝ)
  have hB₁_lt : (#B₁ : ℝ) < (#Z : ℝ) * ξ :=
    card_lowDeg_lt_of_isUniform G hd_pos hZU₁_unif hZU₁_den Finset.inter_subset_right
      (by nlinarith)
  have hB₂_lt : (#B₂ : ℝ) < (#Z : ℝ) * ξ :=
    card_lowDeg_lt_of_isUniform G hd_pos hZU₂_unif hZU₂_den Finset.inter_subset_right
      (by nlinarith)
  let Zgood := Z \ (B₁ ∪ B₂)
  have hZgood_card : (1 / 2 : ℝ) * (m : ℝ) ≤ (#Zgood : ℝ) := by
    have hnat : #Z ≤ #Zgood + #B₁ + #B₂ := by
      have hsub : Z ⊆ Zgood ∪ (B₁ ∪ B₂) := fun a ha ↦ by
        by_cases hmem : a ∈ B₁ ∪ B₂
        · exact Finset.mem_union_right _ hmem
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hmem⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le B₁ B₂
      omega
    have hR : (#Z : ℝ) ≤ (#Zgood : ℝ) + (#B₁ : ℝ) + (#B₂ : ℝ) := by
      exact_mod_cast hnat
    nlinarith
  have hper_Zgood : ∀ a ∈ Zgood,
      ((d * η / 8) * (m : ℝ)) ^ 2 ≤
        (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
        (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) := by
    intro a ha
    have haZ : a ∈ Z := (Finset.mem_sdiff.mp ha).1
    have haNot : a ∉ B₁ ∪ B₂ := (Finset.mem_sdiff.mp ha).2
    have ha1 : (d - ξ) * (#A₁ : ℝ) ≤ (#(G.neighborFinset a ∩ A₁) : ℝ) := by
      by_contra hlt; push Not at hlt
      exact haNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haZ, hlt⟩))
    have ha2 : (d - ξ) * (#A₂ : ℝ) ≤ (#(G.neighborFinset a ∩ A₂) : ℝ) := by
      by_contra hlt; push Not at hlt
      exact haNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haZ, hlt⟩))
    have hsub1 : (#(G.neighborFinset a ∩ A₁) : ℝ) ≤
        (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left
        Finset.inter_subset_left))
    have hsub2 : (#(G.neighborFinset a ∩ A₂) : ℝ) ≤
        (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left
        Finset.inter_subset_left))
    have hd_half : d / 2 ≤ d - ξ := by linarith
    have hA₁_m : (η / 4) * (m : ℝ) ≤ (#A₁ : ℝ) :=
      (mul_le_mul_of_nonneg_left hU₁m (by positivity)).trans hA₁_ge
    have hA₂_m : (η / 4) * (m : ℝ) ≤ (#A₂ : ℝ) :=
      (mul_le_mul_of_nonneg_left hU₂m (by positivity)).trans hA₂_ge
    have hp_ge :
        (d * η / 8) * (m : ℝ) ≤ (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) := by
      have h1 : (d / 2) * ((η / 4) * (m : ℝ)) ≤ (d - ξ) * (#A₁ : ℝ) :=
        mul_le_mul hd_half hA₁_m (by positivity) (by linarith)
      linarith
    have hq_ge :
        (d * η / 8) * (m : ℝ) ≤ (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) := by
      have h1 : (d / 2) * ((η / 4) * (m : ℝ)) ≤ (d - ξ) * (#A₂ : ℝ) :=
        mul_le_mul hd_half hA₂_m (by positivity) (by linarith)
      linarith
    rw [sq]
    exact mul_le_mul hp_ge hq_ge (by positivity) (Nat.cast_nonneg _)
  have hsum_Zgood :
      ((d * η / 8) ^ 2 / 2) * (m : ℝ) ^ 3 ≤
        ∑ a : Fin n,
          (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
          (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) := by
    calc
      ((d * η / 8) ^ 2 / 2) * (m : ℝ) ^ 3
        = ((1 / 2 : ℝ) * (m : ℝ)) * (((d * η / 8) * (m : ℝ)) ^ 2) := by ring
      _ ≤ (#Zgood : ℝ) * (((d * η / 8) * (m : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hZgood_card (by positivity)
      _ = ∑ _a ∈ Zgood, (((d * η / 8) * (m : ℝ)) ^ 2) := by simp [Finset.sum_const]
      _ ≤ ∑ a ∈ Zgood,
            (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
            (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) := Finset.sum_le_sum hper_Zgood
      _ ≤ ∑ a : Fin n,
            (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
            (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ by positivity
  have hm3 : (n : ℝ) ^ 3 / (8 * (M : ℝ) ^ 3) ≤ (m : ℝ) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hn_div_2M 3
    rw [div_pow, mul_pow] at hpow
    simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using hpow
  refine le_trans ?_ hsum_Zgood
  have hcg : ((d * η / 8) ^ 2 / (16 * (M : ℝ) ^ 3)) * (n : ℝ) ^ 3 =
      ((d * η / 8) ^ 2 / 2) * ((n : ℝ) ^ 3 / (8 * (M : ℝ) ^ 3)) := by ring
  rw [hcg]
  exact mul_le_mul_of_nonneg_left hm3 (by positivity)

/-- **Case D3 helper**: if the reduced graph `R'` is bipartite and every bad edge lacks a common
`R'`-neighbor between its active cluster sets, then `Gbad` is `2`-colorable. -/
private lemma gbad_colorable_two_of_reduced_bip {α V : Type*} [Fintype α]
    (R' : SimpleGraph α) [DecidableRel R'.Adj] (Gbad : SimpleGraph V)
    (Act : V → Finset α) {η : ℝ} (hη_pos : 0 < η) (hcard_pos : 0 < Fintype.card α)
    (hR'_deg : ∀ X : α,
      ((1 : ℝ) / 4 + η / 2) * (Fintype.card α : ℝ) ≤ (R'.degree X : ℝ))
    (hAct_card : ∀ v : V, ((1 : ℝ) / 4 + η / 2) * (Fintype.card α : ℝ) ≤ (#(Act v) : ℝ))
    (hno_common : ∀ {p q : V}, Gbad.Adj p q →
      ∀ {U₁ U₂ Z : α}, U₁ ∈ Act p → U₂ ∈ Act q →
      R'.Adj Z U₁ → R'.Adj Z U₂ → False)
    (hR'_bip : R'.Colorable 2) : Gbad.Colorable 2 := by
  classical
  obtain ⟨cR⟩ := hR'_bip
  let k' : ℕ := Fintype.card α
  let A0 : Finset α := Finset.univ.filter fun U ↦ cR U = 0
  let A1 : Finset α := Finset.univ.filter fun U ↦ cR U = 1
  have hA_sum : #A0 + #A1 = k' := by
    have h1 : A0 ∪ A1 = Finset.univ := by
      ext U; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true, A0, A1]
      generalize cR U = x; fin_cases x <;> decide
    have h2 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun U h0 h1 ↦ by
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact absurd e1 (by decide)
    rw [← Finset.card_union_of_disjoint h2, h1, Finset.card_univ]
  let smallC : Fin 2 := if #A0 ≤ #A1 then 0 else 1
  let Small : Finset α := Finset.univ.filter fun U ↦ cR U = smallC
  let Big : Finset α := Finset.univ.filter fun U ↦ cR U ≠ smallC
  have hSmall_le : (#Small : ℝ) ≤ (k' : ℝ) / 2 := by
    have hnat : 2 * #Small ≤ k' := by
      dsimp only [Small, smallC]
      split_ifs with hle
      · change 2 * #A0 ≤ k'; omega
      · change 2 * #A1 ≤ k'; omega
    have hR : 2 * (#Small : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hnat
    linarith
  have hBig_nb_in_Small : ∀ U ∈ Big, R'.neighborFinset U ⊆ Small := fun U hU Z hZ ↦ by
    have hne : cR U ≠ cR Z := cR.valid ((R'.mem_neighborFinset U Z).mp hZ)
    have hUb : cR U ≠ smallC := (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ Z, ?_⟩
    revert hne hUb; generalize cR U = cu; generalize cR Z = cz; generalize smallC = sc
    fin_cases cu <;> fin_cases cz <;> fin_cases sc <;> decide
  refine ⟨Coloring.mk (fun v : V ↦ if (Act v ∩ Big).Nonempty then 1 else 0)
    fun {p q} hpq heq ↦ ?_⟩
  have hkp_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hcard_pos
  by_cases hp : (Act p ∩ Big).Nonempty <;> by_cases hq : (Act q ∩ Big).Nonempty
  · obtain ⟨U₁, hU₁⟩ := hp; obtain ⟨U₂, hU₂⟩ := hq
    have hN₁ : R'.neighborFinset U₁ ⊆ Small :=
      hBig_nb_in_Small U₁ (Finset.mem_inter.mp hU₁).2
    have hN₂ : R'.neighborFinset U₂ ⊆ Small :=
      hBig_nb_in_Small U₂ (Finset.mem_inter.mp hU₂).2
    have hne_inter : (R'.neighborFinset U₁ ∩ R'.neighborFinset U₂).Nonempty := by
      apply Finset.card_pos.mp
      have hun := Finset.card_union_add_card_inter
        (R'.neighborFinset U₁) (R'.neighborFinset U₂)
      have hle : #(R'.neighborFinset U₁ ∪ R'.neighborFinset U₂) ≤ #Small :=
        Finset.card_le_card (Finset.union_subset hN₁ hN₂)
      have hunR : (#(R'.neighborFinset U₁ ∪ R'.neighborFinset U₂) : ℝ) +
          (#(R'.neighborFinset U₁ ∩ R'.neighborFinset U₂) : ℝ) =
          (R'.degree U₁ : ℝ) + (R'.degree U₂ : ℝ) := by
        rw [← R'.card_neighborFinset_eq_degree, ← R'.card_neighborFinset_eq_degree]
        exact_mod_cast hun
      have hleR : (#(R'.neighborFinset U₁ ∪ R'.neighborFinset U₂) : ℝ) ≤ (#Small : ℝ) :=
        Nat.cast_le.mpr hle
      have hpos : (0 : ℝ) < (#(R'.neighborFinset U₁ ∩ R'.neighborFinset U₂) : ℝ) := by
        nlinarith [hR'_deg U₁, hR'_deg U₂]
      exact_mod_cast hpos
    obtain ⟨Z, hZ⟩ := hne_inter
    exact hno_common hpq (Finset.mem_inter.mp hU₁).1 (Finset.mem_inter.mp hU₂).1
      ((R'.mem_neighborFinset U₁ Z).mp (Finset.mem_inter.mp hZ).1).symm
      ((R'.mem_neighborFinset U₂ Z).mp (Finset.mem_inter.mp hZ).2).symm
  · simp only [hp, hq, ite_true, ite_false] at heq; exact absurd heq (by decide)
  · simp only [hp, hq, ite_true, ite_false] at heq; exact absurd heq (by decide)
  · have hpS : Act p ⊆ Small := fun U hU ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ U, ?_⟩
      by_contra hne
      exact hp ⟨U, Finset.mem_inter.mpr
        ⟨hU, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hne⟩⟩⟩
    have hqS : Act q ⊆ Small := fun U hU ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ U, ?_⟩
      by_contra hne
      exact hq ⟨U, Finset.mem_inter.mpr
        ⟨hU, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hne⟩⟩⟩
    have hne_inter : (Act p ∩ Act q).Nonempty := by
      apply Finset.card_pos.mp
      have hun := Finset.card_union_add_card_inter (Act p) (Act q)
      have hle : #(Act p ∪ Act q) ≤ #Small :=
        Finset.card_le_card (Finset.union_subset hpS hqS)
      have hunR : (#(Act p ∪ Act q) : ℝ) + (#(Act p ∩ Act q) : ℝ) =
          (#(Act p) : ℝ) + (#(Act q) : ℝ) := by exact_mod_cast hun
      have hleR : (#(Act p ∪ Act q) : ℝ) ≤ (#Small : ℝ) := Nat.cast_le.mpr hle
      have hpos : (0 : ℝ) < (#(Act p ∩ Act q) : ℝ) := by
        nlinarith [hAct_card p, hAct_card q]
      exact_mod_cast hpos
    obtain ⟨U, hU⟩ := hne_inter
    have hZ_ne : (R'.neighborFinset U).Nonempty := by
      apply Finset.card_pos.mp
      rw [R'.card_neighborFinset_eq_degree]
      have hpos : (0 : ℝ) < (R'.degree U : ℝ) := by nlinarith [hR'_deg U]
      exact_mod_cast hpos
    obtain ⟨Z, hZ⟩ := hZ_ne
    have hZU : R'.Adj Z U := ((R'.mem_neighborFinset U Z).mp hZ).symm
    exact hno_common hpq (Finset.mem_inter.mp hU).1 (Finset.mem_inter.mp hU).2 hZU hZU

/-- **Case D4 helper**: if the non-bipartite reduced graph `R'` admits a homomorphism to `C_7`
and every bad edge lacks a common `R'`-neighbor between its active cluster sets, then `Gbad`
admits a homomorphism to `C_7`. -/
private lemma gbad_hom_cycleGraph_seven_of_reduced_hom {α V : Type*} [Fintype α]
    (R' : SimpleGraph α) [DecidableRel R'.Adj] (Gbad : SimpleGraph V)
    (Act : V → Finset α) {η : ℝ} (hη_pos : 0 < η) (hcard_pos : 0 < Fintype.card α)
    (hR'_deg : ∀ X : α,
      ((1 : ℝ) / 4 + η / 2) * (Fintype.card α : ℝ) ≤ (R'.degree X : ℝ))
    (hAct_card : ∀ v : V, ((1 : ℝ) / 4 + η / 2) * (Fintype.card α : ℝ) ≤ (#(Act v) : ℝ))
    (hno_common : ∀ {p q : V}, Gbad.Adj p q →
      ∀ {U₁ U₂ Z : α}, U₁ ∈ Act p → U₂ ∈ Act q →
      R'.Adj Z U₁ → R'.Adj Z U₂ → False)
    (hR'_bip : ¬ R'.Colorable 2) (hom7 : R' →g cycleGraph 7) :
    Nonempty (Gbad →g cycleGraph 7) := by
  classical
  let k' : ℕ := Fintype.card α
  let W7 : Fin 7 → Finset α := fun i ↦ Finset.univ.filter fun U ↦ hom7 U = i
  have hW7_sum : ∑ i : Fin 7, #(W7 i) = k' := by
    have h := (Finset.card_eq_sum_card_fiberwise (f := hom7) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    simpa [W7, k'] using h
  have hW7_ne : ∀ i : Fin 7, (W7 i).Nonempty := fun i ↦ by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hno : ∀ U : α, hom7 U ≠ i := fun U hU ↦
      Finset.notMem_empty U (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩)
    let colP : Fin 7 → Fin 2 := fun j ↦
      let d : ℕ := (j - i).val
      if d % 2 = 0 then 0 else 1
    have h2 : R'.Colorable 2 :=
      ⟨Coloring.mk (fun U ↦ colP (hom7 U)) fun {U V} hUV ↦ by
        have hadj := hom7.map_adj hUV
        have hU := hno U; have hV := hno V
        dsimp only [colP]
        generalize hom7 U = a at hadj hU
        generalize hom7 V = b at hadj hV
        revert hadj hU hV
        fin_cases i <;> fin_cases a <;> fin_cases b <;> decide⟩
    exact hR'_bip h2
  let δ₀ : ℝ := ((1 : ℝ) / 4 + η / 2) * (k' : ℝ)
  have hR'_deg_δ : ∀ X : α, δ₀ ≤ (R'.degree X : ℝ) := hR'_deg
  have hAct_δ : ∀ v : V, δ₀ ≤ (#(Act v) : ℝ) := hAct_card
  have hkp_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hk'_lt_4δ : (k' : ℝ) < 4 * δ₀ := by dsimp only [δ₀]; nlinarith
  have hnb_sub : ∀ (i : Fin 7) (U : α), U ∈ W7 i →
      R'.neighborFinset U ⊆ W7 (i - 1) ∪ W7 (i + 1) := fun i U hU Z hZ ↦ by
    have hi : hom7 U = i := (Finset.mem_filter.mp hU).2
    have hadj : (cycleGraph 7).Adj i (hom7 Z) := hi ▸ hom7.map_adj
      ((R'.mem_neighborFinset U Z).mp hZ)
    have hcases : hom7 Z = i - 1 ∨ hom7 Z = i + 1 := by
      revert hadj; generalize hom7 Z = j
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, h⟩)
  have hpair_ge : ∀ i : Fin 7,
      δ₀ ≤ (#(W7 (i - 1)) : ℝ) + (#(W7 (i + 1)) : ℝ) := fun i ↦ by
    obtain ⟨Z, hZ⟩ := hW7_ne i
    have h1 : R'.degree Z ≤ #(W7 (i - 1)) + #(W7 (i + 1)) := by
      rw [← R'.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card (hnb_sub i Z hZ)).trans (Finset.card_union_le _ _)
    have h1R : (R'.degree Z : ℝ) ≤ (#(W7 (i - 1)) : ℝ) + (#(W7 (i + 1)) : ℝ) := by
      exact_mod_cast h1
    exact (hR'_deg_δ Z).trans h1R
  have hW7_sumR : ∀ i : Fin 7,
      (#(W7 i) : ℝ) + (#(W7 (i + 1)) : ℝ) + (#(W7 (i + 2)) : ℝ) +
      (#(W7 (i + 3)) : ℝ) + (#(W7 (i + 4)) : ℝ) + (#(W7 (i + 5)) : ℝ) +
      (#(W7 (i + 6)) : ℝ) = (k' : ℝ) := fun i ↦ by
    have hnat : #(W7 i) + #(W7 (i + 1)) + #(W7 (i + 2)) + #(W7 (i + 3)) +
        #(W7 (i + 4)) + #(W7 (i + 5)) + #(W7 (i + 6)) = k' := by
      rw [← hW7_sum]
      have hperm : (∑ j : Fin 7, #(W7 j)) =
          #(W7 i) + #(W7 (i + 1)) + #(W7 (i + 2)) + #(W7 (i + 3)) +
          #(W7 (i + 4)) + #(W7 (i + 5)) + #(W7 (i + 6)) := by
        rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j ↦ #(W7 j)), Fin.sum_univ_seven]
        simp only [Equiv.coe_addLeft, add_zero]
      exact hperm.symm
    exact_mod_cast hnat
  have hW_lt_δ : ∀ i : Fin 7, (#(W7 i) : ℝ) < δ₀ := fun i ↦ by
    have hs := hW7_sumR i
    have p1 : δ₀ ≤ (#(W7 (i + 6)) : ℝ) + (#(W7 (i + 1)) : ℝ) := by
      simpa [show i - 1 = i + 6 by fin_cases i <;> decide] using hpair_ge i
    have p2 : δ₀ ≤ (#(W7 (i + 2)) : ℝ) + (#(W7 (i + 4)) : ℝ) := by
      simpa [show i + 3 - 1 = i + 2 by fin_cases i <;> decide,
        show i + 3 + 1 = i + 4 by fin_cases i <;> decide] using hpair_ge (i + 3)
    have p3 : δ₀ ≤ (#(W7 (i + 3)) : ℝ) + (#(W7 (i + 5)) : ℝ) := by
      simpa [show i + 4 - 1 = i + 3 by fin_cases i <;> decide,
        show i + 4 + 1 = i + 5 by fin_cases i <;> decide] using hpair_ge (i + 4)
    linarith
  have hpair_lt_2δ : ∀ i : Fin 7,
      (#(W7 (i - 1)) : ℝ) + (#(W7 (i + 1)) : ℝ) < 2 * δ₀ := fun i ↦ by
    have hs := hW7_sumR i
    have h6 : i - 1 = i + 6 := by fin_cases i <;> decide
    have p1 : δ₀ ≤ (#(W7 i) : ℝ) + (#(W7 (i + 2)) : ℝ) := by
      simpa [show i + 1 - 1 = i by fin_cases i <;> decide,
        show i + 1 + 1 = i + 2 by fin_cases i <;> decide] using hpair_ge (i + 1)
    have p2 : δ₀ ≤ (#(W7 (i + 3)) : ℝ) + (#(W7 (i + 5)) : ℝ) := by
      simpa [show i + 4 - 1 = i + 3 by fin_cases i <;> decide,
        show i + 4 + 1 = i + 5 by fin_cases i <;> decide] using hpair_ge (i + 4)
    rw [h6]; linarith [Nat.cast_nonneg (α := ℝ) (#(W7 (i + 4)))]
  have htriple_lt_2δ : ∀ i : Fin 7,
      (#(W7 (i - 1)) : ℝ) + (#(W7 (i + 1)) : ℝ) + (#(W7 (i + 3)) : ℝ) <
        2 * δ₀ := fun i ↦ by
    have hs := hW7_sumR i
    have h6 : i - 1 = i + 6 := by fin_cases i <;> decide
    have p1 : δ₀ ≤ (#(W7 (i + 2)) : ℝ) + (#(W7 (i + 4)) : ℝ) := by
      simpa [show i + 3 - 1 = i + 2 by fin_cases i <;> decide,
        show i + 3 + 1 = i + 4 by fin_cases i <;> decide] using hpair_ge (i + 3)
    have p2 : δ₀ ≤ (#(W7 (i + 5)) : ℝ) + (#(W7 i) : ℝ) := by
      simpa [show i + 6 - 1 = i + 5 by fin_cases i <;> decide,
        show i + 6 + 1 = i by fin_cases i <;> decide] using hpair_ge (i + 6)
    rw [h6]; linarith
  let I : V → Finset (Fin 7) := fun v ↦
    Finset.univ.filter fun i : Fin 7 ↦ (Act v ∩ W7 i).Nonempty
  have hI_card : ∀ v : V, 2 ≤ #(I v) := fun v ↦ by
    by_contra hlt
    have hle1 : #(I v) ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨i, hi⟩
    have hAct_sub : Act v ⊆ W7 i := fun U hU ↦ by
      have hmem : hom7 U ∈ I v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨U, Finset.mem_inter.mpr
          ⟨hU, Finset.mem_filter.mpr ⟨Finset.mem_univ U, rfl⟩⟩⟩⟩
      have heq : hom7 U = i := Finset.mem_singleton.mp (hi hmem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, heq⟩
    have hle : (#(Act v) : ℝ) ≤ (#(W7 i) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hAct_sub)
    linarith [hAct_δ v, hW_lt_δ i]
  have hI_bad : ∀ {p q : V}, Gbad.Adj p q →
      ∀ i ∈ I p, ∀ j ∈ I q, j ≠ i ∧ j ≠ i + 2 ∧ j ≠ i - 2 := by
    intro p q hpq i hi j hj
    obtain ⟨U₁, hU₁⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨U₂, hU₂⟩ := (Finset.mem_filter.mp hj).2
    have hU₁Act := (Finset.mem_inter.mp hU₁).1
    have hU₁W := (Finset.mem_inter.mp hU₁).2
    have hU₂Act := (Finset.mem_inter.mp hU₂).1
    have hU₂W := (Finset.mem_inter.mp hU₂).2
    have hno_cn : Disjoint (R'.neighborFinset U₁) (R'.neighborFinset U₂) :=
      Finset.disjoint_left.mpr fun Z hZ1 hZ2 ↦
        hno_common hpq hU₁Act hU₂Act
          ((R'.mem_neighborFinset U₁ Z).mp hZ1).symm
          ((R'.mem_neighborFinset U₂ Z).mp hZ2).symm
    have hdisj_sum : (R'.degree U₁ : ℝ) + (R'.degree U₂ : ℝ) =
        (#(R'.neighborFinset U₁ ∪ R'.neighborFinset U₂) : ℝ) := by
      rw [Finset.card_union_of_disjoint hno_cn, R'.card_neighborFinset_eq_degree,
        R'.card_neighborFinset_eq_degree, Nat.cast_add]
    refine ⟨?_, ?_, ?_⟩
    · intro hji; rw [hji] at hU₂W
      have hsub : R'.neighborFinset U₁ ∪ R'.neighborFinset U₂ ⊆ W7 (i - 1) ∪ W7 (i + 1) :=
        Finset.union_subset (hnb_sub i U₁ hU₁W) (hnb_sub i U₂ hU₂W)
      have hle : (#(R'.neighborFinset U₁ ∪ R'.neighborFinset U₂) : ℝ) ≤
          (#(W7 (i - 1)) : ℝ) + (#(W7 (i + 1)) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith [hR'_deg_δ U₁, hR'_deg_δ U₂, hpair_lt_2δ i]
    · intro hji; rw [hji] at hU₂W
      have hsub : R'.neighborFinset U₁ ∪ R'.neighborFinset U₂ ⊆
          (W7 (i - 1) ∪ W7 (i + 1)) ∪ W7 (i + 3) := by
        refine Finset.union_subset
          ((hnb_sub i U₁ hU₁W).trans Finset.subset_union_left) ?_
        have h2 := hnb_sub (i + 2) U₂ hU₂W
        have e1 : i + 2 - 1 = i + 1 := by fin_cases i <;> decide
        have e2 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
        rw [e1, e2] at h2
        exact h2.trans (Finset.union_subset
          (Finset.subset_union_right.trans Finset.subset_union_left)
          Finset.subset_union_right)
      have hle : (#(R'.neighborFinset U₁ ∪ R'.neighborFinset U₂) : ℝ) ≤
          (#(W7 (i - 1)) : ℝ) + (#(W7 (i + 1)) : ℝ) + (#(W7 (i + 3)) : ℝ) := by
        have hnat := (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        exact_mod_cast hnat
      linarith [hR'_deg_δ U₁, hR'_deg_δ U₂, htriple_lt_2δ i]
    · intro hji; rw [hji] at hU₂W
      have hsub : R'.neighborFinset U₁ ∪ R'.neighborFinset U₂ ⊆
          (W7 (i - 3) ∪ W7 (i - 1)) ∪ W7 (i + 1) := by
        have h1 := hnb_sub i U₁ hU₁W
        have h2 := hnb_sub (i - 2) U₂ hU₂W
        have e1 : i - 2 - 1 = i - 3 := by fin_cases i <;> decide
        have e2 : i - 2 + 1 = i - 1 := by fin_cases i <;> decide
        rw [e1, e2] at h2
        exact Finset.union_subset
          (h1.trans (Finset.union_subset
            (Finset.subset_union_right.trans Finset.subset_union_left)
            Finset.subset_union_right))
          (h2.trans Finset.subset_union_left)
      have hle : (#(R'.neighborFinset U₁ ∪ R'.neighborFinset U₂) : ℝ) ≤
          (#(W7 (i - 3)) : ℝ) + (#(W7 (i - 1)) : ℝ) + (#(W7 (i + 1)) : ℝ) := by
        have hnat := (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        exact_mod_cast hnat
      have ht := htriple_lt_2δ (i - 2)
      have e1 : i - 2 - 1 = i - 3 := by fin_cases i <;> decide
      have e2 : i - 2 + 1 = i - 1 := by fin_cases i <;> decide
      have e3 : i - 2 + 3 = i + 1 := by fin_cases i <;> decide
      rw [e1, e2, e3] at ht
      linarith [hR'_deg_δ U₁, hR'_deg_δ U₂]
  exact nonempty_hom_cycleGraph_seven_of_fin7_subsets Gbad I hI_card hI_bad

/-- Minimum degree bound in the reduced graph `R'` on the good parts `GoodP = P.parts \ BadP`. -/
private lemma reduced_degree_ge_of_reg_partition {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset (Fin n)))
    (BadP : Finset (Finset (Fin n))) (hBadP_sub : BadP ⊆ P.parts)
    {η ξ : ℝ} (hη_pos : 0 < η) (hη_le_quarter : η ≤ 1 / 4)
    {m : ℕ} (hm_pos : 0 < m)
    (hP_card_bounds : ∀ X ∈ P.parts, m ≤ #X ∧ #X ≤ m + 1)
    (hkm_le_n : #P.parts * m ≤ n)
    (h1_le_kη : (1 : ℝ) ≤ (η / 64) * (#P.parts : ℝ))
    (h2_le_mη : (2 : ℝ) ≤ (η / 32) * (m : ℝ))
    (hBadP_card : (#BadP : ℝ) ≤ (η / 32) * (#P.parts : ℝ))
    (hdeg_v : ∀ v : Fin n, ((1 : ℝ) / 4 + η) * (n : ℝ) ≤ (#(G.neighborFinset v) : ℝ))
    (X : (P.parts \ BadP : Finset (Finset (Fin n))))
    (hX_nonunif : (#(P.parts.filter fun Y ↦ Y ≠ X.1 ∧ ¬ G.IsUniform ξ X.1 Y) : ℝ) ≤
      (η / 32) * (#P.parts : ℝ))
    (R' : SimpleGraph (P.parts \ BadP : Finset (Finset (Fin n)))) [DecidableRel R'.Adj]
    (hR'_adj : ∀ A B, R'.Adj A B ↔
      A.1 ≠ B.1 ∧ G.IsUniform ξ A.1 B.1 ∧ η / 8 ≤ (G.edgeDensity A.1 B.1 : ℝ)) :
    ((1 : ℝ) / 4 + η / 2) * (#(P.parts \ BadP) : ℝ) ≤ (R'.degree X : ℝ) := by
  classical
  let GoodP := P.parts \ BadP
  set k : ℕ := #P.parts
  set k' : ℕ := #GoodP
  set d : ℝ := η / 8
  have hk'_le_k : k' ≤ k := Finset.card_le_card Finset.sdiff_subset
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hXP : X.1 ∈ P.parts := (Finset.mem_sdiff.mp X.2).1
  have hX_pos : (0 : ℝ) < (#X.1 : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hm_pos (hP_card_bounds X.1 hXP).1)
  have htot_inter :
      (#X.1 : ℝ) * (((1 : ℝ) / 4 + η) * (n : ℝ)) ≤
        ∑ Y ∈ P.parts, (#(G.interedges X.1 Y) : ℝ) := by
    have hdeg_sum : (#X.1 : ℝ) * (((1 : ℝ) / 4 + η) * (n : ℝ)) ≤
        ∑ v ∈ X.1, (#(G.neighborFinset v) : ℝ) := by
      calc
        (#X.1 : ℝ) * (((1 : ℝ) / 4 + η) * (n : ℝ))
          = ∑ _v ∈ X.1, (((1 : ℝ) / 4 + η) * (n : ℝ)) := by simp [Finset.sum_const]
        _ ≤ ∑ v ∈ X.1, (#(G.neighborFinset v) : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ hdeg_v v
    have hEq :
        ∑ v ∈ X.1, #(G.neighborFinset v) = ∑ Y ∈ P.parts, #(G.interedges X.1 Y) := by
      have h1 : ∀ Y ∈ P.parts, #(G.interedges X.1 Y) =
          ∑ v ∈ X.1, #(G.neighborFinset v ∩ Y) := fun Y _ ↦ by
        rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.card_map]; congr 1; ext w; simp [G.mem_neighborFinset, and_comm]
        · intro u _ v _ huv
          refine Finset.disjoint_left.mpr fun p hpu hpv ↦ ?_
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hpu hpv
          obtain ⟨_, _, rfl⟩ := hpu; obtain ⟨_, _, hp⟩ := hpv
          exact huv (congrArg Prod.fst hp).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.card_biUnion (t := fun Y ↦ G.neighborFinset v ∩ Y)
        (fun Y₁ hY₁ Y₂ hY₂ hne ↦
          Finset.disjoint_of_subset_right Finset.inter_subset_right
            (Finset.disjoint_of_subset_left Finset.inter_subset_right
              (P.disjoint hY₁ hY₂ hne)))]
      congr 1; ext w
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun hw ↦ ?_, fun ⟨_, _, hw, _⟩ ↦ hw⟩
      obtain ⟨Y, hYP, hwY⟩ := P.exists_mem (Finset.mem_univ w)
      exact ⟨Y, hYP, hw, hwY⟩
    exact hdeg_sum.trans_eq (by exact_mod_cast hEq)
  let S_nu := P.parts.filter fun Y ↦ Y ≠ X.1 ∧ ¬ G.IsUniform ξ X.1 Y
  let S_adj := P.parts.filter fun Y ↦
    Y ∈ GoodP ∧ Y ≠ X.1 ∧ G.IsUniform ξ X.1 Y ∧ d ≤ (G.edgeDensity X.1 Y : ℝ)
  have hS_adj_card : #S_adj = R'.degree X := by
    rw [← R'.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun Y hY ↦ ⟨Y, (Finset.mem_filter.mp hY).2.1⟩)
      (fun Y hY ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun Y hY ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, hR'_adj]
      obtain ⟨_, _, hne, hu, hd'⟩ := Finset.mem_filter.mp hY
      exact ⟨hne.symm, hu, hd'⟩
    · rw [SimpleGraph.mem_neighborFinset, hR'_adj] at hY
      exact ⟨Y.1, Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp Y.2).1, Y.2, hY.1.symm, hY.2.1, hY.2.2⟩, rfl⟩
  have hd_nn : (0 : ℝ) ≤ d := by dsimp only [d]; positivity
  have hupper : ∑ Y ∈ P.parts, (#(G.interedges X.1 Y) : ℝ) ≤
      (#X.1 : ℝ) * ((m : ℝ) + 1) *
        (1 + (#BadP : ℝ) + (#S_nu : ℝ) + d * (k : ℝ) + (#S_adj : ℝ)) := by
    have h := sum_le_of_union_cover P.parts (insert X.1 BadP) S_nu S_adj
      (Finset.insert_subset hXP hBadP_sub)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun Y ↦ (#(G.interedges X.1 Y) : ℝ)) ((#X.1 : ℝ) * ((m : ℝ) + 1)) d
      (by positivity) hd_nn
      (fun Y hYP ↦ by
        have hY_le : (#Y : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hP_card_bounds Y hYP).2
        have h1 : #(G.interedges X.1 Y) ≤ #X.1 * #Y :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product _ _)
        have h1R : (#(G.interedges X.1 Y) : ℝ) ≤ (#X.1 : ℝ) * (#Y : ℝ) := by
          exact_mod_cast h1
        exact h1R.trans (mul_le_mul_of_nonneg_left hY_le (Nat.cast_nonneg _)))
      (fun Y hYP hnotA hnotNu hnotAdj ↦ by
        have hne : Y ≠ X.1 := fun heq ↦ hnotA (heq ▸ Finset.mem_insert_self _ _)
        have hnotBad : Y ∉ BadP := fun hb ↦ hnotA (Finset.mem_insert_of_mem hb)
        have hunif : G.IsUniform ξ X.1 Y := by
          by_contra hnu; exact hnotNu (Finset.mem_filter.mpr ⟨hYP, hne, hnu⟩)
        have hlt_d : (G.edgeDensity X.1 Y : ℝ) < d := by
          by_contra hge; push Not at hge
          exact hnotAdj (Finset.mem_filter.mpr
            ⟨hYP, Finset.mem_sdiff.mpr ⟨hYP, hnotBad⟩, hne, hunif, hge⟩)
        have hX_pos_nat : 0 < #X.1 := lt_of_lt_of_le hm_pos (hP_card_bounds X.1 hXP).1
        have hY_pos_nat : 0 < #Y := lt_of_lt_of_le hm_pos (hP_card_bounds Y hYP).1
        have hY_le : (#Y : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hP_card_bounds Y hYP).2
        rw [card_interedges_eq_edgeDensity_mul G X.1 Y hX_pos_nat hY_pos_nat]
        have h1' : (G.edgeDensity X.1 Y : ℝ) * ((#X.1 : ℝ) * (#Y : ℝ)) ≤
            d * ((#X.1 : ℝ) * (#Y : ℝ)) :=
          mul_le_mul_of_nonneg_right hlt_d.le (by positivity)
        have h2' : d * ((#X.1 : ℝ) * (#Y : ℝ)) ≤ d * ((#X.1 : ℝ) * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hY_le (Nat.cast_nonneg _)) hd_nn
        exact (h1'.trans h2').trans_eq (by ring))
    have hins : (#(insert X.1 BadP) : ℝ) ≤ 1 + (#BadP : ℝ) := by
      have hR : (#(insert X.1 BadP) : ℝ) ≤ (#BadP : ℝ) + 1 := by
        exact_mod_cast Finset.card_insert_le X.1 BadP
      linarith
    have hstep : (#(insert X.1 BadP) : ℝ) + (#S_nu : ℝ) + (#S_adj : ℝ) + d * (k : ℝ) ≤
        1 + (#BadP : ℝ) + (#S_nu : ℝ) + d * (k : ℝ) + (#S_adj : ℝ) := by linarith
    exact h.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
  have hcomb : ((1 : ℝ) / 4 + η) * ((k : ℝ) * (m : ℝ)) ≤
      ((m : ℝ) + 1) *
        (1 + (#BadP : ℝ) + (#S_nu : ℝ) + d * (k : ℝ) + (R'.degree X : ℝ)) := by
    have h1 : (#X.1 : ℝ) * (((1 : ℝ) / 4 + η) * ((k : ℝ) * (m : ℝ))) ≤
        (#X.1 : ℝ) * (((m : ℝ) + 1) *
          (1 + (#BadP : ℝ) + (#S_nu : ℝ) + d * (k : ℝ) + (R'.degree X : ℝ))) := by
      have hkmR : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkm_le_n
      calc
        (#X.1 : ℝ) * (((1 : ℝ) / 4 + η) * ((k : ℝ) * (m : ℝ)))
          ≤ (#X.1 : ℝ) * (((1 : ℝ) / 4 + η) * (n : ℝ)) := by gcongr
        _ ≤ ∑ Y ∈ P.parts, (#(G.interedges X.1 Y) : ℝ) := htot_inter
        _ ≤ (#X.1 : ℝ) * ((m : ℝ) + 1) *
              (1 + (#BadP : ℝ) + (#S_nu : ℝ) + d * (k : ℝ) + (#S_adj : ℝ)) := hupper
        _ = (#X.1 : ℝ) * (((m : ℝ) + 1) *
              (1 + (#BadP : ℝ) + (#S_nu : ℝ) + d * (k : ℝ) + (R'.degree X : ℝ))) := by
            rw [hS_adj_card]; ring
    exact le_of_mul_le_mul_left h1 hX_pos
  have hdeg_le_k : (R'.degree X : ℝ) ≤ (k : ℝ) := by
    have h1 : R'.degree X ≤ k' := by
      rw [← R'.card_neighborFinset_eq_degree]
      exact (Finset.card_le_univ (R'.neighborFinset X)).trans_eq (Fintype.card_coe GoodP)
    exact_mod_cast h1.trans hk'_le_k
  set aBad : ℝ := (#BadP : ℝ)
  set aNu : ℝ := (#S_nu : ℝ)
  set aDeg : ℝ := (R'.degree X : ℝ)
  have haNu : aNu ≤ (η / 32) * (k : ℝ) := hX_nonunif
  have haBad : aBad ≤ (η / 32) * (k : ℝ) := hBadP_card
  have hkR_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsum_le_2k : 1 + aBad + aNu + (η / 8) * (k : ℝ) + aDeg ≤ 2 * (k : ℝ) := by
    nlinarith
  have hsum_le_bound : 1 + aBad + aNu + (η / 8) * (k : ℝ) + aDeg ≤
      1 + (η / 32) * (k : ℝ) + (η / 32) * (k : ℝ) + (η / 8) * (k : ℝ) + aDeg := by linarith
  have hstep_m : ((1 : ℝ) / 4 + η) * (k : ℝ) * (m : ℝ) ≤
      (1 + (η / 32) * (k : ℝ) + (η / 32) * (k : ℝ) + (η / 8) * (k : ℝ) + aDeg) *
        (m : ℝ) + 2 * (k : ℝ) := by
    have h1 : ((m : ℝ) + 1) * (1 + aBad + aNu + (η / 8) * (k : ℝ) + aDeg) =
        (1 + aBad + aNu + (η / 8) * (k : ℝ) + aDeg) * (m : ℝ) +
          (1 + aBad + aNu + (η / 8) * (k : ℝ) + aDeg) := by ring
    have h2 : (1 + aBad + aNu + (η / 8) * (k : ℝ) + aDeg) * (m : ℝ) ≤
        (1 + (η / 32) * (k : ℝ) + (η / 32) * (k : ℝ) + (η / 8) * (k : ℝ) + aDeg) *
          (m : ℝ) :=
      mul_le_mul_of_nonneg_right hsum_le_bound hmR_pos.le
    dsimp only [d] at hcomb
    linarith
  have h2k_le : 2 * (k : ℝ) ≤ (η / 32) * (k : ℝ) * (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h2_le_mη hkR_nn
    linarith
  have hdiv : ((1 : ℝ) / 4 + η) * (k : ℝ) ≤
      1 + (η / 32) * (k : ℝ) + (η / 32) * (k : ℝ) + (η / 8) * (k : ℝ) + aDeg +
        (η / 32) * (k : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hmR_pos
    linarith
  have hfin_k : ((1 : ℝ) / 4 + η / 2) * (k : ℝ) ≤ aDeg := by nlinarith
  have hk'R : (k' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk'_le_k
  exact (mul_le_mul_of_nonneg_left hk'R (by positivity)).trans hfin_k

/-- Every vertex `v : Fin n` has at least `(1/4 + η/2) * #GoodP` active good clusters. -/
private lemma active_clusters_card_ge_of_reg_partition {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset (Fin n)))
    (BadP : Finset (Finset (Fin n))) (hBadP_sub : BadP ⊆ P.parts)
    {η : ℝ} (hη_pos : 0 < η) (hη_le_quarter : η ≤ 1 / 4)
    {m : ℕ} (hm_pos : 0 < m)
    (hP_card_bounds : ∀ X ∈ P.parts, m ≤ #X ∧ #X ≤ m + 1)
    (hkm_le_n : #P.parts * m ≤ n)
    (h2_le_mη : (2 : ℝ) ≤ (η / 32) * (m : ℝ))
    (hBadP_card : (#BadP : ℝ) ≤ (η / 32) * (#P.parts : ℝ))
    (hdeg_v : ∀ v : Fin n, ((1 : ℝ) / 4 + η) * (n : ℝ) ≤ (#(G.neighborFinset v) : ℝ))
    (v : Fin n) :
    ((1 : ℝ) / 4 + η / 2) * (#(P.parts \ BadP) : ℝ) ≤
      (#((Finset.univ : Finset (P.parts \ BadP : Finset (Finset (Fin n)))).filter fun U ↦
        (η / 4) * (#U.1 : ℝ) ≤ (#(G.neighborFinset v ∩ U.1) : ℝ)) : ℝ) := by
  classical
  set GoodP := P.parts \ BadP
  set k : ℕ := #P.parts
  set k' : ℕ := #GoodP
  set ActV := (Finset.univ : Finset GoodP).filter fun U ↦
    (η / 4) * (#U.1 : ℝ) ≤ (#(G.neighborFinset v ∩ U.1) : ℝ)
  have hk'_le_k : k' ≤ k := Finset.card_le_card Finset.sdiff_subset
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have htot_v : ((1 : ℝ) / 4 + η) * ((k : ℝ) * (m : ℝ)) ≤
      ∑ U ∈ P.parts, (#(G.neighborFinset v ∩ U) : ℝ) := by
    have hEq : #(G.neighborFinset v) = ∑ U ∈ P.parts, #(G.neighborFinset v ∩ U) := by
      rw [← Finset.card_biUnion (t := fun U ↦ G.neighborFinset v ∩ U)
        (fun U₁ hU₁ U₂ hU₂ hne ↦
          Finset.disjoint_of_subset_right Finset.inter_subset_right
            (Finset.disjoint_of_subset_left Finset.inter_subset_right
              (P.disjoint hU₁ hU₂ hne)))]
      congr 1; ext w
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun hw ↦ ?_, fun ⟨_, _, hw, _⟩ ↦ hw⟩
      obtain ⟨U, hUP, hwU⟩ := P.exists_mem (Finset.mem_univ w)
      exact ⟨U, hUP, hw, hwU⟩
    have hkmR : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkm_le_n
    calc
      ((1 : ℝ) / 4 + η) * ((k : ℝ) * (m : ℝ))
        ≤ ((1 : ℝ) / 4 + η) * (n : ℝ) := by gcongr
      _ ≤ (#(G.neighborFinset v) : ℝ) := hdeg_v v
      _ = ∑ U ∈ P.parts, (#(G.neighborFinset v ∩ U) : ℝ) := by exact_mod_cast hEq
  let S_act := P.parts.filter fun U ↦
    U ∈ GoodP ∧ (η / 4) * (#U : ℝ) ≤ (#(G.neighborFinset v ∩ U) : ℝ)
  have hS_act_card : #S_act = #ActV := by
    refine Finset.card_bij (fun U hU ↦ ⟨U, (Finset.mem_filter.mp hU).2.1⟩)
      (fun U hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun U hU ↦ ⟨U.1, Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp U.2).1, U.2, (Finset.mem_filter.mp hU).2⟩, rfl⟩)
  have hupper_v : ∑ U ∈ P.parts, (#(G.neighborFinset v ∩ U) : ℝ) ≤
      ((m : ℝ) + 1) * ((#BadP : ℝ) + (η / 4) * (k : ℝ) + (#S_act : ℝ)) := by
    have h := sum_le_of_union_cover P.parts BadP S_act ∅
      hBadP_sub (Finset.filter_subset _ _) (Finset.empty_subset _)
      (fun U ↦ (#(G.neighborFinset v ∩ U) : ℝ)) ((m : ℝ) + 1) (η / 4)
      (by positivity) (by positivity)
      (fun U hUP ↦
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans
          (by exact_mod_cast (hP_card_bounds U hUP).2))
      (fun U hUP hnotBad hnotAct _ ↦ by
        have hlt : (#(G.neighborFinset v ∩ U) : ℝ) < (η / 4) * (#U : ℝ) := by
          by_contra hge; push Not at hge
          exact hnotAct (Finset.mem_filter.mpr
            ⟨hUP, Finset.mem_sdiff.mpr ⟨hUP, hnotBad⟩, hge⟩)
        have hU_le : (#U : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hP_card_bounds U hUP).2
        have hmul := mul_le_mul_of_nonneg_left hU_le (by positivity : (0 : ℝ) ≤ η / 4)
        linarith)
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h
    exact h.trans_eq (by ring)
  have hAct_le_k : (#ActV : ℝ) ≤ (k : ℝ) := by
    have h1 : #ActV ≤ k' := (Finset.card_le_univ ActV).trans_eq (Fintype.card_coe GoodP)
    exact_mod_cast h1.trans hk'_le_k
  rw [hS_act_card] at hupper_v
  have hcomb := htot_v.trans hupper_v
  set aBad : ℝ := (#BadP : ℝ)
  set aAct : ℝ := (#ActV : ℝ)
  have haBad : aBad ≤ (η / 32) * (k : ℝ) := hBadP_card
  have hkR_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsum_le_2k : aBad + (η / 4) * (k : ℝ) + aAct ≤ 2 * (k : ℝ) := by nlinarith
  have hsum_le_bound : aBad + (η / 4) * (k : ℝ) + aAct ≤
      (η / 32) * (k : ℝ) + (η / 4) * (k : ℝ) + aAct := by linarith
  have hstep_m : ((1 : ℝ) / 4 + η) * (k : ℝ) * (m : ℝ) ≤
      ((η / 32) * (k : ℝ) + (η / 4) * (k : ℝ) + aAct) * (m : ℝ) + 2 * (k : ℝ) := by
    have h1 : ((m : ℝ) + 1) * (aBad + (η / 4) * (k : ℝ) + aAct) =
        (aBad + (η / 4) * (k : ℝ) + aAct) * (m : ℝ) +
          (aBad + (η / 4) * (k : ℝ) + aAct) := by ring
    have h2 : (aBad + (η / 4) * (k : ℝ) + aAct) * (m : ℝ) ≤
        ((η / 32) * (k : ℝ) + (η / 4) * (k : ℝ) + aAct) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hsum_le_bound hmR_pos.le
    linarith
  have h2k_le : 2 * (k : ℝ) ≤ (η / 32) * (k : ℝ) * (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h2_le_mη hkR_nn
    linarith
  have hfin_k : ((1 : ℝ) / 4 + η / 2) * (k : ℝ) ≤ aAct := by
    have hdiv : ((1 : ℝ) / 4 + η) * (k : ℝ) ≤
        (η / 32) * (k : ℝ) + (η / 4) * (k : ℝ) + aAct + (η / 32) * (k : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hmR_pos
      linarith
    nlinarith
  have hk'R : (k' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk'_le_k
  exact (mul_le_mul_of_nonneg_left hk'R (by positivity)).trans hfin_k

/-- Four-case dichotomy on the reduced graph `R'` and bad-edge subgraph `Gbad`: either `H` admits
a homomorphism into `R'` (Case D1/D2) or `Gbad` is `H`-homomorphism-free (Case D3/D4). -/
private lemma nonempty_hom_or_isEmpty_bad_hom {W α V : Type*} [Fintype α]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3)
    {u₀ v₀ : W} (he₀_crit : H.IsCriticalEdge s(u₀, v₀))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free H)
    (part5 : H →g cycleGraph 5)
    (R' : SimpleGraph α) [DecidableRel R'.Adj]
    (Gbad : SimpleGraph V) (Act : V → Finset α)
    {η : ℝ} (hη_pos : 0 < η) (hcard_pos : 0 < Fintype.card α)
    (hR'_deg : ∀ X : α,
      ((1 : ℝ) / 4 + η / 2) * (Fintype.card α : ℝ) ≤ (R'.degree X : ℝ))
    (hAct_card : ∀ v : V, ((1 : ℝ) / 4 + η / 2) * (Fintype.card α : ℝ) ≤ (#(Act v) : ℝ))
    (hno_common : ∀ {p q : V}, Gbad.Adj p q → ∀ {U₁ U₂ Z : α},
      U₁ ∈ Act p → U₂ ∈ Act q → R'.Adj Z U₁ → R'.Adj Z U₂ → False) :
    Nonempty (H →g R') ∨ IsEmpty (H →g Gbad) := by
  by_cases hR'_K3 : (⊤ : SimpleGraph (Fin 3)) ⊑ R'
  · obtain ⟨emb3⟩ := hR'_K3
    obtain ⟨col3⟩ := chromaticNumber_le_iff_colorable.mp (le_of_eq hchi)
    exact Or.inl ⟨emb3.toHom.comp col3⟩
  · by_cases hR'_C5 : (cycleGraph 5) ⊑ R'
    · obtain ⟨emb5⟩ := hR'_C5
      exact Or.inl ⟨emb5.toHom.comp part5⟩
    · by_cases hR'_bip : R'.Colorable 2
      · have hGbad_bip : Gbad.Colorable 2 :=
          gbad_colorable_two_of_reduced_bip R' Gbad Act hη_pos hcard_pos
            hR'_deg hAct_card hno_common hR'_bip
        refine Or.inr ⟨fun φ ↦ ?_⟩
        obtain ⟨cBad⟩ := hGbad_bip
        have hH2 : H.Colorable 2 := ⟨cBad.comp φ⟩
        have hle := hH2.chromaticNumber_le
        rw [hchi] at hle
        norm_num at hle
      · have hR'_minDeg : Fintype.card α < 4 * R'.minDegree := by
          have h1 : ∀ X : α, Fintype.card α < 4 * R'.degree X := fun X ↦ by
            have hkp : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hcard_pos
            have hlt : (Fintype.card α : ℝ) < 4 * (R'.degree X : ℝ) := by
              nlinarith [hR'_deg X]
            exact_mod_cast hlt
          obtain ⟨X₀, hX₀⟩ :=
            @SimpleGraph.exists_minimal_degree_vertex _ R' _ _ (Fintype.card_pos_iff.mp hcard_pos)
          rw [hX₀]
          exact h1 X₀
        by_cases hH_C5 : (cycleGraph 5) ⊑ H
        · obtain ⟨hom7⟩ :=
            nonempty_hom_cycleGraph_seven_of_minDegree_gt_quarter R' hR'_K3 hR'_C5 hR'_minDeg
          obtain ⟨gbad7⟩ :=
            gbad_hom_cycleGraph_seven_of_reduced_hom R' Gbad Act hη_pos hcard_pos
              hR'_deg hAct_card hno_common hR'_bip hom7
          refine Or.inr ⟨fun φ ↦ ?_⟩
          obtain ⟨emb5⟩ := hH_C5
          exact isEmpty_hom_cycleGraph_five_seven.false ((gbad7.comp φ).comp emb5.toHom)
        · obtain ⟨v7, _, hv7_adj⟩ :=
            exists_cycleSeven_of_not_colorable_two hR'_K3 hR'_C5 hR'_minDeg hR'_bip
          have hC7_to_R' : cycleGraph 7 →g R' :=
            { toFun := v7
              map_rel' := fun {a b} hab ↦ by
                have hcases : b = a + 1 ∨ a = b + 1 := by
                  revert hab; fin_cases a <;> fin_cases b <;> decide
                rcases hcases with rfl | rfl
                · exact hv7_adj a
                · exact (hv7_adj b).symm }
          obtain ⟨homH7⟩ := nonempty_hom_cycleGraph_seven_of_isCriticalEdge_and_oddGirthSeven
            hchi he₀_crit hK3 hH_C5
          exact Or.inl ⟨hC7_to_R'.comp homH7⟩

/-- **Case 3 upper bound**: every finite `3`-chromatic triangle-free graph `H` having a critical
edge satisfies `H.linRemovalThreshold ≤ 1 / 4`. -/
theorem linRemovalThreshold_le_quarter_of_isCriticalEdge_and_triangleFree {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3)
    (hcrit : ∃ e, H.IsCriticalEdge e) (hK3 : (⊤ : SimpleGraph (Fin 3)).Free H) :
    H.linRemovalThreshold ≤ 1 / 4 := by
  classical
  obtain ⟨e₀, he₀_crit⟩ := hcrit
  induction e₀ using Sym2.ind with | _ u₀ v₀
  have huv₀ : H.Adj u₀ v₀ := he₀_crit.1
  have hH_nonempty : H.edgeSet.Nonempty := ⟨s(u₀, v₀), huv₀⟩
  obtain ⟨part5, hpu₀, hu₀_uniq, hpv₀, hv₀_uniq⟩ :=
    exists_hom_cycleGraph_five_of_isCriticalEdge_and_triangleFree hchi he₀_crit hK3
  set h : ℕ := Fintype.card W
  have hh_pos : 0 < h := Fintype.card_pos_iff.mpr ⟨u₀⟩
  have hH_edges_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(u₀, v₀), H.mem_edgeFinset.mpr huv₀⟩)
  -- Show `1 / 4 + η'` is linear-removal admissible for every `η' > 0`
  refine le_of_forall_pos_le_add fun η' hη' ↦ csInf_le H.bddBelow_isLinRemovalAdmissible ?_
  let η : ℝ := min η' (1 / 4)
  have hη_pos : 0 < η := lt_min hη' (by norm_num)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
  have hη_le' : η ≤ η' := min_le_left _ _
  have hγ_nonneg : 0 ≤ (1 : ℝ) / 4 + η' := by linarith
  -- Regularity parameters depending only on `(η, H)`
  let d : ℝ := η / 8
  have hd_pos : 0 < d := by positivity
  have hd_le1 : d ≤ 1 := by dsimp only [d]; linarith
  let β : ℝ := d / 2
  have hβ_pos : 0 < β := by positivity
  let ξ : ℝ := min ((η / 32) ^ 2) (β ^ h / (4 * ((h : ℝ) + 1)))
  have hξ_pos : 0 < ξ := lt_min (by positivity) (by positivity)
  have hξ_le_sq : ξ ≤ (η / 32) ^ 2 := min_le_left _ _
  have hξ_le_cnt : ξ ≤ β ^ h / (4 * ((h : ℝ) + 1)) := min_le_right _ _
  have hsqrt_ξ : Real.sqrt ξ ≤ η / 32 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hξ_le_sq
  have hξ_le_β : ξ ≤ β := by
    have : (η / 32) ^ 2 ≤ η / 16 := by nlinarith
    exact hξ_le_sq.trans (by dsimp only [β, d]; linarith)
  have hξ_le_η4 : ξ ≤ η / 4 := hξ_le_β.trans (by dsimp only [β, d]; linarith)
  have hξ_le_quarter : ξ ≤ 1 / 4 := hξ_le_η4.trans (by linarith)
  let l : ℕ := max 16 (Nat.ceil (64 / η))
  have hl_ge16 : 16 ≤ l := le_max_left _ _
  have hl_ge64 : 64 / η ≤ (l : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let M : ℕ := SzemerediRegularity.bound ξ l
  have hl_le_M : l ≤ M :=
    (SzemerediRegularity.le_initialBound ξ l).trans
      (SzemerediRegularity.initialBound_le_bound ξ l)
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) hl_le_M
  let c_good : ℝ := (d * η / 8) ^ 2 / (16 * (M : ℝ) ^ 3)
  have hc_good_pos : 0 < c_good := by positivity
  obtain ⟨c_edge, hc_edge_pos, N_edge, hgood_edge_cnt⟩ :=
    exists_copyCountContainingEdge_ge_of_good_edge H huv₀ part5
      ⟨hpu₀, hu₀_uniq⟩ ⟨hpv₀, hv₀_uniq⟩ hc_good_pos
  let c_reg : ℝ :=
    (β ^ (h * h) / ((2 : ℝ) ^ h * (h : ℝ) ^ h)) / ((2 * (M : ℝ)) ^ h)
  have hc_reg_pos : 0 < c_reg := by positivity
  let N₁ : ℕ := max (max N_edge (2 * M))
    (max (2 * M * (Nat.ceil (4 * (h : ℝ) / β ^ h) + 2))
      (2 * M * (Nat.ceil (64 / η) + 2)))
  have hN₁_pos : 1 ≤ N₁ := by omega
  let μ : ℝ :=
    min (min (min c_reg (c_edge / (H.edgeFinset.card : ℝ))) (1 / (N₁ : ℝ) ^ h)) 1
  have hμ_pos : 0 < μ := by positivity
  refine ⟨hγ_nonneg, μ, hμ_pos, fun ε hε0 hε1 ↦ (H.isGreatest_isRemovalDelta ε _).2 ?_⟩
  have hμε_le1 : μ * ε ≤ 1 := by
    have hμ1 : μ ≤ 1 := min_le_right _ _
    nlinarith
  refine ⟨mul_nonneg hμ_pos.le hε0.le, hμε_le1,
    fun n G _ hdeg' ⟨k_cop, hk_cop, f_cop, hdisj_cop⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Nat.cast_zero, zero_pow hh_pos.ne', mul_zero]
    exact Nat.cast_nonneg _
  by_cases hn_small : n < N₁
  · have hk_pos : 1 ≤ k_cop := by
      have : (0 : ℝ) < (k_cop : ℝ) := lt_of_lt_of_le (by positivity) hk_cop
      exact_mod_cast this
    have hcopy1 : 1 ≤ G.copyCount H := one_le_copyCount_of_copy (f_cop ⟨0, hk_pos⟩)
    have hn_le : (n : ℝ) ^ h ≤ (N₁ : ℝ) ^ h :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hn_small.le) h
    have hμ_le : μ ≤ 1 / (N₁ : ℝ) ^ h := (min_le_left _ _).trans (min_le_right _ _)
    calc
      μ * ε * (n : ℝ) ^ h ≤ μ * 1 * (n : ℝ) ^ h := by gcongr
      _ = μ * (n : ℝ) ^ h := by ring
      _ ≤ (1 / (N₁ : ℝ) ^ h) * (N₁ : ℝ) ^ h :=
        mul_le_mul hμ_le hn_le (by positivity) (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
      _ ≤ (G.copyCount H : ℝ) := by exact_mod_cast hcopy1
  · push Not at hn_small
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hdeg : ((1 : ℝ) / 4 + η) * (n : ℝ) ≤ (G.minDegree : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) hnR_pos.le).trans hdeg'
    have hdeg_v : ∀ v : Fin n,
        ((1 : ℝ) / 4 + η) * (n : ℝ) ≤ (#(G.neighborFinset v) : ℝ) := fun v ↦ by
      have h1 := hdeg.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
      simpa [G.card_neighborFinset_eq_degree] using h1
    -- Apply Szemerédi Regularity Lemma to `G`
    have hl_le_n : l ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      have h1 : 2 * M ≤ N₁ := (le_max_right _ _).trans (le_max_left _ _)
      omega
    obtain ⟨P, hP_eq, hl_le_k, hk_le_M, hP_unif⟩ := szemeredi_regularity G hξ_pos hl_le_n
    set k : ℕ := #P.parts
    set m : ℕ := n / k
    have hk_pos : 0 < k := lt_of_lt_of_le (by omega) hl_le_k
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hP_card_bounds : ∀ X ∈ P.parts, m ≤ #X ∧ #X ≤ m + 1 := fun X hX ↦ by
      have h1 := hP_eq.average_le_card_part hX
      have h2 := hP_eq.card_part_le_average_add_one hX
      simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
      exact ⟨h1, h2⟩
    have hkm_le_n : k * m ≤ n := Nat.mul_div_le n k
    have hn_le_km1 : n ≤ k * (m + 1) := (Nat.lt_mul_div_succ n hk_pos).le
    have hm_ge_cnt : (4 * (h : ℝ)) / β ^ h ≤ (m : ℝ) := by
      have h1 : 2 * M * (Nat.ceil (4 * (h : ℝ) / β ^ h) + 2) ≤ n :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hn_small
      have h2 : Nat.ceil (4 * (h : ℝ) / β ^ h) + 2 ≤ m := by
        have h3 : k * (Nat.ceil (4 * (h : ℝ) / β ^ h) + 2) ≤ n :=
          (Nat.mul_le_mul_right _ (hk_le_M.trans (by omega : M ≤ 2 * M))).trans h1
        exact (Nat.le_div_iff_mul_le hk_pos).mpr (by simpa [mul_comm] using h3)
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hm_ge_64 : 64 / η ≤ (m : ℝ) := by
      have h1 : 2 * M * (Nat.ceil (64 / η) + 2) ≤ n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn_small
      have h2 : Nat.ceil (64 / η) + 2 ≤ m := by
        have h3 : k * (Nat.ceil (64 / η) + 2) ≤ n :=
          (Nat.mul_le_mul_right _ (hk_le_M.trans (by omega : M ≤ 2 * M))).trans h1
        exact (Nat.le_div_iff_mul_le hk_pos).mpr (by simpa [mul_comm] using h3)
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_64
      exact_mod_cast this
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hn_div_2M : (n : ℝ) / (2 * (M : ℝ)) ≤ (m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : n ≤ m * (2 * M) := by
        have h1 : m + 1 ≤ 2 * m := by omega
        calc
          n ≤ k * (m + 1) := hn_le_km1
          _ ≤ M * (2 * m) := Nat.mul_le_mul hk_le_M h1
          _ = m * (2 * M) := by ring
      exact_mod_cast hnat
    have hk_ge_64 : 64 / η ≤ (k : ℝ) := hl_ge64.trans (Nat.cast_le.mpr hl_le_k)
    have h1_le_kη : (1 : ℝ) ≤ (η / 64) * (k : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hk_ge_64
      linarith
    have h2_le_mη : (2 : ℝ) ≤ (η / 32) * (m : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hm_ge_64
      linarith
    -- Discard parts with more than `√ξ * k` non-uniform partners
    let BadP : Finset (Finset (Fin n)) := P.parts.filter fun X ↦
      Real.sqrt ξ * (k : ℝ) <
        (#(P.parts.filter fun Y ↦ Y ≠ X ∧ ¬ G.IsUniform ξ X Y) : ℝ)
    have hBadP_card : (#BadP : ℝ) ≤ (η / 32) * (k : ℝ) := by
      have hsum_nonunif :
          (#BadP : ℝ) * (Real.sqrt ξ * (k : ℝ)) ≤ (#(P.nonUniforms G ξ) : ℝ) := by
        have h1 : (#BadP : ℝ) * (Real.sqrt ξ * (k : ℝ)) ≤
            ∑ X ∈ BadP,
              (#(P.parts.filter fun Y ↦ Y ≠ X ∧ ¬ G.IsUniform ξ X Y) : ℝ) := by
          calc
            (#BadP : ℝ) * (Real.sqrt ξ * (k : ℝ))
              = ∑ _X ∈ BadP, (Real.sqrt ξ * (k : ℝ)) := by simp [Finset.sum_const]
            _ ≤ ∑ X ∈ BadP,
                  (#(P.parts.filter fun Y ↦ Y ≠ X ∧ ¬ G.IsUniform ξ X Y) : ℝ) :=
              Finset.sum_le_sum fun X hX ↦ (Finset.mem_filter.mp hX).2.le
        have h2 : ∑ X ∈ BadP, #(P.parts.filter fun Y ↦ Y ≠ X ∧ ¬ G.IsUniform ξ X Y) ≤
            #(P.nonUniforms G ξ) := by
          rw [← Finset.card_sigma]
          refine Finset.card_le_card_of_injOn (fun x ↦ (x.1, x.2)) (fun x hx ↦ ?_)
            (fun x _ y _ h ↦ ?_)
          · obtain ⟨hX, hY⟩ := Finset.mem_sigma.mp hx
            have hXP : x.1 ∈ P.parts := (Finset.mem_filter.mp hX).1
            obtain ⟨hYP, hne, hnu⟩ := Finset.mem_filter.mp hY
            exact (P.mk_mem_nonUniforms (G := G) (ε := ξ)).mpr ⟨hXP, hYP, hne.symm, hnu⟩
          · cases x; cases y; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
        exact h1.trans (by exact_mod_cast h2)
      have hP_ub : (#(P.nonUniforms G ξ) : ℝ) ≤ (k : ℝ) ^ 2 * ξ := by
        have h1 := hP_unif
        rw [Finpartition.IsUniform] at h1
        have hkk : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
          have hR : ((k * (k - 1) : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast this
          simpa [sq] using hR
        exact h1.trans (mul_le_mul_of_nonneg_right hkk hξ_pos.le)
      have hsqrt_pos : 0 < Real.sqrt ξ * (k : ℝ) := mul_pos (Real.sqrt_pos.mpr hξ_pos) hkR_pos
      have hsq : (k : ℝ) ^ 2 * ξ = (Real.sqrt ξ * (k : ℝ)) * (Real.sqrt ξ * (k : ℝ)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hξ_pos.le]; ring
      have hle_sqrt : (#BadP : ℝ) ≤ Real.sqrt ξ * (k : ℝ) := by
        have hcomb : (#BadP : ℝ) * (Real.sqrt ξ * (k : ℝ)) ≤
            (Real.sqrt ξ * (k : ℝ)) * (Real.sqrt ξ * (k : ℝ)) :=
          hsum_nonunif.trans (hP_ub.trans_eq hsq)
        exact le_of_mul_le_mul_right hcomb hsqrt_pos
      exact hle_sqrt.trans (mul_le_mul_of_nonneg_right hsqrt_ξ hkR_pos.le)
    let GoodP : Finset (Finset (Fin n)) := P.parts \ BadP
    set k' : ℕ := #GoodP
    have hk'_le_k : k' ≤ k := Finset.card_le_card Finset.sdiff_subset
    have hk'_pos : 0 < k' := by
      have hnat : k ≤ k' + #BadP := by
        have hsub : P.parts ⊆ GoodP ∪ BadP := fun X hX ↦ by
          by_cases hmem : X ∈ BadP
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX, hmem⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hR : (k : ℝ) ≤ (k' : ℝ) + (#BadP : ℝ) := by exact_mod_cast hnat
      have : (0 : ℝ) < (k' : ℝ) := by nlinarith
      exact_mod_cast this
    -- Define the reduced graph `R'` on `GoodP`
    let R' : SimpleGraph GoodP :=
      { Adj := fun X Y ↦
          X.1 ≠ Y.1 ∧ G.IsUniform ξ X.1 Y.1 ∧ d ≤ (G.edgeDensity X.1 Y.1 : ℝ)
        symm := ⟨fun _ _ ⟨hne, hu, hd⟩ ↦
          ⟨hne.symm, hu.symm, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩ }
    -- Minimum degree bound in `R'`: every `X ∈ GoodP` has `R'.degree X ≥ (1 / 4 + η / 2) * k'`
    have hR'_deg :
        ∀ X : GoodP, ((1 : ℝ) / 4 + η / 2) * (k' : ℝ) ≤ (R'.degree X : ℝ) := by
      intro X
      have hXP : X.1 ∈ P.parts := (Finset.mem_sdiff.mp X.2).1
      have hXnotBad : X.1 ∉ BadP := (Finset.mem_sdiff.mp X.2).2
      have hX_nonunif :
          (#(P.parts.filter fun Y ↦ Y ≠ X.1 ∧ ¬ G.IsUniform ξ X.1 Y) : ℝ) ≤
            (η / 32) * (k : ℝ) := by
        have hle : (#(P.parts.filter fun Y ↦ Y ≠ X.1 ∧ ¬ G.IsUniform ξ X.1 Y) : ℝ) ≤
            Real.sqrt ξ * (k : ℝ) := by
          by_contra hgt; push Not at hgt
          exact hXnotBad (Finset.mem_filter.mpr ⟨hXP, hgt⟩)
        exact hle.trans (mul_le_mul_of_nonneg_right hsqrt_ξ hkR_pos.le)
      exact reduced_degree_ge_of_reg_partition G P BadP (Finset.filter_subset _ _)
        hη_pos hη_le_quarter hm_pos hP_card_bounds hkm_le_n h1_le_kη h2_le_mη
        hBadP_card hdeg_v X hX_nonunif R' (fun _ _ ↦ Iff.rfl)
    -- Active clusters `Act v ⊆ GoodP` for every vertex `v : Fin n`
    let Act : Fin n → Finset GoodP := fun v ↦
      Finset.univ.filter fun U : GoodP ↦
        (η / 4) * (#U.1 : ℝ) ≤ (#(G.neighborFinset v ∩ U.1) : ℝ)
    have hAct_card : ∀ v : Fin n, ((1 : ℝ) / 4 + η / 2) * (k' : ℝ) ≤ (#(Act v) : ℝ) :=
      fun v ↦ active_clusters_card_ge_of_reg_partition G P BadP (Finset.filter_subset _ _)
        hη_pos hη_le_quarter hm_pos hP_card_bounds hkm_le_n h2_le_mη hBadP_card hdeg_v v
    -- Common `R'`-neighbor of active clusters yields a `c_good`-good edge
    have hgood_of_common : ∀ {p q : Fin n}, G.Adj p q →
        ∀ {U₁ U₂ Z : GoodP}, U₁ ∈ Act p → U₂ ∈ Act q →
        R'.Adj Z U₁ → R'.Adj Z U₂ → IsGoodEdge G c_good p q :=
      fun {p q} hpq {U₁ U₂ Z} hU₁ hU₂ hZU₁ hZU₂ ↦
        isGoodEdge_of_common_reduced_neighbor G hd_pos hη_pos hξ_le_η4 hξ_le_quarter
          (by dsimp only [β] at hξ_le_β; exact hξ_le_β) hM_pos hn_div_2M hpq
          (Finset.mem_filter.mp hU₁).2 (Finset.mem_filter.mp hU₂).2
          (Nat.cast_le.mpr (hP_card_bounds U₁.1 (Finset.mem_sdiff.mp U₁.2).1).1)
          (Nat.cast_le.mpr (hP_card_bounds U₂.1 (Finset.mem_sdiff.mp U₂.2).1).1)
          (Nat.cast_le.mpr (hP_card_bounds Z.1 (Finset.mem_sdiff.mp Z.2).1).1)
          hZU₁.2.1 hZU₁.2.2 hZU₂.2.1 hZU₂.2.2
    -- Helper: any homomorphism `ψ : H →g R'` finishes the goal via regularity counting
    have hfinish_of_hom :
        Nonempty (H →g R') → μ * ε * (n : ℝ) ^ h ≤ (G.copyCount H : ℝ) := by
      rintro ⟨ψ⟩
      have hreg := copyCount_ge_of_regular_hom H R' G ψ (fun U : GoodP ↦ U.1)
        hd_pos hd_le1 hξ_le_β hξ_le_cnt
        (fun U ↦ (hP_card_bounds U.1 (Finset.mem_sdiff.mp U.2).1).1)
        hm_ge_cnt (fun a b hab ↦ ⟨hab.2.1, hab.2.2⟩)
      have hm_pow : ((n : ℝ) / (2 * (M : ℝ))) ^ h ≤ (m : ℝ) ^ h :=
        pow_le_pow_left₀ (by positivity) hn_div_2M h
      have hμ_le : μ ≤ c_reg :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      have hcreg_eq : c_reg * (n : ℝ) ^ h =
          (β ^ (h * h) / ((2 : ℝ) ^ h * (h : ℝ) ^ h)) * ((n : ℝ) / (2 * (M : ℝ))) ^ h := by
        dsimp only [c_reg]
        rw [div_pow (n : ℝ) (2 * (M : ℝ)) h, div_mul_eq_mul_div, mul_div_assoc]
      calc
        μ * ε * (n : ℝ) ^ h ≤ μ * 1 * (n : ℝ) ^ h := by gcongr
        _ = μ * (n : ℝ) ^ h := by ring
        _ ≤ c_reg * (n : ℝ) ^ h := mul_le_mul_of_nonneg_right hμ_le (by positivity)
        _ = (β ^ (h * h) / ((2 : ℝ) ^ h * (h : ℝ) ^ h)) * ((n : ℝ) / (2 * (M : ℝ))) ^ h :=
            hcreg_eq
        _ ≤ (β ^ (h * h) / ((2 : ℝ) ^ h * (h : ℝ) ^ h)) * (m : ℝ) ^ h :=
            mul_le_mul_of_nonneg_left hm_pow (by positivity)
        _ ≤ (G.copyCount H : ℝ) := hreg
    -- Helper: if `Gbad` has no copy of `H`, every copy of `H` in `G` has a `c_good`-good edge
    let Gbad : SimpleGraph (Fin n) :=
      { Adj := fun p q ↦ G.Adj p q ∧ ¬ IsGoodEdge G c_good p q
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun hg ↦ h2 (isGoodEdge_symm hg)⟩⟩
        loopless := ⟨fun p ⟨h1, _⟩ ↦ G.loopless.irrefl p h1⟩ }
    have hfinish_of_Gbad_free : IsEmpty (H →g Gbad) →
        μ * ε * (n : ℝ) ^ h ≤ (G.copyCount H : ℝ) := by
      intro hfree_bad
      have hpop : ∀ φ : H.Copy G, ∃ e ∈ copyEdgeSet φ,
          c_edge * (n : ℝ) ^ (h - 2) ≤ (copyCountContainingEdge H G e : ℝ) := by
        intro φ
        have hex : ∃ u v : W, H.Adj u v ∧ IsGoodEdge G c_good (φ u) (φ v) := by
          by_contra hno; push Not at hno
          exact hfree_bad.false ⟨φ.toHom.toFun, fun {u v} huv ↦
            ⟨φ.toHom.map_adj huv, hno u v huv⟩⟩
        obtain ⟨u, v, huv, hgood⟩ := hex
        have hn_ge_edge : N_edge ≤ n :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans hn_small
        exact ⟨s(φ u, φ v), ⟨s(u, v), huv, rfl⟩,
          hgood_edge_cnt n hn_ge_edge G (φ u) (φ v) hgood⟩
      have hcnt := copyCount_ge_of_forall_copy_has_popular_edge H hH_nonempty G
        hc_edge_pos hk_cop f_cop hdisj_cop hpop
      have hμ_le : μ ≤ c_edge / (H.edgeFinset.card : ℝ) :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hμ_le hε0.le) (by positivity)).trans hcnt
    have hno_common_bad : ∀ {p q : Fin n}, Gbad.Adj p q →
        ∀ {U₁ U₂ Z : GoodP}, U₁ ∈ Act p → U₂ ∈ Act q →
        R'.Adj Z U₁ → R'.Adj Z U₂ → False :=
      fun {_ _} hpq {_ _ _} hU₁ hU₂ hZU₁ hZU₂ ↦
        hpq.2 (hgood_of_common hpq.1 hU₁ hU₂ hZU₁ hZU₂)
    have hR'_deg' : ∀ X : GoodP,
        ((1 : ℝ) / 4 + η / 2) * (Fintype.card GoodP : ℝ) ≤ (R'.degree X : ℝ) :=
      fun X ↦ by rw [Fintype.card_coe]; exact hR'_deg X
    have hAct_card' : ∀ v : Fin n,
        ((1 : ℝ) / 4 + η / 2) * (Fintype.card GoodP : ℝ) ≤ (#(Act v) : ℝ) := fun v ↦ by
      rw [Fintype.card_coe]; exact hAct_card v
    have hcard_GoodP_pos : 0 < Fintype.card GoodP := by rw [Fintype.card_coe]; exact hk'_pos
    rcases nonempty_hom_or_isEmpty_bad_hom H hchi he₀_crit hK3 part5 R' Gbad Act
        hη_pos hcard_GoodP_pos hR'_deg' hAct_card' hno_common_bad with hhom | hfree
    · exact hfinish_of_hom hhom
    · exact hfinish_of_Gbad_free hfree

end CaseThreeUpper

section MasterTheorem

/-- **Gishboliner–Jin–Sudakov three-case linear removal threshold of `3`-chromatic graphs**
(proved unconditionally under standard Lean axioms): for every finite `3`-chromatic simple graph
`H`, `H.linRemovalThreshold = gjsThreeChromaticLinRemovalValue H`. -/
theorem linRemovalThreshold_eq_gjsThreeChromaticLinRemovalValue {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3) :
    H.linRemovalThreshold = gjsThreeChromaticLinRemovalValue H := by
  rw [gjsThreeChromaticLinRemovalValue_def]
  by_cases hcrit : ∃ e, H.IsCriticalEdge e
  · simp only [hcrit]
    by_cases htri : (⊤ : SimpleGraph (Fin 3)) ⊑ H
    · simp only [htri, ite_true]
      exact le_antisymm
        (linRemovalThreshold_le_third_of_isCriticalEdge_and_triangle H hchi hcrit htri)
        (le_linRemovalThreshold_third_of_isContained_top_fin_three H hchi htri)
    · simp only [htri, ite_false]
      exact le_antisymm
        (linRemovalThreshold_le_quarter_of_isCriticalEdge_and_triangleFree H hchi hcrit htri)
        (le_linRemovalThreshold_quarter_of_chromaticNumber_eq_three H hchi)
  · simp only [hcrit]
    exact le_antisymm
      (linRemovalThreshold_le_half_of_chromaticNumber_eq_three H hchi)
      (le_linRemovalThreshold_half_of_not_exists_isCriticalEdge H hchi hcrit)

end MasterTheorem

end SimpleGraph
end PaperLib
