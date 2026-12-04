module

public import PaperLib.Combinatorics.MinDegreeThreshold.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import PaperLib.Combinatorics.SetFamily.HausslerPacking
import PaperLib.Combinatorics.StructuralDecomposition.Modular
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Clique VC-Dimension Reduction, Haussler–Turán Partitions, and Bounded Blow-Up Quotients

This module establishes the upper-bound and structural standard Lean axioms minimum-degree threshold
theory for
complete graphs `K_s` (`(⊤ : SimpleGraph (Fin s))`, `3 ≤ s`):

1. **Weighted diamond replacement (`3 ≤ s`)**: for non-adjacent distinct vertices `u ≠ w` sharing
   an `(s - 2)`-clique `z` in a `K_s`-free graph `G` with
   `((2 * s - 5) / (2 * s - 3) + ε) * Fintype.card V ≤ G.minDegree`, each coordinate replacement
   set `C_i` (`SimpleGraph.cliqueReplacementSet`) has cardinality at least
   `(2 * s - 3) * ε * Fintype.card V`.
2. **VC-dimension reduction above `(2s - 5) / (2s - 3)`**: combining Erdős–Szekeres Ramsey
   extraction on shattered sets (`SimpleGraph.exists_subset_isNClique_or_isNIndepSet_of_choose_le`,
   derived from `SimpleGraph.exists_isNClique_or_isNIndepSet_of_choose_le`) with
   `(s - 2)`-fold clique supersaturation in non-edge common neighborhoods of maximal `K_s`-free
   graphs (`SimpleGraph.card_cliqueFinset_common_ge`) proves
   `SimpleGraph.isVCAdmissible_top_fin_of_lt` and `SimpleGraph.vcThreshold_top_fin_le`.
3. **Haussler–Turán colouring and bounded blow-up quotients (`3 ≤ s`)**: combining Haussler's
   neighborhood partition, Turán's theorem on common neighborhoods, and coordinate-by-coordinate
   diamond replacement proves `SimpleGraph.vcChromaticThreshold_top_fin_le`,
   `SimpleGraph.isBlowupAdmissible_top_fin_of_lt`, and `SimpleGraph.blowupThreshold_top_fin_le`.

## Main declarations

- `SimpleGraph.cliqueReplacementSet`, `SimpleGraph.card_cliqueReplacementSet_ge`: weighted diamond
  replacement set and lower bound (`3 ≤ s`).
- `SimpleGraph.exists_subset_isNClique_or_isNIndepSet_of_choose_le`: Erdős–Szekeres two-color
  Ramsey lemma on finite vertex subsets.
- `SimpleGraph.card_cliqueFinset_common_ge`, `SimpleGraph.isVCAdmissible_top_fin_of_lt`,
  `SimpleGraph.vcThreshold_top_fin_le`: `(s - 2)`-clique supersaturation, unconditional
  VC-admissibility, and VC-threshold upper bound for `K_s` (`3 ≤ s`).
- `SimpleGraph.not_adj_of_card_symmDiff_neighborFinset_le`,
  `SimpleGraph.isVCChromaticAdmissible_top_fin_of_lt`,
  `SimpleGraph.vcChromaticThreshold_top_fin_le`: Haussler–Turán independent-fiber lemma and
  VC-bounded chromatic-threshold upper bound `(s - 3) / (s - 2)` for `K_s` (`3 ≤ s`).
- `SimpleGraph.cliqueBlowupBound`, `SimpleGraph.exists_isBlowup_top_fin_of_isMaximalFree`,
  `SimpleGraph.isBlowupAdmissible_top_fin_of_lt`, `SimpleGraph.blowupThreshold_top_fin_le`:
  bounded blow-up quotient structure theorem, blow-up admissibility, and blow-up threshold upper
  bound for `K_s` (`3 ≤ s`).
-/

@[expose] public section

open scoped Finset symmDiff

namespace SimpleGraph

/-! ### 1. Weighted Diamond Replacement Lemma -/

section DiamondReplacement

/-- The coordinate `i` diamond replacement set of an `(s - 2)`-tuple `z : Fin (s - 2) → V` inside
the common neighborhood of `u` and `w` in `G`: vertices `y` adjacent to `u`, `w`, and every `z l`
for `l ≠ i`, while non-adjacent to `z i`. -/
def cliqueReplacementSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s : ℕ} (u w : V) (z : Fin (s - 2) → V) (i : Fin (s - 2)) : Finset V :=
  Finset.univ.filter fun y : V ↦
    G.Adj u y ∧ G.Adj w y ∧ ¬ G.Adj y (z i) ∧ ∀ l : Fin (s - 2), l ≠ i → G.Adj y (z l)

/-- Definitional unfolding of `SimpleGraph.cliqueReplacementSet`. -/
theorem cliqueReplacementSet_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s : ℕ} (u w : V) (z : Fin (s - 2) → V) (i : Fin (s - 2)) :
    G.cliqueReplacementSet u w z i =
      Finset.univ.filter fun y : V ↦
        G.Adj u y ∧ G.Adj w y ∧ ¬ G.Adj y (z i) ∧ ∀ l : Fin (s - 2), l ≠ i → G.Adj y (z l) :=
  rfl

@[simp, grind =]
theorem mem_cliqueReplacementSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : ℕ} {u w : V} {z : Fin (s - 2) → V} {i : Fin (s - 2)} {y : V} :
    y ∈ G.cliqueReplacementSet u w z i ↔
      G.Adj u y ∧ G.Adj w y ∧ ¬ G.Adj y (z i) ∧ ∀ l : Fin (s - 2), l ≠ i → G.Adj y (z l) := by
  simp [cliqueReplacementSet]

private lemma not_adj_common_of_clique_free {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hs : 3 ≤ s) (hfree : (⊤ : SimpleGraph (Fin s)).Free G)
    {u : V} {z : Fin (s - 2) → V}
    (hu : ∀ j : Fin (s - 2), G.Adj u (z j))
    (hz : Pairwise fun j l : Fin (s - 2) ↦ G.Adj (z j) (z l))
    {y : V} (hyu : G.Adj u y) (hyz : ∀ j : Fin (s - 2), G.Adj y (z j)) : False := by
  let f : Fin s → V := fun k ↦
    if hk0 : k.val = 0 then u
    else if hk1 : k.val = 1 then y
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  have hadj : Pairwise fun a b : Fin s ↦ G.Adj (f a) (f b) := fun a b hab ↦ by
    have ha := a.isLt; have hb := b.isLt; have habv : a.val ≠ b.val := Fin.val_ne_of_ne hab
    dsimp only [f]
    split_ifs with ha0 ha1 hb0 hb1 hb1' hb0' hb1''
    · omega
    · exact hyu
    · exact hu _
    · exact hyu.symm
    · omega
    · exact hyz _
    · exact (hu _).symm
    · exact (hyz _).symm
    · exact hz (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hinj : Function.Injective f := fun a b hfab ↦ by
    by_contra hab
    exact (hadj hab).ne hfab
  exact hfree ⟨⟨⟨f, fun {a b} hab ↦ hadj hab⟩, hinj⟩⟩

/-- **Weighted Diamond Replacement Lemma**: if `3 ≤ s`, `G` is a finite `K_s`-free graph on `V`
with `((2 * s - 5) / (2 * s - 3) + ε) * Fintype.card V ≤ G.minDegree`, and `u` and `w` are
vertices whose common neighborhood contains an `(s - 2)`-clique `z : Fin (s - 2) → V`, then every
coordinate replacement set `G.cliqueReplacementSet u w z i` has cardinality at least
`(2 * s - 3) * ε * Fintype.card V`. -/
theorem card_cliqueReplacementSet_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 3 ≤ s) {ε : ℝ}
    (hfree : (⊤ : SimpleGraph (Fin s)).Free G)
    (hdeg : ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε) * Fintype.card V ≤ G.minDegree)
    {u w : V} {z : Fin (s - 2) → V}
    (hu : ∀ j : Fin (s - 2), G.Adj u (z j))
    (hw : ∀ j : Fin (s - 2), G.Adj w (z j))
    (hz : Pairwise fun j l : Fin (s - 2) ↦ G.Adj (z j) (z l))
    (i : Fin (s - 2)) :
    (2 * (s : ℝ) - 3) * ε * Fintype.card V ≤ (#(G.cliqueReplacementSet u w z i) : ℝ) := by
  classical
  let wt : V → ℕ := fun y ↦
    (if G.Adj u y then 1 else 0) + (if G.Adj w y then 1 else 0) +
      (if G.Adj (z i) y then 1 else 0) +
      2 * ∑ l ∈ Finset.univ.erase i, (if G.Adj (z l) y then 1 else 0)
  have hwt_le : ∀ y : V,
      wt y ≤ (2 * s - 5) + (if y ∈ G.cliqueReplacementSet u w z i then 1 else 0) := fun y ↦ by
    have herase_card : #(Finset.univ.erase i) = s - 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
    by_cases hall_erase : ∀ l : Fin (s - 2), l ≠ i → G.Adj y (z l)
    · have hsum_eq : (∑ l ∈ Finset.univ.erase i, (if G.Adj (z l) y then 1 else 0)) = s - 3 := by
        calc
          (∑ l ∈ Finset.univ.erase i, (if G.Adj (z l) y then 1 else 0))
              = ∑ _l ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun l hl ↦ by
                  have hzl : G.Adj (z l) y := (hall_erase l (Finset.ne_of_mem_erase hl)).symm
                  simp [hzl]
          _ = s - 3 := by simp [herase_card]
      have hall_z : G.Adj (z i) y → ∀ j : Fin (s - 2), G.Adj y (z j) := fun hzi j ↦ by
        by_cases hji : j = i
        · exact hji ▸ hzi.symm
        · exact hall_erase j hji
      have hno_u : ¬ (G.Adj u y ∧ G.Adj (z i) y) := fun ⟨hyu, hzi⟩ ↦
        not_adj_common_of_clique_free hs hfree hu hz hyu (hall_z hzi)
      have hno_w : ¬ (G.Adj w y ∧ G.Adj (z i) y) := fun ⟨hyw, hzi⟩ ↦
        not_adj_common_of_clique_free hs hfree hw hz hyw (hall_z hzi)
      by_cases hyu : G.Adj u y <;> by_cases hyw : G.Adj w y <;> by_cases hzi : G.Adj (z i) y
      · exact (hno_u ⟨hyu, hzi⟩).elim
      · have hmem : y ∈ G.cliqueReplacementSet u w z i :=
          mem_cliqueReplacementSet.mpr ⟨hyu, hyw, fun h ↦ hzi h.symm, hall_erase⟩
        dsimp only [wt]; simp only [hsum_eq, hyu, hyw, hzi, hmem, ↓reduceIte]; omega
      · exact (hno_u ⟨hyu, hzi⟩).elim
      · dsimp only [wt]; simp only [hsum_eq, hyu, hyw, hzi, ↓reduceIte]; split_ifs <;> omega
      · exact (hno_w ⟨hyw, hzi⟩).elim
      · dsimp only [wt]; simp only [hsum_eq, hyu, hyw, hzi, ↓reduceIte]; split_ifs <;> omega
      · dsimp only [wt]; simp only [hsum_eq, hyu, hyw, hzi, ↓reduceIte]; split_ifs <;> omega
      · dsimp only [wt]; simp only [hsum_eq, hyu, hyw, hzi, ↓reduceIte]; split_ifs <;> omega
    · push Not at hall_erase
      obtain ⟨l₀, hl₀ne, hnl₀⟩ := hall_erase
      have hl₀mem : l₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hl₀ne, Finset.mem_univ l₀⟩
      have hsum_strict :
          (∑ l ∈ Finset.univ.erase i, (if G.Adj (z l) y then 1 else 0)) + 1 ≤ s - 3 := by
        have hsplit := Finset.add_sum_erase (Finset.univ.erase i)
          (fun l ↦ if G.Adj (z l) y then 1 else 0) hl₀mem
        have hzero : (if G.Adj (z l₀) y then 1 else 0) = 0 := by
          have : ¬ G.Adj (z l₀) y := fun h ↦ hnl₀ h.symm
          simp [this]
        have hrest :
            (∑ l ∈ (Finset.univ.erase i).erase l₀, (if G.Adj (z l) y then 1 else 0)) ≤
              #((Finset.univ.erase i).erase l₀) := by
          calc
            _ ≤ ∑ _l ∈ (Finset.univ.erase i).erase l₀, 1 :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
            _ = _ := by simp
        have hcard_er2 : #((Finset.univ.erase i).erase l₀) = s - 4 := by
          rw [Finset.card_erase_of_mem hl₀mem, herase_card]; omega
        have hs4 : 4 ≤ s := by
          have := i.isLt; have := l₀.isLt
          have hne_val : i.val ≠ l₀.val := Fin.val_ne_of_ne hl₀ne.symm
          omega
        omega
      dsimp only [wt]
      split_ifs <;> omega
  have hdeg_eq : ∀ x : V, (∑ y : V, if G.Adj x y then 1 else 0) = G.degree x := fun x ↦ by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
  have hsum_wt : (∑ y : V, wt y) =
      G.degree u + G.degree w + G.degree (z i) +
        2 * ∑ l ∈ Finset.univ.erase i, G.degree (z l) := by
    simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum, hdeg_eq]
    rw [Finset.sum_comm]
    simp only [hdeg_eq]
  have hmin_sum : (2 * s - 3) * G.minDegree ≤ ∑ y : V, wt y := by
    rw [hsum_wt]
    have hdu := G.minDegree_le_degree u
    have hdw := G.minDegree_le_degree w
    have hdzi := G.minDegree_le_degree (z i)
    have hdzl : (s - 3) * G.minDegree ≤ ∑ l ∈ Finset.univ.erase i, G.degree (z l) := by
      have herase_card : #(Finset.univ.erase i) = s - 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
      calc
        (s - 3) * G.minDegree = ∑ _l ∈ Finset.univ.erase i, G.minDegree := by simp [herase_card]
        _ ≤ ∑ l ∈ Finset.univ.erase i, G.degree (z l) :=
          Finset.sum_le_sum fun l _ ↦ G.minDegree_le_degree (z l)
    calc
      (2 * s - 3) * G.minDegree =
          G.minDegree + G.minDegree + G.minDegree + 2 * ((s - 3) * G.minDegree) := by
            have : 2 * s - 3 = 1 + 1 + 1 + 2 * (s - 3) := by omega
            rw [this]; ring
      _ ≤ G.degree u + G.degree w + G.degree (z i) +
            2 * ∑ l ∈ Finset.univ.erase i, G.degree (z l) := by omega
  have hupper_sum :
      (∑ y : V, wt y) ≤ (2 * s - 5) * Fintype.card V + #(G.cliqueReplacementSet u w z i) := by
    calc
      (∑ y : V, wt y) ≤
          ∑ y : V, ((2 * s - 5) + if y ∈ G.cliqueReplacementSet u w z i then 1 else 0) :=
        Finset.sum_le_sum fun y _ ↦ hwt_le y
      _ = (2 * s - 5) * Fintype.card V + #(G.cliqueReplacementSet u w z i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Nat.mul_comm, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hnat_ineq :
      (2 * s - 3) * G.minDegree ≤
        (2 * s - 5) * Fintype.card V + #(G.cliqueReplacementSet u w z i) :=
    hmin_sum.trans hupper_sum
  have hreal_ineq :
      ((2 * s - 3 : ℕ) : ℝ) * (G.minDegree : ℝ) ≤
        ((2 * s - 5 : ℕ) : ℝ) * (Fintype.card V : ℝ) +
          (#(G.cliqueReplacementSet u w z i) : ℝ) := by
    exact_mod_cast hnat_ineq
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have hcast3 : ((2 * s - 3 : ℕ) : ℝ) = 2 * (s : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  have hcast5 : ((2 * s - 5 : ℕ) : ℝ) = 2 * (s : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hcast3, hcast5] at hreal_ineq
  have hpos : (0 : ℝ) < 2 * (s : ℝ) - 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdeg hpos.le
  have hident : (2 * (s : ℝ) - 3) *
      (((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε) * Fintype.card V) =
      (2 * (s : ℝ) - 5) * Fintype.card V + (2 * (s : ℝ) - 3) * ε * Fintype.card V := by
    field_simp [hpos.ne']
  linarith

end DiamondReplacement

/-! ### 2. Erdős–Szekeres Ramsey Lemma and `(s - 2)`-Clique Supersaturation -/

section RamseyAndSupersaturation

/-- **Erdős–Szekeres two-color Ramsey bound on vertex subsets**: for every `a b : ℕ`, every finite
vertex subset `S : Finset V` with `(a + b).choose a ≤ #S` contains either an `(a + 1)`-clique or a
`(b + 1)`-independent set in `G`. -/
theorem exists_subset_isNClique_or_isNIndepSet_of_choose_le {V : Type*} (G : SimpleGraph V) :
    ∀ (a b : ℕ) (S : Finset V), (a + b).choose a ≤ #S →
      (∃ A ⊆ S, G.IsNClique (a + 1) A) ∨ (∃ B ⊆ S, G.IsNIndepSet (b + 1) B) := by
  intro a b S hcard
  have hS : (a + b).choose a ≤ Nat.card (S : Set V) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
  rcases (G.induce (S : Set V)).exists_isNClique_or_isNIndepSet_of_choose_le hS with
    ⟨A, hA⟩ | ⟨B, hB⟩
  · refine Or.inl ⟨A.map (.subtype _), fun x hx ↦ ?_, (G.isNClique_induce_iff _ _ _).mp hA⟩
    obtain ⟨⟨x, hxS⟩, -, rfl⟩ := Finset.mem_map.mp hx
    exact hxS
  · have hBcl : Gᶜ.IsNClique (b + 1) (B.map (.subtype _)) := by
      have hcompl : (G.induce (S : Set V))ᶜ = Gᶜ.induce (S : Set V) := by
        ext u v; simp only [compl_adj, induce_adj, ne_eq, Subtype.ext_iff]
      have hB' : (Gᶜ.induce (S : Set V)).IsNClique (b + 1) B :=
        hcompl ▸ (G.induce (S : Set V)).isNClique_compl.mpr hB
      exact (Gᶜ.isNClique_induce_iff _ _ _).mp hB'
    refine Or.inr ⟨B.map (.subtype _), fun x hx ↦ ?_, G.isNClique_compl.mp hBcl⟩
    obtain ⟨⟨x, hxS⟩, -, rfl⟩ := Finset.mem_map.mp hx
    exact hxS

private lemma exists_common_clique_of_isMaximalFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 3 ≤ s)
    (hmax : (⊤ : SimpleGraph (Fin s)).IsMaximalFree G)
    {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    ∃ K : Finset V, K ⊆ G.neighborFinset u ∩ G.neighborFinset w ∧ G.IsNClique (s - 2) K := by
  have hmax_cf : Maximal (fun H : SimpleGraph V ↦ H.CliqueFree s) G := by
    rw [isMaximalFree_iff] at hmax
    refine ⟨cliqueFree_iff_free_top_fin.mpr hmax.1, fun H hH hle ↦
      hmax.2 (cliqueFree_iff_free_top_fin.mp hH) hle⟩
  have hs1 : (s - 1) + 1 = s := by omega
  rw [← hs1] at hmax_cf
  obtain ⟨K, huK, hwK, hcl_u, hcl_w⟩ := exists_of_maximal_cliqueFree_not_adj hmax_cf hne hnadj
  have hKcl : G.IsNClique (s - 2) K := by
    simpa [Finset.erase_insert huK, show (s - 1) - 1 = s - 2 by omega] using
      hcl_u.erase_of_mem (Finset.mem_insert_self u K)
  refine ⟨K, fun x hx ↦ Finset.mem_inter.mpr ⟨?_, ?_⟩, hKcl⟩
  · rw [G.mem_neighborFinset]
    exact hcl_u.1 (Finset.mem_insert_self u K) (Finset.mem_insert_of_mem hx)
      (fun hux ↦ huK (hux ▸ hx))
  · rw [G.mem_neighborFinset]
    exact hcl_w.1 (Finset.mem_insert_self w K) (Finset.mem_insert_of_mem hx)
      (fun hwx ↦ hwK (hwx ▸ hx))

private lemma exists_tuple_of_isNClique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {K : Finset V} (hcl : G.IsNClique m K) :
    ∃ z : Fin m → V, (∀ i, z i ∈ K) ∧ Function.Injective z ∧
      Pairwise (fun i j ↦ G.Adj (z i) (z j)) ∧ Finset.univ.image z = K := by
  let e : Fin m ≃ K := (Finset.equivFinOfCardEq hcl.card_eq).symm
  refine ⟨fun i ↦ (e i).1, fun i ↦ (e i).2,
    fun i j hij ↦ e.injective (Subtype.ext hij),
    fun i j hij ↦ hcl.1 (e i).2 (e j).2 (fun h ↦ hij (e.injective (Subtype.ext h))), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

private lemma card_filter_image_clique_le_factorial {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (K : Finset V) :
    #(Finset.univ.filter fun f : Fin m → V ↦ Function.Injective f ∧ Finset.univ.image f = K) ≤
      m.factorial := by
  by_cases hcard : #K = m
  · let S := Finset.univ.filter fun f : Fin m → V ↦ Function.Injective f ∧ Finset.univ.image f = K
    let e : K ≃ Fin m := Finset.equivFinOfCardEq hcard
    let toPerm : S → Equiv.Perm (Fin m) := fun ⟨f, hf⟩ ↦
      have hfinj := (Finset.mem_filter.mp hf).2.1
      have hfimg := (Finset.mem_filter.mp hf).2.2
      Equiv.ofBijective (fun i ↦ e ⟨f i, hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
        ((Finite.injective_iff_bijective).mp fun i j hij ↦
          hfinj (congrArg Subtype.val (e.injective hij)))
    have htoPerm_inj : Function.Injective toPerm := by
      rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
      apply Subtype.ext; ext i
      have hi : toPerm ⟨f₁, hf₁⟩ i = toPerm ⟨f₂, hf₂⟩ i :=
        congrFun (congrArg DFunLike.coe heq) i
      exact congrArg Subtype.val (e.injective hi)
    have hle := Fintype.card_le_of_injective toPerm htoPerm_inj
    rw [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hle
    exact hle
  · have hemp :
        (Finset.univ.filter fun f : Fin m → V ↦
          Function.Injective f ∧ Finset.univ.image f = K) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro f _ ⟨hfinj, rfl⟩
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin] at hcard
      exact hcard rfl
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- **Supersaturation of `(s - 2)`-cliques in non-edge common neighborhoods**: in any finite
maximal `K_s`-free graph `G` (`3 ≤ s`) with
`((2 * s - 5) / (2 * s - 3) + ε) * Fintype.card V ≤ G.minDegree` (`0 ≤ ε`), for every pair of
distinct non-adjacent vertices `u ≠ w`, the number of `(s - 2)`-cliques contained in
`G.neighborFinset u ∩ G.neighborFinset w` is at least
`(((2 * s - 3) * ε * Fintype.card V) ^ (s - 2)) / (s - 2).factorial`. -/
theorem card_cliqueFinset_common_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 ≤ ε)
    (hmax : (⊤ : SimpleGraph (Fin s)).IsMaximalFree G)
    (hdeg : ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε) * Fintype.card V ≤ G.minDegree)
    {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    ((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2) / ((s - 2).factorial : ℝ) ≤
      (#((G.cliqueFinset (s - 2)).filter
          (fun K ↦ K ⊆ G.neighborFinset u ∩ G.neighborFinset w)) : ℝ) := by
  obtain ⟨K₀, hK₀sub, hK₀cl⟩ := exists_common_clique_of_isMaximalFree hs hmax hne hnadj
  obtain ⟨z₀, hz₀K, _, hz₀adj, _⟩ := exists_tuple_of_isNClique hK₀cl
  have hu₀ : ∀ j : Fin (s - 2), G.Adj u (z₀ j) := fun j ↦
    (G.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hK₀sub (hz₀K j))).1
  have hw₀ : ∀ j : Fin (s - 2), G.Adj w (z₀ j) := fun j ↦
    (G.mem_neighborFinset w _).mp (Finset.mem_inter.mp (hK₀sub (hz₀K j))).2
  let M : ℕ := Nat.ceil ((2 * (s : ℝ) - 3) * ε * Fintype.card V)
  have hstep : ∀ (t : ℕ) (ht : t ≤ s - 2),
      ∃ ℱ : Finset (Fin (s - 2) → V),
        M ^ t ≤ #ℱ ∧
        (∀ f ∈ ℱ, (∀ j, G.Adj u (f j)) ∧ (∀ j, G.Adj w (f j)) ∧
          Pairwise (fun j l ↦ G.Adj (f j) (f l))) ∧
        (∀ f₁ ∈ ℱ, ∀ f₂ ∈ ℱ, f₁ ≠ f₂ → ∃ i : Fin (s - 2), i.val < t ∧ f₁ i ≠ f₂ i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨{z₀}, by simp, ?_, ?_⟩
      · intro f hf; rw [Finset.mem_singleton.mp hf]; exact ⟨hu₀, hw₀, hz₀adj⟩
      · intro f₁ hf₁ f₂ hf₂ hne_f
        exact (hne_f ((Finset.mem_singleton.mp hf₁).trans (Finset.mem_singleton.mp hf₂).symm)).elim
    | succ t ih =>
      intro ht
      obtain ⟨ℱ, hℱcard, hℱgood, hℱsep⟩ := ih (by omega)
      let i_t : Fin (s - 2) := ⟨t, ht⟩
      let upd : (Fin (s - 2) → V) → V → (Fin (s - 2) → V) := fun f y j ↦
        if j = i_t then y else f j
      let ℱ' : Finset (Fin (s - 2) → V) :=
        ℱ.biUnion fun f ↦ (G.cliqueReplacementSet u w f i_t).image (upd f)
      have hcard_rep : ∀ f ∈ ℱ, M ≤ #(G.cliqueReplacementSet u w f i_t) := fun f hf ↦ by
        obtain ⟨huf, hwf, hzf⟩ := hℱgood f hf
        exact Nat.ceil_le.mpr (card_cliqueReplacementSet_ge hs hmax.1 hdeg huf hwf hzf i_t)
      have hinj_upd : ∀ f : Fin (s - 2) → V, Function.Injective (upd f) := fun f y₁ y₂ heq ↦ by
        simpa [upd] using congrFun heq i_t
      have hdisj : (ℱ : Set (Fin (s - 2) → V)).PairwiseDisjoint
          (fun f ↦ (G.cliqueReplacementSet u w f i_t).image (upd f)) := by
        intro f₁ hf₁ f₂ hf₂ hne_f
        refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hg₁
        obtain ⟨y₂, _, heq⟩ := Finset.mem_image.mp hg₂
        obtain ⟨i, hilt, hne_i⟩ := hℱsep f₁ hf₁ f₂ hf₂ hne_f
        have hi_ne : i ≠ i_t := by
          intro h; have hv := congrArg Fin.val h; dsimp [i_t] at hv; omega
        have hgi : upd f₁ y₁ i = upd f₂ y₂ i := congrFun heq.symm i
        simp only [upd, hi_ne, ↓reduceIte] at hgi
        exact hne_i hgi
      refine ⟨ℱ', ?_, ?_, ?_⟩
      · rw [Finset.card_biUnion hdisj]
        calc
          M ^ (t + 1) = M ^ t * M := pow_succ M t
          _ ≤ #ℱ * M := Nat.mul_le_mul_right M hℱcard
          _ = ∑ _f ∈ ℱ, M := by simp
          _ ≤ ∑ f ∈ ℱ, #((G.cliqueReplacementSet u w f i_t).image (upd f)) :=
            Finset.sum_le_sum fun f hf ↦ by
              rw [Finset.card_image_of_injective _ (hinj_upd f)]
              exact hcard_rep f hf
      · intro g hg
        obtain ⟨f, hf, hgf⟩ := Finset.mem_biUnion.mp hg
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hgf
        obtain ⟨huf, hwf, hzf⟩ := hℱgood f hf
        obtain ⟨hyu, hyw, _, hyz⟩ := mem_cliqueReplacementSet.mp hy
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j l hjl ↦ ?_⟩
        · dsimp only [upd]; split_ifs; exacts [hyu, huf j]
        · dsimp only [upd]; split_ifs; exacts [hyw, hwf j]
        · dsimp only [upd]
          split_ifs with hj hl hl'
          · exact (hjl (hj.trans hl.symm)).elim
          · exact hyz l hl
          · exact (hyz j hj).symm
          · exact hzf hjl
      · intro g₁ hg₁ g₂ hg₂ hne_g
        obtain ⟨f₁, hf₁, hgf₁⟩ := Finset.mem_biUnion.mp hg₁
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hgf₁
        obtain ⟨f₂, hf₂, hgf₂⟩ := Finset.mem_biUnion.mp hg₂
        obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hgf₂
        by_cases hf12 : f₁ = f₂
        · subst hf12
          have hy12 : y₁ ≠ y₂ := fun hy ↦ hne_g (congrArg (upd f₁) hy)
          refine ⟨i_t, Nat.lt_succ_self t, ?_⟩
          simp [upd, hy12]
        · obtain ⟨i, hilt, hne_i⟩ := hℱsep f₁ hf₁ f₂ hf₂ hf12
          have hi_ne : i ≠ i_t := by
            intro h; have hv := congrArg Fin.val h; dsimp [i_t] at hv; omega
          refine ⟨i, Nat.lt_succ_of_lt hilt, ?_⟩
          simp [upd, hi_ne, hne_i]
  obtain ⟨ℱ, hℱcard, hℱgood, _⟩ := hstep (s - 2) le_rfl
  let 𝒞 := (G.cliqueFinset (s - 2)).filter fun K ↦ K ⊆ G.neighborFinset u ∩ G.neighborFinset w
  have hfinj : ∀ f ∈ ℱ, Function.Injective f := fun f hf a b hab ↦ by
    by_contra hne_ab
    exact ((hℱgood f hf).2.2 hne_ab).ne hab
  have hfmem : ∀ f ∈ ℱ, Finset.univ.image f ∈ 𝒞 := fun f hf ↦ by
    obtain ⟨huf, hwf, hzf⟩ := hℱgood f hf
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      exact hzf fun hab ↦ hxy (congrArg f hab)
    · rw [Finset.card_image_of_injective _ (hfinj f hf), Finset.card_fin]
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u _).mpr (huf a), (G.mem_neighborFinset w _).mpr (hwf a)⟩
  have hcount : #ℱ ≤ #𝒞 * (s - 2).factorial := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f ↦ Finset.univ.image f) (t := 𝒞)
      (fun f hf ↦ hfmem f hf)]
    calc
      (∑ K ∈ 𝒞, #(ℱ.filter fun f ↦ Finset.univ.image f = K))
          ≤ ∑ K ∈ 𝒞, (s - 2).factorial := Finset.sum_le_sum fun K _ ↦ by
            refine (Finset.card_le_card fun f hf ↦ ?_).trans
              (card_filter_image_clique_le_factorial K)
            obtain ⟨hfℱ, hfeq⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfinj f hfℱ, hfeq⟩
      _ = #𝒞 * (s - 2).factorial := by simp
  have hM_ge : (2 * (s : ℝ) - 3) * ε * Fintype.card V ≤ (M : ℝ) := Nat.le_ceil _
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have hbase_nn : 0 ≤ (2 * (s : ℝ) - 3) * ε * Fintype.card V := by
    have : 0 ≤ 2 * (s : ℝ) - 3 := by linarith
    positivity
  have hpow_le : ((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2) ≤
      (#𝒞 : ℝ) * ((s - 2).factorial : ℝ) := by
    calc
      ((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2)
          ≤ (M : ℝ) ^ (s - 2) := pow_le_pow_left₀ hbase_nn hM_ge (s - 2)
      _ = ((M ^ (s - 2) : ℕ) : ℝ) := (Nat.cast_pow M (s - 2)).symm
      _ ≤ (#ℱ : ℝ) := Nat.cast_le.mpr hℱcard
      _ ≤ ((#𝒞 * (s - 2).factorial : ℕ) : ℝ) := Nat.cast_le.mpr hcount
      _ = (#𝒞 : ℝ) * ((s - 2).factorial : ℝ) := Nat.cast_mul _ _
  have hfac_pos : (0 : ℝ) < ((s - 2).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (div_le_iff₀ hfac_pos).mpr hpow_le

end RamseyAndSupersaturation

/-! ### 3. Unconditional VC-Dimension Reduction for `K_s` (`3 ≤ s`) -/

section CliqueVCReduction

/-- Explicit quantitative VC-dimension bound for maximal `K_s`-free graphs with minimum degree at
least `((2s - 5) / (2s - 3) + ε) * n`: `(s - 1 + L).choose (s - 1)` where
`L = ⌊1 / (((2s - 3) * ε) ^ (s - 2))⌋ + 1`. -/
noncomputable def cliqueVCDimBound (s : ℕ) (ε : ℝ) : ℕ :=
  let L := Nat.floor (1 / ((2 * (s : ℝ) - 3) * ε) ^ (s - 2)) + 1
  (s - 1 + L).choose (s - 1)

/-- Definitional unfolding of `SimpleGraph.cliqueVCDimBound`. -/
theorem cliqueVCDimBound_def (s : ℕ) (ε : ℝ) :
    cliqueVCDimBound s ε =
      (s - 1 + (Nat.floor (1 / ((2 * (s : ℝ) - 3) * ε) ^ (s - 2)) + 1)).choose (s - 1) :=
  rfl

private lemma pairwiseDisjoint_commonCliqueFinset
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s k : ℕ} (hs : 3 ≤ s) (hcf : G.CliqueFree s)
    {e : Fin k → V} {v : Fin k → V} (hv_adj_lt : ∀ {i j : Fin k}, j < i → G.Adj (v i) (e j))
    (idxPos : Finset (Fin k)) :
    (idxPos : Set (Fin k)).PairwiseDisjoint fun i ↦
      (G.cliqueFinset (s - 2)).filter fun K ↦
        K ⊆ G.neighborFinset (v i) ∩ G.neighborFinset (e i) := by
  have step : ∀ {i₁ i₂ : Fin k}, i₁ < i₂ →
      Disjoint
        ((G.cliqueFinset (s - 2)).filter fun K ↦
          K ⊆ G.neighborFinset (v i₁) ∩ G.neighborFinset (e i₁))
        ((G.cliqueFinset (s - 2)).filter fun K ↦
          K ⊆ G.neighborFinset (v i₂) ∩ G.neighborFinset (e i₂)) := by
    intro i₁ i₂ hlt
    refine Finset.disjoint_left.mpr fun K hK₁ hK₂ ↦ ?_
    obtain ⟨hKcl, hKsub₁⟩ := Finset.mem_filter.mp hK₁
    obtain ⟨_, hKsub₂⟩ := Finset.mem_filter.mp hK₂
    have hcl_K := mem_cliqueFinset_iff.mp hKcl
    have h1 : G.IsNClique (s - 1) (insert (e i₁) K) := by
      simpa [show s - 2 + 1 = s - 1 by omega] using
        hcl_K.insert fun x hx ↦
          (G.mem_neighborFinset (e i₁) x).mp (Finset.mem_inter.mp (hKsub₁ hx)).2
    have h2 : G.IsNClique s (insert (v i₂) (insert (e i₁) K)) := by
      simpa [show s - 1 + 1 = s by omega] using h1.insert fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxK
        · exact hv_adj_lt hlt
        · exact (G.mem_neighborFinset (v i₂) x).mp (Finset.mem_inter.mp (hKsub₂ hxK)).1
    exact hcf _ h2
  intro i₁ _ i₂ _ hne12
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact step hlt
  · exact (hne12 rfl).elim
  · exact (step hgt).symm

/-- **VC-dimension reduction for maximal `K_s`-free graphs (`3 ≤ s`)**: every finite maximal
`K_s`-free graph `G` on `V` with
`((2 * s - 5) / (2 * s - 3) + ε) * Fintype.card V ≤ G.minDegree` (`ε > 0`) satisfies
`G.vcDim ≤ cliqueVCDimBound s ε`. -/
theorem vcDim_le_cliqueVCDimBound_of_isMaximalFree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (hmax : (⊤ : SimpleGraph (Fin s)).IsMaximalFree G)
    (hdeg : ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε) * Fintype.card V ≤ G.minDegree) :
    G.vcDim ≤ cliqueVCDimBound s ε := by
  classical
  cases isEmpty_or_nonempty V
  · simp
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
    have h2s3_pos : (0 : ℝ) < 2 * (s : ℝ) - 3 := by linarith
    let L : ℕ := Nat.floor (1 / ((2 * (s : ℝ) - 3) * ε) ^ (s - 2)) + 1
    rw [G.vcDim_le_iff]
    intro S hS
    by_contra hgt
    push Not at hgt
    have hcardS : (s - 1 + L).choose (s - 1) ≤ #S := Nat.le_of_lt hgt
    rcases G.exists_subset_isNClique_or_isNIndepSet_of_choose_le (s - 1) L S hcardS with
      ⟨A, _, hAcl⟩ | ⟨B, hBS, hBind⟩
    · have hcf : G.CliqueFree s := cliqueFree_iff_free_top_fin.mpr hmax.1
      rw [show s - 1 + 1 = s by omega] at hAcl
      exact hcf A hAcl
    · let k := L + 1
      have hBcard : #B = k := hBind.2
      let e : Fin k ≃ B := (Finset.equivFinOfCardEq hBcard).symm
      have hBind_adj : ∀ i j : Fin k, ¬ G.Adj (e i).1 (e j).1 := fun i j hadj ↦ by
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _ hadj
        · exact hBind.1 (e i).2 (e j).2 (fun h ↦ hij (e.injective (Subtype.ext h))) hadj
      let initSeg : Fin k → Finset V := fun i ↦
        (Finset.univ.filter fun j : Fin k ↦ j < i).image fun j ↦ (e j).1
      have hSshatB : G.neighborFamily.Shatters B := hS.mono_right hBS
      have hwit : ∀ i : Fin k, ∃ v : V, B ∩ G.neighborFinset v = initSeg i := fun i ↦ by
        have hsub : initSeg i ⊆ B := fun x hx ↦ by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact (e j).2
        obtain ⟨U, hU, hBU⟩ := hSshatB hsub
        obtain ⟨v, rfl⟩ := mem_neighborFamily.mp hU
        exact ⟨v, hBU⟩
      let v : Fin k → V := fun i ↦ Classical.choose (hwit i)
      have hv_spec : ∀ i : Fin k, B ∩ G.neighborFinset (v i) = initSeg i :=
        fun i ↦ Classical.choose_spec (hwit i)
      have hv_adj_lt : ∀ {i j : Fin k}, j < i → G.Adj (v i) (e j).1 := fun {i j} hji ↦ by
        have hmem : (e j).1 ∈ initSeg i :=
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩, rfl⟩
        rw [← hv_spec i] at hmem
        exact (G.mem_neighborFinset (v i) (e j).1).mp (Finset.mem_inter.mp hmem).2
      have hv_not_adj_self : ∀ i : Fin k, ¬ G.Adj (v i) (e i).1 := fun i hadj ↦ by
        have hmem : (e i).1 ∈ B ∩ G.neighborFinset (v i) :=
          Finset.mem_inter.mpr ⟨(e i).2, (G.mem_neighborFinset (v i) (e i).1).mpr hadj⟩
        rw [hv_spec i] at hmem
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
        exact lt_irrefl i (e.injective (Subtype.ext heq) ▸ (Finset.mem_filter.mp hj).2)
      have hv_ne_pos : ∀ i : Fin k, 0 < i.val → v i ≠ (e i).1 := fun i hi0 heq ↦ by
        let j₀ : Fin k := ⟨0, by omega⟩
        have hji : j₀ < i := hi0
        have hadj : G.Adj (v i) (e j₀).1 := hv_adj_lt hji
        rw [heq] at hadj
        exact hBind_adj i j₀ hadj
      let z0 : Fin k := ⟨0, by omega⟩
      let idxPos : Finset (Fin k) := Finset.univ.erase z0
      have hcard_idxPos : #idxPos = L := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      have hidx_pos : ∀ i ∈ idxPos, 0 < i.val := fun i hi ↦ by
        have hne0 : i.val ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
        exact Nat.pos_of_ne_zero hne0
      let 𝒬 : Fin k → Finset (Finset V) := fun i ↦
        (G.cliqueFinset (s - 2)).filter fun K ↦
          K ⊆ G.neighborFinset (v i) ∩ G.neighborFinset (e i).1
      have h𝒬_disj : (idxPos : Set (Fin k)).PairwiseDisjoint 𝒬 :=
        pairwiseDisjoint_commonCliqueFinset hs (cliqueFree_iff_free_top_fin.mpr hmax.1)
          hv_adj_lt idxPos
      have htotal_cliques : #(G.cliqueFinset (s - 2)) * (s - 2).factorial ≤
          (Fintype.card V) ^ (s - 2) := by
        calc
          #(G.cliqueFinset (s - 2)) * (s - 2).factorial
              ≤ (Fintype.card V).choose (s - 2) * (s - 2).factorial :=
                Nat.mul_le_mul_right _ G.card_cliqueFinset_le
          _ = (Fintype.card V).descFactorial (s - 2) :=
                (Nat.descFactorial_eq_factorial_mul_choose _ _) ▸ Nat.mul_comm _ _
          _ ≤ (Fintype.card V) ^ (s - 2) := Nat.descFactorial_le_pow _ _
      have hbiUnion_le : ∑ i ∈ idxPos, #(𝒬 i) ≤ #(G.cliqueFinset (s - 2)) := by
        rw [← Finset.card_biUnion h𝒬_disj]
        exact Finset.card_le_card fun K hK ↦ by
          obtain ⟨i, _, hiK⟩ := Finset.mem_biUnion.mp hK
          exact (Finset.mem_filter.mp hiK).1
      have heach_ge : ∀ i ∈ idxPos,
          ((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2) / ((s - 2).factorial : ℝ) ≤
            (#(𝒬 i) : ℝ) := fun i hi ↦
        card_cliqueFinset_common_ge hs hε.le hmax hdeg
          (hv_ne_pos i (hidx_pos i hi)) (hv_not_adj_self i)
      have hfac_pos : (0 : ℝ) < ((s - 2).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hVpow_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ (s - 2) := pow_pos hn_pos (s - 2)
      have hsum_cliques :
          (L : ℝ) * (((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2) /
            ((s - 2).factorial : ℝ)) ≤ (#(G.cliqueFinset (s - 2)) : ℝ) := by
        calc
          (L : ℝ) * (((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2) /
              ((s - 2).factorial : ℝ))
              = ∑ _i ∈ idxPos,
                  (((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2) /
                    ((s - 2).factorial : ℝ)) := by simp [hcard_idxPos]
          _ ≤ ∑ i ∈ idxPos, (#(𝒬 i) : ℝ) := Finset.sum_le_sum heach_ge
          _ = ((∑ i ∈ idxPos, #(𝒬 i) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
          _ ≤ (#(G.cliqueFinset (s - 2)) : ℝ) := Nat.cast_le.mpr hbiUnion_le
      have h1 : (L : ℝ) * ((2 * (s : ℝ) - 3) * ε) ^ (s - 2) * (Fintype.card V : ℝ) ^ (s - 2) ≤
          1 * (Fintype.card V : ℝ) ^ (s - 2) := by
        have hm := mul_le_mul_of_nonneg_right hsum_cliques hfac_pos.le
        have htot_real : (#(G.cliqueFinset (s - 2)) : ℝ) * ((s - 2).factorial : ℝ) ≤
            (Fintype.card V : ℝ) ^ (s - 2) := by exact_mod_cast htotal_cliques
        have hlhs : (L : ℝ) * (((2 * (s : ℝ) - 3) * ε * Fintype.card V) ^ (s - 2) /
            ((s - 2).factorial : ℝ)) * ((s - 2).factorial : ℝ) =
            (L : ℝ) * ((2 * (s : ℝ) - 3) * ε) ^ (s - 2) * (Fintype.card V : ℝ) ^ (s - 2) := by
          rw [mul_assoc (L : ℝ), div_mul_cancel₀ _ hfac_pos.ne', mul_pow, ← mul_assoc]
        linarith
      have hL_le : (L : ℝ) * ((2 * (s : ℝ) - 3) * ε) ^ (s - 2) ≤ 1 :=
        le_of_mul_le_mul_right h1 hVpow_pos
      have hpow_pos : (0 : ℝ) < ((2 * (s : ℝ) - 3) * ε) ^ (s - 2) := by positivity
      have hL_div : (L : ℝ) ≤ 1 / ((2 * (s : ℝ) - 3) * ε) ^ (s - 2) :=
        (le_div_iff₀ hpow_pos).mpr hL_le
      have hL_gt : 1 / ((2 * (s : ℝ) - 3) * ε) ^ (s - 2) < (L : ℝ) := by
        dsimp only [L]
        push_cast
        exact Nat.lt_floor_add_one _
      linarith

/-- **Unconditional VC-admissibility of `K_s` (`3 ≤ s`) above `(2s - 5) / (2s - 3)`**: every
density `α > (2 * s - 5) / (2 * s - 3)` is VC-admissible for `⊤ : SimpleGraph (Fin s)`. -/
theorem isVCAdmissible_top_fin_of_lt {s : ℕ} (hs : 3 ≤ s) {α : ℝ}
    (hα : (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) < α) :
    (⊤ : SimpleGraph (Fin s)).IsVCAdmissible α := by
  let ε : ℝ := α - (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3)
  have hε : 0 < ε := sub_pos.mpr hα
  rw [isVCAdmissible_iff]
  refine ⟨cliqueVCDimBound s ε, fun n G _ hmax hdeg ↦ ?_⟩
  exact vcDim_le_cliqueVCDimBound_of_isMaximalFree hs hε hmax
    (by simpa only [Fintype.card_fin, ε] using (by linarith :
      ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + (α - (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3))) *
        (n : ℝ) ≤ (G.minDegree : ℝ)))

/-- **Unconditional VC-threshold upper bound for `K_s` (`3 ≤ s`)**:
`(⊤ : SimpleGraph (Fin s)).vcThreshold ≤ (2 * s - 5) / (2 * s - 3)`. -/
theorem vcThreshold_top_fin_le {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).vcThreshold ≤ (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) := by
  rw [vcThreshold_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have h0 : 0 ≤ (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε := by
    have : 0 ≤ (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  exact csInf_le (bddBelow_vcAdmissibleSet _)
    ⟨h0, isVCAdmissible_top_fin_of_lt hs (lt_add_of_pos_right _ hε)⟩

end CliqueVCReduction

/-! ### 4. Haussler–Turán Independent-Part Lemma and Bounded Blow-Up Quotients -/

section BlowupAndTuran

private lemma exists_haussler_graph_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {δ : ℝ}
    (hvc : G.vcDim ≤ d) (hδ : 0 < δ) (hδV : δ ≤ 4 * Real.exp 1) :
    ∃ (m : ℕ) (part : V → Fin m),
      (m : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (4 * Real.exp 1 / δ) ^ d) ∧
      ∀ u v, part u = part v →
        (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) ≤ δ * Fintype.card V := by
  cases isEmpty_or_nonempty V
  · refine ⟨1, isEmptyElim, ?_, fun u ↦ isEmptyElim u⟩
    simpa only [Nat.cast_one] using
      le_max_left (1 : ℝ) (Real.exp 1 * (d + 1) * (4 * Real.exp 1 / δ) ^ d)
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    let s : ℝ := δ * Fintype.card V / 2
    have hs_pos : 0 < s := by positivity
    have hsV : s ≤ 2 * Real.exp 1 * Fintype.card V := by
      dsimp only [s]; nlinarith
    have hsub : ∀ v : V, G.neighborFinset v ⊆ (Finset.univ : Finset V) :=
      fun _ ↦ Finset.subset_univ _
    have hvc_img : (Finset.univ.image fun v ↦ G.neighborFinset v).vcDim ≤ d := by
      rwa [← G.neighborFamily_def, ← G.vcDim_eq_neighborFamily_vcDim]
    have hsV' : s ≤ 2 * Real.exp 1 * #(Finset.univ : Finset V) := by
      simpa only [Finset.card_univ] using hsV
    obtain ⟨m, part, hm, hdiam⟩ :=
      Finset.exists_partition_card_symmDiff_le_of_vcDim_le hsub hvc_img hs_pos hsV'
    have hratio : 2 * Real.exp 1 * #(Finset.univ : Finset V) / s = 4 * Real.exp 1 / δ := by
      rw [Finset.card_univ]; dsimp only [s]; field_simp; ring
    have hm_max : (m : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (4 * Real.exp 1 / δ) ^ d) := by
      rw [hratio] at hm
      exact hm.trans (le_max_right _ _)
    refine ⟨m, part, hm_max, fun u v hp ↦ ?_⟩
    have h := hdiam u v hp; dsimp only [s] at h; linarith

private lemma not_adj_symmDiff_four_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs4 : 4 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (hdeg : (((s : ℝ) - 3) / ((s : ℝ) - 2) + ε) * Fintype.card V ≤ G.minDegree)
    {W : Finset V} (hW_cf : (G.induce (W : Set V)).CliqueFree (s - 2))
    (hW_card_ge : (((s : ℝ) - 3) / ((s : ℝ) - 2)) * Fintype.card V ≤ (#W : ℝ))
    (hn_pos : (0 : ℝ) < Fintype.card V) : False := by
  classical
  let H : SimpleGraph W := G.induce (W : Set V)
  have hturan_bound : 2 * (s - 3) * #H.edgeFinset ≤ (s - 4) * (#W) ^ 2 := by
    have hturan_edge : #H.edgeFinset ≤ turanNumber (Fintype.card W) (s - 3) :=
      (show H.CliqueFree ((s - 3) + 1) from by
        rw [show (s - 3) + 1 = s - 2 by omega]; exact hW_cf).card_edgeFinset_le
    calc
      2 * (s - 3) * #H.edgeFinset ≤ 2 * (s - 3) * turanNumber (Fintype.card W) (s - 3) :=
        Nat.mul_le_mul_left _ hturan_edge
      _ ≤ ((s - 3) - 1) * (Fintype.card W) ^ 2 := mul_turanNumber_le
      _ = (s - 4) * (#W) ^ 2 := by
        rw [show (s - 3) - 1 = s - 4 by omega, Fintype.card_coe]
  have hdeg_H : ∀ y : W, G.minDegree + #W ≤ Fintype.card V + H.degree y := fun y ↦ by
    have hsub_compl : G.neighborFinset y.1 \ W ⊆ Finset.univ \ W :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    have hsdiff_le : #(G.neighborFinset y.1 \ W) ≤ Fintype.card V - #W := by
      calc
        #(G.neighborFinset y.1 \ W) ≤ #(Finset.univ \ W) := Finset.card_le_card hsub_compl
        _ = Fintype.card V - #W := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
    have hinter_card : #(G.neighborFinset y.1 ∩ W) = H.degree y := by
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_inter.mp hz).2⟩) ?_ ?_ ?_
      · intro z hz
        rw [H.mem_neighborFinset]
        exact (G.mem_neighborFinset y.1 z).mp (Finset.mem_inter.mp hz).1
      · intro z₁ _ z₂ _ heq; exact congrArg Subtype.val heq
      · rintro ⟨z, hzW⟩ hz
        refine ⟨z, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y.1 z).mpr ?_, hzW⟩, rfl⟩
        exact (H.mem_neighborFinset y ⟨z, hzW⟩).mp hz
    have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset y.1) W
    have hmin_y : G.minDegree ≤ #(G.neighborFinset y.1) := by
      rw [G.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree y.1
    have hW_le : #W ≤ Fintype.card V := Finset.card_le_univ W
    omega
  have hsum_deg_nat :
      #W * (G.minDegree + #W) ≤ #W * Fintype.card V + 2 * #H.edgeFinset := by
    have hsum1 : ∑ y : W, (G.minDegree + #W) ≤ ∑ y : W, (Fintype.card V + H.degree y) :=
      Finset.sum_le_sum fun y _ ↦ hdeg_H y
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, H.sum_degrees_eq_twice_card_edges] at hsum1
    exact hsum1
  have hsR : (4 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs4
  have hW_pos : (0 : ℝ) < (#W : ℝ) := by
    have hpos_coeff : (0 : ℝ) < ((s : ℝ) - 3) / ((s : ℝ) - 2) :=
      div_pos (by linarith) (by linarith)
    exact lt_of_lt_of_le (mul_pos hpos_coeff hn_pos) hW_card_ge
  have hsum_real :
      (#W : ℝ) * ((G.minDegree : ℝ) + (#W : ℝ)) ≤
        (#W : ℝ) * (Fintype.card V : ℝ) + 2 * (#H.edgeFinset : ℝ) := by
    exact_mod_cast hsum_deg_nat
  have hturan_real :
      ((s : ℝ) - 3) * (2 * (#H.edgeFinset : ℝ)) ≤ ((s : ℝ) - 4) * (#W : ℝ) ^ 2 := by
    have hcast3 : ((s - 3 : ℕ) : ℝ) = (s : ℝ) - 3 := Nat.cast_sub (by omega)
    have hcast4 : ((s - 4 : ℕ) : ℝ) = (s : ℝ) - 4 := Nat.cast_sub (by omega)
    have hr : (2 : ℝ) * ((s - 3 : ℕ) : ℝ) * (#H.edgeFinset : ℝ) ≤
        ((s - 4 : ℕ) : ℝ) * (#W : ℝ) ^ 2 := by exact_mod_cast hturan_bound
    rw [hcast3, hcast4] at hr; linarith
  have hs3_pos : (0 : ℝ) < (s : ℝ) - 3 := by linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  have hcomb1 := mul_le_mul_of_nonneg_left hsum_real hs3_pos.le
  have hcomb2 : ((s : ℝ) - 3) * ((#W : ℝ) * ((G.minDegree : ℝ) + (#W : ℝ))) ≤
      ((s : ℝ) - 3) * ((#W : ℝ) * (Fintype.card V : ℝ)) + ((s : ℝ) - 4) * (#W : ℝ) ^ 2 := by
    linarith
  have hdivW : ((s : ℝ) - 3) * ((G.minDegree : ℝ) + (#W : ℝ)) ≤
      ((s : ℝ) - 3) * (Fintype.card V : ℝ) + ((s : ℝ) - 4) * (#W : ℝ) := by
    have h1 : (((s : ℝ) - 3) * ((G.minDegree : ℝ) + (#W : ℝ))) * (#W : ℝ) ≤
        (((s : ℝ) - 3) * (Fintype.card V : ℝ) + ((s : ℝ) - 4) * (#W : ℝ)) * (#W : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right h1 hW_pos
  have hW_cancelled : ((s : ℝ) - 3) * (G.minDegree : ℝ) + (#W : ℝ) ≤
      ((s : ℝ) - 3) * (Fintype.card V : ℝ) := by linarith
  have hmin_strict : (((s : ℝ) - 3) / ((s : ℝ) - 2)) * Fintype.card V < (G.minDegree : ℝ) := by
    have : 0 < ε * Fintype.card V := mul_pos hε hn_pos
    linarith
  have hmul_min := mul_lt_mul_of_pos_left hmin_strict hs3_pos
  have hsum_strict : ((s : ℝ) - 3) * (Fintype.card V : ℝ) <
      ((s : ℝ) - 3) * (G.minDegree : ℝ) + (#W : ℝ) := by
    have hid : ((s : ℝ) - 3) * ((((s : ℝ) - 3) / ((s : ℝ) - 2)) * Fintype.card V) +
        (((s : ℝ) - 3) / ((s : ℝ) - 2)) * Fintype.card V =
        ((s : ℝ) - 3) * Fintype.card V := by
      field_simp [hs2_pos.ne']; ring
    linarith
  linarith

/-- **Haussler–Turán independent-fiber lemma**: if `3 ≤ s`, `G` is a finite `K_s`-free graph on `V`
with `((s - 3) / (s - 2) + ε) * Fintype.card V ≤ G.minDegree` (`ε > 0`), and `u, v : V` satisfy
`#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) ≤ ε * Fintype.card V`, then `¬ G.Adj u v`. -/
theorem not_adj_of_card_symmDiff_neighborFinset_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (hfree : (⊤ : SimpleGraph (Fin s)).Free G)
    (hdeg : (((s : ℝ) - 3) / ((s : ℝ) - 2) + ε) * Fintype.card V ≤ G.minDegree)
    {u v : V}
    (hsd : (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) ≤ ε * Fintype.card V) :
    ¬ G.Adj u v := by
  intro hadj
  have hcf : G.CliqueFree s := cliqueFree_iff_free_top_fin.mpr hfree
  let W : Finset V := G.neighborFinset u ∩ G.neighborFinset v
  have hsub_u : G.neighborFinset u \ W ⊆ symmDiff (G.neighborFinset u) (G.neighborFinset v) := by
    intro x hx
    obtain ⟨hxu, hxW⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_symmDiff.mpr
      (Or.inl ⟨hxu, fun hxv ↦ hxW (Finset.mem_inter.mpr ⟨hxu, hxv⟩)⟩)
  have hW_card_nat :
      #(G.neighborFinset u) ≤ #W + #(symmDiff (G.neighborFinset u) (G.neighborFinset v)) := by
    have h1 := Finset.card_inter_add_card_sdiff (G.neighborFinset u) W
    have hinter_eq : G.neighborFinset u ∩ W = W :=
      Finset.inter_eq_right.mpr Finset.inter_subset_left
    rw [hinter_eq] at h1
    have h2 := Finset.card_le_card hsub_u
    omega
  have hdu_ge :
      (((s : ℝ) - 3) / ((s : ℝ) - 2) + ε) * Fintype.card V ≤ (#(G.neighborFinset u) : ℝ) := by
    rw [G.card_neighborFinset_eq_degree]
    exact hdeg.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
  have hW_card_ge : (((s : ℝ) - 3) / ((s : ℝ) - 2)) * Fintype.card V ≤ (#W : ℝ) := by
    have hnat_r : (#(G.neighborFinset u) : ℝ) ≤
        (#W : ℝ) + (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) := by
      exact_mod_cast hW_card_nat
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (@Fintype.card_pos V _ ⟨u⟩)
  let H : SimpleGraph W := G.induce (W : Set V)
  have hW_cf : H.CliqueFree (s - 2) := by
    intro T hTcl
    have hTclG : G.IsNClique (s - 2) (T.map (Function.Embedding.subtype _)) := by
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hTcl.2]⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact hTcl.1 hx' hy' (Subtype.coe_ne_coe.mp hxy)
    have h1 : G.IsNClique (s - 1) (insert v (T.map (Function.Embedding.subtype _))) := by
      simpa [show s - 2 + 1 = s - 1 by omega] using hTclG.insert fun x hx ↦ by
        obtain ⟨⟨y, hyW⟩, _, rfl⟩ := Finset.mem_map.mp hx
        exact (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hyW).2
    have h2 : G.IsNClique s
        (insert u (insert v (T.map (Function.Embedding.subtype _)))) := by
      simpa [show s - 1 + 1 = s by omega] using h1.insert fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hadj
        · obtain ⟨⟨y, hyW⟩, _, rfl⟩ := Finset.mem_map.mp hxT
          exact (G.mem_neighborFinset u y).mp (Finset.mem_inter.mp hyW).1
    exact hcf _ h2
  rcases eq_or_lt_of_le hs with rfl | hs4
  · rw [show 3 - 2 = 1 by decide, cliqueFree_one] at hW_cf
    have hW0 : #W = 0 := by
      have := (@Fintype.card_eq_zero_iff W _).mpr hW_cf
      rwa [Fintype.card_coe] at this
    have hdv_ge :
        (((3 : ℝ) - 3) / ((3 : ℝ) - 2) + ε) * Fintype.card V ≤ (#(G.neighborFinset v) : ℝ) := by
      have hdeg_v : (G.minDegree : ℝ) ≤ (#(G.neighborFinset v) : ℝ) := by
        rw [G.card_neighborFinset_eq_degree]; exact Nat.cast_le.mpr (G.minDegree_le_degree v)
      exact hdeg.trans hdeg_v
    have hdisj_uv : Disjoint (G.neighborFinset u) (G.neighborFinset v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hW0)
    have hunion_sub :
        G.neighborFinset u ∪ G.neighborFinset v ⊆
          symmDiff (G.neighborFinset u) (G.neighborFinset v) := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hxu | hxv
      · exact Finset.mem_symmDiff.mpr (Or.inl ⟨hxu, Finset.disjoint_left.mp hdisj_uv hxu⟩)
      · exact Finset.mem_symmDiff.mpr (Or.inr ⟨hxv, Finset.disjoint_right.mp hdisj_uv hxv⟩)
    have hcard_sd_ge :
        (#(G.neighborFinset u) : ℝ) + (#(G.neighborFinset v) : ℝ) ≤
          (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) := by
      have hnat := (Finset.card_union_of_disjoint hdisj_uv).symm.trans_le
        (Finset.card_le_card hunion_sub)
      exact_mod_cast hnat
    have hdu_ge' : ε * Fintype.card V ≤ (#(G.neighborFinset u) : ℝ) := by simpa using hdu_ge
    have hdv_ge' : ε * Fintype.card V ≤ (#(G.neighborFinset v) : ℝ) := by simpa using hdv_ge
    have hpos_εn : 0 < ε * Fintype.card V := mul_pos hε hn_pos
    linarith
  · exact not_adj_symmDiff_four_le hs4 hε hdeg hW_cf hW_card_ge hn_pos

/-- Explicit upper bound on the number of parts in the `K_s`-free blow-up quotient of any finite
maximal `K_s`-free graph with minimum degree at least `((2s - 5) / (2s - 3) + ε) * n`. -/
noncomputable def cliqueBlowupBound (s : ℕ) (ε : ℝ) : ℕ :=
  let d := cliqueVCDimBound s ε
  let δ := min 1 ((2 * (s : ℝ) - 3) * ε / (2 * (s : ℝ)))
  Nat.floor (max 1 (Real.exp 1 * (d + 1) * (4 * Real.exp 1 / δ) ^ d))

/-- Definitional unfolding of `SimpleGraph.cliqueBlowupBound`. -/
theorem cliqueBlowupBound_def (s : ℕ) (ε : ℝ) :
    cliqueBlowupBound s ε =
      let d := cliqueVCDimBound s ε
      let δ := min 1 ((2 * (s : ℝ) - 3) * ε / (2 * (s : ℝ)))
      Nat.floor (max 1 (Real.exp 1 * (d + 1) * (4 * Real.exp 1 / δ) ^ d)) :=
  rfl

private lemma adj_of_symmDiff_neighborFinset_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 3 ≤ s) {ε : ℝ}
    (hmax : (⊤ : SimpleGraph (Fin s)).IsMaximalFree G)
    (hdeg : ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε) * Fintype.card V ≤ G.minDegree)
    {δ : ℝ} (hδ_lt : δ * Fintype.card V < (2 * (s : ℝ) - 3) * ε * Fintype.card V)
    {u u' w : V}
    (hsdu : (#(symmDiff (G.neighborFinset u) (G.neighborFinset u')) : ℝ) ≤ δ * Fintype.card V)
    (hne_uw : u ≠ w) (hadj' : G.Adj u' w) : G.Adj u w := by
  classical
  by_contra hnadj
  obtain ⟨K₀, hK₀sub, hK₀cl⟩ := exists_common_clique_of_isMaximalFree hs hmax hne_uw hnadj
  obtain ⟨z₀, hz₀K, _, hz₀adj, _⟩ := exists_tuple_of_isNClique hK₀cl
  have hu₀ : ∀ j : Fin (s - 2), G.Adj u (z₀ j) := fun j ↦
    (G.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hK₀sub (hz₀K j))).1
  have hw₀ : ∀ j : Fin (s - 2), G.Adj w (z₀ j) := fun j ↦
    (G.mem_neighborFinset w _).mp (Finset.mem_inter.mp (hK₀sub (hz₀K j))).2
  have hcoord : ∀ (t : ℕ) (ht : t ≤ s - 2),
      ∃ z : Fin (s - 2) → V,
        (∀ j, G.Adj u (z j)) ∧ (∀ j, G.Adj w (z j)) ∧
        Pairwise (fun j l ↦ G.Adj (z j) (z l)) ∧
        (∀ j : Fin (s - 2), j.val < t → G.Adj u' (z j)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨z₀, hu₀, hw₀, hz₀adj, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ t ih =>
      intro ht
      obtain ⟨z, huz, hwz, hzz, hu'z⟩ := ih (by omega)
      let i_t : Fin (s - 2) := ⟨t, ht⟩
      have hrep_ge := card_cliqueReplacementSet_ge hs hmax.1 hdeg huz hwz hzz i_t
      have hcard_lt :
          #(symmDiff (G.neighborFinset u) (G.neighborFinset u')) <
            #(G.cliqueReplacementSet u w z i_t) := by
        exact_mod_cast (hsdu.trans_lt (hδ_lt.trans_le hrep_ge))
      have hdiff_pos :
          0 < #(G.cliqueReplacementSet u w z i_t \
            symmDiff (G.neighborFinset u) (G.neighborFinset u')) := by
        have h1 := Finset.card_sdiff_add_card_inter (G.cliqueReplacementSet u w z i_t)
          (symmDiff (G.neighborFinset u) (G.neighborFinset u'))
        have h2 : #(G.cliqueReplacementSet u w z i_t ∩
            symmDiff (G.neighborFinset u) (G.neighborFinset u')) ≤
            #(symmDiff (G.neighborFinset u) (G.neighborFinset u')) :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hy_rep, hy_nsd⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hyu, hyw, _, hyz⟩ := mem_cliqueReplacementSet.mp hy_rep
      have hyu' : G.Adj u' y := by
        by_contra hnu'
        exact hy_nsd (Finset.mem_symmDiff.mpr
          (Or.inl ⟨(G.mem_neighborFinset u y).mpr hyu,
            fun hmem ↦ hnu' ((G.mem_neighborFinset u' y).mp hmem)⟩))
      let z' : Fin (s - 2) → V := fun j ↦ if j = i_t then y else z j
      refine ⟨z', fun j ↦ ?_, fun j ↦ ?_, fun j l hjl ↦ ?_, fun j hj ↦ ?_⟩
      · dsimp only [z']; split_ifs; exacts [hyu, huz j]
      · dsimp only [z']; split_ifs; exacts [hyw, hwz j]
      · dsimp only [z']
        split_ifs with hj hl hl'
        · exact (hjl (hj.trans hl.symm)).elim
        · exact hyz l hl
        · exact (hyz j hj).symm
        · exact hzz hjl
      · dsimp only [z']
        split_ifs with hji
        · exact hyu'
        · have hjlt : j.val < t := by
            have hne_val : j.val ≠ t := Fin.val_ne_of_ne hji
            omega
          exact hu'z j hjlt
  obtain ⟨z_fin, _, hwz_fin, hzz_fin, hu'z_fin⟩ := hcoord (s - 2) le_rfl
  exact not_adj_common_of_clique_free hs hmax.1 (fun j ↦ hu'z_fin j j.isLt) hzz_fin hadj' hwz_fin

/-- **Bounded blow-up quotient theorem for maximal `K_s`-free graphs (`3 ≤ s`)**: for every `ε > 0`,
every finite maximal `K_s`-free graph `G` on `V` with
`((2 * s - 5) / (2 * s - 3) + ε) * Fintype.card V ≤ G.minDegree` is a blow-up of some `K_s`-free
graph `F : SimpleGraph (Fin m)` with `m ≤ cliqueBlowupBound s ε`. -/
theorem exists_isBlowup_top_fin_of_isMaximalFree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (hmax : (⊤ : SimpleGraph (Fin s)).IsMaximalFree G)
    (hdeg : ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε) * Fintype.card V ≤ G.minDegree) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
      m ≤ cliqueBlowupBound s ε ∧ (⊤ : SimpleGraph (Fin s)).Free F ∧
        PaperLib.SimpleGraph.IsBlowup G F := by
  classical
  cases isEmpty_or_nonempty V
  · refine ⟨0, ⊥, Nat.zero_le _, fun ⟨φ⟩ ↦ Fin.elim0 (φ ⟨0, by omega⟩),
      PaperLib.SimpleGraph.isBlowup_iff.mpr
        ⟨isEmptyElim, PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun u ↦ isEmptyElim u⟩⟩
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
    have h2s3_pos : (0 : ℝ) < 2 * (s : ℝ) - 3 := by linarith
    have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
    let d : ℕ := cliqueVCDimBound s ε
    have hvc : G.vcDim ≤ d := vcDim_le_cliqueVCDimBound_of_isMaximalFree hs hε hmax hdeg
    let δ : ℝ := min 1 ((2 * (s : ℝ) - 3) * ε / (2 * (s : ℝ)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_exp : δ ≤ 4 * Real.exp 1 := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hle1 : δ ≤ 1 := min_le_left _ _
      linarith
    obtain ⟨m, part, hm_real, hdiam⟩ :=
      exists_haussler_graph_partition G hvc hδ_pos hδ_exp
    have hm_bound : m ≤ cliqueBlowupBound s ε := by
      rw [cliqueBlowupBound_def]
      exact Nat.le_floor hm_real
    have hfrac_ge : ((s : ℝ) - 3) / ((s : ℝ) - 2) ≤ (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) := by
      rw [div_le_div_iff₀ hs2_pos h2s3_pos]; nlinarith
    have hδ_le_ε : δ ≤ ε := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hsame_not_adj : ∀ u v : V, part u = part v → ¬ G.Adj u v := fun u v hp ↦ by
      have hdeg_low : (((s : ℝ) - 3) / ((s : ℝ) - 2) + ε) * Fintype.card V ≤ G.minDegree := by
        have : ((s : ℝ) - 3) / ((s : ℝ) - 2) + ε ≤
            (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε := by linarith
        exact (mul_le_mul_of_nonneg_right this hn_pos.le).trans hdeg
      have hsd_ε :
          (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) ≤ ε * Fintype.card V :=
        (hdiam u v hp).trans (mul_le_mul_of_nonneg_right hδ_le_ε hn_pos.le)
      exact not_adj_of_card_symmDiff_neighborFinset_le hs hε hmax.1 hdeg_low hsd_ε
    have hδ_lt : δ * Fintype.card V < (2 * (s : ℝ) - 3) * ε * Fintype.card V := by
      have hδ_le_frac : δ ≤ (2 * (s : ℝ) - 3) * ε / (2 * (s : ℝ)) := min_le_right _ _
      have hdiv_lt : (2 * (s : ℝ) - 3) * ε / (2 * (s : ℝ)) < (2 * (s : ℝ) - 3) * ε :=
        div_lt_self (by positivity) (by linarith)
      exact mul_lt_mul_of_pos_right (hδ_le_frac.trans_lt hdiv_lt) hn_pos
    have hstep_adj : ∀ {u u' w : V}, part u = part u' → G.Adj u' w → G.Adj u w :=
      fun hu hadj' ↦ adj_of_symmDiff_neighborFinset_le hs hmax hdeg hδ_lt (hdiam _ _ hu)
        (fun heq ↦ hsame_not_adj _ _ (hu.symm.trans (heq ▸ rfl)) hadj') hadj'
    have hhomog : ∀ {u w u' w' : V},
        part u = part u' → part w = part w' → G.Adj u' w' → G.Adj u w := fun hu hw hadj' ↦
      (hstep_adj hw (hstep_adj hu hadj').symm).symm
    let F : SimpleGraph (Fin m) :=
      { Adj := fun i j ↦ ∃ u w : V, part u = i ∧ part w = j ∧ G.Adj u w
        symm := ⟨fun _ _ ⟨u, w, hu, hw, hadj⟩ ↦ ⟨w, u, hw, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨u, w, hu, hw, hadj⟩ ↦ hsame_not_adj u w (hu.trans hw.symm) hadj⟩ }
    have hblowup : PaperLib.SimpleGraph.IsBlowupOf G F part :=
      PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun u w ↦
        ⟨fun hadj ↦ ⟨u, w, rfl, rfl, hadj⟩,
         fun ⟨u', w', hu', hw', hadj'⟩ ↦ hhomog hu'.symm hw'.symm hadj'⟩
    have hpart_surj_on_adj : ∀ i : Fin m, (∃ j : Fin m, F.Adj i j) → ∃ u : V, part u = i := by
      rintro i ⟨_, u, _, rfl, _, _⟩; exact ⟨u, rfl⟩
    have hF_free : (⊤ : SimpleGraph (Fin s)).Free F := by
      rintro ⟨φ⟩
      have hhas_v : ∀ a : Fin s, ∃ u : V, part u = φ a := fun a ↦ by
        let i₀ : Fin s := ⟨0, by omega⟩
        let i₁ : Fin s := ⟨1, by omega⟩
        let b : Fin s := if a = i₀ then i₁ else i₀
        have hab : a ≠ b := by
          dsimp [b]; split_ifs with ha0
          · subst ha0; exact fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
          · exact ha0
        exact hpart_surj_on_adj (φ a) ⟨φ b, φ.toHom.map_rel hab⟩
      let pick : Fin s → V := fun a ↦ Classical.choose (hhas_v a)
      have hpick : ∀ a : Fin s, part (pick a) = φ a := fun a ↦ Classical.choose_spec (hhas_v a)
      have hadj_pick : Pairwise fun a b : Fin s ↦ G.Adj (pick a) (pick b) := fun a b hab ↦
        (hblowup.adj_iff (pick a) (pick b)).mpr
          (by rw [hpick a, hpick b]; exact φ.toHom.map_rel hab)
      have hinj_pick : Function.Injective pick := fun a b heq ↦ by
        by_contra hab; exact (hadj_pick hab).ne heq
      exact hmax.1 ⟨⟨⟨pick, fun {a b} hab ↦ hadj_pick hab⟩, hinj_pick⟩⟩
    exact ⟨m, F, hm_bound, hF_free, PaperLib.SimpleGraph.isBlowup_iff.mpr ⟨part, hblowup⟩⟩

private lemma exists_padded_blowup_top_fin {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 2 ≤ s)
    {m M : ℕ} {F : SimpleGraph (Fin m)} (hm : m ≤ M)
    (hF : (⊤ : SimpleGraph (Fin s)).Free F) (hbl : PaperLib.SimpleGraph.IsBlowup G F) :
    ∃ F' : SimpleGraph (Fin M),
      (⊤ : SimpleGraph (Fin s)).Free F' ∧ PaperLib.SimpleGraph.IsBlowup G F' := by
  let F' : SimpleGraph (Fin M) :=
    { Adj := fun x y ↦ ∃ hx : x.1 < m, ∃ hy : y.1 < m, F.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hx, _, hadj⟩ ↦ F.loopless.irrefl ⟨_, hx⟩ hadj⟩ }
  refine ⟨F', ?_, ?_⟩
  · rintro ⟨φ⟩
    have hlt : ∀ a : Fin s, (φ a).1 < m := fun a ↦ by
      let i₀ : Fin s := ⟨0, by omega⟩
      let i₁ : Fin s := ⟨1, by omega⟩
      let b : Fin s := if a = i₀ then i₁ else i₀
      have hab : a ≠ b := by
        dsimp [b]; split_ifs with ha0
        · subst ha0; exact fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
        · exact ha0
      exact (φ.toHom.map_rel hab).1
    let ψFun : Fin s → Fin m := fun a ↦ ⟨(φ a).1, hlt a⟩
    have hψ_inj : Function.Injective ψFun := fun a b hab ↦ by
      have hv : (φ a).val = (φ b).val := congrArg (Fin.val : Fin m → ℕ) hab
      exact φ.injective (Fin.ext hv)
    refine hF ⟨⟨⟨ψFun, fun {x y} hxy ↦ ?_⟩, hψ_inj⟩⟩
    obtain ⟨_, _, hFxy⟩ := φ.toHom.map_rel hxy
    exact hFxy
  · obtain ⟨f, hf⟩ := PaperLib.SimpleGraph.isBlowup_iff.mp hbl
    refine PaperLib.SimpleGraph.isBlowup_iff.mpr
      ⟨fun v ↦ Fin.castLE hm (f v), PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun u v ↦
        (hf.adj_iff u v).trans ?_⟩
    exact ⟨fun h ↦ ⟨(f u).2, (f v).2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- **Unconditional blowup-admissibility of `K_s` (`3 ≤ s`) above `(2s - 5) / (2s - 3)`**: every
density `α > (2 * s - 5) / (2 * s - 3)` is blowup-admissible for `⊤ : SimpleGraph (Fin s)`. -/
theorem isBlowupAdmissible_top_fin_of_lt {s : ℕ} (hs : 3 ≤ s) {α : ℝ}
    (hα : (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) < α) :
    (⊤ : SimpleGraph (Fin s)).IsBlowupAdmissible α := by
  classical
  let ε : ℝ := α - (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3)
  have hε : 0 < ε := sub_pos.mpr hα
  let M : ℕ := cliqueBlowupBound s ε
  let Idx := {H : SimpleGraph (Fin M) // (⊤ : SimpleGraph (Fin s)).Free H}
  let U := Idx × Fin M
  let UGraph : SimpleGraph U :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ p.1.1.Adj p.2 q.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2.symm⟩⟩
      loopless := ⟨fun p ⟨_, h2⟩ ↦ p.1.1.loopless.irrefl p.2 h2⟩ }
  have hUGraph_free : (⊤ : SimpleGraph (Fin s)).Free UGraph := by
    rintro ⟨φ⟩
    let i₀ : Fin s := ⟨0, by omega⟩
    let H₀ : Idx := (φ i₀).1
    have hcomp : ∀ a : Fin s, (φ a).1 = H₀ := fun a ↦ by
      by_cases ha : a = i₀
      · subst ha; rfl
      · exact (φ.toHom.map_rel ha).1
    let ψ : Fin s → Fin M := fun a ↦ (φ a).2
    have hψ_inj : Function.Injective ψ := fun a b hab ↦
      φ.injective (Prod.ext ((hcomp a).trans (hcomp b).symm) hab)
    refine H₀.2 ⟨⟨⟨ψ, fun {x y} hxy ↦ ?_⟩, hψ_inj⟩⟩
    have hadjU : UGraph.Adj (φ x) (φ y) := φ.toHom.map_rel hxy
    simpa only [ψ, hcomp x] using hadjU.2
  let mTot : ℕ := Fintype.card U
  let eqv : U ≃ Fin mTot := Fintype.equivFin U
  let F_univ : SimpleGraph (Fin mTot) := UGraph.map eqv.toEmbedding
  let iso : UGraph ≃g F_univ := Iso.map eqv UGraph
  rw [isBlowupAdmissible_iff]
  refine ⟨mTot, F_univ, (free_congr .refl iso).mp hUGraph_free,
    fun n G _ hmax hdeg ↦ ?_⟩
  have hdeg' : ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε) * Fintype.card (Fin n) ≤
      (G.minDegree : ℝ) := by
    simpa only [Fintype.card_fin, ε] using (by linarith :
      ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + (α - (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3))) *
        (n : ℝ) ≤ (G.minDegree : ℝ))
  obtain ⟨m, F₀, hmM, hF₀_free, hbl₀⟩ :=
    exists_isBlowup_top_fin_of_isMaximalFree hs hε hmax hdeg'
  obtain ⟨F', hF'_free, hbl'⟩ := exists_padded_blowup_top_fin (by omega) hmM hF₀_free hbl₀
  obtain ⟨f', hf'⟩ := PaperLib.SimpleGraph.isBlowup_iff.mp hbl'
  let idx : Idx := ⟨F', hF'_free⟩
  have hblU : PaperLib.SimpleGraph.IsBlowup G UGraph :=
    PaperLib.SimpleGraph.isBlowup_iff.mpr
      ⟨fun v ↦ (idx, f' v), PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun u v ↦
        (hf'.adj_iff u v).trans ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩
  exact (PaperLib.SimpleGraph.IsBlowup.congr .refl iso).mp hblU

/-- **Unconditional blow-up threshold upper bound for `K_s` (`3 ≤ s`)**:
`(⊤ : SimpleGraph (Fin s)).blowupThreshold ≤ (2 * s - 5) / (2 * s - 3)`. -/
theorem blowupThreshold_top_fin_le {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).blowupThreshold ≤ (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) := by
  rw [blowupThreshold_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have h0 : 0 ≤ (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) + ε := by
    have : 0 ≤ (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  exact csInf_le (bddBelow_blowupAdmissibleSet _)
    ⟨h0, isBlowupAdmissible_top_fin_of_lt hs (lt_add_of_pos_right _ hε)⟩

/-- **Unconditional VC-chromatic admissibility of `K_s` (`3 ≤ s`) above `(s - 3) / (s - 2)`**:
every density `α > (s - 3) / (s - 2)` is VC-chromatically admissible for
`⊤ : SimpleGraph (Fin s)`. -/
theorem isVCChromaticAdmissible_top_fin_of_lt {s : ℕ} (hs : 3 ≤ s) {α : ℝ}
    (hα : ((s : ℝ) - 3) / ((s : ℝ) - 2) < α) :
    (⊤ : SimpleGraph (Fin s)).IsVCChromaticAdmissible α := by
  let ε : ℝ := α - ((s : ℝ) - 3) / ((s : ℝ) - 2)
  have hε : 0 < ε := sub_pos.mpr hα
  let δ : ℝ := min ε (4 * Real.exp 1)
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_4e : δ ≤ 4 * Real.exp 1 := min_le_right _ _
  rw [isVCChromaticAdmissible_iff]
  intro d
  let C : ℕ := ⌊max (1 : ℝ) (Real.exp 1 * (d + 1) * (4 * Real.exp 1 / δ) ^ d)⌋₊
  refine ⟨C, fun n G _ hfree hvc hdeg ↦ ?_⟩
  obtain ⟨m, part, hm, hdiam⟩ := exists_haussler_graph_partition G hvc hδ hδ_le_4e
  have hm_le_C : m ≤ C := Nat.le_floor hm
  have hdeg' : (((s : ℝ) - 3) / ((s : ℝ) - 2) + ε) * Fintype.card (Fin n) ≤ (G.minDegree : ℝ) := by
    simpa only [Fintype.card_fin, ε] using (by linarith :
      (((s : ℝ) - 3) / ((s : ℝ) - 2) + (α - ((s : ℝ) - 3) / ((s : ℝ) - 2))) * (n : ℝ) ≤
        (G.minDegree : ℝ))
  have hcol_m : G.Colorable m := by
    refine ⟨Coloring.mk part fun {u v} huv hpart ↦ ?_⟩
    have hsd : (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) ≤
        ε * Fintype.card (Fin n) :=
      (hdiam u v hpart).trans (mul_le_mul_of_nonneg_right hδ_le_ε (Nat.cast_nonneg _))
    exact not_adj_of_card_symmDiff_neighborFinset_le hs hε hfree hdeg' hsd huv
  exact hcol_m.mono hm_le_C

/-- **Unconditional VC-bounded chromatic-threshold upper bound for `K_s` (`3 ≤ s`)**:
`(⊤ : SimpleGraph (Fin s)).vcChromaticThreshold ≤ (s - 3) / (s - 2)`. -/
theorem vcChromaticThreshold_top_fin_le {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).vcChromaticThreshold ≤ ((s : ℝ) - 3) / ((s : ℝ) - 2) := by
  rw [vcChromaticThreshold_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have h0 : 0 ≤ ((s : ℝ) - 3) / ((s : ℝ) - 2) + ε := by
    have : 0 ≤ ((s : ℝ) - 3) / ((s : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
    linarith
  exact csInf_le (bddBelow_vcChromaticAdmissibleSet _)
    ⟨h0, isVCChromaticAdmissible_top_fin_of_lt hs (lt_add_of_pos_right _ hε)⟩

end BlowupAndTuran

end SimpleGraph
