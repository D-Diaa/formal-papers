/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.RomanDomination
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Roman Domination Numbers of Disjoint Unions, Stars, and Paths

Exact evaluations of the Roman domination number $\gamma_R(G)$
(`SimpleGraph.romanDominationNumber`) on disjoint graph unions, star graphs, and path graphs.
Declarations are placed in `SimpleGraph` (matching
`PaperLib.Combinatorics.Domination.RomanDomination`) to enable dot-notation on graphs:

1. **Disjoint-union additivity**: `SimpleGraph.romanDominationNumber_sum`,
   $\gamma_R(G \oplus H) = \gamma_R(G) + \gamma_R(H)$.
2. **Star graphs**: `SimpleGraph.romanDominationNumber_starGraph_of_nontrivial` and
   `SimpleGraph.romanDominationNumber_starGraph`, $\gamma_R(S_r) = 2$ for every center $r \in V$
   on a nontrivial finite vertex set ($|V| \ge 2$).
3. **Path graphs** (Cockayne, Dreyer, Hedetniemi, and Hedetniemi 2004, Theorem 1):
   `SimpleGraph.romanDominationNumber_pathGraph`,
   $\gamma_R(P_n) = \lfloor (2n + 2) / 3 \rfloor$, and
   `SimpleGraph.romanDominationNumber_pathGraph_ceil`,
   $\gamma_R(P_n) = \lceil 2n / 3 \rceil$, together with concrete evaluations on $P_3$, $P_4$,
   and $S_4$ (`SimpleGraph.romanDominationNumber_pathGraph_three`,
   `SimpleGraph.romanDominationNumber_pathGraph_four`,
   `SimpleGraph.romanDominationNumber_starGraph_fin_four`).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Disjoint-Union Additivity -/

section Sum

variable {V W : Type*}

private lemma isRomanDomination_sum_elim {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → ℕ} {g : W → ℕ} (hf : G.IsRomanDomination f) (hg : H.IsRomanDomination g) :
    (G ⊕g H).IsRomanDomination (Sum.elim f g) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rcases x with v | w
    · exact hf.le_two v
    · exact hg.le_two w
  · rcases x with v | w
    · obtain ⟨u, hu2, hadj⟩ := hf.exists_adj_eq_two hx
      exact ⟨.inl u, hu2, hadj⟩
    · obtain ⟨u, hu2, hadj⟩ := hg.exists_adj_eq_two hx
      exact ⟨.inr u, hu2, hadj⟩

private lemma isRomanDomination_comp_inl {G : SimpleGraph V} {H : SimpleGraph W}
    {h : V ⊕ W → ℕ} (hh : (G ⊕g H).IsRomanDomination h) :
    G.IsRomanDomination (fun v ↦ h (.inl v)) := by
  refine ⟨fun v ↦ hh.le_two (.inl v), fun v hv ↦ ?_⟩
  obtain ⟨u, hu2, hadj⟩ := hh.exists_adj_eq_two hv
  rcases u with u | u
  · exact ⟨u, hu2, hadj⟩
  · simp at hadj

private lemma isRomanDomination_comp_inr {G : SimpleGraph V} {H : SimpleGraph W}
    {h : V ⊕ W → ℕ} (hh : (G ⊕g H).IsRomanDomination h) :
    H.IsRomanDomination (fun w ↦ h (.inr w)) := by
  refine ⟨fun w ↦ hh.le_two (.inr w), fun w hw ↦ ?_⟩
  obtain ⟨u, hu2, hadj⟩ := hh.exists_adj_eq_two hw
  rcases u with u | u
  · simp at hadj
  · exact ⟨u, hu2, hadj⟩

/-- The Roman domination number is additive under disjoint graph union:
$\gamma_R(G \oplus H) = \gamma_R(G) + \gamma_R(H)$. -/
theorem romanDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).romanDominationNumber = G.romanDominationNumber + H.romanDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hwf⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
    obtain ⟨g, hg, hwg⟩ := H.exists_isRomanDomination_sum_eq_romanDominationNumber
    have hsum : (G ⊕g H).IsRomanDomination (Sum.elim f g) := isRomanDomination_sum_elim hf hg
    calc
      (G ⊕g H).romanDominationNumber ≤ ∑ x : V ⊕ W, Sum.elim f g x :=
        (G ⊕g H).romanDominationNumber_le_of_isRomanDomination hsum
      _ = G.romanDominationNumber + H.romanDominationNumber := by
        rw [Fintype.sum_sum_type]
        simp [hwf, hwg]
  · obtain ⟨h, hh, hwh⟩ := (G ⊕g H).exists_isRomanDomination_sum_eq_romanDominationNumber
    calc
      G.romanDominationNumber + H.romanDominationNumber ≤
          (∑ v : V, h (.inl v)) + (∑ w : W, h (.inr w)) :=
        Nat.add_le_add
          (G.romanDominationNumber_le_of_isRomanDomination (isRomanDomination_comp_inl hh))
          (H.romanDominationNumber_le_of_isRomanDomination (isRomanDomination_comp_inr hh))
      _ = (G ⊕g H).romanDominationNumber := by
        rw [← Fintype.sum_sum_type, hwh]

end Sum

/-! ### 2. Star Graphs and Path Graphs -/

section Families

variable {V : Type*}

/-- Every star graph on a nontrivial finite vertex type has Roman domination number `2`. -/
@[simp]
theorem romanDominationNumber_starGraph_of_nontrivial [Fintype V] [Nontrivial V] (r : V) :
    (starGraph r).romanDominationNumber = 2 := by
  classical
  refine le_antisymm ?_ (starGraph r).two_le_romanDominationNumber_of_nontrivial
  let f : V → ℕ := fun v ↦ if v = r then 2 else 0
  have hf : (starGraph r).IsRomanDomination f := by
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hvr : v = r <;> simp [f, hvr]
    · have hvr : v ≠ r := by
        intro h
        subst h
        simp [f] at hv
      exact ⟨r, by simp [f], starGraph_adj.mpr ⟨hvr, Or.inr rfl⟩⟩
  have hwt : ∑ v : V, f v = 2 := by
    simp [f]
  exact hwt ▸ (starGraph r).romanDominationNumber_le_of_isRomanDomination hf

/-- Every star graph on at least `2` vertices has Roman domination number `2`. -/
@[simp]
theorem romanDominationNumber_starGraph [Fintype V] (r : V) (hcard : 2 ≤ Fintype.card V) :
    (starGraph r).romanDominationNumber = 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact romanDominationNumber_starGraph_of_nontrivial r

private theorem sum_fin_add_one {m : ℕ} (g : Fin (m + 1) → ℕ) :
    ∑ i : Fin (m + 1), g i = g ⟨0, by omega⟩ + ∑ k : Fin m, g ⟨k.val + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  rfl

private theorem sum_fin_add_three {m : ℕ} (g : Fin (m + 3) → ℕ) :
    ∑ i : Fin (m + 3), g i =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ +
        ∑ k : Fin m, g ⟨k.val + 3, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  change g ⟨0, by omega⟩ + (g ⟨1, by omega⟩ + (g ⟨2, by omega⟩ +
      ∑ k : Fin m, g ⟨k.val + 3, by omega⟩)) = _
  omega

private def pathRomanWitness (n : ℕ) (i : Fin n) : ℕ :=
  if i.val % 3 = 1 then 2 else if i.val % 3 = 0 ∧ i.val + 1 = n then 1 else 0

private theorem isRomanDomination_pathRomanWitness (n : ℕ) :
    (pathGraph n).IsRomanDomination (pathRomanWitness n) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only [pathRomanWitness]
    split_ifs <;> omega
  · have hin : i.val < n := i.isLt
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hne : ¬(i.val % 3 = 0 ∧ i.val + 1 = n) := by
        intro hcond
        simp [pathRomanWitness, h0, hcond.2] at hi
      have hi1 : i.val + 1 < n := by omega
      refine ⟨⟨i.val + 1, hi1⟩, ?_, pathGraph_adj.mpr (Or.inl rfl)⟩
      simp [pathRomanWitness, show (i.val + 1) % 3 = 1 by omega]
    · simp [pathRomanWitness, h1] at hi
    · refine ⟨⟨i.val - 1, by omega⟩, ?_, pathGraph_adj.mpr (Or.inr ?_)⟩
      · simp [pathRomanWitness, show (i.val - 1) % 3 = 1 by omega]
      · simp only
        omega

private theorem sum_pathRomanWitness (n : ℕ) :
    ∑ i : Fin n, pathRomanWitness n i = (2 * n + 2) / 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · simp
    · simp [pathRomanWitness]
    · simp [Fin.sum_univ_two, pathRomanWitness]
    · rw [sum_fin_add_three]
      have h0 : pathRomanWitness (m + 3) ⟨0, by omega⟩ = 0 := by simp [pathRomanWitness]
      have h1 : pathRomanWitness (m + 3) ⟨1, by omega⟩ = 2 := by simp [pathRomanWitness]
      have h2 : pathRomanWitness (m + 3) ⟨2, by omega⟩ = 0 := by simp [pathRomanWitness]
      have htail :
          ∑ k : Fin m, pathRomanWitness (m + 3) ⟨k.val + 3, by omega⟩ =
            ∑ k : Fin m, pathRomanWitness m k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (k.val + 3) % 3 = k.val % 3 := by omega
        have hk' : k.val + 3 + 1 = m + 3 ↔ k.val + 1 = m := by omega
        simp only [pathRomanWitness, hk, hk']
      rw [h0, h1, h2, htail, ih m (by omega)]
      omega

private def PathTailRomanDom (n : ℕ) (f : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, f i ≤ 2) ∧
    ∀ i : Fin n, 1 ≤ i.val → f i = 0 → ∃ j : Fin n, f j = 2 ∧ (pathGraph n).Adj i j

private theorem pathTailRomanDom_shift_three {m : ℕ} {f : Fin (m + 3) → ℕ}
    (hf : PathTailRomanDom (m + 3) f) :
    PathTailRomanDom m (fun k : Fin m ↦ f ⟨k.val + 3, by omega⟩) := by
  refine ⟨fun k ↦ hf.1 ⟨k.val + 3, by omega⟩, fun k hk1 hk0 ↦ ?_⟩
  obtain ⟨j, hj2, hadj⟩ := hf.2 ⟨k.val + 3, by omega⟩ (by simp only; omega) hk0
  rw [pathGraph_adj] at hadj
  simp only at hadj
  have hj3 : 3 ≤ j.val := by omega
  refine ⟨⟨j.val - 3, by omega⟩, ?_, pathGraph_adj.mpr ?_⟩
  · convert hj2 using 2
    ext
    simp only
    omega
  · simp only
    omega

private theorem pathTailRomanDom_shift_one {m : ℕ} {g : Fin (m + 1) → ℕ}
    (hg : PathTailRomanDom (m + 1) g) :
    PathTailRomanDom m (fun r : Fin m ↦ g ⟨r.val + 1, by omega⟩) := by
  refine ⟨fun r ↦ hg.1 ⟨r.val + 1, by omega⟩, fun r hr1 hr0 ↦ ?_⟩
  obtain ⟨j, hj2, hadj⟩ := hg.2 ⟨r.val + 1, by omega⟩ (by simp only; omega) hr0
  rw [pathGraph_adj] at hadj
  simp only at hadj
  have hj1 : 1 ≤ j.val := by omega
  refine ⟨⟨j.val - 1, by omega⟩, ?_, pathGraph_adj.mpr ?_⟩
  · convert hj2 using 2
    ext
    simp only
    omega
  · simp only
    omega

private theorem two_mul_div_three_le_of_pathTailRomanDom (n : ℕ) :
    ∀ f : Fin n → ℕ, PathTailRomanDom n f → (2 * n) / 3 ≤ ∑ i : Fin n, f i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    rcases n with _ | _ | _ | m
    · simp
    · simp
    · rw [Fin.sum_univ_two]
      have h1 : (2 * 2) / 3 = 1 := by decide
      rw [h1]
      by_cases hf1 : f 1 = 0
      · obtain ⟨j, hj2, hadj⟩ := hf.2 1 (by decide) hf1
        rw [pathGraph_adj] at hadj
        have hj0 : j = 0 := by
          ext
          dsimp at hadj ⊢
          omega
        subst hj0
        omega
      · omega
    · rw [sum_fin_add_three]
      let g : Fin m → ℕ := fun k ↦ f ⟨k.val + 3, by omega⟩
      have hg : PathTailRomanDom m g := pathTailRomanDom_shift_three hf
      have ih_m : (2 * m) / 3 ≤ ∑ k : Fin m, g k := ih m (by omega) g hg
      by_cases hblock :
          2 ≤ f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩
      · change (2 * (m + 1 + 1 + 1)) / 3 ≤
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + ∑ k : Fin m, g k
        omega
      · have hf1_ne : f ⟨1, by omega⟩ ≠ 0 := by
          intro h10
          obtain ⟨j, hj2, hadj⟩ := hf.2 ⟨1, by omega⟩ (by simp only; omega) h10
          rw [pathGraph_adj] at hadj
          simp only at hadj
          have hj02 : j = ⟨0, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
            rcases hadj with h | h
            · right; ext; simp only; omega
            · left; ext; simp only; omega
          rcases hj02 with hj_eq | hj_eq
          · rw [hj_eq] at hj2; omega
          · rw [hj_eq] at hj2; omega
        have hf2_zero : f ⟨2, by omega⟩ = 0 := by omega
        obtain ⟨j, hj2, hadj⟩ := hf.2 ⟨2, by omega⟩ (by simp only; omega) hf2_zero
        rw [pathGraph_adj] at hadj
        simp only at hadj
        have hj_not_one : j.val ≠ 1 := by
          intro h1
          have hj_eq : j = ⟨1, by omega⟩ := Fin.ext (by simp only; omega)
          have hf1_two : f ⟨1, by omega⟩ = 2 := by simpa [hj_eq] using hj2
          omega
        have hj3 : j.val = 3 := by omega
        have hm_pos : 1 ≤ m := by omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hg0 : g ⟨0, by omega⟩ = 2 := by
          have hj_eq : j = ⟨3, by omega⟩ := Fin.ext (by simp only; omega)
          simpa [g, hj_eq] using hj2
        let h : Fin m' → ℕ := fun r ↦ g ⟨r.val + 1, by omega⟩
        have hh : PathTailRomanDom m' h := pathTailRomanDom_shift_one hg
        have ih_m' : (2 * m') / 3 ≤ ∑ r : Fin m', h r := ih m' (by omega) h hh
        have hg_sum : ∑ k : Fin (m' + 1), g k = 2 + ∑ r : Fin m', h r := by
          rw [sum_fin_add_one, hg0]
        change (2 * (m' + 1 + 1 + 1 + 1)) / 3 ≤
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + ∑ k : Fin (m' + 1), g k
        rw [hg_sum]
        omega

private theorem isRomanDomination_shift_three {m : ℕ} {f : Fin (m + 3) → ℕ}
    (hf : (pathGraph (m + 3)).IsRomanDomination f) (hf2 : f ⟨2, by omega⟩ ≠ 2) :
    (pathGraph m).IsRomanDomination (fun k : Fin m ↦ f ⟨k.val + 3, by omega⟩) := by
  refine ⟨fun k ↦ hf.le_two ⟨k.val + 3, by omega⟩, fun k hk0 ↦ ?_⟩
  obtain ⟨j, hj2, hadj⟩ := hf.exists_adj_eq_two (u := ⟨k.val + 3, by omega⟩) hk0
  rw [pathGraph_adj] at hadj
  simp only at hadj
  have hj_ne_two : j.val ≠ 2 := by
    intro h2
    have hj_eq : j = ⟨2, by omega⟩ := Fin.ext (by simp only; omega)
    exact hf2 (hj_eq ▸ hj2)
  have hj3 : 3 ≤ j.val := by omega
  refine ⟨⟨j.val - 3, by omega⟩, ?_, pathGraph_adj.mpr ?_⟩
  · convert hj2 using 2
    ext
    simp only
    omega
  · simp only
    omega

private theorem lower_bound_pathGraph (n : ℕ) :
    ∀ f : Fin n → ℕ, (pathGraph n).IsRomanDomination f →
      (2 * n + 2) / 3 ≤ ∑ i : Fin n, f i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    rcases n with _ | _ | _ | m
    · simp
    · rw [Fin.sum_univ_one]
      have hf0 : f 0 ≠ 0 := by
        intro h0
        obtain ⟨j, _, hadj⟩ := hf.exists_adj_eq_two (u := 0) h0
        rw [pathGraph_adj] at hadj
        omega
      omega
    · rw [Fin.sum_univ_two]
      by_cases hf0 : f 0 = 0
      · obtain ⟨j, hj2, hadj⟩ := hf.exists_adj_eq_two (u := 0) hf0
        rw [pathGraph_adj] at hadj
        have hj1 : j = 1 := by
          ext
          dsimp at hadj ⊢
          omega
        subst hj1
        omega
      · by_cases hf1 : f 1 = 0
        · obtain ⟨j, hj2, hadj⟩ := hf.exists_adj_eq_two (u := 1) hf1
          rw [pathGraph_adj] at hadj
          have hj0 : j = 0 := by
            ext
            dsimp at hadj ⊢
            omega
          subst hj0
          omega
        · omega
    · rw [sum_fin_add_three]
      let g : Fin m → ℕ := fun k ↦ f ⟨k.val + 3, by omega⟩
      have h01 : 1 ≤ f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        by_cases hf0 : f ⟨0, by omega⟩ = 0
        · obtain ⟨j, hj2, hadj⟩ := hf.exists_adj_eq_two (u := ⟨0, by omega⟩) hf0
          rw [pathGraph_adj] at hadj
          simp only at hadj
          have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by simp only; omega)
          have hf1_val : f ⟨1, by omega⟩ = 2 := by simpa [hj1] using hj2
          omega
        · omega
      by_cases hf2 : f ⟨2, by omega⟩ = 2
      · have htail_dom : PathTailRomanDom (m + 3) f :=
          ⟨hf.le_two, fun i _ hi ↦ hf.exists_adj_eq_two hi⟩
        have hg_bound : (2 * m) / 3 ≤ ∑ k : Fin m, g k :=
          two_mul_div_three_le_of_pathTailRomanDom m g (pathTailRomanDom_shift_three htail_dom)
        change (2 * (m + 1 + 1 + 1) + 2) / 3 ≤
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + ∑ k : Fin m, g k
        omega
      · have hg_dom : (pathGraph m).IsRomanDomination g := isRomanDomination_shift_three hf hf2
        have ih_m : (2 * m + 2) / 3 ≤ ∑ k : Fin m, g k := ih m (by omega) g hg_dom
        have hblock :
            2 ≤ f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
          by_cases hf0 : f ⟨0, by omega⟩ = 0
          · obtain ⟨j, hj2, hadj⟩ := hf.exists_adj_eq_two (u := ⟨0, by omega⟩) hf0
            rw [pathGraph_adj] at hadj
            simp only at hadj
            have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by simp only; omega)
            have hf1_val : f ⟨1, by omega⟩ = 2 := by simpa [hj1] using hj2
            omega
          · by_cases hf1 : f ⟨1, by omega⟩ = 0
            · obtain ⟨j, hj2, hadj⟩ := hf.exists_adj_eq_two (u := ⟨1, by omega⟩) hf1
              rw [pathGraph_adj] at hadj
              simp only at hadj
              have hj02 : j = ⟨0, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
                rcases hadj with h | h
                · right; ext; simp only; omega
                · left; ext; simp only; omega
              rcases hj02 with hj_eq | hj_eq
              · rw [hj_eq] at hj2; omega
              · rw [hj_eq] at hj2; omega
            · omega
        change (2 * (m + 1 + 1 + 1) + 2) / 3 ≤
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + ∑ k : Fin m, g k
        omega

/-- Cockayne, Dreyer, Hedetniemi, and Hedetniemi (2004), Theorem 1: the path graph on `n`
vertices has Roman domination number `⌊(2n + 2) / 3⌋`. -/
@[simp]
theorem romanDominationNumber_pathGraph (n : ℕ) :
    (pathGraph n).romanDominationNumber = (2 * n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · calc
      (pathGraph n).romanDominationNumber ≤ ∑ i : Fin n, pathRomanWitness n i :=
        (pathGraph n).romanDominationNumber_le_of_isRomanDomination
          (isRomanDomination_pathRomanWitness n)
      _ = (2 * n + 2) / 3 := sum_pathRomanWitness n
  · obtain ⟨f, hf, hwt⟩ := (pathGraph n).exists_isRomanDomination_sum_eq_romanDominationNumber
    rw [← hwt]
    exact lower_bound_pathGraph n f hf

/-- Ceiling formulation of the Roman domination number of a path graph:
$\gamma_R(P_n) = \lceil 2n / 3 \rceil$. -/
theorem romanDominationNumber_pathGraph_ceil (n : ℕ) :
    (pathGraph n).romanDominationNumber = Nat.ceil ((2 * (n : ℚ)) / 3) := by
  rw [romanDominationNumber_pathGraph]
  symm
  rcases n with _ | m
  · norm_num
  · set q : ℕ := (2 * (m + 1) + 2) / 3
    have hq_ne : q ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hq_ne]
    constructor
    · have hlt : 3 * (q - 1) < 2 * (m + 1) := by omega
      have hlt' : (3 : ℚ) * ((q - 1 : ℕ) : ℚ) < 2 * ((m + 1 : ℕ) : ℚ) := by exact_mod_cast hlt
      linarith
    · have hle : 2 * (m + 1) ≤ 3 * q := by omega
      have hle' : 2 * ((m + 1 : ℕ) : ℚ) ≤ (3 : ℚ) * (q : ℚ) := by exact_mod_cast hle
      linarith

/-- Concrete evaluation on $P_3$: $\gamma_R(P_3) = 2$. -/
theorem romanDominationNumber_pathGraph_three :
    (pathGraph 3).romanDominationNumber = 2 := by
  simp

/-- Concrete evaluation on $P_4$: $\gamma_R(P_4) = 3$. -/
theorem romanDominationNumber_pathGraph_four :
    (pathGraph 4).romanDominationNumber = 3 := by
  simp

/-- Concrete evaluation on the 4-vertex star graph: $\gamma_R(K_{1, 3}) = 2$. -/
theorem romanDominationNumber_starGraph_fin_four :
    (starGraph (0 : Fin 4)).romanDominationNumber = 2 := by
  simp

end Families

end SimpleGraph
