module

public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.Combinatorics.Hypergraph.Kneser

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast

/-!
# High-Girth Non-`c`-Colorable `r`-Uniform Hypergraphs (Erdős–Hajnal Alteration)

This module proves the general Erdős–Hajnal existence theorem for finite `r`-uniform hypergraphs
(`2 ≤ r`) of arbitrarily large Berge girth (`m < H.egirth`) that are not `c`-colorable
(`Hypergraph.Colorable`) for any `c : ℕ`, together with general isomorphism invariance
`Hypergraph.Iso.colorable_iff` and `Hypergraph.isTwoColorable_iff_colorable_two`.

## Main declarations

- `Hypergraph.isTwoColorable_iff_colorable_two`, `Hypergraph.Iso.colorable_iff`: bridge between
  `Hypergraph.IsTwoColorable` and `Hypergraph.Colorable 2`, and general isomorphism invariance of
  `Hypergraph.Colorable`.
- `Hypergraph.exists_uniform_egirth_gt_and_not_colorable`: for all `r, c, m : ℕ` with `2 ≤ r`,
  there exist `n : ℕ` and an `r`-uniform hypergraph `H : Hypergraph (Fin n)` with
  `V(H) = Set.univ`, `m < H.egirth`, and `¬ H.Colorable c`.
- `Hypergraph.exists_triangle_colorability_egirth_witness`,
  `Hypergraph.exists_cycleFour_colorability_egirth_witness`,
  `Hypergraph.exists_completeThreeUniform_colorability_egirth_witness`: concrete finite
  non-vacuity and sharpness witnesses via `K_3` on `Fin 3` (`2`-uniform, not `2`-colorable,
  `3`-colorable, `egirth = 3`), `C_4` on `Fin 4` (`2`-uniform, `2`-colorable, `egirth = 4`), and
  `K_5^(3)` on `Fin 5` (`3`-uniform, not `2`-colorable, `3`-colorable, `egirth = 2`).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section ColorabilityBridge

variable {V W : Type*}

/-- `2`-colorability (`Hypergraph.IsTwoColorable`) coincides with `Hypergraph.Colorable 2`. -/
theorem isTwoColorable_iff_colorable_two (H : Hypergraph V) :
    H.IsTwoColorable ↔ H.Colorable 2 :=
  isTwoColorable_iff_fin_two.trans
    (colorable_iff_exists_isProperColoring (by decide : 1 ≤ 2)).symm

private lemma Iso.colorable_mp {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {c : ℕ} (hG : G.Colorable c) : H.Colorable c := by
  obtain ⟨f, hf⟩ := hG
  refine ⟨fun y ↦ f (φ.toEquiv.symm y), fun e he ↦ ?_⟩
  rw [← φ.map_edgeSet] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  obtain ⟨u, hu, v, hv, huv⟩ := hf e₀ he₀
  let u' := φ.toEquiv u
  let v' := φ.toEquiv v
  refine ⟨u', (val_mem_mapSet_iff φ.toEquiv u).mpr hu,
    v', (val_mem_mapSet_iff φ.toEquiv v).mpr hv, ?_⟩
  change f (φ.toEquiv.symm u') ≠ f (φ.toEquiv.symm v')
  simpa [u', v'] using huv

/-- Hypergraph isomorphisms preserve `c`-colorability for every `c : ℕ`. -/
theorem Iso.colorable_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) (c : ℕ) :
    G.Colorable c ↔ H.Colorable c :=
  ⟨φ.colorable_mp, φ.symm.colorable_mp⟩

end ColorabilityBridge

section ErdosHajnalUniform

private def uniformHypergraph {n : ℕ} (A : Finset (Finset (Fin n))) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := (fun t : Finset (Fin n) ↦ (t : Set (Fin n))) '' (A : Set (Finset (Fin n)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma mem_edgeSet_uniformHypergraph_iff {n : ℕ} {A : Finset (Finset (Fin n))}
    {e : Set (Fin n)} :
    e ∈ E(uniformHypergraph A) ↔ ∃ t ∈ A, (t : Set (Fin n)) = e := Iff.rfl

private lemma uniformHypergraph_isUniform {n r : ℕ} {A : Finset (Finset (Fin n))}
    (hA : A ⊆ (Finset.univ : Finset (Fin n)).powersetCard r) :
    (uniformHypergraph A).IsUniform r := by
  rintro e ⟨t, ht, rfl⟩
  exact ⟨t.finite_toSet, by rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp (hA ht)).2]⟩

private def cycleEdge {n r ℓ : ℕ} (hℓ : 0 < ℓ)
    (v : Fin ℓ → Fin n) (w : Fin ℓ → Fin (r - 2) → Fin n) (i : Fin ℓ) : Finset (Fin n) :=
  insert (v i) (insert (v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)
    ((Finset.univ : Finset (Fin (r - 2))).image (w i)))

private def cycleEdgeSet {n r ℓ : ℕ} (hℓ : 0 < ℓ)
    (v : Fin ℓ → Fin n) (w : Fin ℓ → Fin (r - 2) → Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.image (cycleEdge hℓ v w)

private lemma card_cycleEdgeSet_of_inj {n r ℓ : ℕ} (hℓ : 0 < ℓ)
    {v : Fin ℓ → Fin n} {w : Fin ℓ → Fin (r - 2) → Fin n}
    (hinj : Function.Injective (cycleEdge hℓ v w)) :
    (cycleEdgeSet hℓ v w).card = ℓ := by
  rw [cycleEdgeSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def shortCycleTuples (n r ℓ : ℕ) (hℓ : 0 < ℓ) (A : Finset (Finset (Fin n))) :
    Finset ((Fin ℓ → Fin n) × (Fin ℓ → Fin (r - 2) → Fin n)) :=
  Finset.univ.filter fun p ↦
    Function.Injective (cycleEdge hℓ p.1 p.2) ∧
    cycleEdgeSet hℓ p.1 p.2 ⊆ A

private lemma card_shortCycleTuples_expectation_le {n r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 0 < ℓ)
    {p : ℝ} (hp₀ : 0 ≤ p) :
    let F := (Finset.univ : Finset (Fin n)).powersetCard r
    ∑ A ∈ F.powerset,
      Finset.bernoulliWeight p F A * ((shortCycleTuples n r ℓ hℓ A).card : ℝ) ≤
        ((n : ℝ) ^ (r - 1) * p) ^ ℓ := by
  classical
  intro F
  set P := (Finset.univ : Finset ((Fin ℓ → Fin n) × (Fin ℓ → Fin (r - 2) → Fin n)))
  have hcast : ∀ A : Finset (Finset (Fin n)),
      ((shortCycleTuples n r ℓ hℓ A).card : ℝ) =
        ∑ q ∈ P, if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
          then (1 : ℝ) else 0 := by
    intro A
    rw [shortCycleTuples, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ q ∈ P,
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A *
          (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
           then (1 : ℝ) else 0) ≤ p ^ ℓ := by
    intro q _
    by_cases hvalid : Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ F
    · have hrew : ∀ A ∈ F.powerset,
          Finset.bernoulliWeight p F A *
            (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
             then (1 : ℝ) else 0) =
          if cycleEdgeSet hℓ q.1 q.2 ⊆ A then Finset.bernoulliWeight p F A else 0 := by
        intro A _
        simp [hvalid.1]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
        Finset.sum_bernoulliWeight_filter_subset p hvalid.2, card_cycleEdgeSet_of_inj hℓ hvalid.1]
    · have hzero : ∀ A ∈ F.powerset,
          Finset.bernoulliWeight p F A *
            (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
             then (1 : ℝ) else 0) = 0 := by
        intro A hA
        have hfalse :
            ¬ (Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A) :=
          fun h ↦ hvalid ⟨h.1, h.2.trans (Finset.mem_powerset.mp hA)⟩
        simp [hfalse]
      rw [Finset.sum_eq_zero hzero]
      exact pow_nonneg hp₀ ℓ
  calc ∑ q ∈ P, ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A *
          (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
           then (1 : ℝ) else 0)
      ≤ ∑ _q ∈ P, p ^ ℓ := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * p ^ ℓ := by simp
    _ = ((n : ℝ) ^ (r - 1) * p) ^ ℓ := by
        have hcard : P.card = (n ^ (r - 1)) ^ ℓ := by
          simp only [P, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
          rw [← mul_pow]
          congr 1
          nth_rw 1 [← pow_one n]
          rw [← pow_add, show 1 + (r - 2) = r - 1 by omega]
        rw [hcard]
        push_cast
        rw [mul_pow]

private def indepRSets (n r a : ℕ) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a).filter fun S ↦
    Disjoint (S.powersetCard r) A

private lemma card_indepRSets_expectation_le {n r a : ℕ} {p : ℝ} (hp₁ : p ≤ 1) :
    let F := (Finset.univ : Finset (Fin n)).powersetCard r
    ∑ A ∈ F.powerset,
      Finset.bernoulliWeight p F A * ((indepRSets n r a A).card : ℝ) ≤
        (2 : ℝ) ^ n * Real.exp (- p * (a.choose r : ℝ)) := by
  classical
  intro F
  set P := (Finset.univ : Finset (Fin n)).powersetCard a
  have hcast : ∀ A : Finset (Finset (Fin n)),
      ((indepRSets n r a A).card : ℝ) =
        ∑ S ∈ P, if Disjoint (S.powersetCard r) A then (1 : ℝ) else 0 := by
    intro A
    rw [indepRSets, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hS : ∀ S ∈ P,
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if Disjoint (S.powersetCard r) A then (1 : ℝ) else 0) =
        (1 - p) ^ (a.choose r) := by
    intro S hS
    have hsub : S.powersetCard r ⊆ F :=
      Finset.powersetCard_mono (Finset.subset_univ S)
    have hrew : ∀ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if Disjoint (S.powersetCard r) A then (1 : ℝ) else 0) =
          if Disjoint (S.powersetCard r) A then Finset.bernoulliWeight p F A else 0 := by
      intro A _; split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_disjoint p hsub, Finset.card_powersetCard,
      (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hchoose : (n.choose a : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : n.choose a ≤ 2 ^ n := by
      rw [← Nat.sum_range_choose n]
      by_cases han : a ≤ n
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le han))
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    exact_mod_cast hnat
  have hexp : (1 - p) ^ (a.choose r) ≤ Real.exp (- p * (a.choose r : ℝ)) := calc
    (1 - p) ^ (a.choose r) ≤ (Real.exp (-p)) ^ (a.choose r) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp ((a.choose r : ℝ) * (-p)) := (Real.exp_nat_mul (-p) (a.choose r)).symm
    _ = Real.exp (- p * (a.choose r : ℝ)) := by congr 1; ring
  exact mul_le_mul hchoose hexp (pow_nonneg (sub_nonneg.mpr hp₁) _) (by positivity)

private lemma exists_cycleTuple_of_isCycle {n r : ℕ}
    {A : Finset (Finset (Fin n))}
    (hA : A ⊆ (Finset.univ : Finset (Fin n)).powersetCard r)
    {u : Fin n} (w : (uniformHypergraph A).Walk u u) (hw : w.IsCycle) :
    ∃ p ∈ shortCycleTuples n r w.length (by have := hw.1; omega) A,
      p.1 ⟨0, by have := hw.1; omega⟩ = u := by
  classical
  set ℓ := w.length
  have hℓ : 0 < ℓ := by have := hw.1; omega
  have hvert_get : ∀ {x y : Fin n} (q : (uniformHypergraph A).Walk x y) (i : ℕ),
      i < q.length →
      ∃ t ∈ A, q.getVert i ∈ t ∧ q.getVert (i + 1) ∈ t ∧
        q.getVert i ≠ q.getVert (i + 1) ∧ (t : Set (Fin n)) = q.edges.getD i ∅ := by
    intro x y q
    induction q with
    | nil _ => intro i hi; simp at hi
    | @cons a b _ e he ha hb hne q ih =>
      intro i hi
      cases i with
      | zero =>
        obtain ⟨t, htA, rfl⟩ := mem_edgeSet_uniformHypergraph_iff.mp he
        exact ⟨t, htA, ha, by simpa using hb, by simpa using hne, by simp⟩
      | succ j =>
        simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hi
        obtain ⟨t, htA, h1, h2, hne', heq⟩ := ih j hi
        exact ⟨t, htA, h1, h2, hne', by simpa using heq⟩
  have hget_end : ∀ {x y : Fin n} (q : (uniformHypergraph A).Walk x y), q.getVert q.length = y := by
    intro x y q
    induction q with
    | nil _ => rfl
    | cons _ _ _ _ _ _ ih => simpa using ih
  let v : Fin ℓ → Fin n := fun i ↦ w.getVert i.1
  have hstep : ∀ i : Fin ℓ, ∃ t ∈ A,
      v i ∈ t ∧ v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∈ t ∧
      v i ≠ v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∧
      (t : Set (Fin n)) = w.edges.getD i.1 ∅ := fun i ↦ by
    obtain ⟨t, htA, h1, h2, hne, heq⟩ := hvert_get w i.1 i.2
    have hnext : v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = w.getVert (i.1 + 1) := by
      by_cases hlast : i.1 + 1 = ℓ
      · have hmod : (i.1 + 1) % ℓ = 0 := by rw [hlast, Nat.mod_self]
        dsimp only [v]
        simp only [hmod, Walk.getVert_zero]
        rw [hlast, hget_end w]
      · have hlt : i.1 + 1 < ℓ := by omega
        dsimp only [v]
        rw [Nat.mod_eq_of_lt hlt]
    rw [hnext]
    exact ⟨t, htA, h1, h2, hne, heq⟩
  have hpad : ∀ i : Fin ℓ, ∃ g : Fin (r - 2) → Fin n,
      cycleEdge hℓ v (fun _ ↦ g) i = (hstep i).choose := fun i ↦ by
    set t := (hstep i).choose
    have htA : t ∈ A := (hstep i).choose_spec.1
    have htr : t.card = r := (Finset.mem_powersetCard.mp (hA htA)).2
    have h1 : v i ∈ t := (hstep i).choose_spec.2.1
    have h2 : v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∈ t := (hstep i).choose_spec.2.2.1
    have hne : v i ≠ v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := (hstep i).choose_spec.2.2.2.1
    have hsub : ({v i, v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩} : Finset (Fin n)) ⊆ t := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)
    have hdiff : (t \ {v i, v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩}).card = r - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, htr, Finset.card_pair hne]
    let s : Finset (Fin n) := t \ {v i, v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩}
    have hs_card : Fintype.card s = r - 2 := by
      rw [Fintype.card_coe]
      exact hdiff
    let e : s ≃ Fin (r - 2) := Fintype.equivFinOfCardEq hs_card
    let g : Fin (r - 2) → Fin n := fun j ↦ (e.symm j).1
    refine ⟨g, ?_⟩
    ext x
    simp only [cycleEdge, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨j, rfl⟩)
      · exact h1
      · exact h2
      · exact (Finset.mem_sdiff.mp (e.symm j).2).1
    · intro hxt
      by_cases hx1 : x = v i
      · exact Or.inl hx1
      · by_cases hx2 : x = v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩
        · exact Or.inr (Or.inl hx2)
        · have hxs : x ∈ s := Finset.mem_sdiff.mpr ⟨hxt, by simp [hx1, hx2]⟩
          exact Or.inr (Or.inr ⟨e ⟨x, hxs⟩, by simp [g]⟩)
  let gf : Fin ℓ → Fin (r - 2) → Fin n := fun i ↦ (hpad i).choose
  have hedge_eq : ∀ i : Fin ℓ, cycleEdge hℓ v gf i = (hstep i).choose := fun i ↦
    (hpad i).choose_spec
  have hinj : Function.Injective (cycleEdge hℓ v gf) := by
    intro i j hij
    have hset : ((hstep i).choose : Set (Fin n)) = ((hstep j).choose : Set (Fin n)) := by
      rw [← hedge_eq i, ← hedge_eq j, hij]
    rw [(hstep i).choose_spec.2.2.2.2, (hstep j).choose_spec.2.2.2.2] at hset
    have hiL : i.1 < w.edges.length := by rw [Walk.length_edges]; exact i.2
    have hjL : j.1 < w.edges.length := by rw [Walk.length_edges]; exact j.2
    have hgetD : ∀ (L : List (Set (Fin n))) (k : ℕ) (hk : k < L.length), L.getD k ∅ = L[k] := by
      intro L k hk
      simp [List.getD, List.getElem?_eq_getElem hk]
    rw [hgetD _ _ hiL, hgetD _ _ hjL] at hset
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw.2.2).mp hset)
  have hsubA : cycleEdgeSet hℓ v gf ⊆ A := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    rw [hedge_eq i]
    exact (hstep i).choose_spec.1
  refine ⟨(v, gf), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hsubA⟩, ?_⟩
  simp [v]

private lemma not_colorable_of_indepRSets_empty {n r c a : ℕ}
    (hc_pos : 1 ≤ c) (ha_pos : 1 ≤ a)
    {A : Finset (Finset (Fin n))} (hind : indepRSets n r a A = ∅)
    {S : Finset (Fin n)} (hS : c * a ≤ S.card) :
    ¬ ((uniformHypergraph A).induce (S : Set (Fin n))).Colorable c := by
  classical
  intro hcol
  obtain ⟨f, hf⟩ := (colorable_iff_exists_isProperColoring hc_pos).mp hcol
  have hex : ∃ k : Fin c, a ≤ (S.filter fun x ↦ f x = k).card := by
    by_contra hlt
    push Not at hlt
    have hsum : S.card = ∑ k : Fin c, (S.filter fun x ↦ f x = k).card :=
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    have hle : S.card ≤ c * (a - 1) := by
      rw [hsum]
      calc ∑ _k : Fin c, (S.filter fun x ↦ f x = _k).card
          ≤ ∑ _k : Fin c, (a - 1) := Finset.sum_le_sum fun k _ ↦ by have hk := hlt k; omega
        _ = c * (a - 1) := by simp
    have hlt_ca : c * (a - 1) < c * a :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt ha_pos Nat.one_pos) hc_pos
    omega
  obtain ⟨k, hk⟩ := hex
  obtain ⟨T, hTSk, hTa⟩ := Finset.exists_subset_card_eq hk
  have hTS : T ⊆ S := hTSk.trans (Finset.filter_subset _ _)
  have hTmono : ∀ x ∈ T, f x = k := fun x hx ↦ (Finset.mem_filter.mp (hTSk hx)).2
  have hnotmem : T ∉ indepRSets n r a A := by rw [hind]; simp
  rw [indepRSets, Finset.mem_filter, Finset.mem_powersetCard] at hnotmem
  have hnotdisj : ¬ Disjoint (T.powersetCard r) A :=
    fun hd ↦ hnotmem ⟨⟨Finset.subset_univ T, hTa⟩, hd⟩
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨t, htT, htA⟩ := hnotdisj
  have htS : (t : Set (Fin n)) ⊆ (S : Set (Fin n)) := by
    exact_mod_cast (Finset.mem_powersetCard.mp htT).1.trans hTS
  have htE : (t : Set (Fin n)) ∈ E((uniformHypergraph A).induce (S : Set (Fin n))) :=
    ⟨⟨t, htA, rfl⟩, htS⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hf (t : Set (Fin n)) htE
  have huT : u ∈ T := (Finset.mem_powersetCard.mp htT).1 hu
  have hvT : v ∈ T := (Finset.mem_powersetCard.mp htT).1 hv
  exact huv ((hTmono u huT).trans (hTmono v hvT).symm)

private lemma pow_le_two_pow_mul_descFactorial {k a : ℕ} (hk : 2 * k ≤ a) :
    a ^ k ≤ 2 ^ k * a.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1)
        = a * a ^ k := by ring
      _ ≤ (2 * (a - k)) * (2 ^ k * a.descFactorial k) :=
          Nat.mul_le_mul (by omega) (ih (by omega))
      _ = 2 ^ (k + 1) * ((a - k) * a.descFactorial k) := by ring
      _ = 2 ^ (k + 1) * a.descFactorial (k + 1) := by rw [Nat.descFactorial_succ]

private lemma choose_ge_div {r a : ℕ} (ha : 2 * r ≤ a) :
    (a : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤ (a.choose r : ℝ) := by
  have hnat : a ^ r ≤ a.choose r * (2 ^ r * r.factorial) := by
    calc a ^ r
        ≤ 2 ^ r * a.descFactorial r := pow_le_two_pow_mul_descFactorial ha
      _ = 2 ^ r * (r.factorial * a.choose r) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = a.choose r * (2 ^ r * r.factorial) := by ring
  have hcast : (a : ℝ) ^ r ≤ (a.choose r : ℝ) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < (2 : ℝ) ^ r * (r.factorial : ℝ) := by
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    positivity
  exact (div_le_iff₀ hden).mpr hcast

private lemma exists_uniform_egirth_gt_and_not_colorable_pos (r c m : ℕ) (hr : 2 ≤ r)
    (hc : 1 ≤ c) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      V(H) = Set.univ ∧ H.IsUniform r ∧ (m : ℕ∞) < H.egirth ∧ ¬ H.Colorable c := by
  classical
  set K : ℕ := 2 * r.factorial * (4 * c) ^ r
  set a : ℕ := max (2 * r) (max K (2 * m * K ^ m + 1))
  set n : ℕ := 2 * c * a
  set p : ℝ := (K : ℝ) / ((n : ℝ) ^ (r - 1))
  set F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  have ha2r : 2 * r ≤ a := le_max_left _ _
  have hKa : K ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have ham : 2 * m * K ^ m + 1 ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK64 : 64 ≤ K := by
    have hfac2 : 2 ≤ r.factorial := by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ r.factorial := Nat.factorial_le hr
    have h4c : 4 ≤ 4 * c := by omega
    have hpow16 : 16 ≤ (4 * c) ^ r := by
      calc 16 = 4 ^ 2 := by decide
        _ ≤ (4 * c) ^ 2 := Nat.pow_le_pow_left h4c 2
        _ ≤ (4 * c) ^ r := Nat.pow_le_pow_right (by omega) hr
    dsimp only [K]
    calc 64 = 2 * 2 * 16 := by decide
      _ ≤ 2 * r.factorial * (4 * c) ^ r := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hfac2) hpow16
  have hK1 : 1 ≤ K := by omega
  have ha_pos : 1 ≤ a := by omega
  have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos (by decide) hc) ha_pos
  have hn2 : 2 ≤ n := by
    dsimp only [n]
    calc 2 = 2 * 1 * 1 := by decide
      _ ≤ 2 * c * a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) ha_pos
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := by
    have hKn : K ≤ n ^ (r - 1) := calc
      K ≤ a := hKa
      _ = 1 * a := (one_mul a).symm
      _ ≤ (2 * c) * a := Nat.mul_le_mul_right a (by omega)
      _ = n := rfl
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (r - 1) := Nat.pow_le_pow_right hn_pos (by omega)
    exact div_le_one_of_le₀ (by exact_mod_cast hKn) (by positivity)
  let cycCount : Finset (Finset (Fin n)) → ℕ := fun A ↦
    ∑ ℓ ∈ Finset.Icc 2 m,
      if hℓ : 0 < ℓ then (shortCycleTuples n r ℓ hℓ A).card else 0
  have hcyc_exp :
      (2 / (n : ℝ)) *
        (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ)) < 1 / 2 := by
    have hsum_cyc :
        ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc 2 m, ((n : ℝ) ^ (r - 1) * p) ^ ℓ := by
      have hcast : ∀ A, (cycCount A : ℝ) =
          ∑ ℓ ∈ Finset.Icc 2 m,
            if hℓ : 0 < ℓ then ((shortCycleTuples n r ℓ hℓ A).card : ℝ) else 0 := fun A ↦ by
        dsimp only [cycCount]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hcast, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓpos : 0 < ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
      simp only [hℓpos, ↓reduceDIte]
      exact card_shortCycleTuples_expectation_le hr hℓpos hp₀
    have hnp : (n : ℝ) ^ (r - 1) * p = (K : ℝ) := by
      dsimp only [p]
      exact mul_div_cancel₀ (K : ℝ) (pow_ne_zero (r - 1) hnR.ne')
    have hbound : ∑ ℓ ∈ Finset.Icc 2 m, ((n : ℝ) ^ (r - 1) * p) ^ ℓ ≤ (m : ℝ) * (K : ℝ) ^ m := by
      rw [hnp]
      have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      calc ∑ ℓ ∈ Finset.Icc 2 m, (K : ℝ) ^ ℓ
          ≤ ∑ _ℓ ∈ Finset.Icc 2 m, (K : ℝ) ^ m :=
            Finset.sum_le_sum fun ℓ hℓ ↦
              pow_le_pow_right₀ hK1R (Finset.mem_Icc.mp hℓ).2
        _ = ((Finset.Icc 2 m).card : ℝ) * (K : ℝ) ^ m := by simp
        _ ≤ (m : ℝ) * (K : ℝ) ^ m := by
            gcongr
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : m + 1 - 2 ≤ m)
    have hlt_a : 2 * ((m : ℝ) * (K : ℝ) ^ m) < (a : ℝ) := by
      have hnat : 2 * (m * K ^ m) < a := by
        rw [← mul_assoc]
        omega
      exact_mod_cast hnat
    have hc1R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hn_eq : (n : ℝ) = 2 * (c : ℝ) * (a : ℝ) := by
      dsimp only [n]; push_cast; ring
    calc (2 / (n : ℝ)) *
            (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ))
        ≤ (2 / (n : ℝ)) * ((m : ℝ) * (K : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (hsum_cyc.trans hbound) (by positivity)
      _ = (2 * ((m : ℝ) * (K : ℝ) ^ m)) / (2 * (c : ℝ) * (a : ℝ)) := by
          rw [hn_eq]; ring
      _ < (a : ℝ) / (2 * (c : ℝ) * (a : ℝ)) :=
          div_lt_div_of_pos_right hlt_a (by positivity)
      _ ≤ (a : ℝ) / (2 * 1 * (a : ℝ)) := by gcongr
      _ = 1 / 2 := by field_simp [haR.ne']
  have hind_exp :
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * ((indepRSets n r a A).card : ℝ) < 1 / 2 := by
    have h1 := card_indepRSets_expectation_le (n := n) (r := r) (a := a) hp₁
    have hcho := choose_ge_div ha2r
    have hexp_arg : - p * (a.choose r : ℝ) ≤ - (2 * (n : ℝ)) := by
      have hp_mul : p * ((a : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ))) = 2 * (n : ℝ) := by
        have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have h2r_ne : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
        have hnr_ne : (n : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hnR.ne'
        have hK_eq : (K : ℝ) = 2 * (r.factorial : ℝ) * (4 * (c : ℝ)) ^ r := by
          dsimp only [K]; push_cast; ring
        have hn_eq : (n : ℝ) = 2 * (c : ℝ) * (a : ℝ) := by
          dsimp only [n]; push_cast; ring
        have hpow_r : (4 * (c : ℝ)) ^ r * (a : ℝ) ^ r =
            (2 : ℝ) ^ r * (n : ℝ) ^ (r - 1) * (n : ℝ) := by
          calc (4 * (c : ℝ)) ^ r * (a : ℝ) ^ r
              = (4 * (c : ℝ) * (a : ℝ)) ^ r := (mul_pow _ _ r).symm
            _ = (2 * (n : ℝ)) ^ r := by rw [hn_eq]; ring_nf
            _ = (2 : ℝ) ^ r * (n : ℝ) ^ r := mul_pow 2 (n : ℝ) r
            _ = (2 : ℝ) ^ r * (n : ℝ) ^ ((r - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = (2 : ℝ) ^ r * ((n : ℝ) ^ (r - 1) * (n : ℝ)) := by rw [pow_succ]
            _ = (2 : ℝ) ^ r * (n : ℝ) ^ (r - 1) * (n : ℝ) := by ring
        dsimp only [p]
        rw [div_mul_div_comm, hK_eq, mul_assoc (2 * (r.factorial : ℝ)), hpow_r]
        field_simp [hfac_ne, h2r_ne, hnr_ne]
      have hmul : p * ((a : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ))) ≤ p * (a.choose r : ℝ) :=
        mul_le_mul_of_nonneg_left hcho hp₀
      linarith
    have hexp_le : Real.exp (- p * (a.choose r : ℝ)) ≤ (Real.exp (-2)) ^ n := by
      calc Real.exp (- p * (a.choose r : ℝ))
          ≤ Real.exp (- (2 * (n : ℝ))) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp ((n : ℝ) * (-2)) := by congr 1; ring
        _ = (Real.exp (-2)) ^ n := Real.exp_nat_mul (-2) n
    have hbase : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he he (by positivity) (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have hneg : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
      rw [hneg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
      linarith
    calc ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * ((indepRSets n r a A).card : ℝ)
        ≤ (2 : ℝ) ^ n * Real.exp (- p * (a.choose r : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ n * (Real.exp (-2)) ^ n :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((2 : ℝ) * Real.exp (-2)) ^ n := (mul_pow 2 (Real.exp (-2)) n).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn2
      _ < 1 / 2 := by norm_num
  let φ : Finset (Finset (Fin n)) → ℝ := fun A ↦
    (2 / (n : ℝ)) * (cycCount A : ℝ) + ((indepRSets n r a A).card : ℝ)
  have hsum_φ : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A < 1 := by
    have hsplit : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A =
        (2 / (n : ℝ)) * (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ)) +
        ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * ((indepRSets n r a A).card : ℝ) := by
      simp_rw [φ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨A, hAF, hφA⟩ := Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ F hsum_φ
  have hAsub : A ⊆ F := Finset.mem_powerset.mp hAF
  have hind_zero : indepRSets n r a A = ∅ := by
    by_contra hne
    have hpos : (1 : ℝ) ≤ ((indepRSets n r a A).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hcyc0 : (0 : ℝ) ≤ (2 / (n : ℝ)) * (cycCount A : ℝ) := by positivity
    dsimp only [φ] at hφA
    linarith
  have h2cyc_lt_n : 2 * cycCount A < n := by
    have hind0 : ((indepRSets n r a A).card : ℝ) = 0 := by simp [hind_zero]
    dsimp only [φ] at hφA
    rw [hind0, add_zero, div_mul_eq_mul_div, div_lt_one hnR] at hφA
    exact_mod_cast hφA
  let U : Finset (Fin n) :=
    (Finset.Icc 2 m).biUnion fun ℓ ↦
      if hℓ : 0 < ℓ then (shortCycleTuples n r ℓ hℓ A).image (fun q ↦ q.1 ⟨0, hℓ⟩) else ∅
  have hU_card : U.card ≤ cycCount A := by
    dsimp only [U, cycCount]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    split_ifs
    · exact Finset.card_image_le
    · simp
  set S : Finset (Fin n) := Finset.univ \ U
  have hS_card : c * a ≤ S.card := by
    have h1 : S.card = n - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    have h2 : 2 * cycCount A < 2 * (c * a) := by
      simpa [n, mul_assoc] using h2cyc_lt_n
    have hn_eq : n = 2 * (c * a) := by dsimp only [n]; ring
    omega
  set G := (uniformHypergraph A).induce (S : Set (Fin n))
  have hG_unif : G.IsUniform r :=
    fun e he ↦ uniformHypergraph_isUniform hAsub e he.1
  have hG_girth : (m : ℕ∞) < G.egirth := by
    rw [lt_egirth]
    intro u w hw
    by_contra hle
    push Not at hle
    have hsubG : G.IsSubhypergraph (uniformHypergraph A) :=
      (uniformHypergraph A).isSubhypergraph_induce (S : Set (Fin n))
    let w' : (uniformHypergraph A).Walk u u := w.ofSubhypergraph hsubG
    have hw' : w'.IsCycle := hw.ofSubhypergraph hsubG
    have hlen' : w'.length = w.length := w.length_ofSubhypergraph hsubG
    obtain ⟨q, hq, hq0⟩ := exists_cycleTuple_of_isCycle hAsub w' hw'
    have hℓ_pos : 0 < w'.length := by have := hw'.1; omega
    have huU : u ∈ U := by
      rw [Finset.mem_biUnion]
      refine ⟨w'.length, Finset.mem_Icc.mpr ⟨hw'.1, by omega⟩, ?_⟩
      simp only [hℓ_pos, ↓reduceDIte, Finset.mem_image]
      exact ⟨q, hq, hq0⟩
    have huS : u ∈ S := (w.start_mem).2
    exact (Finset.mem_sdiff.mp huS).2 huU
  have hG_notc : ¬ G.Colorable c :=
    not_colorable_of_indepRSets_empty hc ha_pos hind_zero hS_card
  have hVG : V(G) = (S : Set (Fin n)) := by
    simp [G, uniformHypergraph]
  have hfinG : Fintype V(G) := (Set.toFinite V(G)).fintype
  let eV : V(G) ≃ Fin (Fintype.card V(G)) := Fintype.equivFin V(G)
  let H := G.transportToUniv eV
  let φIso : G.Iso H := G.transportToUnivIso eV
  refine ⟨Fintype.card V(G), H, rfl, φIso.isUniform hG_unif, ?_, ?_⟩
  · rwa [← φIso.egirth_eq]
  · rwa [← φIso.colorable_iff c]

/-- **Erdős–Hajnal high-girth non-`c`-colorable `r`-uniform hypergraph theorem.**
For all `r, c, m : ℕ` with `2 ≤ r`, there exist `n : ℕ` and an `r`-uniform hypergraph
`H : Hypergraph (Fin n)` with `V(H) = Set.univ`, `m < H.egirth`, and `¬ H.Colorable c`. -/
theorem exists_uniform_egirth_gt_and_not_colorable (r c m : ℕ) (hr : 2 ≤ r) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      V(H) = Set.univ ∧ H.IsUniform r ∧ (m : ℕ∞) < H.egirth ∧ ¬ H.Colorable c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · let H₀ : Hypergraph (Fin r) :=
      { vertexSet := Set.univ
        edgeSet := {(Set.univ : Set (Fin r))}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨r, H₀, rfl, ?_, ?_, ?_⟩
    · rintro e rfl
      exact ⟨Set.finite_univ, by simp⟩
    · rw [lt_egirth]
      intro u w hw
      exfalso
      have hlen : 2 ≤ w.length := hw.1
      rcases w with _ | ⟨e₁, he₁, _, _, _, _ | ⟨e₂, he₂, _, _, _, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · change e₁ = Set.univ at he₁
        change e₂ = Set.univ at he₂
        have hnd := hw.2.2
        change (e₁ :: e₂ :: rest.edges).Nodup at hnd
        rw [List.nodup_cons] at hnd
        exact hnd.1 (by simp [he₁, he₂])
    · rw [colorable_zero_iff]
      intro hbot
      have hmem : (⟨0, by omega⟩ : Fin r) ∈ V((⊥ : Hypergraph (Fin r))) :=
        hbot ▸ Set.mem_univ _
      exact hmem
  · exact exists_uniform_egirth_gt_and_not_colorable_pos r c m hr hc

end ErdosHajnalUniform

section NonVacuityWitnesses

private def triangleHypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private def cycleFourHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private def completeThreeFinFive : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = 3}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Concrete finite witness on `Fin 3`: the triangle `K_3` has full vertex set, is `2`-uniform,
is not `2`-colorable, is `3`-colorable, and has extended Berge girth `3`. -/
theorem exists_triangle_colorability_egirth_witness :
    ∃ H : Hypergraph (Fin 3),
      V(H) = Set.univ ∧ H.IsUniform 2 ∧ ¬ H.Colorable 2 ∧ H.Colorable 3 ∧ H.egirth = 3 := by
  refine ⟨triangleHypergraph, rfl, ?_, ?_, ?_, ?_⟩
  · rintro e (rfl | rfl | rfl)
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
  · intro hcol
    obtain ⟨f, hf⟩ := (colorable_iff_exists_isProperColoring (by decide : 1 ≤ 2)).mp hcol
    have h01 : f 0 ≠ f 1 := by
      obtain ⟨u, hu, v, hv, huv⟩ := hf {0, 1} (Or.inl rfl)
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact huv
      · exact huv.symm
      · exact (huv rfl).elim
    have h12 : f 1 ≠ f 2 := by
      obtain ⟨u, hu, v, hv, huv⟩ := hf {1, 2} (Or.inr (Or.inl rfl))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact huv
      · exact huv.symm
      · exact (huv rfl).elim
    have h02 : f 0 ≠ f 2 := by
      obtain ⟨u, hu, v, hv, huv⟩ := hf {0, 2} (Or.inr (Or.inr rfl))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact huv
      · exact huv.symm
      · exact (huv rfl).elim
    omega
  · refine (colorable_iff_exists_isProperColoring (by decide : 1 ≤ 3)).mpr ⟨id, ?_⟩
    rintro e (rfl | rfl | rfl)
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · exact ⟨1, by simp, 2, by simp, by decide⟩
    · exact ⟨0, by simp, 2, by simp, by decide⟩
  · refine le_antisymm ?_ ?_
    · have he1 : ({0, 1} : Set (Fin 3)) ∈ E(triangleHypergraph) := Or.inl rfl
      have he2 : ({1, 2} : Set (Fin 3)) ∈ E(triangleHypergraph) := Or.inr (Or.inl rfl)
      have he3 : ({0, 2} : Set (Fin 3)) ∈ E(triangleHypergraph) := Or.inr (Or.inr rfl)
      have h12 : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := fun h ↦ by
        have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ by simp
        simp at h0
      have h13 : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
        have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ by simp
        simp at h1
      have h23 : ({1, 2} : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
        have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ by simp
        simp at h1
      let w : triangleHypergraph.Walk 0 0 :=
        .cons (v := (1 : Fin 3)) {0, 1} he1 (by simp) (by simp) (by decide)
          (.cons (v := (2 : Fin 3)) {1, 2} he2 (by simp) (by simp) (by decide)
            (.single {0, 2} he3 (by simp) (by simp) (by decide)))
      have hw : w.IsCycle := by
        refine ⟨by simp [w], ?_, ?_⟩
        · simp [w]
        · simp [w, h12, h13, h23]
      rw [egirth_def]
      exact iInf_le_of_le 0 (iInf_le_of_le w (iInf_le_of_le hw (by simp [w])))
    · rw [three_le_egirth_iff_isLinear, isLinear_def]
      intro e₁ he₁ e₂ he₂ hne x hx y hy
      rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
      all_goals
        first
        | exact (hne rfl).elim
        | (rcases hx with ⟨rfl | rfl, hx2⟩ <;> rcases hy with ⟨rfl | rfl, hy2⟩ <;> simp_all)

/-- Concrete finite witness on `Fin 4`: the `4`-cycle `C_4` has full vertex set, is `2`-uniform,
is `2`-colorable, and has extended Berge girth `4`. -/
theorem exists_cycleFour_colorability_egirth_witness :
    ∃ H : Hypergraph (Fin 4),
      V(H) = Set.univ ∧ H.IsUniform 2 ∧ H.Colorable 2 ∧ H.egirth = 4 := by
  refine ⟨cycleFourHypergraph, rfl, ?_, ?_, ?_⟩
  · rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
  · let f : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    refine (colorable_iff_exists_isProperColoring (by decide : 1 ≤ 2)).mpr ⟨f, ?_⟩
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · exact ⟨1, by simp, 2, by simp, by decide⟩
    · exact ⟨2, by simp, 3, by simp, by decide⟩
    · exact ⟨3, by simp, 0, by simp, by decide⟩
  · refine le_antisymm ?_ ?_
    · have he1 : ({0, 1} : Set (Fin 4)) ∈ E(cycleFourHypergraph) := Or.inl rfl
      have he2 : ({1, 2} : Set (Fin 4)) ∈ E(cycleFourHypergraph) := Or.inr (Or.inl rfl)
      have he3 : ({2, 3} : Set (Fin 4)) ∈ E(cycleFourHypergraph) := Or.inr (Or.inr (Or.inl rfl))
      have he4 : ({3, 0} : Set (Fin 4)) ∈ E(cycleFourHypergraph) := Or.inr (Or.inr (Or.inr rfl))
      have h12 : ({0, 1} : Set (Fin 4)) ≠ {1, 2} := fun h ↦ by
        have h0 : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
        simp at h0
      have h13 : ({0, 1} : Set (Fin 4)) ≠ {2, 3} := fun h ↦ by
        have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ by simp
        simp at h0
      have h14 : ({0, 1} : Set (Fin 4)) ≠ {3, 0} := fun h ↦ by
        have h1 : (1 : Fin 4) ∈ ({3, 0} : Set (Fin 4)) := h ▸ by simp
        simp at h1
      have h23 : ({1, 2} : Set (Fin 4)) ≠ {2, 3} := fun h ↦ by
        have h1 : (1 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ by simp
        simp at h1
      have h24 : ({1, 2} : Set (Fin 4)) ≠ {3, 0} := fun h ↦ by
        have h1 : (1 : Fin 4) ∈ ({3, 0} : Set (Fin 4)) := h ▸ by simp
        simp at h1
      have h34 : ({2, 3} : Set (Fin 4)) ≠ {3, 0} := fun h ↦ by
        have h2 : (2 : Fin 4) ∈ ({3, 0} : Set (Fin 4)) := h ▸ by simp
        simp at h2
      let w : cycleFourHypergraph.Walk 0 0 :=
        .cons (v := (1 : Fin 4)) {0, 1} he1 (by simp) (by simp) (by decide)
          (.cons (v := (2 : Fin 4)) {1, 2} he2 (by simp) (by simp) (by decide)
            (.cons (v := (3 : Fin 4)) {2, 3} he3 (by simp) (by simp) (by decide)
              (.single {3, 0} he4 (by simp) (by simp) (by decide))))
      have hw : w.IsCycle := by
        refine ⟨by simp [w], ?_, ?_⟩
        · simp [w]
        · simp [w, h12, h13, h14, h23, h24, h34]
      rw [egirth_def]
      exact iInf_le_of_le 0 (iInf_le_of_le w (iInf_le_of_le hw (by simp [w])))
    · change ((4 : ℕ) : ℕ∞) ≤ cycleFourHypergraph.egirth
      rw [le_egirth]
      intro u w hw
      have hlin : cycleFourHypergraph.IsLinear := by
        rw [isLinear_def]
        intro e₁ he₁ e₂ he₂ hne x hx y hy
        rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hne rfl).elim
          | (rcases hx with ⟨rfl | rfl, hx2⟩ <;> rcases hy with ⟨rfl | rfl, hy2⟩ <;> simp_all)
      have h3 : 3 ≤ w.length :=
        le_egirth.mp (three_le_egirth_iff_isLinear.mpr hlin) u w hw
      by_contra hlt
      have hlen : w.length = 3 := by omega
      rcases w with _ | ⟨e₁, he₁, hu₁, hv₁, huv₁,
          _ | ⟨e₂, he₂, hv₂, hz₂, hvz₂,
            _ | ⟨e₃, he₃, hz₃, hu₃, hzu₃, _ | _⟩⟩⟩ <;> simp at hlen
      let f : Fin 4 → Fin 2 := ![0, 1, 0, 1]
      have hf_step : ∀ e ∈ E(cycleFourHypergraph), ∀ x ∈ e, ∀ y ∈ e, x ≠ y → f x ≠ f y := by
        rintro e (rfl | rfl | rfl | rfl) x hx y hy hxy <;>
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [f]
      have h1 := hf_step e₁ he₁ u hu₁ _ hv₁ huv₁
      have h2 := hf_step e₂ he₂ _ hv₂ _ hz₂ hvz₂
      have h3' := hf_step e₃ he₃ _ hz₃ u hu₃ hzu₃
      omega

/-- Concrete finite witness on `Fin 5`: the complete `3`-uniform hypergraph on `5` vertices has
full vertex set, is `3`-uniform, is not `2`-colorable, is `3`-colorable, and has extended Berge
girth `2`. -/
theorem exists_completeThreeUniform_colorability_egirth_witness :
    ∃ H : Hypergraph (Fin 5),
      V(H) = Set.univ ∧ H.IsUniform 3 ∧ ¬ H.Colorable 2 ∧ H.Colorable 3 ∧ H.egirth = 2 := by
  classical
  refine ⟨completeThreeFinFive, rfl, fun e he ↦ ⟨Set.toFinite e, he⟩, ?_, ?_, ?_⟩
  · intro hcol
    obtain ⟨f, hf⟩ := (colorable_iff_exists_isProperColoring (by decide : 1 ≤ 2)).mp hcol
    set S₀ := (Finset.univ : Finset (Fin 5)).filter fun x ↦ f x = 0
    set S₁ := (Finset.univ : Finset (Fin 5)).filter fun x ↦ f x = 1
    have hsum : S₀.card + S₁.card = 5 := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5)))
        (t := (Finset.univ : Finset (Fin 2))) (f := f) fun _ _ ↦ Finset.mem_univ _
      rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] at h
      exact h.symm
    have hex : ∃ T : Finset (Fin 5), T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, f u = f v := by
      by_cases h0 : 3 ≤ S₀.card
      · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq h0
        exact ⟨T, hT3, fun u hu v hv ↦ by
          rw [(Finset.mem_filter.mp (hTS hu)).2, (Finset.mem_filter.mp (hTS hv)).2]⟩
      · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S₁.card)
        exact ⟨T, hT3, fun u hu v hv ↦ by
          rw [(Finset.mem_filter.mp (hTS hu)).2, (Finset.mem_filter.mp (hTS hv)).2]⟩
    obtain ⟨T, hT3, hTmono⟩ := hex
    have hTe : (T : Set (Fin 5)) ∈ E(completeThreeFinFive) := by
      change (T : Set (Fin 5)).ncard = 3
      rw [Set.ncard_coe_finset, hT3]
    obtain ⟨u, hu, v, hv, huv⟩ := hf (T : Set (Fin 5)) hTe
    exact huv (hTmono u hu v hv)
  · let f : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
    refine (colorable_iff_exists_isProperColoring (by decide : 1 ≤ 3)).mpr ⟨f, fun e he ↦ ?_⟩
    by_contra hmono
    push Not at hmono
    have hfin := Set.toFinite e
    have hcard : hfin.toFinset.card = 3 := by
      rw [← Set.ncard_eq_toFinset_card e hfin]
      exact he
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < hfin.toFinset.card)
    have hxe : x ∈ e := hfin.mem_toFinset.mp hx
    have hsub :
        hfin.toFinset ⊆ ({0, 1} : Finset (Fin 5)) ∨
        hfin.toFinset ⊆ ({2, 3} : Finset (Fin 5)) ∨
        hfin.toFinset ⊆ ({4} : Finset (Fin 5)) := by
      have hfx : f x = 0 ∨ f x = 1 ∨ f x = 2 := by fin_cases x <;> simp [f]
      rcases hfx with h0 | h1 | h2
      · left
        intro y hy
        have hfy := (hmono x hxe y (hfin.mem_toFinset.mp hy)).symm.trans h0
        fin_cases y <;> simp_all [f]
      · right; left
        intro y hy
        have hfy := (hmono x hxe y (hfin.mem_toFinset.mp hy)).symm.trans h1
        fin_cases y <;> simp_all [f]
      · right; right
        intro y hy
        have hfy := (hmono x hxe y (hfin.mem_toFinset.mp hy)).symm.trans h2
        fin_cases y <;> simp_all [f]
    rcases hsub with h | h | h
    · have hle := Finset.card_le_card h
      have hc2 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
      omega
    · have hle := Finset.card_le_card h
      have hc2 : ({2, 3} : Finset (Fin 5)).card = 2 := by decide
      omega
    · have hle := Finset.card_le_card h
      have hc1 : ({4} : Finset (Fin 5)).card = 1 := by decide
      omega
  · refine le_antisymm ?_ (two_le_egirth completeThreeFinFive)
    have he1 : ({0, 1, 2} : Set (Fin 5)) ∈ E(completeThreeFinFive) := by
      change ({0, 1, 2} : Set (Fin 5)).ncard = 3
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    have he2 : ({0, 1, 3} : Set (Fin 5)) ∈ E(completeThreeFinFive) := by
      change ({0, 1, 3} : Set (Fin 5)).ncard = 3
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    have hne : ({0, 1, 2} : Set (Fin 5)) ≠ {0, 1, 3} := fun h ↦ by
      have h2 : (2 : Fin 5) ∈ ({0, 1, 3} : Set (Fin 5)) := h ▸ by simp
      simp at h2
    let w : completeThreeFinFive.Walk 0 0 :=
      .cons (v := (1 : Fin 5)) {0, 1, 2} he1 (by simp) (by simp) (by decide)
        (.single {0, 1, 3} he2 (by simp) (by simp) (by decide))
    have hw : w.IsCycle := ⟨le_rfl, by simp [w], by simp [w, hne]⟩
    rw [egirth_def]
    exact iInf_le_of_le 0 (iInf_le_of_le w (iInf_le_of_le hw (by simp [w])))

end NonVacuityWitnesses

end Hypergraph
