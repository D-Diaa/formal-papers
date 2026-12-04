/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.Graph.Orientation.ListAvoiding

import PaperLib.Combinatorics.LasonNullstellensatz
import Mathlib.Data.Rat.Cast.Defs

/-!
# List-Avoiding Orientations of Bipartite Multigraphs

This module proves under standard Lean axioms the bipartite list-avoiding orientation theorem of
Akbari, Dalirrooyfard, Ehsani, Ozeki, and Sherkati (2020) for arbitrary finite bipartite
multigraphs (allowing parallel edges) via the Combinatorial Nullstellensatz
(`PaperLib.Combinatorics.LasonNullstellensatz`) and balanced orientations
(`PaperLib.Combinatorics.Graph.Orientation.ListAvoiding`).

## Main declarations

* `Graph.exists_orientation_isAvoiding_of_isBipartiteWith`: explicit-bipartition form showing that
  every finite multigraph `G` (allowing parallel edges) with bipartition `(A, B)` and every
  vertex-indexed forbidden list `F : V(G) → Finset ℕ` satisfying `2 * (F v).card ≤ G.degree v` for
  all `v ∈ V(G)` admits an `F`-avoiding orientation.
* `Graph.IsBipartite.exists_orientation_isAvoiding`: every finite bipartite multigraph `G`
  (allowing parallel edges) and every vertex-indexed forbidden list `F : V(G) → Finset ℕ`
  satisfying `2 * (F v).card ≤ G.degree v` for all `v ∈ V(G)` admits an `F`-avoiding orientation.
-/

public section

open Finset MvPolynomial Set
open scoped BigOperators Graph

namespace MvPolynomial

/-! ### Squarefree Coefficient of a Product of Affine Linear Forms -/

private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (sup_le_sup_left ih _)

private lemma prod_monomial_single_one {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (h : ι → σ) :
    (∏ i ∈ s, (monomial (Finsupp.single (h i) 1) (1 : R))) =
      monomial (∑ i ∈ s, Finsupp.single (h i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, mul_one]

private lemma finset_sum_finsupp_apply {σ ι : Type*}
    (s : Finset ι) (h : ι → σ →₀ ℕ) (x : σ) :
    (∑ i ∈ s, h i) x = ∑ i ∈ s, h i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma exists_ne_of_not_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι = Fintype.card κ) {f : κ → ι} (hf : ¬ Function.Injective f) :
    ∃ x : ι, ∀ y : κ, f y ≠ x := by
  by_contra! hsurj
  exact hf ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard.symm⟩).injective

private lemma coeff_prod_option_linear_ne_zero {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hcard_eq : Fintype.card κ = Fintype.card ι)
    (c₀ : κ → R) (S : κ → Finset ι) (ε : κ → R)
    (hε : ∀ k : κ, ε k ≠ 0) (Φ : κ ↪ ι) (hΦ : ∀ k : κ, Φ k ∈ S k) :
    let ones : ι →₀ ℕ := ∑ e : ι, Finsupp.single e 1
    (∏ k : κ, (C (c₀ k) + C (ε k) * ∑ e ∈ S k, X e)).coeff ones ≠ 0 := by
  classical
  intro ones
  have hones_apply : ∀ e : ι, ones e = 1 := fun e ↦ by
    rw [finset_sum_finsupp_apply]
    simp [Finsupp.single_apply]
  have hones_deg : ones.degree = Fintype.card ι := by
    rw [map_sum]
    simp
  have hprod :
      ∏ k : κ, (C (c₀ k) + C (ε k) * ∑ e ∈ S k, X e) =
        ∏ k : κ, ∑ o : Option ι,
          Option.elim o (C (c₀ k)) (fun e ↦ if e ∈ S k then C (ε k) * X e else 0) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.mul_sum,
      ← Finset.sum_filter]
    congr 1
    simp
  rw [hprod, Finset.prod_univ_sum, Fintype.piFinset_univ, MvPolynomial.coeff_sum]
  let term : (κ → Option ι) → MvPolynomial ι R := fun f ↦
    ∏ k : κ, Option.elim (f k) (C (c₀ k)) (fun e ↦ if e ∈ S k then C (ε k) * X e else 0)
  let good : (κ → Option ι) → Prop := fun f ↦
    ∃ g : κ → ι, Function.Injective g ∧ (∀ k, g k ∈ S k) ∧ ∀ k, f k = some (g k)
  have hterm_coeff : ∀ f : κ → Option ι,
      (term f).coeff ones = if good f then ∏ k : κ, ε k else 0 := by
    intro f
    split_ifs with hgood
    · obtain ⟨g, hinj, hall, hg⟩ := hgood
      have hfac : ∀ k : κ,
          Option.elim (f k) (C (c₀ k)) (fun e ↦ if e ∈ S k then C (ε k) * X e else 0) =
            C (ε k) * monomial (Finsupp.single (g k) 1) 1 := fun k ↦ by
        rw [hg k]
        simp only [Option.elim_some]
        split_ifs
        · rfl
        · exact absurd (hall k) ‹_›
      have hp_eq : term f =
          C (∏ k : κ, ε k) * monomial (∑ k : κ, Finsupp.single (g k) 1) 1 := by
        dsimp [term]
        simp_rw [hfac, Finset.prod_mul_distrib, map_prod, prod_monomial_single_one]
      have hbij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hcard_eq⟩
      let φ := Equiv.ofBijective g hbij
      have hsum_eq : (∑ k : κ, Finsupp.single (g k) 1) = ones := by
        ext e
        rw [finset_sum_finsupp_apply]
        have hcard1 : (Finset.univ.filter fun x : κ ↦ φ x = e).card = 1 := by
          rw [Finset.card_eq_one]
          exact ⟨φ.symm e, by ext x; simp [Equiv.eq_symm_apply]⟩
        have hsum_phi : (∑ k : κ, (Finsupp.single (φ k) 1) e) = 1 := by
          simp [Finsupp.single_apply, hcard1]
        simpa [φ, hones_apply] using hsum_phi
      rw [hp_eq, hsum_eq, coeff_C_mul, coeff_monomial]
      simp
    · by_contra hne
      by_cases hnone : ∃ k, f k = none
      · obtain ⟨k₀, hk₀⟩ := hnone
        have hp_deg : (term f).totalDegree ≤ Fintype.card κ - 1 := by
          refine (totalDegree_prod_le Finset.univ _).trans ?_
          have hterm : ∀ k ∈ Finset.univ,
              (Option.elim (f k) (C (c₀ k))
                (fun e ↦ if e ∈ S k then C (ε k) * X e else 0)).totalDegree ≤
              if k = k₀ then 0 else 1 := by
            intro k _
            by_cases hk : k = k₀
            · subst hk
              simp [hk₀]
            · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]
              cases hfk : f k with
              | none => simp
              | some e =>
                simp only [Option.elim_some]
                split_ifs
                · exact (totalDegree_mul _ _).trans (by simp)
                · simp
          refine (Finset.sum_le_sum hterm).trans ?_
          have hswap : ∀ k : κ, (if k = k₀ then (0 : ℕ) else 1) = if k ≠ k₀ then 1 else 0 :=
            fun k ↦ by by_cases hk : k = k₀ <;> simp [hk]
          simp_rw [hswap]
          have h1 : (∑ k : κ, if k ≠ k₀ then (1 : ℕ) else 0) =
              ∑ k ∈ Finset.univ.erase k₀, 1 := by
            rw [← Finset.sum_filter]
            congr 1
            ext k
            simp
          rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
            Finset.card_univ, smul_eq_mul, mul_one]
        have hd_le : ones.degree ≤ Fintype.card κ - 1 :=
          (le_totalDegree (mem_support_iff.mpr hne)).trans hp_deg
        dsimp only [ones] at hd_le
        rw [hones_deg, hcard_eq] at hd_le
        have hk0_pos : 0 < Fintype.card ι := hcard_eq ▸ Fintype.card_pos_iff.mpr ⟨k₀⟩
        omega
      · push Not at hnone
        have hex : ∃ g : κ → ι, ∀ k, f k = some (g k) :=
          ⟨fun k ↦ (Option.ne_none_iff_exists'.mp (hnone k)).choose,
           fun k ↦ (Option.ne_none_iff_exists'.mp (hnone k)).choose_spec⟩
        obtain ⟨g, hg⟩ := hex
        by_cases hall : ∀ k, g k ∈ S k
        · have hp_eq : term f =
              C (∏ k : κ, ε k) * monomial (∑ k : κ, Finsupp.single (g k) 1) 1 := by
            have hfac : ∀ k : κ,
                Option.elim (f k) (C (c₀ k)) (fun e ↦ if e ∈ S k then C (ε k) * X e else 0) =
                  C (ε k) * monomial (Finsupp.single (g k) 1) 1 := fun k ↦ by
              rw [hg k]
              simp only [Option.elim_some]
              split_ifs
              · rfl
              · exact absurd (hall k) ‹_›
            dsimp [term]
            simp_rw [hfac, Finset.prod_mul_distrib, map_prod, prod_monomial_single_one]
          rw [hp_eq, coeff_C_mul, coeff_monomial] at hne
          split_ifs at hne with heq
          · have hinj : ¬ Function.Injective g := fun hinj ↦ hgood ⟨g, hinj, hall, hg⟩
            obtain ⟨e₀, he₀⟩ := exists_ne_of_not_injective hcard_eq.symm hinj
            have he0_val := congrArg (fun d : ι →₀ ℕ ↦ d e₀) heq
            rw [finset_sum_finsupp_apply] at he0_val
            simp only [Finsupp.single_apply, hones_apply] at he0_val
            have hsum0 : (∑ x : κ, if g x = e₀ then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (he₀ k h)
            rw [hsum0] at he0_val
            exact one_ne_zero he0_val.symm
          · exact hne (mul_zero _)
        · push Not at hall
          obtain ⟨k₀, hk₀⟩ := hall
          have hpzero : term f = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hg k₀]; simp [hk₀])
          rw [hpzero] at hne
          simp at hne
  change (∑ f : κ → Option ι, (term f).coeff ones) ≠ 0
  have hsum_eq :
      (∑ f : κ → Option ι, (term f).coeff ones) =
        (∏ k : κ, ε k) * ∑ f : κ → Option ι, if good f then (1 : R) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hterm_coeff f]
    split_ifs <;> simp
  rw [hsum_eq]
  have hprod_ne : (∏ k : κ, ε k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hε k
  let f₀ : κ → Option ι := fun k ↦ some (Φ k)
  have hf₀_good : good f₀ := ⟨Φ, Φ.injective, hΦ, fun _ ↦ rfl⟩
  have hsum_pos : (0 : R) < ∑ f : κ → Option ι, if good f then (1 : R) else 0 := by
    have hnonneg : ∀ f : κ → Option ι, (0 : R) ≤ if good f then 1 else 0 := fun f ↦ by
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    have hle : (if good f₀ then (1 : R) else 0) ≤
        ∑ f : κ → Option ι, if good f then (1 : R) else 0 :=
      Finset.single_le_sum (fun f _ ↦ hnonneg f) (Finset.mem_univ f₀)
    split_ifs at hle
    exact lt_of_lt_of_le zero_lt_one hle
  exact mul_ne_zero hprod_ne (ne_of_gt hsum_pos)

end MvPolynomial

/-! ### Bipartite List-Avoiding Orientations (Akbari--Dalirrooyfard--Ehsani--Ozeki--Sherkati) -/

namespace Graph

universe u v

section BipartiteAvoiding

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma isBipartiteWith_not_isLoopAt {A B : Set α} (hbip : G.IsBipartiteWith A B)
    (e : β) (x : α) : ¬ G.IsLink e x x := by
  intro hxx
  rcases hbip.mem_of_isLink hxx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩ <;>
    exact Set.disjoint_left.mp hbip.disjoint hxA hxB

private lemma incEdges_card_eq_degree [Fintype E(G)]
    {A B : Set α} (hbip : G.IsBipartiteWith A B) (o : G.Orientation) (v : V(G)) :
    (by
      classical
      exact (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1).card) = G.degree v.1 := by
  classical
  let incE := Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1
  let outE := Finset.univ.filter fun e : E(G) ↦ o.tail e = v
  let inE := Finset.univ.filter fun e : E(G) ↦ o.head e = v
  have hunion : incE = outE ∪ inE := by
    ext e
    simp only [incE, outE, inE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨w, hvw⟩
      rcases (o.isLink e).eq_and_eq_or_eq_and_eq hvw with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact .inl (Subtype.ext h1)
      · exact .inr (Subtype.ext h2)
    · rintro (ht | hh)
      · exact ht ▸ o.tail_inc e
      · exact hh ▸ o.head_inc e
  have hdisj : Disjoint outE inE := by
    rw [Finset.disjoint_left]
    intro e ht hh
    simp only [outE, inE, Finset.mem_filter, Finset.mem_univ, true_and] at ht hh
    have hlink := o.isLink e
    rw [ht, hh] at hlink
    exact isBipartiteWith_not_isLoopAt hbip e.1 v.1 hlink
  have hout : outE.card = o.outdegree v := by
    rw [o.outdegree_def]
  have hin : inE.card = o.indegree v := by
    rw [o.indegree_def]
  have hdeg := o.indegree_add_outdegree_eq_degree v
  change incE.card = G.degree v.1
  rw [hunion, Finset.card_union_of_disjoint hdisj, hout, hin]
  omega

/-- **Akbari--Dalirrooyfard--Ehsani--Ozeki--Sherkati (2020)** (explicit bipartition form):
every finite bipartite multigraph `G` (allowing parallel edges) with bipartition `(A, B)` and
every forbidden list `F : V(G) → Finset ℕ` with `2 * (F v).card ≤ G.degree v` for all `v ∈ V(G)`
admits an `F`-avoiding orientation. -/
theorem exists_orientation_isAvoiding_of_isBipartiteWith
    [Fintype E(G)] [Finite V(G)] {A B : Set α} (hbip : G.IsBipartiteWith A B)
    (F : V(G) → Finset ℕ) (hF : ∀ v : V(G), 2 * (F v).card ≤ G.degree v) :
    ∃ o : G.Orientation, o.IsAvoiding F := by
  classical
  cases nonempty_fintype V(G)
  let F' : V(G) → Finset ℕ := fun v ↦ (F v).filter (· ≤ G.degree v.1)
  have hF'card : ∀ v : V(G), 2 * (F' v).card ≤ G.degree v.1 := fun v ↦ by
    have hle : (F' v).card ≤ (F v).card := Finset.card_filter_le _ _
    have hv := hF v
    omega
  obtain ⟨o₀, ho₀⟩ := G.exists_orientation_outdegree_mem_Icc_floor_ceil
  have hle_out : ∀ v : V(G), (F' v).card ≤ o₀.outdegree v := fun v ↦ by
    have h1 := hF'card v
    have h2 := (ho₀ v).1
    omega
  let outE : V(G) → Finset E(G) := fun v ↦ Finset.univ.filter fun e : E(G) ↦ o₀.tail e = v
  have hout_card : ∀ v : V(G), (outE v).card = o₀.outdegree v := fun v ↦ by
    rw [o₀.outdegree_def]
  let eOut : ∀ v : V(G), outE v ≃ Fin (o₀.outdegree v) :=
    fun v ↦ Fintype.equivFinOfCardEq (by simp [hout_card v])
  let K := Σ v : V(G), Fin (F' v).card
  let ψ : K ↪ E(G) :=
    { toFun := fun ⟨v, r⟩ ↦
        ((eOut v).symm ⟨r.1, lt_of_lt_of_le r.2 (hle_out v)⟩).1
      inj' := by
        rintro ⟨v₁, r₁⟩ ⟨v₂, r₂⟩ h
        have hm₁ := ((eOut v₁).symm ⟨r₁.1, lt_of_lt_of_le r₁.2 (hle_out v₁)⟩).2
        have hm₂ := ((eOut v₂).symm ⟨r₂.1, lt_of_lt_of_le r₂.2 (hle_out v₂)⟩).2
        have ht₁ : o₀.tail ((eOut v₁).symm ⟨r₁.1, lt_of_lt_of_le r₁.2 (hle_out v₁)⟩).1 = v₁ :=
          (Finset.mem_filter.mp hm₁).2
        have ht₂ : o₀.tail ((eOut v₂).symm ⟨r₂.1, lt_of_lt_of_le r₂.2 (hle_out v₂)⟩).1 = v₂ :=
          (Finset.mem_filter.mp hm₂).2
        have hv : v₁ = v₂ := ht₁.symm.trans ((congrArg o₀.tail h).trans ht₂)
        subst hv
        congr 1
        have hsub : (eOut v₁).symm ⟨r₁.1, lt_of_lt_of_le r₁.2 (hle_out v₁)⟩ =
            (eOut v₁).symm ⟨r₂.1, lt_of_lt_of_le r₂.2 (hle_out v₁)⟩ :=
          Subtype.ext h
        have hfin := (eOut v₁).symm.injective hsub
        exact Fin.ext (Fin.mk.inj hfin) }
  have hK_le : Fintype.card K ≤ Fintype.card E(G) := Fintype.card_le_of_injective ψ ψ.inj'
  let rem := Fintype.card E(G) - Fintype.card K
  let R := Fin rem
  have hcard_KR : Fintype.card (K ⊕ R) = Fintype.card E(G) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  let restE : Finset E(G) := Finset.univ \ Finset.univ.image ψ
  have hrest_card : restE.card = rem := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective Finset.univ ψ.injective, Finset.card_univ]
  let χ : R ≃ restE := Fintype.equivOfCardEq (by simp [R, hrest_card])
  let Φfun : K ⊕ R → E(G) := Sum.elim ψ (fun r ↦ (χ r).1)
  have hΦbij : Function.Bijective Φfun := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, hcard_KR⟩
    rintro (k₁ | r₁) (k₂ | r₂) h
    · exact congrArg Sum.inl (ψ.inj' h)
    · exfalso
      have hm := (Finset.mem_sdiff.mp (χ r₂).2).2
      exact hm (Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, h⟩)
    · exfalso
      have hm := (Finset.mem_sdiff.mp (χ r₁).2).2
      exact hm (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h.symm⟩)
    · exact congrArg Sum.inr (χ.injective (Subtype.ext h))
  let Φ : K ⊕ R ≃ E(G) := Equiv.ofBijective Φfun hΦbij
  let incE : V(G) → Finset E(G) := fun v ↦ Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1
  let ε : K ⊕ R → ℚ := Sum.elim (fun ⟨v, _⟩ ↦ if v.1 ∈ A then 1 else -1) (fun _ ↦ 1)
  let S : K ⊕ R → Finset E(G) := Sum.elim (fun ⟨v, _⟩ ↦ incE v) (fun _ ↦ Finset.univ)
  let g : ∀ v : V(G), Fin (F' v).card → ℕ := fun v r ↦ (F' v).orderEmbOfFin rfl r
  let c₀ : K ⊕ R → ℚ :=
    Sum.elim
      (fun ⟨v, r⟩ ↦
        if v.1 ∈ A then -((g v r : ℕ) : ℚ)
        else (((G.degree v.1 - g v r : ℕ) : ℚ)))
      (fun _ ↦ 0)
  let P : MvPolynomial E(G) ℚ :=
    ∏ k : K ⊕ R, (C (c₀ k) + C (ε k) * ∑ e ∈ S k, X e)
  have hdeg_le : P.totalDegree ≤ Fintype.card E(G) := by
    have h1 : P.totalDegree ≤ ∑ _k : K ⊕ R, (1 : ℕ) := by
      refine (MvPolynomial.totalDegree_prod_le Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc (C (c₀ k) + C (ε k) * ∑ e ∈ S k, X e).totalDegree
        _ ≤ max (C (c₀ k)).totalDegree (C (ε k) * ∑ e ∈ S k, X e).totalDegree :=
          totalDegree_add _ _
        _ ≤ max 0 (0 + 1) := by
          refine max_le (by simp) ((totalDegree_mul _ _).trans ?_)
          have hsum1 : (∑ e ∈ S k, (X e : MvPolynomial E(G) ℚ)).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sum_le _ _).trans (Finset.sup_le fun e _ ↦ by simp)
          simpa using hsum1
        _ = 1 := rfl
    have hcard : (∑ _k : K ⊕ R, (1 : ℕ)) = Fintype.card E(G) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard_KR]
    exact h1.trans_eq hcard
  let ones : E(G) →₀ ℕ := ∑ e : E(G), Finsupp.single e 1
  have hones_apply : ∀ e : E(G), ones e = 1 := fun e ↦ by
    rw [MvPolynomial.finset_sum_finsupp_apply]
    simp [Finsupp.single_apply]
  have hones_deg : ones.degree = Fintype.card E(G) := by
    rw [map_sum]
    simp
  have hcoeff : P.coeff ones ≠ 0 := by
    have hε : ∀ k : K ⊕ R, ε k ≠ 0 := by
      rintro (⟨v, r⟩ | r)
      · dsimp only [ε, Sum.elim_inl]
        split_ifs <;> norm_num
      · dsimp only [ε, Sum.elim_inr]
        norm_num
    have hPhi_mem : ∀ k : K ⊕ R, Φ k ∈ S k := by
      rintro (⟨v, r⟩ | r)
      · change ψ ⟨v, r⟩ ∈ incE v
        have hm := ((eOut v).symm ⟨r.1, lt_of_lt_of_le r.2 (hle_out v)⟩).2
        have ht : o₀.tail (ψ ⟨v, r⟩) = v := (Finset.mem_filter.mp hm).2
        have hinc : G.Inc (ψ ⟨v, r⟩).1 v.1 := by
          simpa [ht] using o₀.tail_inc (ψ ⟨v, r⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
      · exact Finset.mem_univ _
    exact MvPolynomial.coeff_prod_option_linear_ne_zero hcard_KR c₀ S ε hε Φ.toEmbedding hPhi_mem
  have hdeg_eq : P.totalDegree = ones.degree := by
    have hle1 : ones.degree ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr hcoeff)
    exact le_antisymm (hdeg_le.trans_eq hones_deg.symm) hle1
  have hgrid : ∀ e : E(G), ones e < ({0, 1} : Finset ℚ).card := fun e ↦ by
    have h01 : (0 : ℚ) ≠ 1 := zero_ne_one
    rw [Finset.card_pair h01, hones_apply e]
    omega
  obtain ⟨x, hx01, hxP⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq
    hcoeff hdeg_eq (fun _ ↦ ({0, 1} : Finset ℚ)) hgrid
  have hendpoints : ∀ e : E(G),
      ∃ uA uB : V(G), G.IsLink e.1 uA.1 uB.1 ∧ uA.1 ∈ A ∧ uB.1 ∈ B := by
    intro e
    obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet e.2
    rcases hbip.mem_of_isLink huw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    · exact ⟨⟨u, huw.left_mem⟩, ⟨w, huw.right_mem⟩, huw, huA, hwB⟩
    · exact ⟨⟨w, huw.right_mem⟩, ⟨u, huw.left_mem⟩, huw.symm, hwA, huB⟩
  choose uA uB huAB huA_mem huB_mem using hendpoints
  let o : G.Orientation :=
    { tail := fun e ↦ if x e = 1 then uA e else uB e
      head := fun e ↦ if x e = 1 then uB e else uA e
      isLink := fun e ↦ by
        split_ifs
        · exact huAB e
        · exact (huAB e).symm }
  refine ⟨o, (Orientation.isAvoiding_def o F).mpr fun v ↦ ?_⟩
  have hle_deg : o.outdegree v ≤ G.degree v.1 := by
    have := o.indegree_add_outdegree_eq_degree v
    omega
  suffices hnotF' : o.outdegree v ∉ F' v by
    intro hmem
    exact hnotF' (Finset.mem_filter.mpr ⟨hmem, hle_deg⟩)
  intro hmemF'
  obtain ⟨r, hr⟩ : ∃ r : Fin (F' v).card, g v r = o.outdegree v := by
    let idx := (F' v).orderIsoOfFin rfl |>.symm ⟨o.outdegree v, hmemF'⟩
    exact ⟨idx, congrArg Subtype.val ((F' v).orderIsoOfFin rfl |>.apply_symm_apply _)⟩
  have hfac_ne :
      c₀ (Sum.inl ⟨v, r⟩) + ε (Sum.inl ⟨v, r⟩) * ∑ e ∈ incE v, x e ≠ 0 := by
    rw [map_prod] at hxP
    have hmem_univ : (Sum.inl ⟨v, r⟩ : K ⊕ R) ∈ Finset.univ := Finset.mem_univ _
    have hk_ne := Finset.prod_ne_zero_iff.mp hxP (Sum.inl ⟨v, r⟩) hmem_univ
    simpa [S] using hk_ne
  have hx_cases : ∀ e : E(G), x e = 0 ∨ x e = 1 := fun e ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton, or_comm] using hx01 e
  by_cases hvA : v.1 ∈ A
  · have hout_sum : (∑ e ∈ incE v, x e) = (o.outdegree v : ℚ) := by
      have hcard_eq : (o.outdegree v : ℚ) =
          ∑ e ∈ incE v, if o.tail e = v then (1 : ℚ) else 0 := by
        rw [o.outdegree_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
        rw [ite_eq_right_iff]
        intro ht
        exact False.elim (he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ o.tail_inc e⟩))
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hinc : G.Inc e.1 v.1 := (Finset.mem_filter.mp he).2
      have huB_ne : uB e ≠ v := fun h ↦
        Set.disjoint_left.mp hbip.disjoint hvA (h ▸ huB_mem e)
      have huA_eq : uA e = v := by
        obtain ⟨w, hvw⟩ := hinc
        rcases (huAB e).eq_and_eq_or_eq_and_eq hvw with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Subtype.ext h1
        · exact absurd (Subtype.ext h2) huB_ne
      rcases hx_cases e with h0 | h1
      · simp [o, h0, huB_ne]
      · simp [o, h1, huA_eq]
    have hzero : c₀ (Sum.inl ⟨v, r⟩) + ε (Sum.inl ⟨v, r⟩) * ∑ e ∈ incE v, x e = 0 := by
      simp only [c₀, ε, Sum.elim_inl, hout_sum, hr]
      split_ifs
      ring
    exact hfac_ne hzero
  · have hvB : v.1 ∈ B := (hbip.vertexSet_subset v.2).resolve_left hvA
    have hout_sum : (∑ e ∈ incE v, x e) = ((G.degree v.1 - o.outdegree v : ℕ) : ℚ) := by
      have hcard_inc : (incE v).card = G.degree v.1 := incEdges_card_eq_degree hbip o v
      have hcard_out : (∑ e ∈ incE v, (1 - x e)) = (o.outdegree v : ℚ) := by
        have hcard_eq : (o.outdegree v : ℚ) =
            ∑ e ∈ incE v, if o.tail e = v then (1 : ℚ) else 0 := by
          rw [o.outdegree_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
          rw [ite_eq_right_iff]
          intro ht
          exact False.elim (he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ o.tail_inc e⟩))
        rw [hcard_eq]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hinc : G.Inc e.1 v.1 := (Finset.mem_filter.mp he).2
        have huA_ne : uA e ≠ v := fun h ↦
          Set.disjoint_left.mp hbip.disjoint (h ▸ huA_mem e) hvB
        have huB_eq : uB e = v := by
          obtain ⟨w, hvw⟩ := hinc
          rcases (huAB e).eq_and_eq_or_eq_and_eq hvw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (Subtype.ext h1) huA_ne
          · exact Subtype.ext h2
        rcases hx_cases e with h0 | h1
        · simp [o, h0, huB_eq]
        · simp [o, h1, huA_ne]
      have hsum_sub : (∑ e ∈ incE v, (1 - x e)) = (G.degree v.1 : ℚ) - ∑ e ∈ incE v, x e := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_inc]
      rw [Nat.cast_sub hle_deg]
      linarith
    have hzero : c₀ (Sum.inl ⟨v, r⟩) + ε (Sum.inl ⟨v, r⟩) * ∑ e ∈ incE v, x e = 0 := by
      simp only [c₀, ε, Sum.elim_inl, hout_sum, hr]
      split_ifs
      ring
    exact hfac_ne hzero

/-- **Akbari--Dalirrooyfard--Ehsani--Ozeki--Sherkati (2020)**: every finite bipartite multigraph
`G` (allowing parallel edges) and every vertex-indexed forbidden list `F : V(G) → Finset ℕ` with
`2 * (F v).card ≤ G.degree v` for all `v ∈ V(G)` admits an `F`-avoiding orientation. -/
theorem IsBipartite.exists_orientation_isAvoiding
    [Fintype E(G)] [Finite V(G)] (hbip : G.IsBipartite)
    (F : V(G) → Finset ℕ) (hF : ∀ v : V(G), 2 * (F v).card ≤ G.degree v) :
    ∃ o : G.Orientation, o.IsAvoiding F := by
  obtain ⟨A, B, hAB⟩ := (isBipartite_def G).mp hbip
  exact exists_orientation_isAvoiding_of_isBipartiteWith hAB F hF

end BipartiteAvoiding

end Graph
