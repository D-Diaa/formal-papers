module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.HypergraphRegularity.LoebRemoval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Partite Hypergraph Removal Lemma

This module proves the general partite `r`-uniform hypergraph removal lemma (Tao 2006) with
arbitrary (possibly unequal or empty) vertex-class sizes, under standard Lean axioms, by reducing
to the equal-class partite removal lemma `TauCeti.UniformHypergraph.partite_hypergraph_removal` via
a product blow-up and averaging argument (together with a direct product argument for `r = 1`).

## Main declarations

* `TauCeti.UniformHypergraph.partite_removal_heterogeneous`: general partite `r`-uniform removal
  lemma (`1 ≤ r`) for arbitrary finite vertex classes `V : Fin s → Type u` and edge-indexed
  tuple families `H : ∀ e : Finset (Fin s), Finset (∀ i : e, V i)`.
* `TauCeti.UniformHypergraph.IsTransversalCopy`: predicate asserting that a vertex map
  `ψ : Fin s → W` is a homomorphism from `F` to `H` landing in the designated parts `V i`.
* `TauCeti.UniformHypergraph.transversalCopyCount`: number of transversal copies of `F` in `H`
  with respect to a vertex partition `V : Fin s → Finset W`.
* `TauCeti.UniformHypergraph.partite_removal_of_disjoint_parts`: partite `r`-uniform hypergraph
  removal lemma (`1 ≤ r`) for an `r`-uniform hypergraph `H` on a finite vertex type `W` with
  pairwise disjoint vertex classes `V : Fin s → Finset W`.
* `TauCeti.UniformHypergraph.partite_removal_single_edge`: explicit single-edge base case with
  threshold `δ = ε`.
* `TauCeti.UniformHypergraph.partite_removal_zero_eps_false`: sharpness of `0 < ε` for disjoint
  parts.

## References

* T. Tao, *A variant of the hypergraph removal lemma*, J. Combin. Theory Ser. A 113 (2006),
  1257–1280.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

universe u

/-! ### Blow-up and averaging helpers for `partite_removal_heterogeneous` -/

section HeterogeneousHelpers

/-- Exact product-blow-up equivalence `V i × Fin (N / |V i|) ≃ Fin N` when `N = ∏ j, |V j|`. -/
private noncomputable def blowUpEquiv {s : ℕ} (V : Fin s → Type u) [∀ i, Fintype (V i)]
    (i : Fin s) :
    V i × Fin ((∏ j : Fin s, Fintype.card (V j)) / Fintype.card (V i)) ≃
      Fin (∏ j : Fin s, Fintype.card (V j)) := by
  have hdvd : Fintype.card (V i) ∣ ∏ j : Fin s, Fintype.card (V j) :=
    Finset.dvd_prod_of_mem (fun j ↦ Fintype.card (V j)) (Finset.mem_univ i)
  have hmul : Fintype.card (V i) * ((∏ j : Fin s, Fintype.card (V j)) / Fintype.card (V i)) =
      ∏ j : Fin s, Fintype.card (V j) :=
    Nat.mul_div_cancel' hdvd
  exact (Equiv.prodCongr (Fintype.equivFin (V i)) (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr hmul))

/-- Canonical dependent singleton-tuple constructor `V i → (∀ j : ({i} : Finset (Fin s)), V j.1)`
sending `v` to the unique tuple taking value `v` at `i`. -/
private def singletonTuple {s : ℕ} {V : Fin s → Type u} {i : Fin s} (v : V i) :
    ∀ j : ({i} : Finset (Fin s)), V j.1 :=
  fun j ↦ Eq.recOn (Finset.mem_singleton.mp j.2).symm v

@[simp]
private lemma singletonTuple_apply_self {s : ℕ} {V : Fin s → Type u} {i : Fin s} (v : V i) :
    singletonTuple v ⟨i, Finset.mem_singleton_self i⟩ = v :=
  rfl

private lemma eq_singletonTuple {s : ℕ} {V : Fin s → Type u} {i : Fin s}
    (u : ∀ j : ({i} : Finset (Fin s)), V j.1) :
    singletonTuple (u ⟨i, Finset.mem_singleton_self i⟩) = u := by
  funext ⟨j, hj⟩
  have hji : j = i := Finset.mem_singleton.mp hj
  cases hji
  rfl

/-- In the `1`-uniform case (`r = 1`), if every edge `{i}` of `F` has more than `ε * |V i|`
elements in `H {i}`, then the number of partite copies of `F` exceeds `min (ε ^ s) 1 / 2 * ∏ |V i|`.
-/
private lemma partite_removal_heterogeneous_one {s : ℕ}
    (F : UniformHypergraph 1 (Fin s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Fin s → Type u) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
        (H : ∀ e : Finset (Fin s), Finset (∀ i : e, V i)),
        (#(Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
          ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e) : ℝ) ≤
          δ * ∏ i : Fin s, (Fintype.card (V i) : ℝ) →
        ∃ D : ∀ e : Finset (Fin s), Finset (∀ i : e, V i),
          (∀ e ∈ F.edges, D e ⊆ H e) ∧
          (∀ e ∈ F.edges, (#(D e) : ℝ) ≤ ε * ∏ i ∈ e, (Fintype.card (V i) : ℝ)) ∧
          ∀ ψ : ∀ i : Fin s, V i, ¬ ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e \ D e := by
  classical
  have hmin_pos : 0 < min (ε ^ s) 1 := lt_min (pow_pos hε s) zero_lt_one
  refine ⟨min (ε ^ s) 1 / 2, by positivity, fun V _ _ H hcopy ↦ ?_⟩
  have hprod_nonneg : ∀ e : Finset (Fin s), 0 ≤ ε * ∏ i ∈ e, (Fintype.card (V i) : ℝ) :=
    fun e ↦ mul_nonneg hε.le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  by_cases hzero : ∃ i : Fin s, Fintype.card (V i) = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    refine ⟨fun _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _,
      fun e _ ↦ by simpa using hprod_nonneg e, fun ψ _ ↦ ?_⟩
    exact (Fintype.card_eq_zero_iff.mp hi₀).false (ψ i₀)
  push Not at hzero
  have hpos : ∀ i : Fin s, 0 < Fintype.card (V i) := fun i ↦ Nat.pos_of_ne_zero (hzero i)
  by_cases hsmall : ∃ e₀ ∈ F.edges, (#(H e₀) : ℝ) ≤ ε * ∏ i ∈ e₀, (Fintype.card (V i) : ℝ)
  · rcases hsmall with ⟨e₀, he₀, hle⟩
    refine ⟨fun e ↦ if e = e₀ then H e else ∅, ?_, ?_, ?_⟩
    · intro e _
      dsimp only
      split_ifs with h
      · exact Finset.Subset.rfl
      · exact Finset.empty_subset _
    · intro e _
      dsimp only
      split_ifs with h
      · subst h; exact hle
      · simpa using hprod_nonneg e
    · intro ψ hψ
      have hmem := hψ e₀ he₀
      simp at hmem
  -- Otherwise every edge `e ∈ F.edges` has density strictly greater than `ε`.
  push Not at hsmall
  let A : ∀ i : Fin s, Finset (V i) := fun i ↦
    if ({i} : Finset (Fin s)) ∈ F.edges then
      Finset.univ.filter fun v : V i ↦ singletonTuple v ∈ H {i}
    else
      Finset.univ
  have hA_card : ∀ i : Fin s,
      min ε 1 * (Fintype.card (V i) : ℝ) < (#(A i) : ℝ) ∨
        (#(A i) : ℝ) = (Fintype.card (V i) : ℝ) := by
    intro i
    dsimp [A]
    split_ifs with hi
    · left
      have hbij : #(Finset.univ.filter fun v : V i ↦ singletonTuple v ∈ H {i}) = #(H {i}) := by
        refine Finset.card_bij (fun v _ ↦ singletonTuple v) ?_ ?_ ?_
        · intro v hv
          exact (Finset.mem_filter.mp hv).2
        · intro v₁ _ v₂ _ heq
          have hval := congrFun heq ⟨i, Finset.mem_singleton_self i⟩
          simpa using hval
        · intro u hu
          refine ⟨u ⟨i, Finset.mem_singleton_self i⟩, ?_, eq_singletonTuple u⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rwa [eq_singletonTuple u]
      rw [hbij]
      have hgt := hsmall {i} hi
      rw [Finset.prod_singleton] at hgt
      calc min ε 1 * (Fintype.card (V i) : ℝ)
          ≤ ε * (Fintype.card (V i) : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
        _ < (#(H {i}) : ℝ) := hgt
    · right
      simp
  have hA_ge : ∀ i : Fin s, min ε 1 * (Fintype.card (V i) : ℝ) ≤ (#(A i) : ℝ) := by
    intro i
    rcases hA_card i with hlt | heq
    · exact hlt.le
    · rw [heq]
      have hmin : min ε 1 ≤ 1 := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (V i))]
  have hcopy_eq : #(Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
        ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e) =
      ∏ i : Fin s, #(A i) := by
    rw [← Fintype.card_piFinset]
    congr 1
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hψ i
      dsimp [A]
      split_ifs with hi
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmem := hψ {i} hi
        have heq_t : singletonTuple (ψ i) = (fun j : ({i} : Finset (Fin s)) ↦ ψ j.1) :=
          eq_singletonTuple (fun j : ({i} : Finset (Fin s)) ↦ ψ j.1)
        rwa [heq_t]
      · exact Finset.mem_univ _
    · intro hψ e he
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (F.edge_card e he)
      have hi := hψ i
      dsimp [A] at hi
      simp only [he, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have heq_t : singletonTuple (ψ i) = (fun j : ({i} : Finset (Fin s)) ↦ ψ j.1) :=
        eq_singletonTuple (fun j : ({i} : Finset (Fin s)) ↦ ψ j.1)
      rwa [← heq_t]
  have hprod_pos : (0 : ℝ) < ∏ i : Fin s, (Fintype.card (V i) : ℝ) :=
    Finset.prod_pos fun i _ ↦ by exact_mod_cast hpos i
  have hprod_ge : (min ε 1) ^ s * ∏ i : Fin s, (Fintype.card (V i) : ℝ) ≤
      (#(Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
        ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e) : ℝ) := by
    rw [hcopy_eq, Nat.cast_prod]
    calc (min ε 1) ^ s * ∏ i : Fin s, (Fintype.card (V i) : ℝ)
        = (∏ _i : Fin s, min ε 1) * ∏ i : Fin s, (Fintype.card (V i) : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ i : Fin s, (min ε 1 * (Fintype.card (V i) : ℝ)) := by
            rw [Finset.prod_mul_distrib]
      _ ≤ ∏ i : Fin s, (#(A i) : ℝ) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ hA_ge i)
            have hmin1_pos : 0 < min ε 1 := lt_min hε zero_lt_one
            positivity
  have hmin_pow_le : min (ε ^ s) 1 ≤ (min ε 1) ^ s := by
    by_cases hε1 : ε ≤ 1
    · rw [min_eq_left hε1, min_eq_left (pow_le_one₀ hε.le hε1)]
    · push Not at hε1
      rw [min_eq_right hε1.le, one_pow]
      exact min_le_right _ _
  have hlt : min (ε ^ s) 1 / 2 * ∏ i : Fin s, (Fintype.card (V i) : ℝ) <
      (min ε 1) ^ s * ∏ i : Fin s, (Fintype.card (V i) : ℝ) := by
    refine mul_lt_mul_of_pos_right ?_ hprod_pos
    linarith
  linarith [hcopy, hprod_ge, hlt]

/-- Double-counting identity for shift-sliced deletions in the product blow-up. -/
private lemma sum_shift_slice_card_eq {s N : ℕ} {V : Fin s → Type u}
    [∀ i, DecidableEq (V i)]
    {q : Fin s → ℕ} (eEquiv : ∀ i : Fin s, V i × Fin (q i) ≃ Fin N)
    (H : ∀ e : Finset (Fin s), Finset (∀ i : e, V i))
    (H'_b : ∀ e : Finset (Fin s), Finset (e → Fin N))
    (e : Finset (Fin s)) :
    let H_b : Finset (e → Fin N) :=
      Finset.univ.filter fun u : e → Fin N ↦ (fun i : e ↦ ((eEquiv i.1).symm (u i)).1) ∈ H e
    ∑ a : (∀ i : Fin s, Fin (q i)),
        #((H e).filter fun u ↦ (fun i : e ↦ eEquiv i.1 (u i, a i.1)) ∈ H_b \ H'_b e) =
      (∏ i ∈ eᶜ, q i) * #(H_b \ H'_b e) := by
  classical
  intro H_b
  let ec : Finset (Fin s) := eᶜ
  rw [← Finset.card_sigma]
  have hcard_rhs : (∏ i ∈ ec, q i) * #(H_b \ H'_b e) =
      #((Finset.univ : Finset (∀ i : ec, Fin (q i.1))) ×ˢ (H_b \ H'_b e)) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_pi]
    simp [Finset.prod_attach]
  rw [hcard_rhs]
  refine Finset.card_bij
    (fun (p : Σ _ : (∀ i : Fin s, Fin (q i)), (∀ i : e, V i)) _ ↦
      (fun i : ec ↦ p.1 i.1, fun i : e ↦ eEquiv i.1 (p.2 i, p.1 i.1))) ?_ ?_ ?_
  · intro ⟨a, u⟩ hp
    have hu := (Finset.mem_sigma.mp hp).2
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  · intro ⟨a₁, u₁⟩ _ ⟨a₂, u₂⟩ _ heq
    have h1 : (fun i : ec ↦ a₁ i.1) = (fun i : ec ↦ a₂ i.1) := congrArg Prod.fst heq
    have h2 : (fun i : e ↦ eEquiv i.1 (u₁ i, a₁ i.1)) =
        (fun i : e ↦ eEquiv i.1 (u₂ i, a₂ i.1)) := congrArg Prod.snd heq
    have ha : a₁ = a₂ := by
      funext i
      by_cases hi : i ∈ e
      · have hpair := (eEquiv i).injective (congrFun h2 ⟨i, hi⟩)
        exact congrArg Prod.snd hpair
      · exact congrFun h1 ⟨i, Finset.mem_compl.mpr hi⟩
    subst ha
    congr 1
    funext ⟨i, hi⟩
    have hpair := (eEquiv i).injective (congrFun h2 ⟨i, hi⟩)
    exact congrArg Prod.fst hpair
  · intro ⟨b, w⟩ hbw
    have hw := (Finset.mem_product.mp hbw).2
    have hw_Hb : w ∈ H_b := (Finset.mem_sdiff.mp hw).1
    let a : ∀ i : Fin s, Fin (q i) := fun i ↦
      if hi : i ∈ e then ((eEquiv i).symm (w ⟨i, hi⟩)).2
      else b ⟨i, Finset.mem_compl.mpr hi⟩
    let u : ∀ i : e, V i := fun i ↦ ((eEquiv i.1).symm (w i)).1
    refine ⟨⟨a, u⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw_Hb).2, ?_⟩
      convert hw using 1
      funext ⟨i, hi⟩
      simp [a, u, hi]
    · apply Prod.ext
      · funext ⟨i, hi⟩
        have hnot : i ∉ e := Finset.mem_compl.mp hi
        simp [a, hnot]
      · funext ⟨i, hi⟩
        simp [a, u, hi]

end HeterogeneousHelpers

/-! ### General partite removal lemma (tuple-family form) -/

/-- **General Partite `r`-Uniform Hypergraph Removal Lemma (tuple-family form)**: for every
`1 ≤ r`, every `r`-uniform pattern `F` on `Fin s` with at least one edge, and every `ε > 0`, there
exists `δ > 0` such that for any finite vertex classes `V : Fin s → Type u` (of arbitrary,
possibly unequal or zero cardinalities) and any family `H` of `e`-indexed tuples, if `H` contains
at most `δ * ∏ i, |V i|` partite copies of `F`, then one can delete subsets `D e ⊆ H e` of size at
most `ε * ∏ i ∈ e, |V i|` for each `e ∈ F.edges` so that `H \ D` contains no partite copies of
`F`. -/
theorem partite_removal_heterogeneous {r s : ℕ} (hr : 1 ≤ r)
    (F : UniformHypergraph r (Fin s)) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Fin s → Type u) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
        (H : ∀ e : Finset (Fin s), Finset (∀ i : e, V i)),
        (#(Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
          ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e) : ℝ) ≤
          δ * ∏ i : Fin s, (Fintype.card (V i) : ℝ) →
        ∃ D : ∀ e : Finset (Fin s), Finset (∀ i : e, V i),
          (∀ e ∈ F.edges, D e ⊆ H e) ∧
          (∀ e ∈ F.edges, (#(D e) : ℝ) ≤ ε * ∏ i ∈ e, (Fintype.card (V i) : ℝ)) ∧
          ∀ ψ : ∀ i : Fin s, V i, ¬ ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e \ D e := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact partite_removal_heterogeneous_one F hε
  obtain ⟨δ, hδ, hrem⟩ :=
    partite_hypergraph_removal hr2 F.edges F.edge_card hF hε
  refine ⟨δ, hδ, fun V _ _ H hcopy ↦ ?_⟩
  have hprod_nonneg : ∀ e : Finset (Fin s), 0 ≤ ε * ∏ i ∈ e, (Fintype.card (V i) : ℝ) :=
    fun e ↦ mul_nonneg hε.le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  by_cases hzero : ∃ i : Fin s, Fintype.card (V i) = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    refine ⟨fun _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _,
      fun e _ ↦ by simpa using hprod_nonneg e, fun ψ _ ↦ ?_⟩
    exact (Fintype.card_eq_zero_iff.mp hi₀).false (ψ i₀)
  push Not at hzero
  have hpos : ∀ i : Fin s, 0 < Fintype.card (V i) := fun i ↦ Nat.pos_of_ne_zero (hzero i)
  -- Blow up every vertex class `V i` to uniform size `N = ∏ j, |V j|`.
  let N : ℕ := ∏ j : Fin s, Fintype.card (V j)
  have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ hpos j
  let q : Fin s → ℕ := fun i ↦ N / Fintype.card (V i)
  have hmul : ∀ i : Fin s, Fintype.card (V i) * q i = N := fun i ↦
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun j ↦ Fintype.card (V j)) (Finset.mem_univ i))
  have hq_pos : ∀ i : Fin s, 0 < q i := fun i ↦ by
    have := hmul i
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at this
    omega
  let eEquiv : ∀ i : Fin s, V i × Fin (q i) ≃ Fin N := fun i ↦ blowUpEquiv V i
  let H_b : ∀ e : Finset (Fin s), Finset (e → Fin N) := fun e ↦
    Finset.univ.filter fun u : e → Fin N ↦ (fun i : e ↦ ((eEquiv i.1).symm (u i)).1) ∈ H e
  -- Step 1: Count partite copies in the blow-up `H_b`.
  have hcopy_b_nat :
      ∀ (dp : DecidablePred fun x : Fin s → Fin N ↦ ∀ S ∈ F.edges, (fun i : S ↦ x i.1) ∈ H_b S),
      #(@Finset.filter _ _ dp Finset.univ) =
        #(Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
          ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e) * ∏ i : Fin s, q i := fun dp ↦ by
    let S_orig := Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
      ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e
    have hcard_prod : #(S_orig ×ˢ (Finset.univ : Finset (∀ i : Fin s, Fin (q i)))) =
        #S_orig * ∏ i : Fin s, q i := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_pi]
      simp
    rw [← hcard_prod]
    symm
    refine Finset.card_bij
      (fun (p : (∀ i : Fin s, V i) × (∀ i : Fin s, Fin (q i))) _ ↦
        fun i : Fin s ↦ eEquiv i (p.1 i, p.2 i)) ?_ ?_ ?_
    · intro ⟨ψ, a⟩ hp
      have hψ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      refine (@Finset.mem_filter _ _ dp Finset.univ _).mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using hψ e he
    · intro ⟨ψ₁, a₁⟩ _ ⟨ψ₂, a₂⟩ _ heq
      apply Prod.ext
      · funext i
        exact congrArg Prod.fst ((eEquiv i).injective (congrFun heq i))
      · funext i
        exact congrArg Prod.snd ((eEquiv i).injective (congrFun heq i))
    · intro x hx
      have hx' := ((@Finset.mem_filter _ _ dp Finset.univ x).mp hx).2
      refine ⟨(fun i ↦ ((eEquiv i).symm (x i)).1, fun i ↦ ((eEquiv i).symm (x i)).2), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
        exact (Finset.mem_filter.mp (hx' e he)).2
      · funext i
        simp
  have hcopy_b :
      ∀ (dp : DecidablePred fun x : Fin s → Fin N ↦ ∀ S ∈ F.edges, (fun i : S ↦ x i.1) ∈ H_b S),
      (#(@Finset.filter _ _ dp Finset.univ) : ℝ) ≤ δ * (N : ℝ) ^ s := fun dp ↦ by
    rw [hcopy_b_nat dp, Nat.cast_mul, Nat.cast_prod]
    have hprod_N : (∏ i : Fin s, (Fintype.card (V i) : ℝ)) * (∏ i : Fin s, (q i : ℝ)) =
        (N : ℝ) ^ s := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ i : Fin s, (Fintype.card (V i) : ℝ) * (q i : ℝ) = (N : ℝ) := fun i ↦ by
        exact_mod_cast hmul i
      simp [hterm]
    calc (#(Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
              ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e) : ℝ) * ∏ i : Fin s, (q i : ℝ)
        ≤ (δ * ∏ i : Fin s, (Fintype.card (V i) : ℝ)) * ∏ i : Fin s, (q i : ℝ) :=
          mul_le_mul_of_nonneg_right hcopy (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ = δ * ((∏ i : Fin s, (Fintype.card (V i) : ℝ)) * ∏ i : Fin s, (q i : ℝ)) := by ring
      _ = δ * (N : ℝ) ^ s := by rw [hprod_N]
  -- Step 2: Apply equal-class partite hypergraph removal to `H_b`.
  obtain ⟨H'_b, _hH'_sub, hH'_dens, hH'_free⟩ := hrem N hN_pos H_b (hcopy_b _)
  -- Step 3: For each shift `a : ∀ i, Fin (q i)`, define the slice deletion `D_a`.
  let D_a : (∀ i : Fin s, Fin (q i)) → ∀ e : Finset (Fin s), Finset (∀ i : e, V i) :=
    fun a e ↦ (H e).filter fun u ↦ (fun i : e ↦ eEquiv i.1 (u i, a i.1)) ∈ H_b e \ H'_b e
  have hDa_free : ∀ (a : ∀ i : Fin s, Fin (q i)) (ψ : ∀ i : Fin s, V i),
      ¬ ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ H e \ D_a a e := by
    intro a ψ hψ
    apply hH'_free (fun i ↦ eEquiv i (ψ i, a i))
    intro e he
    have hmem := Finset.mem_sdiff.mp (hψ e he)
    have hHb : (fun i : e ↦ eEquiv i.1 (ψ i.1, a i.1)) ∈ H_b e := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using hmem.1
    by_contra hnot
    exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, Finset.mem_sdiff.mpr ⟨hHb, hnot⟩⟩)
  -- Step 4: Average the total normalized deletion weight over all shifts `a`.
  let Q : ℝ := ∏ i : Fin s, (q i : ℝ)
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ by exact_mod_cast hq_pos i
  let wt : (∀ i : Fin s, Fin (q i)) → ℝ := fun a ↦
    ∑ e ∈ F.edges, (#(D_a a e) : ℝ) / ∏ i ∈ e, (Fintype.card (V i) : ℝ)
  have hsum_wt : ∑ a : (∀ i : Fin s, Fin (q i)), wt a ≤ Q * ε := by
    have hterm : ∀ e ∈ F.edges,
        (∑ a : (∀ i : Fin s, Fin (q i)),
          (#(D_a a e) : ℝ) / ∏ i ∈ e, (Fintype.card (V i) : ℝ)) =
          Q * ((#(H_b e \ H'_b e) : ℝ) / (N : ℝ) ^ r) := by
      intro e he
      rw [← Finset.sum_div]
      have hcast : (∑ a : (∀ i : Fin s, Fin (q i)), (#(D_a a e) : ℝ)) =
          (∏ i ∈ eᶜ, (q i : ℝ)) * (#(H_b e \ H'_b e) : ℝ) := by
        exact_mod_cast sum_shift_slice_card_eq eEquiv H H'_b e
      rw [hcast]
      have hQ_split : Q = (∏ i ∈ e, (q i : ℝ)) * (∏ i ∈ eᶜ, (q i : ℝ)) := by
        dsimp [Q]
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      have hNe : (∏ i ∈ e, (Fintype.card (V i) : ℝ)) * (∏ i ∈ e, (q i : ℝ)) = (N : ℝ) ^ r := by
        rw [← Finset.prod_mul_distrib]
        have hmulR : ∀ i ∈ e, (Fintype.card (V i) : ℝ) * (q i : ℝ) = (N : ℝ) := fun i _ ↦ by
          exact_mod_cast hmul i
        rw [Finset.prod_congr rfl hmulR, Finset.prod_const, F.edge_card e he]
      have hV_pos : (0 : ℝ) < ∏ i ∈ e, (Fintype.card (V i) : ℝ) :=
        Finset.prod_pos fun i _ ↦ by exact_mod_cast hpos i
      have hqe_pos : (0 : ℝ) < ∏ i ∈ e, (q i : ℝ) :=
        Finset.prod_pos fun i _ ↦ by exact_mod_cast hq_pos i
      rw [hQ_split, ← hNe]
      field_simp [hV_pos.ne', hqe_pos.ne']
    calc ∑ a : (∀ i : Fin s, Fin (q i)), wt a
        = ∑ e ∈ F.edges, ∑ a : (∀ i : Fin s, Fin (q i)),
            (#(D_a a e) : ℝ) / ∏ i ∈ e, (Fintype.card (V i) : ℝ) := by
          dsimp [wt]
          rw [Finset.sum_comm]
      _ = ∑ e ∈ F.edges, Q * ((#(H_b e \ H'_b e) : ℝ) / (N : ℝ) ^ r) :=
          Finset.sum_congr rfl hterm
      _ = Q * ∑ e ∈ F.edges, (#(H_b e \ H'_b e) : ℝ) / (N : ℝ) ^ r := by
          rw [← Finset.mul_sum]
      _ ≤ Q * ε := mul_le_mul_of_nonneg_left hH'_dens hQ_pos.le
  -- Pigeonhole: some shift `a₀` satisfies `wt a₀ ≤ ε`.
  have hshift : ∃ a₀ : (∀ i : Fin s, Fin (q i)), wt a₀ ≤ ε := by
    by_contra hnone
    push Not at hnone
    have hcard_univ : (#(Finset.univ : Finset (∀ i : Fin s, Fin (q i))) : ℝ) = Q := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp [Q]
    have hne_univ : (Finset.univ : Finset (∀ i : Fin s, Fin (q i))).Nonempty :=
      ⟨fun i ↦ ⟨0, hq_pos i⟩, Finset.mem_univ _⟩
    have hgt : Q * ε < ∑ a : (∀ i : Fin s, Fin (q i)), wt a := by
      calc Q * ε = ∑ _a : (∀ i : Fin s, Fin (q i)), ε := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_univ]
        _ < ∑ a : (∀ i : Fin s, Fin (q i)), wt a :=
              Finset.sum_lt_sum_of_nonempty hne_univ fun a _ ↦ hnone a
    linarith [hsum_wt, hgt]
  rcases hshift with ⟨a₀, ha₀⟩
  refine ⟨D_a a₀, fun e _ ↦ Finset.filter_subset _ _, ?_, hDa_free a₀⟩
  intro e he
  have hVe_pos : (0 : ℝ) < ∏ i ∈ e, (Fintype.card (V i) : ℝ) :=
    Finset.prod_pos fun i _ ↦ by exact_mod_cast hpos i
  have hterm_le : (#(D_a a₀ e) : ℝ) / ∏ i ∈ e, (Fintype.card (V i) : ℝ) ≤ wt a₀ :=
    Finset.single_le_sum (f := fun e' ↦ (#(D_a a₀ e') : ℝ) /
      ∏ i ∈ e', (Fintype.card (V i) : ℝ))
      (fun e' _ ↦ div_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) he
  exact (div_le_iff₀ hVe_pos).mp (hterm_le.trans ha₀)

/-! ### Transversal copies and partitioned hypergraph removal -/

section TransversalCopies

variable {r s : ℕ} {W : Type u} [DecidableEq W]

/-- A vertex map `ψ : Fin s → W` is a **transversal copy** of an `r`-uniform hypergraph `F` on
`Fin s` in an `r`-uniform hypergraph `H` on `W` with respect to parts `V : Fin s → Finset W` when
`ψ i ∈ V i` for every `i : Fin s` and `ψ` is a hypergraph homomorphism from `F` to `H`. -/
def IsTransversalCopy (F : UniformHypergraph r (Fin s)) (H : UniformHypergraph r W)
    (V : Fin s → Finset W) (ψ : Fin s → W) : Prop :=
  (∀ i, ψ i ∈ V i) ∧ F.IsHom H ψ

/-- Definitional formula for `IsTransversalCopy`. -/
theorem isTransversalCopy_def (F : UniformHypergraph r (Fin s)) (H : UniformHypergraph r W)
    (V : Fin s → Finset W) (ψ : Fin s → W) :
    IsTransversalCopy F H V ψ = ((∀ i, ψ i ∈ V i) ∧ F.IsHom H ψ) := by
  rfl

/-- Logical characterization of `IsTransversalCopy`. -/
@[simp]
theorem isTransversalCopy_iff {F : UniformHypergraph r (Fin s)} {H : UniformHypergraph r W}
    {V : Fin s → Finset W} {ψ : Fin s → W} :
    IsTransversalCopy F H V ψ ↔ (∀ i, ψ i ∈ V i) ∧ F.IsHom H ψ :=
  Iff.rfl

/-- Decidability of `IsTransversalCopy` on finite index sets. -/
instance instDecidablePredIsTransversalCopy (F : UniformHypergraph r (Fin s))
    (H : UniformHypergraph r W) (V : Fin s → Finset W) :
    DecidablePred (IsTransversalCopy F H V) :=
  fun _ ↦ decidable_of_iff' _ isTransversalCopy_iff

/-- A transversal copy into `H` remains a transversal copy into any hypergraph with more edges. -/
theorem IsTransversalCopy.mono_right {F : UniformHypergraph r (Fin s)}
    {H H' : UniformHypergraph r W} {V : Fin s → Finset W} {ψ : Fin s → W}
    (h : IsTransversalCopy F H V ψ) (hsub : H.edges ⊆ H'.edges) :
    IsTransversalCopy F H' V ψ :=
  ⟨h.1, h.2.mono_right hsub⟩

/-- The number of transversal copies of `F` in `H` with respect to vertex classes
`V : Fin s → Finset W`. -/
def transversalCopyCount [Fintype W] (F : UniformHypergraph r (Fin s))
    (H : UniformHypergraph r W) (V : Fin s → Finset W) : ℕ :=
  #(Finset.univ.filter (IsTransversalCopy F H V))

/-- Definitional formula for `transversalCopyCount`. -/
theorem transversalCopyCount_def [Fintype W] (F : UniformHypergraph r (Fin s))
    (H : UniformHypergraph r W) (V : Fin s → Finset W) :
    transversalCopyCount F H V = #(Finset.univ.filter (IsTransversalCopy F H V)) := by
  rfl

/-- `transversalCopyCount` vanishes iff there is no transversal copy. -/
@[simp]
theorem transversalCopyCount_eq_zero_iff [Fintype W] {F : UniformHypergraph r (Fin s)}
    {H : UniformHypergraph r W} {V : Fin s → Finset W} :
    transversalCopyCount F H V = 0 ↔ ∀ ψ : Fin s → W, ¬ IsTransversalCopy F H V ψ := by
  simp [transversalCopyCount_def, Finset.filter_eq_empty_iff]

/-- Adding edges to `H` can only increase `transversalCopyCount`. -/
theorem transversalCopyCount_mono_right [Fintype W] {F : UniformHypergraph r (Fin s)}
    {H H' : UniformHypergraph r W} {V : Fin s → Finset W} (hsub : H.edges ⊆ H'.edges) :
    transversalCopyCount F H V ≤ transversalCopyCount F H' V := by
  rw [transversalCopyCount_def, transversalCopyCount_def]
  exact Finset.card_le_card fun ψ hψ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.mono_right hsub⟩

end TransversalCopies

/-! ### Helpers for `partite_removal_of_disjoint_parts` -/

section DisjointPartsHelpers

/-- Image of a dependent vertex-class tuple `u : ∀ i : e, {w : W // w ∈ V i.1}` as a `Finset W`. -/
private def tupleImage {s : ℕ} {W : Type u} [DecidableEq W]
    (V : Fin s → Finset W) (e : Finset (Fin s))
    (u : ∀ i : e, {w : W // w ∈ V i.1}) : Finset W :=
  e.attach.image fun i ↦ (u i).1

private lemma mem_tupleImage_iff {s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} {e : Finset (Fin s)}
    {u : ∀ i : e, {w : W // w ∈ V i.1}} {w : W} :
    w ∈ tupleImage V e u ↔ ∃ (i : Fin s) (hi : i ∈ e), (u ⟨i, hi⟩).1 = w := by
  simp only [tupleImage, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]

private lemma tupleImage_restrict {s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} (e : Finset (Fin s)) (ψ : Fin s → W)
    (hψ : ∀ i, ψ i ∈ V i) :
    tupleImage V e (fun i : e ↦ ⟨ψ i.1, hψ i.1⟩) = e.image ψ := by
  ext w
  rw [mem_tupleImage_iff, Finset.mem_image]
  exact ⟨fun ⟨i, hi, hw⟩ ↦ ⟨i, hi, hw⟩, fun ⟨i, hi, hw⟩ ↦ ⟨i, hi, hw⟩⟩

/-- For pairwise disjoint parts `V : Fin s → Finset W` and an edge `e : Finset (Fin s)`, a tuple
`u : ∀ i : e, {w : W // w ∈ V i.1}` is uniquely determined by `tupleImage V e u`. -/
private lemma tupleImage_injective {s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (e : Finset (Fin s)) :
    Function.Injective (tupleImage V e) := by
  intro u₁ u₂ heq
  funext ⟨i, hi⟩
  have hmem : (u₁ ⟨i, hi⟩).1 ∈ tupleImage V e u₂ := by
    rw [← heq, mem_tupleImage_iff]
    exact ⟨i, hi, rfl⟩
  rcases mem_tupleImage_iff.mp hmem with ⟨j, hj, hval⟩
  have hij : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (u₂ ⟨j, hj⟩).2 (hval ▸ (u₁ ⟨i, hi⟩).2)
  subst hij
  exact Subtype.ext hval.symm

/-- Edge-indexed tuple family on subtypes `{w : W // w ∈ V i}` induced by `H.edges`. -/
private def tupEdges {r s : ℕ} {W : Type u} [DecidableEq W]
    (V : Fin s → Finset W) (H : UniformHypergraph r W)
    (e : Finset (Fin s)) : Finset (∀ i : e, {w : W // w ∈ V i.1}) :=
  Finset.univ.filter fun u ↦ tupleImage V e u ∈ H.edges

private lemma mem_tupEdges_iff {r s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} {H : UniformHypergraph r W}
    {e : Finset (Fin s)} {u : ∀ i : e, {w : W // w ∈ V i.1}} :
    u ∈ tupEdges V H e ↔ tupleImage V e u ∈ H.edges := by
  simp [tupEdges]

/-- Bijection between partite tuple copies on subtypes `{w : W // w ∈ V i}` and transversal copies
in `H` (polymorphic in the `DecidablePred` instance for `Finset.filter`). -/
private lemma card_tuple_copies_eq_transversalCopyCount {r s : ℕ}
    {W : Type u} [Fintype W] [DecidableEq W]
    (F : UniformHypergraph r (Fin s)) (H : UniformHypergraph r W)
    (V : Fin s → Finset W)
    (dp : DecidablePred fun ψ : ∀ i : Fin s, {w : W // w ∈ V i} ↦
      ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ tupEdges V H e) :
    #(@Finset.filter _ _ dp Finset.univ) = transversalCopyCount F H V := by
  rw [transversalCopyCount_def]
  refine Finset.card_bij (fun ψ _ ↦ fun i : Fin s ↦ (ψ i).1) ?_ ?_ ?_
  · intro ψ hψ
    have hψ' := ((@Finset.mem_filter _ _ dp Finset.univ ψ).mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isTransversalCopy_iff, isHom_iff]
    refine ⟨fun i ↦ (ψ i).2, fun e he ↦ ?_⟩
    have hmem := mem_tupEdges_iff.mp (hψ' e he)
    rwa [tupleImage_restrict e (fun i ↦ (ψ i).1) (fun i ↦ (ψ i).2)] at hmem
  · intro ψ₁ _ ψ₂ _ heq
    funext i
    exact Subtype.ext (congrFun heq i)
  · intro φ hφ
    have htc := (Finset.mem_filter.mp hφ).2
    rw [isTransversalCopy_iff, isHom_iff] at htc
    rcases htc with ⟨hmemV, hhom⟩
    refine ⟨fun i ↦ ⟨φ i, hmemV i⟩, ?_, rfl⟩
    refine (@Finset.mem_filter _ _ dp Finset.univ _).mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
    rw [mem_tupEdges_iff, tupleImage_restrict e φ hmemV]
    exact hhom e he

/-- Extraction of hyperedge subset `E' ⊆ H.edges` from tuple deletions `D` on subtypes. -/
private def deletedHyperedges {s : ℕ} {W : Type u} [DecidableEq W]
    (F_edges : Finset (Finset (Fin s))) (V : Fin s → Finset W)
    (D : ∀ e : Finset (Fin s), Finset (∀ i : e, {w : W // w ∈ V i.1})) :
    Finset (Finset W) :=
  F_edges.biUnion fun e ↦ (D e).image (tupleImage V e)

private lemma deletedHyperedges_subset {r s : ℕ} {W : Type u} [DecidableEq W]
    {F : UniformHypergraph r (Fin s)} {H : UniformHypergraph r W} {V : Fin s → Finset W}
    {D : ∀ e : Finset (Fin s), Finset (∀ i : e, {w : W // w ∈ V i.1})}
    (hD_sub : ∀ e ∈ F.edges, D e ⊆ tupEdges V H e) :
    deletedHyperedges F.edges V D ⊆ H.edges := by
  intro f hf
  rcases Finset.mem_biUnion.mp hf with ⟨e, he, hf'⟩
  rcases Finset.mem_image.mp hf' with ⟨u, hu, rfl⟩
  exact mem_tupEdges_iff.mp (hD_sub e he hu)

private lemma deletedHyperedges_filter_eq {r s : ℕ} {W : Type u} [DecidableEq W]
    {F : UniformHypergraph r (Fin s)} {V : Fin s → Finset W}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (D : ∀ e : Finset (Fin s), Finset (∀ i : e, {w : W // w ∈ V i.1}))
    {e : Finset (Fin s)} (he : e ∈ F.edges) :
    (deletedHyperedges F.edges V D).filter (fun f ↦ f ⊆ e.biUnion V) =
      (D e).image (tupleImage V e) := by
  ext f
  simp only [Finset.mem_filter, deletedHyperedges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨e', he', hf'⟩, hfsub⟩
    rcases Finset.mem_image.mp hf' with ⟨u, hu, rfl⟩
    have he'_sub : e' ⊆ e := by
      intro i hi
      have hmem_img : (u ⟨i, hi⟩).1 ∈ tupleImage V e' u :=
        mem_tupleImage_iff.mpr ⟨i, hi, rfl⟩
      rcases Finset.mem_biUnion.mp (hfsub hmem_img) with ⟨j, hj, hwj⟩
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (u ⟨i, hi⟩).2 hwj
      rwa [hij]
    have he'_eq : e' = e :=
      Finset.eq_of_subset_of_card_le he'_sub (by rw [F.edge_card e' he', F.edge_card e he])
    subst he'_eq
    exact Finset.mem_image_of_mem _ hu
  · intro hf
    refine ⟨⟨e, he, hf⟩, ?_⟩
    rcases Finset.mem_image.mp hf with ⟨u, _, rfl⟩
    intro w hw
    rcases mem_tupleImage_iff.mp hw with ⟨i, hi, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, (u ⟨i, hi⟩).2⟩

end DisjointPartsHelpers

/-- **Partite `r`-Uniform Hypergraph Removal Lemma (disjoint-parts form)**: for every `1 ≤ r`,
every `r`-uniform pattern `F` on `Fin s` with at least one edge, and every `ε > 0`, there exists
`δ > 0` such that for any finite vertex type `W`, any pairwise disjoint vertex classes
`V : Fin s → Finset W`, and any `r`-uniform hypergraph `H` on `W` containing at most
`δ * ∏ i, #(V i)` transversal copies of `F`, there exists a set of edges `E' ⊆ H.edges` such that
removing `E'` destroys all transversal copies of `F` while every `e ∈ F.edges` satisfies
`#(E'.filter fun f ↦ f ⊆ e.biUnion V) ≤ ε * ∏ i ∈ e, #(V i)`. -/
theorem partite_removal_of_disjoint_parts {r s : ℕ} (hr : 1 ≤ r)
    (F : UniformHypergraph r (Fin s)) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W]
        (V : Fin s → Finset W),
        (Pairwise fun i j ↦ Disjoint (V i) (V j)) →
        ∀ (H : UniformHypergraph r W),
          (transversalCopyCount F H V : ℝ) ≤ δ * ∏ i : Fin s, (#(V i) : ℝ) →
          ∃ E' : Finset (Finset W),
            E' ⊆ H.edges ∧
            (∀ ψ : Fin s → W,
              ¬ IsTransversalCopy F
                ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1⟩ V ψ) ∧
            ∀ e ∈ F.edges,
              (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤ ε * ∏ i ∈ e, (#(V i) : ℝ) := by
  obtain ⟨δ, hδ, hhet⟩ := partite_removal_heterogeneous.{u} hr F hF hε
  refine ⟨δ, hδ, fun W _ _ V hdisj H hcount ↦ ?_⟩
  have hprod_V : (∏ i : Fin s, (Fintype.card {w : W // w ∈ V i} : ℝ)) =
      ∏ i : Fin s, (#(V i) : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe (V i)]
  have hcopy_le :
      ∀ (dp : DecidablePred fun ψ : ∀ i : Fin s, {w : W // w ∈ V i} ↦
        ∀ e ∈ F.edges, (fun i : e ↦ ψ i.1) ∈ tupEdges V H e),
      (#(@Finset.filter _ _ dp Finset.univ) : ℝ) ≤
        δ * ∏ i : Fin s, (Fintype.card {w : W // w ∈ V i} : ℝ) := fun dp ↦ by
    rw [card_tuple_copies_eq_transversalCopyCount F H V dp, hprod_V]
    exact hcount
  obtain ⟨D, hD_sub, hD_card, hD_free⟩ :=
    hhet (fun i ↦ {w : W // w ∈ V i}) (tupEdges V H) (hcopy_le _)
  refine ⟨deletedHyperedges F.edges V D, deletedHyperedges_subset hD_sub, ?_, ?_⟩
  · intro ψ htc
    rw [isTransversalCopy_iff, isHom_iff] at htc
    rcases htc with ⟨hmemV, hhom⟩
    apply hD_free (fun i ↦ ⟨ψ i, hmemV i⟩)
    intro e he
    have hedge := Finset.mem_sdiff.mp (hhom e he)
    have himg_eq := tupleImage_restrict e ψ hmemV
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [mem_tupEdges_iff, himg_eq]
      exact hedge.1
    · intro huD
      apply hedge.2
      refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
      rw [← himg_eq]
      exact Finset.mem_image_of_mem _ huD
  · intro e he
    rw [deletedHyperedges_filter_eq hdisj D he,
      Finset.card_image_of_injective _ (tupleImage_injective hdisj e)]
    have hprod_e : (∏ i ∈ e, (Fintype.card {w : W // w ∈ V i} : ℝ)) = ∏ i ∈ e, (#(V i) : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe (V i)]
    rw [← hprod_e]
    exact hD_card e he

/-! ### Explicit base case and hypothesis-sharpness sanity checks -/

/-- **Explicit Single-Edge Partite Removal**: when `F` is the complete `r`-uniform single hyperedge
on `Fin r`, the partite removal conclusion holds with explicit threshold `δ = ε` and no extra loss.
-/
theorem partite_removal_single_edge {r : ℕ} {ε : ℝ}
    {W : Type u} [Fintype W] [DecidableEq W]
    (V : Fin r → Finset W)
    (H : UniformHypergraph r W)
    (hcount : (transversalCopyCount (complete r (Fin r)) H V : ℝ) ≤
      ε * ∏ i : Fin r, (#(V i) : ℝ)) :
    ∃ E' : Finset (Finset W),
      E' ⊆ H.edges ∧
      (∀ ψ : Fin r → W,
        ¬ IsTransversalCopy (complete r (Fin r))
          ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1⟩ V ψ) ∧
      ∀ e ∈ (complete r (Fin r)).edges,
        (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤ ε * ∏ i ∈ e, (#(V i) : ℝ) := by
  let tcSet := Finset.univ.filter (IsTransversalCopy (complete r (Fin r)) H V)
  let E' : Finset (Finset W) := tcSet.image (fun ψ ↦ (Finset.univ : Finset (Fin r)).image ψ)
  have huniv_edge : (Finset.univ : Finset (Fin r)) ∈ (complete r (Fin r)).edges := by
    simp
  have hE'_sub : E' ⊆ H.edges := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨ψ, hψ, rfl⟩
    have htc := (Finset.mem_filter.mp hψ).2
    rw [isTransversalCopy_iff] at htc
    exact htc.2.image_mem huniv_edge
  refine ⟨E', hE'_sub, ?_, ?_⟩
  · intro ψ htc
    rw [isTransversalCopy_iff] at htc
    rcases htc with ⟨hmemV, hhom⟩
    have hedge := hhom.image_mem huniv_edge
    rw [Finset.mem_sdiff] at hedge
    apply hedge.2
    refine Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [isTransversalCopy_iff, isHom_iff]
    refine ⟨hmemV, fun e he ↦ ?_⟩
    have he_eq : e = Finset.univ :=
      Finset.eq_univ_of_card e (by simpa using mem_edges_complete.mp he)
    subst he_eq
    exact hedge.1
  · intro e he
    have he_eq : e = Finset.univ :=
      Finset.eq_univ_of_card e (by simpa using mem_edges_complete.mp he)
    subst he_eq
    have htc_card : #tcSet = transversalCopyCount (complete r (Fin r)) H V := by
      rw [transversalCopyCount_def]
    have hcard_le : #(E'.filter fun f ↦ f ⊆ Finset.univ.biUnion V) ≤
        transversalCopyCount (complete r (Fin r)) H V := by
      calc #(E'.filter fun f ↦ f ⊆ Finset.univ.biUnion V)
          ≤ #E' := Finset.card_filter_le _ _
        _ ≤ #tcSet := Finset.card_image_le
        _ = transversalCopyCount (complete r (Fin r)) H V := htc_card
    exact (by exact_mod_cast hcard_le :
      (#(E'.filter fun f ↦ f ⊆ Finset.univ.biUnion V) : ℝ) ≤
        (transversalCopyCount (complete r (Fin r)) H V : ℝ)).trans hcount

/-- **Necessity of `0 < ε` in Partite Removal**: at `ε = 0`, no positive `δ > 0` suffices for
`partite_removal_of_disjoint_parts` whenever `1 ≤ r` and `F` has at least one edge. -/
theorem partite_removal_zero_eps_false {r s : ℕ} (hr : 1 ≤ r)
    (F : UniformHypergraph r (Fin s)) (hF : F.edges.Nonempty) :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W]
        (V : Fin s → Finset W),
        (Pairwise fun i j ↦ Disjoint (V i) (V j)) →
        ∀ (H : UniformHypergraph r W),
          (transversalCopyCount F H V : ℝ) ≤ δ * ∏ i : Fin s, (#(V i) : ℝ) →
          ∃ E' : Finset (Finset W),
            E' ⊆ H.edges ∧
            (∀ ψ : Fin s → W,
              ¬ IsTransversalCopy F
                ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1⟩ V ψ) ∧
            ∀ e ∈ F.edges,
              (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤ 0 * ∏ i ∈ e, (#(V i) : ℝ) := by
  rintro ⟨δ, hδ, hrem⟩
  obtain ⟨e₀, he₀⟩ := hF
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / δ))
  have hM_pos : 0 < M := by
    have hM1 : (1 : ℝ) < (M : ℝ) := (le_max_left 1 (1 / δ)).trans_lt hM
    exact_mod_cast zero_lt_one.trans hM1
  have hM_gt : 1 / δ < (M : ℝ) := (le_max_right 1 (1 / δ)).trans_lt hM
  let W := ULift.{u} (Fin s × Fin M)
  let V : Fin s → Finset W := fun i ↦ Finset.univ.filter fun w ↦ w.down.1 = i
  have hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro w hwi hwj
    exact hne (((Finset.mem_filter.mp hwi).2).symm.trans (Finset.mem_filter.mp hwj).2)
  have hcard_V : ∀ i : Fin s, #(V i) = M := by
    intro i
    rw [← Fintype.card_fin M, ← Finset.card_univ]
    refine Finset.card_bij (fun (w : W) _ ↦ w.down.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ heq
      exact ULift.ext (Prod.ext
        (((Finset.mem_filter.mp hw₁).2).trans ((Finset.mem_filter.mp hw₂).2).symm) heq)
    · intro m _
      exact ⟨ULift.up (i, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  let m₀ : Fin M := ⟨0, hM_pos⟩
  let ψ₀ : Fin s → W := fun i ↦ ULift.up (i, m₀)
  have hψ₀_inj : Function.Injective ψ₀ := fun _ _ h ↦ congrArg (fun w ↦ w.down.1) h
  let H : UniformHypergraph r W :=
    ⟨F.edges.image (fun e ↦ e.image ψ₀), by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
      rw [Finset.card_image_of_injective e hψ₀_inj, F.edge_card e he]⟩
  -- Every transversal copy `ψ` must equal `ψ₀` on `e₀`, so `ψ` is determined by `ψ|_{e₀ᶜ}`'s
  -- `Fin M` coordinate, giving at most `M ^ (s - r)` transversal copies.
  let ec : Finset (Fin s) := e₀ᶜ
  have hcount_nat : transversalCopyCount F H V ≤ M ^ #ec := by
    rw [transversalCopyCount_def]
    have hcard_ec : #(Finset.univ : Finset (ec → Fin M)) = M ^ #ec := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [← hcard_ec]
    refine Finset.card_le_card_of_injOn (fun ψ ↦ fun i : ec ↦ (ψ i.1).down.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro ψ₁ hψ₁ ψ₂ hψ₂ heq
    have htc₁ := isTransversalCopy_iff.mp (Finset.mem_filter.mp hψ₁).2
    have htc₂ := isTransversalCopy_iff.mp (Finset.mem_filter.mp hψ₂).2
    have hfst₁ : ∀ i, (ψ₁ i).down.1 = i := fun i ↦ (Finset.mem_filter.mp (htc₁.1 i)).2
    have hfst₂ : ∀ i, (ψ₂ i).down.1 = i := fun i ↦ (Finset.mem_filter.mp (htc₂.1 i)).2
    have hm₀_of_mem : ∀ (ψ : Fin s → W), IsTransversalCopy F H V ψ →
        ∀ i ∈ e₀, (ψ i).down.2 = m₀ := by
      intro ψ htc i hi
      have hedge := htc.2.image_mem he₀
      rcases Finset.mem_image.mp hedge with ⟨e', _, he'_eq⟩
      have hw : ψ i ∈ e'.image ψ₀ := he'_eq ▸ Finset.mem_image_of_mem ψ hi
      rcases Finset.mem_image.mp hw with ⟨j, _, hj⟩
      exact (congrArg (fun w ↦ w.down.2) hj).symm
    funext i
    apply ULift.ext
    apply Prod.ext ((hfst₁ i).trans (hfst₂ i).symm)
    by_cases hi : i ∈ e₀
    · exact (hm₀_of_mem ψ₁ htc₁ i hi).trans (hm₀_of_mem ψ₂ htc₂ i hi).symm
    · exact congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩
  have hcount_le : (transversalCopyCount F H V : ℝ) ≤ δ * ∏ i : Fin s, (#(V i) : ℝ) := by
    have hprod_eq : (∏ i : Fin s, (#(V i) : ℝ)) = (M : ℝ) ^ s := by
      simp [hcard_V]
    rw [hprod_eq]
    have hec_card : #ec + r = s := by
      have h1 := Finset.card_compl_add_card e₀
      simpa [ec, F.edge_card e₀ he₀] using h1
    have h1_lt : 1 < δ * (M : ℝ) := (div_lt_iff₀' hδ).mp hM_gt
    have hMr_ge : (M : ℝ) ≤ (M : ℝ) ^ r := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      simpa using pow_le_pow_right₀ hM1 hr
    have h1_le : (1 : ℝ) ≤ δ * (M : ℝ) ^ r := by
      linarith [h1_lt, mul_le_mul_of_nonneg_left hMr_ge hδ.le]
    calc (transversalCopyCount F H V : ℝ)
        ≤ (M : ℝ) ^ #ec := by exact_mod_cast hcount_nat
      _ = 1 * (M : ℝ) ^ #ec := (one_mul _).symm
      _ ≤ (δ * (M : ℝ) ^ r) * (M : ℝ) ^ #ec :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
      _ = δ * ((M : ℝ) ^ (#ec + r)) := by rw [pow_add]; ring
      _ = δ * (M : ℝ) ^ s := by rw [hec_card]
  obtain ⟨E', _, hE'_free, hE'_zero⟩ := hrem W V hdisj H hcount_le
  apply hE'_free ψ₀
  rw [isTransversalCopy_iff, isHom_iff]
  refine ⟨fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, fun e he ↦ ?_⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ he, fun hmemE' ↦ ?_⟩
  have hsub : e.image ψ₀ ⊆ e.biUnion V := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfilt : e.image ψ₀ ∈ E'.filter (fun f ↦ f ⊆ e.biUnion V) :=
    Finset.mem_filter.mpr ⟨hmemE', hsub⟩
  have hpos_card : 1 ≤ #(E'.filter (fun f ↦ f ⊆ e.biUnion V)) :=
    Finset.card_pos.mpr ⟨e.image ψ₀, hfilt⟩
  have hzero_card := hE'_zero e he
  rw [zero_mul] at hzero_card
  linarith [show (1 : ℝ) ≤ (#(E'.filter (fun f ↦ f ⊆ e.biUnion V)) : ℝ) by
    exact_mod_cast hpos_card]

end TauCeti.UniformHypergraph
