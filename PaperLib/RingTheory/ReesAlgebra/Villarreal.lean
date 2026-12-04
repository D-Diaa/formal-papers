/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.EdgeIdealRees

/-!
# Villarreal's Presentation Theorem for Edge Toric and Rees Defining Ideals

This module proves Villarreal's unconditional binomial and linear-syzygy presentation theorems for
graph edge ideals `G.edgeIdeal k` over an arbitrary commutative ring `k` and simple graph
`G : SimpleGraph V`:

1. **Alternating walk extraction and Villarreal's toric ideal theorem**:
   every pure binomial `T^β - T^γ` with equal vertex-incidence multidegree belongs to
   `G.evenWalkBinomialIdeal k`, yielding
   `SimpleGraph.edgeToricIdeal_eq_evenWalkBinomialIdeal` and
   `SimpleGraph.edgeToricIdeal_eq_primitiveEvenWalkBinomialIdeal`.
2. **Multidegree fiber decomposition and Villarreal's Rees defining ideal theorem**:
   using the `(V →₀ ℕ) × ℕ` Rees multidegree and pairwise Taylor syzygy reductions,
   `SimpleGraph.edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_evenWalkBinomialIdeal` and
   `SimpleGraph.edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_primitiveEvenWalkBinomialIdeal`.
3. **Boundary cases and nontriviality examples**:
   edgeless vanishing (`SimpleGraph.edgeToricIdeal_bot`, `SimpleGraph.edgeReesDefiningIdeal_bot`)
   and nontriviality on `K_4` (`SimpleGraph.fourCycle_binomial_ne_zero`,
   `SimpleGraph.edgeToricIdeal_top_fin_four_ne_bot`,
   `SimpleGraph.edgeToricIdeal_top_fin_four_ne_top`).

## Main declarations

* `SimpleGraph.edgeToricIdeal_eq_evenWalkBinomialIdeal`,
  `SimpleGraph.edgeToricIdeal_eq_primitiveEvenWalkBinomialIdeal`.
* `SimpleGraph.edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_evenWalkBinomialIdeal`,
  `SimpleGraph.edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_primitiveEvenWalkBinomialIdeal`.
* `SimpleGraph.edgeToricIdeal_bot`, `SimpleGraph.edgeReesDefiningIdeal_bot`,
  `SimpleGraph.fourCycle_binomial_ne_zero`, `SimpleGraph.edgeToricIdeal_top_fin_four_ne_bot`,
  `SimpleGraph.edgeToricIdeal_top_fin_four_ne_top`.
-/

public section

open Finset MvPolynomial Polynomial reesAlgebra

namespace SimpleGraph

variable {V : Type*}

/-! ### Alternating walk extraction and Villarreal's toric ideal theorem -/

section VillarrealToricIdeal

private structure AltTrail {G : SimpleGraph V} (β γ : G.edgeSet →₀ ℕ) (n : ℕ) where
  vert : Fin (n + 1) → V
  edge : Fin n → G.edgeSet
  inc : ∀ j : Fin n, s(vert j.castSucc, vert j.succ) = (edge j).1
  le_β : (∑ j : Fin n, if Even j.val then Finsupp.single (edge j) 1 else 0) ≤ β
  le_γ : (∑ j : Fin n, if Odd j.val then Finsupp.single (edge j) 1 else 0) ≤ γ

private lemma finsupp_sum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) :
    ((∑ j ∈ s, f j).sum fun _ m ↦ m) = ∑ j ∈ s, (f j).sum fun _ m ↦ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
      Finset.sum_insert ha]

private lemma finsupp_single_one_le {α : Type*} {f : α →₀ ℕ} {a : α} (h : 1 ≤ f a) :
    Finsupp.single a 1 ≤ f := by
  classical
  intro x
  by_cases hx : x = a
  · subst hx; simpa using h
  · rw [Finsupp.single_eq_of_ne hx]; exact Nat.zero_le _

private lemma finsupp_sum_le_of_le {α : Type*} {f g : α →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ m ↦ m) ≤ (g.sum fun _ m ↦ m) := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  omega

private lemma altTrail_sum_le {G : SimpleGraph V} {β γ : G.edgeSet →₀ ℕ} {n : ℕ}
    (T : AltTrail β γ n) :
    n ≤ (β.sum fun _ m ↦ m) + (γ.sum fun _ m ↦ m) := by
  classical
  have hb := finsupp_sum_le_of_le T.le_β
  have hg := finsupp_sum_le_of_le T.le_γ
  have h1 : ((∑ j : Fin n, if Even j.val then Finsupp.single (T.edge j) 1
      else (0 : G.edgeSet →₀ ℕ)).sum fun _ m ↦ m) = ∑ j : Fin n, if Even j.val then 1 else 0 := by
    rw [finsupp_sum_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have h2 : ((∑ j : Fin n, if Odd j.val then Finsupp.single (T.edge j) 1
      else (0 : G.edgeSet →₀ ℕ)).sum fun _ m ↦ m) = ∑ j : Fin n, if Odd j.val then 1 else 0 := by
    rw [finsupp_sum_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [h1] at hb
  rw [h2] at hg
  have htot : (∑ j : Fin n, if Even j.val then 1 else 0) +
      (∑ j : Fin n, if Odd j.val then 1 else 0) = n := by
    rw [← Finset.sum_add_distrib]
    have hall : ∀ j : Fin n, (if Even j.val then 1 else 0) + (if Odd j.val then 1 else 0) = 1 := by
      intro j
      by_cases he : Even j.val
      · simp [he, Nat.not_odd_iff_even.mpr he]
      · simp [he, Nat.not_even_iff_odd.mp he]
    simp [hall]
  omega

private lemma altTrail_vertex_balance [DecidableEq V] {G : SimpleGraph V}
    {β γ : G.edgeSet →₀ ℕ} :
    ∀ (n : ℕ) (T : AltTrail β γ n) (z : V),
      (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin n, if Even j.val then Finsupp.single (T.edge j) 1 else 0)) z +
      (if Even n then (if T.vert (Fin.last n) = z then 1 else 0) else 0) =
      (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin n, if Odd j.val then Finsupp.single (T.edge j) 1 else 0)) z +
      (if Even n then (if T.vert 0 = z then 1 else 0) else
        (if T.vert 0 = z then 1 else 0) + (if T.vert (Fin.last n) = z then 1 else 0)) := by
  intro n
  induction n with
  | zero => intro T z; simp
  | succ m ih =>
    intro T z
    let T' : AltTrail β γ m :=
      { vert := fun i ↦ T.vert i.castSucc
        edge := fun j ↦ T.edge j.castSucc
        inc := fun j ↦ T.inc j.castSucc
        le_β := le_trans (by rw [Fin.sum_univ_castSucc]; exact le_self_add) T.le_β
        le_γ := le_trans (by rw [Fin.sum_univ_castSucc]; exact le_self_add) T.le_γ }
    have ihz := ih T' z
    have hedge : G.edgeExponent (T.edge (Fin.last m)) z =
        (if T.vert (Fin.last m).castSucc = z then 1 else 0) +
        (if T.vert (Fin.last (m + 1)) = z then 1 else 0) := by
      have hinc := T.inc (Fin.last m)
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast] at hinc
      rw [edgeExponent_apply, ← hinc, edgeSym2Exponent_mk, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply]
    have hlin_even :
        (Finsupp.linearCombination ℕ G.edgeExponent
          (∑ j : Fin (m + 1), if Even j.val then Finsupp.single (T.edge j) 1 else 0)) z =
        (Finsupp.linearCombination ℕ G.edgeExponent
          (∑ j : Fin m, if Even j.val then Finsupp.single (T'.edge j) 1 else 0)) z +
        (if Even m then G.edgeExponent (T.edge (Fin.last m)) z else 0) := by
      rw [Fin.sum_univ_castSucc, map_add, Finsupp.add_apply, Fin.val_last]
      congr 1; split_ifs <;> simp
    have hlin_odd :
        (Finsupp.linearCombination ℕ G.edgeExponent
          (∑ j : Fin (m + 1), if Odd j.val then Finsupp.single (T.edge j) 1 else 0)) z =
        (Finsupp.linearCombination ℕ G.edgeExponent
          (∑ j : Fin m, if Odd j.val then Finsupp.single (T'.edge j) 1 else 0)) z +
        (if Odd m then G.edgeExponent (T.edge (Fin.last m)) z else 0) := by
      rw [Fin.sum_univ_castSucc, map_add, Finsupp.add_apply, Fin.val_last]
      congr 1; split_ifs <;> simp
    have hv0 : T'.vert 0 = T.vert 0 := rfl
    have hvl : T'.vert (Fin.last m) = T.vert (Fin.last m).castSucc := rfl
    rw [hv0, hvl] at ihz
    rw [hlin_even, hlin_odd]
    by_cases hm : Even m
    · have hnot_even_succ : ¬ Even (m + 1) := by
        rcases hm with ⟨r, rfl⟩
        rintro ⟨k, hk⟩; omega
      have hnot_odd : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
      simp only [hm, hnot_even_succ, hnot_odd, ↓reduceIte, add_zero] at ihz ⊢
      rw [hedge]; omega
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      have heven_succ : Even (m + 1) := by rcases hodd with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
      simp only [hm, hodd, heven_succ, ↓reduceIte, add_zero] at ihz ⊢
      rw [hedge]; omega

private lemma le_linearCombination_of_le {G : SimpleGraph V} {f g : G.edgeSet →₀ ℕ} (h : f ≤ g)
    (z : V) :
    Finsupp.linearCombination ℕ G.edgeExponent f z ≤
      Finsupp.linearCombination ℕ G.edgeExponent g z := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [map_add, Finsupp.add_apply]; omega

private lemma exists_edge_of_lt_linearCombination {G : SimpleGraph V}
    {used total : G.edgeSet →₀ ℕ} {z : V}
    (hlt : Finsupp.linearCombination ℕ G.edgeExponent used z <
      Finsupp.linearCombination ℕ G.edgeExponent total z) :
    ∃ (e : G.edgeSet) (w : V), used e < total e ∧ s(z, w) = e.1 := by
  classical
  have hex : ∃ e : G.edgeSet, used e < total e ∧ 0 < G.edgeExponent e z := by
    by_contra! hall
    have heval : ∀ f : G.edgeSet →₀ ℕ,
        Finsupp.linearCombination ℕ G.edgeExponent f z =
          ∑ e ∈ f.support, f e * G.edgeExponent e z := by
      intro f
      induction f using Finsupp.induction with
      | zero => simp
      | single_add e m g he hm ih =>
        rw [map_add, Finsupp.add_apply, Finsupp.linearCombination_single, Finsupp.smul_apply,
          smul_eq_mul, ih, Finsupp.support_single_add he hm, Finset.sum_cons]
        congr 1
        · simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp he]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxe : x ≠ e := fun h ↦ he (h ▸ hx)
          simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hxe]
    have hle : Finsupp.linearCombination ℕ G.edgeExponent total z ≤
        Finsupp.linearCombination ℕ G.edgeExponent used z := by
      rw [heval total, heval used]
      calc ∑ e ∈ total.support, total e * G.edgeExponent e z
          ≤ ∑ e ∈ total.support ∪ used.support, used e * G.edgeExponent e z := by
            refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_)
              (Finset.sum_le_sum_of_subset Finset.subset_union_left)
            rcases lt_or_ge (used e) (total e) with h1 | h1
            · rw [Nat.eq_zero_of_le_zero (hall e h1), mul_zero, mul_zero]
            · exact Nat.mul_le_mul_right _ h1
        _ = ∑ e ∈ used.support, used e * G.edgeExponent e z := by
            symm
            refine Finset.sum_subset Finset.subset_union_right fun e _ he ↦ ?_
            rw [Finsupp.notMem_support_iff.mp he, zero_mul]
    omega
  obtain ⟨e, he_lt, he_pos⟩ := hex
  rw [edgeExponent_apply, edgeSym2Exponent_pos_iff] at he_pos
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he_pos
  exact ⟨e, w, he_lt, hw.symm⟩

private lemma prod_X_eq_monomial_sum_single {ι k : Type*} [CommRing k] {t : ℕ} (f : Fin t → ι) :
    (∏ i : Fin t, MvPolynomial.X (R := k) (f i)) =
      MvPolynomial.monomial (∑ i : Fin t, Finsupp.single (f i) 1) 1 := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hih := ih (fun i ↦ f i.castSucc)
    rw [hih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_fin_two_mul_even_odd {M : Type*} [AddCommMonoid M] :
    ∀ (t : ℕ) (g : Fin (2 * t) → M),
      (∑ j : Fin (2 * t), if Even j.val then g j else 0) =
        ∑ i : Fin t, g ⟨2 * i.val, by omega⟩ ∧
      (∑ j : Fin (2 * t), if Odd j.val then g j else 0) =
        ∑ i : Fin t, g ⟨2 * i.val + 1, by omega⟩
  | 0, _ => by simp
  | t + 1, g => by
    have ih := sum_fin_two_mul_even_odd t (fun j ↦ g ⟨j.val, by omega⟩)
    have hsplit : ∀ h : Fin (2 * (t + 1)) → M,
        (∑ j : Fin (2 * (t + 1)), h j) =
          (∑ j : Fin (2 * t), h ⟨j.val, by omega⟩) +
            h ⟨2 * t, by omega⟩ + h ⟨2 * t + 1, by omega⟩ := by
      intro h
      have heq : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
      let e : Fin (2 * t + 1 + 1) ≃ Fin (2 * (t + 1)) := finCongr heq.symm
      rw [← e.sum_comp, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    constructor
    · rw [hsplit, ih.1, Fin.sum_univ_castSucc]
      have he : Even (2 * t) := ⟨t, by omega⟩
      have hne : ¬ Even (2 * t + 1) := by rintro ⟨k, hk⟩; omega
      simp [he, hne]
    · rw [hsplit, ih.2, Fin.sum_univ_castSucc]
      have hno : ¬ Odd (2 * t) := by rintro ⟨k, hk⟩; omega
      have ho : Odd (2 * t + 1) := ⟨t, rfl⟩
      simp [hno, ho]

private lemma exists_evenClosedWalk_dvd_of_linearCombination_eq {G : SimpleGraph V}
    {β γ : G.edgeSet →₀ ℕ}
    (heq : Finsupp.linearCombination ℕ G.edgeExponent β =
      Finsupp.linearCombination ℕ G.edgeExponent γ)
    (hpos : 0 < β.sum fun _ m ↦ m) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (W : G.EvenClosedWalk t) (β₀ γ₀ : G.edgeSet →₀ ℕ),
      β₀ ≤ β ∧ γ₀ ≤ γ ∧ (β₀.sum fun _ m ↦ m) = t ∧
      Finsupp.linearCombination ℕ G.edgeExponent β₀ =
        Finsupp.linearCombination ℕ G.edgeExponent γ₀ ∧
      (∀ k : Type*, ∀ [CommRing k],
        MvPolynomial.monomial β₀ (1 : k) = W.oddMonomial k ∧
        MvPolynomial.monomial γ₀ (1 : k) = W.evenMonomial k) := by
  classical
  have hex_e0 : ∃ e₀ ∈ β.support, True := by
    by_contra! h0
    have hβ0 : β = 0 :=
      Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ h0 e he)
    rw [hβ0, Finsupp.sum_zero_index] at hpos; omega
  obtain ⟨e₀, he₀_mem, -⟩ := hex_e0
  have he₀_pos : 1 ≤ β e₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₀_mem)
  rcases e₀ with ⟨s₀, hs₀⟩
  obtain ⟨u₀, v₀, huv₀⟩ : ∃ u₀ v₀, s(u₀, v₀) = s₀ := by
    induction s₀ using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
  let B := (β.sum fun _ m ↦ m) + (γ.sum fun _ m ↦ m)
  let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ Nonempty (AltTrail β γ n)
  have hP1 : P 1 := by
    refine ⟨le_rfl, ⟨{
      vert := ![u₀, v₀]
      edge := ![⟨s₀, hs₀⟩]
      inc := fun j ↦ by fin_cases j; exact huv₀
      le_β := by
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, Even.zero, ↓reduceIte, Matrix.cons_val_zero]
        exact finsupp_single_one_le he₀_pos
      le_γ := by rw [Fin.sum_univ_one]; simp }⟩⟩
  have hP_bdd : ∀ n, P n → n ≤ B := fun n ⟨_, ⟨T⟩⟩ ↦ altTrail_sum_le T
  let S : Finset ℕ := (Finset.Icc 1 B).filter P
  have hS_ne : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hP_bdd 1 hP1⟩, hP1⟩⟩
  let r := S.max' hS_ne
  have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨_, hr1, ⟨T⟩⟩ := Finset.mem_filter.mp hr_mem
  have hr_max : ∀ n, P n → n ≤ r := fun n hn ↦
    Finset.le_max' S n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn.1, hP_bdd n hn⟩, hn⟩)
  have hr_even : Even r := by
    by_contra hnot_even
    have hodd : Odd r := Nat.not_even_iff_odd.mp hnot_even
    let z := T.vert (Fin.last r)
    have hbal := altTrail_vertex_balance r T z
    simp only [hnot_even, ↓reduceIte, add_zero] at hbal
    have hzz : (if T.vert (Fin.last r) = z then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    rw [hzz] at hbal
    have hlt_γ : (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin r, if Odd j.val then Finsupp.single (T.edge j) 1 else 0)) z <
        Finsupp.linearCombination ℕ G.edgeExponent γ z := by
      have hle_β := le_linearCombination_of_le T.le_β z
      have heqz := congrArg (fun f ↦ f z) heq
      omega
    obtain ⟨e_next, w, he_lt, hzw⟩ := exists_edge_of_lt_linearCombination hlt_γ
    let T_ext : AltTrail β γ (r + 1) :=
      { vert := Fin.snoc T.vert w
        edge := Fin.snoc T.edge e_next
        inc := fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [Fin.snoc, z, hzw]
          · have h1 :
                (Fin.snoc T.vert w : Fin (r + 2) → V) i.castSucc.castSucc = T.vert i.castSucc := by
              simp [Fin.snoc_castSucc]
            have h2 : (Fin.snoc T.vert w : Fin (r + 2) → V) i.castSucc.succ = T.vert i.succ := by
              rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
            have h3 :
                (Fin.snoc T.edge e_next : Fin (r + 1) → G.edgeSet) i.castSucc = T.edge i := by
              simp [Fin.snoc_castSucc]
            rw [h1, h2, h3]; exact T.inc i
        le_β := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.val_last, hnot_even, ↓reduceIte, add_zero]
          exact T.le_β
        le_γ := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.val_last, hodd, ↓reduceIte, Fin.snoc_last]
          intro e
          rw [Finsupp.add_apply]
          by_cases he : e = e_next
          · subst he
            simp only [Finsupp.single_eq_same, Fin.val_castSucc]
            omega
          · rw [Finsupp.single_eq_of_ne he, add_zero]
            exact T.le_γ e }
    have hle := hr_max (r + 1) ⟨by omega, ⟨T_ext⟩⟩
    omega
  have hclosed : T.vert (Fin.last r) = T.vert 0 := by
    by_contra hne
    let z := T.vert (Fin.last r)
    have hbal := altTrail_vertex_balance r T z
    have h0z : T.vert 0 ≠ z := Ne.symm hne
    simp only [hr_even, ↓reduceIte, h0z, add_zero] at hbal
    have hzz : (if T.vert (Fin.last r) = z then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    rw [hzz] at hbal
    have hlt_β : (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin r, if Even j.val then Finsupp.single (T.edge j) 1 else 0)) z <
        Finsupp.linearCombination ℕ G.edgeExponent β z := by
      have hle_γ := le_linearCombination_of_le T.le_γ z
      have heqz := congrArg (fun f ↦ f z) heq
      omega
    obtain ⟨e_next, w, he_lt, hzw⟩ := exists_edge_of_lt_linearCombination hlt_β
    have hnot_odd : ¬ Odd r := Nat.not_odd_iff_even.mpr hr_even
    let T_ext : AltTrail β γ (r + 1) :=
      { vert := Fin.snoc T.vert w
        edge := Fin.snoc T.edge e_next
        inc := fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [Fin.snoc, z, hzw]
          · have h1 :
                (Fin.snoc T.vert w : Fin (r + 2) → V) i.castSucc.castSucc = T.vert i.castSucc := by
              simp [Fin.snoc_castSucc]
            have h2 : (Fin.snoc T.vert w : Fin (r + 2) → V) i.castSucc.succ = T.vert i.succ := by
              rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
            have h3 :
                (Fin.snoc T.edge e_next : Fin (r + 1) → G.edgeSet) i.castSucc = T.edge i := by
              simp [Fin.snoc_castSucc]
            rw [h1, h2, h3]; exact T.inc i
        le_β := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.val_last, hr_even, ↓reduceIte, Fin.snoc_last]
          intro e
          rw [Finsupp.add_apply]
          by_cases he : e = e_next
          · subst he
            simp only [Finsupp.single_eq_same, Fin.val_castSucc]
            omega
          · rw [Finsupp.single_eq_of_ne he, add_zero]
            exact T.le_β e
        le_γ := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.val_last, hnot_odd, ↓reduceIte, add_zero]
          exact T.le_γ }
    have hle := hr_max (r + 1) ⟨by omega, ⟨T_ext⟩⟩
    omega
  rcases hr_even with ⟨t, hr_eq⟩
  have ht1 : 1 ≤ t := by omega
  have hr2t : r = 2 * t := by omega
  let T2 : AltTrail β γ (2 * t) :=
    { vert := fun i ↦ T.vert (i.cast (by omega))
      edge := fun j ↦ T.edge (j.cast hr2t.symm)
      inc := fun j ↦ T.inc (j.cast hr2t.symm)
      le_β := by
        have heq_sum : (∑ j : Fin (2 * t),
            if Even j.val then Finsupp.single (T.edge (j.cast hr2t.symm)) 1 else 0) =
            ∑ j : Fin r, if Even j.val then Finsupp.single (T.edge j) 1 else 0 :=
          Fintype.sum_equiv (finCongr hr2t.symm) _ _ fun j ↦ rfl
        rw [heq_sum]; exact T.le_β
      le_γ := by
        have heq_sum : (∑ j : Fin (2 * t),
            if Odd j.val then Finsupp.single (T.edge (j.cast hr2t.symm)) 1 else 0) =
            ∑ j : Fin r, if Odd j.val then Finsupp.single (T.edge j) 1 else 0 :=
          Fintype.sum_equiv (finCongr hr2t.symm) _ _ fun j ↦ rfl
        rw [heq_sum]; exact T.le_γ }
  have hclosed2 : T2.vert (Fin.last (2 * t)) = T2.vert 0 := by
    have hlast : (Fin.last (2 * t)).cast (show 2 * t + 1 = r + 1 by omega) = Fin.last r := by
      ext; simp [Fin.val_last, hr2t]
    have hzero : (0 : Fin (2 * t + 1)).cast (show 2 * t + 1 = r + 1 by omega) = 0 := by
      ext; rfl
    change T.vert ((Fin.last (2 * t)).cast _) = T.vert ((0 : Fin (2 * t + 1)).cast _)
    rw [hlast, hzero, hclosed]
  have hsucc_vert : ∀ i : Fin t,
      T2.vert (⟨2 * i.val + 1, by omega⟩ : Fin (2 * t)).succ =
        T2.vert ⟨2 * (finCyclicSucc i).val, by omega⟩ := by
    intro i
    rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
    · congr 1; ext; simp [val_finCyclicSucc, Nat.mod_eq_of_lt hlt]; omega
    · have hi : i.val + 1 = t := by omega
      have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * t)).succ = Fin.last (2 * t) := by
        ext; simp [Fin.val_last]; omega
      have h2 : (finCyclicSucc i).val = 0 := by rw [val_finCyclicSucc, hi, Nat.mod_self]
      have h3 : (⟨2 * (finCyclicSucc i).val, by omega⟩ : Fin (2 * t + 1)) = 0 := by
        apply Fin.ext; change 2 * (finCyclicSucc i).val = 0; rw [h2]
      rw [h1, h3, hclosed2]
  let W : G.EvenClosedWalk t :=
    { x := fun i ↦ T2.vert ⟨2 * i.val, by omega⟩
      y := fun i ↦ T2.vert ⟨2 * i.val + 1, by omega⟩
      adj_odd := fun i ↦ by
        have h := T2.inc ⟨2 * i.val, by omega⟩
        exact G.mem_edgeSet.mp (h ▸ (T2.edge ⟨2 * i.val, by omega⟩).2)
      adj_even := fun i ↦ by
        have h := T2.inc ⟨2 * i.val + 1, by omega⟩
        rw [hsucc_vert i] at h
        exact G.mem_edgeSet.mp (h ▸ (T2.edge ⟨2 * i.val + 1, by omega⟩).2) }
  let β₀ := ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1
  let γ₀ := ∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1
  have hodd_elem : ∀ i : Fin t, W.oddEdgeElem i = T2.edge ⟨2 * i.val, by omega⟩ := fun i ↦
    Subtype.ext (T2.inc ⟨2 * i.val, by omega⟩)
  have heven_elem : ∀ i : Fin t, W.evenEdgeElem i = T2.edge ⟨2 * i.val + 1, by omega⟩ := by
    intro i
    apply Subtype.ext
    have h := T2.inc ⟨2 * i.val + 1, by omega⟩
    rw [hsucc_vert i] at h
    exact h
  have hsplit := sum_fin_two_mul_even_odd t (fun j ↦ Finsupp.single (T2.edge j) 1)
  have hβ₀_eq : β₀ = ∑ j : Fin (2 * t), if Even j.val then Finsupp.single (T2.edge j) 1 else 0 := by
    rw [hsplit.1]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hodd_elem i]
  have hγ₀_eq : γ₀ = ∑ j : Fin (2 * t), if Odd j.val then Finsupp.single (T2.edge j) 1 else 0 := by
    rw [hsplit.2]; exact Finset.sum_congr rfl fun i _ ↦ by rw [heven_elem i]
  refine ⟨t, ht1, W, β₀, γ₀, hβ₀_eq ▸ T2.le_β, hγ₀_eq ▸ T2.le_γ, ?_, ?_, ?_⟩
  · have hsum_s : ∀ s : Finset (Fin t),
        ((∑ i ∈ s, Finsupp.single (W.oddEdgeElem i) 1).sum fun _ m ↦ m) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha]; omega
    simpa [β₀] using hsum_s Finset.univ
  · ext z
    have hbal := altTrail_vertex_balance (2 * t) T2 z
    have hev : Even (2 * t) := ⟨t, by omega⟩
    simp only [hev, ↓reduceIte, hclosed2] at hbal
    rw [hβ₀_eq, hγ₀_eq]; omega
  · intro k _
    exact ⟨(prod_X_eq_monomial_sum_single W.oddEdgeElem).symm,
      (prod_X_eq_monomial_sum_single W.evenEdgeElem).symm⟩

private lemma monomial_sub_monomial_mem_evenWalkBinomialIdeal (k : Type*) [CommRing k]
    {G : SimpleGraph V} :
    ∀ (d : ℕ) {β γ : G.edgeSet →₀ ℕ},
      (β.sum fun _ m ↦ m) = d →
      Finsupp.linearCombination ℕ G.edgeExponent β =
        Finsupp.linearCombination ℕ G.edgeExponent γ →
      MvPolynomial.monomial β (1 : k) - MvPolynomial.monomial γ 1 ∈
        G.evenWalkBinomialIdeal k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro β γ hd heq
    have hsum_γ : (γ.sum fun _ m ↦ m) = d := by
      have h1 : ∀ b : G.edgeSet →₀ ℕ,
          (Finsupp.linearCombination ℕ G.edgeExponent b).sum (fun _ n ↦ n) =
            2 * (b.sum fun _ n ↦ n) := by
        intro b
        induction b using Finsupp.induction with
        | zero => simp
        | single_add e m f he hm ihb =>
          rw [map_add, Finsupp.linearCombination_single,
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, ihb, mul_add]
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v =>
            change (m • (Finsupp.single u 1 + Finsupp.single v 1)).sum (fun _ n ↦ n) + _ = _
            rw [smul_add, Finsupp.smul_single', Finsupp.smul_single', mul_one,
              Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; omega
      have h2 := congrArg (fun f ↦ f.sum fun _ n ↦ n) heq
      rw [h1 β, h1 γ, hd] at h2; omega
    by_cases hd0 : d = 0
    · have hβ0 : β = 0 := by
        ext e; by_contra hne
        have : 1 ≤ β.sum fun _ m ↦ m := by
          classical
          have hmem : e ∈ β.support := Finsupp.mem_support_iff.mpr hne
          calc 1 ≤ β e := Nat.pos_of_ne_zero hne
            _ ≤ ∑ x ∈ β.support, β x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      have hγ0 : γ = 0 := by
        ext e; by_contra hne
        have : 1 ≤ γ.sum fun _ m ↦ m := by
          classical
          have hmem : e ∈ γ.support := Finsupp.mem_support_iff.mpr hne
          calc 1 ≤ γ e := Nat.pos_of_ne_zero hne
            _ ≤ ∑ x ∈ γ.support, γ x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      rw [hβ0, hγ0, sub_self]; exact Submodule.zero_mem _
    · obtain ⟨t, ht1, W, β₀, γ₀, hβ₀_le, hγ₀_le, hβ₀_sum, hlin₀, hmon⟩ :=
        exists_evenClosedWalk_dvd_of_linearCombination_eq heq (by omega)
      obtain ⟨β', rfl⟩ := exists_add_of_le hβ₀_le
      obtain ⟨γ', rfl⟩ := exists_add_of_le hγ₀_le
      have hβ'_sum : (β'.sum fun _ m ↦ m) = d - t := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hβ₀_sum] at hd; omega
      have hlin' : Finsupp.linearCombination ℕ G.edgeExponent β' =
          Finsupp.linearCombination ℕ G.edgeExponent γ' := by
        ext z
        have hz := congrArg (fun f ↦ f z) heq
        have hz0 := congrArg (fun f ↦ f z) hlin₀
        simp only [map_add, Finsupp.add_apply] at hz
        omega
      have hih := ih (d - t) (by omega) hβ'_sum hlin'
      have hmon_k := hmon k
      have hW_mem : W.binomial k ∈ G.evenWalkBinomialIdeal k := Ideal.subset_span ⟨t, W, rfl⟩
      have hdecomp : MvPolynomial.monomial (β₀ + β') (1 : k) -
          MvPolynomial.monomial (γ₀ + γ') 1 =
          -MvPolynomial.monomial β' 1 * W.binomial k +
            W.evenMonomial k * (MvPolynomial.monomial β' 1 - MvPolynomial.monomial γ' 1) := by
        rw [← one_mul (1 : k), ← MvPolynomial.monomial_mul_monomial,
          ← MvPolynomial.monomial_mul_monomial, one_mul, hmon_k.1, hmon_k.2,
          EvenClosedWalk.binomial_def]
        ring
      rw [hdecomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hW_mem) (Ideal.mul_mem_left _ _ hih)

/-- **Villarreal's theorem (toric ideal)**: `G.edgeToricIdeal k` equals `G.evenWalkBinomialIdeal k`.
-/
theorem edgeToricIdeal_eq_evenWalkBinomialIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeToricIdeal k = G.evenWalkBinomialIdeal k := by
  apply le_antisymm
  · rw [edgeToricIdeal_def, TauCeti.toricIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨β, γ, heq, rfl⟩
    exact monomial_sub_monomial_mem_evenWalkBinomialIdeal k _ rfl heq
  · exact evenWalkBinomialIdeal_le_edgeToricIdeal k G

/-- **Villarreal's theorem (primitive walk generators of the toric ideal)**:
`G.edgeToricIdeal k` is generated by the binomials of primitive even closed walks of half-length
`t ≥ 2`. -/
theorem edgeToricIdeal_eq_primitiveEvenWalkBinomialIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) :
    G.edgeToricIdeal k = G.primitiveEvenWalkBinomialIdeal k := by
  rw [edgeToricIdeal_eq_evenWalkBinomialIdeal,
    evenWalkBinomialIdeal_eq_primitiveEvenWalkBinomialIdeal]

end VillarrealToricIdeal

/-! ### Multidegree fiber decomposition and Villarreal's Rees defining ideal theorem -/

section VillarrealReesIdeal

private lemma mem_ideal_of_sum_coeff_eq_zero {σ k M : Type*} [CommRing k] [DecidableEq M]
    (I : Ideal (MvPolynomial σ k)) (deg : (σ →₀ ℕ) → M)
    (hbin : ∀ u v : σ →₀ ℕ, deg u = deg v →
      MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v 1 ∈ I)
    (P : MvPolynomial σ k)
    (hzero : ∀ m : M, (∑ u ∈ P.support, if deg u = m then P.coeff u else 0) = 0) :
    P ∈ I := by
  classical
  let fiberDegs : Finset M := P.support.image deg
  have hpart : P = ∑ m ∈ fiberDegs,
      ∑ u ∈ P.support.filter (fun u ↦ deg u = m), MvPolynomial.monomial u (P.coeff u) := by
    conv_lhs => rw [P.as_sum]
    exact (Finset.sum_fiberwise_of_maps_to (fun _ hu ↦ Finset.mem_image_of_mem deg hu) _).symm
  rw [hpart]
  refine Ideal.sum_mem I fun m hm ↦ ?_
  obtain ⟨u₀, hu₀_mem, rfl⟩ := Finset.mem_image.mp hm
  have hsum0 : (∑ u ∈ P.support.filter (fun u ↦ deg u = deg u₀), P.coeff u) = 0 := by
    simpa [Finset.sum_filter] using hzero (deg u₀)
  have hrew : (∑ u ∈ P.support.filter (fun u ↦ deg u = deg u₀),
      MvPolynomial.monomial u (P.coeff u)) =
      ∑ u ∈ P.support.filter (fun u ↦ deg u = deg u₀),
        MvPolynomial.C (P.coeff u) *
          (MvPolynomial.monomial u 1 - MvPolynomial.monomial u₀ 1) := by
    simp_rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one, Finset.sum_sub_distrib]
    have hconst : (∑ u ∈ P.support.filter (fun u ↦ deg u = deg u₀),
        MvPolynomial.monomial u₀ (P.coeff u)) = 0 := by
      rw [← map_sum, hsum0, MvPolynomial.monomial_zero]
    rw [hconst, sub_zero]
  rw [hrew]
  refine Ideal.sum_mem I fun u hu ↦ Ideal.mul_mem_left I _ ?_
  exact hbin u u₀ (Finset.mem_filter.mp hu).2

private noncomputable def reesSplitEquiv (V : Type*) (G : SimpleGraph V) :
    ((V ⊕ G.edgeSet) →₀ ℕ) ≃ (V →₀ ℕ) × (G.edgeSet →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp

private lemma monomial_reesSplitEquiv_symm (k : Type*) [CommRing k] (G : SimpleGraph V)
    (a : V →₀ ℕ) (β : G.edgeSet →₀ ℕ) :
    MvPolynomial.monomial ((reesSplitEquiv V G).symm (a, β)) (1 : k) =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial a 1) *
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1) := by
  classical
  induction a using Finsupp.induction with
  | zero =>
    induction β using Finsupp.induction with
    | zero =>
      have h0 : (reesSplitEquiv V G).symm (0, 0) = 0 := by
        apply (reesSplitEquiv V G).injective
        rw [Equiv.apply_symm_apply]
        ext x <;> simp [reesSplitEquiv, Finsupp.sumFinsuppEquivProdFinsupp]
      simp [h0]
    | single_add e n f he hn ihβ =>
      have hadd : (reesSplitEquiv V G).symm (0, Finsupp.single e n + f) =
          Finsupp.single (Sum.inr e) n + (reesSplitEquiv V G).symm (0, f) := by
        apply (reesSplitEquiv V G).injective
        rw [Equiv.apply_symm_apply]
        ext x <;>
          simp [reesSplitEquiv, Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.single_apply]
      have h1 : MvPolynomial.monomial (Finsupp.single (Sum.inr e) n +
          (reesSplitEquiv V G).symm (0, f)) (1 : k) =
          MvPolynomial.X (Sum.inr e) ^ n *
            MvPolynomial.monomial ((reesSplitEquiv V G).symm (0, f)) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have h2 : MvPolynomial.monomial (Finsupp.single e n + f) (1 : k) =
          MvPolynomial.X e ^ n * MvPolynomial.monomial f 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hadd, h1, ihβ, h2, map_mul, map_pow, MvPolynomial.rename_X]; ring
  | single_add v n f hv hn iha =>
    have hadd : (reesSplitEquiv V G).symm (Finsupp.single v n + f, β) =
        Finsupp.single (Sum.inl v) n + (reesSplitEquiv V G).symm (f, β) := by
      apply (reesSplitEquiv V G).injective
      rw [Equiv.apply_symm_apply]
      ext x <;>
        simp [reesSplitEquiv, Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.single_apply]
    have h1 : MvPolynomial.monomial (Finsupp.single (Sum.inl v) n +
        (reesSplitEquiv V G).symm (f, β)) (1 : k) =
        MvPolynomial.X (Sum.inl v) ^ n *
          MvPolynomial.monomial ((reesSplitEquiv V G).symm (f, β)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have h2 : MvPolynomial.monomial (Finsupp.single v n + f) (1 : k) =
        MvPolynomial.X v ^ n * MvPolynomial.monomial f 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hadd, h1, iha, h2, map_mul, map_pow, MvPolynomial.rename_X]; ring

private lemma monomial_single_add_eq {σ k : Type*} [CommRing k] (a : σ) (f : σ →₀ ℕ) :
    MvPolynomial.monomial (Finsupp.single a 1 + f) (1 : k) =
      MvPolynomial.X a * MvPolynomial.monomial f 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma reesBinomial_fiber_mem (k : Type*) [CommRing k]
    (G : SimpleGraph V) :
    ∀ (d : ℕ) (s : ℕ) {a b : V →₀ ℕ} {β γ : G.edgeSet →₀ ℕ},
      (β.sum fun _ m ↦ m) = d →
      (γ.sum fun _ m ↦ m) = d →
      (a.sum fun _ m ↦ m) = s →
      a + Finsupp.linearCombination ℕ G.edgeExponent β =
        b + Finsupp.linearCombination ℕ G.edgeExponent γ →
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial a (1 : k)) *
          MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1) -
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.monomial γ 1) ∈
        G.taylorSyzygyIdeal k ⊔
          (G.evenWalkBinomialIdeal k).map (MvPolynomial.rename Sum.inr) := by
  classical
  let J := G.taylorSyzygyIdeal k ⊔
    (G.evenWalkBinomialIdeal k).map (MvPolynomial.rename Sum.inr)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih_d =>
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih_s =>
      intro a b β γ hdβ hdγ hsa hdeg
      by_cases hd0 : d = 0
      · have hβ0 : β = 0 := by
          ext e; by_contra hne
          have : 1 ≤ β.sum fun _ m ↦ m := by
            classical
            exact le_trans (Nat.pos_of_ne_zero hne)
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne))
          omega
        have hγ0 : γ = 0 := by
          ext e; by_contra hne
          have : 1 ≤ γ.sum fun _ m ↦ m := by
            classical
            exact le_trans (Nat.pos_of_ne_zero hne)
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne))
          omega
        subst hβ0 hγ0
        simp only [map_zero, add_zero] at hdeg
        subst hdeg
        rw [sub_self]; exact Submodule.zero_mem J
      · by_cases hshare_edge : ∃ e₀ : G.edgeSet, 1 ≤ β e₀ ∧ 1 ≤ γ e₀
        · obtain ⟨e₀, hβe, hγe⟩ := hshare_edge
          obtain ⟨β', rfl⟩ := exists_add_of_le (finsupp_single_one_le hβe)
          obtain ⟨γ', rfl⟩ := exists_add_of_le (finsupp_single_one_le hγe)
          have hdβ' : (β'.sum fun _ m ↦ m) = d - 1 := by
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl] at hdβ; omega
          have hdγ' : (γ'.sum fun _ m ↦ m) = d - 1 := by
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl] at hdγ; omega
          have hdeg' : a + Finsupp.linearCombination ℕ G.edgeExponent β' =
              b + Finsupp.linearCombination ℕ G.edgeExponent γ' := by
            ext z
            have hz := congrArg (fun f ↦ f z) hdeg
            simp only [map_add, Finsupp.add_apply] at hz ⊢; omega
          have hih := ih_d (d - 1) (by omega) s hdβ' hdγ' hsa hdeg'
          have hfac : MvPolynomial.rename Sum.inl (MvPolynomial.monomial a (1 : k)) *
              MvPolynomial.rename Sum.inr (MvPolynomial.monomial (Finsupp.single e₀ 1 + β') 1) -
            MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
              MvPolynomial.rename Sum.inr (MvPolynomial.monomial (Finsupp.single e₀ 1 + γ') 1) =
            MvPolynomial.X (Sum.inr e₀) *
              (MvPolynomial.rename Sum.inl (MvPolynomial.monomial a 1) *
                MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) -
              MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
                MvPolynomial.rename Sum.inr (MvPolynomial.monomial γ' 1)) := by
            simp only [monomial_single_add_eq, map_mul, MvPolynomial.rename_X]; ring
          rw [hfac]
          exact Ideal.mul_mem_left J _ hih
        · by_cases hshare_vert : ∃ v₀ : V, 1 ≤ a v₀ ∧ 1 ≤ b v₀
          · obtain ⟨v₀, hav, hbv⟩ := hshare_vert
            obtain ⟨a', rfl⟩ := exists_add_of_le (finsupp_single_one_le hav)
            obtain ⟨b', rfl⟩ := exists_add_of_le (finsupp_single_one_le hbv)
            have hsa' : (a'.sum fun _ m ↦ m) = s - 1 := by
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_single_index rfl] at hsa; omega
            have hdeg' : a' + Finsupp.linearCombination ℕ G.edgeExponent β =
                b' + Finsupp.linearCombination ℕ G.edgeExponent γ := by
              ext z
              have hz := congrArg (fun f ↦ f z) hdeg
              simp only [Finsupp.add_apply] at hz ⊢; omega
            have hs_pos : 1 ≤ s := by
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_single_index rfl] at hsa; omega
            have hih := ih_s (s - 1) (by omega) hdβ hdγ hsa' hdeg'
            have hfac : MvPolynomial.rename Sum.inl
                (MvPolynomial.monomial (Finsupp.single v₀ 1 + a') (1 : k)) *
                MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1) -
              MvPolynomial.rename Sum.inl
                (MvPolynomial.monomial (Finsupp.single v₀ 1 + b') 1) *
                MvPolynomial.rename Sum.inr (MvPolynomial.monomial γ 1) =
              MvPolynomial.X (Sum.inl v₀) *
                (MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' 1) *
                  MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1) -
                MvPolynomial.rename Sum.inl (MvPolynomial.monomial b' 1) *
                  MvPolynomial.rename Sum.inr (MvPolynomial.monomial γ 1)) := by
              simp only [monomial_single_add_eq, map_mul, MvPolynomial.rename_X]; ring
            rw [hfac]
            exact Ideal.mul_mem_left J _ hih
          · by_cases hs0 : s = 0
            · have ha0 : a = 0 := by
                ext v; by_contra hne
                have : 1 ≤ a.sum fun _ m ↦ m := by
                  classical
                  exact le_trans (Nat.pos_of_ne_zero hne)
                    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Finsupp.mem_support_iff.mpr hne))
                omega
              have hsum_eq : (a.sum fun _ m ↦ m) + 2 * d = (b.sum fun _ m ↦ m) + 2 * d := by
                have hlin_sum : ∀ f : G.edgeSet →₀ ℕ,
                    (Finsupp.linearCombination ℕ G.edgeExponent f).sum (fun _ n ↦ n) =
                      2 * (f.sum fun _ n ↦ n) := by
                  intro f
                  induction f using Finsupp.induction with
                  | zero => simp
                  | single_add e m g he hm ihf =>
                    rw [map_add, Finsupp.linearCombination_single,
                      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                      Finsupp.sum_single_index rfl, ihf, mul_add]
                    rcases e with ⟨se, hse⟩
                    induction se using Sym2.ind with
                    | _ u v =>
                      change (m • (Finsupp.single u 1 + Finsupp.single v 1)).sum
                        (fun _ n ↦ n) + _ = _
                      rw [smul_add, Finsupp.smul_single', Finsupp.smul_single', mul_one,
                        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; omega
                have hc := congrArg (fun f ↦ f.sum fun _ n ↦ n) hdeg
                rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                  hlin_sum β, hlin_sum γ, hdβ, hdγ] at hc
                exact hc
              have hb_sum0 : (b.sum fun _ m ↦ m) = 0 := by omega
              have hb0 : b = 0 := by
                ext v; by_contra hne
                have : 1 ≤ b.sum fun _ m ↦ m := by
                  classical
                  exact le_trans (Nat.pos_of_ne_zero hne)
                    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Finsupp.mem_support_iff.mpr hne))
                omega
              subst ha0 hb0
              simp only [zero_add] at hdeg
              simp only [MvPolynomial.monomial_zero', map_one, one_mul, ← map_sub]
              refine Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ?_)
              rw [← edgeToricIdeal_eq_evenWalkBinomialIdeal]
              exact TauCeti.monomial_sub_monomial_mem_toricIdeal hdeg
            · -- Core Taylor reduction: |a| ≥ 1, d ≥ 1, disjoint edge & vertex supports
              have hex_w : ∃ w ∈ a.support, True := by
                by_contra! hall
                have ha0 : a = 0 := Finsupp.support_eq_empty.mp
                  (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hall v hv)
                rw [ha0, Finsupp.sum_zero_index] at hsa; omega
              obtain ⟨w, hw_mem, -⟩ := hex_w
              have haw : 1 ≤ a w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw_mem)
              have hbw : b w = 0 := by
                by_contra hbw_ne
                exact hshare_vert ⟨w, haw, Nat.pos_of_ne_zero hbw_ne⟩
              have hlt_γw : Finsupp.linearCombination ℕ G.edgeExponent β w <
                  Finsupp.linearCombination ℕ G.edgeExponent γ w := by
                have hw_eq := congrArg (fun f ↦ f w) hdeg
                simp only [Finsupp.add_apply, hbw, zero_add] at hw_eq
                omega
              have hlt_0γw : Finsupp.linearCombination ℕ G.edgeExponent 0 w <
                  Finsupp.linearCombination ℕ G.edgeExponent γ w := by
                simpa using hlt_γw.trans_le' (Nat.zero_le _)
              obtain ⟨e₂, v, hγe₂, hwv⟩ := exists_edge_of_lt_linearCombination hlt_0γw
              simp only [Finsupp.coe_zero, Pi.zero_apply] at hγe₂
              have hγe₂_le : 1 ≤ γ e₂ := hγe₂
              have hwv_edge : s(w, v) ∈ G.edgeSet := hwv ▸ e₂.2
              have he₂_eq : e₂ = ⟨s(w, v), hwv_edge⟩ := Subtype.ext hwv.symm
              by_cases hβv : 1 ≤ Finsupp.linearCombination ℕ G.edgeExponent β v
              · have hlt_0βv : Finsupp.linearCombination ℕ G.edgeExponent 0 v <
                    Finsupp.linearCombination ℕ G.edgeExponent β v := by
                  simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hβv
                obtain ⟨e₁, u, hβe₁, hvu⟩ := exists_edge_of_lt_linearCombination hlt_0βv
                simp only [Finsupp.coe_zero, Pi.zero_apply] at hβe₁
                have hβe₁_le : 1 ≤ β e₁ := hβe₁
                have hvu_edge : s(v, u) ∈ G.edgeSet := hvu ▸ e₁.2
                have he₁_eq : e₁ = ⟨s(v, u), hvu_edge⟩ := Subtype.ext hvu.symm
                obtain ⟨a_rem, rfl⟩ := exists_add_of_le (finsupp_single_one_le haw)
                obtain ⟨β_rem, rfl⟩ := exists_add_of_le (finsupp_single_one_le hβe₁_le)
                let a' := Finsupp.single u 1 + a_rem
                let β' := Finsupp.single e₂ 1 + β_rem
                have hstep_mem :
                    MvPolynomial.rename Sum.inl
                        (MvPolynomial.monomial (Finsupp.single w 1 + a_rem) (1 : k)) *
                      MvPolynomial.rename Sum.inr
                        (MvPolynomial.monomial (Finsupp.single e₁ 1 + β_rem) 1) -
                    MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' 1) *
                      MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) ∈ J := by
                  have huv_mem : s(u, v) ∈ G.edgeSet :=
                    G.mem_edgeSet.mpr (G.mem_edgeSet.mp hvu_edge).symm
                  have hvw_mem : s(v, w) ∈ G.edgeSet :=
                    G.mem_edgeSet.mpr (G.mem_edgeSet.mp hwv_edge).symm
                  have hadj_mem := G.adjacentEdgeSyzygy_mem_taylorSyzygyIdeal k huv_mem hvw_mem
                  have he₁_uv : (⟨s(u, v), huv_mem⟩ : G.edgeSet) = e₁ :=
                    Subtype.ext (Sym2.eq_swap.trans hvu)
                  have he₂_vw : (⟨s(v, w), hvw_mem⟩ : G.edgeSet) = e₂ :=
                    Subtype.ext (Sym2.eq_swap.trans hwv)
                  have hadj_eq : G.adjacentEdgeSyzygy k huv_mem hvw_mem =
                      MvPolynomial.X (Sum.inl w) * MvPolynomial.X (Sum.inr e₁) -
                        MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr e₂) := by
                    rw [adjacentEdgeSyzygy_def, he₁_uv, he₂_vw]
                  rw [hadj_eq] at hadj_mem
                  have hmul :
                      MvPolynomial.rename Sum.inl
                          (MvPolynomial.monomial (Finsupp.single w 1 + a_rem) (1 : k)) *
                        MvPolynomial.rename Sum.inr
                          (MvPolynomial.monomial (Finsupp.single e₁ 1 + β_rem) 1) -
                      MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' 1) *
                        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) =
                      (MvPolynomial.rename Sum.inl (MvPolynomial.monomial a_rem 1) *
                        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β_rem 1)) *
                        (MvPolynomial.X (Sum.inl w) * MvPolynomial.X (Sum.inr e₁) -
                          MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr e₂)) := by
                    simp only [a', β', monomial_single_add_eq, map_mul, MvPolynomial.rename_X]
                    ring
                  rw [hmul]
                  exact Ideal.mul_mem_left J _ (Ideal.mem_sup_left hadj_mem)
                obtain ⟨γ_rem, rfl⟩ := exists_add_of_le (finsupp_single_one_le hγe₂_le)
                have hdβ_rem : (β_rem.sum fun _ m ↦ m) = d - 1 := by
                  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                    Finsupp.sum_single_index rfl] at hdβ; omega
                have hdγ_rem : (γ_rem.sum fun _ m ↦ m) = d - 1 := by
                  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                    Finsupp.sum_single_index rfl] at hdγ; omega
                have hdeg_rem : a' + Finsupp.linearCombination ℕ G.edgeExponent β_rem =
                    b + Finsupp.linearCombination ℕ G.edgeExponent γ_rem := by
                  ext z
                  have hz := congrArg (fun f ↦ f z) hdeg
                  simp only [a', map_add, Finsupp.add_apply, Finsupp.linearCombination_single,
                    one_smul, he₁_eq, he₂_eq, edgeExponent_mk, Finsupp.single_apply] at hz ⊢
                  omega
                have hih := ih_d (d - 1) (by omega) (a'.sum fun _ m ↦ m)
                  hdβ_rem hdγ_rem rfl hdeg_rem
                have hrem_mem :
                    MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' (1 : k)) *
                      MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) -
                    MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
                      MvPolynomial.rename Sum.inr
                        (MvPolynomial.monomial (Finsupp.single e₂ 1 + γ_rem) 1) ∈ J := by
                  have hfac :
                      MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' (1 : k)) *
                        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) -
                      MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
                        MvPolynomial.rename Sum.inr
                          (MvPolynomial.monomial (Finsupp.single e₂ 1 + γ_rem) 1) =
                      MvPolynomial.X (Sum.inr e₂) *
                        (MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' 1) *
                          MvPolynomial.rename Sum.inr (MvPolynomial.monomial β_rem 1) -
                        MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
                          MvPolynomial.rename Sum.inr (MvPolynomial.monomial γ_rem 1)) := by
                    simp only [β', monomial_single_add_eq, map_mul, MvPolynomial.rename_X]; ring
                  rw [hfac]
                  exact Ideal.mul_mem_left J _ hih
                have hsum := Ideal.add_mem J hstep_mem hrem_mem
                simpa only [sub_add_sub_cancel] using hsum
              · -- Case 2: deg_β(v) = 0, so a ≥ α_G(e₂)!
                have hβv0 : Finsupp.linearCombination ℕ G.edgeExponent β v = 0 := by omega
                have hav : 1 ≤ a v := by
                  have hv_eq := congrArg (fun f ↦ f v) hdeg
                  have hγv_ge : 1 ≤ Finsupp.linearCombination ℕ G.edgeExponent γ v := by
                    obtain ⟨γ_rem, hγ_eq⟩ := exists_add_of_le (finsupp_single_one_le hγe₂_le)
                    rw [hγ_eq, map_add, Finsupp.add_apply, Finsupp.linearCombination_single,
                      one_smul, he₂_eq, edgeExponent_mk, Finsupp.add_apply, Finsupp.single_apply,
                      Finsupp.single_apply]
                    have hwv_ne : w ≠ v := G.ne_of_adj (G.mem_edgeSet.mp hwv_edge)
                    simp [hwv_ne]
                  simp only [Finsupp.add_apply, hβv0, add_zero] at hv_eq
                  omega
                have ha_ge_e2 : G.edgeExponent e₂ ≤ a := by
                  intro z
                  rw [he₂_eq, edgeExponent_mk, Finsupp.add_apply, Finsupp.single_apply,
                    Finsupp.single_apply]
                  have hwv_ne : w ≠ v := G.ne_of_adj (G.mem_edgeSet.mp hwv_edge)
                  by_cases hzw : w = z
                  · subst hzw; simpa [hwv_ne.symm] using haw
                  · by_cases hzv : v = z
                    · subst hzv; simpa [hwv_ne] using hav
                    · simp [hzw, hzv]
                have hex_e1 : ∃ e₁ ∈ β.support, True := by
                  by_contra! hall
                  have hβ0 : β = 0 := Finsupp.support_eq_empty.mp
                    (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ hall e he)
                  rw [hβ0, Finsupp.sum_zero_index] at hdβ; omega
                obtain ⟨e₁, he₁_mem, -⟩ := hex_e1
                have hβe₁ : 1 ≤ β e₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₁_mem)
                let c₁ := taylorCofactor G.edgeExponent e₁ e₂
                let c₂ := taylorCofactor G.edgeExponent e₂ e₁
                have hc₁_le_a : c₁ ≤ a := by
                  refine le_trans (fun z ↦ ?_) ha_ge_e2
                  simp only [c₁, taylorCofactor_def, Finsupp.tsub_apply, Finsupp.sup_apply]
                  omega
                obtain ⟨a_rem, rfl⟩ := exists_add_of_le hc₁_le_a
                obtain ⟨β_rem, rfl⟩ := exists_add_of_le (finsupp_single_one_le hβe₁)
                let a' := c₂ + a_rem
                let β' := Finsupp.single e₂ 1 + β_rem
                have hstep_mem :
                    MvPolynomial.rename Sum.inl (MvPolynomial.monomial (c₁ + a_rem) (1 : k)) *
                      MvPolynomial.rename Sum.inr
                        (MvPolynomial.monomial (Finsupp.single e₁ 1 + β_rem) 1) -
                    MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' 1) *
                      MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) ∈ J := by
                  have htay := G.taylorSyzygy_mem_taylorSyzygyIdeal k e₁ e₂
                  have hm_add : ∀ f g : V →₀ ℕ,
                      MvPolynomial.monomial (f + g) (1 : k) =
                        MvPolynomial.monomial f 1 * MvPolynomial.monomial g 1 := fun f g ↦ by
                    rw [MvPolynomial.monomial_mul_monomial, one_mul]
                  have hmul :
                      MvPolynomial.rename Sum.inl (MvPolynomial.monomial (c₁ + a_rem) (1 : k)) *
                        MvPolynomial.rename Sum.inr
                          (MvPolynomial.monomial (Finsupp.single e₁ 1 + β_rem) 1) -
                      MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' 1) *
                        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) =
                      (MvPolynomial.rename Sum.inl (MvPolynomial.monomial a_rem 1) *
                        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β_rem 1)) *
                        G.taylorSyzygy k e₁ e₂ := by
                    rw [taylorSyzygy_def]
                    simp only [a', β', c₁, c₂, hm_add, monomial_single_add_eq, map_mul,
                      MvPolynomial.rename_X]
                    ring
                  rw [hmul]
                  exact Ideal.mul_mem_left J _ (Ideal.mem_sup_left htay)
                obtain ⟨γ_rem, rfl⟩ := exists_add_of_le (finsupp_single_one_le hγe₂_le)
                have hdβ_rem : (β_rem.sum fun _ m ↦ m) = d - 1 := by
                  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                    Finsupp.sum_single_index rfl] at hdβ; omega
                have hdγ_rem : (γ_rem.sum fun _ m ↦ m) = d - 1 := by
                  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                    Finsupp.sum_single_index rfl] at hdγ; omega
                have hdeg_rem : a' + Finsupp.linearCombination ℕ G.edgeExponent β_rem =
                    b + Finsupp.linearCombination ℕ G.edgeExponent γ_rem := by
                  ext z
                  have hz := congrArg (fun f ↦ f z) hdeg
                  have hcof1 := congrArg (fun f ↦ f z)
                    (taylorCofactor_add_self G.edgeExponent e₁ e₂)
                  have hcof2 := congrArg (fun f ↦ f z)
                    (taylorCofactor_add_self G.edgeExponent e₂ e₁)
                  have hlcm : taylorLcm G.edgeExponent e₂ e₁ = taylorLcm G.edgeExponent e₁ e₂ := by
                    simp only [taylorLcm_def, sup_comm]
                  rw [hlcm] at hcof2
                  simp only [a', c₁, c₂, map_add, Finsupp.add_apply,
                    Finsupp.linearCombination_single, one_smul] at hz hcof1 hcof2 ⊢
                  omega
                have hih := ih_d (d - 1) (by omega) (a'.sum fun _ m ↦ m)
                  hdβ_rem hdγ_rem rfl hdeg_rem
                have hrem_mem :
                    MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' (1 : k)) *
                      MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) -
                    MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
                      MvPolynomial.rename Sum.inr
                        (MvPolynomial.monomial (Finsupp.single e₂ 1 + γ_rem) 1) ∈ J := by
                  have hfac :
                      MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' (1 : k)) *
                        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β' 1) -
                      MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
                        MvPolynomial.rename Sum.inr
                          (MvPolynomial.monomial (Finsupp.single e₂ 1 + γ_rem) 1) =
                      MvPolynomial.X (Sum.inr e₂) *
                        (MvPolynomial.rename Sum.inl (MvPolynomial.monomial a' 1) *
                          MvPolynomial.rename Sum.inr (MvPolynomial.monomial β_rem 1) -
                        MvPolynomial.rename Sum.inl (MvPolynomial.monomial b 1) *
                          MvPolynomial.rename Sum.inr (MvPolynomial.monomial γ_rem 1)) := by
                    simp only [β', monomial_single_add_eq, map_mul, MvPolynomial.rename_X]; ring
                  rw [hfac]
                  exact Ideal.mul_mem_left J _ hih
                have hsum := Ideal.add_mem J hstep_mem hrem_mem
                simpa only [sub_add_sub_cancel] using hsum

/-- **Villarreal's theorem (Rees defining ideal)**: `G.edgeReesDefiningIdeal k` is generated by
the pairwise Taylor syzygies together with the lifted even closed walk binomials. -/
theorem edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_evenWalkBinomialIdeal
    (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeReesDefiningIdeal k =
      G.taylorSyzygyIdeal k ⊔
        (G.evenWalkBinomialIdeal k).map (MvPolynomial.rename Sum.inr) := by
  classical
  apply le_antisymm
  · intro P hP
    rw [mem_edgeReesDefiningIdeal_iff] at hP
    let deg : ((V ⊕ G.edgeSet) →₀ ℕ) → (V →₀ ℕ) × ℕ := fun u ↦
      let p := reesSplitEquiv V G u
      (p.1 + Finsupp.linearCombination ℕ G.edgeExponent p.2, p.2.sum fun _ m ↦ m)
    refine mem_ideal_of_sum_coeff_eq_zero _ deg (fun u₁ u₂ hdeg ↦ ?_) P (fun ⟨m, d⟩ ↦ ?_)
    · let a := (reesSplitEquiv V G u₁).1
      let β := (reesSplitEquiv V G u₁).2
      let b := (reesSplitEquiv V G u₂).1
      let γ := (reesSplitEquiv V G u₂).2
      have hu₁ : u₁ = (reesSplitEquiv V G).symm (a, β) :=
        ((reesSplitEquiv V G).symm_apply_apply u₁).symm
      have hu₂ : u₂ = (reesSplitEquiv V G).symm (b, γ) :=
        ((reesSplitEquiv V G).symm_apply_apply u₂).symm
      rw [hu₁, hu₂, monomial_reesSplitEquiv_symm, monomial_reesSplitEquiv_symm]
      have hd1 : a + Finsupp.linearCombination ℕ G.edgeExponent β =
          b + Finsupp.linearCombination ℕ G.edgeExponent γ :=
        congrArg Prod.fst hdeg
      have hd2 : (β.sum fun _ n ↦ n) = (γ.sum fun _ n ↦ n) :=
        congrArg Prod.snd hdeg
      exact reesBinomial_fiber_mem k G (γ.sum fun _ n ↦ n) (a.sum fun _ n ↦ n) hd2 rfl rfl hd1
    · have hcoeff : ((G.edgeReesHom k P : (MvPolynomial V k)[X]).coeff d).coeff m = 0 := by
        rw [hP, ZeroMemClass.coe_zero, Polynomial.coeff_zero]
        simp [AddMonoidAlgebra.coeff_zero]
      have hP_sum : P = ∑ u ∈ P.support,
          MvPolynomial.C (P.coeff u) * MvPolynomial.monomial u 1 := by
        conv_lhs => rw [P.as_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have hcoe : ((G.edgeReesHom k P : (MvPolynomial V k)[X])) =
          ∑ x ∈ P.support,
            (G.edgeReesHom k (MvPolynomial.C (P.coeff x) * MvPolynomial.monomial x 1) :
              (MvPolynomial V k)[X]) := by
        conv_lhs => rw [hP_sum, map_sum]
        exact map_sum (reesAlgebra (G.edgeIdeal k)).val _ _
      have hcoeff_sum :
          ((G.edgeReesHom k P : (MvPolynomial V k)[X]).coeff d) =
          ∑ x ∈ P.support,
            (G.edgeReesHom k (MvPolynomial.C (P.coeff x) * MvPolynomial.monomial x 1) :
              (MvPolynomial V k)[X]).coeff d := by
        rw [hcoe]
        exact map_sum (Polynomial.lcoeff (MvPolynomial V k) d) _ _
      rw [hcoeff_sum, MvPolynomial.coeff_sum] at hcoeff
      have hterm : ∀ u ∈ P.support,
          (if deg u = (m, d) then P.coeff u else 0) =
          ((G.edgeReesHom k (MvPolynomial.C (P.coeff u) * MvPolynomial.monomial u 1) :
            (MvPolynomial V k)[X]).coeff d).coeff m := by
        intro u _
        have hu_eq : MvPolynomial.C (P.coeff u) * MvPolynomial.monomial u (1 : k) =
            MvPolynomial.rename Sum.inl
              (MvPolynomial.monomial (reesSplitEquiv V G u).1 (P.coeff u)) *
              MvPolynomial.rename Sum.inr (MvPolynomial.monomial (reesSplitEquiv V G u).2 1) := by
          have h1 : MvPolynomial.monomial u (1 : k) =
              MvPolynomial.monomial ((reesSplitEquiv V G).symm (reesSplitEquiv V G u)) 1 := by simp
          rw [h1, monomial_reesSplitEquiv_symm, ← mul_assoc, ← MvPolynomial.rename_C Sum.inl,
            ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
        have hmon : (G.edgeReesHom k (MvPolynomial.C (P.coeff u) * MvPolynomial.monomial u 1) :
            (MvPolynomial V k)[X]) =
            Polynomial.monomial ((deg u).2) (MvPolynomial.monomial (deg u).1 (P.coeff u)) := by
          rw [hu_eq]
          let b := (reesSplitEquiv V G u).2
          have hb : ∀ f : G.edgeSet →₀ ℕ,
              (G.edgeReesHom k (MvPolynomial.rename Sum.inr (MvPolynomial.monomial f 1)) :
                (MvPolynomial V k)[X]) =
              Polynomial.monomial (f.sum fun _ n ↦ n)
                (MvPolynomial.monomial (Finsupp.linearCombination ℕ G.edgeExponent f) 1) := by
            intro f
            induction f using Finsupp.induction with
            | zero => simp
            | single_add e n g he hn ihf =>
              have hmul : MvPolynomial.monomial (Finsupp.single e n + g) (1 : k) =
                  MvPolynomial.X e ^ n * MvPolynomial.monomial g 1 := by
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              rw [hmul, map_mul, map_pow, MvPolynomial.rename_X, map_mul, map_pow,
                edgeReesHom_X_inr, Subalgebra.coe_mul, Subalgebra.coe_pow,
                reesAlgebra.coe_monomialDegreeOne, ihf, ← monomial_edgeExponent,
                Polynomial.monomial_pow, Polynomial.monomial_mul_monomial,
                MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_pow, one_mul,
                Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_single_index rfl, one_mul, map_add, Finsupp.linearCombination_single]
          rw [map_mul, edgeReesHom_rename_inl, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
            Polynomial.algebraMap_eq, hb b, ← Polynomial.monomial_zero_left,
            Polynomial.monomial_mul_monomial, zero_add, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, Polynomial.coeff_monomial_apply]
        by_cases hd_eq : (deg u).2 = d
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hd_eq)), MvPolynomial.coeff_monomial]
          by_cases hm_eq : (deg u).1 = m
          · have hpair : deg u = (m, d) := Prod.ext hm_eq hd_eq
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm_eq)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpair))]
          · have hpair : deg u ≠ (m, d) := fun h ↦ hm_eq (congrArg Prod.fst h)
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm_eq h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hpair h))]
        · have hpair : deg u ≠ (m, d) := fun h ↦ hd_eq (congrArg Prod.snd h)
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hd_eq h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hpair h)),
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [Finset.sum_congr rfl hterm, hcoeff]
  · refine sup_le (G.taylorSyzygyIdeal_le_edgeReesDefiningIdeal k) ?_
    rw [Ideal.map_le_iff_le_comap, comap_rename_inr_edgeReesDefiningIdeal]
    exact evenWalkBinomialIdeal_le_edgeToricIdeal k G

/-- **Villarreal's theorem (primitive walk + Taylor presentation of the Rees defining ideal)**:
`G.edgeReesDefiningIdeal k` is generated by the pairwise Taylor syzygies together with the lifted
primitive even closed walk binomials of half-length `t ≥ 2`. -/
theorem edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_primitiveEvenWalkBinomialIdeal
    (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeReesDefiningIdeal k =
      G.taylorSyzygyIdeal k ⊔
        (G.primitiveEvenWalkBinomialIdeal k).map (MvPolynomial.rename Sum.inr) := by
  rw [edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_evenWalkBinomialIdeal,
    evenWalkBinomialIdeal_eq_primitiveEvenWalkBinomialIdeal]

end VillarrealReesIdeal

/-! ### Explicit witnesses -/

section Witnesses

/-- On the edgeless graph `⊥`, the edge toric ideal is `⊥`. -/
@[simp]
theorem edgeToricIdeal_bot (k : Type*) [CommRing k] :
    (⊥ : SimpleGraph V).edgeToricIdeal k = ⊥ := by
  rw [edgeToricIdeal_eq_evenWalkBinomialIdeal, evenWalkBinomialIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨t, W, rfl⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact W.binomial_eq_zero_of_le_one k (Nat.zero_le 1)
  · exact False.elim ((SimpleGraph.bot_adj _ _).mp (W.adj_odd ⟨0, ht⟩))

/-- On the edgeless graph `⊥`, the flattened Rees defining ideal is `⊥`. -/
@[simp]
theorem edgeReesDefiningIdeal_bot (k : Type*) [CommRing k] :
    (⊥ : SimpleGraph V).edgeReesDefiningIdeal k = ⊥ := by
  classical
  rw [edgeReesDefiningIdeal_eq_taylorSyzygyIdeal_sup_map_evenWalkBinomialIdeal,
    ← edgeToricIdeal_eq_evenWalkBinomialIdeal, edgeToricIdeal_bot, Ideal.map_bot, sup_bot_eq,
    taylorSyzygyIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨⟨s, h⟩, _⟩
  simp [SimpleGraph.edgeSet_bot] at h

/-- On `K_4`, the `4`-cycle `(0, 1, 2, 3, 0)` has nonzero walk binomial over any nontrivial
commutative ring `k`. -/
theorem fourCycle_binomial_ne_zero (k : Type*) [CommRing k] [Nontrivial k] :
    fourCycleEvenClosedWalk.binomial k ≠ 0 := by
  let W := fourCycleEvenClosedWalk
  have heven : W.evenMonomial k =
      MvPolynomial.monomial (Finsupp.single (W.evenEdgeElem 0) 1 +
        Finsupp.single (W.evenEdgeElem 1) 1) 1 := by
    rw [EvenClosedWalk.evenMonomial_def, Fin.prod_univ_two, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hodd : W.oddMonomial k =
      MvPolynomial.monomial (Finsupp.single (W.oddEdgeElem 0) 1 +
        Finsupp.single (W.oddEdgeElem 1) 1) 1 := by
    rw [EvenClosedWalk.oddMonomial_def, Fin.prod_univ_two, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
  intro h0
  have hc := congrArg (fun p : MvPolynomial _ k ↦
    p.coeff (Finsupp.single (W.evenEdgeElem 0) 1 + Finsupp.single (W.evenEdgeElem 1) 1)) h0
  rw [EvenClosedWalk.binomial_def, heven, hodd, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    MvPolynomial.coeff_monomial] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hne : Finsupp.single (W.oddEdgeElem 0) 1 + Finsupp.single (W.oddEdgeElem 1) 1 ≠
      Finsupp.single (W.evenEdgeElem 0) 1 + Finsupp.single (W.evenEdgeElem 1) 1 := by
    intro heq
    have happ := congrArg (fun f ↦ f (W.oddEdgeElem 0)) heq
    have h01 : W.oddEdgeElem 0 ≠ W.evenEdgeElem 0 := by
      intro h; have hs := Subtype.ext_iff.mp h
      revert hs; decide
    have h02 : W.oddEdgeElem 0 ≠ W.evenEdgeElem 1 := by
      intro h; have hs := Subtype.ext_iff.mp h
      revert hs; decide
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h02] at happ
    omega
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), sub_zero] at hc
  exact one_ne_zero hc

/-- Over a nontrivial commutative ring `k`, `K_4` has a nonzero edge toric ideal. -/
theorem edgeToricIdeal_top_fin_four_ne_bot (k : Type*) [CommRing k] [Nontrivial k] :
    (⊤ : SimpleGraph (Fin 4)).edgeToricIdeal k ≠ ⊥ := by
  intro hbot
  have hmem := fourCycleEvenClosedWalk.binomial_mem_edgeToricIdeal k
  rw [hbot, Ideal.mem_bot] at hmem
  exact fourCycle_binomial_ne_zero k hmem

/-- Over a nontrivial commutative ring `k`, `K_4` has a proper edge toric ideal. -/
theorem edgeToricIdeal_top_fin_four_ne_top (k : Type*) [CommRing k] [Nontrivial k] :
    (⊤ : SimpleGraph (Fin 4)).edgeToricIdeal k ≠ ⊤ := by
  let e01 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by simp⟩
  intro htop
  have hmem :
      (MvPolynomial.X e01 : MvPolynomial _ k) ∈ (⊤ : SimpleGraph (Fin 4)).edgeToricIdeal k := by
    rw [htop]; trivial
  rw [mem_edgeToricIdeal_iff, edgeToricHom_X] at hmem
  have heval := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : k))) hmem
  simp [e01] at heval

end Witnesses

end SimpleGraph
