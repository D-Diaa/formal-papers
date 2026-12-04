module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.SymEmbedding

/-!
# Descent Sets and Block Decompositions of Composition Coarsenings

Descent sets of strong compositions $\alpha \in \mathrm{List}\,\mathbb{N}_+$, the descent-set
characterization of the coarsening partial order `NSym.Coarsens`, explicit block-decomposition
equivalences `NSym.coarsenBlocksEquiv`, and the Ballantine–Daugherty–Hicks–Mason–Niese (BDHMN)
block-length and last-part products `NSym.coarsenBlockLengthsProd` and
`NSym.coarsenLastPartsProd`.

## Main declarations

- **Descent sets**: `NSym.descentSet`, `NSym.descentSet_def`, `NSym.descentSet_nil`,
  `NSym.descentSet_singleton`, `NSym.mem_descentSet_iff`,
  `NSym.lt_compWeight_of_mem_descentSet`, `NSym.pos_of_mem_descentSet`,
  `NSym.descentSet_replicate_one`, `NSym.descentSet_two_cons_replicate_one`.
- **Coarsening via descents**: `NSym.coarsens_iff_descentSet`, `NSym.instDecidableCoarsens`,
  `NSym.coarsens_replicate_one`, `NSym.coarsens_two_cons_replicate_one_iff`.
- **Coarsening blocks and BDHMN products**: `NSym.coarsenBlocksEquiv`,
  `NSym.coarsenBlocksEquiv_apply`, `NSym.coarsenBlockLengthsProd`,
  `NSym.coarsenBlockLengthsProd_eq_zero_of_not_coarsens`,
  `NSym.coarsenBlockLengthsProd_pos_of_coarsens`, `NSym.coarsenBlockLengthsProd_self`,
  `NSym.coarsenBlockLengthsProd_of_flatten`, `NSym.coarsenLastPartsProd`,
  `NSym.coarsenLastPartsProd_eq_zero_of_not_coarsens`,
  `NSym.coarsenLastPartsProd_pos_of_coarsens`, `NSym.coarsenLastPartsProd_self`,
  `NSym.coarsenLastPartsProd_of_flatten`, `NSym.coarsenLastPartsProd_replicate_one`,
  `NSym.coarsenLastPartsProd_two_cons_replicate_one`.
-/

public section

namespace NSym

open Finset

/-! ### Descent Sets, Block Decomposition of Coarsenings, and BDHMN Statistics -/

section DescentAndBlocks

/-- The descent set $\mathrm{Des}(\alpha) \subseteq \{1, \dots, |\alpha| - 1\}$ of a strong
composition $\alpha$, consisting of all strict partial prefix sums of parts of $\alpha$. -/
def descentSet (α : List ℕ+) : Finset ℕ :=
  (Finset.univ : Finset (Fin (α.length - 1))).image fun i ↦ compWeight (α.take (i.val + 1))

/-- Definitional expansion of `NSym.descentSet`. -/
theorem descentSet_def (α : List ℕ+) : descentSet α =
    (Finset.univ : Finset (Fin (α.length - 1))).image
      fun i ↦ compWeight (α.take (i.val + 1)) := by
  unfold descentSet; rfl

@[simp] theorem descentSet_nil : descentSet [] = ∅ := by rw [descentSet_def]; simp

@[simp] theorem descentSet_singleton (a : ℕ+) : descentSet [a] = ∅ := by
  rw [descentSet_def]; simp

/-- Membership characterization for `NSym.descentSet`. -/
theorem mem_descentSet_iff {α : List ℕ+} {k : ℕ} :
    k ∈ descentSet α ↔ ∃ i : ℕ, i + 1 < α.length ∧ compWeight (α.take (i + 1)) = k := by
  rw [descentSet_def, mem_image]
  exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i.val, by have := i.isLt; omega, h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨⟨i, by omega⟩, mem_univ _, h⟩⟩

private lemma mem_descentSet_iff_append {α : List ℕ+} {k : ℕ} :
    k ∈ descentSet α ↔
      ∃ u v : List ℕ+, u ≠ [] ∧ v ≠ [] ∧ u ++ v = α ∧ compWeight u = k := by
  rw [mem_descentSet_iff]; constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨α.take (i + 1), α.drop (i + 1), fun h ↦ ?_, fun h ↦ ?_,
      List.take_append_drop _ _, rfl⟩
    · have hl := congrArg List.length h
      rw [List.length_take_of_le (by omega), List.length_nil] at hl; omega
    · have hl := congrArg List.length h; rw [List.length_drop, List.length_nil] at hl; omega
  · rintro ⟨u, v, hu, hv, rfl, rfl⟩
    exact ⟨u.length - 1, by
      have := List.length_pos_iff.mpr hu; have := List.length_pos_iff.mpr hv
      rw [List.length_append]; omega,
      by rw [Nat.sub_add_cancel (List.length_pos_iff.mpr hu), List.take_left]⟩

/-- Every element of `NSym.descentSet α` is strictly smaller than `compWeight α`. -/
theorem lt_compWeight_of_mem_descentSet {α : List ℕ+} {k : ℕ} (hk : k ∈ descentSet α) :
    k < compWeight α := by
  rcases mem_descentSet_iff_append.mp hk with ⟨_, v, _, hv, rfl, rfl⟩; rw [compWeight_append]
  have := Nat.pos_iff_ne_zero.mpr (mt compWeight_eq_zero_iff.mp hv); omega

/-- Every element of `NSym.descentSet α` is strictly positive. -/
theorem pos_of_mem_descentSet {α : List ℕ+} {k : ℕ} (hk : k ∈ descentSet α) : 0 < k := by
  rcases mem_descentSet_iff_append.mp hk with ⟨u, _, hu, _, _, rfl⟩
  exact Nat.pos_iff_ne_zero.mpr (mt compWeight_eq_zero_iff.mp hu)

private lemma descentSet_cons_of_ne_nil (a : ℕ+) {t : List ℕ+} (ht : t ≠ []) :
    descentSet (a :: t) = insert a.val ((descentSet t).image (a.val + ·)) := by
  ext k; simp only [mem_descentSet_iff, mem_insert, mem_image, List.length_cons]; constructor
  · rintro ⟨i, hi, rfl⟩; cases i with
    | zero => left; simp
    | succ j =>
      right; exact ⟨compWeight (t.take (j + 1)), ⟨j, by omega, rfl⟩,
        by simp [List.take_succ_cons]⟩
  · rintro (rfl | ⟨m, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨0, by simp [List.length_pos_iff.mpr ht], by simp⟩
    · exact ⟨j + 1, by omega, by simp [List.take_succ_cons]⟩

/-- The descent set of `List.replicate n (1 : ℕ+)` is `Finset.Ico 1 n`. -/
theorem descentSet_replicate_one (n : ℕ) :
    descentSet (List.replicate n (1 : ℕ+)) = Finset.Ico 1 n := by
  ext k; rw [mem_descentSet_iff, mem_Ico]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.length_replicate] at hi
    rw [List.take_replicate, Nat.min_eq_left hi.le, compWeight_replicate_one]; omega
  · rintro ⟨hk1, hkn⟩; refine ⟨k - 1, by rw [List.length_replicate]; omega, ?_⟩
    rw [Nat.sub_add_cancel hk1, List.take_replicate, Nat.min_eq_left hkn.le,
      compWeight_replicate_one]

/-- The descent set of `(2 : ℕ+) :: List.replicate m 1` is `Finset.Ico 2 (m + 2)`. -/
theorem descentSet_two_cons_replicate_one (m : ℕ) :
    descentSet ((2 : ℕ+) :: List.replicate m 1) = Finset.Ico 2 (m + 2) := by
  ext k; rw [mem_descentSet_iff, mem_Ico]; constructor
  · rintro ⟨i, hi, rfl⟩; simp only [List.length_cons, List.length_replicate] at hi
    rw [List.take_succ_cons, compWeight_cons, List.take_replicate,
      Nat.min_eq_left (by omega : i ≤ m), compWeight_replicate_one, PNat.val_ofNat]; omega
  · rintro ⟨hk2, hkm⟩; refine ⟨k - 2, ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate]; omega
    · rw [show k - 2 + 1 = (k - 2) + 1 from rfl, List.take_succ_cons, compWeight_cons,
        List.take_replicate, Nat.min_eq_left (by omega : k - 2 ≤ m), compWeight_replicate_one,
        PNat.val_ofNat]; omega

private def takeWeight? (w : ℕ) : List ℕ+ → Option (List ℕ+ × List ℕ+)
  | [] => if w = 0 then some ([], []) else none
  | b :: β => if w = 0 then some ([], b :: β)
    else if b.val ≤ w then (takeWeight? (w - b.val) β).map fun (u, v) ↦ (b :: u, v) else none

private theorem takeWeight?_eq_some_iff {w : ℕ} {β u v : List ℕ+} :
    takeWeight? w β = some (u, v) ↔ u ++ v = β ∧ compWeight u = w := by
  induction β generalizing w u v with
  | nil =>
    rw [takeWeight?]; split_ifs with hw
    · subst hw; simp [compWeight_eq_zero_iff]; tauto
    · simp only [false_iff, not_and]; rintro huv hcu
      rcases List.append_eq_nil_iff.mp huv with ⟨rfl, rfl⟩; exact hw hcu.symm
  | cons b β' ih =>
    rw [takeWeight?]; by_cases hw : w = 0
    · subst hw; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      refine ⟨by rintro ⟨rfl, rfl⟩; simp, fun ⟨huv, hcu⟩ ↦ ?_⟩
      exact ⟨(compWeight_eq_zero_iff.mp hcu).symm, by
        simpa [compWeight_eq_zero_iff.mp hcu] using huv.symm⟩
    · simp only [hw, ↓reduceIte]; split_ifs with hle
      · rw [Option.map_eq_some_iff]; constructor
        · rintro ⟨⟨u', v'⟩, htw, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases ih.mp htw with ⟨huv', hcu'⟩
          exact ⟨by rw [List.cons_append, huv'], by rw [compWeight_cons, hcu']; omega⟩
        · rintro ⟨huv, hcu⟩; rcases u with _ | ⟨c, u'⟩
          · simp at hcu; exact absurd hcu.symm hw
          · rcases List.cons.inj (by simpa using huv) with ⟨rfl, huv'⟩
            rw [compWeight_cons] at hcu; exact ⟨(u', v), ih.mpr ⟨huv', by omega⟩, rfl⟩
      · simp only [false_iff, not_and]; intro huv hcu; rcases u with _ | ⟨c, u'⟩
        · simp at hcu; exact hw hcu.symm
        · rcases List.cons.inj (by simpa using huv) with ⟨rfl, _⟩
          rw [compWeight_cons] at hcu; exact hle (by omega)

private def splitBlocks? (β : List ℕ+) : List ℕ+ → Option (List (List ℕ+))
  | [] => if β = [] then some [] else none
  | a :: α => match takeWeight? a.val β with
    | some (u, v) => (splitBlocks? v α).map (u :: ·) | none => none

private theorem splitBlocks?_eq_some_iff {β α : List ℕ+} {B : List (List ℕ+)} :
    splitBlocks? β α = some B ↔ B.flatten = β ∧ B.map compWeight = α.map PNat.val := by
  induction α generalizing β B with
  | nil =>
    rw [splitBlocks?]; split_ifs with hβ
    · subst hβ; simp only [Option.some.injEq, List.map_eq_nil_iff, List.map_nil]
      exact ⟨by rintro rfl; simp, by rintro ⟨_, rfl⟩; rfl⟩
    · simp only [false_iff, not_and]; intro hfl hmp
      rcases List.map_eq_nil_iff.mp hmp with rfl; exact hβ hfl.symm
  | cons a α' ih =>
    rw [splitBlocks?]; cases htw : takeWeight? a.val β with
    | none =>
      refine ⟨(fun h ↦ by cases h), fun ⟨hfl, hmp⟩ ↦ ?_⟩
      rcases B with _ | ⟨u, B'⟩
      · simp at hmp
      · simp only [List.map_cons, List.cons.injEq] at hmp
        have hs := takeWeight?_eq_some_iff.mpr ⟨List.flatten_cons.symm.trans hfl, hmp.1⟩
        rw [hs] at htw; cases htw
    | some p =>
      rcases p with ⟨u, v⟩; rcases takeWeight?_eq_some_iff.mp htw with ⟨huv, hcu⟩
      rw [Option.map_eq_some_iff]; constructor
      · rintro ⟨B', hsp, rfl⟩; rcases ih.mp hsp with ⟨hfl', hmp'⟩
        exact ⟨by rw [List.flatten_cons, hfl', huv], by simp [hcu, hmp']⟩
      · rintro ⟨hfl, hmp⟩; rcases B with _ | ⟨u', B'⟩
        · simp at hmp
        · simp only [List.map_cons, List.cons.injEq] at hmp; rw [List.flatten_cons] at hfl
          have hu' := takeWeight?_eq_some_iff.mpr ⟨hfl, hmp.1⟩
          rw [htw, Option.some.injEq, Prod.mk.injEq] at hu'; rcases hu' with ⟨rfl, rfl⟩
          exact ⟨B', ih.mpr ⟨rfl, hmp.2⟩, rfl⟩

private lemma mem_shiftSet_local {S : Finset ℕ} {k : ℕ} : k ∈ shiftSet S ↔ k + 1 ∈ S := by
  change k ∈ (S.filter (0 < ·)).image (· - 1) ↔ k + 1 ∈ S
  simp only [mem_image, mem_filter]
  exact ⟨fun ⟨m, ⟨hm, _⟩, hk⟩ ↦ by rwa [show k + 1 = m by omega],
    fun h ↦ ⟨k + 1, ⟨h, by omega⟩, by omega⟩⟩

private lemma coarsenStep_nil_local {α : Type*} [Add α] (a : α) (S : Finset ℕ) :
    coarsenStep a [] S = [a] := rfl

private lemma coarsenStep_cons_local {α : Type*} [Add α] (a b : α) (rest : List α)
    (S : Finset ℕ) :
    coarsenStep a (b :: rest) S =
      if 0 ∈ S then coarsenStep (a + b) rest (shiftSet S)
      else a :: coarsenStep b rest (shiftSet S) := rfl

private lemma coarsenComp_nil_local (S : Finset (Fin (([] : List ℕ+).length - 1))) :
    coarsenComp [] S = [] := rfl

private lemma coarsenComp_cons_local (a : ℕ+) (t : List ℕ+)
    (S : Finset (Fin ((a :: t).length - 1))) :
    coarsenComp (a :: t) S = coarsenStep a t (S.image Fin.val) := rfl

private lemma coarsenStep_append (a : ℕ+) (t : List ℕ+) (b : ℕ+) (u : List ℕ+)
    {S : Finset ℕ} (hnot : t.length ∉ S) : coarsenStep a (t ++ b :: u) S =
      coarsenStep a t S ++ coarsenStep b u (shiftSet^[t.length + 1] S) := by
  induction t generalizing a S with
  | nil =>
    simp only [List.nil_append, List.length_nil] at hnot ⊢
    rw [coarsenStep_cons_local, coarsenStep_nil_local, ite_eq_right hnot]; rfl
  | cons c t ih =>
    have hnot' : t.length ∉ shiftSet S := fun hm ↦ hnot <| by
      rw [mem_shiftSet_local] at hm; rwa [List.length_cons]
    rw [List.cons_append, coarsenStep_cons_local, coarsenStep_cons_local]; by_cases h0 : 0 ∈ S
    · rw [ite_eq_left h0, ite_eq_left h0, ih (a + c) hnot', List.length_cons]
      conv_rhs => rw [Function.iterate_succ_apply]
    · rw [ite_eq_right h0, ite_eq_right h0, ih c hnot', List.length_cons]
      conv_rhs => rw [Function.iterate_succ_apply]
      rw [List.cons_append]

private lemma coarsenStep_congr_set (x : ℕ+) (l : List ℕ+) {U₁ U₂ : Finset ℕ}
    (h : ∀ j < l.length, j ∈ U₁ ↔ j ∈ U₂) : coarsenStep x l U₁ = coarsenStep x l U₂ := by
  induction l generalizing x U₁ U₂ with
  | nil => rfl
  | cons y ys ih =>
    have hr : ∀ j < ys.length, j ∈ shiftSet U₁ ↔ j ∈ shiftSet U₂ := fun j hj ↦ by
      rw [mem_shiftSet_local, mem_shiftSet_local]; exact h (j + 1) (Nat.succ_lt_succ hj)
    rw [coarsenStep_cons_local, coarsenStep_cons_local]; by_cases h0 : 0 ∈ U₁
    · rw [ite_eq_left h0, ite_eq_left ((h 0 (Nat.zero_lt_succ _)).mp h0), ih (x + y) hr]
    · rw [ite_eq_right h0, ite_eq_right (mt (h 0 (Nat.zero_lt_succ _)).mpr h0), ih y hr]

private lemma mem_shiftSet_iterate {d j : ℕ} {U : Finset ℕ} :
    j ∈ shiftSet^[d] U ↔ d + j ∈ U := by
  induction d generalizing j U with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih, mem_shiftSet_local, show d + j + 1 = d + 1 + j by omega]

private lemma coarsens_append {u₁ v₁ u₂ v₂ : List ℕ+}
    (h₁ : Coarsens u₁ v₁) (h₂ : Coarsens u₂ v₂) : Coarsens (u₁ ++ u₂) (v₁ ++ v₂) := by
  rcases u₁ with _ | ⟨a, t⟩
  · rcases h₁ with ⟨_, rfl⟩; exact h₂
  · rcases u₂ with _ | ⟨b, u⟩
    · rcases h₂ with ⟨S, rfl⟩; rw [coarsenComp_nil_local, List.append_nil]; simpa
    · rcases h₁ with ⟨S₁, rfl⟩; rcases h₂ with ⟨S₂, rfl⟩
      let S : Finset (Fin ((a :: t ++ b :: u).length - 1)) := Finset.univ.filter fun i ↦
        if h1 : i.val < t.length then (⟨i.val, h1⟩ : Fin t.length) ∈ S₁
        else if h2 : t.length + 1 ≤ i.val then (⟨i.val - (t.length + 1), by
          have := i.isLt; simp only [List.length_cons, List.length_append] at this; omega⟩ :
          Fin u.length) ∈ S₂ else False
      have hmem (k : ℕ) (hk : k < t.length + 1 + u.length) : k ∈ S.image Fin.val ↔
          if h1 : k < t.length then (⟨k, h1⟩ : Fin t.length) ∈ S₁
          else if h2 : t.length + 1 ≤ k then
            (⟨k - (t.length + 1), by omega⟩ : Fin u.length) ∈ S₂ else False := by
        simp only [S, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨_, hi, e⟩ ↦ e ▸ hi, fun hk' ↦ ⟨⟨k, by simp; omega⟩, hk', rfl⟩⟩
      refine ⟨S, ?_⟩
      change coarsenStep a (t ++ b :: u) (S.image Fin.val) =
        coarsenStep a t (S₁.image Fin.val) ++ coarsenStep b u (S₂.image Fin.val)
      rw [coarsenStep_append a t b u (by rw [hmem t.length (by omega)]; simp)]
      congr 1
      · refine coarsenStep_congr_set a t fun j hj ↦ ?_
        rw [hmem j (by omega), dite_eq_left hj]; simp only [mem_image]
        exact ⟨fun h ↦ ⟨⟨j, hj⟩, h, rfl⟩, fun ⟨i, hi, e⟩ ↦ (Fin.ext e : i = ⟨j, hj⟩) ▸ hi⟩
      · refine coarsenStep_congr_set b u fun j hj ↦ ?_
        rw [mem_shiftSet_iterate, hmem (t.length + 1 + j) (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega), show (⟨t.length + 1 + j - (t.length + 1), by omega⟩ :
            Fin u.length) = ⟨j, hj⟩ from Fin.ext (Nat.add_sub_cancel_left _ _)]
        simp only [mem_image]
        exact ⟨fun h ↦ ⟨⟨j, hj⟩, h, rfl⟩, fun ⟨i, hi, e⟩ ↦ (Fin.ext e : i = ⟨j, hj⟩) ▸ hi⟩

private lemma coarsens_singleton {u : List ℕ+} (hu : u ≠ []) (a : ℕ+)
    (ha : compWeight u = a.val) : Coarsens u [a] := by
  refine ⟨Finset.univ, ?_⟩
  have hlen : (coarsenComp u Finset.univ).length = 1 := by
    rw [length_coarsenComp, Finset.card_fin]; have := List.length_pos_iff.mpr hu; omega
  have hw : compWeight (coarsenComp u Finset.univ) = a.val := by rw [compWeight_coarsenComp, ha]
  cases hc : coarsenComp u Finset.univ with
  | nil => simp [hc] at hlen
  | cons c t =>
    rw [hc, List.length_cons] at hlen
    obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hc, compWeight_singleton] at hw; exact congrArg (· :: []) (Subtype.ext hw)

private lemma coarsenStep_ne_nil_local (x : ℕ+) (xs : List ℕ+) (V : Finset ℕ) :
    coarsenStep x xs V ≠ [] := by
  induction xs generalizing x V with
  | nil => rw [coarsenStep_nil_local]; exact List.cons_ne_nil _ _
  | cons y ys ih =>
    rw [coarsenStep_cons_local]; split_ifs
    · exact ih (x + y) (shiftSet V)
    · exact List.cons_ne_nil _ _

private lemma descentSet_coarsenStep_subset (a : ℕ+) (t : List ℕ+) (U : Finset ℕ) :
    descentSet (coarsenStep a t U) ⊆ descentSet (a :: t) := by
  induction t generalizing a U with
  | nil => rw [coarsenStep_nil_local]
  | cons b rest ih =>
    rw [coarsenStep_cons_local]; split_ifs with h0
    · refine (ih (a + b) (shiftSet U)).trans ?_; cases rest with
      | nil => simp
      | cons c rest' =>
        rw [descentSet_cons_of_ne_nil (a + b) (List.cons_ne_nil c rest'),
          descentSet_cons_of_ne_nil a (List.cons_ne_nil b (c :: rest')),
          descentSet_cons_of_ne_nil b (List.cons_ne_nil c rest')]
        intro k hk; simp only [mem_insert, mem_image, PNat.add_coe] at hk ⊢
        rcases hk with rfl | ⟨m, hm, rfl⟩
        · exact Or.inr ⟨b.val, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨b.val + m, Or.inr ⟨m, hm, rfl⟩, by ring⟩
    · have hne : coarsenStep b rest (shiftSet U) ≠ [] := coarsenStep_ne_nil_local b rest _
      rw [descentSet_cons_of_ne_nil a hne, descentSet_cons_of_ne_nil a (List.cons_ne_nil b rest)]
      intro k hk; simp only [mem_insert, mem_image] at hk ⊢
      rcases hk with rfl | ⟨m, hm, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨m, ih _ _ hm, rfl⟩]

private lemma descentSet_subset_of_coarsens {β α : List ℕ+} (hc : Coarsens β α) :
    descentSet α ⊆ descentSet β := by
  rcases hc with ⟨S, rfl⟩; cases β with
  | nil => rw [coarsenComp_nil_local]
  | cons a t => rw [coarsenComp_cons_local]; exact descentSet_coarsenStep_subset a t _

private lemma isSome_splitBlocks?_of_descentSet {β α : List ℕ+}
    (hw : compWeight β = compWeight α) (hdes : descentSet α ⊆ descentSet β) :
    (splitBlocks? β α).isSome := by
  induction α generalizing β with
  | nil => obtain rfl := compWeight_eq_zero_iff.mp hw; simp [splitBlocks?]
  | cons a α' ih => cases α' with
    | nil =>
      rw [compWeight_singleton] at hw
      rw [splitBlocks?, ← hw, takeWeight?_eq_some_iff.mpr ⟨List.append_nil β, rfl⟩]
      simp [splitBlocks?]
    | cons b α'' =>
      have ha_mem : a.val ∈ descentSet (a :: b :: α'') := by
        rw [descentSet_cons_of_ne_nil a (List.cons_ne_nil b α'')]; exact mem_insert_self _ _
      rcases mem_descentSet_iff_append.mp (hdes ha_mem) with ⟨u, v, _, _, huv, hcu⟩
      have htw : takeWeight? a.val β = some (u, v) := takeWeight?_eq_some_iff.mpr ⟨huv, hcu⟩
      have hw' : compWeight v = compWeight (b :: α'') := by
        have h := congrArg compWeight huv; rw [compWeight_append, hcu, hw, compWeight_cons] at h
        omega
      have hdes' : descentSet (b :: α'') ⊆ descentSet v := fun k hk ↦ by
        have hk' : a.val + k ∈ descentSet (a :: b :: α'') := by
          rw [descentSet_cons_of_ne_nil a (List.cons_ne_nil b α'')]
          exact mem_insert_of_mem (mem_image_of_mem _ hk)
        rcases mem_descentSet_iff_append.mp (hdes hk') with ⟨p, q, _, hq, hpq, hcp⟩
        have hposk := pos_of_mem_descentSet hk
        rcases List.append_eq_append_iff.mp (hpq.trans huv.symm) with
          ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
        · rw [compWeight_append, hcp] at hcu; omega
        · rw [compWeight_append, hcu] at hcp
          exact mem_descentSet_iff_append.mpr ⟨m, q,
            mt compWeight_eq_zero_iff.mpr (by omega), hq, rfl, by omega⟩
      rw [splitBlocks?, htw]; simpa using ih hw' hdes'

private theorem coarsens_iff_isSome_splitBlocks {β α : List ℕ+} :
    Coarsens β α ↔ (splitBlocks? β α).isSome := by
  constructor
  · intro hc
    exact isSome_splitBlocks?_of_descentSet (compWeight_eq_of_coarsens hc).symm
      (descentSet_subset_of_coarsens hc)
  · intro hsome; rcases Option.isSome_iff_exists.mp hsome with ⟨B, hB⟩
    rcases splitBlocks?_eq_some_iff.mp hB with ⟨hfl, hmp⟩; subst hfl; clear hsome hB
    induction B generalizing α with
    | nil => rcases List.map_eq_nil_iff.mp hmp.symm with rfl; exact coarsens_refl []
    | cons u B' ih => cases α with
      | nil => simp only [List.map_cons, List.map_nil, reduceCtorEq] at hmp
      | cons a α' =>
        simp only [List.map_cons, List.cons.injEq] at hmp
        have hu : u ≠ [] := fun h0 ↦ by
          subst h0; simp only [List.map_nil, List.sum_nil, compWeight_def] at hmp
          exact a.pos.ne' hmp.1.symm
        simpa using coarsens_append (coarsens_singleton hu a hmp.1) (ih hmp.2)

/-- **Descent-set characterization of composition coarsening**: `Coarsens β α` holds iff
`compWeight β = compWeight α` and `descentSet α ⊆ descentSet β`. -/
theorem coarsens_iff_descentSet {β α : List ℕ+} :
    Coarsens β α ↔ compWeight β = compWeight α ∧ descentSet α ⊆ descentSet β :=
  ⟨fun hc ↦ ⟨(compWeight_eq_of_coarsens hc).symm, descentSet_subset_of_coarsens hc⟩,
    fun ⟨hw, hdes⟩ ↦ coarsens_iff_isSome_splitBlocks.mpr
      (isSome_splitBlocks?_of_descentSet hw hdes)⟩

/-- Computable decidability of `NSym.Coarsens` scoped to `NSym`. -/
scoped instance instDecidableCoarsens : DecidableRel Coarsens := fun β α ↦
  decidable_of_iff (compWeight β = compWeight α ∧ descentSet α ⊆ descentSet β)
    coarsens_iff_descentSet.symm

/-- `List.replicate n 1` refines every strong composition of weight `n`. -/
theorem coarsens_replicate_one (n : ℕ) (α : List ℕ+) :
    Coarsens (List.replicate n (1 : ℕ+)) α ↔ compWeight α = n := by
  rw [coarsens_iff_descentSet, compWeight_replicate_one, descentSet_replicate_one]
  exact ⟨fun h ↦ h.1.symm, fun hw ↦ ⟨hw.symm, fun k hk ↦
    mem_Ico.mpr ⟨pos_of_mem_descentSet hk, hw ▸ lt_compWeight_of_mem_descentSet hk⟩⟩⟩

/-- When `(2 : ℕ+) :: List.replicate m 1` refines `a :: α'` of weight `m + 2`. -/
theorem coarsens_two_cons_replicate_one_iff (m : ℕ) {a : ℕ+} {α' : List ℕ+}
    (h : a :: α' ∈ compsOfWeight (m + 2)) :
    Coarsens ((2 : ℕ+) :: List.replicate m 1) (a :: α') ↔ 2 ≤ a.val := by
  have hw := mem_compsOfWeight_iff.mp h
  rw [coarsens_iff_descentSet, compWeight_two_cons_replicate_one,
    descentSet_two_cons_replicate_one]
  constructor
  · rintro ⟨_, hsub⟩; by_contra hlt; have ha1 : a.val = 1 := by have := a.pos; omega
    have hne : α' ≠ [] := fun h0 ↦ by subst h0; simp [compWeight_cons, ha1] at hw
    have ha_mem : a.val ∈ descentSet (a :: α') := by
      rw [descentSet_cons_of_ne_nil a hne]; exact mem_insert_self _ _
    have := mem_Ico.mp (hsub ha_mem); omega
  · intro ha2
    refine ⟨hw.symm, fun k hk ↦ mem_Ico.mpr ⟨?_, hw ▸ lt_compWeight_of_mem_descentSet hk⟩⟩
    cases α' with
    | nil => simp at hk
    | cons b β =>
      rw [descentSet_cons_of_ne_nil a (List.cons_ne_nil b β)] at hk
      rcases mem_insert.mp hk with rfl | him <;>
        [exact ha2; (rcases mem_image.mp him with ⟨_, _, rfl⟩; omega)]

private lemma list_ofFn_map_compWeight {α : List ℕ+} (Γ : ∀ _i : Fin α.length, List ℕ+)
    (hΓ : ∀ i, compWeight (Γ i) = (α[i]).val) :
    (List.ofFn Γ).map compWeight = α.map PNat.val := by
  rw [List.map_ofFn]; exact List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [List.getElem_map, List.getElem_ofFn]; exact hΓ ⟨i, by simp_all⟩

/-- Bijection between block tuples `(Γ i) ⊨ α[i]` and compositions `β ⊨ |α|` refining `α`. -/
def coarsenBlocksEquiv (α : List ℕ+) :
    {Γ : ∀ _i : Fin α.length, List ℕ+ //
      Γ ∈ Fintype.piFinset (fun i : Fin α.length ↦ compsOfWeight (α[i]).val)} ≃
      {β : List ℕ+ // β ∈ compsOfWeight (compWeight α) ∧ Coarsens β α} where
  toFun Γ :=
    have hmap := list_ofFn_map_compWeight Γ.1 fun i ↦
      mem_compsOfWeight_iff.mp (Fintype.mem_piFinset.mp Γ.2 i)
    have hw : compWeight (List.ofFn Γ.1).flatten = compWeight α := by
      have hfl : compWeight (List.ofFn Γ.1).flatten = ((List.ofFn Γ.1).map compWeight).sum := by
        simp only [compWeight_def, List.map_flatten, List.sum_flatten, List.map_map]; rfl
      rw [hfl, hmap, compWeight_def]
    ⟨(List.ofFn Γ.1).flatten, mem_compsOfWeight_iff.mpr hw, coarsens_iff_isSome_splitBlocks.mpr <|
      by rw [splitBlocks?_eq_some_iff.mpr ⟨rfl, hmap⟩]; rfl⟩
  invFun β :=
    let B := (splitBlocks? β.1 α).get (coarsens_iff_isSome_splitBlocks.mp β.2.2)
    have hB := splitBlocks?_eq_some_iff.mp (Option.some_get _).symm
    have hlen : B.length = α.length := by have := congrArg List.length hB.2; simpa using this
    ⟨fun i ↦ B[i.val]'(by omega), Fintype.mem_piFinset.mpr fun i ↦ by
      rw [mem_compsOfWeight_iff]
      have hget := congrArg (fun l : List ℕ ↦ l[i.val]?) hB.2
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : i.val < B.length),
        List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
        Option.map_some] at hget
      exact Option.some.inj hget⟩
  left_inv Γ := by
    ext i; have hmap := list_ofFn_map_compWeight Γ.1 fun j ↦
      mem_compsOfWeight_iff.mp (Fintype.mem_piFinset.mp Γ.2 j)
    dsimp only; simp [splitBlocks?_eq_some_iff.mpr ⟨rfl, hmap⟩]
  right_inv β := by
    ext1; dsimp only
    have hB := splitBlocks?_eq_some_iff.mp
      (Option.some_get (coarsens_iff_isSome_splitBlocks.mp β.2.2)).symm
    have hlen : ((splitBlocks? β.1 α).get (coarsens_iff_isSome_splitBlocks.mp β.2.2)).length =
        α.length := by have := congrArg List.length hB.2; simpa using this
    have hof : List.ofFn (fun i : Fin α.length ↦ ((splitBlocks? β.1 α).get
        (coarsens_iff_isSome_splitBlocks.mp β.2.2))[i.val]'(by omega)) =
        (splitBlocks? β.1 α).get (coarsens_iff_isSome_splitBlocks.mp β.2.2) :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
    rw [hof, hB.1]

/-- Forward action of `NSym.coarsenBlocksEquiv`. -/
@[simp] theorem coarsenBlocksEquiv_apply (α : List ℕ+)
    (Γ : {Γ : ∀ _i : Fin α.length, List ℕ+ //
      Γ ∈ Fintype.piFinset (fun i : Fin α.length ↦ compsOfWeight (α[i]).val)}) :
    (coarsenBlocksEquiv α Γ).1 = (List.ofFn Γ.1).flatten := by unfold coarsenBlocksEquiv; rfl

private lemma list_prod_ofFn {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    (List.ofFn f).prod = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private def splitBlocksProd (f : List ℕ+ → ℕ) (β α : List ℕ+) : ℕ :=
  match splitBlocks? β α with | some B => (B.map f).prod | none => 0

private lemma splitBlocksProd_eq_zero_of_not_coarsens (f : List ℕ+ → ℕ) {β α : List ℕ+}
    (h : ¬ Coarsens β α) : splitBlocksProd f β α = 0 := by
  unfold splitBlocksProd
  rw [Option.not_isSome_iff_eq_none.mp (mt coarsens_iff_isSome_splitBlocks.mpr h)]

private lemma splitBlocks?_blocks_ne_nil {β α : List ℕ+} {B : List (List ℕ+)}
    (hB : splitBlocks? β α = some B) : ∀ blk ∈ B, blk ≠ [] := by
  have hmp := (splitBlocks?_eq_some_iff.mp hB).2; intro blk hblk h0; subst h0
  have hmem : (0 : ℕ) ∈ B.map compWeight := List.mem_map.mpr ⟨[], hblk, compWeight_nil⟩
  rw [hmp, List.mem_map] at hmem; rcases hmem with ⟨a, _, ha⟩; exact a.pos.ne' ha

private lemma splitBlocksProd_pos_of_coarsens (f : List ℕ+ → ℕ)
    (hf : ∀ blk, blk ≠ [] → 0 < f blk) {β α : List ℕ+} (h : Coarsens β α) :
    0 < splitBlocksProd f β α := by
  unfold splitBlocksProd
  rcases Option.isSome_iff_exists.mp (coarsens_iff_isSome_splitBlocks.mp h) with ⟨B, hB⟩; rw [hB]
  exact List.prod_pos fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨blk, hblk, rfl⟩
    exact hf blk (splitBlocks?_blocks_ne_nil hB blk hblk)

private lemma splitBlocksProd_self (f : List ℕ+ → ℕ) (α : List ℕ+) :
    splitBlocksProd f α α = (α.map fun a ↦ f [a]).prod := by
  have hs : splitBlocks? α α = some (α.map fun a ↦ [a]) := by
    rw [splitBlocks?_eq_some_iff]; refine ⟨?_, by simp [List.map_map]⟩
    induction α with | nil => rfl | cons a α ih => simp [ih]
  unfold splitBlocksProd; rw [hs]; dsimp only; rw [List.map_map]; rfl

private lemma splitBlocksProd_of_flatten (f : List ℕ+ → ℕ) {α : List ℕ+}
    (Γ : ∀ _i : Fin α.length, List ℕ+) (hΓ : ∀ i, compWeight (Γ i) = (α[i]).val) :
    splitBlocksProd f (List.ofFn Γ).flatten α = ∏ i : Fin α.length, f (Γ i) := by
  have hs : splitBlocks? (List.ofFn Γ).flatten α = some (List.ofFn Γ) :=
    splitBlocks?_eq_some_iff.mpr ⟨rfl, list_ofFn_map_compWeight Γ hΓ⟩
  unfold splitBlocksProd; rw [hs]; dsimp only; rw [List.map_ofFn, list_prod_ofFn]; rfl

/-- Product of block lengths $\ell(\beta, \alpha)$ for `Coarsens β α` (`0` if not). -/
def coarsenBlockLengthsProd (β α : List ℕ+) : ℕ := splitBlocksProd List.length β α

/-- Product of last parts $\mathrm{lp}(\beta, \alpha)$ of blocks of `β` coarsening to `α`. -/
def coarsenLastPartsProd (β α : List ℕ+) : ℕ :=
  splitBlocksProd (fun blk ↦ if h : blk = [] then 0 else (blk.getLast h).val) β α

/-- `NSym.coarsenBlockLengthsProd β α` vanishes whenever `¬ Coarsens β α`. -/
theorem coarsenBlockLengthsProd_eq_zero_of_not_coarsens {β α : List ℕ+} (h : ¬ Coarsens β α) :
    coarsenBlockLengthsProd β α = 0 := splitBlocksProd_eq_zero_of_not_coarsens _ h

/-- `NSym.coarsenLastPartsProd β α` vanishes whenever `¬ Coarsens β α`. -/
theorem coarsenLastPartsProd_eq_zero_of_not_coarsens {β α : List ℕ+} (h : ¬ Coarsens β α) :
    coarsenLastPartsProd β α = 0 := splitBlocksProd_eq_zero_of_not_coarsens _ h

/-- When `Coarsens β α`, `NSym.coarsenBlockLengthsProd β α` is strictly positive. -/
theorem coarsenBlockLengthsProd_pos_of_coarsens {β α : List ℕ+} (h : Coarsens β α) :
    0 < coarsenBlockLengthsProd β α :=
  splitBlocksProd_pos_of_coarsens _ (fun _ hne ↦ List.length_pos_iff.mpr hne) h

/-- When `Coarsens β α`, `NSym.coarsenLastPartsProd β α` is strictly positive. -/
theorem coarsenLastPartsProd_pos_of_coarsens {β α : List ℕ+} (h : Coarsens β α) :
    0 < coarsenLastPartsProd β α :=
  splitBlocksProd_pos_of_coarsens _ (fun blk hne ↦ by
    rw [dite_eq_right hne]; exact (blk.getLast hne).pos) h

/-- On a self-coarsening, `NSym.coarsenBlockLengthsProd α α = 1`. -/
@[simp] theorem coarsenBlockLengthsProd_self (α : List ℕ+) : coarsenBlockLengthsProd α α = 1 := by
  unfold coarsenBlockLengthsProd; rw [splitBlocksProd_self]
  simp only [List.length_singleton, List.map_const', List.prod_replicate, one_pow]

/-- On a self-coarsening, `NSym.coarsenLastPartsProd α α = (α.map PNat.val).prod`. -/
@[simp] theorem coarsenLastPartsProd_self (α : List ℕ+) :
    coarsenLastPartsProd α α = (α.map PNat.val).prod := by
  unfold coarsenLastPartsProd; rw [splitBlocksProd_self]; rfl

/-- Block-length product of `(List.ofFn Γ).flatten` relative to `α`. -/
theorem coarsenBlockLengthsProd_of_flatten {α : List ℕ+}
    (Γ : ∀ _i : Fin α.length, List ℕ+) (hΓ : ∀ i, compWeight (Γ i) = (α[i]).val) :
    coarsenBlockLengthsProd (List.ofFn Γ).flatten α = ∏ i : Fin α.length, (Γ i).length :=
  splitBlocksProd_of_flatten _ Γ hΓ

/-- Last-part product of `(List.ofFn Γ).flatten` relative to `α`. -/
theorem coarsenLastPartsProd_of_flatten {α : List ℕ+}
    (Γ : ∀ _i : Fin α.length, List ℕ+) (hΓ : ∀ i, compWeight (Γ i) = (α[i]).val) :
    coarsenLastPartsProd (List.ofFn Γ).flatten α =
      ∏ i : Fin α.length, if h : Γ i = [] then 0 else ((Γ i).getLast h).val :=
  splitBlocksProd_of_flatten _ Γ hΓ

private lemma lastParts_prod_eq_one_of_sublist {m : ℕ} {B : List (List ℕ+)}
    (hne : ∀ blk ∈ B, blk ≠ [])
    (hmem : ∀ blk ∈ B, ∀ x ∈ blk, x ∈ List.replicate m (1 : ℕ+)) :
    (B.map fun blk ↦ if h : blk = [] then 0 else (blk.getLast h).val).prod = 1 :=
  List.prod_eq_one fun _ hy ↦ by
    rcases List.mem_map.mp hy with ⟨blk, hblk, rfl⟩
    have hnb := hne blk hblk; rw [dite_eq_right hnb]
    exact congrArg PNat.val (List.mem_replicate.mp (hmem blk hblk _ (List.getLast_mem hnb))).2

/-- For every `α` of weight `n`, `coarsenLastPartsProd (List.replicate n 1) α = 1`. -/
theorem coarsenLastPartsProd_replicate_one {n : ℕ} {α : List ℕ+} (hα : α ∈ compsOfWeight n) :
    coarsenLastPartsProd (List.replicate n (1 : ℕ+)) α = 1 := by
  have hc := (coarsens_replicate_one n α).mpr (mem_compsOfWeight_iff.mp hα)
  unfold coarsenLastPartsProd splitBlocksProd
  rcases Option.isSome_iff_exists.mp (coarsens_iff_isSome_splitBlocks.mp hc) with ⟨B, hB⟩
  rw [hB]; dsimp only; rcases splitBlocks?_eq_some_iff.mp hB with ⟨hfl, _⟩
  exact lastParts_prod_eq_one_of_sublist (splitBlocks?_blocks_ne_nil hB) fun blk hblk x hx ↦ by
    rw [← hfl, List.mem_flatten]; exact ⟨blk, hblk, hx⟩

/-- Explicit formula for `coarsenLastPartsProd ((2 : ℕ+) :: List.replicate m 1) (a :: α')`. -/
theorem coarsenLastPartsProd_two_cons_replicate_one (m : ℕ) {a : ℕ+} {α' : List ℕ+}
    (h : a :: α' ∈ compsOfWeight (m + 2)) (ha : 2 ≤ a.val) :
    coarsenLastPartsProd ((2 : ℕ+) :: List.replicate m 1) (a :: α') =
      if a.val = 2 then 2 else 1 := by
  have hc := (coarsens_two_cons_replicate_one_iff m h).mpr ha
  unfold coarsenLastPartsProd splitBlocksProd
  rcases Option.isSome_iff_exists.mp (coarsens_iff_isSome_splitBlocks.mp hc) with ⟨B, hB⟩
  rw [hB]; dsimp only; rcases splitBlocks?_eq_some_iff.mp hB with ⟨hfl, hmp⟩
  rcases B with _ | ⟨u, B'⟩
  · simp at hmp
  · simp only [List.map_cons, List.cons.injEq, List.flatten_cons] at hmp hfl
    have hune := splitBlocks?_blocks_ne_nil hB u List.mem_cons_self
    rcases u with _ | ⟨x, u'⟩
    · exact absurd rfl hune
    · simp only [List.cons_append, List.cons.injEq] at hfl; rcases hfl with ⟨rfl, htail⟩
      have hprod_rest := lastParts_prod_eq_one_of_sublist
        (fun blk hblk ↦ splitBlocks?_blocks_ne_nil hB blk (List.mem_cons_of_mem _ hblk))
        fun blk hblk x hx ↦ by
          rw [← htail, List.mem_append]; right; exact List.mem_flatten.mpr ⟨blk, hblk, hx⟩
      rw [List.map_cons, List.prod_cons, hprod_rest, mul_one, dite_eq_right hune]
      rw [compWeight_cons, PNat.val_ofNat] at hmp
      by_cases ha2 : a.val = 2
      · rw [ite_eq_left ha2]; obtain rfl : u' = [] := compWeight_eq_zero_iff.mp (by omega); simp
      · rw [ite_eq_right ha2]
        have hu'ne : u' ≠ [] := fun h0 ↦ by
          subst h0; rw [compWeight_nil, add_zero] at hmp; exact ha2 hmp.1.symm
        rw [List.getLast_cons hu'ne]
        exact congrArg PNat.val (List.mem_replicate.mp
          (htail ▸ List.mem_append.mpr (Or.inl (List.getLast_mem hu'ne)))).2

end DescentAndBlocks

end NSym
